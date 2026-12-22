// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IStageBProjection as StageBProjection} from "./IStageBProjection.sol";
import {WhirVerifier as W} from "./WhirVerifier.sol";
import {WrapperParams as P} from "./generated/WrapperParams.sol";
import {Proth192 as F} from "./Proth192.sol";

/// @notice Single-tree n17 WHIR for the fixed Stage B column opening.
contract StageBWhirVerifier {
    StageBProjection public immutable projection;

    uint256 public immutable activeBlocks;

    constructor(StageBProjection map) {
        activeBlocks = map.innerMode() == 0 ? P.B_NONZK_BLOCKS : P.B_ZK_BLOCKS;
        projection = map;
    }

    struct Opening {
        bytes32 context;
        bytes32 root;
        uint256[] point;
        uint256 mix;
        uint256 value;
        bytes32 key;
        bytes32 output;
    }

    /// @notice The enclosing verifier supplies the transcript-derived opening.
    function verify(Opening calldata o, bytes calldata proof) external view returns (bool) {
        W.Params memory p = W.Params(
            P.B_LOG_DEGREE, P.B_LOG_INV_RATE, P.B_FOLDS, P.B_SHRINK, P.B_QUERIES, P.B_WORK, P.B_OODS, 1, 0, 0, 0
        );
        W.Statement memory s;
        s.context = o.context;
        s.witnessRoot = o.root;
        s.claims = new W.Claim[](1);
        s.claims[0] = W.Claim(new uint256[](P.B_LOG_DEGREE), 1, 0);
        s.linear.value = o.value;
        (W.State memory st, uint256 residual) = W.replay(p, s, proof, activeBlocks);
        uint256 value = projection.project(o.point, o.mix, st.coins, st.finalPoly, o.key, o.output);
        if (residual != F.mulMod(st.beta, value)) revert W.InvalidRelation();
        return true;
    }
}

// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {WhirVerifier as W} from "./WhirVerifier.sol";
import {WrapperParams as P} from "./generated/WrapperParams.sol";
import {Goldilocks3 as F} from "./Goldilocks3.sol";

/// @notice Single-tree n17 WHIR for the Stage B table, with a direct linear functional.
/// @dev The caller supplies the transcript state, the known value of slot zero and the
/// claimed functional value, then checks residual = beta * functional(coins, poly).
contract StageBWhirVerifier {
    function replay(bytes32 context, bytes32 root, uint256 first, uint256 value, bytes calldata proof)
        external
        view
        returns (uint256 residual, uint256 beta, uint256[] memory coins, uint256[] memory poly)
    {
        W.Params memory p = W.Params(
            P.B_LOG_DEGREE, P.B_LOG_INV_RATE, P.B_FOLDS, P.B_SHRINK, P.B_QUERIES, P.B_WORK, P.B_OODS, 1, 0, 0, 0
        );
        W.Statement memory s;
        s.context = context;
        s.witnessRoot = root;
        s.claims = new W.Claim[](1);
        s.claims[0] = W.Claim(new uint256[](P.B_LOG_DEGREE), first, 0);
        s.linear.value = value;
        W.State memory st;
        (st, residual) = W.replay(p, s, proof, 256);
        coins = st.coins;
        uint256 used = st.used;
        // Pass only the fold coins. Shrinking an array in place is memory safe.
        assembly ("memory-safe") { mstore(coins, used) }
        return (residual, st.beta, coins, st.finalPoly);
    }
}

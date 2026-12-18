// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "./IWrapperVerifier.sol";
import {GkrVerifier as G} from "./GkrVerifier.sol";
import {Transcript as T} from "./Transcript.sol";
import {Proth192 as F} from "./Proth192.sol";
import {StageBWhirVerifier as PCS} from "./StageBWhirVerifier.sol";
import {WrapperParams as P} from "./generated/WrapperParams.sol";

/// @notice Native Stage A verifier circuit. Deploy with the reviewed GKR, PCS and map contracts.
contract StageBWrapperVerifier is IWrapperVerifier {
    error InvalidConfiguration();
    error InvalidLength();
    uint8 public immutable innerMode;
    G public immutable gkr;
    PCS public immutable pcs;
    bytes32 public immutable mapHash;
    string private constant VERSION = "starkryoshka/stage-b/n17/v2/mini-v2";

    constructor(uint8 mode, G reduction, PCS whir) {
        bytes32 digest = mode == 0 ? P.B_NONZK : P.B_ZK;
        if (
            mode > 1 || address(reduction).code.length == 0 || whir.projection().innerMode() != mode
                || whir.projection().mapHash() != digest
        ) revert InvalidConfiguration();
        innerMode = mode;
        gkr = reduction;
        pcs = whir;
        mapHash = digest;
    }

    function context(bytes32 key, bytes32 output, bytes32 root) private view returns (bytes32) {
        bytes memory schedule = innerMode == 0 ? P.A_NONZK : P.A_ZK;
        return keccak256(
            abi.encodePacked(
                hex"01",
                uint32(8),
                T.length32(bytes(VERSION)),
                VERSION,
                uint32(2),
                innerMode,
                uint8(0),
                uint32(65),
                uint8(0),
                key,
                output,
                uint32(4),
                schedule,
                uint32(32),
                root
            )
        );
    }

    /// @inheritdoc IWrapperVerifier
    function verify(uint8 zkvmId, bytes32 programVkey, bytes32 publicValuesHash, bytes calldata proof)
        external
        view
        override
        returns (bool)
    {
        if (zkvmId != 0) return false;
        if (proof.length <= 2576) revert InvalidLength();
        bytes32 root = bytes32(proof[:32]);
        G.Config memory config = G.Config(17, 0, context(programVkey, publicValuesHash, root));
        G.Term[] memory gates = new G.Term[](3);
        gates[0] = G.Term(0, 0, 254, 1);
        gates[1] = G.Term(0, 1, 2, 1);
        gates[2] = G.Term(0, 3, 255, uint192(F.P - 1));
        G.Reduction memory z = gkr.verifyZerocheck(config, 4, gates, proof[32:2576]);
        bytes32 t = T.initWithParams(0, 0, 0, z.context, 0, "stage-b/wiring/v1");
        uint256 a;
        (t, a) = T.challengeField(t, "columns", 0);
        uint256 value;
        for (uint256 i = 4; i != 0;) {
            value = F.addMod(z.values[--i], F.mulMod(value, a));
        }
        return pcs.verify(PCS.Opening(t, root, z.point, a, value, programVkey, publicValuesHash), proof[2576:]);
    }
}

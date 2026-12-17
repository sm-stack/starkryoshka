// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {WhirVerifier as W} from "./WhirVerifier.sol";
import {WrapperParams as P} from "./generated/WrapperParams.sol";
import {MerkleMultiProof as M} from "./MerkleMultiProof.sol";

/// @notice Standalone n16 PCS entry point. The enclosing verifier supplies
/// the public context, commitment and evaluation claims from its own transcript.
/// @dev A zero frontier selects full paths. A zero setup root with full paths
/// selects witness-only verification. Choose the mode and setup at deployment.
contract N16WhirVerifier {
    uint8 public immutable mode;
    bytes32 public immutable setupRoot;
    address public immutable frontier;
    bytes32 public immutable codeHash;

    constructor(uint8 wrapMode, bytes32 fixedRoot, address data) {
        if (wrapMode > 1) revert W.InvalidParams();
        mode = wrapMode;
        setupRoot = fixedRoot;
        frontier = data;
        codeHash = data.codehash;
        if (data != address(0)) {
            if (fixedRoot == 0) revert W.InvalidParams();
            M.verifyFrontierContract(data, data.codehash, 1, 128, fixedRoot);
        }
    }

    /// @notice Check all evaluation claims against the pinned n16 schedule.
    function verify(bytes32 context, bytes32 witnessRoot, W.Claim[] calldata claims, bytes calldata proof)
        external
        view
        returns (bool)
    {
        W.LinearClaim memory empty;
        return check(context, witnessRoot, claims, empty, proof);
    }

    /// @notice Include a witness-only claim over a reserved logical slice.
    function verifyBatch(
        bytes32 context,
        bytes32 witnessRoot,
        W.Claim[] calldata claims,
        W.LinearClaim calldata linear,
        bytes calldata proof
    ) external view returns (bool) {
        if (linear.weights.length == 0) revert W.InvalidClaim();
        return check(context, witnessRoot, claims, linear, proof);
    }

    function check(
        bytes32 context,
        bytes32 witnessRoot,
        W.Claim[] calldata claims,
        W.LinearClaim memory linear,
        bytes calldata proof
    ) private view returns (bool) {
        return W.verify(
            schedule(), W.Statement(context, setupRoot, witnessRoot, claims, linear, frontier, codeHash), proof
        );
    }

    function schedule() internal view virtual returns (W.Params memory) {
        return W.Params(
            P.N16_LOG_DEGREE,
            P.N16_LOG_INV_RATE,
            P.N16_FOLDING_FACTORS,
            P.N16_DOMAIN_SHRINK,
            P.N16_NUM_QUERIES,
            P.N16_GRINDING_BITS_QUERIES,
            P.N16_NUM_OOD_SAMPLES,
            setupRoot == 0 ? 1 : 2,
            mode,
            frontier == address(0) ? 0 : 9,
            mode == 0 ? P.N16_MIN_BLINDING_DOF : P.N16_EXPANDED_MIN_BLINDING_DOF
        );
    }
}

// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "../src/IWrapperVerifier.sol";
import {MiniVerifier} from "../src/WrapperVerifier.sol";
import {N16WhirVerifier} from "../src/N16WhirVerifier.sol";
import {WhirVerifier as W} from "../src/WhirVerifier.sol";
import {WrapperFixture, VmE2E} from "./WrapperE2E.t.sol";
import {VmDeploy} from "./WhirHarness.sol";

/// @dev Mutate a derived mask coefficient at the PCS boundary. The compact
/// proof never serializes the linear claim itself.
contract AlterMask {
    N16WhirVerifier private immutable pcs;

    constructor(N16WhirVerifier target) {
        pcs = target;
    }

    function verifyBatch(
        bytes32 context,
        bytes32 root,
        W.Claim[] memory claims,
        W.LinearClaim memory linear,
        bytes calldata proof
    ) external view returns (bool) {
        assert(linear.offset == 32256 && linear.weights.length == 1536);
        linear.weights[37] ^= 1;
        return pcs.verifyBatch(context, root, claims, linear, proof);
    }

    fallback(bytes calldata data) external returns (bytes memory) {
        (bool ok, bytes memory result) = address(pcs).staticcall(data);
        assert(ok);
        return result;
    }
}

contract WrapperNegativeTest is WrapperFixture {
    function reject(IWrapperVerifier verifier, bytes32 key, bytes32 output, bytes memory proof) private view {
        try verifier.verify(0, key, output, proof) returns (bool) {
            revert("expected invalid proof to revert");
        } catch (bytes memory reason) {
            // Reject silent failures, out-of-gas and Solidity panics.
            assert(reason.length == 4);
        }
    }

    function flip(Case memory x, uint256 pos) private view {
        x.proof[pos] ^= 0x01;
        reject(x.verifier, x.key, x.output, x.proof);
        x.proof[pos] ^= 0x01;
    }

    function check(uint8 mode, uint8 setup) private {
        Case memory x = load(mode, setup, false);
        uint256 pcs = 32 + MiniVerifier(address(x.verifier)).zeroLength();
        assert(pcs == 32 + 24 * (12 * 8 + 8 + uint256(setup) + 2 * uint256(mode)));
        assert(!x.verifier.verify(1, x.key, x.output, x.proof));
        reject(x.verifier, x.key ^ bytes32(uint256(1)), x.output, x.proof);
        reject(x.verifier, x.key, x.output ^ bytes32(uint256(1)), x.proof);
        // Noncanonical public words.
        reject(x.verifier, x.key | bytes32(uint256(type(uint64).max)), x.output, x.proof);
        reject(x.verifier, x.key, bytes32(type(uint256).max), x.proof);
        reject(load(1 - mode, setup, false).verifier, x.key, x.output, x.proof);
        reject(load(mode, 1 - setup, false).verifier, x.key, x.output, x.proof);

        MiniVerifier base = MiniVerifier(address(x.verifier));
        VmDeploy deployer = VmDeploy(address(VM));
        address trusted =
            deployer.deployCode("N16WhirVerifier.sol:N16WhirVerifier", abi.encode(mode, base.SETUP_ROOT(), x.frontier));
        address production = deployer.deployCode(
            "WrapperVerifier.sol:WrapperVerifier", abi.encode(mode, setup, base.GKR_VERIFIER(), trusted)
        );
        reject(IWrapperVerifier(production), x.key, x.output, x.proof);
        flip(x, 31);
        flip(x, 32 + 47);
        flip(x, pcs - 1);
        flip(x, pcs + 23);
        flip(x, x.proof.length - 1);
        if (mode == 1) {
            flip(x, 32 + 23); // mask sum
            flip(x, 32 + (1 + 12 * 8 + 1) * 24 - 1); // mask evaluation
            address proxy = address(new AlterMask(base.WHIR_VERIFIER()));
            address altered = deployer.deployCode(
                "WrapperE2E.t.sol:FastWrapper", abi.encode(mode, setup, base.GKR_VERIFIER(), proxy)
            );
            reject(IWrapperVerifier(altered), x.key, x.output, x.proof);
        }
        // A noncanonical coefficient in the first PCS word (the tree's fixed inner product).
        bytes memory bad = bytes.concat(x.proof);
        for (uint256 i; i < 8; ++i) {
            bad[pcs + i] = 0xff;
        }
        reject(x.verifier, x.key, x.output, bad);
        VM.expectRevert(W.InvalidLength.selector);
        x.verifier.verify(0, x.key, x.output, bytes.concat(x.proof, hex"00"));
        reject(x.verifier, x.key, x.output, hex"00");
        if (setup == 1) {
            bytes memory data = x.frontier.code;
            data[1] ^= 0x01;
            VmE2E(address(VM)).etch(x.frontier, data);
            VM.expectRevert(MiniVerifier.InvalidFrontier.selector);
            x.verifier.verify(0, x.key, x.output, x.proof);
        }
    }

    function testRejectDirect() external {
        check(0, 0);
    }

    function testRejectDirectZk() external {
        check(1, 0);
    }

    function testRejectTree() external {
        check(0, 1);
    }

    function testRejectTreeZk() external {
        check(1, 1);
    }
}

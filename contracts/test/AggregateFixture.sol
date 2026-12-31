// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {AggregatePublic} from "../contracts/src/AggregatePublic.sol";
import {IProgramChainRegistry} from "../contracts/src/IProgramChainRegistry.sol";
import {ProgramChainRegistry} from "../contracts/src/ProgramChainRegistry.sol";
import {OsakaDeployment, vm} from "./OsakaDeployment.sol";

/// @notice A pinned aggregate behind its registered chain. Shared by the tests of both batch sizes.
abstract contract AggregateFixture is OsakaDeployment {
    uint8 constant AGGREGATE = 4;

    ProgramChainRegistry registry;
    string info;
    bytes proof;
    uint32 index;
    bytes32 innerKey;
    bytes32 chainKey;
    bytes32 aggPvh;

    /// Deploy the registry and register the aggregate `name`. The chain of `other` comes first, so that
    /// the aggregate has an index other than the default.
    function load(string memory name, string memory other, uint256 length) internal {
        registry = deployRegistry();
        info = vm.readFile(string.concat(CORE, name, ".json"));
        proof = vm.readFileBinary(string.concat(CORE, "vmless/", name, ".bin"));
        require(proof.length == length, "proof length");

        registry.addChain(AGGREGATE, chain(other, ".programs"));
        index = registry.addChain(AGGREGATE, vm.parseJsonBytes32Array(info, ".programs"));
        require(index == 1, "index");
        innerKey = vm.parseJsonBytes32(info, ".vk");
        require(innerKey == AggregatePublic.AGGREGATE_VKEY, "inner key");
        chainKey = registry.register(AGGREGATE, index, innerKey);
        require(chainKey == vm.parseJsonBytes32(info, ".v"), "chain key");
        aggPvh = vm.parseJsonBytes32(info, ".pvh");
    }

    function chain(string memory file, string memory path) internal view returns (bytes32[] memory) {
        return vm.parseJsonBytes32Array(vm.readFile(string.concat(CORE, file)), path);
    }

    function field(uint256 i, string memory name) private pure returns (string memory) {
        return string.concat(".leaves[", string(abi.encodePacked(uint8(48 + i))), "].", name);
    }

    function leafPrograms(uint256 i) internal view returns (bytes32[] memory) {
        return vm.parseJsonBytes32Array(info, field(i, "programs"));
    }

    function leafVkey(uint256 i) internal view returns (bytes32) {
        return vm.parseJsonBytes32(info, field(i, "vk"));
    }

    /// The leaves of the fixture, from the programs and key of each child.
    function batch(uint256 count) internal view returns (AggregatePublic.Leaf[] memory leaves) {
        leaves = new AggregatePublic.Leaf[](count);
        for (uint256 i; i < count; ++i) {
            leaves[i] = AggregatePublic.Leaf({
                vmId: uint8(vm.parseJsonUint(info, field(i, "zkvmId"))),
                chainKey: registry.chainVkey(leafPrograms(i), leafVkey(i)),
                publicValuesHash: vm.parseJsonBytes32(info, field(i, "pvh"))
            });
        }
    }

    // External, so that `expectRevert` sees the errors of the library.
    function hashBatch(AggregatePublic.Leaf[] memory leaves) external pure returns (bytes32) {
        return AggregatePublic.batchHash(leaves);
    }

    function hashLeaf(uint8 vmId, bytes32 key, bytes32 pvh) external pure returns (uint256[9] memory) {
        return AggregatePublic.leafHash(vmId, key, pvh);
    }

    /// The registry rejects the frozen proof for this batch.
    function rejectProof(AggregatePublic.Leaf[] memory leaves) internal {
        bytes32 hash = AggregatePublic.batchHash(leaves);
        require(hash != aggPvh, "unchanged hash");
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(AGGREGATE, index, innerKey, hash, proof);
    }

    /// `value` in all 32 bytes.
    function word(bytes1 value) internal pure returns (bytes32 out) {
        for (uint256 i; i < 32; ++i) {
            out |= bytes32(value) >> (8 * i);
        }
    }

    /// Programs of a leaf chain that ends in `last`.
    function programsTo(bytes32 last) internal pure returns (bytes32[] memory programs) {
        programs = new bytes32[](3);
        (programs[0], programs[1], programs[2]) = (word(0x11), word(0x22), last);
    }

    function measureBatchHash(AggregatePublic.Leaf[] memory leaves) external view returns (uint256 used) {
        uint256 start = gasleft();
        AggregatePublic.batchHash(leaves);
        used = start - gasleft();
    }

    /// Base transaction and calldata, 4 gas per zero byte and 16 per other byte.
    function intrinsic(bytes memory data) private pure returns (uint256 gas) {
        gas = 21000;
        for (uint256 i; i < data.length; ++i) {
            gas += data[i] == 0 ? 4 : 16;
        }
    }

    /// Log the gas of the last call, whose calldata is `data`. In isolation it is a transaction of its own,
    /// and Foundry reports its gas without the intrinsic part.
    function report(string memory name, bytes memory data) internal returns (uint256 receipt) {
        uint256 execution = vm.lastCallGas().gasTotalUsed;
        receipt = execution + intrinsic(data);
        emit log_named_uint(string.concat(name, " execution gas"), execution);
        emit log_named_uint(string.concat(name, " receipt gas"), receipt);
    }
}

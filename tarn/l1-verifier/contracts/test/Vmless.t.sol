// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {ProgramChainRegistry as Registry} from "../src/ProgramChainRegistry.sol";
import {IProgramChainRegistry} from "../src/IProgramChainRegistry.sol";
import {StageBVmlessDeploy} from "../src/generated/StageBVmlessDeploy.sol";
import {STAGE_B_RVM_CORE_HASH} from "../src/generated/StageBRvmCoreHash.sol";
import {VmlessOpeningDeploy} from "../src/generated/VmlessOpeningDeploy.sol";
import {REDUCTION, OPENING} from "../src/generated/Targets.sol";
import {Dispatch} from "../Dispatch.sol";

interface Vm {
    function readFile(string calldata) external view returns (string memory);
    function readFileBinary(string calldata) external view returns (bytes memory);
    function parseJsonBytes32(string calldata, string calldata) external pure returns (bytes32);
    function parseJsonBytes32Array(string calldata, string calldata) external pure returns (bytes32[] memory);
    function expectRevert(bytes4) external;
    function mockCall(address, bytes calldata, bytes calldata) external;
    function clearMockedCalls() external;
}

contract DispatchTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    bytes32 constant MAGIC = keccak256("starkryoshka/vmless/opening/ok/v1");

    function reply(Dispatch dispatch, bytes memory result, bool valid) private {
        vm.mockCall(REDUCTION, hex"", new bytes(2368));
        vm.mockCall(OPENING, hex"", result);
        (bool ok, bytes memory data) = address(dispatch).staticcall(hex"12345678");
        require(ok == valid, "opening status");
        if (ok) require(data.length == 32 && abi.decode(data, (uint256)) == 1, "registry result");
        vm.clearMockedCalls();
    }

    function test_only_exact_opening_magic_is_success() public {
        Dispatch dispatch = new Dispatch();
        reply(dispatch, abi.encode(MAGIC), true);
        reply(dispatch, abi.encode(uint256(1)), false);
        reply(dispatch, abi.encode(MAGIC ^ bytes32(uint256(1))), false);
        reply(dispatch, hex"", false);
        reply(dispatch, abi.encodePacked(bytes31(MAGIC)), false);
        reply(dispatch, abi.encodePacked(MAGIC, bytes1(0)), false);
    }
}

contract VmlessTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    Registry registry;

    function setUp() public {
        StageBVmlessDeploy.deploy();
        VmlessOpeningDeploy.deploy();
        address core = address(new Dispatch());
        registry = new Registry(address(this), core, STAGE_B_RVM_CORE_HASH);
        string memory json = vm.readFile("../../crates/stage-b-core-pcs/fixtures/registry.json");
        bytes32[] memory programs = new bytes32[](2);
        programs[0] = vm.parseJsonBytes32(json, ".adapter");
        programs[1] = vm.parseJsonBytes32(json, ".shrink");
        require(registry.addChain(3, programs) == 0);
        programs[0] = vm.parseJsonBytes32(json, ".counterAdapter");
        programs[1] = vm.parseJsonBytes32(json, ".counterShrink");
        require(registry.addChain(3, programs) == 1);
        string memory leanvm = vm.readFile("../../crates/stage-b-core-pcs/fixtures/leanvm.json");
        programs = vm.parseJsonBytes32Array(leanvm, ".programs");
        require(programs.length == 3 && registry.addChain(3, programs) == 2);
    }

    function check(string memory name, uint32 index, bytes32 key) internal {
        bytes memory proof = vm.readFileBinary(string.concat("../../crates/stage-b-core-pcs/fixtures/vmless/", name, ".bin"));
        bytes memory statement =
            vm.readFileBinary(string.concat("../../crates/stage-b-core-pcs/fixtures/", name, ".statement"));
        require(proof.length < 40000 && statement.length == 65 && uint8(statement[0]) == 3);
        bytes32 v;
        bytes32 pvh;
        assembly ("memory-safe") {
            v := mload(add(statement, 33))
            pvh := mload(add(statement, 65))
        }
        require(v == registry.register(3, index, key), "chain");
        require(registry.verifyFor(3, index, key, pvh, proof), "proof");
        bytes32 wrong = key ^ bytes32(uint256(1));
        require(registry.register(3, index, wrong) != v);
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(3, index, wrong, pvh, proof);
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(3, index, key, pvh ^ bytes32(uint256(1)), proof);
        // The same key must fail on a different registered chain.
        uint32 otherIndex = (index + 1) % 3;
        require(registry.register(3, otherIndex, key) != v);
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(3, otherIndex, key, pvh, proof);
        // Outer root, public core messages, DEEP response and two closing limbs.
        uint256[6] memory positions =
            [uint256(0), 32 + 3840, 32 + 5007, 32 + 5008, proof.length - 336, proof.length - 1];
        for (uint256 i; i < positions.length; ++i) {
            proof[positions[i]] ^= 0x01;
            vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
            registry.verifyFor(3, index, key, pvh, proof);
            proof[positions[i]] ^= 0x01;
        }
        // User data can neither replace nor extend the internal suffix.
        bytes memory extended = bytes.concat(proof, bytes32(0));
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(3, index, key, pvh, extended);
        assembly ("memory-safe") {
            mstore(proof, sub(mload(proof), 1))
        }
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(3, index, key, pvh, proof);
    }

    function test_all_routes_on_one_deployment() public {
        string memory json = vm.readFile("../../crates/stage-b-core-pcs/fixtures/registry.json");
        check("production", 0, vm.parseJsonBytes32(json, ".vk"));
        check("counter", 1, vm.parseJsonBytes32(json, ".counterVk"));
        string memory leanvm = vm.readFile("../../crates/stage-b-core-pcs/fixtures/leanvm.json");
        check("leanvm", 2, vm.parseJsonBytes32(leanvm, ".vk"));
    }
}

// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {ProgramChainRegistry as Registry} from "../src/ProgramChainRegistry.sol";
import {IProgramChainRegistry} from "../src/IProgramChainRegistry.sol";
import {StageBCorePcsDeploy} from "../src/generated/StageBCorePcsDeploy.sol";
import {STAGE_B_RVM_CORE_HASH} from "../src/generated/StageBRvmCoreHash.sol";

interface Vm {
    function readFile(string calldata) external view returns (string memory);
    function readFileBinary(string calldata) external view returns (bytes memory);
    function parseJsonBytes32(string calldata, string calldata) external pure returns (bytes32);
    function parseJsonBytes32Array(string calldata, string calldata) external pure returns (bytes32[] memory);
    function expectRevert(bytes4) external;
}

contract B1Test {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    Registry registry;

    function setUp() public {
        address core = address(StageBCorePcsDeploy.deploy());
        registry = new Registry(address(this), core, STAGE_B_RVM_CORE_HASH);
    }

    function check(string memory name, bytes32[] memory programs, bytes32 key) internal {
        bytes memory proof = vm.readFileBinary(string.concat("../../crates/stage-b-core-pcs/fixtures/", name, ".bin"));
        bytes memory statement =
            vm.readFileBinary(string.concat("../../crates/stage-b-rvm/fixtures/", name, ".statement"));
        require(proof.length < 40000 && statement.length == 65 && uint8(statement[0]) == 3);
        bytes32 v;
        bytes32 pvh;
        assembly ("memory-safe") {
            v := mload(add(statement, 33))
            pvh := mload(add(statement, 65))
        }
        uint32 index = registry.addChain(3, programs);
        require(v == registry.register(3, index, key), "chain");
        require(registry.verifyFor(3, index, key, pvh, proof), "proof");
        bytes32 wrong = key ^ bytes32(uint256(1));
        require(registry.register(3, index, wrong) != v);
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(3, index, wrong, pvh, proof);
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(3, index, key, pvh ^ bytes32(uint256(1)), proof);
        uint256[5] memory positions = [uint256(0), 32 + 3840, 32 + 5007, 32 + 5008, proof.length - 1];
        for (uint256 i; i < positions.length; ++i) {
            proof[positions[i]] ^= 0x01;
            vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
            registry.verifyFor(3, index, key, pvh, proof);
            proof[positions[i]] ^= 0x01;
        }
    }

    function test_production_and_counter_same_deployment() public {
        string memory json = vm.readFile("../stage-b-rvm/contracts/test/fixtures/registry.json");
        bytes32[] memory programs = new bytes32[](2);
        programs[0] = vm.parseJsonBytes32(json, ".adapter");
        programs[1] = vm.parseJsonBytes32(json, ".shrink");
        check("production", programs, vm.parseJsonBytes32(json, ".vk"));
        programs[0] = vm.parseJsonBytes32(json, ".counterAdapter");
        programs[1] = vm.parseJsonBytes32(json, ".counterShrink");
        check("counter", programs, vm.parseJsonBytes32(json, ".counterVk"));
    }

    function test_case_a() public {
        string memory json = vm.readFile("../../crates/stage-b-rvm/fixtures/case_a.json");
        bytes32[] memory programs = vm.parseJsonBytes32Array(json, ".programs");
        require(programs.length == 3);
        check("case_a", programs, vm.parseJsonBytes32(json, ".vk"));
    }
}

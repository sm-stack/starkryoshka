// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {ProgramChainRegistry as R} from "../src/ProgramChainRegistry.sol";
import {IProgramChainRegistry as I, IStageBRvmCore} from "../src/IProgramChainRegistry.sol";
import {StageBRvmCoreDeploy} from "../src/generated/StageBRvmCoreDeploy.sol";
import {STAGE_B_RVM_CORE_HASH, stageBRvmSatellites} from "../src/generated/StageBRvmCoreHash.sol";
import {Poseidon2Goldilocks as P2} from "../src/Poseidon2Goldilocks.sol";

interface Vm {
    function readFile(string calldata) external view returns (string memory);
    function parseJsonBytes32(string calldata, string calldata) external pure returns (bytes32);
    function parseJsonBytes32Array(string calldata, string calldata) external pure returns (bytes32[] memory);
    function etch(address, bytes calldata) external;
    function mockCall(address, bytes calldata, bytes calldata) external;
    function prank(address) external;
    function expectRevert(bytes4) external;
}

contract RegistryTest {
    event log_named_uint(string key, uint256 val);

    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant GOV = address(0xA11CE);
    uint8 constant LEAN = 3;

    string json;
    R registry;
    address core;

    function v(string memory key) internal view returns (bytes32) {
        return vm.parseJsonBytes32(json, string.concat(".", key));
    }

    function two() internal view returns (bytes32[] memory p) {
        p = new bytes32[](2);
        p[0] = v("adapter");
        p[1] = v("shrink");
    }

    function three() internal view returns (bytes32[] memory p) {
        p = new bytes32[](3);
        p[0] = v("adapter");
        p[1] = v("shrink");
        p[2] = v("third");
    }

    function setUp() public {
        json = vm.readFile("contracts/test/fixtures/registry.json");
        core = address(StageBRvmCoreDeploy.deploy());
        registry = new R(GOV, core, STAGE_B_RVM_CORE_HASH);
    }

    function test_step_and_chains_match_rust() public view {
        require(P2.step(v("adapter"), v("vk")) == v("step"), "step");
        require(registry.chainVkey(two(), v("vk")) == v("v2"), "depth 2");
        require(registry.chainVkey(three(), v("vk")) == v("v3"), "depth 3");
        require(registry.chainVkey(two(), v("small")) == v("vSmall"), "small");
        require(registry.chainVkey(two(), v("alias")) == v("vSmall"), "alias");
        require(P2.canonical(v("alias")) == v("small"), "canonical alias");
        require(P2.canonical(v("top")) == v("topCanonical"), "canonical top");
        require(registry.chainVkey(two(), v("top")) == v("vTop"), "top");
    }

    function test_register_and_lookup_depth_2_and_3() public {
        vm.prank(GOV);
        require(registry.addChain(LEAN, two()) == 0, "index 0");
        vm.prank(GOV);
        require(registry.addChain(LEAN, three()) == 1, "index 1");
        require(registry.register(LEAN, 0, v("vk")) == v("v2"), "V2");
        require(registry.register(LEAN, 1, v("vk")) == v("v3"), "V3");
        I.Entry memory e = registry.lookup(LEAN, v("v2"));
        require(e.chain == 0 && e.vkey == v("vk") && e.zkvm == LEAN, "entry 2");
        e = registry.lookup(LEAN, v("v3"));
        require(e.chain == 1 && e.vkey == v("vk"), "entry 3");
        vm.expectRevert(I.Unregistered.selector);
        registry.lookup(0, v("v2"));
        require(registry.keyOf(LEAN, 0, v("vk")) == v("v2"), "reverse 2");
        require(registry.keyOf(LEAN, 1, v("vk")) == v("v3"), "reverse 3");
        require(registry.keyOf(LEAN, 1, v("small")) == bytes32(0), "reverse none");
        vm.expectRevert(I.Unregistered.selector);
        registry.lookup(LEAN, v("vk"));
    }

    function test_alias_front_run_stores_the_canonical_key() public {
        vm.prank(GOV);
        registry.addChain(LEAN, two());
        // The attacker registers the aliased key (lane 2 = p + 7) first.
        require(registry.register(LEAN, 0, v("alias")) == v("vSmall"), "V of alias");
        // The honest registration finds the same entry and succeeds idempotently.
        require(registry.register(LEAN, 0, v("small")) == v("vSmall"), "idempotent");
        require(registry.keyOf(LEAN, 0, v("alias")) == v("vSmall"), "reverse by alias");
        I.Entry memory e = registry.lookup(LEAN, v("vSmall"));
        require(e.vkey == v("small"), "canonical entry");
        // Field-boundary lanes are stored reduced.
        require(registry.register(LEAN, 0, v("top")) == v("vTop"), "V of top");
        require(registry.lookup(LEAN, v("vTop")).vkey == v("topCanonical"), "top entry");
    }

    function test_chains_are_governed_and_append_only() public {
        vm.expectRevert(I.NotGovernance.selector);
        registry.addChain(LEAN, two());
        vm.prank(GOV);
        vm.expectRevert(I.ChainLength.selector);
        registry.addChain(LEAN, new bytes32[](0));
        vm.prank(GOV);
        vm.expectRevert(I.ChainLength.selector);
        registry.addChain(LEAN, new bytes32[](9));
        bytes32[] memory bad = two();
        bad[1] = v("alias");
        vm.prank(GOV);
        vm.expectRevert(I.NonCanonicalProgram.selector);
        registry.addChain(LEAN, bad);
        vm.prank(GOV);
        registry.addChain(LEAN, two());
        vm.prank(GOV);
        vm.expectRevert(I.DuplicateChain.selector);
        registry.addChain(LEAN, two());
        // No chain is a proper suffix of another of the same zkVM, either way.
        bytes32[] memory tail = new bytes32[](1);
        tail[0] = v("shrink");
        vm.prank(GOV);
        vm.expectRevert(I.SuffixChain.selector);
        registry.addChain(LEAN, tail);
        bytes32[] memory longer = new bytes32[](3);
        longer[0] = v("third");
        longer[1] = v("adapter");
        longer[2] = v("shrink");
        vm.prank(GOV);
        vm.expectRevert(I.SuffixChain.selector);
        registry.addChain(LEAN, longer);
        // Another zkVM may use the same programs.
        vm.prank(GOV);
        require(registry.addChain(0, two()) == 0, "zkvm 0");
        vm.expectRevert(I.UnknownChain.selector);
        registry.register(LEAN, 1, v("vk"));
        require(registry.chainCount(LEAN) == 1, "count");
    }

    function test_verify_binds_statement_length_and_registry() public {
        vm.prank(GOV);
        registry.addChain(LEAN, two());
        bytes32 pvh = bytes32(uint256(7));
        bytes memory accepted = abi.encodePacked(uint256(LEAN), v("v2"), pvh, new bytes(39_999));
        vm.mockCall(core, abi.encodeCall(IStageBRvmCore.verify, (accepted)), abi.encode(uint256(1)));
        vm.expectRevert(I.Unregistered.selector);
        registry.verify(LEAN, v("v2"), pvh, new bytes(39_999));
        registry.register(LEAN, 0, v("vk"));
        (uint32 c, bytes32 key) = registry.verify(LEAN, v("v2"), pvh, new bytes(39_999));
        require(c == 0 && key == v("vk"), "verified");
        vm.expectRevert(I.ProofTooLarge.selector);
        registry.verify(LEAN, v("v2"), pvh, new bytes(40_000));
        vm.expectRevert(I.InvalidProof.selector);
        registry.verify(LEAN, v("v2"), bytes32(uint256(8)), new bytes(100));
        // Entries are per zkVM.
        vm.expectRevert(I.Unregistered.selector);
        registry.verify(0, v("v2"), pvh, new bytes(100));
        // verifyFor pins (zkvm, chain, vkey) and derives V.
        require(registry.verifyFor(LEAN, 0, v("vk"), pvh, new bytes(39_999)), "verifyFor");
        vm.expectRevert(I.Unregistered.selector);
        registry.verifyFor(LEAN, 1, v("vk"), pvh, new bytes(100));
        vm.expectRevert(I.Unregistered.selector);
        registry.verifyFor(0, 0, v("vk"), pvh, new bytes(100));
        vm.expectRevert(I.ProofTooLarge.selector);
        registry.verifyFor(LEAN, 0, v("vk"), pvh, new bytes(40_000));
        vm.expectRevert(I.InvalidProof.selector);
        registry.verifyFor(LEAN, 0, v("vk"), bytes32(uint256(8)), new bytes(100));
    }

    /// Two zkVMs that share a chain register the same key without locking each other out.
    function test_entries_are_per_zkvm() public {
        vm.prank(GOV);
        registry.addChain(LEAN, two());
        vm.prank(GOV);
        registry.addChain(0, two());
        require(registry.register(LEAN, 0, v("vk")) == v("v2"), "lean");
        require(registry.register(0, 0, v("vk")) == v("v2"), "zisk");
        require(registry.lookup(LEAN, v("v2")).zkvm == LEAN, "lean entry");
        require(registry.lookup(0, v("v2")).zkvm == 0, "zisk entry");
        require(registry.keyOf(0, 0, v("vk")) == v("v2"), "zisk reverse");
    }

    /// 256 random steps exported from Rust, including keys with aliased lanes.
    function test_random_steps_match_rust() public view {
        bytes32[] memory programs = vm.parseJsonBytes32Array(json, ".stepPrograms");
        bytes32[] memory keys = vm.parseJsonBytes32Array(json, ".stepKeys");
        bytes32[] memory outputs = vm.parseJsonBytes32Array(json, ".stepOutputs");
        require(programs.length == 256 && keys.length == 256 && outputs.length == 256, "count");
        for (uint256 i = 0; i < 256; ++i) {
            require(P2.step(programs[i], keys[i]) == outputs[i], "step");
        }
    }

    function test_constructor_checks_the_core() public {
        vm.expectRevert(I.InvalidConfiguration.selector);
        new R(GOV, address(0xBEEF), bytes32(0));
        vm.expectRevert(I.InvalidConfiguration.selector);
        new R(GOV, core, bytes32(0));
        vm.expectRevert(I.InvalidConfiguration.selector);
        new R(address(0), core, STAGE_B_RVM_CORE_HASH);
    }

    function test_constructor_refuses_main_without_satellites() public {
        address main = address(0xBEEF);
        vm.etch(main, core.code);
        require(main.codehash == STAGE_B_RVM_CORE_HASH, "exact Main runtime");
        address[] memory satellites = stageBRvmSatellites();
        for (uint256 i = 0; i < satellites.length; ++i) {
            vm.etch(satellites[i], "");
            require(satellites[i].code.length == 0, "satellite absent");
        }
        vm.expectRevert(I.InvalidConfiguration.selector);
        new R(GOV, main, STAGE_B_RVM_CORE_HASH);
    }

    /// An alias of any key has the canonical key's chain key.
    function testFuzz_alias_has_the_same_chain_key(uint256 lanes, uint8 which) public view {
        bytes32 key = P2.canonical(bytes32(lanes));
        uint256 i = which % 4;
        uint256 lane = uint64(uint256(key) >> (192 - 64 * i));
        if (lane >= 2 ** 32 - 1) return; // no alias below 2^64
        bytes32 aliased = bytes32(uint256(key) + ((P2.P) << (192 - 64 * i)));
        require(P2.canonical(aliased) == key, "canonical");
        require(P2.step(v("adapter"), aliased) == P2.step(v("adapter"), key), "step");
    }

    function test_gas() public {
        bytes32 a = v("adapter");
        bytes32 k = v("vk");
        uint256 g = gasleft();
        P2.step(a, k);
        emit log_named_uint("step (2 permutations)", g - gasleft());
        vm.prank(GOV);
        registry.addChain(LEAN, two());
        vm.prank(GOV);
        registry.addChain(LEAN, three());
        g = gasleft();
        registry.register(LEAN, 0, k);
        emit log_named_uint("register depth 2", g - gasleft());
        g = gasleft();
        registry.register(LEAN, 1, k);
        emit log_named_uint("register depth 3", g - gasleft());
        bytes32 v2 = v("v2");
        g = gasleft();
        registry.lookup(LEAN, v2);
        emit log_named_uint("lookup", g - gasleft());
    }
}

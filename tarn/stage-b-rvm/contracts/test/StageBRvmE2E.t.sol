// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {ProgramChainRegistry as R} from "../src/ProgramChainRegistry.sol";
import {IProgramChainRegistry as I} from "../src/IProgramChainRegistry.sol";
import {StageBRvmCoreDeploy} from "../src/generated/StageBRvmCoreDeploy.sol";
import {STAGE_B_RVM_CORE_HASH, stageBRvmCoreReady, stageBRvmSatellites} from "../src/generated/StageBRvmCoreHash.sol";

interface Vm {
    function readFile(string calldata) external view returns (string memory);
    function readFileBinary(string calldata) external view returns (bytes memory);
    function parseJsonBytes32(string calldata, string calldata) external pure returns (bytes32);
    function parseJsonBytes32Array(string calldata, string calldata) external pure returns (bytes32[] memory);
    function parseJsonUintArray(string calldata, string calldata) external pure returns (uint256[] memory);
    function parseJsonBytesArray(string calldata, string calldata) external pure returns (bytes[] memory);
    function parseJsonStringArray(string calldata, string calldata) external pure returns (string[] memory);
    function prank(address) external;
    function cool(address) external;
    function expectRevert(bytes4) external;
}

/// @notice The Tarn Stage B RVM core behind the registry on the two production fixtures, and the
/// mutation vectors of `crates/stage-b-rvm` (`mutation_vectors_for_the_l1_parity`), which Rust and the
/// Lean harness reject as well.
contract StageBRvmE2ETest {
    event log_named_uint(string key, uint256 val);

    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant GOV = address(0xA11CE);
    uint8 constant LEAN = 3;
    uint256 constant LIMIT = 2 ** 24;

    string json;
    address core;
    R registry;
    bytes[2] proofs;
    bytes32[2] vkeys;
    bytes32[2] hashes;
    uint256 deployGas;

    function v(string memory key) internal view returns (bytes32) {
        return vm.parseJsonBytes32(json, string.concat(".", key));
    }

    function chainOf(string memory a, string memory b, string memory c) internal view returns (bytes32[] memory p) {
        p = new bytes32[](bytes(c).length == 0 ? 2 : 3);
        p[0] = v(a);
        p[1] = v(b);
        if (p.length == 3) p[2] = v(c);
    }

    function setUp() public {
        json = vm.readFile("contracts/test/fixtures/registry.json");
        string[2] memory names = ["production", "counter"];
        for (uint256 f = 0; f < 2; ++f) {
            string memory base = string.concat("../../crates/stage-b-rvm/fixtures/", names[f]);
            proofs[f] = vm.readFileBinary(string.concat(base, ".bin"));
            bytes memory s = vm.readFileBinary(string.concat(base, ".statement"));
            require(s.length == 65 && uint8(s[0]) == LEAN, "statement");
            bytes32 vk;
            bytes32 h;
            assembly ("memory-safe") {
                vk := mload(add(s, 33))
                h := mload(add(s, 65))
            }
            vkeys[f] = vk;
            hashes[f] = h;
        }
        require(!stageBRvmCoreReady(address(0)), "nothing deployed");
        uint256 g = gasleft();
        core = address(StageBRvmCoreDeploy.deploy());
        deployGas = g - gasleft();
        require(stageBRvmCoreReady(core) && core.codehash == STAGE_B_RVM_CORE_HASH, "pinned bundle");
        require(core.code.length <= 24576, "main size");
        address[] memory sats = stageBRvmSatellites();
        for (uint256 i = 0; i < sats.length; ++i) {
            require(sats[i].code.length > 0 && sats[i].code.length <= 24576, "satellite size");
        }
        registry = new R(GOV, core, STAGE_B_RVM_CORE_HASH);
        vm.prank(GOV);
        require(registry.addChain(LEAN, chainOf("adapter", "shrink", "")) == 0, "generic");
        vm.prank(GOV);
        require(registry.addChain(LEAN, chainOf("adapter", "shrink", "third")) == 1, "depth 3");
        vm.prank(GOV);
        require(registry.addChain(LEAN, chainOf("counterAdapter", "counterShrink", "")) == 2, "counter");
    }

    /// Make every contract cold but the registry, the target of the transaction, whose storage is
    /// cold: the access costs of a fresh transaction.
    function fresh() internal {
        address[] memory sats = stageBRvmSatellites();
        for (uint256 i = 0; i < sats.length; ++i) {
            vm.cool(sats[i]);
        }
        vm.cool(core);
        vm.cool(address(registry));
        require(address(registry).code.length > 0, "registry");
    }

    /// The registration of `key` in chain `index`, as a fresh call: its V and its execution gas.
    function register(uint32 index, bytes32 key) internal returns (bytes32 vkey, uint256 used) {
        fresh();
        uint256 g = gasleft();
        vkey = registry.register(LEAN, index, key);
        used = g - gasleft();
    }

    function registerAll() internal returns (uint256 depth2, uint256 depth3) {
        (bytes32 key, bytes32 third, bytes32 counter) = (v("vk"), v("v3"), v("counterVk"));
        bytes32 got;
        (got, depth2) = register(0, key);
        require(got == vkeys[0], "production V");
        (got, depth3) = register(1, key);
        require(got == third, "depth 3 V");
        (got,) = register(2, counter);
        require(got == vkeys[1], "counter V");
    }

    function test_registration_gas() public {
        (uint256 depth2, uint256 depth3) = registerAll();
        emit log_named_uint("register depth 2 (execution gas)", depth2);
        emit log_named_uint("register depth 3 (execution gas)", depth3);
    }

    /// The gas of creating every contract of the core, without the intrinsic gas of a transaction.
    function test_deployment_gas() public {
        address[] memory sats = stageBRvmSatellites();
        emit log_named_uint("main runtime bytes", core.code.length);
        uint256 total = core.code.length;
        for (uint256 i = 0; i < sats.length; ++i) {
            emit log_named_uint("satellite runtime bytes", sats[i].code.length);
            total += sats[i].code.length;
        }
        emit log_named_uint("contracts", sats.length + 1);
        emit log_named_uint("runtime bytes", total);
        emit log_named_uint("deployment gas", deployGas);
    }

    /// The calldata of an L1 transaction to `registry.verify` and its EIP-2028 tokens.
    function tokens(bytes memory data) internal pure returns (uint256 zeros, uint256 nonzeros) {
        for (uint256 i = 0; i < data.length; ++i) {
            if (data[i] == 0) ++zeros;
            else ++nonzeros;
        }
    }

    function report(uint256 f, uint256 execution) internal {
        bytes memory data = abi.encodeCall(R.verify, (LEAN, vkeys[f], hashes[f], proofs[f]));
        (uint256 zeros, uint256 nonzeros) = tokens(data);
        uint256 t = zeros + 4 * nonzeros;
        uint256 standard = 21000 + 4 * t + execution;
        uint256 floor = 21000 + 10 * t;
        uint256 total = standard > floor ? standard : floor;
        emit log_named_uint("proof bytes", proofs[f].length);
        emit log_named_uint("calldata bytes", data.length);
        emit log_named_uint("calldata gas (EIP-2028)", 4 * t);
        emit log_named_uint("EIP-7623 floor", floor);
        emit log_named_uint("execution gas (registry.verify)", execution);
        emit log_named_uint("transaction gas", total);
        emit log_named_uint("margin to 2^24", LIMIT - total);
        require(total < LIMIT, "over the transaction gas limit");
    }

    function check(uint256 f) internal {
        registerAll();
        // Call data built before the gas is read: the proof is in this contract's storage.
        bytes memory proof = proofs[f];
        bytes memory call = abi.encodeCall(R.verify, (LEAN, vkeys[f], hashes[f], proof));
        fresh();
        uint256 g = gasleft();
        (bool ok, bytes memory ret) = address(registry).staticcall{gas: LIMIT}(call);
        uint256 used = g - gasleft();
        require(ok, "registry accepts");
        (uint32 index, bytes32 key) = abi.decode(ret, (uint32, bytes32));
        require(index == (f == 0 ? 0 : 2) && key == (f == 0 ? v("vk") : v("counterVk")), "entry");
        report(f, used);
        require(registry.verifyFor{gas: LIMIT}(LEAN, index, key, hashes[f], proof), "verifyFor");
        // The core alone, as the registry calls it.
        call = abi.encodeWithSelector(0x8e760afe, abi.encodePacked(uint256(LEAN), vkeys[f], hashes[f], proof));
        fresh();
        g = gasleft();
        (ok, ret) = core.staticcall{gas: LIMIT}(call);
        emit log_named_uint("core gas", g - gasleft());
        require(ok && ret.length == 32 && abi.decode(ret, (uint256)) == 1, "core accepts");
    }

    function test_production_through_the_registry() public {
        check(0);
    }

    function test_counter_through_the_registry() public {
        check(1);
    }

    /// The real Case A chain includes the n24 bridge between the dedicated
    /// n26 program and the generic n20 shrink. Warm only the transaction target.
    function test_case_a_verifyFor_cold_osaka() public {
        string memory base = "../../crates/stage-b-rvm/fixtures/case_a";
        string memory params = vm.readFile(string.concat(base, ".json"));
        bytes memory proof = vm.readFileBinary(string.concat(base, ".bin"));
        require(proof.length < 40_000, "Case A proof too long");
        bytes32[] memory programs = vm.parseJsonBytes32Array(params, ".programs");
        require(programs.length == 3, "Case A depth");
        bytes32 key = vm.parseJsonBytes32(params, ".vk");
        bytes32 h = vm.parseJsonBytes32(params, ".pvh");
        vm.prank(GOV);
        uint32 index = registry.addChain(LEAN, programs);
        bytes32 registered = registry.register(LEAN, index, key);
        require(registered == vm.parseJsonBytes32(params, ".v"), "Case A chain key");

        bytes memory call = abi.encodeCall(R.verifyFor, (LEAN, index, key, h, proof));
        fresh();
        uint256 g = gasleft();
        (bool ok, bytes memory ret) = address(registry).staticcall{gas: 7_000_000}(call);
        uint256 used = g - gasleft();
        require(ok && abi.decode(ret, (bool)), "Case A verifyFor");
        (uint256 zeros, uint256 nonzeros) = tokens(call);
        uint256 t = zeros + 4 * nonzeros;
        uint256 normal = 21_000 + 4 * t + used;
        uint256 floor = 21_000 + 10 * t;
        uint256 total = normal > floor ? normal : floor;
        emit log_named_uint("Case A final proof bytes", proof.length);
        emit log_named_uint("Case A cold verifyFor execution gas", used);
        emit log_named_uint("Case A Osaka transaction gas", total);
        require(total <= 7_000_000, "Case A gas cap");

        // Give both wrong lookups real registry entries. The core must
        // still refuse a well-formed proof bound to another statement.
        bytes32 wrong = key ^ bytes32(uint256(1));
        registry.register(LEAN, index, wrong);
        registry.register(LEAN, 1, key);
        vm.expectRevert(I.InvalidProof.selector);
        registry.verifyFor(LEAN, index, wrong, h, proof);
        vm.expectRevert(I.InvalidProof.selector);
        registry.verifyFor(LEAN, index, key, h ^ bytes32(uint256(1)), proof);
        vm.expectRevert(I.InvalidProof.selector);
        registry.verifyFor(LEAN, 1, key, h, proof);
    }

    function test_a_changed_statement_is_refused() public {
        registerAll();
        bytes32 h = hashes[0] ^ bytes32(uint256(1));
        vm.expectRevert(I.InvalidProof.selector);
        registry.verify{gas: LIMIT}(LEAN, vkeys[0], h, proofs[0]);
        // The counter proof does not verify the production statement.
        vm.expectRevert(I.InvalidProof.selector);
        registry.verify{gas: LIMIT}(LEAN, vkeys[0], hashes[0], proofs[1]);
        vm.expectRevert(I.InvalidProof.selector);
        registry.verifyFor{gas: LIMIT}(LEAN, 2, v("counterVk"), hashes[0], proofs[1]);
    }

    struct Cases {
        string[] names;
        uint256[] fixture;
        bytes32[] zkvm;
        uint256[] at;
        bytes[] put;
        uint256[] len;
    }

    /// Case `c` as a proof: the fixture cut or zero-extended to `len`, with `put` written at `at`.
    function mutated(Cases memory m, uint256 c) internal view returns (bytes memory proof) {
        bytes memory base = proofs[m.fixture[c]];
        proof = new bytes(m.len[c]);
        for (uint256 i = 0; i < proof.length && i < base.length; ++i) {
            proof[i] = base[i];
        }
        for (uint256 i = 0; i < m.put[c].length; ++i) {
            proof[m.at[c] + i] = m.put[c][i];
        }
    }

    /// Every mutation is refused by the core called directly, and by the registry when it can
    /// carry the case (a zkVM byte). Shard `shard` runs every fourth case.
    function mutations(uint256 shard) internal {
        registerAll();
        string memory text = vm.readFile("contracts/test/fixtures/mutations.json");
        Cases memory m;
        m.names = vm.parseJsonStringArray(text, ".names");
        m.fixture = vm.parseJsonUintArray(text, ".fixtures");
        m.zkvm = vm.parseJsonBytes32Array(text, ".zkvm");
        m.at = vm.parseJsonUintArray(text, ".at");
        m.put = vm.parseJsonBytesArray(text, ".put");
        m.len = vm.parseJsonUintArray(text, ".len");
        require(m.names.length == 104, "cases");
        uint256 refused;
        for (uint256 c = shard; c < m.names.length; c += 4) {
            bytes memory proof = mutated(m, c);
            bytes32 vk = vkeys[m.fixture[c]];
            bytes32 h = hashes[m.fixture[c]];
            bytes memory input = abi.encodePacked(m.zkvm[c], vk, h, proof);
            input = abi.encodeWithSelector(0x8e760afe, input);
            uint256 g = gasleft();
            (bool ok,) = core.staticcall{gas: LIMIT}(input);
            g -= gasleft();
            require(!ok, string.concat("core accepts ", m.names[c]));
            // A revert, not an exhausted call.
            require(g < LIMIT * 9 / 10, string.concat("out of gas ", m.names[c]));
            if (uint256(m.zkvm[c]) < 256) {
                try registry.verify{gas: LIMIT}(uint8(uint256(m.zkvm[c])), vk, h, proof) returns (uint32, bytes32) {
                    revert(string.concat("registry accepts ", m.names[c]));
                } catch {}
            }
            ++refused;
        }
        emit log_named_uint("mutations refused", refused);
        // The shard's setup is sound: the unchanged fixtures still pass.
        registry.verify{gas: LIMIT}(LEAN, vkeys[shard % 2], hashes[shard % 2], proofs[shard % 2]);
    }

    function test_mutations_are_refused_0() public {
        mutations(0);
    }

    function test_mutations_are_refused_1() public {
        mutations(1);
    }

    function test_mutations_are_refused_2() public {
        mutations(2);
    }

    function test_mutations_are_refused_3() public {
        mutations(3);
    }
}

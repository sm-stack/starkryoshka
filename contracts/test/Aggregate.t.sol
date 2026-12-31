// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {AggregatePublic} from "../contracts/src/AggregatePublic.sol";
import {IProgramChainRegistry} from "../contracts/src/IProgramChainRegistry.sol";
import {Poseidon2Goldilocks} from "../contracts/src/Poseidon2Goldilocks.sol";
import {ProgramChainRegistry} from "../contracts/src/ProgramChainRegistry.sol";
import {IStarkryoshkaVerifier} from "../src/IStarkryoshkaVerifier.sol";
import {StarkryoshkaAggregateApp} from "../src/StarkryoshkaAggregateApp.sol";
import {OsakaDeployment, vm} from "./OsakaDeployment.sol";

/// @notice Accepts every allowed statement once.
contract DemoBatchApp is StarkryoshkaAggregateApp {
    address public immutable owner = msg.sender;
    /// Keyed by the canonical hash, since other encodings of a hash have the same proof.
    mapping(bytes32 => bool) public consumed;

    error NotOwner();
    error Consumed();

    constructor(IStarkryoshkaVerifier verifier_, uint32 chainIndex_) StarkryoshkaAggregateApp(verifier_, chainIndex_) {}

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner();
        _;
    }

    function allow(uint8 vmId, bytes32[] calldata programs, bytes32 vkey) external onlyOwner returns (bytes32) {
        return _allowLeaf(vmId, programs, vkey);
    }

    function revoke(uint8 vmId, bytes32 chainKey) external onlyOwner {
        _revokeLeaf(vmId, chainKey);
    }

    function settle(AggregatePublic.Leaf[] calldata leaves, bytes calldata proof) external {
        for (uint256 i; i < leaves.length; ++i) {
            bytes32 id = Poseidon2Goldilocks.canonical(leaves[i].publicValuesHash);
            if (consumed[id]) revert Consumed();
            consumed[id] = true;
        }
        _verifyAggregate(leaves, proof);
    }

    /// The checks of `settle` without its state.
    function check(AggregatePublic.Leaf[] calldata leaves, bytes calldata proof) external view {
        _verifyAggregate(leaves, proof);
    }
}

contract AggregateTest is OsakaDeployment {
    uint8 constant AGGREGATE = 4;

    ProgramChainRegistry registry;
    DemoBatchApp app;
    string info;
    bytes proof;
    uint32 index;
    bytes32 innerKey;
    bytes32 chainKey;
    bytes32 aggPvh;

    function setUp() public {
        registry = deployRegistry();
        info = vm.readFile(string.concat(CORE, "aggregate.json"));
        proof = vm.readFileBinary(string.concat(CORE, "vmless/aggregate.bin"));
        require(proof.length == 39168, "proof length");

        // An unrelated chain first, so that the aggregate has an index other than the default.
        registry.addChain(AGGREGATE, chain("leanvm.json", ".programs"));
        index = registry.addChain(AGGREGATE, chain("aggregate.json", ".programs"));
        require(index == 1, "index");
        innerKey = vm.parseJsonBytes32(info, ".vk");
        require(innerKey == AggregatePublic.AGGREGATE_VKEY, "inner key");
        chainKey = registry.register(AGGREGATE, index, innerKey);
        require(chainKey == vm.parseJsonBytes32(info, ".v"), "chain key");
        aggPvh = vm.parseJsonBytes32(info, ".pvh");

        app = new DemoBatchApp(IStarkryoshkaVerifier(address(registry)), index);
        AggregatePublic.Leaf[] memory leaves = batch();
        for (uint256 i; i < leaves.length; ++i) {
            bytes32[] memory programs = leafPrograms(i);
            bytes32 key = app.allow(leaves[i].vmId, programs, leafVkey(i));
            require(key == leaves[i].chainKey && app.leafAllowed(leaves[i].vmId, key), "allowed key");
            require(programs[2] == AggregatePublic.AGG_SHRINK_PROGRAM, "leaf shrink program");
        }
    }

    function chain(string memory file, string memory path) private view returns (bytes32[] memory) {
        return vm.parseJsonBytes32Array(vm.readFile(string.concat(CORE, file)), path);
    }

    function field(uint256 i, string memory name) private pure returns (string memory) {
        return string.concat(".leaves[", string(abi.encodePacked(uint8(48 + i))), "].", name);
    }

    function leafPrograms(uint256 i) private view returns (bytes32[] memory) {
        return vm.parseJsonBytes32Array(info, field(i, "programs"));
    }

    function leafVkey(uint256 i) private view returns (bytes32) {
        return vm.parseJsonBytes32(info, field(i, "vk"));
    }

    function batch() private view returns (AggregatePublic.Leaf[] memory) {
        return batch(2);
    }

    /// The leaves of the fixture, from the programs and key of each child.
    function batch(uint256 count) private view returns (AggregatePublic.Leaf[] memory leaves) {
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

    function rejectHash(AggregatePublic.Leaf[] memory leaves, bytes4 reason, bytes4 appReason) private {
        vm.expectRevert(reason);
        this.hashBatch(leaves);
        vm.expectRevert(appReason);
        app.check(leaves, proof);
    }

    /// The registry rejects the frozen proof for this batch.
    function rejectProof(AggregatePublic.Leaf[] memory leaves) private {
        bytes32 hash = AggregatePublic.batchHash(leaves);
        require(hash != aggPvh, "unchanged hash");
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(AGGREGATE, index, innerKey, hash, proof);
    }

    function rejectBatch(AggregatePublic.Leaf[] memory leaves, bytes4 reason) private {
        rejectProof(leaves);
        vm.expectRevert(reason);
        app.check(leaves, proof);
    }

    /// Every vector of the Rust implementation, including its noncanonical encodings.
    function testRustVectors() public view {
        string memory json = vm.readFile(string.concat(CORE, "aggregate_public.json"));
        require(vm.parseJsonUint(json, ".zkvmId") == AggregatePublic.ZKVM_ID, "VM ID");
        require(vm.parseJsonBytes32(json, ".programVkey") == AggregatePublic.AGGREGATE_VKEY, "inner key");
        require(vm.parseJsonUint(json, ".leafTag") == AggregatePublic.LEAF_TAG, "leaf tag");

        string[] memory names = vm.parseJsonKeys(json, "$");
        uint256 vectors;
        uint256 rewritten;
        for (uint256 n; n < names.length; ++n) {
            bytes32 id = keccak256(bytes(names[n]));
            if (id == keccak256("zkvmId") || id == keccak256("programVkey") || id == keccak256("leafTag")) continue;
            ++vectors;
            string memory path = string.concat(".", names[n]);
            uint256[] memory ids = vm.parseJsonUintArray(json, string.concat(path, ".zkvmIds"));
            bytes32[] memory keys = vm.parseJsonBytes32Array(json, string.concat(path, ".chainVkeys"));
            bytes32[] memory hashes = vm.parseJsonBytes32Array(json, string.concat(path, ".publicValuesHashes"));
            require(ids.length == keys.length && ids.length == hashes.length, names[n]);

            AggregatePublic.Leaf[] memory leaves = new AggregatePublic.Leaf[](ids.length);
            bool canonical = true;
            for (uint256 i; i < ids.length; ++i) {
                leaves[i] = AggregatePublic.Leaf(uint8(ids[i]), keys[i], hashes[i]);
                canonical =
                    canonical && Poseidon2Goldilocks.isCanonical(keys[i]) && Poseidon2Goldilocks.isCanonical(hashes[i]);
            }
            bytes32 expected = vm.parseJsonBytes32(json, string.concat(path, ".hash"));
            require(AggregatePublic.batchHash(leaves) == expected, names[n]);
            if (canonical) continue;
            ++rewritten;
            for (uint256 i; i < ids.length; ++i) {
                leaves[i].chainKey = Poseidon2Goldilocks.canonical(keys[i]);
                leaves[i].publicValuesHash = Poseidon2Goldilocks.canonical(hashes[i]);
            }
            require(AggregatePublic.batchHash(leaves) == expected, names[n]);
        }
        require(vectors == 9 && rewritten == 2, "vector count");
    }

    /// The lanes of one leaf: key, VM ID, then hash, each reduced modulo `p`.
    function testLeafLanes() public view {
        uint256 p = Poseidon2Goldilocks.P;
        bytes32 key = bytes32((uint256(1) << 192) | (p << 128) | ((p + 7) << 64) | type(uint64).max);
        bytes32 pvh = bytes32((uint256(5) << 192) | (6 << 128) | ((p - 1) << 64) | (p + 1));
        uint256[9] memory lanes = this.hashLeaf(3, key, pvh);
        uint256[9] memory expected = [uint256(1), 0, 7, type(uint64).max - p, 3, 5, 6, p - 1, 1];
        for (uint256 i; i < 9; ++i) {
            require(lanes[i] == expected[i], "lane");
        }
    }

    function testAggregateVerifies() public {
        AggregatePublic.Leaf[] memory leaves = batch();
        require(AggregatePublic.batchHash(leaves) == aggPvh, "aggregate hash");
        bytes memory statement = vm.readFileBinary(string.concat(CORE, "aggregate.statement"));
        require(keccak256(statement) == keccak256(abi.encodePacked(AGGREGATE, chainKey, aggPvh)), "statement");

        require(registry.verifyFor(AGGREGATE, index, innerKey, aggPvh, proof), "verifyFor");
        (uint32 resolved, bytes32 vkey) = registry.verify(AGGREGATE, chainKey, aggPvh, proof);
        require(resolved == index && vkey == innerKey, "reverse lookup");

        app.settle(leaves, proof);
        require(app.consumed(leaves[0].publicValuesHash) && app.consumed(leaves[1].publicValuesHash), "consumed");
        vm.expectRevert(DemoBatchApp.Consumed.selector);
        app.settle(leaves, proof);
    }

    /// The registered inner key is the constant of the aggregate. Zero is another statement.
    function testRejectsOtherChainsAndKeys() public {
        require(registry.register(AGGREGATE, index, bytes32(0)) != chainKey, "zero key");
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(AGGREGATE, index, bytes32(0), aggPvh, proof);

        require(registry.register(AGGREGATE, 0, innerKey) != chainKey, "other chain");
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(AGGREGATE, 0, innerKey, aggPvh, proof);

        // The same chain under another VM ID has the same key and another statement.
        require(registry.addChain(3, chain("aggregate.json", ".programs")) == 0, "mirror index");
        require(registry.register(3, 0, innerKey) == chainKey, "mirror key");
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(3, 0, innerKey, aggPvh, proof);

        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(AGGREGATE, index, innerKey, aggPvh ^ bytes32(uint256(1)), proof);
        bytes memory single = vm.readFileBinary(string.concat(CORE, "vmless/leanvm.bin"));
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(AGGREGATE, index, innerKey, aggPvh, single);
    }

    function testRejectsWrongOrder() public {
        AggregatePublic.Leaf[] memory leaves = batch();
        (leaves[0], leaves[1]) = (leaves[1], leaves[0]);
        rejectBatch(leaves, IProgramChainRegistry.InvalidProof.selector);
        leaves[0] = leaves[1];
        rejectBatch(leaves, IProgramChainRegistry.InvalidProof.selector);
    }

    function testRejectsTamperedLeaves() public {
        bytes4 unknown = StarkryoshkaAggregateApp.LeafNotAllowed.selector;
        for (uint256 i; i < 2; ++i) {
            for (uint256 lane; lane < 4; ++lane) {
                bytes32 bit = bytes32(uint256(1) << (64 * lane));
                AggregatePublic.Leaf[] memory leaves = batch();
                leaves[i].publicValuesHash ^= bit;
                rejectBatch(leaves, IProgramChainRegistry.InvalidProof.selector);
                leaves = batch();
                leaves[i].chainKey ^= bit;
                rejectBatch(leaves, unknown);
            }
            for (uint8 vmId; vmId < 6; ++vmId) {
                if (vmId == 3 || vmId == AGGREGATE) continue;
                AggregatePublic.Leaf[] memory leaves = batch();
                leaves[i].vmId = vmId;
                rejectBatch(leaves, unknown);
            }
        }
    }

    function testRejectsNestedAggregates() public {
        bytes4 nested = AggregatePublic.NestedAggregate.selector;
        for (uint256 i; i < 2; ++i) {
            AggregatePublic.Leaf[] memory leaves = batch();
            leaves[i].vmId = AGGREGATE;
            rejectHash(leaves, nested, nested);
        }
        vm.expectRevert(nested);
        this.hashLeaf(AGGREGATE, chainKey, aggPvh);
        bytes32[] memory programs = leafPrograms(0);
        vm.expectRevert(nested);
        app.allow(AGGREGATE, programs, innerKey);
    }

    function testRejectsOtherBatchLengths() public {
        bytes4 unsupported = StarkryoshkaAggregateApp.UnsupportedBatchLength.selector;
        AggregatePublic.Leaf[] memory leaves = batch();
        for (uint256 count; count < 6; ++count) {
            if (count == 2 || count == 4) continue;
            AggregatePublic.Leaf[] memory other = new AggregatePublic.Leaf[](count);
            for (uint256 i; i < count; ++i) {
                other[i] = leaves[i % 2];
            }
            rejectHash(other, AggregatePublic.InvalidBatchLength.selector, unsupported);
        }
        // Four leaves have a hash. The registered program never proves it.
        AggregatePublic.Leaf[] memory four = new AggregatePublic.Leaf[](4);
        for (uint256 i; i < 4; ++i) {
            four[i] = leaves[i % 2];
        }
        rejectBatch(four, unsupported);
    }

    /// With the index of an aggregate of four the app accepts nothing. The registry verifies the proof and
    /// the allowlist takes all four leaves, since their last program does not show the work of the first
    /// proof. Only the batch length stands in the way.
    function testChainOfFourFailsClosed() public {
        bytes4 unsupported = StarkryoshkaAggregateApp.UnsupportedBatchLength.selector;
        AggregatePublic.Leaf[] memory two = batch();
        bytes memory proofOfTwo = proof;
        uint32 indexOfFour = registry.addChain(AGGREGATE, chain("aggregate4.json", ".programs"));
        registry.register(AGGREGATE, indexOfFour, innerKey);
        DemoBatchApp other = new DemoBatchApp(IStarkryoshkaVerifier(address(registry)), indexOfFour);
        for (uint256 i; i < 2; ++i) {
            other.allow(two[i].vmId, leafPrograms(i), leafVkey(i));
        }

        info = vm.readFile(string.concat(CORE, "aggregate4.json"));
        proof = vm.readFileBinary(string.concat(CORE, "vmless/aggregate4.bin"));
        AggregatePublic.Leaf[] memory four = batch(4);
        for (uint256 i; i < 4; ++i) {
            other.allow(four[i].vmId, leafPrograms(i), leafVkey(i));
            app.allow(four[i].vmId, leafPrograms(i), leafVkey(i));
            require(other.leafAllowed(four[i].vmId, four[i].chainKey), "allowed key");
        }
        bytes32 hash = AggregatePublic.batchHash(four);
        require(hash == vm.parseJsonBytes32(info, ".pvh"), "aggregate hash");
        require(registry.verifyFor(AGGREGATE, indexOfFour, innerKey, hash, proof), "verifyFor");

        vm.expectRevert(unsupported);
        other.check(four, proof);
        vm.expectRevert(unsupported);
        app.check(four, proof);

        // Two leaves pass the length, and no proof of this chain covers them.
        AggregatePublic.Leaf[] memory pair = batch(2);
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        other.check(pair, proof);
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        other.check(two, proofOfTwo);
        app.check(two, proofOfTwo);
    }

    /// A registered single chain is no leaf, whether it is offered as a leaf or for the allowlist.
    function testRejectsSingleChainKeys() public {
        string[2] memory names = ["leanvm.json", "gkr_keccak.json"];
        for (uint256 i; i < 2; ++i) {
            bytes32[] memory programs = chain(names[i], ".programs");
            bytes32 vkey = leafVkey(i);
            uint32 single = registry.addChain(3, programs);
            registry.register(3, single, vkey);
            bytes32 key = registry.keyOf(3, single, vkey);

            // Same client, key and public values. Only the bridge and its shrink program differ.
            AggregatePublic.Leaf[] memory leaves = batch();
            bytes32[] memory qualified = leafPrograms(i);
            require(programs[0] == qualified[0] && programs[1] == qualified[1], "shared programs");
            require(programs[2] != qualified[2] && key != leaves[i].chainKey, "single chain");
            leaves[i].chainKey = key;
            rejectBatch(leaves, StarkryoshkaAggregateApp.LeafNotAllowed.selector);

            vm.expectRevert(StarkryoshkaAggregateApp.BridgeNotQualified.selector);
            app.allow(3, programs, vkey);
            require(!app.leafAllowed(3, key), "allowlist");
        }
        bytes32[] memory short = new bytes32[](1);
        short[0] = AggregatePublic.AGG_SHRINK_PROGRAM;
        vm.expectRevert(StarkryoshkaAggregateApp.BridgeNotQualified.selector);
        app.allow(3, short, innerKey);
        vm.expectRevert(StarkryoshkaAggregateApp.BridgeNotQualified.selector);
        app.allow(3, new bytes32[](0), innerKey);
    }

    /// `value` in all 32 bytes.
    function word(bytes1 value) private pure returns (bytes32 out) {
        for (uint256 i; i < 32; ++i) {
            out |= bytes32(value) >> (8 * i);
        }
    }

    /// Programs of a leaf chain that ends in `last`.
    function programsTo(bytes32 last) private pure returns (bytes32[] memory programs) {
        programs = new bytes32[](3);
        (programs[0], programs[1], programs[2]) = (word(0x11), word(0x22), last);
    }

    /// A leaf with an N26 first proof next to one with N25. No fixture proves this batch, so its hash is
    /// the one of `leaf_shrink_programs_match_solidity` in `core/rvm`, and a mock stands for the proof.
    function testN26Leaf() public {
        bytes32 hash = 0x3783b8b31b20e0c2fa04faa4480325f15bdc51cd06c781f2e27c7ccc71a2bf9b;
        bytes32[2] memory last = [AggregatePublic.AGG_SHRINK_N26_PROGRAM, AggregatePublic.AGG_SHRINK_PROGRAM];
        AggregatePublic.Leaf[] memory leaves = new AggregatePublic.Leaf[](2);
        for (uint256 i; i < 2; ++i) {
            bytes32[] memory programs = programsTo(last[i]);
            bytes32 key = registry.chainVkey(programs, word(0x33));
            leaves[i] = AggregatePublic.Leaf(3, key, word(i == 0 ? bytes1(0x44) : bytes1(0x55)));
            vm.expectRevert(StarkryoshkaAggregateApp.LeafNotAllowed.selector);
            app.check(leaves, proof);
            require(app.allow(3, programs, word(0x33)) == key && app.leafAllowed(3, key), "allowed key");
        }
        require(leaves[0].chainKey != leaves[1].chainKey, "sizes share a key");
        require(AggregatePublic.batchHash(leaves) == hash, "N26 batch hash");
        rejectBatch(leaves, IProgramChainRegistry.InvalidProof.selector);

        // The mock accepts this one statement. All others still reach the registry.
        vm.mockCall(
            address(registry),
            abi.encodeCall(IStarkryoshkaVerifier.verifyFor, (AGGREGATE, index, innerKey, hash, proof)),
            abi.encode(true)
        );
        app.check(leaves, proof);
        app.settle(leaves, proof);
        (leaves[0], leaves[1]) = (leaves[1], leaves[0]);
        rejectBatch(leaves, IProgramChainRegistry.InvalidProof.selector);
        vm.clearMockedCalls();
    }

    /// The known programs verify bridges of VM ID 3. Under any other ID they qualify nothing.
    function testRejectsProgramsOfAnotherVm() public {
        bytes32[2] memory last = [AggregatePublic.AGG_SHRINK_PROGRAM, AggregatePublic.AGG_SHRINK_N26_PROGRAM];
        for (uint256 i; i < 2; ++i) {
            bytes32[] memory programs = programsTo(last[i]);
            bytes32 key = registry.chainVkey(programs, innerKey);
            for (uint256 vmId; vmId < 256; ++vmId) {
                if (vmId == 3) continue;
                vm.expectRevert(
                    vmId == AGGREGATE
                        ? AggregatePublic.NestedAggregate.selector
                        : StarkryoshkaAggregateApp.BridgeNotQualified.selector
                );
                app.allow(uint8(vmId), programs, innerKey);
                require(!app.leafAllowed(uint8(vmId), key), "allowlist");
            }
        }
    }

    /// Only an allowed leaf can be revoked, and only once.
    function testRejectsNoOpRevocations() public {
        AggregatePublic.Leaf[] memory leaves = batch();
        (uint8 vmId, bytes32 key) = (leaves[0].vmId, leaves[0].chainKey);
        bytes4 unknown = StarkryoshkaAggregateApp.LeafNotAllowed.selector;
        vm.expectRevert(unknown);
        app.revoke(vmId, key ^ bytes32(uint256(1)));
        vm.expectRevert(unknown);
        app.revoke(0, key);

        app.revoke(vmId, key);
        require(!app.leafAllowed(vmId, key) && app.leafAllowed(leaves[1].vmId, leaves[1].chainKey), "revoked");
        vm.expectRevert(unknown);
        app.revoke(vmId, key);
        vm.expectRevert(unknown);
        app.check(leaves, proof);
    }

    function testRevokedLeafAndFalseVerifier() public {
        AggregatePublic.Leaf[] memory leaves = batch();
        app.revoke(leaves[1].vmId, leaves[1].chainKey);
        vm.expectRevert(StarkryoshkaAggregateApp.LeafNotAllowed.selector);
        app.settle(leaves, proof);
        bytes32[] memory programs = leafPrograms(1);
        app.allow(leaves[1].vmId, programs, leafVkey(1));

        // The registry reverts on failure, so only a mocked verifier can return false.
        vm.mockCall(
            address(registry), abi.encodeWithSelector(IStarkryoshkaVerifier.verifyFor.selector), abi.encode(false)
        );
        vm.expectRevert(StarkryoshkaAggregateApp.ProofRejected.selector);
        app.settle(leaves, proof);
        vm.clearMockedCalls();
        app.settle(leaves, proof);

        vm.expectRevert(StarkryoshkaAggregateApp.InvalidVerifier.selector);
        new DemoBatchApp(IStarkryoshkaVerifier(address(0xE0A)), index);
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

    /// Every call is a cold transaction of its own. Foundry reports its gas without the intrinsic part.
    /// forge-config: default.isolate = true
    function testGas() public {
        AggregatePublic.Leaf[] memory leaves = batch();
        bytes memory wrapped = proof;
        emit log_named_uint("batchHash gas, two leaves", this.measureBatchHash(leaves));

        require(registry.verifyFor(AGGREGATE, index, innerKey, aggPvh, wrapped), "verifyFor");
        uint256 receipt = report(
            "registry.verifyFor",
            abi.encodeCall(IStarkryoshkaVerifier.verifyFor, (AGGREGATE, index, innerKey, aggPvh, wrapped))
        );
        require(receipt < 4600000, "verifyFor receipt");

        app.check(leaves, wrapped);
        report("allowlist, batchHash and verifyFor", abi.encodeCall(DemoBatchApp.check, (leaves, wrapped)));
    }

    function report(string memory name, bytes memory data) private returns (uint256 receipt) {
        uint256 execution = vm.lastCallGas().gasTotalUsed;
        receipt = execution + intrinsic(data);
        emit log_named_uint(string.concat(name, " execution gas"), execution);
        emit log_named_uint(string.concat(name, " receipt gas"), receipt);
    }
}

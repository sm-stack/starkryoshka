// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {AggregatePublic} from "../contracts/src/AggregatePublic.sol";
import {IProgramChainRegistry} from "../contracts/src/IProgramChainRegistry.sol";
import {Poseidon2Goldilocks} from "../contracts/src/Poseidon2Goldilocks.sol";
import {IStarkryoshkaVerifier} from "../src/IStarkryoshkaVerifier.sol";
import {StarkryoshkaAggregate4App} from "../src/StarkryoshkaAggregate4App.sol";
import {AggregateFixture} from "./AggregateFixture.sol";
import {vm} from "./OsakaDeployment.sol";

/// @notice Accepts every allowed statement once.
contract DemoBatch4App is StarkryoshkaAggregate4App {
    address public immutable owner = msg.sender;
    /// Keyed by the canonical hash, since other encodings of a hash have the same proof.
    mapping(bytes32 => bool) public consumed;
    /// Number of different statements accepted so far.
    uint256 public settled;

    error NotOwner();
    error Consumed();

    constructor(IStarkryoshkaVerifier verifier_, uint32 chainIndex_)
        StarkryoshkaAggregate4App(verifier_, chainIndex_)
    {}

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

    /// A batch may hold one statement several times, for instance to fill up its four places. It takes
    /// effect once. A statement of an earlier batch is a replay.
    function settle(AggregatePublic.Leaf[] calldata leaves, bytes calldata proof) external {
        bytes32[] memory ids = new bytes32[](leaves.length);
        for (uint256 i; i < ids.length; ++i) {
            ids[i] = Poseidon2Goldilocks.canonical(leaves[i].publicValuesHash);
            if (consumed[ids[i]]) revert Consumed();
        }
        for (uint256 i; i < ids.length; ++i) {
            if (consumed[ids[i]]) continue;
            consumed[ids[i]] = true;
            ++settled;
        }
        _verifyAggregate(leaves, proof);
    }

    /// The checks of `settle` without its state.
    function check(AggregatePublic.Leaf[] calldata leaves, bytes calldata proof) external view {
        _verifyAggregate(leaves, proof);
    }
}

/// @notice The fixture joins leanVM, gkr-keccak, gkr-keccak and leanVM. The chain of batches of two is
/// registered next to it, at index 0.
contract Aggregate4Test is AggregateFixture {
    bytes4 immutable INVALID_PROOF = IProgramChainRegistry.InvalidProof.selector;
    bytes4 immutable UNKNOWN_LEAF = StarkryoshkaAggregate4App.LeafNotAllowed.selector;
    bytes4 immutable UNSUPPORTED = StarkryoshkaAggregate4App.UnsupportedBatchLength.selector;

    DemoBatch4App app;

    function setUp() public {
        load("aggregate4", "aggregate.json", 39008);
        app = deployApp(index);
        AggregatePublic.Leaf[] memory leaves = batch();
        for (uint256 i; i < 4; ++i) {
            bytes32[] memory programs = leafPrograms(i);
            bytes32 key = app.allow(leaves[i].vmId, programs, leafVkey(i));
            require(key == leaves[i].chainKey && app.leafAllowed(leaves[i].vmId, key), "allowed key");
            require(programs[2] == AggregatePublic.AGG_SHRINK_PROGRAM, "leaf shrink program");
        }
    }

    function deployApp(uint32 chainIndex) private returns (DemoBatch4App) {
        return new DemoBatch4App(IStarkryoshkaVerifier(address(registry)), chainIndex);
    }

    function batch() private view returns (AggregatePublic.Leaf[] memory) {
        return batch(4);
    }

    /// The leaves of the pinned batch of two, whose gkr-keccak first proof has 16 bits of work.
    function weakPair() private returns (AggregatePublic.Leaf[] memory pair, bytes32[] memory programs, bytes32 vkey) {
        string memory four = info;
        info = vm.readFile(string.concat(CORE, "aggregate.json"));
        (pair, programs, vkey) = (batch(2), leafPrograms(1), leafVkey(1));
        info = four;
    }

    /// Neither the registry nor the app accepts the frozen proof for this batch.
    function rejectBatch(AggregatePublic.Leaf[] memory leaves, bytes4 reason) private {
        rejectProof(leaves);
        vm.expectRevert(reason);
        app.check(leaves, proof);
    }

    function same(AggregatePublic.Leaf memory a, AggregatePublic.Leaf memory b) private pure returns (bool) {
        return keccak256(abi.encode(a)) == keccak256(abi.encode(b));
    }

    /// Let the registry accept one statement that no fixture proves. All others still reach it.
    function mockProof(bytes32 hash) private {
        vm.mockCall(
            address(registry),
            abi.encodeCall(IStarkryoshkaVerifier.verifyFor, (AGGREGATE, index, innerKey, hash, proof)),
            abi.encode(true)
        );
    }

    function testAggregateVerifies() public {
        AggregatePublic.Leaf[] memory leaves = batch();
        require(AggregatePublic.batchHash(leaves) == aggPvh, "aggregate hash");
        bytes memory statement = vm.readFileBinary(string.concat(CORE, "aggregate4.statement"));
        require(keccak256(statement) == keccak256(abi.encodePacked(AGGREGATE, chainKey, aggPvh)), "statement");

        require(registry.verifyFor(AGGREGATE, index, innerKey, aggPvh, proof), "verifyFor");
        (uint32 resolved, bytes32 vkey) = registry.verify(AGGREGATE, chainKey, aggPvh, proof);
        require(resolved == index && vkey == innerKey, "reverse lookup");
        require(app.BATCH_LENGTH() == 4 && app.aggregateChainIndex() == index, "pins");

        // Two statements, each of them twice.
        app.check(leaves, proof);
        app.settle(leaves, proof);
        require(app.settled() == 2, "settled");
        for (uint256 i; i < 4; ++i) {
            require(app.consumed(leaves[i].publicValuesHash), "consumed");
        }
        vm.expectRevert(DemoBatch4App.Consumed.selector);
        app.settle(leaves, proof);
    }

    /// The registered inner key is the constant of the aggregate, and VM ID 4 is part of the statement.
    function testRejectsOtherChainsAndKeys() public {
        require(registry.register(AGGREGATE, index, bytes32(0)) != chainKey, "zero key");
        vm.expectRevert(INVALID_PROOF);
        registry.verifyFor(AGGREGATE, index, bytes32(0), aggPvh, proof);

        require(registry.addChain(3, chain("aggregate4.json", ".programs")) == 0, "mirror index");
        require(registry.register(3, 0, innerKey) == chainKey, "mirror key");
        vm.expectRevert(INVALID_PROOF);
        registry.verifyFor(3, 0, innerKey, aggPvh, proof);

        vm.expectRevert(INVALID_PROOF);
        registry.verifyFor(AGGREGATE, index, innerKey, aggPvh ^ bytes32(uint256(1)), proof);
    }

    /// Exchange any two leaves, or put one in the place of another. Only equal leaves can change places.
    function testRejectsWrongOrderAndDuplicates() public {
        uint256 unchanged;
        for (uint256 i; i < 4; ++i) {
            for (uint256 j; j < 4; ++j) {
                if (i == j) continue;
                AggregatePublic.Leaf[] memory leaves = batch();
                bool equal = same(leaves[i], leaves[j]);
                (leaves[i], leaves[j]) = (leaves[j], leaves[i]);
                if (equal) {
                    ++unchanged;
                    require(AggregatePublic.batchHash(leaves) == aggPvh, "equal leaves");
                    app.check(leaves, proof);
                    continue;
                }
                rejectBatch(leaves, INVALID_PROOF);
                leaves = batch();
                leaves[i] = leaves[j];
                rejectBatch(leaves, INVALID_PROOF);
            }
        }
        // The first and the last leaf are equal, and so are the two between them.
        require(unchanged == 4, "fixture order");

        // One leaf four times, and both pairs in the other order.
        AggregatePublic.Leaf[] memory pinned = batch();
        for (uint256 i; i < 2; ++i) {
            AggregatePublic.Leaf[] memory leaves = new AggregatePublic.Leaf[](4);
            (leaves[0], leaves[1], leaves[2], leaves[3]) = (pinned[i], pinned[i], pinned[i], pinned[i]);
            rejectBatch(leaves, INVALID_PROOF);
        }
        (pinned[0], pinned[1], pinned[2], pinned[3]) = (pinned[2], pinned[3], pinned[0], pinned[1]);
        rejectBatch(pinned, INVALID_PROOF);
    }

    function testRejectsTamperedLeaves() public {
        for (uint256 i; i < 4; ++i) {
            for (uint256 lane; lane < 4; ++lane) {
                bytes32 bit = bytes32(uint256(1) << (64 * lane));
                AggregatePublic.Leaf[] memory leaves = batch();
                leaves[i].publicValuesHash ^= bit;
                rejectBatch(leaves, INVALID_PROOF);
                leaves = batch();
                leaves[i].chainKey ^= bit;
                rejectBatch(leaves, UNKNOWN_LEAF);
            }
            for (uint8 vmId; vmId < 6; ++vmId) {
                if (vmId == 3 || vmId == AGGREGATE) continue;
                AggregatePublic.Leaf[] memory leaves = batch();
                leaves[i].vmId = vmId;
                rejectBatch(leaves, UNKNOWN_LEAF);
            }
        }
        // The proof itself.
        AggregatePublic.Leaf[] memory pinned = batch();
        proof[1000] ^= 0x01;
        vm.expectRevert(INVALID_PROOF);
        app.check(pinned, proof);
    }

    function testRejectsNestedAggregates() public {
        bytes4 nested = AggregatePublic.NestedAggregate.selector;
        for (uint256 i; i < 4; ++i) {
            AggregatePublic.Leaf[] memory leaves = batch();
            leaves[i].vmId = AGGREGATE;
            vm.expectRevert(nested);
            this.hashBatch(leaves);
            vm.expectRevert(nested);
            app.check(leaves, proof);
        }
        bytes32[] memory programs = leafPrograms(0);
        vm.expectRevert(nested);
        app.allow(AGGREGATE, programs, innerKey);
        // The programs of an aggregate do not pass under another ID either.
        programs = vm.parseJsonBytes32Array(info, ".programs");
        vm.expectRevert(StarkryoshkaAggregate4App.BridgeNotQualified.selector);
        app.allow(3, programs, innerKey);
    }

    function testRejectsOtherBatchLengths() public {
        AggregatePublic.Leaf[] memory leaves = batch();
        for (uint256 count; count < 7; ++count) {
            if (count == 4) continue;
            AggregatePublic.Leaf[] memory other = new AggregatePublic.Leaf[](count);
            for (uint256 i; i < count; ++i) {
                other[i] = leaves[i % 4];
            }
            if (count == 2 || count == 6) {
                // These have a hash. The registered program never proves it.
                rejectBatch(other, UNSUPPORTED);
                continue;
            }
            vm.expectRevert(AggregatePublic.InvalidBatchLength.selector);
            this.hashBatch(other);
            vm.expectRevert(UNSUPPORTED);
            app.check(other, proof);
        }
    }

    /// Batches of two and of four have their own chains, and neither proof passes for the other.
    function testBatchesOfTwoAreSeparate() public {
        bytes memory proofOfTwo = vm.readFileBinary(string.concat(CORE, "vmless/aggregate.bin"));
        (AggregatePublic.Leaf[] memory pair,,) = weakPair();
        bytes32 hash = AggregatePublic.batchHash(pair);
        require(registry.register(AGGREGATE, 0, innerKey) != chainKey, "one chain key");
        require(registry.verifyFor(AGGREGATE, 0, innerKey, hash, proofOfTwo), "batch of two");

        bytes32[2] memory hashes = [hash, aggPvh];
        for (uint256 i; i < 2; ++i) {
            vm.expectRevert(INVALID_PROOF);
            registry.verifyFor(AGGREGATE, index, innerKey, hashes[i], proofOfTwo);
            vm.expectRevert(INVALID_PROOF);
            registry.verifyFor(AGGREGATE, 0, innerKey, hashes[i], proof);
        }
        AggregatePublic.Leaf[] memory leaves = batch();
        vm.expectRevert(UNSUPPORTED);
        app.check(pair, proofOfTwo);
        vm.expectRevert(INVALID_PROOF);
        app.check(leaves, proofOfTwo);

        // With the index of the chain for two, the app accepts nothing.
        DemoBatch4App other = deployApp(0);
        for (uint256 i; i < 2; ++i) {
            other.allow(leaves[i].vmId, leafPrograms(i), leafVkey(i));
        }
        vm.expectRevert(INVALID_PROOF);
        other.check(leaves, proof);
        vm.expectRevert(UNSUPPORTED);
        other.check(pair, proofOfTwo);
    }

    /// The gkr-keccak leaf of the batch of two wraps the same statement of the same client, with 16 bits of
    /// work instead of 18. Its key differs and is not allowed. Its last program is the same.
    function testRejectsLeavesWithTooLittleWork() public {
        (AggregatePublic.Leaf[] memory pair, bytes32[] memory programs, bytes32 vkey) = weakPair();
        AggregatePublic.Leaf memory weak = pair[1];
        AggregatePublic.Leaf memory strong = batch()[1];
        require(weak.vmId == strong.vmId && weak.publicValuesHash == strong.publicValuesHash, "one statement");
        require(weak.chainKey != strong.chainKey && !app.leafAllowed(weak.vmId, weak.chainKey), "allowlist");
        for (uint256 i; i < 4; ++i) {
            AggregatePublic.Leaf[] memory leaves = batch();
            leaves[i] = weak;
            rejectBatch(leaves, UNKNOWN_LEAF);
        }

        // On-chain nothing tells the two apart, so an authority that skips `leaf_programs4` could allow the
        // weak one. This is why it has to compute the programs offline.
        bytes32[] memory admitted = leafPrograms(1);
        require(programs[0] != admitted[0] && programs[1] != admitted[1] && vkey != leafVkey(1), "work");
        require(programs[2] == admitted[2], "last program");
        require(deployApp(index).allow(weak.vmId, programs, vkey) == weak.chainKey, "indistinguishable");
    }

    /// A registered single chain is no leaf, whether it is offered as a leaf or for the allowlist.
    function testRejectsSingleChainKeys() public {
        string[2] memory names = ["leanvm.json", "gkr_keccak.json"];
        for (uint256 i; i < 2; ++i) {
            bytes32[] memory programs = chain(names[i], ".programs");
            bytes32 vkey = vm.parseJsonBytes32(vm.readFile(string.concat(CORE, names[i])), ".vk");
            uint32 single = registry.addChain(3, programs);
            registry.register(3, single, vkey);
            bytes32 key = registry.keyOf(3, single, vkey);
            for (uint256 j; j < 4; ++j) {
                AggregatePublic.Leaf[] memory leaves = batch();
                leaves[j].chainKey = key;
                rejectBatch(leaves, UNKNOWN_LEAF);
            }
            vm.expectRevert(StarkryoshkaAggregate4App.BridgeNotQualified.selector);
            app.allow(3, programs, vkey);
            require(!app.leafAllowed(3, key), "allowlist");
        }
        bytes32[] memory short = new bytes32[](1);
        short[0] = AggregatePublic.AGG_SHRINK_PROGRAM;
        vm.expectRevert(StarkryoshkaAggregate4App.BridgeNotQualified.selector);
        app.allow(3, short, innerKey);
        vm.expectRevert(StarkryoshkaAggregate4App.BridgeNotQualified.selector);
        app.allow(3, new bytes32[](0), innerKey);
    }

    /// Three leaves with an N26 first proof and one with N25. No fixture proves this batch, so a mock stands
    /// for the proof. The vectors of `AggregateTest` compare hashes of four leaves with Rust.
    function testN26Leaves() public {
        AggregatePublic.Leaf[] memory leaves = new AggregatePublic.Leaf[](4);
        for (uint256 i; i < 4; ++i) {
            bytes32 last = i == 1 ? AggregatePublic.AGG_SHRINK_PROGRAM : AggregatePublic.AGG_SHRINK_N26_PROGRAM;
            bytes32[] memory programs = programsTo(last);
            bytes32 vkey = word(bytes1(uint8(0x31 + i)));
            leaves[i] = AggregatePublic.Leaf(3, registry.chainVkey(programs, vkey), word(bytes1(uint8(0x44 + i))));
            vm.expectRevert(UNKNOWN_LEAF);
            app.check(leaves, proof);
            require(app.allow(3, programs, vkey) == leaves[i].chainKey, "allowed key");
            require(app.leafAllowed(3, leaves[i].chainKey), "allowlist");
        }
        rejectBatch(leaves, INVALID_PROOF);

        mockProof(AggregatePublic.batchHash(leaves));
        app.check(leaves, proof);
        app.settle(leaves, proof);
        require(app.settled() == 4, "settled");
        (leaves[1], leaves[2]) = (leaves[2], leaves[1]);
        rejectBatch(leaves, INVALID_PROOF);
        vm.clearMockedCalls();
    }

    /// Both encodings of a hash give one batch hash and so one proof. Only the canonical ID stops the replay.
    function testReplayUnderAnotherEncoding() public {
        AggregatePublic.Leaf[] memory leaves = batch();
        for (uint256 i; i < 4; ++i) {
            leaves[i].publicValuesHash = bytes32(5 + i);
        }
        bytes32 hash = AggregatePublic.batchHash(leaves);
        mockProof(hash);
        app.settle(leaves, proof);
        for (uint256 i; i < 4; ++i) {
            leaves[i].publicValuesHash = bytes32(5 + i + Poseidon2Goldilocks.P);
        }
        require(AggregatePublic.batchHash(leaves) == hash, "one batch");
        app.check(leaves, proof);
        vm.expectRevert(DemoBatch4App.Consumed.selector);
        app.settle(leaves, proof);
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
                        : StarkryoshkaAggregate4App.BridgeNotQualified.selector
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
        vm.expectRevert(UNKNOWN_LEAF);
        app.revoke(vmId, key ^ bytes32(uint256(1)));
        vm.expectRevert(UNKNOWN_LEAF);
        app.revoke(0, key);

        app.revoke(vmId, key);
        require(!app.leafAllowed(vmId, key) && app.leafAllowed(leaves[1].vmId, leaves[1].chainKey), "revoked");
        vm.expectRevert(UNKNOWN_LEAF);
        app.revoke(vmId, key);
        vm.expectRevert(UNKNOWN_LEAF);
        app.check(leaves, proof);
    }

    /// Another encoding of an allowed key is neither accepted nor revoked. Only a lane below 2^32 - 1 has
    /// a second encoding. Programs with such a chain key take about 2^30 hashes to find, so this test
    /// writes the keys to the allowlist itself.
    function testRejectsOtherEncodingsOfAnAllowedKey() public {
        AggregatePublic.Leaf[] memory leaves = batch();
        (uint8 vmId, uint256 pinned) = (leaves[0].vmId, uint256(leaves[0].chainKey));
        for (uint256 shift; shift < 256; shift += 64) {
            uint256 lane = uint256(type(uint64).max) << shift;
            bytes32 key = bytes32((pinned & ~lane) | (5 << shift));
            bytes32 other = bytes32(uint256(key) + (Poseidon2Goldilocks.P << shift));
            require(Poseidon2Goldilocks.isCanonical(key) && other != key, "encodings");
            require(Poseidon2Goldilocks.canonical(other) == key, "one key");
            // `leafAllowed` is the first storage variable.
            bytes32 slot = keccak256(abi.encode(key, keccak256(abi.encode(vmId, uint256(0)))));
            vm.store(address(app), slot, bytes32(uint256(1)));
            require(app.leafAllowed(vmId, key) && !app.leafAllowed(vmId, other), "allowlist");

            // Both give one batch hash and so one proof. Only the allowlist tells them apart.
            leaves[0].chainKey = key;
            bytes32 hash = AggregatePublic.batchHash(leaves);
            mockProof(hash);
            app.check(leaves, proof);
            leaves[0].chainKey = other;
            require(AggregatePublic.batchHash(leaves) == hash, "one batch");
            vm.expectRevert(UNKNOWN_LEAF);
            app.check(leaves, proof);
            vm.clearMockedCalls();

            vm.expectRevert(UNKNOWN_LEAF);
            app.revoke(vmId, other);
            require(app.leafAllowed(vmId, key), "still allowed");
            app.revoke(vmId, key);
            require(!app.leafAllowed(vmId, key), "revoked");
        }
    }

    function testRevokedLeafAndFalseVerifier() public {
        AggregatePublic.Leaf[] memory leaves = batch();
        // The key of the second and the third leaf.
        app.revoke(leaves[2].vmId, leaves[2].chainKey);
        vm.expectRevert(UNKNOWN_LEAF);
        app.settle(leaves, proof);
        bytes32[] memory programs = leafPrograms(2);
        app.allow(leaves[2].vmId, programs, leafVkey(2));

        // The registry reverts on failure, so only a mocked verifier can return false.
        vm.mockCall(
            address(registry), abi.encodeWithSelector(IStarkryoshkaVerifier.verifyFor.selector), abi.encode(false)
        );
        vm.expectRevert(StarkryoshkaAggregate4App.ProofRejected.selector);
        app.settle(leaves, proof);
        vm.clearMockedCalls();
        app.settle(leaves, proof);

        vm.expectRevert(StarkryoshkaAggregate4App.InvalidVerifier.selector);
        new DemoBatch4App(IStarkryoshkaVerifier(address(0xE0A)), index);
    }

    /// Every call is a cold transaction of its own.
    /// forge-config: default.isolate = true
    function testGas() public {
        AggregatePublic.Leaf[] memory leaves = batch();
        bytes memory wrapped = proof;
        emit log_named_uint("batchHash gas, four leaves", this.measureBatchHash(leaves));

        require(registry.verifyFor(AGGREGATE, index, innerKey, aggPvh, wrapped), "verifyFor");
        uint256 receipt = report(
            "registry.verifyFor",
            abi.encodeCall(IStarkryoshkaVerifier.verifyFor, (AGGREGATE, index, innerKey, aggPvh, wrapped))
        );
        require(receipt < 4600000, "verifyFor receipt");

        app.check(leaves, wrapped);
        receipt = report("allowlist, batchHash and verifyFor", abi.encodeCall(DemoBatch4App.check, (leaves, wrapped)));
        emit log_named_uint("allowlist, batchHash and verifyFor receipt gas per leaf", receipt / 4);
    }
}

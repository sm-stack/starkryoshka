// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {ProgramChainRegistry} from "../contracts/src/ProgramChainRegistry.sol";
import {IProgramChainRegistry} from "../contracts/src/IProgramChainRegistry.sol";
import {IStarkryoshkaVerifier} from "../src/IStarkryoshkaVerifier.sol";
import {StarkryoshkaApp} from "../src/StarkryoshkaApp.sol";
import {StarkryoshkaPublic} from "../src/StarkryoshkaPublic.sol";
import {OsakaDeployment, vm} from "./OsakaDeployment.sol";

/// @notice Append-only tree of hidden amounts. Each proof appends the leaf of a checked sum below a
/// pinned limit to the current tree, without revealing the sum.
/// @dev The fixture circuit demonstrates a single append transition (upper frontier slot fixed to zero).
contract DemoKeccakApp is StarkryoshkaApp {
    uint96 public immutable limit;
    bytes32 public root;
    uint64 public count;

    constructor(
        IStarkryoshkaVerifier verifier_,
        uint8 zkvmId_,
        uint32 chainIndex_,
        bytes32 programVkey_,
        uint96 limit_,
        bytes32 root_,
        uint64 count_
    ) StarkryoshkaApp(verifier_, zkvmId_, chainIndex_, programVkey_) {
        limit = limit_;
        root = root_;
        count = count_;
    }

    function append(bytes32 newRoot, bytes calldata proof) external {
        bytes memory payload = abi.encodePacked(
            StarkryoshkaPublic.word64(uint64(limit)),
            StarkryoshkaPublic.word64(uint64(limit >> 64)),
            StarkryoshkaPublic.word64(count),
            root,
            newRoot
        );
        _verifyKeccakPublic(payload, proof);
        root = newRoot;
        ++count;
    }

    function checkWords(uint64[] calldata words, bytes calldata proof) external view {
        _verifyKeccakWords(words, proof);
    }
}

contract StarkryoshkaAppTest is OsakaDeployment {
    uint8 constant LEANVM = 3;
    uint96 constant LIMIT = (1 << 64) + 10;
    bytes32 constant EMPTY_LEAF = 0;

    ProgramChainRegistry registry;
    DemoKeccakApp app;
    bytes proof;
    bytes32 pvh;
    bytes32 oldRoot;
    bytes32 newRoot;

    function setUp() public {
        registry = deployRegistry();
        uint32 index;
        bytes32 vk;
        (index, vk, pvh) = register("sdk_blueprint_keccak");
        proof = vm.readFileBinary(string.concat(CORE, "vmless/sdk_blueprint_keccak.bin"));
        require(proof.length > 0 && proof.length < 40000, "proof length");
        oldRoot = boundRoot(EMPTY_LEAF, 1);
        // The hidden sum is 2^64 + 2.
        bytes32 leaf = keccak256(abi.encodePacked(StarkryoshkaPublic.word64(2), StarkryoshkaPublic.word64(1)));
        newRoot = boundRoot(leaf, 2);
        app = deploy(index, vk, LIMIT);
    }

    function register(string memory name) private returns (uint32 index, bytes32 vk, bytes32 publicValuesHash) {
        string memory info = vm.readFile(string.concat(CORE, name, ".json"));
        index = registry.addChain(LEANVM, vm.parseJsonBytes32Array(info, ".programs"));
        vk = vm.parseJsonBytes32(info, ".vk");
        publicValuesHash = vm.parseJsonBytes32(info, ".pvh");
        bytes32 key = registry.register(LEANVM, index, vk);
        require(key == vm.parseJsonBytes32(info, ".v"), "registration");
        bytes memory statement = vm.readFileBinary(string.concat(CORE, name, ".statement"));
        require(keccak256(statement) == keccak256(abi.encodePacked(LEANVM, key, publicValuesHash)), "statement");
    }

    function deploy(uint32 index, bytes32 vk, uint96 limit) private returns (DemoKeccakApp) {
        return new DemoKeccakApp(IStarkryoshkaVerifier(address(registry)), LEANVM, index, vk, limit, oldRoot, 1);
    }

    /// Count-bound root of the depth-two tree in the SDK example, from native EVM hashes only.
    function boundRoot(bytes32 second, uint64 leaves) private pure returns (bytes32) {
        bytes8 seven = StarkryoshkaPublic.word64(7);
        bytes32 parent = keccak256(abi.encodePacked(seven, seven, seven, seven, second));
        bytes32 empty = keccak256(new bytes(64));
        bytes32 tree = keccak256(abi.encodePacked(parent, empty));
        return keccak256(abi.encodePacked("front/v1", tree, StarkryoshkaPublic.word64(leaves)));
    }

    function publicWords() private view returns (uint64[] memory words) {
        words = new uint64[](11);
        (words[0], words[1], words[2]) = (uint64(LIMIT), uint64(LIMIT >> 64), 1);
        for (uint256 i; i < 4; ++i) {
            words[3 + i] = digestWord(oldRoot, i);
            words[7 + i] = digestWord(newRoot, i);
        }
    }

    function digestWord(bytes32 digest, uint256 i) private pure returns (uint64) {
        return uint64(StarkryoshkaPublic.word64(uint64(uint256(digest) >> (192 - 64 * i))));
    }

    function testAppendVerifiesRealProof() public {
        require(StarkryoshkaPublic.hashWords(publicWords()) == pvh, "public values hash");
        bytes memory wrapped = proof;
        bytes32 next = newRoot;
        uint256 start = gasleft();
        app.append(next, wrapped);
        uint256 used = start - gasleft();
        emit log_named_uint("DemoKeccakApp append gas", used);
        require(app.root() == next && app.count() == 2, "state");

        // The state has moved, so the same proof cannot be replayed.
        rejectAppend(next, wrapped);
    }

    function testWordsVerifyRealProof() public {
        uint64[] memory words = publicWords();
        bytes memory wrapped = proof;
        uint256 start = gasleft();
        app.checkWords(words, wrapped);
        uint256 used = start - gasleft();
        emit log_named_uint("DemoKeccakApp checkWords gas", used);
        for (uint256 i; i < words.length; ++i) {
            words[i] ^= 1;
            vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
            app.checkWords(words, wrapped);
            words[i] ^= 1;
        }
    }

    function testRejectsTamperedPublicInputs() public {
        rejectAppend(newRoot ^ bytes32(uint256(1)), proof);
        rejectAppend(oldRoot, proof);
        require(app.root() == oldRoot && app.count() == 1, "state");

        // The proof is bound to both words of the pinned limit.
        (uint32 index, bytes32 vk) = (app.chainIndex(), app.programVkey());
        app = deploy(index, vk, LIMIT + 1);
        rejectAppend(newRoot, proof);
        app = deploy(index, vk, LIMIT ^ (1 << 64));
        rejectAppend(newRoot, proof);
    }

    function testRejectsVerifierWithoutCode() public {
        address[2] memory targets = [address(0), address(0xE0A)];
        for (uint256 i; i < targets.length; ++i) {
            vm.expectRevert(StarkryoshkaApp.InvalidVerifier.selector);
            new DemoKeccakApp(IStarkryoshkaVerifier(targets[i]), LEANVM, 0, 0, LIMIT, oldRoot, 1);
        }
    }

    /// The registry reverts on failure, so only a mocked verifier can return false.
    function testRejectsFalseVerifierResult() public {
        vm.mockCall(
            address(registry), abi.encodeWithSelector(IStarkryoshkaVerifier.verifyFor.selector), abi.encode(false)
        );
        vm.expectRevert(StarkryoshkaApp.ProofRejected.selector);
        app.append(newRoot, proof);
        vm.clearMockedCalls();
        require(app.root() == oldRoot && app.count() == 1, "state");
        app.append(newRoot, proof);
    }

    function testRejectsWrongProofs() public {
        bytes memory bad = proof;
        uint256[4] memory offsets = [uint256(0), 32 + 3840, bad.length - 336, bad.length - 1];
        for (uint256 i; i < offsets.length; ++i) {
            bad[offsets[i]] ^= 0x01;
            rejectAppend(newRoot, bad);
            bad[offsets[i]] ^= 0x01;
        }
        rejectAppend(newRoot, hex"");
        rejectAppend(newRoot, vm.readFileBinary(string.concat(CORE, "vmless/gkr_keccak.bin")));
    }

    /// Same circuit and public words, but the other public hash.
    function testRejectsPoseidon2Mode() public {
        bytes memory poseidon = vm.readFileBinary(string.concat(CORE, "vmless/sdk_blueprint.bin"));
        (uint32 index, bytes32 vk, bytes32 poseidonHash) = register("sdk_blueprint");
        require(vk != app.programVkey() && poseidonHash != pvh, "modes must differ");
        require(registry.verifyFor(LEANVM, index, vk, poseidonHash, poseidon), "Poseidon2 fixture");
        rejectAppend(newRoot, poseidon);

        // An app pinned to the Poseidon2 program rejects both proofs as well.
        app = deploy(index, vk, LIMIT);
        rejectAppend(newRoot, poseidon);
        rejectAppend(newRoot, proof);
    }

    function rejectAppend(bytes32 next, bytes memory wrapped) private {
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        app.append(next, wrapped);
    }
}

contract StarkryoshkaPublicTest {
    function testWord64MatchesToLeBytes() public pure {
        require(StarkryoshkaPublic.word64(0x0102030405060708) == bytes8(0x0807060504030201));
        require(StarkryoshkaPublic.word64(0) == bytes8(0) && StarkryoshkaPublic.word64(1) == bytes8(hex"01"));
        require(StarkryoshkaPublic.word64(type(uint64).max) == bytes8(type(uint64).max));
    }

    function testWord64RoundTrip(uint64 x) public pure {
        require(uint64(StarkryoshkaPublic.word64(uint64(StarkryoshkaPublic.word64(x)))) == x);
    }

    /// Same vectors as `sdk/starkryoshka-sdk/tests/public_hash.rs`.
    function testRustVectors() public pure {
        uint64[] memory words = new uint64[](0);
        check(words, 0x1005981599a0279bcdd202182baa69199056e2d7a11e6e76d8373b6b08fed98d);
        words = new uint64[](1);
        words[0] = 1;
        check(words, 0x281c70149b4143ab7c9a4c2d02bc00fc3bcda65239abfac97a420ef2a9fab9e6);
        words = new uint64[](4);
        (words[0], words[1], words[3]) = (0x0102030405060708, type(uint64).max, 10);
        check(words, 0x10224957d1bf360af2290479e947b401f74ff0b8bbf53fb2abd6b9f5d705dff5);
        words = new uint64[](14);
        for (uint64 i; i < 14; ++i) {
            words[i] = i + 1;
        }
        check(words, 0x3ae322fdd9565a23d80d76a5c3a41f4445dd5afd763e17b0f526b78cf94e367d);
    }

    function check(uint64[] memory words, bytes32 expected) private pure {
        bytes memory payload;
        for (uint256 i; i < words.length; ++i) {
            payload = bytes.concat(payload, StarkryoshkaPublic.word64(words[i]));
        }
        require(StarkryoshkaPublic.hash(payload) == expected, "hash");
        require(StarkryoshkaPublic.hashWords(words) == expected, "hashWords");
    }

    function testDigestNeedsNoByteSwap(bytes32 a, bytes32 b) public pure {
        uint64[] memory words = new uint64[](8);
        for (uint256 i; i < 8; ++i) {
            bytes32 digest = i < 4 ? a : b;
            uint64 big = uint64(uint256(digest) >> (192 - 64 * (i % 4)));
            words[i] = uint64(StarkryoshkaPublic.word64(big));
        }
        require(StarkryoshkaPublic.hashWords(words) == StarkryoshkaPublic.hash(abi.encodePacked(a, b)));
    }
}

// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IProgramChainRegistry, IStageBRvmCore} from "./IProgramChainRegistry.sol";
import {stageBRvmCoreReady} from "./generated/StageBRvmCoreHash.sol";
import {Poseidon2Goldilocks as P2} from "./Poseidon2Goldilocks.sol";

/// @notice I-5 program-chain registry of `docs/l1-backbone-interface.md` (`registry/v2`) and the L1
/// entry point of the RVM backbone.
/// @dev Every zkVM has an append-only list of chains, each a list of 1 to 8 canonical program
/// digests, innermost first; no chain of a zkVM is a proper suffix of another of its chains. Only
/// `governance` appends chains; nothing is ever removed or edited. Anyone may register a key behind
/// a chain: the key is canonicalized, the chain walked once with Poseidon2, and
/// `(zkvm, V) -> (chain, canonical key)` and `(zkvm, chain, canonical key) -> V` are stored. A
/// `(zkvm, V)` is stored once; registering the same entry again returns `V`.
contract ProgramChainRegistry is IProgramChainRegistry {
    uint256 public constant MAX_DEPTH = 8;
    /// Exclusive bound on the proof length (I-2).
    uint256 public constant MAX_PROOF_BYTES = 40_000;

    address public immutable governance;
    /// The Stage B RVM verifier and its code hash, fixed at deployment.
    address public immutable core;
    bytes32 public immutable coreHash;

    mapping(uint8 => bytes32[][]) internal chains;
    mapping(uint8 => mapping(bytes32 => bool)) internal seen;
    mapping(uint8 => mapping(bytes32 => Entry)) internal entries;
    mapping(uint8 => mapping(uint32 => mapping(bytes32 => bytes32))) internal reverse;

    constructor(address governance_, address core_, bytes32 coreHash_) {
        if (governance_ == address(0) || core_.codehash != coreHash_ || !stageBRvmCoreReady(core_)) {
            revert InvalidConfiguration();
        }
        governance = governance_;
        core = core_;
        coreHash = coreHash_;
    }

    /// @dev Whether `a` is a proper suffix of `b`.
    function properSuffix(bytes32[] memory a, bytes32[] memory b) internal pure returns (bool) {
        if (a.length >= b.length) return false;
        uint256 shift = b.length - a.length;
        for (uint256 i = 0; i < a.length; ++i) {
            if (a[i] != b[shift + i]) return false;
        }
        return true;
    }

    /// @inheritdoc IProgramChainRegistry
    function addChain(uint8 zkvm, bytes32[] calldata programs) external returns (uint32 index) {
        if (msg.sender != governance) revert NotGovernance();
        if (programs.length == 0 || programs.length > MAX_DEPTH) revert ChainLength();
        for (uint256 i = 0; i < programs.length; ++i) {
            if (!P2.isCanonical(programs[i])) revert NonCanonicalProgram();
        }
        bytes32 id = keccak256(abi.encodePacked(programs));
        if (seen[zkvm][id]) revert DuplicateChain();
        bytes32[][] storage list = chains[zkvm];
        bytes32[] memory fresh = programs;
        for (uint256 c = 0; c < list.length; ++c) {
            bytes32[] memory old = list[c];
            if (properSuffix(old, fresh) || properSuffix(fresh, old)) revert SuffixChain();
        }
        seen[zkvm][id] = true;
        index = uint32(list.length);
        list.push(programs);
        emit ChainAdded(zkvm, index, programs);
    }

    /// @inheritdoc IProgramChainRegistry
    function chain(uint8 zkvm, uint32 index) external view returns (bytes32[] memory) {
        if (index >= chains[zkvm].length) revert UnknownChain();
        return chains[zkvm][index];
    }

    /// @inheritdoc IProgramChainRegistry
    function chainCount(uint8 zkvm) external view returns (uint256) {
        return chains[zkvm].length;
    }

    /// @inheritdoc IProgramChainRegistry
    function chainVkey(bytes32[] memory programs, bytes32 vkey) public pure returns (bytes32 v) {
        v = vkey;
        for (uint256 i = 0; i < programs.length; ++i) {
            v = P2.step(programs[i], v);
        }
    }

    /// @inheritdoc IProgramChainRegistry
    function register(uint8 zkvm, uint32 index, bytes32 vkey) external returns (bytes32 v) {
        if (index >= chains[zkvm].length) revert UnknownChain();
        bytes32 key = P2.canonical(vkey);
        v = chainVkey(chains[zkvm][index], key);
        Entry storage stored = entries[zkvm][v];
        if (stored.set) {
            if (stored.chain == index && stored.vkey == key) return v;
            revert AlreadyRegistered();
        }
        entries[zkvm][v] = Entry({set: true, zkvm: zkvm, chain: index, vkey: key});
        reverse[zkvm][index][key] = v;
        emit KeyRegistered(v, zkvm, index, key);
    }

    /// @inheritdoc IProgramChainRegistry
    function lookup(uint8 zkvm, bytes32 programVkey) public view returns (Entry memory e) {
        e = entries[zkvm][P2.canonical(programVkey)];
        if (!e.set) revert Unregistered();
    }

    /// @inheritdoc IProgramChainRegistry
    function keyOf(uint8 zkvm, uint32 index, bytes32 vkey) public view returns (bytes32) {
        return reverse[zkvm][index][P2.canonical(vkey)];
    }

    /// @dev Run the core on `(zkvm, programVkey, publicValuesHash, proof)`; reverts unless it accepts.
    function check(uint8 zkvm, bytes32 programVkey, bytes32 publicValuesHash, bytes calldata proof) internal view {
        if (proof.length >= MAX_PROOF_BYTES) revert ProofTooLarge();
        // Recheck the direct call target as defense in depth. EXTCODEHASH also warms it
        // for STATICCALL. The constructor pins all immutable CREATE2 satellites once.
        if (core.codehash != coreHash) revert InvalidConfiguration();
        (bool ok, bytes memory result) = core.staticcall(
            abi.encodeCall(
                IStageBRvmCore.verify, (abi.encodePacked(uint256(zkvm), programVkey, publicValuesHash, proof))
            )
        );
        if (!ok || result.length != 32 || abi.decode(result, (uint256)) != 1) revert InvalidProof();
    }

    /// @inheritdoc IProgramChainRegistry
    function verify(uint8 zkvm, bytes32 programVkey, bytes32 publicValuesHash, bytes calldata proof)
        external
        view
        returns (uint32 chainIndex, bytes32 vkey)
    {
        Entry memory e = lookup(zkvm, programVkey);
        check(zkvm, programVkey, publicValuesHash, proof);
        return (e.chain, e.vkey);
    }

    /// @inheritdoc IProgramChainRegistry
    function verifyFor(uint8 zkvm, uint32 chainIndex, bytes32 vkey, bytes32 publicValuesHash, bytes calldata proof)
        external
        view
        returns (bool)
    {
        bytes32 v = keyOf(zkvm, chainIndex, vkey);
        if (v == bytes32(0)) revert Unregistered();
        check(zkvm, v, publicValuesHash, proof);
        return true;
    }
}

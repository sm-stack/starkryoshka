// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Poseidon2Goldilocks as P2} from "./Poseidon2Goldilocks.sol";

/// @notice The Stage B RVM verifier: `verify(bytes)` over the zkVM id word, the program key, the
/// public values hash and the proof, returning 1 on acceptance.
interface IStageBRvmCore {
    function verify(bytes calldata input) external view returns (uint256);
}

/// @notice I-5 program-chain registry of `docs/l1-backbone-interface.md` (`registry/v1`) and the L1
/// entry point of the RVM backbone.
/// @dev Every zkVM has an append-only list of chains, each a list of 1 to 8 program digests,
/// innermost first. Only `governance` appends chains; nothing is ever removed or edited. Anyone may
/// register a key behind a chain: the key is canonicalized, the chain walked once with Poseidon2,
/// and `V -> (zkvm, chain, canonical key)` stored. A `V` is stored at most once, so an aliased key
/// registered first stores the same canonical entry the honest key would.
contract ProgramChainRegistry {
    error NotGovernance();
    error ChainLength();
    error NonCanonicalProgram();
    error DuplicateChain();
    error UnknownChain();
    error AlreadyRegistered();
    error InvalidConfiguration();
    error ProofTooLarge();
    error InvalidProof();
    error Unregistered();

    event ChainAdded(uint8 indexed zkvm, uint32 indexed chain, bytes32[] programs);
    event KeyRegistered(bytes32 indexed v, uint8 indexed zkvm, uint32 indexed chain, bytes32 vkey);

    struct Entry {
        bool set;
        uint8 zkvm;
        uint32 chain;
        bytes32 vkey;
    }

    uint256 public constant MAX_DEPTH = 8;
    /// Exclusive bound on the proof length (I-2).
    uint256 public constant MAX_PROOF_BYTES = 40_000;

    address public immutable governance;
    /// The Stage B RVM verifier and its code hash, fixed at deployment.
    address public immutable core;
    bytes32 public immutable coreHash;

    mapping(uint8 => bytes32[][]) internal chains;
    mapping(uint8 => mapping(bytes32 => bool)) internal seen;
    mapping(bytes32 => Entry) internal entries;

    constructor(address governance_, address core_, bytes32 coreHash_) {
        if (governance_ == address(0) || core_.code.length == 0 || core_.codehash != coreHash_) {
            revert InvalidConfiguration();
        }
        governance = governance_;
        core = core_;
        coreHash = coreHash_;
    }

    /// @notice Append a chain for `zkvm` and return its index.
    function addChain(uint8 zkvm, bytes32[] calldata programs) external returns (uint32 index) {
        if (msg.sender != governance) revert NotGovernance();
        if (programs.length == 0 || programs.length > MAX_DEPTH) revert ChainLength();
        for (uint256 i = 0; i < programs.length; ++i) {
            if (!P2.isCanonical(programs[i])) revert NonCanonicalProgram();
        }
        bytes32 id = keccak256(abi.encodePacked(programs));
        if (seen[zkvm][id]) revert DuplicateChain();
        seen[zkvm][id] = true;
        index = uint32(chains[zkvm].length);
        chains[zkvm].push(programs);
        emit ChainAdded(zkvm, index, programs);
    }

    /// @notice The programs of a chain.
    function chain(uint8 zkvm, uint32 index) external view returns (bytes32[] memory) {
        if (index >= chains[zkvm].length) revert UnknownChain();
        return chains[zkvm][index];
    }

    /// @notice The number of chains of `zkvm`.
    function chainCount(uint8 zkvm) external view returns (uint256) {
        return chains[zkvm].length;
    }

    /// @notice `V` of `vkey` behind the programs, innermost first (`registry::chain_vkey`).
    function chainVkey(bytes32[] memory programs, bytes32 vkey) public pure returns (bytes32 v) {
        v = vkey;
        for (uint256 i = 0; i < programs.length; ++i) {
            v = P2.step(programs[i], v);
        }
    }

    /// @notice Register `vkey` behind chain `index` of `zkvm`; returns its chain key `V`.
    function register(uint8 zkvm, uint32 index, bytes32 vkey) external returns (bytes32 v) {
        if (index >= chains[zkvm].length) revert UnknownChain();
        bytes32 key = P2.canonical(vkey);
        v = chainVkey(chains[zkvm][index], key);
        if (entries[v].set) revert AlreadyRegistered();
        entries[v] = Entry({set: true, zkvm: zkvm, chain: index, vkey: key});
        emit KeyRegistered(v, zkvm, index, key);
    }

    /// @notice The entry of a statement's program key, read by its words: one map access.
    function lookup(uint8 zkvm, bytes32 programVkey) public view returns (Entry memory e) {
        e = entries[P2.canonical(programVkey)];
        if (!e.set || e.zkvm != zkvm) revert Unregistered();
    }

    /// @notice Verify a Stage B RVM proof of the statement and return what it proves: the chain and
    /// the canonical inner verification key, for the given public values hash.
    function verify(uint8 zkvm, bytes32 programVkey, bytes32 publicValuesHash, bytes calldata proof)
        external
        view
        returns (uint32 chainIndex, bytes32 vkey)
    {
        if (proof.length >= MAX_PROOF_BYTES) revert ProofTooLarge();
        if (core.codehash != coreHash) revert InvalidConfiguration();
        (bool ok, bytes memory result) = core.staticcall(
            abi.encodeCall(
                IStageBRvmCore.verify, (abi.encodePacked(uint256(zkvm), programVkey, publicValuesHash, proof))
            )
        );
        if (!ok || result.length != 32 || abi.decode(result, (uint256)) != 1) revert InvalidProof();
        Entry memory e = lookup(zkvm, programVkey);
        return (e.chain, e.vkey);
    }
}

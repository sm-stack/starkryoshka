// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

/// @notice The Stage B RVM verifier core: `verify(bytes)` over a 96-byte header
/// `abi.encode(uint256(zkvmId), programVkey, publicValuesHash)` followed by the proof. Returns 1 on
/// acceptance. The core hashes the 65-byte statement `zkvmId (1 byte) || programVkey || publicValuesHash`
/// and refuses a zkVM word of 256 or more.
interface IStageBRvmCore {
    function verify(bytes calldata input) external view returns (uint256);
}

/// @notice I-5 program-chain registry (`registry/v2`, `docs/l1-backbone-interface.md`): the L1 entry
/// point of the RVM backbone.
interface IProgramChainRegistry {
    error NotGovernance();
    error ChainLength();
    error NonCanonicalProgram();
    error DuplicateChain();
    error SuffixChain();
    error UnknownChain();
    error AlreadyRegistered();
    error InvalidConfiguration();
    error ProofTooLarge();
    error InvalidProof();
    error Unregistered();

    event ChainAdded(uint8 indexed zkvm, uint32 indexed chain, bytes32[] programs);
    event KeyRegistered(bytes32 indexed v, uint8 indexed zkvm, uint32 indexed chain, bytes32 vkey);

    /// @notice What a chain key stands for, per zkVM.
    struct Entry {
        bool set;
        uint8 zkvm;
        uint32 chain;
        bytes32 vkey;
    }

    /// @notice Append a chain (governance only); returns its index.
    function addChain(uint8 zkvm, bytes32[] calldata programs) external returns (uint32 index);

    /// @notice The programs of a chain, innermost first.
    function chain(uint8 zkvm, uint32 index) external view returns (bytes32[] memory);

    /// @notice The number of chains of a zkVM.
    function chainCount(uint8 zkvm) external view returns (uint256);

    /// @notice `V` of `vkey` behind the programs (`registry::chain_vkey`).
    function chainVkey(bytes32[] memory programs, bytes32 vkey) external pure returns (bytes32);

    /// @notice Register a key behind a chain (anyone; idempotent); returns its chain key `V`.
    function register(uint8 zkvm, uint32 index, bytes32 vkey) external returns (bytes32 v);

    /// @notice The entry of `(zkvm, canonical(programVkey))`; reverts if there is none.
    function lookup(uint8 zkvm, bytes32 programVkey) external view returns (Entry memory);

    /// @notice The chain key registered for `(zkvm, index, canonical(vkey))`, or zero.
    function keyOf(uint8 zkvm, uint32 index, bytes32 vkey) external view returns (bytes32);

    /// @notice Verify a proof of the statement `(zkvm, programVkey, publicValuesHash)` and return the
    /// chain and the canonical inner key it stands for. Reverts on any failure.
    function verify(uint8 zkvm, bytes32 programVkey, bytes32 publicValuesHash, bytes calldata proof)
        external
        view
        returns (uint32 chainIndex, bytes32 vkey);

    /// @notice Verify a proof that the inner key `vkey`, behind chain `chainIndex` of `zkvm`, accepts
    /// `publicValuesHash`. The consumer pins all three; reverts on any failure, else returns true.
    function verifyFor(uint8 zkvm, uint32 chainIndex, bytes32 vkey, bytes32 publicValuesHash, bytes calldata proof)
        external
        view
        returns (bool);
}

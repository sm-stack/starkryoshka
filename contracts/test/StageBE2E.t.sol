// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "../src/IWrapperVerifier.sol";
import {VmDeploy} from "./WhirHarness.sol";

interface VmStageB {
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function etch(address target, bytes calldata runtime) external;
}

abstract contract StageBFixture {
    VmStageB internal constant VM = VmStageB(address(uint160(uint256(keccak256("hevm cheat code")))));
    bytes32 internal constant KEY = 0x0000000000000001000000000000000200000000000000030000000000000004;
    bytes32 internal constant OUTPUT = 0x20a932be9f5b36db9fd0a50b6c39b7a0e9ff3a112e3608ceb591625ee551dc9c;

    function proofFor(uint8 mode) internal view returns (bytes memory) {
        return VM.readFileBinary(
            string.concat("crates/wrapper-core/tests/stage_b_vectors/", mode == 0 ? "nonzk.bin" : "zk.bin")
        );
    }

    function load(uint8 mode) internal returns (IWrapperVerifier) {
        VmDeploy d = VmDeploy(address(VM));
        address air = d.deployCode("StageBAir.sol:StageBAir", "");
        address claims = d.deployCode("StageBClaims.sol:StageBClaims", "");
        address pcs = d.deployCode("StageBBeepVerifier.sol:StageBBeepVerifier", "");
        address wrapper =
            d.deployCode("StageBWrapperVerifier.sol:StageBWrapperVerifier", abi.encode(mode, air, claims, pcs));
        address[4] memory all = [air, claims, pcs, wrapper];
        for (uint256 i; i < 4; ++i) {
            assert(all[i].code.length <= 24576);
        }
        return IWrapperVerifier(wrapper);
    }
}

contract StageBE2ETest is StageBFixture {
    event log_named_uint(string key, uint256 value);

    IWrapperVerifier[2] private verifiers;

    // Deploy before each test transaction so helper accounts and page slots start cold.
    function setUp() public {
        verifiers[0] = load(0);
        verifiers[1] = load(1);
    }

    function run(uint8 mode) private {
        IWrapperVerifier verifier = verifiers[mode];
        bytes memory proof = proofFor(mode);
        uint256 beforeGas = gasleft();
        assert(verifier.verify{gas: 16200000}(0, KEY, OUTPUT, proof));
        uint256 gasUsed = beforeGas - gasleft();
        emit log_named_uint("verify gas", gasUsed);
        bytes memory data = abi.encodeCall(IWrapperVerifier.verify, (0, KEY, OUTPUT, proof));
        uint256 tokens;
        for (uint256 i; i < data.length; ++i) {
            tokens += data[i] == 0 ? 1 : 4;
        }
        emit log_named_uint("proof bytes", proof.length);
        emit log_named_uint("tx bytes", data.length);
        emit log_named_uint("calldata gas", tokens * 4);
        emit log_named_uint("Pectra floor", 21000 + tokens * 10);
        emit log_named_uint("Pectra all-nonzero floor", 21000 + 40 * data.length);
        emit log_named_uint("Glamsterdam floor", 21000 + 64 * data.length);
        // The reference oracle: 14 and 10 queries and four combined DEEP points (B6) put the
        // Zk policy above 15M. The binding limit is the EIP-7825 transaction cap below.
        assert(gasUsed < 16000000);
        assert(gasUsed + 21000 + 4 * tokens < 2 ** 24);
    }

    function testNonZk() public {
        run(0);
    }

    function testZk() public {
        run(1);
    }
}

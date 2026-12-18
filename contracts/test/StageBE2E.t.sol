// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "../src/IWrapperVerifier.sol";
import {FrontierData} from "../src/FrontierData.sol";
import {VmDeploy} from "./WhirHarness.sol";
import {VmGkr} from "./GkrParity.t.sol";

interface VmStageB {
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function etch(address target, bytes calldata runtime) external;
}

abstract contract StageBFixture {
    VmStageB internal constant VM = VmStageB(address(uint160(uint256(keccak256("hevm cheat code")))));
    bytes32 internal constant KEY = 0x0000000000000001000000000000000200000000000000030000000000000004;
    bytes32 internal constant OUTPUT = 0xc1c07d98f51843ad98d5c7645fbf80ebd5c65f041929a8ee74f3fa5931d8a9cf;
    address internal page;

    function deployPages(bytes calldata raw) external returns (address[] memory pages) {
        pages = new address[]((raw.length + 24511) / 24512);
        for (uint256 i; i < pages.length; ++i) {
            uint256 start = 24512 * i;
            uint256 end = start + 24512;
            if (end > raw.length) end = raw.length;
            bytes memory payload = bytes.concat(bytes31(uint248(32)), bytes32((end - start) / 32), raw[start:end]);
            pages[i] = address(new FrontierData(payload));
            assert(pages[i].code.length == end - start + 64 && pages[i].code.length <= 24576);
        }
    }

    function proofFor(uint8 mode) internal view returns (bytes memory) {
        return VM.readFileBinary(
            string.concat("crates/wrapper-core/tests/stage_b_vectors/", mode == 0 ? "nonzk.bin" : "zk.bin")
        );
    }

    function load(uint8 mode) internal returns (IWrapperVerifier) {
        address[] memory pages = this.deployPages(
            VM.readFileBinary(string.concat("contracts/src/generated/", mode == 0 ? "nonzk.bin" : "zk.bin"))
        );
        page = pages[0];
        VmDeploy d = VmDeploy(address(VM));
        address map = d.deployCode("StageBProjection.sol:StageBProjection", abi.encode(mode, pages));
        address g = VmGkr(address(VM)).deployCode("GkrVerifier.sol:GkrVerifier");
        address pcs = d.deployCode("StageBWhirVerifier.sol:StageBWhirVerifier", abi.encode(map));
        address wrapper = d.deployCode("StageBWrapperVerifier.sol:StageBWrapperVerifier", abi.encode(mode, g, pcs));
        address[4] memory all = [g, pcs, map, wrapper];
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
        assert(verifier.verify{gas: 15500000}(0, KEY, OUTPUT, proof));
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
        assert(gasUsed < 15000000);
        assert(gasUsed + 21000 + 4 * tokens < 2 ** 24);
    }

    function testNonZk() public {
        run(0);
    }

    function testZk() public {
        run(1);
    }
}

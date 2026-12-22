// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "../src/IWrapperVerifier.sol";
import {StageBTarnWrapperVerifier} from "../src/StageBTarnWrapperVerifier.sol";
import {STAGE_B_CORE_HASH} from "../src/generated/tarn/StageBCoreHash.sol";
import {StageBFixture} from "./StageBE2E.t.sol";
import {VmGkr} from "./GkrParity.t.sol";

abstract contract StageBTarnFixture is StageBFixture {
    address internal sharedCore;
    IWrapperVerifier[2] internal facades;
    address[2] internal firstPage;

    function setUp() public {
        sharedCore = VmGkr(address(VM)).deployCode("StageBCore.sol:StageBCore");
        assert(sharedCore.codehash == STAGE_B_CORE_HASH && sharedCore.code.length <= 24576);
        for (uint8 mode; mode < 2; ++mode) {
            address[] memory pages = this.deployPages(
                VM.readFileBinary(string.concat("contracts/src/generated/", mode == 0 ? "nonzk.bin" : "zk.bin"))
            );
            firstPage[mode] = pages[0];
            facades[mode] = new StageBTarnWrapperVerifier(mode, sharedCore, pages);
            assert(address(facades[mode]).code.length <= 24576);
        }
    }
}

contract StageBTarnE2ETest is StageBTarnFixture {
    event log_named_uint(string key, uint256 value);

    function run(uint8 mode) private {
        IWrapperVerifier verifier = facades[mode];
        bytes memory proof = proofFor(mode);
        uint256 beforeGas = gasleft();
        bool accepted = verifier.verify{gas: 15500000}(0, KEY, OUTPUT, proof);
        uint256 used = beforeGas - gasleft();
        emit log_named_uint("Tarn verify gas", used);
        assert(accepted && used < (mode == 0 ? 12093231 : 13891693));
        assert(used + 21000 + 16 * (164 + (proof.length + 31) / 32 * 32) < 2 ** 24);
        IWrapperVerifier referenceVerifier = load(mode);
        assert(referenceVerifier.verify(0, KEY, OUTPUT, proof) == accepted);
    }

    function testNonZk() external {
        run(0);
    }

    function testZk() external {
        run(1);
    }
}

// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "../src/IWrapperVerifier.sol";
import {StageBTarnWrapperVerifier} from "../src/StageBTarnWrapperVerifier.sol";
import {StageBCoreDeploy} from "../src/generated/tarn/StageBCoreDeploy.sol";
import {STAGE_B_CORE_HASH, stageBCoreReady} from "../src/generated/tarn/StageBCoreHash.sol";
import {StageBFixture} from "./StageBE2E.t.sol";

abstract contract StageBTarnFixture is StageBFixture {
    address internal sharedCore;
    IWrapperVerifier[2] internal facades;

    function setUp() public {
        assert(!stageBCoreReady(sharedCore));
        sharedCore = address(StageBCoreDeploy.deploy());
        assert(stageBCoreReady(sharedCore));
        assert(sharedCore.codehash == STAGE_B_CORE_HASH && sharedCore.code.length <= 24576);
        for (uint8 mode; mode < 2; ++mode) {
            facades[mode] = new StageBTarnWrapperVerifier(mode, sharedCore);
            assert(address(facades[mode]).code.length <= 24576);
        }
    }
}

contract StageBTarnE2ETest is StageBTarnFixture {
    event log_named_uint(string key, uint256 value);

    uint256 private constant BOUND_NONZK = 3800000;
    uint256 private constant BOUND_ZK = 4200000;

    function run(uint8 mode) private {
        IWrapperVerifier verifier = facades[mode];
        bytes memory proof = proofFor(mode);
        uint256 beforeGas = gasleft();
        bool accepted = verifier.verify{gas: 15500000}(0, KEY, OUTPUT, proof);
        uint256 used = beforeGas - gasleft();
        emit log_named_uint("Tarn verify gas", used);
        assert(accepted && used < (mode == 0 ? BOUND_NONZK : BOUND_ZK));
        assert(used + 21000 + 16 * (164 + (proof.length + 31) / 32 * 32) < 2 ** 24);
        IWrapperVerifier referenceVerifier = load(mode);
        beforeGas = gasleft();
        assert(referenceVerifier.verify(0, KEY, OUTPUT, proof) == accepted);
        uint256 referenceUsed = beforeGas - gasleft();
        emit log_named_uint("Solidity verify gas", referenceUsed);
        assert(used < referenceUsed);
    }

    function testNonZk() external {
        run(0);
    }

    function testZk() external {
        run(1);
    }
}

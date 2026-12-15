// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {N16WhirVerifier} from "../src/N16WhirVerifier.sol";
import {WhirFixture} from "./WhirHarness.sol";

contract WhirParityTest is WhirFixture {
    event log_named_uint(string key, uint256 value);

    function run(Vector memory v) private {
        uint256 beforeGas = gasleft();
        bool valid = harness.check(v.params, v.statement, v.proof);
        uint256 cost = beforeGas - gasleft();
        assert(valid);
        emit log_named_uint("external verifier including ABI encoding", cost);
    }

    function testFast() external {
        run(load("fast", false, 0, 2, 9));
    }

    function testPrivate() external {
        run(load("private", false, 1, 2, 9));
    }

    function pinned(Vector memory v) private {
        N16WhirVerifier verifier = deployPinned(v);
        VM.cool(v.statement.frontier);
        uint256 beforeGas = gasleft();
        bool valid = verifier.verify(v.statement.context, v.statement.witnessRoot, v.statement.claims, v.proof);
        uint256 cost = beforeGas - gasleft();
        assert(valid);
        emit log_named_uint("pinned n16 including ABI encoding", cost);
    }

    function testN16() external {
        pinned(load("n16", true, 0, 2, 9));
    }

    function testN16Private() external {
        pinned(load("n16-private", true, 1, 2, 9));
    }

    function testSingle() external {
        run(load("single", false, 0, 1, 0));
    }

    function testFull() external {
        run(load("full", false, 0, 2, 0));
    }
}

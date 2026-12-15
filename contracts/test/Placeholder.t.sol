// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "../src/IWrapperVerifier.sol";

contract PlaceholderTest {
    function testVerifySelector() external pure {
        // verify(uint8,bytes32,bytes32,bytes)
        assert(IWrapperVerifier.verify.selector == 0xdbce17ff);
    }
}

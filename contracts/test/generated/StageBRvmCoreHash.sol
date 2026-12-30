// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;
bytes32 constant STAGE_B_RVM_CORE_HASH = 0x98a1e8f9cc58d93d5547123ac2f8a55327ab0a18c7872b950386f0e9e1fa4c88;
function stageBRvmCoreReady(address core) view returns (bool) {
    return core.codehash == STAGE_B_RVM_CORE_HASH && address(uint160(0x00510fb39d0bdfe67b29fea931502697bd530886b6)).codehash == 0xaf8db6dcafd04112501fb63d89961cf18059e5abc023b367adbcccf99bd03691 && address(uint160(0x008058041d291fae2afb6fc82bb14325a99d9b8c1f)).codehash == 0x8d2d92269bda0c342b0d247f4c4934f9510c211d5a5f72b119ec3357a3e9d829 && address(uint160(0x00a90dfa7a9289722c243c6367a9b1559627196cca)).codehash == 0x686c8644674403ef0c2935395607a1d4dcb06633e7dfabd569923852384b2f3b && address(uint160(0x0075ee9460a58b0a5c7b6096643726b62a366354f2)).codehash == 0x19e5a1fb9a09084ab9f93da90fc24eac4ca8c3010ec51ef65fa1226f92909953;
}

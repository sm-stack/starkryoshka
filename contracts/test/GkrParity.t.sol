// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {GkrVerifier as G} from "../src/GkrVerifier.sol";
import {Transcript as T} from "../src/Transcript.sol";
import {Proth192 as F} from "../src/Proth192.sol";
import {VmPhase1B} from "./Phase1BHarness.sol";

interface VmGkr {
    function deployCode(string calldata artifact) external returns (address);
    function expectRevert() external;
}

abstract contract GkrFixture {
    VmPhase1B internal constant VM = VmPhase1B(address(uint160(uint256(keccak256("hevm cheat code")))));
    G internal verifier;

    function setUp() public {
        verifier = G(VmGkr(address(VM)).deployCode("GkrVerifier.sol:GkrVerifier"));
    }

    function config(uint8 mode) internal pure returns (G.Config memory c) {
        c.n = 16;
        c.mode = mode;
    }

    function fixture(uint8 mode, string memory key) internal view returns (bytes memory) {
        string memory name = mode == 0 ? "public" : "private";
        string memory json = VM.readFile(string.concat("contracts/test/fixtures/gkr-", name, ".json"));
        return VM.parseJsonBytes(json, string.concat(".", key));
    }

    function quintic() internal pure returns (G.Term[] memory list) {
        list = new G.Term[](3);
        list[0] = G.Term(0, 0, 254, 1);
        list[1] = G.Term(0, 0, 1, 1);
        list[2] = G.Term(0, 2, 255, uint192(F.P - 1));
    }

    function terms() internal pure returns (G.Term[] memory list) {
        list = new G.Term[](2);
        list[0] = G.Term(0, 0, 1, 1);
        list[1] = G.Term(0, 2, 255, uint192(F.P - 1));
    }
}

contract GkrParityTest is GkrFixture {
    function compareOutput(uint8 mode, string memory key, G.Reduction memory r, bool lookup) private view {
        bytes32 digest;
        if (mode == 1) {
            bytes memory weights = abi.encodePacked(r.maskWeights);
            digest =
                keccak256(abi.encodePacked(hex"01", uint32(2), T.length32(weights), weights, uint32(32), r.maskValue));
        } else {
            assert(r.maskWeights.length == 0 && r.maskValue == 0);
        }
        bytes memory output = abi.encodePacked(r.context, digest, r.point, r.values);
        if (lookup) output = abi.encodePacked(output, r.selector, r.numerator, r.denominator);
        assert(keccak256(output) == keccak256(fixture(mode, string.concat(key, "Output"))));
    }

    function runZero(uint8 mode) private view {
        G.Reduction memory r = verifier.verifyZerocheck(config(mode), 3, terms(), fixture(mode, "zero"));
        compareOutput(mode, "zero", r, false);
    }

    function runLookup(uint8 mode) private view {
        G.Reduction memory r = verifier.verifyLogUpGkr(config(mode), fixture(mode, "lookup"));
        compareOutput(mode, "lookup", r, true);
        // Independent evaluations for the fixture's identity and reversed tables.
        uint256 t;
        for (uint256 i; i < 16; ++i) {
            t = F.addMod(t, F.mulMod(uint256(1) << i, r.point[i]));
        }
        assert(r.values[0] == 1 && r.values[1] == t && r.values[2] == F.subMod(65535, t));
    }

    function testQuintic() public view {
        for (uint8 i; i < 2; ++i) {
            G.Reduction memory r = verifier.verifyZerocheck(config(i), 3, quintic(), fixture(i, "quintic"));
            compareOutput(i, "quintic", r, false);
            // Compute the MLEs of x^k on the Boolean cube independently of
            // the prover. Adding bit j shifts x by 2^j with weight point[j].
            uint256[6] memory moments;
            moments[0] = 1;
            for (uint256 j; j < 16; ++j) {
                for (uint256 k = 5; k > 0; --k) {
                    uint256 delta;
                    uint256 choose = 1;
                    for (uint256 l = 1; l <= k; ++l) {
                        choose = choose * (k + 1 - l) / l;
                        delta = F.addMod(delta, F.mulMod(choose * 2 ** (j * l), moments[k - l]));
                    }
                    moments[k] = F.addMod(moments[k], F.mulMod(r.point[j], delta));
                }
            }
            assert(r.values[0] == moments[1] && r.values[1] == F.subMod(65535, moments[1]));
            uint256 product = F.subMod(F.mulMod(65535, moments[1]), moments[2]);
            assert(r.values[2] == F.addMod(moments[5], product));
        }
    }

    function testZeroPublic() public view {
        runZero(0);
    }

    function testZeroPrivate() public view {
        runZero(1);
    }

    function testLookupPublic() public view {
        runLookup(0);
    }

    function testLookupPrivate() public view {
        runLookup(1);
    }

    function testTwoPublic() public view {
        compareOutput(0, "two", verifier.verifySumcheck(config(0), 2, 2147450880, fixture(0, "two")), false);
    }

    function testTwoPrivate() public view {
        compareOutput(1, "two", verifier.verifySumcheck(config(1), 2, 2147450880, fixture(1, "two")), false);
    }

    function testThreePublic() public view {
        compareOutput(0, "three", verifier.verifySumcheck(config(0), 3, 2147450880, fixture(0, "three")), false);
    }

    function testThreePrivate() public view {
        compareOutput(1, "three", verifier.verifySumcheck(config(1), 3, 2147450880, fixture(1, "three")), false);
    }
}

// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {GkrVerifier as G} from "../src/GkrVerifier.sol";
import {Proth192 as F} from "../src/Proth192.sol";
import {WhirVerifier as W} from "../src/WhirVerifier.sol";
import {WrapperParams as P} from "../src/generated/WrapperParams.sol";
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
        // Packed mask schedule checked by soundcalc.
        if (mode == 1) {
            c.maskParams = W.Params(
                P.MASK_LOG_DEGREE,
                P.MASK_LOG_INV_RATE,
                P.MASK_FOLDING_FACTORS,
                P.MASK_DOMAIN_SHRINK,
                P.MASK_NUM_QUERIES,
                P.MASK_GRINDING_BITS_QUERIES,
                P.MASK_NUM_OOD_SAMPLES,
                1,
                1,
                0,
                P.MASK_EXPANDED_MIN_BLINDING_DOF
            );
        }
    }

    function fixture(uint8 mode, string memory key) internal view returns (bytes memory) {
        string memory name = mode == 0 ? "public" : "private";
        string memory json = VM.readFile(string.concat("contracts/test/fixtures/gkr-", name, ".json"));
        return VM.parseJsonBytes(json, string.concat(".", key));
    }

    function terms() internal pure returns (G.Term[] memory list) {
        list = new G.Term[](2);
        list[0] = G.Term(0, 0, 1, 1);
        list[1] = G.Term(0, 2, 255, uint192(F.P - 1));
    }
}

contract GkrParityTest is GkrFixture {
    function compareOutput(uint8 mode, string memory key, G.Reduction memory r, bool lookup) private view {
        bytes memory output = abi.encodePacked(r.context, r.root, r.point, r.values);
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

// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {GkrVerifier as G} from "../src/GkrVerifier.sol";
import {Transcript as T} from "../src/Transcript.sol";
import {Goldilocks3 as F} from "../src/Goldilocks3.sol";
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
        list[0] = G.Term(0, 0, 254, F.ONE);
        list[1] = G.Term(0, 0, 1, F.ONE);
        list[2] = G.Term(0, 2, 255, F.neg(F.ONE));
    }

    function terms() internal pure returns (G.Term[] memory list) {
        list = new G.Term[](2);
        list[0] = G.Term(0, 0, 1, F.ONE);
        list[1] = G.Term(0, 2, 255, F.neg(F.ONE));
    }

    /// @dev Fixture encoding: three base ABI words per extension element.
    function words(uint256[] memory values) internal pure returns (bytes memory out) {
        uint256[] memory flat = new uint256[](3 * values.length);
        for (uint256 i; i < values.length; ++i) {
            uint256 x = values[i];
            flat[3 * i] = x >> 128;
            flat[3 * i + 1] = (x >> 64) & type(uint64).max;
            flat[3 * i + 2] = x & type(uint64).max;
        }
        out = abi.encodePacked(flat);
    }

    function words(uint256 x) internal pure returns (bytes memory) {
        return abi.encode(x >> 128, (x >> 64) & type(uint64).max, x & type(uint64).max);
    }

    function base(uint256 x) internal pure returns (uint256) {
        return F.fromBase(x);
    }
}

contract GkrParityTest is GkrFixture {
    uint256 private constant SUM = 2147450880 << 128;

    function compareOutput(uint8 mode, string memory key, G.Reduction memory r, bool lookup) private view {
        bytes32 digest;
        if (mode == 1) {
            bytes memory weights = words(r.maskWeights);
            digest = keccak256(
                abi.encodePacked(hex"01", uint32(2), T.length32(weights), weights, uint32(96), words(r.maskValue))
            );
        } else {
            assert(r.maskWeights.length == 0 && r.maskValue == 0);
        }
        bytes memory output = abi.encodePacked(r.context, digest, words(r.point), words(r.values));
        if (lookup) output = abi.encodePacked(output, words(r.selector), words(r.numerator), words(r.denominator));
        assert(keccak256(output) == keccak256(fixture(mode, string.concat(key, "Output"))));
    }

    function runZero(uint8 mode) private view {
        G.Reduction memory r = verifier.verifyZerocheck(config(mode), 3, terms(), fixture(mode, "zero"));
        compareOutput(mode, "zero", r, false);
        // Degree three over 16 variables: stride 16, so 17 * 16 reserved slots.
        assert(r.maskWeights.length == (mode == 0 ? 0 : 272));
    }

    // Binary digits of the row: the identity table evaluates to sum 2^i r_i.
    function identity(uint256[] memory point) private pure returns (uint256 t) {
        for (uint256 i; i < point.length; ++i) {
            t = F.add(t, F.scale(point[i], uint256(1) << i));
        }
    }

    function runLookup(uint8 mode) private view {
        G.Reduction memory r = verifier.verifyLogUpGkr(config(mode), fixture(mode, "lookup"));
        compareOutput(mode, "lookup", r, true);
        // Independent evaluations for the fixture's identity and reversed tables.
        uint256 t = identity(r.point);
        assert(r.values[0] == F.ONE && r.values[1] == t && r.values[2] == F.sub(base(65535), t));
    }

    function testQuintic() public view {
        for (uint8 i; i < 2; ++i) {
            G.Reduction memory r = verifier.verifyZerocheck(config(i), 3, quintic(), fixture(i, "quintic"));
            compareOutput(i, "quintic", r, false);
            // Compute the MLEs of x^k on the Boolean cube independently of
            // the prover. Adding bit j shifts x by 2^j with weight point[j].
            uint256[6] memory moments;
            moments[0] = F.ONE;
            for (uint256 j; j < 16; ++j) {
                for (uint256 k = 5; k > 0; --k) {
                    uint256 delta;
                    uint256 choose = 1;
                    for (uint256 l = 1; l <= k; ++l) {
                        choose = choose * (k + 1 - l) / l;
                        delta = F.add(delta, F.scale(moments[k - l], F.baseMul(choose, F.basePow(2, j * l))));
                    }
                    moments[k] = F.add(moments[k], F.mul(r.point[j], delta));
                }
            }
            assert(r.values[0] == moments[1] && r.values[1] == F.sub(base(65535), moments[1]));
            uint256 product = F.sub(F.scale(moments[1], 65535), moments[2]);
            assert(r.values[2] == F.add(moments[5], product));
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
        compareOutput(0, "two", verifier.verifySumcheck(config(0), 2, SUM, fixture(0, "two")), false);
    }

    function testTwoPrivate() public view {
        compareOutput(1, "two", verifier.verifySumcheck(config(1), 2, SUM, fixture(1, "two")), false);
    }

    function testThreePublic() public view {
        compareOutput(0, "three", verifier.verifySumcheck(config(0), 3, SUM, fixture(0, "three")), false);
    }

    function testThreePrivate() public view {
        compareOutput(1, "three", verifier.verifySumcheck(config(1), 3, SUM, fixture(1, "three")), false);
    }
}

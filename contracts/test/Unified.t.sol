// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {GkrFixture, VmGkr} from "./GkrParity.t.sol";
import {VmDeploy} from "./WhirHarness.sol";
import {FrontierData} from "./Phase1BHarness.sol";
import {GkrVerifier as G} from "../src/GkrVerifier.sol";
import {WhirVerifier as W} from "../src/WhirVerifier.sol";
import {N16WhirVerifier} from "../src/N16WhirVerifier.sol";
import {Transcript as T} from "../src/Transcript.sol";
import {Goldilocks3 as F} from "../src/Goldilocks3.sol";

contract UnifiedTest is GkrFixture {
    uint32 private constant OFFSET = 15 * 4096 + 3;
    event log_named_uint(string key, uint256 value);

    function column(G.Reduction memory r, uint256 index, uint256 col, uint256 fixedValue)
        private
        pure
        returns (W.Claim memory)
    {
        uint256[] memory point = new uint256[](16);
        for (uint256 i; i < 12; ++i) {
            point[i] = r.point[i];
        }
        for (uint256 i; i < 4; ++i) {
            point[12 + i] = (col >> i) & 1 == 0 ? 0 : F.ONE;
        }
        return W.Claim(point, r.values[index], fixedValue);
    }

    function reduce(uint8 mode, uint8 setup, W.Statement memory s, bytes memory zero, bytes memory lookup)
        private
        view
    {
        bytes32 params = T.paramDigest(0, mode, setup);
        bytes32 context = T.initWithParams(0, 0, mode, params, s.setupRoot, abi.encodePacked(s.witnessRoot));
        G.Config memory c = G.Config(12, mode, context);
        G.Reduction[] memory r = new G.Reduction[](2);
        r[0] = verifier.verifyZerocheck(c, 3, terms(), zero);
        r[1] = verifier.verifyLogUpGkr(c, lookup);
        (s.context, s.linear) = verifier.batchReductions(mode, r, mode == 0 ? 0 : OFFSET);
        if (mode == 0) {
            assert(s.linear.weights.length == 0);
            s.linear.offset = OFFSET;
            s.linear.weights = new uint256[](5);
            for (uint256 i; i < 5; ++i) {
                s.linear.weights[i] = F.fromBase(i + 1);
            }
        } else {
            // Degree three: 13 slots of stride 16 for the gates and sum (n + 1) * 16 over n = 1..12.
            assert(r[0].maskWeights.length == 208 && r[1].maskWeights.length == 1440);
            assert(s.linear.weights.length == 1648);
        }
        s.claims = new W.Claim[](5);
        for (uint256 i; i < 3; ++i) {
            s.claims[i] = column(r[0], i, i, 0);
        }
        uint256 table = r[1].values[1];
        if (setup == 0) {
            uint256 identity;
            for (uint256 i; i < 12; ++i) {
                identity = F.add(identity, F.scale(r[1].point[i], uint256(1) << i));
            }
            assert(identity == table);
            table = 0;
        }
        s.claims[3] = column(r[1], 0, 3, table);
        s.claims[4] = column(r[1], 2, 1, 0);
    }

    function reject(N16WhirVerifier pcs, W.Statement memory s, bytes memory proof) private {
        VmGkr(address(VM)).expectRevert();
        pcs.verifyBatch(s.context, s.witnessRoot, s.claims, s.linear, proof);
    }

    function run(string memory name, uint8 mode, uint8 setup) private {
        string memory json = VM.readFile(string.concat("contracts/test/fixtures/unified-", name, ".json"));
        W.Statement memory s;
        (s.witnessRoot, s.setupRoot) = abi.decode(VM.parseJsonBytes(json, ".roots"), (bytes32, bytes32));
        if (setup == 1) {
            s.frontier = address(new FrontierData(VM.parseJsonBytes(json, ".frontier")));
            assert(s.frontier.code.length == 16385);
        }
        N16WhirVerifier pcs = N16WhirVerifier(
            VmDeploy(address(VM))
                .deployCode("N16WhirVerifier.sol:N16WhirVerifier", abi.encode(mode, s.setupRoot, s.frontier))
        );
        bytes memory zero = VM.parseJsonBytes(json, ".zero");
        bytes memory lookup = VM.parseJsonBytes(json, ".lookup");
        bytes memory proof = VM.parseJsonBytes(json, ".proof");
        if (setup == 1) VM.cool(s.frontier);
        uint256 beforeGas = gasleft();
        reduce(mode, setup, s, zero, lookup);
        assert(pcs.verifyBatch(s.context, s.witnessRoot, s.claims, s.linear, proof));
        emit log_named_uint("GKR + WHIR including external calls", beforeGas - gasleft());
        if (setup == 1) {
            proof[23] ^= 0x01;
            reject(pcs, s, proof);
            proof[23] ^= 0x01;
        }
        s.linear.value ^= 1;
        reject(pcs, s, proof);
        s.linear.value ^= 1;
        s.linear.weights[2] ^= 1;
        reject(pcs, s, proof);
        s.linear.weights[2] ^= 1;
        // A noncanonical weight coefficient is rejected before any coin.
        uint256 kept = s.linear.weights[2];
        s.linear.weights[2] = F.P << 64;
        VM.expectRevert(F.NonCanonical.selector);
        pcs.verifyBatch(s.context, s.witnessRoot, s.claims, s.linear, proof);
        s.linear.weights[2] = kept;
        s.linear.offset ^= 1;
        reject(pcs, s, proof);
        s.linear.offset = 65535;
        VM.expectRevert(W.InvalidClaim.selector);
        pcs.verifyBatch(s.context, s.witnessRoot, s.claims, s.linear, proof);
        VmGkr(address(VM)).expectRevert();
        pcs.verify(s.context, s.witnessRoot, s.claims, proof);
    }

    function testSetupPolicyBinding() external {
        // Changing only the setup policy must already invalidate the first reduction.
        string memory json = VM.readFile("contracts/test/fixtures/unified-single-private.json");
        (bytes32 witness, bytes32 fixedRoot) = abi.decode(VM.parseJsonBytes(json, ".roots"), (bytes32, bytes32));
        bytes memory zero = VM.parseJsonBytes(json, ".zero");
        bytes32 other = T.initWithParams(0, 0, 1, T.paramDigest(0, 1, 1), fixedRoot, abi.encodePacked(witness));
        VM.expectRevert(G.Relation.selector);
        verifier.verifyZerocheck(G.Config(12, 1, other), 3, terms(), zero);
    }

    function testDirectEval() external {
        run("single", 0, 0);
    }

    function testDirectEvalPrivate() external {
        run("single-private", 1, 0);
    }

    function testCommittedTree() external {
        run("dual", 0, 1);
    }

    function testCommittedTreePrivate() external {
        run("dual-private", 1, 1);
    }
}

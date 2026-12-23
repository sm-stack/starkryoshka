// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {N16WhirVerifier} from "../src/N16WhirVerifier.sol";
import {WhirVerifier as W} from "../src/WhirVerifier.sol";
import {Goldilocks3 as F} from "../src/Goldilocks3.sol";
import {WrapperParams as P} from "../src/generated/WrapperParams.sol";
import {MerkleMultiProof as M} from "../src/MerkleMultiProof.sol";
import {FrontierData, VmPhase1B} from "./Phase1BHarness.sol";

interface VmDeploy {
    function deployCode(string calldata artifact, bytes calldata args) external returns (address);
}

/// Test boundary only. Production callers must pin the parameters and setup.
contract WhirHarness {
    function check(W.Params memory p, W.Statement memory s, bytes calldata proof) external view returns (bool) {
        return W.verify(p, s, proof);
    }
}

abstract contract WhirFixture {
    VmPhase1B internal constant VM = VmPhase1B(address(uint160(uint256(keccak256("hevm cheat code")))));
    WhirHarness internal harness = new WhirHarness();

    struct Vector {
        W.Params params;
        W.Statement statement;
        bytes proof;
    }

    // Load creation code from Foundry so test runtimes also fit EIP-170.
    function deployPinned(Vector memory v) internal returns (N16WhirVerifier) {
        return N16WhirVerifier(
            VmDeploy(address(VM))
                .deployCode(
                    "N16WhirVerifier.sol:N16WhirVerifier",
                    abi.encode(v.params.mode, v.statement.setupRoot, v.statement.frontier)
                )
        );
    }

    function ext(uint256[12] memory w, uint256 at) internal pure returns (uint256) {
        return w[at] << 128 | w[at + 1] << 64 | w[at + 2];
    }

    function load(string memory name, bool production, uint8 mode, uint8 batch, uint8 depth)
        internal
        returns (Vector memory v)
    {
        string memory data = VM.readFile(string.concat("contracts/test/fixtures/whir-", name, ".json"));
        v.params = W.Params(
            P.N16_LOG_DEGREE,
            P.N16_LOG_INV_RATE,
            P.N16_FOLDING_FACTORS,
            P.N16_DOMAIN_SHRINK,
            P.N16_NUM_QUERIES,
            P.N16_GRINDING_BITS_QUERIES,
            P.N16_NUM_OOD_SAMPLES,
            batch,
            mode,
            depth,
            mode == 0 ? P.N16_MIN_BLINDING_DOF : P.N16_EXPANDED_MIN_BLINDING_DOF
        );
        if (!production) {
            // The production blinding budget covers the smaller fast exposure.
            v.params.queries = hex"0403";
            v.params.grinding = hex"0808";
        }
        W.Statement memory s;
        (s.witnessRoot, s.setupRoot) = abi.decode(VM.parseJsonBytes(data, ".roots"), (bytes32, bytes32));
        uint256[12] memory values = abi.decode(VM.parseJsonBytes(data, ".values"), (uint256[12]));
        s.claims = new W.Claim[](2);
        for (uint256 i; i < 2; ++i) {
            uint256[] memory point = new uint256[](16);
            for (uint256 j; j < 16; ++j) {
                point[j] = F.fromBase(2 + 17 * i + j);
            }
            s.claims[i] = W.Claim(point, ext(values, 6 * i), ext(values, 6 * i + 3));
        }
        if (depth != 0) {
            s.frontier = address(new FrontierData(VM.parseJsonBytes(data, ".frontier")));
            s.codeHash = s.frontier.codehash;
            assert(M.verifyFrontierContract(s.frontier, s.codeHash, 1, 128, s.setupRoot));
            VM.cool(s.frontier);
        }
        v.statement = s;
        v.proof = VM.parseJsonBytes(data, ".proof");
    }
}

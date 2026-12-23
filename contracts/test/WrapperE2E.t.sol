// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {IWrapperVerifier} from "../src/IWrapperVerifier.sol";
import {MiniVerifier} from "../src/WrapperVerifier.sol";
import {GkrVerifier as G} from "../src/GkrVerifier.sol";
import {WhirVerifier as W} from "../src/WhirVerifier.sol";
import {N16WhirVerifier} from "../src/N16WhirVerifier.sol";
import {FrontierData} from "../src/FrontierData.sol";
import {VmPhase1B} from "./Phase1BHarness.sol";
import {VmDeploy} from "./WhirHarness.sol";
import {VmGkr} from "./GkrParity.t.sol";

interface VmE2E {
    function envOr(string calldata key, bool fallbackValue) external view returns (bool);
    function etch(address target, bytes calldata runtime) external;
}

/// @dev INSECURE. These two contracts exist only in the test tree.
contract FastWhir is N16WhirVerifier {
    constructor(uint8 mode_, bytes32 root, address data) N16WhirVerifier(mode_, root, data) {}

    function schedule() internal view override returns (W.Params memory p) {
        p = super.schedule();
        // The production blinding budget covers the smaller fast exposure.
        p.queries = hex"0403";
        p.grinding = hex"0808";
    }
}

contract FastWrapper is MiniVerifier {
    constructor(uint8 mode, uint8 setup, G gkr, N16WhirVerifier pcs)
        MiniVerifier(mode, setup, gkr, pcs, keccak256(abi.encodePacked(VERSION, "/test-only-8")))
    {}
}

abstract contract WrapperFixture {
    VmPhase1B internal constant VM = VmPhase1B(address(uint160(uint256(keccak256("hevm cheat code")))));

    struct Case {
        IWrapperVerifier verifier;
        bytes32 key;
        bytes32 output;
        bytes proof;
        address frontier;
    }

    function load(uint8 mode, uint8 setup, bool production) internal returns (Case memory x) {
        string memory file = string.concat(
            "contracts/test/fixtures/e2e-",
            production ? "n16-" : "fast-",
            setup == 0 ? "direct" : "tree",
            mode == 0 ? ".json" : "-zk.json"
        );
        string memory json = VM.readFile(file);
        x.key = bytes32(VM.parseJsonBytes(json, ".programVkey"));
        x.output = bytes32(VM.parseJsonBytes(json, ".publicValuesHash"));
        x.proof = VM.parseJsonBytes(json, ".proof");
        bytes32 root = bytes32(VM.parseJsonBytes(json, ".setupRoot"));
        if (setup == 1) {
            x.frontier = address(new FrontierData(VM.parseJsonBytes(json, ".frontier")));
            assert(x.frontier.code.length == 16385);
        }
        address gkr = VmGkr(address(VM)).deployCode("GkrVerifier.sol:GkrVerifier");
        VmDeploy deployer = VmDeploy(address(VM));
        address pcs = deployer.deployCode(
            production ? "N16WhirVerifier.sol:N16WhirVerifier" : "WrapperE2E.t.sol:FastWhir",
            abi.encode(mode, root, x.frontier)
        );
        address wrapper = deployer.deployCode(
            production ? "WrapperVerifier.sol:WrapperVerifier" : "WrapperE2E.t.sol:FastWrapper",
            abi.encode(mode, setup, gkr, pcs)
        );
        assert(wrapper.code.length <= 24576 && pcs.code.length <= 24576 && gkr.code.length <= 24576);
        assert(MiniVerifier(wrapper).PARAM_DIGEST() == bytes32(VM.parseJsonBytes(json, ".params")));
        x.verifier = IWrapperVerifier(wrapper);
        VM.cool(gkr);
        VM.cool(pcs);
        if (setup == 1) VM.cool(x.frontier);
    }
}

contract WrapperE2ETest is WrapperFixture {
    event log_named_uint(string key, uint256 value);

    function run(uint8 mode, uint8 setup) private {
        Case memory x = load(mode, setup, VmE2E(address(VM)).envOr("WRAPPER_N16", false));
        uint256 beforeGas = gasleft();
        assert(x.verifier.verify(0, x.key, x.output, x.proof));
        emit log_named_uint("verify gas", beforeGas - gasleft());
        bytes memory data = abi.encodeCall(IWrapperVerifier.verify, (0, x.key, x.output, x.proof));
        uint256 tokens;
        for (uint256 i; i < data.length; ++i) {
            tokens += data[i] == 0 ? 1 : 4;
        }
        emit log_named_uint("proof bytes", x.proof.length);
        emit log_named_uint("tx bytes", data.length);
        emit log_named_uint("calldata gas", tokens * 4);
        emit log_named_uint("Pectra floor", 21000 + tokens * 10);
        emit log_named_uint("Pectra all-nonzero floor", 21000 + 40 * data.length);
        emit log_named_uint("Glamsterdam floor", 21000 + 64 * data.length);
    }

    function testDirect() public {
        run(0, 0);
    }

    function testDirectZk() public {
        run(1, 0);
    }

    function testTree() public {
        run(0, 1);
    }

    function testTreeZk() public {
        run(1, 1);
    }
}

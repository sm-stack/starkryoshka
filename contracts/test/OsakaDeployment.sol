// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Dispatch} from "../contracts/Dispatch.sol";
import {ProgramChainRegistry} from "../contracts/src/ProgramChainRegistry.sol";
import {STAGE_B_RVM_CORE_HASH} from "./generated/StageBRvmCoreHash.sol";
import {REDUCTION, OPENING} from "./generated/Targets.sol";
import {StageBVmlessDeploy} from "./generated/StageBVmlessDeploy.sol";
import {VmlessOpeningDeploy} from "./generated/VmlessOpeningDeploy.sol";

/// @dev Gas of the last call from the test. In isolation this is its transaction without the intrinsic gas.
struct Gas {
    uint64 gasLimit;
    uint64 gasTotalUsed;
    uint64 gasMemoryUsed;
    int64 gasRefunded;
    uint64 gasRemaining;
}

interface Vm {
    function readFile(string calldata) external view returns (string memory);
    function readFileBinary(string calldata) external view returns (bytes memory);
    function parseJsonString(string calldata, string calldata) external pure returns (string memory);
    function parseBytes32(string calldata) external pure returns (bytes32);
    function parseAddress(string calldata) external pure returns (address);
    function parseJsonBytes32(string calldata, string calldata) external pure returns (bytes32);
    function parseJsonBytes32Array(string calldata, string calldata) external pure returns (bytes32[] memory);
    function parseJsonKeys(string calldata, string calldata) external pure returns (string[] memory);
    function parseJsonUint(string calldata, string calldata) external pure returns (uint256);
    function parseJsonUintArray(string calldata, string calldata) external pure returns (uint256[] memory);
    function lastCallGas() external view returns (Gas memory);
    function expectRevert(bytes4) external;
    function mockCall(address, bytes calldata, bytes calldata) external;
    function store(address, bytes32, bytes32) external;
    function clearMockedCalls() external;
}

Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

/// @notice Deploys the frozen Tarn verifier and checks it against the release manifest.
abstract contract OsakaDeployment {
    string constant CORE = "../core/l1-verifier/fixtures/";
    event log_named_uint(string name, uint256 value);

    function deployRegistry() internal returns (ProgramChainRegistry) {
        // These files use relative generated imports and must retain their solc source paths.
        checkSource("Dispatch.sol", "Dispatch.sol");
        checkSource("src/ProgramChainRegistry.sol", "registry/ProgramChainRegistry.sol");
        address reduction = address(StageBVmlessDeploy.deploy());
        address opening = address(VmlessOpeningDeploy.deploy());
        address dispatch = address(new Dispatch());
        string memory manifest = vm.readFile("../tarn/l1-verifier/MANIFEST.json");
        require(reduction == REDUCTION && opening == OPENING, "dispatch targets");
        checkRuntime(manifest, ".runtimes.Dispatch", dispatch);
        checkBundle(manifest, "StageBVmless", reduction);
        checkBundle(manifest, "VmlessOpening", opening);
        return new ProgramChainRegistry(address(this), dispatch, STAGE_B_RVM_CORE_HASH);
    }

    function checkSource(string memory local, string memory original) private view {
        bytes memory frozen = vm.readFileBinary(string.concat("../tarn/l1-verifier/contracts/", original));
        require(keccak256(vm.readFileBinary(string.concat("contracts/", local))) == keccak256(frozen), local);
    }

    function checkRuntime(string memory manifest, string memory path, address deployed) private view {
        string memory hash = vm.parseJsonString(manifest, string.concat(path, ".keccak256"));
        require(deployed.codehash == vm.parseBytes32(string.concat("0x", hash)), path);
    }

    function checkBundle(string memory manifest, string memory name, address main) private view {
        string memory prefix = string.concat('.runtimes["', name, "/");
        string memory path = string.concat(prefix, name, '"]');
        string memory satellite = string.concat(prefix, 'sat_0"]');
        require(main == pinnedAddress(manifest, path), "main address");
        checkRuntime(manifest, path, main);
        checkRuntime(manifest, satellite, pinnedAddress(manifest, satellite));
    }

    function pinnedAddress(string memory manifest, string memory path) private pure returns (address) {
        string memory addr = vm.parseJsonString(manifest, string.concat(path, ".address"));
        return vm.parseAddress(string.concat("0x", addr));
    }
}

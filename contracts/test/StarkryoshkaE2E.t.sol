// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.28;

import {Dispatch} from "../contracts/Dispatch.sol";
import {ProgramChainRegistry} from "../contracts/src/ProgramChainRegistry.sol";
import {IProgramChainRegistry} from "../contracts/src/IProgramChainRegistry.sol";
import {STAGE_B_RVM_CORE_HASH} from "./generated/StageBRvmCoreHash.sol";
import {REDUCTION, OPENING} from "./generated/Targets.sol";
import {StageBVmlessDeploy} from "./generated/StageBVmlessDeploy.sol";
import {VmlessOpeningDeploy} from "./generated/VmlessOpeningDeploy.sol";

interface Vm {
    function readFile(string calldata) external view returns (string memory);
    function readFileBinary(string calldata) external view returns (bytes memory);
    function parseJsonString(string calldata, string calldata) external pure returns (string memory);
    function parseBytes32(string calldata) external pure returns (bytes32);
    function parseAddress(string calldata) external pure returns (address);
    function parseJsonBytes32(string calldata, string calldata) external pure returns (bytes32);
    function parseJsonBytes32Array(string calldata, string calldata) external pure returns (bytes32[] memory);
    function expectRevert(bytes4) external;
    function mockCall(address, bytes calldata, bytes calldata) external;
    function clearMockedCalls() external;
}

Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

contract StarkryoshkaE2E {
    string constant CORE = "../core/l1-verifier/fixtures/";
    ProgramChainRegistry registry;
    event log_named_uint(string name, uint256 value);

    struct Route {
        string name;
        uint8 id;
        uint32 index;
        bytes32 vk;
        bytes32 pvh;
        bytes32 chainKey;
        bytes proof;
    }

    function setUp() public {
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
        registry = new ProgramChainRegistry(address(this), dispatch, STAGE_B_RVM_CORE_HASH);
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

    function testEightRoutesOnOneDeployment() public {
        Route[8] memory routes;
        routes[0] = load("leanvm", 3, 0);
        routes[1] = load("production", 3, 1);
        routes[2] = load("counter", 3, 2);
        routes[3] = load("leanpcs", 3, 3);
        routes[4] = load("gkr_keccak", 3, 4);
        routes[5] = load("sdk_blueprint", 3, 5);
        routes[6] = load("zisk", 0, 0);
        routes[7] = load("sp1", 1, 0);

        // Give the single-chain VMs a second real chain for the wrong-index checks.
        bytes32[] memory alternate = registry.chain(3, 0);
        registry.addChain(0, alternate);
        registry.addChain(1, alternate);
        for (uint256 i; i < routes.length; ++i) {
            // Fresh call memory for comparable gasleft measurements on the same registry.
            this.exercise(routes[i]);
        }
    }

    function load(string memory name, uint8 id, uint32 index) private returns (Route memory r) {
        r.name = name;
        r.id = id;
        r.index = index;
        string memory base = id == 3 ? CORE : string.concat("../adapters/", name, "-verifier/fixtures/");
        r.proof = vm.readFileBinary(string.concat(base, id == 3 ? "vmless/" : "", name, ".bin"));
        require(r.proof.length > 0 && r.proof.length < 40000, "proof length");
        bytes32[] memory programs;
        if (id == 3 && (index == 1 || index == 2)) {
            string memory info = vm.readFile(string.concat(CORE, "registry.json"));
            programs = new bytes32[](2);
            programs[0] = vm.parseJsonBytes32(info, index == 1 ? ".adapter" : ".counterAdapter");
            programs[1] = vm.parseJsonBytes32(info, index == 1 ? ".shrink" : ".counterShrink");
            r.vk = vm.parseJsonBytes32(info, index == 1 ? ".vk" : ".counterVk");
        } else {
            string memory info = vm.readFile(string.concat(base, name, ".json"));
            programs = vm.parseJsonBytes32Array(info, ".programs");
            require(programs.length == 3, "chain length");
            r.vk = vm.parseJsonBytes32(info, ".vk");
            r.pvh = vm.parseJsonBytes32(info, ".pvh");
            r.chainKey = vm.parseJsonBytes32(info, ".v");
        }
        if (id == 3) {
            bytes memory raw = vm.readFileBinary(string.concat(CORE, name, ".statement"));
            require(raw.length == 65 && uint8(raw[0]) == id, "statement");
            bytes32 chainKey;
            bytes32 pvh;
            assembly ("memory-safe") {
                chainKey := mload(add(raw, 33))
                pvh := mload(add(raw, 65))
            }
            if (programs.length == 3) require(r.chainKey == chainKey && r.pvh == pvh, "metadata");
            r.chainKey = chainKey;
            r.pvh = pvh;
        }
        require(registry.addChain(id, programs) == index, "index");
        require(registry.register(id, index, r.vk) == r.chainKey, "registration");
        // Mirror the entry so changing only the VM ID reaches proof verification.
        require(registry.addChain(id + 16, programs) == index, "mirror index");
        require(registry.register(id + 16, index, r.vk) == r.chainKey, "mirror key");
    }

    function exercise(Route memory r) external {
        ProgramChainRegistry verifier = registry;
        uint256 start = gasleft();
        bool valid = verifier.verifyFor(r.id, r.index, r.vk, r.pvh, r.proof);
        uint256 used = start - gasleft();
        require(valid, "verifyFor");
        emit log_named_uint(string.concat(r.name, " verifyFor gas"), used);
        (uint32 index, bytes32 vk) = verifier.verify(r.id, r.chainKey, r.pvh, r.proof);
        require(index == r.index && vk == r.vk, "reverse lookup");

        bytes32 wrong = r.vk ^ bytes32(uint256(1));
        require(verifier.register(r.id, r.index, wrong) != r.chainKey);
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        verifier.verifyFor(r.id, r.index, wrong, r.pvh, r.proof);
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        verifier.verifyFor(r.id, r.index, r.vk, r.pvh ^ bytes32(uint256(1)), r.proof);
        uint32 other = r.index == 0 ? 1 : 0;
        require(verifier.register(r.id, other, r.vk) != r.chainKey);
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        verifier.verifyFor(r.id, other, r.vk, r.pvh, r.proof);
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        verifier.verifyFor(r.id + 16, r.index, r.vk, r.pvh, r.proof);

        bytes memory proof = r.proof;
        uint256[6] memory offsets = [uint256(0), 32 + 3840, 32 + 5007, 32 + 5008, proof.length - 336, proof.length - 1];
        for (uint256 i; i < offsets.length; ++i) {
            proof[offsets[i]] ^= 0x01;
            reject(r, proof);
            proof[offsets[i]] ^= 0x01;
        }
        reject(r, bytes.concat(proof, bytes32(0)));
        assembly ("memory-safe") {
            mstore(proof, sub(mload(proof), 1))
        }
        reject(r, proof);
        reject(r, hex"");
    }

    function reject(Route memory r, bytes memory proof) private {
        vm.expectRevert(IProgramChainRegistry.InvalidProof.selector);
        registry.verifyFor(r.id, r.index, r.vk, r.pvh, proof);
    }
}

contract DispatchReturnTest {
    bytes32 constant MAGIC = keccak256("starkryoshka/vmless/opening/ok/v1");

    function testExactMagicOnly() public {
        Dispatch dispatch = new Dispatch();
        reply(dispatch, 2368, abi.encode(MAGIC), true);
        reply(dispatch, 2367, abi.encode(MAGIC), false);
        reply(dispatch, 2369, abi.encode(MAGIC), false);
        reply(dispatch, 2368, abi.encode(uint256(1)), false);
        reply(dispatch, 2368, abi.encode(MAGIC ^ bytes32(uint256(1))), false);
        reply(dispatch, 2368, hex"", false);
        reply(dispatch, 2368, abi.encodePacked(bytes31(MAGIC)), false);
        reply(dispatch, 2368, abi.encodePacked(MAGIC, hex"00"), false);
    }

    function reply(Dispatch dispatch, uint256 width, bytes memory data, bool expected) private {
        vm.mockCall(REDUCTION, hex"", new bytes(width));
        vm.mockCall(OPENING, hex"", data);
        (bool ok, bytes memory result) = address(dispatch).staticcall(hex"12345678");
        vm.clearMockedCalls();
        require(ok == expected, "opening status");
        if (ok) require(result.length == 32 && abi.decode(result, (uint256)) == 1, "registry result");
    }
}

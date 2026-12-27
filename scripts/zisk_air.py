"""Export the fixed PIL quotient program and the FRI evaluation map from ZisK 1.4."""

from hashlib import sha256
from pathlib import Path
import re
import struct
import sys


def compile_air(path):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != "e7858ae18cce50e198819c4d892c29e3719e31e9afe72f7f725e1305903c9dd9":
        raise ValueError("expected zisk-verifier 1.4.0-alpha src/poseidon2/vadcop_final.rs")
    source = raw.decode()
    constants = []

    def operand(expr):
        if expr.startswith("Goldilocks::new("):
            value = int(expr.removeprefix("Goldilocks::new(").removesuffix(")"))
            if value not in constants:
                constants.append(value)
            return 256 + constants.index(value)
        name, idx = expr.removesuffix("]").split("[")
        return {"tmp_3": 0, "evals": 45, "_publics": 175, "challenges": 244, "zi": 255}[name] + int(idx)

    code = bytearray()
    for line in source.splitlines():
        if not line.startswith("    tmp_3["):
            continue
        dst, rhs = line.strip().removesuffix(";").split(" = ")
        if ".sub_from_scalar(" in rhs:
            right, left = rhs.removesuffix(")").split(".sub_from_scalar(")
            op = "-"
        else:
            left, op, right = rhs.split()
        code.extend(struct.pack("<BBHH", operand(dst), "+-*".index(op), operand(left), operand(right)))

    refs = re.findall(r"FriEvalRef::new\((\d+), (\d+), (\d+), (\d+)\)", source)
    if len(refs) != 130 or len(code) != 6 * 3378:
        raise ValueError((len(refs), len(code) // 6))
    sizes = [line.count("FriEvalRef::new") for line in source.splitlines() if "FriEvalGroup {" in line]
    out = Path(__file__).resolve().parents[1] / "crates/zisk-verifier/src"
    (out / "quotient.bin").write_bytes(code)
    (out / "constants.bin").write_bytes(b"".join(struct.pack("<Q", x) for x in constants))
    (out / "openings.bin").write_bytes(bytes(sizes) + bytes(int(x) for ref in refs for x in ref))


if __name__ == "__main__":
    compile_air(Path(sys.argv[1]))

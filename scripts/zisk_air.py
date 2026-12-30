"""Export and check the fixed PIL quotient and FRI tables from ZisK 1.4."""

from hashlib import sha256
from pathlib import Path
import re
import struct
import sys


TABLES = Path(__file__).resolve().parents[1] / "adapters/zisk-verifier/src"
PINS = {
    "constants.bin": "8d24a2d89a675e5d555fdaa0a6f7235e5ad6c30d4566f84ec380a94e2cfef64e",
    "quotient.bin": "179c85d80eebc797f770191d436a861d975fa0d7df615d55654f88567f03e76a",
    "openings.bin": "d1e517e12c6672786045a9e658d4f2a7d1243471a8693f1cc4e5bdc49925abc5",
}
# Check the source bank *before* flattening. E.g. zi[1] would alias literal 0.
BANKS = {"tmp_3": (0, 45), "evals": (45, 130), "_publics": (175, 69),
         "challenges": (244, 3), "zi": (255, 1)}
WIDTHS = (47, 48, 12, 21)


def check_pins(tables):
    for name, digest in PINS.items():
        if sha256(tables[name]).hexdigest() != digest:
            raise ValueError(f"unexpected SHA-256 for {name}")


def register(expr):
    match = re.fullmatch(r"(\w+)\[(\d+)\]", expr)
    if not match or match[1] not in BANKS:
        raise ValueError(f"unknown operand {expr}")
    start, count = BANKS[match[1]]
    if int(match[2]) >= count:
        raise ValueError(f"operand out of bounds {expr}")
    return start + int(match[2])


def openings(source):
    refs = []
    sizes = []
    for line in source.splitlines():
        if "FriEvalGroup {" not in line:
            continue
        if f"opening: {len(sizes)}," not in line:
            raise ValueError("FRI groups out of order")
        group = re.findall(r"FriEvalRef::new\((\d+), (\d+), (\d+), (\d+)\)", line)
        if not group or len(group) != line.count("FriEvalRef::new"):
            raise ValueError("invalid FRI group")
        sizes.append(len(group))
        for fields in group:
            bucket, offset, dim, column = map(int, fields)
            if (bucket >= len(WIDTHS) or dim not in (1, 3)
                    or offset + dim > WIDTHS[bucket] or column >= 130):
                raise ValueError(f"FRI reference out of bounds {fields}")
            refs.extend((bucket, offset, dim, column))
    if len(sizes) != 5 or sum(sizes) != 130 or source.count("FriEvalRef::new") != 130:
        raise ValueError(f"invalid FRI sizes {sizes}")
    return bytes(sizes + refs)


def compile_air(path):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != "e7858ae18cce50e198819c4d892c29e3719e31e9afe72f7f725e1305903c9dd9":
        raise ValueError("expected zisk-verifier 1.4.0-alpha src/poseidon2/vadcop_final.rs")
    source = raw.decode()
    constants = []

    def operand(expr):
        literal = re.fullmatch(r"Goldilocks::new\((\d+)\)", expr)
        if not literal:
            return register(expr)
        value = int(literal[1])
        if value >= 2**64 - 2**32 + 1:
            raise ValueError("noncanonical Goldilocks constant")
        if value not in constants:
            constants.append(value)
        return 256 + constants.index(value)

    code = bytearray()
    for line in source.splitlines():
        if not line.startswith("    tmp_3["):
            continue
        dst, rhs = line.strip().removesuffix(";").split(" = ")
        target = register(dst)
        if target >= 45:
            raise ValueError(f"invalid temporary {dst}")
        if ".sub_from_scalar(" in rhs:
            right, left = rhs.removesuffix(")").split(".sub_from_scalar(")
            op = "-"
        else:
            left, op, right = rhs.split()
        code.extend(struct.pack("<BBHH", target, "+-*".index(op), operand(left), operand(right)))

    if len(code) != 6 * 3378 or len(constants) != 192:
        raise ValueError("unexpected quotient shape")
    tables = {
        "quotient.bin": code,
        "constants.bin": b"".join(struct.pack("<Q", x) for x in constants),
        "openings.bin": openings(source),
    }
    check_pins(tables)
    for name, data in tables.items():
        (TABLES / name).write_bytes(data)


if __name__ == "__main__":
    if sys.argv[1:] == ["--check"]:
        check_pins({name: (TABLES / name).read_bytes() for name in PINS})
    else:
        compile_air(Path(sys.argv[1]))

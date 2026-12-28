"""Generate or check the shared Poseidon2 constants."""
import argparse
import sys
from pathlib import Path

from . import poseidon2

ROOT = Path(__file__).resolve().parents[2]


def generate(check=False):
    path = ROOT / "crates/field/src/poseidon2_keys.rs"
    source = poseidon2.rust_keys()
    if check:
        if path.read_bytes() != source.encode():
            raise ValueError(f"stale generated parameters: {path}")
    else:
        path.write_text(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="fail on stale output without writing"
    )
    try:
        generate(parser.parse_args().check)
    except (OSError, TypeError, ValueError) as exc:
        sys.exit(f"codegen: {exc}")


if __name__ == "__main__":
    main()

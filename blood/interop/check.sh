#!/bin/sh
# Live comparison of the Blood packages with the Rust crates: same vectors, same proofs, and each side
# verifies what the other one proves. Usage: interop/check.sh [SEED...]
set -eu
cd "$(dirname "$0")/.."
out=../target/blood-interop
cargo build --release --offline -j 4 --manifest-path interop/rust/Cargo.toml --target-dir "$out"
# Without link-time optimization, calls between compilation shards are not inlined.
blood build interop.main --lto thin -o "$out/interop"
rust=$out/release/blood-interop
blood=$out/interop

same() {
    "$rust" "$@" > "$out/rust.txt"
    "$blood" "$@" > "$out/blood.txt"
    cmp "$out/rust.txt" "$out/blood.txt"
}
same vectors
cmp "$out/rust.txt" interop/fixtures/vectors.txt
echo "vectors: $(wc -l < "$out/rust.txt" | tr -d ' ') lines are the same"
same prove 1
cmp "$out/rust.txt" interop/fixtures/proofs.txt
for seed in "${@:-2027}"; do
    same prove "$seed"
    echo "seed $seed, Rust to Blood: $("$blood" verify < "$out/rust.txt")"
    echo "seed $seed, Blood to Rust: $("$rust" verify < "$out/blood.txt")"
done

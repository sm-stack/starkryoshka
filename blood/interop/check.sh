#!/bin/sh
# Live comparison of the Blood packages with the Rust crates: same vectors, same proofs, and each side
# verifies what the other one proves. Usage: interop/check.sh [SEED...]
set -eu
cd "$(dirname "$0")/.."
out=../target/blood-interop
# Client proofs have fresh masks. This backend gives Rust the fixed bytes that Blood takes from a layer.
RUSTFLAGS='--cfg getrandom_backend="custom"' \
    cargo build --release --offline -j 4 --manifest-path interop/rust/Cargo.toml --target-dir "$out"
# The command line of the main workspace, whose lockfile stays as it is.
RUSTFLAGS='--cfg getrandom_backend="custom"' \
    cargo build --release --offline --locked -j 4 -p starkryoshka-cli --manifest-path ../Cargo.toml --target-dir "$out"
# Without link-time optimization, calls between compilation shards are not inlined.
blood build interop.main --lto thin -o "$out/interop"
blood build cli.main --lto thin -o "$out/cli"
rust=$out/release/blood-interop
blood=$out/interop

# Both sides run at the same time.
same() {
    "$rust" "$@" > "$out/rust.txt" &
    job=$!
    "$blood" "$@" > "$out/blood.txt"
    wait "$job"
    cmp "$out/rust.txt" "$out/blood.txt"
}
# One after the other, as each needs 3.5 GB of memory and all cores.
same_in_turn() {
    "$rust" "$@" > "$out/rust.txt"
    "$blood" "$@" > "$out/blood.txt"
    cmp "$out/rust.txt" "$out/blood.txt"
}
# Each side checks the records in the other one's output, at the same time. A record has at least two
# fields, other lines are vectors.
cross() {
    awk 'NF > 2' "$out/rust.txt" > "$out/rust_records.txt"
    awk 'NF > 2' "$out/blood.txt" > "$out/blood_records.txt"
    "$blood" verify < "$out/rust_records.txt" > "$out/to_blood.txt" &
    job=$!
    "$rust" verify < "$out/blood_records.txt" > "$out/to_rust.txt"
    wait "$job"
    echo "$1, Rust to Blood: $(cat "$out/to_blood.txt")"
    echo "$1, Blood to Rust: $(cat "$out/to_rust.txt")"
}
same vectors
cmp "$out/rust.txt" interop/fixtures/vectors.txt
echo "vectors: $(wc -l < "$out/rust.txt" | tr -d ' ') lines are the same"
same prove 1
cmp "$out/rust.txt" interop/fixtures/proofs.txt
same_in_turn client-proofs 1
"$rust" digests < "$out/rust.txt" | cmp - interop/fixtures/client_proofs.txt
for part in whir beep membership rvm; do
    same core-proofs "$part" 1
    "$rust" digests < "$out/rust.txt" | cmp - "interop/fixtures/${part}_proofs.txt"
done
# The bridges of leanVM, leanPCS and the Keccak GKR, and both aggregates above them up to the fixed core of the L1 verifier. Each
# side takes about four minutes, so a run without arguments has one seed of them.
for seed in 1 "$@"; do
    same_in_turn core-proofs bridges "$seed"
    [ "$seed" != 1 ] || "$rust" digests < "$out/rust.txt" | cmp - interop/fixtures/bridges_proofs.txt
    cross "bridges, seed $seed"
done
# The chains of ZisK and SP1 start from the one proof of each that is checked in, so no seed changes them. That of SP1 needs
# 3.5 GB of memory.
for part in zisk sp1; do
    same_in_turn core-proofs "$part" 1
    "$rust" digests < "$out/rust.txt" | cmp - "interop/fixtures/${part}_proofs.txt"
    cross "$part"
done
python3 -I interop/cli_check.py "$out/release/starkryoshka" "$out/cli" "$out/cli-files"
for seed in "${@:-2027}"; do
    same prove "$seed"
    cross "seed $seed"
    # Everything about the leanVM guest's 2^23 words: witnesses, counts, aggregate proofs and openings.
    same guest "$seed"
    echo "guest: $(wc -l < "$out/rust.txt" | tr -d ' ') lines are the same"
    cross "guest, seed $seed"
    # leanPCS, memberships, circuits and leanSPHINCS signatures, in every suite.
    same_in_turn client-proofs "$seed"
    cross "client, seed $seed"
    # Openings of WHIR and BEEP, membership proofs with every cell of their recorded verification, and the recursive machine
    # up to the fixed core of the L1 verifier.
    for part in whir beep membership rvm; do
        same core-proofs "$part" "$seed"
        cross "$part, seed $seed"
    done
    # A chain from a random start up to the proof that the contract verifies.
    same_in_turn core-proofs l1 "$seed"
    cross "l1, seed $seed"
done
# A value that the witness recorder tags must not be read outside it. Blood cannot catch a trap in a test.
for kind in limb limbs bytes equal inverse; do
    status=0
    "$blood" trap "$kind" > "$out/trap.txt" 2> /dev/null || status=$?
    [ "$status" -eq 101 ] && [ "$(cat "$out/trap.txt")" = reading ] || { echo "reading a tagged value ($kind) exits with $status"; exit 1; }
done
echo "untracked reads of tagged values trap"

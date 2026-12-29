PYTHON ?= python3
export PYTHONDONTWRITEBYTECODE = 1
export RUST_TEST_THREADS = 1
export CARGO_BUILD_JOBS = 1

.NOTPARALLEL:
.PHONY: check verifier test ci osaka

check: verifier
	cargo fmt --all --check
	cargo fmt --manifest-path crates/prover-isa/Cargo.toml --check
	cargo clippy --locked --manifest-path crates/prover-isa/Cargo.toml --target-dir "$${CARGO_TARGET_DIR:-target}" -- -D warnings
	cargo clippy --locked --release -j 1 --workspace --all-targets --all-features -- -D warnings
	cargo check --locked --release -j 1 --workspace --no-default-features --lib
	$(PYTHON) scripts/vmless.py sources
	$(PYTHON) scripts/zisk_air.py --check
	PYTHONPATH=soundcalc $(PYTHON) -m soundcalc_wrapper.codegen --check

# Separate Cargo invocations keep all-feature workspace builds out of this graph.
verifier:
	cargo build --locked --release -j 1 -p starkryoshka-cli
	"$${CARGO_TARGET_DIR:-target}/release/starkryoshka" verify all
	@set -e; for selection in '-p starkryoshka-cli' '--workspace --no-default-features'; do \
		tree=$$(cargo tree --locked $$selection --edges normal,build --prefix none); \
		if printf '%s\n' "$$tree" | grep -E '^(starkryoshka-prover-isa|wide|bytemuck|rayon|tempfile|getrandom) '; then \
			echo "Prover dependency in verifier graph ($$selection)" >&2; exit 1; \
		fi; \
	done

test:
	cargo test --locked --release -j 1 --workspace --all-features
	$(PYTHON) -m pytest -q soundcalc/tests

ci: check test
	$(PYTHON) scripts/vmless.py lean

osaka:
	$(PYTHON) scripts/track_osaka.py

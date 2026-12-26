PYTHON ?= $(if $(wildcard .venv/bin/python),$(CURDIR)/.venv/bin/python,python3)

.PHONY: check test lint soundcalc beep-certs fast-stage-b forge-test forge-lint ci bench-e2e wasm-e2e

check:
	cargo check --workspace --all-targets
	cargo check -p starkryoshka-wrapper-core --no-default-features
	cargo check -p starkryoshka-wrapper-core --no-default-features --target wasm32-unknown-unknown
	cargo check -p starkryoshka-gkr --no-default-features --target wasm32-unknown-unknown
	cargo check -p starkryoshka-whir --no-default-features --target wasm32-unknown-unknown
	cargo check -p starkryoshka-rvm --no-default-features --target wasm32-unknown-unknown
	cargo check -p starkryoshka-stage-b-rvm --no-default-features --target wasm32-unknown-unknown
	cargo check -p starkryoshka-leanvm-verifier --target wasm32-unknown-unknown
	cargo check -p starkryoshka-wrapper-core --features prover

test:
	cargo test --workspace
	cargo test --workspace --all-features
	cargo test --release -p starkryoshka-rvm --all-features
	cargo test --release -p starkryoshka-stage-b-rvm --features prover
	cargo run -p starkryoshka-cli -- emit-phase1b-vectors --check
	cargo run -p starkryoshka-cli --no-default-features -- verify-phase1b-vectors
	cargo run -p starkryoshka-cli --no-default-features -- verify-whir
	cargo run -p starkryoshka-cli --no-default-features -- verify-gkr
	cargo run -p starkryoshka-cli --no-default-features -- verify-unified
	cargo run -p starkryoshka-cli --no-default-features -- verify-e2e fast
	cargo test -p starkryoshka-wrapper-core --no-default-features --features test-vectors --test mini

wasm-e2e:
	cargo build --release --target wasm32-unknown-unknown -p starkryoshka-wrapper-core --no-default-features --features test-vectors --example wasm_replay
	node -e 'const m = new WebAssembly.Module(require("fs").readFileSync("target/wasm32-unknown-unknown/release/examples/wasm_replay.wasm")); process.exitCode = new WebAssembly.Instance(m).exports.main(0, 0)'

# Explicit opt-in. Generating private fixtures always replaces their random masks.
PROFILE ?= fast
bench-e2e:
	cargo run --release -p starkryoshka-cli -- bench-e2e $(PROFILE)
	cargo run --release -p starkryoshka-cli --no-default-features -- verify-e2e $(PROFILE)
	WRAPPER_N16=$(if $(filter n16,$(PROFILE)),true,false) forge test --match-contract WrapperE2ETest -vv
	forge build --sizes --deny warnings

lint:
	cargo fmt --all -- --check
	cargo clippy --workspace --all-targets -- -D warnings
	cargo clippy --workspace --all-targets --all-features -- -D warnings

soundcalc:
	cd soundcalc && $(PYTHON) -m soundcalc_wrapper
	$(PYTHON) -m pytest soundcalc/tests
	cd soundcalc && $(PYTHON) -m soundcalc_wrapper.codegen --check

# Re-derive the Dual-LP band certificates from scripts/beep_dual/solutions and
# compare them with the Lean modules the kernel checks (stdlib Python only).
beep-certs:
	$(PYTHON) scripts/beep_dual/gen.py check

# Stage B only: BEEP crate, Stage B vectors and fast proofs, soundcalc's
# BEEP mirror and codegen, the certificates and the Stage B Foundry suites.
# Skips the RVM, WHIR, GKR and leanVM suites. Not a substitute for `make ci`.
fast-stage-b:
	cargo test -p starkryoshka-beep --features prover
	cargo test -p starkryoshka-wrapper-core --features prover,test-vectors --test stage_b
	$(PYTHON) -m pytest -q soundcalc/tests/test_beep.py
	cd soundcalc && $(PYTHON) -m soundcalc_wrapper.codegen --check
	$(PYTHON) scripts/beep_dual/gen.py check
	forge test --match-path 'contracts/test/StageB*'

forge-test:
	forge test

forge-lint:
	forge fmt --check
	forge build --sizes --deny warnings
	forge lint --deny warnings

ci: tarn-check stage-b-rvm-check soundcalc beep-certs check lint test wasm-e2e forge-lint forge-test

.PHONY: tarn-ship tarn-check tarn-osaka qualify stage-b-rvm-check

# tarn/stage-b-rvm: the kernel-checked (6, 5) Stage B soundness (axioms checked)
# and its Foundry suite (registry, Poseidon2, differential vectors).
stage-b-rvm-check:
	$(PYTHON) scripts/stage_b_rvm.py lean
	$(PYTHON) scripts/stage_b_rvm.py forge

# Production qualification: the ignored production Stage B proof and the two
# full pipelines (shrink -> core -> Stage B; dedicated n24 -> n20 -> core ->
# Stage B), one test at a time, each under an RSS guard. Not part of `ci`.
QUALIFY_GB ?= 8
QUALIFY_ENV = CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=4 LIMIT_GB=$(QUALIFY_GB)
qualify:
	cargo test --release -p starkryoshka-stage-b-rvm --features prover --no-run
	$(QUALIFY_ENV) $(PYTHON) scripts/rss_guard.py cargo test --release -p starkryoshka-stage-b-rvm --features prover --lib -- --ignored --exact --test-threads=1 tests::production
	$(QUALIFY_ENV) $(PYTHON) scripts/rss_guard.py cargo test --release -p starkryoshka-stage-b-rvm --features prover --lib -- --ignored --exact --test-threads=1 tests::pipeline_from_the_shrink_proof
	$(QUALIFY_ENV) $(PYTHON) scripts/rss_guard.py cargo test --release -p starkryoshka-stage-b-rvm --features prover --lib -- --ignored --exact --test-threads=1 tests::pipeline_from_a_dedicated_air

tarn-ship:
	LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2 $(PYTHON) scripts/tarn_stage_b.py export

tarn-check:
	$(PYTHON) scripts/tarn_stage_b.py check

tarn-osaka:
	forge build --deny warnings
	$(PYTHON) scripts/tarn_osaka.py

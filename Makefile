PYTHON ?= $(if $(wildcard .venv/bin/python),$(CURDIR)/.venv/bin/python,python3)

.PHONY: check test lint soundcalc forge-test forge-lint ci

check:
	cargo check --workspace --all-targets
	cargo check -p starkryoshka-wrapper-core --no-default-features
	cargo check -p starkryoshka-wrapper-core --no-default-features --target wasm32-unknown-unknown
	cargo check -p starkryoshka-gkr --no-default-features --target wasm32-unknown-unknown
	cargo check -p starkryoshka-whir --no-default-features --target wasm32-unknown-unknown
	cargo check -p starkryoshka-wrapper-core --features prover

test:
	cargo test --workspace
	cargo test --workspace --all-features
	cargo run -p starkryoshka-cli -- emit-phase1b-vectors --check
	cargo run -p starkryoshka-cli --no-default-features -- verify-phase1b-vectors
	cargo run -p starkryoshka-cli --no-default-features -- verify-whir
	cargo run -p starkryoshka-cli --no-default-features -- verify-gkr
	cargo run -p starkryoshka-cli --no-default-features -- verify-unified

lint:
	cargo fmt --all -- --check
	cargo clippy --workspace --all-targets -- -D warnings
	cargo clippy --workspace --all-targets --all-features -- -D warnings

soundcalc:
	cd soundcalc && $(PYTHON) -m soundcalc_wrapper
	$(PYTHON) -m pytest soundcalc/tests
	cd soundcalc && $(PYTHON) -m soundcalc_wrapper.codegen --check

forge-test:
	forge test

forge-lint:
	forge fmt --check
	forge build --sizes --deny warnings
	forge lint --deny warnings

ci: soundcalc check lint test forge-lint forge-test

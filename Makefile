PYTHON ?= python3
export PYTHONDONTWRITEBYTECODE = 1
export RUST_TEST_THREADS = 1
export CARGO_BUILD_JOBS = 1

.NOTPARALLEL:
.PHONY: check test ci osaka

check:
	cargo fmt --all --check
	cargo clippy --locked --release -j 1 --workspace --all-targets --all-features -- -D warnings
	cargo check --locked --release -j 1 --workspace --no-default-features --lib
	$(PYTHON) scripts/vmless.py sources
	$(PYTHON) scripts/zisk_air.py --check
	PYTHONPATH=soundcalc $(PYTHON) -m soundcalc_wrapper.codegen --check

test:
	cargo test --locked --release -j 1 --workspace --all-features
	$(PYTHON) -m pytest -q soundcalc/tests

ci: check test
	$(PYTHON) scripts/vmless.py lean

osaka:
	$(PYTHON) scripts/track_osaka.py

PYTHON ?= python3
export PYTHONDONTWRITEBYTECODE = 1
export RUST_TEST_THREADS = 1
export CARGO_BUILD_JOBS = 1

.NOTPARALLEL:
.PHONY: check verifier test ci osaka

check: verifier
	cargo fmt --all --check
	cargo fmt --manifest-path prover/prover-isa/Cargo.toml --check
	cargo clippy --locked --manifest-path prover/prover-isa/Cargo.toml --target-dir "$${CARGO_TARGET_DIR:-target}" -- -D warnings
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
		if printf '%s\n' "$$tree" | grep -E '^(starkryoshka-prover-isa|starkryoshka-prover-cuda|cudarc|wide|bytemuck|rayon|tempfile|getrandom) '; then \
			echo "Prover dependency in verifier graph ($$selection)" >&2; exit 1; \
		fi; \
	done
	@set -e; for selection in '-p starkryoshka-cli' '-p starkryoshka-rvm --no-default-features'; do \
		tree=$$(cargo tree --locked $$selection --prefix none); \
		if printf '%s\n' "$$tree" | grep -E '^starkryoshka-(gkr-keccak|leanpcs|leanvm-verifier) '; then \
			echo "Client protocol dependency in verifier graph ($$selection)" >&2; exit 1; \
		fi; \
	done

test:
	cargo test --locked --release -j 1 --workspace --all-features
	$(PYTHON) -m pytest -q soundcalc/tests

ci: check test
	$(PYTHON) scripts/vmless.py lean

osaka:
	$(PYTHON) scripts/track_osaka.py

# Opt-in only. The verifier and workspace never build the driver or kernels.
CUDA_DIR := prover/prover-cuda
CUDA_ARCHS ?= 120 89 90
NVCC ?= nvcc
.PHONY: cuda-check cuda-kernels cuda-bench

cuda-check:
	cargo check --locked --manifest-path $(CUDA_DIR)/Cargo.toml
	cargo check --locked --manifest-path $(CUDA_DIR)/Cargo.toml --features cuda --all-targets
	cargo test --locked --manifest-path $(CUDA_DIR)/Cargo.toml

cuda-kernels:
	@test "$$(uname -s)" = Linux || { echo "cuda-kernels requires Linux and nvcc" >&2; exit 1; }
	@mkdir -p $(CUDA_DIR)/target
	@set -e; for sm in $(CUDA_ARCHS); do \
		echo "Compiling sm_$$sm" >&2; \
		$(NVCC) -O3 -std=c++17 -lineinfo -Xptxas=-v,-warn-spills -arch=sm_$$sm \
			--cubin $(CUDA_DIR)/cuda/bench.cu -o $(CUDA_DIR)/target/sm_$$sm.cubin; \
	done

cuda-bench: cuda-kernels
	@cargo run --locked --release --manifest-path $(CUDA_DIR)/Cargo.toml --features cuda --bin cuda-bench

CUDA_ROUTE ?= all
.PHONY: cuda-prove
cuda-prove: cuda-kernels
	@cargo run --locked --release --manifest-path $(CUDA_DIR)/Cargo.toml --features cuda --bin cuda-prove -- --route $(CUDA_ROUTE)

CUDA_SERVER_ARGS ?=
.PHONY: cuda-server
cuda-server: cuda-kernels
	@cargo run --locked --release --manifest-path $(CUDA_DIR)/Cargo.toml --features cuda --bin prover-server -- $(CUDA_SERVER_ARGS)

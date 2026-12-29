fn main() -> std::process::ExitCode {
    match starkryoshka_prover_cuda::run() {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("cuda-bench failed: {error}");
            std::process::ExitCode::FAILURE
        }
    }
}

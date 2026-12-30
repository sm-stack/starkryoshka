//! Compile a kernel simulator from `tests/` with the host C++ compiler.
use crate::Result;
use std::process::{Child, Command, Stdio};

pub struct Simulator {
    path: std::path::PathBuf,
    pub child: Child,
}
impl Simulator {
    pub fn new(name: &str) -> Result<Self> {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(format!(
            "target/{name}-sim-{}-{:?}",
            std::process::id(),
            std::thread::current().id()
        ));
        let status = Command::new("c++")
            .args(["-O2", "-std=c++17", "-pthread", "-Icuda"])
            .arg(format!("tests/{name}.cpp"))
            .arg("-o")
            .arg(&path)
            .status()?;
        assert!(status.success());
        let child = Command::new(&path).stdin(Stdio::piped()).spawn()?;
        Ok(Self { path, child })
    }
    // Close standard input first. The simulator may read until its end.
    pub fn finish(mut self) -> Result<()> {
        drop(self.child.stdin.take());
        let status = self.child.wait()?;
        std::fs::remove_file(&self.path)?;
        assert!(status.success(), "{status}");
        Ok(())
    }
}

// Every production residue of a modulo four, with and without a further
// global pass, over base and extension planes.
#[test]
fn fused_scaling_matches_the_transform() -> Result<()> {
    use crate::reference::{LEADS, input, lead, shifts, twiddles};
    use starkryoshka_field::{Fp, coset_ntt_in_place};
    use std::io::Write;
    let mut leads = std::collections::BTreeSet::new();
    for (a, b, degree) in [
        (10, 14, 3),
        (11, 13, 1),
        (12, 16, 1),
        (13, 16, 3),
        (14, 16, 3),
        (15, 17, 1),
        (16, 18, 1),
        (17, 18, 1),
    ] {
        let lead = lead(a);
        leads.insert(lead);
        assert!((a - lead - 10).is_multiple_of(4));
        let table = input(degree << a);
        let mut expected = Vec::new();
        for plane in table.chunks_exact(1 << a) {
            let mut code = plane.to_vec();
            code.resize(1 << b, Fp::ZERO);
            coset_ntt_in_place(&mut code, Fp::COSET_SHIFT)?;
            expected.extend(code.iter().map(|x| x.as_u64()));
        }
        let powers = shifts(a, b)?;
        let mut sim = Simulator::new("ntt")?;
        let mut stream = std::io::BufWriter::new(sim.child.stdin.take().unwrap());
        for v in [a, b, degree as u32, lead, powers.len() as u32] {
            stream.write_all(&v.to_ne_bytes())?;
        }
        let table = table.iter().map(|x| x.as_u64());
        for v in table.chain(powers).chain(twiddles(a)?).chain(expected) {
            stream.write_all(&v.to_ne_bytes())?;
        }
        stream.flush()?;
        drop(stream);
        sim.finish()?;
    }
    assert_eq!(leads.len(), LEADS.len());
    Ok(())
}

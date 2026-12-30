//! Compile the proof fixtures through normal placement, including compact fallback.
use super::{CircuitBuilder, KeccakMode, Op, Word64};
use crate::blueprint::Constraint as C;
use std::{fmt::Write, format, fs, path::Path, string::String, vec::Vec};

type Result = std::result::Result<(), std::boxed::Box<dyn std::error::Error>>;

fn equation(c: &C) -> String {
    match c {
        C::Copy(a, b) => format!(".copy {a} {b}"),
        C::Xor([o, a, b, c]) => format!(".xor {o} {a} {b} {c}"),
        C::ConstPin(i, v) => format!(".constPin {i} {v}"),
        C::PublicPin(i, j) => format!(".publicPin {i} {j}"),
        C::Broadcast(i) => format!(".broadcast {i}"),
        C::Pack(i, parts, v) => {
            let slices = parts
                .iter()
                .map(|[j, s, d, n]| format!("⟨{j}, {s}, {d}, {n}⟩"))
                .collect::<Vec<_>>()
                .join(", ");
            format!(".pack {i} [{slices}] {v}")
        }
        C::Extract(i, j, k) => format!(".extract {i} {j} {k}"),
        C::Mux(i) => format!(".mux {i}"),
        C::Delta([i, a, b]) => format!(".delta {i} {a} {b}"),
        C::Select(i, a, o) => format!(".select {i} {a} {o}"),
        C::Add64(i) => format!(".add64 {i}"),
    }
}

fn emit(text: &mut String, name: &str, c: CircuitBuilder, ports: &[(&str, Word64)]) -> Result {
    let bp = c.compile().map_err(|_| "fixture does not fit")?;
    writeln!(text, "\nnamespace {name}")?;
    for &(label, Word64(_, id)) in ports {
        let i = bp.register_cell(id).ok_or("missing register")?;
        writeln!(text, "def {label} : Nat := {i}")?;
    }
    let rows = bp
        .constraints
        .iter()
        .map(equation)
        .collect::<Vec<_>>()
        .join(",\n  ");
    writeln!(
        text,
        "def constraints : List Constraint := [\n  {rows}]\nend {name}"
    )?;
    Ok(())
}

fn add(text: &mut String) -> Result {
    for compare in [false, true] {
        let mut c = CircuitBuilder::new();
        let a = c.private_word64();
        let b = c.private_word64();
        if compare {
            c.assert_le64(a, b);
            emit(text, "Le64", c, &[("a", a), ("b", b)])?;
        } else {
            let out = c.checked_add64(a, b);
            emit(text, "Add64", c, &[("a", a), ("b", b), ("out", out)])?;
        }
    }
    Ok(())
}

fn wide(text: &mut String) -> Result {
    for name in ["Canonical", "Add96", "Le96"] {
        let mut c = CircuitBuilder::new();
        let a = c.private_word96();
        let mut ports = std::vec![("lo", a.lo), ("hi", a.hi32)];
        if name != "Canonical" {
            let b = c.private_word96();
            ports.extend([("loB", b.lo), ("hiB", b.hi32)]);
            if name == "Add96" {
                let sum = c.checked_add96(a, b);
                ports.extend([("outLo", sum.lo), ("outHi", sum.hi32)]);
            } else {
                c.assert_le96(a, b);
            }
        }
        emit(text, name, c, &ports)?;
    }
    Ok(())
}

fn select(text: &mut String) -> Result {
    for compact in [false, true] {
        let mut c = CircuitBuilder::new();
        let t = c.private_bit();
        let a = c.private_word64();
        let b = c.private_word64();
        let out = c.select_word64(t, a, b);
        let rev = c.select_word64(t, b, a);
        if compact {
            // Leave no dedicated mux row at the minimum batch size.
            for _ in 0..64 {
                let x = c.private_word64();
                let y = c.private_word64();
                c.checked_add64(x, y);
            }
        }
        emit(
            text,
            if compact { "Compact" } else { "Standard" },
            c,
            &[("bit", t.0), ("a", a), ("b", b), ("out", out), ("rev", rev)],
        )?;
    }
    Ok(())
}

fn frontier(text: &mut String) -> Result {
    let mut c = CircuitBuilder::new();
    let count = c.private_word64();
    let mut slots: [_; 4] = core::array::from_fn(|_| c.private_digest());
    let leaf = c.private_digest();
    let initial = slots;
    let next = c.merkle_frontier_append(KeccakMode::Keccak256, &mut slots, count, leaf);
    let mut ports = std::vec![(String::from("count"), count), (String::from("next"), next)];
    let mut selectors = [[None; 4]; 4];
    let mut start = 0;
    for op in &c.ops {
        if let Op::Select(t, _, _) = *op {
            for (slot, ids) in slots.iter().zip(&mut selectors) {
                if let Some(lane) = slot.iter().position(|word| word.1 == start) {
                    ids[lane] = Some(t);
                }
            }
        }
        start += op.width();
    }
    for (i, ids) in selectors.into_iter().enumerate() {
        let t = ids[0].ok_or("frontier output is not a selection")?;
        assert_eq!(ids, [Some(t); 4], "inconsistent digest selector");
        ports.push((format!("write{i}"), Word64(c.id, t)));
    }
    for (name, words) in [
        ("left", initial.concat()),
        ("leaf", leaf.to_vec()),
        ("updated", slots.concat()),
    ] {
        for (i, word) in words.into_iter().enumerate() {
            ports.push((format!("{name}_{i}"), word));
        }
    }
    let refs = ports
        .iter()
        .map(|(n, w)| (n.as_str(), *w))
        .collect::<Vec<_>>();
    emit(text, "FrontierStep", c, &refs)
}

#[test]
fn lean_export_in_sync() -> Result {
    let dir =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../formal/gkr-keccak/GkrKeccak/Compiled");
    for (file, build) in [
        ("Add64", add as fn(&mut String) -> Result),
        ("Word96", wide),
        ("Select", select),
        ("FrontierStep", frontier),
    ] {
        let mut text = String::from(
            "-- Generated by lean_export_in_sync. Do not edit.\nimport GkrKeccak.Blueprint\n\nnamespace GkrKeccak.Compiled\n",
        );
        build(&mut text)?;
        text.push_str("\nend GkrKeccak.Compiled\n");
        let path = dir.join(format!("{file}.lean"));
        if std::env::var("UPDATE_LEAN_EXPORTS").as_deref() == Ok("1") {
            fs::write(&path, &text)?;
        }
        assert_eq!(fs::read_to_string(&path)?, text, "stale {}", path.display());
    }
    Ok(())
}

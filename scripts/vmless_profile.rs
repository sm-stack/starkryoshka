//! Attribute the two Tarn calls to frames using the pinned Osaka runner.
//! The Foundry receipt and callTracer remain the sources of transaction gas.
#![forbid(unsafe_code)]

use evmrun::{TARGET, World, load_code};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::Path,
};

// Charge shared field helpers to their containing phase. Break out the
// two permutation calls in the order specified by Air.Perm.both.
fn phase<'a>(frame: &'a str, parent: &'a str, permutations: &mut usize) -> &'a str {
    match frame {
        "Vmless.Air.Perm.airPerm" => {
            *permutations += 1;
            ["outer-poseidon", "core-poseidon"][*permutations - 1]
        }
        "Vmless.Fixed.selectors"
        | "Vmless.Fixed.cycles"
        | "Vmless.Fixed.mirrors"
        | "Vmless.Fixed.leaves"
        | "Vmless.Fixed.chains"
        | "Vmless.Fixed.combineLeaves"
        | "Vmless.Value.projection"
        | "Vmless.Functional.rowTable"
        | "Vmless.Functional.kernels"
        | "Vmless.Functional.openingRows"
        | "Vmless.Functional.transcript"
        | "Vmless.Functional.closing"
        | "Vmless.Functional.lookup"
        | "Vmless.Functional.zerocheck"
        | "Vmless.Functional.queries" => frame,
        _ if parent == "entry" => frame,
        _ => parent,
    }
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let dir = Path::new(&args[1]);
    let name = &args[2];
    let out = dir.join("out");
    let entry = out.join(name);
    let mut world = World::new(&load_code(entry.with_extension("hex").to_str().unwrap()));
    let mut modules = vec![(TARGET, entry.clone())];
    for i in 0..args[3].parse::<usize>().unwrap() {
        let sat = out.join(format!("sat_{i}"));
        let code = load_code(sat.with_extension("creation.hex").to_str().unwrap());
        let address = world.create(&[0; 32], &code).unwrap().at;
        modules.push((address, sat));
    }
    // The plan numbers loop bodies too. Frame metadata counts functions
    // only, in the same dependency order across the entire bundle.
    let spans = fs::read_to_string(entry.with_extension("spans")).unwrap();
    let names = spans
        .lines()
        .filter_map(|s| s.strip_prefix("frame "))
        .map(|s| s.split_once(' ').unwrap().1)
        .collect::<Vec<_>>();
    let mut ids = BTreeSet::new();
    let mut intervals = BTreeMap::new();
    for (address, file) in &modules {
        let mut pcs = BTreeMap::from([(0, usize::MAX)]);
        for line in fs::read_to_string(file.with_extension("plan"))
            .unwrap()
            .lines()
        {
            if let Some(args) = line.strip_prefix("FN ") {
                let mut parts = args.split_whitespace();
                let id: usize = parts.next().unwrap().parse().unwrap();
                let pc: usize = parts.next().unwrap().parse().unwrap();
                pcs.insert(pc, id);
                ids.insert(id);
            }
        }
        intervals.insert(*address, pcs);
    }
    assert_eq!(ids.len(), names.len());
    let mut frames: BTreeMap<_, _> = ids.into_iter().zip(names).collect();
    frames.insert(usize::MAX, "entry");

    for fixture in &args[4..] {
        let data = fs::read(dir.join(format!("fixtures/{fixture}.bin"))).unwrap();
        let (result, trace) = world.profile(&data);
        assert!(!result.reverted && result.error.is_none());
        let reduction = name == "StageBVmless";
        if reduction {
            assert_eq!(result.output.len(), 74 * 32);
        } else {
            let mut success = [0; 32];
            success[31] = 1;
            assert_eq!(result.output.as_slice(), &success);
        }
        let mut permutations = 0;
        let mut costs = BTreeMap::<_, u64>::new();
        let mut stacks = BTreeMap::new();
        for (i, &(start, address)) in trace.contracts.iter().enumerate() {
            let end = trace
                .contracts
                .get(i + 1)
                .map_or(trace.steps.len(), |x| x.0);
            let pcs = &intervals[&address];
            // The plan marks the start PC of each local function. Assign
            // each step once, including helper gas under its outer caller.
            // Preserve the caller across STATICCALL. Include the caller
            // stub in the named call and leave dispatch in "entry".
            let stack = stacks
                .entry(address)
                .or_insert_with(Vec::<(usize, &str)>::new);
            for &(pc, _, gas) in &trace.steps[start..end] {
                if pc == 0 {
                    stack.clear();
                }
                let (&base, &id) = pcs.range(..=pc).next_back().unwrap();
                if base == pc {
                    let parent = stack.last().map_or("entry", |x| x.1);
                    stack.push((base, phase(frames[&id], parent, &mut permutations)));
                }
                while stack.last().is_some_and(|x| x.0 != base) {
                    stack.pop();
                }
                let owner = stack.last().unwrap().1;
                *costs.entry(owner).or_default() += gas;
            }
        }
        assert_eq!(permutations, if reduction { 2 } else { 0 });
        assert_eq!(costs.values().sum::<u64>(), result.gas);
        for (frame, gas) in costs {
            println!("{fixture} {frame} {gas}");
        }
    }
}

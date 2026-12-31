use super::*;
use starkryoshka_merkle::{
    hash_field_leaf, hash_node,
    quaternary::{LEAF16, Poseidon2Merkle4, leaf},
};

const WINDOW: u64 = 1 << 18;
const N: u32 = 1 << 16;

impl Gpu {
    pub(super) fn arithmetic(&self) -> Result<()> {
        const CHAINS: u32 = 1 << 19;
        const REPS: u32 = 512;
        let data = input(CHAINS as usize * 6);
        let src = self.stream.clone_htod(&lanes(&data))?;
        let mut out = self.stream.alloc_zeros::<u64>(CHAINS as usize * 9)?;
        for name in ["mul64", "mul32", "cubic"] {
            for reps in [1u32, REPS] {
                let mut expected = Vec::new();
                if name == "cubic" {
                    for pair in data.as_chunks::<6>().0 {
                        let a = Ef(pair[..3].try_into()?);
                        let b = Ef(pair[3..].try_into()?);
                        let x = a * b.pow(u64::from(reps));
                        for e in [x, a + b, a - b] {
                            expected.extend(e.0);
                        }
                    }
                } else {
                    for &[a, b] in data[..2 * CHAINS as usize].as_chunks::<2>().0 {
                        expected.extend([a * b.pow(u64::from(reps)), a + b, a - b]);
                    }
                }
                // A missed write must not inherit another variant's answer.
                self.stream.memset_zeros(&mut out)?;
                launch!(self, name, grid(CHAINS), &src, &mut out, &reps)?;
                parity(
                    name,
                    &self.read(&out, 0..expected.len())?,
                    &lanes(&expected),
                )?;
            }
            self.time(
                &format!("1 {name}"),
                (CHAINS * REPS) as usize,
                "Gops/s",
                30,
                || launch!(self, name, grid(CHAINS), &src, &mut out, &REPS),
            )?;
        }
        Ok(())
    }

    pub(super) fn tree(&self, arena: &mut Buf, count: u32) -> Result<usize> {
        self.padded_tree(arena, count, count)
    }

    /// Hash a tree whose leaves from `active` on are zero digests. Nodes that
    /// cover only such leaves equal one constant per level. They stay
    /// unwritten below the last 64 nodes. No path of an active leaf needs
    /// them, since `active` has to be a multiple of a quarter tree. The paths
    /// of padding leaves do, so [`crate::paths::offsets`] rejects those.
    pub(super) fn padded_tree(
        &self,
        arena: &mut Buf,
        mut count: u32,
        mut active: u32,
    ) -> Result<usize> {
        let mut src = 0u32;
        let mut levels = 0;
        assert!(count >= 64 && count.is_power_of_two() && count.ilog2().is_multiple_of(2));
        if active == 0 || active > count || !active.is_multiple_of(count / 4) {
            return Err(format!("cannot pad {active} active leaves to {count}").into());
        }
        while count > 64 {
            let dst = src + 4 * count;
            count /= 4;
            active /= 4;
            levels += 1;
            // Keep the medium levels distributed across SMs.
            let threads = if active <= 4096 { 32 } else { 256 };
            let cfg = LaunchConfig {
                grid_dim: (active.div_ceil(threads), 1, 1),
                block_dim: (threads, 1, 1),
                shared_mem_bytes: 0,
            };
            launch!(
                self,
                "parent16",
                cfg,
                &mut *arena,
                &self.keys,
                &active,
                &src,
                &dst
            )?;
            src = dst;
        }
        if active < count {
            let pad = vec![crate::paths::zero_node(levels); (count - active) as usize];
            let start = (src + 4 * active) as usize;
            let mut rest = arena.slice_mut(start..(src + 4 * count) as usize);
            self.stream
                .memcpy_htod(&lanes(pad.as_flattened()), &mut rest)?;
        }
        let cfg = LaunchConfig {
            grid_dim: (1, 1, 1),
            block_dim: (32, 1, 1),
            shared_mem_bytes: 0,
        };
        launch!(self, "tree_top", cfg, arena, &self.keys, &src)?;
        Ok(src as usize + 4 * (64 + 16 + 4))
    }

    pub(super) fn poseidon(&self) -> Result<()> {
        let data = input(16 * N as usize);
        let src = self.stream.clone_htod(&lanes(&data))?;
        let mut dst = self.stream.alloc_zeros::<u64>(data.len())?;
        let mut expected = Vec::new();
        let mut leaves = Vec::new();
        for (i, &block) in data.as_chunks::<16>().0.iter().enumerate() {
            let mut x = block;
            Poseidon2::permute(&mut x);
            expected.extend(x);
            leaves.push(leaf(i as u64, &block)?);
        }
        launch!(self, "permute16", grid(N), &src, &self.keys, &mut dst)?;
        parity(
            "permute16",
            &self.read(&dst, 0..expected.len())?,
            &lanes(&expected),
        )?;
        self.time("2 Poseidon2-16", N as usize, "Mperms/s", 30, || {
            launch!(self, "permute16", grid(N), &src, &self.keys, &mut dst)
        })?;
        let hash = |out: &mut Buf| {
            launch!(
                self,
                "hash16",
                grid(N),
                &src,
                &self.keys,
                out,
                &N,
                &0u32,
                &0u32,
                &LEAF16.as_u64()
            )
        };
        hash(&mut dst)?;
        parity(
            "LEAF16",
            &self.read(&dst, 0..4 * N as usize)?,
            &lanes(leaves.as_flattened()),
        )?;
        self.time("2 LEAF16", N as usize, "Mperms/s", 30, || hash(&mut dst))?;
        let root = Poseidon2Merkle4::build(leaves)?.root();
        let at = self.tree(&mut dst, N)?;
        parity("tree", &self.read(&dst, at..at + 4)?, &lanes(&root))?;
        self.time(
            "2 tree incl leaves",
            ((4 * N - 1) / 3) as usize,
            "Mperms/s",
            30,
            || {
                hash(&mut dst)?;
                self.tree(&mut dst, N)?;
                Ok(())
            },
        )?;
        let bits = 19;
        let nonce = StageATranscript::new(root).grind(0, bits)?;
        self.grind("2 Stage A grind", &lanes(&root), bits, nonce)
    }

    fn grind(&self, name: &str, seed: &[u64], bits: u32, expected: u64) -> Result<()> {
        let input = self.stream.clone_htod(seed)?;
        let mut best = self.stream.clone_htod(&[u64::MAX])?;
        let mut search = || -> Result<()> {
            self.stream.memcpy_htod(&[u64::MAX], &mut best)?;
            let mut start = 0;
            loop {
                if seed.len() == 4 {
                    launch!(
                        self,
                        "grind_stage_a",
                        grid(WINDOW as u32),
                        &input,
                        &self.keys,
                        &mut best,
                        &start,
                        &bits
                    )?;
                } else {
                    launch!(
                        self,
                        "grind_keccak",
                        grid(WINDOW as u32),
                        &input,
                        &mut best,
                        &start,
                        &bits
                    )?;
                }
                let hit = self.read(&best, 0..1)?[0];
                if hit != u64::MAX || start + WINDOW > expected {
                    return parity(name, &[hit], &[expected]);
                }
                start += WINDOW;
            }
        };
        search()?;
        let candidates = ((expected / WINDOW + 1) * WINDOW) as usize;
        eprintln!("{name} minimum nonce {expected}, {candidates} candidates");
        self.time(name, candidates, "Mperms/s", 10, search)?;
        Ok(())
    }

    pub(super) fn keccak(&self) -> Result<()> {
        let data = input(96 * N as usize);
        let src = self.stream.clone_htod(&lanes(&data))?;
        let mut out = self.stream.alloc_zeros::<u64>(25 * N as usize)?;
        let mut a = lanes(&data[..25 * N as usize]);
        for state in a.as_chunks_mut::<25>().0 {
            tiny_keccak::keccakf(state);
        }
        launch!(self, "keccak_f", grid(N), &src, &mut out)?;
        parity("keccak_f", &self.read(&out, 0..a.len())?, &a)?;
        self.time("4 Keccak-f", N as usize, "Mperms/s", 30, || {
            launch!(self, "keccak_f", grid(N), &src, &mut out)
        })?;
        let first = 0x12345u64;
        for (tree, w, kernel, perms) in [(0, 32, "leaf3", 3), (1, 96, "leaf6", 6)] {
            let mut digests = Vec::new();
            for (i, payload) in data.chunks_exact(w).take(N as usize).enumerate() {
                digests.push(hash_field_leaf::<KH, Fp>(tree, first + i as u64, payload)?);
            }
            launch!(self, kernel, grid(N), &src, &mut out, &first)?;
            parity(
                kernel,
                &self.read(&out, 0..4 * N as usize)?,
                &words(digests.as_flattened()),
            )?;
            self.time(
                &format!("4 04 {kernel}"),
                N as usize * perms,
                "Mperms/s",
                30,
                || launch!(self, kernel, grid(N), &src, &mut out, &first),
            )?;
            // Check the production MPE layout against the same indexed leaves.
            let (indexed, stride) = if tree == 0 {
                ("indexed_d0", 4096)
            } else {
                ("indexed_d1", 128)
            };
            let mut transposed = vec![0u64; w * N as usize];
            for (i, word) in transposed.iter_mut().enumerate() {
                let point = (i / (w * stride)) * stride + i % stride;
                *word = data[point * w + (i / stride) % w].as_u64();
            }
            let values = self.stream.clone_htod(&transposed)?;
            self.stream.memset_zeros(&mut out)?;
            launch!(self, indexed, grid(N), &values, &mut out, &first)?;
            parity(
                indexed,
                &self.read(&out, 0..4 * N as usize)?,
                &words(digests.as_flattened()),
            )?;
            let depth = 20u32;
            let mut parents = Vec::new();
            for [a, b] in digests.as_chunks::<2>().0 {
                parents.extend(hash_node::<KH>(tree, depth, a, b)?);
            }
            let mut nodes = self.stream.alloc_zeros::<u64>(2 * N as usize)?;
            launch!(
                self,
                "node05",
                grid(N / 2),
                &out,
                &mut nodes,
                &u32::from(tree),
                &depth
            )?;
            parity(
                "node05",
                &self.read(&nodes, 0..nodes.len())?,
                &words(&parents),
            )?;
            self.time(
                &format!("4 05 tree {tree}"),
                (N / 2) as usize,
                "Mperms/s",
                30,
                || {
                    launch!(
                        self,
                        "node05",
                        grid(N / 2),
                        &out,
                        &mut nodes,
                        &u32::from(tree),
                        &depth
                    )
                },
            )?;
        }
        let state = [0x5a; 32];
        let bits = starkryoshka_l1_verifier::PRODUCTION.work[1];
        let (nonce, _) = KH::grind_nonce(&state, 1, bits, 0)?;
        self.grind("4 06 Keccak grind", &grind_frame(&state, 1), bits, nonce)
    }
}

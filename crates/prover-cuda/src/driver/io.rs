use super::*;

impl Gpu {
    pub(super) fn link(&self) -> Result<()> {
        let s = &self.stream;
        for mib in [64, 512, 2048] {
            let bytes = mib << 20;
            let n = bytes / 8;
            let mut buf = s.alloc_zeros::<u64>(n)?;
            let mut host: Vec<_> = (0..n as u64).map(|i| i ^ 0xabcd1234).collect();
            s.memcpy_htod(&host, &mut buf)?;
            host.fill(0);
            s.memcpy_dtoh(&buf, &mut host)?;
            if !host
                .iter()
                .enumerate()
                .all(|(i, x)| *x == i as u64 ^ 0xabcd1234)
            {
                return Err("pageable roundtrip mismatch".into());
            }
            self.time(
                &format!("0 pageable H2D {mib} MiB"),
                bytes,
                "GB/s",
                3,
                || Ok(s.memcpy_htod(&host, &mut buf)?),
            )?;
            self.time(
                &format!("0 pageable D2H {mib} MiB"),
                bytes,
                "GB/s",
                3,
                || Ok(s.memcpy_dtoh(&buf, &mut host)?),
            )?;
            drop(host);
            let mut pinned = pinned(s, n)?;
            s.memcpy_dtoh(&buf, &mut pinned)?;
            s.synchronize()?;
            let check = |data: &[u64]| -> Result<()> {
                if !data
                    .iter()
                    .enumerate()
                    .all(|(i, x)| *x == i as u64 ^ 0xabcd1234)
                {
                    return Err("pinned roundtrip mismatch".into());
                }
                Ok(())
            };
            check(pinned.as_slice()?)?;
            s.memset_zeros(&mut buf)?;
            s.memcpy_htod(&pinned, &mut buf)?;
            s.synchronize()?;
            pinned.as_mut_slice()?.fill(0);
            s.memcpy_dtoh(&buf, &mut pinned)?;
            s.synchronize()?;
            check(pinned.as_slice()?)?;
            self.time(&format!("0 pinned H2D {mib} MiB"), bytes, "GB/s", 3, || {
                Ok(s.memcpy_htod(&pinned, &mut buf)?)
            })?;
            self.time(&format!("0 pinned D2H {mib} MiB"), bytes, "GB/s", 3, || {
                Ok(s.memcpy_dtoh(&buf, &mut pinned)?)
            })?;
        }
        let src = s.clone_htod(&[1u64, 2, 3, 4])?;
        let mut dst = [0u64; 4];
        let mut sample = || -> Result<f64> {
            let now = Instant::now();
            launch!(self, "empty", grid(1))?;
            s.synchronize()?;
            s.memcpy_dtoh(&src, &mut dst)?;
            let us = now.elapsed().as_secs_f64() * 1e6;
            parity("sync", &dst, &[1, 2, 3, 4])?;
            Ok(us)
        };
        sample()?;
        let mut times = (0..1000).map(|_| sample()).collect::<Result<Vec<_>>>()?;
        times.sort_by(f64::total_cmp);
        eprintln!(
            "0 launch + sync + 32 B       p50 {:.2} µs   p95 {:.2} µs",
            times[499], times[949]
        );
        println!(
            "{}",
            json!({"bench":"0 latency","kat":"pass","samples":1000,"p50_us":times[499],"p95_us":times[949]})
        );
        Ok(())
    }

    pub(super) fn residency(&self) -> Result<()> {
        for gib in [16usize, 20] {
            // Complete prior stream-ordered frees before sampling available memory.
            self.stream.synchronize()?;
            let ctx = self.stream.context();
            let before = ctx.mem_get_info()?.0;
            let words = (gib << 27) as u64;
            let mut arena = self.stream.alloc_zeros::<u64>(words as usize)?;
            let mut bad = self.stream.clone_htod(&[u64::MAX])?;
            let cfg = grid(1 << 22);
            launch!(self, "touch", cfg, &mut arena, &words)?;
            launch!(self, "check_touch", cfg, &arena, &words, &mut bad)?;
            parity("arena", &self.read(&bad, 0..1)?, &[u64::MAX])?;
            let free = ctx.mem_get_info()?.0;
            eprintln!(
                "6 {gib} GiB verified, {:.2} GiB free",
                free as f64 / 1073741824.
            );
            println!(
                "{}",
                json!({"bench":"6 arena","kat":"pass","gib":gib,"free_before":before,"free_after_touch":free})
            );
        }
        Ok(())
    }
}

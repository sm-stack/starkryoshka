//! One cuda-prove stage at a time. Workers report whole operations, never
//! individual lanes. WHIR and BEEP details are nested under the enclosing
//! `whir` and `beep` times.
use serde_json::{Value, json};
use std::{collections::BTreeMap, sync::Mutex, time::Duration};

#[derive(Default)]
struct Metrics {
    host: BTreeMap<&'static str, f64>,
    whir: BTreeMap<&'static str, f64>,
    beep: BTreeMap<&'static str, f64>,
    sessions: Vec<Value>,
    lookups: Vec<&'static str>,
    declined: usize,
    peak: usize,
    bridge_hits: usize,
    bridge_misses: usize,
    bridge_alloc_ms: f64,
}
static STAGE: Mutex<Option<Metrics>> = Mutex::new(None);

fn update(f: impl FnOnce(&mut Metrics)) {
    if let Some(stage) = STAGE.lock().unwrap().as_mut() {
        f(stage);
    }
}

pub fn enable() {
    *STAGE.lock().unwrap() = Some(Metrics::default());
    let _ = starkryoshka_transcript::PHASE_REPORTER.set(|name, d: Duration| {
        update(|stage| {
            let map = if name.starts_with("whir_") {
                &mut stage.whir
            } else if name.starts_with("beep_") {
                &mut stage.beep
            } else {
                &mut stage.host
            };
            *map.entry(name).or_default() += d.as_secs_f64() * 1000.;
        })
    });
}
#[cfg(any(feature = "cuda", test))]
pub(crate) fn sample(used: usize) {
    update(|s| s.peak = s.peak.max(used));
}
#[cfg(any(feature = "cuda", test))]
pub(crate) fn lookup(name: &'static str) {
    update(|s| s.lookups.push(name));
}
#[cfg(any(feature = "cuda", test))]
pub(crate) fn declined() {
    update(|s| s.declined += 1);
}
#[cfg(any(feature = "cuda", test))]
pub(crate) fn rows(gpu: f32, wall: f64, slots: usize, instructions: usize, cached: bool) {
    update(|s| {
        s.sessions.push(json!({
            "gpu_ms": gpu, "wall_ms": wall, "live_slots": slots,
            "instructions": instructions, "plan_cached": cached
        }));
    });
}

#[cfg(any(feature = "cuda", test))]
pub(crate) fn bridge_lease(hit: bool, d: Duration) {
    update(|s| {
        if hit {
            s.bridge_hits += 1;
        } else {
            s.bridge_misses += 1;
            s.bridge_alloc_ms += d.as_secs_f64() * 1000.;
        }
    });
}

pub fn take(wall: f64) -> Value {
    let m = STAGE
        .lock()
        .unwrap()
        .replace(Metrics::default())
        .unwrap_or_default();
    let covered: f64 = m.host.values().sum();
    json!({"host_ms":m.host,"whir_detail_ms":m.whir,"beep_detail_ms":m.beep,"row_sessions":m.sessions,"lookups":m.lookups,
           "bridge_pool":{"hits":m.bridge_hits,"misses":m.bridge_misses,"alloc_ms":m.bridge_alloc_ms},
           "declined":m.declined,"peak_vram_bytes":m.peak,
           "attributed_pct":100.*covered/wall.max(f64::EPSILON)})
}

#[test]
fn nested_timings_and_row_counters_are_stage_local() {
    *STAGE.lock().unwrap() = Some(Metrics::default());
    update(|s| {
        s.host.insert("whir", 90.);
        s.whir.insert("whir_ood", 15.);
        s.beep.insert("beep_open", 4.);
    });
    sample(25);
    sample(12);
    rows(6., 10., 47, 210, true);
    lookup("first");
    lookup("second");
    declined();
    bridge_lease(false, Duration::from_millis(7));
    bridge_lease(true, Duration::ZERO);
    let stage = take(100.);
    assert_eq!(stage["host_ms"]["whir"], 90.);
    assert_eq!(stage["whir_detail_ms"]["whir_ood"], 15.);
    assert_eq!(stage["beep_detail_ms"]["beep_open"], 4.);
    assert_eq!(stage["attributed_pct"], 90.);
    assert_eq!(stage["peak_vram_bytes"], 25);
    assert_eq!(stage["lookups"], json!(["first", "second"]));
    assert_eq!(stage["declined"], 1);
    assert_eq!(
        stage["bridge_pool"],
        json!({"hits":1,"misses":1,"alloc_ms":7.0})
    );
    assert_eq!(stage["row_sessions"][0]["live_slots"], 47);
    let next = take(100.);
    assert_eq!(next["declined"], 0);
    assert_eq!(next["lookups"], json!([]));
    assert_eq!(next["peak_vram_bytes"], 0);
    assert_eq!(next["row_sessions"], json!([]));
}

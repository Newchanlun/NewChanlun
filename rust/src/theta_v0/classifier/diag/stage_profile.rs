//! 阶段计时插桩（profile-only，#106 真热点定位）。
//!
//! thread_local 累加器，env `THETA_PROFILE_STAGES=1` 时启用。只测时间不改逻辑（bit-exact 安全）。
//!
//! #748（C4）纯移动自 `classifier/mod.rs`（原内嵌 `pub mod stage_profile`）。

use std::cell::RefCell;
use std::sync::atomic::{AtomicU8, Ordering};
use std::time::{Duration, Instant};

const STATE_UNINIT: u8 = 0;
const STATE_DISABLED: u8 = 1;
const STATE_ENABLED: u8 = 2;

static ENABLED: AtomicU8 = AtomicU8::new(STATE_UNINIT);

thread_local! {
    static ACC: RefCell<Vec<(&'static str, Duration)>> = const { RefCell::new(Vec::new()) };
    // 跨度累加器（(label, sum, max, count)）——区分 H-detect（跨度随 n 增长）vs H-detect-bounded
    // （跨度 O(1)）。env-gated，未启用时 record_span 直通。
    static SPANS: RefCell<Vec<(&'static str, u64, u64, u64)>> = const { RefCell::new(Vec::new()) };
}

#[cold]
#[inline(never)]
fn init_enabled() -> bool {
    let on = std::env::var(crate::theta_v0::env_registry::THETA_PROFILE_STAGES).is_ok();
    ENABLED.store(
        if on { STATE_ENABLED } else { STATE_DISABLED },
        Ordering::Relaxed,
    );
    on
}

#[inline(always)]
pub fn enabled() -> bool {
    match ENABLED.load(Ordering::Relaxed) {
        STATE_DISABLED => false,
        STATE_ENABLED => true,
        _ => init_enabled(),
    }
}

#[cold]
#[inline(never)]
fn record_span_slow(label: &'static str, v: u64) {
    SPANS.with(|s| {
        let mut s = s.borrow_mut();
        if let Some(slot) = s.iter_mut().find(|(l, ..)| *l == label) {
            slot.1 += v;
            slot.2 = slot.2.max(v);
            slot.3 += 1;
        } else {
            s.push((label, v, v, 1));
        }
    });
}

#[cold]
#[inline(never)]
fn record_elapsed(label: &'static str, start: Instant) {
    let d = start.elapsed();
    ACC.with(|a| {
        let mut a = a.borrow_mut();
        if let Some(slot) = a.iter_mut().find(|(l, _)| *l == label) {
            slot.1 += d;
        } else {
            a.push((label, d));
        }
    });
}

/// 记录一次跨度样本（如 05 续扫的 `units.len() - start_i`）。env 未启用时零开销直通。
#[inline(always)]
pub fn record_span(label: &'static str, v: u64) {
    if enabled() {
        record_span_slow(label, v);
    }
}

pub struct Guard {
    label: &'static str,
    start: Instant,
}

impl Drop for Guard {
    #[cold]
    #[inline(never)]
    fn drop(&mut self) {
        record_elapsed(self.label, self.start);
    }
}

#[inline(always)]
pub fn stage(label: &'static str) -> Option<Guard> {
    if enabled() {
        Some(Guard {
            label,
            start: Instant::now(),
        })
    } else {
        None
    }
}

/// 计时一个表达式（闭包包裹；env 未启用时零开销直通）。
#[inline(always)]
pub fn time<T>(label: &'static str, f: impl FnOnce() -> T) -> T {
    if !enabled() {
        return f();
    }
    let start = Instant::now();
    let r = f();
    record_elapsed(label, start);
    r
}

/// 清空累加器（多窗口 profile 隔离，避免跨 n 累计污染）。env 未启用时直通。
pub fn reset() {
    if !enabled() {
        return;
    }
    ACC.with(|a| a.borrow_mut().clear());
    SPANS.with(|s| s.borrow_mut().clear());
}

pub fn dump() {
    if !enabled() {
        return;
    }
    ACC.with(|a| {
        let a = a.borrow();
        eprintln!("=== THETA STAGE PROFILE ===");
        let mut rows: Vec<_> = a.iter().collect();
        rows.sort_by_key(|(_, d)| std::cmp::Reverse(*d));
        for (label, d) in rows {
            eprintln!("  {:<36} {:>10.3} ms", label, d.as_secs_f64() * 1000.0);
        }
        eprintln!("===========================");
    });
    SPANS.with(|s| {
        let s = s.borrow();
        if s.is_empty() {
            return;
        }
        eprintln!("=== THETA STAGE SPANS ===");
        for (label, sum, max, count) in s.iter() {
            let avg = if *count > 0 {
                *sum as f64 / *count as f64
            } else {
                0.0
            };
            eprintln!(
                "  {:<24} sum={:>14} max={:>10} count={:>10} avg={:>12.2}",
                label, sum, max, count, avg
            );
        }
        eprintln!("=========================");
    });
}

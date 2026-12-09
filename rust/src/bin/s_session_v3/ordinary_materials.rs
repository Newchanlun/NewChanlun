//! #1394 单次封闭普通 audit 的当前 SQL raw 原件；不保存判据结果。
//! 构造能力只由 state 发出，类型没有 tx getter/NodeSink/Clone 或外部材料入口。
use super::{content_store, state::OrdinaryAuditSeal};
use crate::content_store::ReadSnapshot;
use newchan_rust::s_content::{
    self as sc, job::CheckedFrame, CodecError, NodeDigest, NodeRead, NodeSource,
};

pub(super) const CAP: usize = 32 * 1024 * 1024;
const META_RESERVE: usize = 4096;
const ENTRY_BYTES: usize = 42;
const ENTRIES: usize = 65536;
const BUCKETS: usize = 131072;

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Stats {
    pub logical_reads: u64,
    pub sql_material_reads: u64,
    pub material_hits: u64,
    pub save_rejected_bytes: u64,
    pub save_rejected_entries: u64,
    pub collision_probes: u64,
    pub max_probes: u64,
    pub saved_entries: usize,
    pub saved_body_bytes: usize,
    pub copied_for_save: u64,
    pub copied_for_return: u64,
    pub slab_len: usize,
    pub slab_capacity: usize,
    pub retained_capacity_highwater: usize,
    pub disabled: Option<&'static str>,
}
#[derive(Clone, Copy)]
struct Layout {
    entries: usize,
    buckets: usize,
    body_start: usize,
    len: usize,
}
impl Layout {
    fn checked(entries: usize, buckets: usize, body_bytes: usize) -> Option<Self> {
        if entries == 0 || buckets == 0 || entries > buckets / 2 {
            return None;
        }
        let body_start = entries
            .checked_mul(ENTRY_BYTES)?
            .checked_add(buckets.checked_mul(4)?)?;
        let len = body_start.checked_add(body_bytes)?;
        if len > u32::MAX as usize || entries >= u32::MAX as usize {
            return None;
        }
        Some(Self {
            entries,
            buckets,
            body_start,
            len,
        })
    }
}
/// 本 owner 不携带事务或已核结论；只保存本次 audit 从真实 SQL 取得的原件。
pub(super) struct OrdinaryAuditMaterials {
    slab: Vec<u8>,
    layout: Layout,
    stats: Stats,
}
/// ReadStore 只在封闭 audit 的两个既有构造点移入，不接任意 NodeSource。
pub(super) struct AuditMaterialSource<'p, 'tx> {
    reader: content_store::ReadStore<'tx>,
    pool: &'p mut OrdinaryAuditMaterials,
}
// 保守计入 Option owner、两个wrapper、借用Option以及stats导出值；无另一个heap owner。
pub(super) const METADATA_BYTES: usize = std::mem::size_of::<Option<OrdinaryAuditMaterials>>()
    + 2 * std::mem::size_of::<Option<AuditMaterialSource<'static, 'static>>>()
    + 2 * std::mem::size_of::<Option<content_store::ReadStore<'static>>>()
    + std::mem::size_of::<Option<&'static mut OrdinaryAuditMaterials>>()
    + std::mem::size_of::<Stats>()
    + std::mem::size_of::<OrdinaryAuditSeal>()
    + std::mem::size_of::<Option<std::cell::RefCell<OrdinaryAuditMaterials>>>()
    + std::mem::size_of::<Option<std::cell::RefMut<'static, OrdinaryAuditMaterials>>>();
const _: () = assert!(METADATA_BYTES <= META_RESERVE);

impl OrdinaryAuditMaterials {
    pub(super) fn new(_seal: OrdinaryAuditSeal) -> Self {
        Self::production_pool()
    }
    pub(super) fn for_readonly_history(snap: &ReadSnapshot<'_>) -> Result<Self, CodecError> {
        if !snap
            .is_readonly_main()
            .map_err(|e| CodecError::new(sc::code::SOURCE, e.to_string()))?
        {
            return Err(CodecError::new(sc::code::SOURCE, "历史原件池需要只读事务"));
        }
        Ok(Self::production_pool())
    }
    fn production_pool() -> Self {
        let slab_len = CAP - META_RESERVE;
        let layout = Layout::checked(
            ENTRIES,
            BUCKETS,
            slab_len - ENTRIES * ENTRY_BYTES - BUCKETS * 4,
        )
        .unwrap();
        Self::allocate(CAP, layout)
    }
    fn allocate(cap: usize, layout: Layout) -> Self {
        let mut this = Self {
            slab: Vec::new(),
            layout,
            stats: Stats {
                retained_capacity_highwater: METADATA_BYTES,
                ..Stats::default()
            },
        };
        if layout
            .len
            .checked_add(METADATA_BYTES)
            .is_none_or(|n| n > cap)
        {
            this.stats.disabled = Some("disabled_cap");
            return this;
        }
        #[cfg(test)]
        if FAIL_ALLOCATION.with(std::cell::Cell::get) {
            this.stats.disabled = Some("disabled_allocation");
            return this;
        }
        if this.slab.try_reserve_exact(layout.len).is_err() {
            this.stats.disabled = Some("disabled_allocation");
            return this;
        }
        if this
            .slab
            .capacity()
            .checked_add(METADATA_BYTES)
            .is_none_or(|n| n > cap)
        {
            this.slab = Vec::new();
            this.stats.disabled = Some("disabled_capacity");
            return this;
        }
        this.slab.resize(layout.len, 0);
        this.stats.slab_len = this.slab.len();
        this.stats.slab_capacity = this.slab.capacity();
        this.stats.retained_capacity_highwater = METADATA_BYTES + this.slab.capacity();
        this
    }
    pub(super) fn source<'p, 'tx>(
        &'p mut self,
        reader: content_store::ReadStore<'tx>,
    ) -> AuditMaterialSource<'p, 'tx> {
        AuditMaterialSource { reader, pool: self }
    }
    fn u32_at(&self, at: usize) -> u32 {
        u32::from_le_bytes(self.slab[at..at + 4].try_into().unwrap())
    }
    fn put_u32(&mut self, at: usize, n: u32) {
        self.slab[at..at + 4].copy_from_slice(&n.to_le_bytes());
    }
    #[inline]
    fn slot(&mut self, digest: &NodeDigest) -> Result<usize, usize> {
        let buckets = self.layout.buckets;
        let hash = u64::from_le_bytes([
            digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
        ]) as usize;
        let buckets_start = self.layout.entries * ENTRY_BYTES;
        let slab = self.slab.as_slice();
        let bslice = &slab[buckets_start..buckets_start + buckets * 4];
        let mut res = Err(usize::MAX);
        let mut total_probes = 0u64;
        if buckets.is_power_of_two() {
            let mask = buckets - 1;
            let start = hash & mask;
            for hop in 0..buckets {
                total_probes = (hop + 1) as u64;
                let slot = (start + hop) & mask;
                let boff = slot * 4;
                let v = u32::from_le_bytes([
                    bslice[boff],
                    bslice[boff + 1],
                    bslice[boff + 2],
                    bslice[boff + 3],
                ]);
                if v == 0 {
                    res = Err(slot);
                    break;
                }
                let at = (v as usize - 1) * ENTRY_BYTES;
                if slab[at + 41] == 1 && &slab[at..at + 32] == digest {
                    res = Ok(at);
                    break;
                }
            }
        } else {
            let start = hash % buckets;
            for hop in 0..buckets {
                total_probes = (hop + 1) as u64;
                let slot = (start + hop) % buckets;
                let boff = slot * 4;
                let v = u32::from_le_bytes([
                    bslice[boff],
                    bslice[boff + 1],
                    bslice[boff + 2],
                    bslice[boff + 3],
                ]);
                if v == 0 {
                    res = Err(slot);
                    break;
                }
                let at = (v as usize - 1) * ENTRY_BYTES;
                if slab[at + 41] == 1 && &slab[at..at + 32] == digest {
                    res = Ok(at);
                    break;
                }
            }
        }
        self.stats.collision_probes = self.stats.collision_probes.saturating_add(total_probes);
        if total_probes > self.stats.max_probes {
            self.stats.max_probes = total_probes;
        }
        res
    }
    fn hit_raw_or_slot(&mut self, digest: &NodeDigest) -> Result<(u8, Vec<u8>), usize> {
        if self.slab.is_empty() {
            return Err(usize::MAX);
        }
        let at = self.slot(digest)?;
        let offset = self.u32_at(at + 33) as usize;
        let len = self.u32_at(at + 37) as usize;
        let body = self.slab[offset..offset + len].to_vec();
        self.stats.material_hits = self.stats.material_hits.saturating_add(1);
        self.stats.copied_for_return = self.stats.copied_for_return.saturating_add(len as u64);
        Ok((self.slab[at + 32], body))
    }
    fn hit_raw_slice_or_slot(&mut self, digest: &NodeDigest) -> Result<(u8, usize, usize), usize> {
        if self.slab.is_empty() {
            return Err(usize::MAX);
        }
        let at = self.slot(digest)?;
        let offset = self.u32_at(at + 33) as usize;
        let len = self.u32_at(at + 37) as usize;
        self.stats.material_hits = self.stats.material_hits.saturating_add(1);
        Ok((self.slab[at + 32], offset, len))
    }
    #[cfg(test)]
    fn hit(&mut self, digest: &NodeDigest) -> Result<Option<CheckedFrame>, CodecError> {
        let Ok((tag, body)) = self.hit_raw_or_slot(digest) else {
            return Ok(None);
        };
        // 原件命中不意味着F/role/closure成功：每次重新执行唯一F。
        CheckedFrame::checked(digest, tag, body).map(Some)
    }
    #[cfg(test)]
    fn save(&mut self, digest: &NodeDigest, frame: &CheckedFrame) -> bool {
        if self.slab.is_empty() {
            return false;
        }
        let slot = match self.slot(digest) {
            Ok(_) => return true,
            Err(slot) => slot,
        };
        self.save_at_slot(digest, frame, slot)
    }
    fn save_raw_at_slot(&mut self, digest: &NodeDigest, tag: u8, body: &[u8], slot: usize) -> bool {
        if self.slab.is_empty() {
            return false;
        }
        if slot == usize::MAX || self.stats.saved_entries == self.layout.entries {
            self.stats.save_rejected_entries = self.stats.save_rejected_entries.saturating_add(1);
            return false;
        }
        let Some(offset) = self
            .layout
            .body_start
            .checked_add(self.stats.saved_body_bytes)
        else {
            self.stats.save_rejected_bytes = self.stats.save_rejected_bytes.saturating_add(1);
            return false;
        };
        let Some(end) = offset
            .checked_add(body.len())
            .filter(|n| *n <= self.slab.len())
        else {
            self.stats.save_rejected_bytes = self.stats.save_rejected_bytes.saturating_add(1);
            return false;
        };
        // 全部容量和偏移检查在写入之前；桶最后登记，不会暴露半条原件。
        let at = self.stats.saved_entries * ENTRY_BYTES;
        self.slab[offset..end].copy_from_slice(body);
        self.slab[at..at + 32].copy_from_slice(digest);
        self.slab[at + 32] = tag;
        self.put_u32(at + 33, offset as u32);
        self.put_u32(at + 37, body.len() as u32);
        self.slab[at + 41] = 1;
        self.put_u32(
            self.layout.entries * ENTRY_BYTES + slot * 4,
            self.stats.saved_entries as u32 + 1,
        );
        self.stats.saved_entries += 1;
        self.stats.saved_body_bytes += body.len();
        self.stats.copied_for_save = self.stats.copied_for_save.saturating_add(body.len() as u64);
        true
    }
    fn save_at_slot(&mut self, digest: &NodeDigest, frame: &CheckedFrame, slot: usize) -> bool {
        self.save_raw_at_slot(digest, frame.tag(), frame.body(), slot)
    }
}
impl NodeSource for AuditMaterialSource<'_, '_> {
    fn allow_verified_read_dedupe(&self) -> bool {
        self.reader.allow_verified_read_dedupe()
    }
    fn enter_read_batch(&mut self) -> bool {
        self.reader.enter_read_batch()
    }
    fn leave_read_batch(&mut self) {
        self.reader.leave_read_batch()
    }
    fn read(&mut self, digest: &NodeDigest) -> Result<NodeRead, CodecError> {
        Ok(match self.checked_read(digest)? {
            None => NodeRead::Missing,
            Some(frame) => {
                let (tag, body) = frame.into_parts();
                NodeRead::Found { tag, body }
            }
        })
    }
    fn checked_read(&mut self, digest: &NodeDigest) -> Result<Option<CheckedFrame>, CodecError> {
        self.pool.stats.logical_reads = self.pool.stats.logical_reads.saturating_add(1);
        let miss_slot = match self.pool.hit_raw_or_slot(digest) {
            Ok((tag, body)) => {
                // 原件命中不意味着F/role/closure成功：每次重新执行唯一F。
                return CheckedFrame::checked(digest, tag, body).map(Some);
            }
            Err(slot) => slot,
        };
        self.pool.stats.sql_material_reads = self.pool.stats.sql_material_reads.saturating_add(1);
        let frame = self.reader.checked_read(digest)?;
        if let Some(frame) = frame.as_ref() {
            self.pool.save_at_slot(digest, frame, miss_slot);
        }
        Ok(frame)
    }
    fn checked_read_observed(
        &mut self,
        digest: &NodeDigest,
        prepare: &mut dyn FnMut() -> Result<(), CodecError>,
    ) -> Result<Option<CheckedFrame>, CodecError> {
        self.checked_read_observed_hint(digest, &mut |_| prepare())
    }
    fn checked_read_observed_hint(
        &mut self,
        digest: &NodeDigest,
        prepare: &mut dyn FnMut(bool) -> Result<(), CodecError>,
    ) -> Result<Option<CheckedFrame>, CodecError> {
        self.pool.stats.logical_reads = self.pool.stats.logical_reads.saturating_add(1);
        let miss_slot = match self.pool.hit_raw_or_slot(digest) {
            Ok((tag, body)) => {
                prepare(true)?;
                return CheckedFrame::checked(digest, tag, body).map(Some);
            }
            Err(slot) => slot,
        };
        self.pool.stats.sql_material_reads = self.pool.stats.sql_material_reads.saturating_add(1);
        let Some((frame, from_snapshot_frames)) = self
            .reader
            .checked_read_observed_with_frames(digest, &mut || prepare(false))?
        else {
            return Ok(None);
        };
        if !from_snapshot_frames && !self.pool.save_at_slot(digest, &frame, miss_slot) {
            self.reader.keep_snapshot_frame(digest, &frame);
        }
        Ok(Some(frame))
    }
    fn checked_read_observed_scoped_hint(
        &mut self,
        digest: &NodeDigest,
        prepare: &mut dyn FnMut(bool) -> Result<(), CodecError>,
    ) -> Result<Option<sc::job::ScopedFrame>, CodecError> {
        self.pool.stats.logical_reads = self.pool.stats.logical_reads.saturating_add(1);
        let miss_slot = match self.pool.hit_raw_or_slot(digest) {
            Ok((tag, body)) => {
                prepare(true)?;
                return CheckedFrame::checked(digest, tag, body)
                    .map(|f| Some(sc::job::ScopedFrame::new(f, None)));
            }
            Err(slot) => slot,
        };
        self.pool.stats.sql_material_reads = self.pool.stats.sql_material_reads.saturating_add(1);
        let Some((frame, from_snapshot_frames)) = self
            .reader
            .checked_read_observed_scoped_with_frames(digest, prepare)?
        else {
            return Ok(None);
        };
        if !from_snapshot_frames
            && !self
                .pool
                .save_raw_at_slot(digest, frame.tag(), frame.body(), miss_slot)
        {
            self.reader.keep_snapshot_scoped_frame(digest, &frame);
        }
        Ok(Some(frame))
    }
    fn checked_read_scoped(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<Option<sc::job::ScopedFrame>, CodecError> {
        self.checked_read(digest)
            .map(|f| f.map(|f| sc::job::ScopedFrame::new(f, None)))
    }
    fn with_checked_read_slice(
        &mut self,
        digest: &NodeDigest,
        visit: &mut dyn FnMut(u8, &[u8]) -> Result<(), CodecError>,
    ) -> Result<bool, CodecError> {
        self.with_checked_read_observed_slice(digest, &mut |_| Ok(()), &mut |tag, body, _| {
            visit(tag, body)
        })
    }
    fn with_checked_read_observed_slice(
        &mut self,
        digest: &NodeDigest,
        prepare: &mut dyn FnMut(bool) -> Result<(), CodecError>,
        visit: &mut dyn FnMut(u8, &[u8], &sc::job::CheckedNodeUsage) -> Result<(), CodecError>,
    ) -> Result<bool, CodecError> {
        self.pool.stats.logical_reads = self.pool.stats.logical_reads.saturating_add(1);
        let miss_slot = match self.pool.hit_raw_slice_or_slot(digest) {
            Ok((tag, offset, len)) => {
                prepare(true)?;
                let body = &self.pool.slab[offset..offset + len];
                let usage = sc::job::CheckedNodeUsage::checked(digest, tag, body)?;
                visit(tag, body, &usage)?;
                return Ok(true);
            }
            Err(slot) => slot,
        };
        self.pool.stats.sql_material_reads = self.pool.stats.sql_material_reads.saturating_add(1);
        let pool = &mut *self.pool;
        let can_save_slab = !pool.slab.is_empty()
            && miss_slot != usize::MAX
            && pool.stats.saved_entries < pool.layout.entries;
        let base_offset = pool
            .layout
            .body_start
            .checked_add(pool.stats.saved_body_bytes);
        let slab_len = pool.slab.len();
        let pool_has_room = |body_len: usize| -> bool {
            can_save_slab
                && base_offset
                    .and_then(|off| off.checked_add(body_len))
                    .is_some_and(|end| end <= slab_len)
        };
        self.reader.with_checked_read_observed_slice_with_frames(
            digest,
            prepare,
            &pool_has_room,
            &mut |tag, body| pool.save_raw_at_slot(digest, tag, body, miss_slot),
            visit,
        )
    }
}
#[cfg(test)]
thread_local! {
    pub(super) static LAST_REPORT: std::cell::Cell<Option<Stats>> = const { std::cell::Cell::new(None) };
    static FAIL_ALLOCATION: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}
#[cfg(test)]
impl Drop for OrdinaryAuditMaterials {
    fn drop(&mut self) {
        LAST_REPORT.with(|r| r.set(Some(self.stats)));
    }
}
#[cfg(all(test, not(feature = "s_lock_subset_testonly")))]
#[path = "ordinary_materials_tests.rs"]
#[cfg(not(feature = "s_native_delta_part_a_testonly"))]
mod tests;

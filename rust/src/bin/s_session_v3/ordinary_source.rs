//! #1640 ordinary 单 open 成功配方。集合效应仍在当前 cut 原位执行。
use super::*;
use std::{cell::RefCell, collections::HashMap, rc::Rc};

#[derive(Clone, PartialEq, Eq)]
enum Key {
    Canonical(NodeDigest, &'static str, Option<u64>),
    Raw(String, String, &'static str, Option<u64>),
}
impl std::hash::Hash for Key {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            Self::Canonical(d, kind, extent) => {
                state.write_u8(0);
                state.write_u64(u64::from_ne_bytes(d[..8].try_into().unwrap()));
                kind.hash(state);
                extent.hash(state);
            }
            Self::Raw(f, r, kind, extent) => {
                state.write_u8(1);
                f.hash(state);
                r.hash(state);
                kind.hash(state);
                extent.hash(state);
            }
        }
    }
}
impl Key {
    #[inline]
    fn heap_bytes(&self) -> usize {
        match self {
            Self::Canonical(..) => 0,
            Self::Raw(f, r, ..) => f.capacity() + r.capacity(),
        }
    }
    #[cfg(all(
        test,
        feature = "s_incremental",
        not(feature = "s_lock_subset_testonly")
    ))]
    fn parts(&self) -> (String, String, &'static str, Option<u64>) {
        match self {
            Self::Canonical(d, kind, extent) => (
                sc::CONTENT_FORMAT.into(),
                sc::root_string(d),
                *kind,
                *extent,
            ),
            Self::Raw(f, r, kind, extent) => (f.clone(), r.clone(), *kind, *extent),
        }
    }
}
#[inline]
fn key(r: sc::RefView<'_>) -> Key {
    if r.format() == sc::CONTENT_FORMAT {
        if let Ok(digest) = r.digest() {
            return Key::Canonical(digest, r.kind().name(), r.extent());
        }
    }
    Key::Raw(
        r.format().into(),
        r.root().into(),
        r.kind().name(),
        r.extent(),
    )
}
fn reference(r: sc::RefView<'_>) -> ContentRef {
    ContentRef {
        format: r.format().into(),
        root: r.root().into(),
        kind: r.kind(),
        extent: r.extent(),
    }
}
fn ref_matches(expected: &ContentRef, actual: sc::RefView<'_>) -> bool {
    expected.format == actual.format()
        && expected.root == actual.root()
        && expected.kind == actual.kind()
        && expected.extent == actual.extent()
}
#[inline]
fn ref_matches_val(expected: &Rc<ContentRef>, actual: &RefValue) -> bool {
    if let RefValue::Shared(other) = actual {
        if Rc::ptr_eq(expected, other) {
            return true;
        }
    }
    ref_matches(expected, actual.view())
}
#[inline]
fn coords_match(
    expected: &super::super::native_shared::NativeRc<[i64]>,
    actual: &SourceCoords,
) -> bool {
    if let SourceCoords::Shared(other) = actual {
        if super::super::native_shared::NativeRc::ptr_eq(expected, other) {
            return true;
        }
    }
    expected[..] == **actual
}
fn ref_bytes(r: &ContentRef) -> usize {
    r.format.capacity() + r.root.capacity()
}
type Fields = Rc<NativeRefFields>;
fn fields(f: &SourceFields<'static>, names: &[&'static str]) -> Fields {
    if let super::super::audit_store::RefFields::Shared(rc) = &f.0 {
        if rc.len() <= names.len()
            && names.iter().filter(|n| rc.get(n).is_some()).count() == rc.len()
        {
            return Rc::clone(rc);
        }
    }
    Rc::new(
        NativeRefFields::try_from_views(
            names.iter().filter_map(|&n| f.0.get(n).map(|r| (n, r))),
            None,
        )
        .expect("unscoped native ref fields"),
    )
}
fn restore_fields(
    s: &(impl CodecRead + ?Sized),
    f: &Fields,
) -> Result<SourceFields<'static>, String> {
    if s.codec_work().is_none() && s.allocation_budget().is_none() {
        Ok(SourceFields(super::super::audit_store::RefFields::Shared(
            Rc::clone(f),
        )))
    } else {
        NativeRefFields::try_from_views(
            f.iter().map(|(n, r)| (n, sc::RefView::from(r))),
            s.codec_work(),
        )
        .map(|f| SourceFields(super::super::audit_store::RefFields::Plain(f)))
        .map_err(err)
    }
}
fn fields_match(expected: &Fields, actual: &SourceFields<'_>) -> bool {
    if let super::super::audit_store::RefFields::Shared(other) = &actual.0 {
        if Rc::ptr_eq(expected, other) {
            return true;
        }
    }
    expected
        .iter()
        .all(|(name, value)| actual.0.get(name).is_some_and(|r| ref_matches(value, r)))
}
fn fields_bytes(f: &Fields) -> usize {
    f.plain_retained_bytes().unwrap_or(0)
}
fn shared_ref(r: &RefValue) -> Rc<ContentRef> {
    match r {
        RefValue::Shared(rc) => Rc::clone(rc),
        _ => Rc::new(reference(r.view())),
    }
}
fn restore_ref(s: &(impl CodecRead + ?Sized), r: &Rc<ContentRef>) -> Result<RefValue, String> {
    if s.codec_work().is_none() && s.allocation_budget().is_none() {
        Ok(RefValue::Shared(Rc::clone(r)))
    } else {
        s.native_plain_ref(r.as_ref().into())
            .map(RefValue::Plain)
            .map_err(err)
    }
}
fn shared_coords(c: &SourceCoords) -> super::super::native_shared::NativeRc<[i64]> {
    match c {
        SourceCoords::Shared(rc) => rc.clone(),
        SourceCoords::Original(v) => {
            super::super::native_shared::NativeRc::<[i64]>::try_copy_slice(v, None)
                .expect("unscoped shared coords")
        }
    }
}
fn restore_coords(
    s: &(impl CodecRead + ?Sized),
    c: &super::super::native_shared::NativeRc<[i64]>,
) -> Result<SourceCoords, String> {
    if s.codec_work().is_none() && s.allocation_budget().is_none() {
        Ok(SourceCoords::Shared(c.clone()))
    } else {
        copy_coords(s, c).map(SourceCoords::Original)
    }
}
#[derive(Clone)]
pub(super) struct ObjectData {
    id: Rc<str>,
    kind: Rc<str>,
    fields: Fields,
    refs: Rc<ContentRef>,
    sources: super::super::native_shared::NativeRc<[i64]>,
    semantic: Option<(u64, SemanticKey)>,
}
impl ObjectData {
    pub(super) fn read(o: &Object) -> Self {
        let is_shape = o.kind == CC006_SHAPE_KIND;
        let names: &[&'static str] = if is_shape {
            &SHAPE_SOURCE_FIELDS
        } else {
            &TYPED_SOURCE_FIELDS
        };
        let ext = if is_shape { 15 } else { 10 };
        let semantic = SemanticKey::from_source_fields(ext, &o.fields).map(|sk| (ext, sk));
        Self {
            id: Rc::from(o.id.as_str()),
            kind: Rc::from(o.kind.as_str()),
            fields: fields(&o.fields, names),
            refs: shared_ref(&o.refs),
            sources: shared_coords(&o.sources),
            semantic,
        }
    }
    fn matches(&self, object: &Object) -> bool {
        self.id.as_ref() == object.id.as_str()
            && self.kind.as_ref() == object.kind.as_str()
            && fields_match(&self.fields, &object.fields)
            && ref_matches_val(&self.refs, &object.refs)
            && coords_match(&self.sources, &object.sources)
    }
    fn restore(&self, s: &(impl CodecRead + ?Sized)) -> Result<Object, String> {
        Ok(Object {
            id: s.native_text(&self.id)?,
            kind: s.native_text(&self.kind)?,
            fields: restore_fields(s, &self.fields)?,
            refs: restore_ref(s, &self.refs)?,
            sources: restore_coords(s, &self.sources)?,
        })
    }
    fn bytes(&self) -> usize {
        self.id.len()
            + self.kind.len()
            + fields_bytes(&self.fields)
            + ref_bytes(&self.refs)
            + self.sources.allocation_bytes()
    }
}
#[derive(Clone)]
struct GroupData {
    payload: Rc<ContentRef>,
    members: super::super::native_shared::NativeRc<[i64]>,
    sources: super::super::native_shared::NativeRc<[i64]>,
    anchor: i64,
}
impl GroupData {
    fn read(g: &Group) -> Self {
        Self {
            payload: shared_ref(&g.payload),
            members: shared_coords(&g.members),
            sources: shared_coords(&g.sources),
            anchor: g.anchor,
        }
    }
    fn matches(&self, g: &Group) -> bool {
        self.anchor == g.anchor
            && ref_matches_val(&self.payload, &g.payload)
            && coords_match(&self.members, &g.members)
            && coords_match(&self.sources, &g.sources)
    }
    fn restore(&self, s: &(impl CodecRead + ?Sized)) -> Result<Group, String> {
        Ok(Group {
            payload: restore_ref(s, &self.payload)?,
            members: restore_coords(s, &self.members)?,
            sources: restore_coords(s, &self.sources)?,
            anchor: self.anchor,
        })
    }
    fn bytes(&self) -> usize {
        ref_bytes(&self.payload) + self.members.allocation_bytes() + self.sources.allocation_bytes()
    }
}
#[derive(Default)]
struct Dependencies {
    raw: Vec<(i64, Option<Source>)>,
    groups: Vec<(i64, Option<GroupData>)>,
    shapes: Vec<(String, Option<[i64; 3]>)>,
}
impl Dependencies {
    fn valid(
        &self,
        raw: &impl RawLookup,
        groups: &impl GroupLookup,
        shapes: &impl ShapeLookup,
    ) -> bool {
        self.raw.iter().all(|(c, v)| raw.get(c).copied() == *v)
            && self.groups.iter().all(|(i, v)| match (v, groups.get(i)) {
                (Some(a), Some(b)) => a.matches(b),
                (None, None) => true,
                _ => false,
            })
            && self
                .shapes
                .iter()
                .all(|(id, v)| shapes.get(id).map(|v| v.groups) == *v)
    }
    fn bytes(&self) -> usize {
        self.raw.capacity() * std::mem::size_of::<(i64, Option<Source>)>()
            + self.groups.capacity() * std::mem::size_of::<(i64, Option<GroupData>)>()
            + self
                .groups
                .iter()
                .filter_map(|(_, g)| g.as_ref())
                .map(GroupData::bytes)
                .sum::<usize>()
            + self.shapes.capacity() * std::mem::size_of::<(String, Option<[i64; 3]>)>()
            + self.shapes.iter().map(|(s, _)| s.capacity()).sum::<usize>()
    }
}
struct RawReads<'a, T: ?Sized> {
    raw: &'a T,
    deps: &'a RefCell<Dependencies>,
}
impl<T: RawLookup + ?Sized> RawLookup for RawReads<'_, T> {
    fn get(&self, c: &i64) -> Option<&Source> {
        let value = self.raw.get(c);
        self.deps.borrow_mut().raw.push((*c, value.copied()));
        value
    }
}
struct GroupReads<'a, T: ?Sized> {
    groups: &'a T,
    deps: &'a RefCell<Dependencies>,
}
impl<T: GroupLookup + ?Sized> GroupLookup for GroupReads<'_, T> {
    fn get(&self, i: &i64) -> Option<&Group> {
        let value = self.groups.get(i);
        self.deps
            .borrow_mut()
            .groups
            .push((*i, value.map(GroupData::read)));
        value
    }
    fn len(&self) -> usize {
        self.groups.len()
    }
}
struct ShapeReads<'a, T: ?Sized> {
    shapes: &'a T,
    deps: &'a RefCell<Dependencies>,
}
impl<T: ShapeLookup + ?Sized> ShapeLookup for ShapeReads<'_, T> {
    fn get(&self, id: &str) -> Option<&Shape> {
        let value = self.shapes.get(id);
        self.deps
            .borrow_mut()
            .shapes
            .push((id.into(), value.map(|s| s.groups)));
        value
    }
}
// checked_refs 可省去 RawLookup。成功结果的语义坐标仍必须逐项登记四摘要及存在性。
fn semantic_sources(deps: &RefCell<Dependencies>, sources: &[i64], raw: &impl RawLookup) {
    deps.borrow_mut()
        .raw
        .extend(sources.iter().map(|c| (*c, raw.get(c).copied())));
}
enum Output {
    Object(ObjectData, Option<(i64, GroupData)>),
    Shape([i64; 3]),
    Witness(String, i64),
    Step(StepData),
    Request(RequestData),
    Observation(String),
}
impl Output {
    fn bytes(&self) -> usize {
        match self {
            Self::Object(o, g) => o.bytes() + g.as_ref().map_or(0, |(_, g)| g.bytes()),
            Self::Shape(_) => 0,
            Self::Witness(s, _) => s.capacity(),
            Self::Step(s) => s.bytes(),
            Self::Request(r) => r.bytes(),
            Self::Observation(kind) => kind.capacity(),
        }
    }
}
struct Proof {
    deps: Dependencies,
    output: Output,
    cached_bytes: usize,
}
struct EmptyGroups;
impl GroupLookup for EmptyGroups {
    fn get(&self, _: &i64) -> Option<&Group> {
        None
    }
    fn len(&self) -> usize {
        0
    }
}
struct EmptyShapes;
impl ShapeLookup for EmptyShapes {
    fn get(&self, _: &str) -> Option<&Shape> {
        None
    }
}
enum Candidate {
    Hit(Rc<Proof>),
    Invalidated,
    Miss,
}
fn shape_sorted() -> &'static [(&'static str, NodeDigest); 12] {
    static SHAPE_SORTED: std::sync::OnceLock<[(&'static str, NodeDigest); 12]> =
        std::sync::OnceLock::new();
    SHAPE_SORTED.get_or_init(|| sc::path::sorted_verified_field_keys(&SHAPE_SOURCE_FIELDS))
}
fn typed_sorted() -> &'static [(&'static str, NodeDigest); 7] {
    static TYPED_SORTED: std::sync::OnceLock<[(&'static str, NodeDigest); 7]> =
        std::sync::OnceLock::new();
    TYPED_SORTED.get_or_init(|| sc::path::sorted_verified_field_keys(&TYPED_SOURCE_FIELDS))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SemanticKey {
    Shape([NodeDigest; 12]),
    Typed([NodeDigest; 7]),
}
impl std::hash::Hash for SemanticKey {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            Self::Shape(ds) => {
                state.write_u8(0);
                for d in ds {
                    state.write_u64(u64::from_ne_bytes(d[..8].try_into().unwrap()));
                }
            }
            Self::Typed(ds) => {
                state.write_u8(1);
                for d in ds {
                    state.write_u64(u64::from_ne_bytes(d[..8].try_into().unwrap()));
                }
            }
        }
    }
}
impl SemanticKey {
    fn from_source_fields(extent: u64, f: &SourceFields<'_>) -> Option<Self> {
        match extent {
            15 => {
                let mut out = [NodeDigest::default(); 12];
                for (slot, &(name, _)) in out.iter_mut().zip(shape_sorted().iter()) {
                    let r = f.0.get(name)?;
                    if r.format() != sc::CONTENT_FORMAT {
                        return None;
                    }
                    *slot = r.digest().ok()?;
                }
                Some(Self::Shape(out))
            }
            10 => {
                let mut out = [NodeDigest::default(); 7];
                for (slot, &(name, _)) in out.iter_mut().zip(typed_sorted().iter()) {
                    let r = f.0.get(name)?;
                    if r.format() != sc::CONTENT_FORMAT {
                        return None;
                    }
                    *slot = r.digest().ok()?;
                }
                Some(Self::Typed(out))
            }
            _ => None,
        }
    }
    #[inline]
    fn bytes(&self) -> usize {
        0
    }
}
type ProofKey = (u8, Key);
#[derive(Default, Clone, Copy, Debug)]
pub(in crate::v3) struct ProofStats {
    pub hits: usize,
    pub executions: usize,
    pub invalidations: usize,
    pub retained_bytes: usize,
    pub peak_bytes: usize,
    pub released_bytes: usize,
    pub entries: usize,
    pub map_capacity: usize,
}
#[cfg(test)]
thread_local! { static STATS: std::cell::Cell<ProofStats> = const { std::cell::Cell::new(ProofStats {
    hits: 0, executions: 0, invalidations: 0, retained_bytes: 0, peak_bytes: 0,
    released_bytes: 0, entries: 0, map_capacity: 0,
}) }; }
#[cfg(all(test, feature = "s_incremental"))]
pub(in crate::v3) fn stats() -> ProofStats {
    STATS.with(std::cell::Cell::get)
}
#[cfg(all(test, feature = "s_incremental"))]
pub(in crate::v3) fn reset_stats() {
    STATS.with(|s| s.set(ProofStats::default()));
}

#[derive(Clone, Copy)]
struct FastProofBuildHasher(u64);
impl Default for FastProofBuildHasher {
    fn default() -> Self {
        use std::hash::BuildHasher as _;
        Self(std::collections::hash_map::RandomState::new().hash_one(0x517cc1b727220a95u64))
    }
}
struct FastProofHasher(u64);
impl std::hash::Hasher for FastProofHasher {
    #[inline]
    fn finish(&self) -> u64 {
        let mut x = self.0;
        x ^= x >> 33;
        x = x.wrapping_mul(0xff51afd7ed558ccd);
        x ^= x >> 33;
        x
    }
    #[inline]
    fn write(&mut self, mut bytes: &[u8]) {
        const K: u64 = 0x517cc1b727220a95;
        let mut h = self.0;
        while bytes.len() >= 8 {
            let v = u64::from_ne_bytes(bytes[..8].try_into().unwrap());
            h = (h.rotate_left(5) ^ v).wrapping_mul(K);
            bytes = &bytes[8..];
        }
        for &b in bytes {
            h = (h.rotate_left(5) ^ (b as u64)).wrapping_mul(K);
        }
        self.0 = h;
    }
    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517cc1b727220a95);
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517cc1b727220a95);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517cc1b727220a95);
    }
}
impl std::hash::BuildHasher for FastProofBuildHasher {
    type Hasher = FastProofHasher;
    #[inline]
    fn build_hasher(&self) -> Self::Hasher {
        FastProofHasher(self.0)
    }
}

#[derive(Default)]
pub(in crate::v3) struct OrdinaryProofs {
    previous: HashMap<ProofKey, Rc<Proof>, FastProofBuildHasher>,
    current: HashMap<ProofKey, Rc<Proof>, FastProofBuildHasher>,
    semantic_previous: HashMap<(u8, SemanticKey), Rc<Proof>, FastProofBuildHasher>,
    semantic_current: HashMap<(u8, SemanticKey), Rc<Proof>, FastProofBuildHasher>,
    profile: String,
    rule: String,
    budget_id: Option<usize>,
    object_records: HashMap<Rc<str>, Key, FastProofBuildHasher>,
    object_semantic: HashMap<Rc<str>, SemanticKey, FastProofBuildHasher>,
    stats: ProofStats,
}
impl OrdinaryProofs {
    #[cfg(all(test, feature = "s_incremental"))]
    pub(in crate::v3) fn begin(&mut self, profile: &str, rule: &str) {
        self.begin_for_budget(profile, rule, None);
    }
    pub(in crate::v3) fn begin_for_budget(
        &mut self,
        profile: &str,
        rule: &str,
        budget_id: Option<usize>,
    ) {
        if self.profile != profile || self.rule != rule {
            self.previous.clear();
            self.semantic_previous.clear();
            self.profile = profile.into();
            self.rule = rule.into();
            self.budget_id = budget_id;
        } else if self.budget_id != budget_id {
            self.previous.clear();
            self.semantic_previous.clear();
            self.budget_id = budget_id;
        }
        self.current.clear();
        self.semantic_current.clear();
        self.object_records.clear();
        self.object_semantic.clear();
    }
    pub(in crate::v3) fn commit(&mut self) {
        self.measure();
        let before = self.stats.retained_bytes;
        self.previous = std::mem::take(&mut self.current);
        self.semantic_previous = std::mem::take(&mut self.semantic_current);
        self.measure();
        self.stats.released_bytes += before.saturating_sub(self.stats.retained_bytes);
        self.publish();
    }
    fn publish(&self) {
        #[cfg(test)]
        STATS.with(|s| s.set(self.stats));
    }
    fn measure(&mut self) {
        let mut unique = std::collections::HashSet::new();
        let mut bytes = self.profile.capacity()
            + self.rule.capacity()
            + self.object_records.capacity() * (std::mem::size_of::<(Rc<str>, Key)>() + 1)
            + self
                .object_records
                .iter()
                .map(|(id, k)| id.len() + k.heap_bytes())
                .sum::<usize>()
            + self.object_semantic.capacity() * (std::mem::size_of::<(Rc<str>, SemanticKey)>() + 1)
            + self
                .object_semantic
                .iter()
                .map(|(id, k)| id.len() + k.bytes())
                .sum::<usize>();
        for map in [&self.previous, &self.current] {
            bytes += map.capacity() * (std::mem::size_of::<(ProofKey, Rc<Proof>)>() + 1);
            for ((_, k), p) in map {
                bytes += k.heap_bytes();
                if unique.insert(Rc::as_ptr(p)) {
                    bytes += p.cached_bytes;
                }
            }
        }
        for map in [&self.semantic_previous, &self.semantic_current] {
            bytes += map.capacity() * (std::mem::size_of::<((u8, SemanticKey), Rc<Proof>)>() + 1);
            for ((_, k), p) in map {
                bytes += k.bytes();
                if unique.insert(Rc::as_ptr(p)) {
                    bytes += p.cached_bytes;
                }
            }
        }
        self.stats.retained_bytes = bytes;
        self.stats.peak_bytes = self.stats.peak_bytes.max(bytes);
        self.stats.entries = unique.len();
        self.stats.map_capacity = self.previous.capacity()
            + self.current.capacity()
            + self.semantic_previous.capacity()
            + self.semantic_current.capacity();
        self.publish();
    }
    fn candidate(
        &mut self,
        phase: u8,
        k: &Key,
        raw: &impl RawLookup,
        groups: &impl GroupLookup,
        shapes: &impl ShapeLookup,
    ) -> Candidate {
        let Some(p) = self.previous.get(&(phase, k.clone())) else {
            return Candidate::Miss;
        };
        if p.deps.valid(raw, groups, shapes) {
            self.stats.hits += 1;
            self.publish();
            Candidate::Hit(Rc::clone(p))
        } else {
            self.stats.invalidations += 1;
            self.publish();
            Candidate::Invalidated
        }
    }
    fn semantic_candidate(
        &mut self,
        phase: u8,
        sk: &SemanticKey,
        raw: &impl RawLookup,
        groups: &impl GroupLookup,
        shapes: &impl ShapeLookup,
    ) -> Option<Rc<Proof>> {
        let p = self.semantic_previous.get(&(phase, *sk))?;
        if p.deps.valid(raw, groups, shapes) {
            self.stats.hits += 1;
            self.publish();
            Some(Rc::clone(p))
        } else {
            self.stats.invalidations += 1;
            self.publish();
            None
        }
    }
    fn save(&mut self, phase: u8, k: Key, deps: Dependencies, output: Output) -> Rc<Proof> {
        let cached_bytes = std::mem::size_of::<Proof>()
            + 2 * std::mem::size_of::<usize>()
            + deps.bytes()
            + output.bytes();
        let proof = Rc::new(Proof {
            deps,
            output,
            cached_bytes,
        });
        self.stats.executions += 1;
        self.current.insert((phase, k), Rc::clone(&proof));
        self.publish();
        proof
    }
    fn retain(&mut self, phase: u8, k: Key, p: Rc<Proof>) {
        self.current.insert((phase, k), p);
    }
}
impl Drop for OrdinaryProofs {
    fn drop(&mut self) {
        self.measure();
        self.stats.released_bytes += self.stats.retained_bytes;
        self.stats.retained_bytes = 0;
        self.stats.entries = 0;
        self.stats.map_capacity = 0;
        self.publish();
    }
}
struct ObjectWrites<'a, T> {
    slots: &'a mut T,
    group: Option<(i64, GroupData)>,
}
impl<T: ObjectSlots> ObjectSlots for ObjectWrites<'_, T> {
    fn reserve_group(&mut self, s: &(impl CodecRead + ?Sized)) -> Result<(), String> {
        self.slots.reserve_group(s)
    }
    fn insert_id(&mut self, s: &(impl CodecRead + ?Sized), id: &str) -> Result<bool, String> {
        self.slots.insert_id(s, id)
    }
    fn insert_group(
        &mut self,
        s: &(impl CodecRead + ?Sized),
        id: &str,
        index: i64,
        group: Group,
    ) -> Result<bool, String> {
        self.group = Some((index, GroupData::read(&group)));
        self.slots.insert_group(s, id, index, group)
    }
}
impl OrdinaryProofs {
    pub(super) fn object(
        &mut self,
        s: &mut (impl SourceFieldStore + ?Sized),
        record: &RefValue,
        raw: &impl RawLookup,
        producer: &Cc004Producer,
        slots: &mut impl ObjectSlots,
        checked: &mut BusinessMap<(NodeDigest, bool), i64>,
        prefix: usize,
        deadline: Option<std::time::Instant>,
        budget: Option<&dyn super::super::audit_budget::Budget>,
    ) -> Result<Object, String> {
        let k = key(record.view());
        let fast_sem = (s.ordinary_unmetered_fast_qualified()
            || (s.ordinary_verified_fast_qualified() && s.has_verified_history_public_root()))
            && record.view().format() == sc::CONTENT_FORMAT
            && record.kind() == Kind::Object
            && matches!(record.extent(), Some(10) | Some(15));
        let exact_candidate = self.candidate(0, &k, raw, &EmptyGroups, &EmptyShapes);
        if let Candidate::Hit(p) = exact_candidate {
            let Output::Object(o, g) = &p.output else {
                unreachable!()
            };
            if slots.insert_id(s, &o.id)? {
                return Err(err("对象身份重复或修订不符"));
            }
            if let Some((i, g)) = g {
                slots.reserve_group(s)?;
                if slots.insert_group(s, &o.id, *i, g.restore(s)?)? {
                    return Err(err("同cut组合并序号重复"));
                }
            }
            let output = o.restore(s)?;
            self.object_records.insert(Rc::clone(&o.id), k.clone());
            if fast_sem {
                let ext = record.extent().unwrap();
                let sk = o
                    .semantic
                    .filter(|&(saved_ext, _)| saved_ext == ext)
                    .map(|(_, sk)| sk)
                    .or_else(|| SemanticKey::from_source_fields(ext, &output.fields));
                if let Some(sk) = sk {
                    self.object_semantic.insert(Rc::clone(&o.id), sk);
                    self.semantic_current.insert((0, sk), Rc::clone(&p));
                }
            }
            self.retain(0, k, p);
            return Ok(output);
        }
        let mut preloaded: Option<(u64, SourceFields<'static>)> = None;
        if matches!(exact_candidate, Candidate::Miss) && fast_sem {
            let ext = record.extent().unwrap();
            let names: &[&'static str] = if ext == 15 {
                &SHAPE_SOURCE_FIELDS
            } else {
                &TYPED_SOURCE_FIELDS
            };
            let sub_res = if s.has_verified_history_public_root() {
                let sorted: &[(&'static str, NodeDigest)] = if ext == 15 {
                    shape_sorted()
                } else {
                    typed_sorted()
                };
                SourceFields::read_subset_verified(s, record.view(), sorted)
            } else if !self.semantic_previous.is_empty() {
                SourceFields::read_subset(s, record.view(), names)
            } else {
                Err(String::new())
            };
            if let Ok(sub) = sub_res {
                if !self.semantic_previous.is_empty() {
                    if let Some(sk) = SemanticKey::from_source_fields(ext, &sub) {
                        if let Some(p) =
                            self.semantic_candidate(0, &sk, raw, &EmptyGroups, &EmptyShapes)
                        {
                            s.precheck_audit_gate().map_err(err)?;
                            let Output::Object(o, g) = &p.output else {
                                unreachable!()
                            };
                            if slots.insert_id(s, &o.id)? {
                                return Err(err("对象身份重复或修订不符"));
                            }
                            if let Some((i, g)) = g {
                                slots.reserve_group(s)?;
                                if slots.insert_group(s, &o.id, *i, g.restore(s)?)? {
                                    return Err(err("同cut组合并序号重复"));
                                }
                            }
                            let output = Object {
                                id: s.native_text(&o.id)?,
                                kind: s.native_text(&o.kind)?,
                                fields: sub,
                                refs: restore_ref(s, &o.refs)?,
                                sources: restore_coords(s, &o.sources)?,
                            };
                            self.object_records.insert(Rc::clone(&o.id), k.clone());
                            self.object_semantic.insert(Rc::clone(&o.id), sk);
                            self.semantic_current.insert((0, sk), Rc::clone(&p));
                            self.retain(0, k, p);
                            return Ok(output);
                        }
                    }
                }
                preloaded = Some((ext, sub));
            }
        }
        let deps = RefCell::new(Dependencies::default());
        let lookup = RawReads { raw, deps: &deps };
        let mut writes = ObjectWrites { slots, group: None };
        let output = audit_object_record_with_slots_preloaded(
            s,
            record,
            &lookup,
            producer,
            &mut writes,
            checked,
            None,
            prefix,
            false,
            preloaded,
            deadline,
            budget,
        )?;
        semantic_sources(&deps, &output.sources, raw);
        let data = ObjectData::read(&output);
        let id_rc = Rc::clone(&data.id);
        let saved_sem = data.semantic;
        self.object_records.insert(Rc::clone(&id_rc), k.clone());
        let proof = self.save(0, k, deps.into_inner(), Output::Object(data, writes.group));
        if fast_sem {
            let ext = record.extent().unwrap();
            let sk = saved_sem
                .filter(|&(saved_ext, _)| saved_ext == ext)
                .map(|(_, sk)| sk)
                .or_else(|| SemanticKey::from_source_fields(ext, &output.fields));
            if let Some(sk) = sk {
                self.object_semantic.insert(id_rc, sk);
                self.semantic_current.insert((0, sk), proof);
            }
        }
        Ok(output)
    }
    /// 无计费且已完成 Public 闭包核验的对象裸摘要快路径：不读 12/7 个值节点头部、不分配 hex 字符串；
    /// 命中 exact 或 semantic_previous 直接恢复已核 ObjectData，未命中或异常形态返回 Ok(None) 回退原路径。
    pub(super) fn object_hit_by_digest(
        &mut self,
        s: &mut (impl SourceFieldStore + ?Sized),
        digest: NodeDigest,
        raw: &impl RawLookup,
        slots: &mut impl ObjectSlots,
    ) -> Result<Option<Object>, String> {
        if self.previous.is_empty() && self.semantic_previous.is_empty() {
            return Ok(None);
        }
        let exact = if !self.previous.is_empty() {
            let k10 = Key::Canonical(digest, Kind::Object.name(), Some(10));
            if let Some(p) = self.previous.get(&(0, k10.clone())) {
                Some((10u64, k10, Rc::clone(p)))
            } else {
                let k15 = Key::Canonical(digest, Kind::Object.name(), Some(15));
                self.previous
                    .get(&(0, k15.clone()))
                    .map(|p| (15u64, k15, Rc::clone(p)))
            }
        } else {
            None
        };
        if let Some((ext, k, p)) = exact {
            if !p.deps.valid(raw, &EmptyGroups, &EmptyShapes) {
                return Ok(None);
            }
            self.stats.hits += 1;
            self.publish();
            s.precheck_audit_gate().map_err(err)?;
            let Output::Object(o, g) = &p.output else {
                unreachable!()
            };
            if slots.insert_id(s, &o.id)? {
                return Err(err("对象身份重复或修订不符"));
            }
            if let Some((i, g)) = g {
                slots.reserve_group(s)?;
                if slots.insert_group(s, &o.id, *i, g.restore(s)?)? {
                    return Err(err("同cut组合并序号重复"));
                }
            }
            let output = o.restore(s)?;
            self.object_records.insert(Rc::clone(&o.id), k.clone());
            let sk = o
                .semantic
                .filter(|&(saved_ext, _)| saved_ext == ext)
                .map(|(_, sk)| sk)
                .or_else(|| SemanticKey::from_source_fields(ext, &output.fields));
            if let Some(sk) = sk {
                self.object_semantic.insert(Rc::clone(&o.id), sk);
                self.semantic_current.insert((0, sk), Rc::clone(&p));
            }
            self.retain(0, k, p);
            return Ok(Some(output));
        }
        if self.semantic_previous.is_empty() {
            return Ok(None);
        }
        let Some(sem) = sc::path::lookup_object_semantic_digests_verified(
            s.generic_source(),
            &digest,
            shape_sorted(),
            typed_sorted(),
        )
        .map_err(err)?
        else {
            return Ok(None);
        };
        let (ext, sk) = match sem {
            sc::path::VerifiedObjectSemantic::Shape(d) => (15u64, SemanticKey::Shape(d)),
            sc::path::VerifiedObjectSemantic::Typed(d) => (10u64, SemanticKey::Typed(d)),
        };
        let k = Key::Canonical(digest, Kind::Object.name(), Some(ext));
        let Some(p) = self
            .semantic_previous
            .get(&(0, sk))
            .filter(|p| p.deps.valid(raw, &EmptyGroups, &EmptyShapes))
            .cloned()
        else {
            return Ok(None);
        };
        self.stats.hits += 1;
        self.publish();
        s.precheck_audit_gate().map_err(err)?;
        let Output::Object(o, g) = &p.output else {
            unreachable!()
        };
        if slots.insert_id(s, &o.id)? {
            return Err(err("对象身份重复或修订不符"));
        }
        if let Some((i, g)) = g {
            slots.reserve_group(s)?;
            if slots.insert_group(s, &o.id, *i, g.restore(s)?)? {
                return Err(err("同cut组合并序号重复"));
            }
        }
        let output = o.restore(s)?;
        self.object_records.insert(Rc::clone(&o.id), k.clone());
        self.object_semantic.insert(Rc::clone(&o.id), sk);
        self.semantic_current.insert((0, sk), Rc::clone(&p));
        self.retain(0, k, p);
        Ok(Some(output))
    }
    pub(super) fn shape(
        &mut self,
        s: &mut (impl SourceFieldStore + ?Sized),
        object: &Object,
        raw: &impl RawLookup,
        groups: &impl GroupLookup,
        producer: &Cc004Producer,
        checked: &mut BusinessMap<(NodeDigest, bool), i64>,
        prefix: usize,
        deadline: Option<std::time::Instant>,
        budget: Option<&dyn super::super::audit_budget::Budget>,
    ) -> Result<Shape, String> {
        // object_id 不是完整记录身份；配方使用的全部字段均由记录引用绑定。
        let k = self
            .object_records
            .get(object.id.as_str())
            .expect("ordinary object was audited")
            .clone();
        let allow_sem = s.ordinary_unmetered_fast_qualified()
            || (s.ordinary_verified_fast_qualified() && s.has_verified_history_public_root());
        let sk = allow_sem
            .then(|| self.object_semantic.get(object.id.as_str()).cloned())
            .flatten();
        let exact_candidate = self.candidate(1, &k, raw, groups, &EmptyShapes);
        if let Candidate::Hit(p) = exact_candidate {
            let Output::Shape(groups) = p.output else {
                unreachable!()
            };
            if let Some(sk) = sk {
                self.semantic_current.insert((1, sk), Rc::clone(&p));
            }
            self.retain(1, k, p);
            return Ok(Shape { groups });
        }
        if matches!(exact_candidate, Candidate::Miss) {
            if let Some(sk_ref) = sk.as_ref() {
                if let Some(p) = self.semantic_candidate(1, sk_ref, raw, groups, &EmptyShapes) {
                    s.precheck_audit_gate().map_err(err)?;
                    let Output::Shape(groups) = p.output else {
                        unreachable!()
                    };
                    self.semantic_current
                        .insert((1, sk_ref.clone()), Rc::clone(&p));
                    self.retain(1, k, p);
                    return Ok(Shape { groups });
                }
            }
        }
        let deps = RefCell::new(Dependencies::default());
        let output = audit_shape_record(
            s,
            object,
            &RawReads { raw, deps: &deps },
            &GroupReads {
                groups,
                deps: &deps,
            },
            producer,
            checked,
            None,
            prefix,
            deadline,
            budget,
        )?;
        semantic_sources(&deps, &object.sources, raw);
        let proof = self.save(1, k, deps.into_inner(), Output::Shape(output.groups));
        if let Some(sk) = sk {
            self.semantic_current.insert((1, sk), proof);
        }
        Ok(output)
    }
    pub(super) fn witness(
        &mut self,
        s: &mut (impl SourceFieldStore + ?Sized),
        record: &RefValue,
        raw: &impl RawLookup,
        groups: &impl GroupLookup,
        shapes: &impl ShapeLookup,
        slots: &mut impl WitnessSlots,
        deadline: Option<std::time::Instant>,
    ) -> Result<(), String> {
        let k = key(record.view());
        if let Candidate::Hit(p) = self.candidate(2, &k, raw, groups, shapes) {
            let Output::Witness(id, slot) = &p.output else {
                unreachable!()
            };
            slots.reserve(s)?;
            if slots.insert_slot(s, id, *slot)? {
                return Err(err("见证槽位重复/越界"));
            }
            self.retain(2, k, p);
            return Ok(());
        }
        let deps = RefCell::new(Dependencies::default());
        let (id, slot) = audit_witness_record_with_slots(
            s,
            record,
            &RawReads { raw, deps: &deps },
            &GroupReads {
                groups,
                deps: &deps,
            },
            &ShapeReads {
                shapes,
                deps: &deps,
            },
            slots,
            None,
            deadline,
        )?;
        self.save(
            2,
            k,
            deps.into_inner(),
            Output::Witness(id.as_str().into(), slot),
        );
        Ok(())
    }
    /// 无计费且已完成 Public 闭包核验的见证裸摘要命中路径：命中 self.previous 直接应用槽位并保留，
    /// 省去数组枚举阶段的逐见证 reference_header 读取与 hex 编码；未命中返回 Ok(false) 回退原路径。
    pub(super) fn witness_hit_by_digest(
        &mut self,
        s: &mut (impl SourceFieldStore + ?Sized),
        digest: NodeDigest,
        raw: &impl RawLookup,
        groups: &impl GroupLookup,
        shapes: &impl ShapeLookup,
        slots: &mut impl WitnessSlots,
    ) -> Result<bool, String> {
        let k = Key::Canonical(digest, Kind::Object.name(), Some(9));
        let Some(p) = self
            .previous
            .get(&(2, k.clone()))
            .filter(|p| p.deps.valid(raw, groups, shapes))
            .cloned()
        else {
            return Ok(false);
        };
        self.stats.hits += 1;
        self.publish();
        s.precheck_audit_gate().map_err(err)?;
        let Output::Witness(id, slot) = &p.output else {
            unreachable!()
        };
        slots.reserve(s)?;
        if slots.insert_slot(s, id, *slot)? {
            return Err(err("见证槽位重复/越界"));
        }
        self.retain(2, k, p);
        Ok(true)
    }
}

#[derive(Clone)]
struct StepData {
    coord: i64,
    fields: Fields,
    key: Rc<str>,
    reasons: Rc<ContentRef>,
    waiting_count: usize,
    insufficient: bool,
    incomplete: bool,
}
impl StepData {
    fn read(coord: i64, step: &impl source_pending::StepView) -> Self {
        Self {
            coord,
            fields: fields(step.fields(), &source_pending::STEP),
            key: Rc::from(step.key().as_str()),
            reasons: shared_ref(step.reasons()),
            waiting_count: step.waiting_count(),
            insufficient: step.insufficient(),
            incomplete: step.incomplete(),
        }
    }
    fn restore<'a>(
        &self,
        s: &(impl CodecRead + ?Sized),
        object: &'a Object,
    ) -> Result<source_pending::Step<'a>, String> {
        Ok(source_pending::Step {
            object,
            fields: restore_fields(s, &self.fields)?,
            key: s.native_text(&self.key)?,
            reasons: restore_ref(s, &self.reasons)?,
            waiting_count: self.waiting_count,
            insufficient: self.insufficient,
            incomplete: self.incomplete,
        })
    }
    fn bytes(&self) -> usize {
        fields_bytes(&self.fields) + self.key.len() + ref_bytes(&self.reasons)
    }
}
#[derive(Clone)]
struct StepState {
    object: ObjectData,
    data: StepData,
}
impl StepState {
    fn read(coord: i64, step: &dyn source_pending::StepView) -> Self {
        Self {
            object: ObjectData::read(step.object()),
            data: StepData {
                coord,
                fields: fields(step.fields(), &source_pending::STEP),
                key: Rc::from(step.key().as_str()),
                reasons: shared_ref(step.reasons()),
                waiting_count: step.waiting_count(),
                insufficient: step.insufficient(),
                incomplete: step.incomplete(),
            },
        }
    }
    fn matches(&self, coord: i64, step: &dyn source_pending::StepView) -> bool {
        self.data.coord == coord
            && self.data.waiting_count == step.waiting_count()
            && self.data.insufficient == step.insufficient()
            && self.data.incomplete == step.incomplete()
            && self.data.key.as_ref() == step.key().as_str()
            && ref_matches_val(&self.data.reasons, step.reasons())
            && fields_match(&self.data.fields, step.fields())
            && self.object.matches(step.object())
    }
    fn bytes(&self) -> usize {
        self.object.bytes() + self.data.bytes()
    }
}
#[derive(Default)]
struct RequestData {
    key: String,
    bound: Option<i64>,
    steps: Vec<(i64, Option<StepState>)>,
    subjects: Vec<(String, bool)>,
}
impl RequestData {
    fn valid(&self, steps: &impl source_pending::StepLookup) -> bool {
        self.steps
            .iter()
            .all(|(c, old)| match (old, steps.get_step(*c)) {
                (Some(old), Some(current)) => old.matches(*c, current),
                (None, None) => true,
                _ => false,
            })
            && self
                .subjects
                .iter()
                .all(|(id, present)| steps.contains_subject(id) == *present)
    }
    fn bytes(&self) -> usize {
        self.key.capacity()
            + self.steps.capacity() * std::mem::size_of::<(i64, Option<StepState>)>()
            + self
                .steps
                .iter()
                .filter_map(|(_, v)| v.as_ref())
                .map(StepState::bytes)
                .sum::<usize>()
            + self.subjects.capacity() * std::mem::size_of::<(String, bool)>()
            + self
                .subjects
                .iter()
                .map(|(s, _)| s.capacity())
                .sum::<usize>()
    }
}
struct StepReads<'a, T> {
    steps: &'a T,
    reads: &'a RefCell<RequestData>,
}
impl<T: source_pending::StepLookup> source_pending::StepLookup for StepReads<'_, T> {
    fn get_step(&self, coord: i64) -> Option<&dyn source_pending::StepView> {
        let value = self.steps.get_step(coord);
        self.reads
            .borrow_mut()
            .steps
            .push((coord, value.map(|s| StepState::read(coord, s))));
        value
    }
    fn contains_subject(&self, id: &str) -> bool {
        let present = self.steps.contains_subject(id);
        self.reads.borrow_mut().subjects.push((id.into(), present));
        present
    }
}
struct RequestWrites<'a, T> {
    slots: &'a mut T,
    writes: &'a RefCell<RequestData>,
}
impl<T: source_pending::RequestSlots> source_pending::RequestSlots for RequestWrites<'_, T> {
    fn insert_request(&mut self, s: &(impl CodecRead + ?Sized), key: &str) -> Result<bool, String> {
        self.writes.borrow_mut().key = key.into();
        self.slots.insert_request(s, key)
    }
    fn insert_bound(&mut self, s: &(impl CodecRead + ?Sized), coord: i64) -> Result<bool, String> {
        self.writes.borrow_mut().bound = Some(coord);
        self.slots.insert_bound(s, coord)
    }
}
impl OrdinaryProofs {
    pub(super) fn step<'a>(
        &mut self,
        s: &mut (impl SourceFieldStore + ?Sized),
        object: &'a Object,
        raw: &impl RawLookup,
        equal: bool,
    ) -> Result<(i64, source_pending::Step<'a>), String> {
        let k = self
            .object_records
            .get(object.id.as_str())
            .expect("ordinary object was audited")
            .clone();
        let allow_sem = s.ordinary_unmetered_fast_qualified()
            || (s.ordinary_verified_fast_qualified() && s.has_verified_history_public_root());
        let sk = allow_sem
            .then(|| self.object_semantic.get(object.id.as_str()).cloned())
            .flatten();
        let exact_candidate = self.candidate(3, &k, raw, &EmptyGroups, &EmptyShapes);
        if let Candidate::Hit(p) = exact_candidate {
            let Output::Step(data) = &p.output else {
                unreachable!()
            };
            let output = (data.coord, data.restore(s, object)?);
            if let Some(sk) = sk {
                self.semantic_current.insert((3, sk), Rc::clone(&p));
            }
            self.retain(3, k, p);
            return Ok(output);
        }
        if matches!(exact_candidate, Candidate::Miss) {
            if let Some(sk_ref) = sk.as_ref() {
                if let Some(p) = self.semantic_candidate(3, sk_ref, raw, &EmptyGroups, &EmptyShapes)
                {
                    s.precheck_audit_gate().map_err(err)?;
                    let Output::Step(data) = &p.output else {
                        unreachable!()
                    };
                    let output = (data.coord, data.restore(s, object)?);
                    self.semantic_current
                        .insert((3, sk_ref.clone()), Rc::clone(&p));
                    self.retain(3, k, p);
                    return Ok(output);
                }
            }
        }
        let deps = RefCell::new(Dependencies::default());
        let (coord, step) =
            source_pending::step_record(s, object, &RawReads { raw, deps: &deps }, equal)?;
        let proof = self.save(
            3,
            k,
            deps.into_inner(),
            Output::Step(StepData::read(coord, &step)),
        );
        if let Some(sk) = sk {
            self.semantic_current.insert((3, sk), proof);
        }
        Ok((coord, step))
    }
    pub(super) fn observation(
        &mut self,
        s: &mut (impl SourceFieldStore + ?Sized),
        record: &RefValue,
    ) -> Result<bj::TextValue, String> {
        let k = key(record.view());
        if let Some(proof) = self.previous.get(&(5, k.clone())).cloned() {
            let Output::Observation(kind) = &proof.output else {
                unreachable!()
            };
            let output = s.native_text(kind)?;
            self.stats.hits += 1;
            self.publish();
            self.retain(5, k, proof);
            return Ok(output);
        }
        let kind = text(s, record, "kind")?;
        self.save(
            5,
            k,
            Dependencies::default(),
            Output::Observation(kind.as_str().into()),
        );
        Ok(kind)
    }
    pub(super) fn request(
        &mut self,
        s: &mut (impl SourceFieldStore + ?Sized),
        request: &RefValue,
        steps: &impl source_pending::StepLookup,
        slots: &mut impl source_pending::RequestSlots,
        equal: bool,
    ) -> Result<(), String> {
        let k = key(request.view());
        if let Some(p) = self.previous.get(&(4, k.clone())).cloned() {
            let Output::Request(data) = &p.output else {
                unreachable!()
            };
            if data.valid(steps) {
                self.stats.hits += 1;
                self.publish();
                if slots.insert_request(s, &data.key)? {
                    return Err(err("同cut知识请求重复"));
                }
                if let Some(coord) = data.bound {
                    if slots.insert_bound(s, coord)? {
                        return Err(err("CC004知识请求key/subject/来源不一致"));
                    }
                }
                self.retain(4, k, p);
                return Ok(());
            }
            self.stats.invalidations += 1;
            self.publish();
        }
        let data = RefCell::new(RequestData::default());
        source_pending::request_record_with_slots(
            s,
            request,
            &StepReads {
                steps,
                reads: &data,
            },
            &mut RequestWrites {
                slots,
                writes: &data,
            },
            equal,
        )?;
        self.save(
            4,
            k,
            Dependencies::default(),
            Output::Request(data.into_inner()),
        );
        Ok(())
    }
}

#[cfg(all(
    test,
    feature = "s_incremental",
    not(feature = "s_lock_subset_testonly")
))]
#[cfg(not(feature = "s_native_delta_part_b_testonly"))]
mod tests {
    use super::super::tests::{fixture, original_sources, replace_field, STATE};
    use super::*;

    fn run(
        nodes: &mut sc::MemoryNodes,
        root: &ContentRef,
        raw: &[Value],
        rule: &str,
        book: &mut OrdinaryProofs,
    ) -> Result<Counts, String> {
        let mut reader = super::super::super::history::HashReader::metered(nodes, None, None, None);
        audit_generated_with_proofs(
            &mut reader,
            root.into(),
            raw.into(),
            tb02a::PROFILE,
            rule,
            None,
            None,
            book,
        )
    }
    fn run_counted(
        nodes: &mut sc::MemoryNodes,
        root: &ContentRef,
        raw: &[Value],
        rule: &str,
        book: &mut OrdinaryProofs,
    ) -> (Counts, usize) {
        struct Reads<'a> {
            source: &'a mut sc::MemoryNodes,
            count: usize,
        }
        impl NodeSource for Reads<'_> {
            fn read(&mut self, digest: &NodeDigest) -> Result<sc::NodeRead, sc::CodecError> {
                self.count += 1;
                self.source.read(digest)
            }
            fn checked_read(
                &mut self,
                digest: &NodeDigest,
            ) -> Result<Option<sc::job::CheckedFrame>, sc::CodecError> {
                self.count += 1;
                self.source.checked_read(digest)
            }
        }
        let mut source = Reads {
            source: nodes,
            count: 0,
        };
        let mut reader =
            super::super::super::history::HashReader::metered(&mut source, None, None, None);
        let counts = audit_generated_with_proofs(
            &mut reader,
            root.into(),
            raw.into(),
            tb02a::PROFILE,
            rule,
            None,
            None,
            book,
        )
        .unwrap();
        drop(reader);
        (counts, source.count)
    }
    fn oracle(
        nodes: &mut sc::MemoryNodes,
        root: &ContentRef,
        raw: &[Value],
        rule: &str,
    ) -> Result<Counts, String> {
        let mut reader = super::super::super::history::HashReader::metered(nodes, None, None, None);
        audit_generated_frozen_for_test(&mut reader, root, raw, tb02a::PROFILE, rule, None, None)
    }
    #[test]
    fn ordinary_proof_success_reuse_oracle_is_independent_and_two_frontiers_release() {
        let (mut nodes, root, raw, rule) = fixture();
        reset_stats();
        let expected = oracle(&mut nodes, &root, &raw, &rule).unwrap();
        assert_eq!((stats().hits, stats().executions), (0, 0));
        #[cfg(feature = "s_incremental")]
        let heap = super::super::super::audit_owner::allocation_probe::Window::start();
        let live_before = super::super::super::audit_owner::allocation_probe::live_bytes();
        let mut book = OrdinaryProofs::default();
        let (actual, first_reads) = run_counted(&mut nodes, &root, &raw, &rule, &mut book);
        assert_eq!(actual, expected);
        assert!(book.current.keys().any(|(phase, _)| *phase == 3));
        assert!(book.current.keys().any(|(phase, _)| *phase == 4));
        book.commit();
        let one_frontier =
            super::super::super::audit_owner::allocation_probe::live_bytes() - live_before;
        let executions = book.stats.executions;
        let (actual, reused_reads) = run_counted(&mut nodes, &root, &raw, &rule, &mut book);
        assert_eq!(actual, expected);
        assert!(reused_reads < first_reads);
        let two_frontiers =
            super::super::super::audit_owner::allocation_probe::live_bytes() - live_before;
        assert!(book.stats.hits > 0);
        assert!(one_frontier > 0 && two_frontiers > one_frontier);
        assert_eq!(book.stats.executions, executions);
        book.commit();
        let old_entries = book.previous.len();
        assert!(book.current.is_empty());
        book.begin(tb02a::PROFILE, &rule);
        book.commit();
        assert_eq!(book.previous.len(), 0);
        assert!(book.stats.released_bytes > 0);
        let capacity = book.stats;
        drop(book);
        assert_eq!(stats().retained_bytes, 0);
        #[cfg(feature = "s_incremental")]
        {
            let observed = heap.finish();
            eprintln!("ORDINARY_PROOF_CAPACITY entries_before={old_entries} actual_one_frontier={one_frontier} actual_two_frontiers={two_frontiers} {capacity:?}");
            eprintln!("ORDINARY_PROOF_NODE_READS first={first_reads} reused={reused_reads}");
            eprintln!("ORDINARY_PROOF_HEAP {observed}");
            assert_eq!(observed["live_before"], observed["live_after"]);
        }
    }
    #[test]
    fn ordinary_proof_raw_wire_bar_and_original_changes_match_frozen_first_error() {
        let (mut nodes, root, raw, rule) = fixture();
        for (field, value) in [
            ("revision", "2"),
            ("high", "999999"),
            ("raw_text", "modified original"),
        ] {
            let mut book = OrdinaryProofs::default();
            run(&mut nodes, &root, &raw, &rule, &mut book).unwrap();
            book.commit();
            let mut changed = raw.clone();
            changed[0][field] = if field == "revision" {
                json!(raw[0][field].as_i64().unwrap() + 1)
            } else {
                json!(value)
            };
            let expected = oracle(&mut nodes, &root, &changed, &rule).unwrap_err();
            let got = run(&mut nodes, &root, &changed, &rule, &mut book).unwrap_err();
            assert_eq!(got, expected, "{field}");
            assert!(book.stats.invalidations > 0, "{field}");
            let mut cold = OrdinaryProofs::default();
            assert_eq!(
                run(&mut nodes, &root, &changed, &rule, &mut cold).unwrap_err(),
                expected
            );
        }
    }
    #[test]
    fn ordinary_proof_duplicate_global_effect_precedes_later_malformed_record() {
        let (mut nodes, root, raw, rule) = fixture();
        for (collection, expected_text) in
            [("objects", "对象身份重复"), ("witnesses", "见证槽位重复")]
        {
            let array = field(&mut nodes, &root, collection).unwrap();
            let values = elements(&mut nodes, &array).unwrap();
            let malformed = sc::write_value(&mut nodes, &V::Object(vec![])).unwrap();
            let bad = replace_field(
                &mut nodes,
                &root,
                STATE,
                collection,
                V::Array(vec![
                    V::Edge(values[0].digest().unwrap()),
                    V::Edge(values[0].digest().unwrap()),
                    V::Edge(malformed.digest),
                ]),
            );
            let expected = oracle(&mut nodes, &bad, &raw, &rule).unwrap_err();
            assert!(expected.contains(expected_text), "{expected}");
            let mut book = OrdinaryProofs::default();
            run(&mut nodes, &root, &raw, &rule, &mut book).unwrap();
            book.commit();
            let hits = book.stats.hits;
            assert_eq!(
                run(&mut nodes, &bad, &raw, &rule, &mut book).unwrap_err(),
                expected
            );
            assert!(book.stats.hits > hits);
            let mut cold = OrdinaryProofs::default();
            assert_eq!(
                run(&mut nodes, &bad, &raw, &rule, &mut cold).unwrap_err(),
                expected
            );
            // 第三路：保留完整前缀，再附晚处坏记录；已有成功前沿的早期原件依赖失效。
            let mut late_bad_records: Vec<V> = values
                .iter()
                .map(|v| V::Edge(v.digest().unwrap()))
                .collect();
            late_bad_records.push(V::Edge(malformed.digest));
            let invalidated_bad = replace_field(
                &mut nodes,
                &root,
                STATE,
                collection,
                V::Array(late_bad_records),
            );
            let mut invalidated = OrdinaryProofs::default();
            run(&mut nodes, &root, &raw, &rule, &mut invalidated).unwrap();
            invalidated.commit();
            let mut changed = raw.clone();
            changed[0]["revision"] = json!(raw[0]["revision"].as_i64().unwrap() + 1);
            let early_error = oracle(&mut nodes, &root, &changed, &rule).unwrap_err();
            let dual_error = oracle(&mut nodes, &invalidated_bad, &changed, &rule).unwrap_err();
            assert_eq!(
                dual_error, early_error,
                "{collection}: 晚处坏记录不得盖过早期来源错"
            );
            assert_eq!(
                run(
                    &mut nodes,
                    &invalidated_bad,
                    &changed,
                    &rule,
                    &mut invalidated
                )
                .unwrap_err(),
                dual_error
            );
            assert!(invalidated.stats.invalidations > 0);
            let mut cold = OrdinaryProofs::default();
            assert_eq!(
                run(&mut nodes, &invalidated_bad, &changed, &rule, &mut cold).unwrap_err(),
                dual_error
            );
        }
    }
    #[test]
    fn ordinary_proof_checked_refs_hit_registers_coord_after_preceding_object_withdraws() {
        let (mut nodes, root, events, rule) = fixture();
        let mut raw = original_sources(&events, events.len()).unwrap();
        let array = field(&mut nodes, &root, "objects").unwrap();
        let records = elements(&mut nodes, &array).unwrap();
        let producer = Cc004Producer::new(tb02a::PROFILE, &rule);
        let mut book = OrdinaryProofs::default();
        book.begin(tb02a::PROFILE, &rule);
        let mut ids = bj::new_map(None);
        let mut groups = bj::new_map(None);
        let mut checked = bj::new_map(None);
        let mut selected = None;
        for record in &records {
            let before = checked.len();
            let object = book
                .object(
                    &mut nodes,
                    record,
                    &raw,
                    &producer,
                    &mut FullObjectSlots {
                        ids: &mut ids,
                        groups: &mut groups,
                        owners: None,
                    },
                    &mut checked,
                    events.len(),
                    None,
                    None,
                )
                .unwrap();
            if before > 0
                && checked.len() == before
                && object.kind != CC006_SHAPE_KIND
                && !object.sources.is_empty()
            {
                selected = Some((reference(record.view()), object.sources[0]));
                break;
            }
        }
        let (record, coord) = selected.expect("真实B对象复用A已登记的引用");
        let k = key((&record).into());
        assert!(book.current[&(0, k)]
            .deps
            .raw
            .iter()
            .any(|(c, value)| *c == coord && value.is_some()));
        book.commit();
        let mut changed = *raw.get(&coord).unwrap();
        changed.wire[0] ^= 1;
        raw.insert(coord, changed).unwrap();
        let record = RefValue::from(record);
        let old = audit_object_record(
            &mut nodes,
            &record,
            &raw,
            &producer,
            &mut bj::new_map(None),
            &mut bj::new_map(None),
            &mut bj::new_map(None),
            None,
            events.len(),
            false,
            None,
            None,
        )
        .err()
        .unwrap();
        book.begin(tb02a::PROFILE, &rule);
        let new = book
            .object(
                &mut nodes,
                &record,
                &raw,
                &producer,
                &mut FullObjectSlots {
                    ids: &mut bj::new_map(None),
                    groups: &mut bj::new_map(None),
                    owners: None,
                },
                &mut bj::new_map(None),
                events.len(),
                None,
                None,
            )
            .err()
            .unwrap();
        assert_eq!(new, old);
        assert!(new.contains("真实完整八字段原件"));
        assert_eq!(book.stats.invalidations, 1);
    }
    #[test]
    fn ordinary_proof_group_dependency_changes_invalidate_same_shape_root() {
        let (mut nodes, root, events, rule) = fixture();
        let raw = original_sources(&events, events.len()).unwrap();
        let mut book = OrdinaryProofs::default();
        run(&mut nodes, &root, &events, &rule, &mut book).unwrap();
        book.commit();
        let shape_key = book
            .previous
            .iter()
            .find_map(|((phase, k), _)| (*phase == 1).then(|| k.clone()))
            .unwrap();
        let Output::Object(object, _) = &book.previous[&(0, shape_key.clone())].output else {
            panic!()
        };
        let object = object.restore(&nodes).unwrap();
        let mut groups = bj::new_map(None);
        for proof in book.previous.values() {
            if let Output::Object(_, Some((index, g))) = &proof.output {
                groups.insert(*index, g.restore(&nodes).unwrap()).unwrap();
            }
        }
        let Output::Shape(indices) = book.previous[&(1, shape_key)].output else {
            panic!()
        };
        let group = groups.get_mut(&indices[0]).unwrap();
        group.anchor += 1;
        let producer = Cc004Producer::new(tb02a::PROFILE, &rule);
        let old = audit_shape_record(
            &mut nodes,
            &object,
            &raw,
            &groups,
            &producer,
            &mut bj::new_map(None),
            None,
            events.len(),
            None,
            None,
        )
        .err()
        .unwrap();
        book.current.clear();
        let new = book
            .shape(
                &mut nodes,
                &object,
                &raw,
                &groups,
                &producer,
                &mut bj::new_map(None),
                events.len(),
                None,
                None,
            )
            .err()
            .unwrap();
        assert_eq!(new, old);
        assert!(new.contains("形态窗口"));
        assert!(book.stats.invalidations > 0);
    }
    #[test]
    fn ordinary_proof_request_negative_subject_dependency_cannot_be_reused() {
        struct Steps(bool);
        impl source_pending::StepLookup for Steps {
            fn get_step(&self, _: i64) -> Option<&dyn source_pending::StepView> {
                None
            }
            fn contains_subject(&self, id: &str) -> bool {
                self.0 && id == "subject"
            }
        }
        #[derive(Default)]
        struct Slots;
        impl source_pending::RequestSlots for Slots {
            fn insert_request(
                &mut self,
                _: &(impl CodecRead + ?Sized),
                _: &str,
            ) -> Result<bool, String> {
                Ok(false)
            }
            fn insert_bound(
                &mut self,
                _: &(impl CodecRead + ?Sized),
                _: i64,
            ) -> Result<bool, String> {
                Ok(false)
            }
        }
        let mut nodes = sc::MemoryNodes::default();
        let request: RefValue = sc::write_value(
            &mut nodes,
            &V::Object(vec![
                ("request_id".into(), V::String("[\"other\",\"0\"]".into())),
                ("subject_id".into(), V::String("subject".into())),
                ("axes".into(), V::Null),
                ("reasons".into(), V::Null),
                ("source_coords".into(), V::Null),
            ]),
        )
        .unwrap()
        .content_ref()
        .into();
        let mut book = OrdinaryProofs::default();
        book.request(&mut nodes, &request, &Steps(false), &mut Slots, true)
            .unwrap();
        book.commit();
        let expected = source_pending::request_record_with_slots(
            &mut nodes,
            &request,
            &Steps(true),
            &mut Slots,
            true,
        )
        .unwrap_err();
        assert_eq!(
            book.request(&mut nodes, &request, &Steps(true), &mut Slots, true)
                .unwrap_err(),
            expected
        );
        assert!(expected.contains("知识主体被绑定"));
        assert_eq!(book.stats.invalidations, 1);
    }
    #[test]
    fn ordinary_proof_step_bar_and_witness_shape_dependencies_match_old_local_kernel() {
        let (mut nodes, root, events, rule) = fixture();
        let mut raw = original_sources(&events, events.len()).unwrap();
        let mut book = OrdinaryProofs::default();
        run(&mut nodes, &root, &events, &rule, &mut book).unwrap();
        book.commit();
        let (step_key, coord) = book
            .previous
            .iter()
            .find_map(|((phase, key), proof)| {
                if *phase != 3 {
                    return None;
                }
                let Output::Step(step) = &proof.output else {
                    unreachable!()
                };
                Some((key.clone(), step.coord))
            })
            .unwrap();
        let Output::Object(object, _) = &book.previous[&(0, step_key)].output else {
            unreachable!()
        };
        let object = object.restore(&nodes).unwrap();
        let mut changed = *raw.get(&coord).unwrap();
        changed.bar[0] ^= 1;
        raw.insert(coord, changed).unwrap();
        let expected = source_pending::step_record(&mut nodes, &object, &raw, true)
            .err()
            .unwrap();
        assert_eq!(
            book.step(&mut nodes, &object, &raw, true).err().unwrap(),
            expected
        );
        assert!(expected.contains("同cut原始来源"));
        let raw = original_sources(&events, events.len()).unwrap();
        let (witness_key, id, slot) = book
            .previous
            .iter()
            .find_map(|((phase, key), proof)| {
                if *phase != 2 {
                    return None;
                }
                let Output::Witness(id, slot) = &proof.output else {
                    unreachable!()
                };
                Some((key.clone(), id.clone(), *slot))
            })
            .unwrap();
        let mut groups = bj::new_map(None);
        let mut shapes = bj::new_map(None);
        for ((phase, key), proof) in &book.previous {
            if let Output::Object(_, Some((index, group))) = &proof.output {
                groups
                    .insert(*index, group.restore(&nodes).unwrap())
                    .unwrap();
            }
            if *phase == 1 {
                let Output::Shape(indices) = proof.output else {
                    unreachable!()
                };
                let Output::Object(object, _) = &book.previous[&(0, key.clone())].output else {
                    unreachable!()
                };
                shapes
                    .insert(
                        nodes.native_text(&object.id).unwrap(),
                        Shape { groups: indices },
                    )
                    .unwrap();
            }
        }
        let shape = shapes.get_mut(id.as_str()).unwrap();
        shape.groups[slot as usize] = (shape.groups[slot as usize] + 1) % groups.len() as i64;
        let (w_format, w_root, _, w_extent) = witness_key.parts();
        let witness: RefValue = ContentRef {
            format: w_format,
            root: w_root,
            kind: Kind::Object,
            extent: w_extent,
        }
        .into();
        let expected = audit_witness_record(
            &mut nodes,
            &witness,
            &raw,
            &groups,
            &shapes,
            &mut bj::new_map(None),
            None,
            None,
        )
        .unwrap_err();
        let invalidations = book.stats.invalidations;
        assert_eq!(
            book.witness(
                &mut nodes,
                &witness,
                &raw,
                &groups,
                &shapes,
                &mut FullWitnessSlots(&mut bj::new_map(None)),
                None
            )
            .unwrap_err(),
            expected
        );
        assert!(book.stats.invalidations > invalidations);
    }

    #[test]
    fn ordinary_proof_root_declaration_errors_match_independent_oracle() {
        let (mut nodes, root, raw, rule) = fixture();
        for index in 0..3 {
            let mut book = OrdinaryProofs::default();
            run(&mut nodes, &root, &raw, &rule, &mut book).unwrap();
            book.commit();
            let mut altered = root.clone();
            match index {
                0 => altered.kind = Kind::Array,
                1 => altered.extent = Some(root.extent.unwrap() + 1),
                _ => altered.format = "wrong-format".into(),
            }
            let expected = oracle(&mut nodes, &altered, &raw, &rule).unwrap_err();
            assert_eq!(
                run(&mut nodes, &altered, &raw, &rule, &mut book).unwrap_err(),
                expected
            );
        }
    }

    #[test]
    fn ordinary_proof_complete_ref_and_profile_rule_are_not_digest_only_keys() {
        let (mut nodes, root, raw, rule) = fixture();
        let mut book = OrdinaryProofs::default();
        run(&mut nodes, &root, &raw, &rule, &mut book).unwrap();
        book.commit();
        let ((phase, original), _) = book.previous.iter().find(|((p, _), _)| *p == 0).unwrap();
        let phase = *phase;
        for field in 0..3 {
            let (mut fmt, root, mut kind, mut extent) = original.parts();
            let k = match field {
                0 => {
                    fmt.push_str("-wrong");
                    Key::Raw(fmt, root, kind, extent)
                }
                1 => {
                    kind = "JsonText";
                    match original {
                        Key::Canonical(d, _, ext) => Key::Canonical(*d, kind, *ext),
                        Key::Raw(f, r, _, ext) => Key::Raw(f.clone(), r.clone(), kind, *ext),
                    }
                }
                _ => {
                    extent = Some(999);
                    match original {
                        Key::Canonical(d, k, _) => Key::Canonical(*d, *k, extent),
                        Key::Raw(f, r, k, _) => Key::Raw(f.clone(), r.clone(), *k, extent),
                    }
                }
            };
            assert!(!book.previous.contains_key(&(phase, k)));
        }
        assert!(!book.previous.contains_key(&(9, original.clone())));
        book.begin("different-profile", &rule);
        assert!(book.previous.is_empty());
        book.begin(tb02a::PROFILE, "different-rule");
        assert!(book.previous.is_empty());
        assert!(book.semantic_previous.is_empty());
    }

    #[test]
    fn ordinary_proof_semantic_key_reuses_across_published_generation_and_invalidates_on_raw_change(
    ) {
        let (mut nodes, root, raw, rule) = fixture();
        let mut book = OrdinaryProofs::default();
        let first = run(&mut nodes, &root, &raw, &rule, &mut book).unwrap();
        assert_eq!(first, oracle(&mut nodes, &root, &raw, &rule).unwrap());
        book.commit();
        let exec_after_first = book.stats.executions;

        // 仅递增所有生成对象的 published_generation（跨 cut 真实变化），全部对象根摘要改变，
        // 但语义字段不变，应通过 semantic_previous 全量复用且与冻结 oracle 逐位一致。
        let objects_arr = field(&mut nodes, &root, "objects").unwrap();
        let objects = elements(&mut nodes, &objects_arr).unwrap();
        assert!(!objects.is_empty());
        let mut updated = Vec::with_capacity(objects.len());
        for obj in &objects {
            let names: &[&str] = if obj.extent() == Some(15) {
                &super::super::super::object_records::SHAPE_SEALED_FIELDS
            } else {
                &super::super::super::object_records::TYPED_SEALED_FIELDS
            };
            let next_gen = number(&mut nodes, obj, "published_generation").unwrap() + 1;
            let written = replace_field(
                &mut nodes,
                obj,
                names,
                "published_generation",
                V::Number(sc::NumberToken::parse(&next_gen.to_string()).unwrap()),
            );
            assert_ne!(written.digest().unwrap(), obj.digest().unwrap());
            updated.push(V::Edge(written.digest().unwrap()));
        }
        let next_root = replace_field(&mut nodes, &root, STATE, "objects", V::Array(updated));
        let expected = oracle(&mut nodes, &next_root, &raw, &rule).unwrap();
        let got = run(&mut nodes, &next_root, &raw, &rule, &mut book).unwrap();
        assert_eq!(got, expected);
        assert_eq!(book.stats.executions, exec_after_first);
        assert!(book.stats.hits > 0);
        book.commit();

        // 原始依赖变更时，语义缓存必须失效并与冻结 oracle 返回完全一致的首报错误。
        let mut changed = raw.clone();
        changed[0]["revision"] = json!(raw[0]["revision"].as_i64().unwrap() + 1);
        let expected_err = oracle(&mut nodes, &next_root, &changed, &rule).unwrap_err();
        let inv_before = book.stats.invalidations;
        let got_err = run(&mut nodes, &next_root, &changed, &rule, &mut book).unwrap_err();
        assert_eq!(got_err, expected_err);
        assert!(book.stats.invalidations > inv_before);
    }

    #[test]
    fn ordinary_preloaded_non_text_kind_matches_cold_error_verbatim() {
        let (mut nodes, root, raw, rule) = fixture();
        let objects_arr = field(&mut nodes, &root, "objects").unwrap();
        let objects = elements(&mut nodes, &objects_arr).unwrap();
        let typed = objects
            .iter()
            .find(|obj| obj.extent() == Some(10))
            .expect("fixture must contain a typed extent-10 object");
        let bad_obj = replace_field(
            &mut nodes,
            typed,
            &super::super::super::object_records::TYPED_SEALED_FIELDS,
            "kind",
            V::Bool(true),
        );
        let bad_root = replace_field(
            &mut nodes,
            &root,
            STATE,
            "objects",
            V::Array(vec![V::Edge(bad_obj.digest().unwrap())]),
        );
        let expected_err = oracle(&mut nodes, &bad_root, &raw, &rule).unwrap_err();
        assert_eq!(expected_err, "SourceAuditInvalid：kind不是文本");

        // 1) 空 semantic_previous + 已核验历史 Public 根（必须命中 read_subset_verified -> preloaded 路径）
        struct CountingSource<'a> {
            inner: &'a mut sc::MemoryNodes,
            reads: usize,
        }
        impl NodeSource for CountingSource<'_> {
            fn read(&mut self, digest: &NodeDigest) -> Result<sc::NodeRead, sc::CodecError> {
                self.reads += 1;
                self.inner.read(digest)
            }
            fn checked_read(
                &mut self,
                digest: &NodeDigest,
            ) -> Result<Option<sc::job::CheckedFrame>, sc::CodecError> {
                self.reads += 1;
                self.inner.checked_read(digest)
            }
        }
        let unverified_reads = {
            let mut counted = CountingSource {
                inner: &mut nodes,
                reads: 0,
            };
            let mut book = OrdinaryProofs::default();
            let mut reader =
                super::super::super::history::HashReader::metered(&mut counted, None, None, None);
            assert!(!reader.has_verified_history_public_root());
            let err_unverified = audit_generated_with_proofs(
                &mut reader,
                (&bad_root).into(),
                raw.as_slice().into(),
                tb02a::PROFILE,
                &rule,
                None,
                None,
                &mut book,
            )
            .unwrap_err();
            assert_eq!(err_unverified, expected_err);
            drop(reader);
            counted.reads
        };
        let verified_reads = {
            let mut counted = CountingSource {
                inner: &mut nodes,
                reads: 0,
            };
            let mut book_empty = OrdinaryProofs::default();
            let mut reader =
                super::super::super::history::HashReader::metered(&mut counted, None, None, None)
                    .with_verified_history_public_root_for_test(bad_root.digest().unwrap());
            assert!(reader.has_verified_history_public_root());
            let got_empty = audit_generated_with_proofs(
                &mut reader,
                (&bad_root).into(),
                raw.as_slice().into(),
                tb02a::PROFILE,
                &rule,
                None,
                None,
                &mut book_empty,
            )
            .unwrap_err();
            assert_eq!(got_empty, expected_err);
            drop(reader);
            counted.reads
        };
        assert!(
            verified_reads < unverified_reads,
            "verified-root 预载应经 read_subset_verified 免读键字符串节点，verified={verified_reads} unverified={unverified_reads}"
        );

        // 2) 非空 semantic_previous（跨代语义未命中后沿用 preloaded）
        let mut book_warm = OrdinaryProofs::default();
        run(&mut nodes, &root, &raw, &rule, &mut book_warm).unwrap();
        book_warm.commit();
        let got_warm = run(&mut nodes, &bad_root, &raw, &rule, &mut book_warm).unwrap_err();
        assert_eq!(got_warm, expected_err);
    }

    #[test]
    fn verified_sorted_field_keys_init_uses_zero_heap_allocations() {
        let heap = super::super::super::audit_owner::allocation_probe::Window::start();
        let shape = sc::path::sorted_verified_field_keys(&SHAPE_SOURCE_FIELDS);
        let typed = sc::path::sorted_verified_field_keys(&TYPED_SOURCE_FIELDS);
        let observed = heap.finish();
        assert_eq!(shape.len(), SHAPE_SOURCE_FIELDS.len());
        assert_eq!(typed.len(), TYPED_SOURCE_FIELDS.len());
        assert_eq!(observed["allocated_bytes"], 0);
        assert_eq!(observed["live_before"], observed["live_after"]);
    }

    #[test]
    fn ordinary_shared_ref_fields_and_cached_semantic_preserve_parity_and_scoped_fallback() {
        let mut nodes = sc::MemoryNodes::new();
        let make_ref = |nodes: &mut sc::MemoryNodes, label: &str| {
            sc::write_value(nodes, &sc::Value::String(label.into()))
                .unwrap()
                .content_ref()
        };
        let typed_refs: Vec<(&'static str, ContentRef)> = TYPED_SOURCE_FIELDS
            .iter()
            .map(|&name| (name, make_ref(&mut nodes, name)))
            .collect();
        let native_fields = NativeRefFields::try_from_views(
            typed_refs.iter().map(|(n, r)| (*n, sc::RefView::from(r))),
            None,
        )
        .unwrap();
        let plain_root = make_ref(&mut nodes, "input_refs");
        let object = Object {
            id: bj::TextValue::from("obj-1".to_owned()),
            kind: bj::TextValue::from("bi".to_owned()),
            fields: SourceFields(crate::v3::audit_store::RefFields::Plain(native_fields)),
            refs: RefValue::from(plain_root.clone()),
            sources: SourceCoords::Original(sc::CodecVec::from_plain(vec![10, 20])),
        };
        let data = ObjectData::read(&object);
        assert!(data.semantic.is_some());
        assert!(
            data.semantic.map(|(_, sk)| sk) == SemanticKey::from_source_fields(10, &object.fields)
        );
        assert!(data.matches(&object));

        // Unscoped restore shares Rc/NativeRc payloads and preserves transport/field parity.
        let unscoped = crate::v3::audit_store::NativeAdmission(None);
        let restored = data.restore(&unscoped).unwrap();
        assert!(matches!(
            restored.fields.0,
            crate::v3::audit_store::RefFields::Shared(_)
        ));
        assert!(matches!(restored.refs, RefValue::Shared(_)));
        assert!(matches!(restored.sources, SourceCoords::Shared(_)));
        assert_eq!(restored.fields.0.len(), TYPED_SOURCE_FIELDS.len());
        assert_eq!(restored.refs, RefValue::from(plain_root.clone()));
        assert_eq!(restored.refs.root(), plain_root.root.as_str());
        assert_eq!(
            serde_json::to_value(&restored.refs).unwrap(),
            plain_root.to_transport_json()
        );
        assert!(data.matches(&restored));
        let re_read = ObjectData::read(&restored);
        assert!(Rc::ptr_eq(&data.fields, &re_read.fields));
        assert!(Rc::ptr_eq(&data.refs, &re_read.refs));
        assert!(matches!(
            unscoped.native_ref_clone(&restored.refs).unwrap(),
            RefValue::Shared(_)
        ));

        // Under an active WorkScope, restore/get_admitted/native_ref_clone fall back to admitted Plain/Original.
        let budget = crate::v3::audit_owner::native::Budget::new(1024 * 1024, 0).unwrap();
        let before = budget.live();
        budget
            .codec_work()
            .unwrap()
            .run(|scope| {
                let scoped = crate::v3::audit_store::NativeAdmission(Some(scope));
                let scoped_obj = data.restore(&scoped).unwrap();
                assert!(matches!(
                    scoped_obj.fields.0,
                    crate::v3::audit_store::RefFields::Plain(_)
                ));
                assert!(matches!(scoped_obj.refs, RefValue::Plain(_)));
                assert!(matches!(scoped_obj.sources, SourceCoords::Original(_)));
                let admitted_field = restored
                    .fields
                    .0
                    .get_admitted(&scoped, TYPED_SOURCE_FIELDS[0])
                    .unwrap()
                    .unwrap();
                assert!(matches!(admitted_field, RefValue::Plain(_)));
                let cloned_ref = scoped.native_ref_clone(&restored.refs).unwrap();
                assert!(matches!(cloned_ref, RefValue::Plain(_)));
                assert!(budget.live() > before);
                drop((scoped_obj, admitted_field, cloned_ref));
                Ok::<_, sc::CodecError>(())
            })
            .unwrap();
        assert_eq!(budget.live(), before);
    }

    #[test]
    fn ordinary_ptr_eq_matches_and_compact_digest_hash_parity() {
        use std::hash::BuildHasher as _;
        let mut nodes = sc::MemoryNodes::new();
        let p1 = sc::write_value(&mut nodes, &V::String("g1".into()))
            .unwrap()
            .content_ref();
        let p2 = sc::write_value(&mut nodes, &V::String("g2".into()))
            .unwrap()
            .content_ref();
        let group = Group {
            payload: RefValue::from(p1.clone()),
            members: SourceCoords::Original(sc::CodecVec::from_plain(vec![1, 2])),
            sources: SourceCoords::Original(sc::CodecVec::from_plain(vec![3, 4])),
            anchor: 42,
        };
        let gd = GroupData::read(&group);
        let unscoped = crate::v3::audit_store::NativeAdmission(None);
        let restored = gd.restore(&unscoped).unwrap();
        assert!(gd.matches(&restored));
        assert!(gd.matches(&group));

        let mut wrong_anchor = gd.restore(&unscoped).unwrap();
        wrong_anchor.anchor = 43;
        assert!(!gd.matches(&wrong_anchor));

        let mut wrong_payload = gd.restore(&unscoped).unwrap();
        wrong_payload.payload = RefValue::from(p2);
        assert!(!gd.matches(&wrong_payload));

        let mut wrong_members = gd.restore(&unscoped).unwrap();
        wrong_members.members = SourceCoords::Original(sc::CodecVec::from_plain(vec![1, 9]));
        assert!(!gd.matches(&wrong_members));

        let mut wrong_sources = gd.restore(&unscoped).unwrap();
        wrong_sources.sources = SourceCoords::Original(sc::CodecVec::from_plain(vec![3, 5]));
        assert!(!gd.matches(&wrong_sources));

        let bh = FastProofBuildHasher::default();
        let d_a = [0x11u8; 32];
        let d_b = [0x22u8; 32];
        let k1 = Key::Canonical(d_a, Kind::Object.name(), Some(10));
        let k2 = Key::Canonical(d_a, Kind::Object.name(), Some(10));
        assert!(k1 == k2);
        assert_eq!(bh.hash_one(&k1), bh.hash_one(&k2));

        let sk1 = SemanticKey::Typed([d_a; 7]);
        let sk2 = SemanticKey::Typed([d_a; 7]);
        let sk3 = SemanticKey::Shape([d_b; 12]);
        assert!(sk1 == sk2);
        assert_eq!(bh.hash_one(sk1), bh.hash_one(sk2));
        assert!(sk1 != sk3);
    }
}

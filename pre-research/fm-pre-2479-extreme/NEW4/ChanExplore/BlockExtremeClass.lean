import Chan.Defs.Level.SameLevel
import Chan.Defs.Level.NoCap
import Chan.Defs.Level.Canonical
import Chan.Defs.Alt.Zigzag

namespace ChanExplore.BlockExtreme

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level

section CoreDefinitions

variable {P : Type _} [LinearOrder P]

/-- 相邻两段方向严格交替。 -/
def Alternating (xs : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, xs[n]? = some a → xs[n + 1]? = some b → a.dir ≠ b.dir

/-- 相邻两段按 `zigEnd = zigStart` 共端相接。 -/
def Joined (xs : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, xs[n]? = some a → xs[n + 1]? = some b → a.zigEnd = b.zigStart

/-- 每段严格非退化（无单价平段 `lo = hi`）。 -/
def StrictSegs (xs : List (Seg P)) : Prop :=
  ∀ s ∈ xs, s.range.lo < s.range.hi

/-- 块内至少存在一个连续三段成核窗口。 -/
def HasSeed (xs : List (Seg P)) : Prop :=
  ∃ k, k + 3 ≤ xs.length ∧ Center.CanSeedCenter xs k = true

/-- 底层交替共端严格非退化且含成核窗的合法块（长度至少为 3）。 -/
structure ValidBaseBlock (blk : List (Seg P)) : Prop where
  len_ge : 3 ≤ blk.length
  alt : Alternating blk
  joined : Joined blk
  strict : StrictSegs blk
  seeded : HasSeed blk

/-- 块段数奇偶性。 -/
inductive Parity where
  | odd
  | even
  deriving DecidableEq, Repr

/-- 整块极值（最高点或最低点）相对块首末两端的位置四分（穷尽且互斥）。 -/
inductive ExtLoc where
  | start
  | finish
  | interior
  | bothEnds
  deriving DecidableEq, Repr

/-- 首段方向与「首端到尾端净方向」的关系三分（穷尽且互斥）。 -/
inductive NetRel where
  | aligned
  | flat
  | reversed
  deriving DecidableEq, Repr

/-- 块完全分类标签：奇偶 × 首段方向 × 最高点位置 × 最低点位置 × 净方向关系。 -/
structure BlockClass where
  parity : Parity
  firstDir : Dir
  hiLoc : ExtLoc
  loLoc : ExtLoc
  netRel : NetRel
  deriving DecidableEq

/-- 全部 192 种理论组合的显式列表（2 × 2 × 4 × 4 × 3 = 192）。 -/
def allBlockClasses : List BlockClass :=
  ([Parity.odd, Parity.even]).flatMap fun par =>
  ([Dir.up, Dir.down]).flatMap fun d =>
  ([ExtLoc.start, ExtLoc.finish, ExtLoc.interior, ExtLoc.bothEnds]).flatMap fun hi =>
  ([ExtLoc.start, ExtLoc.finish, ExtLoc.interior, ExtLoc.bothEnds]).flatMap fun lo =>
  ([NetRel.aligned, NetRel.flat, NetRel.reversed]).map fun nr =>
    ⟨par, d, hi, lo, nr⟩

/-- 精确刻画底层严格非退化交替共端成核块的可行 24 类。 -/
def IsPossibleClass (c : BlockClass) : Bool :=
  match c.parity, c.firstDir, c.hiLoc, c.loLoc, c.netRel with
  -- 奇数向上（6 类：1 标准 + 5 非标准）
  | .odd,  .up,   .finish,   .start,    .aligned  => true
  | .odd,  .up,   .finish,   .interior, .aligned  => true
  | .odd,  .up,   .interior, .start,    .aligned  => true
  | .odd,  .up,   .interior, .interior, _         => true
  -- 奇数向下（6 类：1 标准 + 5 非标准）
  | .odd,  .down, .start,    .finish,   .aligned  => true
  | .odd,  .down, .start,    .interior, .aligned  => true
  | .odd,  .down, .interior, .finish,   .aligned  => true
  | .odd,  .down, .interior, .interior, _         => true
  -- 偶数向上（6 类：5 严格端点/内部 + 1 首末并列最低）
  | .even, .up,   .interior, .start,    .aligned  => true
  | .even, .up,   .interior, .finish,   .reversed => true
  | .even, .up,   .interior, .bothEnds, .flat     => true
  | .even, .up,   .interior, .interior, _         => true
  -- 偶数向下（6 类：5 严格端点/内部 + 1 首末并列最高）
  | .even, .down, .start,    .interior, .aligned  => true
  | .even, .down, .finish,   .interior, .reversed => true
  | .even, .down, .bothEnds, .interior, .flat     => true
  | .even, .down, .interior, .interior, _         => true
  | _,     _,     _,         _,         _         => false

/-- 整块凸包区间。 -/
def blockHull (blk : List (Seg P)) (hne : blk ≠ []) : Bar P :=
  match blk, hne with
  | a :: tail, _ => hullInterval a.range (tail.map Seg.range)

/-- 块首端价格（首段 `zigStart`）。 -/
def blockStart (blk : List (Seg P)) (hne : blk ≠ []) : P :=
  (blk.head hne).zigStart

/-- 块尾端价格（末段 `zigEnd`）。 -/
def blockEnd (blk : List (Seg P)) (hne : blk ≠ []) : P :=
  (blk.getLast hne).zigEnd

/-- 极值 `v` 相对首尾价格 `(p0, pn)` 的四分位置。 -/
def extLocOf (p0 pn v : P) : ExtLoc :=
  if p0 = v then
    if pn = v then .bothEnds else .start
  else
    if pn = v then .finish else .interior

/-- 首段方向 `d0` 与净方向 `(p0 → pn)` 的三分关系。 -/
def netRelOf (d0 : Dir) (p0 pn : P) : NetRel :=
  if p0 = pn then .flat
  else match d0 with
    | .up => if p0 < pn then .aligned else .reversed
    | .down => if pn < p0 then .aligned else .reversed

/-- 对任意非空段块赋予唯一分类标签。 -/
def classifyBlock (blk : List (Seg P)) (hne : blk ≠ []) : BlockClass :=
  let h := blockHull blk hne
  let p0 := blockStart blk hne
  let pn := blockEnd blk hne
  let d0 := (blk.head hne).dir
  let par := if blk.length % 2 = 1 then Parity.odd else Parity.even
  ⟨par, d0, extLocOf p0 pn h.hi, extLocOf p0 pn h.lo, netRelOf d0 p0 pn⟩

/-- 按给定 `CoarseDirPolicy` 粗化后的方向与净方向是否严格一致。 -/
def coarseMatchesNet (pol : CoarseDirPolicy) (blk : List (Seg P)) (hne : blk ≠ []) : Bool :=
  let d := pol.dirOf (blk.head hne)
  let p0 := blockStart blk hne
  let pn := blockEnd blk hne
  match d with
  | .up => decide (p0 < pn)
  | .down => decide (pn < p0)

/-- 按给定 `CoarseDirPolicy` 粗化后的方向是否允许构造真实端点的 `DirectedEndpoints`（不逆向）。 -/
def coarseCompatibleDirected (pol : CoarseDirPolicy) (blk : List (Seg P)) (hne : blk ≠ []) : Bool :=
  let d := pol.dirOf (blk.head hne)
  let p0 := blockStart blk hne
  let pn := blockEnd blk hne
  match d with
  | .up => decide (p0 ≤ pn)
  | .down => decide (pn ≤ p0)

end CoreDefinitions

section ClassificationTheorems

variable {P : Type _} [LinearOrder P]

/-- 枚举组合计数：全部理论组合共 192 种。 -/
theorem card_allBlockClasses : allBlockClasses.length = 192 := by
  decide +kernel

/-- 枚举组合计数：可行类共 24 种。 -/
theorem card_possibleClasses : (allBlockClasses.filter IsPossibleClass).length = 24 := by
  decide +kernel

/-- 枚举组合计数：不可能组合共 168 种。 -/
theorem card_impossibleClasses :
    (allBlockClasses.filter (fun c => !IsPossibleClass c)).length = 168 := by
  decide +kernel

/-- `allBlockClasses` 覆盖全部 `BlockClass`（穷尽性）。 -/
theorem mem_allBlockClasses (c : BlockClass) : c ∈ allBlockClasses := by
  rcases c with ⟨par, d, hi, lo, nr⟩
  cases par <;> cases d <;> cases hi <;> cases lo <;> cases nr <;> decide

/-- `allBlockClasses` 无重复（列表层面互斥性）。 -/
theorem nodup_allBlockClasses : allBlockClasses.Nodup := by
  decide +kernel

/-- 分类函数对任意非空块穷尽且互斥（唯一落入一类）。 -/
theorem classifyBlock_exhaustive_and_exclusive (blk : List (Seg P)) (hne : blk ≠ []) :
    ∃! c : BlockClass, classifyBlock blk hne = c :=
  ⟨classifyBlock blk hne, rfl, fun _ h => h.symm⟩

/-- 主干 `CoarseDirPolicy` 当前唯一构造子为 `.firstSegment`。 -/
theorem coarseDirPolicy_eq_firstSegment (pol : CoarseDirPolicy) : pol = .firstSegment := by
  cases pol; rfl

/-- `BlockRule.coarsen` 在整块上产出的段方向等于首段方向、值域等于 `blockHull`。 -/
theorem coarsen_whole_eq_blockHull (blk : List (Seg P)) (hne : blk ≠ []) (pol : CoarseDirPolicy) :
    ∃ s, BlockRule.coarsen blk 0 blk.length pol = some s ∧
      s.dir = (blk.head hne).dir ∧ s.range = blockHull blk hne := by
  cases blk with
  | nil => exact False.elim (hne rfl)
  | cons a tail =>
    have hlen : 0 < (a :: tail).length := Nat.succ_pos _
    have hex : (a :: tail).extract 0 (a :: tail).length = a :: tail := by
      simp [List.extract_eq_take_drop]
    refine ⟨⟨pol.dirOf a, hullInterval a.range (tail.map Seg.range),
      tail.foldl (fun source s => source.join s.source) a.source⟩, ?_, ?_, rfl⟩
    · simp [BlockRule.coarsen]
    · simp [CoarseDirPolicy.dirOf]

/-- 在主干 `CoarseDirPolicy` 全部选项下，粗化方向与净方向一致当且仅当 `netRel = .aligned`。 -/
theorem coarseMatchesNet_iff_aligned (pol : CoarseDirPolicy) (blk : List (Seg P)) (hne : blk ≠ []) :
    coarseMatchesNet pol blk hne = true ↔ (classifyBlock blk hne).netRel = .aligned := by
  unfold coarseMatchesNet classifyBlock netRelOf
  simp only [CoarseDirPolicy.dirOf]
  cases hd : (blk.head hne).dir with
  | up =>
    by_cases heq : blockStart blk hne = blockEnd blk hne
    · simp [heq]
    · by_cases hlt : blockStart blk hne < blockEnd blk hne
      · simp [heq, hlt]
      · simp [heq, hlt]
  | down =>
    by_cases heq : blockStart blk hne = blockEnd blk hne
    · simp [heq]
    · by_cases hlt : blockEnd blk hne < blockStart blk hne
      · simp [heq, hlt]
      · simp [heq, hlt]

/-- 在主干 `CoarseDirPolicy` 全部选项下，粗化方向满足 `DirectedEndpoints` 方向约束当且仅当 `netRel ≠ .reversed`。 -/
theorem coarseCompatibleDirected_iff_ne_reversed (pol : CoarseDirPolicy)
    (blk : List (Seg P)) (hne : blk ≠ []) :
    coarseCompatibleDirected pol blk hne = true ↔ (classifyBlock blk hne).netRel ≠ .reversed := by
  unfold coarseCompatibleDirected classifyBlock netRelOf
  simp only [CoarseDirPolicy.dirOf]
  cases hd : (blk.head hne).dir with
  | up =>
    by_cases heq : blockStart blk hne = blockEnd blk hne
    · simp [heq]
    · by_cases hlt : blockStart blk hne < blockEnd blk hne
      · have hle : blockStart blk hne ≤ blockEnd blk hne := le_of_lt hlt
        simp [heq, hlt, hle]
      · have hgt : blockEnd blk hne < blockStart blk hne := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        have hnle : ¬ blockStart blk hne ≤ blockEnd blk hne := not_le_of_gt hgt
        simp [heq, hlt, hnle]
  | down =>
    by_cases heq : blockStart blk hne = blockEnd blk hne
    · simp [heq]
    · by_cases hlt : blockEnd blk hne < blockStart blk hne
      · have hle : blockEnd blk hne ≤ blockStart blk hne := le_of_lt hlt
        simp [heq, hlt, hle]
      · have hgt : blockStart blk hne < blockEnd blk hne := lt_of_le_of_ne (le_of_not_gt hlt) heq
        have hnle : ¬ blockEnd blk hne ≤ blockStart blk hne := not_le_of_gt hgt
        simp [heq, hlt, hnle]

private theorem hullInterval_foldl_le {acc : Bar P} {bs : List (Bar P)} :
    let res := bs.foldl (fun x y => ⟨min x.lo y.lo, max x.hi y.hi,
      le_trans (min_le_left _ _) (le_trans x.ordered (le_max_left _ _))⟩) acc
    res.lo ≤ acc.lo ∧ acc.hi ≤ res.hi ∧ ∀ b ∈ bs, res.lo ≤ b.lo ∧ b.hi ≤ res.hi := by
  induction bs generalizing acc with
  | nil =>
    exact ⟨le_refl _, le_refl _, fun _ h => by simp at h⟩
  | cons b rest ih =>
    let step : Bar P := ⟨min acc.lo b.lo, max acc.hi b.hi,
      le_trans (min_le_left _ _) (le_trans acc.ordered (le_max_left _ _))⟩
    have hih := ih (acc := step)
    refine ⟨le_trans hih.1 (min_le_left _ _), le_trans (le_max_left _ _) hih.2.1, ?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ⟨le_trans hih.1 (min_le_right _ _), le_trans (le_max_right _ _) hih.2.1⟩
    · exact hih.2.2 x hmem

/-- 块内每一段的闭区间均含于整块凸包 `blockHull`。 -/
theorem seg_mem_blockHull {blk : List (Seg P)} (hne : blk ≠ []) {s : Seg P} (hs : s ∈ blk) :
    (blockHull blk hne).lo ≤ s.range.lo ∧ s.range.hi ≤ (blockHull blk hne).hi := by
  cases blk with
  | nil => exact False.elim (hne rfl)
  | cons a tail =>
    have hfold := hullInterval_foldl_le (acc := a.range) (bs := tail.map Seg.range)
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hmem
    · exact ⟨hfold.1, hfold.2.1⟩
    · exact hfold.2.2 s.range (List.mem_map.mpr ⟨s, hmem, rfl⟩)

private theorem dir_flip_of_ne {a b : Dir} (h : a ≠ b) : b = a.flip := by
  cases a <;> cases b <;> simp_all [Dir.flip]

private theorem flip_flip_dir (d : Dir) : d.flip.flip = d := by
  cases d <;> rfl

/-- 交替序列中第 `k` 段方向由首段方向与 `k` 的奇偶唯一决定。 -/
theorem alternating_dir_at {xs : List (Seg P)} (halt : Alternating xs)
    {k : Nat} (hk : k < xs.length) (h0 : 0 < xs.length) :
    xs[k].dir = if k % 2 = 0 then xs[0].dir else xs[0].dir.flip := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < xs.length := by omega
    have hne : xs[k].dir ≠ xs[k + 1].dir :=
      halt (List.getElem?_eq_getElem hk') (List.getElem?_eq_getElem hk)
    have hstep : xs[k + 1].dir = xs[k].dir.flip := dir_flip_of_ne hne
    rw [hstep, ih hk']
    by_cases hp : k % 2 = 0
    · have hs : (k + 1) % 2 ≠ 0 := by omega
      simp [hp, hs]
    · have hs : (k + 1) % 2 = 0 := by omega
      simp [hp, hs, flip_flip_dir]

/-- 交替块末段方向：奇数长同首段，偶数长反首段。 -/
theorem last_dir_of_alternating {blk : List (Seg P)} (hne : blk ≠ []) (halt : Alternating blk) :
    (blk.getLast hne).dir =
      if blk.length % 2 = 1 then (blk.head hne).dir else (blk.head hne).dir.flip := by
  have h0 : 0 < blk.length := List.length_pos_of_ne_nil hne
  have hlast_idx : blk.length - 1 < blk.length := by omega
  have hlast_eq : blk.getLast hne = blk[blk.length - 1] := List.getLast_eq_getElem hne
  have hhead_eq : blk.head hne = blk[0] := List.head_eq_getElem_zero hne
  rw [hlast_eq, hhead_eq, alternating_dir_at halt hlast_idx h0]
  by_cases hp : blk.length % 2 = 1
  · have hmod : (blk.length - 1) % 2 = 0 := by omega
    simp [hp, hmod]
  · have hmod : (blk.length - 1) % 2 ≠ 0 := by omega
    simp [hp, hmod]

/-- 严格非退化首段向上时，首端严格小于整块最高点。 -/
theorem start_lt_hi_of_head_up {blk : List (Seg P)} (hne : blk ≠ [])
    (hstr : StrictSegs blk) (hup : (blk.head hne).dir = .up) :
    blockStart blk hne < (blockHull blk hne).hi := by
  have hmem : blk.head hne ∈ blk := List.head_mem hne
  have hlt := hstr (blk.head hne) hmem
  have hle := (seg_mem_blockHull hne hmem).2
  simpa [blockStart, Seg.zigStart, hup] using lt_of_lt_of_le hlt hle

/-- 严格非退化首段向下时，整块最低点严格小于首端。 -/
theorem lo_lt_start_of_head_down {blk : List (Seg P)} (hne : blk ≠ [])
    (hstr : StrictSegs blk) (hdn : (blk.head hne).dir = .down) :
    (blockHull blk hne).lo < blockStart blk hne := by
  have hmem : blk.head hne ∈ blk := List.head_mem hne
  have hlt := hstr (blk.head hne) hmem
  have hle := (seg_mem_blockHull hne hmem).1
  simpa [blockStart, Seg.zigStart, hdn] using lt_of_le_of_lt hle hlt

/-- 严格非退化末段向上时，整块最低点严格小于尾端。 -/
theorem lo_lt_end_of_last_up {blk : List (Seg P)} (hne : blk ≠ [])
    (hstr : StrictSegs blk) (hup : (blk.getLast hne).dir = .up) :
    (blockHull blk hne).lo < blockEnd blk hne := by
  have hmem : blk.getLast hne ∈ blk := List.getLast_mem hne
  have hlt := hstr (blk.getLast hne) hmem
  have hle := (seg_mem_blockHull hne hmem).1
  simpa [blockEnd, Seg.zigEnd, hup] using lt_of_le_of_lt hle hlt

/-- 严格非退化末段向下时，尾端严格小于整块最高点。 -/
theorem end_lt_hi_of_last_down {blk : List (Seg P)} (hne : blk ≠ [])
    (hstr : StrictSegs blk) (hdn : (blk.getLast hne).dir = .down) :
    blockEnd blk hne < (blockHull blk hne).hi := by
  have hmem : blk.getLast hne ∈ blk := List.getLast_mem hne
  have hlt := hstr (blk.getLast hne) hmem
  have hle := (seg_mem_blockHull hne hmem).2
  simpa [blockEnd, Seg.zigEnd, hdn] using lt_of_lt_of_le hlt hle

/-- 块首尾价格均落于整块凸包内。 -/
theorem start_end_in_blockHull {blk : List (Seg P)} (hne : blk ≠ []) :
    (blockHull blk hne).lo ≤ blockStart blk hne ∧ blockStart blk hne ≤ (blockHull blk hne).hi ∧
    (blockHull blk hne).lo ≤ blockEnd blk hne ∧ blockEnd blk hne ≤ (blockHull blk hne).hi := by
  have hh := seg_mem_blockHull hne (List.head_mem hne)
  have hl := seg_mem_blockHull hne (List.getLast_mem hne)
  have hs : (blk.head hne).range.lo ≤ blockStart blk hne ∧
      blockStart blk hne ≤ (blk.head hne).range.hi := by
    cases hd : (blk.head hne).dir <;> simp [blockStart, Seg.zigStart, hd, (blk.head hne).range.ordered]
  have he : (blk.getLast hne).range.lo ≤ blockEnd blk hne ∧
      blockEnd blk hne ≤ (blk.getLast hne).range.hi := by
    cases hd : (blk.getLast hne).dir <;> simp [blockEnd, Seg.zigEnd, hd, (blk.getLast hne).range.ordered]
  exact ⟨le_trans hh.1 hs.1, le_trans hs.2 hh.2, le_trans hl.1 he.1, le_trans he.2 hl.2⟩

/-- 统一不可能定理：任意合法底层块（交替、共端、严格非退化、含成核窗）的分类必落入 24 种可行类（一次性排除全部 168 种不可能组合）。 -/
theorem validBaseBlock_classify_possible {blk : List (Seg P)} (hv : ValidBaseBlock blk) :
    IsPossibleClass (classifyBlock blk (by intro h; have := hv.len_ge; simp [h] at this)) = true := by
  have hne : blk ≠ [] := by intro h; have := hv.len_ge; simp [h] at this
  have hbounds := start_end_in_blockHull hne
  have hlast := last_dir_of_alternating hne hv.alt
  set h := blockHull blk hne
  set p0 := blockStart blk hne
  set pn := blockEnd blk hne
  have hp0_lo : h.lo ≤ p0 := hbounds.1
  have hp0_hi : p0 ≤ h.hi := hbounds.2.1
  have hpn_lo : h.lo ≤ pn := hbounds.2.2.1
  have hpn_hi : pn ≤ h.hi := hbounds.2.2.2
  unfold classifyBlock
  change IsPossibleClass ⟨if blk.length % 2 = 1 then .odd else .even, (blk.head hne).dir,
    extLocOf p0 pn h.hi, extLocOf p0 pn h.lo, netRelOf (blk.head hne).dir p0 pn⟩ = true
  by_cases hpar : blk.length % 2 = 1
  · simp only [hpar, ↓reduceIte] at hlast ⊢
    cases hd : (blk.head hne).dir with
    | up =>
      have hlast_up : (blk.getLast hne).dir = .up := hlast.trans hd
      have hp0_lt_hi : p0 < h.hi := start_lt_hi_of_head_up hne hv.strict hd
      have hlo_lt_pn : h.lo < pn := lo_lt_end_of_last_up hne hv.strict hlast_up
      have hp0_ne_hi : p0 ≠ h.hi := ne_of_lt hp0_lt_hi
      have hpn_ne_lo : pn ≠ h.lo := ne_of_gt hlo_lt_pn
      by_cases hpn_hi_eq : pn = h.hi
      · have hp0_lt_pn : p0 < pn := hpn_hi_eq ▸ hp0_lt_hi
        have hne_end : p0 ≠ pn := ne_of_lt hp0_lt_pn
        have hhi_loc : extLocOf p0 pn h.hi = .finish := by
          simp [extLocOf, hp0_ne_hi, hpn_hi_eq]
        have hnr : netRelOf .up p0 pn = .aligned := by
          simp [netRelOf, hne_end, hp0_lt_pn]
        by_cases hp0_lo_eq : p0 = h.lo
        · have hlo_loc : extLocOf p0 pn h.lo = .start := by
            simp [extLocOf, hp0_lo_eq, hpn_ne_lo]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hlo_loc : extLocOf p0 pn h.lo = .interior := by
            simp [extLocOf, hp0_lo_eq, hpn_ne_lo]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
      · have hhi_loc : extLocOf p0 pn h.hi = .interior := by
          simp [extLocOf, hp0_ne_hi, hpn_hi_eq]
        by_cases hp0_lo_eq : p0 = h.lo
        · have hp0_lt_pn : p0 < pn := hp0_lo_eq.symm ▸ hlo_lt_pn
          have hne_end : p0 ≠ pn := ne_of_lt hp0_lt_pn
          have hlo_loc : extLocOf p0 pn h.lo = .start := by
            simp [extLocOf, hp0_lo_eq, hpn_ne_lo]
          have hnr : netRelOf .up p0 pn = .aligned := by
            simp [netRelOf, hne_end, hp0_lt_pn]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hlo_loc : extLocOf p0 pn h.lo = .interior := by
            simp [extLocOf, hp0_lo_eq, hpn_ne_lo]
          simp [hhi_loc, hlo_loc, IsPossibleClass]
    | down =>
      have hlast_dn : (blk.getLast hne).dir = .down := hlast.trans hd
      have hlo_lt_p0 : h.lo < p0 := lo_lt_start_of_head_down hne hv.strict hd
      have hpn_lt_hi : pn < h.hi := end_lt_hi_of_last_down hne hv.strict hlast_dn
      have hp0_ne_lo : p0 ≠ h.lo := ne_of_gt hlo_lt_p0
      have hpn_ne_hi : pn ≠ h.hi := ne_of_lt hpn_lt_hi
      by_cases hp0_hi_eq : p0 = h.hi
      · have hpn_lt_p0 : pn < p0 := hp0_hi_eq.symm ▸ hpn_lt_hi
        have hne_end : p0 ≠ pn := ne_of_gt hpn_lt_p0
        have hhi_loc : extLocOf p0 pn h.hi = .start := by
          simp [extLocOf, hp0_hi_eq, hpn_ne_hi]
        have hnr : netRelOf .down p0 pn = .aligned := by
          simp [netRelOf, hne_end, hpn_lt_p0]
        by_cases hpn_lo_eq : pn = h.lo
        · have hlo_loc : extLocOf p0 pn h.lo = .finish := by
            simp [extLocOf, hp0_ne_lo, hpn_lo_eq]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hlo_loc : extLocOf p0 pn h.lo = .interior := by
            simp [extLocOf, hp0_ne_lo, hpn_lo_eq]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
      · have hhi_loc : extLocOf p0 pn h.hi = .interior := by
          simp [extLocOf, hp0_hi_eq, hpn_ne_hi]
        by_cases hpn_lo_eq : pn = h.lo
        · have hpn_lt_p0 : pn < p0 := hpn_lo_eq ▸ hlo_lt_p0
          have hne_end : p0 ≠ pn := ne_of_gt hpn_lt_p0
          have hlo_loc : extLocOf p0 pn h.lo = .finish := by
            simp [extLocOf, hp0_ne_lo, hpn_lo_eq]
          have hnr : netRelOf .down p0 pn = .aligned := by
            simp [netRelOf, hne_end, hpn_lt_p0]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hlo_loc : extLocOf p0 pn h.lo = .interior := by
            simp [extLocOf, hp0_ne_lo, hpn_lo_eq]
          simp [hhi_loc, hlo_loc, IsPossibleClass]
  · simp only [hpar, ↓reduceIte] at hlast ⊢
    cases hd : (blk.head hne).dir with
    | up =>
      have hlast_dn : (blk.getLast hne).dir = .down := by simpa [hd, Dir.flip] using hlast
      have hp0_lt_hi : p0 < h.hi := start_lt_hi_of_head_up hne hv.strict hd
      have hpn_lt_hi : pn < h.hi := end_lt_hi_of_last_down hne hv.strict hlast_dn
      have hp0_ne_hi : p0 ≠ h.hi := ne_of_lt hp0_lt_hi
      have hpn_ne_hi : pn ≠ h.hi := ne_of_lt hpn_lt_hi
      have hhi_loc : extLocOf p0 pn h.hi = .interior := by
        simp [extLocOf, hp0_ne_hi, hpn_ne_hi]
      by_cases hp0_lo_eq : p0 = h.lo
      · by_cases hpn_lo_eq : pn = h.lo
        · have heq : p0 = pn := hp0_lo_eq.trans hpn_lo_eq.symm
          have hlo_loc : extLocOf p0 pn h.lo = .bothEnds := by
            simp [extLocOf, hp0_lo_eq, hpn_lo_eq]
          have hnr : netRelOf .up p0 pn = .flat := by simp [netRelOf, heq]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hlo_lt_pn : h.lo < pn := lt_of_le_of_ne hpn_lo (Ne.symm hpn_lo_eq)
          have hp0_lt_pn : p0 < pn := hp0_lo_eq.symm ▸ hlo_lt_pn
          have hne_end : p0 ≠ pn := ne_of_lt hp0_lt_pn
          have hlo_loc : extLocOf p0 pn h.lo = .start := by
            simp [extLocOf, hp0_lo_eq, hpn_lo_eq]
          have hnr : netRelOf .up p0 pn = .aligned := by
            simp [netRelOf, hne_end, hp0_lt_pn]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
      · by_cases hpn_lo_eq : pn = h.lo
        · have hlo_lt_p0 : h.lo < p0 := lt_of_le_of_ne hp0_lo (Ne.symm hp0_lo_eq)
          have hpn_lt_p0 : pn < p0 := hpn_lo_eq ▸ hlo_lt_p0
          have hne_end : p0 ≠ pn := ne_of_gt hpn_lt_p0
          have hnlt : ¬ p0 < pn := not_lt_of_gt hpn_lt_p0
          have hlo_loc : extLocOf p0 pn h.lo = .finish := by
            simp [extLocOf, hp0_lo_eq, hpn_lo_eq]
          have hnr : netRelOf .up p0 pn = .reversed := by
            simp [netRelOf, hne_end, hnlt]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hlo_loc : extLocOf p0 pn h.lo = .interior := by
            simp [extLocOf, hp0_lo_eq, hpn_lo_eq]
          simp [hhi_loc, hlo_loc, IsPossibleClass]
    | down =>
      have hlast_up : (blk.getLast hne).dir = .up := by simpa [hd, Dir.flip] using hlast
      have hlo_lt_p0 : h.lo < p0 := lo_lt_start_of_head_down hne hv.strict hd
      have hlo_lt_pn : h.lo < pn := lo_lt_end_of_last_up hne hv.strict hlast_up
      have hp0_ne_lo : p0 ≠ h.lo := ne_of_gt hlo_lt_p0
      have hpn_ne_lo : pn ≠ h.lo := ne_of_gt hlo_lt_pn
      have hlo_loc : extLocOf p0 pn h.lo = .interior := by
        simp [extLocOf, hp0_ne_lo, hpn_ne_lo]
      by_cases hp0_hi_eq : p0 = h.hi
      · by_cases hpn_hi_eq : pn = h.hi
        · have heq : p0 = pn := hp0_hi_eq.trans hpn_hi_eq.symm
          have hhi_loc : extLocOf p0 pn h.hi = .bothEnds := by
            simp [extLocOf, hp0_hi_eq, hpn_hi_eq]
          have hnr : netRelOf .down p0 pn = .flat := by simp [netRelOf, heq]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hpn_lt_hi : pn < h.hi := lt_of_le_of_ne hpn_hi hpn_hi_eq
          have hpn_lt_p0 : pn < p0 := hp0_hi_eq.symm ▸ hpn_lt_hi
          have hne_end : p0 ≠ pn := ne_of_gt hpn_lt_p0
          have hhi_loc : extLocOf p0 pn h.hi = .start := by
            simp [extLocOf, hp0_hi_eq, hpn_hi_eq]
          have hnr : netRelOf .down p0 pn = .aligned := by
            simp [netRelOf, hne_end, hpn_lt_p0]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
      · by_cases hpn_hi_eq : pn = h.hi
        · have hp0_lt_hi : p0 < h.hi := lt_of_le_of_ne hp0_hi hp0_hi_eq
          have hp0_lt_pn : p0 < pn := hpn_hi_eq ▸ hp0_lt_hi
          have hne_end : p0 ≠ pn := ne_of_lt hp0_lt_pn
          have hnlt : ¬ pn < p0 := not_lt_of_gt hp0_lt_pn
          have hhi_loc : extLocOf p0 pn h.hi = .finish := by
            simp [extLocOf, hp0_hi_eq, hpn_hi_eq]
          have hnr : netRelOf .down p0 pn = .reversed := by
            simp [netRelOf, hne_end, hnlt]
          simp [hhi_loc, hlo_loc, hnr, IsPossibleClass]
        · have hhi_loc : extLocOf p0 pn h.hi = .interior := by
            simp [extLocOf, hp0_hi_eq, hpn_hi_eq]
          simp [hhi_loc, hlo_loc, IsPossibleClass]

/-- 任意不在 24 种可行类中的组合（全部 168 种）均不可能由合法底层块实现。 -/
theorem validBaseBlock_impossible_of_not_possible {c : BlockClass} (himp : IsPossibleClass c = false)
    {blk : List (Seg P)} (hv : ValidBaseBlock blk) :
    classifyBlock blk (by intro h; have := hv.len_ge; simp [h] at this) ≠ c := by
  intro heq
  have hp := validBaseBlock_classify_possible hv
  rw [heq, himp] at hp
  cases hp

/-- 结构推论：奇数块永远不会出现首尾并列达同一极值（`bothEnds` 仅偶数块可达）。 -/
theorem odd_never_bothEnds {blk : List (Seg P)} (hv : ValidBaseBlock blk)
    (hodd : blk.length % 2 = 1) :
    let hne : blk ≠ [] := by intro h; have := hv.len_ge; simp [h] at this
    (classifyBlock blk hne).hiLoc ≠ .bothEnds ∧ (classifyBlock blk hne).loLoc ≠ .bothEnds := by
  intro hne
  have hp := validBaseBlock_classify_possible hv
  have hpar : (classifyBlock blk hne).parity = .odd := by simp [classifyBlock, hodd]
  cases hc : classifyBlock blk hne with
  | mk par d hi lo nr =>
    rw [hc] at hp hpar
    subst hpar
    cases d <;> cases hi <;> cases lo <;> cases nr <;> simp [IsPossibleClass] at hp ⊢

/-- 长度恰为 3 的成核交替共端块绝不逆向（排除 `sameLevelRule 0` 的 2 类奇数逆向块）。 -/
theorem length_three_seeded_not_reversed {blk : List (Seg P)} (hv : ValidBaseBlock blk)
    (hlen3 : blk.length = 3) :
    (classifyBlock blk (by intro h; simp [h] at hlen3)).netRel ≠ .reversed := by
  have hne : blk ≠ [] := by intro h; simp [h] at hlen3
  cases blk with
  | nil => simp at hlen3
  | cons a rest =>
    cases rest with
    | nil => simp at hlen3
    | cons b rest2 =>
      cases rest2 with
      | nil => simp at hlen3
      | cons c rest3 =>
        cases rest3 with
        | cons _ _ => simp at hlen3
        | nil =>
          obtain ⟨k, hk_le, hseed⟩ := hv.seeded
          have hk0 : k = 0 := by simp at hk_le; omega
          subst hk0
          simp only [Center.CanSeedCenter, List.getElem?_cons_zero, List.getElem?_cons_succ,
            decide_eq_true_eq] at hseed
          have hsb : max (max a.range.lo b.range.lo) c.range.lo ≤
              min (min a.range.hi b.range.hi) c.range.hi := hseed
          have hdir_ab : a.dir ≠ b.dir := hv.alt (n := 0) rfl rfl
          have hdir_bc : b.dir ≠ c.dir := hv.alt (n := 1) rfl rfl
          have hdir_ac : c.dir = a.dir := by
            cases ha : a.dir <;> cases hb : b.dir <;> cases hc : c.dir <;> simp_all
          have hp_le : match a.dir with
              | .up => a.zigStart ≤ c.zigEnd
              | .down => c.zigEnd ≤ a.zigStart := by
            cases ha : a.dir with
            | up =>
              have hc : c.dir = .up := hdir_ac.trans ha
              simp only [Seg.zigStart, Seg.zigEnd, ha, hc]
              exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
                (le_trans hsb (min_le_right _ _))
            | down =>
              have hc : c.dir = .down := hdir_ac.trans ha
              simp only [Seg.zigStart, Seg.zigEnd, ha, hc]
              exact le_trans (le_max_right _ _)
                (le_trans hsb (le_trans (min_le_left _ _) (min_le_left _ _)))
          have hcomp : coarseCompatibleDirected .firstSegment [a, b, c] hne = true := by
            unfold coarseCompatibleDirected CoarseDirPolicy.dirOf blockStart blockEnd
            cases ha : a.dir with
            | up =>
              simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton, ha]
              exact decide_eq_true (by simpa [ha] using hp_le)
            | down =>
              simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton, ha]
              exact decide_eq_true (by simpa [ha] using hp_le)
          exact (coarseCompatibleDirected_iff_ne_reversed .firstSegment [a, b, c] hne).mp hcomp

private theorem getElem_extract_eq {α : Type _} (xs : List α) (i j n : Nat)
    (hn : n < (xs.extract i j).length) (hin : i + n < xs.length) :
    (xs.extract i j)[n]'hn = xs[i + n]'hin := by
  have heq : xs.extract i j = (xs.drop i).take (j - i) := List.extract_eq_take_drop
  have hn' : n < ((xs.drop i).take (j - i)).length := heq ▸ hn
  calc
    (xs.extract i j)[n]'hn = ((xs.drop i).take (j - i))[n]'hn' := by grind
    _ = (xs.drop i)[n]'(by simp [List.length_drop]; omega) := List.getElem_take
    _ = xs[i + n]'hin := List.getElem_drop

/-- `sameLevelRule 0 sub` 在第 0 层切出的任意合法块必为长度 3、奇数长且不逆向（故 12 种偶数类 + 2 种奇数逆向类共 14 类全不可达）。 -/
theorem sameLevel0_block_reachable_subset {sub : BlockRule.{0}} {xs : List (Seg P)}
    (halt : Alternating xs) (hjoin : Joined xs) (hstr : StrictSegs xs)
    {past : List Nat} {i j : Nat}
    (hrank : ((sameLevelRule 0 sub).rank 0 xs past i j).isSome = true)
    (hj_le : j ≤ xs.length) :
    let blk := xs.extract i j
    ∃ (hv : ValidBaseBlock blk),
      blk.length = 3 ∧
      (classifyBlock blk (by intro h; have := hv.len_ge; simp [h] at this)).parity = .odd ∧
      (classifyBlock blk (by intro h; have := hv.len_ge; simp [h] at this)).netRel ≠ .reversed := by
  simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and] at hrank
  split at hrank
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨hj_eq, hwin⟩ := hcond
    have hlen_blk : (xs.extract i j).length = 3 := by simp; omega
    have halt_blk : Alternating (xs.extract i j) := by
      intro n a b ha hb
      have hn1 : n + 1 < (xs.extract i j).length := (List.getElem?_eq_some_iff.mp hb).1
      have hia : xs[i + n]? = some a := by
        rw [List.getElem?_eq_getElem (by omega)]
        have ha' : (xs.extract i j)[n]'(by omega) = a :=
          Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
        rw [← ha', getElem_extract_eq]
      have hib : xs[i + n + 1]? = some b := by
        rw [List.getElem?_eq_getElem (by omega)]
        have hb' : (xs.extract i j)[n + 1]'hn1 = b :=
          Option.some.inj ((List.getElem?_eq_getElem hn1).symm.trans hb)
        rw [← hb', getElem_extract_eq (hin := by omega)]
        grind
      exact halt hia hib
    have hjoin_blk : Joined (xs.extract i j) := by
      intro n a b ha hb
      have hn1 : n + 1 < (xs.extract i j).length := (List.getElem?_eq_some_iff.mp hb).1
      have hia : xs[i + n]? = some a := by
        rw [List.getElem?_eq_getElem (by omega)]
        have ha' : (xs.extract i j)[n]'(by omega) = a :=
          Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
        rw [← ha', getElem_extract_eq]
      have hib : xs[i + n + 1]? = some b := by
        rw [List.getElem?_eq_getElem (by omega)]
        have hb' : (xs.extract i j)[n + 1]'hn1 = b :=
          Option.some.inj ((List.getElem?_eq_getElem hn1).symm.trans hb)
        rw [← hb', getElem_extract_eq (hin := by omega)]
        grind
      exact hjoin hia hib
    have hstr_blk : StrictSegs (xs.extract i j) := by
      intro s hs
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
      rw [getElem_extract_eq (hin := by omega)]
      exact hstr _ (List.getElem_mem _)
    have hseed_blk : HasSeed (xs.extract i j) := by
      refine ⟨0, by omega, ?_⟩
      unfold Center.window? at hwin
      have hnotgt : ¬ (j > xs.length) := by omega
      simp only [hnotgt, ↓reduceIte] at hwin
      cases hex : xs.extract i j with
      | nil => simp [hex] at hwin
      | cons a r1 =>
        cases r1 with
        | nil => simp [hex] at hwin
        | cons b r2 =>
          cases r2 with
          | nil => simp [hex] at hwin
          | cons c r3 =>
            simp only [hex] at hwin
            split at hwin
            · rename_i hsb
              simp [Center.CanSeedCenter, hsb]
            · simp at hwin
    let hv : ValidBaseBlock (xs.extract i j) := ⟨by omega, halt_blk, hjoin_blk, hstr_blk, hseed_blk⟩
    refine ⟨hv, hlen_blk, ?_, length_three_seeded_not_reversed hv hlen_blk⟩
    simp [classifyBlock, hlen_blk]
  · simp at hrank

end ClassificationTheorems

section KernelWitnesses

/-- 整数段构造辅助。 -/
def mkSegI (d : Dir) (lo hi : Int) (idx : Nat) : Seg Int :=
  if h : lo ≤ hi then ⟨d, ⟨lo, hi, h⟩, ⟨idx, idx + 1, by omega⟩⟩
  else ⟨d, ⟨hi, lo, by omega⟩, ⟨idx, idx + 1, by omega⟩⟩

/-- 从整数顶点链构造交替共端段列。 -/
def polyI : List Int → List (Seg Int) := go 0
where
  go : Nat → List Int → List (Seg Int)
  | _, [] => []
  | _, [_] => []
  | idx, a :: b :: rest =>
    let seg := if a ≤ b then mkSegI .up a b idx else mkSegI .down b a idx
    seg :: go (idx + 1) (b :: rest)

/-- 相邻对逐项检验函数。 -/
def chainBool {α : Type _} (f : α → α → Bool) (xs : List α) : Bool :=
  (xs.zip xs.tail).all (fun p => f p.1 p.2)

/-- 可判定的合法底层块检验（反映回 `ValidBaseBlock`）。 -/
def validBaseBlockBool (blk : List (Seg Int)) : Bool :=
  decide (3 ≤ blk.length) &&
  chainBool (fun a b => decide (a.dir ≠ b.dir)) blk &&
  chainBool (fun a b => decide (a.zigEnd = b.zigStart)) blk &&
  blk.all (fun s => decide (s.range.lo < s.range.hi)) &&
  (List.range (blk.length - 2)).any (fun k => Center.CanSeedCenter blk k)

private theorem isChain_of_chainBool {α : Type _} {R : α → α → Prop} [DecidableRel R]
    {xs : List α} (h : chainBool (fun a b => decide (R a b)) xs = true) :
    xs.IsChain R := by
  rw [List.isChain_iff_getElem]
  intro i hi
  unfold chainBool at h
  have hlt_zip : i < (xs.zip xs.tail).length := by
    simp [List.length_zip, List.length_tail]; omega
  have hmem : (xs.zip xs.tail)[i]'hlt_zip ∈ xs.zip xs.tail := List.getElem_mem hlt_zip
  have hdec := List.all_eq_true.mp h _ hmem
  simp only [List.getElem_zip, List.getElem_tail, decide_eq_true_eq] at hdec
  exact hdec

theorem validBaseBlock_of_bool {blk : List (Seg Int)} (hb : validBaseBlockBool blk = true) :
    ValidBaseBlock blk := by
  unfold validBaseBlockBool at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range] at hb
  obtain ⟨⟨⟨⟨hlen, haltB⟩, hjoinB⟩, hstrB⟩, ⟨k, hk_lt, hseed⟩⟩ := hb
  have haltC := isChain_of_chainBool haltB
  have hjoinC := isChain_of_chainBool hjoinB
  refine ⟨hlen, ?_, ?_, ?_, ⟨k, by omega, hseed⟩⟩
  · intro n a b ha hb'
    have hn1 : n + 1 < blk.length := (List.getElem?_eq_some_iff.mp hb').1
    have ha' : blk[n] = a := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
    have hbe : blk[n + 1] = b := Option.some.inj ((List.getElem?_eq_getElem hn1).symm.trans hb')
    rw [← ha', ← hbe]
    exact List.isChain_iff_getElem.mp haltC n hn1
  · intro n a b ha hb'
    have hn1 : n + 1 < blk.length := (List.getElem?_eq_some_iff.mp hb').1
    have ha' : blk[n] = a := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
    have hbe : blk[n + 1] = b := Option.some.inj ((List.getElem?_eq_getElem hn1).symm.trans hb')
    rw [← ha', ← hbe]
    exact List.isChain_iff_getElem.mp hjoinC n hn1
  · intro s hs
    exact hstrB s hs

/-- 检查非 `bothEnds` 端点极值不在内部顶点重现（严格唯一端点极值检验）。 -/
def strictUniqueEndExtrema (ps : List Int) : Bool :=
  match ps.min?, ps.max?, ps.head?, ps.getLast? with
  | some L, some H, some p0, some pn =>
    let mid := (ps.drop 1).dropLast
    let hiOk := if (p0 == H) != (pn == H) then !(mid.contains H) else true
    let loOk := if (p0 == L) != (pn == L) then !(mid.contains L) else true
    hiOk && loOk
  | _, _, _, _ => false

/-- 辅助：带默认值的分类求值（用于内核批量校验）。 -/
def classifyPoly? (ps : List Int) : Option BlockClass :=
  let blk := polyI ps
  if h : blk ≠ [] then some (classifyBlock blk h) else none

/-- 从折线顶点构造 `Zigzag Int`。 -/
def mkZigzag (ps : List Int)
    (halt : (polyI ps).IsChain (fun a b => a.dir ≠ b.dir))
    (hjoin : ∀ p ∈ (polyI ps).zip (polyI ps).tail, p.1.zigEnd = p.2.zigStart) :
    Zigzag Int :=
  ⟨⟨polyI ps, halt⟩, hjoin⟩

/-- 构造一条合法切点链。 -/
def mkCutChain (n : Nat) (ms : List Nat)
    (hne : ms ≠ []) (hinc : ms.IsChain (· < ·)) (hbnd : ∀ i ∈ ms, i ≤ n) :
    CutChain n :=
  ⟨ms, hne, hinc, hbnd⟩

/-- 构造单层切点塔（深度 1：底层 + 第 1 层粗化段列）。 -/
def mkTower1 (r : BlockRule.{0}) (base : AltSeq Int) (row0 : CutChain base.items.length)
    (hanch : row0.anchoredZero)
    (hreal : (realize .firstSegment (Stage.bottom base) [row0.marks]).isSome = true) :
    LevelTower r .firstSegment base :=
  ⟨⟨[row0], by intro p hp; simp at hp⟩,
   by intro row hrow; simp at hrow; rwa [hrow],
   hreal⟩

abbrev rCarryNine : BlockRule.{0} := carryNineRule CarryNineParams.default
abbrev rNoCap : BlockRule.{0} := noCapRule
abbrev rSameLevel0 : BlockRule.{0} := sameLevelRule 0 rCarryNine

/-- 单块规范塔一键核验器：检验折线非退化共端交替、单层规范切点 `[0, stop]` 合法且局部规范、切出块落入目标类且满足严格唯一端点极值。 -/
def checkSingleBlockCanonical (r : BlockRule.{0}) (ps : List Int) (stop : Nat) (target : BlockClass) : Bool :=
  let xs := polyI ps
  let blk := xs.extract 0 stop
  decide (0 < stop ∧ stop ≤ xs.length) &&
  chainBool (fun a b => decide (a.dir ≠ b.dir)) xs &&
  chainBool (fun a b => decide (a.zigEnd = b.zigStart)) xs &&
  xs.all (fun s => decide (s.range.lo < s.range.hi)) &&
  validBaseBlockBool blk &&
  strictUniqueEndExtrema (ps.take (stop + 1)) &&
  (classifyPoly? (ps.take (stop + 1)) == some target) &&
  -- 规则切点合法性与局部规范性：从 0 唯一占优到 stop，从 stop 起无可成块，且第 1 层仅 1 段不可再成块
  (r.rank 0 xs [] 0 stop).isSome &&
  DeterministicBlocks r 0 xs [0, stop] &&
  match BlockRule.coarsen xs 0 stop .firstSegment with
  | some u => (r.ends 1 [u] [] 0).isEmpty
  | none => false

/-- 由 `checkSingleBlockCanonical = true` 构造真实 `LevelTower r .firstSegment base` 并证明其满足 `ValidDecomp = true ∧ IsLocalCanonical = true`。 -/
theorem canonical_tower_of_check {r : BlockRule.{0}} {ps : List Int} {stop : Nat} {target : BlockClass}
    (hchk : checkSingleBlockCanonical r ps stop target = true) :
    ∃ (base : Zigzag Int) (t : LevelTower r .firstSegment base.val),
      base.val.items = polyI ps ∧
      t.cuts = [[0, stop]] ∧
      ValidDecomp t = true ∧
      IsLocalCanonical t = true ∧
      ∃ (hv : ValidBaseBlock (base.val.items.extract 0 stop)),
        classifyBlock (base.val.items.extract 0 stop)
          (by intro h; have := hv.len_ge; simp [h] at this) = target := by
  unfold checkSingleBlockCanonical at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop_pos, hstop_le⟩, haltB⟩, hjoinB⟩, _hstr⟩, hvb⟩, _huniq⟩, hcls⟩, hrank⟩, hdet⟩, htop⟩ := hchk
  have halt : (polyI ps).IsChain (fun a b => a.dir ≠ b.dir) := isChain_of_chainBool haltB
  have hjoin_chain : (polyI ps).IsChain (fun a b => a.zigEnd = b.zigStart) := isChain_of_chainBool hjoinB
  have hjoin : ∀ p ∈ (polyI ps).zip (polyI ps).tail, p.1.zigEnd = p.2.zigStart := by
    intro p hp
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_zip, List.length_tail] at hidx
    have hidx' : idx + 1 < (polyI ps).length := by omega
    simp only [List.getElem_zip, List.getElem_tail]
    exact List.isChain_iff_getElem.mp hjoin_chain idx hidx'
  let base : Zigzag Int := mkZigzag ps halt hjoin
  have hbase_len : base.val.items.length = (polyI ps).length := rfl
  let row0 : CutChain base.val.items.length :=
    mkCutChain base.val.items.length [0, stop] (by simp) (by simp [hstop_pos])
      (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega)
  cases hcoar : BlockRule.coarsen (polyI ps) 0 stop .firstSegment with
  | none => simp [hcoar] at htop
  | some u =>
    simp only [hcoar] at htop
    have hidx0 : (List.range ((polyI ps).length + 1)).idxOf 0 = 0 := by
      have hlt : 0 < (List.range ((polyI ps).length + 1)).length := by simp
      have hnd : (List.range ((polyI ps).length + 1)).Nodup := List.nodup_range
      have := List.Nodup.idxOf_getElem hnd 0 hlt
      simpa using this
    have hidxS : (List.range ((polyI ps).length + 1)).idxOf stop = stop := by
      have hlt : stop < (List.range ((polyI ps).length + 1)).length := by simp; omega
      have hnd : (List.range ((polyI ps).length + 1)).Nodup := List.nodup_range
      have := List.Nodup.idxOf_getElem hnd stop hlt
      simpa using this
    have hasc : (Stage.bottom base.val).ascend .firstSegment [0, stop] =
        some ([0, stop], ⟨[u], [0, stop]⟩) := by
      have hlt_s : stop < (polyI ps).length + 1 := by omega
      simp [Stage.ascend, Stage.bottom, base, mkZigzag, hidx0, hidxS, hcoar, hlt_s]
    have hreal_eq : realize .firstSegment (Stage.bottom base.val) [[0, stop]] =
        some ([((Stage.bottom base.val), [0, stop])], ⟨[u], [0, stop]⟩) := by
      simp [realize, hasc]
    let t : LevelTower r .firstSegment base.val :=
      mkTower1 r base.val row0 rfl (by simp [row0, mkCutChain, hreal_eq])
    have hcuts : t.cuts = [[0, stop]] := rfl
    have hstages : t.stages? = some ([((Stage.bottom base.val), [0, stop])], ⟨[u], [0, stop]⟩) := by
      simpa [LevelTower.stages?, hcuts] using hreal_eq
    have hvalid : ValidDecomp t = true := by
      unfold ValidDecomp
      rw [hstages]
      simp [Stage.bottom, base, mkZigzag, hrank]
    have hcanon : IsLocalCanonical t = true := by
      unfold IsLocalCanonical
      rw [hstages]
      simp [Stage.bottom, base, mkZigzag, hdet, htop]
    have hv : ValidBaseBlock (base.val.items.extract 0 stop) := validBaseBlock_of_bool hvb
    have hpoly_take : ∀ (n : Nat) (l : List Int) (k : Nat),
        polyI.go n (l.take (k + 1)) = (polyI.go n l).take k := by
      intro n l k
      induction k generalizing n l with
      | zero =>
        cases l with
        | nil => rfl
        | cons a rest => simp [polyI.go]
      | succ k ih =>
        cases l with
        | nil => rfl
        | cons a rest =>
          cases rest with
          | nil => simp [polyI.go]
          | cons b tail =>
            have hstep := ih (n + 1) (b :: tail)
            simp only [List.take_succ_cons] at hstep
            simp only [List.take_succ_cons, polyI.go, hstep]
    have hex_eq : (polyI ps).extract 0 stop = polyI (ps.take (stop + 1)) := by
      simp [polyI, List.extract_eq_take_drop, hpoly_take 0 ps stop]
    have hne_blk : (base.val.items.extract 0 stop) ≠ [] := by
      intro h; have := hv.len_ge; simp [h] at this
    have hcls_eq : classifyBlock (base.val.items.extract 0 stop) hne_blk = target := by
      have hne_take : polyI (ps.take (stop + 1)) ≠ [] := by
        simpa [base, mkZigzag, hex_eq] using hne_blk
      unfold classifyPoly? at hcls
      dsimp only at hcls
      split at hcls
      · rename_i hne'
        have hcls' : classifyBlock (polyI (ps.take (stop + 1))) hne' = target :=
          Option.some.inj hcls
        have heq_blk : base.val.items.extract 0 stop = polyI (ps.take (stop + 1)) := by
          simpa [base, mkZigzag] using hex_eq
        have htrans : ∀ (l1 l2 : List (Seg Int)) (h1 : l1 ≠ []) (h2 : l2 ≠ []),
            l1 = l2 → classifyBlock l1 h1 = classifyBlock l2 h2 := by
          intro l1 l2 h1 h2 h; subst h; rfl
        exact (htrans _ _ hne_blk hne' heq_blk).trans hcls'
      · rename_i hneg
        exact False.elim (hneg hne_take)
    exact ⟨base, t, rfl, hcuts, hvalid, hcanon, hv, hcls_eq⟩

/-! ### 全部 24 种可行类的内核见证总表（`carryNineRule default` 与 `noCapRule` 共享同一批 24 个规范塔见证） -/

/-- 24 种可行类及其对应的共享单块规范塔见证 `(targetClass, vertexList, cutStop)`。 -/
def shared24Specs : List (BlockClass × List Int × Nat) :=
  [ -- 奇数向上（6 类）
    (⟨.odd,  .up,   .finish,   .start,    .aligned⟩,  [0, 2, 1, 3, 2, 4, 3], 5),
    (⟨.odd,  .up,   .finish,   .interior, .aligned⟩,  [1, 2, 0, 1, 0, 3, 2], 5),
    (⟨.odd,  .up,   .interior, .start,    .aligned⟩,  [0, 2, 1, 5, 1, 4, 3], 5),
    (⟨.odd,  .up,   .interior, .interior, .aligned⟩,  [2, 4, 0, 1, 0, 3, 2], 5),
    (⟨.odd,  .up,   .interior, .interior, .flat⟩,     [3, 4, 0, 1, 0, 3, 2], 5),
    (⟨.odd,  .up,   .interior, .interior, .reversed⟩, [4, 5, 0, 1, 0, 3, 2], 5),
    -- 奇数向下（6 类）
    (⟨.odd,  .down, .start,    .finish,   .aligned⟩,  [4, 2, 3, 2, 3, 0, 1], 5),
    (⟨.odd,  .down, .start,    .interior, .aligned⟩,  [6, 3, 5, 0, 3, 1, 2], 5),
    (⟨.odd,  .down, .interior, .finish,   .aligned⟩,  [2, 1, 3, 2, 3, 0, 1], 5),
    (⟨.odd,  .down, .interior, .interior, .aligned⟩,  [2, 0, 4, 3, 4, 1, 2], 5),
    (⟨.odd,  .down, .interior, .interior, .flat⟩,     [1, 0, 4, 3, 4, 1, 2], 5),
    (⟨.odd,  .down, .interior, .interior, .reversed⟩, [1, 0, 5, 4, 5, 2, 3], 5),
    -- 偶数向上（6 类）
    (⟨.even, .up,   .interior, .start,    .aligned⟩,  [0, 4, 3, 4, 1, 2], 4),
    (⟨.even, .up,   .interior, .finish,   .reversed⟩, [2, 3, 2, 3, 0, 1], 4),
    (⟨.even, .up,   .interior, .bothEnds, .flat⟩,     [0, 3, 2, 3, 0, 1], 4),
    (⟨.even, .up,   .interior, .interior, .aligned⟩,  [1, 7, 4, 7, 0, 5, 2, 3], 6),
    (⟨.even, .up,   .interior, .interior, .flat⟩,     [1, 4, 3, 4, 0, 4, 1, 2], 6),
    (⟨.even, .up,   .interior, .interior, .reversed⟩, [3, 4, 0, 3, 1, 2], 4),
    -- 偶数向下（6 类）
    (⟨.even, .down, .start,    .interior, .aligned⟩,  [4, 0, 1, 0, 3, 2], 4),
    (⟨.even, .down, .finish,   .interior, .reversed⟩, [2, 0, 1, 0, 3, 2], 4),
    (⟨.even, .down, .bothEnds, .interior, .flat⟩,     [3, 0, 1, 0, 3, 2], 4),
    (⟨.even, .down, .interior, .interior, .aligned⟩,  [4, 0, 1, 0, 5, 1, 3, 2], 6),
    (⟨.even, .down, .interior, .interior, .flat⟩,     [3, 0, 1, 0, 4, 0, 3, 2], 6),
    (⟨.even, .down, .interior, .interior, .reversed⟩, [1, 0, 4, 0, 3, 2], 4) ]

/-- `sameLevelRule 0` 全部 10 种可达类的最短单块（3 段）规范塔见证。 -/
def sl0_10Specs : List (BlockClass × List Int × Nat) :=
  [ -- 奇数向上非逆向（5 类）
    (⟨.odd,  .up,   .finish,   .start,    .aligned⟩,  [0, 2, 1, 3], 3),
    (⟨.odd,  .up,   .finish,   .interior, .aligned⟩,  [1, 2, 0, 3], 3),
    (⟨.odd,  .up,   .interior, .start,    .aligned⟩,  [0, 3, 1, 2], 3),
    (⟨.odd,  .up,   .interior, .interior, .aligned⟩,  [1, 3, 0, 2], 3),
    (⟨.odd,  .up,   .interior, .interior, .flat⟩,     [1, 2, 0, 1], 3),
    -- 奇数向下非逆向（5 类）
    (⟨.odd,  .down, .start,    .finish,   .aligned⟩,  [3, 1, 2, 0], 3),
    (⟨.odd,  .down, .start,    .interior, .aligned⟩,  [3, 0, 2, 1], 3),
    (⟨.odd,  .down, .interior, .finish,   .aligned⟩,  [2, 1, 3, 0], 3),
    (⟨.odd,  .down, .interior, .interior, .aligned⟩,  [2, 0, 3, 1], 3),
    (⟨.odd,  .down, .interior, .interior, .flat⟩,     [1, 0, 2, 1], 3) ]

/-- 24 个见证恰好覆盖全部 24 种可行类（无遗漏、无多余）。 -/
theorem shared24_covers_all_possible :
    (allBlockClasses.filter IsPossibleClass).all
      (fun c => shared24Specs.any (fun e => e.1 == c)) = true ∧
    shared24Specs.length = 24 := by
  decide +kernel

/-- 全部 24 种可行类均在 `carryNineRule CarryNineParams.default` 的单块规范塔上经内核核验可达。 -/
theorem carryNine_reaches_all_24_check :
    shared24Specs.all (fun e => checkSingleBlockCanonical rCarryNine e.2.1 e.2.2 e.1) = true := by
  decide +kernel

/-- 全部 24 种可行类均在 `noCapRule` 的单块规范塔上经内核核验可达。 -/
theorem noCap_reaches_all_24_check :
    shared24Specs.all (fun e => checkSingleBlockCanonical rNoCap e.2.1 e.2.2 e.1) = true := by
  decide +kernel

/-- 导出定理：对 24 种可行类中的每一类，都存在 `carryNineRule default` 的真实规范塔（`ValidDecomp ∧ IsLocalCanonical`）切出落入该类的底层块。 -/
theorem carryNine_reaches_all_24 (c : BlockClass) (hc : IsPossibleClass c = true) :
    ∃ (base : Zigzag Int) (t : LevelTower rCarryNine .firstSegment base.val) (stop : Nat),
      t.cuts = [[0, stop]] ∧ ValidDecomp t = true ∧ IsLocalCanonical t = true ∧
      ∃ (hv : ValidBaseBlock (base.val.items.extract 0 stop)),
        classifyBlock (base.val.items.extract 0 stop)
          (by intro h; have := hv.len_ge; simp [h] at this) = c := by
  have hmem : c ∈ allBlockClasses.filter IsPossibleClass :=
    List.mem_filter.mpr ⟨mem_allBlockClasses c, hc⟩
  have hany := (List.all_eq_true.mp shared24_covers_all_possible.1 c hmem)
  obtain ⟨e, he_mem, he_eq⟩ := List.any_eq_true.mp hany
  have hc_eq : e.1 = c := beq_iff_eq.mp he_eq
  have hchk : checkSingleBlockCanonical rCarryNine e.2.1 e.2.2 e.1 = true :=
    List.all_eq_true.mp carryNine_reaches_all_24_check e he_mem
  obtain ⟨base, t, _, hcuts, hval, hcan, hv, hcls⟩ := canonical_tower_of_check hchk
  exact ⟨base, t, e.2.2, hcuts, hval, hcan, hv, hcls.trans hc_eq⟩

/-- 导出定理：对 24 种可行类中的每一类，都存在 `noCapRule` 的真实规范塔（`ValidDecomp ∧ IsLocalCanonical`）切出落入该类的底层块。 -/
theorem noCap_reaches_all_24 (c : BlockClass) (hc : IsPossibleClass c = true) :
    ∃ (base : Zigzag Int) (t : LevelTower rNoCap .firstSegment base.val) (stop : Nat),
      t.cuts = [[0, stop]] ∧ ValidDecomp t = true ∧ IsLocalCanonical t = true ∧
      ∃ (hv : ValidBaseBlock (base.val.items.extract 0 stop)),
        classifyBlock (base.val.items.extract 0 stop)
          (by intro h; have := hv.len_ge; simp [h] at this) = c := by
  have hmem : c ∈ allBlockClasses.filter IsPossibleClass :=
    List.mem_filter.mpr ⟨mem_allBlockClasses c, hc⟩
  have hany := (List.all_eq_true.mp shared24_covers_all_possible.1 c hmem)
  obtain ⟨e, he_mem, he_eq⟩ := List.any_eq_true.mp hany
  have hc_eq : e.1 = c := beq_iff_eq.mp he_eq
  have hchk : checkSingleBlockCanonical rNoCap e.2.1 e.2.2 e.1 = true :=
    List.all_eq_true.mp noCap_reaches_all_24_check e he_mem
  obtain ⟨base, t, _, hcuts, hval, hcan, hv, hcls⟩ := canonical_tower_of_check hchk
  exact ⟨base, t, e.2.2, hcuts, hval, hcan, hv, hcls.trans hc_eq⟩

/-- `sameLevelRule 0` 的 10 个见证恰好覆盖全部 10 种奇数非逆向可行类。 -/
theorem sl0_covers_all_10_odd_nonreversed :
    (allBlockClasses.filter (fun c => IsPossibleClass c && (c.parity == .odd) && (c.netRel != .reversed))).all
      (fun c => sl0_10Specs.any (fun e => e.1 == c)) = true ∧
    sl0_10Specs.length = 10 := by
  decide +kernel

/-- 全部 10 种奇数非逆向类均在 `sameLevelRule 0` 的 3 段规范塔上经内核核验可达。 -/
theorem sameLevel0_reaches_all_10_check :
    sl0_10Specs.all (fun e => checkSingleBlockCanonical rSameLevel0 e.2.1 e.2.2 e.1) = true := by
  decide +kernel

/-- 导出定理：`sameLevelRule 0` 在规范塔上可达全部 10 种奇数非逆向类（与 `sameLevel0_block_reachable_subset` 合构成 10 可达 / 14 不可达的精确刻画）。 -/
theorem sameLevel0_reaches_all_10 (c : BlockClass)
    (hc : IsPossibleClass c = true) (hodd : c.parity = .odd) (hnrev : c.netRel ≠ .reversed) :
    ∃ (base : Zigzag Int) (t : LevelTower rSameLevel0 .firstSegment base.val),
      t.cuts = [[0, 3]] ∧ ValidDecomp t = true ∧ IsLocalCanonical t = true ∧
      ∃ (hv : ValidBaseBlock (base.val.items.extract 0 3)),
        classifyBlock (base.val.items.extract 0 3)
          (by intro h; have := hv.len_ge; simp [h] at this) = c := by
  have hflt : (fun x : BlockClass => IsPossibleClass x && (x.parity == .odd) && (x.netRel != .reversed)) c = true := by
    simp [hc, hodd, hnrev]
  have hmem : c ∈ allBlockClasses.filter (fun x => IsPossibleClass x && (x.parity == .odd) && (x.netRel != .reversed)) :=
    List.mem_filter.mpr ⟨mem_allBlockClasses c, hflt⟩
  have hany := List.all_eq_true.mp sl0_covers_all_10_odd_nonreversed.1 c hmem
  obtain ⟨e, he_mem, he_eq⟩ := List.any_eq_true.mp hany
  have hc_eq : e.1 = c := beq_iff_eq.mp he_eq
  have hchk : checkSingleBlockCanonical rSameLevel0 e.2.1 e.2.2 e.1 = true :=
    List.all_eq_true.mp sameLevel0_reaches_all_10_check e he_mem
  have hstop3 : e.2.2 = 3 := by
    have hall3 : sl0_10Specs.all (fun x => x.2.2 == 3) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp hall3 e he_mem)
  rw [hstop3] at hchk
  obtain ⟨base, t, _, hcuts, hval, hcan, hv, hcls⟩ := canonical_tower_of_check hchk
  exact ⟨base, t, hcuts, hval, hcan, hv, hcls.trans hc_eq⟩

/-- 边界退化附注见证：若放宽 `StrictSegs` 允许 `Bar.lo = Bar.hi` 单价平段，则 3 段常值块满足 `Alternating ∧ Joined ∧ HasSeed` 且落入 168 种严格不可能类之一的 `(odd, up, bothEnds, bothEnds, flat)`。 -/
def degenerateFlatBlock : List (Seg Int) :=
  [mkSegI .up 0 0 0, mkSegI .down 0 0 1, mkSegI .up 0 0 2]

theorem degenerate_flat_block_outside_24 :
    Alternating degenerateFlatBlock ∧ Joined degenerateFlatBlock ∧ HasSeed degenerateFlatBlock ∧
    classifyBlock degenerateFlatBlock (by decide) = ⟨.odd, .up, .bothEnds, .bothEnds, .flat⟩ ∧
    IsPossibleClass (classifyBlock degenerateFlatBlock (by decide)) = false := by
  refine ⟨?_, ?_, ⟨0, by decide, by decide⟩, by decide, by decide⟩
  · intro n a b ha hb
    match n with
    | 0 => simp [degenerateFlatBlock, mkSegI] at ha hb; rw [← ha, ← hb]; decide
    | 1 => simp [degenerateFlatBlock, mkSegI] at ha hb; rw [← ha, ← hb]; decide
    | n + 2 => simp [degenerateFlatBlock] at hb
  · intro n a b ha hb
    match n with
    | 0 => simp [degenerateFlatBlock, mkSegI] at ha hb; rw [← ha, ← hb]; rfl
    | 1 => simp [degenerateFlatBlock, mkSegI] at ha hb; rw [← ha, ← hb]; rfl
    | n + 2 => simp [degenerateFlatBlock] at hb

end KernelWitnesses

end ChanExplore.BlockExtreme

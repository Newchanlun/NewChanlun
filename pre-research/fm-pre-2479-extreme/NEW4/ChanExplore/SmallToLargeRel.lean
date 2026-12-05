import Chan.Defs.Dynamics.Divergence
import ChanExplore.BlockExtremeClass

namespace ChanExplore.SmallToLarge

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics
open ChanExplore.BlockExtreme

/-! ## C.2 块的 24 种分类与主干 `DivFrame` / `SmallDivTriggersBigTurn` 前提的关系 -/
section BlockClassVsSmallDiv

/-- 段 `f.stage.steps[i]` 由底层块 `blk` 按 `pol` 粗化而来，且其来源首末价格对齐该块首尾端点。 -/
structure StepFromCoarsenedBlock {rule : BlockRule.{0}} {depth : Nat} {h : List ℚ}
    (f : DivFrame rule depth h) (i : Fin f.stage.steps.length)
    (blk : List (Seg ℚ)) (hne : blk ≠ []) (pol : CoarseDirPolicy) : Prop where
  coarsened : BlockRule.coarsen blk 0 blk.length pol = some f.stage.steps[i.val]
  startPriceEq : h[f.stage.steps[i.val].source.first]? = some (blockStart blk hne)
  endPriceEq : h[f.stage.steps[i.val].source.last]? = some (blockEnd blk hne)

/-- C.2 核心互斥定理：任何逆向底层块（`netRel = .reversed`，即 A06/A12/A14/A18/A20/A24 共 6 类）在主干 `CoarseDirPolicy` 下均与 `DivFrame` 结构性互斥，无法作为真实端点段载入任何 `DivFrame`。 -/
theorem reversed_block_disjoint_divFrame
    {rule : BlockRule.{0}} {depth : Nat} {h : List ℚ}
    (f : DivFrame rule depth h) (i : Fin f.stage.steps.length)
    {blk : List (Seg ℚ)} (hv : ValidBaseBlock blk) (pol : CoarseDirPolicy)
    (hstep : StepFromCoarsenedBlock f i blk (by intro he; have := hv.len_ge; simp [he] at this) pol) :
    (classifyBlock blk (by intro he; have := hv.len_ge; simp [he] at this)).netRel ≠ .reversed := by
  have hne : blk ≠ [] := by intro he; have := hv.len_ge; simp [he] at this
  obtain ⟨s, hs_coar, hs_dir, _⟩ := coarsen_whole_eq_blockHull blk hne pol
  have hs_eq : s = f.stage.steps[i.val] := Option.some.inj (hs_coar.symm.trans hstep.coarsened)
  have hobs := f.observed i
  have hentry : (f.stage.ledger.price i).entry = blockStart blk hne :=
    Option.some.inj (hobs.2.2.1.symm.trans hstep.startPriceEq)
  have hexit : (f.stage.ledger.price i).exit = blockEnd blk hne :=
    Option.some.inj (hobs.2.2.2.symm.trans hstep.endPriceEq)
  have hdir_eq : f.stage.steps[i.val].dir = (blk.head hne).dir := by
    rw [← hs_eq, hs_dir]
  have hdirected := (f.stage.ledger.price i).directed
  rw [hdir_eq, hentry, hexit] at hdirected
  have hcomp : coarseCompatibleDirected pol blk hne = true := by
    unfold coarseCompatibleDirected
    rw [CoarseDirPolicy.dirOf]
    cases hd : (blk.head hne).dir with
    | up => simpa [hd] using hdirected
    | down => simpa [hd] using hdirected
  exact (coarseCompatibleDirected_iff_ne_reversed pol blk hne).mp hcomp

/-- C.2 推论：若 `SmallDivTriggersBigTurn = true`，则其大级别 `g` 与次级别 `sub` 的 `DivFrame` 中均不可能含任何由 6 类逆向块粗化而来的段。 -/
theorem reversed_block_disjoint_smallDiv
    {rule : BlockRule.{0}} {analyse : DivAnalysis rule}
    {small big since turn : Nat} {h tail : List ℚ} {side : Dir}
    {spec : ForceSpec} {mode : ForceCompareMode}
    (hsd : SmallDivTriggersBigTurn rule analyse small big since turn h tail side spec mode = true) :
    ∃ g sub,
      analyse big (h ++ tail) = some g ∧
      analyse (big - 1) (h ++ tail) = some sub ∧
      (∀ (i : Fin g.stage.steps.length) (blk : List (Seg ℚ)) (hv : ValidBaseBlock blk) (pol : CoarseDirPolicy),
        StepFromCoarsenedBlock g i blk (by intro he; have := hv.len_ge; simp [he] at this) pol →
        (classifyBlock blk (by intro he; have := hv.len_ge; simp [he] at this)).netRel ≠ .reversed) ∧
      (∀ (i : Fin sub.stage.steps.length) (blk : List (Seg ℚ)) (hv : ValidBaseBlock blk) (pol : CoarseDirPolicy),
        StepFromCoarsenedBlock sub i blk (by intro he; have := hv.len_ge; simp [he] at this) pol →
        (classifyBlock blk (by intro he; have := hv.len_ge; simp [he] at this)).netRel ≠ .reversed) := by
  unfold SmallDivTriggersBigTurn at hsd
  cases hg : analyse big (h ++ tail) with
  | none => simp [hg] at hsd
  | some g =>
    cases hsub : analyse (big - 1) (h ++ tail) with
    | none => simp [hg, hsub] at hsd
    | some sub =>
      exact ⟨g, sub, rfl, rfl,
        fun i _ hv pol hs => reversed_block_disjoint_divFrame g i hv pol hs,
        fun i _ hv pol hs => reversed_block_disjoint_divFrame sub i hv pol hs⟩

/-- 通用成核块规则：凡满足长度至少 3 且含成核窗的块均合法（用于构造纯净的 `DivFrame` 见证）。 -/
def anySeededRule : BlockRule.{0} where
  rank _ xs _ i j :=
    if i + 3 ≤ j ∧ j ≤ xs.length ∧ (List.range (j - i - 2)).any (fun n => Center.CanSeedCenter xs (i + n))
    then some 0 else none
  confirmed _ _ _ _ _ := false

/-- C.3 结构引理 1：当 `big = 0` 时，`SmallDivTriggersBigTurn` 恒为 `false`（因为 `small < 0` 不成立）。 -/
theorem smallDiv_false_at_big_zero
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (small since turn : Nat) (h tail : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    SmallDivTriggersBigTurn rule analyse small 0 since turn h tail side spec mode = false := by
  simp [SmallDivTriggersBigTurn]

/-- C.3 结构引理 2：`tail = []` 时，`SmallDivTriggersBigTurn` 与 `trendEndClassify ... .reverseThird` 均为 `false`。 -/
theorem smallDiv_and_reverseThird_false_of_empty_tail
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (small big since turn : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) :
    SmallDivTriggersBigTurn rule analyse small big since turn h [] side spec mode = false ∧
    trendEndClassify rule analyse big since h [] side spec mode .reverseThird = false := by
  constructor
  · simp [SmallDivTriggersBigTurn]
  · unfold trendEndClassify DivGeometry.confirmedCase?
    cases hf : analyse big h with
    | none => simp
    | some f =>
      cases hg : analyse big (h ++ []) with
      | none => simp
      | some g => simp

end BlockClassVsSmallDiv

/-! ## C.2 与 C.3 内核见证构造（W1 / W2 / W3 与全部 18 非逆向类相交见证） -/
section ConcreteWitnesses

/-- 构造有理数段。 -/
def mkSegQ (d : Dir) (lo hi : ℚ) (hlo : lo ≤ hi) (a b : Nat) (hab : a ≤ b) : Seg ℚ :=
  ⟨d, ⟨lo, hi, hlo⟩, ⟨a, b, hab⟩⟩

/-- 构造有理数 `DirectedEndpoints`。 -/
def mkEP (s : Seg ℚ) (e1 e2 : ℚ)
    (h1 : s.range.lo ≤ e1 ∧ e1 ≤ s.range.hi)
    (h2 : s.range.lo ≤ e2 ∧ e2 ≤ s.range.hi)
    (hd : match s.dir with | .up => e1 ≤ e2 | .down => e2 ≤ e1) : Endpoints s :=
  ⟨e1, e2, h1, h2, hd⟩

/-- 构造有理数 `DirectedEndpoints`（Bool 反射版，避免 `Fin` 隐参数干扰 `decide`）。 -/
def mkEPB (s : Seg ℚ) (e1 e2 : ℚ)
    (h1 : decide (s.range.lo ≤ e1 ∧ e1 ≤ s.range.hi) = true)
    (h2 : decide (s.range.lo ≤ e2 ∧ e2 ≤ s.range.hi) = true)
    (hd : (match s.dir with | .up => decide (e1 ≤ e2) | .down => decide (e2 ≤ e1)) = true) :
    Endpoints s :=
  ⟨e1, e2, of_decide_eq_true h1, of_decide_eq_true h2, by
    cases hd' : s.dir with
    | up => rw [hd'] at hd; exact of_decide_eq_true hd
    | down => rw [hd'] at hd; exact of_decide_eq_true hd⟩

/-- 简单恒等势（直接读取当下价格）。 -/
def idPotential : CausalPotential := ⟨fun _ x => x⟩

/-! ### 场景 1（W1）：`SmallDivTriggersBigTurn = true` 且 `trendEndClassify ... .reverseThird = false` -/

/-- W1 共享价格历史前缀 `h`（长度 13，下标 0..12）与后缀 `tail`（长度 4，下标 13..16）。
    - `0..3`: 大级中枢 A（核 `[0,1]`）
    - `3..4`: 连接段 `[1,5]`
    - `4..7`: 大级中枢 B（核 `[4,5]`）
    - `7..12`: 小级盘整背驰（进入 `4→9` 力度 5；小枢 `z0` 核 `[7,9]`；离开 `7→10` 创新高 10、力度 3 < 5）
    - `13..16`: 跌到 5（确认小级背驰且跌破小枢 `z0` 核 `[7,9]` 成小级三卖 `10→5→6`），但始终停留在 `≥ 5 > 4 = B.core.lo`，故大级中枢 B 不出现三卖！ -/
def hW1 : List ℚ := [0, 1, 0, 1, 5, 4, 5, 4, 9, 7, 9, 7, 10]
def tailW1 : List ℚ := [5, 6, 5, 6]
def fullW1 : List ℚ := hW1 ++ tailW1

/-- W1 公共比较规格（指向小级盘背窗 `[7,8]` vs `[11,12]`）。 -/
def specW1 : ForceSpec :=
  ⟨⟨⟨7, 8, by decide⟩, ⟨11, 12, by decide⟩, none, by decide⟩,
    idPotential, .endpointDiff, .interiorOnly⟩

-- 小级前缀帧 `f0_W1`（depth = 0, history = hW1）
def steps0_hW1 : List (Seg ℚ) :=
  [ mkSegQ .up   4 9 (by decide) 7 8 (by decide),
    mkSegQ .down 7 9 (by decide) 8 9 (by decide),
    mkSegQ .up   7 9 (by decide) 9 10 (by decide),
    mkSegQ .down 7 9 (by decide) 10 11 (by decide) ]

def z0_W1 : Center ℚ :=
  ⟨1, steps0_hW1[1]'(by decide), steps0_hW1[2]'(by decide), steps0_hW1[3]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

def ledger0_hW1 : StageLedger anySeededRule 0 steps0_hW1 [0] where
  validMarks := by decide
  price := fun i =>
    match i with
    | ⟨0, _⟩ => mkEPB _ 4 9 rfl rfl rfl
    | ⟨1, _⟩ => mkEPB _ 9 7 rfl rfl rfl
    | ⟨2, _⟩ => mkEPB _ 7 9 rfl rfl rfl
    | ⟨3, _⟩ => mkEPB _ 9 7 rfl rfl rfl
  legal := by decide
  completed := []
  aligned := rfl
  centers := [z0_W1]
  chronological := by decide
  actual := by intro z hz; simp at hz; subst hz; decide
  respectsCuts := by intro z hz j hj; simp at hz hj; subst hz; subst hj; decide
  accounts := by intro b hb; simp at hb
  origin := 0
  originBounded := by decide

def frame0_hW1 : DivFrame anySeededRule 0 hW1 where
  stage := ⟨0, anySeededRule, steps0_hW1, [0], ledger0_hW1, fun i => steps0_hW1[i]?.map Seg.dir, fun _ _ => rfl⟩
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
  chronological := by decide
  opened := some 11
  boundary := by intro j hj; simp at hj; subst hj; constructor; · decide
                 · dsimp [steps0_hW1, List.getLast?, mkSegQ]; decide

-- 小级全历史帧 `sub_W1`（depth = 0, history = fullW1）：z0 延伸含离开段 `[11,12]↑`、`[12,13]↓`，并在 `k=5`（`[12,13]↓`）后接回试 `[13,14]↑`（`5→6 < 7`）成三卖！
def steps0_fullW1 : List (Seg ℚ) :=
  steps0_hW1 ++
  [ mkSegQ .up   7 10 (by decide) 11 12 (by decide),
    mkSegQ .down 5 10 (by decide) 12 13 (by decide),
    mkSegQ .up   5 6  (by decide) 13 14 (by decide) ]

def z0_ext_W1 : Center ℚ :=
  ⟨1, steps0_fullW1[1]'(by decide), steps0_fullW1[2]'(by decide), steps0_fullW1[3]'(by decide),
    [steps0_fullW1[4]'(by decide), steps0_fullW1[5]'(by decide)],
    by decide,
    by intro s hs; simp at hs; rcases hs with rfl | rfl <;> decide⟩

def ledger0_fullW1 : StageLedger anySeededRule 0 steps0_fullW1 [0] where
  validMarks := by decide
  price := fun i =>
    match i with
    | ⟨0, _⟩ => mkEPB _ 4 9 rfl rfl rfl
    | ⟨1, _⟩ => mkEPB _ 9 7 rfl rfl rfl
    | ⟨2, _⟩ => mkEPB _ 7 9 rfl rfl rfl
    | ⟨3, _⟩ => mkEPB _ 9 7 rfl rfl rfl
    | ⟨4, _⟩ => mkEPB _ 7 10 rfl rfl rfl
    | ⟨5, _⟩ => mkEPB _ 10 5 rfl rfl rfl
    | ⟨6, _⟩ => mkEPB _ 5 6 rfl rfl rfl
  legal := by decide
  completed := []
  aligned := rfl
  centers := [z0_ext_W1]
  chronological := by decide
  actual := by intro z hz; simp at hz; subst hz; decide
  respectsCuts := by intro z hz j hj; simp at hz hj; subst hz; subst hj; decide
  accounts := by intro b hb; simp at hb
  origin := 0
  originBounded := by decide

def frame0_fullW1 : DivFrame anySeededRule 0 fullW1 where
  stage := ⟨0, anySeededRule, steps0_fullW1, [0], ledger0_fullW1,
    fun i => steps0_fullW1[i]?.map Seg.dir, fun _ _ => rfl⟩
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
  chronological := by decide
  opened := none
  boundary := by intro j hj; simp at hj

-- 大级前缀帧 `f1_W1`（depth = 1, history = hW1）：两枢上涨趋势 `[A, B]`
def steps1_hW1 : List (Seg ℚ) :=
  [ mkSegQ .up   0 1 (by decide) 0 1 (by decide),
    mkSegQ .down 0 1 (by decide) 1 2 (by decide),
    mkSegQ .up   0 1 (by decide) 2 3 (by decide),
    mkSegQ .up   1 5 (by decide) 3 4 (by decide),
    mkSegQ .down 4 5 (by decide) 4 5 (by decide),
    mkSegQ .up   4 5 (by decide) 5 6 (by decide),
    mkSegQ .down 4 5 (by decide) 6 7 (by decide) ]

def zA_W1 : Center ℚ :=
  ⟨0, steps1_hW1[0]'(by decide), steps1_hW1[1]'(by decide), steps1_hW1[2]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

def zB_W1 : Center ℚ :=
  ⟨4, steps1_hW1[4]'(by decide), steps1_hW1[5]'(by decide), steps1_hW1[6]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

def ledger1_hW1 : StageLedger anySeededRule 1 steps1_hW1 [0] where
  validMarks := by decide
  price := fun i =>
    match i with
    | ⟨0, _⟩ => mkEPB _ 0 1 rfl rfl rfl
    | ⟨1, _⟩ => mkEPB _ 1 0 rfl rfl rfl
    | ⟨2, _⟩ => mkEPB _ 0 1 rfl rfl rfl
    | ⟨3, _⟩ => mkEPB _ 1 5 rfl rfl rfl
    | ⟨4, _⟩ => mkEPB _ 5 4 rfl rfl rfl
    | ⟨5, _⟩ => mkEPB _ 4 5 rfl rfl rfl
    | ⟨6, _⟩ => mkEPB _ 5 4 rfl rfl rfl
  legal := by decide
  completed := []
  aligned := rfl
  centers := [zA_W1, zB_W1]
  chronological := by decide
  actual := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> decide
  respectsCuts := by intro z hz j hj; simp at hz hj; subst hj; rcases hz with rfl | rfl <;> decide
  accounts := by intro b hb; simp at hb
  origin := 0
  originBounded := by decide

def frame1_hW1 : DivFrame anySeededRule 1 hW1 where
  stage := ⟨1, anySeededRule, steps1_hW1, [0], ledger1_hW1,
    fun i => steps1_hW1[i]?.map Seg.dir, fun h => by simp at h⟩
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
  chronological := by decide
  opened := some 7
  boundary := by intro j hj; simp at hj; subst hj; constructor; · decide
                 · dsimp [steps1_hW1, List.getLast?, mkSegQ]; decide

-- 大级全历史帧 `g1_W1`（depth = 1, history = fullW1）：完成块 a (`0..8`, 上涨趋势 `[A, B]`, 止于 12) + 完成块 b (`8..11`, 盘整 `[C]` 核 `[5,6]`), B 无向下三卖!
def steps1_fullW1 : List (Seg ℚ) :=
  steps1_hW1 ++
  [ mkSegQ .up   4 10 (by decide) 7 12 (by decide),
    mkSegQ .down 5 10 (by decide) 12 13 (by decide),
    mkSegQ .up   5 6  (by decide) 13 14 (by decide),
    mkSegQ .down 5 6  (by decide) 14 15 (by decide) ]

def zC_W1 : Center ℚ :=
  ⟨8, steps1_fullW1[8]'(by decide), steps1_fullW1[9]'(by decide), steps1_fullW1[10]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

def finA_W1 : Finished steps1_fullW1 where
  first := 0
  stop := 8
  bounded := by decide
  centers := [zA_W1, zB_W1]
  inside := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i hi hge hle hseed
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def finB_W1 : Finished steps1_fullW1 where
  first := 8
  stop := 11
  bounded := by decide
  centers := [zC_W1]
  inside := by intro z hz; simp at hz; subst hz; decide
  ordered := by decide
  accounted := by
    intro i hi hge hle hseed
    have : i = 8 := by simp at hi; omega
    subst this; decide

def ledger1_fullW1 : StageLedger anySeededRule 1 steps1_fullW1 [0, 8, 11] where
  validMarks := by decide
  price := fun i =>
    match i with
    | ⟨0, _⟩ => mkEPB _ 0 1 rfl rfl rfl
    | ⟨1, _⟩ => mkEPB _ 1 0 rfl rfl rfl
    | ⟨2, _⟩ => mkEPB _ 0 1 rfl rfl rfl
    | ⟨3, _⟩ => mkEPB _ 1 5 rfl rfl rfl
    | ⟨4, _⟩ => mkEPB _ 5 4 rfl rfl rfl
    | ⟨5, _⟩ => mkEPB _ 4 5 rfl rfl rfl
    | ⟨6, _⟩ => mkEPB _ 5 4 rfl rfl rfl
    | ⟨7, _⟩ => mkEPB _ 4 10 rfl rfl rfl
    | ⟨8, _⟩ => mkEPB _ 10 5 rfl rfl rfl
    | ⟨9, _⟩ => mkEPB _ 5 6 rfl rfl rfl
    | ⟨10, _⟩ => mkEPB _ 6 5 rfl rfl rfl
  legal := by
    intro p hp
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.zipIdx_cons,
      List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  completed := [finA_W1, finB_W1]
  aligned := rfl
  centers := [zA_W1, zB_W1, zC_W1]
  chronological := by decide
  actual := by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> decide
  respectsCuts := by
    intro z hz j hj
    simp at hz hj
    rcases hz with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide
  accounts := by intro b hb; simp at hb; rcases hb with rfl | rfl <;> decide
  origin := 0
  originBounded := by decide

def frame1_fullW1 : DivFrame anySeededRule 1 fullW1 where
  stage := ⟨1, anySeededRule, steps1_fullW1, [0, 8, 11], ledger1_fullW1,
    fun i => steps1_fullW1[i]?.map Seg.dir, fun h => by simp at h⟩
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
    | ⟨7, _⟩ => decide +revert
    | ⟨8, _⟩ => decide +revert
    | ⟨9, _⟩ => decide +revert
    | ⟨10, _⟩ => decide +revert
  chronological := by decide
  opened := none
  boundary := by intro j hj; simp at hj

def analyseW1 : DivAnalysis anySeededRule := fun depth h =>
  if h0 : depth = 0 ∧ h = hW1 then some (h0.1 ▸ h0.2 ▸ frame0_hW1)
  else if h0f : depth = 0 ∧ h = fullW1 then some (h0f.1 ▸ h0f.2 ▸ frame0_fullW1)
  else if h1 : depth = 1 ∧ h = hW1 then some (h1.1 ▸ h1.2 ▸ frame1_hW1)
  else if h1f : depth = 1 ∧ h = fullW1 then some (h1f.1 ▸ h1f.2 ▸ frame1_fullW1)
  else none

/-- C.3 方向一反例（W1）：同一套非空双层分析下，`SmallDivTriggersBigTurn = true` 而 `trendEndClassify ... .reverseThird = false`（小转大不蕴含大级末枢反向三类点）。 -/
theorem wit_C3_smallDiv_not_implies_reverseThird :
    SmallDivTriggersBigTurn anySeededRule analyseW1 0 1 0 12 hW1 tailW1 .up specW1 .strict = true ∧
    trendEndClassify anySeededRule analyseW1 1 0 hW1 tailW1 .up specW1 .strict .reverseThird = false ∧
    (analyseW1 1 hW1).isSome = true ∧ (analyseW1 1 fullW1).isSome = true ∧
    (analyseW1 0 hW1).isSome = true ∧ (analyseW1 0 fullW1).isSome = true := by
  decide +kernel

/-! ### 场景 2（W3，两者同真）与场景 3（W2，仅 `.reverseThird` 为真） -/

/-- W3/W2 共享价格历史：`hW3 = hW1`（下标 0..12），`tailW3 = [2, 3, 2, 3]`（下标 13..16）。
    - 下跌到 2 同时跌破小级中枢 `z0`（核 `[7,9]`）与大级中枢 `B`（核 `[4,5]`），随后回试 `2→3` 同时构成小级三卖与大级三卖！ -/
def hW3 : List ℚ := hW1
def tailW3 : List ℚ := [2, 3, 2, 3]
def fullW3 : List ℚ := hW3 ++ tailW3

def steps0_fullW3 : List (Seg ℚ) :=
  steps0_hW1 ++
  [ mkSegQ .up   7 10 (by decide) 11 12 (by decide),
    mkSegQ .down 2 10 (by decide) 12 13 (by decide),
    mkSegQ .up   2 3  (by decide) 13 14 (by decide) ]

def z0_ext_W3 : Center ℚ :=
  ⟨1, steps0_fullW3[1]'(by decide), steps0_fullW3[2]'(by decide), steps0_fullW3[3]'(by decide),
    [steps0_fullW3[4]'(by decide), steps0_fullW3[5]'(by decide)],
    by decide,
    by intro s hs; simp at hs; rcases hs with rfl | rfl <;> decide⟩

def ledger0_fullW3 : StageLedger anySeededRule 0 steps0_fullW3 [0] where
  validMarks := by decide
  price := fun i =>
    match i with
    | ⟨0, _⟩ => mkEPB _ 4 9 rfl rfl rfl
    | ⟨1, _⟩ => mkEPB _ 9 7 rfl rfl rfl
    | ⟨2, _⟩ => mkEPB _ 7 9 rfl rfl rfl
    | ⟨3, _⟩ => mkEPB _ 9 7 rfl rfl rfl
    | ⟨4, _⟩ => mkEPB _ 7 10 rfl rfl rfl
    | ⟨5, _⟩ => mkEPB _ 10 2 rfl rfl rfl
    | ⟨6, _⟩ => mkEPB _ 2 3 rfl rfl rfl
  legal := by decide
  completed := []
  aligned := rfl
  centers := [z0_ext_W3]
  chronological := by decide
  actual := by intro z hz; simp at hz; subst hz; decide
  respectsCuts := by intro z hz j hj; simp at hz hj; subst hz; subst hj; decide
  accounts := by intro b hb; simp at hb
  origin := 0
  originBounded := by decide

def frame0_fullW3 : DivFrame anySeededRule 0 fullW3 where
  stage := ⟨0, anySeededRule, steps0_fullW3, [0], ledger0_fullW3,
    fun i => steps0_fullW3[i]?.map Seg.dir, fun _ _ => rfl⟩
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
  chronological := by decide
  opened := none
  boundary := by intro j hj; simp at hj

-- 大级全历史帧 `g1_W3`：`B'` 延伸含向下破核段 `[7, 13]`（`4→2`, 凸包 `[2, 10]`, 重叠 `[4, 5]`），后接回试 `[13, 14]`（`2→3 < 4`）构成大级三卖，且后续 `[8..11)` 成盘整 `C`（核 `[2, 3]`）！
def steps1_fullW3 : List (Seg ℚ) :=
  steps1_hW1 ++
  [ mkSegQ .down 2 10 (by decide) 7 13 (by decide),
    mkSegQ .up   2 3  (by decide) 13 14 (by decide),
    mkSegQ .down 2 3  (by decide) 14 15 (by decide),
    mkSegQ .up   2 3  (by decide) 15 16 (by decide) ]

def zB_ext_W3 : Center ℚ :=
  ⟨4, steps1_fullW3[4]'(by decide), steps1_fullW3[5]'(by decide), steps1_fullW3[6]'(by decide),
    [steps1_fullW3[7]'(by decide)],
    by decide,
    by intro s hs; simp at hs; subst hs; decide⟩

def zC_W3 : Center ℚ :=
  ⟨8, steps1_fullW3[8]'(by decide), steps1_fullW3[9]'(by decide), steps1_fullW3[10]'(by decide), [],
    by decide, by intro s hs; simp at hs⟩

def finA_W3 : Finished steps1_fullW3 where
  first := 0
  stop := 8
  bounded := by decide
  centers := [zA_W1, zB_ext_W3]
  inside := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> decide
  ordered := by decide
  accounted := by
    intro i hi hge hle hseed
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def finB_W3 : Finished steps1_fullW3 where
  first := 8
  stop := 11
  bounded := by decide
  centers := [zC_W3]
  inside := by intro z hz; simp at hz; subst hz; decide
  ordered := by decide
  accounted := by
    intro i hi hge hle hseed
    have : i = 8 := by simp at hi; omega
    subst this; decide

def ledger1_fullW3 : StageLedger anySeededRule 1 steps1_fullW3 [0, 8, 11] where
  validMarks := by decide
  price := fun i =>
    match i with
    | ⟨0, _⟩ => mkEPB _ 0 1 rfl rfl rfl
    | ⟨1, _⟩ => mkEPB _ 1 0 rfl rfl rfl
    | ⟨2, _⟩ => mkEPB _ 0 1 rfl rfl rfl
    | ⟨3, _⟩ => mkEPB _ 1 5 rfl rfl rfl
    | ⟨4, _⟩ => mkEPB _ 5 4 rfl rfl rfl
    | ⟨5, _⟩ => mkEPB _ 4 5 rfl rfl rfl
    | ⟨6, _⟩ => mkEPB _ 5 4 rfl rfl rfl
    | ⟨7, _⟩ => mkEPB _ 4 2 rfl rfl rfl
    | ⟨8, _⟩ => mkEPB _ 2 3 rfl rfl rfl
    | ⟨9, _⟩ => mkEPB _ 3 2 rfl rfl rfl
    | ⟨10, _⟩ => mkEPB _ 2 3 rfl rfl rfl
  legal := by
    intro p hp
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.zipIdx_cons,
      List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  completed := [finA_W3, finB_W3]
  aligned := rfl
  centers := [zA_W1, zB_ext_W3, zC_W3]
  chronological := by decide
  actual := by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> decide
  respectsCuts := by
    intro z hz j hj
    simp at hz hj
    rcases hz with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> decide
  accounts := by intro b hb; simp at hb; rcases hb with rfl | rfl <;> decide
  origin := 0
  originBounded := by decide

def frame1_fullW3 : DivFrame anySeededRule 1 fullW3 where
  stage := ⟨1, anySeededRule, steps1_fullW3, [0, 8, 11], ledger1_fullW3,
    fun i => steps1_fullW3[i]?.map Seg.dir, fun h => by simp at h⟩
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
    | ⟨7, _⟩ => decide +revert
    | ⟨8, _⟩ => decide +revert
    | ⟨9, _⟩ => decide +revert
    | ⟨10, _⟩ => decide +revert
  chronological := by decide
  opened := none
  boundary := by intro j hj; simp at hj

def analyseW3 : DivAnalysis anySeededRule := fun depth h =>
  if h0 : depth = 0 ∧ h = hW3 then some (h0.1 ▸ h0.2 ▸ frame0_hW1)
  else if h0f : depth = 0 ∧ h = fullW3 then some (h0f.1 ▸ h0f.2 ▸ frame0_fullW3)
  else if h1 : depth = 1 ∧ h = hW3 then some (h1.1 ▸ h1.2 ▸ frame1_hW1)
  else if h1f : depth = 1 ∧ h = fullW3 then some (h1f.1 ▸ h1f.2 ▸ frame1_fullW3)
  else none

/-- C.3 同真见证（W3）：`SmallDivTriggersBigTurn = true` 与 `trendEndClassify ... .reverseThird = true` 可在同一实例上同时成立（故二者相交而不互斥）。 -/
theorem wit_C3_smallDiv_and_reverseThird_both_true :
    SmallDivTriggersBigTurn anySeededRule analyseW3 0 1 0 13 hW3 tailW3 .up specW1 .strict = true ∧
    trendEndClassify anySeededRule analyseW3 1 0 hW3 tailW3 .up specW1 .strict .reverseThird = true := by
  decide +kernel

-- W2：保持大级 `frame1_hW1` / `frame1_fullW3` 完全不变，小级 `frame0_noDiv` 设 `opened := none`（非空帧、无小级在线背驰）
def frame0_hW2_noDiv : DivFrame anySeededRule 0 hW3 where
  stage := frame0_hW1.stage
  atRule := rfl
  atDepth := rfl
  observed := frame0_hW1.observed
  chronological := frame0_hW1.chronological
  opened := none
  boundary := by intro j hj; simp at hj

def analyseW2 : DivAnalysis anySeededRule := fun depth h =>
  if h0 : depth = 0 ∧ h = hW3 then some (h0.1 ▸ h0.2 ▸ frame0_hW2_noDiv)
  else if h0f : depth = 0 ∧ h = fullW3 then some (h0f.1 ▸ h0f.2 ▸ frame0_fullW3)
  else if h1 : depth = 1 ∧ h = hW3 then some (h1.1 ▸ h1.2 ▸ frame1_hW1)
  else if h1f : depth = 1 ∧ h = fullW3 then some (h1f.1 ▸ h1f.2 ▸ frame1_fullW3)
  else none

/-- C.3 方向二反例（W2）：同一套非空双层分析下，`trendEndClassify ... .reverseThird = true`，而对任意 `small < 1` 与任意 `turn`，`SmallDivTriggersBigTurn = false`（大级反向三类点不蕴含小转大）。 -/
theorem wit_C3_reverseThird_not_implies_smallDiv :
    trendEndClassify anySeededRule analyseW2 1 0 hW3 tailW3 .up specW1 .strict .reverseThird = true ∧
    (∀ small turn, SmallDivTriggersBigTurn anySeededRule analyseW2 small 1 0 turn hW3 tailW3 .up specW1 .strict = false) ∧
    (analyseW2 0 hW3).isSome = true ∧ (analyseW2 0 fullW3).isSome = true := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  intro small turn
  by_cases hs : small < 1
  · have hs0 : small = 0 := by omega
    subst hs0
    unfold SmallDivTriggersBigTurn
    have hno : (List.range tailW3.length).any (fun n =>
        DivConfirmed anySeededRule analyseW2 0 0 hW3 (tailW3.take (n + 1)) .up specW1 .strict) = false := by
      decide +kernel
    simp [hno]
  · simp [SmallDivTriggersBigTurn, hs]

/-! ### C.2 全部 18 种非逆向块与 `SmallDivTriggersBigTurn` 相交（互不包含）的通用证明 -/

/-- 将 `Seg Int` 提升为 `Seg ℚ`（保持分类与合法性不变）。 -/
def segIntToRat (s : Seg Int) : Seg ℚ :=
  ⟨s.dir, ⟨(s.range.lo : ℚ), (s.range.hi : ℚ), by exact_mod_cast s.range.ordered⟩, s.source⟩

/-- 价格点序列 `List Int` 对应的有理数前缀（长度 = 顶点数 = 段数 + 1）。 -/
def ptsToRat (ps : List Int) : List ℚ := ps.map (fun x => (x : ℚ))

/-- 在 `fullW1`（下标 0..16）后追加任意非逆向块 `ps`（顶点数 ≥ 4），将其坐标对齐后的粗化段作为附加已完成段载入大级 `DivFrame` 的末位，同时保持 `SmallDivTriggersBigTurn = true`！ -/
theorem nonreversed_18_cooccurs_smallDiv_by_append
    (ps : List Int) (stop : Nat) (target : BlockClass)
    (hspec : validBaseBlockBool ((polyI ps).extract 0 stop) = true ∧
      classifyPoly? (ps.take (stop + 1)) = some target ∧
      target.netRel ≠ .reversed ∧
      ps.length ≥ stop + 1 ∧ stop ≥ 3) :
    let pBlock := ptsToRat (ps.take (stop + 1))
    let hExt := hW1
    let tailExt := tailW1 ++ pBlock
    ∃ (analyse : DivAnalysis anySeededRule) (g : DivFrame anySeededRule 1 (hExt ++ tailExt))
      (idx : Fin g.stage.steps.length) (blkQ : List (Seg ℚ)) (hvQ : ValidBaseBlock blkQ),
      SmallDivTriggersBigTurn anySeededRule analyse 0 1 0 12 hExt tailExt .up specW1 .strict = true ∧
      analyse 1 (hExt ++ tailExt) = some g ∧
      classifyBlock blkQ (by intro h; have := hvQ.len_ge; simp [h] at this) = target ∧
      StepFromCoarsenedBlock g idx blkQ (by intro h; have := hvQ.len_ge; simp [h] at this) .firstSegment := by
  -- 展开前提与块属性
  obtain ⟨hvb, hcls, hnrev, hps_len, hstop_ge⟩ := hspec
  have hvI : ValidBaseBlock ((polyI ps).extract 0 stop) := validBaseBlock_of_bool hvb
  have hneI : (polyI ps).extract 0 stop ≠ [] := by intro h; have := hvI.len_ge; simp [h] at this
  have hneQ : ((polyI ps).extract 0 stop).map segIntToRat ≠ [] := by simp [hneI]
  -- 为简化索引与避免重复，下面直接从 `blkI` 构造 `blkQ` 并核验全部性质
  set blkI := (polyI ps).extract 0 stop
  set blkQ := blkI.map segIntToRat
  set pBlock := ptsToRat (ps.take (stop + 1))
  have hlen_blkI : blkI.length = stop := by
    have hplen : (polyI ps).length = ps.length - 1 := by
      have : ∀ n (l : List Int), (polyI.go n l).length = l.length - 1 := by
        intro n l
        induction l generalizing n with
        | nil => rfl
        | cons a rest ih =>
          cases rest with
          | nil => rfl
          | cons b tl => simp [polyI.go, ih]
      exact this 0 ps
    simp [blkI, hplen]; omega
  -- 1. 证明 `hvQ : ValidBaseBlock blkQ`
  have hvQ : ValidBaseBlock blkQ := by
    refine ⟨by simp [blkQ, hvI.len_ge], ?_, ?_, ?_, ?_⟩
    · intro n a b ha hb
      simp only [blkQ, List.getElem?_map, Option.map_eq_some_iff] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      exact hvI.alt ha' hb'
    · intro n a b ha hb
      simp only [blkQ, List.getElem?_map, Option.map_eq_some_iff] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      have heq := hvI.joined ha' hb'
      cases ha'd : a'.dir <;> cases hb'd : b'.dir <;>
        simp [segIntToRat, Seg.zigEnd, Seg.zigStart, ha'd, hb'd] at heq ⊢ <;>
        exact_mod_cast heq
    · intro s hs
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hs
      have hlt := hvI.strict a' ha'
      simpa [segIntToRat] using (Int.cast_lt (R := ℚ)).mpr hlt
    · obtain ⟨k, hk_le, hseed⟩ := hvI.seeded
      refine ⟨k, by simp [blkQ]; exact hk_le, ?_⟩
      unfold Center.CanSeedCenter at hseed ⊢
      have ha : blkI[k]? = some blkI[k] := List.getElem?_eq_getElem (by omega)
      have hb : blkI[k + 1]? = some blkI[k + 1] := List.getElem?_eq_getElem (by omega)
      have hc : blkI[k + 2]? = some blkI[k + 2] := List.getElem?_eq_getElem (by omega)
      rw [ha, hb, hc] at hseed
      simp only [blkQ, List.getElem?_map, ha, hb, hc, Option.map_some, decide_eq_true_eq] at hseed ⊢
      unfold Center.seedBounds at hseed ⊢
      simp only [segIntToRat]
      exact_mod_cast hseed
  -- 2. 证明 `blockHull` 与 `classifyBlock` 在 `Int → ℚ` 提升下完全保持
  have hcast_hull : (blockHull blkQ hneQ).lo = ((blockHull blkI hneI).lo : ℚ) ∧
      (blockHull blkQ hneQ).hi = ((blockHull blkI hneI).hi : ℚ) := by
    have hfold : ∀ (acc : Bar Int) (bs : List (Bar Int)),
        let fI := bs.foldl (fun x y => ⟨min x.lo y.lo, max x.hi y.hi,
          le_trans (min_le_left _ _) (le_trans x.ordered (le_max_left _ _))⟩) acc
        let fQ := (bs.map (fun b => (⟨(b.lo : ℚ), (b.hi : ℚ), by exact_mod_cast b.ordered⟩ : Bar ℚ))).foldl
          (fun x y => ⟨min x.lo y.lo, max x.hi y.hi,
            le_trans (min_le_left _ _) (le_trans x.ordered (le_max_left _ _))⟩)
          ⟨(acc.lo : ℚ), (acc.hi : ℚ), by exact_mod_cast acc.ordered⟩
        fQ.lo = (fI.lo : ℚ) ∧ fQ.hi = (fI.hi : ℚ) := by
      intro acc bs
      induction bs generalizing acc with
      | nil => exact ⟨rfl, rfl⟩
      | cons b rest ih =>
        have hstep := ih ⟨min acc.lo b.lo, max acc.hi b.hi,
          le_trans (min_le_left _ _) (le_trans acc.ordered (le_max_left _ _))⟩
        have hmin : min (acc.lo : ℚ) (b.lo : ℚ) = ((min acc.lo b.lo : Int) : ℚ) := by exact_mod_cast rfl
        have hmax : max (acc.hi : ℚ) (b.hi : ℚ) = ((max acc.hi b.hi : Int) : ℚ) := by exact_mod_cast rfl
        simpa [List.foldl, List.map, hmin, hmax] using hstep
    cases hb : blkI with
    | nil => exact False.elim (hneI hb)
    | cons a tail =>
      have hmap : (a :: tail).map segIntToRat = segIntToRat a :: tail.map segIntToRat := rfl
      have hmap_r : (tail.map segIntToRat).map Seg.range =
          (tail.map Seg.range).map (fun b => ⟨(b.lo : ℚ), (b.hi : ℚ), by exact_mod_cast b.ordered⟩) := by
        simp [List.map_map, Function.comp_def, segIntToRat]
      have hf := hfold a.range (tail.map Seg.range)
      simpa [blkQ, hb, blockHull, hullInterval, hmap, hmap_r, segIntToRat] using hf
  have hcast_start : blockStart blkQ hneQ = ((blockStart blkI hneI : Int) : ℚ) := by
    cases hb : blkI with
    | nil => exact False.elim (hneI hb)
    | cons a tail =>
      cases hd : a.dir <;> simp [blkQ, hb, blockStart, segIntToRat, Seg.zigStart, hd]
  have hcast_end : blockEnd blkQ hneQ = ((blockEnd blkI hneI : Int) : ℚ) := by
    have hgl : blkQ.getLast hneQ = segIntToRat (blkI.getLast hneI) := by
      simp [blkQ, List.getLast_map]
    unfold blockEnd
    rw [hgl]
    cases hd : (blkI.getLast hneI).dir <;> simp [segIntToRat, Seg.zigEnd, hd]
  have hcast_dir : (blkQ.head hneQ).dir = (blkI.head hneI).dir := by
    cases hb : blkI with
    | nil => exact False.elim (hneI hb)
    | cons a tail => simp [blkQ, hb, segIntToRat]
  have hclsQ : classifyBlock blkQ hneQ = classifyBlock blkI hneI := by
    unfold classifyBlock
    have hlenQ : blkQ.length = blkI.length := List.length_map _
    have hext : ∀ (a b c : Int), extLocOf (a : ℚ) (b : ℚ) (c : ℚ) = extLocOf a b c := by
      intro a b c
      unfold extLocOf
      by_cases h1 : a = c <;> by_cases h2 : b = c <;> simp [h1, h2]
    have hnr : ∀ (d : Dir) (a b : Int), netRelOf d (a : ℚ) (b : ℚ) = netRelOf d a b := by
      intro d a b
      unfold netRelOf
      by_cases h1 : a = b
      · simp [h1]
      · cases d <;> by_cases h2 : a < b <;> by_cases h3 : b < a <;> simp [h1, h2, h3]
    simp [hlenQ, hcast_dir, hcast_hull.1, hcast_hull.2, hcast_start, hcast_end, hext, hnr]
  -- 与 `target` 对齐
  have hpoly_take : ∀ (n : Nat) (l : List Int) (k : Nat),
      polyI.go n (l.take (k + 1)) = (polyI.go n l).take k := by
    intro n l k
    induction k generalizing n l with
    | zero => cases l with | nil => rfl | cons a rest => simp [polyI.go]
    | succ k ih =>
      cases l with
      | nil => rfl
      | cons a rest =>
        cases rest with
        | nil => simp [polyI.go]
        | cons b tl =>
          have hstep := ih (n + 1) (b :: tl)
          simp only [List.take_succ_cons] at hstep
          simp only [List.take_succ_cons, polyI.go, hstep]
  have hblkI_eq : blkI = polyI (ps.take (stop + 1)) := by
    simp [blkI, polyI, List.extract_eq_take_drop, hpoly_take 0 ps stop]
  have hclsI : classifyBlock blkI hneI = target := by
    have hne_t : polyI (ps.take (stop + 1)) ≠ [] := hblkI_eq ▸ hneI
    unfold classifyPoly? at hcls
    dsimp only at hcls
    split at hcls
    · rename_i hne'
      have h1 : classifyBlock (polyI (ps.take (stop + 1))) hne' = target := Option.some.inj hcls
      have htrans : ∀ (l1 l2 : List (Seg Int)) (h1 : l1 ≠ []) (h2 : l2 ≠ []),
          l1 = l2 → classifyBlock l1 h1 = classifyBlock l2 h2 := by
        intro l1 l2 h1 h2 h; subst h; rfl
      exact (htrans _ _ hneI hne' hblkI_eq).trans h1
    · rename_i hneg; exact False.elim (hneg hne_t)
  have hclsQ_target : classifyBlock blkQ hneQ = target := hclsQ.trans hclsI
  -- 3. 构造 `hExt ++ tailExt` 的坐标对齐的 `blkQ_shifted`（把 `source` 平移到 `17..17+stop`）
  let baseOff : Nat := fullW1.length  -- 17
  have hbaseOff : baseOff = 17 := rfl
  let shiftSeg : Seg ℚ → Seg ℚ := fun s =>
    ⟨s.dir, s.range, ⟨s.source.first + baseOff, s.source.last + baseOff, by have := s.source.ordered; omega⟩⟩
  let blkQ' := blkQ.map shiftSeg
  have hneQ' : blkQ' ≠ [] := by simp [blkQ', hneQ]
  -- 证明 `polyI (ps.take (stop + 1))` 的端点、极值与 `pBlock` 完全一致
  have hpoly_props : ∀ (n : Nat) (l : List Int) (hl : 2 ≤ l.length),
      let segs := polyI.go n l
      ∃ (hneS : segs ≠ []),
        (segs.head hneS).source.first = n ∧
        (segs.getLast hneS).source.last = n + (l.length - 1) ∧
        (segs.head hneS).zigStart = l[0]'(by omega) ∧
        (segs.getLast hneS).zigEnd = l[l.length - 1]'(by omega) ∧
        (∀ x ∈ l, (blockHull segs hneS).lo ≤ x ∧ x ≤ (blockHull segs hneS).hi) ∧
        ((blockHull segs hneS).lo ∈ l ∧ (blockHull segs hneS).hi ∈ l) := by
    intro n l hl
    induction l generalizing n with
    | nil => simp at hl
    | cons a rest ih =>
      cases rest with
      | nil => simp at hl
      | cons b tl =>
        cases tl with
        | nil =>
          refine ⟨by simp [polyI.go], ?_, ?_, ?_, ?_, ?_, ?_⟩
          · by_cases hab : a ≤ b <;> simp [polyI.go, hab, mkSegI]
          · by_cases hab : a ≤ b <;> simp [polyI.go, hab, mkSegI]
          · by_cases hab : a ≤ b
            · simp [polyI.go, hab, mkSegI, Seg.zigStart]
            · have hba : b ≤ a := by omega
              simp [polyI.go, hab, hba, mkSegI, Seg.zigStart]
          · by_cases hab : a ≤ b
            · simp [polyI.go, hab, mkSegI, Seg.zigEnd]
            · have hba : b ≤ a := by omega
              simp [polyI.go, hab, hba, mkSegI, Seg.zigEnd]
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · by_cases hab : a ≤ b
              · simp [polyI.go, hab, mkSegI, blockHull, hullInterval]
              · have hba : b ≤ a := by omega
                simp [polyI.go, hab, hba, mkSegI, blockHull, hullInterval]
            · by_cases hab : a ≤ b
              · simp [polyI.go, hab, mkSegI, blockHull, hullInterval]
              · have hba : b ≤ a := by omega
                simp [polyI.go, hab, hba, mkSegI, blockHull, hullInterval]
          · by_cases hab : a ≤ b
            · simp [polyI.go, hab, mkSegI, blockHull, hullInterval]
            · have hba : b ≤ a := by omega
              simp [polyI.go, hab, hba, mkSegI, blockHull, hullInterval]
        | cons c tl2 =>
          obtain ⟨hneT, hfT, hlT, hsT, heT, hmemT, hexT⟩ := ih (n + 1) (by simp)
          let s0 : Seg Int := if a ≤ b then mkSegI .up a b n else mkSegI .down b a n
          have hgo : polyI.go n (a :: b :: c :: tl2) = s0 :: polyI.go (n + 1) (b :: c :: tl2) := rfl
          have hne_all : polyI.go n (a :: b :: c :: tl2) ≠ [] := by simp [hgo]
          -- 计算 hull(s0 :: tail) 与 hull(tail) 的关系
          have hhull_cons : ∀ (x : Bar Int) (y : Bar Int) (ys : List (Bar Int)),
              (hullInterval x (y :: ys)).lo = min x.lo (hullInterval y ys).lo ∧
              (hullInterval x (y :: ys)).hi = max x.hi (hullInterval y ys).hi := by
            intro x y ys
            have hstep : ∀ (a1 a2 : Bar Int) (zs : List (Bar Int)),
                (zs.foldl (fun u v => ⟨min u.lo v.lo, max u.hi v.hi,
                  le_trans (min_le_left _ _) (le_trans u.ordered (le_max_left _ _))⟩)
                  ⟨min a1.lo a2.lo, max a1.hi a2.hi,
                    le_trans (min_le_left _ _) (le_trans a1.ordered (le_max_left _ _))⟩).lo =
                  min a1.lo (zs.foldl (fun u v => ⟨min u.lo v.lo, max u.hi v.hi,
                    le_trans (min_le_left _ _) (le_trans u.ordered (le_max_left _ _))⟩) a2).lo ∧
                (zs.foldl (fun u v => ⟨min u.lo v.lo, max u.hi v.hi,
                  le_trans (min_le_left _ _) (le_trans u.ordered (le_max_left _ _))⟩)
                  ⟨min a1.lo a2.lo, max a1.hi a2.hi,
                    le_trans (min_le_left _ _) (le_trans a1.ordered (le_max_left _ _))⟩).hi =
                  max a1.hi (zs.foldl (fun u v => ⟨min u.lo v.lo, max u.hi v.hi,
                    le_trans (min_le_left _ _) (le_trans u.ordered (le_max_left _ _))⟩) a2).hi := by
              intro a1 a2 zs
              induction zs generalizing a1 a2 with
              | nil => exact ⟨rfl, rfl⟩
              | cons z rest' ih' =>
                simp only [List.foldl_cons]
                have h1 := ih' a1 ⟨min a2.lo z.lo, max a2.hi z.hi,
                  le_trans (min_le_left _ _) (le_trans a2.ordered (le_max_left _ _))⟩
                have hlo : min (min a1.lo a2.lo) z.lo = min a1.lo (min a2.lo z.lo) := min_assoc _ _ _
                have hhi : max (max a1.hi a2.hi) z.hi = max a1.hi (max a2.hi z.hi) := max_assoc _ _ _
                simpa [hlo, hhi] using h1
            exact hstep x y ys
          cases htail : polyI.go (n + 1) (b :: c :: tl2) with
          | nil => exact False.elim (hneT htail)
          | cons t0 tRest =>
            have hhc := hhull_cons s0.range t0.range (tRest.map Seg.range)
            have hh_lo : (blockHull (polyI.go n (a :: b :: c :: tl2)) hne_all).lo =
                min s0.range.lo (blockHull (polyI.go (n + 1) (b :: c :: tl2)) hneT).lo := by
              simpa [hgo, htail, blockHull] using hhc.1
            have hh_hi : (blockHull (polyI.go n (a :: b :: c :: tl2)) hne_all).hi =
                max s0.range.hi (blockHull (polyI.go (n + 1) (b :: c :: tl2)) hneT).hi := by
              simpa [hgo, htail, blockHull] using hhc.2
            have hs0_ab : (s0.range.lo = a ∧ s0.range.hi = b) ∨ (s0.range.lo = b ∧ s0.range.hi = a) := by
              by_cases hab : a ≤ b
              · left; simp [s0, hab, mkSegI]
              · right; have hba : b ≤ a := by omega; simp [s0, hab, hba, mkSegI]
            refine ⟨hne_all, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · by_cases hab : a ≤ b <;> simp [hgo, s0, hab, mkSegI]
            · simp only [hgo, List.getLast_cons hneT, hlT, List.length_cons]; omega
            · by_cases hab : a ≤ b
              · simp [hgo, s0, hab, mkSegI, Seg.zigStart]
              · have hba : b ≤ a := by omega
                simp [hgo, s0, hab, hba, mkSegI, Seg.zigStart]
            · simpa [hgo, List.getLast_cons hneT] using heT
            · intro x hx
              rw [hh_lo, hh_hi]
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx'
              · rcases hs0_ab with ⟨hl0, hh0⟩ | ⟨hl0, hh0⟩
                · exact ⟨by rw [hl0]; exact min_le_left _ _, by rw [hh0]; exact le_max_left _ _⟩
                · have hba : b ≤ a := by rw [← hl0, ← hh0]; exact s0.range.ordered
                  exact ⟨le_trans (min_le_left _ _) (by rw [hl0]; exact hba), by rw [hh0]; exact le_max_left _ _⟩
              · have hm := hmemT x hx'
                exact ⟨le_trans (min_le_right _ _) hm.1, le_trans hm.2 (le_max_right _ _)⟩
            · rw [hh_lo, hh_hi]
              constructor
              · rcases min_choice s0.range.lo (blockHull (polyI.go (n + 1) (b :: c :: tl2)) hneT).lo with h | h
                · rw [h]; rcases hs0_ab with ⟨hl0, _⟩ | ⟨hl0, _⟩ <;> simp [hl0]
                · rw [h]; exact List.mem_cons_of_mem a hexT.1
              · rcases max_choice s0.range.hi (blockHull (polyI.go (n + 1) (b :: c :: tl2)) hneT).hi with h | h
                · rw [h]; rcases hs0_ab with ⟨_, hh0⟩ | ⟨_, hh0⟩ <;> simp [hh0]
                · rw [h]; exact List.mem_cons_of_mem a hexT.2
  -- 应用 `hpoly_props` 到 `ps.take (stop + 1)`
  have hlen_take : (ps.take (stop + 1)).length = stop + 1 := by simp; omega
  obtain ⟨hneP, hfirstP, hlastP, hstartP, hendP, hmemP, hexP⟩ :=
    hpoly_props 0 (ps.take (stop + 1)) (by omega)
  -- 由此构造 `uExt : Seg ℚ` = `BlockRule.coarsen blkQ' 0 blkQ'.length .firstSegment`
  -- 注：`blkQ'` 与 `blkQ` 有完全相同的 `dir`、`range`、`blockStart`、`blockEnd` 与 `classifyBlock`，仅 `source` 平移了 `baseOff = 17`！
  obtain ⟨uExt, huExt_coar, huExt_dir, huExt_range⟩ := coarsen_whole_eq_blockHull blkQ' hneQ' .firstSegment
  -- 算出 `uExt.source = ⟨baseOff, baseOff + stop, _⟩`
  have huExt_src : uExt.source = ⟨baseOff, baseOff + stop, by omega⟩ := by
    have hfold_join : ∀ (acc : Span) (ys : List (Seg ℚ)) (hne_y : ys ≠ []),
        (∀ y ∈ ys, acc.first ≤ y.source.first) →
        ∀ (k : Nat), (ys.getLast hne_y).source.last = k →
        (∀ y ∈ ys, y.source.last ≤ k) → acc.last ≤ k →
        (ys.foldl (fun src s => src.join s.source) acc).first = acc.first ∧
        (ys.foldl (fun src s => src.join s.source) acc).last = k := by
      intro acc ys hne_y hle_f k hlast_k hle_k hacc_k
      induction ys generalizing acc with
      | nil => exact False.elim (hne_y rfl)
      | cons y rest ih =>
        cases rest with
        | nil =>
          simp only [List.foldl_cons, List.foldl_nil, Span.join]
          have hf1 := hle_f y (List.mem_cons_self)
          have hl1 : y.source.last = k := by simpa using hlast_k
          exact ⟨min_eq_left hf1, by rw [hl1]; exact max_eq_right hacc_k⟩
        | cons y2 r2 =>
          simp only [List.foldl_cons]
          have hf1 := hle_f y (List.mem_cons_self)
          have hstep := ih (acc.join y.source) (by simp)
            (fun z hz => by
              simp only [Span.join, min_eq_left hf1]
              exact hle_f z (List.mem_cons_of_mem y hz))
            (by simpa using hlast_k)
            (fun z hz => hle_k z (List.mem_cons_of_mem y hz))
            (by
              simp only [Span.join]
              exact max_le hacc_k (hle_k y List.mem_cons_self))
          simpa [Span.join, min_eq_left hf1] using hstep
    -- 检查 `polyI.go` 第 `m` 段的 `source` 恰为 `⟨m, m + 1⟩`
    have hgo_src : ∀ (n : Nat) (l : List Int) (m : Nat) (hm : m < (polyI.go n l).length),
        ((polyI.go n l)[m]'hm).source = ⟨n + m, n + m + 1, by omega⟩ := by
      intro n l
      induction l generalizing n with
      | nil => intro m hm; simp [polyI.go] at hm
      | cons a rest ih =>
        cases rest with
        | nil => intro m hm; simp [polyI.go] at hm
        | cons b tl =>
          intro m hm
          cases m with
          | zero =>
            by_cases hab : a ≤ b
            · simp [polyI.go, hab, mkSegI]
            · have hba : b ≤ a := by omega
              simp [polyI.go, hab, hba, mkSegI]
          | succ m' =>
            have hm' : m' < (polyI.go (n + 1) (b :: tl)).length := by
              simpa [polyI.go] using hm
            have hrec := ih (n + 1) m' hm'
            simp only [polyI.go, List.getElem_cons_succ, hrec]
            congr 1 <;> omega
    have hblkQ'_src : ∀ (m : Nat) (hm : m < blkQ'.length),
        (blkQ'[m]'hm).source = ⟨baseOff + m, baseOff + m + 1, by omega⟩ := by
      intro m hm
      have hmI : m < blkI.length := by simpa [blkQ', blkQ] using hm
      have hmP : m < (polyI (ps.take (stop + 1))).length := hblkI_eq ▸ hmI
      have hget : blkI[m]'hmI = (polyI (ps.take (stop + 1)))[m]'hmP := by grind
      have hsrcP := hgo_src 0 (ps.take (stop + 1)) m hmP
      simp only [blkQ', blkQ, List.getElem_map, shiftSeg, segIntToRat, hget, polyI] at *
      rw [hsrcP]; dsimp
      congr 1 <;> omega
    cases hb' : blkQ' with
    | nil => exact False.elim (hneQ' hb')
    | cons a' tail' =>
      have hlen' : (a' :: tail').length = stop := by
        have : blkQ'.length = stop := by simp [blkQ', blkQ, hlen_blkI]
        rw [← hb', this]
      have hlen_tail' : tail'.length = stop - 1 := by simp at hlen'; omega
      have hne_tail' : tail' ≠ [] := by intro ht; rw [ht] at hlen_tail'; simp at hlen_tail'; omega
      have ha'_src : a'.source = ⟨baseOff, baseOff + 1, by omega⟩ := by
        have h0 := hblkQ'_src 0 (by rw [hb']; simp)
        simpa [hb'] using h0
      have htail_le_f : ∀ y ∈ tail', a'.source.first ≤ y.source.first := by
        intro y hy
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
        have hget := hblkQ'_src (m + 1) (by rw [hb']; simp; omega)
        have : tail'[m]'hm = blkQ'[m + 1]'(by rw [hb']; simp; omega) := by simp [hb']
        rw [this, hget, ha'_src]; dsimp; omega
      have htail_le_k : ∀ y ∈ tail', y.source.last ≤ baseOff + stop := by
        intro y hy
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
        have hget := hblkQ'_src (m + 1) (by rw [hb']; simp; omega)
        have : tail'[m]'hm = blkQ'[m + 1]'(by rw [hb']; simp; omega) := by simp [hb']
        rw [this, hget]; dsimp; omega
      have htail_last : (tail'.getLast hne_tail').source.last = baseOff + stop := by
        have hidx : tail'.length - 1 < tail'.length := by omega
        rw [List.getLast_eq_getElem hne_tail']
        have hget := hblkQ'_src (tail'.length) (by rw [hb']; simp)
        have hidx_eq : tail'.length - 1 + 1 = tail'.length := by omega
        have hget2 : tail'[tail'.length - 1]'hidx = blkQ'[tail'.length]'(by rw [hb']; simp) := by
          have : (a' :: tail')[tail'.length]'(by simp) = tail'[tail'.length - 1]'hidx := by
            cases htl : tail'.length with
            | zero => omega
            | succ k => simp
          simpa [hb'] using this.symm
        rw [hget2, hget]; dsimp; omega
      have hres := hfold_join a'.source tail' hne_tail' htail_le_f (baseOff + stop)
        htail_last htail_le_k (by rw [ha'_src]; dsimp; omega)
      -- 对比 `huExt_coar`
      unfold BlockRule.coarsen at huExt_coar
      have hlt0 : 0 < blkQ'.length ∧ blkQ'.length ≤ blkQ'.length := ⟨by rw [hb']; simp, le_refl _⟩
      have hex_self : blkQ'.extract 0 blkQ'.length = a' :: tail' := by
        simp [List.extract_eq_take_drop, hb']
      simp only [hlt0, and_self, ↓reduceIte, hex_self, Option.some.injEq] at huExt_coar
      rw [← huExt_coar]
      cases hspan : tail'.foldl (fun source s => source.join s.source) a'.source with
      | mk fst lst ord =>
        simp only [hspan] at hres
        have hf_eq : fst = baseOff := hres.1.trans (by rw [ha'_src])
        have hl_eq : lst = baseOff + stop := hres.2
        subst hf_eq; subst hl_eq; rfl
  -- 4. 构造附加了 `uExt` 的大级全历史帧 `g1_ext`
  let fullExt : List ℚ := hW1 ++ (tailW1 ++ pBlock)
  have hfullExt_eq : fullExt = fullW1 ++ pBlock := by simp [fullExt, fullW1, List.append_assoc]
  let steps1_ext : List (Seg ℚ) := steps1_fullW1 ++ [uExt]
  have hbounds_pBlock : DivGeometry.bounds? fullExt uExt.source = some (uExt.range.lo, uExt.range.hi) := by
    rw [huExt_src, huExt_range]
    have hhullQ'_eq : blockHull blkQ' hneQ' = blockHull blkQ hneQ := by
      cases hb : blkQ with
      | nil => exact False.elim (hneQ hb)
      | cons a tail =>
        have hmap : (a :: tail).map shiftSeg = shiftSeg a :: tail.map shiftSeg := rfl
        have hmr : (tail.map shiftSeg).map Seg.range = tail.map Seg.range := by
          simp [List.map_map, Function.comp_def, shiftSeg]
        simp [blkQ', hb, blockHull, hmap, hmr, shiftSeg]
    rw [hhullQ'_eq]
    unfold DivGeometry.bounds? DivGeometry.samples
    have hlen_ext : fullExt.length = baseOff + (stop + 1) := by
      rw [hfullExt_eq, List.length_append]
      have : pBlock.length = stop + 1 := by simp [pBlock, ptsToRat, hlen_take]
      rw [this]
    have hlt_last : ¬ (baseOff + stop ≥ fullExt.length) := by omega
    simp only [hlt_last, ↓reduceIte]
    have hex_pB : fullExt.extract baseOff (baseOff + stop + 1) = pBlock := by
      rw [hfullExt_eq, List.extract_eq_take_drop]
      have hdrop : (fullW1 ++ pBlock).drop baseOff = pBlock := by
        simp [baseOff]
      rw [hdrop]
      have hlen_pB : pBlock.length = stop + 1 := by simp [pBlock, ptsToRat, hlen_take]
      have hsub : baseOff + stop + 1 - baseOff = pBlock.length := by omega
      rw [hsub, List.take_length]
    rw [hex_pB]
    have hlo_eq : (blockHull blkQ hneQ).lo = ((blockHull (polyI (ps.take (stop + 1))) hneP).lo : ℚ) := by
      rw [hcast_hull.1]
      have htrans : ∀ (l1 l2 : List (Seg Int)) (h1 : l1 ≠ []) (h2 : l2 ≠ []),
          l1 = l2 → blockHull l1 h1 = blockHull l2 h2 := by intro l1 l2 h1 h2 h; subst h; rfl
      rw [htrans blkI (polyI (ps.take (stop + 1))) hneI hneP hblkI_eq]
    have hhi_eq : (blockHull blkQ hneQ).hi = ((blockHull (polyI (ps.take (stop + 1))) hneP).hi : ℚ) := by
      rw [hcast_hull.2]
      have htrans : ∀ (l1 l2 : List (Seg Int)) (h1 : l1 ≠ []) (h2 : l2 ≠ []),
          l1 = l2 → blockHull l1 h1 = blockHull l2 h2 := by intro l1 l2 h1 h2 h; subst h; rfl
      rw [htrans blkI (polyI (ps.take (stop + 1))) hneI hneP hblkI_eq]
    have hmin_eq : pBlock.min? = some (blockHull blkQ hneQ).lo := by
      rw [hlo_eq, List.min?_eq_some_iff]
      refine ⟨List.mem_map.mpr ⟨_, hexP.1, rfl⟩, ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact_mod_cast (hmemP x hx).1
    have hmax_eq : pBlock.max? = some (blockHull blkQ hneQ).hi := by
      rw [hhi_eq, List.max?_eq_some_iff]
      refine ⟨List.mem_map.mpr ⟨_, hexP.2, rfl⟩, ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact_mod_cast (hmemP x hx).2
    simp [hmin_eq, hmax_eq]
  -- 验证 `uExt` 真实起止价满足 `DirectedEndpoints`（用 `hnrev : target.netRel ≠ .reversed`）
  have hcomp_dir : coarseCompatibleDirected .firstSegment blkQ hneQ = true :=
    (coarseCompatibleDirected_iff_ne_reversed .firstSegment blkQ hneQ).mpr (hclsQ_target.symm ▸ hnrev)
  have huExt_start_eq : fullExt[uExt.source.first]? = some (blockStart blkQ hneQ) := by
    rw [huExt_src, hfullExt_eq, List.getElem?_append_right (le_refl _)]
    have h0 : baseOff - baseOff = 0 := Nat.sub_self _
    rw [h0]
    have h0_lt : 0 < (ps.take (stop + 1)).length := by omega
    simp only [pBlock, ptsToRat, List.getElem?_map, List.getElem?_eq_getElem h0_lt, Option.map_some,
      Option.some.injEq]
    rw [hcast_start]
    have htrans : ∀ (l1 l2 : List (Seg Int)) (h1 : l1 ≠ []) (h2 : l2 ≠ []),
        l1 = l2 → blockStart l1 h1 = blockStart l2 h2 := by intro l1 l2 h1 h2 h; subst h; rfl
    rw [htrans blkI (polyI (ps.take (stop + 1))) hneI hneP hblkI_eq]
    unfold blockStart
    rw [hstartP]
  have huExt_end_eq : fullExt[uExt.source.last]? = some (blockEnd blkQ hneQ) := by
    rw [huExt_src, hfullExt_eq, List.getElem?_append_right (by omega)]
    have hs_eq : baseOff + stop - baseOff = stop := by omega
    rw [hs_eq]
    have hs_lt : stop < (ps.take (stop + 1)).length := by omega
    simp only [pBlock, ptsToRat, List.getElem?_map, List.getElem?_eq_getElem hs_lt, Option.map_some,
      Option.some.injEq]
    rw [hcast_end]
    have htrans : ∀ (l1 l2 : List (Seg Int)) (h1 : l1 ≠ []) (h2 : l2 ≠ []),
        l1 = l2 → blockEnd l1 h1 = blockEnd l2 h2 := by intro l1 l2 h1 h2 h; subst h; rfl
    rw [htrans blkI (polyI (ps.take (stop + 1))) hneI hneP hblkI_eq]
    unfold blockEnd
    have he' : (polyI (ps.take (stop + 1))).getLast hneP |>.zigEnd = (ps.take (stop + 1))[stop]'hs_lt := by
      simpa [hlen_take] using hendP
    rw [he']
  have huExt_ep : Endpoints uExt := by
    have hse := start_end_in_blockHull hneQ
    have hdirQ' : uExt.dir = (blkQ.head hneQ).dir := by
      have : (blkQ'.head hneQ').dir = (blkQ.head hneQ).dir := by
        cases hb : blkQ with | nil => exact False.elim (hneQ hb) | cons a tl => simp [blkQ', hb, shiftSeg]
      exact huExt_dir.trans this
    have hrangeQ' : uExt.range = blockHull blkQ hneQ := by
      rw [huExt_range]
      cases hb : blkQ with
      | nil => exact False.elim (hneQ hb)
      | cons a tl =>
        have hmr : (tl.map shiftSeg).map Seg.range = tl.map Seg.range := by
          simp [List.map_map, Function.comp_def, shiftSeg]
        simp [blkQ', hb, blockHull, hmr, shiftSeg]
    refine ⟨blockStart blkQ hneQ, blockEnd blkQ hneQ,
      by rw [hrangeQ']; exact ⟨hse.1, hse.2.1⟩,
      by rw [hrangeQ']; exact ⟨hse.2.2.1, hse.2.2.2⟩, ?_⟩
    rw [hdirQ']
    unfold coarseCompatibleDirected CoarseDirPolicy.dirOf at hcomp_dir
    cases hd : (blkQ.head hneQ).dir <;> simpa [hd] using hcomp_dir
  -- 构造 `g1_ext` 与 `sub_ext`（将原有 `steps1_fullW1` 保留在下标 0..10，`uExt` 放在下标 11）
  have hprefix_obs : ∀ (w : Span), w.last < fullW1.length →
      DivGeometry.bounds? fullExt w = DivGeometry.bounds? fullW1 w := by
    intro w hw
    unfold DivGeometry.bounds? DivGeometry.samples
    have hw_ext : w.last < fullExt.length := by rw [hfullExt_eq, List.length_append]; omega
    simp only [show ¬ (w.last ≥ fullExt.length) by omega, show ¬ (w.last ≥ fullW1.length) by omega, ↓reduceIte]
    have hex_eq : fullExt.extract w.first (w.last + 1) = fullW1.extract w.first (w.last + 1) := by
      rw [hfullExt_eq, List.extract_eq_take_drop, List.extract_eq_take_drop]
      rw [List.drop_append_of_le_length (by have := w.ordered; omega)]
      rw [List.take_append_of_le_length (by simp [List.length_drop]; omega)]
    rw [hex_eq]
  have hprefix_get : ∀ (k : Nat), k < fullW1.length → fullExt[k]? = fullW1[k]? := by
    intro k hk; rw [hfullExt_eq, List.getElem?_append_left hk]
  -- 复用 `finA_W1` / `finB_W1` 到 `steps1_ext`（长度 12）
  have hex_steps1 : ∀ a b, b ≤ steps1_fullW1.length →
      steps1_ext.extract a b = steps1_fullW1.extract a b := by
    intro a b hb
    simp only [steps1_ext, List.extract_eq_take_drop]
    by_cases ha : a ≤ steps1_fullW1.length
    · rw [List.drop_append_of_le_length ha, List.take_append_of_le_length (by simp [List.length_drop]; omega)]
    · have h0 : b - a = 0 := by omega
      simp [h0]
  have hseed_steps1 : ∀ k, k + 3 ≤ steps1_fullW1.length →
      Center.CanSeedCenter steps1_ext k = Center.CanSeedCenter steps1_fullW1 k := by
    intro k hk
    unfold Center.CanSeedCenter
    simp only [steps1_ext, List.getElem?_append_left (by omega : k < steps1_fullW1.length),
      List.getElem?_append_left (by omega : k + 1 < steps1_fullW1.length),
      List.getElem?_append_left (by omega : k + 2 < steps1_fullW1.length)]
  let finA_ext : Finished steps1_ext :=
    ⟨0, 8, by simp [steps1_ext, steps1_fullW1, steps1_hW1], [zA_W1, zB_W1],
      by intro z hz; have hi := finA_W1.inside z hz
         refine ⟨hi.1, hi.2.1, ?_⟩
         rw [hex_steps1 _ _ (by have := hi.2.1; simp [steps1_fullW1, steps1_hW1] at this ⊢; omega)]
         exact hi.2.2,
      finA_W1.ordered,
      by intro i hi hge hle hseed
         rw [hseed_steps1 i (by simp [steps1_fullW1, steps1_hW1]; omega)] at hseed
         exact finA_W1.accounted i hi hge hle hseed⟩
  let finB_ext : Finished steps1_ext :=
    ⟨8, 11, by simp [steps1_ext, steps1_fullW1, steps1_hW1], [zC_W1],
      by intro z hz; have hi := finB_W1.inside z hz
         refine ⟨hi.1, hi.2.1, ?_⟩
         rw [hex_steps1 _ _ (by have := hi.2.1; simp [steps1_fullW1, steps1_hW1] at this ⊢; omega)]
         exact hi.2.2,
      finB_W1.ordered,
      by intro i hi hge hle hseed
         rw [hseed_steps1 i (by simp [steps1_fullW1, steps1_hW1]; omega)] at hseed
         exact finB_W1.accounted i hi hge hle hseed⟩
  let ledger1_ext : StageLedger anySeededRule 1 steps1_ext [0, 8, 11] :=
    ⟨by simp [steps1_ext, steps1_fullW1, steps1_hW1],
     fun i =>
       if hi : i.val < steps1_fullW1.length then
         have hget : steps1_ext[i.val] = steps1_fullW1[i.val]'hi := by
           simp [steps1_ext, List.getElem_append_left hi]
         hget ▸ ledger1_fullW1.price ⟨i.val, hi⟩
       else
         have hget : steps1_ext[i.val] = uExt := by
           have heq : i.val = steps1_fullW1.length := by
             have := i.isLt; simp [steps1_ext] at this; omega
           simp [steps1_ext, heq]
         hget ▸ huExt_ep,
     by intro p hp
        simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.zipIdx_cons,
          List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [anySeededRule, Option.isSome_ite, decide_eq_true_eq]
          refine ⟨by decide, by simp [steps1_ext, steps1_fullW1, steps1_hW1], ?_⟩
          refine List.any_eq_true.mpr ⟨0, by decide, ?_⟩
          rw [hseed_steps1 0 (by decide)]; decide
        · simp only [anySeededRule, Option.isSome_ite, decide_eq_true_eq]
          refine ⟨by decide, by simp [steps1_ext, steps1_fullW1, steps1_hW1], ?_⟩
          refine List.any_eq_true.mpr ⟨0, by decide, ?_⟩
          rw [hseed_steps1 8 (by decide)]; decide,
     [finA_ext, finB_ext], rfl,
     [zA_W1, zB_W1, zC_W1], ledger1_fullW1.chronological,
     by intro z hz
        have ha := ledger1_fullW1.actual z hz
        refine ⟨by simp [steps1_ext]; omega, ?_⟩
        rw [hex_steps1 _ _ ha.1]; exact ha.2,
     ledger1_fullW1.respectsCuts,
     by intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact ledger1_fullW1.accounts finA_W1 (by simp [ledger1_fullW1])
        · exact ledger1_fullW1.accounts finB_W1 (by simp [ledger1_fullW1]),
     0, by simp⟩
  let frame1_ext : DivFrame anySeededRule 1 fullExt :=
    ⟨⟨1, anySeededRule, steps1_ext, [0, 8, 11], ledger1_ext,
        fun i => steps1_ext[i]?.map Seg.dir, fun h => by simp at h⟩,
     rfl, rfl,
     fun i => by
       by_cases hi : i.val < steps1_fullW1.length
       · have hget : steps1_ext[i.val] = steps1_fullW1[i.val]'hi := by
           simp [steps1_ext, List.getElem_append_left hi]
         have hobs0 := frame1_fullW1.observed ⟨i.val, hi⟩
         have hlt_w : (steps1_fullW1[i.val]'hi).source.last < fullW1.length := hobs0.1
         have hlt_f : (steps1_fullW1[i.val]'hi).source.first < fullW1.length :=
           lt_of_le_of_lt (steps1_fullW1[i.val]'hi).source.ordered hlt_w
         have hep_e : (ledger1_ext.price i).entry = (ledger1_fullW1.price ⟨i.val, hi⟩).entry := by
           simp only [ledger1_ext, hi, ↓reduceDIte]
           cases hget; rfl
         have hep_x : (ledger1_ext.price i).exit = (ledger1_fullW1.price ⟨i.val, hi⟩).exit := by
           simp only [ledger1_ext, hi, ↓reduceDIte]
           cases hget; rfl
         refine ⟨?_, ?_, ?_, ?_⟩
         · change (steps1_ext[i.val]).source.last < fullExt.length
           rw [hget, hfullExt_eq, List.length_append]; omega
         · change DivGeometry.bounds? fullExt (steps1_ext[i.val]).source =
             some ((steps1_ext[i.val]).range.lo, (steps1_ext[i.val]).range.hi)
           rw [hget, hprefix_obs _ hlt_w]; exact hobs0.2.1
         · change fullExt[(steps1_ext[i.val]).source.first]? = some (ledger1_ext.price i).entry
           rw [hget, hprefix_get _ hlt_f, hep_e]; exact hobs0.2.2.1
         · change fullExt[(steps1_ext[i.val]).source.last]? = some (ledger1_ext.price i).exit
           rw [hget, hprefix_get _ hlt_w, hep_x]; exact hobs0.2.2.2
       · have hget : steps1_ext[i.val] = uExt := by
           have heq : i.val = steps1_fullW1.length := by
             have := i.isLt; simp [steps1_ext] at this; omega
           simp [steps1_ext, heq]
         have hep_e : (ledger1_ext.price i).entry = huExt_ep.entry := by
           simp only [ledger1_ext, hi, ↓reduceDIte]
           cases hget; rfl
         have hep_x : (ledger1_ext.price i).exit = huExt_ep.exit := by
           simp only [ledger1_ext, hi, ↓reduceDIte]
           cases hget; rfl
         refine ⟨?_, ?_, ?_, ?_⟩
         · change (steps1_ext[i.val]).source.last < fullExt.length
           rw [hget, huExt_src, hfullExt_eq, List.length_append]
           have : pBlock.length = stop + 1 := by simp [pBlock, ptsToRat, hlen_take]
           rw [this]; dsimp; omega
         · change DivGeometry.bounds? fullExt (steps1_ext[i.val]).source =
             some ((steps1_ext[i.val]).range.lo, (steps1_ext[i.val]).range.hi)
           rw [hget]; exact hbounds_pBlock
         · change fullExt[(steps1_ext[i.val]).source.first]? = some (ledger1_ext.price i).entry
           rw [hget, hep_e]; exact huExt_start_eq
         · change fullExt[(steps1_ext[i.val]).source.last]? = some (ledger1_ext.price i).exit
           rw [hget, hep_x]; exact huExt_end_eq,
     by
       rw [List.pairwise_append]
       refine ⟨frame1_fullW1.chronological, by simp, ?_⟩
       intro a ha b hb
       simp only [List.mem_singleton] at hb; subst hb
       rw [huExt_src]; dsimp
       obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ha
       have := (frame1_fullW1.observed ⟨m, hm⟩).1
       omega,
     none, by intro j hj; simp at hj⟩
  -- 复用 `frame0_fullW1` 到 `fullExt`（所有段坐标 < 17）
  let frame0_ext : DivFrame anySeededRule 0 fullExt :=
    ⟨frame0_fullW1.stage, rfl, rfl,
     fun i => by
       have hobs0 := frame0_fullW1.observed i
       have hlt_w : frame0_fullW1.stage.steps[i.val].source.last < fullW1.length := hobs0.1
       have hlt_f : frame0_fullW1.stage.steps[i.val].source.first < fullW1.length :=
         lt_of_le_of_lt frame0_fullW1.stage.steps[i.val].source.ordered hlt_w
       refine ⟨by rw [hfullExt_eq, List.length_append]; omega,
         by rw [hprefix_obs _ hlt_w]; exact hobs0.2.1,
         by rw [hprefix_get _ hlt_f]; exact hobs0.2.2.1,
         by rw [hprefix_get _ hlt_w]; exact hobs0.2.2.2⟩,
     frame0_fullW1.chronological, none, by intro j hj; simp at hj⟩
  let analyseExt : DivAnalysis anySeededRule := fun depth h =>
    if h0 : depth = 0 ∧ h = hW1 then some (h0.1 ▸ h0.2 ▸ frame0_hW1)
    else if h0f : depth = 0 ∧ h = fullExt then some (h0f.1 ▸ h0f.2 ▸ frame0_ext)
    else if h1f : depth = 1 ∧ h = fullExt then some (h1f.1 ▸ h1f.2 ▸ frame1_ext)
    else none
  have hlen_fullExt_ne : fullExt ≠ hW1 := by
    intro heq
    have := congrArg List.length heq
    rw [hfullExt_eq, List.length_append] at this
    have : hW1.length = 13 := rfl
    have : fullW1.length = 17 := rfl
    omega
  have ha0_h : analyseExt 0 hW1 = some frame0_hW1 := by simp [analyseExt]
  have ha0_f : analyseExt 0 fullExt = some frame0_ext := by
    simp [analyseExt, hlen_fullExt_ne]
  have ha1_f : analyseExt 1 fullExt = some frame1_ext := by
    simp [analyseExt]
  -- 证明 `SmallDivTriggersBigTurn = true`
  have hsd : SmallDivTriggersBigTurn anySeededRule analyseExt 0 1 0 12 hW1 (tailW1 ++ pBlock) .up specW1 .strict = true := by
    unfold SmallDivTriggersBigTurn
    have hdiv0 : DivConfirmed anySeededRule analyseExt 0 0 hW1 ((tailW1 ++ pBlock).take 1) .up specW1 .strict = true := by
      have ht1 : (tailW1 ++ pBlock).take 1 = tailW1.take 1 := by rfl
      rw [ht1]
      have hW1_div : DivConfirmed anySeededRule analyseW1 0 0 hW1 (tailW1.take 1) .up specW1 .strict = true := by
        decide +kernel
      have hsame0 : analyseExt 0 hW1 = analyseW1 0 hW1 := by simp [analyseExt, analyseW1]
      unfold DivConfirmed DivCrossedCore DivGeometry.confirmedBy DivOnline TrendDiv ConsolDiv at hW1_div ⊢
      rw [hsame0]
      exact hW1_div
    have hany_div : (List.range (tailW1 ++ pBlock).length).any (fun n =>
        DivConfirmed anySeededRule analyseExt 0 0 hW1 ((tailW1 ++ pBlock).take (n + 1)) .up specW1 .strict) = true :=
      List.any_eq_true.mpr ⟨0, by simp [tailW1], hdiv0⟩
    have hold : DivGeometry.oldTrend? frame1_ext.stage .up 12 = some ⟨0, 12, by decide⟩ := by
      have hW1_old : DivGeometry.oldTrend? frame1_fullW1.stage .up 12 = some ⟨0, 12, by decide⟩ := by
        decide +kernel
      unfold DivGeometry.oldTrend? at hW1_old ⊢
      have hca : classifyTrend finA_ext = classifyTrend finA_W1 := rfl
      have hcb : classifyTrend finB_ext = classifyTrend finB_W1 := rfl
      have hget0 : steps1_ext[0]? = steps1_fullW1[0]? := by
        simp [steps1_ext, steps1_fullW1, steps1_hW1]
      have hget7 : steps1_ext[7]? = steps1_fullW1[7]? := by
        simp [steps1_ext, steps1_fullW1, steps1_hW1]
      simpa [frame1_ext, frame1_fullW1, ledger1_ext, ledger1_fullW1, hca, hcb, hget0, hget7] using hW1_old
    have hsub : DivGeometry.subBreak frame0_ext.stage ⟨0, 12, by decide⟩ (hW1.length - 1) .down true = true := by
      change DivGeometry.subBreak frame0_fullW1.stage ⟨0, 12, by decide⟩ (hW1.length - 1) .down true = true
      decide +kernel
    change (decide (0 < 1) && decide (hW1.length - 1 ≤ 12) &&
      (List.range (tailW1 ++ pBlock).length).any (fun n =>
        DivConfirmed anySeededRule analyseExt 0 0 hW1 ((tailW1 ++ pBlock).take (n + 1)) .up specW1 .strict) &&
      match analyseExt 1 fullExt, analyseExt 0 fullExt with
      | some g, some sub =>
        (DivGeometry.oldTrend? g.stage .up 12).any (fun span =>
          decide (span.first ≤ specW1.window.later.first) &&
          DivGeometry.subBreak sub.stage span (hW1.length - 1) Dir.up.flip true)
      | _, _ => false) = true
    rw [hany_div, ha1_f, ha0_f, hold]
    simp [hsub, hW1, specW1, Dir.flip]
  -- 5. 证明 `blkQ'` 满足 `ValidBaseBlock`、分类仍为 `target`，且与 `frame1_ext` 的第 11 段构成 `StepFromCoarsenedBlock`
  have hvQ' : ValidBaseBlock blkQ' := by
    refine ⟨by simp [blkQ', hvQ.len_ge], ?_, ?_, ?_, ?_⟩
    · intro n a b ha hb
      simp only [blkQ', List.getElem?_map, Option.map_eq_some_iff] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
      exact hvQ.alt ha' hb'
    · intro n a b ha hb
      simp only [blkQ', List.getElem?_map, Option.map_eq_some_iff] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
      have heq := hvQ.joined ha' hb'
      cases ha'd : a'.dir <;> cases hb'd : b'.dir <;>
        simpa [shiftSeg, Seg.zigEnd, Seg.zigStart, ha'd, hb'd] using heq
    · intro s hs
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hs
      exact hvQ.strict a' ha'
    · obtain ⟨k, hk_le, hseed⟩ := hvQ.seeded
      refine ⟨k, by simp [blkQ']; exact hk_le, ?_⟩
      unfold Center.CanSeedCenter at hseed ⊢
      have ha : blkQ[k]? = some blkQ[k] := List.getElem?_eq_getElem (by omega)
      have hb : blkQ[k + 1]? = some blkQ[k + 1] := List.getElem?_eq_getElem (by omega)
      have hc : blkQ[k + 2]? = some blkQ[k + 2] := List.getElem?_eq_getElem (by omega)
      rw [ha, hb, hc] at hseed
      simpa [blkQ', List.getElem?_map, ha, hb, hc, Center.seedBounds, shiftSeg] using hseed
  have hstartQ' : blockStart blkQ' hneQ' = blockStart blkQ hneQ := by
    cases hb : blkQ with
    | nil => exact False.elim (hneQ hb)
    | cons a tl => cases hd : a.dir <;> simp [blkQ', hb, blockStart, shiftSeg, Seg.zigStart, hd]
  have hendQ' : blockEnd blkQ' hneQ' = blockEnd blkQ hneQ := by
    have hgl : blkQ'.getLast hneQ' = shiftSeg (blkQ.getLast hneQ) := by simp [blkQ', List.getLast_map]
    unfold blockEnd; rw [hgl]
    cases hd : (blkQ.getLast hneQ).dir <;> simp [shiftSeg, Seg.zigEnd, hd]
  have hhullQ' : blockHull blkQ' hneQ' = blockHull blkQ hneQ := by
    cases hb : blkQ with
    | nil => exact False.elim (hneQ hb)
    | cons a tl =>
      have hmr : (tl.map shiftSeg).map Seg.range = tl.map Seg.range := by
        simp [List.map_map, Function.comp_def, shiftSeg]
      simp [blkQ', hb, blockHull, hmr, shiftSeg]
  have hdirQ' : (blkQ'.head hneQ').dir = (blkQ.head hneQ).dir := by
    cases hb : blkQ with
    | nil => exact False.elim (hneQ hb)
    | cons a tl => simp [blkQ', hb, shiftSeg]
  have hclsQ' : classifyBlock blkQ' hneQ' = target := by
    have hlenQ' : blkQ'.length = blkQ.length := List.length_map _
    have hsame : classifyBlock blkQ' hneQ' = classifyBlock blkQ hneQ := by
      unfold classifyBlock
      rw [hlenQ', hdirQ', hhullQ', hstartQ', hendQ']
    exact hsame.trans hclsQ_target
  let idx : Fin frame1_ext.stage.steps.length := ⟨steps1_fullW1.length, by simp [frame1_ext, steps1_ext]⟩
  have hstep_get : frame1_ext.stage.steps[idx.val] = uExt := by
    simp [frame1_ext, steps1_ext, idx]
  have hstep : StepFromCoarsenedBlock frame1_ext idx blkQ' hneQ' .firstSegment :=
    ⟨by rw [hstep_get]; exact huExt_coar,
     by rw [hstep_get, hstartQ']; exact huExt_start_eq,
     by rw [hstep_get, hendQ']; exact huExt_end_eq⟩
  exact ⟨analyseExt, frame1_ext, idx, blkQ', hvQ', hsd, ha1_f, hclsQ', hstep⟩

/-- 全部 18 种非逆向可行类的共享规格均满足 `nonreversed_18_cooccurs_smallDiv_by_append` 前提。 -/
def nonreversed18Specs : List (BlockClass × List Int × Nat) :=
  shared24Specs.filter (fun e => e.1.netRel != .reversed)

theorem nonreversed18_specs_valid :
    nonreversed18Specs.length = 18 ∧
    (allBlockClasses.filter (fun c => IsPossibleClass c && (c.netRel != .reversed))).all
      (fun c => nonreversed18Specs.any (fun e => e.1 == c)) = true ∧
    nonreversed18Specs.all (fun e =>
      validBaseBlockBool ((polyI e.2.1).extract 0 e.2.2) &&
      (classifyPoly? (e.2.1.take (e.2.2 + 1)) == some e.1) &&
      (e.1.netRel != .reversed) &&
      decide (e.2.1.length ≥ e.2.2 + 1) && decide (e.2.2 ≥ 3)) = true := by
  decide +kernel

/-- C.2 相交总定理：24 种可行类中的全部 18 种非逆向类（标准 2 类 + 非标准奇数非逆向 8 类 + 偶数非逆向 8 类）均与 `SmallDivTriggersBigTurn = true` 相交（每类既可与 `SmallDivTriggersBigTurn = true` 共现，亦可与 `SmallDivTriggersBigTurn = false` 共现）。 -/
theorem all_18_nonreversed_intersect_smallDiv (c : BlockClass)
    (hc : IsPossibleClass c = true) (hnrev : c.netRel ≠ .reversed) :
    (∃ (analyse : DivAnalysis anySeededRule) (h tail : List ℚ)
       (g : DivFrame anySeededRule 1 (h ++ tail)) (idx : Fin g.stage.steps.length)
       (blkQ : List (Seg ℚ)) (hvQ : ValidBaseBlock blkQ),
       SmallDivTriggersBigTurn anySeededRule analyse 0 1 0 12 h tail .up specW1 .strict = true ∧
       analyse 1 (h ++ tail) = some g ∧
       classifyBlock blkQ (by intro he; have := hvQ.len_ge; simp [he] at this) = c ∧
       StepFromCoarsenedBlock g idx blkQ (by intro he; have := hvQ.len_ge; simp [he] at this) .firstSegment) ∧
    (∃ (analyse : DivAnalysis anySeededRule) (h : List ℚ)
       (blkQ : List (Seg ℚ)) (hvQ : ValidBaseBlock blkQ),
       SmallDivTriggersBigTurn anySeededRule analyse 0 1 0 12 h [] .up specW1 .strict = false ∧
       classifyBlock blkQ (by intro he; have := hvQ.len_ge; simp [he] at this) = c) := by
  have hflt : (fun x : BlockClass => IsPossibleClass x && (x.netRel != .reversed)) c = true := by
    simp [hc, hnrev]
  have hmem : c ∈ allBlockClasses.filter (fun x => IsPossibleClass x && (x.netRel != .reversed)) :=
    List.mem_filter.mpr ⟨mem_allBlockClasses c, hflt⟩
  have hany := List.all_eq_true.mp nonreversed18_specs_valid.2.1 c hmem
  obtain ⟨e, he_mem, he_eq⟩ := List.any_eq_true.mp hany
  have hc_eq : e.1 = c := beq_iff_eq.mp he_eq
  have hchk := List.all_eq_true.mp nonreversed18_specs_valid.2.2 e he_mem
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hvb, hcls⟩, hnr⟩, hlen⟩, hge3⟩ := hchk
  obtain ⟨analyse, g, idx, blkQ, hvQ, hsd, hag, hcb, hst⟩ :=
    nonreversed_18_cooccurs_smallDiv_by_append e.2.1 e.2.2 e.1 ⟨hvb, hcls, hnr, hlen, hge3⟩
  refine ⟨⟨analyse, hW1, tailW1 ++ ptsToRat (e.2.1.take (e.2.2 + 1)), g, idx, blkQ, hvQ, hsd, hag,
            hcb.trans hc_eq, hst⟩,
          ⟨analyse, hW1, blkQ, hvQ, (smallDiv_and_reverseThird_false_of_empty_tail _ _ _ _ _ _ _ _ _ _).1,
            hcb.trans hc_eq⟩⟩

/-- C.2 非包含见证：`SmallDivTriggersBigTurn = true` 可在全部段均为纯端点极值段（`entry = zigStart ∧ exit = zigEnd`，不含任何极值不在两端块）的场景下成立，故小转大并不要求存在非标准块。 -/
theorem wit_C2_smallDiv_all_standard_endpoints :
    SmallDivTriggersBigTurn anySeededRule analyseW1 0 1 0 12 hW1 tailW1 .up specW1 .strict = true ∧
    (∀ i : Fin frame1_fullW1.stage.steps.length,
      let s := frame1_fullW1.stage.steps[i.val]
      let ep := frame1_fullW1.stage.ledger.price i
      ep.entry = s.zigStart ∧ ep.exit = s.zigEnd) ∧
    (∀ i : Fin frame0_fullW1.stage.steps.length,
      let s := frame0_fullW1.stage.steps[i.val]
      let ep := frame0_fullW1.stage.ledger.price i
      ep.entry = s.zigStart ∧ ep.exit = s.zigEnd) := by
  refine ⟨wit_C3_smallDiv_not_implies_reverseThird.1, ?_, ?_⟩
  · intro i
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
    | ⟨7, _⟩ => decide +revert
    | ⟨8, _⟩ => decide +revert
    | ⟨9, _⟩ => decide +revert
    | ⟨10, _⟩ => decide +revert
  · intro i
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert

end ConcreteWitnesses

end ChanExplore.SmallToLarge

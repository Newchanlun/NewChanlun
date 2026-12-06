import ChanExplore.SegLandMain
import ChanExplore.SegMin
import ChanExplore.RawMain
import ChanExplore.Stability

namespace FM33.SegLand.Relations

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33 (elem links follows geometry liftL scanMain T1 segmentBreak_append)
open FM33.Absorb (Cut Row Win sizes openRow splice?)
open FM33.Absorb.B (sweep edit reduceB shift rowAt segmentOfPens_endedBy)
open FM33.Combo.Variants (sweep1 edit1 reduceB1)
open FM33.Step4 (rawSlice segmentOfPens_spec)
open FM33.Step5 (observeTieL breakTieL markTieL observeTieBase breakTieBase markTieBase
  sweep1Strict edit1Strict reduceB1Strict)
open FM33.SegMin (scanTieL observeTieL_noGap_eq_scanTieL traceSegMin runSegMin)
open FM33.SegLand (cutAtLand atTimeLand winnerLand walkLandWith walkLand
  traceSegLand runSegLand traceSegLandStrict runSegLandStrict traceSegLandSweep runSegLandSweep
  scanLand landIdx landIdx_spec observeTieBase_noGap_eq_scanLand observeTieBase_kind)
open FM33.SegLand.Main (rawSegmentOfRowLand segLandTrace)
open FM33.Table2474 (SegRow projSegs projRows runC1)

universe u
variable {P : Type u} [LinearOrder P]

/-!
# 定稿候选 `SegLand` 的精确关系定理与一致域定理（全部 `P : Type u`）

本模块包含三组核心定理：
1. **A 项（并列输入关系）**：精确刻画 `SegLand`（`V12b`）、`SegMin`（`V12a`）与主干现行
   在第一种情况扫描与起价并列输入上的三角关系；
2. **B 项（确认笔并入包含谓词与备选变体一致域）**：确认 `sweep1` 与主干特征序列包含
   使用同一闭包含谓词 `Bar.contains`，并给出「严格包含」与「递归包含」两备选的一致域定理；
3. **C 项（相对主干现行的一致域）**：任意宇宙 `P : Type u` 下，不触发四项被逼成因时
   `segLandTrace pens start = segmentTrace .main pens start`。
-/

/-! ## 一、A 项：`SegLand`、`SegMin` 与主干现行在并列输入上的精确关系 -/

/-- 单步比较引理：当 `L` 相对 `base` 未落向 `d.flip` 侧（即 `advances d.flip base L = false`）时，
突破 `base` 必然突破 `L`。 -/
theorem adv_flip_base_implies_L (d : Dir) (base L e : P)
    (hL : advances d.flip base L = false)
    (he : advances d.flip base e = true) :
    advances d.flip L e = true := by
  cases d <;> simp [advances, Dir.flip] at hL he ⊢ <;> grind

/-- `liftL` 保持 `advances d.flip base L = false`。 -/
theorem liftL_preserves_base_le (d : Dir) (base L e : P)
    (hL : advances d.flip base L = false) :
    advances d.flip base (liftL d L e) = false := by
  cases d <;> simp [advances, Dir.flip, liftL] at hL ⊢ <;> grind

/-- 无 `advances d.flip L e` 时 `liftL d L e = e`。 -/
theorem liftL_eq_self_of_not_adv_flip (d : Dir) (L e : P)
    (h : advances d.flip L e = false) :
    liftL d L e = e := by
  cases d <;> simp [advances, Dir.flip, liftL] at h ⊢ <;> grind

/-- 单步三角强弱关系：在 `advances d.flip base L = false` 下，对任意反向笔 `p`，
主干确认条件 ⟹ `SegLand` 确认条件 ⟹ `SegMin` 确认条件。 -/
theorem step_confirm_strength (d : Dir) (tip base L : P) (p : Pen P)
    (hL : advances d.flip base L = false) :
    let e := p.stop.pivot.extreme
    (advances d.flip base e = true →
      (p.start.pivot.extreme ≠ tip ∧ advances d.flip L e = true) ∨
      (p.start.pivot.extreme = tip ∧ advances d.flip base e = true)) ∧
    (((p.start.pivot.extreme ≠ tip ∧ advances d.flip L e = true) ∨
      (p.start.pivot.extreme = tip ∧ advances d.flip base e = true)) →
      advances d.flip L e = true) := by
  refine ⟨?_, ?_⟩
  · intro hb
    by_cases ht : p.start.pivot.extreme = tip
    · exact Or.inr ⟨ht, hb⟩
    · exact Or.inl ⟨ht, adv_flip_base_implies_L d base L _ hL hb⟩
  · intro h
    rcases h with ⟨_, hl⟩ | ⟨_, hb⟩
    · exact hl
    · exact adv_flip_base_implies_L d base L _ hL hb

/-- 沿第一种扫描，不存在起价与 `tip` 并列的反向笔落入 `(base, L)` 间隙
（即破当前合并远端 `L` 却未破原始首笔远端 `base`）。 -/
def NoTieInGap (d : Dir) (tip base : P) : P → List (Pen P) → Prop
  | _, [] => True
  | L, p :: ps =>
    let e := p.stop.pivot.extreme
    if advances d tip e then True
    else if p.dir ≠ d then
      ¬ (p.start.pivot.extreme = tip ∧ advances d.flip L e = true ∧ advances d.flip base e = false) ∧
      (if advances d.flip L e then True else NoTieInGap d tip base (liftL d L e) ps)
    else NoTieInGap d tip base L ps

/-- 沿第一种扫描，不存在起价不与 `tip` 并列的反向笔落入 `(base, L)` 间隙
（即破当前合并远端 `L` 却未破原始首笔远端 `base`）。 -/
def NoNonTieInGap (d : Dir) (tip base : P) : P → List (Pen P) → Prop
  | _, [] => True
  | L, p :: ps =>
    let e := p.stop.pivot.extreme
    if advances d tip e then True
    else if p.dir ≠ d then
      ¬ (p.start.pivot.extreme ≠ tip ∧ advances d.flip L e = true ∧ advances d.flip base e = false) ∧
      (if advances d.flip base e then True else NoNonTieInGap d tip base (liftL d L e) ps)
    else NoNonTieInGap d tip base L ps

/-- 纯并列输入条件：后续所有反向笔起价均与转折点 `tip` 并列。 -/
def AllRevStartAtTip (d : Dir) (tip : P) (xs : List (Pen P)) : Prop :=
  ∀ p ∈ xs, p.dir ≠ d → p.start.pivot.extreme = tip

theorem allRevStartAtTip_implies_noNonTieInGap (d : Dir) (tip base L : P) (xs : List (Pen P))
    (h : AllRevStartAtTip d tip xs) :
    NoNonTieInGap d tip base L xs := by
  induction xs generalizing L with
  | nil => trivial
  | cons p ps ih =>
    simp only [NoNonTieInGap]
    by_cases hab : advances d tip p.stop.pivot.extreme = true
    · simp [hab]
    · have habF := Bool.eq_false_iff.mpr hab
      simp only [habF, Bool.false_eq_true, ite_false]
      by_cases hrev : p.dir ≠ d
      · simp only [eq_true hrev, ite_true]
        have htie := h p (by simp) hrev
        refine ⟨fun ⟨hne, _, _⟩ => hne htie, ?_⟩
        split_ifs
        exact ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq))
      · simp only [eq_false hrev, ite_false]
        exact ih L (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- **A.2 定理一（`SegLand` 与 `SegMin` 闭式相等域）**：
只要沿途无并列反向笔落入 `(base, L)` 间隙，则 `scanLand = scanTieL`。 -/
theorem scanLand_eq_scanTieL_of_noTieInGap (d : Dir) (tip base L : P) (xs : List (Pen P))
    (hL : advances d.flip base L = false)
    (hnt : NoTieInGap d tip base L xs) :
    scanLand d tip base L xs = scanTieL d tip L xs := by
  induction xs generalizing L with
  | nil => rfl
  | cons p ps ih =>
    simp only [NoTieInGap] at hnt
    simp only [scanLand, scanTieL]
    by_cases hab : advances d tip p.stop.pivot.extreme = true
    · simp [hab]
    · have habF := Bool.eq_false_iff.mpr hab
      simp only [habF, Bool.false_eq_true, ite_false] at hnt ⊢
      by_cases hrev : p.dir ≠ d
      · simp only [eq_true hrev, ite_true] at hnt ⊢
        obtain ⟨hgap, hrest⟩ := hnt
        by_cases hbrL : advances d.flip L p.stop.pivot.extreme = true
        · have hcond : (p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) ∨
              (p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme = true) := by
            by_cases ht : p.start.pivot.extreme = tip
            · right
              refine ⟨ht, ?_⟩
              cases hb : advances d.flip base p.stop.pivot.extreme
              · exact absurd ⟨ht, hbrL, hb⟩ hgap
              · rfl
            · exact Or.inl ⟨ht, hbrL⟩
          rw [ite_eq_left hcond, ite_eq_left hbrL]
        · have hbrLF := Bool.eq_false_iff.mpr hbrL
          have hcondF : ¬ ((p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) ∨
              (p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme = true)) := by
            intro hc
            have := (step_confirm_strength d tip base L p hL).2 hc
            rw [hbrLF] at this; contradiction
          rw [ite_eq_right hcondF, ite_eq_right hbrL]
          rw [ite_eq_right hbrL] at hrest
          have hlift : liftL d L p.stop.pivot.extreme = p.stop.pivot.extreme :=
            liftL_eq_self_of_not_adv_flip d L _ hbrLF
          have hL' : advances d.flip base p.stop.pivot.extreme = false := by
            rw [← hlift]; exact liftL_preserves_base_le d base L _ hL
          rw [hlift] at hrest ⊢
          exact ih _ hL' hrest
      · simp only [eq_false hrev, ite_false] at hnt ⊢
        exact ih L hL hnt

/-- **A.2 推论（`observeTieBase` 与 `observeTieL` 相等域，任意宇宙 `P : Type u`）**。 -/
theorem observeTieBase_noGap_eq_observeTieL_of_noTieInGap (d : Dir) (f : Pen P) (xs : List (Pen P))
    (i j : Nat) (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d)
    (hnt : NoTieInGap d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme xs) :
    observeTieBase d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      observeTieL d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs := by
  rw [observeTieBase_noGap_eq_scanLand d f xs i j hc hg hr,
    observeTieL_noGap_eq_scanTieL d f xs i j hc hg hr]
  exact scanLand_eq_scanTieL_of_noTieInGap d _ _ _ xs (by cases d <;> simp [advances, Dir.flip]) hnt

/-- **A.2 定理二（`markTieBase` 与 `markTieL` 在无并列间隙时的同步定理）**。 -/
theorem markTieBase_eq_markTieL_of_noTieInGap (d : Dir) (tip base L : P) (i last : Nat)
    (xs : List (Pen P))
    (hL : advances d.flip base L = false)
    (hnoAbort : ∀ p ∈ xs, advances d tip p.stop.pivot.extreme = false)
    (hnt : NoTieInGap d tip base L xs) :
    markTieBase d tip base L i last xs = markTieL d L i last xs := by
  induction xs generalizing L i last with
  | nil => rfl
  | cons p ps ih =>
    have habF : advances d tip p.stop.pivot.extreme = false := hnoAbort p (by simp)
    have hnoAbort' : ∀ q ∈ ps, advances d tip q.stop.pivot.extreme = false :=
      fun q hq => hnoAbort q (List.mem_cons_of_mem _ hq)
    simp only [NoTieInGap, habF, Bool.false_eq_true, ite_false] at hnt
    simp only [markTieBase, markTieL]
    by_cases hrev : p.dir ≠ d
    · simp only [eq_true hrev, ite_true] at hnt ⊢
      obtain ⟨hgap, hrest⟩ := hnt
      by_cases hbrL : advances d.flip L p.stop.pivot.extreme = true
      · have hcond : (p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) ∨
            (p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme = true) := by
          by_cases ht : p.start.pivot.extreme = tip
          · right
            refine ⟨ht, ?_⟩
            cases hb : advances d.flip base p.stop.pivot.extreme
            · exact absurd ⟨ht, hbrL, hb⟩ hgap
            · rfl
          · exact Or.inl ⟨ht, hbrL⟩
        rw [ite_eq_left hcond, ite_eq_left hbrL]
      · have hbrLF := Bool.eq_false_iff.mpr hbrL
        have hcondF : ¬ ((p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) ∨
            (p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme = true)) := by
          intro hc
          have := (step_confirm_strength d tip base L p hL).2 hc
          rw [hbrLF] at this; contradiction
        rw [ite_eq_right hcondF, ite_eq_right hbrL]
        rw [ite_eq_right hbrL] at hrest
        have hlift : liftL d L p.stop.pivot.extreme = p.stop.pivot.extreme :=
          liftL_eq_self_of_not_adv_flip d L _ hbrLF
        have hL' : advances d.flip base p.stop.pivot.extreme = false := by
          rw [← hlift]; exact liftL_preserves_base_le d base L _ hL
        have hupd : advances d L p.stop.pivot.extreme = true ∨ p.stop.pivot.extreme = L := by
          cases d <;> simp [advances, Dir.flip] at hbrLF ⊢ <;> grind
        rw [ite_eq_left hupd, ite_eq_left hupd]
        rw [hlift] at hrest
        exact ih _ (i + 1) i hL' hnoAbort' hrest
    · simp only [eq_false hrev, ite_false] at hnt ⊢
      exact ih L (i + 1) last hL hnoAbort' hnt

/-- **A.2 定理三（`SegLand` 与主干闭式相等域）**：
只要沿途无非并列反向笔落入 `(base, L)` 间隙，则 `scanLand = scanMain`。 -/
theorem scanLand_eq_scanMain_of_noNonTieInGap (d : Dir) (tip base L : P) (xs : List (Pen P))
    (hL : advances d.flip base L = false)
    (hnt : NoNonTieInGap d tip base L xs) :
    scanLand d tip base L xs = scanMain d tip base xs := by
  induction xs generalizing L with
  | nil => rfl
  | cons p ps ih =>
    simp only [NoNonTieInGap] at hnt
    simp only [scanLand, scanMain]
    by_cases hab : advances d tip p.stop.pivot.extreme = true
    · simp [hab]
    · have habF := Bool.eq_false_iff.mpr hab
      simp only [habF, Bool.false_eq_true, ite_false] at hnt ⊢
      by_cases hrev : p.dir ≠ d
      · simp only [eq_true hrev, ite_true] at hnt ⊢
        obtain ⟨hgap, hrest⟩ := hnt
        by_cases hbrB : advances d.flip base p.stop.pivot.extreme = true
        · have hcond := (step_confirm_strength d tip base L p hL).1 hbrB
          rw [ite_eq_left hcond]
          simp [hbrB]
        · have hbrBF := Bool.eq_false_iff.mpr hbrB
          have hcondF : ¬ ((p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) ∨
              (p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme = true)) := by
            intro hc
            rcases hc with ⟨hne, hl⟩ | ⟨_, hb⟩
            · exact hgap ⟨hne, hl, hbrBF⟩
            · rw [hbrBF] at hb; contradiction
          rw [ite_eq_right hcondF]
          simp only [hbrBF, Bool.false_eq_true, ite_false, and_false] at hrest ⊢
          exact ih _ (liftL_preserves_base_le d base L _ hL) hrest
      · simp only [eq_false hrev, ite_false] at hnt ⊢
        exact ih L hL hnt

private theorem links_implies_follows {xs : List (Pen P)} (h : xs.IsChain links) :
    xs.IsChain follows := by
  induction xs with
  | nil => exact .nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.isChain_singleton _
    | cons b bs =>
      obtain ⟨hab, htl⟩ := List.isChain_cons_cons.mp h
      exact List.isChain_cons_cons.mpr ⟨⟨FM33.Absorb.dir_next hab, hab⟩, ih htl⟩

/-- **A.2 推论（纯并列输入上 `observeTieBase` 与主干 `observeBreak` 逐点相等，任意宇宙 `P : Type u`）**：
只要后续所有反向笔起价皆与转折点 `tip` 并列，`observeTieBase` 的第一种扫描结果
与主干现行 `observeBreak` 逐点相同，均退化为仅按原始 `base` 判定的 `scanMain`。 -/
theorem observeTieBase_noGap_eq_main_of_allTies (d : Dir) (f : Pen P) (xs : List (Pen P))
    (i j : Nat) (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d)
    (hties : AllRevStartAtTip d f.start.pivot.extreme xs) :
    observeTieBase d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs := by
  rw [observeTieBase_noGap_eq_scanLand d f xs i j hc hg hr,
    T1 d f xs i j (links_implies_follows hc) hr]
  exact scanLand_eq_scanMain_of_noNonTieInGap d _ _ _ xs
    (by cases d <;> simp [advances, Dir.flip])
    (allRevStartAtTip_implies_noNonTieInGap d _ _ _ xs hties)

/-! ## 二、B 项：确认笔并入包含谓词一致与两项备选变体的一致域定理 -/

/-- 主干特征序列包含谓词 `hasInclusion` 恰为 `Bar.contains` 的对称闭包，
而 `Bar.contains a b` 逐字定义为闭包含 `a.lo ≤ b.lo ∧ b.hi ≤ a.hi`（端点相等算包含）。 -/
theorem main_hasInclusion_iff_bar_contains (a b : Bar P) :
    hasInclusion a b ↔ (a.lo ≤ b.lo ∧ b.hi ≤ a.hi) ∨ (b.lo ≤ a.lo ∧ a.hi ≤ b.hi) :=
  Iff.rfl

/-- `sweep1` 的并入判定与主干闭包含谓词 `Bar.contains` 完全一致，
且触发并入时必然满足主干特征序列包含谓词 `hasInclusion`。 -/
theorem sweep1_uses_bar_contains (a x b : Pen P) (bs : List (Pen P)) :
    (a.range.contains b.range → hasInclusion a.range b.range) ∧
    (sweep1 a (x :: b :: bs) =
      if a.range.lo ≤ b.range.lo ∧ b.range.hi ≤ a.range.hi then
        match splice? a b with
        | some g => ⟨g, 2⟩
        | none => ⟨a, 0⟩
      else ⟨a, 0⟩) :=
  ⟨fun h => Or.inl h, rfl⟩

/-! ### B.3 备选变体 1（双端严格包含 `traceSegLandStrict`）一致域 -/

/-- 单步无边界等号闭包含条件：确认笔 `a` 与紧邻下一同向笔 `b` 不同时满足
闭包含与左端点或右端点相等。 -/
def NoBoundaryEqAt (a : Pen P) : List (Pen P) → Prop
  | _ :: b :: _ =>
    ¬ (a.range.contains b.range ∧ (a.range.lo = b.range.lo ∨ b.range.hi = a.range.hi))
  | _ => True

theorem sweep1_eq_sweep1Strict_of_noBoundaryEq (a : Pen P) (xs : List (Pen P))
    (h : NoBoundaryEqAt a xs) :
    sweep1 a xs = sweep1Strict a xs := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [NoBoundaryEqAt] at h
      simp only [sweep1, sweep1Strict]
      have hiff : a.range.contains b.range ↔ (a.range.lo < b.range.lo ∧ b.range.hi < a.range.hi) := by
        constructor
        · intro hc
          have hne : ¬ (a.range.lo = b.range.lo ∨ b.range.hi = a.range.hi) := fun heq => h ⟨hc, heq⟩
          refine ⟨lt_of_le_of_ne hc.1 (fun he => hne (Or.inl he)),
                  lt_of_le_of_ne hc.2 (fun he => hne (Or.inr he))⟩
        · intro ⟨h1, h2⟩
          exact ⟨le_of_lt h1, le_of_lt h2⟩
      by_cases hc : a.range.contains b.range
      · have hs := hiff.mp hc
        rw [ite_eq_left hc, ite_eq_left hs]
        rfl
      · have hs : ¬ (a.range.lo < b.range.lo ∧ b.range.hi < a.range.hi) := mt hiff.mpr hc
        rw [ite_eq_right hc, ite_eq_right hs]

/-- 列表第 `j` 位确认笔满足无边界等号闭包含条件。 -/
def NoBoundaryEqIdx : Nat → List (Pen P) → Prop
  | _, [] => True
  | 0, a :: as => NoBoundaryEqAt a as
  | j + 1, _ :: as => NoBoundaryEqIdx j as

theorem edit1_eq_edit1Strict_of_noBoundaryEq (j : Nat) (xs : List (Pen P))
    (h : NoBoundaryEqIdx j xs) :
    edit1 j xs = edit1Strict j xs := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a as =>
      simp only [NoBoundaryEqIdx] at h
      simp only [edit1, edit1Strict, sweep1_eq_sweep1Strict_of_noBoundaryEq a as h]
  | succ j ih =>
    cases xs with
    | nil => rfl
    | cons a as =>
      simp only [NoBoundaryEqIdx] at h
      simp only [edit1, edit1Strict, ih as h]

theorem reduceB1_eq_reduceB1Strict_of_noBoundaryEq (c : Cut P) (kind : Option SegTermKind)
    (k : Nat) (xs : List (Pen P))
    (h : kind = some .noGap → NoBoundaryEqIdx (k - c.extra) (c.apply xs)) :
    reduceB1 c kind k xs = reduceB1Strict c kind k xs := by
  unfold reduceB1 reduceB1Strict
  by_cases hk : kind = some .noGap
  · rw [ite_eq_left hk, ite_eq_left hk]
    exact edit1_eq_edit1Strict_of_noBoundaryEq _ _ (h hk)
  · rw [ite_eq_right hk, ite_eq_right hk]

/-- 沿 `SegLand` 轨迹每一步第一种确认都不触发「端点相等闭包含」的条件。 -/
def NoStrictConfirmDiffPath : List (Pen P) → Nat → Prop
  | _, 0 => True
  | ps, fuel + 1 =>
    match winnerLand 0 0 ps with
    | none => True
    | some w =>
      let k := w.row.confirmIdx.getD 0
      (w.row.seg.endedBy = some .noGap →
        NoBoundaryEqIdx (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1)))) ∧
      NoStrictConfirmDiffPath (reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))).1 fuel

private theorem walkLand_eq_strict_of_path (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (h : NoStrictConfirmDiffPath ps fuel) :
    walkLand pos ps fuel = walkLandWith reduceB1Strict pos ps fuel := by
  induction fuel generalizing pos ps with
  | zero => rfl
  | succ f ih =>
    simp only [NoStrictConfirmDiffPath] at h
    simp only [walkLand, walkLandWith]
    cases hw : winnerLand 0 0 ps with
    | none => rfl
    | some w =>
      rw [hw] at h
      dsimp only
      obtain ⟨hstep, hrest⟩ := h
      have hred := reduceB1_eq_reduceB1Strict_of_noBoundaryEq w.cut w.row.seg.endedBy
        (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1)) hstep
      rw [← hred]
      congr 1
      exact ih _ _ hrest

/-- **B.3 一致域定理（严格包含备选，任意宇宙 `P : Type u`）**：
沿轨迹每步确认笔不触发端点相等闭包含时，`traceSegLand = traceSegLandStrict`。 -/
theorem traceSegLand_eq_strict_of_noBoundaryEq (pens : List (Pen P)) (start : Nat)
    (h : NoStrictConfirmDiffPath (pens.drop start) (pens.drop start).length) :
    traceSegLand pens start = traceSegLandStrict pens start :=
  walkLand_eq_strict_of_path (start + ·) (pens.drop start) (pens.drop start).length h

theorem runSegLand_eq_strict_of_noBoundaryEq (pens : List (Pen P)) (start : Nat)
    (h : NoStrictConfirmDiffPath (pens.drop start) (pens.drop start).length) :
    runSegLand pens start = runSegLandStrict pens start := by
  unfold runSegLand runSegLandStrict
  rw [traceSegLand_eq_strict_of_noBoundaryEq pens start h]

/-! ### B.3 备选变体 2（递归闭包含 `traceSegLandSweep`）一致域 -/

/-- 单步无二次连续并入条件：若确认笔 `a` 一次闭包含并入 `b` 得 `g`，则 `g` 不再闭包含再下一同向笔 `c`。 -/
def NoSecondContainAt (a : Pen P) : List (Pen P) → Prop
  | _ :: b :: _ :: c :: _ =>
    a.range.contains b.range →
      ∀ g, splice? a b = some g → ¬ g.range.contains c.range
  | _ => True

theorem sweep1_eq_sweep_of_noSecondContain (a : Pen P) (xs : List (Pen P))
    (h : NoSecondContainAt a xs) :
    sweep1 a xs = sweep a xs := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [sweep1, sweep]
      by_cases hc : a.range.contains b.range
      · rw [ite_eq_left hc, ite_eq_left hc]
        cases hsp : splice? a b with
        | none => rfl
        | some g =>
          dsimp only
          cases bs with
          | nil => rfl
          | cons y ys =>
            cases ys with
            | nil => rfl
            | cons c cs =>
              simp only [NoSecondContainAt] at h
              have hnc : ¬ g.range.contains c.range := h hc g hsp
              simp [sweep, hnc]
      · rw [ite_eq_right hc, ite_eq_right hc]

/-- 列表第 `j` 位确认笔满足无二次连续并入条件。 -/
def NoSecondContainIdx : Nat → List (Pen P) → Prop
  | _, [] => True
  | 0, a :: as => NoSecondContainAt a as
  | j + 1, _ :: as => NoSecondContainIdx j as

theorem edit1_eq_edit_of_noSecondContain (j : Nat) (xs : List (Pen P))
    (h : NoSecondContainIdx j xs) :
    edit1 j xs = edit j xs := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a as =>
      simp only [NoSecondContainIdx] at h
      simp only [edit1, edit, sweep1_eq_sweep_of_noSecondContain a as h]
  | succ j ih =>
    cases xs with
    | nil => rfl
    | cons a as =>
      simp only [NoSecondContainIdx] at h
      simp only [edit1, edit, ih as h]

theorem reduceB1_eq_reduceB_of_noSecondContain (c : Cut P) (kind : Option SegTermKind)
    (k : Nat) (xs : List (Pen P))
    (h : kind = some .noGap → NoSecondContainIdx (k - c.extra) (c.apply xs)) :
    reduceB1 c kind k xs = reduceB c kind k xs := by
  unfold reduceB1 reduceB
  by_cases hk : kind = some .noGap
  · rw [ite_eq_left hk, ite_eq_left hk]
    exact edit1_eq_edit_of_noSecondContain _ _ (h hk)
  · rw [ite_eq_right hk, ite_eq_right hk]

/-- 沿 `SegLand` 轨迹每一步第一种确认都不触发连续第二次并入的条件。 -/
def NoSecondContainPath : List (Pen P) → Nat → Prop
  | _, 0 => True
  | ps, fuel + 1 =>
    match winnerLand 0 0 ps with
    | none => True
    | some w =>
      let k := w.row.confirmIdx.getD 0
      (w.row.seg.endedBy = some .noGap →
        NoSecondContainIdx (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1)))) ∧
      NoSecondContainPath (reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))).1 fuel

private theorem walkLand_eq_sweep_of_path (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (h : NoSecondContainPath ps fuel) :
    walkLand pos ps fuel = walkLandWith reduceB pos ps fuel := by
  induction fuel generalizing pos ps with
  | zero => rfl
  | succ f ih =>
    simp only [NoSecondContainPath] at h
    simp only [walkLand, walkLandWith]
    cases hw : winnerLand 0 0 ps with
    | none => rfl
    | some w =>
      rw [hw] at h
      dsimp only
      obtain ⟨hstep, hrest⟩ := h
      have hred := reduceB1_eq_reduceB_of_noSecondContain w.cut w.row.seg.endedBy
        (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1)) hstep
      rw [← hred]
      congr 1
      exact ih _ _ hrest

/-- **B.3 一致域定理（递归包含备选，任意宇宙 `P : Type u`）**：
沿轨迹每步确认笔不触发连续二次并入时，`traceSegLand = traceSegLandSweep`。 -/
theorem traceSegLand_eq_sweep_of_noSecondContain (pens : List (Pen P)) (start : Nat)
    (h : NoSecondContainPath (pens.drop start) (pens.drop start).length) :
    traceSegLand pens start = traceSegLandSweep pens start :=
  walkLand_eq_sweep_of_path (start + ·) (pens.drop start) (pens.drop start).length h

theorem runSegLand_eq_sweep_of_noSecondContain (pens : List (Pen P)) (start : Nat)
    (h : NoSecondContainPath (pens.drop start) (pens.drop start).length) :
    runSegLand pens start = runSegLandSweep pens start := by
  unfold runSegLand runSegLandSweep
  rw [traceSegLand_eq_sweep_of_noSecondContain pens start h]

/-! ## 三、C.3 一致域定理：`SegLand` 相对主干现行 `segmentTrace .main`（任意宇宙 `P : Type u`） -/

/-- 成因 1 不触发：第一种扫描遇撤回前，遇到的反向笔均直接严格突破原始首笔终点 `base`
（从而既无首笔合并也无首笔并入）。 -/
def NoFirstIncScanLand (d : Dir) (tip base : P) : List (Pen P) → Prop
  | [] => True
  | p :: ps =>
    if advances d tip p.stop.pivot.extreme then True
    else if p.dir ≠ d then advances d.flip base p.stop.pivot.extreme = true
    else NoFirstIncScanLand d tip base ps

theorem noFirstIncScanLand_prefix (d : Dir) (tip base : P) (xs ys : List (Pen P))
    (h : NoFirstIncScanLand d tip base (xs ++ ys)) :
    NoFirstIncScanLand d tip base xs := by
  induction xs with
  | nil => trivial
  | cons p ps ih =>
    simp only [List.cons_append, NoFirstIncScanLand] at h ⊢
    by_cases h1 : advances d tip p.stop.pivot.extreme = true
    · simp [h1]
    · have h1F := Bool.eq_false_iff.mpr h1
      simp only [h1F, Bool.false_eq_true, ite_false] at h ⊢
      by_cases h2 : p.dir ≠ d
      · simp only [eq_true h2, ite_true] at h ⊢; exact h
      · simp only [eq_false h2, ite_false] at h ⊢; exact ih h

theorem scanLand_eq_scanMain_of_noFirstInc (d : Dir) (tip base : P) (xs : List (Pen P))
    (h : NoFirstIncScanLand d tip base xs) :
    scanLand d tip base base xs = scanMain d tip base xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [NoFirstIncScanLand] at h
    simp only [scanLand, scanMain]
    by_cases hab : advances d tip p.stop.pivot.extreme = true
    · simp [hab]
    · have habF := Bool.eq_false_iff.mpr hab
      simp only [habF, Bool.false_eq_true, ite_false] at h ⊢
      by_cases hrev : p.dir ≠ d
      · simp only [eq_true hrev, ite_true] at h ⊢
        simp [h]
      · simp only [eq_false hrev, ite_false] at h ⊢
        exact ih h

private theorem markTieBase_zero_of_noFirst_landIdx (d : Dir) (tip base : P) (i k : Nat)
    (xs : List (Pen P))
    (hnf : NoFirstIncScanLand d tip base xs)
    (hlz : landIdx d tip base base i xs = some k) :
    markTieBase d tip base base i 0 xs = 0 := by
  induction xs generalizing i with
  | nil => simp [landIdx] at hlz
  | cons q qs ih =>
    simp only [landIdx] at hlz
    by_cases hab : advances d tip q.stop.pivot.extreme = true
    · rw [ite_eq_left hab] at hlz; contradiction
    have habF := Bool.eq_false_iff.mpr hab
    rw [ite_eq_right hab] at hlz
    simp only [NoFirstIncScanLand, habF, Bool.false_eq_true, ite_false] at hnf
    simp only [markTieBase]
    by_cases hrev : q.dir ≠ d
    · simp only [eq_true hrev, ite_true] at hnf ⊢
      have hcond : (q.start.pivot.extreme ≠ tip ∧ advances d.flip base q.stop.pivot.extreme = true) ∨
          (q.start.pivot.extreme = tip ∧ advances d.flip base q.stop.pivot.extreme = true) := by
        by_cases ht : q.start.pivot.extreme = tip
        · exact Or.inr ⟨ht, hnf⟩
        · exact Or.inl ⟨ht, hnf⟩
      simp [hcond]
    · simp only [eq_false hrev, ite_false] at hnf hlz ⊢
      exact ih (i + 1) hnf hlz

/-- 成因 3 不触发：第二种扫描沿途不出现单根笔同时完成两列分型又创原方向新极值。 -/
def NoSecondConflictLand (d : Dir) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) : List (Pen P) → Prop
  | [] => True
  | p :: ps =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    let u' := if p.dir ≠ d then pushFeature d e u else u
    let v' := if p.dir = d then pushFeature d.flip e v else v
    let turned := ft || (match u'.reverse with
      | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
      | _ => false)
    let counter := st || recentFeatureTurn d.flip v'
    ¬ (turned = true ∧ counter = true ∧ advances d tip price = true) ∧
    (if advances d tip price || (turned && counter) then True
     else NoSecondConflictLand d tip base (i + 1) u' v' turned counter ps)

theorem noSecondConflictLand_prefix (d : Dir) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs ys : List (Pen P))
    (h : NoSecondConflictLand d tip base i u v ft st (xs ++ ys)) :
    NoSecondConflictLand d tip base i u v ft st xs := by
  induction xs generalizing i u v ft st with
  | nil => trivial
  | cons p ps ih =>
    simp only [List.cons_append, NoSecondConflictLand] at h ⊢
    refine ⟨h.1, ?_⟩
    set price := p.stop.pivot.extreme
    set e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    set u' := if p.dir ≠ d then pushFeature d e u else u
    set v' := if p.dir = d then pushFeature d.flip e v else v
    set turned := ft || (match u'.reverse with
      | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
      | _ => false)
    set counter := st || recentFeatureTurn d.flip v'
    by_cases hc : (advances d tip price || (turned && counter)) = true
    · simp [hc]
    · have hcF := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.false_eq_true, ite_false] at h ⊢
      exact ih _ _ _ _ _ h.2

private theorem ite_swap_eq {α : Type _} (b1 b2 : Bool) (x y z1 z2 : α)
    (h : ¬ (b1 = true ∧ b2 = true))
    (hz : b1 = false → b2 = false → z1 = z2) :
    (if b1 = true then x else if b2 = true then y else z1) =
      (if b2 = true then y else if b1 = true then x else z2) := by
  cases b1 <;> cases b2 <;> simp at h ⊢
  exact hz rfl rfl

theorem observeTieBase_second_eq_observeBreak (d : Dir) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs : List (Pen P))
    (h : NoSecondConflictLand d tip base i u v ft st xs) :
    observeTieBase d .secondFractal tip base i u v ft st xs =
      observeBreak d .secondFractal tip base i u v ft st xs := by
  induction xs generalizing i u v ft st with
  | nil => rfl
  | cons p ps ih =>
    simp only [NoSecondConflictLand] at h
    obtain ⟨hnc, hnext⟩ := h
    unfold observeTieBase observeBreak
    dsimp only
    have hneq : (SegTermKind.secondFractal = SegTermKind.noGap) = False := by decide
    simp only [hneq, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
    apply ite_swap_eq
    · intro ⟨h1, h2⟩
      obtain ⟨ht, hc⟩ := Bool.and_eq_true_iff.mp h1
      exact hnc ⟨ht, hc, h2⟩
    · intro h1 h2
      rw [h2, Bool.false_or] at hnext
      erw [h1] at hnext
      simp only [Bool.false_eq_true, ite_false] at hnext
      exact ih _ _ _ _ _ hnext

/-- 单候选切点上不触发成因 1 与成因 3 的条件。 -/
def CandNoBreakDiffLand (d : Dir) (before after : List (Pen P)) : Prop :=
  match (stdFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])
      then True
    else
      let tip := f.start.pivot.extreme
      if !advances d (if d = .up then l.range.hi else l.range.lo) tip then True
      else
        let m := elem f before.length
        if hasFeatureGap l m then
          NoSecondConflictLand d tip f.stop.pivot.extreme (before.length + 1) [m] [] false false (s :: t :: rest)
        else
          NoFirstIncScanLand d tip f.stop.pivot.extreme (s :: t :: rest)
  | _, _ => True

theorem candNoBreakDiffLand_prefix (d : Dir) (before after1 after2 : List (Pen P))
    (h : CandNoBreakDiffLand d before (after1 ++ after2)) :
    CandNoBreakDiffLand d before after1 := by
  unfold CandNoBreakDiffLand at h ⊢
  cases hl : (stdFeatureSeq d (featureSeq d before)).getLast? with
  | none => trivial
  | some l =>
    cases after1 with
    | nil => trivial
    | cons f r1 =>
      cases r1 with
      | nil => trivial
      | cons s r2 =>
        cases r2 with
        | nil => trivial
        | cons t r3 =>
          simp only [List.cons_append, hl] at h ⊢
          by_cases hg1 : (f.dir = d || s.dir ≠ d || t.dir = d ||
              !decide (overlapsList f.range [s.range, t.range])) = true
          · rw [ite_eq_left hg1]; trivial
          rw [ite_eq_right hg1] at h ⊢
          by_cases hg2 : (!advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
          · rw [ite_eq_left hg2]; trivial
          rw [ite_eq_right hg2] at h ⊢
          by_cases hgap : hasFeatureGap l (elem f before.length)
          · simp only [eq_true hgap, ite_true] at h ⊢
            exact noSecondConflictLand_prefix d _ _ _ _ _ _ _ (s :: t :: r3) after2 h
          · simp only [eq_false hgap, ite_false] at h ⊢
            exact noFirstIncScanLand_prefix d _ _ (s :: t :: r3) after2 h

theorem breakTieBase_eq_segmentBreak_main (d : Dir) (before after : List (Pen P))
    (hch : after.IsChain links) (hg : geometry d after)
    (hnd : CandNoBreakDiffLand d before after) :
    breakTieBase d before after = segmentBreak .main d before after := by
  unfold CandNoBreakDiffLand at hnd
  unfold breakTieBase segmentBreak
  cases hl : (stdFeatureSeq d (featureSeq d before)).getLast? with
  | none => rfl
  | some l =>
    cases after with
    | nil => rfl
    | cons f r1 =>
      cases r1 with
      | nil => rfl
      | cons s r2 =>
        cases r2 with
        | nil => rfl
        | cons t r3 =>
          simp only [hl] at hnd ⊢
          by_cases hg1 : (f.dir = d || s.dir ≠ d || t.dir = d ||
              !decide (overlapsList f.range [s.range, t.range])) = true
          · rw [ite_eq_left hg1, ite_eq_left hg1]
          rw [ite_eq_right hg1] at hnd
          rw [ite_eq_right hg1, ite_eq_right hg1]
          by_cases hg2 : (!advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
          · rw [ite_eq_left hg2, ite_eq_left hg2]
          rw [ite_eq_right hg2] at hnd
          rw [ite_eq_right hg2, ite_eq_right hg2]
          have hf_dir : f.dir ≠ d := by intro h; apply hg1; simp [h]
          have hbcF : (SegRuleConfig.main.breakConfirm = .anyThreePens) = False := by decide
          by_cases hgap : hasFeatureGap l (elem f before.length)
          · have hgap' : hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩ := hgap
            simp only [eq_true hgap, eq_true hgap', ite_true, hbcF, decide_false, Bool.and_false, Bool.false_eq_true, ite_false] at hnd ⊢
            exact observeTieBase_second_eq_observeBreak d _ _ _ _ _ _ _ _ hnd
          · have hgap' : ¬ hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩ := hgap
            simp only [eq_false hgap, eq_false hgap', ite_false, hbcF, decide_false, Bool.and_false, Bool.false_eq_true, ite_false] at hnd ⊢
            rw [observeTieBase_noGap_eq_scanLand d f (s :: t :: r3) (before.length + 1) before.length hch hg hf_dir]
            change scanLand d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme (s :: t :: r3) =
              observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme (before.length + 1) [elem f before.length] [] false false (s :: t :: r3)
            rw [T1 d f (s :: t :: r3) (before.length + 1) before.length (links_implies_follows hch) hf_dir]
            exact scanLand_eq_scanMain_of_noFirstInc d _ _ _ hnd

/-- 单步不触发四项被逼成因的完整刻画（任意宇宙 `P : Type u`）。 -/
structure StepAgreeLand (ps : List (Pen P)) : Prop where
  noBreakDiff : ∀ a, ps.head? = some a → ∀ n ∈ sizes ps.length,
    CandNoBreakDiffLand a.dir (ps.take n) (ps.drop n)
  noTimePos : ∀ a w, ps.head? = some a → winnerLand 0 0 ps = some w →
    ∀ n₁ ∈ sizes ps.length, n₁ < w.size →
      (match segmentBreak .main a.dir (ps.take n₁) (ps.drop n₁) with
       | none => none
       | reason@(some _) => segmentOfPens 0 reason (ps.take n₁)) = none
  noConfirmAbsorb : ∀ w, winnerLand 0 0 ps = some w →
    (reduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).2 = 0

private theorem segmentOfPens_firstPen_shift (i : Nat) (r : Option SegTermKind) (xs : List (Pen P)) :
    (segmentOfPens i r xs).isSome = (segmentOfPens 0 r xs).isSome := by
  cases xs with
  | nil => rfl
  | cons a r1 =>
    cases r1 with
    | nil => rfl
    | cons b r2 =>
      cases r2 with
      | nil => rfl
      | cons c more =>
        simp only [segmentOfPens]
        split <;> rfl

private theorem segmentOfPens_shift_some (i : Nat) (r : Option SegTermKind) (xs : List (Pen P))
    (s0 : Segment P) (h0 : segmentOfPens 0 r xs = some s0) :
    ∃ s, segmentOfPens i r xs = some s ∧ s.firstPen = i ∧
      s.a = s0.a ∧ s.b = s0.b ∧ s.c = s0.c ∧ s.more = s0.more ∧ s.endedBy = s0.endedBy := by
  cases xs with
  | nil => simp [segmentOfPens] at h0
  | cons a r1 =>
    cases r1 with
    | nil => simp [segmentOfPens] at h0
    | cons b r2 =>
      cases r2 with
      | nil => simp [segmentOfPens] at h0
      | cons c more =>
        simp only [segmentOfPens] at h0 ⊢
        split at h0
        · rename_i hc
          cases h0
          exact ⟨⟨i, a, b, c, more, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, r⟩,
            dite_eq_left hc, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · contradiction

private theorem findSome?_eq_some_of_mem {α : Type _} {β : Type _} (f : α → Option β) :
    ∀ (l : List α) (x : α) (y : β),
      x ∈ l → f x = some y →
      (∀ z ∈ l, z ≠ x → (∃ l1 l2, l = l1 ++ z :: l2 ∧ x ∈ l2) → f z = none) →
      l.findSome? f = some y := by
  intro l
  induction l with
  | nil => intro _ _ hx; simp at hx
  | cons a as ih =>
    intro x y hx hfx hprev
    simp only [List.findSome?_cons]
    by_cases hax : a = x
    · subst hax; simp [hfx]
    · have hx' : x ∈ as := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd rfl hax
        · exact h
      have hfa : f a = none := hprev a (by simp) hax ⟨[], as, rfl, hx'⟩
      rw [hfa]
      exact ih x y hx' hfx (fun z hz hzx ⟨l1, l2, heq, hxl2⟩ =>
        hprev z (List.mem_cons_of_mem _ hz) hzx ⟨a :: l1, l2, by simp [heq], hxl2⟩)

private theorem sizes_order_prefix {L z x : Nat} (_hz : z ∈ sizes L) (_hx : x ∈ sizes L)
    (hsplit : ∃ l1 l2, sizes L = l1 ++ z :: l2 ∧ x ∈ l2) : z < x := by
  obtain ⟨l1, l2, heq, hxl2⟩ := hsplit
  have hin : ∀ (k : Nat) (l1 l2 : List Nat),
      (List.range k).map (fun m => 3 + 2 * m) = l1 ++ z :: l2 → x ∈ l2 → z < x := by
    intro k
    induction k with
    | zero => intro l1 l2 h; simp at h
    | succ k ih =>
      intro l1 l2 h hx2
      rw [List.range_succ, List.map_append, List.map_singleton] at h
      cases h2 : l2.reverse with
      | nil =>
        have : l2 = [] := List.reverse_eq_nil_iff.mp h2
        subst this; simp at hx2
      | cons last restRev =>
        have hl2 : l2 = restRev.reverse ++ [last] := by
          have := congrArg List.reverse h2; simpa using this
        rw [hl2, show l1 ++ z :: (restRev.reverse ++ [last]) = (l1 ++ z :: restRev.reverse) ++ [last] by simp] at h
        have hlen_l : (List.map (fun m => 3 + 2 * m) (List.range k)).length = (l1 ++ z :: restRev.reverse).length := by
          have := congrArg List.length h; simp at this ⊢; omega
        obtain ⟨hpref, hlast⟩ := List.append_inj h hlen_l
        have hlast_eq : last = 3 + 2 * k := (List.cons.inj hlast).1.symm
        rw [hl2] at hx2
        rcases List.mem_append.mp hx2 with hxr | hxlast
        · exact ih l1 restRev.reverse hpref hxr
        · simp only [List.mem_singleton] at hxlast
          have hz_in : z ∈ (List.range k).map (fun m => 3 + 2 * m) := by
            rw [hpref]; simp
          simp only [List.mem_map, List.mem_range] at hz_in
          obtain ⟨m, hm, rfl⟩ := hz_in
          omega
  exact hin ((L - 1) / 2) l1 l2 heq hxl2

private theorem step_agree_none_land (i : Nat) (ps : List (Pen P))
    (ch : ps.IsChain links) (hg : ∀ d', geometry d' ps)
    (ha : StepAgreeLand ps) (hnone : winnerLand 0 0 ps = none) :
    ∀ n ∈ sizes ps.length, ∀ a, ps.head? = some a →
      (match segmentBreak .main a.dir (ps.take n) (ps.drop n) with
       | none => none
       | reason@(some _) => segmentOfPens i reason (ps.take n)) = none := by
  intro n hn a hhead
  have hps_in : ps ∈ ps.inits := by simp [List.mem_inits]
  have hat_none : atTimeLand 0 0 ps = none := List.findSome?_eq_none_iff.mp hnone ps hps_in
  cases hps : ps with
  | nil => simp [hps] at hhead
  | cons a' rest =>
    rw [hps] at hhead; cases hhead
    rw [hps] at hat_none
    unfold atTimeLand at hat_none
    dsimp only at hat_none
    have hcand_none := List.findSome?_eq_none_iff.mp hat_none n (hps ▸ hn)
    have hnd := ha.noBreakDiff a (by rw [hps]; rfl) n hn
    have hbrk_eq : breakTieBase a.dir ((a :: rest).take n) ((a :: rest).drop n) =
        segmentBreak .main a.dir ((a :: rest).take n) ((a :: rest).drop n) :=
      breakTieBase_eq_segmentBreak_main a.dir ((a :: rest).take n) ((a :: rest).drop n)
        ((hps ▸ ch).drop n)
        (fun q hq => (hps ▸ hg) a.dir q (List.mem_of_mem_drop hq)) (hps ▸ hnd)
    cases hbm : segmentBreak .main a.dir ((a :: rest).take n) ((a :: rest).drop n) with
    | none => simp
    | some r =>
      rw [hbm] at hbrk_eq
      dsimp only
      cases hs : segmentOfPens i (some r) ((a :: rest).take n) with
      | none => rfl
      | some _ =>
        have hs0_is : (segmentOfPens 0 (some r) ((a :: rest).take n)).isSome = true := by
          rw [← segmentOfPens_firstPen_shift i, hs]; rfl
        obtain ⟨seg0, hs0⟩ := Option.isSome_iff_exists.mp hs0_is
        have hcut_some : ∃ f tl c, (a :: rest).drop n = f :: tl ∧
            (if r = .noGap then cutAtLand a.dir f tl tl.length else some ⟨f, 0⟩) = some c := by
          have hbrk_c := hbrk_eq
          unfold breakTieBase at hbrk_c
          cases hl : (stdFeatureSeq a.dir (featureSeq a.dir ((a :: rest).take n))).getLast? with
          | none => simp [hl] at hbrk_c
          | some l =>
            cases hd : (a :: rest).drop n with
            | nil => simp [hl, hd] at hbrk_c
            | cons f r1 =>
              cases r1 with
              | nil => simp [hl, hd] at hbrk_c
              | cons s0 r2 =>
                cases r2 with
                | nil => simp [hl, hd] at hbrk_c
                | cons t0 r3 =>
                  simp only [hl, hd] at hbrk_c
                  by_cases hg1 : (f.dir = a.dir || s0.dir ≠ a.dir || t0.dir = a.dir ||
                      !decide (overlapsList f.range [s0.range, t0.range])) = true
                  · rw [ite_eq_left hg1] at hbrk_c; contradiction
                  rw [ite_eq_right hg1] at hbrk_c
                  by_cases hg2 : (!advances a.dir (if a.dir = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
                  · rw [ite_eq_left hg2] at hbrk_c; contradiction
                  rw [ite_eq_right hg2] at hbrk_c
                  have hfd : f.dir ≠ a.dir := by intro h; apply hg1; simp [h]
                  by_cases hrng : r = .noGap
                  · subst hrng
                    by_cases hgap : hasFeatureGap l (elem f ((a :: rest).take n).length)
                    · simp only [eq_true hgap, ite_true] at hbrk_c
                      have hk := observeTieBase_kind _ _ _ _ _ _ _ _ _ _ _ hbrk_c
                      contradiction
                    · simp only [eq_false hgap, ite_false] at hbrk_c
                      have hnd' : CandNoBreakDiffLand a.dir ((a :: rest).take n) ((a :: rest).drop n) := hps ▸ hnd
                      unfold CandNoBreakDiffLand at hnd'
                      simp only [hl, hd, ite_eq_right hg1, ite_eq_right hg2, eq_false hgap, ite_false] at hnd'
                      rw [observeTieBase_noGap_eq_scanLand a.dir f (s0 :: t0 :: r3) _ _ (hd ▸ (hps ▸ ch).drop n)
                        (fun q hq => (hps ▸ hg) a.dir q (List.mem_of_mem_drop (hd.symm ▸ hq))) hfd] at hbrk_c
                      rw [← landIdx_spec a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 (s0 :: t0 :: r3)] at hbrk_c
                      cases ht : landIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 (s0 :: t0 :: r3) with
                      | none => simp [ht] at hbrk_c
                      | some kt =>
                        have hm0 : markTieBase a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0
                            ((s0 :: t0 :: r3).take (s0 :: t0 :: r3).length) = 0 := by
                          rw [List.take_length]
                          exact markTieBase_zero_of_noFirst_landIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 kt _ hnd' ht
                        refine ⟨f, s0 :: t0 :: r3, ⟨f, 0⟩, rfl, ?_⟩
                        simp only [ite_true]
                        unfold cutAtLand
                        rw [hm0]; rfl
                  · refine ⟨f, s0 :: t0 :: r3, ⟨f, 0⟩, rfl, ?_⟩
                    rw [ite_eq_right hrng]
        obtain ⟨f, tl, c, hdrop_eq, hcut⟩ := hcut_some
        rw [hbrk_eq] at hcand_none
        dsimp only at hcand_none
        rw [hs0, hdrop_eq] at hcand_none
        dsimp only at hcand_none
        rw [hcut] at hcand_none
        simp at hcand_none

private theorem step_agree_sync_land (i : Nat) (ps : List (Pen P))
    (ch : ps.IsChain links) (hg : ∀ d', geometry d' ps)
    (ha : StepAgreeLand ps) :
    match winnerLand 0 0 ps with
    | none =>
      (∀ s, nextSegment .main i ps = some s → s.endedBy = none ∧
        ∃ r, openRow 0 0 ps = some r ∧ segmentOfPens i none (ps.take r.endVertex) = some s) ∧
      (nextSegment .main i ps = none → openRow 0 0 ps = none)
    | some w =>
      ∃ s : Segment P,
        nextSegment .main i ps = some s ∧
        s.endedBy = w.row.seg.endedBy ∧
        s.endedBy.isSome = true ∧
        s.firstPen = i ∧
        3 + s.more.length = w.size ∧
        segmentOfPens i s.endedBy (ps.take w.size) = some s ∧
        w.cut.extra = 0 ∧
        reduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1)) = (ps.drop w.size, 0) := by
  cases hw : winnerLand 0 0 ps with
  | none =>
    dsimp only
    cases hps : ps with
    | nil => simp [openRow, sizes, nextSegment]
    | cons a rest =>
      have hhead : (a :: rest).head? = some a := rfl
      have hconf_none : (sizes (a :: rest).length).findSome? (fun n =>
          let chunk := (a :: rest).take n
          match segmentBreak .main a.dir chunk ((a :: rest).drop n) with
          | none => none
          | reason@(some _) => segmentOfPens i reason chunk) = none := by
        apply List.findSome?_eq_none_iff.mpr
        intro n hn
        exact step_agree_none_land i (a :: rest) (hps ▸ ch) (hps ▸ hg) (hps ▸ ha) (hps ▸ hw) n hn a hhead
      have hnext_eq : nextSegment .main i (a :: rest) =
          (sizes (a :: rest).length).reverse.findSome? (fun n => segmentOfPens i none ((a :: rest).take n)) := by
        unfold nextSegment
        dsimp only
        have hcondF : (SegRuleConfig.main.pivot = .extremeVertex) = False := by decide
        simp only [hcondF, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
        change ((sizes (a :: rest).length).findSome? (fun n =>
          let chunk := (a :: rest).take n
          match segmentBreak .main a.dir chunk ((a :: rest).drop n) with
          | none => none
          | reason@(some _) => segmentOfPens i reason chunk)).orElse
            (fun _ => (sizes (a :: rest).length).reverse.findSome? (fun n => segmentOfPens i none ((a :: rest).take n))) = _
        rw [hconf_none]; rfl
      have hfind_pair : ∀ (ls : List Nat),
          (∀ s, ls.findSome? (fun n => segmentOfPens i none ((a :: rest).take n)) = some s →
            s.endedBy = none ∧
            ∃ r, ls.findSome? (fun n => (segmentOfPens 0 none ((a :: rest).take n)).map (fun s => (⟨s, n, none⟩ : Row P))) = some r ∧
              segmentOfPens i none ((a :: rest).take r.endVertex) = some s) ∧
          (ls.findSome? (fun n => segmentOfPens i none ((a :: rest).take n)) = none →
            ls.findSome? (fun n => (segmentOfPens 0 none ((a :: rest).take n)).map (fun s => (⟨s, n, none⟩ : Row P))) = none) := by
        intro ls
        induction ls with
        | nil => simp
        | cons n ns ih =>
          simp only [List.findSome?_cons]
          cases hs0 : segmentOfPens 0 none ((a :: rest).take n) with
          | none =>
            have hsi : segmentOfPens i none ((a :: rest).take n) = none := by
              cases h : segmentOfPens i none ((a :: rest).take n) with
              | none => rfl
              | some s =>
                have := segmentOfPens_firstPen_shift i none ((a :: rest).take n)
                rw [h, hs0] at this; simp at this
            simpa [hsi] using ih
          | some s0 =>
            obtain ⟨si, hsi, _, _, _, _, _, hendI⟩ := segmentOfPens_shift_some i none ((a :: rest).take n) s0 hs0
            have hend0 := segmentOfPens_endedBy 0 none _ s0 hs0
            rw [hsi]
            refine ⟨?_, by simp⟩
            intro s hs_eq
            cases hs_eq
            exact ⟨by rw [hendI, hend0], ⟨s0, n, none⟩, rfl, hsi⟩
      rw [hnext_eq]
      simpa [openRow] using hfind_pair (sizes (a :: rest).length).reverse
  | some w =>
    dsimp only
    obtain ⟨t, ht_le, hat, _⟩ := (FM33.Stable.inits_clock ps (atTimeLand 0 0) w).mp hw
    set pre := ps.take t
    unfold atTimeLand at hat
    cases hpre : pre with
    | nil => rw [hpre] at hat; simp at hat
    | cons a restPre =>
      rw [hpre] at hat
      dsimp only at hat
      obtain ⟨n, hn_mem_pre, hcand⟩ := List.exists_of_findSome?_eq_some hat
      simp only [sizes, List.mem_map, List.mem_range] at hn_mem_pre
      obtain ⟨m, hm_lt, rfl⟩ := hn_mem_pre
      set n := 3 + 2 * m
      have hpre_len : (a :: restPre).length = t := by rw [← hpre]; exact List.length_take_of_le ht_le
      cases hbrk_pre : breakTieBase a.dir ((a :: restPre).take n) ((a :: restPre).drop n) with
      | none => rw [hbrk_pre] at hcand; simp at hcand
      | some r =>
        rw [hbrk_pre] at hcand
        dsimp only at hcand
        cases hseg_pre : segmentOfPens 0 (some r) ((a :: restPre).take n) with
        | none => rw [hseg_pre] at hcand; simp at hcand
        | some seg0 =>
          rw [hseg_pre] at hcand
          cases hafter : (a :: restPre).drop n with
          | nil => rw [hafter] at hcand; simp at hcand
          | cons f tl =>
            rw [hafter] at hcand
            dsimp only at hcand
            set k := tl.length
            cases hcut_pre : (if r = .noGap then cutAtLand a.dir f tl k else some ⟨f, 0⟩) with
            | none => rw [hcut_pre] at hcand; simp at hcand
            | some c =>
              rw [hcut_pre] at hcand
              have hw_eq : w = ⟨⟨seg0, 0 + 0 + n, some k⟩, n, c⟩ := (Option.some.inj hcand).symm
              subst hw_eq
              have hn_le_t : n ≤ t := by omega
              have hn_mem_ps : n ∈ sizes ps.length := by
                simp only [sizes, List.mem_map, List.mem_range]
                exact ⟨m, by omega, rfl⟩
              have hhead_ps : ps.head? = some a := by
                cases hps : ps with
                | nil => simp [pre, hps] at hpre
                | cons x xs =>
                  simp only [pre, hps] at hpre
                  have ht_pos : 0 < t := by omega
                  rw [show t = (t - 1) + 1 by omega, List.take_succ_cons] at hpre
                  have hxa : x = a := (List.cons.inj hpre).1
                  subst hxa; rfl
              have hchunk_eq : (a :: restPre).take n = ps.take n := by
                rw [← hpre]; simp [pre, List.take_take, show min n t = n by omega]
              have hdrop_split : ps.drop n = (f :: tl) ++ ps.drop t := by
                have hsp := List.take_append_drop t ps
                have h2 := congrArg (List.drop n) hsp
                have h3 : (ps.take t ++ ps.drop t).drop n = (ps.take t).drop n ++ ps.drop t :=
                  List.drop_append_of_le_length (by rw [List.length_take_of_le ht_le]; omega)
                rw [h3] at h2
                have h4 : (ps.take t).drop n = f :: tl := by
                  change pre.drop n = f :: tl; rw [hpre, hafter]
                rw [h4] at h2; exact h2.symm
              have hnd_ps : CandNoBreakDiffLand a.dir (ps.take n) (ps.drop n) := ha.noBreakDiff a hhead_ps n hn_mem_ps
              have hnd_pre : CandNoBreakDiffLand a.dir ((a :: restPre).take n) (f :: tl) := by
                rw [hchunk_eq]
                exact candNoBreakDiffLand_prefix a.dir (ps.take n) (f :: tl) (ps.drop t) (hdrop_split ▸ hnd_ps)
              have hch_after : (f :: tl).IsChain links := (List.isChain_append.mp (hdrop_split ▸ ch.drop n)).1
              have hhg_after : geometry a.dir (f :: tl) := fun q hq =>
                hg a.dir q (List.mem_of_mem_drop (hdrop_split.symm ▸ List.mem_append_left _ hq))
              have hbrk_main_pre : segmentBreak .main a.dir (ps.take n) (f :: tl) = some r := by
                rw [← hchunk_eq, ← breakTieBase_eq_segmentBreak_main a.dir ((a :: restPre).take n) (f :: tl) hch_after hhg_after hnd_pre]
                rw [← hafter]; exact hbrk_pre
              have hbrk_main_ps : segmentBreak .main a.dir (ps.take n) (ps.drop n) = some r := by
                rw [hdrop_split]
                exact segmentBreak_append .main a.dir (ps.take n) (f :: tl) (ps.drop t) r hbrk_main_pre
              have hseg0_ps : segmentOfPens 0 (some r) (ps.take n) = some seg0 := by rwa [← hchunk_eq]
              obtain ⟨si, hsi, hfpI, _, _, _, hmoreI, hendI⟩ := segmentOfPens_shift_some i (some r) (ps.take n) seg0 hseg0_ps
              have hseg0_end : seg0.endedBy = some r := segmentOfPens_endedBy 0 (some r) _ seg0 hseg0_ps
              obtain ⟨htk0, _, _⟩ := segmentOfPens_spec hseg0_ps
              have hlen0 : 3 + seg0.more.length = n := by
                have h1 := congrArg List.length htk0
                simp only [List.length_take, List.length_cons] at h1
                omega
              have hnext_si : nextSegment .main i ps = some si := by
                cases hps : ps with
                | nil => simp [hps] at hhead_ps
                | cons x xs =>
                  rw [hps] at hhead_ps; cases hhead_ps
                  unfold nextSegment
                  dsimp only
                  have hcondF : (SegRuleConfig.main.pivot = .extremeVertex) = False := by decide
                  simp only [hcondF, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
                  have hfind_si : (sizes (a :: xs).length).findSome? (fun n' =>
                      let chunk := (a :: xs).take n'
                      match segmentBreak .main a.dir chunk ((a :: xs).drop n') with
                      | none => none
                      | reason@(some _) => segmentOfPens i reason chunk) = some si := by
                    apply findSome?_eq_some_of_mem _ (sizes (a :: xs).length) n si (hps ▸ hn_mem_ps)
                    · simp only [← hps, hbrk_main_ps, hsi]
                    · intro z hz _ hsplit
                      have hlt : z < n := sizes_order_prefix hz (hps ▸ hn_mem_ps) hsplit
                      have h0 := ha.noTimePos a _ (by rw [hps]; rfl) hw z (hps.symm ▸ hz) hlt
                      simp only [← hps] at ⊢
                      cases hbz : segmentBreak .main a.dir (ps.take z) (ps.drop z) with
                      | none => rfl
                      | some rz =>
                        rw [hbz] at h0
                        dsimp only at h0 ⊢
                        cases hsz : segmentOfPens i (some rz) (ps.take z) with
                        | none => rfl
                        | some _ =>
                          have := segmentOfPens_firstPen_shift i (some rz) (ps.take z)
                          rw [hsz, h0] at this; simp at this
                  change ((sizes (a :: xs).length).findSome? (fun n' =>
                    let chunk := (a :: xs).take n'
                    match segmentBreak .main a.dir chunk ((a :: xs).drop n') with
                    | none => none
                    | reason@(some _) => segmentOfPens i reason chunk)).orElse _ = some si
                  rw [hfind_si]; rfl
              have hc_eq : c = ⟨f, 0⟩ := by
                by_cases hrg : r = .noGap
                · subst hrg
                  rw [ite_eq_left rfl] at hcut_pre
                  have hmark0 : markTieBase a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (tl.take k) = 0 := by
                    rw [hafter] at hbrk_pre
                    unfold breakTieBase at hbrk_pre
                    cases hl : (stdFeatureSeq a.dir (featureSeq a.dir ((a :: restPre).take n))).getLast? with
                    | none => simp [hl] at hbrk_pre
                    | some l =>
                      cases htl : tl with
                      | nil => simp [hl, htl] at hbrk_pre
                      | cons s0 r2 =>
                        cases r2 with
                        | nil => simp [hl, htl] at hbrk_pre
                        | cons t0 r3 =>
                          simp only [hl, htl] at hbrk_pre
                          by_cases hg1 : (f.dir = a.dir || s0.dir ≠ a.dir || t0.dir = a.dir ||
                              !decide (overlapsList f.range [s0.range, t0.range])) = true
                          · rw [ite_eq_left hg1] at hbrk_pre; contradiction
                          rw [ite_eq_right hg1] at hbrk_pre
                          by_cases hg2 : (!advances a.dir (if a.dir = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
                          · rw [ite_eq_left hg2] at hbrk_pre; contradiction
                          rw [ite_eq_right hg2] at hbrk_pre
                          have hfd : f.dir ≠ a.dir := by intro h; apply hg1; simp [h]
                          by_cases hgap : hasFeatureGap l (elem f ((a :: restPre).take n).length)
                          · simp only [eq_true hgap, ite_true] at hbrk_pre
                            have := observeTieBase_kind _ _ _ _ _ _ _ _ _ _ _ hbrk_pre
                            contradiction
                          · simp only [eq_false hgap, ite_false] at hbrk_pre
                            unfold CandNoBreakDiffLand at hnd_pre
                            simp only [hl, htl, ite_eq_right hg1, ite_eq_right hg2, eq_false hgap, ite_false] at hnd_pre
                            rw [observeTieBase_noGap_eq_scanLand a.dir f (s0 :: t0 :: r3) _ _ (htl ▸ hch_after)
                              (htl ▸ hhg_after) hfd] at hbrk_pre
                            rw [← landIdx_spec a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 (s0 :: t0 :: r3)] at hbrk_pre
                            cases ht : landIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 (s0 :: t0 :: r3) with
                            | none => simp [ht] at hbrk_pre
                            | some kt =>
                              simp only [k, htl, List.take_length]
                              exact markTieBase_zero_of_noFirst_landIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 kt _ hnd_pre ht
                  unfold cutAtLand at hcut_pre
                  dsimp only at hcut_pre
                  rw [hmark0] at hcut_pre
                  simp at hcut_pre
                  exact hcut_pre.symm
                · rw [ite_eq_right hrg] at hcut_pre
                  exact (Option.some.inj hcut_pre).symm
              have hdrop_f : ps.drop n = f :: ps.drop (n + 1) := by
                have h1 : ps.drop n = f :: (tl ++ ps.drop t) := by rw [hdrop_split]; rfl
                have htl := congrArg List.tail h1
                simp only [List.tail_drop, List.tail_cons] at htl
                rw [h1, htl]
              have hred0 : (reduceB1 c seg0.endedBy k (ps.drop (n + 1))).2 = 0 := by
                simpa using ha.noConfirmAbsorb ⟨⟨seg0, 0 + 0 + n, some k⟩, n, c⟩ hw
              have hred_eq : reduceB1 c seg0.endedBy k (ps.drop (n + 1)) = (ps.drop n, 0) := by
                have hedit_id : ∀ (j : Nat) (xs : List (Pen P)), (edit1 j xs).2 = 0 → edit1 j xs = (xs, 0) := by
                  intro j xs
                  induction j generalizing xs with
                  | zero =>
                    cases xs with
                    | nil => intro _; rfl
                    | cons u us =>
                      intro h0
                      simp only [edit1] at h0 ⊢
                      cases us with
                      | nil => simp [sweep1, Cut.apply]
                      | cons v vs =>
                        cases vs with
                        | nil => simp [sweep1, Cut.apply]
                        | cons w ws =>
                          simp only [sweep1] at h0 ⊢
                          by_cases hinc : u.range.contains w.range
                          · rw [ite_eq_left hinc] at h0 ⊢
                            cases hsp : splice? u w with
                            | none => simp [Cut.apply]
                            | some g => rw [hsp] at h0; simp at h0
                          · rw [ite_eq_right hinc]; simp [Cut.apply]
                  | succ j ih =>
                    cases xs with
                    | nil => intro _; rfl
                    | cons u us =>
                      intro h0
                      simp only [edit1] at h0 ⊢
                      have hrec := ih us h0
                      rw [hrec]
                unfold reduceB1 at hred0 ⊢
                by_cases hng : seg0.endedBy = some .noGap
                · rw [ite_eq_left hng] at hred0 ⊢
                  have hc_app : c.apply (ps.drop (n + 1)) = ps.drop n := by
                    rw [hc_eq, Cut.apply, List.drop_zero, hdrop_f]
                  rw [hc_app] at hred0 ⊢
                  exact hedit_id _ _ hred0
                · rw [ite_eq_right hng]
                  rw [hc_eq, Cut.apply, List.drop_zero, hdrop_f]
              refine ⟨si, hnext_si, hendI, by rw [hendI, hseg0_end]; rfl, hfpI, by rw [hmoreI]; exact hlen0,
                by rw [hendI, hseg0_end]; exact hsi, by rw [hc_eq], by simpa using hred_eq⟩

/-- 沿余列递进的一步一检查一致域（任意宇宙 `P : Type u`）。 -/
def AgreePathLand : List (Pen P) → Nat → Prop
  | _, 0 => True
  | ps, fuel + 1 =>
    StepAgreeLand ps ∧
    match winnerLand 0 0 ps with
    | none => True
    | some w => AgreePathLand (ps.drop w.size) fuel

/-- 非递归全局充分条件（任意宇宙 `P : Type u`）：任意后缀都不触发四项成因。 -/
def GlobalAgreeLand (pens : List (Pen P)) : Prop :=
  ∀ j ≤ pens.length, StepAgreeLand (pens.drop j)

theorem agreePathLand_of_global (pens : List (Pen P)) (h : GlobalAgreeLand pens) :
    ∀ j fuel, j ≤ pens.length → AgreePathLand (pens.drop j) fuel := by
  intro j fuel
  induction fuel generalizing j with
  | zero => intro _; trivial
  | succ f ih =>
    intro hj
    refine ⟨h j hj, ?_⟩
    cases hw : winnerLand 0 0 (pens.drop j) with
    | none => trivial
    | some w =>
      dsimp only
      rw [List.drop_drop]
      have hle : j + w.size ≤ pens.length := by
        obtain ⟨t, ht, hat, _⟩ := (FM33.Stable.inits_clock _ (atTimeLand 0 0) w).mp hw
        unfold atTimeLand at hat
        cases hpre : (pens.drop j).take t with
        | nil => rw [hpre] at hat; simp at hat
        | cons a restPre =>
          rw [hpre] at hat
          dsimp only at hat
          obtain ⟨n, hn, hcand⟩ := List.exists_of_findSome?_eq_some hat
          simp only [sizes, List.mem_map, List.mem_range] at hn
          obtain ⟨m, hm, rfl⟩ := hn
          have hw_sz : w.size = 3 + 2 * m := by
            cases h1 : breakTieBase a.dir ((a :: restPre).take (3 + 2 * m)) ((a :: restPre).drop (3 + 2 * m)) with
            | none => rw [h1] at hcand; simp at hcand
            | some r =>
              rw [h1] at hcand; dsimp only at hcand
              cases h2 : segmentOfPens 0 (some r) ((a :: restPre).take (3 + 2 * m)) with
              | none => rw [h2] at hcand; simp at hcand
              | some seg0 =>
                rw [h2] at hcand
                cases h3 : (a :: restPre).drop (3 + 2 * m) with
                | nil => rw [h3] at hcand; simp at hcand
                | cons f tl =>
                  rw [h3] at hcand; dsimp only at hcand
                  cases h4 : (if r = .noGap then cutAtLand a.dir f tl tl.length else some ⟨f, 0⟩) with
                  | none => rw [h4] at hcand; simp at hcand
                  | some c => rw [h4] at hcand; cases hcand; rfl
          have hlen_pre : (a :: restPre).length = t := by rw [← hpre]; exact List.length_take_of_le ht
          rw [List.length_drop] at ht
          omega
      exact ih (j + w.size) hle

private theorem walk_agree_main_land (pens : List (Pen P)) (i fuel : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens)
    (hi : i ≤ pens.length) (hfuel : (pens.drop i).length ≤ fuel)
    (hap : AgreePathLand (pens.drop i) fuel) :
    (walkLand (i + ·) (pens.drop i) fuel).filterMap (rawSegmentOfRowLand pens) =
      segmentTrace.walk .main i (pens.drop i) fuel := by
  induction fuel generalizing i with
  | zero =>
    simp [walkLand, walkLandWith, segmentTrace.walk]
  | succ f ih =>
    have hch_i : (pens.drop i).IsChain links := ch.drop i
    have hhg_i : ∀ d', geometry d' (pens.drop i) := fun d' q hq => hg d' q (List.mem_of_mem_drop hq)
    obtain ⟨hsa, hnext_ap⟩ := hap
    have hsync := step_agree_sync_land i (pens.drop i) hch_i hhg_i hsa
    simp only [walkLand, walkLandWith, segmentTrace.walk]
    cases hw : winnerLand 0 0 (pens.drop i) with
    | none =>
      rw [hw] at hsync
      obtain ⟨hsome, hnone⟩ := hsync
      cases hns : nextSegment .main i (pens.drop i) with
      | none =>
        have ho := hnone hns
        simp [ho]
      | some s =>
        obtain ⟨hend_none, r, ho, hseg_i⟩ := hsome s hns
        simp only [ho, Option.toList_some, List.map_cons, List.map_nil, List.filterMap_cons,
          List.filterMap_nil, hend_none, Option.isSome_none, Bool.false_eq_true, ite_false]
        have hraw_eq : rawSegmentOfRowLand pens (rowAt (i + ·) r) = some s := by
          unfold rawSegmentOfRowLand rawSlice
          have hend0 : r.seg.endedBy = none := by
            unfold openRow at ho
            obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some ho
            cases h0 : segmentOfPens 0 none ((pens.drop i).take n) with
            | none => simp [h0] at hn
            | some s0 =>
              rw [h0] at hn; simp only [Option.map_some, Option.some.injEq] at hn
              subst hn; exact (segmentOfPens_spec h0).2.2
          simp only [rowAt, hend0, Nat.add_zero, Nat.add_sub_cancel_left]
          exact hseg_i
        rw [hraw_eq]
    | some w =>
      rw [hw] at hsync hnext_ap
      obtain ⟨s, hns, hend_eq, hend_some, _, hlen_eq, hseg_i, hextra0, hred_eq⟩ := hsync
      rw [hns]
      simp only [hend_some, ite_true, hlen_eq]
      have hraw_eq : rawSegmentOfRowLand pens (rowAt (i + ·) w.row) = some s := by
        unfold rawSegmentOfRowLand rawSlice
        have hev : w.row.endVertex = w.size := by
          obtain ⟨_, _, hat, _⟩ := (FM33.Stable.inits_clock _ (atTimeLand 0 0) w).mp hw
          unfold atTimeLand at hat
          cases hpre : (pens.drop i).take _ with
          | nil => rw [hpre] at hat; simp at hat
          | cons a restPre =>
            rw [hpre] at hat; dsimp only at hat
            obtain ⟨n, _, hcand⟩ := List.exists_of_findSome?_eq_some hat
            cases h1 : breakTieBase a.dir ((a :: restPre).take n) ((a :: restPre).drop n) with
            | none => rw [h1] at hcand; simp at hcand
            | some r =>
              rw [h1] at hcand; dsimp only at hcand
              cases h2 : segmentOfPens 0 (some r) ((a :: restPre).take n) with
              | none => rw [h2] at hcand; simp at hcand
              | some seg0 =>
                rw [h2] at hcand
                cases h3 : (a :: restPre).drop n with
                | nil => rw [h3] at hcand; simp at hcand
                | cons f tl =>
                  rw [h3] at hcand; dsimp only at hcand
                  cases h4 : (if r = .noGap then cutAtLand a.dir f tl tl.length else some ⟨f, 0⟩) with
                  | none => rw [h4] at hcand; simp at hcand
                  | some c => rw [h4] at hcand; cases hcand; simp
        simp only [rowAt, hev, Nat.add_zero, Nat.add_sub_cancel_left]
        rw [← hend_eq]
        exact hseg_i
      rw [hred_eq]
      dsimp only
      rw [List.filterMap_cons, hraw_eq]
      dsimp only
      congr 1
      have hshift_eq : shift (i + ·) w.size w.cut.extra (w.row.confirmIdx.getD 0 - w.cut.extra) 0 =
          ((i + w.size) + ·) := by
        funext v
        simp [shift, hextra0, Nat.add_assoc]
      rw [hshift_eq, List.drop_drop]
      have hsz3 : 3 ≤ w.size := by omega
      have hle_i : i + w.size ≤ pens.length := by
        have hlen_s : (pens.drop i).take w.size = s.a :: s.b :: s.c :: s.more :=
          (segmentOfPens_spec hseg_i).1
        have h1 := congrArg List.length hlen_s
        simp only [List.length_take, List.length_drop, List.length_cons] at h1
        omega
      have hfuel' : (pens.drop (i + w.size)).length ≤ f := by
        simp only [List.length_drop] at hfuel ⊢; omega
      exact ih (i + w.size) hle_i hfuel' (by rw [← List.drop_drop]; exact hnext_ap)

/-- **C.3 一致域主定理（沿轨迹版，任意宇宙 `P : Type u`）**：
在共端链、双向几何与合法起点下，只要沿途不触发四项被逼成因（`AgreePathLand`），
`segLandTrace pens start = segmentTrace .main pens start`（`List (Segment P)` 逐字段相等）。 -/
theorem segLandTrace_eq_main_of_agreePath (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hap : AgreePathLand (pens.drop start) (pens.drop start).length) :
    segLandTrace pens start = segmentTrace .main pens start :=
  walk_agree_main_land pens start (pens.drop start).length ch hg hs (le_refl _) hap

/-- **C.3 一致域主定理（全局非递归版，任意宇宙 `P : Type u`）**：
满足 `GlobalAgreeLand pens` 时，对任意合法起点 `start ≤ pens.length`，
`segLandTrace pens start = segmentTrace .main pens start`。 -/
theorem segLandTrace_eq_main_of_globalAgree (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hga : GlobalAgreeLand pens) :
    segLandTrace pens start = segmentTrace .main pens start :=
  segLandTrace_eq_main_of_agreePath pens start ch hg hs (agreePathLand_of_global pens hga start _ hs)

/-- **C.3 推论（摘要一致，任意宇宙 `P : Type u`）**。 -/
theorem runSegLand_eq_main_of_agreePath (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hap : AgreePathLand (pens.drop start) (pens.drop start).length) :
    runSegLand pens start = runC1 pens start := by
  rw [← FM33.SegLand.Main.segLandTrace_proj_eq pens start ch hg hs]
  rw [segLandTrace_eq_main_of_agreePath pens start ch hg hs hap]
  rfl

end FM33.SegLand.Relations

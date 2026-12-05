import ChanExplore.Combo
import ChanExplore.OldDoctrine
import ChanExplore.RawMain
import ChanExplore.AbsorbProof
import ChanExplore.AbsorbBProof

namespace FM33.Reconcile7179

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33
open FM33.Absorb (Cut splice? cutAt reduce locate_all cut_located dir_next other_dir
  chain_first_le splice_ready not_adv_flip_iff lift_stop adv_flip_not_adv fracIdx_lower A2)

variable {P : Type _} [LinearOrder P]

/-! ## 一、第 71 课直白谓词 `Rule71`（逐句对应 `071:30` 与 `071:32`，不含任何并入） -/

/-- `071:32` 的后续扫描：给定第一笔开始位置 `startPos` 与结束位置 `endPos`，
顺次检查后续每一笔最终是先严格破第一笔结束位置（新段成立，返回 `true`），
还是先严格破第一笔开始位置（旧段延续，返回 `false`）。若遍历完仍未分胜负，尚未确认（返回 `false`）。 -/
def firstBreak (d : Dir) (startPos endPos : P) : List (Pen P) → Bool
  | [] => false
  | p :: ps =>
    let price := p.stop.pivot.extreme
    if advances d startPos price then
      false
    else if p.dir ≠ d && advances d.flip endPos price then
      true
    else
      firstBreak d startPos endPos ps

/-- `071:30` 与 `071:32` 直接作用于转折点之后笔列 `after` 的判法（不含任何包含处理或并入）：
1. 从转折点起至少延伸出三笔 `f :: s :: t :: rest`，方向依次为与原段相反、同向、相反；
2. 若第二笔 `s` 或第三笔 `t` 先严格破第一笔开始位置 `startPos`，则旧段延续（`false`）；
3. 若第三笔 `t` 严格破第一笔结束位置 `endPos`（`071:30`），则新段一定形成（`true`）；
4. 若第三笔 `t` 完全在第一笔 `f` 的闭区间范围内（`071:32`），则由 `firstBreak` 看后续最终先破终点还是先破起点。 -/
def rule71After (d : Dir) : List (Pen P) → Bool
  | f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d then
      false
    else
      let startPos := f.start.pivot.extreme
      let endPos := f.stop.pivot.extreme
      if advances d startPos s.stop.pivot.extreme then
        false
      else if advances d startPos t.stop.pivot.extreme then
        false
      else if advances d.flip endPos t.stop.pivot.extreme then
        true
      else if f.range.contains t.range then
        firstBreak d startPos endPos rest
      else
        false
  | _ => false

/-- `Rule71`：输入原段方向 `d`、任意笔列 `pens` 与转折点下标 `pivot`，
直接对 `pens.drop pivot` 应用 `071:30` 与 `071:32` 的判法。 -/
def Rule71 (d : Dir) (pens : List (Pen P)) (pivot : Nat) : Bool :=
  rule71After d (pens.drop pivot)

/-- 去并列修正版：在 `firstBreak` 中要求破第一笔终点的反向笔起点不与转折点 `startPos` 并列
（对应特征序列严格顶/底分型排除平顶/平底）。 -/
def firstBreakNoTie (d : Dir) (startPos endPos : P) : List (Pen P) → Bool
  | [] => false
  | p :: ps =>
    let price := p.stop.pivot.extreme
    if advances d startPos price then
      false
    else if p.dir ≠ d && p.start.pivot.extreme ≠ startPos && advances d.flip endPos price then
      true
    else
      firstBreakNoTie d startPos endPos ps

def rule71AfterNoTie (d : Dir) : List (Pen P) → Bool
  | f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d then
      false
    else
      let startPos := f.start.pivot.extreme
      let endPos := f.stop.pivot.extreme
      if advances d startPos s.stop.pivot.extreme then
        false
      else if advances d startPos t.stop.pivot.extreme then
        false
      else if t.start.pivot.extreme ≠ startPos && advances d.flip endPos t.stop.pivot.extreme then
        true
      else
        firstBreakNoTie d startPos endPos rest
  | _ => false

/-! ## 二、`Rule71` 与现行主线第一种情况判据的关系 -/

theorem firstBreak_iff_scanMain (d : Dir) (startPos endPos : P) (xs : List (Pen P)) :
    firstBreak d startPos endPos xs = true ↔ scanMain d startPos endPos xs = some .noGap := by
  induction xs with
  | nil => simp [firstBreak, scanMain]
  | cons p ps ih =>
    simp only [firstBreak, scanMain]
    by_cases h1 : advances d startPos p.stop.pivot.extreme = true
    · simp [h1]
    · have h1f : advances d startPos p.stop.pivot.extreme = false := Bool.eq_false_iff.mpr h1
      by_cases h2 : p.dir ≠ d ∧ advances d.flip endPos p.stop.pivot.extreme = true
      · simp [h1f, h2.1, h2.2]
      · simp [h1f, h2, ih]

private theorem third_contained_when_unbroken (d : Dir) (f s t : Pen P)
    (hlink : s.stop.pivot = t.start.pivot)
    (hf : fits d f) (ht : fits d t)
    (hs : advances d f.start.pivot.extreme s.stop.pivot.extreme = false)
    (htb : advances d.flip f.stop.pivot.extreme t.stop.pivot.extreme = false) :
    f.range.contains t.range := by
  obtain ⟨hfn, hff⟩ := hf
  obtain ⟨htn, htf⟩ := ht
  cases d <;> simp only [near, far, advances, Dir.flip, Bar.contains] at hfn hff htn htf hs htb ⊢ <;>
    rw [hlink] at hs <;> grind

theorem rule71After_iff_scanMain (d : Dir) (f s t : Pen P) (rest : List (Pen P))
    (hch : (f :: s :: t :: rest).IsChain follows)
    (hgeo : geometry d (f :: s :: t :: rest))
    (hf : f.dir ≠ d) :
    rule71After d (f :: s :: t :: rest) = true ↔
      scanMain d f.start.pivot.extreme f.stop.pivot.extreme (s :: t :: rest) = some .noGap := by
  obtain ⟨⟨hfs_dir, _⟩, hst_chain⟩ := List.isChain_cons_cons.mp hch
  obtain ⟨⟨hst_dir, hst_link⟩, _⟩ := List.isChain_cons_cons.mp hst_chain
  have hs_dir : s.dir = d := other_dir hfs_dir hf
  have ht_dir : t.dir ≠ d := by
    intro heq
    exact hst_dir (hs_dir.trans heq.symm)
  have hfit_f : fits d f := hgeo f (by simp) hf
  have hfit_t : fits d t := hgeo t (by simp) ht_dir
  have hcond : (decide (f.dir = d) || decide (s.dir ≠ d) || decide (t.dir = d)) = false := by
    simp [hf, hs_dir, ht_dir]
  simp only [rule71After, hcond, Bool.false_eq_true, ite_false]
  by_cases hs : advances d f.start.pivot.extreme s.stop.pivot.extreme = true
  · simp [scanMain, hs]
  · have hsf : advances d f.start.pivot.extreme s.stop.pivot.extreme = false :=
      Bool.eq_false_iff.mpr hs
    by_cases ht1 : advances d f.start.pivot.extreme t.stop.pivot.extreme = true
    · simp [scanMain, hsf, hs_dir, ht1]
    · have ht1f : advances d f.start.pivot.extreme t.stop.pivot.extreme = false :=
        Bool.eq_false_iff.mpr ht1
      by_cases ht2 : advances d.flip f.stop.pivot.extreme t.stop.pivot.extreme = true
      · simp [scanMain, hsf, hs_dir, ht1f, ht_dir, ht2]
      · have ht2f : advances d.flip f.stop.pivot.extreme t.stop.pivot.extreme = false :=
          Bool.eq_false_iff.mpr ht2
        have hcont : f.range.contains t.range :=
          third_contained_when_unbroken d f s t hst_link hfit_f hfit_t hsf ht2f
        simp [scanMain, hsf, hs_dir, ht1f, ht_dir, ht2f, hcont, firstBreak_iff_scanMain]

/-- B.2 定理一（观察器层）：在交替共端与方向几何下，`rule71After` 与现行主线第一种情况观察器
`observeBreak d .noGap` 完全等价（有并列也等价）。 -/
theorem rule71After_iff_observeBreak_noGap (d : Dir) (f s t : Pen P) (rest : List (Pen P))
    (i j : Nat)
    (hch : (f :: s :: t :: rest).IsChain follows)
    (hgeo : geometry d (f :: s :: t :: rest))
    (hf : f.dir ≠ d) :
    rule71After d (f :: s :: t :: rest) = true ↔
      observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false
        (s :: t :: rest) = some .noGap := by
  rw [T1 d f (s :: t :: rest) i j hch hf]
  exact rule71After_iff_scanMain d f s t rest hch hgeo hf

/-- 第一种情况入口门（对应 `Segment.segmentBreak` 与 `Combo.breakPure81` 共用的前置检查）：
前段末标准特征元素 `l` 存在，转折点后至少三笔 `f :: s :: t :: rest` 方向依次为反、同、反且三笔重叠，
转折点 `tip` 严格推进前段末特征 `l`，且 `l` 与首笔 `f` 无缺口。 -/
def Case1Gate (d : Dir) (before after : List (Pen P)) : Prop :=
  ∃ (l : FeatureElem P) (f s t : Pen P) (rest : List (Pen P)),
    (stdFeatureSeq d (featureSeq d before)).getLast? = some l ∧
    after = f :: s :: t :: rest ∧
    f.dir ≠ d ∧ s.dir = d ∧ t.dir ≠ d ∧
    overlapsList f.range [s.range, t.range] ∧
    advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme = true ∧
    ¬ hasFeatureGap l (elem f before.length)

/-- B.2 定理一（完整入口层）：在第一种情况入口门、交替共端与方向几何下，
`Rule71` 直接作用在原始笔列上与现行主线 `segmentBreak .main` 完全等价（有并列也等价）。 -/
theorem rule71_iff_segmentBreak_main_noGap (d : Dir) (pens : List (Pen P)) (pivot : Nat)
    (hgate : Case1Gate d (pens.take pivot) (pens.drop pivot))
    (hch : (pens.drop pivot).IsChain follows)
    (hgeo : geometry d (pens.drop pivot)) :
    Rule71 d pens pivot = true ↔
      segmentBreak .main d (pens.take pivot) (pens.drop pivot) = some .noGap := by
  obtain ⟨l, f, s, t, rest, hl, hafter, hf, hs, ht, hov, hadv, hnogap⟩ := hgate
  unfold Rule71
  rw [hafter] at hch hgeo ⊢
  have hseg : segmentBreak .main d (pens.take pivot) (f :: s :: t :: rest) =
      observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme
        ((pens.take pivot).length + 1) [elem f (pens.take pivot).length] [] false false (s :: t :: rest) := by
    unfold segmentBreak
    rw [hl]
    have hov_b : decide (overlapsList f.range [s.range, t.range]) = true := decide_eq_true hov
    have hf_b : decide (f.dir = d) = false := decide_eq_false hf
    have hs_b : decide (s.dir ≠ d) = false := decide_eq_false (not_not.mpr hs)
    have ht_b : decide (t.dir = d) = false := decide_eq_false ht
    have hcond : (decide (f.dir = d) || decide (s.dir ≠ d) || decide (t.dir = d) ||
        !decide (overlapsList f.range [s.range, t.range])) = false := by
      simp only [hf_b, hs_b, ht_b, hov_b, Bool.or_false, Bool.not_true]
    have hmode : (if hasFeatureGap l ⟨f.range, ⟨(pens.take pivot).length, (pens.take pivot).length, Nat.le_refl _⟩⟩
        then SegTermKind.secondFractal else SegTermKind.noGap) = SegTermKind.noGap :=
      ite_eq_right hnogap
    simp only [hcond, Bool.false_eq_true, ite_false, hadv, Bool.not_true, hmode,
      SegRuleConfig.main, elem]
    rfl
  rw [hseg]
  exact rule71After_iff_observeBreak_noGap d f s t rest ((pens.take pivot).length + 1)
    (pens.take pivot).length hch hgeo hf

/-! ## 三、`Rule71` 与旧教义 §7.1 第 4 条单点状态机的关系 -/

section OldDoctrineRel

open FM33.OldDoctrine

/-- 旧教义 §7.1 第 1、3、4 条针对指定无缺口峰候选 `(a, b)` 的单点第一特征序列状态机：
从已有 `[a, b]` 的 `FirstState` 出发，按 `OldDoctrine.scanOneLoop` 的方式跳过顺向笔、
对反向笔调用 `OldDoctrine.appendFeature`，每步检查 `std[2]?` 是否满足 `OldDoctrine.caseOneConfirms d a b c`。 -/
def oldCase1Loop (d : Dir) (a b : OldFeatElem P) (cursor : Nat) (st : FirstState P) :
    List (Pen P) → Bool
  | [] => false
  | p :: ps =>
    if p.dir = d then
      oldCase1Loop d a b (cursor + 1) st ps
    else
      let st' := appendFeature st cursor p
      match st'.std[2]? with
      | some c =>
        if caseOneConfirms d a b c then true
        else oldCase1Loop d a b (cursor + 1) st' ps
      | none => oldCase1Loop d a b (cursor + 1) st' ps

def oldCase1Single (d : Dir) (a : OldFeatElem P) (f : Pen P) (pivot : Nat) (initDir : Dir)
    (xs : List (Pen P)) : Bool :=
  let b : OldFeatElem P := ⟨f.range.hi, f.range.lo, pivot⟩
  let st0 : FirstState P := ⟨d, [a, b], initDir, 0, none, false, []⟩
  oldCase1Loop d a b (pivot + 1) st0 xs

private def killedInv (d : Dir) (a b : OldFeatElem P) (st : FirstState P) : Prop :=
  st.segDir = d ∧
  ∃ c tail, st.std = a :: b :: c :: tail ∧
    isPeak d b c = true

private theorem appendFeature_segDir (st : FirstState P) (cursor : Nat) (p : Pen P) :
    (appendFeature st cursor p).segDir = st.segDir := by
  unfold appendFeature
  cases st.std.reverse with
  | nil => rfl
  | cons last revInit =>
    dsimp only
    split_ifs <;> rfl

private theorem appendFeature_preserves_killed (d : Dir) (a b : OldFeatElem P)
    (st : FirstState P) (cursor : Nat) (p : Pen P)
    (hinv : killedInv d a b st) :
    killedInv d a b (appendFeature st cursor p) := by
  obtain ⟨hdir, c, tail, hstd, hpeak⟩ := hinv
  refine ⟨(appendFeature_segDir st cursor p).trans hdir, ?_⟩
  cases tail with
  | nil =>
    have hrev : st.std.reverse = c :: b :: [a] := by simp [hstd]
    unfold appendFeature
    rw [hrev]
    dsimp only
    set leftInc := decide (p.range.hi ≤ c.high ∧ c.low ≤ p.range.lo)
    set rightInc := decide (c.high ≤ p.range.hi ∧ p.range.lo ≤ c.low)
    set moreExtreme := if st.segDir = .up then decide (c.high < p.range.hi) else decide (p.range.lo < c.low)
    set tieExtreme := if st.segDir = .up then decide (p.range.hi = c.high) else decide (p.range.lo = c.low)
    set peak := isPeak st.segDir b c
    set gapAB := peak && hasGapAB st.segDir b c
    by_cases hinc : (leftInc || rightInc) = true
    · rw [ite_eq_left hinc]
      by_cases hr1 : (rightInc && moreExtreme) = true
      · rw [ite_eq_left hr1]
        exact ⟨c, [⟨p.range.hi, p.range.lo, cursor⟩], by simp [hstd], hpeak⟩
      · rw [ite_eq_right hr1]
        by_cases htie : (rightInc && tieExtreme && !leftInc && peak && !gapAB) = true
        · rw [ite_eq_left htie]
          exact ⟨c, [⟨p.range.hi, p.range.lo, cursor⟩], by simp [hstd], hpeak⟩
        · rw [ite_eq_right htie]
          by_cases hr2 : (peak && (!gapAB || !leftInc)) = true
          · rw [ite_eq_left hr2]
            exact ⟨c, [], hstd, hpeak⟩
          · rw [ite_eq_right hr2]
            have hpeak_t : peak = true := by simpa [peak, hdir] using hpeak
            have hgap_left : hasGapAB d b c = true ∧ (p.range.hi ≤ c.high ∧ c.low ≤ p.range.lo) := by
              simp only [gapAB, hpeak_t, Bool.true_and, Bool.or_eq_true,
                Bool.not_eq_true', not_or] at hr2
              exact ⟨by simpa [hdir] using hr2.1, by simpa [leftInc] using hr2.2⟩
            refine ⟨⟨(if st.dirState = .up then (max c.high p.range.hi, max c.low p.range.lo)
                else (min c.high p.range.hi, min c.low p.range.lo)).1,
              (if st.dirState = .up then (max c.high p.range.hi, max c.low p.range.lo)
                else (min c.high p.range.hi, min c.low p.range.lo)).2,
              if peak then c.strokeIdx else cursor⟩, [], by simp [peak], ?_⟩
            obtain ⟨hgap, hhi_le, hlo_le⟩ := hgap_left
            have hp_ord : p.range.lo ≤ p.range.hi := p.range.ordered
            cases hd : d <;> cases hds : st.dirState <;>
              simp_all [isPeak, hasGapAB] <;> grind
    · rw [ite_eq_right hinc]
      exact ⟨c, [⟨p.range.hi, p.range.lo, cursor⟩], by simp [hstd], hpeak⟩
  | cons d0 ds =>
    have hne : (d0 :: ds) ≠ [] := List.cons_ne_nil _ _
    have hsplit_tail : (d0 :: ds).dropLast ++ [(d0 :: ds).getLast hne] = d0 :: ds :=
      List.dropLast_append_getLast hne
    have hsplit : st.std = (a :: b :: c :: (d0 :: ds).dropLast) ++ [(d0 :: ds).getLast hne] := by
      rw [hstd]
      simpa [List.cons_append] using congrArg (fun l => a :: b :: c :: l) hsplit_tail.symm
    have hrev : st.std.reverse = (d0 :: ds).getLast hne :: (a :: b :: c :: (d0 :: ds).dropLast).reverse := by
      rw [hsplit, List.reverse_append]
      simp
    unfold appendFeature
    rw [hrev]
    dsimp only
    split_ifs <;> (simp only [hstd, List.reverse_reverse, List.cons_append]; exact ⟨c, _, rfl, hpeak⟩)

private theorem oldCase1Loop_false_of_killed (d : Dir) (a b : OldFeatElem P) (cursor : Nat)
    (st : FirstState P) (xs : List (Pen P))
    (hinv : killedInv d a b st) :
    oldCase1Loop d a b cursor st xs = false := by
  induction xs generalizing cursor st with
  | nil => rfl
  | cons p ps ih =>
    unfold oldCase1Loop
    split_ifs with hp
    · exact ih (cursor + 1) st hinv
    · have hinv' := appendFeature_preserves_killed d a b st cursor p hinv
      have hdir' := hinv'.1
      obtain ⟨_, c, tail, hstd', hpeak'⟩ := hinv'
      have hc : (appendFeature st cursor p).std[2]? = some c := by simp [hstd']
      have hfail : caseOneConfirms d a b c = false := by
        cases d <;> simp_all [isPeak, caseOneConfirms]
      simp [hc, hfail, ih (cursor + 1) _ ⟨hdir', c, tail, hstd', hpeak'⟩]

private theorem oldCase1Loop_iff_scanMain_aux (d : Dir) (a : OldFeatElem P) (f prev : Pen P)
    (cursor pivot : Nat) (st : FirstState P) (xs : List (Pen P))
    (hb_eq : st.std = [a, ⟨f.range.hi, f.range.lo, pivot⟩])
    (hdir : st.segDir = d)
    (hpeak : isPeak d a ⟨f.range.hi, f.range.lo, pivot⟩ = true)
    (hnogap : hasGapAB d a ⟨f.range.hi, f.range.lo, pivot⟩ = false)
    (hfit_f : fits d f)
    (hprev : prev.dir = d → advances d f.start.pivot.extreme prev.stop.pivot.extreme = false)
    (hch : (prev :: xs).IsChain follows)
    (hgeo : geometry d xs) :
    oldCase1Loop d a ⟨f.range.hi, f.range.lo, pivot⟩ cursor st xs = true ↔
      scanMain d f.start.pivot.extreme f.stop.pivot.extreme xs = some .noGap := by
  induction xs generalizing prev cursor st with
  | nil => simp [oldCase1Loop, scanMain]
  | cons p ps ih =>
    obtain ⟨⟨hprev_dir, hprev_link⟩, hch'⟩ := List.isChain_cons_cons.mp hch
    have hgeo' : geometry d ps := fun q hq => hgeo q (List.mem_cons_of_mem _ hq)
    by_cases hp_dir : p.dir = d
    · by_cases habort : advances d f.start.pivot.extreme p.stop.pivot.extreme = true
      · have hscan : scanMain d f.start.pivot.extreme f.stop.pivot.extreme (p :: ps) = none := by
          simp [scanMain, habort]
        rw [hscan]
        simp only [oldCase1Loop, hp_dir, ite_true, reduceCtorEq, iff_false, Bool.not_eq_true]
        cases ps with
        | nil => rfl
        | cons q qs =>
          obtain ⟨⟨hpq_dir, hpq_link⟩, _⟩ := List.isChain_cons_cons.mp hch'
          have hq_rev : q.dir ≠ d := by
            intro hq; exact hpq_dir (hp_dir.trans hq.symm)
          unfold oldCase1Loop
          rw [ite_eq_right hq_rev]
          have hpeak_bq : isPeak d ⟨f.range.hi, f.range.lo, pivot⟩ ⟨q.range.hi, q.range.lo, cursor + 1⟩ = true := by
            obtain ⟨hfn, _⟩ := hfit_f
            have hq_start : q.start.pivot.extreme = p.stop.pivot.extreme := by
              simpa using congrArg LocalFractal.extreme hpq_link.symm
            cases d <;> simp only [isPeak, near, advances, Pen.range] at hfn habort ⊢ <;> grind
          have hrev_st : st.std.reverse = [⟨f.range.hi, f.range.lo, pivot⟩, a] := by simp [hb_eq]
          have hstd_q : (appendFeature st (cursor + 1) q).std =
              [a, ⟨f.range.hi, f.range.lo, pivot⟩, ⟨q.range.hi, q.range.lo, cursor + 1⟩] := by
            unfold appendFeature
            rw [hrev_st]
            dsimp only
            split
            · have hr1 : (decide (f.range.hi ≤ q.range.hi ∧ q.range.lo ≤ f.range.lo) &&
                  (if st.segDir = .up then decide (f.range.hi < q.range.hi) else decide (q.range.lo < f.range.lo))) = true := by
                cases d <;> simp_all [isPeak] <;> grind
              rw [ite_eq_left hr1]
              simp [hb_eq]
            · simp [hb_eq]
          have hfail : caseOneConfirms d a ⟨f.range.hi, f.range.lo, pivot⟩ ⟨q.range.hi, q.range.lo, cursor + 1⟩ = false := by
            cases d <;> simp_all [isPeak, caseOneConfirms]
          have hkill : killedInv d a ⟨f.range.hi, f.range.lo, pivot⟩ (appendFeature st (cursor + 1) q) :=
            ⟨(appendFeature_segDir st (cursor + 1) q).trans hdir, ⟨q.range.hi, q.range.lo, cursor + 1⟩, [], hstd_q, hpeak_bq⟩
          have hc : (appendFeature st (cursor + 1) q).std[2]? = some ⟨q.range.hi, q.range.lo, cursor + 1⟩ := by
            simp [hstd_q]
          simp [hc, hfail, oldCase1Loop_false_of_killed d a ⟨f.range.hi, f.range.lo, pivot⟩ (cursor + 2) _ qs hkill]
      · have habort_f : advances d f.start.pivot.extreme p.stop.pivot.extreme = false :=
          Bool.eq_false_iff.mpr habort
        simp only [oldCase1Loop, scanMain, hp_dir, ite_true, habort_f, Bool.false_eq_true, ite_false,
          ne_eq, not_true_eq_false, false_and]
        exact ih p (cursor + 1) st hb_eq hdir (fun _ => habort_f) hch' hgeo'
    · have hprev_d : prev.dir = d := other_dir hprev_dir.symm hp_dir
      have hp_start_cap : advances d f.start.pivot.extreme p.start.pivot.extreme = false := by
        have h := hprev hprev_d
        rwa [hprev_link] at h
      have hfit_p : fits d p := hgeo p (by simp) hp_dir
      have hp_stop_cap : advances d f.start.pivot.extreme p.stop.pivot.extreme = false := by
        obtain ⟨hpn, hpf⟩ := hfit_p
        have hord := p.range.ordered
        cases d <;> simp_all [near, far, advances] <;> grind
      have hrev_st : st.std.reverse = [⟨f.range.hi, f.range.lo, pivot⟩, a] := by simp [hb_eq]
      by_cases hbr : advances d.flip f.stop.pivot.extreme p.stop.pivot.extreme = true
      · have hscan : scanMain d f.start.pivot.extreme f.stop.pivot.extreme (p :: ps) = some .noGap := by
          simp [scanMain, hp_stop_cap, hp_dir, hbr]
        rw [hscan]
        simp only [iff_true]
        unfold oldCase1Loop
        rw [ite_eq_right hp_dir]
        have hstd_p : (appendFeature st cursor p).std =
            [a, ⟨f.range.hi, f.range.lo, pivot⟩, ⟨p.range.hi, p.range.lo, cursor⟩] := by
          unfold appendFeature
          rw [hrev_st]
          dsimp only
          obtain ⟨hfn, hff⟩ := hfit_f
          obtain ⟨hpn, hpf⟩ := hfit_p
          split
          · have hnot_r1 : (decide (f.range.hi ≤ p.range.hi ∧ p.range.lo ≤ f.range.lo) &&
                (if st.segDir = .up then decide (f.range.hi < p.range.hi) else decide (p.range.lo < f.range.lo))) = false := by
              cases d <;> simp_all [near, far, advances, Dir.flip]
            simp only [hnot_r1, Bool.false_eq_true, ite_false]
            have htie1 : (decide (f.range.hi ≤ p.range.hi ∧ p.range.lo ≤ f.range.lo) &&
                (if st.segDir = .up then decide (p.range.hi = f.range.hi) else decide (p.range.lo = f.range.lo)) &&
                !decide (p.range.hi ≤ f.range.hi ∧ f.range.lo ≤ p.range.lo) &&
                isPeak st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩ &&
                !(isPeak st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩ &&
                  hasGapAB st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩)) = true := by
              cases d <;> simp_all [near, far, advances, Dir.flip] <;> grind
            rw [ite_eq_left htie1]
            simp [hb_eq]
          · simp [hb_eq]
        have hconf : caseOneConfirms d a ⟨f.range.hi, f.range.lo, pivot⟩ ⟨p.range.hi, p.range.lo, cursor⟩ = true := by
          obtain ⟨hfn, hff⟩ := hfit_f
          obtain ⟨hpn, hpf⟩ := hfit_p
          cases d <;> simp_all [isPeak, caseOneConfirms, near, far, advances, Dir.flip]
        have hc : (appendFeature st cursor p).std[2]? = some ⟨p.range.hi, p.range.lo, cursor⟩ := by
          simp [hstd_p]
        simp [hc, hconf]
      · have hbr_f : advances d.flip f.stop.pivot.extreme p.stop.pivot.extreme = false :=
          Bool.eq_false_iff.mpr hbr
        have happ_eq : appendFeature st cursor p = st := by
          unfold appendFeature
          rw [hrev_st]
          dsimp only
          obtain ⟨hfn, hff⟩ := hfit_f
          obtain ⟨hpn, hpf⟩ := hfit_p
          have hleft : decide (p.range.hi ≤ f.range.hi ∧ f.range.lo ≤ p.range.lo) = true := by
            cases d <;> simp_all [near, far, advances, Dir.flip]
          have hinc : (decide (p.range.hi ≤ f.range.hi ∧ f.range.lo ≤ p.range.lo) ||
              decide (f.range.hi ≤ p.range.hi ∧ p.range.lo ≤ f.range.lo)) = true := by
            simp [hleft]
          rw [ite_eq_left hinc]
          have hnot_r1 : (decide (f.range.hi ≤ p.range.hi ∧ p.range.lo ≤ f.range.lo) &&
              (if st.segDir = .up then decide (f.range.hi < p.range.hi) else decide (p.range.lo < f.range.lo))) = false := by
            cases d <;> simp_all [near, far, advances, Dir.flip]
          simp only [hnot_r1, Bool.false_eq_true, ite_false]
          have hnot_tie1 : (decide (f.range.hi ≤ p.range.hi ∧ p.range.lo ≤ f.range.lo) &&
              (if st.segDir = .up then decide (p.range.hi = f.range.hi) else decide (p.range.lo = f.range.lo)) &&
              !decide (p.range.hi ≤ f.range.hi ∧ f.range.lo ≤ p.range.lo) &&
              isPeak st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩ &&
              !(isPeak st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩ &&
                hasGapAB st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩)) = false := by
            simp [hleft]
          simp only [hnot_tie1, Bool.false_eq_true, ite_false]
          have hr2 : (isPeak st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩ &&
              (!(isPeak st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩ &&
                hasGapAB st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩) ||
                !decide (p.range.hi ≤ f.range.hi ∧ f.range.lo ≤ p.range.lo))) = true := by
            simp [hdir, hpeak, hnogap]
          rw [ite_eq_left hr2]
        have hnone : st.std[2]? = none := by simp [hb_eq]
        simp only [oldCase1Loop, scanMain, hp_dir, ite_false, hp_stop_cap, hbr_f, Bool.false_eq_true,
          and_false, happ_eq, hnone]
        exact ih p (cursor + 1) st hb_eq hdir (fun eq => (hp_dir eq).elim) hch' hgeo'

/-- B.2 定理二：`Rule71` 直接作用在原始笔列上，与旧教义 §7.1 第 4 条第一特征序列单点状态机
（`OldDoctrine.appendFeature` + `OldDoctrine.caseOneConfirms`）在无缺口峰候选处完全等价（有并列也等价）。 -/
theorem rule71After_iff_oldCase1Single (d : Dir) (a : OldFeatElem P) (f s t : Pen P)
    (rest : List (Pen P)) (pivot : Nat) (initDir : Dir)
    (hpeak : isPeak d a ⟨f.range.hi, f.range.lo, pivot⟩ = true)
    (hnogap : hasGapAB d a ⟨f.range.hi, f.range.lo, pivot⟩ = false)
    (hch : (f :: s :: t :: rest).IsChain follows)
    (hgeo : geometry d (f :: s :: t :: rest))
    (hf : f.dir ≠ d) :
    rule71After d (f :: s :: t :: rest) = true ↔
      oldCase1Single d a f pivot initDir (s :: t :: rest) = true := by
  rw [rule71After_iff_scanMain d f s t rest hch hgeo hf]
  symm
  exact oldCase1Loop_iff_scanMain_aux d a f f (pivot + 1) pivot
    ⟨d, [a, ⟨f.range.hi, f.range.lo, pivot⟩], initDir, 0, none, false, []⟩ (s :: t :: rest)
    rfl rfl hpeak hnogap (hgeo f (by simp) hf) (fun eq => (hf eq).elim) hch
    (fun q hq => hgeo q (List.mem_cons_of_mem _ hq))

end OldDoctrineRel

/-! ## 四、第 71 课与第 79 课的调和定理（B.3） -/

/-- `observeBreakFractal81` 在第一种情况（`.noGap`）下与 `observeBreakFractal` 逐笔完全相同。 -/
theorem observeBreakFractal81_noGap_eq (d : Dir) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs : List (Pen P)) :
    FM33.Combo.observeBreakFractal81 d .noGap tip base i u v ft st xs =
      observeBreakFractal d .noGap tip base i u v ft st xs := by
  induction xs generalizing i u v ft st with
  | nil => rfl
  | cons p ps ih =>
    simp only [FM33.Combo.observeBreakFractal81, observeBreakFractal, decide_true, Bool.true_and]
    by_cases h1 : advances d tip p.stop.pivot.extreme = true
    · simp [h1]
    · have h1f : advances d tip p.stop.pivot.extreme = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ite_false]
      rw [ih]
      rfl

/-- `Combo.breakPure81` 在第一种情况入口门成立时精确等于 `scanFractal`。 -/
theorem breakPure81_noGap_eq_scanFractal (d : Dir) (before : List (Pen P))
    (f s t : Pen P) (rest : List (Pen P))
    (hgate : Case1Gate d before (f :: s :: t :: rest))
    (hch : (f :: s :: t :: rest).IsChain links)
    (hgeo : geometry d (f :: s :: t :: rest)) :
    FM33.Combo.breakPure81 d before (f :: s :: t :: rest) =
      scanFractal d f.start.pivot.extreme f.stop.pivot.extreme (s :: t :: rest) := by
  obtain ⟨l, f', s', t', rest', hl, heq, hf, hs, ht, hov, hadv, hnogap⟩ := hgate
  cases heq
  have hov_b : decide (overlapsList f.range [s.range, t.range]) = true := decide_eq_true hov
  have hf_b : decide (f.dir = d) = false := decide_eq_false hf
  have hs_b : decide (s.dir ≠ d) = false := decide_eq_false (not_not.mpr hs)
  have ht_b : decide (t.dir = d) = false := decide_eq_false ht
  have hcond : (decide (f.dir = d) || decide (s.dir ≠ d) || decide (t.dir = d) ||
      !decide (overlapsList f.range [s.range, t.range])) = false := by
    simp only [hf_b, hs_b, ht_b, hov_b, Bool.or_false, Bool.not_true]
  have hmode : (if hasFeatureGap l (elem f before.length)
      then SegTermKind.secondFractal else SegTermKind.noGap) = SegTermKind.noGap :=
    ite_eq_right hnogap
  unfold FM33.Combo.breakPure81
  rw [hl]
  simp only [hcond, Bool.false_eq_true, ite_false, hadv, Bool.not_true, hmode]
  rw [observeBreakFractal81_noGap_eq]
  exact T2 d f (s :: t :: rest) (before.length + 1) before.length hch hgeo hf

/-- 纯前向 `071:42` 首笔包含扫描（不预先调用 `fracIdx` 偷看未来是否确认）：
在价格未严格越过 `tip`、且尚未遇到非并列严格破当前终点 `L` 的反向笔之前，
凡被当前首笔包含（`advances d L e ∨ e = L`）的反向笔均推进首笔并入位置。 -/
def markForward (d : Dir) (tip L : P) (i last : Nat) : List (Pen P) → Nat
  | [] => last
  | p :: ps =>
    let e := p.stop.pivot.extreme
    if advances d tip e then
      last
    else if p.dir ≠ d then
      if p.start.pivot.extreme ≠ tip ∧ advances d.flip L e then
        last
      else if advances d L e ∨ e = L then
        markForward d tip e (i + 1) i ps
      else
        markForward d tip L (i + 1) last ps
    else
      markForward d tip L (i + 1) last ps

/-- 纯前向首笔并入处方（不依赖 `fracIdx` 是否确认）。 -/
def cutForward (d : Dir) (f : Pen P) (xs : List (Pen P)) : Option (Cut P) := do
  let j := markForward d f.start.pivot.extreme f.stop.pivot.extreme 1 0 xs
  if j = 0 then return ⟨f, 0⟩
  let p ← (f :: xs)[j]?
  let g ← splice? f p
  return ⟨g, j⟩

private theorem markForward_eq_mark_of_fracIdx (d : Dir) (tip L : P) (i last k : Nat)
    (xs : List (Pen P))
    (h : fracIdx d tip L i xs = some k) :
    markForward d tip L i last xs = FM33.Absorb.mark d tip L i last (xs.take (k - i + 1)) := by
  induction xs generalizing L i last with
  | nil => simp [fracIdx] at h
  | cons p ps ih =>
    have hlow := fracIdx_lower d tip L i k (p :: ps) h
    have hsub : k - i + 1 = (k - i) + 1 := rfl
    rw [hsub, List.take_succ_cons]
    simp only [fracIdx] at h
    split at h <;> try contradiction
    rename_i habort
    simp only [markForward, habort, FM33.Absorb.mark]
    split at h
    · rename_i hrev
      rw [ite_eq_left hrev, ite_eq_left hrev]
      split at h
      · rename_i hhit
        rw [ite_eq_left hhit, ite_eq_left hhit]
        simp
      · rename_i hmiss
        rw [ite_eq_right hmiss, ite_eq_right hmiss]
        have hlow' := fracIdx_lower d tip _ (i + 1) k ps h
        have hsub' : k - i = k - (i + 1) + 1 := by omega
        rw [hsub']
        by_cases hupd : advances d L p.stop.pivot.extreme = true ∨ p.stop.pivot.extreme = L
        · have hnotbr : advances d.flip L p.stop.pivot.extreme ≠ true :=
            (not_adv_flip_iff d L p.stop.pivot.extreme).mp hupd
          have hlift : (if advances d L p.stop.pivot.extreme = true then p.stop.pivot.extreme else L) =
              p.stop.pivot.extreme := lift_stop d L p.stop.pivot.extreme hnotbr
          rw [hlift] at h
          rw [ite_eq_left hupd, ite_eq_left hupd]
          exact ih p.stop.pivot.extreme (i + 1) i h
        · have hbr : advances d.flip L p.stop.pivot.extreme = true :=
            not_not.mp ((not_adv_flip_iff d L p.stop.pivot.extreme).not.mp hupd)
          have hna : advances d L p.stop.pivot.extreme = false :=
            adv_flip_not_adv d L p.stop.pivot.extreme hbr
          simp only [hna, Bool.false_eq_true, ite_false] at h
          rw [ite_eq_right hupd, ite_eq_right hupd]
          exact ih L (i + 1) last h
    · rename_i hsame
      rw [ite_eq_right hsame, ite_eq_right hsame]
      have hlow' := fracIdx_lower d tip L (i + 1) k ps h
      have hsub' : k - i = k - (i + 1) + 1 := by omega
      rw [hsub']
      exact ih L (i + 1) last h

/-- 当 `fracIdx` 命中时，纯前向首笔约化 `cutForward` 与 `Absorb.reduce` 逐位一致。 -/
theorem cutForward_eq_reduce_of_fracIdx (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    cutForward d f xs = reduce d f xs := by
  have hm := markForward_eq_mark_of_fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 0 k xs hit
  have hlow := fracIdx_lower d f.start.pivot.extreme f.stop.pivot.extreme 1 k xs hit
  have hk : k - 1 + 1 = k := by omega
  rw [hk] at hm
  simp [cutForward, reduce, hit, cutAt, hm]

private theorem firstBreak_eq_firstBreakNoTie_of_noTie (d : Dir) (tip L : P) (xs : List (Pen P))
    (hnt : noTie d tip xs) :
    firstBreak d tip L xs = firstBreakNoTie d tip L xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have hnt' : noTie d tip ps := fun q hq => hnt q (List.mem_cons_of_mem _ hq)
    simp only [firstBreak, firstBreakNoTie]
    by_cases h1 : advances d tip p.stop.pivot.extreme = true
    · simp [h1]
    · by_cases hrev : p.dir ≠ d
      · have hne := hnt p (by simp) hrev
        simp [h1, hrev, hne, ih hnt']
      · simp [h1, hrev, ih hnt']

private theorem firstBreakNoTie_skips (d : Dir) (tip L : P) (ms ys : List (Pen P))
    (hsk : FM33.Absorb.skips d tip L ms) :
    firstBreakNoTie d tip L (ms ++ ys) = firstBreakNoTie d tip L ys := by
  induction ms with
  | nil => rfl
  | cons p ps ih =>
    have ⟨hp1, hp2⟩ := hsk p (by simp)
    have hsk' : FM33.Absorb.skips d tip L ps := fun q hq => hsk q (by simp [hq])
    simp only [List.cons_append, firstBreakNoTie, hp1, Bool.false_eq_true, ite_false]
    by_cases hrev : p.dir ≠ d
    · have htie := (hp2 hrev).1
      simp [hrev, htie, ih hsk']
    · simp [hrev, ih hsk']

private theorem firstBreakNoTie_false_of_fracIdx_none (d : Dir) (tip L B : P) (i : Nat)
    (xs : List (Pen P))
    (hBL : advances d.flip B L = false)
    (hnone : fracIdx d tip L i xs = none) :
    firstBreakNoTie d tip B xs = false := by
  induction xs generalizing L i with
  | nil => rfl
  | cons p ps ih =>
    simp only [fracIdx] at hnone
    simp only [firstBreakNoTie]
    by_cases habort : advances d tip p.stop.pivot.extreme = true
    · simp [habort]
    · have habort_f : advances d tip p.stop.pivot.extreme = false := Bool.eq_false_iff.mpr habort
      rw [ite_eq_right habort] at hnone
      simp only [habort_f, Bool.false_eq_true, ite_false]
      by_cases hrev : p.dir ≠ d
      · rw [ite_eq_left hrev] at hnone
        by_cases hhit : p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true
        · rw [ite_eq_left hhit] at hnone; contradiction
        · rw [ite_eq_right hhit] at hnone
          have hnoB : ¬ (p.start.pivot.extreme ≠ tip ∧ advances d.flip B p.stop.pivot.extreme = true) := by
            intro h
            apply hhit
            refine ⟨h.1, ?_⟩
            cases d <;> simp_all [advances, Dir.flip] <;> grind
          have hcond : (decide (p.dir ≠ d) && decide (p.start.pivot.extreme ≠ tip) &&
              advances d.flip B p.stop.pivot.extreme) = false := by
            by_cases hnt : p.start.pivot.extreme ≠ tip
            · have hf : advances d.flip B p.stop.pivot.extreme = false :=
                Bool.eq_false_iff.mpr fun hb => hnoB ⟨hnt, hb⟩
              simp [hf]
            · simp [hnt]
          simp only [hcond, Bool.false_eq_true, ite_false]
          have hBL' : advances d.flip B (if advances d L p.stop.pivot.extreme = true then p.stop.pivot.extreme else L) = false := by
            cases d <;> simp_all [advances, Dir.flip] <;> grind
          exact ih _ (i + 1) hBL' hnone
      · rw [ite_eq_right hrev] at hnone
        simp only [hrev, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
        exact ih L (i + 1) hBL hnone

private theorem markForward_none_aux (d : Dir) (tip : P) (f b : Pen P) (pre mid xs : List (Pen P))
    (all : List (Pen P))
    (hall : all = pre ++ b :: (mid ++ xs))
    (hch : (b :: (mid ++ xs)).IsChain links)
    (hf_le : f.start.pivot.first ≤ b.start.pivot.first)
    (hb_dir : b.dir = f.dir)
    (hf_rev : f.dir ≠ d)
    (hsk : FM33.Absorb.skips d tip b.stop.pivot.extreme mid)
    (hnone : fracIdx d tip b.stop.pivot.extreme (pre.length + mid.length + 1) xs = none) :
    ∃ (pre' : List (Pen P)) (b' : Pen P) (rest' : List (Pen P)),
      all = pre' ++ b' :: rest' ∧
      markForward d tip b.stop.pivot.extreme (pre.length + mid.length + 1) pre.length xs = pre'.length ∧
      f.start.pivot.first ≤ b'.start.pivot.first ∧
      b'.dir = f.dir ∧
      firstBreakNoTie d tip b'.stop.pivot.extreme rest' = false := by
  induction xs generalizing b pre mid with
  | nil =>
    refine ⟨pre, b, mid, by simpa using hall, rfl, hf_le, hb_dir, ?_⟩
    simpa [firstBreakNoTie] using firstBreakNoTie_skips d tip b.stop.pivot.extreme mid [] hsk
  | cons p ps ih =>
    simp only [fracIdx] at hnone
    by_cases habort : advances d tip p.stop.pivot.extreme = true
    · refine ⟨pre, b, mid ++ p :: ps, hall, by simp [markForward, habort], hf_le, hb_dir, ?_⟩
      rw [firstBreakNoTie_skips d tip b.stop.pivot.extreme mid (p :: ps) hsk]
      simp [firstBreakNoTie, habort]
    · have habort_f : advances d tip p.stop.pivot.extreme = false := Bool.eq_false_iff.mpr habort
      rw [ite_eq_right habort] at hnone
      by_cases hrev : p.dir ≠ d
      · rw [ite_eq_left hrev] at hnone
        by_cases hhit : p.start.pivot.extreme ≠ tip ∧ advances d.flip b.stop.pivot.extreme p.stop.pivot.extreme = true
        · rw [ite_eq_left hhit] at hnone; contradiction
        · rw [ite_eq_right hhit] at hnone
          by_cases hupd : advances d b.stop.pivot.extreme p.stop.pivot.extreme = true ∨
              p.stop.pivot.extreme = b.stop.pivot.extreme
          · have hnotbr : advances d.flip b.stop.pivot.extreme p.stop.pivot.extreme ≠ true :=
              (not_adv_flip_iff d _ _).mp hupd
            have hlift : (if advances d b.stop.pivot.extreme p.stop.pivot.extreme = true
                then p.stop.pivot.extreme else b.stop.pivot.extreme) = p.stop.pivot.extreme :=
              lift_stop d _ _ hnotbr
            rw [hlift] at hnone
            have hp_le : f.start.pivot.first ≤ p.start.pivot.first :=
              hf_le.trans (chain_first_le hch p (by simp))
            have hp_dir : p.dir = f.dir := by
              cases hp' : p.dir <;> cases hf' : f.dir <;> cases d <;> simp_all
            have hch_p : (p :: ([] ++ ps)).IsChain links := by
              have hsplit : b :: (mid ++ p :: ps) = (b :: mid) ++ (p :: ps) := by simp
              exact (List.isChain_append.mp (hsplit ▸ hch)).2.1
            have hall_p : all = (pre ++ b :: mid) ++ p :: ([] ++ ps) := by
              simpa [List.append_assoc] using hall
            have hidx_eq : (pre ++ b :: mid).length + ([] : List (Pen P)).length + 1 =
                pre.length + mid.length + 1 + 1 := by simp; omega
            have hnone_p : fracIdx d tip p.stop.pivot.extreme
                ((pre ++ b :: mid).length + ([] : List (Pen P)).length + 1) ps = none := by
              rw [hidx_eq]; exact hnone
            obtain ⟨pre', b', rest', hall', hm', hle', hdir', hfb'⟩ :=
              ih p (pre ++ b :: mid) [] hall_p hch_p hp_le hp_dir (by intro q hq; simp at hq) hnone_p
            refine ⟨pre', b', rest', hall', ?_, hle', hdir', hfb'⟩
            simp only [markForward, habort_f, Bool.false_eq_true, ite_false, ite_eq_left hrev,
              ite_eq_right hhit, ite_eq_left hupd]
            have hlen_p : (pre ++ b :: mid).length = pre.length + mid.length + 1 := by simp; omega
            rw [hidx_eq, hlen_p] at hm'
            exact hm'
          · have hbr : advances d.flip b.stop.pivot.extreme p.stop.pivot.extreme = true :=
              not_not.mp ((not_adv_flip_iff d _ _).not.mp hupd)
            have htie : p.start.pivot.extreme = tip := by
              by_contra hne; exact hhit ⟨hne, hbr⟩
            have hna : advances d b.stop.pivot.extreme p.stop.pivot.extreme = false :=
              adv_flip_not_adv d _ _ hbr
            simp only [hna, Bool.false_eq_true, ite_false] at hnone
            have hsk' : FM33.Absorb.skips d tip b.stop.pivot.extreme (mid ++ [p]) := by
              intro q hq
              simp only [List.mem_append, List.mem_singleton] at hq
              rcases hq with h | rfl
              · exact hsk q h
              · exact ⟨habort_f, fun _ => ⟨htie, hbr⟩⟩
            have hidx_eq : pre.length + (mid ++ [p]).length + 1 = pre.length + mid.length + 1 + 1 := by
              simp; omega
            have hnone_p : fracIdx d tip b.stop.pivot.extreme (pre.length + (mid ++ [p]).length + 1) ps = none := by
              rw [hidx_eq]; exact hnone
            obtain ⟨pre', b', rest', hall', hm', hle', hdir', hfb'⟩ :=
              ih b pre (mid ++ [p]) (by simpa [List.append_assoc] using hall)
                (by simpa [List.append_assoc] using hch) hf_le hb_dir hsk' hnone_p
            refine ⟨pre', b', rest', hall', ?_, hle', hdir', hfb'⟩
            simp only [markForward, habort_f, Bool.false_eq_true, ite_false, ite_eq_left hrev,
              ite_eq_right hhit, ite_eq_right hupd]
            rw [hidx_eq] at hm'
            exact hm'
      · rw [ite_eq_right hrev] at hnone
        have hsk' : FM33.Absorb.skips d tip b.stop.pivot.extreme (mid ++ [p]) := by
          intro q hq
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with h | rfl
          · exact hsk q h
          · exact ⟨habort_f, fun hr => (hr (not_not.mp hrev)).elim⟩
        have hidx_eq : pre.length + (mid ++ [p]).length + 1 = pre.length + mid.length + 1 + 1 := by
          simp; omega
        have hnone_p : fracIdx d tip b.stop.pivot.extreme (pre.length + (mid ++ [p]).length + 1) ps = none := by
          rw [hidx_eq]; exact hnone
        obtain ⟨pre', b', rest', hall', hm', hle', hdir', hfb'⟩ :=
          ih b pre (mid ++ [p]) (by simpa [List.append_assoc] using hall)
            (by simpa [List.append_assoc] using hch) hf_le hb_dir hsk' hnone_p
        refine ⟨pre', b', rest', hall', ?_, hle', hdir', hfb'⟩
        simp only [markForward, habort_f, Bool.false_eq_true, ite_false, ite_eq_right hrev]
        rw [hidx_eq] at hm'
        exact hm'

private theorem rule71AfterNoTie_false_of_firstBreakNoTie_false (d : Dir) (f : Pen P)
    (xs : List (Pen P)) (hf : f.dir ≠ d)
    (hfb : firstBreakNoTie d f.start.pivot.extreme f.stop.pivot.extreme xs = false) :
    rule71AfterNoTie d (f :: xs) = false := by
  cases xs with
  | nil => rfl
  | cons s rest1 =>
    cases rest1 with
    | nil => rfl
    | cons t rest =>
      by_cases hs : s.dir = d
      · by_cases ht : t.dir ≠ d
        · have hcond : (decide (f.dir = d) || decide (s.dir ≠ d) || decide (t.dir = d)) = false := by
            simp [hf, hs, ht]
          simp only [rule71AfterNoTie, hcond, Bool.false_eq_true, ite_false]
          simp only [firstBreakNoTie] at hfb
          by_cases h1 : advances d f.start.pivot.extreme s.stop.pivot.extreme = true
          · simp [h1]
          · have h1f : advances d f.start.pivot.extreme s.stop.pivot.extreme = false :=
              Bool.eq_false_iff.mpr h1
            have hs_false : (decide (s.dir ≠ d) && decide (s.start.pivot.extreme ≠ f.start.pivot.extreme) &&
                advances d.flip f.stop.pivot.extreme s.stop.pivot.extreme) = false := by
              simp [hs]
            simp only [h1f, hs_false, Bool.false_eq_true, ite_false] at hfb
            by_cases h2 : advances d f.start.pivot.extreme t.stop.pivot.extreme = true
            · simp [h1f, h2]
            · have h2f : advances d f.start.pivot.extreme t.stop.pivot.extreme = false :=
                Bool.eq_false_iff.mpr h2
              have ht_b : decide (t.dir ≠ d) = true := decide_eq_true ht
              simp only [h2f, ht_b, Bool.true_and, Bool.false_eq_true, ite_false] at hfb
              by_cases h3 : (decide (t.start.pivot.extreme ≠ f.start.pivot.extreme) &&
                  advances d.flip f.stop.pivot.extreme t.stop.pivot.extreme) = true
              · rw [ite_eq_left h3] at hfb; contradiction
              · have h3f : (decide (t.start.pivot.extreme ≠ f.start.pivot.extreme) &&
                    advances d.flip f.stop.pivot.extreme t.stop.pivot.extreme) = false :=
                  Bool.eq_false_iff.mpr h3
                rw [ite_eq_right h3] at hfb
                simp only [h1f, h2f, h3f, hfb, Bool.false_eq_true, ite_false]
        · have ht' : t.dir = d := not_not.mp ht
          simp [rule71AfterNoTie, hs, ht']
      · simp [rule71AfterNoTie, hs]

private theorem rule71After_false_of_firstBreak_false (d : Dir) (f : Pen P)
    (xs : List (Pen P)) (hf : f.dir ≠ d)
    (hfb : firstBreak d f.start.pivot.extreme f.stop.pivot.extreme xs = false) :
    rule71After d (f :: xs) = false := by
  cases xs with
  | nil => rfl
  | cons s rest1 =>
    cases rest1 with
    | nil => rfl
    | cons t rest =>
      by_cases hs : s.dir = d
      · by_cases ht : t.dir ≠ d
        · have hcond : (decide (f.dir = d) || decide (s.dir ≠ d) || decide (t.dir = d)) = false := by
            simp [hf, hs, ht]
          simp only [rule71After, hcond, Bool.false_eq_true, ite_false]
          simp only [firstBreak] at hfb
          by_cases h1 : advances d f.start.pivot.extreme s.stop.pivot.extreme = true
          · simp [h1]
          · have h1f : advances d f.start.pivot.extreme s.stop.pivot.extreme = false :=
              Bool.eq_false_iff.mpr h1
            have hs_false : (decide (s.dir ≠ d) &&
                advances d.flip f.stop.pivot.extreme s.stop.pivot.extreme) = false := by
              simp [hs]
            simp only [h1f, hs_false, Bool.false_eq_true, ite_false] at hfb
            by_cases h2 : advances d f.start.pivot.extreme t.stop.pivot.extreme = true
            · simp [h1f, h2]
            · have h2f : advances d f.start.pivot.extreme t.stop.pivot.extreme = false :=
                Bool.eq_false_iff.mpr h2
              have ht_b : decide (t.dir ≠ d) = true := decide_eq_true ht
              simp only [h2f, ht_b, Bool.true_and, Bool.false_eq_true, ite_false] at hfb
              by_cases h3 : advances d.flip f.stop.pivot.extreme t.stop.pivot.extreme = true
              · rw [ite_eq_left h3] at hfb; contradiction
              · rw [ite_eq_right h3] at hfb
                simp only [h1f, h2f, h3, Bool.false_eq_true, ite_false]
                split_ifs
                · exact hfb
                · rfl
        · have ht' : t.dir = d := not_not.mp ht
          simp [rule71After, hs, ht']
      · simp [rule71After, hs]

/-- 核心正向引理（有并列、有任意多次首笔并入皆成立）：
只要 `fracIdx` 命中，首笔并入处方 `c`（`reduce` 与 `cutForward` 相同）必存在，
且约化笔列 `c.apply xs` 上 `rule71After`（甚至就在第三笔即满足 `071:30`）与 `rule71AfterNoTie` 均为 `true`。 -/
theorem fracIdx_some_implies_rule71_reduced (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (hch : (f :: xs).IsChain links) (hgeo : geometry d (f :: xs)) (hf : f.dir ≠ d)
    (hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ c, reduce d f xs = some c ∧ cutForward d f xs = some c ∧
      rule71After d (c.apply xs) = true ∧
      rule71AfterNoTie d (c.apply xs) = true := by
  obtain ⟨pre, b', mid', s, t, z, heq, _, hm, hle, hdir, _, hsk, hcs, hct, hsd, htd, htnt, hbr⟩ :=
    locate_all d f xs k hch hf hit
  obtain ⟨c, hcut, hex, hstart, hstop⟩ :=
    cut_located d f b' xs pre (mid' ++ s :: t :: z) k heq hm hle hdir
  have hred : reduce d f xs = some c := by simp [reduce, hit, hcut]
  have hfwd : cutForward d f xs = some c := by
    rw [cutForward_eq_reduce_of_fracIdx d f xs k hit]; exact hred
  have hdrop : xs.drop c.extra = mid' ++ s :: t :: z := by
    have h := congrArg (List.drop (pre.length + 1)) heq
    simpa [hex, List.drop_append, List.drop_eq_nil_of_le (show pre.length ≤ pre.length + 1 by omega)] using h
  have hch_b' := (List.isChain_append.mp (heq ▸ hch)).2.1
  obtain ⟨_, _, hcdir⟩ := A2 d f xs c hch hgeo hf hred
  have hchead_rev : c.head.dir ≠ d := hcdir ▸ hf
  refine ⟨c, hred, hfwd, ?_, ?_⟩
  · rw [Cut.apply, hdrop]
    cases mid' with
    | nil =>
      simp [rule71After, hchead_rev, hsd, htd, hstart, hstop, hcs, hct, hbr]
    | cons u us =>
      obtain ⟨hbu, hu⟩ := List.isChain_cons_cons.mp hch_b'
      have hud : u.dir = d := other_dir (dir_next hbu) (hdir ▸ hf)
      cases us with
      | nil =>
        obtain ⟨hus, _⟩ := List.isChain_cons_cons.mp hu
        have hsd_bad : s.dir ≠ d := by simpa [hud, ne_comm] using dir_next hus
        exact absurd hsd hsd_bad
      | cons v vs =>
        obtain ⟨huv, _⟩ := List.isChain_cons_cons.mp hu
        have hvd : v.dir ≠ d := by simpa [hud, ne_comm] using dir_next huv
        have hu1 := (hsk u (by simp)).1
        have hv1 := (hsk v (by simp)).1
        have hvbr := ((hsk v (by simp)).2 hvd).2
        simp [rule71After, hchead_rev, hud, hvd, hstart, hstop, hu1, hv1, hvbr]
  · rw [Cut.apply, hdrop]
    cases mid' with
    | nil =>
      simp [rule71AfterNoTie, hchead_rev, hsd, htd, hstart, hstop, hcs, hct, htnt, hbr]
    | cons u us =>
      obtain ⟨hbu, hu⟩ := List.isChain_cons_cons.mp hch_b'
      have hud : u.dir = d := other_dir (dir_next hbu) (hdir ▸ hf)
      cases us with
      | nil =>
        obtain ⟨hus, _⟩ := List.isChain_cons_cons.mp hu
        have hsd_bad : s.dir ≠ d := by simpa [hud, ne_comm] using dir_next hus
        exact absurd hsd hsd_bad
      | cons v vs =>
        obtain ⟨huv, _⟩ := List.isChain_cons_cons.mp hu
        have hvd : v.dir ≠ d := by simpa [hud, ne_comm] using dir_next huv
        have hu1 := (hsk u (by simp)).1
        have hv1 := (hsk v (by simp)).1
        have hvtie := ((hsk v (by simp)).2 hvd).1
        have hsk_vs : FM33.Absorb.skips d f.start.pivot.extreme b'.stop.pivot.extreme vs :=
          fun q hq => hsk q (by simp [hq])
        have hnot_v : (decide (v.start.pivot.extreme ≠ f.start.pivot.extreme) &&
            advances d.flip b'.stop.pivot.extreme v.stop.pivot.extreme) = false := by
          simp [hvtie]
        simp only [List.cons_append, rule71AfterNoTie, hchead_rev, hud, hvd, hstart, hstop,
          decide_false, Bool.false_or, Bool.false_eq_true, ite_false, hu1, hv1, hnot_v]
        rw [firstBreakNoTie_skips d f.start.pivot.extreme b'.stop.pivot.extreme vs (s :: t :: z) hsk_vs]
        simp [firstBreakNoTie, hcs, hct, hsd, htd, htnt, hbr]

/-- B.3 定理一（首笔并入下的无条件正向定理，有并列、有任意多次并入皆成立）：
在第一种情况入口门成立、交替共端与方向几何下，只要组合候选在转折点确认分界，
则首笔约化笔列（无论按 `Absorb.reduce` 还是纯前向 `cutForward`）上 `Rule71` 恒成立。 -/
theorem combo_noGap_implies_rule71_reduced (d : Dir) (before : List (Pen P))
    (f s t : Pen P) (rest : List (Pen P))
    (hgate : Case1Gate d before (f :: s :: t :: rest))
    (hch : (f :: s :: t :: rest).IsChain links)
    (hgeo : geometry d (f :: s :: t :: rest))
    (hcombo : FM33.Combo.breakPure81 d before (f :: s :: t :: rest) = some .noGap) :
    ∃ c, reduce d f (s :: t :: rest) = some c ∧
      cutForward d f (s :: t :: rest) = some c ∧
      rule71After d (c.apply (s :: t :: rest)) = true := by
  have hf : f.dir ≠ d := by
    obtain ⟨_, f', _, _, _, _, heq, hf', _⟩ := hgate
    cases heq; exact hf'
  rw [breakPure81_noGap_eq_scanFractal d before f s t rest hgate hch hgeo] at hcombo
  rw [← fracIdx_spec d f.start.pivot.extreme f.stop.pivot.extreme 1 (s :: t :: rest)] at hcombo
  cases hhit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 (s :: t :: rest) with
  | none => simp [hhit] at hcombo
  | some k =>
    obtain ⟨c, hred, hfwd, hr71, _⟩ :=
      fracIdx_some_implies_rule71_reduced d f (s :: t :: rest) k hch hgeo hf hhit
    exact ⟨c, hred, hfwd, hr71⟩

/-- B.3 定理二（无并列前提下的双向充要调和定理，`Absorb.reduce` 版，允许任意多次首笔并入）。 -/
theorem combo_noGap_iff_rule71_reduce_noTie (d : Dir) (before : List (Pen P))
    (f s t : Pen P) (rest : List (Pen P))
    (hgate : Case1Gate d before (f :: s :: t :: rest))
    (hch : (f :: s :: t :: rest).IsChain links)
    (hgeo : geometry d (f :: s :: t :: rest))
    (hnt : noTie d f.start.pivot.extreme (s :: t :: rest)) :
    FM33.Combo.breakPure81 d before (f :: s :: t :: rest) = some .noGap ↔
      ∃ c, reduce d f (s :: t :: rest) = some c ∧
        rule71After d (c.apply (s :: t :: rest)) = true := by
  have hf : f.dir ≠ d := by
    obtain ⟨_, f', _, _, _, _, heq, hf', _⟩ := hgate
    cases heq; exact hf'
  constructor
  · intro hcombo
    obtain ⟨c, hred, _, hr71⟩ := combo_noGap_implies_rule71_reduced d before f s t rest hgate hch hgeo hcombo
    exact ⟨c, hred, hr71⟩
  · rintro ⟨c, hred, hr71⟩
    rw [breakPure81_noGap_eq_scanFractal d before f s t rest hgate hch hgeo]
    rw [← fracIdx_spec d f.start.pivot.extreme f.stop.pivot.extreme 1 (s :: t :: rest)]
    cases hhit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 (s :: t :: rest) with
    | some k => simp
    | none =>
      simp [reduce, hhit] at hred
      subst c
      have hfb_nt : firstBreakNoTie d f.start.pivot.extreme f.stop.pivot.extreme (s :: t :: rest) = false :=
        firstBreakNoTie_false_of_fracIdx_none d f.start.pivot.extreme f.stop.pivot.extreme
          f.stop.pivot.extreme 1 (s :: t :: rest) (by cases d <;> simp [advances, Dir.flip]) hhit
      have hfb : firstBreak d f.start.pivot.extreme f.stop.pivot.extreme (s :: t :: rest) = false := by
        rw [firstBreak_eq_firstBreakNoTie_of_noTie d f.start.pivot.extreme f.stop.pivot.extreme _ hnt]
        exact hfb_nt
      have hfalse := rule71After_false_of_firstBreak_false d f (s :: t :: rest) hf hfb
      simp [Cut.apply] at hr71
      rw [hfalse] at hr71
      contradiction

/-- B.3 定理二'（无并列前提下的双向充要调和定理，纯前向不偷看确认结果的 `cutForward` 版，
允许任意多次首笔并入）。 -/
theorem combo_noGap_iff_rule71_cutForward_noTie (d : Dir) (before : List (Pen P))
    (f s t : Pen P) (rest : List (Pen P))
    (hgate : Case1Gate d before (f :: s :: t :: rest))
    (hch : (f :: s :: t :: rest).IsChain links)
    (hgeo : geometry d (f :: s :: t :: rest))
    (hnt : noTie d f.start.pivot.extreme (s :: t :: rest)) :
    FM33.Combo.breakPure81 d before (f :: s :: t :: rest) = some .noGap ↔
      ∃ c, cutForward d f (s :: t :: rest) = some c ∧
        rule71After d (c.apply (s :: t :: rest)) = true := by
  have hf : f.dir ≠ d := by
    obtain ⟨_, f', _, _, _, _, heq, hf', _⟩ := hgate
    cases heq; exact hf'
  constructor
  · intro hcombo
    obtain ⟨c, _, hfwd, hr71⟩ := combo_noGap_implies_rule71_reduced d before f s t rest hgate hch hgeo hcombo
    exact ⟨c, hfwd, hr71⟩
  · rintro ⟨c, hfwd, hr71⟩
    rw [breakPure81_noGap_eq_scanFractal d before f s t rest hgate hch hgeo]
    rw [← fracIdx_spec d f.start.pivot.extreme f.stop.pivot.extreme 1 (s :: t :: rest)]
    cases hhit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 (s :: t :: rest) with
    | some k => simp
    | none =>
      obtain ⟨pre', b', rest', hall', hm', hle', hdir', hfb_nt⟩ :=
        markForward_none_aux d f.start.pivot.extreme f f [] [] (s :: t :: rest)
          (f :: s :: t :: rest) rfl hch le_rfl rfl hf (by intro q hq; simp at hq) (by simpa using hhit)
      simp only [List.length_nil, Nat.zero_add] at hm'
      have hcut_eq : c.extra = pre'.length ∧ c.head.start = f.start ∧ c.head.stop.pivot = b'.stop.pivot := by
        unfold cutForward at hfwd
        rw [hm'] at hfwd
        cases pre' with
        | nil =>
          simp at hall' hfwd
          cases hall'.1
          subst c
          exact ⟨rfl, rfl, rfl⟩
        | cons a ps =>
          have hidx : (f :: s :: t :: rest)[(a :: ps).length]? = some b' := by rw [hall']; simp
          change (s :: t :: rest)[ps.length]? = some b' at hidx
          obtain ⟨g, hg, hgs, hge⟩ := splice_ready f b' hdir' hle'
          simp [hidx, hg] at hfwd
          subst c
          exact ⟨rfl, hgs, hge⟩
      have hdrop : (s :: t :: rest).drop c.extra = rest' := by
        have h := congrArg (List.drop (pre'.length + 1)) hall'
        simpa [hcut_eq.1, List.drop_append, List.drop_eq_nil_of_le (show pre'.length ≤ pre'.length + 1 by omega)] using h
      have hnt_rest : noTie d f.start.pivot.extreme rest' := by
        intro q hq hrev
        apply hnt q _ hrev
        rw [← hdrop] at hq
        exact List.mem_of_mem_drop hq
      have hfb : firstBreak d c.head.start.pivot.extreme c.head.stop.pivot.extreme ((s :: t :: rest).drop c.extra) = false := by
        rw [hdrop, hcut_eq.2.1, hcut_eq.2.2,
          firstBreak_eq_firstBreakNoTie_of_noTie d f.start.pivot.extreme b'.stop.pivot.extreme rest' hnt_rest]
        exact hfb_nt
      have hchead_rev : c.head.dir ≠ d := by
        have : c.head.dir = f.dir := by simp [Pen.dir, hcut_eq.2.1]
        exact this ▸ hf
      have hfalse := rule71After_false_of_firstBreak_false d c.head ((s :: t :: rest).drop c.extra) hchead_rev hfb
      rw [Cut.apply] at hr71
      rw [hfalse] at hr71
      contradiction

/-- B.3 定理三（无条件双向充要调和定理，有并列、有任意多次并入皆成立）：
将 `Rule71` 的破终点条件加上排除与转折点并列（`rule71AfterNoTie`），
则无论对 `Absorb.reduce` 还是纯前向 `cutForward`，无需任何 `noTie` 假设，双向充要等价恒成立。 -/
theorem combo_noGap_iff_rule71NoTie_reduced (d : Dir) (before : List (Pen P))
    (f s t : Pen P) (rest : List (Pen P))
    (hgate : Case1Gate d before (f :: s :: t :: rest))
    (hch : (f :: s :: t :: rest).IsChain links)
    (hgeo : geometry d (f :: s :: t :: rest)) :
    (FM33.Combo.breakPure81 d before (f :: s :: t :: rest) = some .noGap ↔
      ∃ c, reduce d f (s :: t :: rest) = some c ∧
        rule71AfterNoTie d (c.apply (s :: t :: rest)) = true) ∧
    (FM33.Combo.breakPure81 d before (f :: s :: t :: rest) = some .noGap ↔
      ∃ c, cutForward d f (s :: t :: rest) = some c ∧
        rule71AfterNoTie d (c.apply (s :: t :: rest)) = true) := by
  have hf : f.dir ≠ d := by
    obtain ⟨_, f', _, _, _, _, heq, hf', _⟩ := hgate
    cases heq; exact hf'
  constructor
  · constructor
    · intro hcombo
      rw [breakPure81_noGap_eq_scanFractal d before f s t rest hgate hch hgeo] at hcombo
      rw [← fracIdx_spec d f.start.pivot.extreme f.stop.pivot.extreme 1 (s :: t :: rest)] at hcombo
      cases hhit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 (s :: t :: rest) with
      | none => simp [hhit] at hcombo
      | some k =>
        obtain ⟨c, hred, _, _, hr71nt⟩ :=
          fracIdx_some_implies_rule71_reduced d f (s :: t :: rest) k hch hgeo hf hhit
        exact ⟨c, hred, hr71nt⟩
    · rintro ⟨c, hred, hr71nt⟩
      rw [breakPure81_noGap_eq_scanFractal d before f s t rest hgate hch hgeo]
      rw [← fracIdx_spec d f.start.pivot.extreme f.stop.pivot.extreme 1 (s :: t :: rest)]
      cases hhit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 (s :: t :: rest) with
      | some k => simp
      | none =>
        simp [reduce, hhit] at hred
        subst c
        have hfb_nt : firstBreakNoTie d f.start.pivot.extreme f.stop.pivot.extreme (s :: t :: rest) = false :=
          firstBreakNoTie_false_of_fracIdx_none d f.start.pivot.extreme f.stop.pivot.extreme
            f.stop.pivot.extreme 1 (s :: t :: rest) (by cases d <;> simp [advances, Dir.flip]) hhit
        have hfalse := rule71AfterNoTie_false_of_firstBreakNoTie_false d f (s :: t :: rest) hf hfb_nt
        simp [Cut.apply] at hr71nt
        rw [hfalse] at hr71nt
        contradiction
  · constructor
    · intro hcombo
      rw [breakPure81_noGap_eq_scanFractal d before f s t rest hgate hch hgeo] at hcombo
      rw [← fracIdx_spec d f.start.pivot.extreme f.stop.pivot.extreme 1 (s :: t :: rest)] at hcombo
      cases hhit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 (s :: t :: rest) with
      | none => simp [hhit] at hcombo
      | some k =>
        obtain ⟨c, _, hfwd, _, hr71nt⟩ :=
          fracIdx_some_implies_rule71_reduced d f (s :: t :: rest) k hch hgeo hf hhit
        exact ⟨c, hfwd, hr71nt⟩
    · rintro ⟨c, hfwd, hr71nt⟩
      rw [breakPure81_noGap_eq_scanFractal d before f s t rest hgate hch hgeo]
      rw [← fracIdx_spec d f.start.pivot.extreme f.stop.pivot.extreme 1 (s :: t :: rest)]
      cases hhit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 (s :: t :: rest) with
      | some k => simp
      | none =>
        obtain ⟨pre', b', rest', hall', hm', hle', hdir', hfb_nt⟩ :=
          markForward_none_aux d f.start.pivot.extreme f f [] [] (s :: t :: rest)
            (f :: s :: t :: rest) rfl hch le_rfl rfl hf (by intro q hq; simp at hq) (by simpa using hhit)
        simp only [List.length_nil, Nat.zero_add] at hm'
        have hcut_eq : c.extra = pre'.length ∧ c.head.start = f.start ∧ c.head.stop.pivot = b'.stop.pivot := by
          unfold cutForward at hfwd
          rw [hm'] at hfwd
          cases pre' with
          | nil =>
            simp at hall' hfwd
            cases hall'.1
            subst c
            exact ⟨rfl, rfl, rfl⟩
          | cons a ps =>
            have hidx : (f :: s :: t :: rest)[(a :: ps).length]? = some b' := by rw [hall']; simp
            change (s :: t :: rest)[ps.length]? = some b' at hidx
            obtain ⟨g, hg, hgs, hge⟩ := splice_ready f b' hdir' hle'
            simp [hidx, hg] at hfwd
            subst c
            exact ⟨rfl, hgs, hge⟩
        have hdrop : (s :: t :: rest).drop c.extra = rest' := by
          have h := congrArg (List.drop (pre'.length + 1)) hall'
          simpa [hcut_eq.1, List.drop_append, List.drop_eq_nil_of_le (show pre'.length ≤ pre'.length + 1 by omega)] using h
        have hchead_rev : c.head.dir ≠ d := by
          have : c.head.dir = f.dir := by simp [Pen.dir, hcut_eq.2.1]
          exact this ▸ hf
        have hfb : firstBreakNoTie d c.head.start.pivot.extreme c.head.stop.pivot.extreme ((s :: t :: rest).drop c.extra) = false := by
          rw [hdrop, hcut_eq.2.1, hcut_eq.2.2]
          exact hfb_nt
        have hfalse := rule71AfterNoTie_false_of_firstBreakNoTie_false d c.head ((s :: t :: rest).drop c.extra) hchead_rev hfb
        rw [Cut.apply] at hr71nt
        rw [hfalse] at hr71nt
        contradiction

#print axioms third_contained_when_unbroken
#print axioms appendFeature_segDir
#print axioms appendFeature_preserves_killed
#print axioms oldCase1Loop_false_of_killed
#print axioms oldCase1Loop_iff_scanMain_aux
#print axioms markForward_eq_mark_of_fracIdx
#print axioms firstBreak_eq_firstBreakNoTie_of_noTie
#print axioms firstBreakNoTie_skips
#print axioms firstBreakNoTie_false_of_fracIdx_none
#print axioms markForward_none_aux
#print axioms rule71AfterNoTie_false_of_firstBreakNoTie_false
#print axioms rule71After_false_of_firstBreak_false

end FM33.Reconcile7179

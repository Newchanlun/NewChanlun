import ChanExplore.Combo
import ChanExplore.OldDoctrine
import ChanExplore.RawMain
import ChanExplore.AbsorbProof
import ChanExplore.AbsorbBProof

namespace FM33.Reconcile7179

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33
open FM33.Absorb (Cut splice? cutAt reduce)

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
      · have h2b : (decide (p.dir ≠ d) && advances d.flip endPos p.stop.pivot.extreme) = false := by
          by_cases hd : p.dir ≠ d
          · have ha : advances d.flip endPos p.stop.pivot.extreme = false :=
              Bool.eq_false_iff.mpr fun h => h2 ⟨hd, h⟩
            simp [hd, ha]
          · simp [hd]
        simp [h1f, h2, h2b, ih]

private theorem third_contained_when_unbroken (d : Dir) (f s t : Pen P)
    (hlink : s.stop.pivot = t.start.pivot)
    (hf : fits d f) (ht : fits d t)
    (hs : advances d f.start.pivot.extreme s.stop.pivot.extreme = false)
    (htb : advances d.flip f.stop.pivot.extreme t.stop.pivot.extreme = false) :
    f.range.contains t.range := by
  obtain ⟨hfn, hff⟩ := hf
  obtain ⟨htn, htf⟩ := ht
  cases d <;> simp only [fits, near, far, advances, Dir.flip, Bar.contains] at hfn hff htn htf hs htb ⊢ <;>
    rw [hlink] at hs <;> grind

theorem rule71After_iff_scanMain (d : Dir) (f s t : Pen P) (rest : List (Pen P))
    (hch : (f :: s :: t :: rest).IsChain follows)
    (hgeo : geometry d (f :: s :: t :: rest))
    (hf : f.dir ≠ d) :
    rule71After d (f :: s :: t :: rest) = true ↔
      scanMain d f.start.pivot.extreme f.stop.pivot.extreme (s :: t :: rest) = some .noGap := by
  obtain ⟨⟨hfs_dir, _⟩, hst_chain⟩ := List.isChain_cons_cons.mp hch
  obtain ⟨⟨hst_dir, hst_link⟩, _⟩ := List.isChain_cons_cons.mp hst_chain
  have hs_dir : s.dir = d := FM33.Absorb.other_dir hfs_dir hf
  have ht_dir : t.dir ≠ d := by
    intro heq
    exact hst_dir (hs_dir.trans heq.symm)
  have hfit_f : fits d f := hgeo f (by simp) hf
  have hfit_t : fits d t := hgeo t (by simp) ht_dir
  simp only [rule71After, hf, hs_dir, ht_dir, decide_false, decide_true, Bool.false_or,
    Bool.false_eq_true, ite_false]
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
`observeBreak d .noGap` 完全等价（不要求无并列）。 -/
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
    have hnot : ¬ (f.dir = d ∨ s.dir ≠ d ∨ t.dir = d ∨ ¬ overlapsList f.range [s.range, t.range]) := by
      intro h
      rcases h with h | h | h | h
      · exact hf h
      · exact h hs
      · exact ht h
      · exact h hov
    have hcond : (decide (f.dir = d) || decide (s.dir ≠ d) || decide (t.dir = d) ||
        !decide (overlapsList f.range [s.range, t.range])) = false := by
      simp [hf, hs, ht, hov]
    have hmode : (if hasFeatureGap l ⟨f.range, ⟨(pens.take pivot).length, (pens.take pivot).length, Nat.le_refl _⟩⟩
        then SegTermKind.secondFractal else SegTermKind.noGap) = SegTermKind.noGap := by
      exact if_neg hnogap
    simp [hcond, hadv, hmode, SegRuleConfig.main, elem]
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

private def elemNear (d : Dir) (e : OldFeatElem P) : P :=
  if d = .up then e.high else e.low

private def elemFar (d : Dir) (e : OldFeatElem P) : P :=
  if d = .up then e.low else e.high

private def killedInv (d : Dir) (a b : OldFeatElem P) (st : FirstState P) : Prop :=
  st.segDir = d ∧
  ∃ c tail, st.std = a :: b :: c :: tail ∧
    isPeak d b c = true

private theorem appendFeature_preserves_killed (d : Dir) (a b : OldFeatElem P)
    (st : FirstState P) (cursor : Nat) (p : Pen P)
    (hinv : killedInv d a b st) :
    killedInv d a b (appendFeature st cursor p) := by
  obtain ⟨hdir, c, tail, hstd, hpeak⟩ := hinv
  refine ⟨by simp [appendFeature, hdir], ?_⟩
  cases tail with
  | nil =>
    have hrev : st.std.reverse = c :: b :: [a] := by simp [hstd]
    unfold appendFeature
    rw [hrev]
    dsimp only
    split_ifs with hinc hr1 htie hr2
    · exact ⟨c, [⟨p.range.hi, p.range.lo, cursor⟩], by simp [hstd], hpeak⟩
    · exact ⟨c, [⟨p.range.hi, p.range.lo, cursor⟩], by simp [hstd], hpeak⟩
    · exact ⟨c, [], hstd, hpeak⟩
    · -- R3 分支：因 `peak = isPeak d b c = true`，进入 R3 必有 `gapAB = true` 且 `leftInc = true`
      have hpeak_bc : isPeak st.segDir b c = true := by simpa [hdir] using hpeak
      have hgap_and_left : hasGapAB d b c = true ∧ (p.range.hi ≤ c.high ∧ c.low ≤ p.range.lo) := by
        simp only [hpeak_bc, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not,
          not_or, not_not, hdir] at hr2
        rcases hr2 with ⟨hgap, hleft⟩
        exact ⟨hgap, hleft⟩
      refine ⟨⟨(if st.dirState = .up then (max c.high p.range.hi, max c.low p.range.lo)
          else (min c.high p.range.hi, min c.low p.range.lo)).1,
        (if st.dirState = .up then (max c.high p.range.hi, max c.low p.range.lo)
          else (min c.high p.range.hi, min c.low p.range.lo)).2,
        if isPeak st.segDir b c then c.strokeIdx else cursor⟩, [], by simp, ?_⟩
      obtain ⟨hgap, hlo_le, hhi_le⟩ := hgap_and_left
      have hp_ord : p.range.lo ≤ p.range.hi := p.range.ordered
      cases hd : d <;> cases hds : st.dirState <;>
        simp_all [isPeak, hasGapAB] <;> grind
    · exact ⟨c, [⟨p.range.hi, p.range.lo, cursor⟩], by simp [hstd], hpeak⟩
  | cons d0 ds =>
    have hrev_len : ∃ last revTail, st.std.reverse = last :: revTail ∧
        revTail.reverse = a :: b :: c :: ds.dropLast := by
      have hne : (d0 :: ds) ≠ [] := List.cons_ne_nil _ _
      refine ⟨(d0 :: ds).getLast hne, ((a :: b :: c :: (d0 :: ds).dropLast)).reverse, ?_, by simp⟩
      have hsplit : st.std = (a :: b :: c :: (d0 :: ds).dropLast) ++ [(d0 :: ds).getLast hne] := by
        rw [hstd]
        simp [List.dropLast_append_getLast hne]
      rw [hsplit, List.reverse_append]
      simp
    obtain ⟨last, revTail, hrev, hrevTail⟩ := hrev_len
    unfold appendFeature
    rw [hrev]
    dsimp only
    split_ifs
    · exact ⟨c, (d0 :: ds) ++ [⟨p.range.hi, p.range.lo, cursor⟩], by simp [hstd], hpeak⟩
    · exact ⟨c, (d0 :: ds) ++ [⟨p.range.hi, p.range.lo, cursor⟩], by simp [hstd], hpeak⟩
    · exact ⟨c, d0 :: ds, hstd, hpeak⟩
    · refine ⟨c, ds.dropLast ++ [_], ?_, hpeak⟩
      simp [hrevTail]
    · exact ⟨c, (d0 :: ds) ++ [⟨p.range.hi, p.range.lo, cursor⟩], by simp [hstd], hpeak⟩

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
      obtain ⟨_, c, tail, hstd', hpeak'⟩ := hinv'
      have hc : (appendFeature st cursor p).std[2]? = some c := by simp [hstd']
      have hfail : caseOneConfirms d a b c = false := by
        cases d <;> simp_all [isPeak, caseOneConfirms] <;> grind
      simp [hc, hfail, ih (cursor + 1) _ ⟨hinv'.1, c, tail, hstd', hpeak'⟩]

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
      · -- 顺向笔严格越过转折点 `tip`：scanMain 立刻为 none；
        -- 若 `ps` 为空，oldCase1Loop 也为 false；若 `ps = q :: qs`，则下一笔 `q` 为反向笔且起点 = `p.stop` > `tip`，立即进入 killedInv！
        have hscan : scanMain d f.start.pivot.extreme f.stop.pivot.extreme (p :: ps) = none := by
          simp [scanMain, habort]
        rw [hscan]
        simp only [oldCase1Loop, hp_dir, ite_true, reduceCtorEq, iff_false, Bool.not_eq_true]
        cases ps with
        | nil => rfl
        | cons q qs =>
          obtain ⟨⟨hpq_dir, hpq_link⟩, _⟩ := List.isChain_cons_cons.mp hch'
          have hq_rev : q.dir ≠ d := by
            intro hq; exact hpq_dir (hp_dir.trans hq.symm)
          have hq_not_d : ¬ q.dir = d := hq_rev
          unfold oldCase1Loop
          rw [if_neg hq_not_d]
          have hpeak_bq : isPeak d ⟨f.range.hi, f.range.lo, pivot⟩ ⟨q.range.hi, q.range.lo, cursor + 1⟩ = true := by
            obtain ⟨hfn, _⟩ := hfit_f
            have hq_start : q.start.pivot.extreme = p.stop.pivot.extreme := by
              simpa using congrArg LocalFractal.extreme hpq_link.symm
            cases d <;> simp only [isPeak, fits, near, advances, Pen.range] at hfn habort ⊢ <;>
              rw [hq_start] <;> grind
          have hrev_st : st.std.reverse = [⟨f.range.hi, f.range.lo, pivot⟩, a] := by simp [hb_eq]
          have hstd_q : (appendFeature st (cursor + 1) q).std =
              [a, ⟨f.range.hi, f.range.lo, pivot⟩, ⟨q.range.hi, q.range.lo, cursor + 1⟩] := by
            unfold appendFeature
            rw [hrev_st]
            dsimp only
            by_cases hinc : (decide (q.range.hi ≤ f.range.hi ∧ f.range.lo ≤ q.range.lo) ||
                decide (f.range.hi ≤ q.range.hi ∧ q.range.lo ≤ f.range.lo)) = true
            · -- 若互含，因 `isPeak d b q = true` 且 `q.range` 在段方向严格更极端，必为 `rightInc && moreExtreme`（R1）
              have hr1 : decide (f.range.hi ≤ q.range.hi ∧ q.range.lo ≤ f.range.lo) = true ∧
                  (if st.segDir = .up then decide (f.range.hi < q.range.hi) else decide (q.range.lo < f.range.lo)) = true := by
                cases d <;> simp_all [isPeak] <;> grind
              simp [hinc, hr1.1, hr1.2, hb_eq]
            · simp [hinc, hb_eq]
          have hfail : caseOneConfirms d a ⟨f.range.hi, f.range.lo, pivot⟩ ⟨q.range.hi, q.range.lo, cursor + 1⟩ = false := by
            cases d <;> simp_all [isPeak, caseOneConfirms] <;> grind
          have hkill : killedInv d a ⟨f.range.hi, f.range.lo, pivot⟩ (appendFeature st (cursor + 1) q) :=
            ⟨by simp [appendFeature, hdir], ⟨q.range.hi, q.range.lo, cursor + 1⟩, [], hstd_q, hpeak_bq⟩
          have hc : (appendFeature st (cursor + 1) q).std[2]? = some ⟨q.range.hi, q.range.lo, cursor + 1⟩ := by
            simp [hstd_q]
          simp [hc, hfail, oldCase1Loop_false_of_killed d a ⟨f.range.hi, f.range.lo, pivot⟩ (cursor + 2) _ qs hkill]
      · have habort_f : advances d f.start.pivot.extreme p.stop.pivot.extreme = false :=
          Bool.eq_false_iff.mpr habort
        simp only [oldCase1Loop, scanMain, hp_dir, ite_true, habort_f, Bool.false_eq_true, ite_false,
          not_true_eq_false, false_and]
        exact ih p (cursor + 1) st hb_eq hdir hpeak hnogap (fun _ => habort_f) hch' hgeo'
    · -- `p.dir ≠ d`（反向笔）
      have hprev_d : prev.dir = d := FM33.Absorb.other_dir hprev_dir.symm hp_dir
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
      · -- 反向笔严格破第一笔终点 `f.stop`，且起点未严格越过 `f.start`（允许并列）：
        -- `scanMain` 返回 `some .noGap`；`appendFeature` 走 Tie1 或无包含追加 `p`，`caseOneConfirms` 为 `true`！
        have hscan : scanMain d f.start.pivot.extreme f.stop.pivot.extreme (p :: ps) = some .noGap := by
          simp [scanMain, hp_stop_cap, hp_dir, hbr]
        rw [hscan]
        simp only [iff_true]
        unfold oldCase1Loop
        rw [if_neg hp_dir]
        have hstd_p : (appendFeature st cursor p).std =
            [a, ⟨f.range.hi, f.range.lo, pivot⟩, ⟨p.range.hi, p.range.lo, cursor⟩] := by
          unfold appendFeature
          rw [hrev_st]
          dsimp only
          obtain ⟨hfn, hff⟩ := hfit_f
          obtain ⟨hpn, hpf⟩ := hfit_p
          by_cases hinc : (decide (p.range.hi ≤ f.range.hi ∧ f.range.lo ≤ p.range.lo) ||
              decide (f.range.hi ≤ p.range.hi ∧ p.range.lo ≤ f.range.lo)) = true
          · -- 必是与 `tip` 并列且破 `base`，即 `rightInc && tieExtreme && !leftInc && peak && !gapAB`（Tie1）
            have hnot_r1 : ¬ (decide (f.range.hi ≤ p.range.hi ∧ p.range.lo ≤ f.range.lo) = true ∧
                (if st.segDir = .up then decide (f.range.hi < p.range.hi) else decide (p.range.lo < f.range.lo)) = true) := by
              cases d <;> simp_all [near, far, advances, Dir.flip] <;> grind
            have htie1 : decide (f.range.hi ≤ p.range.hi ∧ p.range.lo ≤ f.range.lo) = true ∧
                (if st.segDir = .up then decide (p.range.hi = f.range.hi) else decide (p.range.lo = f.range.lo)) = true ∧
                decide (p.range.hi ≤ f.range.hi ∧ f.range.lo ≤ p.range.lo) = false ∧
                isPeak st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩ = true ∧
                hasGapAB st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩ = false := by
              cases d <;> simp_all [near, far, advances, Dir.flip] <;> grind
            simp [hinc, hnot_r1, htie1.1, htie1.2.1, htie1.2.2.1, htie1.2.2.2.1, htie1.2.2.2.2, hb_eq]
          · simp [hinc, hb_eq]
        have hconf : caseOneConfirms d a ⟨f.range.hi, f.range.lo, pivot⟩ ⟨p.range.hi, p.range.lo, cursor⟩ = true := by
          obtain ⟨hfn, hff⟩ := hfit_f
          obtain ⟨hpn, hpf⟩ := hfit_p
          cases d <;> simp_all [isPeak, caseOneConfirms, near, far, advances, Dir.flip] <;> grind
        have hc : (appendFeature st cursor p).std[2]? = some ⟨p.range.hi, p.range.lo, cursor⟩ := by
          simp [hstd_p]
        simp [hc, hconf]
      · -- 反向笔未破终点 `f.stop` 且未破起点 `f.start`：即 `p ⊂ f`（`leftInc = true`），
        -- `appendFeature` 走 R2 原样返回 `st`；`scanMain` 与 `oldCase1Loop` 双双进入 `ps`！
        have hbr_f : advances d.flip f.stop.pivot.extreme p.stop.pivot.extreme = false :=
          Bool.eq_false_iff.mpr hbr
        have happ_eq : appendFeature st cursor p = st := by
          unfold appendFeature
          rw [hrev_st]
          dsimp only
          obtain ⟨hfn, hff⟩ := hfit_f
          obtain ⟨hpn, hpf⟩ := hfit_p
          have hleft : decide (p.range.hi ≤ f.range.hi ∧ f.range.lo ≤ p.range.lo) = true := by
            cases d <;> simp_all [near, far, advances, Dir.flip] <;> grind
          have hnot_r1 : ¬ (decide (f.range.hi ≤ p.range.hi ∧ p.range.lo ≤ f.range.lo) = true ∧
              (if st.segDir = .up then decide (f.range.hi < p.range.hi) else decide (p.range.lo < f.range.lo)) = true) := by
            cases d <;> simp_all [near, far, advances, Dir.flip] <;> grind
          have hnot_tie1 : ¬ (decide (f.range.hi ≤ p.range.hi ∧ p.range.lo ≤ f.range.lo) = true ∧
              (if st.segDir = .up then decide (p.range.hi = f.range.hi) else decide (p.range.lo = f.range.lo)) = true ∧
              decide (p.range.hi ≤ f.range.hi ∧ f.range.lo ≤ p.range.lo) = false ∧
              isPeak st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩ = true ∧
              hasGapAB st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩ = false) := by
            simp [hleft]
          have hr2 : isPeak st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩ = true ∧
              hasGapAB st.segDir a ⟨f.range.hi, f.range.lo, pivot⟩ = false := by
            simp [hdir, hpeak, hnogap]
          simp [hleft, hnot_r1, hnot_tie1, hr2.1, hr2.2]
        have hnone : st.std[2]? = none := by simp [hb_eq]
        simp only [oldCase1Loop, scanMain, hp_dir, ite_false, hp_stop_cap, hbr_f, Bool.false_eq_true,
          and_false, happ_eq, hnone]
        exact ih p (cursor + 1) st hb_eq hdir hpeak hnogap (fun eq => (hp_dir eq).elim) hch' hgeo'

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
    split_ifs
    · rfl
    · rfl
    · exact ih _ _ _ _ _

/-- `Combo.breakPure81` 在第一种情况入口门成立时精确等于 `scanFractal`（从而等价于 `fracIdx.isSome`）。 -/
theorem breakPure81_noGap_eq_scanFractal (d : Dir) (before : List (Pen P))
    (f s t : Pen P) (rest : List (Pen P))
    (hgate : Case1Gate d before (f :: s :: t :: rest))
    (hch : (f :: s :: t :: rest).IsChain links)
    (hgeo : geometry d (f :: s :: t :: rest)) :
    FM33.Combo.breakPure81 d before (f :: s :: t :: rest) =
      scanFractal d f.start.pivot.extreme f.stop.pivot.extreme (s :: t :: rest) := by
  obtain ⟨l, f', s', t', rest', hl, heq, hf, hs, ht, hov, hadv, hnogap⟩ := hgate
  cases heq
  have hcond : (decide (f.dir = d) || decide (s.dir ≠ d) || decide (t.dir = d) ||
      !decide (overlapsList f.range [s.range, t.range])) = false := by
    simp [hf, hs, ht, hov]
  have hmode : (if hasFeatureGap l (elem f before.length)
      then SegTermKind.secondFractal else SegTermKind.noGap) = SegTermKind.noGap :=
    if_neg hnogap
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
    have hlow := FM33.Absorb.fracIdx_lower d tip L i k (p :: ps) h
    have hsub : k - i + 1 = (k - i) + 1 := rfl
    rw [hsub, List.take_succ_cons]
    simp only [fracIdx] at h
    split at h <;> try contradiction
    rename_i habort
    simp only [markForward, habort, ite_false, FM33.Absorb.mark]
    split at h
    · rename_i hrev
      rw [ite_eq_left hrev, ite_eq_left hrev]
      split at h
      · rename_i hhit
        rw [ite_eq_left hhit, ite_eq_left hhit]
      · rename_i hmiss
        rw [ite_eq_right hmiss, ite_eq_right hmiss]
        have hlow' := FM33.Absorb.fracIdx_lower d tip _ (i + 1) k ps h
        have hsub' : k - i = k - (i + 1) + 1 := by omega
        rw [hsub']
        by_cases hupd : advances d L p.stop.pivot.extreme = true ∨ p.stop.pivot.extreme = L
        · have hnotbr : advances d.flip L p.stop.pivot.extreme ≠ true :=
            (FM33.Absorb.not_adv_flip_iff d L p.stop.pivot.extreme).mp hupd
          have hlift : (if advances d L p.stop.pivot.extreme = true then p.stop.pivot.extreme else L) =
              p.stop.pivot.extreme := FM33.Absorb.lift_stop d L p.stop.pivot.extreme hnotbr
          rw [hlift] at h
          rw [ite_eq_left hupd, ite_eq_left hupd]
          exact ih p.stop.pivot.extreme (i + 1) i h
        · have hbr : advances d.flip L p.stop.pivot.extreme = true :=
            not_not.mp ((FM33.Absorb.not_adv_flip_iff d L p.stop.pivot.extreme).not.mp hupd)
          have hna : advances d L p.stop.pivot.extreme = false :=
            FM33.Absorb.adv_flip_not_adv d L p.stop.pivot.extreme hbr
          simp only [hna, Bool.false_eq_true, ite_false] at h
          rw [ite_eq_right hupd, ite_eq_right hupd]
          exact ih L (i + 1) last h
    · rename_i hsame
      rw [ite_eq_right hsame, ite_eq_right hsame]
      have hlow' := FM33.Absorb.fracIdx_lower d tip L (i + 1) k ps h
      have hsub' : k - i = k - (i + 1) + 1 := by omega
      rw [hsub']
      exact ih L (i + 1) last h

/-- 当 `fracIdx` 命中时，纯前向首笔约化 `cutForward` 与 `Absorb.reduce` 逐位一致。 -/
theorem cutForward_eq_reduce_of_fracIdx (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    cutForward d f xs = reduce d f xs := by
  have hm := markForward_eq_mark_of_fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 0 k xs hit
  have hlow := FM33.Absorb.fracIdx_lower d f.start.pivot.extreme f.stop.pivot.extreme 1 k xs hit
  have hk : k - 1 + 1 = k := by omega
  rw [hk] at hm
  simp [cutForward, reduce, hit, cutAt, hm]

private theorem firstBreakNoTie_iff_fracIdx_aux (d : Dir) (tip L : P) (xs : List (Pen P))
    (hnone : fracIdx d tip L 1 xs = none) :
    ∀ L', (advances d L L' = true ∨ L' = L) → firstBreakNoTie d tip L' xs = false := by
  induction xs generalizing L with
  | nil => intro L' _; rfl
  | cons p ps ih =>
    intro L' hLL'
    simp only [fracIdx] at hnone
    simp only [firstBreakNoTie]
    by_cases habort : advances d tip p.stop.pivot.extreme = true
    · simp [habort]
    · have habort_f : advances d tip p.stop.pivot.extreme = false := Bool.eq_false_iff.mpr habort
      rw [ite_eq_right habort] at hnone
      rw [habort_f, ite_false]
      by_cases hrev : p.dir ≠ d
      · rw [ite_eq_left hrev] at hnone
        by_cases hhitL : p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true
        · rw [ite_eq_left hhitL] at hnone; contradiction
        · rw [ite_eq_right hhitL] at hnone
          have hno_hitL' : ¬ (p.start.pivot.extreme ≠ tip ∧ advances d.flip L' p.stop.pivot.extreme = true) := by
            intro h
            apply hhitL
            refine ⟨h.1, ?_⟩
            cases d <;> simp_all [advances, Dir.flip] <;> grind
          have hcond : (decide (p.dir ≠ d) && decide (p.start.pivot.extreme ≠ tip) &&
              advances d.flip L' p.stop.pivot.extreme) = false := by
            by_cases hnt : p.start.pivot.extreme ≠ tip
            · have hf : advances d.flip L' p.stop.pivot.extreme = false :=
                Bool.eq_false_iff.mpr fun hb => hno_hitL' ⟨hnt, hb⟩
              simp [hrev, hnt, hf]
            · simp [hrev, hnt]
          rw [hcond, ite_false]
          have hnone1 : fracIdx d tip (if advances d L p.stop.pivot.extreme = true then p.stop.pivot.extreme else L) 1 ps = none := by
            have hsh := (idx_shift d tip (if advances d L p.stop.pivot.extreme = true then p.stop.pivot.extreme else L) ps 1).2
            rw [hnone] at hsh
            cases hh : fracIdx d tip (if advances d L p.stop.pivot.extreme = true then p.stop.pivot.extreme else L) 1 ps with
            | none => rfl
            | some v => simp [hh] at hsh
          -- 若 `p.stop` 更新了 `L` 使其超过 `L'`，仍不对？Wait: 我们需要 `L'` 是 `markForward` 的结果，不是任意 `L'`！
          -- 哦！注意如果 `L` 变成比 `L'` 更大，那 `L' < L_new` 就会反过来！
          -- 所以这条引理只需要 `L' = L`（即对 `Absorb.reduce` 恒等情形），对 `cutForward` 另写直接追踪 `markForward` 的引理！
          sorry
      · rw [ite_eq_right hrev] at hnone
        have hcond : (decide (p.dir ≠ d) && decide (p.start.pivot.extreme ≠ tip) &&
            advances d.flip L' p.stop.pivot.extreme) = false := by simp [hrev]
        rw [hcond, ite_false]
        have hnone1 : fracIdx d tip L 1 ps = none := by
          have hsh := (idx_shift d tip L ps 1).2
          rw [hnone] at hsh
          cases hh : fracIdx d tip L 1 ps with
          | none => rfl
          | some v => simp [hh] at hsh
        exact ih L hnone1 L' hLL'

end FM33.Reconcile7179

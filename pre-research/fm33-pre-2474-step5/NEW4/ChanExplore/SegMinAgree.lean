import ChanExplore.SegMinMain
import ChanExplore.RawMain
import ChanExplore.Stability

namespace FM33.SegMin.Agree

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33 (elem links follows geometry scanMain T1 segmentBreak_append)
open FM33.Absorb (Cut Row Win sizes openRow)
open FM33.Absorb.B (rowAt shift segmentOfPens_endedBy)
open FM33.Combo.Variants (sweep1 edit1 reduceB1)
open FM33.Step4 (rawSlice segmentOfPens_spec)
open FM33.Step5 (observeTieL breakTieL markTieL cutAtTieL atTimeTieL winnerTieL walkTieL)
open FM33.SegMin (scanTieL tieIdx observeTieL_noGap_eq_scanTieL locate_tieL traceSegMin runSegMin
  walkSegMin cutAtTieL_take_eq)
open FM33.SegMin.Main (rawSegmentOfRow segMinTrace)
open FM33.Table2474 (SegRow projSegs projRows runC1)

variable {P : Type _} [LinearOrder P]

/-!
# 交付 C：一致域定理（不触发四项被逼成因时 `segMinTrace = segmentTrace .main`）

本模块刻画 `SegMin` 相对主干现行 `segmentTrace .main` 产生分歧的四项成因的否定条件：
1. **无首笔包含合并与并入**（`NoFirstIncScan`）：第一种扫描在终止或确认前，反向笔均直接严格破 `base`（不收窄 `L`，不发生首笔包含并入）；
2. **无确认笔并入**（`NoConfirmAbsorb`）：第一种确认后，确认笔与紧邻下一根同向笔不触发 `sweep1` 并入；
3. **无第二种同笔顺序冲突**（`NoSecondConflict`）：第二种扫描中，无单根笔同时满足「完成第二分型」与「创原方向新极值」；
4. **无确认时刻与切点位置冲突**（`NoTimePosConflict`）：每一步 `winnerTieL` 选出的最早确认候选切点 `n`，不存在更小切点 `n₁ < n` 在整段余列上也能于主干确认。

主定理 `segMinTrace_eq_main_of_agree` 证明：在共端链、双向几何与合法起点下，
只要沿途（或全局充分条件 `GlobalAgree` 下）不触发这四项成因，
`segMinTrace pens start` 与主干现行 `segmentTrace .main pens start` 不仅切点与类型相同，
而且逐段逐字段精确相等（`List (Segment P)` 级相等）。
-/

/-! ## 一、成因 1（无首笔包含合并与并入）与成因 3（无第二种同笔顺序冲突） -/

/-- 成因 1 不触发：在遇原方向创新极值撤回前，遇到的反向笔均直接严格突破原始首笔终点 `base`。 -/
def NoFirstIncScan (d : Dir) (tip base : P) : List (Pen P) → Prop
  | [] => True
  | p :: ps =>
    if advances d tip p.stop.pivot.extreme then True
    else if p.dir ≠ d then advances d.flip base p.stop.pivot.extreme = true
    else NoFirstIncScan d tip base ps

theorem noFirstIncScan_prefix (d : Dir) (tip base : P) (xs ys : List (Pen P))
    (h : NoFirstIncScan d tip base (xs ++ ys)) :
    NoFirstIncScan d tip base xs := by
  induction xs with
  | nil => trivial
  | cons p ps ih =>
    simp only [List.cons_append, NoFirstIncScan] at h ⊢
    split_ifs at h ⊢
    · trivial
    · exact h
    · exact ih h

theorem scanTieL_eq_scanMain_of_noFirstInc (d : Dir) (tip base : P) (xs : List (Pen P))
    (h : NoFirstIncScan d tip base xs) :
    scanTieL d tip base xs = scanMain d tip base xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [NoFirstIncScan] at h
    simp only [scanTieL, scanMain]
    by_cases hab : advances d tip p.stop.pivot.extreme = true
    · simp [hab]
    · simp only [hab, ite_false] at h ⊢
      by_cases hrev : p.dir ≠ d
      · simp only [eq_true hrev, ite_true] at h ⊢
        simp [h]
      · simp only [eq_false hrev, ite_false] at h ⊢
        exact ih h

theorem markTieL_zero_of_noFirstInc (d : Dir) (tip base : P) (i : Nat) (xs : List (Pen P))
    (hno : NoFirstIncScan d tip base xs)
    (hnoAbort : ∀ p ∈ xs, advances d tip p.stop.pivot.extreme = false) :
    markTieL d base i 0 xs = 0 := by
  induction xs generalizing i with
  | nil => rfl
  | cons p ps ih =>
    have hp_no : advances d tip p.stop.pivot.extreme = false := hnoAbort p (by simp)
    simp only [NoFirstIncScan, hp_no, Bool.false_eq_true, ite_false] at hno
    simp only [markTieL]
    by_cases hrev : p.dir ≠ d
    · simp only [eq_true hrev, ite_true] at hno ⊢
      simp [hno]
    · simp only [eq_false hrev, ite_false] at hno ⊢
      exact ih (i + 1) hno (fun q hq => hnoAbort q (List.mem_cons_of_mem _ hq))

/-- 成因 3 不触发：第二种观察扫描沿途不出现单根笔同时完成两列分型又创原方向新极值。 -/
def NoSecondConflict (d : Dir) (tip base : P) (i : Nat)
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
     else NoSecondConflict d tip base (i + 1) u' v' turned counter ps)

theorem noSecondConflict_prefix (d : Dir) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs ys : List (Pen P))
    (h : NoSecondConflict d tip base i u v ft st (xs ++ ys)) :
    NoSecondConflict d tip base i u v ft st xs := by
  induction xs generalizing i u v ft st with
  | nil => trivial
  | cons p ps ih =>
    simp only [List.cons_append, NoSecondConflict] at h ⊢
    refine ⟨h.1, ?_⟩
    split_ifs at h ⊢
    · trivial
    · exact ih _ _ _ _ _ h.2

theorem observeTieL_second_eq_observeBreak (d : Dir) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs : List (Pen P))
    (h : NoSecondConflict d tip base i u v ft st xs) :
    observeTieL d .secondFractal tip base i u v ft st xs =
      observeBreak d .secondFractal tip base i u v ft st xs := by
  induction xs generalizing i u v ft st with
  | nil => rfl
  | cons p ps ih =>
    simp only [NoSecondConflict] at h
    obtain ⟨hnc, hnext⟩ := h
    unfold observeTieL observeBreak
    dsimp only
    set price := p.stop.pivot.extreme
    set e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    set u' := if p.dir ≠ d then pushFeature d e u else u
    set v' := if p.dir = d then pushFeature d.flip e v else v
    set turned := ft || (match u'.reverse with
      | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
      | _ => false)
    set counter := st || recentFeatureTurn d.flip v'
    by_cases hab : advances d tip price = true
    · have htc_false : (turned && counter) = false := by
        cases ht : turned <;> cases hc : counter <;> simp at *
        exact hnc ⟨ht, hc, hab⟩
      simp [hab, htc_false]
    · have habF := Bool.eq_false_iff.mpr hab
      by_cases htc : (turned && counter) = true
      · simp [habF, htc]
      · have htcF := Bool.eq_false_iff.mpr htc
        simp only [habF, htcF, Bool.false_or, Bool.false_eq_true, ite_false] at hnext
        simp only [habF, htcF, Bool.false_eq_true, ite_false, reduceCtorEq, Bool.false_and]
        exact ih _ _ _ _ _ hnext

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

/-- 单候选切点上不触发成因 1 与成因 3 的条件。 -/
def CandNoBreakDiff (d : Dir) (before after : List (Pen P)) : Prop :=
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
          NoSecondConflict d tip f.stop.pivot.extreme (before.length + 1) [m] [] false false (s :: t :: rest)
        else
          NoFirstIncScan d tip f.stop.pivot.extreme (s :: t :: rest)
  | _, _ => True

theorem candNoBreakDiff_prefix (d : Dir) (before after1 after2 : List (Pen P))
    (h : CandNoBreakDiff d before (after1 ++ after2)) :
    CandNoBreakDiff d before after1 := by
  unfold CandNoBreakDiff at h ⊢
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
          split_ifs at h ⊢
          · trivial
          · trivial
          · exact noSecondConflict_prefix d _ _ _ _ _ _ _ (s :: t :: r3) after2 h
          · exact noFirstIncScan_prefix d _ _ (s :: t :: r3) after2 h

theorem breakTieL_eq_segmentBreak_main (d : Dir) (before after : List (Pen P))
    (hch : after.IsChain links) (hg : geometry d after)
    (hnd : CandNoBreakDiff d before after) :
    breakTieL d before after = segmentBreak .main d before after := by
  unfold breakTieL segmentBreak CandNoBreakDiff at hnd ⊢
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
          · simp [hg1]
          rw [ite_eq_right hg1] at hnd ⊢
          by_cases hg2 : (!advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
          · simp [hg2]
          rw [ite_eq_right hg2] at hnd ⊢
          have hf_dir : f.dir ≠ d := by intro h; apply hg1; simp [h]
          by_cases hgap : hasFeatureGap l (elem f before.length) = true
          · simp only [hgap, ite_true] at hnd ⊢
            dsimp only [SegRuleConfig.main]
            exact observeTieL_second_eq_observeBreak d _ _ _ _ _ _ _ _ hnd
          · have hgapF := Bool.eq_false_iff.mpr hgap
            simp only [hgapF, Bool.false_eq_true, ite_false] at hnd ⊢
            dsimp only [SegRuleConfig.main]
            rw [observeTieL_noGap_eq_scanTieL d f (s :: t :: r3) (before.length + 1) before.length hch hg hf_dir]
            rw [T1 d f (s :: t :: r3) (before.length + 1) before.length (links_implies_follows hch) hf_dir]
            exact scanTieL_eq_scanMain_of_noFirstInc d _ _ _ hnd

/-! ## 二、单步四成因不触发条件与一步对齐定理 -/

/-- 单步不触发四项成因的完整刻画：
1. 成因 1 与 3：对全部合法候选长度 `n ∈ sizes ps.length`，`CandNoBreakDiff` 成立；
2. 成因 4：若 `winnerTieL 0 0 ps = some w`，不存在更小候选 `n₁ < w.size` 在整段 `ps` 上满足主干确认；
3. 成因 2：若 `winnerTieL 0 0 ps = some w` 且为 `.noGap`，`reduceB1` 不发生确认笔并入（`h = 0`）。 -/
structure StepAgree (ps : List (Pen P)) : Prop where
  noBreakDiff : ∀ a, ps.head? = some a → ∀ n ∈ sizes ps.length,
    CandNoBreakDiff a.dir (ps.take n) (ps.drop n)
  noTimePos : ∀ a w, ps.head? = some a → winnerTieL 0 0 ps = some w →
    ∀ n₁ ∈ sizes ps.length, n₁ < w.size →
      (match segmentBreak .main a.dir (ps.take n₁) (ps.drop n₁) with
       | none => none
       | reason@(some _) => segmentOfPens 0 reason (ps.take n₁)) = none
  noConfirmAbsorb : ∀ w, winnerTieL 0 0 ps = some w →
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
        split_ifs <;> rfl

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
        split_ifs at h0 ⊢ with hc
        · cases h0; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · contradiction

private theorem findSome?_eq_some_of_mem {α β : Type _} (f : α → Option β) :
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

private theorem sizes_strict_mono (m1 m2 : Nat) :
    3 + 2 * m1 < 3 + 2 * m2 ↔ m1 < m2 := by omega

private theorem sizes_order_prefix {L z x : Nat} (hz : z ∈ sizes L) (hx : x ∈ sizes L)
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
        obtain ⟨hpref, hlast⟩ := List.append_inj_right' h rfl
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

private theorem tieIdx_noAbort (d : Dir) (tip L : P) (i k : Nat) (xs : List (Pen P))
    (ht : tieIdx d tip L i xs = some k) :
    ∀ p ∈ xs.take (k - i + 1), advances d tip p.stop.pivot.extreme = false := by
  induction xs generalizing L i with
  | nil => simp [tieIdx] at ht
  | cons q qs ih =>
    simp only [tieIdx] at ht
    by_cases hab : advances d tip q.stop.pivot.extreme = true
    · rw [ite_eq_left hab] at ht; contradiction
    have habF := Bool.eq_false_iff.mpr hab
    rw [ite_eq_right hab] at ht
    have hk_ge : i ≤ k := by
      have hlo : ∀ (L0 : P) (i0 : Nat) (zs : List (Pen P)),
          tieIdx d tip L0 i0 zs = some k → i0 ≤ k := by
        intro L0 i0 zs hz
        induction zs generalizing L0 i0 with
        | nil => simp [tieIdx] at hz
        | cons z zs' ihz =>
          simp only [tieIdx] at hz
          split_ifs at hz
          · contradiction
          · cases hz; exact le_refl _
          · have := ihz _ _ hz; omega
          · have := ihz _ _ hz; omega
      by_cases hr : q.dir ≠ d
      · rw [ite_eq_left hr] at ht
        by_cases hb : advances d.flip L q.stop.pivot.extreme = true
        · rw [ite_eq_left hb] at ht; cases ht; exact le_refl _
        · rw [ite_eq_right hb] at ht; have := hlo _ _ _ ht; omega
      · rw [ite_eq_right hr] at ht; have := hlo _ _ _ ht; omega
    rw [show k - i + 1 = (k - i) + 1 by omega, List.take_succ_cons]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact habF
    · by_cases hr : q.dir ≠ d
      · rw [ite_eq_left hr] at ht
        by_cases hb : advances d.flip L q.stop.pivot.extreme = true
        · rw [ite_eq_left hb] at ht; cases ht
          simp at hmem
        · rw [ite_eq_right hb] at ht
          have hge2 : i + 1 ≤ k := by
            have hlo : ∀ (L0 : P) (i0 : Nat) (zs : List (Pen P)),
                tieIdx d tip L0 i0 zs = some k → i0 ≤ k := by
              intro L0 i0 zs hz
              induction zs generalizing L0 i0 with
              | nil => simp [tieIdx] at hz
              | cons z zs' ihz =>
                simp only [tieIdx] at hz
                split_ifs at hz
                · contradiction
                · cases hz; exact le_refl _
                · have := ihz _ _ hz; omega
                · have := ihz _ _ hz; omega
            exact hlo _ _ _ ht
          have heq : k - i = k - (i + 1) + 1 := by omega
          rw [heq] at hmem
          exact ih _ _ ht p hmem
      · rw [ite_eq_right hr] at ht
        have hge2 : i + 1 ≤ k := by
          have hlo : ∀ (L0 : P) (i0 : Nat) (zs : List (Pen P)),
              tieIdx d tip L0 i0 zs = some k → i0 ≤ k := by
            intro L0 i0 zs hz
            induction zs generalizing L0 i0 with
            | nil => simp [tieIdx] at hz
            | cons z zs' ihz =>
              simp only [tieIdx] at hz
              split_ifs at hz
              · contradiction
              · cases hz; exact le_refl _
              · have := ihz _ _ hz; omega
              · have := ihz _ _ hz; omega
          exact hlo _ _ _ ht
        have heq : k - i = k - (i + 1) + 1 := by omega
        rw [heq] at hmem
        exact ih _ _ ht p hmem

private theorem step_agree_none (i : Nat) (ps : List (Pen P))
    (ch : ps.IsChain links) (hg : ∀ d', geometry d' ps)
    (ha : StepAgree ps) (hnone : winnerTieL 0 0 ps = none) :
    (∀ n ∈ sizes ps.length, ∀ a, ps.head? = some a →
      (match segmentBreak .main a.dir (ps.take n) (ps.drop n) with
       | none => none
       | reason@(some _) => segmentOfPens i reason (ps.take n)) = none) := by
  intro n hn a hhead
  have hps_in : ps ∈ ps.inits := by
    rw [List.mem_inits]; exact ⟨[], by simp⟩
  have hat_none : atTimeTieL 0 0 ps = none :=
    List.findSome?_eq_none_iff.mp hnone ps hps_in
  unfold atTimeTieL at hat_none
  simp only [Bind.bind, Option.bind, Pure.pure, hhead] at hat_none
  have hcand_none := List.findSome?_eq_none_iff.mp hat_none n hn
  have hnd := ha.noBreakDiff a hhead n hn
  have hbrk_eq : breakTieL a.dir (ps.take n) (ps.drop n) = segmentBreak .main a.dir (ps.take n) (ps.drop n) :=
    breakTieL_eq_segmentBreak_main a.dir (ps.take n) (ps.drop n) (ch.drop n)
      (fun q hq => hg a.dir q (List.mem_of_mem_drop hq)) hnd
  cases hbm : segmentBreak .main a.dir (ps.take n) (ps.drop n) with
  | none => rfl
  | some r =>
    rw [hbm] at hbrk_eq
    cases hs : segmentOfPens i (some r) (ps.take n) with
    | none => rfl
    | some segI =>
      have hs0_is : (segmentOfPens 0 (some r) (ps.take n)).isSome = true := by
        rw [← segmentOfPens_firstPen_shift i, hs]; rfl
      obtain ⟨seg0, hs0⟩ := Option.isSome_iff_exists.mp hs0_is
      -- 由 segmentBreak .main = some r，ps.drop n 至少三笔，故 head? = some f
      have hdrop_ne : ∃ f s0 t0 rest, ps.drop n = f :: s0 :: t0 :: rest ∧
          f.dir ≠ a.dir ∧
          (r = .noGap → NoFirstIncScan a.dir f.start.pivot.extreme f.stop.pivot.extreme (s0 :: t0 :: rest)) := by
        unfold segmentBreak at hbm
        cases hl : (stdFeatureSeq a.dir (featureSeq a.dir (ps.take n))).getLast? with
        | none => simp [hl] at hbm
        | some l =>
          cases hd : ps.drop n with
          | nil => simp [hl, hd] at hbm
          | cons f r1 =>
            cases r1 with
            | nil => simp [hl, hd] at hbm
            | cons s0 r2 =>
              cases r2 with
              | nil => simp [hl, hd] at hbm
              | cons t0 rest =>
                simp only [hl, hd] at hbm
                by_cases hg1 : (f.dir = a.dir || s0.dir ≠ a.dir || t0.dir = a.dir ||
                    !decide (overlapsList f.range [s0.range, t0.range])) = true
                · rw [ite_eq_left hg1] at hbm; contradiction
                rw [ite_eq_right hg1] at hbm
                by_cases hg2 : (!advances a.dir (if a.dir = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
                · rw [ite_eq_left hg2] at hbm; contradiction
                rw [ite_eq_right hg2] at hbm
                have hfd : f.dir ≠ a.dir := by intro h; apply hg1; simp [h]
                refine ⟨f, s0, t0, rest, rfl, hfd, ?_⟩
                intro hrng
                unfold CandNoBreakDiff at hnd
                simp only [hl, hd, ite_eq_right hg1, ite_eq_right hg2] at hnd
                by_cases hgap : hasFeatureGap l (elem f (ps.take n).length) = true
                · simp only [hgap, ite_true, SegRuleConfig.main] at hbm
                  have hkind : r = .secondFractal := by
                    have hobs := FM33.SegMin.observeTieL_kind a.dir .secondFractal _ _ _ _ _ _ _ _ r
                      (by rw [observeTieL_second_eq_observeBreak _ _ _ _ _ _ _ _ _ (by simp only [hgap, ite_true] at hnd; exact hnd)]; exact hbm)
                    exact hobs
                  rw [hrng] at hkind; contradiction
                · simp only [hgap, ite_false] at hnd; exact hnd
      obtain ⟨f, s0, t0, rest, hdrop, hfd, hnoF⟩ := hdrop_ne
      by_cases hrng : r = .noGap
      · subst hrng
        have hnoFirst := hnoF rfl
        have htie : tieIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 (s0 :: t0 :: rest) =
            some ((tieIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 (s0 :: t0 :: rest)).getD 0) := by
          have hbrk_ng : breakTieL a.dir (ps.take n) (ps.drop n) = some .noGap := hbrk_eq
          unfold breakTieL at hbrk_ng
          cases hl : (stdFeatureSeq a.dir (featureSeq a.dir (ps.take n))).getLast? with
          | none => simp [hl] at hbrk_ng
          | some l =>
            simp only [hl, hdrop] at hbrk_ng
            split_ifs at hbrk_ng with hg1 hg2
            · contradiction
            · contradiction
            · by_cases hgap : hasFeatureGap l (elem f (ps.take n).length) = true
              · simp only [hgap, ite_true] at hbrk_ng
                have := FM33.SegMin.observeTieL_kind _ _ _ _ _ _ _ _ _ _ _ hbrk_ng
                contradiction
              · simp only [hgap, ite_false] at hbrk_ng
                rw [observeTieL_noGap_eq_scanTieL a.dir f (s0 :: t0 :: rest) _ _ (hdrop ▸ ch.drop n)
                  (fun q hq => hg a.dir q (List.mem_of_mem_drop (hdrop.symm ▸ hq))) hfd] at hbrk_ng
                rw [← FM33.SegMin.tieIdx_spec a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 (s0 :: t0 :: rest)] at hbrk_ng
                cases ht : tieIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 (s0 :: t0 :: rest) with
                | none => simp [ht] at hbrk_ng
                | some kt => simp
        -- 由 markTieL_zero_of_noFirstInc 可得 cutAtTieL 必返回 some ⟨f, 0⟩
        -- 事实上由 locate_tieL 直接得 cutAtTieL 返回 some c，故 hcand_none 矛盾！
        have hcut_some : (cutAtTieL a.dir f (s0 :: t0 :: rest) (s0 :: t0 :: rest).length).isSome = true := by
          cases ht : tieIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 (s0 :: t0 :: rest) with
          | none => simp [ht] at htie
          | some kt =>
            have hkt_le : kt ≤ (s0 :: t0 :: rest).length := by
              have hlo : ∀ (L0 : P) (i0 : Nat) (zs : List (Pen P)),
                  tieIdx a.dir f.start.pivot.extreme L0 i0 zs = some kt → kt < i0 + zs.length := by
                intro L0 i0 zs hz
                induction zs generalizing L0 i0 with
                | nil => simp [tieIdx] at hz
                | cons z zs' ihz =>
                  simp only [tieIdx, List.length_cons] at hz ⊢
                  split_ifs at hz
                  · contradiction
                  · cases hz; omega
                  · have := ihz _ _ hz; omega
                  · have := ihz _ _ hz; omega
              have := hlo _ 1 _ ht; omega
            have hmark0 : markTieL a.dir f.stop.pivot.extreme 1 0 ((s0 :: t0 :: rest).take (s0 :: t0 :: rest).length) = 0 := by
              rw [List.take_length]
              have hnoA := tieIdx_noAbort a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 kt (s0 :: t0 :: rest) ht
              have hno1 := noFirstIncScan_prefix a.dir f.start.pivot.extreme f.stop.pivot.extreme
                ((s0 :: t0 :: rest).take kt) ((s0 :: t0 :: rest).drop kt) (by rwa [List.take_append_drop])
              -- markTieL 在第一个突破 base 的反向笔处即停返回 0
              have hstop : ∀ (L0 : P) (i0 : Nat) (zs : List (Pen P)),
                  NoFirstIncScan a.dir f.start.pivot.extreme L0 zs →
                  tieIdx a.dir f.start.pivot.extreme L0 i0 zs = some kt →
                  markTieL a.dir L0 i0 0 zs = 0 := by
                intro L0 i0 zs hnf htz
                induction zs generalizing L0 i0 with
                | nil => simp [tieIdx] at htz
                | cons q qs ihz =>
                  simp only [tieIdx] at htz
                  by_cases hab : advances a.dir f.start.pivot.extreme q.stop.pivot.extreme = true
                  · rw [ite_eq_left hab] at htz; contradiction
                  rw [ite_eq_right hab] at htz
                  simp only [NoFirstIncScan, hab, ite_false] at hnf
                  simp only [markTieL]
                  by_cases hrev : q.dir ≠ a.dir
                  · simp only [eq_true hrev, ite_true] at hnf ⊢
                    simp [hnf]
                  · simp only [eq_false hrev, ite_false] at hnf htz ⊢
                    exact ihz L0 (i0 + 1) hnf htz
              exact hstop f.stop.pivot.extreme 1 (s0 :: t0 :: rest) hnoFirst ht
            simp [cutAtTieL, hmark0]
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hcut_some
        simp only [hbrk_eq, hs0, hdrop, List.head?_cons, List.tail_cons, List.length_cons,
          Nat.add_sub_cancel, ite_true, Option.bind_some] at hcand_none
        have : (cutAtTieL a.dir f (s0 :: t0 :: rest) (s0 :: t0 :: rest).length).bind
            (fun c => some ({ row := { seg := seg0, endVertex := 0 + 0 + n, confirmIdx := some (s0 :: t0 :: rest).length }, size := n, cut := c } : Win P)) = none := by
          simpa [List.length_cons] using hcand_none
        rw [hc] at this; simp at this
      · simp only [hbrk_eq, hs0, hdrop, List.head?_cons, ite_eq_right hrng, Option.bind_some] at hcand_none
        contradiction

/-- 单步对齐引理：在 `StepAgree ps` 下，`winnerTieL 0 0 ps` 与主干 `nextSegment .main i ps` 完全同步，
且若确认则 `w.cut.extra = 0`、`reduceB1` 的 `h = 0`，下一步余列恰为 `ps.drop w.size`。 -/
private theorem step_agree_sync (i : Nat) (ps : List (Pen P))
    (ch : ps.IsChain links) (hg : ∀ d', geometry d' ps)
    (ha : StepAgree ps) :
    match winnerTieL 0 0 ps with
    | none =>
      (openRow 0 0 ps).map (fun r => (r.seg.firstPen + i, r.endVertex + i, r.seg.endedBy)) =
        (nextSegment .main i ps).map (fun s => (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy)) ∧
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
  cases hw : winnerTieL 0 0 ps with
  | none =>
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
        exact step_agree_none i (a :: rest) (hps ▸ ch) (hps ▸ hg) (hps ▸ ha) (hps ▸ hw) n hn a hhead
      have hnext_eq : nextSegment .main i (a :: rest) =
          (sizes (a :: rest).length).reverse.findSome? (fun n => segmentOfPens i none ((a :: rest).take n)) := by
        unfold nextSegment
        dsimp only [SegRuleConfig.main]
        simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        change ((sizes (a :: rest).length).findSome? (fun n =>
          let chunk := (a :: rest).take n
          match segmentBreak .main a.dir chunk ((a :: rest).drop n) with
          | none => none
          | reason@(some _) => segmentOfPens i reason chunk)).orElse
            (fun _ => (sizes (a :: rest).length).reverse.findSome? (fun n => segmentOfPens i none ((a :: rest).take n))) = _
        rw [hconf_none]; rfl
      -- 比较 openRow 0 0 (a :: rest) 与 (sizes ...).reverse.findSome? (segmentOfPens i none ...)
      have hfind_pair : ∀ (ls : List Nat),
          (ls.findSome? (fun n => (segmentOfPens 0 none ((a :: rest).take n)).map (fun s => (⟨s, n, none⟩ : Row P)))).map
            (fun r => (r.seg.firstPen + i, r.endVertex + i, r.seg.endedBy)) =
          (ls.findSome? (fun n => segmentOfPens i none ((a :: rest).take n))).map
            (fun s => (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy)) ∧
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
            obtain ⟨si, hsi, hfpI, _, _, _, hmore, hendI⟩ := segmentOfPens_shift_some i none ((a :: rest).take n) s0 hs0
            obtain ⟨htk0, hfp0, hend0⟩ := segmentOfPens_spec hs0
            have hlen0 : 3 + s0.more.length = n := by
              have h1 := congrArg List.length htk0
              simp only [List.length_take, List.length_cons] at h1
              omega
            rw [hsi]
            refine ⟨?_, ?_, by simp⟩
            · simp only [Option.map_some, Option.some.injEq]
              rw [hfp0, hfpI, hend0, hendI, hmore]; omega
            · intro s hs_eq
              cases hs_eq
              refine ⟨by rw [hendI, hend0], ⟨s0, n, none⟩, rfl, hsi⟩
      rw [hnext_eq]
      have hp := hfind_pair (sizes (a :: rest).length).reverse
      simpa [openRow] using hp
  | some w =>
    obtain ⟨t, ht_le, hat, _⟩ := (FM33.Stable.inits_clock ps (atTimeTieL 0 0) w).mp hw
    set pre := ps.take t
    unfold atTimeTieL at hat
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
    obtain ⟨a, hhead_pre, hfind⟩ := hat
    obtain ⟨n, hn_mem_pre, hcand⟩ := List.exists_of_findSome?_eq_some hfind
    simp only [sizes, List.mem_map, List.mem_range] at hn_mem_pre
    obtain ⟨m, hm_lt, rfl⟩ := hn_mem_pre
    set n := 3 + 2 * m
    have hpre_len : pre.length = t := List.length_take_of_le ht_le
    simp only [Option.bind_eq_some_iff] at hcand
    obtain ⟨r, hbrk_pre, seg0, hseg_pre, f, hafter_h, hcut_all⟩ := hcand
    set after := pre.drop n
    set k := after.length - 1
    have ⟨c, hcut_pre, hw_eq⟩ : ∃ c,
        (if r = .noGap then cutAtTieL a.dir f after.tail k else some ⟨f, 0⟩) = some c ∧
        w = ⟨⟨seg0, 0 + 0 + n, some k⟩, n, c⟩ := by
      by_cases hrg : r = .noGap
      · rw [ite_eq_left hrg] at hcut_all ⊢
        simp only [Option.bind_eq_some_iff] at hcut_all
        obtain ⟨c, hc, hw'⟩ := hcut_all
        exact ⟨c, hc, (Option.some.inj hw').symm⟩
      · rw [ite_eq_right hrg] at hcut_all ⊢
        simp only [Option.bind_eq_some_iff] at hcut_all
        obtain ⟨c, hc, hw'⟩ := hcut_all
        exact ⟨c, hc, (Option.some.inj hw').symm⟩
    subst hw_eq
    have hn_le_t : n ≤ t := by omega
    have hn_mem_ps : n ∈ sizes ps.length := by
      simp only [sizes, List.mem_map, List.mem_range]
      exact ⟨m, by omega, rfl⟩
    have hhead_ps : ps.head? = some a := by
      cases hps : ps with
      | nil => simp [pre, hps] at hhead_pre
      | cons x xs =>
        simp only [pre, hps] at hhead_pre
        have ht_pos : 0 < t := by omega
        rw [show t = (t - 1) + 1 by omega, List.take_succ_cons] at hhead_pre
        exact hhead_pre
    have hchunk_eq : pre.take n = ps.take n := by
      simp [pre, List.take_take, show min n t = n by omega]
    have hdrop_split : ps.drop n = after ++ ps.drop t := by
      have hsp := List.take_append_drop t ps
      have h2 := congrArg (List.drop n) hsp
      have h3 : (ps.take t ++ ps.drop t).drop n = (ps.take t).drop n ++ ps.drop t :=
        List.drop_append_of_le_length (by rw [List.length_take_of_le ht_le]; omega)
      rw [h3] at h2; exact h2.symm
    have hnd_ps : CandNoBreakDiff a.dir (ps.take n) (ps.drop n) := ha.noBreakDiff a hhead_ps n hn_mem_ps
    have hnd_pre : CandNoBreakDiff a.dir (pre.take n) after := by
      rw [hchunk_eq]
      exact candNoBreakDiff_prefix a.dir (ps.take n) after (ps.drop t) (hdrop_split ▸ hnd_ps)
    have hch_after : after.IsChain links := (List.isChain_append.mp (hdrop_split ▸ ch.drop n)).1
    have hhg_after : geometry a.dir after := fun q hq =>
      hg a.dir q (List.mem_of_mem_drop (hdrop_split.symm ▸ List.mem_append_left _ hq))
    have hbrk_main_pre : segmentBreak .main a.dir (ps.take n) after = some r := by
      rw [← hchunk_eq, ← breakTieL_eq_segmentBreak_main a.dir (pre.take n) after hch_after hhg_after hnd_pre]
      exact hbrk_pre
    have hbrk_main_ps : segmentBreak .main a.dir (ps.take n) (ps.drop n) = some r := by
      rw [hdrop_split]
      exact segmentBreak_append .main a.dir (ps.take n) after (ps.drop t) r hbrk_main_pre
    have hseg0_ps : segmentOfPens 0 (some r) (ps.take n) = some seg0 := by rwa [← hchunk_eq]
    obtain ⟨si, hsi, hfpI, _, _, _, hmoreI, hendI⟩ := segmentOfPens_shift_some i (some r) (ps.take n) seg0 hseg0_ps
    have hseg0_end : seg0.endedBy = some r := segmentOfPens_endedBy 0 (some r) _ seg0 hseg0_ps
    obtain ⟨htk0, _, _⟩ := segmentOfPens_spec hseg0_ps
    have hlen0 : 3 + seg0.more.length = n := by
      have h1 := congrArg List.length htk0
      simp only [List.length_take, List.length_cons] at h1
      omega
    -- 证 nextSegment .main i ps = some si
    have hnext_si : nextSegment .main i ps = some si := by
      cases hps : ps with
      | nil => simp [hps] at hhead_ps
      | cons x xs =>
        rw [hps] at hhead_ps; cases hhead_ps
        unfold nextSegment
        dsimp only [SegRuleConfig.main]
        simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        have hfind_si : (sizes (a :: xs).length).findSome? (fun n' =>
            let chunk := (a :: xs).take n'
            match segmentBreak .main a.dir chunk ((a :: xs).drop n') with
            | none => none
            | reason@(some _) => segmentOfPens i reason chunk) = some si := by
          apply findSome?_eq_some_of_mem _ (sizes (a :: xs).length) n si (hps ▸ hn_mem_ps)
          · simp only [← hps, hbrk_main_ps, hsi]
          · intro z hz _ hsplit
            have hlt : z < n := sizes_order_prefix hz (hps ▸ hn_mem_ps) hsplit
            have h0 := ha.noTimePos a _ (hps ▸ hhead_ps) (hps ▸ hw) z (hps ▸ hz) hlt
            simp only [← hps] at h0 ⊢
            cases hbz : segmentBreak .main a.dir (ps.take z) (ps.drop z) with
            | none => rfl
            | some rz =>
              rw [hbz] at h0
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
    -- 证 c = ⟨f, 0⟩（无首笔并入）与 reduceB1 返回 (ps.drop n, 0)
    have hc_eq : c = ⟨f, 0⟩ := by
      by_cases hrg : r = .noGap
      · subst hrg
        rw [ite_eq_left rfl] at hcut_pre
        -- after = f :: s0 :: t0 :: rest'，且 NoFirstIncScan 成立，故 markTieL = 0
        have hmark0 : markTieL a.dir f.stop.pivot.extreme 1 0 (after.tail.take k) = 0 := by
          unfold breakTieL at hbrk_pre
          cases hl : (stdFeatureSeq a.dir (featureSeq a.dir (pre.take n))).getLast? with
          | none => simp [hl] at hbrk_pre
          | some l =>
            cases haf : after with
            | nil => simp [hl, haf] at hbrk_pre
            | cons f' r1 =>
              rw [haf] at hafter_h; cases hafter_h
              cases r1 with
              | nil => simp [hl, haf] at hbrk_pre
              | cons s0 r2 =>
                cases r2 with
                | nil => simp [hl, haf] at hbrk_pre
                | cons t0 r3 =>
                  simp only [hl, haf] at hbrk_pre
                  by_cases hg1 : (f.dir = a.dir || s0.dir ≠ a.dir || t0.dir = a.dir ||
                      !decide (overlapsList f.range [s0.range, t0.range])) = true
                  · rw [ite_eq_left hg1] at hbrk_pre; contradiction
                  rw [ite_eq_right hg1] at hbrk_pre
                  by_cases hg2 : (!advances a.dir (if a.dir = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
                  · rw [ite_eq_left hg2] at hbrk_pre; contradiction
                  rw [ite_eq_right hg2] at hbrk_pre
                  have hfd : f.dir ≠ a.dir := by intro h; apply hg1; simp [h]
                  by_cases hgap : hasFeatureGap l (elem f (pre.take n).length) = true
                  · simp only [hgap, ite_true] at hbrk_pre
                    have := FM33.SegMin.observeTieL_kind _ _ _ _ _ _ _ _ _ _ _ hbrk_pre
                    contradiction
                  · simp only [hgap, ite_false] at hbrk_pre
                    unfold CandNoBreakDiff at hnd_pre
                    simp only [hl, haf, ite_eq_right hg1, ite_eq_right hg2, hgap, ite_false] at hnd_pre
                    rw [observeTieL_noGap_eq_scanTieL a.dir f (s0 :: t0 :: r3) _ _ (haf ▸ hch_after)
                      (haf ▸ hhg_after) hfd] at hbrk_pre
                    rw [← FM33.SegMin.tieIdx_spec a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 (s0 :: t0 :: r3)] at hbrk_pre
                    cases ht : tieIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 (s0 :: t0 :: r3) with
                    | none => simp [ht] at hbrk_pre
                    | some kt =>
                      have hstop : ∀ (L0 : P) (i0 : Nat) (zs : List (Pen P)),
                          NoFirstIncScan a.dir f.start.pivot.extreme L0 zs →
                          tieIdx a.dir f.start.pivot.extreme L0 i0 zs = some kt →
                          markTieL a.dir L0 i0 0 zs = 0 := by
                        intro L0 i0 zs hnf htz
                        induction zs generalizing L0 i0 with
                        | nil => simp [tieIdx] at htz
                        | cons q qs ihz =>
                          simp only [tieIdx] at htz
                          by_cases hab : advances a.dir f.start.pivot.extreme q.stop.pivot.extreme = true
                          · rw [ite_eq_left hab] at htz; contradiction
                          rw [ite_eq_right hab] at htz
                          simp only [NoFirstIncScan, hab, ite_false] at hnf
                          simp only [markTieL]
                          by_cases hrev : q.dir ≠ a.dir
                          · simp only [eq_true hrev, ite_true] at hnf ⊢
                            simp [hnf]
                          · simp only [eq_false hrev, ite_false] at hnf htz ⊢
                            exact ihz L0 (i0 + 1) hnf htz
                      have hk_eq : k = (s0 :: t0 :: r3).length := by simp [k, haf]
                      simp only [List.tail_cons, hk_eq, List.take_length]
                      exact hstop f.stop.pivot.extreme 1 (s0 :: t0 :: r3) hnd_pre ht
        unfold cutAtTieL at hcut_pre
        rw [hmark0] at hcut_pre
        simp at hcut_pre
        exact hcut_pre.symm
      · rw [ite_eq_right hrg] at hcut_pre
        exact (Option.some.inj hcut_pre).symm
    have hdrop_f : ps.drop n = f :: ps.drop (n + 1) := by
      cases haf : after with
      | nil => simp [haf] at hafter_h
      | cons f' r1 =>
        rw [haf] at hafter_h; cases hafter_h
        have h1 : ps.drop n = f :: (r1 ++ ps.drop t) := by rw [hdrop_split, haf]; rfl
        have htl := congrArg List.tail h1
        simp only [List.tail_drop, List.tail_cons] at htl
        rw [h1, htl]
    have hred0 : (reduceB1 c seg0.endedBy k (ps.drop (n + 1))).2 = 0 := by
      simpa using ha.noConfirmAbsorb ⟨⟨seg0, 0 + 0 + n, some k⟩, n, c⟩ hw
    have hred_eq : reduceB1 c seg0.endedBy k (ps.drop (n + 1)) = (ps.drop n, 0) := by
      -- c = ⟨f, 0⟩，故 c.apply (ps.drop (n + 1)) = f :: ps.drop (n + 1) = ps.drop n；
      -- 又 edit1 在 .2 = 0 时必不改变列表！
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
                split_ifs at h0 ⊢ with hinc
                · cases hsp : splice? u w with
                  | none => simp [Cut.apply]
                  | some g => rw [hsp] at h0; simp at h0
                · simp [Cut.apply]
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

/-! ## 三、沿轨迹一致域 `AgreePath`、全局充分条件 `GlobalAgree` 与主定理 -/

/-- 沿余列递进的一步一检查一致域（仅要求真正走到的每一步余列不触发四项成因）。 -/
def AgreePath : List (Pen P) → Nat → Prop
  | _, 0 => True
  | ps, fuel + 1 =>
    StepAgree ps ∧
    match winnerTieL 0 0 ps with
    | none => True
    | some w => AgreePath (ps.drop w.size) fuel

/-- 非递归全局充分条件：任意后缀都不触发四项成因。 -/
def GlobalAgree (pens : List (Pen P)) : Prop :=
  ∀ j ≤ pens.length, StepAgree (pens.drop j)

theorem agreePath_of_global (pens : List (Pen P)) (h : GlobalAgree pens) :
    ∀ j fuel, j ≤ pens.length → AgreePath (pens.drop j) fuel := by
  intro j fuel
  induction fuel generalizing j with
  | zero => intro _; trivial
  | succ f ih =>
    intro hj
    refine ⟨h j hj, ?_⟩
    cases hw : winnerTieL 0 0 (pens.drop j) with
    | none => trivial
    | some w =>
      rw [List.drop_drop]
      have hle : j + w.size ≤ pens.length := by
        obtain ⟨t, ht, hat, _⟩ := (FM33.Stable.inits_clock _ (atTimeTieL 0 0) w).mp hw
        unfold atTimeTieL at hat
        simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
        obtain ⟨_, _, hfind⟩ := hat
        obtain ⟨n, hn, hcand⟩ := List.exists_of_findSome?_eq_some hfind
        simp only [sizes, List.mem_map, List.mem_range] at hn
        obtain ⟨m, hm, rfl⟩ := hn
        simp only [Option.bind_eq_some_iff] at hcand
        obtain ⟨rk, _, _, _, _, _, hcut⟩ := hcand
        have hw_sz : w.size = 3 + 2 * m := by
          by_cases hrk : rk = .noGap
          · rw [ite_eq_left hrk] at hcut
            simp only [Option.bind_eq_some_iff] at hcut
            obtain ⟨_, _, hw'⟩ := hcut; cases hw'; rfl
          · rw [ite_eq_right hrk] at hcut
            simp only [Option.bind_eq_some_iff] at hcut
            obtain ⟨_, _, hw'⟩ := hcut; cases hw'; rfl
        have hlen_pre : ((pens.drop j).take t).length = t := List.length_take_of_le ht
        rw [List.length_drop] at ht
        omega
      exact ih (j + w.size) hle

private theorem walk_agree_main (pens : List (Pen P)) (i fuel : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens)
    (hi : i ≤ pens.length) (hfuel : (pens.drop i).length ≤ fuel)
    (hap : AgreePath (pens.drop i) fuel) :
    (walkSegMin (i + ·) (pens.drop i) fuel).filterMap (rawSegmentOfRow pens) =
      segmentTrace.walk .main i (pens.drop i) fuel := by
  induction fuel generalizing i with
  | zero =>
    have hnil : pens.drop i = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [walkSegMin, walkTieL, segmentTrace.walk]
  | succ f ih =>
    have hch_i : (pens.drop i).IsChain links := ch.drop i
    have hhg_i : ∀ d', geometry d' (pens.drop i) := fun d' q hq => hg d' q (List.mem_of_mem_drop hq)
    obtain ⟨hsa, hnext_ap⟩ := hap
    have hsync := step_agree_sync i (pens.drop i) hch_i hhg_i hsa
    simp only [walkSegMin, walkTieL, segmentTrace.walk]
    cases hw : winnerTieL 0 0 (pens.drop i) with
    | none =>
      rw [hw] at hsync
      obtain ⟨_, hsome, hnone⟩ := hsync
      cases hns : nextSegment .main i (pens.drop i) with
      | none =>
        have ho := hnone hns
        simp [ho]
      | some s =>
        obtain ⟨hend_none, r, ho, hseg_i⟩ := hsome s hns
        simp only [ho, Option.toList_some, List.map_cons, List.map_nil, List.filterMap_cons,
          List.filterMap_nil, hend_none, Option.isSome_none, Bool.false_eq_true, ite_false]
        have hraw_eq : rawSegmentOfRow pens (rowAt (i + ·) r) = some s := by
          unfold rawSegmentOfRow rawSlice
          have hfp0 : r.seg.firstPen = 0 := by
            unfold openRow at ho
            obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some ho
            cases h0 : segmentOfPens 0 none ((pens.drop i).take n) with
            | none => simp [h0] at hn
            | some s0 =>
              rw [h0] at hn; simp only [Option.map_some, Option.some.injEq] at hn
              subst hn; exact (segmentOfPens_spec h0).2.1
          have hend0 : r.seg.endedBy = none := by
            unfold openRow at ho
            obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some ho
            cases h0 : segmentOfPens 0 none ((pens.drop i).take n) with
            | none => simp [h0] at hn
            | some s0 =>
              rw [h0] at hn; simp only [Option.map_some, Option.some.injEq] at hn
              subst hn; exact (segmentOfPens_spec h0).2.2
          simp only [rowAt, hfp0, hend0, Nat.add_zero, Nat.add_sub_cancel_left]
          exact hseg_i
        rw [hraw_eq]
    | some w =>
      rw [hw] at hsync hnext_ap
      obtain ⟨s, hns, hend_eq, hend_some, hfp_eq, hlen_eq, hseg_i, hextra0, hred_eq⟩ := hsync
      rw [hns]
      simp only [hend_some, ite_true, hlen_eq]
      have hraw_eq : rawSegmentOfRow pens (rowAt (i + ·) w.row) = some s := by
        unfold rawSegmentOfRow rawSlice
        have hfp0 : w.row.seg.firstPen = 0 := by
          obtain ⟨_, _, hat, _⟩ := (FM33.Stable.inits_clock _ (atTimeTieL 0 0) w).mp hw
          unfold atTimeTieL at hat
          simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
          obtain ⟨_, _, hfind⟩ := hat
          obtain ⟨_, _, hcand⟩ := List.exists_of_findSome?_eq_some hfind
          simp only [Option.bind_eq_some_iff] at hcand
          obtain ⟨rk, _, s0, hs0, _, _, hcut⟩ := hcand
          by_cases hrk : rk = .noGap
          · rw [ite_eq_left hrk] at hcut
            simp only [Option.bind_eq_some_iff] at hcut
            obtain ⟨_, _, hw'⟩ := hcut; cases hw'; exact (segmentOfPens_spec hs0).2.1
          · rw [ite_eq_right hrk] at hcut
            simp only [Option.bind_eq_some_iff] at hcut
            obtain ⟨_, _, hw'⟩ := hcut; cases hw'; exact (segmentOfPens_spec hs0).2.1
        have hev : w.row.endVertex = w.size := by
          obtain ⟨_, _, hat, _⟩ := (FM33.Stable.inits_clock _ (atTimeTieL 0 0) w).mp hw
          unfold atTimeTieL at hat
          simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
          obtain ⟨_, _, hfind⟩ := hat
          obtain ⟨_, _, hcand⟩ := List.exists_of_findSome?_eq_some hfind
          simp only [Option.bind_eq_some_iff] at hcand
          obtain ⟨rk, _, _, _, _, _, hcut⟩ := hcand
          by_cases hrk : rk = .noGap
          · rw [ite_eq_left hrk] at hcut
            simp only [Option.bind_eq_some_iff] at hcut
            obtain ⟨_, _, hw'⟩ := hcut; cases hw'; simp
          · rw [ite_eq_right hrk] at hcut
            simp only [Option.bind_eq_some_iff] at hcut
            obtain ⟨_, _, hw'⟩ := hcut; cases hw'; simp
        simp only [rowAt, hfp0, hev, Nat.add_zero, Nat.add_sub_cancel_left]
        rw [← hend_eq]
        exact hseg_i
      rw [hred_eq]
      dsimp only
      rw [List.filterMap_cons, hraw_eq]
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

/-- **一致域主定理（沿轨迹版）**：在共端链、双向几何与合法起点下，只要沿途不触发四项被逼成因
（`AgreePath`），`segMinTrace pens start` 与主干现行 `segmentTrace .main pens start` 逐段逐字段完全相同。 -/
theorem segMinTrace_eq_main_of_agreePath (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hap : AgreePath (pens.drop start) (pens.drop start).length) :
    segMinTrace pens start = segmentTrace .main pens start :=
  walk_agree_main pens start (pens.drop start).length ch hg hs (le_refl _) hap

/-- **一致域主定理（全局非递归版）**：满足 `GlobalAgree pens` 时，对任意合法起点 `start`，
`segMinTrace pens start = segmentTrace .main pens start`。 -/
theorem segMinTrace_eq_main_of_globalAgree (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hga : GlobalAgree pens) :
    segMinTrace pens start = segmentTrace .main pens start :=
  segMinTrace_eq_main_of_agreePath pens start ch hg hs (agreePath_of_global pens hga start _ hs)

/-- **推论（端点与终结类型摘要一致）**：在同一一致域下，`runSegMin pens start = runC1 pens start`。 -/
theorem runSegMin_eq_main_of_agreePath (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hap : AgreePath (pens.drop start) (pens.drop start).length) :
    runSegMin pens start = runC1 pens start := by
  rw [← FM33.SegMin.Main.segMinTrace_proj_eq pens start ch hg hs]
  rw [segMinTrace_eq_main_of_agreePath pens start ch hg hs hap]
  rfl

end FM33.SegMin.Agree

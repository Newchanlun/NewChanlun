import ChanExplore.Combo
import ChanExplore.AbsorbBStableTies
import ChanExplore.Candidates2474

namespace FM33.Combo.Stable

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33 (elem fits links geometry near far liftL rightTurn fracIdx scanFractal observeBreakFractal T2 fracIdx_spec)
open FM33.Absorb (Cut Row Win sizes cutAt reduce splice? openRow confirmedRows
  pen_sep dir_next other_dir fracIdx_append skips locate_all cut_located cutAt_exists)
open FM33.Absorb.B (sweep edit reduceB shift rowAt sweep_bound sweep_start
  edit_good edit_append_prefix sweep_dichotomy sweep_good_ext
  observeBreakFractal_kind segmentOfPens_endedBy short_obs_none cutAt_take_eq
  geometry_both_of_A2 open_emptyB frac_last)
open FM33.Combo (observeBreakFractal81 breakPure81 atTime81 winner81 walkB81 traceB81)
variable {P : Type _} [LinearOrder P]

/-!
# 组合候选（`FM33.Combo.traceB81`）的延拓稳定定理

核心命题：只要原始笔列满足共端链（`pens.IsChain links`）与双向几何（`∀ d, geometry d pens`），
不要求无并列，在笔列末尾追加任意多笔后，已确认线段列表保持前缀不变：
`confirmedRows (traceB81 (pens.take k) start) <+: confirmedRows (traceB81 pens start)`。

相对于 `FM33.Absorb.B.B3_ties`，本文件处理的新增成分是第 81 课顺序改动（第二种情况先认分型、后查新极值）。
关键点有二：
1. 第一种情况（`.noGap`）下 `observeBreakFractal81` 与 `observeBreakFractal` 逐笔恒等；
2. 第二种情况（`.secondFractal`）下既不发生并入，又在确认笔 `sweep` 改写旧余尾的仅有场景（余尾长 2）中
   因第二特征序列至多只含 1 根元素而仍不可能形成三元分型（`secondFractal81_two_none`）。
-/

/-- 第一种情况下，第 81 课组合观察器与原纯分型观察器完全相同。 -/
theorem observeBreakFractal81_noGap_eq (d : Dir) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (a b : Bool) (xs : List (Pen P)) :
    observeBreakFractal81 d .noGap tip base i u v a b xs =
      observeBreakFractal d .noGap tip base i u v a b xs := by
  induction xs generalizing i u v a b with
  | nil => rfl
  | cons p ps ih =>
    simp only [observeBreakFractal81, observeBreakFractal, decide_true, Bool.true_and]
    by_cases hadv : advances d tip p.stop.pivot.extreme = true
    · simp [hadv]
    · simp only [hadv, Bool.false_eq_true, ite_false]
      rw [ih]; congr 1

/-- `observeBreakFractal81` 返回的终结类型恒等于传入的 `kind`。 -/
theorem observeBreakFractal81_kind (d : Dir) (kind r : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (a b : Bool) (xs : List (Pen P))
    (h : observeBreakFractal81 d kind tip base i u v a b xs = some r) : r = kind := by
  cases kind with
  | noGap =>
    rw [observeBreakFractal81_noGap_eq] at h
    exact observeBreakFractal_kind d .noGap r tip base i u v a b xs h
  | secondFractal =>
    induction xs generalizing i u v a b with
    | nil => simp [observeBreakFractal81] at h
    | cons p ps ih =>
      simp only [observeBreakFractal81,
        show decide (SegTermKind.secondFractal = SegTermKind.noGap) = false from rfl,
        Bool.false_and, Bool.false_eq_true, ite_false] at h
      generalize ((a || match (if p.dir ≠ d then pushFeature d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ u else u).reverse with
          | m :: r :: _ => if d = .up then decide (m.range.strictDown r.range) else decide (m.range.strictUp r.range)
          | _ => false) &&
          (b || recentFeatureTurn d.flip (if p.dir = d then pushFeature d.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ v else v))) = hit at h
      cases hit
      · simp only [Bool.false_eq_true, ite_false] at h
        by_cases hadv : advances d tip p.stop.pivot.extreme = true
        · rw [ite_eq_left hadv] at h; contradiction
        · rw [ite_eq_right hadv] at h; exact ih _ _ _ _ _ h
      · simp only [ite_true] at h
        exact (Option.some.inj h).symm

/-- 组合候选单步观察器在两种情况下的前缀单调性：一旦确认，追加任意笔不变。 -/
theorem observeBreakFractal81_append (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (a b : Bool) (xs ys : List (Pen P)) (r : SegTermKind)
    (h : observeBreakFractal81 d kind tip base i u v a b xs = some r) :
    observeBreakFractal81 d kind tip base i u v a b (xs ++ ys) = some r := by
  induction xs generalizing i u v a b with
  | nil => simp [observeBreakFractal81] at h
  | cons p ps ih =>
    simp only [List.cons_append, observeBreakFractal81] at h ⊢
    by_cases h1 : (decide (kind = .noGap) && advances d tip p.stop.pivot.extreme) = true
    · rw [ite_eq_left h1] at h; contradiction
    · rw [ite_eq_right h1] at h ⊢
      cases kind with
      | noGap =>
        dsimp only at h ⊢
        generalize (decide (p.dir ≠ d) && (a || match (if p.dir ≠ d then pushFeature d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ u else u).reverse with
          | m :: r :: _ => if d = .up then decide (m.range.strictDown r.range) else decide (m.range.strictUp r.range)
          | _ => false)) = hit at h ⊢
        cases hit
        · simpa using ih _ _ _ _ _ (by simpa using h)
        · simpa using h
      | secondFractal =>
        dsimp only at h ⊢
        generalize ((a || match (if p.dir ≠ d then pushFeature d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ u else u).reverse with
          | m :: r :: _ => if d = .up then decide (m.range.strictDown r.range) else decide (m.range.strictUp r.range)
          | _ => false) &&
          (b || recentFeatureTurn d.flip (if p.dir = d then pushFeature d.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ v else v))) = hit at h ⊢
        cases hit
        · simp only [Bool.false_eq_true, ite_false] at h ⊢
          by_cases hadv : advances d tip p.stop.pivot.extreme = true
          · rw [ite_eq_left hadv] at h; contradiction
          · rw [ite_eq_right hadv] at h ⊢; exact ih _ _ _ _ _ h
        · simpa using h

/-- 组合候选关键引理：在「先认分型、后查新极值」的新顺序下，
第二种情况仅见两笔 `[s, t]`（首笔同向、次笔反向）时，第二特征序列栈长至多 1，仍不可能形成三元分型。 -/
theorem secondFractal81_two_none (d : Dir) (tip base : P) (i : Nat)
    (m : FeatureElem P) (s t : Pen P) (hs : s.dir = d) (ht : t.dir ≠ d) :
    observeBreakFractal81 d .secondFractal tip base i [m] [] false false [s, t] = none := by
  have hneq : decide (SegTermKind.secondFractal = SegTermKind.noGap) = false := rfl
  simp only [observeBreakFractal81, hneq, Bool.false_and, Bool.false_eq_true, ite_false]
  have hcnt1 : (false || recentFeatureTurn d.flip
      (if s.dir = d then pushFeature d.flip ⟨s.range, ⟨i, i, Nat.le_refl _⟩⟩ [] else [])) = false := by
    simp [hs, pushFeature, recentFeatureTurn]
  simp only [hcnt1, Bool.and_false, Bool.false_eq_true, ite_false]
  by_cases h1 : advances d tip s.stop.pivot.extreme = true
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    have hcnt2 : (false || recentFeatureTurn d.flip (if t.dir = d then
        pushFeature d.flip ⟨t.range, ⟨i + 1, i + 1, Nat.le_refl _⟩⟩
          (if s.dir = d then pushFeature d.flip ⟨s.range, ⟨i, i, Nat.le_refl _⟩⟩ [] else [])
      else (if s.dir = d then pushFeature d.flip ⟨s.range, ⟨i, i, Nat.le_refl _⟩⟩ [] else []))) = false := by
      simp [hs, ht, pushFeature, recentFeatureTurn]
    simp only [hcnt2, Bool.and_false, Bool.false_eq_true, ite_false]
    by_cases h2 : advances d tip t.stop.pivot.extreme = true
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2]

/-! ### 复用 `AbsorbBStableTies` 的尾部结构引理，证明 `rewrite_tail_no_winner81` -/

private theorem mid_stops_at_tip {d : Dir} {tip L : P} {u0 s : Pen P} {mid rest : List (Pen P)}
    (ch : (u0 :: (mid ++ s :: rest)).IsChain links) (hu : u0.dir ≠ d) (hs : s.dir = d)
    (hsk : skips d tip L mid) :
    mid.length % 2 = 0 ∧ ∀ p ∈ mid, p.dir = d → p.stop.pivot.extreme = tip := by
  induction mid using List.twoStepInduction generalizing u0 with
  | nil => exact ⟨rfl, by simp⟩
  | singleton v =>
    obtain ⟨uv, hv⟩ := List.isChain_cons_cons.mp ch
    obtain ⟨vs, _⟩ := List.isChain_cons_cons.mp hv
    have vd := other_dir (dir_next uv) hu
    have sd : s.dir ≠ d := by simpa [vd, ne_comm] using dir_next vs
    exact absurd hs sd
  | cons_cons v w ms ih _ =>
    obtain ⟨uv, hvw⟩ := List.isChain_cons_cons.mp ch
    obtain ⟨vw, hms⟩ := List.isChain_cons_cons.mp hvw
    have vd := other_dir (dir_next uv) hu
    have wd : w.dir ≠ d := by simpa [vd, ne_comm] using dir_next vw
    have wtie : w.start.pivot.extreme = tip := ((hsk w (by simp)).2 wd).1
    have vstop : v.stop.pivot.extreme = tip := by
      change v.stop.pivot = w.start.pivot at vw
      rw [vw, wtie]
    have hsk' : skips d tip L ms := fun q hq => hsk q (by simp [hq])
    obtain ⟨heven, hrest⟩ := ih hms wd hsk'
    refine ⟨by simp; omega, ?_⟩
    intro p hp pd
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact vstop
    · rcases List.mem_cons.mp hp' with rfl | hmem
      · exact absurd pd wd
      · exact hrest p hmem pd

private theorem pushFeature_far_eq (d : Dir) (tip : P) (e : FeatureElem P) (st : List (FeatureElem P))
    (he : far d e.range = tip) (hst : ∀ x ∈ st, far d x.range = tip) :
    ∀ x ∈ pushFeature d e st, far d x.range = tip := by
  induction st generalizing e with
  | nil =>
    intro x hx; simp [pushFeature] at hx; subst hx; exact he
  | cons a rest ih =>
    simp only [pushFeature]
    by_cases inc : hasInclusion a.range e.range
    · rw [ite_eq_left inc]
      apply ih
      · have ha := hst a (by simp)
        cases d <;> simp [far, mergePair] at ha he ⊢ <;> simp [ha, he]
      · intro x hx; exact hst x (by simp [hx])
    · rw [ite_eq_right inc]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact he
      · exact hst x hx'

private theorem foldl_pushFeature_far_eq (d : Dir) (tip : P) (xs st : List (FeatureElem P))
    (hxs : ∀ e ∈ xs, far d e.range = tip) (hst : ∀ x ∈ st, far d x.range = tip) :
    ∀ x ∈ xs.foldl (fun stack e => pushFeature d e stack) st, far d x.range = tip := by
  induction xs generalizing st with
  | nil => exact hst
  | cons e es ih =>
    exact ih (pushFeature d e st) (fun q hq => hxs q (by simp [hq]))
      (pushFeature_far_eq d tip e st (hxs e (by simp)) hst)

private theorem mem_of_mem_zipIdx {α : Type _} {xs : List α} {p : α} {i n : Nat}
    (h : (p, i) ∈ xs.zipIdx n) : p ∈ xs := by
  induction xs generalizing n with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h')

private theorem stdFeatureSeq_far_eq (d : Dir) (tip : P) (chunk : List (Pen P)) (l : FeatureElem P)
    (hall : ∀ p ∈ chunk, p.dir ≠ d → fits d p ∧ p.stop.pivot.extreme = tip)
    (hl : (stdFeatureSeq d (featureSeq d chunk)).getLast? = some l) :
    far d l.range = tip := by
  have hmem : l ∈ stdFeatureSeq d (featureSeq d chunk) := List.mem_of_getLast? hl
  simp only [stdFeatureSeq, List.mem_reverse] at hmem
  have hfeat : ∀ e ∈ featureSeq d chunk, far d e.range = tip := by
    intro e he
    simp only [featureSeq, List.mem_filterMap] at he
    obtain ⟨⟨p, i⟩, hp_mem, hp_eq⟩ := he
    have hp_in : p ∈ chunk := mem_of_mem_zipIdx hp_mem
    by_cases rev : p.dir ≠ d
    · rw [ite_eq_left rev] at hp_eq
      cases hp_eq
      obtain ⟨hfit, hstop⟩ := hall p hp_in rev
      exact hfit.2.trans hstop
    · rw [ite_eq_right rev] at hp_eq; contradiction
  exact foldl_pushFeature_far_eq d tip (featureSeq d chunk) [] hfeat (by simp) l hmem

private theorem no_gap_of_same_far (d : Dir) (tip : P) (l m : FeatureElem P)
    (hl : far d l.range = tip) (hm : far d m.range = tip) : ¬ hasFeatureGap l m := by
  cases d <;> simp [far, hasFeatureGap, gapUp, gapDown] at hl hm ⊢ <;>
    grind [l.range.ordered, m.range.ordered]

private theorem fracIdx_rewrite_none (d : Dir) (tip tip2 : P) (i : Nat)
    (ms : List (Pen P)) (s cX : Pen P) (rem : List (Pen P))
    (hms : ∀ p ∈ ms, p.dir ≠ d.flip → p.stop.pivot.extreme = tip)
    (hs : s.dir = d) (hcX : cX.dir ≠ d)
    (hs_stop : s.stop.pivot = cX.start.pivot)
    (hs_not : advances d tip s.stop.pivot.extreme = false)
    (hs_ne : cX.start.pivot.extreme ≠ tip)
    (hrem : rem = [] ∨ ∃ x, rem = [x] ∧ x.dir = d ∧ advances d cX.start.pivot.extreme x.stop.pivot.extreme = false) :
    fracIdx d.flip tip2 tip i (ms ++ s :: cX :: rem) = none := by
  induction ms generalizing i with
  | nil =>
    simp only [List.nil_append, fracIdx]
    by_cases h1 : advances d.flip tip2 s.stop.pivot.extreme = true
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      have hs_opp : s.dir ≠ d.flip := by rw [hs]; cases d <;> decide
      have hfl : d.flip.flip = d := by cases d <;> rfl
      have hbr_s : advances d.flip.flip tip s.stop.pivot.extreme = false := by
        simpa [hfl] using hs_not
      have hlift_s : (if advances d.flip tip s.stop.pivot.extreme then s.stop.pivot.extreme else tip) = cX.start.pivot.extreme := by
        rw [hs_stop]
        have hadv : advances d.flip tip cX.start.pivot.extreme = true := by
          rw [hs_stop] at hs_not
          cases d <;> simp_all [advances, Dir.flip] <;> grind
        simp [hadv]
      rw [ite_eq_left hs_opp, ite_eq_right (by simp [hbr_s]), hlift_s]
      by_cases h2 : advances d.flip tip2 cX.stop.pivot.extreme = true
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]
        have hcX_dir : cX.dir = d.flip := by cases h : cX.dir <;> cases d <;> simp_all [Dir.flip]
        rw [ite_eq_right (not_not.mpr hcX_dir)]
        rcases hrem with rfl | ⟨x, rfl, hx_dir, hx_not⟩
        · rfl
        · simp only [fracIdx]
          by_cases h3 : advances d.flip tip2 x.stop.pivot.extreme = true
          · rw [ite_eq_left h3]
          · rw [ite_eq_right h3]
            have hx_opp : x.dir ≠ d.flip := by rw [hx_dir]; cases d <;> decide
            have hbr_x : advances d.flip.flip cX.start.pivot.extreme x.stop.pivot.extreme = false := by
              simpa [hfl] using hx_not
            rw [ite_eq_left hx_opp, ite_eq_right (by simp [hbr_x])]
  | cons p ps ih =>
    simp only [List.cons_append, fracIdx]
    by_cases ha : advances d.flip tip2 p.stop.pivot.extreme = true
    · rw [ite_eq_left ha]
    · rw [ite_eq_right ha]
      by_cases rev : p.dir ≠ d.flip
      · have hstop : p.stop.pivot.extreme = tip := hms p (by simp) rev
        have hbr : advances d.flip.flip tip tip = false := by cases d <;> simp [advances, Dir.flip]
        have hadv : advances d.flip tip tip = false := by cases d <;> simp [advances, Dir.flip]
        rw [ite_eq_left rev, hstop, ite_eq_right (by simp [hbr]), ite_eq_right (by simp [hadv])]
        exact ih (i + 1) (fun q hq => hms q (by simp [hq]))
      · rw [ite_eq_right rev]
        exact ih (i + 1) (fun q hq => hms q (by simp [hq]))

private theorem fracIdx_three_none (d : Dir) (tip2 : P) (i : Nat) (cX x : Pen P)
    (hcX : cX.dir ≠ d) (hx : x.dir = d)
    (hx_not : advances d cX.start.pivot.extreme x.stop.pivot.extreme = false) :
    fracIdx d.flip tip2 cX.start.pivot.extreme i [cX, x] = none := by
  simp only [fracIdx]
  by_cases h1 : advances d.flip tip2 cX.stop.pivot.extreme = true
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    have hcX_dir : cX.dir = d.flip := by cases h : cX.dir <;> cases d <;> simp_all [Dir.flip]
    rw [ite_eq_right (not_not.mpr hcX_dir)]
    by_cases h2 : advances d.flip tip2 x.stop.pivot.extreme = true
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2]
      have hx_opp : x.dir ≠ d.flip := by rw [hx]; cases d <;> decide
      have hfl : d.flip.flip = d := by cases d <;> rfl
      have hbr_x : advances d.flip.flip cX.start.pivot.extreme x.stop.pivot.extreme = false := by
        simpa [hfl] using hx_not
      rw [ite_eq_left hx_opp, ite_eq_right (by simp [hbr_x])]

/-- 组合候选核心无赢家引理：当确认笔发生 `sweep` 延拓改写时，旧约化笔列 `qs` 在 `winner81` 下无任何已确认段。 -/
theorem rewrite_tail_no_winner81 (d : Dir) (tip : P) (u0 : Pen P) (mid : List (Pen P))
    (s cX : Pen P) (rem : List (Pen P))
    (hu : u0.dir ≠ d) (hs : s.dir = d) (hcX : cX.dir ≠ d)
    (hs_stop : s.stop.pivot = cX.start.pivot)
    (hs_not : advances d tip s.stop.pivot.extreme = false)
    (hs_ne : cX.start.pivot.extreme ≠ tip)
    (hsk : skips d tip u0.stop.pivot.extreme mid)
    (hrem : rem = [] ∨ ∃ x, rem = [x] ∧ x.dir = d ∧ advances d cX.start.pivot.extreme x.stop.pivot.extreme = false)
    (ch : (u0 :: (mid ++ s :: cX :: rem)).IsChain links)
    (hg : ∀ d', geometry d' (u0 :: (mid ++ s :: cX :: rem))) :
    winner81 0 0 (u0 :: (mid ++ s :: cX :: rem)) = none := by
  set qs := u0 :: (mid ++ s :: cX :: rem)
  have hu_dir : u0.dir = d.flip := by cases h : u0.dir <;> cases d <;> simp_all [Dir.flip]
  obtain ⟨heven, hmid_stop⟩ := mid_stops_at_tip ch hu hs hsk
  apply List.findSome?_eq_none_iff.mpr
  intro pre hpre
  obtain ⟨zpre, hpre_eq⟩ := (List.mem_inits _ _).mp hpre
  have hpre_take : pre = qs.take pre.length := by
    rw [← hpre_eq, List.take_left]
  have hpre_le : pre.length ≤ qs.length := by
    rw [← hpre_eq, List.length_append]; omega
  unfold atTime81
  simp only [Bind.bind, Option.bind]
  cases hp : pre with
  | nil => rfl
  | cons a pre_tl =>
    have ha_eq : a = u0 := by
      have h1 := hpre_eq
      rw [hp] at h1
      exact (List.cons.inj h1).1
    subst a
    simp only [List.head?_cons]
    apply List.findSome?_eq_none_iff.mpr
    intro n hn
    simp only [sizes, List.mem_map, List.mem_range] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    set n := 3 + 2 * m
    have hchunk_eq : pre.take n = qs.take n := by
      rw [hpre_take, List.take_take, Nat.min_eq_left (by rw [hp]; simp at hm ⊢; omega)]
    have hafter_pref : pre.drop n <+: qs.drop n := ⟨zpre, by rw [← hpre_eq]; simp [List.drop_append,
      show n ≤ pre.length by rw [hp]; simp at hm ⊢; omega]⟩
    suffices hbrk : breakPure81 u0.dir (pre.take n) (pre.drop n) = none by
      rw [← hp, hbrk]
    by_contra hne
    cases hb : breakPure81 u0.dir (pre.take n) (pre.drop n) with
    | none => exact hne hb
    | some r =>
      have hbrk_copy := hb
      unfold breakPure81 at hbrk_copy
      cases hlast : (stdFeatureSeq u0.dir (featureSeq u0.dir (pre.take n))).getLast? with
      | none => simp [hlast] at hbrk_copy
      | some l =>
        rw [hlast] at hbrk_copy
        cases hafter_eq : pre.drop n with
        | nil => simp [hafter_eq] at hbrk_copy
        | cons f2 r1 =>
          cases r1 with
          | nil => simp [hafter_eq] at hbrk_copy
          | cons s2 r2 =>
            cases r2 with
            | nil => simp [hafter_eq] at hbrk_copy
            | cons t2 r3 =>
              rw [hafter_eq] at hbrk_copy
              dsimp only at hbrk_copy
              by_cases hg1 : (f2.dir = u0.dir || s2.dir ≠ u0.dir || t2.dir = u0.dir ||
                  !decide (overlapsList f2.range [s2.range, t2.range])) = true
              · rw [ite_eq_left hg1] at hbrk_copy; contradiction
              rw [ite_eq_right hg1] at hbrk_copy
              by_cases hg2 : (!advances u0.dir (if u0.dir = .up then l.range.hi else l.range.lo) f2.start.pivot.extreme) = true
              · rw [ite_eq_left hg2] at hbrk_copy; contradiction
              rw [ite_eq_right hg2] at hbrk_copy
              have hafter_len : (pre.drop n).length ≥ 3 := by rw [hafter_eq]; simp
              have hqs_len : qs.length = mid.length + 3 + rem.length := by
                simp [qs, List.length_append]; omega
              have hrem_le : rem.length ≤ 1 := by rcases hrem with rfl | ⟨_, rfl, _⟩ <;> simp
              have hn_bound : n + 3 ≤ qs.length := by
                have := hafter_pref.length_le
                simp [List.length_drop] at this hafter_len; omega
              by_cases hcase : n ≤ mid.length
              · have hn_lt : n < mid.length := by omega
                have hchunk_mid : ∀ p ∈ pre.take n, p.dir ≠ u0.dir → fits u0.dir p ∧ p.stop.pivot.extreme = tip := by
                  intro p hp prev
                  rw [hchunk_eq] at hp
                  have hsub_qs : p ∈ qs := List.mem_of_mem_take hp
                  have hfit : fits u0.dir p := hg u0.dir p hsub_qs prev
                  have hp_mid : p ∈ mid := by
                    have h1 : qs.take n = u0 :: mid.take (n - 1) := by
                      have hsub : n = (n - 1) + 1 := by omega
                      rw [hsub]
                      change (u0 :: (mid ++ s :: cX :: rem)).take ((n - 1) + 1) = u0 :: mid.take (n - 1)
                      rw [List.take_succ_cons, List.take_append_of_le_length (by omega)]
                    rw [h1] at hp
                    rcases List.mem_cons.mp hp with rfl | hpm
                    · exact absurd rfl prev
                    · exact List.mem_of_mem_take hpm
                  have hp_d : p.dir = d := by
                    rw [hu_dir] at prev
                    cases hpd : p.dir <;> cases hd : d <;> simp [Dir.flip, hpd, hd] at prev ⊢
                  exact ⟨hfit, hmid_stop p hp_mid hp_d⟩
                have hl_far : far u0.dir l.range = tip :=
                  stdFeatureSeq_far_eq u0.dir tip (pre.take n) l hchunk_mid hlast
                have hqs_drop : qs.drop n = mid.drop (n - 1) ++ s :: cX :: rem := by
                  have hsub : n = (n - 1) + 1 := by omega
                  rw [hsub]
                  change (u0 :: (mid ++ s :: cX :: rem)).drop ((n - 1) + 1) = mid.drop (n - 1) ++ s :: cX :: rem
                  rw [List.drop_succ_cons, List.drop_append_of_le_length (by omega)]
                have hmid_ne : mid.drop (n - 1) ≠ [] := by simp; omega
                cases hmd : mid.drop (n - 1) with
                | nil => exact absurd hmd hmid_ne
                | cons f0 ms =>
                  have hf0_eq : f0 = f2 := by
                    rw [hqs_drop, hmd, List.cons_append] at hafter_pref
                    rw [hafter_eq] at hafter_pref
                    obtain ⟨z', hz'⟩ := hafter_pref
                    exact (List.cons.inj hz').1.symm
                  subst f0
                  have hf2_mem : f2 ∈ mid := by
                    have : f2 ∈ mid.drop (n - 1) := by rw [hmd]; simp
                    exact List.mem_of_mem_drop this
                  have hf2_opp : f2.dir ≠ u0.dir := by intro heq; apply hg1; simp [heq]
                  have hf2_d : f2.dir = d := by
                    rw [hu_dir] at hf2_opp
                    cases hfd : f2.dir <;> cases hd : d <;> simp [Dir.flip, hfd, hd] at hf2_opp ⊢
                  have hf2_stop : f2.stop.pivot.extreme = tip := hmid_stop f2 hf2_mem hf2_d
                  have hf2_fit : fits u0.dir f2 := hg u0.dir f2 (by simp [qs, hf2_mem]) hf2_opp
                  have hf2_far : far u0.dir (elem f2 (pre.take n).length).range = tip := hf2_fit.2.trans hf2_stop
                  have hnogap : ¬ hasFeatureGap l (elem f2 (pre.take n).length) :=
                    no_gap_of_same_far u0.dir tip l _ hl_far hf2_far
                  rw [ite_eq_right hnogap, observeBreakFractal81_noGap_eq] at hbrk_copy
                  have hch_after : (f2 :: s2 :: t2 :: r3).IsChain links := by
                    rw [← hafter_eq]
                    have hpre_ch : pre.IsChain links := by
                      rw [hpre_take]; exact ch.take pre.length
                    exact hpre_ch.drop n
                  have hhg_after : geometry u0.dir (f2 :: s2 :: t2 :: r3) := by
                    intro q hq rev
                    rw [← hafter_eq] at hq
                    exact hg u0.dir q (List.mem_of_mem_drop (hafter_pref.mem hq)) rev
                  rw [T2 u0.dir f2 (s2 :: t2 :: r3) ((pre.take n).length + 1) (pre.take n).length hch_after hhg_after hf2_opp,
                      ← fracIdx_spec u0.dir _ _ 1] at hbrk_copy
                  obtain ⟨k2, hk2, _⟩ := Option.map_eq_some_iff.mp hbrk_copy
                  have htail_pref : s2 :: t2 :: r3 <+: ms ++ s :: cX :: rem := by
                    rw [hqs_drop, hmd, List.cons_append] at hafter_pref
                    rw [hafter_eq] at hafter_pref
                    obtain ⟨z', hz'⟩ := hafter_pref
                    exact ⟨z', (List.cons.inj hz').2⟩
                  obtain ⟨z_tl, hz_tl⟩ := htail_pref
                  have hhit_full : fracIdx u0.dir f2.start.pivot.extreme f2.stop.pivot.extreme 1 (ms ++ s :: cX :: rem) = some k2 := by
                    rw [← hz_tl]; exact fracIdx_append u0.dir _ _ 1 k2 _ _ hk2
                  have hms_stop : ∀ p ∈ ms, p.dir ≠ d.flip → p.stop.pivot.extreme = tip := by
                    intro p hp rev
                    have hp_mid : p ∈ mid := by
                      have : p ∈ mid.drop (n - 1) := by rw [hmd]; simp [hp]
                      exact List.mem_of_mem_drop this
                    have hp_d : p.dir = d := by
                      cases hpd : p.dir <;> cases hd : d <;> simp [Dir.flip, hpd, hd] at rev ⊢
                    exact hmid_stop p hp_mid hp_d
                  have hnone := fracIdx_rewrite_none d tip f2.start.pivot.extreme 1 ms s cX rem
                    hms_stop hs hcX hs_stop hs_not hs_ne hrem
                  rw [hu_dir, hf2_stop] at hhit_full
                  rw [hnone] at hhit_full
                  contradiction
              · have hn_eq : n = mid.length + 1 := by omega
                rcases hrem with rfl | ⟨x, rfl, hx_dir, hx_not⟩
                · simp at hqs_len; omega
                · have hqs_drop : qs.drop n = [s, cX, x] := by
                    rw [hn_eq]; simp [qs]
                  have hafter_eq3 : f2 :: s2 :: t2 :: r3 = [s, cX, x] := by
                    rw [hqs_drop] at hafter_pref
                    rw [hafter_eq] at hafter_pref
                    obtain ⟨z', hz'⟩ := hafter_pref
                    have hlen := congrArg List.length hz'
                    simp at hlen
                    have hz_nil : z' = [] := by
                      cases z' with
                      | nil => rfl
                      | cons _ _ => simp at hlen
                    subst hz_nil; simpa using hz'
                  have hf2_eq : f2 = s := (List.cons.inj hafter_eq3).1
                  have hs2_eq : s2 = cX := (List.cons.inj (List.cons.inj hafter_eq3).2).1
                  have ht2_eq : t2 = x := (List.cons.inj (List.cons.inj (List.cons.inj hafter_eq3).2).2).1
                  have hr3_eq : r3 = [] := (List.cons.inj (List.cons.inj (List.cons.inj hafter_eq3).2).2).2
                  subst f2 s2 t2 r3
                  by_cases hgap : hasFeatureGap l (elem s (pre.take n).length)
                  · rw [ite_eq_left hgap] at hbrk_copy
                    have hcX_dir : cX.dir = u0.dir := by
                      rw [hu_dir]; cases hc : cX.dir <;> cases hd : d <;> simp [Dir.flip, hc, hd] at hcX ⊢
                    have hx_opp : x.dir ≠ u0.dir := by rw [hu_dir, hx_dir]; cases d <;> decide
                    have hnone := secondFractal81_two_none u0.dir s.start.pivot.extreme s.stop.pivot.extreme
                      ((pre.take n).length + 1) (elem s (pre.take n).length) cX x hcX_dir hx_opp
                    rw [hnone] at hbrk_copy; contradiction
                  · rw [ite_eq_right hgap, observeBreakFractal81_noGap_eq] at hbrk_copy
                    have hch_after : [s, cX, x].IsChain links := by
                      rw [← hqs_drop]; exact ch.drop n
                    have hhg_after : geometry u0.dir [s, cX, x] := by
                      intro q hq rev
                      rw [← hqs_drop] at hq
                      exact hg u0.dir q (List.mem_of_mem_drop hq) rev
                    have hs_opp : s.dir ≠ u0.dir := by rw [hu_dir, hs]; cases d <;> decide
                    rw [T2 u0.dir s [cX, x] ((pre.take n).length + 1) (pre.take n).length hch_after hhg_after hs_opp,
                        ← fracIdx_spec u0.dir _ _ 1] at hbrk_copy
                    have hnone := fracIdx_three_none d s.start.pivot.extreme 1 cX x hcX hx_dir hx_not
                    rw [hu_dir, hs_stop] at hbrk_copy
                    rw [hnone] at hbrk_copy
                    simp at hbrk_copy

private theorem winner81_extract (xs ys : List (Pen P)) (w : Win P)
    (hp : xs <+: ys) (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys)
    (hw : winner81 0 0 xs = some w) :
    let k := w.row.confirmIdx.getD 0
    let rawX := xs.drop (w.size + 1)
    let rawY := ys.drop (w.size + 1)
    let (qsX, hX) := reduceB w.cut w.row.seg.endedBy k rawX
    let (qsY, hY) := reduceB w.cut w.row.seg.endedBy k rawY
    (qsX <+: qsY ∧ hX = hY ∧ qsY.IsChain links ∧ ∀ d, geometry d qsY) ∨
      winner81 0 0 qsX = none := by
  have chX : xs.IsChain links := by obtain ⟨z, rfl⟩ := hp; exact (List.isChain_append.mp chY).1
  have hgX : ∀ d, geometry d xs := fun d q hq => hgY d q (hp.mem hq)
  obtain ⟨t, ht_le, hat, hmin⟩ := (FM33.Stable.inits_clock xs (atTime81 0 0) w).mp hw
  set pre := xs.take t
  have hpre_len : pre.length = t := List.length_take_of_le ht_le
  unfold atTime81 at hat
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
  obtain ⟨a, hhead, hfind⟩ := hat
  obtain ⟨n, hn_mem, hcand⟩ := List.exists_of_findSome?_eq_some hfind
  simp only [sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, hm_lt, rfl⟩ := hn_mem
  set n := 3 + 2 * m
  set chunk := pre.take n
  set after := pre.drop n
  simp only [Option.bind_eq_some_iff] at hcand
  obtain ⟨r, hbrk, seg, hseg, f, hafter_h, hcut_all⟩ := hcand
  set k := after.length - 1
  have ⟨c, hcut, hw_eq⟩ : ∃ c,
      (if r = .noGap then cutAt a.dir f after.tail k else some ⟨f, 0⟩) = some c ∧
      w = ⟨⟨seg, 0 + 0 + n, some k⟩, n, c⟩ := by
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
  have hseg_end : seg.endedBy = some r := segmentOfPens_endedBy 0 (some r) chunk seg hseg
  have hbrk_copy := hbrk
  unfold breakPure81 at hbrk_copy
  cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir chunk)).getLast? with
  | none => simp [hlast] at hbrk_copy
  | some l =>
    rw [hlast] at hbrk_copy
    cases hafter_eq : after with
    | nil => simp [hafter_eq] at hbrk_copy
    | cons f' rest1 =>
      rw [hafter_eq] at hafter_h
      cases hafter_h
      cases rest1 with
      | nil => simp [hafter_eq] at hbrk_copy
      | cons s0 rest2 =>
        cases rest2 with
        | nil => simp [hafter_eq] at hbrk_copy
        | cons u0 rest =>
          rw [hafter_eq] at hbrk_copy
          dsimp only at hbrk_copy
          by_cases hgate1 : (f.dir = a.dir || s0.dir ≠ a.dir || u0.dir = a.dir ||
              !decide (overlapsList f.range [s0.range, u0.range])) = true
          · rw [ite_eq_left hgate1] at hbrk_copy; contradiction
          rw [ite_eq_right hgate1] at hbrk_copy
          by_cases hgate2 : (!advances a.dir (if a.dir = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
          · rw [ite_eq_left hgate2] at hbrk_copy; contradiction
          rw [ite_eq_right hgate2] at hbrk_copy
          have hf_dir : f.dir ≠ a.dir := by intro heq; apply hgate1; simp [heq]
          have hkind_eq : r = (if hasFeatureGap l (elem f chunk.length) then .secondFractal else .noGap) :=
            observeBreakFractal81_kind _ _ _ _ _ _ _ _ _ _ _ hbrk_copy
          have hafter_len : after.length = t - n := by simp [after, List.length_drop, hpre_len]
          have hk_eq : k = (s0 :: u0 :: rest).length := by simp [k, hafter_eq]
          have hnt_le : n + 3 ≤ t := by
            have : after.length = rest.length + 3 := by simp [hafter_eq]
            omega
          set rawX := xs.drop (n + 1)
          set rawY := ys.drop (n + 1)
          have hdrop_nX : xs.drop n = f :: rawX := by
            have hpre_drop : (xs.drop n).take (t - n) = f :: s0 :: u0 :: rest := by
              simpa [after, pre, List.drop_take] using hafter_eq
            cases hd : xs.drop n with
            | nil => simp [hd] at hpre_drop
            | cons f0 rest0 =>
              rw [hd] at hpre_drop
              have hsub : t - n = (t - n - 1) + 1 := by omega
              rw [hsub, List.take_succ_cons] at hpre_drop
              have hf0 : f0 = f := (List.cons.inj hpre_drop).1
              subst hf0
              have hrest0 : rest0 = rawX := by
                have := congrArg List.tail hd
                simpa [rawX, List.tail_drop] using this.symm
              rw [hrest0]
          obtain ⟨zY, hzY⟩ := hp
          have hrawY_eq : rawY = rawX ++ zY := by
            dsimp only [rawX, rawY]
            rw [← hzY]; exact List.drop_append_of_le_length (by omega)
          have hdrop_nY : ys.drop n = f :: rawY := by
            have hle_n : n ≤ xs.length := by omega
            have h1 : ys.drop n = xs.drop n ++ zY := by rw [← hzY, List.drop_append_of_le_length hle_n]
            rw [h1, hdrop_nX, List.cons_append, hrawY_eq]
          have htail_takeX : after.tail = rawX.take k := by
            have h1 : after.tail = (xs.take t).drop (n + 1) := by simp [after, pre, List.tail_drop]
            rw [h1, List.drop_take]; congr 1; omega
          have htail_takeY : after.tail = rawY.take k := by
            rw [htail_takeX, hrawY_eq, List.take_append_of_le_length]
            have hlen_x : rawX.length = xs.length - (n + 1) := List.length_drop
            omega
          have ch_fullX : (f :: rawX).IsChain links := hdrop_nX ▸ chX.drop n
          have ch_fullY : (f :: rawY).IsChain links := hdrop_nY ▸ chY.drop n
          have hg_fullX : ∀ d', geometry d' (f :: rawX) := fun d' q hq =>
            hgX d' q (List.mem_of_mem_drop (hdrop_nX.symm ▸ hq))
          have hg_fullY : ∀ d', geometry d' (f :: rawY) := fun d' q hq =>
            hgY d' q (List.mem_of_mem_drop (hdrop_nY.symm ▸ hq))
          dsimp only
          rw [hseg_end]
          by_cases hr_ng : r = .noGap
          · subst hr_ng
            rw [ite_eq_left rfl] at hcut
            have hmode_ng : (if hasFeatureGap l (elem f chunk.length) then SegTermKind.secondFractal else .noGap) = .noGap :=
              hkind_eq.symm
            rw [hmode_ng, observeBreakFractal81_noGap_eq] at hbrk_copy
            have htail_ne : after.tail ≠ [] := by simp [hafter_eq]
            set ys' := after.tail.dropLast
            set p := after.tail.getLast htail_ne
            have hys_eq : after.tail = ys' ++ [p] := (List.dropLast_append_getLast htail_ne).symm
            have hys_len : ys'.length + 1 = k := by
              have h1 := congrArg List.length hys_eq
              simp only [hafter_eq, List.tail_cons, List.length_append, List.length_cons, List.length_nil] at h1
              simp only [List.length_cons] at hk_eq
              omega
            have ch_after : (f :: (ys' ++ [p])).IsChain links := by
              rw [← hys_eq, htail_takeX]
              have : (f :: rawX).take (k + 1) = f :: rawX.take k := rfl
              exact this ▸ ch_fullX.take (k + 1)
            have hg_after : ∀ d', geometry d' (f :: (ys' ++ [p])) := by
              intro d' q hq
              rw [← hys_eq, htail_takeX] at hq
              rcases List.mem_cons.mp hq with rfl | hmem
              · exact hg_fullX d' q (by simp)
              · exact hg_fullX d' q (List.mem_cons_of_mem _ (List.mem_of_mem_take hmem))
            have hnewHit : observeBreakFractal a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                (chunk.length + 1) [elem f chunk.length] [] false false (ys' ++ [p]) = some .noGap := by
              have : ys' ++ [p] = s0 :: u0 :: rest := by simpa [hafter_eq] using hys_eq.symm
              rw [this]; exact hbrk_copy
            have hold : observeBreakFractal a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                (chunk.length + 1) [elem f chunk.length] [] false false ys' = none := by
              by_cases hshort : ys'.length ≤ 1
              · exact short_obs_none a.dir f ys' (chunk.length + 1) chunk.length
                  ((List.isChain_append.mp (show ((f :: ys') ++ [p]).IsChain links from ch_after)).1)
                  hf_dir hshort
              · cases hobs : observeBreakFractal a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                    (chunk.length + 1) [elem f chunk.length] [] false false ys' with
                | none => rfl
                | some r' =>
                  exfalso
                  have hr' : r' = .noGap := observeBreakFractal_kind _ _ _ _ _ _ _ _ _ _ _ hobs
                  subst hr'
                  cases hys' : ys' with
                  | nil => simp [hys'] at hshort
                  | cons s' ys1 =>
                    cases ys1 with
                    | nil => simp [hys'] at hshort
                    | cons u' rest' =>
                      have hsu : s' = s0 ∧ u' = u0 := by
                        have h1 : (s' :: u' :: rest') ++ [p] = s0 :: u0 :: rest := by
                          rw [← hys', ← hys_eq, hafter_eq]; rfl
                        simp at h1; exact ⟨h1.1, h1.2.1⟩
                      obtain ⟨rfl, rfl⟩ := hsu
                      set pre' := xs.take (t - 1)
                      have hprev_none : atTime81 0 0 pre' = none := hmin (t - 1) (by omega)
                      have hpre'_len : pre'.length = t - 1 := List.length_take_of_le (by omega)
                      have ht_ge4 : n + 4 ≤ t := by omega
                      have hpre'_head : pre'.head? = some a := by
                        have h1 : pre' = pre.take (t - 1) := by simp [pre', pre, List.take_take]
                        rw [h1]
                        cases hp0 : pre with
                        | nil => simp [hp0] at hhead
                        | cons x xs0 =>
                          rw [hp0] at hhead; cases hhead
                          have : t - 1 = (t - 2) + 1 := by omega
                          rw [this, List.take_succ_cons]; rfl
                      have hpre'_chunk : pre'.take n = chunk := by
                        simp [pre', chunk, pre, List.take_take,
                          show min n (t - 1) = n by omega, show min n t = n by omega]
                      have hpre'_drop : pre'.drop n = f :: ys' := by
                        have h1 : pre' = pre.take (t - 1) := by simp [pre', pre, List.take_take]
                        rw [h1, List.drop_take]
                        have h2 : after = f :: (ys' ++ [p]) := by
                          have := congrArg (f :: ·) hys_eq
                          simpa [hafter_eq] using this
                        have hsub : t - 1 - n = ys'.length + 1 := by omega
                        change after.take (t - 1 - n) = f :: ys'
                        rw [h2, hsub, List.take_succ_cons, List.take_append_of_le_length (le_refl _), List.take_length]
                      have hbrk' : breakPure81 a.dir chunk (f :: ys') = some .noGap := by
                        unfold breakPure81
                        rw [hlast, hys']
                        dsimp only
                        rw [ite_eq_right hgate1, ite_eq_right hgate2, hmode_ng, observeBreakFractal81_noGap_eq]
                        simpa [hys'] using hobs
                      have hn_in' : n ∈ sizes pre'.length := by
                        simp only [sizes, List.mem_map, List.mem_range]
                        exact ⟨m, by rw [hpre'_len]; omega, rfl⟩
                      have ch_ys' : (f :: ys').IsChain links :=
                        (List.isChain_append.mp (show ((f :: ys') ++ [p]).IsChain links from ch_after)).1
                      obtain ⟨c0, hc0⟩ := cutAt_exists a.dir f ys' ys'.length ch_ys' hf_dir
                      unfold atTime81 at hprev_none
                      simp only [Bind.bind, Option.bind, Pure.pure, hpre'_head] at hprev_none
                      have hfn := List.findSome?_eq_none_iff.mp hprev_none n hn_in'
                      simp only [hpre'_chunk, hpre'_drop, hbrk', hseg, List.head?_cons, List.tail_cons,
                        List.length_cons, Nat.add_sub_cancel, ite_true, hc0] at hfn
                      contradiction
            have hfrac_after : fracIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 after.tail = some k := by
              rw [hys_eq, ← hys_len]
              have sub : f :: ys' <+: f :: (ys' ++ [p]) := ⟨[p], rfl⟩
              have hold' := hold
              have hnew' := hnewHit
              rw [T2 a.dir f ys' (chunk.length + 1) chunk.length
                  ((List.isChain_append.mp (show ((f :: ys') ++ [p]).IsChain links from ch_after)).1)
                  (fun q h => hg_after a.dir q (sub.mem h)) hf_dir, ← fracIdx_spec a.dir _ _ 1] at hold'
              rw [T2 a.dir f _ (chunk.length + 1) chunk.length ch_after (hg_after a.dir) hf_dir,
                  ← fracIdx_spec a.dir _ _ 1] at hnew'
              obtain ⟨k0, hk0, _⟩ := Option.map_eq_some_iff.mp hnew'
              have hlast_k := frac_last a.dir _ _ 1 ys' p k0 (Option.map_eq_none_iff.mp hold') hk0
              simpa [show k0 = ys'.length + 1 by omega] using hk0
            have hfrac_X : fracIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 rawX = some k := by
              have hsplit : after.tail ++ rawX.drop k = rawX := by rw [htail_takeX, List.take_append_drop]
              rw [← hsplit]; exact fracIdx_append a.dir _ _ 1 k _ _ hfrac_after
            have hfrac_Y : fracIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 rawY = some k := by
              rw [hrawY_eq]; exact fracIdx_append a.dir _ _ 1 k _ _ hfrac_X
            have hcut_X : cutAt a.dir f rawX k = some c := cutAt_take_eq a.dir f rawX k c (htail_takeX ▸ hcut)
            have hcut_Y : cutAt a.dir f rawY k = some c := cutAt_take_eq a.dir f rawY k c (htail_takeY ▸ hcut)
            have hred_X : reduce a.dir f rawX = some c := by simp [reduce, hfrac_X, hcut_X]
            have hred_Y : reduce a.dir f rawY = some c := by simp [reduce, hfrac_Y, hcut_Y]
            obtain ⟨ch_redX, hg_redX, _⟩ := geometry_both_of_A2 a.dir f rawX c ch_fullX hg_fullX hf_dir hred_X
            obtain ⟨ch_redY, hg_redY, _⟩ := geometry_both_of_A2 a.dir f rawY c ch_fullY hg_fullY hf_dir hred_Y
            obtain ⟨preL, b', mid', sL, tL, tailX, heqX, hkL, hmL, hleL, hdirL, _, hskL, hs_not, _, hs_dir, ht_dir, ht_ne, _⟩ :=
              locate_all a.dir f rawX k ch_fullX hf_dir hfrac_X
            obtain ⟨c', hcut', hexL, hstL, hstopL⟩ := cut_located a.dir f b' rawX preL (mid' ++ sL :: tL :: tailX) k heqX hmL hleL hdirL
            rw [hcut_X] at hcut'; cases hcut'
            have hdrop_X : rawX.drop c.extra = mid' ++ sL :: tL :: tailX := by
              have h1 := congrArg (List.drop (preL.length + 1)) heqX
              simpa [hexL, List.drop_append, List.drop_eq_nil_of_le (show preL.length ≤ preL.length + 1 by omega)] using h1
            have hex_le_X : c.extra ≤ rawX.length := by
              have hlen := congrArg List.length heqX
              simp at hlen; omega
            have hdrop_Y : rawY.drop c.extra = mid' ++ sL :: tL :: (tailX ++ zY) := by
              rw [hrawY_eq, List.drop_append_of_le_length hex_le_X, hdrop_X]
              simp [List.append_assoc]
            have hpref_len : (c.head :: mid' ++ [sL]).length = k - c.extra := by simp; omega
            have happ_X : c.apply rawX = (c.head :: mid' ++ [sL]) ++ tL :: tailX := by
              simp [Cut.apply, hdrop_X, List.append_assoc]
            have happ_Y : c.apply rawY = (c.head :: mid' ++ [sL]) ++ tL :: (tailX ++ zY) := by
              simp [Cut.apply, hdrop_Y, List.append_assoc]
            have hed_X : edit (k - c.extra) (c.apply rawX) =
                ((c.head :: mid' ++ [sL]) ++ (sweep tL tailX).apply tailX, (sweep tL tailX).extra) := by
              rw [happ_X, ← hpref_len]; exact edit_append_prefix (c.head :: mid' ++ [sL]) tL tailX
            have hed_Y : edit (k - c.extra) (c.apply rawY) =
                ((c.head :: mid' ++ [sL]) ++ (sweep tL (tailX ++ zY)).apply (tailX ++ zY), (sweep tL (tailX ++ zY)).extra) := by
              rw [happ_Y, ← hpref_len]; exact edit_append_prefix (c.head :: mid' ++ [sL]) tL (tailX ++ zY)
            simp only [Option.getD_some, reduceB, ite_true]
            rcases sweep_dichotomy tL tailX zY with hsame | hrem_case
            · left
              have hqsY_ch : (edit (k - c.extra) (c.apply rawY)).1.IsChain links :=
                (edit_good .up (k - c.extra) (c.apply rawY) ch_redY (hg_redY .up)).1
              have hqsY_hg : ∀ d', geometry d' (edit (k - c.extra) (c.apply rawY)).1 := fun d' =>
                (edit_good d' (k - c.extra) (c.apply rawY) ch_redY (hg_redY d')).2.1
              refine ⟨?_, ?_, hqsY_ch, hqsY_hg⟩
              · rw [hed_X, hed_Y, hsame]
                dsimp only [Cut.apply]
                rw [List.drop_append_of_le_length (sweep_bound tL tailX)]
                exact ⟨zY, by simp [List.append_assoc]⟩
              · rw [hed_X, hed_Y, hsame]
            · right
              rw [hed_X]
              dsimp only [Cut.apply]
              set sw := sweep tL tailX
              have hqsX_eq : (c.head :: mid' ++ [sL]) ++ sw.head :: tailX.drop sw.extra =
                  c.head :: (mid' ++ sL :: sw.head :: tailX.drop sw.extra) := by simp [List.append_assoc]
              rw [hqsX_eq]
              have hqsX_ch : (c.head :: (mid' ++ sL :: sw.head :: tailX.drop sw.extra)).IsChain links := by
                have := (edit_good .up (k - c.extra) (c.apply rawX) ch_redX (hg_redX .up)).1
                rw [hed_X] at this
                simpa [Cut.apply, List.append_assoc] using this
              have hqsX_hg : ∀ d', geometry d' (c.head :: (mid' ++ sL :: sw.head :: tailX.drop sw.extra)) := by
                intro d'
                have := (edit_good d' (k - c.extra) (c.apply rawX) ch_redX (hg_redX d')).2.1
                rw [hed_X] at this
                simpa [Cut.apply, List.append_assoc] using this
              have hch_tY : (tL :: (tailX ++ zY)).IsChain links := by
                rw [happ_Y] at ch_redY
                exact (List.isChain_append.mp ch_redY).2.1
              have hhg_tY : geometry a.dir (tL :: (tailX ++ zY)) := by
                intro q hq rev
                rw [happ_Y] at hg_redY
                exact hg_redY a.dir q (List.mem_append_right _ hq) rev
              have hsw_start : sw.head.start = tL.start := sweep_start tL tailX
              have hsw_dir : sw.head.dir ≠ a.dir := by simpa only [Pen.dir, hsw_start] using ht_dir
              have hc_dir : c.head.dir ≠ a.dir := by simpa only [Pen.dir, hstL] using hf_dir
              have hs_sw_stop : sL.stop.pivot = sw.head.start.pivot := by
                rw [hsw_start]
                have h1 : (b' :: (mid' ++ sL :: tL :: tailX)).IsChain links :=
                  (List.isChain_append.mp (heqX ▸ ch_fullX)).2.1
                have h2 : (sL :: tL :: tailX).IsChain links :=
                  (List.isChain_append.mp (show ((b' :: mid') ++ (sL :: tL :: tailX)).IsChain links from h1)).2.1
                exact (List.isChain_cons_cons.mp h2).1
              have hrem_prop : tailX.drop sw.extra = [] ∨
                  ∃ x, tailX.drop sw.extra = [x] ∧ x.dir = a.dir ∧
                    advances a.dir sw.head.start.pivot.extreme x.stop.pivot.extreme = false := by
                rcases hrem_case with hnil | ⟨x, y, z', hrem1, hz_eq, hinc⟩
                · exact Or.inl hnil
                · right
                  refine ⟨x, hrem1, ?_, ?_⟩
                  · obtain ⟨hch_ext, _⟩ := sweep_good_ext a.dir tL tailX zY hch_tY hhg_tY
                    have hdrop_ext : (tailX ++ zY).drop sw.extra = x :: y :: z' := by
                      rw [List.drop_append_of_le_length (sweep_bound tL tailX), hrem1, hz_eq]; rfl
                    rw [hdrop_ext] at hch_ext
                    exact other_dir (dir_next (List.isChain_cons_cons.mp hch_ext).1) hsw_dir
                  · obtain ⟨hch_ext, hhg_ext⟩ := sweep_good_ext a.dir tL tailX zY hch_tY hhg_tY
                    have hdrop_ext : (tailX ++ zY).drop sw.extra = x :: y :: z' := by
                      rw [List.drop_append_of_le_length (sweep_bound tL tailX), hrem1, hz_eq]; rfl
                    rw [hdrop_ext] at hch_ext hhg_ext
                    obtain ⟨hcX_x, hx_yz⟩ := List.isChain_cons_cons.mp hch_ext
                    obtain ⟨hx_y, _⟩ := List.isChain_cons_cons.mp hx_yz
                    have hx_d := other_dir (dir_next hcX_x) hsw_dir
                    have hy_opp : y.dir ≠ a.dir := by simpa [hx_d, ne_comm] using dir_next hx_y
                    have hfit_sw := hhg_ext sw.head List.mem_cons_self hsw_dir
                    have hfit_y := hhg_ext y (by simp) hy_opp
                    change x.stop.pivot = y.start.pivot at hx_y
                    have hnx := hfit_sw.1
                    have hny := hfit_y.1
                    rw [← hx_y] at hny
                    cases hd : a.dir <;>
                      (simp only [hd, near, advances, Bar.contains, ite_true, ite_false, reduceCtorEq] at hnx hny hinc ⊢; grind)
              exact rewrite_tail_no_winner81 a.dir f.start.pivot.extreme c.head mid' sL sw.head (tailX.drop sw.extra)
                hc_dir hs_dir hsw_dir hs_sw_stop hs_not (by rw [hsw_start]; exact ht_ne)
                (by rw [hstopL]; exact hskL) hrem_prop hqsX_ch hqsX_hg
          · left
            have hne : some r ≠ some .noGap := fun h => hr_ng (Option.some.inj h)
            rw [ite_eq_right hr_ng] at hcut
            cases hcut
            simp only [Option.getD_some, reduceB, ite_eq_right hne, Cut.apply, List.drop_zero]
            exact ⟨⟨zY, by simp [hrawY_eq]⟩, trivial, ch_fullY, hg_fullY⟩

/-- `walkB81` 的一般延拓稳定定理：不要求无并列，仅需共端链与双向几何。 -/
theorem walkB81_stable (pos : Nat → Nat) {xs ys : List (Pen P)} (f g : Nat)
    (hp : xs <+: ys) (hf : f ≤ g)
    (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys) :
    confirmedRows (walkB81 pos xs f) <+: confirmedRows (walkB81 pos ys g) := by
  induction f generalizing xs ys pos g with
  | zero => simp [walkB81, confirmedRows]
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases hx : winner81 0 0 xs with
      | none => simp only [walkB81, hx, open_emptyB, List.nil_prefix]
      | some w =>
        have ip : xs.inits <+: ys.inits := by obtain ⟨z, rfl⟩ := hp; simp
        have hy : winner81 0 0 ys = some w := ip.findSome?_eq_some hx
        have hstep := winner81_extract xs ys w hp chY hgY hx
        dsimp only at hstep
        let k := w.row.confirmIdx.getD 0
        let rawX := xs.drop (w.size + 1)
        let rawY := ys.drop (w.size + 1)
        let red := reduceB w.cut w.row.seg.endedBy k
        let pos' := shift pos w.size w.cut.extra (k - w.cut.extra)
        have tail : confirmedRows (walkB81 (pos' (red rawX).2) (red rawX).1 f) <+:
            confirmedRows (walkB81 (pos' (red rawY).2) (red rawY).1 g) := by
          rcases hstep with ⟨hpr, heq, ch', hg'⟩ | hnowin
          · rw [heq]
            exact ih _ _ hpr (by omega) ch' hg'
          · cases f with
            | zero => simp [walkB81, confirmedRows]
            | succ f' =>
              change confirmedRows (walkB81 _ (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (xs.drop (w.size + 1))).1 (f' + 1)) <+: _
              rw [walkB81, hnowin]
              simp only [open_emptyB, List.nil_prefix]
        simp only [walkB81, hx, hy, confirmedRows, List.filter_cons]
        obtain ⟨z, hz⟩ := tail
        split <;> exact ⟨z, by simpa only [confirmedRows, pos', red, rawX, rawY, k, List.cons_append, List.cons.injEq, true_and] using hz⟩

/-- 组合候选延拓稳定主定理（截断前缀形式）：允许任意并列，仅需共端链与双向几何。 -/
theorem combo_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceB81 (pens.take k) start) <+: confirmedRows (traceB81 pens start) := by
  have hp := (List.take_prefix k pens).drop start
  exact walkB81_stable _ _ _ hp hp.length_le (ch.drop start)
    (fun d p hmem => hg d p (List.mem_of_mem_drop hmem))

/-- 组合候选延拓稳定主定理（末尾追加形式，对应原文 `071:38`「线段的划分，都是可以当下完成的」）。 -/
theorem combo_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceB81 pens start) <+: confirmedRows (traceB81 (pens ++ extra) start) := by
  have h := combo_stable (pens ++ extra) pens.length start ch hg
  simpa [List.take_left] using h

/-- 推论：端点坐标与终结类型摘要（`SegRow`）在末尾追加任意多笔后保持前缀不变。 -/
theorem combo_stable_endpoints (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    FM33.Table2474.projRows (confirmedRows (traceB81 pens start)) <+:
      FM33.Table2474.projRows (confirmedRows (traceB81 (pens ++ extra) start)) :=
  (combo_stable_append pens extra start ch hg).map _

/-- `connectPivots` 构造的笔列恒为共端链（无需额外前提）。 -/
theorem connectPivots_chain (a : RetainedFractal P) (xs : List (LocalFractal P)) :
    (connectPivots a xs).IsChain links := by
  induction xs generalizing a with
  | nil => simp [connectPivots]
  | cons b bs ih =>
    by_cases h : a.pivot.kind ≠ b.kind ∧ a.pivot.first + 3 ≤ b.first
    · simp only [connectPivots, dite_eq_left h]
      have htail := ih ⟨b, some a.pivot, by simpa using h⟩
      cases bs with
      | nil => simp [connectPivots]
      | cons c cs =>
        by_cases h2 : b.kind ≠ c.kind ∧ b.first + 3 ≤ c.first
        · simp only [connectPivots, dite_eq_left h2] at htail ⊢
          exact List.isChain_cons_cons.mpr ⟨show links _ _ from rfl, htail⟩
        · simp [connectPivots, dite_eq_right h2]
    · simp [connectPivots, dite_eq_right h]

/-- 满足相邻 `ValidPenPair` 的分型链经 `connectPivots` 所得笔列恒满足双向几何。 -/
theorem connectPivots_geometry (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (xs : List (LocalFractal P))
    (h : (a.pivot :: xs).IsChain (ValidPenPair r bars)) :
    ∀ d, geometry d (connectPivots a xs) := by
  intro d p hp hd
  exact FM33.forward_fits d p hd (FM33.connected_valid_forward r bars a xs h p hp)

/-- 合法分型链上的组合候选延拓稳定推论：两条前提直接由相邻 `ValidPenPair` 链推出。 -/
theorem combo_stable_connectPivots (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (xs : List (LocalFractal P)) (k start : Nat)
    (h : (a.pivot :: xs).IsChain (ValidPenPair r bars)) :
    confirmedRows (traceB81 ((connectPivots a xs).take k) start) <+:
      confirmedRows (traceB81 (connectPivots a xs) start) :=
  combo_stable (connectPivots a xs) k start (connectPivots_chain a xs)
    (connectPivots_geometry r bars a xs h)

end FM33.Combo.Stable

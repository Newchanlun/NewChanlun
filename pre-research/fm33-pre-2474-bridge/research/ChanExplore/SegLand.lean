import ChanExplore.SegLandBase

namespace FM33.SegLand

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33 (elem fits links geometry near far liftL rightTurn single_step)
open FM33.Absorb (Cut Row Win sizes openRow splice? confirmedRows pen_sep chain_first_le
  dir_next other_dir not_adv_flip_iff adv_flip_not_adv skips splice_ready)
open FM33.Absorb.B (sweep edit reduceB shift rowAt splice_ends step_good
  segmentOfPens_endedBy open_emptyB)
open FM33.Combo.Variants (sweep1 edit1 reduceB1)
open FM33.Combo.WellFormed (PosInvBase PosInv)
open FM33.ComboGate (PenMapInv)
open FM33.Step4 (rawSlice RawSegValid RawValid RawValidAll RawStartOverlap
  segmentOfPens_spec segmentOfPens_raw_of_parts rawValid_of_rawValidAll)
open FM33.Step4.D3 (sweep1_bound sweep1_even sweep1_start sweep1_stop_pivot
  sweep1_cases sweep1_good edit1_len edit1_even edit1_good edit1_append
  advances_of_no_overlap_sweep1)
open FM33.Step5 (observeTieBase breakTieBase markTieBase traceV12b runV12b)
open FM33.Table2474 (SegRow projRows)

universe u
variable {P : Type u} [LinearOrder P]

/-!
# 定稿候选 `SegLand`（即宇宙多态版 `V12b`）的延拓稳定与原始切片有效一般定理

核心突破（补全第五步未证的 `V12b` 一般定理，并全域推广至任意宇宙 `P : Type u`）：
即使起价并列时回查原始远端 `base` 使得 `mid` 可非空且确认笔起点可与 `tip` 并列（`cX.start = tip`），
以下两条关键引理均**不再需要** `cX.start ≠ tip`：
1. `rewrite_tail_no_winner_land`：`liftL d.flip tip s.stop = cX.start` 对 `s.stop = tip` 同样成立，
   且由 `advances d tip cX.start = false` 与 `advances d cX.start x.stop = false` 传递推出
   `advances d tip x.stop = false`，因此并列支回查 `base2 = tip` 也不能确认；
2. `markTieBase_reaches_s`：`markTieBase` 的更新门含等号 `∨ p.stop = L`，
   故 `advances d tip s.stop = false` 直接蕴含 `markTieBase` 必在 `s` 处更新 `last`，
   无需 `s.stop ≠ tip`。

由此直接证成任意宇宙 `P : Type u` 下的 `segLand_stable`、`segLand_stable_append`、
`segLand_rawValidAll` 与 `segLand_rawValid`，并经 `traceSegLand_eq_v12b` 立刻得到第五步 `V12b` 的全套定理。
-/

/-! ## 一、尾部无赢家引理 `rewrite_tail_no_winner_land`（无需 `cX.start ≠ tip`） -/

private theorem secondFractal_two_none_land (d : Dir) (tip base : P) (i : Nat)
    (m : FeatureElem P) (s t : Pen P) (hs : s.dir = d) (ht : t.dir ≠ d) :
    observeTieBase d .secondFractal tip base i [m] [] false false [s, t] = none := by
  have hneq : decide (SegTermKind.secondFractal = SegTermKind.noGap) = false := rfl
  simp only [observeTieBase, hneq, Bool.false_and, Bool.false_eq_true, ite_false]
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

private theorem mid_stops_at_tip_u {d : Dir} {tip L : P} {u0 s : Pen P} {mid rest : List (Pen P)}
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

private theorem pushFeature_far_eq_u (d : Dir) (tip : P) (e : FeatureElem P) (st : List (FeatureElem P))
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

private theorem foldl_pushFeature_far_eq_u (d : Dir) (tip : P) (xs st : List (FeatureElem P))
    (hxs : ∀ e ∈ xs, far d e.range = tip) (hst : ∀ x ∈ st, far d x.range = tip) :
    ∀ x ∈ xs.foldl (fun stack e => pushFeature d e stack) st, far d x.range = tip := by
  induction xs generalizing st with
  | nil => exact hst
  | cons e es ih =>
    exact ih (pushFeature d e st) (fun q hq => hxs q (by simp [hq]))
      (pushFeature_far_eq_u d tip e st (hxs e (by simp)) hst)

private theorem mem_of_mem_zipIdx_u {α : Type _} {xs : List α} {p : α} {i n : Nat}
    (h : (p, i) ∈ xs.zipIdx n) : p ∈ xs := by
  induction xs generalizing n with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h')

private theorem stdFeatureSeq_far_eq_u (d : Dir) (tip : P) (chunk : List (Pen P)) (l : FeatureElem P)
    (hall : ∀ p ∈ chunk, p.dir ≠ d → fits d p ∧ p.stop.pivot.extreme = tip)
    (hl : (stdFeatureSeq d (featureSeq d chunk)).getLast? = some l) :
    far d l.range = tip := by
  have hmem : l ∈ stdFeatureSeq d (featureSeq d chunk) := List.mem_of_getLast? hl
  simp only [stdFeatureSeq, List.mem_reverse] at hmem
  have hfeat : ∀ e ∈ featureSeq d chunk, far d e.range = tip := by
    intro e he
    simp only [featureSeq, List.mem_filterMap] at he
    obtain ⟨⟨p, i⟩, hp_mem, hp_eq⟩ := he
    have hp_in : p ∈ chunk := mem_of_mem_zipIdx_u hp_mem
    by_cases rev : p.dir ≠ d
    · rw [ite_eq_left rev] at hp_eq
      cases hp_eq
      obtain ⟨hfit, hstop⟩ := hall p hp_in rev
      exact hfit.2.trans hstop
    · rw [ite_eq_right rev] at hp_eq; contradiction
  exact foldl_pushFeature_far_eq_u d tip (featureSeq d chunk) [] hfeat (by simp) l hmem

private theorem no_gap_of_same_far_u (d : Dir) (tip : P) (l m : FeatureElem P)
    (hl : far d l.range = tip) (hm : far d m.range = tip) : ¬ hasFeatureGap l m := by
  cases d <;> simp [far, hasFeatureGap, gapUp, gapDown] at hl hm ⊢ <;>
    grind [l.range.ordered, m.range.ordered]

private theorem not_adv_trans (d : Dir) {a b c : P}
    (h1 : advances d a b = false) (h2 : advances d b c = false) :
    advances d a c = false := by
  cases d <;> simp_all [advances] <;> grind

private theorem liftL_flip_eq_stop (d : Dir) (tip e : P)
    (h : advances d tip e = false) :
    liftL d.flip tip e = e := by
  cases d <;> simp_all [liftL, advances, Dir.flip] <;> grind

private theorem landIdx_rewrite_none (d : Dir) (tip tip2 : P) (i : Nat)
    (ms : List (Pen P)) (s cX : Pen P) (rem : List (Pen P))
    (hms : ∀ p ∈ ms, p.dir ≠ d.flip → p.stop.pivot.extreme = tip)
    (hs : s.dir = d) (hcX : cX.dir ≠ d)
    (hs_stop : s.stop.pivot = cX.start.pivot)
    (hs_not : advances d tip s.stop.pivot.extreme = false)
    (hrem : rem = [] ∨ ∃ x, rem = [x] ∧ x.dir = d ∧ advances d cX.start.pivot.extreme x.stop.pivot.extreme = false) :
    landIdx d.flip tip2 tip tip i (ms ++ s :: cX :: rem) = none := by
  have hfl : d.flip.flip = d := by cases d <;> rfl
  induction ms generalizing i with
  | nil =>
    simp only [List.nil_append, landIdx]
    by_cases h1 : advances d.flip tip2 s.stop.pivot.extreme = true
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      have hs_opp : s.dir ≠ d.flip := by rw [hs]; cases d <;> decide
      have hbr_s : advances d.flip.flip tip s.stop.pivot.extreme = false := by
        simpa [hfl] using hs_not
      have hlift_s : liftL d.flip tip s.stop.pivot.extreme = cX.start.pivot.extreme := by
        rw [liftL_flip_eq_stop d tip _ hs_not, hs_stop]
      have hcond_s : ¬ ((s.start.pivot.extreme ≠ tip2 ∧ advances d.flip.flip tip s.stop.pivot.extreme = true) ∨
          (s.start.pivot.extreme = tip2 ∧ advances d.flip.flip tip s.stop.pivot.extreme = true)) := by
        simp [hbr_s]
      rw [ite_eq_left hs_opp, ite_eq_right hcond_s, hlift_s]
      by_cases h2 : advances d.flip tip2 cX.stop.pivot.extreme = true
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]
        have hcX_dir : cX.dir = d.flip := by cases h : cX.dir <;> cases d <;> simp_all [Dir.flip]
        rw [ite_eq_right (not_not.mpr hcX_dir)]
        rcases hrem with rfl | ⟨x, rfl, hx_dir, hx_not⟩
        · rfl
        · simp only [landIdx]
          by_cases h3 : advances d.flip tip2 x.stop.pivot.extreme = true
          · rw [ite_eq_left h3]
          · rw [ite_eq_right h3]
            have hx_opp : x.dir ≠ d.flip := by rw [hx_dir]; cases d <;> decide
            have hbr_x1 : advances d.flip.flip cX.start.pivot.extreme x.stop.pivot.extreme = false := by
              simpa [hfl] using hx_not
            have hbr_x2 : advances d.flip.flip tip x.stop.pivot.extreme = false := by
              rw [hfl]
              exact not_adv_trans d (by rwa [← hs_stop]) hx_not
            have hcond_x : ¬ ((x.start.pivot.extreme ≠ tip2 ∧ advances d.flip.flip cX.start.pivot.extreme x.stop.pivot.extreme = true) ∨
                (x.start.pivot.extreme = tip2 ∧ advances d.flip.flip tip x.stop.pivot.extreme = true)) := by
              simp [hbr_x1, hbr_x2]
            rw [ite_eq_left hx_opp, ite_eq_right hcond_x]
  | cons p ps ih =>
    simp only [List.cons_append, landIdx]
    by_cases ha : advances d.flip tip2 p.stop.pivot.extreme = true
    · rw [ite_eq_left ha]
    · rw [ite_eq_right ha]
      by_cases rev : p.dir ≠ d.flip
      · have hstop : p.stop.pivot.extreme = tip := hms p (by simp) rev
        have hbr : advances d.flip.flip tip tip = false := by cases d <;> simp [advances, Dir.flip]
        have hlift : liftL d.flip tip tip = tip := by cases d <;> simp [liftL, advances, Dir.flip]
        have hcond : ¬ ((p.start.pivot.extreme ≠ tip2 ∧ advances d.flip.flip tip tip = true) ∨
            (p.start.pivot.extreme = tip2 ∧ advances d.flip.flip tip tip = true)) := by
          simp [hbr]
        rw [ite_eq_left rev, hstop, ite_eq_right hcond, hlift]
        exact ih (i + 1) (fun q hq => hms q (by simp [hq]))
      · rw [ite_eq_right rev]
        exact ih (i + 1) (fun q hq => hms q (by simp [hq]))

private theorem landIdx_three_none (d : Dir) (tip2 : P) (i : Nat) (cX x : Pen P)
    (hcX : cX.dir ≠ d) (hx : x.dir = d)
    (hx_not : advances d cX.start.pivot.extreme x.stop.pivot.extreme = false) :
    landIdx d.flip tip2 cX.start.pivot.extreme cX.start.pivot.extreme i [cX, x] = none := by
  have hfl : d.flip.flip = d := by cases d <;> rfl
  simp only [landIdx]
  by_cases h1 : advances d.flip tip2 cX.stop.pivot.extreme = true
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    have hcX_dir : cX.dir = d.flip := by cases h : cX.dir <;> cases d <;> simp_all [Dir.flip]
    rw [ite_eq_right (not_not.mpr hcX_dir)]
    by_cases h2 : advances d.flip tip2 x.stop.pivot.extreme = true
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2]
      have hx_opp : x.dir ≠ d.flip := by rw [hx]; cases d <;> decide
      have hbr_x : advances d.flip.flip cX.start.pivot.extreme x.stop.pivot.extreme = false := by
        simpa [hfl] using hx_not
      have hcond_x : ¬ ((x.start.pivot.extreme ≠ tip2 ∧ advances d.flip.flip cX.start.pivot.extreme x.stop.pivot.extreme = true) ∨
          (x.start.pivot.extreme = tip2 ∧ advances d.flip.flip cX.start.pivot.extreme x.stop.pivot.extreme = true)) := by
        simp [hbr_x]
      rw [ite_eq_left hx_opp, ite_eq_right hcond_x]

/-- 核心尾部无赢家引理（任意宇宙 `P : Type u`，不要求 `cX.start ≠ tip`）：
当确认笔 `cX` 处在 `u0 :: (mid ++ s :: cX :: rem)` 尾部且 `rem` 至多一根未突破 `cX.start` 的同向笔时，
`winnerLand 0 0` 恒返回 `none`。 -/
theorem rewrite_tail_no_winner_land (d : Dir) (tip : P) (u0 : Pen P) (mid : List (Pen P))
    (s cX : Pen P) (rem : List (Pen P))
    (hu : u0.dir ≠ d) (hs : s.dir = d) (hcX : cX.dir ≠ d)
    (hs_stop : s.stop.pivot = cX.start.pivot)
    (hs_not : advances d tip s.stop.pivot.extreme = false)
    (hsk : skips d tip u0.stop.pivot.extreme mid)
    (hrem : rem = [] ∨ ∃ x, rem = [x] ∧ x.dir = d ∧ advances d cX.start.pivot.extreme x.stop.pivot.extreme = false)
    (ch : (u0 :: (mid ++ s :: cX :: rem)).IsChain links)
    (hg : ∀ d', geometry d' (u0 :: (mid ++ s :: cX :: rem))) :
    winnerLand 0 0 (u0 :: (mid ++ s :: cX :: rem)) = none := by
  set qs := u0 :: (mid ++ s :: cX :: rem)
  have hu_dir : u0.dir = d.flip := by cases h : u0.dir <;> cases d <;> simp_all [Dir.flip]
  obtain ⟨heven, hmid_stop⟩ := mid_stops_at_tip_u ch hu hs hsk
  apply List.findSome?_eq_none_iff.mpr
  intro pre hpre
  obtain ⟨zpre, hpre_eq⟩ := (List.mem_inits _ _).mp hpre
  have hpre_take : pre = qs.take pre.length := by rw [← hpre_eq, List.take_left]
  unfold atTimeLand
  cases hp : pre with
  | nil => rfl
  | cons a pre_tl =>
    have ha_eq : a = u0 := by
      have h1 := hpre_eq; rw [hp] at h1; exact (List.cons.inj h1).1
    subst a
    apply List.findSome?_eq_none_iff.mpr
    intro n hn
    simp only [sizes, List.mem_map, List.mem_range] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    set n := 3 + 2 * m
    have hchunk_eq : pre.take n = qs.take n := by
      rw [hpre_take, List.take_take, Nat.min_eq_left (by rw [hp]; simp at hm ⊢; omega)]
    have hafter_pref : pre.drop n <+: qs.drop n := ⟨zpre, by rw [← hpre_eq]; simp [List.drop_append,
      show n ≤ pre.length by rw [hp]; simp at hm ⊢; omega]⟩
    suffices hbrk : breakTieBase u0.dir (pre.take n) (pre.drop n) = none by
      dsimp only; rw [← hp, hbrk]
    by_contra hne
    cases hb : breakTieBase u0.dir (pre.take n) (pre.drop n) with
    | none => exact hne hb
    | some r =>
      have hbrk_copy := hb
      unfold breakTieBase at hbrk_copy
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
                  intro p hp_m prev
                  rw [hchunk_eq] at hp_m
                  have hsub_qs : p ∈ qs := List.mem_of_mem_take hp_m
                  have hfit : fits u0.dir p := hg u0.dir p hsub_qs prev
                  have hp_mid : p ∈ mid := by
                    have h1 : qs.take n = u0 :: mid.take (n - 1) := by
                      have hsub : n = (n - 1) + 1 := by omega
                      rw [hsub]
                      change (u0 :: (mid ++ s :: cX :: rem)).take ((n - 1) + 1) = u0 :: mid.take (n - 1)
                      rw [List.take_succ_cons, List.take_append_of_le_length (by omega)]
                    rw [h1] at hp_m
                    rcases List.mem_cons.mp hp_m with rfl | hpm
                    · exact absurd rfl prev
                    · exact List.mem_of_mem_take hpm
                  have hp_d : p.dir = d := by
                    rw [hu_dir] at prev
                    cases hpd : p.dir <;> cases hd : d <;> simp [Dir.flip, hpd, hd] at prev ⊢
                  exact ⟨hfit, hmid_stop p hp_mid hp_d⟩
                have hl_far : far u0.dir l.range = tip :=
                  stdFeatureSeq_far_eq_u u0.dir tip (pre.take n) l hchunk_mid hlast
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
                    no_gap_of_same_far_u u0.dir tip l _ hl_far hf2_far
                  rw [ite_eq_right hnogap] at hbrk_copy
                  have hch_after : (f2 :: s2 :: t2 :: r3).IsChain links := by
                    rw [← hafter_eq]
                    have hpre_ch : pre.IsChain links := by rw [hpre_take]; exact ch.take pre.length
                    exact hpre_ch.drop n
                  have hhg_after : geometry u0.dir (f2 :: s2 :: t2 :: r3) := by
                    intro q hq rev
                    rw [← hafter_eq] at hq
                    exact hg u0.dir q (List.mem_of_mem_drop (hafter_pref.mem hq)) rev
                  rw [observeTieBase_noGap_eq_scanLand u0.dir f2 (s2 :: t2 :: r3)
                        ((pre.take n).length + 1) (pre.take n).length hch_after hhg_after hf2_opp,
                      ← landIdx_spec u0.dir _ _ _ 1] at hbrk_copy
                  obtain ⟨k2, hk2, _⟩ := Option.map_eq_some_iff.mp hbrk_copy
                  have htail_pref : s2 :: t2 :: r3 <+: ms ++ s :: cX :: rem := by
                    rw [hqs_drop, hmd, List.cons_append] at hafter_pref
                    rw [hafter_eq] at hafter_pref
                    obtain ⟨z', hz'⟩ := hafter_pref
                    exact ⟨z', (List.cons.inj hz').2⟩
                  obtain ⟨z_tl, hz_tl⟩ := htail_pref
                  have hhit_full : landIdx u0.dir f2.start.pivot.extreme f2.stop.pivot.extreme
                      f2.stop.pivot.extreme 1 (ms ++ s :: cX :: rem) = some k2 := by
                    rw [← hz_tl]; exact landIdx_append u0.dir _ _ _ 1 k2 _ _ hk2
                  have hms_stop : ∀ p ∈ ms, p.dir ≠ d.flip → p.stop.pivot.extreme = tip := by
                    intro p hp_m rev
                    have hp_mid : p ∈ mid := by
                      have : p ∈ mid.drop (n - 1) := by rw [hmd]; simp [hp_m]
                      exact List.mem_of_mem_drop this
                    have hp_d : p.dir = d := by
                      cases hpd : p.dir <;> cases hd : d <;> simp [Dir.flip, hpd, hd] at rev ⊢
                    exact hmid_stop p hp_mid hp_d
                  have hnone := landIdx_rewrite_none d tip f2.start.pivot.extreme 1 ms s cX rem
                    hms_stop hs hcX hs_stop hs_not hrem
                  rw [hu_dir, hf2_stop] at hhit_full
                  rw [hnone] at hhit_full
                  contradiction
              · have hn_eq : n = mid.length + 1 := by omega
                rcases hrem with rfl | ⟨x, rfl, hx_dir, hx_not⟩
                · simp at hqs_len; omega
                · have hqs_drop : qs.drop n = [s, cX, x] := by rw [hn_eq]; simp [qs]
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
                    have hnone := secondFractal_two_none_land u0.dir s.start.pivot.extreme s.stop.pivot.extreme
                      ((pre.take n).length + 1) (elem s (pre.take n).length) cX x hcX_dir hx_opp
                    rw [hnone] at hbrk_copy; contradiction
                  · rw [ite_eq_right hgap] at hbrk_copy
                    have hch_after : [s, cX, x].IsChain links := by rw [← hqs_drop]; exact ch.drop n
                    have hhg_after : geometry u0.dir [s, cX, x] := by
                      intro q hq rev
                      rw [← hqs_drop] at hq
                      exact hg u0.dir q (List.mem_of_mem_drop hq) rev
                    have hs_opp : s.dir ≠ u0.dir := by rw [hu_dir, hs]; cases d <;> decide
                    rw [observeTieBase_noGap_eq_scanLand u0.dir s [cX, x]
                          ((pre.take n).length + 1) (pre.take n).length hch_after hhg_after hs_opp,
                        ← landIdx_spec u0.dir _ _ _ 1] at hbrk_copy
                    have hnone := landIdx_three_none d s.start.pivot.extreme 1 cX x hcX hx_dir hx_not
                    rw [hu_dir, hs_stop] at hbrk_copy
                    rw [hnone] at hbrk_copy
                    simp at hbrk_copy

/-! ## 二、一般延拓稳定定理（任意宇宙 `P : Type u`） -/

private theorem sweep1_dichotomy_u (a : Pen P) (xs z : List (Pen P)) :
    sweep1 a (xs ++ z) = sweep1 a xs ∨
      let c := sweep1 a xs
      let rem := xs.drop c.extra
      rem = [] ∨ ∃ x y z', rem = [x] ∧ z = y :: z' ∧ c.head.range.contains y.range := by
  cases xs with
  | nil => exact Or.inr (Or.inl rfl)
  | cons x rs =>
    cases rs with
    | cons b bs => exact Or.inl rfl
    | nil =>
      cases z with
      | nil => exact Or.inl rfl
      | cons y zs =>
        by_cases h : a.range.contains y.range
        · exact Or.inr (Or.inr ⟨x, y, zs, rfl, rfl, h⟩)
        · exact Or.inl (by simp [sweep1, h])

private theorem sweep1_good_ext_u (d : Dir) (a : Pen P) (xs z : List (Pen P))
    (ch : (a :: (xs ++ z)).IsChain links) (hg : geometry d (a :: (xs ++ z))) :
    let c := sweep1 a xs
    (c.head :: (xs ++ z).drop c.extra).IsChain links ∧
    geometry d (c.head :: (xs ++ z).drop c.extra) := by
  cases xs with
  | nil => exact ⟨ch, hg⟩
  | cons x rs =>
    cases rs with
    | nil => exact ⟨ch, hg⟩
    | cons b bs => exact sweep1_good d a ((x :: b :: bs) ++ z) ch hg

private theorem segLand_step_extract (xs ys : List (Pen P)) (w : Win P)
    (hp : xs <+: ys) (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys)
    (hw : winnerLand 0 0 xs = some w) :
    let k := w.row.confirmIdx.getD 0
    let rawX := xs.drop (w.size + 1)
    let rawY := ys.drop (w.size + 1)
    let (qsX, hX) := reduceB1 w.cut w.row.seg.endedBy k rawX
    let (qsY, hY) := reduceB1 w.cut w.row.seg.endedBy k rawY
    (qsX <+: qsY ∧ hX = hY ∧ qsY.IsChain links ∧ ∀ d, geometry d qsY) ∨
      winnerLand 0 0 qsX = none := by
  have chX : xs.IsChain links := by obtain ⟨z, rfl⟩ := hp; exact (List.isChain_append.mp chY).1
  have hgX : ∀ d, geometry d xs := fun d q hq => hgY d q (hp.mem hq)
  obtain ⟨h3, _, hn3, _, _, _, a, f, s0, t0, rest, r, k, t,
    _, _, _, _, _, _, hend, hci, hdrop_ps, hf_dir, _, _, hkle, hcase⟩ :=
    winnerLand_extract xs w chX hgX hw
  have hdrop_nX : xs.drop w.size = f :: xs.drop (w.size + 1) := by
    have htl := congrArg List.tail hdrop_ps
    simp only [List.tail_drop, List.tail_cons] at htl
    rw [hdrop_ps, htl]
  obtain ⟨zY, hzY⟩ := hp
  have hrawY_eq : ys.drop (w.size + 1) = xs.drop (w.size + 1) ++ zY := by
    rw [← hzY]; exact List.drop_append_of_le_length (by omega)
  have hdrop_nY : ys.drop w.size = f :: ys.drop (w.size + 1) := by
    have h1 : ys.drop w.size = xs.drop w.size ++ zY := by rw [← hzY, List.drop_append_of_le_length (by omega)]
    rw [h1, hdrop_nX, List.cons_append, hrawY_eq]
  have ch_fullY : (f :: ys.drop (w.size + 1)).IsChain links := hdrop_nY ▸ chY.drop w.size
  have hg_fullY : ∀ d', geometry d' (f :: ys.drop (w.size + 1)) := fun d' q hq =>
    hgY d' q (List.mem_of_mem_drop (hdrop_nY.symm ▸ hq))
  dsimp only
  rw [hci, Option.getD_some, hend]
  rcases hcase with ⟨rfl, hcek, hcut_X, hland_X, mid', sL, tL, tailX, happly_X, hj_eq, _,
      hskL, hs_not, hs_dir, ht_dir, hs_stop, hch_redX, hhg_redX⟩ | ⟨hne, hceq⟩
  · have hland_Y : landIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1
        (ys.drop (w.size + 1)) = some k := by
      rw [hrawY_eq]; exact landIdx_append a.dir _ _ _ 1 k _ _ hland_X
    have hcut_Y : cutAtLand a.dir f (ys.drop (w.size + 1)) k = some w.cut := by
      have htake_eq : (ys.drop (w.size + 1)).take k = (xs.drop (w.size + 1)).take k := by
        rw [hrawY_eq, List.take_append_of_le_length (by simp [List.length_drop]; omega)]
      have hcut_tk : cutAtLand a.dir f ((xs.drop (w.size + 1)).take k) k = some w.cut := by
        have hdrop_t : cutAtLand a.dir f (xs.drop (w.size + 1)) k = some w.cut := hcut_X
        have hlen_x : (xs.drop (w.size + 1)).length ≥ k := by simp [List.length_drop]; omega
        unfold cutAtLand at hdrop_t ⊢
        simp only [List.take_take, Nat.min_self]
        set j := markTieBase a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0
            ((xs.drop (w.size + 1)).take k)
        by_cases hj0 : j = 0
        · rw [ite_eq_left hj0] at hdrop_t ⊢; exact hdrop_t
        · rw [ite_eq_right hj0] at hdrop_t ⊢
          have hj_le : j ≤ k := by
            have := markTieBase_le a.dir f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0
              ((xs.drop (w.size + 1)).take k) (by omega) (by omega)
            simp only [List.length_take] at this; omega
          have hget_eq : (f :: (xs.drop (w.size + 1)).take k)[j]? = (f :: xs.drop (w.size + 1))[j]? := by
            cases hj' : j with
            | zero => exact absurd hj' hj0
            | succ j' =>
              simp only [List.getElem?_cons_succ, List.getElem?_take]
              rw [ite_eq_left (by omega)]
          rw [hget_eq]; exact hdrop_t
      exact cutAtLand_take_eq a.dir f (ys.drop (w.size + 1)) k w.cut (htake_eq ▸ hcut_tk)
    obtain ⟨hch_redY, hhg_redY⟩ := cutAtLand_apply_good a.dir f (ys.drop (w.size + 1)) k w.cut
      ch_fullY hg_fullY hf_dir hland_Y hcut_Y
    have hex_le_X : w.cut.extra ≤ (xs.drop (w.size + 1)).length :=
      (cutAtLand_bounds a.dir f (xs.drop (w.size + 1)) k w.cut hcut_X).2.1
    have happ_X : w.cut.apply (xs.drop (w.size + 1)) = (w.cut.head :: mid' ++ [sL]) ++ tL :: tailX := by
      simpa [List.cons_append, List.append_assoc] using happly_X
    have happ_Y : w.cut.apply (ys.drop (w.size + 1)) = (w.cut.head :: mid' ++ [sL]) ++ tL :: (tailX ++ zY) := by
      have h1 : w.cut.apply (ys.drop (w.size + 1)) = w.cut.apply (xs.drop (w.size + 1)) ++ zY := by
        simp only [Cut.apply, hrawY_eq, List.drop_append_of_le_length hex_le_X, List.cons_append]
      rw [h1, happ_X]; simp [List.append_assoc]
    have hpref_len : (w.cut.head :: mid' ++ [sL]).length = k - w.cut.extra := by simp; omega
    have hed_X : edit1 (k - w.cut.extra) (w.cut.apply (xs.drop (w.size + 1))) =
        ((w.cut.head :: mid' ++ [sL]) ++ (sweep1 tL tailX).apply tailX, (sweep1 tL tailX).extra) := by
      rw [happ_X, ← hpref_len]; exact edit1_append (w.cut.head :: mid' ++ [sL]) tL tailX
    have hed_Y : edit1 (k - w.cut.extra) (w.cut.apply (ys.drop (w.size + 1))) =
        ((w.cut.head :: mid' ++ [sL]) ++ (sweep1 tL (tailX ++ zY)).apply (tailX ++ zY), (sweep1 tL (tailX ++ zY)).extra) := by
      rw [happ_Y, ← hpref_len]; exact edit1_append (w.cut.head :: mid' ++ [sL]) tL (tailX ++ zY)
    simp only [reduceB1, ite_true]
    rcases sweep1_dichotomy_u tL tailX zY with hsame | hrem_case
    · left
      have hqsY_ch : (edit1 (k - w.cut.extra) (w.cut.apply (ys.drop (w.size + 1)))).1.IsChain links :=
        (edit1_good .up (k - w.cut.extra) _ hch_redY (hhg_redY .up)).1
      have hqsY_hg : ∀ d', geometry d' (edit1 (k - w.cut.extra) (w.cut.apply (ys.drop (w.size + 1)))).1 := fun d' =>
        (edit1_good d' (k - w.cut.extra) _ hch_redY (hhg_redY d')).2.1
      refine ⟨?_, ?_, hqsY_ch, hqsY_hg⟩
      · rw [hed_X, hed_Y, hsame]
        dsimp only [Cut.apply]
        rw [List.drop_append_of_le_length (sweep1_bound tL tailX)]
        exact ⟨zY, by simp [List.append_assoc]⟩
      · rw [hed_X, hed_Y, hsame]
    · right
      rw [hed_X]
      dsimp only [Cut.apply]
      set sw := sweep1 tL tailX
      have hqsX_eq : (w.cut.head :: mid' ++ [sL]) ++ sw.head :: tailX.drop sw.extra =
          w.cut.head :: (mid' ++ sL :: sw.head :: tailX.drop sw.extra) := by simp [List.append_assoc]
      rw [hqsX_eq]
      have hqsX_ch : (w.cut.head :: (mid' ++ sL :: sw.head :: tailX.drop sw.extra)).IsChain links := by
        have := (edit1_good .up (k - w.cut.extra) _ hch_redX (hhg_redX .up)).1
        rw [hed_X] at this
        simpa [Cut.apply, List.append_assoc] using this
      have hqsX_hg : ∀ d', geometry d' (w.cut.head :: (mid' ++ sL :: sw.head :: tailX.drop sw.extra)) := by
        intro d'
        have := (edit1_good d' (k - w.cut.extra) _ hch_redX (hhg_redX d')).2.1
        rw [hed_X] at this
        simpa [Cut.apply, List.append_assoc] using this
      have hch_tY : (tL :: (tailX ++ zY)).IsChain links := by
        rw [happ_Y] at hch_redY
        exact (List.isChain_append.mp hch_redY).2.1
      have hhg_tY : geometry a.dir (tL :: (tailX ++ zY)) := by
        intro q hq rev
        rw [happ_Y] at hhg_redY
        exact hhg_redY a.dir q (List.mem_append_right _ hq) rev
      have hsw_start : sw.head.start = tL.start := sweep1_start tL tailX
      have hsw_dir : sw.head.dir ≠ a.dir := by simpa only [Pen.dir, hsw_start] using ht_dir
      have hc_dir : w.cut.head.dir ≠ a.dir := by
        have := (cutAtLand_bounds a.dir f (xs.drop (w.size + 1)) k w.cut hcut_X).2.2.2
        rwa [this]
      have hs_sw_stop : sL.stop.pivot = sw.head.start.pivot := by rw [hsw_start]; exact hs_stop
      have hrem_prop : tailX.drop sw.extra = [] ∨
          ∃ x, tailX.drop sw.extra = [x] ∧ x.dir = a.dir ∧
            advances a.dir sw.head.start.pivot.extreme x.stop.pivot.extreme = false := by
        rcases hrem_case with hnil | ⟨x, y, z', hrem1, hz_eq, hinc⟩
        · exact Or.inl hnil
        · right
          refine ⟨x, hrem1, ?_, ?_⟩
          · obtain ⟨hch_ext, _⟩ := sweep1_good_ext_u a.dir tL tailX zY hch_tY hhg_tY
            have hdrop_ext : (tailX ++ zY).drop sw.extra = x :: y :: z' := by
              rw [List.drop_append_of_le_length (sweep1_bound tL tailX), hrem1, hz_eq]; rfl
            rw [hdrop_ext] at hch_ext
            exact other_dir (dir_next (List.isChain_cons_cons.mp hch_ext).1) hsw_dir
          · obtain ⟨hch_ext, hhg_ext⟩ := sweep1_good_ext_u a.dir tL tailX zY hch_tY hhg_tY
            have hdrop_ext : (tailX ++ zY).drop sw.extra = x :: y :: z' := by
              rw [List.drop_append_of_le_length (sweep1_bound tL tailX), hrem1, hz_eq]; rfl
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
      exact rewrite_tail_no_winner_land a.dir f.start.pivot.extreme w.cut.head mid' sL sw.head (tailX.drop sw.extra)
        hc_dir hs_dir hsw_dir hs_sw_stop hs_not hskL hrem_prop hqsX_ch hqsX_hg
  · left
    have hne' : some r ≠ some .noGap := fun h => hne (Option.some.inj h)
    rw [hceq]
    simp only [reduceB1, ite_eq_right hne', Cut.apply, List.drop_zero]
    exact ⟨⟨zY, by simp [hrawY_eq]⟩, trivial, ch_fullY, hg_fullY⟩

theorem walkLand_stable (pos : Nat → Nat) {xs ys : List (Pen P)} (f g : Nat)
    (hp : xs <+: ys) (hf : f ≤ g)
    (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys) :
    confirmedRows (walkLand pos xs f) <+: confirmedRows (walkLand pos ys g) := by
  induction f generalizing xs ys pos g with
  | zero => simp [walkLand, walkLandWith, confirmedRows]
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases hx : winnerLand 0 0 xs with
      | none => simp only [walkLand, walkLandWith, hx, open_emptyB, List.nil_prefix]
      | some w =>
        have ip : xs.inits <+: ys.inits := by obtain ⟨z, rfl⟩ := hp; simp
        have hy : winnerLand 0 0 ys = some w := ip.findSome?_eq_some hx
        have hstep := segLand_step_extract xs ys w hp chY hgY hx
        dsimp only at hstep
        let k := w.row.confirmIdx.getD 0
        let rawX := xs.drop (w.size + 1)
        let rawY := ys.drop (w.size + 1)
        let red := reduceB1 w.cut w.row.seg.endedBy k
        let pos' := shift pos w.size w.cut.extra (k - w.cut.extra)
        have tail : confirmedRows (walkLand (pos' (red rawX).2) (red rawX).1 f) <+:
            confirmedRows (walkLand (pos' (red rawY).2) (red rawY).1 g) := by
          rcases hstep with ⟨hpr, heq, ch', hg'⟩ | hnowin
          · rw [heq]
            exact ih _ _ hpr (by omega) ch' hg'
          · cases f with
            | zero => simp [walkLand, walkLandWith, confirmedRows]
            | succ f' =>
              change confirmedRows (walkLand _ (reduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (xs.drop (w.size + 1))).1 (f' + 1)) <+: _
              rw [walkLand, walkLandWith, hnowin]
              simp only [open_emptyB, List.nil_prefix]
        simp only [walkLand, walkLandWith, hx, hy, confirmedRows, List.filter_cons]
        obtain ⟨z, hz⟩ := tail
        split <;> exact ⟨z, by simpa only [confirmedRows, pos', red, rawX, rawY, k, List.cons_append, List.cons.injEq, true_and] using hz⟩

/-- 定稿候选 `SegLand` 延拓稳定定理（截断前缀式，任意宇宙 `P : Type u`、允许任意并列）。 -/
theorem segLand_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceSegLand (pens.take k) start) <+: confirmedRows (traceSegLand pens start) := by
  have hp := (List.take_prefix k pens).drop start
  exact walkLand_stable _ _ _ hp hp.length_le (ch.drop start)
    (fun d p hmem => hg d p (List.mem_of_mem_drop hmem))

/-- 定稿候选 `SegLand` 延拓稳定定理（末尾追加式，任意宇宙 `P : Type u`）。 -/
theorem segLand_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceSegLand pens start) <+: confirmedRows (traceSegLand (pens ++ extra) start) := by
  have h := segLand_stable (pens ++ extra) pens.length start ch hg
  simpa [List.take_left] using h

theorem segLand_stable_endpoints (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    projRows (confirmedRows (traceSegLand pens start)) <+:
      projRows (confirmedRows (traceSegLand (pens ++ extra) start)) := by
  obtain ⟨z, hz⟩ := segLand_stable_append pens extra start ch hg
  exact ⟨projRows z, by simp [projRows, ← hz]⟩

/-! ## 三、二态闭合不变式 `LandInv` 与原始切片有效定理 `segLand_rawValidAll`（任意宇宙 `P : Type u`） -/

private theorem edit1_get_endpoints_u (j : Nat) (as : List (Pen P)) :
    let (bs, h) := edit1 j as
    ∀ v p, bs[v]? = some p →
      (∃ q, as[v + (if j < v then h else 0)]? = some q ∧ p.start = q.start) ∧
      (∃ q, as[v + (if j < v + 1 then h else 0)]? = some q ∧ p.stop.pivot = q.stop.pivot) := by
  induction j generalizing as with
  | zero =>
    cases as with
    | nil => intro v p hp; simp at hp
    | cons a xs =>
      intro v p hp
      simp only [Cut.apply] at hp ⊢
      cases v with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst p
        obtain ⟨q, hq, hstop⟩ := sweep1_stop_pivot a xs
        exact ⟨⟨a, rfl, sweep1_start a xs⟩, ⟨q, by simpa using hq, hstop⟩⟩
      | succ v' =>
        simp only [List.getElem?_cons_succ, List.getElem?_drop] at hp
        have hpos1 : 0 < v' + 1 := by omega
        have hpos2 : 0 < v' + 1 + 1 := by omega
        simp only [hpos1, hpos2, ite_true]
        have hidx : v' + 1 + (sweep1 a xs).extra = ((sweep1 a xs).extra + v') + 1 := by omega
        rw [hidx, List.getElem?_cons_succ]
        exact ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  | succ j ih =>
    cases as with
    | nil => intro v p hp; simp at hp
    | cons a xs =>
      intro v p hp
      cases v with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst p
        have h1 : ¬ (j + 1 < 0) := by omega
        have h2 : ¬ (j + 1 < 1) := by omega
        simp only [h1, h2, ite_false]
        exact ⟨⟨a, rfl, rfl⟩, ⟨a, rfl, rfl⟩⟩
      | succ v' =>
        simp only [List.getElem?_cons_succ] at hp
        obtain ⟨⟨q1, hq1, hs1⟩, ⟨q2, hq2, hs2⟩⟩ := ih xs v' p hp
        have heq1 : v' + 1 + (if j + 1 < v' + 1 then (edit1 j xs).2 else 0) =
            (v' + (if j < v' then (edit1 j xs).2 else 0)) + 1 := by split_ifs <;> omega
        have heq2 : v' + 1 + (if j + 1 < v' + 1 + 1 then (edit1 j xs).2 else 0) =
            (v' + (if j < v' + 1 then (edit1 j xs).2 else 0)) + 1 := by split_ifs <;> omega
        rw [heq1, heq2, List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact ⟨⟨q1, hq1, hs1⟩, ⟨q2, hq2, hs2⟩⟩

private theorem posInv_shift_land {pensLen psLen n e j h qsLen : Nat} {pos : Nat → Nat}
    (hp : PosInv pensLen pos psLen)
    (hlen : qsLen + n + e + h = psLen)
    (hmid : (e = 0 ∧ h = 0) ∨ e + j ≤ psLen - n)
    (he : e % 2 = 0) (hh : h % 2 = 0) :
    PosInv pensLen (shift pos n e j h) qsLen := by
  have hmap_le : ∀ v, v ≤ qsLen →
      n + v + (if 0 < v then e else 0) + (if j < v then h else 0) ≤ psLen := by
    intro v hv
    rcases hmid with ⟨rfl, rfl⟩ | hej
    · simp; omega
    · by_cases hv0 : 0 < v <;> by_cases hvj : j < v <;> simp only [hv0, hvj, ite_true, ite_false] <;> omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u v huv hv
    dsimp only [shift]
    set gu := n + u + (if 0 < u then e else 0) + (if j < u then h else 0)
    set gv := n + v + (if 0 < v then e else 0) + (if j < v then h else 0)
    have hguv : gu + (v - u) ≤ gv := by dsimp only [gu, gv]; split_ifs <;> omega
    have h1 := hp.step gu gv (by omega) (hmap_le v hv)
    omega
  · intro v hv
    exact hp.bound _ (hmap_le v hv)
  · intro v hv
    dsimp only [shift]
    set g0 := n + 0 + (if 0 < 0 then e else 0) + (if j < 0 then h else 0)
    set gv := n + v + (if 0 < v then e else 0) + (if j < v then h else 0)
    have hg0 : g0 = n := by simp [g0]
    have hgv_le : gv ≤ psLen := hmap_le v hv
    have hstep1 := hp.step 0 g0 (Nat.zero_le _) (by omega)
    have hstep2 := hp.step g0 gv (by dsimp only [g0, gv]; split_ifs <;> omega) hgv_le
    have hp0 := hp.parity g0 (by omega)
    have hpv := hp.parity gv hgv_le
    have hdiff : (gv - g0) % 2 = v % 2 := by rw [hg0]; dsimp only [gv]; split_ifs <;> omega
    omega

private theorem penMapInv_reduceB1_land {origPens ps : List (Pen P)} {pos : Nat → Nat}
    {a f0 : Pen P} {n k : Nat} {r : SegTermKind} {c : Cut P}
    (hm : PenMapInv origPens pos ps)
    (hch_f : (f0 :: ps.drop (n + 1)).IsChain links)
    (hdrop : ps.drop n = f0 :: ps.drop (n + 1))
    (hfdir : f0.dir ≠ a.dir)
    (hn3 : n + 3 ≤ ps.length)
    (hkle : k ≤ ps.length - n - 1)
    (hcut : (r = .noGap ∧ c.extra ≤ k ∧ cutAtLand a.dir f0 (ps.drop (n + 1)) k = some c) ∨
            (r ≠ .noGap ∧ c = ⟨f0, 0⟩)) :
    let (qs, h) := reduceB1 c (some r) k (ps.drop (n + 1))
    PenMapInv origPens (shift pos n c.extra (k - c.extra) h) qs := by
  set xs := ps.drop (n + 1)
  have hlen_xs : xs.length = ps.length - (n + 1) := List.length_drop
  have ⟨hce_even, hce_le, hce_st, hce_stop, hh_even, hlen_eq, hmid⟩ :
      c.extra % 2 = 0 ∧ c.extra ≤ xs.length ∧ c.head.start = f0.start ∧
      (∃ p, (f0 :: xs)[c.extra]? = some p ∧ c.head.stop.pivot = p.stop.pivot) ∧
      (reduceB1 c (some r) k xs).2 % 2 = 0 ∧
      (reduceB1 c (some r) k xs).1.length + n + c.extra + (reduceB1 c (some r) k xs).2 = ps.length ∧
      ((c.extra = 0 ∧ (reduceB1 c (some r) k xs).2 = 0) ∨ c.extra + (k - c.extra) ≤ ps.length - n) := by
    rcases hcut with ⟨rfl, hcle, hct⟩ | ⟨hne, rfl⟩
    · obtain ⟨he2, _⟩ := cutAtLand_even_chain a.dir f0 xs k c hch_f hfdir hct
      obtain ⟨_, _, hst, _⟩ := cutAtLand_bounds a.dir f0 xs k c hct
      have hstp := cutAtLand_stop_pivot hct
      have hed_len := edit1_len (k - c.extra) (c.apply xs)
      simp only [Cut.apply, List.length_cons, List.length_drop] at hed_len
      have hce_xs : c.extra ≤ xs.length := by omega
      refine ⟨he2, hce_xs, hst, hstp,
        by simpa [reduceB1] using edit1_even (k - c.extra) (c.apply xs),
        by
          simp only [reduceB1, ite_true]
          have : (edit1 (k - c.extra) (c.apply xs)).1.length + (edit1 (k - c.extra) (c.apply xs)).2 =
              xs.length - c.extra + 1 := hed_len
          omega,
        Or.inr (by omega)⟩
    · have hne' : some r ≠ some .noGap := fun h => hne (Option.some.inj h)
      refine ⟨rfl, Nat.zero_le _, rfl, ⟨f0, rfl, rfl⟩,
        by simp only [reduceB1, ite_eq_right hne'],
        by simp only [reduceB1, ite_eq_right hne', Cut.apply, List.drop_zero, List.length_cons, hlen_xs]; omega,
        Or.inl ⟨rfl, by simp only [reduceB1, ite_eq_right hne']⟩⟩
  set res := reduceB1 c (some r) k xs
  have hpos' : PosInv origPens.length (shift pos n c.extra (k - c.extra) res.2) res.1.length :=
    posInv_shift_land hm.toPosInv hlen_eq hmid hce_even hh_even
  have hget_fxs : ∀ u, (f0 :: xs)[u]? = ps[n + u]? := by
    intro u; rw [← hdrop, List.getElem?_drop]
  have hget_capply : ∀ u p, (c.apply xs)[u]? = some p →
      (∃ q, ps[n + u + (if 0 < u then c.extra else 0)]? = some q ∧ p.start = q.start) ∧
      (∃ q, ps[n + u + c.extra]? = some q ∧ p.stop.pivot = q.stop.pivot) := by
    intro u p hp
    cases u with
    | zero =>
      simp only [Cut.apply, List.getElem?_cons_zero, Option.some.injEq] at hp
      subst p
      obtain ⟨pStop, hpStop_get, hpStop_piv⟩ := hce_stop
      rw [hget_fxs] at hpStop_get
      have hf0_ps : ps[n]? = some f0 := by simpa using (hget_fxs 0).symm
      exact ⟨⟨f0, by simpa using hf0_ps, hce_st⟩, ⟨pStop, by simpa using hpStop_get, hpStop_piv⟩⟩
    | succ u' =>
      simp only [Cut.apply, List.getElem?_cons_succ, List.getElem?_drop] at hp
      have hpos : 0 < u' + 1 := by omega
      simp only [hpos, ite_true]
      have hget_ps : ps[n + (u' + 1) + c.extra]? = some p := by
        have h1 : xs[c.extra + u']? = ps[n + 1 + (c.extra + u')]? := by simp [xs, List.getElem?_drop]
        rw [hp] at h1
        simpa [show n + (u' + 1) + c.extra = n + 1 + (c.extra + u') by omega] using h1.symm
      exact ⟨⟨p, hget_ps, rfl⟩, ⟨p, hget_ps, rfl⟩⟩
  have hstep_res : ∀ v p, res.1[v]? = some p →
      (∃ q, ps[n + v + (if 0 < v then c.extra else 0) + (if k - c.extra < v then res.2 else 0)]? = some q ∧
        p.start = q.start) ∧
      (∃ q, ps[n + v + c.extra + (if k - c.extra < v + 1 then res.2 else 0)]? = some q ∧
        p.stop.pivot = q.stop.pivot) := by
    intro v p hp
    rcases hcut with ⟨rfl, _, _⟩ | ⟨hne, _⟩
    · have hres_eq : res = edit1 (k - c.extra) (c.apply xs) := by simp [res, reduceB1]
      rw [hres_eq] at hp ⊢
      obtain ⟨⟨q1, hq1, hs1⟩, ⟨q2, hq2, hs2⟩⟩ := edit1_get_endpoints_u (k - c.extra) (c.apply xs) v p hp
      obtain ⟨⟨r1, hr1, hr1s⟩, _⟩ := hget_capply _ q1 hq1
      obtain ⟨_, ⟨r2, hr2, hr2s⟩⟩ := hget_capply _ q2 hq2
      constructor
      · refine ⟨r1, ?_, hs1.trans hr1s⟩
        have hidx : n + v + (if 0 < v then c.extra else 0) + (if k - c.extra < v then (edit1 (k - c.extra) (c.apply xs)).2 else 0) =
            n + (v + (if k - c.extra < v then (edit1 (k - c.extra) (c.apply xs)).2 else 0)) +
            (if 0 < v + (if k - c.extra < v then (edit1 (k - c.extra) (c.apply xs)).2 else 0) then c.extra else 0) := by
          split_ifs <;> omega
        rwa [hidx]
      · refine ⟨r2, ?_, hs2.trans hr2s⟩
        have hidx : n + v + c.extra + (if k - c.extra < v + 1 then (edit1 (k - c.extra) (c.apply xs)).2 else 0) =
            n + (v + (if k - c.extra < v + 1 then (edit1 (k - c.extra) (c.apply xs)).2 else 0)) + c.extra := by
          split_ifs <;> omega
        rwa [hidx]
    · have hne' : some r ≠ some .noGap := fun h => hne (Option.some.inj h)
      have hres1 : res.1 = c.apply xs := by simp only [res, reduceB1, ite_eq_right hne']
      have hres2 : res.2 = 0 := by simp only [res, reduceB1, ite_eq_right hne']
      rw [hres1] at hp
      rw [hres2]
      simpa using hget_capply v p hp
  refine ⟨hpos', ?_, ?_⟩
  · intro v p hp q hq
    obtain ⟨⟨r1, hr1, hrs⟩, _⟩ := hstep_res v p hp
    exact hrs.trans (hm.mapStart _ r1 hr1 q hq)
  · intro v p hp q hq
    obtain ⟨_, ⟨r2, hr2, hrp⟩⟩ := hstep_res v p hp
    have hidx : n + (v + 1) + (if 0 < v + 1 then c.extra else 0) + (if k - c.extra < v + 1 then res.2 else 0) =
        (n + v + c.extra + (if k - c.extra < v + 1 then res.2 else 0)) + 1 := by
      have hpos1 : 0 < v + 1 := by omega
      simp only [hpos1, ite_true]; omega
    have hq' : origPens[pos ((n + v + c.extra + (if k - c.extra < v + 1 then res.2 else 0)) + 1) - 1]? = some q := by
      change origPens[pos (n + (v + 1) + (if 0 < v + 1 then c.extra else 0) +
        (if k - c.extra < v + 1 then res.2 else 0)) - 1]? = some q at hq
      rwa [hidx] at hq
    exact hrp.trans (hm.mapStop _ r2 hr2 q hq')

private theorem observeTieBase_first_advances_none (d2 : Dir) (mode : SegTermKind)
    (tip base : P) (i : Nat) (m : FeatureElem P) (cX : Pen P) (rest : List (Pen P))
    (hadv : advances d2 tip cX.stop.pivot.extreme = true) :
    observeTieBase d2 mode tip base i [m] [] false false (cX :: rest) = none := by
  cases mode with
  | noGap => simp [observeTieBase, hadv]
  | secondFractal =>
    simp only [observeTieBase,
      show decide (SegTermKind.secondFractal = SegTermKind.noGap) = false from rfl,
      Bool.false_and, Bool.false_eq_true, ite_false]
    have hcnt : (false || recentFeatureTurn d2.flip
        (if cX.dir = d2 then pushFeature d2.flip ⟨cX.range, ⟨i, i, Nat.le_refl _⟩⟩ [] else [])) = false := by
      by_cases hcd : cX.dir = d2 <;> simp [hcd, pushFeature, recentFeatureTurn]
    simp only [hcnt, Bool.and_false, Bool.false_eq_true, ite_false, hadv, ite_true]

private theorem breakTieBase_first_advances_false {d2 : Dir} {chunk : List (Pen P)}
    {s cX t : Pen P} {rest : List (Pen P)} {r : SegTermKind}
    (hbrk : breakTieBase d2 chunk (s :: cX :: t :: rest) = some r) :
    advances d2 s.start.pivot.extreme cX.stop.pivot.extreme = false := by
  by_contra hne
  have hadv : advances d2 s.start.pivot.extreme cX.stop.pivot.extreme = true := by
    cases h : advances d2 s.start.pivot.extreme cX.stop.pivot.extreme <;> simp_all
  unfold breakTieBase at hbrk
  cases hlast : (stdFeatureSeq d2 (featureSeq d2 chunk)).getLast? with
  | none => simp [hlast] at hbrk
  | some l =>
    rw [hlast] at hbrk
    dsimp only at hbrk
    by_cases hg1 : (s.dir = d2 || cX.dir ≠ d2 || t.dir = d2 ||
        !decide (overlapsList s.range [cX.range, t.range])) = true
    · rw [ite_eq_left hg1] at hbrk; contradiction
    rw [ite_eq_right hg1] at hbrk
    by_cases hg2 : (!advances d2 (if d2 = .up then l.range.hi else l.range.lo) s.start.pivot.extreme) = true
    · rw [ite_eq_left hg2] at hbrk; contradiction
    rw [ite_eq_right hg2] at hbrk
    rw [observeTieBase_first_advances_none _ _ _ _ _ _ _ _ hadv] at hbrk
    contradiction

private theorem markTieBase_mono (d : Dir) (tip base L : P) (i last : Nat) (xs : List (Pen P))
    (hle : last ≤ i) :
    last ≤ markTieBase d tip base L i last xs := by
  induction xs generalizing L i last with
  | nil => exact le_refl _
  | cons p ps ih =>
    simp only [markTieBase]
    split_ifs
    · exact le_refl _
    · exact hle.trans (ih p.stop.pivot.extreme (i + 1) i (by omega))
    · exact ih L (i + 1) last (by omega)
    · exact ih L (i + 1) last (by omega)

/-- 关键引理（无需 `s.stop ≠ tip`）：当 `tailPre` 的反向笔全止于 `tip` 且 `s` 不沿 `d` 严格越过 `tip` 时，
`markTieBase` 必然在 `s` 处更新 `last`（哪怕 `s.stop = tip` 也命中等号分支）。 -/
private theorem markTieBase_reaches_s (d : Dir) (tip tip2 : P) (i last : Nat)
    (tailPre : List (Pen P)) (s : Pen P) (rest : List (Pen P))
    (hle : last ≤ i)
    (hpre : ∀ p ∈ tailPre, p.dir = d → p.stop.pivot.extreme = tip)
    (hs_dir : s.dir = d)
    (hs_not : advances d tip s.stop.pivot.extreme = false) :
    i + tailPre.length ≤ markTieBase d.flip tip2 tip tip i last (tailPre ++ s :: rest) := by
  have hfl : d.flip.flip = d := by cases d <;> rfl
  induction tailPre generalizing i last with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero, markTieBase]
    have hs_opp : s.dir ≠ d.flip := by rw [hs_dir]; cases d <;> decide
    have hnot_br : advances d.flip.flip tip s.stop.pivot.extreme = false := by simpa [hfl] using hs_not
    have hcond_s : ¬ ((s.start.pivot.extreme ≠ tip2 ∧ advances d.flip.flip tip s.stop.pivot.extreme = true) ∨
        (s.start.pivot.extreme = tip2 ∧ advances d.flip.flip tip s.stop.pivot.extreme = true)) := by
      simp [hnot_br]
    have hadv_or_eq : advances d.flip tip s.stop.pivot.extreme = true ∨ s.stop.pivot.extreme = tip :=
      (not_adv_flip_iff d.flip tip s.stop.pivot.extreme).mpr (by simp [hnot_br])
    rw [ite_eq_left hs_opp, ite_eq_right hcond_s, ite_eq_left hadv_or_eq]
    exact markTieBase_mono d.flip tip2 tip s.stop.pivot.extreme (i + 1) i rest (by omega)
  | cons p ps ih =>
    simp only [List.cons_append, List.length_cons, markTieBase]
    by_cases hrev : p.dir ≠ d.flip
    · have hp_d : p.dir = d := by cases hp : p.dir <;> cases hd : d <;> simp [Dir.flip, hp, hd] at hrev ⊢
      have hp_stop : p.stop.pivot.extreme = tip := hpre p (by simp) hp_d
      have hnot_br : advances d.flip.flip tip tip = false := by cases d <;> simp [advances, Dir.flip]
      have hcond_p : ¬ ((p.start.pivot.extreme ≠ tip2 ∧ advances d.flip.flip tip tip = true) ∨
          (p.start.pivot.extreme = tip2 ∧ advances d.flip.flip tip tip = true)) := by
        simp [hnot_br]
      rw [ite_eq_left hrev, hp_stop, ite_eq_right hcond_p, ite_eq_left (Or.inr rfl)]
      have h1 := ih (i + 1) i (by omega) (fun q hq => hpre q (by simp [hq]))
      omega
    · rw [ite_eq_right hrev]
      have h1 := ih (i + 1) last (by omega) (fun q hq => hpre q (by simp [hq]))
      omega

private theorem rawSegValid_of_penMap_seg_u {origPens ps : List (Pen P)} {pos : Nat → Nat}
    {n : Nat} {reason : Option SegTermKind} {s : Segment P}
    (chOrig : origPens.IsChain links)
    (hm : PenMapInv origPens pos ps)
    (hstartOv : (ps = origPens.drop (pos 0) ∧ pos = (pos 0 + ·)) ∨ RawStartOverlap origPens (pos 0))
    (h3 : 3 ≤ n) (hodd : n % 2 = 1) (hn : n ≤ ps.length)
    (hseg : segmentOfPens 0 reason (ps.take n) = some s) :
    RawSegValid origPens (pos 0, pos n, reason) := by
  have hov : RawStartOverlap origPens (pos 0) := by
    rcases hstartOv with ⟨hps_eq, _⟩ | h
    · obtain ⟨htk, _, _⟩ := segmentOfPens_spec hseg
      rw [hps_eq] at htk
      have h1 := (List.take_append_drop n (origPens.drop (pos 0))).symm
      rw [htk] at h1
      exact ⟨s.a, s.b, s.c, s.more ++ (origPens.drop (pos 0)).drop n,
        by simpa [List.cons_append] using h1, s.common⟩
    · exact h
  have hstep := hm.step 0 n (Nat.zero_le _) hn
  have hbd := hm.bound n hn
  have hpar := hm.parity n hn
  apply segmentOfPens_raw_of_parts chOrig (by omega) hbd (by omega) hov
  intro p0 pLast hp0 hpLast
  obtain ⟨htk, _, _⟩ := segmentOfPens_spec hseg
  have hlen_tk : (ps.take n).length = n := List.length_take_of_le hn
  have hps0 : ps[0]? = some s.a := by
    have h0 : (ps.take n)[0]? = some s.a := by rw [htk]; rfl
    rwa [List.getElem?_take_of_lt (by omega)] at h0
  have hps_last : ps[n - 1]? = some ((s.c :: s.more).getLast (by simp)) := by
    have h1 : (s.a :: s.b :: s.c :: s.more).getLast (by simp) = (s.c :: s.more).getLast (by simp) := rfl
    rw [← h1, List.getLast_eq_getElem]
    have hidx : (s.a :: s.b :: s.c :: s.more).length - 1 = n - 1 := by
      have := congrArg List.length htk; rw [hlen_tk] at this; omega
    have hget : (ps.take n)[n - 1]? =
        some ((s.a :: s.b :: s.c :: s.more)[(s.a :: s.b :: s.c :: s.more).length - 1]'(by simp)) := by
      rw [htk, ← hidx]
      exact List.getElem?_eq_getElem (by simp)
    rwa [List.getElem?_take_of_lt (by omega)] at hget
  have hst : s.a.start = p0.start := hm.mapStart 0 s.a hps0 p0 hp0
  have hdir : s.a.dir = p0.dir := by simp only [Pen.dir, hst]
  have hstp : ((s.c :: s.more).getLast (by simp)).stop.pivot = pLast.stop.pivot := by
    have hn1 : n - 1 + 1 = n := by omega
    exact hm.mapStop (n - 1) _ hps_last pLast (by rwa [hn1])
  have hfwd := s.forward
  rw [hdir, hst, hstp] at hfwd
  exact hfwd

private theorem rawStartOverlap_of_three_raw_u {origPens ps : List (Pen P)} {pos : Nat → Nat}
    {n : Nat} {f s0 t0 : Pen P} {rest : List (Pen P)}
    (hdrop : ps.drop n = f :: s0 :: t0 :: rest)
    (hov : overlapsList f.range [s0.range, t0.range])
    (h0 : pos (n + 1) = pos n + 1 ∧ ps[n]? = origPens[pos n]?)
    (h1 : pos (n + 2) = pos (n + 1) + 1 ∧ ps[n + 1]? = origPens[pos (n + 1)]?)
    (h2 : pos (n + 3) = pos (n + 2) + 1 ∧ ps[n + 2]? = origPens[pos (n + 2)]?) :
    RawStartOverlap origPens (pos n) := by
  have hf_ps : ps[n]? = some f := by
    have : (ps.drop n)[0]? = some f := by rw [hdrop]; rfl
    simpa [List.getElem?_drop] using this
  have hs_ps : ps[n + 1]? = some s0 := by
    have : (ps.drop n)[1]? = some s0 := by rw [hdrop]; rfl
    simpa [List.getElem?_drop] using this
  have ht_ps : ps[n + 2]? = some t0 := by
    have : (ps.drop n)[2]? = some t0 := by rw [hdrop]; rfl
    simpa [List.getElem?_drop] using this
  have hf_o : origPens[pos n]? = some f := h0.2.symm.trans hf_ps
  have hs_o : origPens[pos n + 1]? = some s0 := by rw [← h0.1]; exact h1.2.symm.trans hs_ps
  have ht_o : origPens[pos n + 2]? = some t0 := by
    rw [show pos n + 2 = pos (n + 1) + 1 by omega, ← h1.1]; exact h2.2.symm.trans ht_ps
  obtain ⟨hlt0, hget0⟩ := List.getElem?_eq_some_iff.mp hf_o
  obtain ⟨hlt1, hget1⟩ := List.getElem?_eq_some_iff.mp hs_o
  obtain ⟨hlt2, hget2⟩ := List.getElem?_eq_some_iff.mp ht_o
  refine ⟨f, s0, t0, origPens.drop (pos n + 3), ?_, hov⟩
  rw [List.drop_eq_getElem_cons hlt0, hget0,
      List.drop_eq_getElem_cons hlt1, hget1,
      List.drop_eq_getElem_cons hlt2, hget2]

private theorem drop_three_of_raw_u {origPens ps : List (Pen P)} {pos : Nat → Nat}
    {m : Nat} {a b c : Pen P} {rest : List (Pen P)}
    (hdrop : ps.drop m = a :: b :: c :: rest)
    (h0 : pos (m + 1) = pos m + 1 ∧ ps[m]? = origPens[pos m]?)
    (h1 : pos (m + 2) = pos (m + 1) + 1 ∧ ps[m + 1]? = origPens[pos (m + 1)]?)
    (h2 : pos (m + 3) = pos (m + 2) + 1 ∧ ps[m + 2]? = origPens[pos (m + 2)]?) :
    pos (m + 3) = pos m + 3 ∧ origPens.drop (pos m) = a :: b :: c :: origPens.drop (pos m + 3) := by
  have ha_ps : ps[m]? = some a := by
    have : (ps.drop m)[0]? = some a := by rw [hdrop]; rfl
    simpa [List.getElem?_drop] using this
  have hb_ps : ps[m + 1]? = some b := by
    have : (ps.drop m)[1]? = some b := by rw [hdrop]; rfl
    simpa [List.getElem?_drop] using this
  have hc_ps : ps[m + 2]? = some c := by
    have : (ps.drop m)[2]? = some c := by rw [hdrop]; rfl
    simpa [List.getElem?_drop] using this
  have ha_o : origPens[pos m]? = some a := h0.2.symm.trans ha_ps
  have hb_o : origPens[pos m + 1]? = some b := by rw [← h0.1]; exact h1.2.symm.trans hb_ps
  have hc_o : origPens[pos m + 2]? = some c := by
    rw [show pos m + 2 = pos (m + 1) + 1 by omega, ← h1.1]; exact h2.2.symm.trans hc_ps
  obtain ⟨hlt0, hget0⟩ := List.getElem?_eq_some_iff.mp ha_o
  obtain ⟨hlt1, hget1⟩ := List.getElem?_eq_some_iff.mp hb_o
  obtain ⟨hlt2, hget2⟩ := List.getElem?_eq_some_iff.mp hc_o
  refine ⟨by omega, ?_⟩
  rw [List.drop_eq_getElem_cons hlt0, hget0,
      List.drop_eq_getElem_cons hlt1, hget1,
      List.drop_eq_getElem_cons hlt2, hget2]

/-- 二态闭合不变式 `LandInv`（无 `cX.start ≠ tip` 限制）。 -/
private structure LandInv (origPens : List (Pen P)) (pos : Nat → Nat) (ps : List (Pen P)) : Prop where
  pm : PenMapInv origPens pos ps
  ch : ps.IsChain links
  hg : ∀ d', geometry d' ps
  startOv : (ps = origPens.drop (pos 0) ∧ pos = (pos 0 + ·)) ∨ RawStartOverlap origPens (pos 0)
  rawTail :
    (∀ idx, 3 ≤ idx → idx < ps.length → pos (idx + 1) = pos idx + 1 ∧ ps[idx]? = origPens[pos idx]?) ∨
    (∃ (d : Dir) (tip : P) (u0 : Pen P) (mid : List (Pen P)) (s cX : Pen P) (tail : List (Pen P))
        (aOrig p2 p3 : Pen P),
      let j := mid.length + 2
      4 ≤ j ∧ j % 2 = 0 ∧
      ps = u0 :: (mid ++ s :: cX :: tail) ∧
      u0.dir ≠ d ∧ s.dir = d ∧ cX.dir ≠ d ∧
      s.stop.pivot = cX.start.pivot ∧
      advances d tip s.stop.pivot.extreme = false ∧
      skips d tip u0.stop.pivot.extreme mid ∧
      pos (j + 1) = pos j + 3 ∧
      origPens.drop (pos j) = aOrig :: p2 :: p3 :: origPens.drop (pos j + 3) ∧
      splice? aOrig p3 = some cX ∧
      (∀ idx, 3 ≤ idx → idx < ps.length → idx ≠ j →
        pos (idx + 1) = pos idx + 1 ∧ ps[idx]? = origPens[pos idx]?))

private theorem walkLand_rawValidAll (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (fuel : Nat)
    (chOrig : origPens.IsChain links)
    (hgOrig : ∀ d', geometry d' origPens)
    (hinv : LandInv origPens pos ps) :
    RawValidAll origPens (projRows (walkLand pos ps fuel)) := by
  induction fuel generalizing pos ps with
  | zero => intro row hrow; simp [walkLand, walkLandWith, projRows] at hrow
  | succ f ih =>
    intro row hrow
    simp only [walkLand, walkLandWith] at hrow
    cases hw : winnerLand 0 0 ps with
    | none =>
      rw [hw] at hrow
      cases ho : openRow 0 0 ps with
      | none => simp [ho, projRows] at hrow
      | some o =>
        simp [ho, projRows] at hrow
        subst row
        obtain ⟨h3, hodd, hle, hfp, hend, _, hseg, _⟩ := openRow_spec_u ps o ho
        simpa [rowAt, hfp, hend] using rawSegValid_of_penMap_seg_u chOrig hinv.pm hinv.startOv
          h3 hodd hle hseg
    | some w =>
      rw [hw] at hrow
      obtain ⟨h3, hodd, hn3, hfp, hev, hseg, a, f0, s0, t0, rest, r, k, t,
        ht_le, ht_eq, hat_w, hmin, hps_hd, hsega, hend, hci, hdrop_ps, hf_dir, hov_w, hbrk_w, hkle, hcut⟩ :=
        winnerLand_extract ps w hinv.ch hinv.hg hw
      simp only [projRows, List.map_cons, List.mem_cons] at hrow
      rcases hrow with rfl | htail_mem
      · simpa [rowAt, hfp, hev, hend] using rawSegValid_of_penMap_seg_u chOrig hinv.pm hinv.startOv
          h3 hodd (by omega) (hend ▸ hseg)
      · have hdrop_n : ps.drop w.size = f0 :: ps.drop (w.size + 1) := by
          have htl := congrArg List.tail hdrop_ps
          simp only [List.tail_drop, List.tail_cons] at htl
          rw [hdrop_ps, htl]
        have hch_f : (f0 :: ps.drop (w.size + 1)).IsChain links := hdrop_n ▸ hinv.ch.drop w.size
        have hg_f : ∀ d', geometry d' (f0 :: ps.drop (w.size + 1)) := fun d' q hq =>
          hinv.hg d' q (List.mem_of_mem_drop (hdrop_n.symm ▸ hq))
        have hcut_pm : (r = .noGap ∧ w.cut.extra ≤ k ∧ cutAtLand a.dir f0 (ps.drop (w.size + 1)) k = some w.cut) ∨
            (r ≠ .noGap ∧ w.cut = ⟨f0, 0⟩) := by
          rcases hcut with ⟨h1, h2, h3c, _⟩ | h2
          · exact Or.inl ⟨h1, h2, h3c⟩
          · exact Or.inr h2
        set res := reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
        set pos' := shift pos w.size w.cut.extra (k - w.cut.extra) res.2
        have hpm' : PenMapInv origPens pos' res.1 := by
          have := penMapInv_reduceB1_land hinv.pm hch_f hdrop_n hf_dir hn3 hkle hcut_pm
          simpa [res, pos', hend] using this
        have ⟨hch', hg'⟩ : res.1.IsChain links ∧ ∀ d', geometry d' res.1 := by
          rcases hcut with ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hch1, hg1⟩ | ⟨hne, hceq⟩
          · have hres_eq : res.1 = (edit1 (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1)))).1 := by
              simp [res, hend, reduceB1]
            rw [hres_eq]
            refine ⟨(edit1_good a.dir (k - w.cut.extra) _ hch1 (hg1 a.dir)).1, ?_⟩
            intro d'
            exact (edit1_good d' (k - w.cut.extra) _ hch1 (hg1 d')).2.1
          · have hne' : some r ≠ some .noGap := fun h => hne (Option.some.inj h)
            have hres_eq : res.1 = f0 :: ps.drop (w.size + 1) := by
              simp only [res, hend, reduceB1, ite_eq_right hne', hceq, Cut.apply, List.drop_zero]
            rw [hres_eq]
            exact ⟨hch_f, hg_f⟩
        have ⟨hstartOv', hraw_after_cut⟩ :
            RawStartOverlap origPens (pos w.size) ∧
            (∀ idx, 2 ≤ idx → w.size + w.cut.extra + idx < ps.length →
              pos (w.size + w.cut.extra + idx + 1) = pos (w.size + w.cut.extra + idx) + 1 ∧
              ps[w.size + w.cut.extra + idx]? = origPens[pos (w.size + w.cut.extra + idx)]?) := by
          rcases hinv.rawTail with hS0 |
              ⟨d, tip, u0, mid, s, cX, tail, aOrig, p2, p3, hj4, hjeven, hps_eq,
               hu_dir, hs_dir, hcX_dir, hs_stop, hs_not, hsk,
               hpos_j, horig_j, hsp_j, hraw_ne⟩
          · refine ⟨rawStartOverlap_of_three_raw_u hdrop_ps hov_w
                (hS0 w.size h3 (by omega))
                (hS0 (w.size + 1) (by omega) (by omega))
                (hS0 (w.size + 2) (by omega) (by omega)), ?_⟩
            intro idx hidx2 hlt
            exact hS0 (w.size + w.cut.extra + idx) (by omega) hlt
          · set j := mid.length + 2
            have hps_len : ps.length = j + 1 + tail.length := by rw [hps_eq]; simp [j]; omega
            have htk_j1 : ps.take (j + 1) = u0 :: (mid ++ [s, cX]) := by
              rw [hps_eq]
              have : j + 1 = (mid.length + 2) + 1 := rfl
              rw [this, List.take_succ_cons, List.take_append, List.take_of_length_le (by omega),
                  show mid.length + 2 - mid.length = 2 by omega]
              rfl
            have hno_win_j1 : winnerLand 0 0 (ps.take (j + 1)) = none := by
              rw [htk_j1]
              have hch_j1 : (u0 :: (mid ++ s :: cX :: [])).IsChain links := by
                rw [← htk_j1]; exact hinv.ch.take (j + 1)
              have hhg_j1 : ∀ d', geometry d' (u0 :: (mid ++ s :: cX :: [])) := fun d' q hq =>
                hinv.hg d' q (List.mem_of_mem_take (htk_j1.symm ▸ hq))
              exact rewrite_tail_no_winner_land d tip u0 mid s cX []
                hu_dir hs_dir hcX_dir hs_stop hs_not hsk (Or.inl rfl) hch_j1 hhg_j1
            have ht_gt_j1 : j + 1 < t := by
              by_contra hle_t
              have ht_le_j1 : t ≤ j + 1 := by omega
              have hpre_in : ps.take t ∈ (ps.take (j + 1)).inits := by
                rw [List.mem_inits]
                exact ⟨(ps.take (j + 1)).drop t, by
                  have h1 : ps.take t = (ps.take (j + 1)).take t := by
                    rw [List.take_take, Nat.min_eq_left ht_le_j1]
                  rw [h1]; exact List.take_append_drop t _⟩
              have hnone_t := List.findSome?_eq_none_iff.mp hno_win_j1 (ps.take t) hpre_in
              rw [hnone_t] at hat_w; contradiction
            have htri : w.size + 2 ≤ j - 1 ∨ w.size = j - 1 ∨ j + 1 ≤ w.size := by omega
            rcases htri with hlt_j | heq_j | hgt_j
            · have hov1 : RawStartOverlap origPens (pos w.size) :=
                rawStartOverlap_of_three_raw_u hdrop_ps hov_w
                  (hraw_ne w.size h3 (by omega) (by omega))
                  (hraw_ne (w.size + 1) (by omega) (by omega) (by omega))
                  (hraw_ne (w.size + 2) (by omega) (by omega) (by omega))
              have ha_eq_u0 : a = u0 := by rw [hps_eq] at hps_hd; simpa using hps_hd.symm
              have hmid_lt : w.size - 1 < mid.length := by dsimp [j] at hlt_j; omega
              have hu_flip : u0.dir = d.flip := by
                cases h1 : u0.dir <;> cases hd : d <;> simp_all [Dir.flip]
              obtain ⟨_, hmid_stop⟩ := mid_stops_at_tip_u (hps_eq ▸ hinv.ch) hu_dir hs_dir hsk
              have hdrop_mid : ps.drop w.size = mid.drop (w.size - 1) ++ s :: cX :: tail := by
                rw [hps_eq]
                have hw1 : w.size = (w.size - 1) + 1 := by omega
                conv_lhs => rw [hw1, List.drop_succ_cons]
                rw [List.drop_append_of_le_length (by omega)]
              have hf0_in_mid : f0 ∈ mid := by
                have hne : mid.drop (w.size - 1) ≠ [] := by
                  intro he; have := congrArg List.length he; simp at this; omega
                cases hmd : mid.drop (w.size - 1) with
                | nil => exact absurd hmd hne
                | cons y ys =>
                  rw [hmd, List.cons_append] at hdrop_mid
                  rw [hdrop_n] at hdrop_mid
                  have hy : y = f0 := (List.cons.inj hdrop_mid).1.symm
                  subst hy
                  have : y ∈ mid.drop (w.size - 1) := by rw [hmd]; simp
                  exact List.mem_of_mem_drop this
              have hf0_d : f0.dir = d := by
                have hfd := hf_dir
                rw [ha_eq_u0, hu_flip] at hfd
                cases h1 : f0.dir <;> cases hd : d <;> simp [Dir.flip, h1, hd] at hfd ⊢
              have hf0_stop : f0.stop.pivot.extreme = tip := hmid_stop f0 hf0_in_mid hf0_d
              have hr_ng : r = .noGap := by
                have hbrk_c := hbrk_w
                rw [ha_eq_u0] at hbrk_c
                unfold breakTieBase at hbrk_c
                cases hlast : (stdFeatureSeq u0.dir (featureSeq u0.dir (ps.take w.size))).getLast? with
                | none => rw [hlast] at hbrk_c; simp at hbrk_c
                | some l =>
                  rw [hlast] at hbrk_c
                  have hdrop_t : (ps.take t).drop w.size = f0 :: ((ps.drop (w.size + 1)).take k) := by
                    rw [List.drop_take]
                    have : t - w.size = k + 1 := by omega
                    rw [this, hdrop_n, List.take_succ_cons]
                  cases htk_k : (ps.drop (w.size + 1)).take k with
                  | nil => simp [hdrop_t, htk_k] at hbrk_c
                  | cons s1 r1 =>
                    cases r1 with
                    | nil => simp [hdrop_t, htk_k] at hbrk_c
                    | cons t1 r2 =>
                      rw [hdrop_t, htk_k] at hbrk_c
                      dsimp only at hbrk_c
                      by_cases hga : (f0.dir = u0.dir || s1.dir ≠ u0.dir || t1.dir = u0.dir ||
                          !decide (overlapsList f0.range [s1.range, t1.range])) = true
                      · rw [ite_eq_left hga] at hbrk_c; contradiction
                      rw [ite_eq_right hga] at hbrk_c
                      by_cases hgb : (!advances u0.dir (if u0.dir = .up then l.range.hi else l.range.lo) f0.start.pivot.extreme) = true
                      · rw [ite_eq_left hgb] at hbrk_c; contradiction
                      rw [ite_eq_right hgb] at hbrk_c
                      have hl_far : far u0.dir l.range = tip := by
                        apply stdFeatureSeq_far_eq_u u0.dir tip (ps.take w.size) l _ hlast
                        intro p hp prev
                        have hp_in_ps : p ∈ ps := List.mem_of_mem_take hp
                        have hp_d : p.dir = d := by
                          rw [hu_flip] at prev
                          cases h1 : p.dir <;> cases hd : d <;> simp [Dir.flip, h1, hd] at prev ⊢
                        have hp_mid : p ∈ mid := by
                          have htk_eq : ps.take w.size = u0 :: mid.take (w.size - 1) := by
                            rw [hps_eq]
                            have hw1 : w.size = (w.size - 1) + 1 := by omega
                            conv_lhs => rw [hw1, List.take_succ_cons]
                            rw [List.take_append_of_le_length (by omega)]
                          rw [htk_eq] at hp
                          rcases List.mem_cons.mp hp with rfl | hmem
                          · exact absurd rfl prev
                          · exact List.mem_of_mem_take hmem
                        exact ⟨hinv.hg u0.dir p hp_in_ps prev, hmid_stop p hp_mid hp_d⟩
                      have hf0_far : far u0.dir (elem f0 (ps.take w.size).length).range = tip :=
                        (hinv.hg u0.dir f0 (List.mem_of_mem_drop (hdrop_n.symm ▸ List.mem_cons_self)) (ha_eq_u0 ▸ hf_dir)).2.trans hf0_stop
                      have hngap : ¬ hasFeatureGap l (elem f0 (ps.take w.size).length) :=
                        no_gap_of_same_far_u u0.dir tip l _ hl_far hf0_far
                      rw [ite_eq_right hngap] at hbrk_c
                      exact observeTieBase_kind _ _ _ _ _ _ _ _ _ _ _ hbrk_c
              have hextra_ge : j - 1 - w.size ≤ w.cut.extra := by
                rcases hcut with ⟨_, _, hcut_ps, _⟩ | ⟨hne, _⟩
                · rw [ha_eq_u0] at hcut_ps
                  unfold cutAtLand at hcut_ps
                  set tailPre := mid.drop w.size
                  have htail_eq : ps.drop (w.size + 1) = tailPre ++ s :: cX :: tail := by
                    rw [hps_eq, List.drop_succ_cons, List.drop_append_of_le_length (by omega)]
                  have hlen_pre : tailPre.length = j - 2 - w.size := by
                    simp only [tailPre, List.length_drop, j]; omega
                  have htake_k : (ps.drop (w.size + 1)).take k =
                      tailPre ++ s :: (cX :: tail).take (k - (tailPre.length + 1)) := by
                    rw [htail_eq, List.take_append]
                    have hle1 : tailPre.length ≤ k := by omega
                    rw [List.take_of_length_le hle1]
                    have hsub1 : k - tailPre.length = (k - (tailPre.length + 1)) + 1 := by omega
                    rw [hsub1, List.take_succ_cons]
                  have hmark_ge : 1 + tailPre.length ≤
                      markTieBase u0.dir f0.start.pivot.extreme f0.stop.pivot.extreme f0.stop.pivot.extreme 1 0
                        ((ps.drop (w.size + 1)).take k) := by
                    rw [hu_flip, hf0_stop, htake_k]
                    exact markTieBase_reaches_s d tip f0.start.pivot.extreme 1 0 tailPre s _
                      (by omega) (fun p hp => hmid_stop p (List.mem_of_mem_drop hp))
                      hs_dir hs_not
                  generalize hmj : markTieBase u0.dir f0.start.pivot.extreme f0.stop.pivot.extreme
                      f0.stop.pivot.extreme 1 0 ((ps.drop (w.size + 1)).take k) = mj at hcut_ps hmark_ge
                  have hmj_pos : mj ≠ 0 := by omega
                  dsimp only at hcut_ps
                  rw [ite_eq_right hmj_pos] at hcut_ps
                  cases hget : (f0 :: ps.drop (w.size + 1))[mj]? with
                  | none => rw [hget] at hcut_ps; contradiction
                  | some p =>
                    rw [hget] at hcut_ps
                    dsimp only at hcut_ps
                    cases hsp : splice? f0 p with
                    | none => rw [hsp] at hcut_ps; contradiction
                    | some g =>
                      rw [hsp] at hcut_ps
                      have hcex : w.cut.extra = mj := congrArg Cut.extra (Option.some.inj hcut_ps).symm
                      omega
                · exact absurd hr_ng hne
              refine ⟨hov1, ?_⟩
              intro idx hidx2 hlt
              exact hraw_ne (w.size + w.cut.extra + idx) (by omega) hlt (by omega)
            · have hdrop_s : ps.drop (j - 1) = s :: cX :: tail := by
                rw [hps_eq]
                have : j - 1 = mid.length + 1 := by omega
                rw [this, List.drop_succ_cons, List.drop_append_of_le_length (le_refl _)]
                simp
              have hf0_eq_s : f0 = s := by
                rw [heq_j] at hdrop_ps; rw [hdrop_ps] at hdrop_s
                exact (List.cons.inj hdrop_s).1
              have hs0_eq_cX : s0 = cX := by
                rw [heq_j] at hdrop_ps; rw [hdrop_ps] at hdrop_s
                exact (List.cons.inj (List.cons.inj hdrop_s).2).1
              have hraw_s := hraw_ne (j - 1) (by omega) (by omega) (by omega)
              have hs_orig : origPens[pos (j - 1)]? = some s := by
                have hs_ps : ps[j - 1]? = some s := by
                  have : (ps.drop (j - 1))[0]? = some s := by rw [hdrop_s]; rfl
                  simpa [List.getElem?_drop] using this
                exact hraw_s.2.symm.trans hs_ps
              have hpos_j_eq : pos j = pos (j - 1) + 1 := by
                have := hraw_s.1
                rwa [show j - 1 + 1 = j by omega] at this
              have horig_drop_s : origPens.drop (pos (j - 1)) =
                  s :: aOrig :: p2 :: p3 :: origPens.drop (pos j + 3) := by
                obtain ⟨hlt_s, hget_s⟩ := List.getElem?_eq_some_iff.mp hs_orig
                rw [List.drop_eq_getElem_cons hlt_s, hget_s, ← hpos_j_eq, horig_j]
              have hov2 : RawStartOverlap origPens (pos w.size) := by
                rw [heq_j]
                refine ⟨s, aOrig, p2, p3 :: origPens.drop (pos j + 3), horig_drop_s, ?_⟩
                by_contra hno_ov
                have hch4 : ([s, aOrig, p2, p3]).IsChain links := by
                  have h1 : (origPens.drop (pos (j - 1))).take 4 = [s, aOrig, p2, p3] := by
                    rw [horig_drop_s]; rfl
                  rw [← h1]; exact (chOrig.drop (pos (j - 1))).take 4
                have hhg4 : ∀ d', geometry d' [s, aOrig, p2, p3] := by
                  intro d' q hq
                  have h1 : (origPens.drop (pos (j - 1))).take 4 = [s, aOrig, p2, p3] := by
                    rw [horig_drop_s]; rfl
                  rw [← h1] at hq
                  exact hgOrig d' q (List.mem_of_mem_drop (List.mem_of_mem_take hq))
                have hadv_cX : advances s.dir.flip s.start.pivot.extreme cX.stop.pivot.extreme = true :=
                  advances_of_no_overlap_sweep1 hch4 hhg4 hno_ov hsp_j
                have ha_dir_eq : a.dir = s.dir.flip := by
                  rw [hf0_eq_s] at hf_dir
                  cases h1 : a.dir <;> cases h2 : s.dir <;> simp [Dir.flip, h1, h2] at hf_dir ⊢
                have hdrop_t : (ps.take t).drop w.size = s :: cX :: ((ps.drop (w.size + 1)).take k).tail := by
                  rw [List.drop_take]
                  have : t - w.size = k + 1 := by omega
                  rw [this, hdrop_n, List.take_succ_cons, hf0_eq_s]
                  have htl_drop : ps.drop (w.size + 1) = cX :: t0 :: rest := by
                    have := congrArg List.tail hdrop_ps
                    simp only [List.tail_drop, List.tail_cons] at this
                    rw [hs0_eq_cX] at this; exact this
                  rw [htl_drop, show k = (k - 1) + 1 by omega, List.take_succ_cons]; rfl
                cases hrest_t : ((ps.drop (w.size + 1)).take k).tail with
                | nil =>
                  have hlen_t := congrArg List.length hdrop_t
                  rw [hrest_t] at hlen_t
                  simp only [List.length_drop, List.length_take, List.length_cons, List.length_nil] at hlen_t
                  omega
                | cons t1 rest1 =>
                  rw [hdrop_t, hrest_t] at hbrk_w
                  have hfalse := breakTieBase_first_advances_false hbrk_w
                  rw [ha_dir_eq, hadv_cX] at hfalse
                  contradiction
              refine ⟨hov2, ?_⟩
              intro idx hidx2 hlt
              exact hraw_ne (w.size + w.cut.extra + idx) (by omega) hlt (by omega)
            · refine ⟨rawStartOverlap_of_three_raw_u hdrop_ps hov_w
                  (hraw_ne w.size h3 (by omega) (by omega))
                  (hraw_ne (w.size + 1) (by omega) (by omega) (by omega))
                  (hraw_ne (w.size + 2) (by omega) (by omega) (by omega)), ?_⟩
              intro idx hidx2 hlt
              exact hraw_ne (w.size + w.cut.extra + idx) (by omega) hlt (by omega)
        have hpos'_0 : pos' 0 = pos w.size := by simp [pos', shift]
        have hrawTail' :
            (∀ idx, 3 ≤ idx → idx < res.1.length → pos' (idx + 1) = pos' idx + 1 ∧ res.1[idx]? = origPens[pos' idx]?) ∨
            (∃ (d : Dir) (tip : P) (u0 : Pen P) (mid : List (Pen P)) (s cX : Pen P) (tail : List (Pen P))
                (aOrig p2 p3 : Pen P),
              let j := mid.length + 2
              4 ≤ j ∧ j % 2 = 0 ∧
              res.1 = u0 :: (mid ++ s :: cX :: tail) ∧
              u0.dir ≠ d ∧ s.dir = d ∧ cX.dir ≠ d ∧
              s.stop.pivot = cX.start.pivot ∧
              advances d tip s.stop.pivot.extreme = false ∧
              skips d tip u0.stop.pivot.extreme mid ∧
              pos' (j + 1) = pos' j + 3 ∧
              origPens.drop (pos' j) = aOrig :: p2 :: p3 :: origPens.drop (pos' j + 3) ∧
              splice? aOrig p3 = some cX ∧
              (∀ idx, 3 ≤ idx → idx < res.1.length → idx ≠ j →
                pos' (idx + 1) = pos' idx + 1 ∧ res.1[idx]? = origPens[pos' idx]?)) := by
          rcases hcut with ⟨rfl, hcle, hcut_ps, _, mid', s', t', tail', happly_eq, hj2_eq,
              hmid'_even, hsk', hs'_not, hs'_dir, ht'_dir, hs'_stop, _, _⟩ | ⟨hne, hceq⟩
          · set j2 := k - w.cut.extra
            have hres_def : res = edit1 j2 (w.cut.apply (ps.drop (w.size + 1))) := by
              simp [res, hend, reduceB1, j2]
            have hpre_len : (w.cut.head :: mid' ++ [s']).length = j2 := by
              simp only [List.length_cons, List.length_append, List.length_nil]; omega
            have hxs1_split : w.cut.apply (ps.drop (w.size + 1)) =
                (w.cut.head :: mid' ++ [s']) ++ t' :: tail' := by
              simpa [List.cons_append, List.append_assoc] using happly_eq
            have hedit_eq : res = ((w.cut.head :: mid' ++ [s']) ++ (sweep1 t' tail').apply tail',
                (sweep1 t' tail').extra) := by
              rw [hres_def, hxs1_split, ← hpre_len]
              exact edit1_append (w.cut.head :: mid' ++ [s']) t' tail'
            have hxs1_get : ∀ idx, 1 ≤ idx →
                (w.cut.apply (ps.drop (w.size + 1)))[idx]? = ps[w.size + w.cut.extra + idx]? := by
              intro idx h1
              cases idx with
              | zero => omega
              | succ u =>
                simp only [Cut.apply, List.getElem?_cons_succ, List.getElem?_drop]
                congr 1; omega
            rcases sweep1_cases t' tail' with hsw0 | ⟨p2', p3', bs', cX', htail'_eq, _, hsp', hsw2⟩
            · left
              have hres1 : res.1 = w.cut.apply (ps.drop (w.size + 1)) := by
                rw [congrArg Prod.fst hedit_eq, hsw0]; simpa [Cut.apply] using hxs1_split.symm
              have hres2 : res.2 = 0 := by rw [congrArg Prod.snd hedit_eq, hsw0]
              intro idx hidx3 hlt
              have hlen_res : res.1.length + w.size + w.cut.extra = ps.length := by
                rw [hres1]; simp only [Cut.apply, List.length_cons, List.length_drop]
                have := (cutAtLand_bounds a.dir f0 (ps.drop (w.size + 1)) k w.cut hcut_ps).2.1
                simp [List.length_drop] at this; omega
              have hraw := hraw_after_cut idx (by omega) (by omega)
              have hpos_idx : pos' idx = pos (w.size + w.cut.extra + idx) := by
                dsimp only [pos', shift]; rw [hres2]; congr 1; split_ifs <;> omega
              have hpos_idx1 : pos' (idx + 1) = pos (w.size + w.cut.extra + idx + 1) := by
                dsimp only [pos', shift]; rw [hres2]; congr 1; split_ifs <;> omega
              rw [hpos_idx, hpos_idx1, hres1, hxs1_get idx (by omega)]
              exact hraw
            · have hres1 : res.1 = (w.cut.head :: mid' ++ [s']) ++ cX' :: bs' := by
                rw [congrArg Prod.fst hedit_eq, hsw2, htail'_eq]; rfl
              have hres2 : res.2 = 2 := by rw [congrArg Prod.snd hedit_eq, hsw2]
              have hres_len : res.1.length + w.size + w.cut.extra + 2 = ps.length := by
                have hed := edit1_len j2 (w.cut.apply (ps.drop (w.size + 1)))
                rw [← hres_def, hres2] at hed
                simp only [Cut.apply, List.length_cons, List.length_drop] at hed
                have := (cutAtLand_bounds a.dir f0 (ps.drop (w.size + 1)) k w.cut hcut_ps).2.1
                simp [List.length_drop] at this; omega
              have hidx_ne : ∀ idx, 3 ≤ idx → idx < res.1.length → idx ≠ j2 →
                  pos' (idx + 1) = pos' idx + 1 ∧ res.1[idx]? = origPens[pos' idx]? := by
                intro idx hidx3 hlt hne_j2
                by_cases hlt_j2 : idx < j2
                · have hidx_lt : idx < (w.cut.head :: mid' ++ [s']).length := by omega
                  have hres_get : res.1[idx]? = (w.cut.apply (ps.drop (w.size + 1)))[idx]? := by
                    rw [hres1, hxs1_split, List.getElem?_append_left hidx_lt, List.getElem?_append_left hidx_lt]
                  have hpos_i : pos' idx = pos (w.size + w.cut.extra + idx) := by
                    dsimp only [pos', shift]; congr 1; split_ifs <;> omega
                  have hpos_i1 : pos' (idx + 1) = pos (w.size + w.cut.extra + idx + 1) := by
                    dsimp only [pos', shift]; congr 1; split_ifs <;> omega
                  rw [hpos_i, hpos_i1, hres_get, hxs1_get idx (by omega)]
                  exact hraw_after_cut idx (by omega) (by omega)
                · have hgt_j2 : j2 < idx := by omega
                  have hres_get : res.1[idx]? = ps[w.size + w.cut.extra + (idx + 2)]? := by
                    rw [hres1, List.getElem?_append_right (by omega)]
                    rw [show idx - (w.cut.head :: mid' ++ [s']).length = (idx - j2 - 1) + 1 by omega,
                        List.getElem?_cons_succ]
                    have hxs1_idx : (w.cut.apply (ps.drop (w.size + 1)))[idx + 2]? = bs'[idx - j2 - 1]? := by
                      rw [hxs1_split, htail'_eq, List.getElem?_append_right (by omega)]
                      rw [show idx + 2 - (w.cut.head :: mid' ++ [s']).length = (idx - j2 - 1) + 3 by omega]
                      rfl
                    rw [← hxs1_idx, hxs1_get (idx + 2) (by omega)]
                  have hpos_i : pos' idx = pos (w.size + w.cut.extra + (idx + 2)) := by
                    dsimp only [pos', shift]; rw [hres2]; congr 1; split_ifs <;> omega
                  have hpos_i1 : pos' (idx + 1) = pos (w.size + w.cut.extra + (idx + 2) + 1) := by
                    dsimp only [pos', shift]; rw [hres2]; congr 1; split_ifs <;> omega
                  rw [hpos_i, hpos_i1, hres_get]
                  exact hraw_after_cut (idx + 2) (by omega) (by omega)
              by_cases hj2_ge4 : 4 ≤ j2
              · right
                have hres_s1 : res.1 = w.cut.head :: (mid' ++ s' :: cX' :: bs') := by
                  simpa [List.cons_append, List.append_assoc] using hres1
                have hhead_dir : w.cut.head.dir ≠ a.dir := by
                  have := (cutAtLand_bounds a.dir f0 (ps.drop (w.size + 1)) k w.cut hcut_ps).2.2.2
                  rwa [this]
                have hcX'_st : cX'.start = t'.start := (splice_ends hsp').1
                have hcX'_dir : cX'.dir ≠ a.dir := by
                  have : cX'.dir = t'.dir := by simp only [Pen.dir, hcX'_st]
                  rwa [this]
                have hps_drop_j2 : ps.drop (w.size + w.cut.extra + j2) = t' :: p2' :: p3' :: bs' := by
                  have h1 : (w.cut.apply (ps.drop (w.size + 1))).drop j2 = t' :: p2' :: p3' :: bs' := by
                    rw [hxs1_split, htail'_eq, ← hpre_len, List.drop_append_of_le_length (le_refl _)]
                    simp
                  have h2 : (w.cut.apply (ps.drop (w.size + 1))).drop j2 =
                      ps.drop (w.size + w.cut.extra + j2) := by
                    have hj1 : j2 = (j2 - 1) + 1 := by omega
                    simp only [Cut.apply]
                    conv_lhs => rw [hj1, List.drop_succ_cons]
                    rw [List.drop_drop, List.drop_drop]
                    congr 1; omega
                  rw [← h2, h1]
                have hlen_j2 : w.size + w.cut.extra + j2 + 3 ≤ ps.length := by
                  have := congrArg List.length hps_drop_j2
                  simp only [List.length_drop, List.length_cons] at this
                  omega
                obtain ⟨hpos3, horig3⟩ := drop_three_of_raw_u hps_drop_j2
                  (hraw_after_cut j2 (by omega) (by omega))
                  (hraw_after_cut (j2 + 1) (by omega) (by omega))
                  (hraw_after_cut (j2 + 2) (by omega) (by omega))
                have hpos'_j2 : pos' j2 = pos (w.size + w.cut.extra + j2) := by
                  dsimp only [pos', shift]; congr 1; split_ifs <;> omega
                have hpos'_j2_1 : pos' (j2 + 1) = pos (w.size + w.cut.extra + j2 + 3) := by
                  dsimp only [pos', shift]; rw [hres2]; congr 1; split_ifs <;> omega
                refine ⟨a.dir, f0.start.pivot.extreme, w.cut.head, mid', s', cX', bs', t', p2', p3',
                  by omega, by omega, hres_s1, hhead_dir, hs'_dir, hcX'_dir,
                  by rw [hcX'_st]; exact hs'_stop, hs'_not, hsk',
                  by rw [← hj2_eq, hpos'_j2, hpos'_j2_1]; exact hpos3,
                  by rw [← hj2_eq, hpos'_j2]; exact horig3,
                  hsp', fun idx h3i hlti hnei => hidx_ne idx h3i hlti (by omega)⟩
              · left
                have hj2_le2 : j2 ≤ 2 := by omega
                intro idx hidx3 hlt
                exact hidx_ne idx hidx3 hlt (by omega)
          · left
            have hne' : some r ≠ some .noGap := fun h => hne (Option.some.inj h)
            have hres1 : res.1 = ps.drop w.size := by
              rw [hdrop_n]; simp only [res, hend, reduceB1, ite_eq_right hne', hceq, Cut.apply, List.drop_zero]
            have hres2 : res.2 = 0 := by simp only [res, hend, reduceB1, ite_eq_right hne']
            have hce0 : w.cut.extra = 0 := by rw [hceq]
            intro idx hidx3 hlt
            have hlt_ps : w.size + idx < ps.length := by
              rw [hres1, List.length_drop] at hlt; omega
            have hraw := hraw_after_cut idx (by omega) (by rw [hce0]; omega)
            have hpos_i : pos' idx = pos (w.size + idx) := by
              dsimp only [pos', shift]; rw [hce0, hres2]; congr 1; split_ifs <;> omega
            have hpos_i1 : pos' (idx + 1) = pos (w.size + idx + 1) := by
              dsimp only [pos', shift]; rw [hce0, hres2]; congr 1; split_ifs <;> omega
            rw [hpos_i, hpos_i1, hres1, List.getElem?_drop]
            simpa [hce0] using hraw
        rw [hci, Option.getD_some] at htail_mem
        exact ih pos' res.1 ⟨hpm', hch', hg', Or.inr (by rwa [hpos'_0]), hrawTail'⟩ row htail_mem

/-- 定稿候选 `SegLand` 原始切片有效主定理（任意宇宙 `P : Type u`，含已确认段与未完成末段）：
在共端链、双向几何与合法起点下，`runSegLand pens start` 的每条输出段其覆盖原始笔切片均通过主干 `segmentOfPens`。 -/
theorem segLand_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (runSegLand pens start) := by
  unfold runSegLand traceSegLand
  set ps := pens.drop start
  have hpm0 : PenMapInv pens (start + ·) ps :=
    { step := fun u v huv _ => by omega
      bound := fun v hv => by simp [ps, List.length_drop] at hv; omega
      parity := fun v _ => by simp
      mapStart := fun i p hp q hq => by
        simp only [ps, List.getElem?_drop] at hp
        rw [hp] at hq; cases hq; rfl
      mapStop := fun i p hp q hq => by
        simp only [ps, List.getElem?_drop] at hp
        have h1 : start + (i + 1) - 1 = start + i := by omega
        rw [h1, hp] at hq; cases hq; rfl }
  have hinv0 : LandInv pens (start + ·) ps :=
    { pm := hpm0
      ch := ch.drop start
      hg := fun d' p hp => hg d' p (List.mem_of_mem_drop hp)
      startOv := Or.inl ⟨by simp [ps], by funext x; simp⟩
      rawTail := Or.inl fun idx _ _ => ⟨by omega, by simp [ps, List.getElem?_drop]⟩ }
  exact walkLand_rawValidAll pens (start + ·) ps ps.length ch hg hinv0

/-- 定稿候选 `SegLand` 原始切片有效（已确认段版，任意宇宙 `P : Type u`）。 -/
theorem segLand_rawValid (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValid pens (runSegLand pens start) :=
  rawValid_of_rawValidAll (segLand_rawValidAll pens start ch hg hstart)

/-! ## 四、第五步 `V12b`（`Type 0`）四项一般定理的直接推论 -/

section V12bCorollaries
variable {Q : Type} [LinearOrder Q]

theorem v12b_deterministic (pens : List (Pen Q)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    FM33.Step5.walkTieBase (start + ·) (pens.drop start) fuel = traceV12b pens start := by
  rw [← walkLand_eq_walkTieBase, ← traceSegLand_eq_v12b]
  exact segLand_deterministic pens start fuel hf

theorem v12b_wellformed (pens : List (Pen Q)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    let rs := traceV12b pens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ pens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  simpa only [traceSegLand_eq_v12b] using segLand_wellformed pens start ch hg hstart

theorem v12b_rawValidAll (pens : List (Pen Q)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (runV12b pens start) := by
  rw [← runSegLand_eq_v12b]
  exact segLand_rawValidAll pens start ch hg hstart

theorem v12b_rawValid (pens : List (Pen Q)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValid pens (runV12b pens start) :=
  rawValid_of_rawValidAll (v12b_rawValidAll pens start ch hg hstart)

theorem v12b_stable (pens : List (Pen Q)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceV12b (pens.take k) start) <+: confirmedRows (traceV12b pens start) := by
  rw [← traceSegLand_eq_v12b, ← traceSegLand_eq_v12b]
  exact segLand_stable pens k start ch hg

theorem v12b_stable_append (pens extra : List (Pen Q)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceV12b pens start) <+: confirmedRows (traceV12b (pens ++ extra) start) := by
  rw [← traceSegLand_eq_v12b, ← traceSegLand_eq_v12b]
  exact segLand_stable_append pens extra start ch hg

end V12bCorollaries

end FM33.SegLand

import ChanExplore.Step5Variants
import ChanExplore.D3RawValid
import ChanExplore.D3Stable

namespace FM33.SegMin

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33 (elem fits links geometry near far liftL rightTurn single_step)
open FM33.Absorb (Cut Row Win sizes openRow splice? confirmedRows pen_sep chain_first_le dir_next other_dir)
open FM33.Absorb.B (sweep edit reduceB shift rowAt splice_ends step_good
  sweep_good edit_good segmentOfPens_endedBy open_emptyB)
open FM33.Combo.Variants (sweep1 edit1 reduceB1)
open FM33.Combo.WellFormed (PosInvBase PosInv)
open FM33.ComboGate (PenMapInv)
open FM33.Step4 (rawSlice RawSegValid RawValid RawValidAll RawStartOverlap
  segmentOfPens_spec segmentOfPens_raw_of_parts rawValid_of_rawValidAll)
open FM33.Step4.D3 (sweep1_bound sweep1_even sweep1_start sweep1_stop_pivot
  sweep1_cases sweep1_good edit1_len edit1_even edit1_good edit1_append)
open FM33.Step5 (observeTieL breakTieL markTieL cutAtTieL atTimeTieL winnerTieL walkTieL
  traceV12a runV12a traceV12aSweep runV12aSweep)
open FM33.Table2474 (SegRow projRows)

variable {P : Type _} [LinearOrder P]

/-!
# 最小改动候选 `SegMin` 及其四项核心性质定理

`SegMin` 以 D3 为底，仅将项 12（第一种情况突破笔起价与转折点 `tip` 并列时允许确认）恢复为主干现行行为，
即基于当前合并中心远端 `L` 的 `V12a`（`FM33.Step5.traceV12a`）。
核心结构现象：在共端链与双向几何前提下，第一种情况确认前不可能跳过任何突破 `L` 的反向笔，
因此 `mid` 恒为空、确认笔在新段工作笔列中的下标恒为 `2`、下标 `≥ 3` 永远保持未约化的原始单笔。
由此，不仅 `SegMin`（单次 `sweep1`），连递归 `sweep` 对照变体（`traceV12aSweep`）也同时获得单态 `RawValidAll`
与无须复杂尾列引理的一般延拓稳定定理。
-/

/-- 最小改动候选 `SegMin` 的工作轨迹主入口（与 `V12a` 逐定义相同）。 -/
abbrev walkSegMin := @walkTieL P _ reduceB1

def traceSegMin (pens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceV12a pens start

def runSegMin (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceSegMin pens start)

theorem traceSegMin_eq_v12a (pens : List (Pen P)) (start : Nat) :
    traceSegMin pens start = traceV12a pens start := rfl

/-! ## 一、第一种情况的闭式扫描 `scanTieL` 与 `tieIdx` -/

def scanTieL (d : Dir) (tip : P) : P → List (Pen P) → Option SegTermKind
  | _, [] => none
  | L, p :: ps =>
    let e := p.stop.pivot.extreme
    if advances d tip e then none
    else if p.dir ≠ d then
      if advances d.flip L e then some .noGap
      else scanTieL d tip e ps
    else scanTieL d tip L ps

def tieIdx (d : Dir) (tip L : P) (i : Nat) : List (Pen P) → Option Nat
  | [] => none
  | p :: ps =>
    let e := p.stop.pivot.extreme
    if advances d tip e then none
    else if p.dir ≠ d then
      if advances d.flip L e then some i
      else tieIdx d tip e (i + 1) ps
    else tieIdx d tip L (i + 1) ps

theorem tieIdx_spec (d : Dir) (tip L : P) (i : Nat) (xs : List (Pen P)) :
    (tieIdx d tip L i xs).map (fun _ => SegTermKind.noGap) = scanTieL d tip L xs := by
  induction xs generalizing L i with
  | nil => rfl
  | cons p ps ih =>
    simp only [tieIdx, scanTieL]
    split_ifs <;> simp [ih]

theorem tieIdx_append (d : Dir) (tip L : P) (i k : Nat) (xs ys : List (Pen P))
    (h : tieIdx d tip L i xs = some k) :
    tieIdx d tip L i (xs ++ ys) = some k := by
  induction xs generalizing L i with
  | nil => simp [tieIdx] at h
  | cons p ps ih =>
    simp only [tieIdx, List.cons_append] at h ⊢
    by_cases h1 : advances d tip p.stop.pivot.extreme = true
    · rw [ite_eq_left h1] at h; contradiction
    rw [ite_eq_right h1] at h ⊢
    by_cases h2 : p.dir ≠ d
    · rw [ite_eq_left h2] at h ⊢
      by_cases h3 : advances d.flip L p.stop.pivot.extreme = true
      · rw [ite_eq_left h3] at h ⊢; exact h
      · rw [ite_eq_right h3] at h ⊢; exact ih _ _ h
    · rw [ite_eq_right h2] at h ⊢; exact ih _ _ h

theorem tieIdx_lower (d : Dir) (tip L : P) (i k : Nat) (xs : List (Pen P))
    (h : tieIdx d tip L i xs = some k) : i ≤ k := by
  induction xs generalizing L i with
  | nil => simp [tieIdx] at h
  | cons p ps ih =>
    simp only [tieIdx] at h
    by_cases h1 : advances d tip p.stop.pivot.extreme = true
    · rw [ite_eq_left h1] at h; contradiction
    rw [ite_eq_right h1] at h
    by_cases h2 : p.dir ≠ d
    · rw [ite_eq_left h2] at h
      by_cases h3 : advances d.flip L p.stop.pivot.extreme = true
      · rw [ite_eq_left h3] at h; cases h; exact le_rfl
      · rw [ite_eq_right h3] at h; exact Nat.le_trans (Nat.le_succ _) (ih _ _ h)
    · rw [ite_eq_right h2] at h; exact Nat.le_trans (Nat.le_succ _) (ih _ _ h)

theorem tieIdx_last (d : Dir) (tip L : P) (i : Nat) (ys : List (Pen P)) (p : Pen P) (k : Nat)
    (hnone : tieIdx d tip L i ys = none)
    (hsome : tieIdx d tip L i (ys ++ [p]) = some k) :
    k = i + ys.length := by
  induction ys generalizing L i with
  | nil =>
    simp only [List.nil_append, tieIdx, List.length_nil, Nat.add_zero] at hsome ⊢
    by_cases h1 : advances d tip p.stop.pivot.extreme = true
    · rw [ite_eq_left h1] at hsome; contradiction
    rw [ite_eq_right h1] at hsome
    by_cases h2 : p.dir ≠ d
    · rw [ite_eq_left h2] at hsome
      by_cases h3 : advances d.flip L p.stop.pivot.extreme = true
      · rw [ite_eq_left h3] at hsome; exact (Option.some.inj hsome).symm
      · rw [ite_eq_right h3] at hsome; simp at hsome
    · rw [ite_eq_right h2] at hsome; simp at hsome
  | cons q qs ih =>
    simp only [tieIdx] at hnone
    simp only [List.cons_append, tieIdx] at hsome
    by_cases h1 : advances d tip q.stop.pivot.extreme = true
    · rw [ite_eq_left h1] at hsome; contradiction
    rw [ite_eq_right h1] at hnone hsome
    by_cases h2 : q.dir ≠ d
    · rw [ite_eq_left h2] at hnone hsome
      by_cases h3 : advances d.flip L q.stop.pivot.extreme = true
      · rw [ite_eq_left h3] at hnone; contradiction
      · rw [ite_eq_right h3] at hnone hsome
        have := ih _ (i + 1) hnone hsome; simp only [List.length_cons]; omega
    · rw [ite_eq_right h2] at hnone hsome
      have := ih _ (i + 1) hnone hsome; simp only [List.length_cons]; omega

private theorem liftL_eq_of_not_adv (d : Dir) (L e : P)
    (h : advances d.flip L e = false) :
    liftL d L e = e := by
  cases d <;> simp [advances, Dir.flip, liftL] at h ⊢ <;> grind

private theorem observeTieL_aux (d : Dir) (tip base : P) (xs : List (Pen P)) (a : Pen P)
    (cap : advances d tip a.stop.pivot.extreme = false)
    (hc : (a :: xs).IsChain links) (hg : geometry d xs)
    (L : P) (m : FeatureElem P)
    (hn : near d m.range = tip) (hf : far d m.range = L)
    (i : Nat) (v : List (FeatureElem P)) (c : Bool) :
    observeTieL d .noGap tip base i [m] v false c xs = scanTieL d tip L xs := by
  induction xs generalizing a L m i v c with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨link, chain⟩ := List.isChain_cons_cons.mp hc
    have cp : advances d tip p.start.pivot.extreme = false := by
      rwa [← (show a.stop.pivot = p.start.pivot from link)]
    have gs : geometry d ps := fun q hq => hg q (List.mem_cons_of_mem _ hq)
    by_cases abort : advances d tip p.stop.pivot.extreme = true
    · simp [observeTieL, scanTieL, abort]
    have cab := Bool.eq_false_iff.mpr abort
    specialize ih p cab chain gs
    by_cases rev : p.dir ≠ d
    · have hfit := hg p (by simp) rev
      have hcap_e : advances d (near d m.range) (near d (elem p i).range) = false := by
        simpa [elem, hn, hfit.1] using cp
      have ⟨on, off⟩ := single_step d m (elem p i) hcap_e
      have hnear_e : near d (elem p i).range = p.start.pivot.extreme := hfit.1
      have hfar_e : far d (elem p i).range = p.stop.pivot.extreme := hfit.2
      rw [hn, hf, hnear_e, hfar_e] at on
      by_cases rt : rightTurn d (pushFeature d (elem p i) [m]) = true
      · have crit := on.mp rt
        have rt' := rt
        unfold rightTurn elem at rt'
        cases hu : (pushFeature d (elem p i) [m]).reverse with
        | nil => unfold elem at hu; simp [hu] at rt'
        | cons x rest =>
          unfold elem at hu
          cases rest with
          | nil => simp [hu] at rt'
          | cons y ys =>
            simp [hu] at rt'
            simp [observeTieL, scanTieL, cab, rev, hu, rt', crit.2]
      · have neg := Bool.eq_false_iff.mpr rt
        obtain ⟨n, hu, ht, he⟩ := off neg
        have hnot : ¬ (p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) :=
          mt on.mpr rt
        have hu_rev : (pushFeature d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ [m]).reverse = [n] := by
          unfold elem at hu; simp [hu]
        by_cases hbr : advances d.flip L p.stop.pivot.extreme = true
        · have htie : p.start.pivot.extreme = tip := by
            by_contra hne; exact hnot ⟨hne, hbr⟩
          simp [observeTieL, scanTieL, cab, rev, hu_rev, hf, htie, hbr]
        · have hbrF := Bool.eq_false_iff.mpr hbr
          have hlift : far d n.range = p.stop.pivot.extreme := by
            rw [he, hf, hfar_e, liftL_eq_of_not_adv d L _ hbrF]
          have hnear_n : near d n.range = tip := by rw [ht, hn]
          have recur := ih p.stop.pivot.extreme n hnear_n hlift (i + 1) v (c || recentFeatureTurn d.flip v)
          unfold elem at hu
          simp [observeTieL, scanTieL, cab, rev, hu, hf, hbrF, recur]
    · have eq := not_not.mp rev
      have recur := ih L m hn hf (i + 1)
      simp [observeTieL, scanTieL, cab, eq, recur]

/-- `observeTieL` 第一种情况闭式定理（对标 `FM33.T2`）。 -/
theorem observeTieL_noGap_eq_scanTieL (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d) :
    observeTieL d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanTieL d f.start.pivot.extreme f.stop.pivot.extreme xs := by
  obtain ⟨hn, hf⟩ := hg f (by simp) hr
  have cap : advances d f.start.pivot.extreme f.stop.pivot.extreme = false := by
    rw [← hn, ← hf]
    cases d <;> simp [near, far, advances, f.range.ordered]
  exact observeTieL_aux d _ _ xs f cap hc (fun p h => hg p (List.mem_cons_of_mem _ h))
    _ _ hn hf i [] false

private theorem ite_eq_val {α : Type _} {c : Prop} [Decidable c] {a b x : α}
    (h : (if c then a else b) = x) : a = x ∨ b = x := by
  by_cases hc : c <;> simp [hc] at h <;> simp [h]

theorem observeTieL_kind (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs : List (Pen P)) (r : SegTermKind)
    (h : observeTieL d kind tip base i u v ft st xs = some r) : r = kind := by
  induction xs generalizing i u v ft st with
  | nil => simp [observeTieL] at h
  | cons p ps ih =>
    unfold observeTieL at h
    dsimp only at h
    by_cases h1 : (kind = .noGap && advances d tip p.stop.pivot.extreme) = true
    · rw [ite_eq_left h1] at h; contradiction
    rw [ite_eq_right h1] at h
    cases kind with
    | noGap =>
      dsimp only at h
      rcases ite_eq_val h with h2 | h2
      · exact (Option.some.inj h2).symm
      · exact ih _ _ _ _ _ h2
    | secondFractal =>
      dsimp only at h
      rcases ite_eq_val h with h2 | h2
      · exact (Option.some.inj h2).symm
      · rcases ite_eq_val h2 with h3 | h3
        · contradiction
        · exact ih _ _ _ _ _ h3

private theorem short_obsTieL_none (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (ch : (f :: xs).IsChain links) (hr : f.dir ≠ d) (hlen : xs.length ≤ 1) :
    observeTieL d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs = none := by
  cases xs with
  | nil => rfl
  | cons s rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      have hs_dir : s.dir = d := other_dir (dir_next (List.isChain_cons_cons.mp ch).1) hr
      simp [observeTieL, hs_dir]

/-! ## 二、黄金结构定理 `locate_tieL`：`mid` 恒空，确认笔下标恒为 `k - extra = 2` -/

theorem markTieL_take_eq (d : Dir) (L : P) (i last k : Nat) (xs : List (Pen P)) :
    markTieL d L i last ((xs.take k).take k) = markTieL d L i last (xs.take k) := by
  simp [List.take_take]

theorem cutAtTieL_take_eq (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : Cut P)
    (h : cutAtTieL d f (xs.take k) k = some c) :
    cutAtTieL d f xs k = some c := by
  unfold cutAtTieL at h ⊢
  simp only [List.take_take, Nat.min_self] at h
  set j := markTieL d f.stop.pivot.extreme 1 0 (xs.take k)
  by_cases hj : j = 0
  · rw [ite_eq_left hj] at h ⊢; exact h
  · rw [ite_eq_right hj] at h ⊢
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at h ⊢
    obtain ⟨p, hp, hrest⟩ := h
    obtain ⟨g, hg, hc⟩ := hrest
    have hp' : (f :: xs)[j]? = some p := by
      cases hj' : j with
      | zero => exact absurd hj' hj
      | succ j' =>
        rw [hj'] at hp
        simp only [List.getElem?_cons_succ] at hp ⊢
        simp only [List.getElem?_take] at hp
        split at hp
        · exact hp
        · contradiction
    exact ⟨p, hp', g, hg, hc⟩

private theorem markTieL_bound (d : Dir) (L : P) (i last : Nat) (xs : List (Pen P))
    (hle : last < i) :
    markTieL d L i last xs < i + xs.length := by
  induction xs generalizing L i last with
  | nil => simpa [markTieL] using hle
  | cons p ps ih =>
    simp only [markTieL, List.length_cons]
    split_ifs
    · omega
    · have := ih p.stop.pivot.extreme (i + 1) i (by omega); omega
    · have := ih L (i + 1) last (by omega); omega
    · have := ih L (i + 1) last (by omega); omega

theorem cutAtTieL_bounds (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : Cut P)
    (h : cutAtTieL d f xs k = some c) :
    c.extra ≤ k ∧ c.extra ≤ xs.length ∧ c.head.start = f.start ∧ c.head.dir = f.dir := by
  unfold cutAtTieL at h
  set j := markTieL d f.stop.pivot.extreme 1 0 (xs.take k)
  by_cases hj : j = 0
  · rw [ite_eq_left hj] at h; cases h; exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, rfl⟩
  · rw [ite_eq_right hj] at h
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at h
    obtain ⟨p, _, g, hg, hc⟩ := h
    cases hc
    have hlt : j < 1 + (xs.take k).length := markTieL_bound d f.stop.pivot.extreme 1 0 (xs.take k) (by omega)
    have hlen : (xs.take k).length = min k xs.length := List.length_take
    have hst := (splice_ends hg).1
    exact ⟨by dsimp only; omega, by dsimp only; omega, hst, by simp [Pen.dir, hst]⟩

private theorem locate_tieL_aux (d : Dir) (tip : P) (b : Pen P) (xs : List (Pen P))
    (i last k : Nat) (hi : 1 ≤ i)
    (hch : (b :: xs).IsChain links) (hb : b.dir ≠ d) (_hle : last < i)
    (ht : tieIdx d tip b.stop.pivot.extreme i xs = some k) :
    ∃ (preL : List (Pen P)) (b' s' t' : Pen P) (tail : List (Pen P)),
      b :: xs = preL ++ b' :: s' :: t' :: tail ∧
      k = i + preL.length + 1 ∧
      preL.length % 2 = 0 ∧
      markTieL d b.stop.pivot.extreme i last ((b :: xs).tail.take (k - (i - 1))) =
        (if preL = [] then last else i - 1 + preL.length) ∧
      b'.dir ≠ d ∧ s'.dir = d ∧ t'.dir ≠ d ∧
      advances d.flip b'.stop.pivot.extreme t'.stop.pivot.extreme = true ∧
      advances d tip s'.stop.pivot.extreme = false ∧
      advances d tip t'.stop.pivot.extreme = false := by
  match xs with
  | [] => simp [tieIdx] at ht
  | [s] =>
    have hs : s.dir = d := other_dir (dir_next (List.isChain_cons_cons.mp hch).1) hb
    simp only [tieIdx] at ht
    by_cases h1 : advances d tip s.stop.pivot.extreme = true
    · rw [ite_eq_left h1] at ht; contradiction
    · rw [ite_eq_right h1, ite_eq_right (not_not.mpr hs)] at ht; simp at ht
  | s :: t :: rest =>
    obtain ⟨hbs, hst_ch⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨hst, hrest_ch⟩ := List.isChain_cons_cons.mp hst_ch
    have hs : s.dir = d := other_dir (dir_next hbs) hb
    have ht_dir : t.dir ≠ d := by rw [← hs]; exact (dir_next hst).symm
    simp only [tieIdx] at ht
    by_cases habs : advances d tip s.stop.pivot.extreme = true
    · rw [ite_eq_left habs] at ht; contradiction
    rw [ite_eq_right habs, ite_eq_right (not_not.mpr hs)] at ht
    by_cases habt : advances d tip t.stop.pivot.extreme = true
    · rw [ite_eq_left habt] at ht; contradiction
    rw [ite_eq_right habt, ite_eq_left ht_dir] at ht
    by_cases hbr : advances d.flip b.stop.pivot.extreme t.stop.pivot.extreme = true
    · rw [ite_eq_left hbr] at ht
      cases ht
      refine ⟨[], b, s, t, rest, rfl, by simp, by simp, ?_,
        hb, hs, ht_dir, hbr, Bool.eq_false_iff.mpr habs, Bool.eq_false_iff.mpr habt⟩
      have hsub : i + 1 - (i - 1) = 2 := by omega
      simp only [List.tail_cons, hsub, List.take_succ_cons, List.take_zero, ite_true]
      simp [markTieL, hs, ht_dir, hbr]
    · rw [ite_eq_right hbr] at ht
      have hbrF := Bool.eq_false_iff.mpr hbr
      have hinc : advances d b.stop.pivot.extreme t.stop.pivot.extreme = true ∨
          t.stop.pivot.extreme = b.stop.pivot.extreme := by
        cases d <;> simp [advances, Dir.flip] at hbrF ⊢ <;> grind
      obtain ⟨preL, b', s', t', tail, heq, hk, heven, hmark, hb', hs', ht', hbr', hs_not, ht_not⟩ :=
        locate_tieL_aux d tip t rest (i + 2) (i + 1) k (by omega) hrest_ch ht_dir (by omega) ht
      refine ⟨b :: s :: preL, b', s', t', tail, ?_, ?_, ?_, ?_, hb', hs', ht', hbr', hs_not, ht_not⟩
      · simpa [List.cons_append] using congrArg (fun l => b :: s :: l) heq
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · have hne : b :: s :: preL ≠ [] := List.cons_ne_nil _ _
        rw [ite_eq_right hne]
        have hk_ge : i + 2 ≤ k := tieIdx_lower d tip t.stop.pivot.extreme (i + 2) k rest ht
        have hsub : k - (i - 1) = (k - (i + 1)) + 2 := by omega
        simp only [List.tail_cons, hsub, List.take_succ_cons]
        simp only [markTieL, not_not.mpr hs, ite_false, ite_true, eq_true ht_dir, hbrF, Bool.false_eq_true, eq_true hinc]
        have hmark' : markTieL d t.stop.pivot.extreme (i + 2) (i + 1) (rest.take (k - (i + 1))) =
            if preL = [] then i + 1 else i + 1 + preL.length := by
          simpa [List.tail_cons, show i + 2 - 1 = i + 1 by omega] using hmark
        rw [hmark']
        cases preL with
        | nil => simp only [ite_true, List.length_cons, List.length_nil]; omega
        | cons x xs' => simp only [List.cons_ne_nil, ite_false, List.length_cons]; omega

/-- `SegMin` 黄金定位定理：只要 `tieIdx = some k`，确认笔紧跟在最后一次首笔并入之后（`mid = []`），
因此 `cutAtTieL` 恒存在且 `k - c.extra = 2`。 -/
theorem locate_tieL (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (hch : (f :: xs).IsChain links) (hf : f.dir ≠ d)
    (ht : tieIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ (preL : List (Pen P)) (b' s' t' : Pen P) (tail : List (Pen P)) (c : Cut P),
      f :: xs = preL ++ b' :: s' :: t' :: tail ∧
      k = preL.length + 2 ∧
      preL.length % 2 = 0 ∧
      cutAtTieL d f xs k = some c ∧
      c.extra = preL.length ∧
      c.head.start = f.start ∧
      c.head.stop.pivot = b'.stop.pivot ∧
      c.apply xs = c.head :: s' :: t' :: tail ∧
      b'.dir ≠ d ∧ s'.dir = d ∧ t'.dir ≠ d ∧
      advances d.flip b'.stop.pivot.extreme t'.stop.pivot.extreme = true ∧
      advances d f.start.pivot.extreme s'.stop.pivot.extreme = false ∧
      advances d f.start.pivot.extreme t'.stop.pivot.extreme = false := by
  obtain ⟨preL, b', s', t', tail, heq, hk, heven, hmark, hb', hs', ht', hbr', hs_not, ht_not⟩ :=
    locate_tieL_aux d f.start.pivot.extreme f xs 1 0 k (le_refl 1) hch hf (by omega) ht
  have hmark' : markTieL d f.stop.pivot.extreme 1 0 (xs.take k) = preL.length := by
    simp only [List.tail_cons, Nat.sub_self, Nat.sub_zero] at hmark
    rw [hmark]
    cases preL <;> simp
  have hdrop : xs.drop preL.length = s' :: t' :: tail := by
    have h1 := congrArg (List.drop (preL.length + 1)) heq
    have h2 : (f :: xs).drop (preL.length + 1) = xs.drop preL.length := rfl
    rw [h2] at h1
    rw [h1, List.drop_append]
    simp [show preL.length + 1 - preL.length = 1 by omega]
  cases preL with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    refine ⟨[], f, s', t', tail, ⟨f, 0⟩, rfl, by omega, by simp, ?_, rfl, rfl, rfl,
      by simp [Cut.apply], hf, hs', ht', hbr', hs_not, ht_not⟩
    unfold cutAtTieL
    simp only [hmark', List.length_nil, ite_true, Pure.pure]
  | cons p0 preTail =>
    have hne_len : (p0 :: preTail).length ≠ 0 := by simp
    have hf_eq : f = p0 := by
      have := congrArg List.head? heq
      simpa using this
    subst hf_eq
    have hget : (f :: xs)[(f :: preTail).length]? = some b' := by
      rw [heq, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    have hch_pre : ((f :: preTail) ++ b' :: s' :: t' :: tail).IsChain links := heq ▸ hch
    obtain ⟨hb_kind, hb_sep⟩ := pen_sep b'
    have hsep : f.start.pivot.first + 3 ≤ b'.stop.pivot.first := by
      have h1 : (f :: (preTail ++ b' :: s' :: t' :: tail)).IsChain links := hch_pre
      have hmem : b' ∈ preTail ++ b' :: s' :: t' :: tail := by simp
      have hle_b := chain_first_le h1 b' hmem
      omega
    have hkind : f.start.pivot.kind ≠ b'.stop.pivot.kind := by
      have hk1 : f.start.pivot.kind = b'.start.pivot.kind := by
        cases h1 : f.start.pivot.kind <;> cases h2 : b'.start.pivot.kind <;> cases d <;>
          simp_all [Pen.dir]
      rw [hk1]
      exact hb_kind
    have hsp : splice? f b' = some ⟨f.start, ⟨b'.stop.pivot, some f.start.pivot, by simpa using And.intro hkind hsep⟩, rfl⟩ := by
      unfold splice?
      rw [dite_eq_left ⟨hkind, hsep⟩]
    set g : Pen P := ⟨f.start, ⟨b'.stop.pivot, some f.start.pivot, by simpa using And.intro hkind hsep⟩, rfl⟩
    refine ⟨f :: preTail, b', s', t', tail, ⟨g, (f :: preTail).length⟩, heq, by omega, heven,
      ?_, rfl, rfl, rfl, ?_, hb', hs', ht', hbr', hs_not, ht_not⟩
    · unfold cutAtTieL
      simp only [hmark', ite_eq_right hne_len, hget, hsp, Bind.bind, Option.bind, Pure.pure]
    · simp only [Cut.apply, hdrop]

theorem cutAtTieL_apply_good (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : Cut P)
    (hch : (f :: xs).IsChain links) (hg : ∀ d', geometry d' (f :: xs)) (hf : f.dir ≠ d)
    (ht : tieIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k)
    (hc : cutAtTieL d f xs k = some c) :
    (c.apply xs).IsChain links ∧ (∀ d', geometry d' (c.apply xs)) := by
  obtain ⟨preL, b', s', t', tail, c', heq, hk_loc, _, hc', _, hst, hstop, happly, hb', _, _, _, _, _⟩ :=
    locate_tieL d f xs k hch hf ht
  rw [hc] at hc'; cases hc'
  rw [happly]
  have htail_ch : (b' :: s' :: t' :: tail).IsChain links :=
    (List.isChain_append.mp (heq ▸ hch)).2.1
  have htail_hg : ∀ d', geometry d' (b' :: s' :: t' :: tail) := fun d' q hq =>
    hg d' q (heq.symm ▸ List.mem_append_right _ hq)
  constructor
  · obtain ⟨hbs, hst_tail⟩ := List.isChain_cons_cons.mp htail_ch
    exact List.isChain_cons_cons.mpr ⟨by change c.head.stop.pivot = s'.start.pivot; rw [hstop]; exact hbs, hst_tail⟩
  · intro d' q hq rev
    rcases List.mem_cons.mp hq with rfl | hmem
    · have hc_dir : c.head.dir = f.dir := by simp [Pen.dir, hst]
      have hd'_eq : d' = d := by
        cases h1 : d' <;> cases h2 : d <;> cases h3 : f.dir <;> simp_all
      subst d'
      have hfit_f : fits d f := hg d f (by simp) hf
      have hnot_adv : advances d f.start.pivot.extreme b'.stop.pivot.extreme = false := by
        cases preL with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, _⟩ := heq
          obtain ⟨hn, hfa⟩ := hfit_f
          rw [← hn, ← hfa]; cases d <;> simp [near, far, advances, f.range.ordered]
        | cons p0 pt =>
          by_contra htrue
          have hadv : advances d f.start.pivot.extreme b'.stop.pivot.extreme = true := by
            cases h : advances d f.start.pivot.extreme b'.stop.pivot.extreme <;> simp_all
          have hb'_in_xs : b' ∈ xs.take (k - 1) := by
            have h1 : xs = pt ++ b' :: s' :: t' :: tail := by
              have := congrArg List.tail heq; simpa using this
            have hsub : k - 1 = pt.length + 2 := by simp at hk_loc; omega
            rw [h1, hsub, List.take_append, List.take_of_length_le (by omega)]
            simp
          have hno_abort : ∀ (L0 : P) (i0 : Nat) (ys : List (Pen P)),
              tieIdx d f.start.pivot.extreme L0 i0 ys = some k →
              ∀ p ∈ ys.take (k - i0), advances d f.start.pivot.extreme p.stop.pivot.extreme = false := by
            intro L0 i0 ys hty
            induction ys generalizing L0 i0 with
            | nil => simp
            | cons y ys' ih =>
              simp only [tieIdx] at hty
              by_cases ha : advances d f.start.pivot.extreme y.stop.pivot.extreme = true
              · rw [ite_eq_left ha] at hty; contradiction
              rw [ite_eq_right ha] at hty
              intro p hp
              by_cases hki : k ≤ i0
              · simp [show k - i0 = 0 by omega] at hp
              · have hsub : k - i0 = (k - (i0 + 1)) + 1 := by omega
                rw [hsub, List.take_succ_cons, List.mem_cons] at hp
                rcases hp with rfl | hp'
                · exact Bool.eq_false_iff.mpr ha
                · by_cases hrev : y.dir ≠ d
                  · rw [ite_eq_left hrev] at hty
                    by_cases hbr0 : advances d.flip L0 y.stop.pivot.extreme = true
                    · rw [ite_eq_left hbr0] at hty; cases hty; omega
                    · rw [ite_eq_right hbr0] at hty; exact ih _ (i0 + 1) hty p hp'
                  · rw [ite_eq_right hrev] at hty; exact ih _ (i0 + 1) hty p hp'
          exact absurd hadv (by rw [hno_abort _ 1 xs ht b' hb'_in_xs]; decide)
      cases hd : d <;> simp only [fits, near, far, Pen.range, hst, hstop, hd, ite_true, ite_false,
        advances, reduceCtorEq] at hnot_adv ⊢ <;> grind
    · exact htail_hg d' q (List.mem_cons_of_mem _ hmem) rev

private theorem cutAtTieL_exists_of_tieIdx (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (hch : (f :: xs).IsChain links) (hf : f.dir ≠ d)
    (ht : tieIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ c, cutAtTieL d f xs k = some c := by
  obtain ⟨_, _, _, _, _, c, _, _, _, hc, _⟩ := locate_tieL d f xs k hch hf ht
  exact ⟨c, hc⟩

/-! ## 三、赢家解析引理 `atTimeTieL_props` 与 `winnerTieL_props` -/

private theorem atTimeTieL_none_of_short (i carry : Nat) (ps : List (Pen P))
    (hlen : ps.length ≤ 5) :
    atTimeTieL i carry ps = none := by
  unfold atTimeTieL
  cases ps with
  | nil => rfl
  | cons a rest =>
    simp only [List.head?_cons, Bind.bind, Option.bind, Pure.pure]
    apply List.findSome?_eq_none_iff.mpr
    intro n hn
    simp only [sizes, List.mem_map, List.mem_range] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    have hdrop_len : ((a :: rest).drop (3 + 2 * m)).length ≤ 2 := by
      simp only [List.length_drop, List.length_cons] at hlen ⊢; omega
    have hbrk : breakTieL a.dir ((a :: rest).take (3 + 2 * m)) ((a :: rest).drop (3 + 2 * m)) = none := by
      unfold breakTieL
      cases h1 : (stdFeatureSeq a.dir (featureSeq a.dir ((a :: rest).take (3 + 2 * m)))).getLast? with
      | none => rfl
      | some l =>
        cases h2 : (a :: rest).drop (3 + 2 * m) with
        | nil => rfl
        | cons f r1 =>
          cases r1 with
          | nil => rfl
          | cons s r2 =>
            cases r2 with
            | nil => rfl
            | cons t r3 =>
              rw [h2] at hdrop_len; simp at hdrop_len
    simp [hbrk]

theorem winnerTieL_none_of_short (i carry : Nat) (ps : List (Pen P))
    (hlen : ps.length ≤ 5) :
    winnerTieL i carry ps = none := by
  unfold winnerTieL
  apply List.findSome?_eq_none_iff.mpr
  intro pre hpre
  obtain ⟨z, hz⟩ := (List.mem_inits _ _).mp hpre
  have hle : pre.length ≤ 5 := by
    have := congrArg List.length hz; simp at this; omega
  exact atTimeTieL_none_of_short i carry pre hle

/-- 通用赢家性质提取（无链/几何前提的纯结构部分）。 -/
private theorem winnerTieL_base_props (ps : List (Pen P)) (w : Win P)
    (hw : winnerTieL 0 0 ps = some w) :
    ∃ (a f s0 t0 : Pen P) (rest : List (Pen P)) (r : SegTermKind) (k : Nat),
      ps.head? = some a ∧
      3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
      w.row.seg.endedBy = some r ∧
      w.row.endVertex = w.size ∧
      w.row.confirmIdx = some k ∧
      segmentOfPens 0 (some r) (ps.take w.size) = some w.row.seg ∧
      ps.drop w.size = f :: s0 :: t0 :: rest ∧
      f.dir ≠ a.dir ∧ s0.dir = a.dir ∧ t0.dir ≠ a.dir ∧
      overlapsList f.range [s0.range, t0.range] ∧
      2 ≤ k ∧ w.size + k < ps.length ∧
      w.cut.extra ≤ k ∧ w.cut.extra ≤ (ps.drop (w.size + 1)).length ∧
      w.cut.head.start = f.start ∧ w.cut.head.dir = f.dir ∧
      ((r = .noGap ∧ cutAtTieL a.dir f (ps.drop (w.size + 1)) k = some w.cut) ∨
       (r ≠ .noGap ∧ w.cut = ⟨f, 0⟩)) := by
  obtain ⟨t, ht_le, hat, _⟩ := (FM33.Stable.inits_clock ps (atTimeTieL 0 0) w).mp hw
  set pre := ps.take t
  have hpre_len : pre.length = t := List.length_take_of_le ht_le
  unfold atTimeTieL at hat
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
  obtain ⟨a, hhead_pre, hfind⟩ := hat
  obtain ⟨n, hn_mem, hcand⟩ := List.exists_of_findSome?_eq_some hfind
  simp only [sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, hm_lt, rfl⟩ := hn_mem
  set n := 3 + 2 * m
  simp only [Option.bind_eq_some_iff] at hcand
  obtain ⟨r, hbrk, seg, hseg, f, hafter_h, hcut_all⟩ := hcand
  set after := pre.drop n
  set k := after.length - 1
  have ⟨c, hcut, hw_eq⟩ : ∃ c,
      (if r = .noGap then cutAtTieL a.dir f after.tail k else some ⟨f, 0⟩) = some c ∧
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
  have hbrk_copy := hbrk
  unfold breakTieL at hbrk_copy
  cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir (pre.take n))).getLast? with
  | none => simp [hlast] at hbrk_copy
  | some l =>
    rw [hlast] at hbrk_copy
    cases hafter_eq : after with
    | nil => simp [hafter_eq] at hbrk_copy
    | cons f' r1 =>
      rw [hafter_eq] at hafter_h; cases hafter_h
      cases r1 with
      | nil => simp [hafter_eq] at hbrk_copy
      | cons s0 r2 =>
        cases r2 with
        | nil => simp [hafter_eq] at hbrk_copy
        | cons t0 r3 =>
          rw [hafter_eq] at hbrk_copy
          dsimp only at hbrk_copy
          by_cases hg1 : (f.dir = a.dir || s0.dir ≠ a.dir || t0.dir = a.dir ||
              !decide (overlapsList f.range [s0.range, t0.range])) = true
          · rw [ite_eq_left hg1] at hbrk_copy; contradiction
          rw [ite_eq_right hg1] at hbrk_copy
          have hf_dir : f.dir ≠ a.dir := by intro h; apply hg1; simp [h]
          have hs0_dir : s0.dir = a.dir := by by_contra h; apply hg1; simp [h]
          have ht0_dir : t0.dir ≠ a.dir := by intro h; apply hg1; simp [h]
          have hov : overlapsList f.range [s0.range, t0.range] := by
            by_contra h; exact hg1 (by simp only [decide_eq_false h, Bool.not_false, Bool.or_true])
          have hafter_len : after.length = t - n := by simp [after, List.length_drop, hpre_len]
          have hnt3 : n + 3 ≤ t := by
            have : after.length = r3.length + 3 := by simp [hafter_eq]
            omega
          have hhead_ps : ps.head? = some a := by
            cases hps : ps with
            | nil => simp [pre, hps] at hhead_pre
            | cons x xs' =>
              simp only [pre, hps] at hhead_pre
              have ht_pos : 0 < t := by omega
              rw [show t = (t - 1) + 1 by omega, List.take_succ_cons] at hhead_pre
              exact hhead_pre
          have hchunk_eq : pre.take n = ps.take n := by
            simp [pre, List.take_take, show min n t = n by omega]
          have hseg_ps : segmentOfPens 0 (some r) (ps.take n) = some seg := by
            rwa [← hchunk_eq]
          have hdrop_ps : ps.drop n = f :: s0 :: t0 :: (r3 ++ ps.drop t) := by
            have h1 : ps.drop n = after ++ ps.drop t := by
              have hsp := List.take_append_drop t ps
              have h2 := congrArg (List.drop n) hsp
              have h3 : (ps.take t ++ ps.drop t).drop n = (ps.take t).drop n ++ ps.drop t :=
                List.drop_append_of_le_length (show n ≤ (ps.take t).length by rw [hpre_len]; omega)
              rw [h3] at h2; exact h2.symm
            rw [h1, hafter_eq]; rfl
          have htail_eq : after.tail = (ps.drop (n + 1)).take k := by
            have h1 : after.tail = (ps.take t).drop (n + 1) := by simp [after, pre, List.tail_drop]
            rw [h1, List.drop_take]; congr 1; omega
          have hseg_end : seg.endedBy = some r := segmentOfPens_endedBy 0 (some r) _ seg hseg_ps
          have hn_def : n = 3 + 2 * m := rfl
          have hk_def : k = after.length - 1 := rfl
          by_cases hrng : r = .noGap
          · subst hrng
            rw [ite_eq_left rfl] at hcut
            have hcut_ps : cutAtTieL a.dir f (ps.drop (n + 1)) k = some c :=
              cutAtTieL_take_eq a.dir f (ps.drop (n + 1)) k c (htail_eq ▸ hcut)
            obtain ⟨hcle1, hcle2, hst, hdir⟩ := cutAtTieL_bounds a.dir f (ps.drop (n + 1)) k c hcut_ps
            refine ⟨a, f, s0, t0, r3 ++ ps.drop t, .noGap, k, hhead_ps, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
              hseg_end, by simp, rfl, hseg_ps, hdrop_ps, hf_dir, hs0_dir, ht0_dir, hov,
              by omega, by dsimp only; omega, hcle1, hcle2, hst, hdir, Or.inl ⟨rfl, hcut_ps⟩⟩
          · rw [ite_eq_right hrng] at hcut
            cases hcut
            refine ⟨a, f, s0, t0, r3 ++ ps.drop t, r, k, hhead_ps, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
              hseg_end, by simp, rfl, hseg_ps, hdrop_ps, hf_dir, hs0_dir, ht0_dir, hov,
              by omega, by dsimp only; omega, Nat.zero_le _, Nat.zero_le _, rfl, rfl, Or.inr ⟨hrng, rfl⟩⟩

/-- 在共端链与双向几何下，若 `winnerTieL 0 0 ps = some w` 且为 `.noGap`，精确提取 `locate_tieL` 信息（含 `k - w.cut.extra = 2`）。 -/
private theorem winnerTieL_locate_props (ps : List (Pen P)) (w : Win P)
    (ch : ps.IsChain links) (hg : ∀ d', geometry d' ps)
    (hw : winnerTieL 0 0 ps = some w) :
    ∃ (a f s0 t0 : Pen P) (rest : List (Pen P)) (r : SegTermKind) (k : Nat),
      ps.head? = some a ∧
      3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
      w.row.seg.endedBy = some r ∧
      w.row.endVertex = w.size ∧
      w.row.confirmIdx = some k ∧
      segmentOfPens 0 (some r) (ps.take w.size) = some w.row.seg ∧
      ps.drop w.size = f :: s0 :: t0 :: rest ∧
      f.dir ≠ a.dir ∧ s0.dir = a.dir ∧ t0.dir ≠ a.dir ∧
      overlapsList f.range [s0.range, t0.range] ∧
      ((r = .noGap ∧
        ∃ (b' s' t' : Pen P) (tail : List (Pen P)),
          w.cut.extra % 2 = 0 ∧
          k = w.cut.extra + 2 ∧
          cutAtTieL a.dir f (ps.drop (w.size + 1)) k = some w.cut ∧
          w.cut.apply (ps.drop (w.size + 1)) = w.cut.head :: s' :: t' :: tail ∧
          w.cut.head.start = f.start ∧
          w.cut.head.stop.pivot = b'.stop.pivot ∧
          (w.cut.apply (ps.drop (w.size + 1))).IsChain links ∧
          (∀ d', geometry d' (w.cut.apply (ps.drop (w.size + 1)))) ∧
          (ps.drop w.size)[w.cut.extra]? = some b') ∨
       (r ≠ .noGap ∧ w.cut = ⟨f, 0⟩)) := by
  obtain ⟨t, ht_le, hat, hmin⟩ := (FM33.Stable.inits_clock ps (atTimeTieL 0 0) w).mp hw
  set pre := ps.take t
  have hpre_len : pre.length = t := List.length_take_of_le ht_le
  unfold atTimeTieL at hat
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
  obtain ⟨a, hhead_pre, hfind⟩ := hat
  obtain ⟨n, hn_mem, hcand⟩ := List.exists_of_findSome?_eq_some hfind
  simp only [sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, hm_lt, rfl⟩ := hn_mem
  set n := 3 + 2 * m
  simp only [Option.bind_eq_some_iff] at hcand
  obtain ⟨r, hbrk, seg, hseg, f, hafter_h, hcut_all⟩ := hcand
  set after := pre.drop n
  set k := after.length - 1
  have ⟨c, hcut, hw_eq⟩ : ∃ c,
      (if r = .noGap then cutAtTieL a.dir f after.tail k else some ⟨f, 0⟩) = some c ∧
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
  have hbrk_copy := hbrk
  unfold breakTieL at hbrk_copy
  cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir (pre.take n))).getLast? with
  | none => simp [hlast] at hbrk_copy
  | some l =>
    rw [hlast] at hbrk_copy
    cases hafter_eq : after with
    | nil => simp [hafter_eq] at hbrk_copy
    | cons f' r1 =>
      rw [hafter_eq] at hafter_h; cases hafter_h
      cases r1 with
      | nil => simp [hafter_eq] at hbrk_copy
      | cons s0 r2 =>
        cases r2 with
        | nil => simp [hafter_eq] at hbrk_copy
        | cons t0 r3 =>
          rw [hafter_eq] at hbrk_copy
          dsimp only at hbrk_copy
          by_cases hg1 : (f.dir = a.dir || s0.dir ≠ a.dir || t0.dir = a.dir ||
              !decide (overlapsList f.range [s0.range, t0.range])) = true
          · rw [ite_eq_left hg1] at hbrk_copy; contradiction
          rw [ite_eq_right hg1] at hbrk_copy
          by_cases hg2 : (!advances a.dir (if a.dir = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
          · rw [ite_eq_left hg2] at hbrk_copy; contradiction
          rw [ite_eq_right hg2] at hbrk_copy
          have hf_dir : f.dir ≠ a.dir := by intro h; apply hg1; simp [h]
          have hs0_dir : s0.dir = a.dir := by by_contra h; apply hg1; simp [h]
          have ht0_dir : t0.dir ≠ a.dir := by intro h; apply hg1; simp [h]
          have hov : overlapsList f.range [s0.range, t0.range] := by
            by_contra h; exact hg1 (by simp only [decide_eq_false h, Bool.not_false, Bool.or_true])
          have hkind_eq := observeTieL_kind _ _ _ _ _ _ _ _ _ _ _ hbrk_copy
          have hafter_len : after.length = t - n := by simp [after, List.length_drop, hpre_len]
          have hnt3 : n + 3 ≤ t := by
            have : after.length = r3.length + 3 := by simp [hafter_eq]
            omega
          have hhead_ps : ps.head? = some a := by
            cases hps : ps with
            | nil => simp [pre, hps] at hhead_pre
            | cons x xs' =>
              simp only [pre, hps] at hhead_pre
              have ht_pos : 0 < t := by omega
              rw [show t = (t - 1) + 1 by omega, List.take_succ_cons] at hhead_pre
              exact hhead_pre
          have hchunk_eq : pre.take n = ps.take n := by
            simp [pre, List.take_take, show min n t = n by omega]
          have hseg_ps : segmentOfPens 0 (some r) (ps.take n) = some seg := by rwa [← hchunk_eq]
          have hseg_end : seg.endedBy = some r := segmentOfPens_endedBy 0 (some r) _ seg hseg_ps
          have hdrop_ps : ps.drop n = f :: s0 :: t0 :: (r3 ++ ps.drop t) := by
            have h1 : ps.drop n = after ++ ps.drop t := by
              have hsp := List.take_append_drop t ps
              have h2 := congrArg (List.drop n) hsp
              have h3 : (ps.take t ++ ps.drop t).drop n = (ps.take t).drop n ++ ps.drop t :=
                List.drop_append_of_le_length (show n ≤ (ps.take t).length by rw [hpre_len]; omega)
              rw [h3] at h2; exact h2.symm
            rw [h1, hafter_eq]; rfl
          have htail_eq : after.tail = (ps.drop (n + 1)).take k := by
            have h1 : after.tail = (ps.take t).drop (n + 1) := by simp [after, pre, List.tail_drop]
            rw [h1, List.drop_take]; congr 1; omega
          have hdrop_n1 : ps.drop n = f :: ps.drop (n + 1) := by
            have htl := congrArg List.tail hdrop_ps
            simp only [List.tail_drop, List.tail_cons] at htl
            rw [hdrop_ps, htl]
          have ch_full : (f :: ps.drop (n + 1)).IsChain links := hdrop_n1 ▸ ch.drop n
          have hg_full : ∀ d', geometry d' (f :: ps.drop (n + 1)) := fun d' q hq =>
            hg d' q (List.mem_of_mem_drop (hdrop_n1.symm ▸ hq))
          have hn_def : n = 3 + 2 * m := rfl
          refine ⟨a, f, s0, t0, r3 ++ ps.drop t, r, k, hhead_ps, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
            hseg_end, by simp, rfl, hseg_ps, hdrop_ps, hf_dir, hs0_dir, ht0_dir, hov, ?_⟩
          by_cases hrng : r = .noGap
          · left
            subst hrng
            rw [ite_eq_left rfl] at hcut
            have hmode_ng : (if hasFeatureGap l (elem f (pre.take n).length) then SegTermKind.secondFractal else .noGap) = .noGap :=
              hkind_eq.symm
            rw [hmode_ng] at hbrk_copy
            have htail_ne : after.tail ≠ [] := by simp [hafter_eq]
            set ys' := after.tail.dropLast
            set plast := after.tail.getLast htail_ne
            have hys_eq : after.tail = ys' ++ [plast] := (List.dropLast_append_getLast htail_ne).symm
            have hys_len : ys'.length + 1 = k := by
              have h1 := congrArg List.length hys_eq
              simp [hafter_eq, k] at h1 ⊢; omega
            have ch_after : (f :: (ys' ++ [plast])).IsChain links := by
              rw [← hys_eq, htail_eq]
              have : (f :: ps.drop (n + 1)).take (k + 1) = f :: (ps.drop (n + 1)).take k := rfl
              exact this ▸ ch_full.take (k + 1)
            have hg_after : ∀ d', geometry d' (f :: (ys' ++ [plast])) := by
              intro d' q hq
              rw [← hys_eq, htail_eq] at hq
              rcases List.mem_cons.mp hq with rfl | hmem
              · exact hg_full d' q (by simp)
              · exact hg_full d' q (List.mem_cons_of_mem _ (List.mem_of_mem_take hmem))
            have hnewHit : observeTieL a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                ((pre.take n).length + 1) [elem f (pre.take n).length] [] false false (ys' ++ [plast]) = some .noGap := by
              have : ys' ++ [plast] = s0 :: t0 :: r3 := by simpa [hafter_eq] using hys_eq.symm
              rw [this]; exact hbrk_copy
            have hold : observeTieL a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                ((pre.take n).length + 1) [elem f (pre.take n).length] [] false false ys' = none := by
              by_cases hshort : ys'.length ≤ 1
              · exact short_obsTieL_none a.dir f ys' _ _
                  ((List.isChain_append.mp (show ((f :: ys') ++ [plast]).IsChain links from ch_after)).1)
                  hf_dir hshort
              · cases hobs : observeTieL a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                    ((pre.take n).length + 1) [elem f (pre.take n).length] [] false false ys' with
                | none => rfl
                | some r' =>
                  exfalso
                  have hr' := observeTieL_kind _ _ _ _ _ _ _ _ _ _ _ hobs
                  subst hr'
                  cases hys' : ys' with
                  | nil => simp [hys'] at hshort
                  | cons s' ys1 =>
                    cases ys1 with
                    | nil => simp [hys'] at hshort
                    | cons u' rest' =>
                      have hsu : s' = s0 ∧ u' = t0 := by
                        have h1 : (s' :: u' :: rest') ++ [plast] = s0 :: t0 :: r3 := by
                          rw [← hys', ← hys_eq, hafter_eq]; rfl
                        simp at h1; exact ⟨h1.1, h1.2.1⟩
                      obtain ⟨rfl, rfl⟩ := hsu
                      set pre' := ps.take (t - 1)
                      have hprev_none : atTimeTieL 0 0 pre' = none := hmin (t - 1) (by omega)
                      have hpre'_len : pre'.length = t - 1 := List.length_take_of_le (by omega)
                      have ht_ge4 : n + 4 ≤ t := by omega
                      have hpre'_head : pre'.head? = some a := by
                        have h1 : pre' = pre.take (t - 1) := by simp [pre', pre, List.take_take]
                        rw [h1]
                        cases hp0 : pre with
                        | nil => simp [hp0] at hhead_pre
                        | cons x xs0 =>
                          rw [hp0] at hhead_pre; cases hhead_pre
                          rw [show t - 1 = (t - 2) + 1 by omega, List.take_succ_cons]; rfl
                      have hpre'_chunk : pre'.take n = pre.take n := by
                        simp [pre', pre, List.take_take, show min n (t - 1) = n by omega, show min n t = n by omega]
                      have hpre'_drop : pre'.drop n = f :: ys' := by
                        have h1 : pre' = pre.take (t - 1) := by simp [pre', pre, List.take_take]
                        rw [h1, List.drop_take]
                        have h2 : after = f :: (ys' ++ [plast]) := by
                          have := congrArg (f :: ·) hys_eq; simpa [hafter_eq] using this
                        have hsub : t - 1 - n = ys'.length + 1 := by omega
                        change after.take (t - 1 - n) = f :: ys'
                        rw [h2, hsub, List.take_succ_cons, List.take_append_of_le_length (le_refl _), List.take_length]
                      have hbrk' : breakTieL a.dir (pre.take n) (f :: ys') = some .noGap := by
                        unfold breakTieL
                        rw [hlast, hys']
                        dsimp only
                        rw [ite_eq_right hg1, ite_eq_right hg2, hmode_ng]
                        simpa [hys'] using hobs
                      have hn_in' : n ∈ sizes pre'.length := by
                        simp only [sizes, List.mem_map, List.mem_range]
                        exact ⟨m, by rw [hpre'_len]; omega, rfl⟩
                      have ch_ys' : (f :: ys').IsChain links :=
                        (List.isChain_append.mp (show ((f :: ys') ++ [plast]).IsChain links from ch_after)).1
                      have hscan' : scanTieL a.dir f.start.pivot.extreme f.stop.pivot.extreme ys' = some .noGap := by
                        have hsub : f :: ys' <+: f :: (ys' ++ [plast]) := ⟨[plast], rfl⟩
                        rw [← observeTieL_noGap_eq_scanTieL a.dir f ys' ((pre.take n).length + 1) (pre.take n).length
                          ch_ys' (fun q hq => hg_after a.dir q (hsub.mem hq)) hf_dir]
                        exact hobs
                      rw [← tieIdx_spec a.dir _ _ 1] at hscan'
                      obtain ⟨k', hk', _⟩ := Option.map_eq_some_iff.mp hscan'
                      -- 注意 ys'.length = t - 1 - n - 1，cutAtTieL 在 ys' 上也存在（因 k' ≤ ys'.length）
                      have hk'_le : k' ≤ ys'.length := by
                        have hlt : k' - 1 < ys'.length := by
                          -- 从 locate_tieL 得 preL.length + 2 = k' 且 ys'.length ≥ preL.length + 2
                          obtain ⟨preL', b0, s0', t0', tail0, _, heq0, hk0, _⟩ :=
                            locate_tieL a.dir f ys' k' ch_ys' hf_dir hk'
                          have := congrArg List.length heq0; simp at this; omega
                        omega
                      obtain ⟨c0, hc0⟩ : ∃ c0, cutAtTieL a.dir f ys' ys'.length = some c0 := by
                        obtain ⟨preL', b0, s0', t0', tail0, c0, heq0, hk0, _, hc0, _⟩ :=
                          locate_tieL a.dir f ys' k' ch_ys' hf_dir hk'
                        -- markTieL 在 k' 处已经停下，所以 take ys'.length 和 take k' 结果一致！
                        have hmark_eq : markTieL a.dir f.stop.pivot.extreme 1 0 (ys'.take ys'.length) =
                            markTieL a.dir f.stop.pivot.extreme 1 0 (ys'.take k') := by
                          have hmark_app : ∀ (L0 : P) (i0 last0 : Nat) (as bs : List (Pen P)),
                              (∃ p0, tieIdx a.dir f.start.pivot.extreme L0 i0 as = some p0) →
                              markTieL a.dir L0 i0 last0 (as ++ bs) = markTieL a.dir L0 i0 last0 as := by
                            intro L0 i0 last0 as bs ⟨p0, hty⟩
                            induction as generalizing L0 i0 last0 with
                            | nil => simp [tieIdx] at hty
                            | cons q qs ih =>
                              simp only [tieIdx] at hty
                              simp only [List.cons_append, markTieL]
                              by_cases ha : advances a.dir f.start.pivot.extreme q.stop.pivot.extreme = true
                              · rw [ite_eq_left ha] at hty; contradiction
                              rw [ite_eq_right ha] at hty
                              by_cases hrev : q.dir ≠ a.dir
                              · simp only [eq_true hrev, ite_true] at hty ⊢
                                by_cases hbr0 : advances a.dir.flip L0 q.stop.pivot.extreme = true
                                · simp only [hbr0, ite_true]
                                · have hbr0F := Bool.eq_false_iff.mpr hbr0
                                  simp only [hbr0F, Bool.false_eq_true, ite_false] at hty ⊢
                                  have hinc0 : advances a.dir L0 q.stop.pivot.extreme = true ∨ q.stop.pivot.extreme = L0 := by
                                    cases hd : a.dir <;> simp only [hd, advances, Dir.flip, ite_true, ite_false, reduceCtorEq] at hbr0F ⊢ <;> grind
                                  simp only [eq_true hinc0, ite_true]
                                  exact ih _ _ _ hty
                              · simp only [eq_false hrev, ite_false] at hty ⊢
                                exact ih _ _ _ hty
                          have hsplit : ys'.take k' ++ ys'.drop k' = ys' := List.take_append_drop k' ys'
                          have htake_ty : ∀ (L0 : P) (i0 : Nat) (zs : List (Pen P)),
                              tieIdx a.dir f.start.pivot.extreme L0 i0 zs = some k' →
                              tieIdx a.dir f.start.pivot.extreme L0 i0 (zs.take (k' - i0 + 1)) = some k' := by
                            intro L0 i0 zs htz
                            induction zs generalizing L0 i0 with
                            | nil => simp [tieIdx] at htz
                            | cons z zs' ih =>
                              simp only [tieIdx] at htz
                              by_cases ha : advances a.dir f.start.pivot.extreme z.stop.pivot.extreme = true
                              · rw [ite_eq_left ha] at htz; contradiction
                              rw [ite_eq_right ha] at htz
                              rw [List.take_succ_cons, tieIdx, ite_eq_right ha]
                              by_cases hrev : z.dir ≠ a.dir
                              · rw [ite_eq_left hrev] at htz ⊢
                                by_cases hbr0 : advances a.dir.flip L0 z.stop.pivot.extreme = true
                                · rw [ite_eq_left hbr0] at htz ⊢; exact htz
                                · rw [ite_eq_right hbr0] at htz ⊢
                                  have hge2 := tieIdx_lower _ _ _ _ _ _ htz
                                  have hidx_eq : k' - i0 = k' - (i0 + 1) + 1 := by omega
                                  rw [hidx_eq]; exact ih _ _ htz
                              · rw [ite_eq_right hrev] at htz ⊢
                                have hge2 := tieIdx_lower _ _ _ _ _ _ htz
                                have hidx_eq : k' - i0 = k' - (i0 + 1) + 1 := by omega
                                rw [hidx_eq]; exact ih _ _ htz
                          have hge1 := tieIdx_lower _ _ _ _ _ _ hk'
                          have hty_tk : ∃ p0, tieIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 (ys'.take k') = some p0 :=
                            ⟨k', by simpa [show k' - 1 + 1 = k' by omega] using htake_ty _ 1 ys' hk'⟩
                          conv_lhs => rw [List.take_length, ← hsplit]
                          exact hmark_app f.stop.pivot.extreme 1 0 (ys'.take k') (ys'.drop k') hty_tk
                        refine ⟨c0, ?_⟩
                        unfold cutAtTieL at hc0 ⊢
                        rwa [hmark_eq]
                      unfold atTimeTieL at hprev_none
                      simp only [Bind.bind, Option.bind, Pure.pure, hpre'_head] at hprev_none
                      have hfn := List.findSome?_eq_none_iff.mp hprev_none n hn_in'
                      simp only [hpre'_chunk, hpre'_drop, hbrk', hseg, List.head?_cons, List.tail_cons,
                        List.length_cons, Nat.add_sub_cancel, ite_true, hc0] at hfn
                      contradiction
            have htie_after : tieIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 after.tail = some k := by
              rw [hys_eq, ← hys_len]
              have sub : f :: ys' <+: f :: (ys' ++ [plast]) := ⟨[plast], rfl⟩
              have hold' := hold
              have hnew' := hnewHit
              rw [observeTieL_noGap_eq_scanTieL a.dir f ys' _ _
                  ((List.isChain_append.mp (show ((f :: ys') ++ [plast]).IsChain links from ch_after)).1)
                  (fun q h => hg_after a.dir q (sub.mem h)) hf_dir, ← tieIdx_spec a.dir _ _ 1] at hold'
              rw [observeTieL_noGap_eq_scanTieL a.dir f _ _ _ ch_after (hg_after a.dir) hf_dir,
                  ← tieIdx_spec a.dir _ _ 1] at hnew'
              obtain ⟨k0, hk0, _⟩ := Option.map_eq_some_iff.mp hnew'
              have hlast_k := tieIdx_last a.dir _ _ 1 ys' plast k0 (Option.map_eq_none_iff.mp hold') hk0
              simpa [show k0 = ys'.length + 1 by omega] using hk0
            have htie_ps : tieIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 (ps.drop (n + 1)) = some k := by
              have hsp : after.tail ++ (ps.drop (n + 1)).drop k = ps.drop (n + 1) := by
                rw [htail_eq, List.take_append_drop]
              rw [← hsp]; exact tieIdx_append a.dir _ _ 1 k _ _ htie_after
            have hcut_ps : cutAtTieL a.dir f (ps.drop (n + 1)) k = some c :=
              cutAtTieL_take_eq a.dir f (ps.drop (n + 1)) k c (htail_eq ▸ hcut)
            obtain ⟨preL, b', s', t', tail', c', heq_loc, hk_loc, heven_loc, hc_loc, hex_loc,
              hst_loc, hstop_loc, happly_loc, _⟩ :=
              locate_tieL a.dir f (ps.drop (n + 1)) k ch_full hf_dir htie_ps
            rw [hcut_ps] at hc_loc; cases hc_loc
            obtain ⟨hch_app, hhg_app⟩ :=
              cutAtTieL_apply_good a.dir f (ps.drop (n + 1)) k c ch_full hg_full hf_dir htie_ps hcut_ps
            have hget_b' : (ps.drop n)[c.extra]? = some b' := by
              rw [hdrop_n1, heq_loc, hex_loc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
            exact ⟨rfl, b', s', t', tail', by dsimp only; omega, by dsimp only; omega, hcut_ps, happly_loc, hst_loc,
              hstop_loc, hch_app, hhg_app, hget_b'⟩
          · right
            rw [ite_eq_right hrng] at hcut
            cases hcut
            exact ⟨hrng, rfl⟩

/-! ## 四、确定性（燃料无关）与良构性定理 -/

private theorem reduceB1_len_step (ps : List (Pen P)) (w : Win P)
    (hw : winnerTieL 0 0 ps = some w) :
    let k := w.row.confirmIdx.getD 0
    let (qs, h) := reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
    qs.length + w.size + w.cut.extra + h = ps.length := by
  obtain ⟨_, _, _, _, _, r, k, _, h3, _, hle, hend, _, hci, _, _, _, _, _, _, _, _, hcle1, hcle2, _, _, _⟩ :=
    winnerTieL_base_props ps w hw
  dsimp only
  rw [hci, Option.getD_some, hend]
  by_cases hr : r = .noGap
  · subst hr
    simp only [reduceB1, ite_true]
    have hlen := edit1_len (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1)))
    have hca : (w.cut.apply (ps.drop (w.size + 1))).length = ps.length - w.size - w.cut.extra := by
      simp only [Cut.apply, List.length_cons, List.length_drop]; omega
    omega
  · have hne : some r ≠ some .noGap := fun h => hr (Option.some.inj h)
    simp only [reduceB1, ite_eq_right hne, Cut.apply, List.length_cons, List.length_drop]
    omega

theorem walkSegMin_fuel_indep (pos : Nat → Nat) (ps : List (Pen P)) (f1 f2 : Nat)
    (h1 : ps.length ≤ f1) (h2 : ps.length ≤ f2) :
    walkSegMin pos ps f1 = walkSegMin pos ps f2 := by
  induction f1 generalizing pos ps f2 with
  | zero =>
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    cases f2 with
    | zero => rfl
    | succ f2' => simp [walkSegMin, walkTieL, winnerTieL_none_of_short, openRow, sizes]
  | succ f1 ih =>
    cases f2 with
    | zero =>
      have hnil : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp [walkSegMin, walkTieL, winnerTieL_none_of_short, openRow, sizes]
    | succ f2 =>
      simp only [walkSegMin, walkTieL]
      cases hw : winnerTieL 0 0 ps with
      | none => rfl
      | some w =>
        have hlen : (reduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).1.length +
            w.size + w.cut.extra + (reduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).2 = ps.length :=
          reduceB1_len_step ps w hw
        obtain ⟨_, _, _, _, _, _, _, _, h3, _⟩ := winnerTieL_base_props ps w hw
        cases hred : reduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1)) with
        | mk qs h =>
          dsimp only
          rw [hred] at hlen ⊢
          dsimp only at hlen ⊢
          congr 1
          exact ih _ _ f2 (by omega) (by omega)

/-- 确定性定理（燃料无关）：给定起点与任何不小于剩余笔数的燃料，结果完全相同。 -/
theorem segMin_deterministic (pens : List (Pen P)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    walkSegMin (start + ·) (pens.drop start) fuel = traceSegMin pens start :=
  walkSegMin_fuel_indep (start + ·) (pens.drop start) fuel (pens.drop start).length hf (le_refl _)

private theorem openRow_spec (ps : List (Pen P)) (r : Row P) (h : openRow 0 0 ps = some r) :
    3 ≤ r.endVertex ∧ r.endVertex % 2 = 1 ∧ r.endVertex ≤ ps.length ∧
    r.seg.firstPen = 0 ∧ r.seg.endedBy = none ∧
    3 + r.seg.more.length = r.endVertex ∧
    segmentOfPens 0 none (ps.take r.endVertex) = some r.seg ∧
    (∀ a, ps.head? = some a → r.seg.a.dir = a.dir) := by
  unfold openRow at h
  obtain ⟨n, hn_mem, hn_some⟩ := List.exists_of_findSome?_eq_some h
  rw [List.mem_reverse] at hn_mem
  simp only [sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, hm, rfl⟩ := hn_mem
  cases hseg : segmentOfPens 0 none (ps.take (3 + 2 * m)) with
  | none => simp [hseg] at hn_some
  | some s =>
    rw [hseg] at hn_some; simp only [Option.map_some, Option.some.injEq] at hn_some
    subst hn_some
    obtain ⟨htk, hfp, hend⟩ := segmentOfPens_spec hseg
    have hlen : 3 + s.more.length = 3 + 2 * m := by
      have := congrArg List.length htk
      simp [List.length_take] at this; omega
    have hm_le : 3 + 2 * m ≤ ps.length := by omega
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hfp, hend, by dsimp only; omega, by simpa using hseg, ?_⟩
    intro a ha
    cases ps with
    | nil => simp at ha
    | cons x xs =>
      simp at ha; subst x
      have h0 : (a :: xs).take (3 + 2 * m) = a :: xs.take (2 + 2 * m) := by
        rw [show 3 + 2 * m = (2 + 2 * m) + 1 by omega, List.take_succ_cons]
      rw [h0] at htk
      have h1 := (List.cons.inj htk).1
      rw [h1]

private theorem walkSegMin_wellformed_chain (pensLen : Nat) (pos : Nat → Nat)
    (ps : List (Pen P)) (fuel : Nat)
    (ch : ps.IsChain links) (hg : ∀ d', geometry d' ps) (hp : PosInv pensLen pos ps.length) :
    let rs := walkSegMin pos ps fuel
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      pos 0 ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ pensLen) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = pos 0 ∧ some r.seg.a.dir = ps.head?.map Pen.dir) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  induction fuel generalizing pos ps with
  | zero => simp [walkSegMin, walkTieL]
  | succ f ih =>
    simp only [walkSegMin, walkTieL]
    cases hw : winnerTieL 0 0 ps with
    | none =>
      cases ho : openRow 0 0 ps with
      | none => simp
      | some r =>
        obtain ⟨h3, hodd, hle, hfp, _, hlen, _, hdir⟩ := openRow_spec ps r ho
        have hstep := hp.step 0 r.endVertex (Nat.zero_le _) hle
        have hbd := hp.bound r.endVertex hle
        have hpar := hp.parity r.endVertex hle
        refine ⟨?_, List.isChain_singleton _, ?_, by simp⟩
        · intro x hx; simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hx
          subst hx
          refine ⟨by simp [rowAt], by simp [rowAt]; omega, by simp [rowAt],
            by simp [rowAt]; omega, by simp [rowAt]; omega, by simp [rowAt]; exact hbd⟩
        · intro x hx; simp only [Option.toList_some, List.map_cons, List.map_nil, List.head?_cons,
            Option.mem_def, Option.some.injEq] at hx
          subst hx
          refine ⟨by simp [rowAt], ?_⟩
          cases hhd : ps.head? with
          | none =>
            have hnil : ps = [] := List.head?_eq_none_iff.mp hhd
            subst hnil; simp at hle; omega
          | some a => simp [rowAt, hdir a hhd]
    | some w =>
      obtain ⟨a, f0, s0, t0, rest, r, k, hhead, h3, hodd, hle3, hend, hev, hci, hseg, hdrop,
        hfdir, _, _, _, hcase⟩ := winnerTieL_locate_props ps w ch hg hw
      have hlen_step := reduceB1_len_step ps w hw
      dsimp only at hlen_step
      set res := reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      set pos' := shift pos w.size w.cut.extra (k - w.cut.extra) res.2
      have ⟨hqs_ch, hqs_hg, hqs_head, he_even, hh_even, hqs_len⟩ :
          res.1.IsChain links ∧ (∀ d', geometry d' res.1) ∧
          res.1.head?.map Pen.dir = some f0.dir ∧
          w.cut.extra % 2 = 0 ∧ res.2 % 2 = 0 ∧
          res.1.length + w.size + w.cut.extra + res.2 = ps.length := by
        rcases hcase with ⟨rfl, b', s', t', tail', he_ev, hk_eq, _, happly, hst, _, hch_app, hhg_app, _⟩ | ⟨hne, hceq⟩
        · have hres_eq : res = edit1 (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1))) := by
            simp [res, hend, reduceB1]
          have hch' : res.1.IsChain links := by
            rw [hres_eq]; exact (edit1_good .up _ _ hch_app (hhg_app .up)).1
          have hhg' : ∀ d', geometry d' res.1 := fun d' => by
            rw [hres_eq]; exact (edit1_good d' _ _ hch_app (hhg_app d')).2.1
          have hhd' : res.1.head?.map Pen.dir = some f0.dir := by
            rw [hres_eq, happly, show k - w.cut.extra = 2 by omega]
            simp [edit1, Pen.dir, hst]
          have hh_ev : res.2 % 2 = 0 := by rw [hres_eq]; exact edit1_even _ _
          exact ⟨hch', hhg', hhd', he_ev, hh_ev, by simpa [res, hci] using hlen_step⟩
        · have hres1 : res.1 = f0 :: ps.drop (w.size + 1) := by
            simp [res, hend, reduceB1, hne, hceq, Cut.apply]
          have hres2 : res.2 = 0 := by simp [res, hend, reduceB1, hne]
          have hdrop_n1 : ps.drop w.size = f0 :: ps.drop (w.size + 1) := by
            have htl := congrArg List.tail hdrop
            simp only [List.tail_drop, List.tail_cons] at htl
            rw [hdrop, htl]
          rw [← hdrop_n1] at hres1
          exact ⟨hres1 ▸ ch.drop w.size, fun d' q hq => hg d' q (List.mem_of_mem_drop (hres1 ▸ hq)),
            by rw [hres1, hdrop]; rfl, by simp [hceq], by simp [hres2],
            by simpa [res, hci] using hlen_step⟩
      have hp' : PosInv pensLen pos' res.1.length :=
        { step := fun u v huv hv => by
            dsimp only [pos', shift]
            have hle_ps : w.size + v + (if 0 < v then w.cut.extra else 0) + (if k - w.cut.extra < v then res.2 else 0) ≤ ps.length := by
              split_ifs <;> omega
            have hstep' := hp.step
              (w.size + u + (if 0 < u then w.cut.extra else 0) + (if k - w.cut.extra < u then res.2 else 0))
              (w.size + v + (if 0 < v then w.cut.extra else 0) + (if k - w.cut.extra < v then res.2 else 0))
              (by split_ifs <;> omega) hle_ps
            split_ifs at hstep' ⊢ <;> omega
          bound := fun v hv => by
            dsimp only [pos', shift]
            exact hp.bound _ (by split_ifs <;> omega)
          parity := fun v hv => by
            have h0_eq : pos' 0 = pos w.size := by simp [pos', shift]
            rw [h0_eq]
            dsimp only [pos', shift]
            have h1 := hp.parity (w.size + v + (if 0 < v then w.cut.extra else 0) + (if k - w.cut.extra < v then res.2 else 0)) (by split_ifs <;> omega)
            have h0 := hp.parity w.size (by omega)
            have hstep_w := hp.step 0 w.size (Nat.zero_le _) (by omega)
            have hstep_v := hp.step w.size (w.size + v + (if 0 < v then w.cut.extra else 0) + (if k - w.cut.extra < v then res.2 else 0)) (by split_ifs <;> omega) (by split_ifs <;> omega)
            split_ifs at h1 hstep_v ⊢ <;> omega }
      have hrec := ih pos' res.1 hqs_ch hqs_hg hp'
      dsimp only at hrec
      obtain ⟨hall_tl, hch_tl, hhd_tl, hdl_tl⟩ := hrec
      have hsega : w.row.seg.a.dir = a.dir := by
        obtain ⟨htk, _, _⟩ := segmentOfPens_spec hseg
        cases hps : ps with
        | nil => simp [hps] at hhead
        | cons x xs =>
          rw [hps] at hhead htk; cases hhead
          rw [show w.size = (w.size - 1) + 1 by omega, List.take_succ_cons] at htk
          have h1 := (List.cons.inj htk).1
          rw [h1]
      have hstep0 := hp.step 0 w.size (Nat.zero_le _) (by omega)
      have hbd0 := hp.bound w.size (by omega)
      have hpar0 := hp.parity w.size (by omega)
      have hshift0 : pos' 0 = pos w.size := by simp [pos', shift]
      have hhd_eq : (rowAt pos w.row).seg.firstPen = pos 0 ∧ (rowAt pos w.row).endVertex = pos w.size := by
        simp [rowAt, hev]
      have hwalk_eq : walkTieL reduceB1 (shift pos w.size w.cut.extra (w.row.confirmIdx.getD 0 - w.cut.extra)
          (reduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).2)
          (reduceB1 w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).1 f =
          walkSegMin pos' res.1 f := by
        simp only [walkSegMin, pos', res, hci, Option.getD_some]
      dsimp only
      rw [hwalk_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · have heven := w.row.seg.evenTail
          refine ⟨by dsimp [rowAt]; omega, by dsimp [rowAt]; omega, by simp [rowAt],
            by rw [hhd_eq.1, hhd_eq.2]; omega, by rw [hhd_eq.1, hhd_eq.2]; omega,
            by rw [hhd_eq.2]; exact hbd0⟩
        · obtain ⟨ha, hb, hc, hd, he, hf'⟩ := hall_tl x hmem
          rw [hshift0] at hc
          exact ⟨ha, hb, by omega, hd, he, hf'⟩
      · cases htl : walkSegMin pos' res.1 f with
        | nil => exact List.isChain_singleton _
        | cons r2 rs2 =>
          rw [htl] at hch_tl hhd_tl
          obtain ⟨hr2_fp, hr2_dir⟩ := hhd_tl r2 (by simp)
          rw [hshift0] at hr2_fp
          rw [hqs_head] at hr2_dir
          have hr2_dir_eq : r2.seg.a.dir = f0.dir := Option.some.inj hr2_dir
          exact List.isChain_cons_cons.mpr ⟨⟨by rw [hhd_eq.2, hr2_fp],
            by simp only [rowAt, hsega, hr2_dir_eq]; exact hfdir.symm⟩, hch_tl⟩
      · intro x hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact ⟨hhd_eq.1, by simp [rowAt, hhead, hsega]⟩
      · intro x hx
        cases htl : walkSegMin pos' res.1 f with
        | nil => rw [htl] at hx; simp at hx
        | cons r2 rs2 =>
          rw [htl] at hx hdl_tl
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil r2 rs2), List.mem_cons] at hx
          rcases hx with rfl | hmem
          · simp [rowAt, hend]
          · exact hdl_tl x hmem

/-- `SegMin` 完整良构定理（共端链、双向几何、合法起点）：每段内部与原始跨度均至少三笔且奇数、
覆盖不越界、相邻首尾相接且方向交替、首段起于 `start`、仅末段可开放。 -/
theorem segMin_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    let rs := traceSegMin pens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ pens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  have hp : PosInv pens.length (start + ·) (pens.drop start).length :=
    ⟨⟨fun u v huv _ => by omega, fun v hv => by simp [List.length_drop] at hv; omega⟩,
     fun v _ => by simp⟩
  have h := walkSegMin_wellformed_chain pens.length (start + ·) (pens.drop start) (pens.drop start).length
    (ch.drop start) (fun d' q hq => hg d' q (List.mem_of_mem_drop hq)) hp
  exact ⟨h.1, h.2.1, fun r hr => (h.2.2.1 r hr).1, h.2.2.2⟩

/-! ## 五、单态不变式 S0 与 `segMin_rawValidAll`（同步覆盖递归 `sweep` 对照变体） -/

/-- 单态闭合不变式 S0：下标 `≥ 3` 永远全部是未约化的原始单笔。 -/
private structure SegMinInv (origPens : List (Pen P)) (pos : Nat → Nat) (ps : List (Pen P)) : Prop where
  pm : PenMapInv origPens pos ps
  ch : ps.IsChain links
  hg : ∀ d', geometry d' ps
  startOv : (ps = origPens.drop (pos 0) ∧ pos = (pos 0 + ·)) ∨ RawStartOverlap origPens (pos 0)
  rawTail : ∀ idx, 3 ≤ idx → idx < ps.length → pos (idx + 1) = pos idx + 1 ∧ ps[idx]? = origPens[pos idx]?

private theorem rawSegValid_of_penMap_seg {origPens ps : List (Pen P)} {pos : Nat → Nat}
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

private theorem rawStartOverlap_of_three_raw {origPens ps : List (Pen P)} {pos : Nat → Nat}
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
    have : pos n + 2 = pos (n + 2) := by omega
    rw [this]; exact h2.2.symm.trans ht_ps
  have hdrop0 : origPens.drop (pos n) = f :: s0 :: t0 :: origPens.drop (pos n + 3) := by
    have h_f : origPens.drop (pos n) = f :: origPens.drop (pos n + 1) := by
      rw [List.drop_eq_getElem_cons (by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hf_o; simp at hf_o)]
      congr 1
      have := List.getElem?_eq_getElem (show pos n < origPens.length by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hf_o; simp at hf_o)
      rw [this] at hf_o; exact Option.some.inj hf_o
    have h_s : origPens.drop (pos n + 1) = s0 :: origPens.drop (pos n + 2) := by
      rw [List.drop_eq_getElem_cons (by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hs_o; simp at hs_o)]
      congr 1
      have := List.getElem?_eq_getElem (show pos n + 1 < origPens.length by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at hs_o; simp at hs_o)
      rw [this] at hs_o; exact Option.some.inj hs_o
    have h_t : origPens.drop (pos n + 2) = t0 :: origPens.drop (pos n + 3) := by
      rw [List.drop_eq_getElem_cons (by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at ht_o; simp at ht_o)]
      congr 1
      have := List.getElem?_eq_getElem (show pos n + 2 < origPens.length by
        by_contra h; rw [List.getElem?_eq_none (by omega)] at ht_o; simp at ht_o)
      rw [this] at ht_o; exact Option.some.inj ht_o
    rw [h_f, h_s, h_t]
  exact ⟨f, s0, t0, origPens.drop (pos n + 3), hdrop0, hov⟩

/-- 抽象化的单步确认笔约化公理接口，同时涵盖 `sweep1`（`SegMin`）与递归 `sweep`（`V12a_FullSweep`）。 -/
private structure ConfirmSweepSpec (sw : Pen P → List (Pen P) → Cut P) : Prop where
  bound : ∀ a xs, (sw a xs).extra ≤ xs.length
  even : ∀ a xs, (sw a xs).extra % 2 = 0
  start : ∀ a xs, (sw a xs).head.start = a.start
  stop : ∀ a xs, ∃ p, (a :: xs)[(sw a xs).extra]? = some p ∧ (sw a xs).head.stop.pivot = p.stop.pivot
  good : ∀ d a xs, (a :: xs).IsChain links → geometry d (a :: xs) →
    ((sw a xs).apply xs).IsChain links ∧ geometry d ((sw a xs).apply xs)

private def editWith (sw : Pen P → List (Pen P) → Cut P) : Nat → List (Pen P) → List (Pen P) × Nat
  | _, [] => ([], 0)
  | 0, a :: as => let c := sw a as; (c.apply as, c.extra)
  | j + 1, a :: as => let (bs, e) := editWith sw j as; (a :: bs, e)

private def reduceWith (sw : Pen P → List (Pen P) → Cut P)
    (c : Cut P) (kind : Option SegTermKind) (k : Nat) (xs : List (Pen P)) : List (Pen P) × Nat :=
  if kind = some .noGap then editWith sw (k - c.extra) (c.apply xs)
  else (c.apply xs, 0)

private theorem editWith_eq_edit1 (j : Nat) (ps : List (Pen P)) :
    editWith sweep1 j ps = edit1 j ps := by
  induction j generalizing ps with
  | zero => cases ps <;> rfl
  | succ j ih => cases ps with | nil => rfl | cons a as => simp [editWith, edit1, ih]

private theorem reduceWith_eq_reduceB1 (c : Cut P) (kind : Option SegTermKind) (k : Nat) (xs : List (Pen P)) :
    reduceWith sweep1 c kind k xs = reduceB1 c kind k xs := by
  simp [reduceWith, reduceB1, editWith_eq_edit1]

private theorem editWith_eq_edit (j : Nat) (ps : List (Pen P)) :
    editWith sweep j ps = edit j ps := by
  induction j generalizing ps with
  | zero => cases ps <;> rfl
  | succ j ih => cases ps with | nil => rfl | cons a as => simp [editWith, edit, ih]

private theorem reduceWith_eq_reduceB (c : Cut P) (kind : Option SegTermKind) (k : Nat) (xs : List (Pen P)) :
    reduceWith sweep c kind k xs = reduceB c kind k xs := by
  simp [reduceWith, reduceB, editWith_eq_edit]

private theorem sweep1_spec : ConfirmSweepSpec (@sweep1 P _) :=
  { bound := sweep1_bound
    even := sweep1_even
    start := sweep1_start
    stop := sweep1_stop_pivot
    good := sweep1_good }

private theorem sweep_bound' (a : Pen P) (xs : List (Pen P)) : (sweep a xs).extra ≤ xs.length := by
  match xs with
  | [] => simp [sweep]
  | [_] => simp [sweep]
  | _ :: b :: bs =>
    simp only [sweep]
    by_cases inc : a.range.contains b.range
    · rw [ite_eq_left inc]
      cases hsp : splice? a b with
      | none => simp
      | some g => have := sweep_bound' g bs; simp; omega
    · rw [ite_eq_right inc]; simp

private theorem sweep_even' (a : Pen P) (xs : List (Pen P)) : (sweep a xs).extra % 2 = 0 := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | _ :: b :: bs =>
    simp only [sweep]
    by_cases inc : a.range.contains b.range
    · rw [ite_eq_left inc]
      cases hsp : splice? a b with
      | none => rfl
      | some g => have := sweep_even' g bs; simp; omega
    · rw [ite_eq_right inc]; rfl

private theorem sweep_start' (a : Pen P) (xs : List (Pen P)) : (sweep a xs).head.start = a.start := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | _ :: b :: bs =>
    simp only [sweep]
    by_cases inc : a.range.contains b.range
    · rw [ite_eq_left inc]
      cases hsp : splice? a b with
      | none => rfl
      | some g => exact (sweep_start' g bs).trans (splice_ends hsp).1
    · rw [ite_eq_right inc]

private theorem sweep_stop' (a : Pen P) (xs : List (Pen P)) :
    ∃ p, (a :: xs)[(sweep a xs).extra]? = some p ∧ (sweep a xs).head.stop.pivot = p.stop.pivot := by
  match xs with
  | [] => exact ⟨a, rfl, rfl⟩
  | [_] => exact ⟨a, rfl, rfl⟩
  | x :: b :: bs =>
    simp only [sweep]
    by_cases inc : a.range.contains b.range
    · rw [ite_eq_left inc]
      cases hsp : splice? a b with
      | none => exact ⟨a, rfl, rfl⟩
      | some g =>
        obtain ⟨p, hp, hst⟩ := sweep_stop' g bs
        cases he : (sweep g bs).extra with
        | zero =>
          rw [he] at hp; simp at hp; subst hp
          exact ⟨b, by simp [he], hst.trans (splice_ends hsp).2⟩
        | succ e' =>
          rw [he] at hp; simp only [List.getElem?_cons_succ] at hp
          exact ⟨p, by simp [he, hp], hst⟩
    · rw [ite_eq_right inc]; exact ⟨a, rfl, rfl⟩

private theorem sweep_spec : ConfirmSweepSpec (@sweep P _) :=
  { bound := sweep_bound'
    even := sweep_even'
    start := sweep_start'
    stop := sweep_stop'
    good := fun d a xs ch hg => (sweep_good d a xs ch hg).2 }

private theorem walkTieL_rawValidAll_gen (sw : Pen P → List (Pen P) → Cut P)
    (hsw : ConfirmSweepSpec sw)
    (origPens : List (Pen P)) (chOrig : origPens.IsChain links)
    (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (hinv : SegMinInv origPens pos ps) :
    RawValidAll origPens (projRows (walkTieL (reduceWith sw) pos ps fuel)) := by
  induction fuel generalizing pos ps with
  | zero => intro r hr; simp [walkTieL, projRows] at hr
  | succ f ih =>
    intro row hrow
    simp only [walkTieL] at hrow
    cases hw : winnerTieL 0 0 ps with
    | none =>
      rw [hw] at hrow
      cases ho : openRow 0 0 ps with
      | none => simp [ho, projRows] at hrow
      | some r0 =>
        rw [ho] at hrow
        simp only [Option.toList_some, List.map_cons, List.map_nil, projRows, List.mem_singleton] at hrow
        subst hrow
        obtain ⟨h3, hodd, hle, _, hend, _, hseg, _⟩ := openRow_spec ps r0 ho
        simpa [rowAt, hend] using rawSegValid_of_penMap_seg chOrig hinv.pm hinv.startOv h3 hodd hle hseg
    | some w =>
      rw [hw] at hrow
      obtain ⟨a, f0, s0, t0, rest, r, k, _, h3, hodd, hle3, hend, hev, hci, hseg, hdrop,
        _, _, _, hov, hcase⟩ := winnerTieL_locate_props ps w hinv.ch hinv.hg hw
      simp only [projRows, List.map_cons, List.mem_cons] at hrow
      rcases hrow with rfl | htail_mem
      · have hrv := rawSegValid_of_penMap_seg chOrig hinv.pm hinv.startOv h3 hodd (by omega) hseg
        simpa [rowAt, hev, hend] using hrv
      · set res := reduceWith sw w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
        set pos' := shift pos w.size w.cut.extra (k - w.cut.extra) res.2
        have hstart_next : RawStartOverlap origPens (pos w.size) :=
          rawStartOverlap_of_three_raw hdrop hov
            (hinv.rawTail w.size h3 (by omega))
            (hinv.rawTail (w.size + 1) (by omega) (by omega))
            (hinv.rawTail (w.size + 2) (by omega) (by omega))
        have hdrop_n1 : ps.drop w.size = f0 :: ps.drop (w.size + 1) := by
          have htl := congrArg List.tail hdrop
          simp only [List.tail_drop, List.tail_cons] at htl
          rw [hdrop, htl]
        have hpos'_0 : pos' 0 = pos w.size := by simp [pos', shift]
        have hinv' : SegMinInv origPens pos' res.1 := by
          rcases hcase with ⟨rfl, b', s', t', tail', he_ev, hk_eq, _, happly, hst, hstop,
            hch_app, hhg_app, hget_b'⟩ | ⟨hne, hceq⟩
          · -- r = .noGap：k - w.cut.extra = 2，editWith sw 2 只改下标 2！
            set c2 := sw t' tail'
            have hres_eq : res = (w.cut.head :: s' :: c2.apply tail', c2.extra) := by
              simp [res, hend, reduceWith, happly, show k - w.cut.extra = 2 by omega, editWith, c2]
            have hres1 : res.1 = w.cut.head :: s' :: c2.head :: tail'.drop c2.extra := by
              rw [hres_eq]; rfl
            have hres2 : res.2 = c2.extra := by rw [hres_eq]
            have hsw_bd : c2.extra ≤ tail'.length := hsw.bound t' tail'
            have hsw_ev : c2.extra % 2 = 0 := hsw.even t' tail'
            have hch_app' : (w.cut.head :: s' :: t' :: tail').IsChain links := happly ▸ hch_app
            have hhg_app' : ∀ d', geometry d' (w.cut.head :: s' :: t' :: tail') := fun d' => happly ▸ hhg_app d'
            have hch_t : (t' :: tail').IsChain links :=
              (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch_app').2).2
            have hhg_t : ∀ d', geometry d' (t' :: tail') := fun d' q hq =>
              hhg_app' d' q (by simp [hq])
            have hch_c2 : (c2.head :: tail'.drop c2.extra).IsChain links :=
              (hsw.good .up t' tail' hch_t (hhg_t .up)).1
            have hhg_c2 : ∀ d', geometry d' (c2.head :: tail'.drop c2.extra) := fun d' =>
              (hsw.good d' t' tail' hch_t (hhg_t d')).2
            have hres_ch : res.1.IsChain links := by
              rw [hres1]
              obtain ⟨hcs, hst'⟩ := List.isChain_cons_cons.mp hch_app'
              obtain ⟨hst_t, _⟩ := List.isChain_cons_cons.mp hst'
              exact List.isChain_cons_cons.mpr ⟨hcs,
                List.isChain_cons_cons.mpr ⟨by change s'.stop.pivot = c2.head.start.pivot; rw [hsw.start]; exact hst_t,
                  hch_c2⟩⟩
            have hres_hg : ∀ d', geometry d' res.1 := by
              intro d' q hq rev
              rw [hres1] at hq
              rcases List.mem_cons.mp hq with rfl | hq1
              · exact hhg_app' d' _ (by simp) rev
              · rcases List.mem_cons.mp hq1 with rfl | hq2
                · exact hhg_app' d' _ (by simp) rev
                · exact hhg_c2 d' q hq2 rev
            have htail_drop : (ps.drop (w.size + 1)).drop w.cut.extra = s' :: t' :: tail' := by
              simpa [Cut.apply] using congrArg List.tail happly
            have hps_len_eq : w.size + w.cut.extra + 3 + tail'.length = ps.length := by
              have h1 := congrArg List.length htail_drop
              simp only [List.length_drop, List.length_cons] at h1
              have hlt : w.size + 1 + w.cut.extra ≤ ps.length := by
                have := congrArg List.length happly; simp [Cut.apply] at this; omega
              omega
            have hres1_len : res.1.length = 3 + (tail'.length - c2.extra) := by
              rw [hres1]; simp; omega
            have hget_ps_s' : ps[w.size + w.cut.extra + 1]? = some s' := by
              have h1 : ((ps.drop (w.size + 1)).drop w.cut.extra)[0]? = some s' := by rw [htail_drop]; rfl
              simpa [List.drop_drop, List.getElem?_drop, show w.size + 1 + w.cut.extra = w.size + w.cut.extra + 1 by omega] using h1
            have hget_ps_t' : ps[w.size + w.cut.extra + 2]? = some t' := by
              have h1 : ((ps.drop (w.size + 1)).drop w.cut.extra)[1]? = some t' := by rw [htail_drop]; rfl
              simpa [List.drop_drop, List.getElem?_drop, show w.size + 1 + w.cut.extra + 1 = w.size + w.cut.extra + 2 by omega] using h1
            have hget_ps_tail : ∀ j, tail'[j]? = ps[w.size + w.cut.extra + 3 + j]? := by
              intro j
              have h1 : ((ps.drop (w.size + 1)).drop w.cut.extra)[j + 2]? = tail'[j]? := by rw [htail_drop]; rfl
              rw [← h1, List.drop_drop, List.getElem?_drop]
              congr 1; omega
            have hpm' : PenMapInv origPens pos' res.1 :=
              { step := fun u v huv hv => by
                  dsimp only [pos', shift]
                  have hle_ps : w.size + v + (if 0 < v then w.cut.extra else 0) + (if k - w.cut.extra < v then res.2 else 0) ≤ ps.length := by
                    rw [hres2, show k - w.cut.extra = 2 by omega]; split_ifs <;> omega
                  have hst' := hinv.pm.step
                    (w.size + u + (if 0 < u then w.cut.extra else 0) + (if k - w.cut.extra < u then res.2 else 0))
                    (w.size + v + (if 0 < v then w.cut.extra else 0) + (if k - w.cut.extra < v then res.2 else 0))
                    (by rw [hres2, show k - w.cut.extra = 2 by omega]; split_ifs <;> omega) hle_ps
                  rw [hres2, show k - w.cut.extra = 2 by omega] at hst' ⊢
                  split_ifs at hst' ⊢ <;> omega
                bound := fun v hv => by
                  dsimp only [pos', shift]
                  rw [hres2, show k - w.cut.extra = 2 by omega]
                  exact hinv.pm.bound _ (by split_ifs <;> omega)
                parity := fun v hv => by
                  rw [hpos'_0]
                  dsimp only [pos', shift]
                  rw [hres2, show k - w.cut.extra = 2 by omega]
                  have hle_ps : w.size + v + (if 0 < v then w.cut.extra else 0) + (if 2 < v then c2.extra else 0) ≤ ps.length := by
                    split_ifs <;> omega
                  have h1 := hinv.pm.parity (w.size + v + (if 0 < v then w.cut.extra else 0) + (if 2 < v then c2.extra else 0)) hle_ps
                  have h0 := hinv.pm.parity w.size (by omega)
                  have hst_w := hinv.pm.step 0 w.size (Nat.zero_le _) (by omega)
                  have hst_v := hinv.pm.step w.size (w.size + v + (if 0 < v then w.cut.extra else 0) + (if 2 < v then c2.extra else 0)) (by split_ifs <;> omega) hle_ps
                  split_ifs at h1 hst_v ⊢ <;> omega
                mapStart := fun v p hp q hq => by
                  rw [hres1] at hp
                  match v with
                  | 0 =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp
                    have hps_f0 : ps[w.size]? = some f0 := by
                      have : (ps.drop w.size)[0]? = some f0 := by rw [hdrop]; rfl
                      simpa [List.getElem?_drop] using this
                    exact hst.trans (hinv.pm.mapStart w.size f0 hps_f0 q (by simpa [pos', shift] using hq))
                  | 1 =>
                    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp
                    have hidx_eq : pos' 1 = pos (w.size + w.cut.extra + 1) := by
                      dsimp only [pos', shift]; rw [show k - w.cut.extra = 2 by omega]; congr 1; split_ifs <;> omega
                    rw [hidx_eq] at hq
                    exact hinv.pm.mapStart (w.size + w.cut.extra + 1) s' hget_ps_s' q hq
                  | 2 =>
                    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp
                    have hidx_eq : pos' 2 = pos (w.size + w.cut.extra + 2) := by
                      dsimp only [pos', shift]; rw [show k - w.cut.extra = 2 by omega]; congr 1; split_ifs <;> omega
                    rw [hidx_eq] at hq
                    exact (hsw.start t' tail').trans (hinv.pm.mapStart (w.size + w.cut.extra + 2) t' hget_ps_t' q hq)
                  | v' + 3 =>
                    simp only [List.getElem?_cons_succ, List.getElem?_drop] at hp
                    have hps_v : ps[w.size + w.cut.extra + 3 + (c2.extra + v')]? = some p := by
                      rw [← hget_ps_tail, hp]
                    have hidx_eq : pos' (v' + 3) = pos (w.size + w.cut.extra + 3 + (c2.extra + v')) := by
                      dsimp only [pos', shift]; rw [hres2, show k - w.cut.extra = 2 by omega]; congr 1; split_ifs <;> omega
                    rw [hidx_eq] at hq
                    exact hinv.pm.mapStart _ p hps_v q hq
                mapStop := fun v p hp q hq => by
                  rw [hres1] at hp
                  match v with
                  | 0 =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp
                    have hps_b' : ps[w.size + w.cut.extra]? = some b' := by
                      simpa [List.getElem?_drop] using hget_b'
                    have hidx_eq : pos' 1 = pos (w.size + w.cut.extra + 1) := by
                      dsimp only [pos', shift]; rw [show k - w.cut.extra = 2 by omega]; congr 1; split_ifs <;> omega
                    rw [hidx_eq] at hq
                    exact hstop.trans (hinv.pm.mapStop (w.size + w.cut.extra) b' hps_b' q hq)
                  | 1 =>
                    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp
                    have hidx_eq : pos' 2 = pos ((w.size + w.cut.extra + 1) + 1) := by
                      dsimp only [pos', shift]; rw [show k - w.cut.extra = 2 by omega]; congr 1; split_ifs <;> omega
                    rw [hidx_eq] at hq
                    exact hinv.pm.mapStop (w.size + w.cut.extra + 1) s' hget_ps_s' q hq
                  | 2 =>
                    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp; subst hp
                    obtain ⟨pStop, hpStop, hstStop⟩ := hsw.stop t' tail'
                    have hps_stop : ps[w.size + w.cut.extra + 2 + c2.extra]? = some pStop := by
                      cases hec : c2.extra with
                      | zero =>
                        rw [hec] at hpStop; simp at hpStop; subst hpStop; simpa using hget_ps_t'
                      | succ e' =>
                        rw [hec] at hpStop; simp only [List.getElem?_cons_succ] at hpStop
                        rw [show w.size + w.cut.extra + 2 + (e' + 1) = w.size + w.cut.extra + 3 + e' by omega, ← hget_ps_tail, hpStop]
                    have hidx_eq : pos' 3 = pos ((w.size + w.cut.extra + 2 + c2.extra) + 1) := by
                      dsimp only [pos', shift]; rw [hres2, show k - w.cut.extra = 2 by omega]; congr 1; split_ifs <;> omega
                    rw [hidx_eq] at hq
                    exact hstStop.trans (hinv.pm.mapStop _ pStop hps_stop q hq)
                  | v' + 3 =>
                    simp only [List.getElem?_cons_succ, List.getElem?_drop] at hp
                    have hps_v : ps[w.size + w.cut.extra + 3 + (c2.extra + v')]? = some p := by
                      rw [← hget_ps_tail, hp]
                    have hidx_eq : pos' (v' + 4) = pos ((w.size + w.cut.extra + 3 + (c2.extra + v')) + 1) := by
                      dsimp only [pos', shift]; rw [hres2, show k - w.cut.extra = 2 by omega]; congr 1; split_ifs <;> omega
                    rw [hidx_eq] at hq
                    exact hinv.pm.mapStop _ p hps_v q hq }
            have hraw' : ∀ idx, 3 ≤ idx → idx < res.1.length →
                pos' (idx + 1) = pos' idx + 1 ∧ res.1[idx]? = origPens[pos' idx]? := by
              intro idx h3i hlti
              have hidx_eq : pos' idx = pos (w.size + idx + w.cut.extra + c2.extra) := by
                dsimp only [pos', shift]; rw [hres2, show k - w.cut.extra = 2 by omega]; congr 1; split_ifs <;> omega
              have hidx1_eq : pos' (idx + 1) = pos ((w.size + idx + w.cut.extra + c2.extra) + 1) := by
                dsimp only [pos', shift]; rw [hres2, show k - w.cut.extra = 2 by omega]; congr 1; split_ifs <;> omega
              have hraw_ps := hinv.rawTail (w.size + idx + w.cut.extra + c2.extra) (by omega) (by omega)
              rw [hidx_eq, hidx1_eq]
              refine ⟨hraw_ps.1, ?_⟩
              rw [← hraw_ps.2, hres1]
              obtain ⟨v', rfl⟩ : ∃ v', idx = v' + 3 := ⟨idx - 3, by omega⟩
              simp only [List.getElem?_cons_succ, List.getElem?_drop]
              rw [hget_ps_tail]
              congr 1; omega
            exact ⟨hpm', hres_ch, hres_hg, Or.inr (by rwa [hpos'_0]), hraw'⟩
          · -- r ≠ .noGap：w.cut = ⟨f0, 0⟩ 且 res.2 = 0，res.1 = ps.drop w.size
            have hres1 : res.1 = ps.drop w.size := by
              rw [hdrop_n1]; simp [res, hend, reduceWith, hne, hceq, Cut.apply]
            have hres2 : res.2 = 0 := by simp [res, hend, reduceWith, hne]
            have hce0 : w.cut.extra = 0 := by rw [hceq]
            have hpos_simp : ∀ v, pos' v = pos (w.size + v) := by
              intro v; dsimp only [pos', shift]; rw [hce0, hres2]; congr 1; split_ifs <;> omega
            have hpm' : PenMapInv origPens pos' res.1 :=
              { step := fun u v huv hv => by
                  rw [hpos_simp, hpos_simp]
                  have := hinv.pm.step (w.size + u) (w.size + v) (by omega) (by rw [hres1, List.length_drop] at hv; omega)
                  omega
                bound := fun v hv => by
                  rw [hpos_simp]
                  exact hinv.pm.bound (w.size + v) (by rw [hres1, List.length_drop] at hv; omega)
                parity := fun v hv => by
                  rw [hpos_simp, hpos_simp, show w.size + 0 = w.size by omega]
                  have hv' : w.size + v ≤ ps.length := by rw [hres1, List.length_drop] at hv; omega
                  have h1 := hinv.pm.parity (w.size + v) hv'
                  have h0 := hinv.pm.parity w.size (by omega)
                  have hst1 := hinv.pm.step 0 w.size (Nat.zero_le _) (by omega)
                  have hst2 := hinv.pm.step w.size (w.size + v) (by omega) hv'
                  omega
                mapStart := fun v p hp q hq => by
                  rw [hres1, List.getElem?_drop] at hp
                  rw [hpos_simp] at hq
                  exact hinv.pm.mapStart (w.size + v) p hp q hq
                mapStop := fun v p hp q hq => by
                  rw [hres1, List.getElem?_drop] at hp
                  rw [hpos_simp, show w.size + (v + 1) = (w.size + v) + 1 by omega] at hq
                  exact hinv.pm.mapStop (w.size + v) p hp q hq }
            have hraw' : ∀ idx, 3 ≤ idx → idx < res.1.length →
                pos' (idx + 1) = pos' idx + 1 ∧ res.1[idx]? = origPens[pos' idx]? := by
              intro idx h3i hlti
              rw [hpos_simp, hpos_simp, hres1, List.getElem?_drop, show w.size + (idx + 1) = (w.size + idx) + 1 by omega]
              exact hinv.rawTail (w.size + idx) (by omega) (by rw [hres1, List.length_drop] at hlti; omega)
            exact ⟨hpm', hres1 ▸ hinv.ch.drop w.size,
              fun d' q hq => hinv.hg d' q (List.mem_of_mem_drop (hres1 ▸ hq)),
              Or.inr (by rwa [hpos'_0]), hraw'⟩
        rw [hci, Option.getD_some] at htail_mem
        exact ih pos' res.1 hinv' row htail_mem

private theorem init_segMinInv (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    SegMinInv pens (start + ·) (pens.drop start) :=
  { pm :=
      { step := fun u v huv _ => by omega
        bound := fun v hv => by simp [List.length_drop] at hv; omega
        parity := fun v _ => by simp
        mapStart := fun i p hp q hq => by
          simp only [List.getElem?_drop] at hp; rw [hp] at hq; cases hq; rfl
        mapStop := fun i p hp q hq => by
          simp only [List.getElem?_drop] at hp
          rw [show start + (i + 1) - 1 = start + i by omega, hp] at hq; cases hq; rfl }
    ch := ch.drop start
    hg := fun d' q hq => hg d' q (List.mem_of_mem_drop hq)
    startOv := Or.inl ⟨rfl, rfl⟩
    rawTail := fun idx _ _ => ⟨by omega, by simp [List.getElem?_drop]⟩ }

/-- `SegMin` 的 `RawValidAll` 一般定理（含未完成末段，任意共端链、双向几何、合法起点）。 -/
theorem segMin_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (runSegMin pens start) := by
  have heq : walkTieL reduceB1 (start + ·) (pens.drop start) (pens.drop start).length =
      walkTieL (reduceWith sweep1) (start + ·) (pens.drop start) (pens.drop start).length := by
    have hfn : (reduceB1 : Cut P → Option SegTermKind → Nat → List (Pen P) → List (Pen P) × Nat) =
        reduceWith sweep1 := by
      funext c k i xs; exact (reduceWith_eq_reduceB1 c k i xs).symm
    rw [hfn]
  unfold runSegMin traceSegMin traceV12a
  rw [heq]
  exact walkTieL_rawValidAll_gen sweep1 sweep1_spec pens ch (start + ·) (pens.drop start)
    (pens.drop start).length (init_segMinInv pens start ch hg hstart)

theorem segMin_rawValid (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValid pens (runSegMin pens start) :=
  rawValid_of_rawValidAll (segMin_rawValidAll pens start ch hg hstart)

/-- 副产品定理：在恢复起价并列（`V12a`）下，连递归确认笔并入（`traceV12aSweep`）也自动满足 `RawValidAll`！ -/
theorem v12aSweep_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (runV12aSweep pens start) := by
  have heq : walkTieL reduceB (start + ·) (pens.drop start) (pens.drop start).length =
      walkTieL (reduceWith sweep) (start + ·) (pens.drop start) (pens.drop start).length := by
    have hfn : (reduceB : Cut P → Option SegTermKind → Nat → List (Pen P) → List (Pen P) × Nat) =
        reduceWith sweep := by
      funext c k i xs; exact (reduceWith_eq_reduceB c k i xs).symm
    rw [hfn]
  unfold runV12aSweep traceV12aSweep
  rw [heq]
  exact walkTieL_rawValidAll_gen sweep sweep_spec pens ch (start + ·) (pens.drop start)
    (pens.drop start).length (init_segMinInv pens start ch hg hstart)

/-! ## 六、一般延拓稳定定理（利用 `k - c.extra = 2` 与长度 `≤ 4` 平凡无赢家） -/

private theorem sweep1_dichotomy_len (a : Pen P) (xs z : List (Pen P)) :
    sweep1 a (xs ++ z) = sweep1 a xs ∨ (xs.drop (sweep1 a xs).extra).length ≤ 1 := by
  cases xs with
  | nil => exact Or.inr (by simp [sweep1])
  | cons x rs =>
    cases rs with
    | cons b bs => exact Or.inl rfl
    | nil => exact Or.inr (by simp [sweep1])

private theorem sweep_dichotomy_len (a : Pen P) (xs z : List (Pen P)) :
    sweep a (xs ++ z) = sweep a xs ∨ (xs.drop (sweep a xs).extra).length ≤ 1 := by
  match xs with
  | [] => exact Or.inr (by simp [sweep])
  | [_] => exact Or.inr (by simp [sweep])
  | x :: b :: bs =>
    by_cases inc : a.range.contains b.range
    · simp only [sweep, List.cons_append, ite_eq_left inc]
      cases hsp : splice? a b with
      | none => exact Or.inl rfl
      | some g =>
        rcases sweep_dichotomy_len g bs z with heq | hlen
        · exact Or.inl (by simp [heq])
        · exact Or.inr (by simp only [List.length_drop, List.length_cons] at hlen ⊢; omega)
    · simp only [sweep, List.cons_append, ite_eq_right inc]; exact Or.inl trivial

private theorem segMin_extract_gen (sw : Pen P → List (Pen P) → Cut P)
    (hsw : ConfirmSweepSpec sw)
    (hdich : ∀ a xs z, sw a (xs ++ z) = sw a xs ∨ (xs.drop (sw a xs).extra).length ≤ 1)
    (xs ys : List (Pen P)) (w : Win P)
    (hp : xs <+: ys) (chY : ys.IsChain links) (hgY : ∀ d', geometry d' ys)
    (hw : winnerTieL 0 0 xs = some w) :
    let k := w.row.confirmIdx.getD 0
    let (qsX, hX) := reduceWith sw w.cut w.row.seg.endedBy k (xs.drop (w.size + 1))
    let (qsY, hY) := reduceWith sw w.cut w.row.seg.endedBy k (ys.drop (w.size + 1))
    (qsX <+: qsY ∧ hX = hY ∧ qsY.IsChain links ∧ ∀ d', geometry d' qsY) ∨
      winnerTieL 0 0 qsX = none := by
  obtain ⟨zY, hzY⟩ := hp
  have chX : xs.IsChain links := (List.isChain_append.mp (hzY ▸ chY)).1
  have hgX : ∀ d', geometry d' xs := fun d' q hq => hgY d' q (hzY ▸ List.mem_append_left _ hq)
  obtain ⟨a, f0, s0, t0, rest, r, k, _, h3, _, hle3, hend, _, hci, _, hdropX,
    hfdir, _, _, _, hcase⟩ := winnerTieL_locate_props xs w chX hgX hw
  have hrawY : ys.drop (w.size + 1) = xs.drop (w.size + 1) ++ zY := by
    rw [← hzY, List.drop_append_of_le_length (by omega)]
  dsimp only
  rw [hci, Option.getD_some, hend]
  rcases hcase with ⟨rfl, b', s', t', tailX, _, hk_eq, _, happlyX, _, _, _, _, _⟩ | ⟨hne, hceq⟩
  · have hcleX : w.cut.extra ≤ (xs.drop (w.size + 1)).length := by
      have h1 := congrArg List.length happlyX
      simp only [Cut.apply, List.length_cons, List.length_drop] at h1 ⊢
      omega
    have happlyY : w.cut.apply (ys.drop (w.size + 1)) = w.cut.head :: s' :: t' :: (tailX ++ zY) := by
      simp only [Cut.apply, hrawY, List.drop_append_of_le_length hcleX]
      have htail : (xs.drop (w.size + 1)).drop w.cut.extra = s' :: t' :: tailX := by
        simpa [Cut.apply] using congrArg List.tail happlyX
      rw [htail]; simp
    have hedX : reduceWith sw w.cut (some .noGap) k (xs.drop (w.size + 1)) =
        (w.cut.head :: s' :: (sw t' tailX).apply tailX, (sw t' tailX).extra) := by
      simp [reduceWith, happlyX, show k - w.cut.extra = 2 by omega, editWith]
    have hedY : reduceWith sw w.cut (some .noGap) k (ys.drop (w.size + 1)) =
        (w.cut.head :: s' :: (sw t' (tailX ++ zY)).apply (tailX ++ zY), (sw t' (tailX ++ zY)).extra) := by
      simp [reduceWith, happlyY, show k - w.cut.extra = 2 by omega, editWith]
    rw [hedX, hedY]
    rcases hdich t' tailX zY with hsame | hshort
    · left
      have ip : xs.inits <+: ys.inits := by rw [← hzY]; simp
      have hwY : winnerTieL 0 0 ys = some w := ip.findSome?_eq_some hw
      obtain ⟨_, _, _, _, _, rY, kY, _, _, _, _, hendY, _, hciY, _, _, _, _, _, _, hcaseY⟩ :=
        winnerTieL_locate_props ys w chY hgY hwY
      have hrY : rY = .noGap := Option.some.inj (hendY.symm.trans hend)
      have hkY : kY = k := Option.some.inj (hciY.symm.trans hci)
      subst hrY; subst hkY
      rcases hcaseY with ⟨_, _, _, _, _, _, _, _, _, _, _, hch_appY, hhg_appY, _⟩ | ⟨hneY, _⟩
      · have hch_appY' : (w.cut.head :: s' :: t' :: (tailX ++ zY)).IsChain links := happlyY ▸ hch_appY
        have hhg_appY' : ∀ d', geometry d' (w.cut.head :: s' :: t' :: (tailX ++ zY)) :=
          fun d' => happlyY ▸ hhg_appY d'
        have hch_tY : (t' :: (tailX ++ zY)).IsChain links :=
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch_appY').2).2
        have hhg_tY : ∀ d', geometry d' (t' :: (tailX ++ zY)) := fun d' q hq =>
          hhg_appY' d' q (by simp [hq])
        have hch_swY := (hsw.good .up t' (tailX ++ zY) hch_tY (hhg_tY .up)).1
        have hhg_swY : ∀ d', geometry d' ((sw t' (tailX ++ zY)).apply (tailX ++ zY)) :=
          fun d' => (hsw.good d' t' (tailX ++ zY) hch_tY (hhg_tY d')).2
        refine ⟨?_, by rw [hsame], ?_, ?_⟩
        · rw [hsame]; dsimp only [Cut.apply]
          rw [List.drop_append_of_le_length (hsw.bound t' tailX)]
          exact ⟨zY, by simp⟩
        · obtain ⟨hcs, hst'⟩ := List.isChain_cons_cons.mp hch_appY'
          obtain ⟨hst_t, _⟩ := List.isChain_cons_cons.mp hst'
          exact List.isChain_cons_cons.mpr ⟨hcs,
            List.isChain_cons_cons.mpr ⟨by change s'.stop.pivot = (sw t' (tailX ++ zY)).head.start.pivot
                                           rw [hsw.start]; exact hst_t, hch_swY⟩⟩
        · intro d' q hq rev
          rcases List.mem_cons.mp hq with rfl | hq1
          · exact hhg_appY' d' _ (by simp) rev
          · rcases List.mem_cons.mp hq1 with rfl | hq2
            · exact hhg_appY' d' _ (by simp) rev
            · exact hhg_swY d' q hq2 rev
      · exact absurd rfl hneY
    · right
      apply winnerTieL_none_of_short
      simp only [Cut.apply, List.length_cons]
      omega
  · left
    have hne' : some r ≠ some .noGap := fun h => hne (Option.some.inj h)
    simp only [reduceWith, ite_eq_right hne', hceq, Cut.apply, List.drop_zero]
    have hdropX_n1 : xs.drop w.size = f0 :: xs.drop (w.size + 1) := by
      have htl := congrArg List.tail hdropX
      simp only [List.tail_drop, List.tail_cons] at htl
      rw [hdropX, htl]
    have hdropY_n1 : ys.drop w.size = f0 :: ys.drop (w.size + 1) := by
      rw [← hzY, List.drop_append_of_le_length (by omega), hdropX_n1, List.cons_append, ← hrawY, hzY]
    exact ⟨⟨zY, by simp [hrawY]⟩, trivial, hdropY_n1 ▸ chY.drop w.size,
      fun d' q hq => hgY d' q (List.mem_of_mem_drop (hdropY_n1.symm ▸ hq))⟩

private theorem walkTieL_stable_gen (sw : Pen P → List (Pen P) → Cut P)
    (hsw : ConfirmSweepSpec sw)
    (hdich : ∀ a xs z, sw a (xs ++ z) = sw a xs ∨ (xs.drop (sw a xs).extra).length ≤ 1)
    (pos : Nat → Nat) {xs ys : List (Pen P)} (f g : Nat)
    (hp : xs <+: ys) (hf : f ≤ g)
    (chY : ys.IsChain links) (hgY : ∀ d', geometry d' ys) :
    confirmedRows (walkTieL (reduceWith sw) pos xs f) <+:
      confirmedRows (walkTieL (reduceWith sw) pos ys g) := by
  induction f generalizing xs ys pos g with
  | zero => simp [walkTieL, confirmedRows]
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases hx : winnerTieL 0 0 xs with
      | none => simp only [walkTieL, hx, open_emptyB, List.nil_prefix]
      | some w =>
        have ip : xs.inits <+: ys.inits := by obtain ⟨z, rfl⟩ := hp; simp
        have hy : winnerTieL 0 0 ys = some w := ip.findSome?_eq_some hx
        have hstep := segMin_extract_gen sw hsw hdich xs ys w hp chY hgY hx
        dsimp only at hstep
        let k := w.row.confirmIdx.getD 0
        let rawX := xs.drop (w.size + 1)
        let rawY := ys.drop (w.size + 1)
        let red := reduceWith sw w.cut w.row.seg.endedBy k
        let pos' := shift pos w.size w.cut.extra (k - w.cut.extra)
        have tail : confirmedRows (walkTieL (reduceWith sw) (pos' (red rawX).2) (red rawX).1 f) <+:
            confirmedRows (walkTieL (reduceWith sw) (pos' (red rawY).2) (red rawY).1 g) := by
          rcases hstep with ⟨hpr, heq, ch', hg'⟩ | hnowin
          · rw [heq]; exact ih _ _ hpr (by omega) ch' hg'
          · cases f with
            | zero => simp [walkTieL, confirmedRows]
            | succ f' =>
              rw [walkTieL, hnowin]
              simp only [open_emptyB, List.nil_prefix]
        simp only [walkTieL, hx, hy, confirmedRows, List.filter_cons]
        obtain ⟨z, hz⟩ := tail
        split <;> exact ⟨z, by simpa only [confirmedRows, pos', red, rawX, rawY, k, List.cons_append, List.cons.injEq, true_and] using hz⟩

/-- `SegMin` 一般延拓稳定主定理（前缀截断形式）：允许任意并列，仅需共端链与双向几何。 -/
theorem segMin_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) :
    confirmedRows (traceSegMin (pens.take k) start) <+: confirmedRows (traceSegMin pens start) := by
  have heq : ∀ xs, traceSegMin xs start =
      walkTieL (reduceWith (@sweep1 P _)) (start + ·) (xs.drop start) (xs.drop start).length := by
    intro xs
    have hfn : (reduceB1 : Cut P → Option SegTermKind → Nat → List (Pen P) → List (Pen P) × Nat) =
        reduceWith (@sweep1 P _) := by funext c k i ys; exact (reduceWith_eq_reduceB1 c k i ys).symm
    simp [traceSegMin, traceV12a, hfn]
  rw [heq, heq]
  have hp := (List.take_prefix k pens).drop start
  exact walkTieL_stable_gen (@sweep1 P _) sweep1_spec sweep1_dichotomy_len (start + ·)
    ((pens.take k).drop start).length (pens.drop start).length hp hp.length_le
    (ch.drop start) (fun d' p hmem => hg d' p (List.mem_of_mem_drop hmem))

/-- `SegMin` 一般延拓稳定主定理（末尾追加形式）。 -/
theorem segMin_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d', geometry d' (pens ++ extra)) :
    confirmedRows (traceSegMin pens start) <+: confirmedRows (traceSegMin (pens ++ extra) start) := by
  have h := segMin_stable (pens ++ extra) pens.length start ch hg
  simpa [List.take_left] using h

/-- 推论：端点坐标与终结类型摘要在追加后保持前缀不变。 -/
theorem segMin_stable_endpoints (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d', geometry d' (pens ++ extra)) :
    projRows (confirmedRows (traceSegMin pens start)) <+:
      projRows (confirmedRows (traceSegMin (pens ++ extra) start)) :=
  (segMin_stable_append pens extra start ch hg).map _

/-- 副产品定理：在恢复起价并列（`V12a`）下，递归确认笔并入变体 `traceV12aSweep` 同样满足一般延拓稳定。 -/
theorem v12aSweep_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) :
    confirmedRows (traceV12aSweep (pens.take k) start) <+: confirmedRows (traceV12aSweep pens start) := by
  have heq : ∀ xs, traceV12aSweep xs start =
      walkTieL (reduceWith (@sweep P _)) (start + ·) (xs.drop start) (xs.drop start).length := by
    intro xs
    have hfn : (reduceB : Cut P → Option SegTermKind → Nat → List (Pen P) → List (Pen P) × Nat) =
        reduceWith (@sweep P _) := by funext c k i ys; exact (reduceWith_eq_reduceB c k i ys).symm
    simp [traceV12aSweep, hfn]
  rw [heq, heq]
  have hp := (List.take_prefix k pens).drop start
  exact walkTieL_stable_gen (@sweep P _) sweep_spec sweep_dichotomy_len (start + ·)
    ((pens.take k).drop start).length (pens.drop start).length hp hp.length_le
    (ch.drop start) (fun d' p hmem => hg d' p (List.mem_of_mem_drop hmem))

theorem v12aSweep_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d', geometry d' (pens ++ extra)) :
    confirmedRows (traceV12aSweep pens start) <+: confirmedRows (traceV12aSweep (pens ++ extra) start) := by
  have h := v12aSweep_stable (pens ++ extra) pens.length start ch hg
  simpa [List.take_left] using h

end FM33.SegMin

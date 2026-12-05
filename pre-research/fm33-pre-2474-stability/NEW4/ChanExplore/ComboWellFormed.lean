import ChanExplore.Combo
import ChanExplore.AbsorbBProof
import ChanExplore.AbsorbBStable

namespace FM33.Combo.WellFormed

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33 (links)
open FM33.Absorb (Cut Row Win sizes mark cutAt splice? openRow pen_sep dir_next other_dir)
open FM33.Absorb.B (sweep edit reduceB shift rowAt splice_ends sweep_bound sweep_start segmentOfPens_endedBy)
open FM33.Combo (breakPure81 atTime81 winner81 walkB81 traceB81)
variable {P : Type _} [LinearOrder P]

/-!
# 组合候选（`FM33.Combo.traceB81`）的良构性与确定性定理

证明要点：
1. 燃料无关性与确定性（无任何链/几何前提）：`walkB81` 每确认一段至少消耗 3 笔，
   因而对任意 `fuel ≥ ps.length` 结果恒等，输出由输入唯一确定。
2. 无条件良构性：每段内部至少 3 笔且为奇数笔，原始顶点跨度满足 `firstPen + 3 ≤ endVertex ≤ pens.length`，
   相邻段首尾相接（`r₁.endVertex = r₂.seg.firstPen`），首段起于 `start`，仅末段可开放。
3. 共端链下的完整良构性（无需几何前提）：进一步保证每段覆盖的原始笔数恒为奇数
   `((r.endVertex - r.seg.firstPen) % 2 = 1)`，且相邻段方向严格交替（`r₁.seg.a.dir ≠ r₂.seg.a.dir`）。
-/

/-! ## 一、`mark` / `cutAt` / `sweep` / `edit` 的长度、奇偶与链保持引理 -/

theorem mark_le (d : Dir) (tip L : P) (i last : Nat) (xs : List (Pen P))
    (hlast : last ≤ i - 1) (hi : 1 ≤ i) :
    mark d tip L i last xs ≤ i - 1 + xs.length := by
  induction xs generalizing i last L with
  | nil => simp [mark]; omega
  | cons p ps ih =>
    simp only [mark, List.length_cons]
    split_ifs
    · omega
    · have h1 := ih p.stop.pivot.extreme (i + 1) i (by omega) (by omega)
      omega
    · have h1 := ih L (i + 1) last (by omega) (by omega)
      omega
    · have h1 := ih L (i + 1) last (by omega) (by omega)
      omega

theorem mark_even (d : Dir) (tip L : P) (prev : Pen P) (i last : Nat) (xs : List (Pen P))
    (ch : (prev :: xs).IsChain links)
    (hlast : last % 2 = 0)
    (hpar : prev.dir = d ↔ i % 2 = 0) :
    mark d tip L i last xs % 2 = 0 := by
  induction xs generalizing prev i last L with
  | nil => exact hlast
  | cons p ps ih =>
    obtain ⟨hlink, htail⟩ := List.isChain_cons_cons.mp ch
    have hneq : prev.dir ≠ p.dir := dir_next hlink
    have hpar' : p.dir = d ↔ (i + 1) % 2 = 0 := by
      cases h1 : prev.dir <;> cases h2 : p.dir <;> cases hd : d <;> simp_all <;> omega
    simp only [mark]
    split_ifs with h1 h2 h3
    · exact hlast
    · have hprev_d : prev.dir = d := other_dir hneq.symm h1
      have hi_even : i % 2 = 0 := hpar.mp hprev_d
      exact ih p.stop.pivot.extreme p (i + 1) i htail hi_even hpar'
    · exact ih L p (i + 1) last htail hlast hpar'
    · exact ih L p (i + 1) last htail hlast hpar'

theorem cutAt_bounds (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : Cut P)
    (hc : cutAt d f xs k = some c) :
    c.extra ≤ k ∧ c.extra ≤ xs.length ∧ c.head.start = f.start ∧ c.head.dir = f.dir := by
  unfold cutAt at hc
  generalize hj : mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = j at hc
  have hle : j ≤ (xs.take k).length := by
    have := mark_le d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) (by omega) (by omega)
    omega
  simp only [List.length_take] at hle
  by_cases hz : j = 0
  · subst hz
    simp only [ite_true, Pure.pure] at hc
    cases hc
    exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, rfl⟩
  · simp only [hz, ite_false, Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hc
    obtain ⟨p, _, g, hsp, hceq⟩ := hc
    cases hceq
    have hst := (splice_ends hsp).1
    exact ⟨by omega, by omega, hst, by simp only [Pen.dir, hst]⟩

theorem cutAt_even_chain (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : Cut P)
    (ch : (f :: xs).IsChain links) (hr : f.dir ≠ d) (hc : cutAt d f xs k = some c) :
    c.extra % 2 = 0 ∧ (c.apply xs).IsChain links := by
  unfold cutAt at hc
  generalize hj : mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = j at hc
  have hch_take : (f :: xs.take k).IsChain links := by
    have : (f :: xs).take (k + 1) = f :: xs.take k := rfl
    exact this ▸ ch.take (k + 1)
  have heven : j % 2 = 0 := by
    rw [← hj]
    exact mark_even d f.start.pivot.extreme f.stop.pivot.extreme f 1 0 (xs.take k)
      hch_take rfl (by simp [hr])
  by_cases hz : j = 0
  · subst hz
    simp only [ite_true, Pure.pure] at hc
    cases hc
    exact ⟨rfl, ch⟩
  · simp only [hz, ite_false, Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hc
    obtain ⟨p, hget, g, hsp, hceq⟩ := hc
    cases hceq
    refine ⟨heven, ?_⟩
    dsimp only [Cut.apply]
    obtain ⟨_, hstop⟩ := splice_ends hsp
    cases hdrop : xs.drop j with
    | nil => simp
    | cons q qs =>
      have hj1 : j = (j - 1) + 1 := by omega
      have hget' : xs[j - 1]? = some p := by
        rw [hj1] at hget
        simpa using hget
      have hdrop_prev : xs.drop (j - 1) = p :: q :: qs := by
        have h1 : xs.drop (j - 1) = p :: xs.drop ((j - 1) + 1) := by
          exact List.drop_eq_getElem_cons (by
            cases hlt : decide (j - 1 < xs.length)
            · simp [List.getElem?_eq_none (by simp at hlt; omega)] at hget'
            · simp at hlt; exact hlt) |>.trans (by
              have : xs[j - 1]'(by
                cases hlt : decide (j - 1 < xs.length)
                · simp [List.getElem?_eq_none (by simp at hlt; omega)] at hget'
                · simp at hlt; exact hlt) = p := by
                rw [List.getElem?_eq_getElem] at hget'; exact Option.some.inj hget'
              rw [this])
        rw [h1, ← hj1, hdrop]
      have hch_sub : (p :: q :: qs).IsChain links := by
        rw [← hdrop_prev]
        exact ch.tail.drop (j - 1)
      obtain ⟨hpq, hq_ch⟩ := List.isChain_cons_cons.mp hch_sub
      exact List.isChain_cons_cons.mpr ⟨by simpa only [links, hstop] using hpq, hq_ch⟩

theorem sweep_even (a : Pen P) (xs : List (Pen P)) :
    (sweep a xs).extra % 2 = 0 := by
  induction xs using List.twoStepInduction generalizing a with
  | nil => rfl
  | singleton _ => rfl
  | cons_cons x b bs ih _ =>
    simp only [sweep]
    split
    · cases splice? a b with
      | none => rfl
      | some g => have := ih g; simp; omega
    · rfl

theorem sweep_chain (a : Pen P) (xs : List (Pen P)) (ch : (a :: xs).IsChain links) :
    ((sweep a xs).apply xs).IsChain links := by
  induction xs using List.twoStepInduction generalizing a with
  | nil => exact ch
  | singleton _ => exact ch
  | cons_cons x b bs ih _ =>
    by_cases inc : a.range.contains b.range
    · simp only [sweep, ite_eq_left inc]
      cases sp : splice? a b with
      | none => exact ch
      | some g =>
        obtain ⟨_, hstop⟩ := splice_ends sp
        have hch_g : (g :: bs).IsChain links := by
          cases bs with
          | nil => simp
          | cons u us =>
            obtain ⟨bu, hu⟩ := List.isChain_cons_cons.mp ch.tail.tail
            exact List.isChain_cons_cons.mpr ⟨by simpa only [links, hstop] using bu, hu⟩
        simpa only [Cut.apply, List.drop_succ_cons] using ih g hch_g
    · simpa [sweep, inc, Cut.apply] using ch

theorem edit_len (j : Nat) (ps : List (Pen P)) :
    (edit j ps).1.length + (edit j ps).2 = ps.length := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => rfl
    | cons a as =>
      simp only [edit, Cut.apply, List.length_cons, List.length_drop]
      have := sweep_bound a as
      omega
  | succ j ih =>
    cases ps with
    | nil => rfl
    | cons a as =>
      simp only [edit, List.length_cons]
      have := ih as
      omega

theorem edit_even (j : Nat) (ps : List (Pen P)) :
    (edit j ps).2 % 2 = 0 := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => rfl
    | cons a as => exact sweep_even a as
  | succ j ih =>
    cases ps with
    | nil => rfl
    | cons a as => exact ih as

theorem edit_chain (j : Nat) (ps : List (Pen P)) (ch : ps.IsChain links) :
    (edit j ps).1.IsChain links ∧ (edit j ps).1.head?.map Pen.start = ps.head?.map Pen.start := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => exact ⟨ch, rfl⟩
    | cons a as =>
      exact ⟨sweep_chain a as ch, congrArg some (sweep_start a as)⟩
  | succ j ih =>
    cases ps with
    | nil => exact ⟨ch, rfl⟩
    | cons a as =>
      obtain ⟨hc, hs⟩ := ih as ch.tail
      simp only [edit]
      refine ⟨?_, rfl⟩
      cases hh : (edit j as).1 with
      | nil => simp
      | cons b bs =>
        cases as with
        | nil => simp [edit] at hh
        | cons x xs =>
          simp [hh] at hs
          exact List.isChain_cons_cons.mpr ⟨by simpa only [links, hs] using (List.isChain_cons_cons.mp ch).1, hh ▸ hc⟩

/-! ## 二、单步赢家提取引理（无几何前提） -/

private theorem atTime81_props (ps : List (Pen P)) (w : Win P)
    (hat : atTime81 0 0 ps = some w) :
    3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
    w.row.seg.firstPen = 0 ∧ w.row.endVertex = w.size ∧
    w.row.seg.endedBy.isSome ∧
    ∃ (a f : Pen P) (k : Nat),
      ps.head? = some a ∧
      w.row.seg.a = a ∧
      w.row.confirmIdx = some k ∧
      ps.drop w.size = f :: ps.drop (w.size + 1) ∧
      f.dir ≠ a.dir ∧
      k = ps.length - w.size - 1 ∧
      w.cut.head.start = f.start ∧
      w.cut.head.dir = f.dir ∧
      ((w.row.seg.endedBy = some .noGap ∧ w.cut.extra ≤ k ∧
          cutAt a.dir f (ps.drop (w.size + 1)) k = some w.cut) ∨
       (w.row.seg.endedBy ≠ some .noGap ∧ w.cut = ⟨f, 0⟩)) := by
  unfold atTime81 at hat
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
  obtain ⟨a, hhead, hfind⟩ := hat
  obtain ⟨n, hn_mem, hcand⟩ := List.exists_of_findSome?_eq_some hfind
  simp only [sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, hm_lt, rfl⟩ := hn_mem
  set n := 3 + 2 * m
  simp only [Option.bind_eq_some_iff] at hcand
  obtain ⟨r, hbrk, seg, hseg, f, hafter_h, hcut_all⟩ := hcand
  set k := (ps.drop n).length - 1
  have hseg_end : seg.endedBy = some r := segmentOfPens_endedBy 0 (some r) (ps.take n) seg hseg
  have hseg_first : seg.firstPen = 0 ∧ seg.a = a := by
    cases hps : ps with
    | nil => simp [hps] at hhead
    | cons p0 ps0 =>
      rw [hps] at hhead; cases hhead
      cases htk : (a :: ps0).take n with
      | nil => simp [htk] at hseg
      | cons x1 r1 =>
        cases r1 with
        | nil => simp [htk] at hseg
        | cons x2 r2 =>
          cases r2 with
          | nil => simp [htk] at hseg
          | cons x3 r3 =>
            have hx1 : x1 = a := by
              have h1 : (a :: ps0).take n = a :: ps0.take (n - 1) := by
                have : n = (n - 1) + 1 := by omega
                rw [this, List.take_succ_cons]
              rw [h1] at htk; exact (List.cons.inj htk).1.symm
            rw [hps, htk] at hseg
            simp only [segmentOfPens] at hseg
            split at hseg
            · cases hseg; exact ⟨rfl, hx1⟩
            · contradiction
  have hbrk_copy := hbrk
  unfold breakPure81 at hbrk_copy
  cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir (ps.take n))).getLast? with
  | none => simp [hlast] at hbrk_copy
  | some l =>
    rw [hlast] at hbrk_copy
    cases hdrop : ps.drop n with
    | nil => simp [hdrop] at hbrk_copy
    | cons f' r1 =>
      rw [hdrop] at hafter_h; cases hafter_h
      cases r1 with
      | nil => simp [hdrop] at hbrk_copy
      | cons s0 r2 =>
        cases r2 with
        | nil => simp [hdrop] at hbrk_copy
        | cons t0 rest =>
          rw [hdrop] at hbrk_copy
          dsimp only at hbrk_copy
          by_cases hg1 : (f.dir = a.dir || s0.dir ≠ a.dir || t0.dir = a.dir ||
              !decide (overlapsList f.range [s0.range, t0.range])) = true
          · rw [ite_eq_left hg1] at hbrk_copy; contradiction
          have hf_dir : f.dir ≠ a.dir := by intro heq; apply hg1; simp [heq]
          have hlen_drop : (ps.drop n).length = rest.length + 3 := by rw [hdrop]; simp
          have hn3 : n + 3 ≤ ps.length := by simp [List.length_drop] at hlen_drop; omega
          have htail_eq : ps.drop (n + 1) = s0 :: t0 :: rest := by
            have := congrArg List.tail hdrop
            simpa [List.tail_drop] using this
          have hk_eq : k = ps.length - n - 1 := by simp [k, List.length_drop]
          by_cases hr_ng : r = .noGap
          · subst hr_ng
            rw [ite_eq_left rfl] at hcut_all
            simp only [Option.bind_eq_some_iff] at hcut_all
            obtain ⟨c, hc, hw⟩ := hcut_all
            cases hw
            have hc_tail : cutAt a.dir f (ps.drop (n + 1)) k = some c := by
              have : (ps.drop n).tail = ps.drop (n + 1) := List.tail_drop
              rwa [this] at hc
            obtain ⟨hcle, _, hst, hdir⟩ := cutAt_bounds a.dir f (ps.drop (n + 1)) k c hc_tail
            refine ⟨by omega, by omega, hn3, hseg_first.1, by simp, by simp [hseg_end],
              a, f, k, hhead, hseg_first.2, rfl, by rw [hdrop, htail_eq], hf_dir, hk_eq, hst, hdir,
              Or.inl ⟨hseg_end, hcle, hc_tail⟩⟩
          · rw [ite_eq_right hr_ng] at hcut_all
            simp only [Option.bind_eq_some_iff] at hcut_all
            obtain ⟨c, hc, hw⟩ := hcut_all
            cases hc; cases hw
            refine ⟨by omega, by omega, hn3, hseg_first.1, by simp, by simp [hseg_end],
              a, f, k, hhead, hseg_first.2, rfl, by rw [hdrop, htail_eq], hf_dir, hk_eq, rfl, rfl,
              Or.inr ⟨by intro h; exact hr_ng (Option.some.inj (hseg_end.symm.trans h)), rfl⟩⟩

private theorem winner81_props (ps : List (Pen P)) (w : Win P)
    (hw : winner81 0 0 ps = some w) :
    3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
    w.row.seg.firstPen = 0 ∧ w.row.endVertex = w.size ∧
    w.row.seg.endedBy.isSome ∧
    ∃ (a f : Pen P) (k : Nat),
      ps.head? = some a ∧
      w.row.seg.a = a ∧
      w.row.confirmIdx = some k ∧
      ps.drop w.size = f :: ps.drop (w.size + 1) ∧
      f.dir ≠ a.dir ∧
      k ≤ ps.length - w.size - 1 ∧
      w.cut.head.start = f.start ∧
      w.cut.head.dir = f.dir ∧
      ((w.row.seg.endedBy = some .noGap ∧ w.cut.extra ≤ k ∧
          cutAt a.dir f (ps.drop (w.size + 1)) k = some w.cut) ∨
       (w.row.seg.endedBy ≠ some .noGap ∧ w.cut = ⟨f, 0⟩)) := by
  obtain ⟨t, ht_le, hat, _⟩ := (FM33.Stable.inits_clock ps (atTime81 0 0) w).mp hw
  obtain ⟨h3, hodd, hn3, hfp, hev, hsome, a, f, k, hhead, hsega, hci, hdrop_t, hfdir, hkeq, hst, hdir, hcut⟩ :=
    atTime81_props (ps.take t) w hat
  have ht_len : (ps.take t).length = t := List.length_take_of_le ht_le
  have hps_head : ps.head? = some a := by
    cases hps : ps with
    | nil => simp [hps] at hhead
    | cons p0 ps0 =>
      have ht_pos : 0 < t := by omega
      have htk : (p0 :: ps0).take t = p0 :: ps0.take (t - 1) := by
        have : t = (t - 1) + 1 := by omega
        rw [this, List.take_succ_cons]
      rw [hps, htk] at hhead; simpa using hhead
  have hdrop_ps : ps.drop w.size = f :: ps.drop (w.size + 1) := by
    have h1 : (ps.drop w.size).take (t - w.size) = f :: (ps.take t).drop (w.size + 1) := by
      simpa [List.drop_take] using hdrop_t
    cases hd : ps.drop w.size with
    | nil => simp [hd] at h1
    | cons f0 rest0 =>
      rw [hd] at h1
      have hsub : t - w.size = (t - w.size - 1) + 1 := by omega
      rw [hsub, List.take_succ_cons] at h1
      have hf0 : f0 = f := (List.cons.inj h1).1
      subst hf0
      have hrest0 : rest0 = ps.drop (w.size + 1) := by
        have := congrArg List.tail hd
        simpa [List.tail_drop] using this.symm
      rw [hrest0]
  have htail_take : (ps.take t).drop (w.size + 1) = (ps.drop (w.size + 1)).take k := by
    rw [List.drop_take]; congr 1; omega
  refine ⟨h3, hodd, by omega, hfp, hev, hsome, a, f, k, hps_head, hsega, hci, hdrop_ps, hfdir,
    by omega, hst, hdir, ?_⟩
  rcases hcut with ⟨hng, hle, hct⟩ | hother
  · left
    refine ⟨hng, hle, ?_⟩
    exact FM33.Absorb.B.cutAt_take_eq a.dir f (ps.drop (w.size + 1)) k w.cut (htail_take ▸ hct)
  · right; exact hother

theorem reduceB_len_step (ps : List (Pen P)) (w : Win P)
    (hw : winner81 0 0 ps = some w) :
    let k := w.row.confirmIdx.getD 0
    let (qs, h) := reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
    qs.length + w.size + w.cut.extra + h = ps.length ∧
    qs.length + 3 ≤ ps.length := by
  obtain ⟨h3, _, hn3, _, _, _, _, _, k, _, _, hci, _, _, hkle, _, _, hcut⟩ := winner81_props ps w hw
  simp only [hci, Option.getD_some]
  rcases hcut with ⟨hng, hcle, _⟩ | ⟨hne, hceq⟩
  · simp only [reduceB, hng, ite_true]
    have hlen := edit_len (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1)))
    simp only [Cut.apply, List.length_cons, List.length_drop] at hlen
    omega
  · simp only [reduceB, ite_eq_right hne, hceq, Cut.apply, List.drop_zero, List.length_cons, List.length_drop]
    omega

/-! ## 三、燃料无关性与确定性（B 项确定性） -/

/-- `walkB81` 燃料无关定理：只要燃料不少于当前笔列长度，输出完全由笔列决定，永不因燃料耗尽截断。 -/
theorem walkB81_fuel_indep (pos : Nat → Nat) (ps : List (Pen P)) (f₁ f₂ : Nat)
    (h₁ : ps.length ≤ f₁) (h₂ : ps.length ≤ f₂) :
    walkB81 pos ps f₁ = walkB81 pos ps f₂ := by
  induction f₁ generalizing pos ps f₂ with
  | zero =>
    have hnil : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    cases f₂ with
    | zero => rfl
    | succ g =>
      simp [walkB81, winner81, atTime81, openRow, sizes]
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hnil : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp [walkB81, winner81, atTime81, openRow, sizes]
    | succ f₂ =>
      simp only [walkB81]
      cases hw : winner81 0 0 ps with
      | none => rfl
      | some w =>
        have hstep := reduceB_len_step ps w hw
        dsimp only at hstep
        congr 1
        exact ih _ _ f₂ (by omega) (by omega)

/-- 组合候选确定性定理：相同输入必得唯一输出，且与 `walkB81` 的任意充足燃料等价。 -/
theorem combo_deterministic (pens : List (Pen P)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    walkB81 (start + ·) (pens.drop start) fuel = traceB81 pens start :=
  walkB81_fuel_indep (start + ·) (pens.drop start) fuel (pens.drop start).length hf (le_refl _)

/-! ## 四、坐标映射不变式与良构定理（B 项良构性） -/

/-- 坐标回填函数 `pos` 在当前笔列长度 `psLen` 下的不变式（无奇偶版，无链前提）。 -/
structure PosInvBase (pensLen : Nat) (pos : Nat → Nat) (psLen : Nat) : Prop where
  step : ∀ u v, u ≤ v → v ≤ psLen → pos u + (v - u) ≤ pos v
  bound : ∀ v, v ≤ psLen → pos v ≤ pensLen

/-- 完整坐标不变式：在 `PosInvBase` 基础上增加奇偶保持（用于证明原始笔数为奇数）。 -/
structure PosInv (pensLen : Nat) (pos : Nat → Nat) (psLen : Nat) : Prop extends PosInvBase pensLen pos psLen where
  parity : ∀ v, v ≤ psLen → (pos v - pos 0) % 2 = v % 2

private theorem posInvBase_shift {pensLen psLen n e j h qsLen : Nat} {pos : Nat → Nat}
    (hp : PosInvBase pensLen pos psLen)
    (hlen : qsLen + n + e + h = psLen)
    (hmid : (e = 0 ∧ h = 0) ∨ e + j ≤ psLen - n) :
    PosInvBase pensLen (shift pos n e j h) qsLen := by
  have hmap_le : ∀ v, v ≤ qsLen →
      n + v + (if 0 < v then e else 0) + (if j < v then h else 0) ≤ psLen := by
    intro v hv
    rcases hmid with ⟨rfl, rfl⟩ | hej
    · simp; omega
    · by_cases hv0 : 0 < v
      · by_cases hvj : j < v
        · simp only [hv0, hvj, ite_true]; omega
        · simp only [hv0, hvj, ite_true, ite_false]; omega
      · simp only [hv0, ite_false]
        have hvz : v = 0 := by omega
        subst hvz; simp; omega
  refine ⟨?_, ?_⟩
  · intro u v huv hv
    dsimp only [shift]
    set gu := n + u + (if 0 < u then e else 0) + (if j < u then h else 0)
    set gv := n + v + (if 0 < v then e else 0) + (if j < v then h else 0)
    have hguv : gu + (v - u) ≤ gv := by
      dsimp only [gu, gv]
      by_cases hu0 : 0 < u <;> by_cases hv0 : 0 < v <;>
        by_cases huj : j < u <;> by_cases hvj : j < v <;> simp_all <;> omega
    have hgv_le : gv ≤ psLen := hmap_le v hv
    have h1 := hp.step gu gv (by omega) hgv_le
    omega
  · intro v hv
    exact hp.bound _ (hmap_le v hv)

private theorem posInv_shift {pensLen psLen n e j h qsLen : Nat} {pos : Nat → Nat}
    (hp : PosInv pensLen pos psLen)
    (hlen : qsLen + n + e + h = psLen)
    (hmid : (e = 0 ∧ h = 0) ∨ e + j ≤ psLen - n)
    (he : e % 2 = 0) (hh : h % 2 = 0) :
    PosInv pensLen (shift pos n e j h) qsLen := by
  have hbase := posInvBase_shift hp.toPosInvBase hlen hmid
  refine ⟨hbase, ?_⟩
  intro v hv
  dsimp only [shift]
  set g0 := n + 0 + (if 0 < 0 then e else 0) + (if j < 0 then h else 0)
  set gv := n + v + (if 0 < v then e else 0) + (if j < v then h else 0)
  have hg0 : g0 = n := by simp [g0]
  have hgv_le : gv ≤ psLen := by
    rcases hmid with ⟨rfl, rfl⟩ | hej
    · dsimp only [gv]; simp; omega
    · dsimp only [gv]
      by_cases hv0 : 0 < v <;> by_cases hvj : j < v <;> simp_all <;> omega
  have hstep1 := hp.step 0 g0 (Nat.zero_le _) (by omega)
  have hstep2 := hp.step g0 gv (by dsimp only [g0, gv]; split_ifs <;> omega) hgv_le
  have hp0 := hp.parity g0 (by omega)
  have hpv := hp.parity gv hgv_le
  have hdiff : (gv - g0) % 2 = v % 2 := by
    rw [hg0]
    dsimp only [gv]
    split_ifs <;> omega
  omega

private theorem openRow_props (ps : List (Pen P)) (r : Row P)
    (ho : openRow 0 0 ps = some r) :
    3 ≤ r.endVertex ∧ r.endVertex % 2 = 1 ∧ r.endVertex ≤ ps.length ∧
    r.seg.firstPen = 0 ∧ r.seg.endedBy = none ∧
    ∃ a, ps.head? = some a ∧ r.seg.a = a := by
  unfold openRow at ho
  obtain ⟨n, hn_mem, hmap⟩ := List.exists_of_findSome?_eq_some ho
  simp only [List.mem_reverse, sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, hm_lt, rfl⟩ := hn_mem
  obtain ⟨seg, hseg, hreq⟩ := Option.map_eq_some_iff.mp hmap
  subst r
  have hseg_end : seg.endedBy = none := segmentOfPens_endedBy 0 none (ps.take (3 + 2 * m)) seg hseg
  have hn_le : 3 + 2 * m ≤ ps.length := by omega
  cases hps : ps with
  | nil => simp [hps] at hn_le
  | cons a ps0 =>
    have htk : (a :: ps0).take (3 + 2 * m) = a :: ps0.take (2 + 2 * m) := by
      have : 3 + 2 * m = (2 + 2 * m) + 1 := by omega
      rw [this, List.take_succ_cons]
    rw [hps, htk] at hseg
    cases hr1 : ps0.take (2 + 2 * m) with
    | nil => rw [hr1] at hseg; simp [segmentOfPens] at hseg
    | cons b r2 =>
      cases r2 with
      | nil => rw [hr1] at hseg; simp [segmentOfPens] at hseg
      | cons c more =>
        rw [hr1] at hseg
        simp only [segmentOfPens] at hseg
        split at hseg
        · cases hseg
          exact ⟨by omega, by omega, by simpa [hps] using hn_le, rfl, rfl, a, rfl, rfl⟩
        · contradiction

/-- 无链前提的 `walkB81` 基础良构性质。 -/
theorem walkB81_wellformed_base (pensLen : Nat) (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (hp : PosInvBase pensLen pos ps.length) :
    let rs := walkB81 pos ps fuel
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      pos 0 ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧ r.endVertex ≤ pensLen) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = pos 0) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  induction fuel generalizing pos ps with
  | zero => simp [walkB81]
  | succ f ih =>
    simp only [walkB81]
    cases hw : winner81 0 0 ps with
    | none =>
      cases ho : openRow 0 0 ps with
      | none => simp
      | some r =>
        obtain ⟨h3, _, hle, hfp, _, _⟩ := openRow_props ps r ho
        have hstep := hp.step 0 r.endVertex (Nat.zero_le _) hle
        have hbd := hp.bound r.endVertex hle
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton,
          List.isChain_singleton, List.head?_cons, List.dropLast_singleton,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        refine ⟨?_, rfl⟩
        rintro _ rfl
        have heven := r.seg.evenTail
        exact ⟨by omega, by omega, le_rfl, by simp [rowAt]; omega, by simpa [rowAt] using hbd⟩
    | some w =>
      obtain ⟨h3, _, hn3, _, hev, hsome, a, f0, k, _, _, hci, _, _, hkle, _, _, hcut⟩ := winner81_props ps w hw
      have hlen := reduceB_len_step ps w hw
      dsimp only at hlen
      set qs := (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).1
      set h := (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).2
      have hmid : (w.cut.extra = 0 ∧ h = 0) ∨ w.cut.extra + (k - w.cut.extra) ≤ ps.length - w.size := by
        rcases hcut with ⟨_, hcle, _⟩ | ⟨hne, hceq⟩
        · right; omega
        · left
          refine ⟨by rw [hceq], ?_⟩
          simp only [h, hci, Option.getD_some, reduceB, ite_eq_right hne]
      have hp' : PosInvBase pensLen (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs.length :=
        posInvBase_shift hp (by simpa [qs, h, hci] using hlen.1) hmid
      have hshift0 : shift pos w.size w.cut.extra (k - w.cut.extra) h 0 = pos w.size := by
        simp [shift]
      have hrec := ih (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs hp'
      dsimp only at hrec
      obtain ⟨hall_tl, hch_tl, hhd_tl, hdl_tl⟩ := hrec
      have hstep0 : pos 0 + w.size ≤ pos w.size := by
        simpa using hp.step 0 w.size (Nat.zero_le _) (by omega)
      have hbd0 : pos w.size ≤ pensLen := hp.bound w.size (by omega)
      have hhd_eq : (rowAt pos w.row).seg.firstPen = pos 0 ∧ (rowAt pos w.row).endVertex = pos w.size := by
        simp [rowAt, hev]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · have heven := w.row.seg.evenTail
          exact ⟨by omega, by omega, by simp [rowAt], by rw [hhd_eq.1, hhd_eq.2]; omega, by rw [hhd_eq.2]; exact hbd0⟩
        · obtain ⟨ha, hb, hc, hd, he⟩ := hall_tl r hmem
          rw [hshift0] at hc
          exact ⟨ha, hb, by omega, hd, he⟩
      · cases htl : walkB81 (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs f with
        | nil => simp
        | cons r2 rs2 =>
          rw [htl] at hch_tl hhd_tl
          have hr2_fp : r2.seg.firstPen = pos w.size := by
            rw [← hshift0]; exact hhd_tl r2 (by simp)
          exact List.isChain_cons_cons.mpr ⟨by rw [hhd_eq.2, hr2_fp], hch_tl⟩
      · intro r hr
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
        subst hr; exact hhd_eq.1
      · intro r hr
        cases htl : walkB81 (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs f with
        | nil => simp [htl] at hr
        | cons r2 rs2 =>
          rw [htl] at hr hdl_tl
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil r2 rs2), List.mem_cons] at hr
          rcases hr with rfl | hmem
          · simpa [rowAt] using hsome
          · exact hdl_tl r hmem

/-- 共端链下的 `walkB81` 完整良构性质：补充原始笔数恒为奇数与相邻段方向严格交替。 -/
theorem walkB81_wellformed_chain (pensLen : Nat) (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat)
    (ch : ps.IsChain links) (hp : PosInv pensLen pos ps.length) :
    let rs := walkB81 pos ps fuel
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      pos 0 ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ pensLen) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = pos 0 ∧ ps.head?.map Pen.dir = some r.seg.a.dir) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  induction fuel generalizing pos ps with
  | zero => simp [walkB81]
  | succ f ih =>
    simp only [walkB81]
    cases hw : winner81 0 0 ps with
    | none =>
      cases ho : openRow 0 0 ps with
      | none => simp
      | some r =>
        obtain ⟨h3, hodd, hle, _, _, a, hhead, hsega⟩ := openRow_props ps r ho
        have hstep := hp.step 0 r.endVertex (Nat.zero_le _) hle
        have hbd := hp.bound r.endVertex hle
        have hpar := hp.parity r.endVertex hle
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton,
          List.isChain_singleton, List.head?_cons, List.dropLast_singleton,
          List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        refine ⟨?_, ?_⟩
        · rintro _ rfl
          have heven := r.seg.evenTail
          exact ⟨by omega, by omega, le_rfl, by simp [rowAt]; omega,
            by simp only [rowAt]; omega, by simpa [rowAt] using hbd⟩
        · intro r' hr'
          simp only [Option.mem_def, Option.some.injEq] at hr'
          subst hr'
          exact ⟨rfl, by simp [rowAt, hhead, hsega]⟩
    | some w =>
      obtain ⟨h3, hodd, hn3, _, hev, hsome, a, f0, k, hhead, hsega, hci, hdrop, hfdir, hkle, hst, hdir, hcut⟩ :=
        winner81_props ps w hw
      have hlen := reduceB_len_step ps w hw
      dsimp only at hlen
      set qs := (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).1
      set h := (reduceB w.cut w.row.seg.endedBy (w.row.confirmIdx.getD 0) (ps.drop (w.size + 1))).2
      have hch_f : (f0 :: ps.drop (w.size + 1)).IsChain links := hdrop ▸ ch.drop w.size
      have ⟨he_even, hh_even, hch_qs, hqs_dir, hmid⟩ :
          w.cut.extra % 2 = 0 ∧ h % 2 = 0 ∧ qs.IsChain links ∧
          qs.head?.map Pen.dir = some f0.dir ∧
          ((w.cut.extra = 0 ∧ h = 0) ∨ w.cut.extra + (k - w.cut.extra) ≤ ps.length - w.size) := by
        rcases hcut with ⟨hng, hcle, hct⟩ | ⟨hne, hceq⟩
        · obtain ⟨he2, hch_app⟩ := cutAt_even_chain a.dir f0 (ps.drop (w.size + 1)) k w.cut hch_f hfdir hct
          obtain ⟨hch_ed, hhd_ed⟩ := edit_chain (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1))) hch_app
          have hhd_dir : qs.head?.map Pen.dir = some f0.dir := by
            have h1 : qs.head?.map Pen.start = some f0.start := by
              simpa [qs, hci, reduceB, hng, Cut.apply, hst] using hhd_ed
            have h2 := congrArg (Option.map (fun (s : RetainedFractal P) =>
              if s.pivot.kind = .bottom then Dir.up else Dir.down)) h1
            simpa [Option.map_map, Function.comp_def, Pen.dir] using h2
          exact ⟨he2, by simpa [h, hci, reduceB, hng] using edit_even (k - w.cut.extra) _,
            by simpa [qs, hci, reduceB, hng] using hch_ed, hhd_dir, Or.inr (by omega)⟩
        · have hqs_eq : qs = f0 :: ps.drop (w.size + 1) := by
            simp [qs, hci, reduceB, ite_eq_right hne, hceq, Cut.apply]
          have hh_eq : h = 0 := by simp [h, hci, reduceB, ite_eq_right hne]
          exact ⟨by simp [hceq], by simp [hh_eq], hqs_eq ▸ hch_f, by simp [hqs_eq],
            Or.inl ⟨by simp [hceq], hh_eq⟩⟩
      have hp' : PosInv pensLen (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs.length :=
        posInv_shift hp (by simpa [qs, h, hci] using hlen.1) hmid he_even hh_even
      have hshift0 : shift pos w.size w.cut.extra (k - w.cut.extra) h 0 = pos w.size := by
        simp [shift]
      have hrec := ih (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs hch_qs hp'
      dsimp only at hrec
      obtain ⟨hall_tl, hch_tl, hhd_tl, hdl_tl⟩ := hrec
      have hstep0 : pos 0 + w.size ≤ pos w.size := by
        simpa using hp.step 0 w.size (Nat.zero_le _) (by omega)
      have hbd0 : pos w.size ≤ pensLen := hp.bound w.size (by omega)
      have hpar0 : (pos w.size - pos 0) % 2 = 1 := by
        have := hp.parity w.size (by omega); omega
      have hhd_eq : (rowAt pos w.row).seg.firstPen = pos 0 ∧ (rowAt pos w.row).endVertex = pos w.size := by
        simp [rowAt, hev]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hmem
        · have heven := w.row.seg.evenTail
          exact ⟨by omega, by omega, by simp [rowAt], by rw [hhd_eq.1, hhd_eq.2]; omega,
            by rw [hhd_eq.1, hhd_eq.2]; exact hpar0, by rw [hhd_eq.2]; exact hbd0⟩
        · obtain ⟨ha, hb, hc, hd, he, hf'⟩ := hall_tl r hmem
          rw [hshift0] at hc
          exact ⟨ha, hb, by omega, hd, he, hf'⟩
      · cases htl : walkB81 (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs f with
        | nil => simp
        | cons r2 rs2 =>
          rw [htl] at hch_tl hhd_tl
          obtain ⟨hr2_fp, hr2_dir⟩ := hhd_tl r2 (by simp)
          rw [hshift0] at hr2_fp
          rw [hqs_dir] at hr2_dir
          have hr2_dir_eq : r2.seg.a.dir = f0.dir := (Option.some.inj hr2_dir).symm
          exact List.isChain_cons_cons.mpr ⟨⟨by rw [hhd_eq.2, hr2_fp],
            by simp only [rowAt, hsega, hr2_dir_eq]; exact hfdir.symm⟩, hch_tl⟩
      · intro r hr
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
        subst hr
        exact ⟨hhd_eq.1, by simp [rowAt, hhead, hsega]⟩
      · intro r hr
        cases htl : walkB81 (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs f with
        | nil => simp [htl] at hr
        | cons r2 rs2 =>
          rw [htl] at hr hdl_tl
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil r2 rs2), List.mem_cons] at hr
          rcases hr with rfl | hmem
          · simpa [rowAt] using hsome
          · exact hdl_tl r hmem

/-- 组合候选无条件良构定理（无需共端链或几何前提）：
覆盖 `[start, endVertex] ⊆ [start, pens.length]`、每段至少三笔（内部与原始跨度均成立）、
内部奇数笔、相邻首尾相接、首段起于 `start`、仅末段可开放。 -/
theorem combo_wellformed_uncond (pens : List (Pen P)) (start : Nat) (hstart : start ≤ pens.length) :
    let rs := traceB81 pens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧ r.endVertex ≤ pens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  have hp : PosInvBase pens.length (start + ·) (pens.drop start).length :=
    ⟨fun u v huv _ => by omega, fun v hv => by simp [List.length_drop] at hv; omega⟩
  simpa [traceB81] using walkB81_wellformed_base pens.length (start + ·) (pens.drop start) (pens.drop start).length hp

/-- 组合候选完整良构定理（仅需共端链，无需几何前提）：
除上述性质外，进一步保证每段覆盖的原始笔数恒为奇数，且相邻段方向严格交替。 -/
theorem combo_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hstart : start ≤ pens.length) :
    let rs := traceB81 pens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ pens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome) := by
  have hp : PosInv pens.length (start + ·) (pens.drop start).length :=
    ⟨⟨fun u v huv _ => by omega, fun v hv => by simp [List.length_drop] at hv; omega⟩,
     fun v _ => by simp⟩
  have h := walkB81_wellformed_chain pens.length (start + ·) (pens.drop start) (pens.drop start).length
    (ch.drop start) hp
  exact ⟨h.1, h.2.1, fun r hr => (h.2.2.1 r hr).1, h.2.2.2⟩

end FM33.Combo.WellFormed

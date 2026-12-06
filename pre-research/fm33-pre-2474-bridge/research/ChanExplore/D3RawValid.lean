import ChanExplore.RawValid
import ChanExplore.ComboGateWellFormed
import ChanExplore.ComboStable

namespace FM33.Step4.D3

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33 (elem fits links geometry near far fracIdx observeBreakFractal T2 fracIdx_spec)
open FM33.Absorb (Cut Row Win sizes mark cutAt reduce splice? openRow
  pen_sep dir_next other_dir skips locate_all cut_located cutAt_exists)
open FM33.Absorb.B (shift rowAt splice_ends bridge step_good
  observeBreakFractal_kind segmentOfPens_endedBy short_obs_none cutAt_take_eq
  geometry_both_of_A2 frac_last)
open FM33.Combo (observeBreakFractal81 breakPure81 atTime81 winner81)
open FM33.Combo.WellFormed (PosInvBase PosInv cutAt_bounds cutAt_even_chain)
open FM33.Combo.Stable (observeBreakFractal81_noGap_eq observeBreakFractal81_kind rewrite_tail_no_winner81)
open FM33.Combo.Variants (sweep1 edit1 reduceB1 traceD3 walkBWith traceBWith)
open FM33.ComboGate (PenMapInv)
open FM33.Table2474 (SegRow projRows)
open FM33.Step4 (rawSlice RawSegValid RawValid RawValidAll RawStartOverlap
  segmentOfPens_spec segmentOfPens_raw_of_parts rawValid_of_rawValidAll)
variable {P : Type _} [LinearOrder P]

/-!
# D3 变体（确认笔只并紧邻一根 `sweep1`）的 `RawValidAll` 一般定理

核心结论：对任意满足共端链（`pens.IsChain links`）与双向几何（`∀ d, geometry d pens`）的原始笔列
及任意合法起点 `start ≤ pens.length`，`traceD3 pens start` 输出的全部段（含未完成末段）
其覆盖的原始笔切片均通过主干 `segmentOfPens`。

证明骨架（二态闭合不变式 `D3Inv`）：
- 态 S0：工作列中下标 `≥ 3` 的笔全为未约化的原始单笔。
- 态 S1：工作列中下标 `≥ 3` 里至多存在唯一一根偶数下标 `j ≥ 4` 的单次 `sweep1` 合并笔 `cX`，
  且 `0..j` 具 `u0 :: (mid ++ s :: cX :: tail)` 之 `skips` 结构（其余下标 `≥ 3` 全为原始单笔）。
- 每步转移：
  1. 若切点在 `j - 1` 之前：`f, s, t` 全在原始区；`mid` 上端全锁死在 `tip` 迫使无缺口且
     `mark` 必然至少吞到 `s`，将旧 `cX` 压入下标 `≤ 1` 或直接吞掉；
  2. 若切点恰在 `s`（下标 `j - 1`）：若原始前三笔无公共交，则单次 `sweep1` 合并笔 `cX` 的止端
     仍严格越过 `s.start`，导致 `observeBreakFractal81` 首步直接返回 `none`，矛盾；故必有公共交，
     且下一步 `cX` 落入下标 `≤ 1` 或被吞掉；
  3. 若切点在 `j + 1` 及以后：`cX` 留在历史段内，后缀全为原始笔；
  4. 本步确认笔（由 `rewrite_tail_no_winner81` 必在 `cX` 之后，落于原始后缀）经 `edit1` 至多产生一根
     新的单次 `sweep1` 合并笔，若其下标 `≤ 2` 或未合并回态 S0，若下标 `≥ 4` 且合并则进入态 S1。
-/

/-! ## 一、`sweep1` / `edit1` / `reduceB1` 基础性质 -/

theorem sweep1_bound (a : Pen P) (xs : List (Pen P)) :
    (sweep1 a xs).extra ≤ xs.length := by
  cases xs with
  | nil => simp [sweep1]
  | cons x rest =>
    cases rest with
    | nil => simp [sweep1]
    | cons b bs =>
      simp only [sweep1]
      by_cases inc : a.range.contains b.range
      · rw [ite_eq_left inc]; cases splice? a b <;> simp
      · rw [ite_eq_right inc]; simp

theorem sweep1_even (a : Pen P) (xs : List (Pen P)) :
    (sweep1 a xs).extra % 2 = 0 := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [sweep1]
      by_cases inc : a.range.contains b.range
      · rw [ite_eq_left inc]; cases splice? a b <;> simp
      · rw [ite_eq_right inc]; simp

theorem sweep1_start (a : Pen P) (xs : List (Pen P)) :
    (sweep1 a xs).head.start = a.start := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [sweep1]
      by_cases inc : a.range.contains b.range
      · rw [ite_eq_left inc]
        cases hsp : splice? a b with
        | none => rfl
        | some g => exact (splice_ends hsp).1
      · rw [ite_eq_right inc]

theorem sweep1_stop_pivot (a : Pen P) (xs : List (Pen P)) :
    ∃ p, (a :: xs)[(sweep1 a xs).extra]? = some p ∧ (sweep1 a xs).head.stop.pivot = p.stop.pivot := by
  cases xs with
  | nil => exact ⟨a, rfl, rfl⟩
  | cons x rest =>
    cases rest with
    | nil => exact ⟨a, rfl, rfl⟩
    | cons b bs =>
      simp only [sweep1]
      by_cases inc : a.range.contains b.range
      · rw [ite_eq_left inc]
        cases hsp : splice? a b with
        | none => exact ⟨a, rfl, rfl⟩
        | some g => exact ⟨b, rfl, (splice_ends hsp).2⟩
      · rw [ite_eq_right inc]; exact ⟨a, rfl, rfl⟩

theorem sweep1_cases (a : Pen P) (xs : List (Pen P)) :
    sweep1 a xs = ⟨a, 0⟩ ∨
    ∃ x b bs g, xs = x :: b :: bs ∧ a.range.contains b.range ∧ splice? a b = some g ∧
      sweep1 a xs = ⟨g, 2⟩ := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons x rest =>
    cases rest with
    | nil => exact Or.inl rfl
    | cons b bs =>
      simp only [sweep1]
      by_cases inc : a.range.contains b.range
      · rw [ite_eq_left inc]
        cases hsp : splice? a b with
        | none => exact Or.inl rfl
        | some g => exact Or.inr ⟨x, b, bs, g, rfl, inc, hsp, rfl⟩
      · rw [ite_eq_right inc]; exact Or.inl rfl

theorem sweep1_good (d : Dir) (a : Pen P) (xs : List (Pen P))
    (ch : (a :: xs).IsChain links) (hg : geometry d (a :: xs)) :
    ((sweep1 a xs).apply xs).IsChain links ∧ geometry d ((sweep1 a xs).apply xs) := by
  rcases sweep1_cases a xs with h0 | ⟨x, b, bs, g, rfl, inc, hsp, h2⟩
  · simpa [h0, Cut.apply] using And.intro ch hg
  · rw [h2]
    simpa [Cut.apply] using step_good d ch hg inc hsp

theorem edit1_len (j : Nat) (ps : List (Pen P)) :
    (edit1 j ps).1.length + (edit1 j ps).2 = ps.length := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => rfl
    | cons a as =>
      simp only [edit1, Cut.apply, List.length_cons, List.length_drop]
      have := sweep1_bound a as
      omega
  | succ j ih =>
    cases ps with
    | nil => rfl
    | cons a as =>
      simp only [edit1, List.length_cons]
      have := ih as
      omega

theorem edit1_even (j : Nat) (ps : List (Pen P)) :
    (edit1 j ps).2 % 2 = 0 := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => rfl
    | cons a as => exact sweep1_even a as
  | succ j ih =>
    cases ps with
    | nil => rfl
    | cons a as => exact ih as

theorem edit1_good (d : Dir) (j : Nat) (ps : List (Pen P))
    (ch : ps.IsChain links) (hg : geometry d ps) :
    (edit1 j ps).1.IsChain links ∧ geometry d (edit1 j ps).1 ∧
    (edit1 j ps).1.head?.map Pen.start = ps.head?.map Pen.start := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => exact ⟨ch, hg, rfl⟩
    | cons a xs =>
      obtain ⟨c, g⟩ := sweep1_good d a xs ch hg
      exact ⟨c, g, congrArg some (sweep1_start a xs)⟩
  | succ j ih =>
    cases ps with
    | nil => exact ⟨ch, hg, rfl⟩
    | cons a xs =>
      obtain ⟨c, g, s⟩ := ih xs ch.tail (fun p hp => hg p (by simp [hp]))
      simp only [edit1]
      refine ⟨?_, ?_, rfl⟩
      · cases hh : (edit1 j xs).1 with
        | nil => simp
        | cons b bs =>
          cases xs with
          | nil => simp [edit1] at hh
          | cons x xs =>
            simp [hh] at s
            exact List.isChain_cons_cons.mpr ⟨by simpa only [links, s] using (List.isChain_cons_cons.mp ch).1, hh ▸ c⟩
      · intro p hp r
        rcases List.mem_cons.mp hp with rfl | mem
        · exact hg p (by simp) r
        · exact g p mem r

theorem edit1_append (pre : List (Pen P)) (a : Pen P) (rest : List (Pen P)) :
    edit1 pre.length (pre ++ a :: rest) =
      (pre ++ (sweep1 a rest).apply rest, (sweep1 a rest).extra) := by
  induction pre with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.length_cons, List.cons_append, edit1, ih]

private theorem edit1_get_endpoints (j : Nat) (as : List (Pen P)) :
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

private theorem cutAt_stop_pivot' {d : Dir} {f : Pen P} {xs : List (Pen P)} {k : Nat} {c : Cut P}
    (hc : cutAt d f xs k = some c) :
    ∃ p, (f :: xs)[c.extra]? = some p ∧ c.head.stop.pivot = p.stop.pivot := by
  unfold cutAt at hc
  generalize hj : mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = j at hc
  by_cases hz : j = 0
  · subst hz
    simp only [ite_true, Pure.pure] at hc
    cases hc
    exact ⟨f, rfl, rfl⟩
  · simp only [hz, ite_false, Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hc
    obtain ⟨p, hget, g, hsp, hceq⟩ := hc
    cases hceq
    exact ⟨p, hget, (splice_ends hsp).2⟩

private theorem posInv_shift_d3 {pensLen psLen n e j h qsLen : Nat} {pos : Nat → Nat}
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

private theorem penMapInv_reduceB1 {origPens ps : List (Pen P)} {pos : Nat → Nat}
    {a f0 : Pen P} {n k : Nat} {r : SegTermKind} {c : Cut P}
    (hm : PenMapInv origPens pos ps)
    (hch_f : (f0 :: ps.drop (n + 1)).IsChain links)
    (hdrop : ps.drop n = f0 :: ps.drop (n + 1))
    (hfdir : f0.dir ≠ a.dir)
    (hn3 : n + 3 ≤ ps.length)
    (hkle : k ≤ ps.length - n - 1)
    (hcut : (r = .noGap ∧ c.extra ≤ k ∧ cutAt a.dir f0 (ps.drop (n + 1)) k = some c) ∨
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
    · obtain ⟨he2, _⟩ := cutAt_even_chain a.dir f0 xs k c hch_f hfdir hct
      obtain ⟨_, _, hst, _⟩ := cutAt_bounds a.dir f0 xs k c hct
      have hstp := cutAt_stop_pivot' hct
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
    posInv_shift_d3 hm.toPosInv hlen_eq hmid hce_even hh_even
  have hget_fxs : ∀ u, (f0 :: xs)[u]? = ps[n + u]? := by
    intro u
    rw [← hdrop, List.getElem?_drop]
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
      obtain ⟨⟨q1, hq1, hs1⟩, ⟨q2, hq2, hs2⟩⟩ := edit1_get_endpoints (k - c.extra) (c.apply xs) v p hp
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

/-! ## 二、核心几何杀招：单次 `sweep1` 在原始前三笔无公共交时必触发首步新极值作废 -/

/-- 若连续四笔 `s, a, x, b` 满足共端链与双向几何，且原始前三笔 `s, a, x` 无公共交，
则将 `a` 与 `b` 经单次 `sweep1` 合并得到的 `cX`，其止端价必然严格沿 `s.dir.flip` 越过 `s` 的起端价。 -/
theorem advances_of_no_overlap_sweep1 {s a x b cX : Pen P}
    (ch : ([s, a, x, b]).IsChain links)
    (hg : ∀ d', geometry d' [s, a, x, b])
    (hno : ¬ overlapsList s.range [a.range, x.range])
    (hsp : splice? a b = some cX) :
    advances s.dir.flip s.start.pivot.extreme cX.stop.pivot.extreme = true := by
  obtain ⟨hsa, hch1⟩ := List.isChain_cons_cons.mp ch
  obtain ⟨hax, hch2⟩ := List.isChain_cons_cons.mp hch1
  obtain ⟨hxb, _⟩ := List.isChain_cons_cons.mp hch2
  have ha_dir : a.dir = s.dir.flip := by
    have hne := dir_next hsa
    cases hs : s.dir <;> cases ha : a.dir <;> simp_all [Dir.flip]
  have hx_dir : x.dir = s.dir := by
    have hne := dir_next hax
    cases hs : s.dir <;> cases ha : a.dir <;> cases hx : x.dir <;> simp_all [Dir.flip]
  have hb_dir : b.dir = s.dir.flip := by
    have hne := dir_next hxb
    cases hs : s.dir <;> cases hx : x.dir <;> cases hb : b.dir <;> simp_all [Dir.flip]
  have hfit_s : fits s.dir.flip s := hg s.dir.flip s (by simp) (by cases s.dir <;> decide)
  have hfit_a : fits s.dir a := hg s.dir a (by simp) (by rw [ha_dir]; cases s.dir <;> decide)
  have hfit_x : fits s.dir.flip x := hg s.dir.flip x (by simp) (by rw [hx_dir]; cases s.dir <;> decide)
  have hfit_b : fits s.dir b := hg s.dir b (by simp) (by rw [hb_dir]; cases s.dir <;> decide)
  have hcX_stop : cX.stop.pivot = b.stop.pivot := (splice_ends hsp).2
  change s.stop.pivot = a.start.pivot at hsa
  change a.stop.pivot = x.start.pivot at hax
  change x.stop.pivot = b.start.pivot at hxb
  rw [hcX_stop]
  have hs_ord := s.range.ordered
  have ha_ord := a.range.ordered
  have hx_ord := x.range.ordered
  have hb_ord := b.range.ordered
  cases hd : s.dir with
  | up =>
    have hs1 : s.range.lo = s.start.pivot.extreme ∧ s.range.hi = s.stop.pivot.extreme := by
      simpa [fits, near, far, hd, Dir.flip] using hfit_s
    have ha1 : a.range.hi = a.start.pivot.extreme ∧ a.range.lo = a.stop.pivot.extreme := by
      simpa [fits, near, far, hd] using hfit_a
    have hx1 : x.range.lo = x.start.pivot.extreme ∧ x.range.hi = x.stop.pivot.extreme := by
      simpa [fits, near, far, hd, Dir.flip] using hfit_x
    have hb1 : b.range.hi = b.start.pivot.extreme ∧ b.range.lo = b.stop.pivot.extreme := by
      simpa [fits, near, far, hd] using hfit_b
    have hno' : ¬ (max s.range.lo (max a.range.lo x.range.lo) ≤ min s.range.hi (min a.range.hi x.range.hi)) := by
      simpa [overlapsList, List.foldl] using hno
    simp only [advances, Dir.flip]
    grind
  | down =>
    have hs1 : s.range.hi = s.start.pivot.extreme ∧ s.range.lo = s.stop.pivot.extreme := by
      simpa [fits, near, far, hd, Dir.flip] using hfit_s
    have ha1 : a.range.lo = a.start.pivot.extreme ∧ a.range.hi = a.stop.pivot.extreme := by
      simpa [fits, near, far, hd] using hfit_a
    have hx1 : x.range.hi = x.start.pivot.extreme ∧ x.range.lo = x.stop.pivot.extreme := by
      simpa [fits, near, far, hd, Dir.flip] using hfit_x
    have hb1 : b.range.lo = b.start.pivot.extreme ∧ b.range.hi = b.stop.pivot.extreme := by
      simpa [fits, near, far, hd] using hfit_b
    have hno' : ¬ (max s.range.lo (max a.range.lo x.range.lo) ≤ min s.range.hi (min a.range.hi x.range.hi)) := by
      simpa [overlapsList, List.foldl] using hno
    simp only [advances, Dir.flip]
    grind

/-- 首笔反向笔 `cX` 若已沿段方向 `d2` 严格越过转折价 `tip`，
无论第一种或第二种情况，`observeBreakFractal81` 在首步均立即返回 `none`。 -/
theorem observeBreakFractal81_first_advances_none (d2 : Dir) (mode : SegTermKind)
    (tip base : P) (i : Nat) (m : FeatureElem P) (cX : Pen P) (rest : List (Pen P))
    (hadv : advances d2 tip cX.stop.pivot.extreme = true) :
    observeBreakFractal81 d2 mode tip base i [m] [] false false (cX :: rest) = none := by
  cases mode with
  | noGap =>
    simp [observeBreakFractal81, hadv]
  | secondFractal =>
    simp only [observeBreakFractal81,
      show decide (SegTermKind.secondFractal = SegTermKind.noGap) = false from rfl,
      Bool.false_and, Bool.false_eq_true, ite_false]
    have hcnt : (false || recentFeatureTurn d2.flip
        (if cX.dir = d2 then pushFeature d2.flip ⟨cX.range, ⟨i, i, Nat.le_refl _⟩⟩ [] else [])) = false := by
      by_cases hcd : cX.dir = d2 <;> simp [hcd, pushFeature, recentFeatureTurn]
    simp only [hcnt, Bool.and_false, Bool.false_eq_true, ite_false, hadv, ite_true]

theorem breakPure81_first_advances_false {d2 : Dir} {chunk : List (Pen P)}
    {s cX t : Pen P} {rest : List (Pen P)} {r : SegTermKind}
    (hbrk : breakPure81 d2 chunk (s :: cX :: t :: rest) = some r) :
    advances d2 s.start.pivot.extreme cX.stop.pivot.extreme = false := by
  by_contra hne
  have hadv : advances d2 s.start.pivot.extreme cX.stop.pivot.extreme = true := by
    cases h : advances d2 s.start.pivot.extreme cX.stop.pivot.extreme <;> simp_all
  unfold breakPure81 at hbrk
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
    rw [observeBreakFractal81_first_advances_none _ _ _ _ _ _ _ _ hadv] at hbrk
    contradiction

/-! ## 三、态 S1 辅助引理：`mid` 封顶与 `mark` 必然吞至 `s` -/

private theorem mark_mono (d : Dir) (tip L : P) (i last : Nat) (xs : List (Pen P))
    (hle : last ≤ i) :
    last ≤ mark d tip L i last xs := by
  induction xs generalizing L i last with
  | nil => exact le_refl _
  | cons p ps ih =>
    simp only [mark]
    split_ifs
    · exact le_refl _
    · exact hle.trans (ih p.stop.pivot.extreme (i + 1) i (by omega))
    · exact ih L (i + 1) last (by omega)
    · exact ih L (i + 1) last (by omega)

private theorem mark_reaches_s (d : Dir) (tip tip2 : P) (i last : Nat)
    (tailPre : List (Pen P)) (s : Pen P) (rest : List (Pen P))
    (hle : last ≤ i)
    (hpre : ∀ p ∈ tailPre, p.dir = d → p.stop.pivot.extreme = tip)
    (hs_dir : s.dir = d)
    (hs_not : advances d tip s.stop.pivot.extreme = false)
    (hs_ne : s.stop.pivot.extreme ≠ tip) :
    i + tailPre.length ≤ mark d.flip tip2 tip i last (tailPre ++ s :: rest) := by
  have hfl : d.flip.flip = d := by cases d <;> rfl
  induction tailPre generalizing i last with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero, mark]
    have hs_opp : s.dir ≠ d.flip := by rw [hs_dir]; cases d <;> decide
    have hnot_br : advances d.flip.flip tip s.stop.pivot.extreme = false := by simpa [hfl] using hs_not
    have hadv_s : advances d.flip tip s.stop.pivot.extreme = true := by
      cases hd : d <;> simp_all [advances, Dir.flip] <;> grind
    rw [ite_eq_left hs_opp, ite_eq_right (by simp [hnot_br]), ite_eq_left (Or.inl hadv_s)]
    exact mark_mono d.flip tip2 s.stop.pivot.extreme (i + 1) i rest (by omega)
  | cons p ps ih =>
    simp only [List.cons_append, List.length_cons, mark]
    by_cases hrev : p.dir ≠ d.flip
    · have hp_d : p.dir = d := by cases hp : p.dir <;> cases hd : d <;> simp [Dir.flip, hp, hd] at hrev ⊢
      have hp_stop : p.stop.pivot.extreme = tip := hpre p (by simp) hp_d
      have hnot_br : advances d.flip.flip tip tip = false := by cases d <;> simp [advances, Dir.flip]
      rw [ite_eq_left hrev, hp_stop, ite_eq_right (by simp [hnot_br]), ite_eq_left (Or.inr rfl)]
      have h1 := ih (i + 1) i (by omega) (fun q hq => hpre q (by simp [hq]))
      omega
    · rw [ite_eq_right hrev]
      have h1 := ih (i + 1) last (by omega) (fun q hq => hpre q (by simp [hq]))
      omega

private theorem mid_stops_at_tip' {d : Dir} {tip L : P} {u0 s : Pen P} {mid rest : List (Pen P)}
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

private theorem pushFeature_far_eq' (d : Dir) (tip : P) (e : FeatureElem P) (st : List (FeatureElem P))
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

private theorem foldl_pushFeature_far_eq' (d : Dir) (tip : P) (xs st : List (FeatureElem P))
    (hxs : ∀ e ∈ xs, far d e.range = tip) (hst : ∀ x ∈ st, far d x.range = tip) :
    ∀ x ∈ xs.foldl (fun stack e => pushFeature d e stack) st, far d x.range = tip := by
  induction xs generalizing st with
  | nil => exact hst
  | cons e es ih =>
    exact ih (pushFeature d e st) (fun q hq => hxs q (by simp [hq]))
      (pushFeature_far_eq' d tip e st (hxs e (by simp)) hst)

private theorem mem_of_mem_zipIdx' {α : Type _} {xs : List α} {p : α} {i n : Nat}
    (h : (p, i) ∈ xs.zipIdx n) : p ∈ xs := by
  induction xs generalizing n with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h')

private theorem stdFeatureSeq_far_eq' (d : Dir) (tip : P) (chunk : List (Pen P)) (l : FeatureElem P)
    (hall : ∀ p ∈ chunk, p.dir ≠ d → fits d p ∧ p.stop.pivot.extreme = tip)
    (hl : (stdFeatureSeq d (featureSeq d chunk)).getLast? = some l) :
    far d l.range = tip := by
  have hmem : l ∈ stdFeatureSeq d (featureSeq d chunk) := List.mem_of_getLast? hl
  simp only [stdFeatureSeq, List.mem_reverse] at hmem
  have hfeat : ∀ e ∈ featureSeq d chunk, far d e.range = tip := by
    intro e he
    simp only [featureSeq, List.mem_filterMap] at he
    obtain ⟨⟨p, i⟩, hp_mem, hp_eq⟩ := he
    have hp_in : p ∈ chunk := mem_of_mem_zipIdx' hp_mem
    by_cases rev : p.dir ≠ d
    · rw [ite_eq_left rev] at hp_eq
      cases hp_eq
      obtain ⟨hfit, hstop⟩ := hall p hp_in rev
      exact hfit.2.trans hstop
    · rw [ite_eq_right rev] at hp_eq; contradiction
  exact foldl_pushFeature_far_eq' d tip (featureSeq d chunk) [] hfeat (by simp) l hmem

private theorem no_gap_of_same_far' (d : Dir) (tip : P) (l m : FeatureElem P)
    (hl : far d l.range = tip) (hm : far d m.range = tip) : ¬ hasFeatureGap l m := by
  cases d <;> simp [far, hasFeatureGap, gapUp, gapDown] at hl hm ⊢ <;>
    grind [l.range.ordered, m.range.ordered]

/-! ## 四、单步 `winner81` 全结构提取引理 -/

private theorem observed_frac_last' (d : Dir) (f p : Pen P) (xs : List (Pen P)) (i j : Nat)
    (ch : (f :: (xs ++ [p])).IsChain links) (hg : geometry d (f :: (xs ++ [p]))) (hr : f.dir ≠ d)
    (old : observeBreakFractal d .noGap f.start.pivot.extreme f.stop.pivot.extreme i
      [elem f j] [] false false xs = none)
    (newHit : observeBreakFractal d .noGap f.start.pivot.extreme f.stop.pivot.extreme i
      [elem f j] [] false false (xs ++ [p]) = some .noGap) :
    fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 (xs ++ [p]) = some (xs.length + 1) := by
  have sub : f :: xs <+: f :: (xs ++ [p]) := ⟨[p], rfl⟩
  rw [T2 d f xs i j ((List.isChain_append.mp (show ((f :: xs) ++ [p]).IsChain links from ch)).1)
      (fun q h => hg q (sub.mem h)) hr, ← fracIdx_spec d _ _ 1] at old
  rw [T2 d f _ i j ch hg hr, ← fracIdx_spec d _ _ 1] at newHit
  obtain ⟨k, hk, _⟩ := Option.map_eq_some_iff.mp newHit
  have old' := Option.map_eq_none_iff.mp old
  have last := frac_last d _ _ 1 xs p k old' hk
  simpa [show k = xs.length + 1 by omega] using hk

private theorem winner81_d3_extract (ps : List (Pen P)) (w : Win P)
    (ch : ps.IsChain links) (hg : ∀ d', geometry d' ps)
    (hw : winner81 0 0 ps = some w) :
    3 ≤ w.size ∧ w.size % 2 = 1 ∧ w.size + 3 ≤ ps.length ∧
    w.row.seg.firstPen = 0 ∧ w.row.endVertex = w.size ∧
    segmentOfPens 0 w.row.seg.endedBy (ps.take w.size) = some w.row.seg ∧
    ∃ (a f s0 t0 : Pen P) (rest : List (Pen P)) (r : SegTermKind) (k t : Nat),
      t ≤ ps.length ∧ t = w.size + k + 1 ∧
      atTime81 0 0 (ps.take t) = some w ∧
      (∀ t' < t, atTime81 0 0 (ps.take t') = none) ∧
      ps.head? = some a ∧
      w.row.seg.a = a ∧
      w.row.seg.endedBy = some r ∧
      w.row.confirmIdx = some k ∧
      ps.drop w.size = f :: s0 :: t0 :: rest ∧
      f.dir ≠ a.dir ∧
      overlapsList f.range [s0.range, t0.range] ∧
      breakPure81 a.dir (ps.take w.size) ((ps.take t).drop w.size) = some r ∧
      k ≤ ps.length - w.size - 1 ∧
      ((r = .noGap ∧ w.cut.extra ≤ k ∧
          cutAt a.dir f (ps.drop (w.size + 1)) k = some w.cut ∧
          reduce a.dir f (ps.drop (w.size + 1)) = some w.cut ∧
          ∃ (mid' : List (Pen P)) (s' t' : Pen P) (tail' : List (Pen P)),
            w.cut.apply (ps.drop (w.size + 1)) = w.cut.head :: (mid' ++ s' :: t' :: tail') ∧
            k - w.cut.extra = mid'.length + 2 ∧
            mid'.length % 2 = 0 ∧
            skips a.dir f.start.pivot.extreme w.cut.head.stop.pivot.extreme mid' ∧
            advances a.dir f.start.pivot.extreme s'.stop.pivot.extreme = false ∧
            s'.dir = a.dir ∧ t'.dir ≠ a.dir ∧
            t'.start.pivot.extreme ≠ f.start.pivot.extreme ∧
            s'.stop.pivot = t'.start.pivot) ∨
       (r ≠ .noGap ∧ w.cut = ⟨f, 0⟩)) := by
  obtain ⟨t, ht_le, hat_orig, hmin⟩ := (FM33.Stable.inits_clock ps (atTime81 0 0) w).mp hw
  have hat := hat_orig
  set pre := ps.take t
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
  obtain ⟨htk_seg, hfp, hseg_end⟩ := segmentOfPens_spec hseg
  have hbrk_copy := hbrk
  unfold breakPure81 at hbrk_copy
  cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir chunk)).getLast? with
  | none => simp [hlast] at hbrk_copy
  | some l =>
    rw [hlast] at hbrk_copy
    cases hafter_eq : after with
    | nil => simp [hafter_eq] at hbrk_copy
    | cons f' rest1 =>
      rw [hafter_eq] at hafter_h; cases hafter_h
      cases rest1 with
      | nil => simp [hafter_eq] at hbrk_copy
      | cons s0 rest2 =>
        cases rest2 with
        | nil => simp [hafter_eq] at hbrk_copy
        | cons t0 rest =>
          rw [hafter_eq] at hbrk_copy
          dsimp only at hbrk_copy
          by_cases hg1 : (f.dir = a.dir || s0.dir ≠ a.dir || t0.dir = a.dir ||
              !decide (overlapsList f.range [s0.range, t0.range])) = true
          · rw [ite_eq_left hg1] at hbrk_copy; contradiction
          rw [ite_eq_right hg1] at hbrk_copy
          by_cases hg2 : (!advances a.dir (if a.dir = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
          · rw [ite_eq_left hg2] at hbrk_copy; contradiction
          rw [ite_eq_right hg2] at hbrk_copy
          have hf_dir : f.dir ≠ a.dir := by intro heq; apply hg1; simp [heq]
          have hov : overlapsList f.range [s0.range, t0.range] := by
            by_contra hno; apply hg1
            simp only [decide_eq_false hno, Bool.not_false, Bool.or_true]
          have hkind_eq : r = (if hasFeatureGap l (elem f chunk.length) then .secondFractal else .noGap) :=
            observeBreakFractal81_kind _ _ _ _ _ _ _ _ _ _ _ hbrk_copy
          have hafter_len : after.length = t - n := by simp [after, List.length_drop, hpre_len]
          have hnt_le : n + 3 ≤ t := by
            have : after.length = rest.length + 3 := by simp [hafter_eq]
            omega
          have ht_eq : t = n + k + 1 := by omega
          have hchunk_eq : chunk = ps.take n := by
            simp [chunk, pre, List.take_take, show min n t = n by omega]
          have hps_head : ps.head? = some a := by
            have : pre[0]? = some a := by simpa [List.head?_eq_getElem?] using hhead
            rw [List.getElem?_take_of_lt (by omega)] at this
            simpa [List.head?_eq_getElem?] using this
          have hsega : seg.a = a := by
            cases hps : ps with
            | nil => simp [hps] at hps_head
            | cons p0 ps0 =>
              rw [hps] at hps_head; cases hps_head
              rw [hchunk_eq, hps] at htk_seg
              have h1 : (a :: ps0).take n = a :: ps0.take (n - 1) := by
                have : n = (n - 1) + 1 := by omega
                conv_lhs => rw [this, List.take_succ_cons]
              rw [h1] at htk_seg
              exact (List.cons.inj htk_seg).1.symm
          have hdrop_ps : ∃ rest', ps.drop n = f :: s0 :: t0 :: rest' := by
            have hpre_sub : after <+: ps.drop n := (List.take_prefix t ps).drop n
            rw [hafter_eq] at hpre_sub
            obtain ⟨z, hz⟩ := hpre_sub
            exact ⟨rest ++ z, by simpa [List.cons_append] using hz.symm⟩
          obtain ⟨rest', hdrop_ps'⟩ := hdrop_ps
          have hdrop_n : ps.drop n = f :: ps.drop (n + 1) := by
            have htl := congrArg List.tail hdrop_ps'
            simp only [List.tail_drop, List.tail_cons] at htl
            rw [hdrop_ps', htl]
          have htail_take : after.tail = (ps.drop (n + 1)).take k := by
            have h1 : after.tail = (ps.take t).drop (n + 1) := by simp [after, pre, List.tail_drop]
            rw [h1, List.drop_take]; congr 1; omega
          have hbrk_ps : breakPure81 a.dir (ps.take n) ((ps.take t).drop n) = some r := by
            simpa [chunk, after, pre, hchunk_eq] using hbrk
          refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, hfp, by simp,
            by rw [hseg_end, ← hchunk_eq]; exact hseg,
            a, f, s0, t0, rest', r, k, t, ht_le, ht_eq, hat_orig, hmin, hps_head, hsega, hseg_end, rfl,
            hdrop_ps', hf_dir, hov, hbrk_ps, by dsimp; omega, ?_⟩
          by_cases hr_ng : r = .noGap
          · subst hr_ng
            left
            rw [ite_eq_left rfl] at hcut
            have hcut_ps : cutAt a.dir f (ps.drop (n + 1)) k = some c :=
              cutAt_take_eq a.dir f (ps.drop (n + 1)) k c (htail_take ▸ hcut)
            obtain ⟨hcle, _, _, _⟩ := cutAt_bounds a.dir f (ps.drop (n + 1)) k c hcut_ps
            have hmode_ng : (if hasFeatureGap l (elem f chunk.length) then SegTermKind.secondFractal else .noGap) = .noGap :=
              hkind_eq.symm
            rw [hmode_ng, observeBreakFractal81_noGap_eq] at hbrk_copy
            have ch_full : (f :: ps.drop (n + 1)).IsChain links := hdrop_n ▸ ch.drop n
            have hg_full : ∀ d', geometry d' (f :: ps.drop (n + 1)) := fun d' q hq =>
              hg d' q (List.mem_of_mem_drop (hdrop_n.symm ▸ hq))
            have htail_ne : after.tail ≠ [] := by simp [hafter_eq]
            set ys' := after.tail.dropLast
            set pLast := after.tail.getLast htail_ne
            have hys_eq : after.tail = ys' ++ [pLast] := (List.dropLast_append_getLast htail_ne).symm
            have hys_len : ys'.length + 1 = k := by
              have h1 := congrArg List.length hys_eq
              simp only [hafter_eq, List.tail_cons, List.length_append, List.length_cons, List.length_nil] at h1
              have hk_eq : k = (s0 :: t0 :: rest).length := by simp [k, hafter_eq]
              simp only [List.length_cons] at hk_eq
              omega
            have ch_after : (f :: (ys' ++ [pLast])).IsChain links := by
              rw [← hys_eq, htail_take]
              have : (f :: ps.drop (n + 1)).take (k + 1) = f :: (ps.drop (n + 1)).take k := rfl
              exact this ▸ ch_full.take (k + 1)
            have hg_after : geometry a.dir (f :: (ys' ++ [pLast])) := by
              intro q hq rev
              rw [← hys_eq, htail_take] at hq
              rcases List.mem_cons.mp hq with rfl | hmem
              · exact hg_full a.dir q (by simp) rev
              · exact hg_full a.dir q (List.mem_cons_of_mem _ (List.mem_of_mem_take hmem)) rev
            have hnewHit : observeBreakFractal a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                (chunk.length + 1) [elem f chunk.length] [] false false (ys' ++ [pLast]) = some .noGap := by
              have : ys' ++ [pLast] = s0 :: t0 :: rest := by simpa [hafter_eq] using hys_eq.symm
              rw [this]; exact hbrk_copy
            have hold : observeBreakFractal a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                (chunk.length + 1) [elem f chunk.length] [] false false ys' = none := by
              by_cases hshort : ys'.length ≤ 1
              · exact short_obs_none a.dir f ys' (chunk.length + 1) chunk.length
                  ((List.isChain_append.mp (show ((f :: ys') ++ [pLast]).IsChain links from ch_after)).1)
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
                    | cons u' rest1' =>
                      have hsu : s' = s0 ∧ u' = t0 := by
                        have h1 : (s' :: u' :: rest1') ++ [pLast] = s0 :: t0 :: rest := by
                          rw [← hys', ← hys_eq, hafter_eq]; rfl
                        simp at h1; exact ⟨h1.1, h1.2.1⟩
                      obtain ⟨rfl, rfl⟩ := hsu
                      set pre' := ps.take (t - 1)
                      have hprev_none : atTime81 0 0 pre' = none := hmin (t - 1) (by omega)
                      have hpre'_len : pre'.length = t - 1 := List.length_take_of_le (by omega)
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
                        have h2 : after = f :: (ys' ++ [pLast]) := by
                          have := congrArg (f :: ·) hys_eq
                          simpa [hafter_eq] using this
                        have hsub : t - 1 - n = ys'.length + 1 := by omega
                        change after.take (t - 1 - n) = f :: ys'
                        rw [h2, hsub, List.take_succ_cons, List.take_append_of_le_length (le_refl _), List.take_length]
                      have hbrk' : breakPure81 a.dir chunk (f :: ys') = some .noGap := by
                        unfold breakPure81
                        rw [hlast, hys']
                        dsimp only
                        rw [ite_eq_right hg1, ite_eq_right hg2, hmode_ng, observeBreakFractal81_noGap_eq]
                        simpa [hys'] using hobs
                      have hn_in' : n ∈ sizes pre'.length := by
                        simp only [sizes, List.mem_map, List.mem_range]
                        exact ⟨m, by rw [hpre'_len]; omega, rfl⟩
                      have ch_ys' : (f :: ys').IsChain links :=
                        (List.isChain_append.mp (show ((f :: ys') ++ [pLast]).IsChain links from ch_after)).1
                      obtain ⟨c0, hc0⟩ := cutAt_exists a.dir f ys' ys'.length ch_ys' hf_dir
                      unfold atTime81 at hprev_none
                      simp only [Bind.bind, Option.bind, Pure.pure, hpre'_head] at hprev_none
                      have hfn := List.findSome?_eq_none_iff.mp hprev_none n hn_in'
                      simp only [hpre'_chunk, hpre'_drop, hbrk', hseg, List.head?_cons, List.tail_cons,
                        List.length_cons, Nat.add_sub_cancel, ite_true, hc0] at hfn
                      contradiction
            have hfrac_after : fracIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 after.tail = some k := by
              rw [hys_eq, ← hys_len]
              exact observed_frac_last' a.dir f pLast ys' (chunk.length + 1) chunk.length ch_after hg_after hf_dir hold hnewHit
            have hfrac_full : fracIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 (ps.drop (n + 1)) = some k := by
              have hsp := (List.take_append_drop k (ps.drop (n + 1))).symm
              rw [hsp, ← htail_take]
              exact FM33.Absorb.fracIdx_append a.dir _ _ 1 k after.tail _ hfrac_after
            have hred : reduce a.dir f (ps.drop (n + 1)) = some c := by
              simp [reduce, hfrac_full, hcut_ps]
            obtain ⟨preL, b', mid', s', t', tail', hsplit, hk_loc, hmark_loc, hle_b', hdir_b', _,
              hsk', hs'_not, _, hs'_dir, ht'_dir, ht'_ne, _⟩ :=
              locate_all a.dir f (ps.drop (n + 1)) k ch_full hf_dir hfrac_full
            obtain ⟨c', hc', hex_c', _, hstop_c'⟩ :=
              cut_located a.dir f b' (ps.drop (n + 1)) preL (mid' ++ s' :: t' :: tail') k
                hsplit hmark_loc hle_b' hdir_b'
            rw [hcut_ps] at hc'; cases hc'
            have hdrop_apply : (ps.drop (n + 1)).drop c.extra = mid' ++ s' :: t' :: tail' := by
              rw [hex_c']
              have h1 := congrArg (List.drop (preL.length + 1)) hsplit
              have h2 : (f :: ps.drop (n + 1)).drop (preL.length + 1) = (ps.drop (n + 1)).drop preL.length := rfl
              rw [h2] at h1
              have h3 : (preL ++ b' :: (mid' ++ s' :: t' :: tail')).drop (preL.length + 1) =
                  mid' ++ s' :: t' :: tail' := by
                rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
                  show preL.length + 1 - preL.length = 1 by omega]
                rfl
              rw [h3] at h1
              exact h1
            have happly_eq : c.apply (ps.drop (n + 1)) = c.head :: (mid' ++ s' :: t' :: tail') := by
              simp [Cut.apply, hdrop_apply]
            have hch_apply : (c.head :: (mid' ++ s' :: t' :: tail')).IsChain links := by
              rw [← happly_eq]
              exact (cutAt_even_chain a.dir f (ps.drop (n + 1)) k c ch_full hf_dir hcut_ps).2
            have hhead_dir : c.head.dir ≠ a.dir := by
              have := (cutAt_bounds a.dir f (ps.drop (n + 1)) k c hcut_ps).2.2.2
              rwa [this]
            have hsk_c : skips a.dir f.start.pivot.extreme c.head.stop.pivot.extreme mid' := by
              simpa [hstop_c'] using hsk'
            have hmid_even : mid'.length % 2 = 0 :=
              (mid_stops_at_tip' hch_apply hhead_dir hs'_dir hsk_c).1
            have hs'_stop : s'.stop.pivot = t'.start.pivot := by
              have hch_sub : (s' :: t' :: tail').IsChain links := by
                have h1 := hch_apply.tail.drop mid'.length
                simpa using h1
              exact (List.isChain_cons_cons.mp hch_sub).1
            refine ⟨rfl, hcle, hcut_ps, hred, mid', s', t', tail', happly_eq, by rw [hk_loc, hex_c']; omega,
              hmid_even, hsk_c, hs'_not, hs'_dir, ht'_dir, ht'_ne, hs'_stop⟩
          · right
            rw [ite_eq_right hr_ng] at hcut
            cases hcut
            exact ⟨hr_ng, rfl⟩

/-! ## 五、二态闭合不变式与 `d3_rawValidAll` 一般定理 -/

/-- D3 二态闭合不变式：描述工作列 `ps` 经 `pos` 映射回原始笔列 `origPens` 的精确结构。 -/
private structure D3Inv (origPens : List (Pen P)) (pos : Nat → Nat) (ps : List (Pen P)) : Prop where
  pm : PenMapInv origPens pos ps
  ch : ps.IsChain links
  hg : ∀ d', geometry d' ps
  startOv : (ps = origPens.drop (pos 0) ∧ pos = (pos 0 + ·)) ∨ RawStartOverlap origPens (pos 0)
  rawTail :
    -- 态 S0：下标 ≥ 3 全为原始未约化单笔
    (∀ idx, 3 ≤ idx → idx < ps.length → pos (idx + 1) = pos idx + 1 ∧ ps[idx]? = origPens[pos idx]?)
    ∨
    -- 态 S1：下标 ≥ 3 中存在唯一偶数下标 j ≥ 4 为单次 sweep1 合并笔 cX，且 0..j 具备 skips 结构
    (∃ (d : Dir) (tip : P) (u0 : Pen P) (mid : List (Pen P)) (s cX : Pen P) (tail : List (Pen P))
        (aOrig p2 p3 : Pen P),
      let j := mid.length + 2
      4 ≤ j ∧ j % 2 = 0 ∧
      ps = u0 :: (mid ++ s :: cX :: tail) ∧
      u0.dir ≠ d ∧ s.dir = d ∧ cX.dir ≠ d ∧
      s.stop.pivot = cX.start.pivot ∧
      advances d tip s.stop.pivot.extreme = false ∧
      cX.start.pivot.extreme ≠ tip ∧
      skips d tip u0.stop.pivot.extreme mid ∧
      pos (j + 1) = pos j + 3 ∧
      origPens.drop (pos j) = aOrig :: p2 :: p3 :: origPens.drop (pos j + 3) ∧
      splice? aOrig p3 = some cX ∧
      (∀ idx, 3 ≤ idx → idx < ps.length → idx ≠ j →
        pos (idx + 1) = pos idx + 1 ∧ ps[idx]? = origPens[pos idx]?))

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
    rw [show pos n + 2 = pos (n + 1) + 1 by omega, ← h1.1]; exact h2.2.symm.trans ht_ps
  obtain ⟨hlt0, hget0⟩ := List.getElem?_eq_some_iff.mp hf_o
  obtain ⟨hlt1, hget1⟩ := List.getElem?_eq_some_iff.mp hs_o
  obtain ⟨hlt2, hget2⟩ := List.getElem?_eq_some_iff.mp ht_o
  refine ⟨f, s0, t0, origPens.drop (pos n + 3), ?_, hov⟩
  rw [List.drop_eq_getElem_cons hlt0, hget0,
      List.drop_eq_getElem_cons hlt1, hget1,
      List.drop_eq_getElem_cons hlt2, hget2]

private theorem drop_three_of_raw {origPens ps : List (Pen P)} {pos : Nat → Nat}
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

private theorem walkD3_rawValidAll (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) (fuel : Nat)
    (chOrig : origPens.IsChain links)
    (hgOrig : ∀ d', geometry d' origPens)
    (hinv : D3Inv origPens pos ps) :
    RawValidAll origPens (projRows (walkBWith breakPure81 reduceB1 pos ps fuel)) := by
  induction fuel generalizing pos ps with
  | zero =>
    intro row hrow
    simp [walkBWith, projRows] at hrow
  | succ f ih =>
    intro row hrow
    unfold walkBWith at hrow
    change row ∈ projRows (match winner81 0 0 ps with
      | none => (openRow 0 0 ps).toList.map (rowAt pos)
      | some w =>
        let k := w.row.confirmIdx.getD 0
        let (qs, h) := reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
        rowAt pos w.row :: walkBWith breakPure81 reduceB1
          (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs f) at hrow
    cases hw : winner81 0 0 ps with
    | none =>
      rw [hw] at hrow
      cases ho : openRow 0 0 ps with
      | none => simp [ho, projRows] at hrow
      | some o =>
        simp [ho, projRows] at hrow
        subst row
        unfold openRow at ho
        obtain ⟨n, hn_mem, hmap⟩ := List.exists_of_findSome?_eq_some ho
        simp only [List.mem_reverse, sizes, List.mem_map, List.mem_range] at hn_mem
        obtain ⟨m, hm_lt, rfl⟩ := hn_mem
        obtain ⟨seg, hseg, rfl⟩ := Option.map_eq_some_iff.mp hmap
        set n := 3 + 2 * m
        obtain ⟨_, hfp, hend⟩ := segmentOfPens_spec hseg
        simpa [rowAt, hfp, hend] using rawSegValid_of_penMap_seg chOrig hinv.pm hinv.startOv
          (by omega) (by omega) (by omega) hseg
    | some w =>
      rw [hw] at hrow
      obtain ⟨h3, hodd, hn3, hfp, hev, hseg, a, f0, s0, t0, rest, r, k, t,
        ht_le, ht_eq, hat_w, hmin, hps_hd, hsega, hend, hci, hdrop_ps, hf_dir, hov_w, hbrk_w, hkle, hcut⟩ :=
        winner81_d3_extract ps w hinv.ch hinv.hg hw
      simp only [projRows, List.map_cons, List.mem_cons] at hrow
      rcases hrow with rfl | htail_mem
      · simpa [rowAt, hfp, hev, hend] using rawSegValid_of_penMap_seg chOrig hinv.pm hinv.startOv
          h3 hodd (by omega) (hend ▸ hseg)
      · -- 证明下一状态满足 D3Inv
        have hdrop_n : ps.drop w.size = f0 :: ps.drop (w.size + 1) := by
          have htl := congrArg List.tail hdrop_ps
          simp only [List.tail_drop, List.tail_cons] at htl
          rw [hdrop_ps, htl]
        have hch_f : (f0 :: ps.drop (w.size + 1)).IsChain links := hdrop_n ▸ hinv.ch.drop w.size
        have hg_f : ∀ d', geometry d' (f0 :: ps.drop (w.size + 1)) := fun d' q hq =>
          hinv.hg d' q (List.mem_of_mem_drop (hdrop_n.symm ▸ hq))
        have hcut_pm : (r = .noGap ∧ w.cut.extra ≤ k ∧ cutAt a.dir f0 (ps.drop (w.size + 1)) k = some w.cut) ∨
            (r ≠ .noGap ∧ w.cut = ⟨f0, 0⟩) := by
          rcases hcut with ⟨h1, h2, h3c, _⟩ | h2
          · exact Or.inl ⟨h1, h2, h3c⟩
          · exact Or.inr h2
        set res := reduceB1 w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
        set pos' := shift pos w.size w.cut.extra (k - w.cut.extra) res.2
        have hpm' : PenMapInv origPens pos' res.1 := by
          have := penMapInv_reduceB1 hinv.pm hch_f hdrop_n hf_dir hn3 hkle hcut_pm
          simpa [res, pos', hend] using this
        have ⟨hch', hg'⟩ : res.1.IsChain links ∧ ∀ d', geometry d' res.1 := by
          rcases hcut with ⟨rfl, _, _, hred, _⟩ | ⟨hne, hceq⟩
          · obtain ⟨hch1, hg1, _⟩ := geometry_both_of_A2 a.dir f0 (ps.drop (w.size + 1)) w.cut hch_f hg_f hf_dir hred
            have hres_eq : res.1 = (edit1 (k - w.cut.extra) (w.cut.apply (ps.drop (w.size + 1)))).1 := by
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
        -- 证明新起点 RawStartOverlap 与中间列后缀全原始（w.size + w.cut.extra + idx > j）
        have ⟨hstartOv', hraw_after_cut⟩ :
            RawStartOverlap origPens (pos w.size) ∧
            (∀ idx, 2 ≤ idx → w.size + w.cut.extra + idx < ps.length →
              pos (w.size + w.cut.extra + idx + 1) = pos (w.size + w.cut.extra + idx) + 1 ∧
              ps[w.size + w.cut.extra + idx]? = origPens[pos (w.size + w.cut.extra + idx)]?) := by
          rcases hinv.rawTail with hS0 |
              ⟨d, tip, u0, mid, s, cX, tail, aOrig, p2, p3, hj4, hjeven, hps_eq,
               hu_dir, hs_dir, hcX_dir, hs_stop, hs_not, hcX_ne, hsk,
               hpos_j, horig_j, hsp_j, hraw_ne⟩
          · -- 旧态 S0：下标 ≥ 3 全原始
            refine ⟨rawStartOverlap_of_three_raw hdrop_ps hov_w
                (hS0 w.size h3 (by omega))
                (hS0 (w.size + 1) (by omega) (by omega))
                (hS0 (w.size + 2) (by omega) (by omega)), ?_⟩
            intro idx hidx2 hlt
            exact hS0 (w.size + w.cut.extra + idx) (by omega) hlt
          · -- 旧态 S1：唯一合并笔在偶数下标 j = mid.length + 2 ≥ 4
            set j := mid.length + 2
            have hps_len : ps.length = j + 1 + tail.length := by
              rw [hps_eq]; simp [j]; omega
            -- 由 rewrite_tail_no_winner81，ps.take (j + 1) 上无赢家，故 t > j + 1 即 w.size + k ≥ j + 1
            have htk_j1 : ps.take (j + 1) = u0 :: (mid ++ [s, cX]) := by
              rw [hps_eq]
              have : j + 1 = (mid.length + 2) + 1 := rfl
              rw [this, List.take_succ_cons, List.take_append, List.take_of_length_le (by omega),
                  show mid.length + 2 - mid.length = 2 by omega]
              rfl
            have hno_win_j1 : winner81 0 0 (ps.take (j + 1)) = none := by
              rw [htk_j1]
              have hch_j1 : (u0 :: (mid ++ s :: cX :: [])).IsChain links := by
                rw [← htk_j1]; exact hinv.ch.take (j + 1)
              have hhg_j1 : ∀ d', geometry d' (u0 :: (mid ++ s :: cX :: [])) := fun d' q hq =>
                hinv.hg d' q (List.mem_of_mem_take (htk_j1.symm ▸ hq))
              exact rewrite_tail_no_winner81 d tip u0 mid s cX []
                hu_dir hs_dir hcX_dir hs_stop hs_not hcX_ne hsk (Or.inl rfl) hch_j1 hhg_j1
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
            -- 按 w.size 与 j - 1 分三类（w.size 奇数，j 偶数）
            have htri : w.size + 2 ≤ j - 1 ∨ w.size = j - 1 ∨ j + 1 ≤ w.size := by omega
            rcases htri with hlt_j | heq_j | hgt_j
            · -- 子情况 1：w.size < j - 1（切点在 mid 内）
              have hov1 : RawStartOverlap origPens (pos w.size) :=
                rawStartOverlap_of_three_raw hdrop_ps hov_w
                  (hraw_ne w.size h3 (by omega) (by omega))
                  (hraw_ne (w.size + 1) (by omega) (by omega) (by omega))
                  (hraw_ne (w.size + 2) (by omega) (by omega) (by omega))
              -- 证 w.cut.extra ≥ j - 1 - w.size
              have ha_eq_u0 : a = u0 := by
                rw [hps_eq] at hps_hd; simpa using hps_hd.symm
              have hmid_lt : w.size - 1 < mid.length := by dsimp [j] at hlt_j; omega
              have hu_flip : u0.dir = d.flip := by
                cases h1 : u0.dir <;> cases hd : d <;> simp_all [Dir.flip]
              obtain ⟨_, hmid_stop⟩ := mid_stops_at_tip' (hps_eq ▸ hinv.ch) hu_dir hs_dir hsk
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
              -- 证分界前特征序列元素全在 mid 中，故无缺口（r = .noGap）
              have hr_ng : r = .noGap := by
                have hbrk_c := hbrk_w
                rw [ha_eq_u0] at hbrk_c
                unfold breakPure81 at hbrk_c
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
                        apply stdFeatureSeq_far_eq' u0.dir tip (ps.take w.size) l _ hlast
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
                        no_gap_of_same_far' u0.dir tip l _ hl_far hf0_far
                      rw [ite_eq_right hngap] at hbrk_c
                      exact observeBreakFractal81_kind _ _ _ _ _ _ _ _ _ _ _ hbrk_c
              -- 用 mark_reaches_s 证 j - 1 - w.size ≤ w.cut.extra
              have hextra_ge : j - 1 - w.size ≤ w.cut.extra := by
                rcases hcut with ⟨_, _, hcut_ps, _⟩ | ⟨hne, _⟩
                · rw [ha_eq_u0] at hcut_ps
                  unfold cutAt at hcut_ps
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
                      mark u0.dir f0.start.pivot.extreme f0.stop.pivot.extreme 1 0
                        ((ps.drop (w.size + 1)).take k) := by
                    rw [hu_flip, hf0_stop, htake_k]
                    exact mark_reaches_s d tip f0.start.pivot.extreme 1 0 tailPre s _
                      (by omega) (fun p hp => hmid_stop p (List.mem_of_mem_drop hp))
                      hs_dir hs_not (by rw [hs_stop]; exact hcX_ne)
                  generalize hmj : mark u0.dir f0.start.pivot.extreme f0.stop.pivot.extreme 1 0
                      ((ps.drop (w.size + 1)).take k) = mj at hcut_ps hmark_ge
                  have hmj_pos : mj ≠ 0 := by omega
                  dsimp only at hcut_ps
                  rw [ite_eq_right hmj_pos] at hcut_ps
                  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hcut_ps
                  obtain ⟨_, _, _, _, hceq⟩ := hcut_ps
                  have hcex : w.cut.extra = mj := congrArg Cut.extra (Option.some.inj hceq).symm
                  omega
                · exact absurd hr_ng hne
              refine ⟨hov1, ?_⟩
              intro idx hidx2 hlt
              exact hraw_ne (w.size + w.cut.extra + idx) (by omega) hlt (by omega)
            · -- 子情况 2：w.size = j - 1（切点恰在 s 处）
              have hdrop_s : ps.drop (j - 1) = s :: cX :: tail := by
                rw [hps_eq]
                have : j - 1 = mid.length + 1 := by omega
                rw [this, List.drop_succ_cons, List.drop_append_of_le_length (le_refl _)]
                simp
              have hf0_eq_s : f0 = s := by
                rw [heq_j] at hdrop_ps
                rw [hdrop_ps] at hdrop_s
                exact (List.cons.inj hdrop_s).1
              have hs0_eq_cX : s0 = cX := by
                rw [heq_j] at hdrop_ps
                rw [hdrop_ps] at hdrop_s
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
                  rw [← h1]
                  exact (chOrig.drop (pos (j - 1))).take 4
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
                  have hk_ge2 : 2 ≤ k := by omega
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
                  have hfalse := breakPure81_first_advances_false hbrk_w
                  rw [ha_dir_eq, hadv_cX] at hfalse
                  contradiction
              refine ⟨hov2, ?_⟩
              intro idx hidx2 hlt
              exact hraw_ne (w.size + w.cut.extra + idx) (by omega) hlt (by omega)
            · -- 子情况 3：w.size ≥ j + 1（cX 落在历史段中）
              refine ⟨rawStartOverlap_of_three_raw hdrop_ps hov_w
                  (hraw_ne w.size h3 (by omega) (by omega))
                  (hraw_ne (w.size + 1) (by omega) (by omega) (by omega))
                  (hraw_ne (w.size + 2) (by omega) (by omega) (by omega)), ?_⟩
              intro idx hidx2 hlt
              exact hraw_ne (w.size + w.cut.extra + idx) (by omega) hlt (by omega)
        -- 最后证 rawTail'（S0 或 S1）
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
              cX.start.pivot.extreme ≠ tip ∧
              skips d tip u0.stop.pivot.extreme mid ∧
              pos' (j + 1) = pos' j + 3 ∧
              origPens.drop (pos' j) = aOrig :: p2 :: p3 :: origPens.drop (pos' j + 3) ∧
              splice? aOrig p3 = some cX ∧
              (∀ idx, 3 ≤ idx → idx < res.1.length → idx ≠ j →
                pos' (idx + 1) = pos' idx + 1 ∧ res.1[idx]? = origPens[pos' idx]?)) := by
          rcases hcut with ⟨rfl, hcle, hcut_ps, _, mid', s', t', tail', happly_eq, hj2_eq,
              hmid'_even, hsk', hs'_not, hs'_dir, ht'_dir, ht'_ne, hs'_stop⟩ | ⟨hne, hceq⟩
          · -- r = .noGap：在 xs1 = w.cut.head :: (mid' ++ s' :: t' :: tail') 上做 edit1 j2
            set j2 := k - w.cut.extra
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
            -- 公共小引理：对 xs1 中下标 idx ≥ 1，xs1[idx]? = ps[w.size + w.cut.extra + idx]?
            have hxs1_get : ∀ idx, 1 ≤ idx →
                (w.cut.apply (ps.drop (w.size + 1)))[idx]? = ps[w.size + w.cut.extra + idx]? := by
              intro idx h1
              cases idx with
              | zero => omega
              | succ u =>
                simp only [Cut.apply, List.getElem?_cons_succ, List.getElem?_drop]
                congr 1; omega
            rcases sweep1_cases t' tail' with hsw0 | ⟨p2', p3', bs', cX', htail'_eq, _, hsp', hsw2⟩
            · -- sweep1 未合并（h = 0）：直接回态 S0
              left
              have hres1 : res.1 = w.cut.apply (ps.drop (w.size + 1)) := by
                rw [congrArg Prod.fst hedit_eq, hsw0]; simpa [Cut.apply] using hxs1_split.symm
              have hres2 : res.2 = 0 := by rw [congrArg Prod.snd hedit_eq, hsw0]
              intro idx hidx3 hlt
              have hlen_res : res.1.length + w.size + w.cut.extra = ps.length := by
                rw [hres1]; simp only [Cut.apply, List.length_cons, List.length_drop]
                have := (cutAt_bounds a.dir f0 (ps.drop (w.size + 1)) k w.cut hcut_ps).2.1
                simp [List.length_drop] at this; omega
              have hraw := hraw_after_cut idx (by omega) (by omega)
              have hpos_idx : pos' idx = pos (w.size + w.cut.extra + idx) := by
                dsimp only [pos', shift]; rw [hres2]; congr 1; split_ifs <;> omega
              have hpos_idx1 : pos' (idx + 1) = pos (w.size + w.cut.extra + idx + 1) := by
                dsimp only [pos', shift]; rw [hres2]; congr 1; split_ifs <;> omega
              rw [hpos_idx, hpos_idx1, hres1, hxs1_get idx (by omega)]
              exact hraw
            · -- sweep1 合并了（h = 2，cX' 位于下标 j2）
              have hres1 : res.1 = (w.cut.head :: mid' ++ [s']) ++ cX' :: bs' := by
                rw [congrArg Prod.fst hedit_eq, hsw2, htail'_eq]; rfl
              have hres2 : res.2 = 2 := by rw [congrArg Prod.snd hedit_eq, hsw2]
              have hres_len : res.1.length + w.size + w.cut.extra + 2 = ps.length := by
                have hed := edit1_len j2 (w.cut.apply (ps.drop (w.size + 1)))
                rw [← hres_def, hres2] at hed
                simp only [Cut.apply, List.length_cons, List.length_drop] at hed
                have := (cutAt_bounds a.dir f0 (ps.drop (w.size + 1)) k w.cut hcut_ps).2.1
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
              · -- 进入新态 S1！
                right
                have hres_s1 : res.1 = w.cut.head :: (mid' ++ s' :: cX' :: bs') := by
                  simpa [List.cons_append, List.append_assoc] using hres1
                have hhead_dir : w.cut.head.dir ≠ a.dir := by
                  have := (cutAt_bounds a.dir f0 (ps.drop (w.size + 1)) k w.cut hcut_ps).2.2.2
                  rwa [this]
                have hcX'_st : cX'.start = t'.start := (splice_ends hsp').1
                have hcX'_dir : cX'.dir ≠ a.dir := by
                  have : cX'.dir = t'.dir := by simp only [Pen.dir, hcX'_st]
                  rwa [this]
                -- 证 pos' (j2 + 1) = pos' j2 + 3 与 origPens.drop (pos' j2) = t' :: p2' :: p3' :: ...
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
                obtain ⟨hpos3, horig3⟩ := drop_three_of_raw hps_drop_j2
                  (hraw_after_cut j2 (by omega) (by omega))
                  (hraw_after_cut (j2 + 1) (by omega) (by omega))
                  (hraw_after_cut (j2 + 2) (by omega) (by omega))
                have hpos'_j2 : pos' j2 = pos (w.size + w.cut.extra + j2) := by
                  dsimp only [pos', shift]; congr 1; split_ifs <;> omega
                have hpos'_j2_1 : pos' (j2 + 1) = pos (w.size + w.cut.extra + j2 + 3) := by
                  dsimp only [pos', shift]; rw [hres2]; congr 1; split_ifs <;> omega
                refine ⟨a.dir, f0.start.pivot.extreme, w.cut.head, mid', s', cX', bs', t', p2', p3',
                  by omega, by omega, hres_s1, hhead_dir, hs'_dir, hcX'_dir,
                  by rw [hcX'_st]; exact hs'_stop, hs'_not, by rw [hcX'_st]; exact ht'_ne, hsk',
                  by rw [← hj2_eq, hpos'_j2, hpos'_j2_1]; exact hpos3,
                  by rw [← hj2_eq, hpos'_j2]; exact horig3,
                  hsp', fun idx h3i hlti hnei => hidx_ne idx h3i hlti (by omega)⟩
              · -- j2 < 4（实为 j2 = 2），故所有 idx ≥ 3 均 ≠ j2，直接回态 S0！
                left
                have hj2_le2 : j2 ≤ 2 := by omega
                intro idx hidx3 hlt
                exact hidx_ne idx hidx3 hlt (by omega)
          · -- r ≠ .noGap：w.cut = ⟨f0, 0⟩ 且 reduceB1 不做 edit1，h = 0，直接回态 S0！
            left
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

/-- A 项 / C 项一般定理（D3 变体，`RawValidAll`）：
确认笔只并紧邻一根被包住的同向笔（`sweep1`）时，在任意共端链与双向几何前提及合法起点下，
`traceD3 pens start` 输出的全部段（含未完成末段）其原始笔切片均通过主干 `segmentOfPens`。 -/
theorem d3_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (projRows (traceD3 pens start)) := by
  unfold traceD3 traceBWith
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
  have hinv0 : D3Inv pens (start + ·) ps :=
    { pm := hpm0
      ch := ch.drop start
      hg := fun d' p hp => hg d' p (List.mem_of_mem_drop hp)
      startOv := Or.inl ⟨by simp [ps], by funext x; simp⟩
      rawTail := Or.inl fun idx _ _ => ⟨by omega, by simp [ps, List.getElem?_drop]⟩ }
  exact walkD3_rawValidAll pens (start + ·) ps ps.length ch hg hinv0

/-- A 项定理（D3 变体，`RawValid`）。 -/
theorem d3_rawValid (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValid pens (projRows (traceD3 pens start)) :=
  rawValid_of_rawValidAll (d3_rawValidAll pens start ch hg hstart)

end FM33.Step4.D3


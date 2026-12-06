import ChanExplore.AbsorbBProof
import ChanExplore.ClockSpec

namespace FM33.Absorb.B
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

/-- 扫描尚会受延拓影响时，旧确认笔之后至多剩一笔。可一次延拓任意多笔。 -/
theorem sweep_prefix (a : Pen P) (xs z : List (Pen P)) :
    sweep a (xs++z) = sweep a xs ∨ (xs.drop (sweep a xs).extra).length ≤ 1 := by
  induction xs using List.twoStepInduction generalizing a with
  | nil => exact Or.inr (by simp)
  | singleton x => exact Or.inr (by simp)
  | cons_cons x b bs ih _ =>
    simp only [List.cons_append,sweep]
    by_cases inc : a.range.contains b.range
    · simp only [ite_eq_left inc]
      cases sp : splice? a b with
      | none => exact Or.inl rfl
      | some g =>
        rcases ih g with e | l
        · exact Or.inl (by simp only [e])
        · exact Or.inr (by simpa only [List.drop_succ_cons] using l)
    · simp [inc]

theorem sweep_bound (a : Pen P) (xs : List (Pen P)) : (sweep a xs).extra ≤ xs.length := by
  induction xs using List.twoStepInduction generalizing a with
  | nil => rfl
  | singleton _ => exact Nat.zero_le _
  | cons_cons x b bs ih _ =>
    simp only [sweep,List.length_cons]
    split
    · cases h : splice? a b with
      | none => exact Nat.zero_le _
      | some g => exact Nat.add_le_add_right (ih g) 2
    · exact Nat.zero_le _

theorem edit_append (j : Nat) (xs z : List (Pen P)) :
    let a := edit j xs; let b := edit j (xs++z)
    (b.1 = a.1 ++ z ∧ a.2 = b.2) ∨ a.1.length ≤ j+2 := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => exact Or.inr (Nat.zero_le _)
    | cons a as =>
      rcases sweep_prefix a as z with e | h
      · left
        simp only [List.cons_append,edit,e,Cut.apply,List.drop_append_of_le_length (sweep_bound a as)]
        trivial
      · right
        change (as.drop (sweep a as).extra).length+1 ≤ 2
        omega
  | succ j ih =>
    cases xs with
    | nil => exact Or.inr (Nat.zero_le _)
    | cons a as =>
      rcases ih as with ⟨ht,eq⟩ | h
      · exact Or.inl ⟨congrArg (a::·) ht,eq⟩
      · right; change (edit j as).1.length+1 ≤ _; omega

theorem L1 {j : Nat} (hj : j ≤ 2) (xs : List (Pen P)) (p : Pen P) :
    ((edit j (xs++[p])).1 = (edit j xs).1 ++ [p] ∧ (edit j xs).2 = (edit j (xs++[p])).2) ∨
      (edit j xs).1.length ≤ 4 :=
  (edit_append j xs [p]).imp_right (fun h => by omega)

theorem break_short (d : Dir) (ps qs : List (Pen P)) (h : qs.length < 3) :
    breakPure d ps qs = none := by
  unfold breakPure
  cases (stdFeatureSeq d (featureSeq d ps)).getLast? <;> try rfl
  cases qs with
  | nil => rfl
  | cons a qs =>
    cases qs with
    | nil => rfl
    | cons b qs =>
      cases qs with
      | nil => rfl
      | cons c cs => simp at h; omega

theorem at_short (ps : List (Pen P)) (h : ps.length ≤ 5) : atTime 0 0 ps = none := by
  unfold atTime
  cases a : ps.head? with
  | none => rfl
  | some f =>
    apply List.findSome?_eq_none_iff.mpr
    intro n hn
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hn
    have he := break_short f.dir (ps.take (3+2*j)) (ps.drop (3+2*j)) (by simp; omega)
    simp [he]

theorem winner_short (ps : List (Pen P)) (h : ps.length ≤ 5) : winner 0 0 ps = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro xs hx
  exact at_short xs (((List.mem_inits _ _).mp hx).length_le.trans h)

theorem open_emptyB (pos : Nat → Nat) (xs : List (Pen P)) :
    confirmedRows ((openRow 0 0 xs).toList.map (rowAt pos)) = [] := by
  cases h : openRow 0 0 xs with
  | none => rfl
  | some r =>
    obtain ⟨n,_,hr⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨s,_,e⟩ := Option.map_eq_some_iff.mp hr
    subst r; rfl

theorem L2 (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat) (h : ps.length ≤ 5) :
    confirmedRows (walkB pos ps fuel) = [] := by
  cases fuel with
  | zero => rfl
  | succ f => simp only [walkB,winner_short ps h,open_emptyB]

/-- 此条件可在短输入单边逐段检查，不量化延拓、未来赢家或输出记录。 -/
def anchored (ps : List (Pen P)) : Nat → Prop
  | 0 => True
  | f+1 =>
    match winner 0 0 ps with
    | none => True
    | some w =>
      let k := w.row.confirmIdx.getD 0
      (w.row.seg.endedBy = some .noGap → k - w.cut.extra ≤ 3) ∧
      anchored (reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size+1))).1 f

theorem walk_anchored (pos : Nat → Nat) {xs ys : List (Pen P)} (f g : Nat)
    (hp : xs <+: ys) (hf : f ≤ g) (ok : anchored xs f) :
    confirmedRows (walkB pos xs f) <+: confirmedRows (walkB pos ys g) := by
  induction f generalizing xs ys pos g with
  | zero => simp [walkB,confirmedRows]
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases hx : winner 0 0 xs with
      | none => simp only [walkB,hx,open_emptyB,List.nil_prefix]
      | some w =>
        have ip : xs.inits <+: ys.inits := by obtain ⟨z,rfl⟩ := hp; simp
        have hy : winner 0 0 ys = some w := ip.findSome?_eq_some hx
        simp only [anchored,hx] at ok
        let k := w.row.confirmIdx.getD 0
        let rawX := xs.drop (w.size+1)
        let rawY := ys.drop (w.size+1)
        let red := reduceB w.cut w.row.seg.endedBy k
        have raw : w.cut.apply rawX <+: w.cut.apply rawY := by
          obtain ⟨z,hz⟩ := (hp.drop (w.size+1)).drop w.cut.extra
          exact ⟨z,congrArg (w.cut.head::·) hz⟩
        have dich : ((red rawX).1 <+: (red rawY).1 ∧ (red rawX).2 = (red rawY).2) ∨
            (red rawX).1.length ≤ 5 := by
          by_cases ng : w.row.seg.endedBy = some .noGap
          · obtain ⟨z,hz⟩ := raw
            simp only [red,reduceB,ite_eq_left ng,← hz]
            have v := ok.1 ng
            apply (edit_append (k-w.cut.extra) (w.cut.apply rawX) z).imp
            · intro ⟨eq,h⟩; exact ⟨⟨z,eq.symm⟩,h⟩
            · exact (fun h => by dsimp [k] at h ⊢; omega)
          · exact Or.inl (by simpa [red,reduceB,ng] using raw)
        let pos' := shift pos w.size w.cut.extra (k-w.cut.extra)
        have tail : confirmedRows (walkB (pos' (red rawX).2) (red rawX).1 f) <+:
            confirmedRows (walkB (pos' (red rawY).2) (red rawY).1 g) := by
          rcases dich with ⟨pr,eq⟩ | short
          · rw [eq]; exact ih _ _ pr (by omega) ok.2
          · rw [L2 _ _ _ short]; simp
        simp only [walkB,hx,hy,confirmedRows,List.filter_cons]
        obtain ⟨z,hz⟩ := tail
        split <;> exact ⟨z,by simpa only [confirmedRows,pos',red,rawX,rawY,k,List.cons_append,List.cons.injEq,true_and] using hz⟩

theorem stable_of_anchored (pens : List (Pen P)) (k start : Nat)
    (ok : anchored ((pens.take k).drop start) ((pens.take k).drop start).length) :
    confirmedRows (traceB (pens.take k) start) <+: confirmedRows (traceB pens start) := by
  have hp := (List.take_prefix k pens).drop start
  exact walk_anchored _ _ _ hp hp.length_le ok

theorem frac_last (d : Dir) (tip base : P) (i : Nat) (xs : List (Pen P)) (p : Pen P) (k : Nat)
    (old : fracIdx d tip base i xs = none) (newHit : fracIdx d tip base i (xs++[p]) = some k) :
    k = i+xs.length := by
  induction xs generalizing i base with
  | nil =>
    simp only [List.nil_append,fracIdx] at newHit
    split_ifs at newHit; simp_all [fracIdx]
  | cons a as ih =>
    simp only [List.cons_append,fracIdx] at old newHit
    split at old <;> simp_all
    split at old <;> simp_all
    · have := ih _ _ old newHit; omega
    · split at old <;> simp_all
      have := ih _ _ old newHit; omega

/-- 几何链在最后一笔从未命中转为实观察器命中时，冻结处方恰把确认笔移到下标 2。 -/
theorem observed_anchor (d : Dir) (f p : Pen P) (xs : List (Pen P)) (i j : Nat)
    (ch : (f::(xs++[p])).IsChain links) (hg : geometry d (f::(xs++[p]))) (hr : f.dir ≠ d)
    (nt : noTie d f.start.pivot.extreme (xs++[p]))
    (old : observeBreakFractal d .noGap f.start.pivot.extreme f.stop.pivot.extreme i
      [elem f j] [] false false xs = none)
    (newHit : observeBreakFractal d .noGap f.start.pivot.extreme f.stop.pivot.extreme i
      [elem f j] [] false false (xs++[p]) = some .noGap) :
    ∃ c, cutAt d f (xs++[p]) (xs.length+1) = some c ∧ xs.length+1 = c.extra+2 := by
  have sub : f::xs <+: f::(xs++[p]) := ⟨[p],rfl⟩
  rw [T2 d f xs i j ((List.isChain_append.mp (show ((f::xs)++[p]).IsChain links from ch)).1) (fun q h => hg q (sub.mem h)) hr,
      ← fracIdx_spec d _ _ 1] at old
  rw [T2 d f _ i j ch hg hr,← fracIdx_spec d _ _ 1] at newHit
  obtain ⟨k,hk,_⟩ := Option.map_eq_some_iff.mp newHit
  have old' := Option.map_eq_none_iff.mp old
  have last := frac_last d _ _ 1 xs p k old' hk
  have nt' : noTie d f.start.pivot.extreme ((xs++[p]).take k) :=
    fun q hq => nt q (List.mem_of_mem_take hq)
  obtain ⟨c,h,ex,_⟩ := A1_forward d f _ k ch hr nt' hk
  have eq : k = xs.length+1 := by omega
  exact ⟨c,by simpa only [reduce,hk,eq] using h,by omega⟩

def starts (ps : List (Pen P)) := ps.map (fun p => p.start.pivot.extreme)

theorem sweep_start (a : Pen P) (xs : List (Pen P)) : (sweep a xs).head.start = a.start := by
  induction xs using List.twoStepInduction generalizing a with
  | nil => rfl
  | singleton _ => rfl
  | cons_cons x b bs ih _ =>
    simp only [sweep]
    split
    · cases h : splice? a b with
      | none => rfl
      | some g => exact (ih g).trans (splice_ends h).1
    · rfl

theorem edit_starts (j : Nat) (ps : List (Pen P)) :
    (starts (edit j ps).1).Sublist (starts ps) := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => exact List.Sublist.refl _
    | cons a xs =>
      change ((sweep a xs).head.start.pivot.extreme :: starts (xs.drop (sweep a xs).extra)).Sublist
        (a.start.pivot.extreme :: starts xs)
      rw [sweep_start]
      exact ((List.drop_sublist _ _).map _).cons_cons _
  | succ j ih =>
    cases ps with
    | nil => exact List.Sublist.refl _
    | cons a xs => exact (ih xs).cons_cons _

theorem nodup_reduceB (c : Cut P) (f : Pen P) (k : Nat) (xs : List (Pen P))
    (hs : c.head.start = f.start) (nt : (starts (f::xs)).Nodup) (kind : Option SegTermKind) :
    (starts (reduceB c kind k xs).1).Nodup := by
  have sub : (starts (c.apply xs)).Sublist (starts (f::xs)) := by
    change (c.head.start.pivot.extreme :: starts (xs.drop c.extra)).Sublist
      (f.start.pivot.extreme :: starts xs)
    rw [hs]; exact ((List.drop_sublist _ _).map _).cons_cons _
  unfold reduceB
  split
  · exact nt.sublist ((edit_starts _ _).trans sub)
  · exact nt.sublist sub

theorem observeBreakFractal_kind (d : Dir) (kind r : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (a b : Bool) (xs : List (Pen P))
    (h : observeBreakFractal d kind tip base i u v a b xs = some r) : r = kind := by
  induction xs generalizing i u v a b with
  | nil => simp [observeBreakFractal] at h
  | cons p ps ih =>
    simp only [observeBreakFractal] at h
    by_cases hadv : advances d tip p.stop.pivot.extreme = true
    · rw [ite_eq_left hadv] at h; contradiction
    · rw [ite_eq_right hadv] at h
      cases kind <;> dsimp only at h <;>
        (split_ifs at h <;> first | exact (Option.some.inj h).symm | exact ih _ _ _ _ _ h)

theorem segmentOfPens_endedBy (i : Nat) (reason : Option SegTermKind) (xs : List (Pen P)) (s : Segment P)
    (h : segmentOfPens i reason xs = some s) : s.endedBy = reason := by
  cases xs with
  | nil => simp [segmentOfPens] at h
  | cons a xs =>
    cases xs with
    | nil => simp [segmentOfPens] at h
    | cons b xs =>
      cases xs with
      | nil => simp [segmentOfPens] at h
      | cons c more =>
        simp only [segmentOfPens] at h
        split at h
        · cases h; rfl
        · contradiction

theorem noTie_of_nodup (d : Dir) (f : Pen P) (xs : List (Pen P))
    (h : (starts (f :: xs)).Nodup) : noTie d f.start.pivot.extreme xs := by
  intro p hp _ eq
  have hcons := List.nodup_cons.mp (show (f.start.pivot.extreme :: starts xs).Nodup from h)
  exact hcons.1 (List.mem_map.mpr ⟨p, hp, eq⟩)

theorem short_obs_none (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (ch : (f :: xs).IsChain links) (hr : f.dir ≠ d) (h : xs.length ≤ 1) :
    observeBreakFractal d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs = none := by
  cases xs with
  | nil => rfl
  | cons s rest =>
    obtain rfl : rest = [] := by simpa using h
    have sd := other_dir (dir_next (List.isChain_cons_cons.mp ch).1) hr
    simp [observeBreakFractal, sd]

theorem cutAt_take_eq (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : Cut P)
    (h : cutAt d f (xs.take k) k = some c) : cutAt d f xs k = some c := by
  unfold cutAt at h ⊢
  simp only [List.take_take, Nat.min_self] at h
  generalize hj : mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = j at h ⊢
  by_cases hz : j = 0
  · subst hz; simpa using h
  · simp only [hz, ite_false] at h ⊢
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at h ⊢
    obtain ⟨p, hget, g, hsp, hc⟩ := h
    have hidx : (f :: xs)[j]? = some p := by
      cases j with
      | zero => exact absurd rfl hz
      | succ j' =>
        simp only [List.getElem?_cons_succ, List.getElem?_take] at hget ⊢
        split at hget
        · exact hget
        · contradiction
    exact ⟨p, hidx, g, hsp, hc⟩

theorem geometry_both_of_A2 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P)
    (ch : (f :: xs).IsChain links) (hg : ∀ d', geometry d' (f :: xs)) (hr : f.dir ≠ d)
    (rc : reduce d f xs = some c) :
    (c.apply xs).IsChain links ∧ (∀ d', geometry d' (c.apply xs)) ∧ c.head.start = f.start := by
  obtain ⟨ch', hgd, hdir⟩ := A2 d f xs c ch (hg d) hr rc
  have hst := reduce_start d f xs c ch hr rc
  refine ⟨ch', ?_, hst⟩
  intro d'
  by_cases hdd : d' = d
  · subst hdd; exact hgd
  · intro p hp rev
    rcases List.mem_cons.mp hp with rfl | hmem
    · have : c.head.dir = d' := by
        rw [hdir]; cases hd : f.dir <;> cases d <;> cases d' <;> simp_all
      exact absurd this rev
    · exact hg d' p (List.mem_cons_of_mem _ (List.mem_of_mem_drop hmem)) rev

private theorem observed_frac_last (d : Dir) (f p : Pen P) (xs : List (Pen P)) (i j : Nat)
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

private theorem winner_step (ps : List (Pen P)) (w : Win P)
    (ch : ps.IsChain links) (hg : ∀ d, geometry d ps) (nd : (starts ps).Nodup)
    (hw : winner 0 0 ps = some w) :
    let k := w.row.confirmIdx.getD 0
    (w.row.seg.endedBy = some .noGap → k - w.cut.extra ≤ 3) ∧
    let qs := (reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))).1
    qs.IsChain links ∧ (∀ d, geometry d qs) ∧ (starts qs).Nodup := by
  obtain ⟨t, ht_le, hat, hmin⟩ := (FM33.Stable.inits_clock ps (atTime 0 0) w).mp hw
  set pre := ps.take t
  have hpre_len : pre.length = t := List.length_take_of_le ht_le
  unfold atTime at hat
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
  -- 解构 breakPure 以提取 f::s::u::rest 及门条件
  have hbrk_copy := hbrk
  unfold breakPure at hbrk_copy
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
      | cons s rest2 =>
        cases rest2 with
        | nil => simp [hafter_eq] at hbrk_copy
        | cons u rest =>
          rw [hafter_eq] at hbrk_copy
          dsimp only at hbrk_copy
          by_cases hgate1 : (f.dir = a.dir || s.dir ≠ a.dir || u.dir = a.dir ||
              !decide (overlapsList f.range [s.range, u.range])) = true
          · rw [ite_eq_left hgate1] at hbrk_copy; contradiction
          rw [ite_eq_right hgate1] at hbrk_copy
          by_cases hgate2 : (!advances a.dir (if a.dir = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
          · rw [ite_eq_left hgate2] at hbrk_copy; contradiction
          rw [ite_eq_right hgate2] at hbrk_copy
          have hf_dir : f.dir ≠ a.dir := by
            intro heq; apply hgate1; simp [heq]
          have hkind_eq : r = (if hasFeatureGap l (elem f chunk.length) then .secondFractal else .noGap) :=
            observeBreakFractal_kind _ _ _ _ _ _ _ _ _ _ _ hbrk_copy
          have hafter_len : after.length = t - n := by
            simp [after, List.length_drop, hpre_len]
          have hk_eq : k = (s :: u :: rest).length := by
            simp [k, hafter_eq]
          have hnt_le : n + 3 ≤ t := by
            have : after.length = rest.length + 3 := by simp [hafter_eq]
            omega
          -- ps.drop n 与 after 的关系
          set full_xs := ps.drop (n + 1)
          have hdrop_n : ps.drop n = f :: full_xs := by
            have hpre_drop : (ps.drop n).take (t - n) = f :: s :: u :: rest := by
              simpa [after, pre, List.drop_take] using hafter_eq
            cases hd : ps.drop n with
            | nil => simp [hd] at hpre_drop
            | cons f0 rest0 =>
              rw [hd] at hpre_drop
              have hsub : t - n = (t - n - 1) + 1 := by omega
              rw [hsub, List.take_succ_cons] at hpre_drop
              have hf0 : f0 = f := (List.cons.inj hpre_drop).1
              subst hf0
              have hrest0 : rest0 = full_xs := by
                have := congrArg List.tail hd
                simpa [full_xs, List.tail_drop] using this.symm
              rw [hrest0]
          have htail_take : after.tail = full_xs.take k := by
            have h1 : after.tail = (ps.take t).drop (n + 1) := by
              simp [after, pre, List.tail_drop]
            rw [h1, List.drop_take]
            congr 1; omega
          have ch_full : (f :: full_xs).IsChain links := hdrop_n ▸ ch.drop n
          have hg_full : ∀ d', geometry d' (f :: full_xs) := fun d' p hp =>
            hg d' p (List.mem_of_mem_drop (hdrop_n.symm ▸ hp))
          have nd_full : (starts (f :: full_xs)).Nodup :=
            nd.sublist (hdrop_n ▸ ((List.drop_sublist n ps).map _))
          dsimp only
          rw [hseg_end]
          by_cases hr_ng : r = .noGap
          · subst hr_ng
            rw [ite_eq_left rfl] at hcut
            have hmode_ng : (if hasFeatureGap l (elem f chunk.length) then SegTermKind.secondFractal else .noGap) = .noGap :=
              hkind_eq.symm
            rw [hmode_ng] at hbrk_copy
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
              rw [← hys_eq, htail_take]
              have : (f :: full_xs).take (k + 1) = f :: full_xs.take k := rfl
              exact this ▸ ch_full.take (k + 1)
            have hg_after : ∀ d', geometry d' (f :: (ys' ++ [p])) := by
              intro d' q hq
              rw [← hys_eq, htail_take] at hq
              rcases List.mem_cons.mp hq with rfl | hmem
              · exact hg_full d' q (by simp)
              · exact hg_full d' q (List.mem_cons_of_mem _ (List.mem_of_mem_take hmem))
            have nd_after : (starts (f :: (ys' ++ [p]))).Nodup := by
              rw [← hys_eq, htail_take]
              exact nd_full.sublist (((List.take_sublist k full_xs).map _).cons_cons _)
            have nt_after : noTie a.dir f.start.pivot.extreme (ys' ++ [p]) :=
              noTie_of_nodup a.dir f (ys' ++ [p]) nd_after
            have hnewHit : observeBreakFractal a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                (chunk.length + 1) [elem f chunk.length] [] false false (ys' ++ [p]) = some .noGap := by
              have : ys' ++ [p] = s :: u :: rest := by
                simpa [hafter_eq] using hys_eq.symm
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
                      have hsu : s' = s ∧ u' = u := by
                        have h1 : (s' :: u' :: rest') ++ [p] = s :: u :: rest := by
                          rw [← hys', ← hys_eq, hafter_eq]; rfl
                        simp at h1; exact ⟨h1.1, h1.2.1⟩
                      obtain ⟨rfl, rfl⟩ := hsu
                      set pre' := ps.take (t - 1)
                      have hprev_none : atTime 0 0 pre' = none := hmin (t - 1) (by omega)
                      have hpre'_len : pre'.length = t - 1 := List.length_take_of_le (by omega)
                      have ht_ge4 : n + 4 ≤ t := by
                        have : ys'.length ≥ 2 := by omega
                        omega
                      have hpre'_head : pre'.head? = some a := by
                        have h1 : pre' = pre.take (t - 1) := by
                          simp [pre', pre, List.take_take]
                        rw [h1]
                        cases hp : pre with
                        | nil => simp [hp] at hhead
                        | cons x xs =>
                          rw [hp] at hhead; cases hhead
                          have : t - 1 = (t - 2) + 1 := by omega
                          rw [this, List.take_succ_cons]; rfl
                      have hpre'_chunk : pre'.take n = chunk := by
                        simp [pre', chunk, pre, List.take_take,
                          show min n (t - 1) = n by omega, show min n t = n by omega]
                      have hpre'_drop : pre'.drop n = f :: ys' := by
                        have h1 : pre' = pre.take (t - 1) := by
                          simp [pre', pre, List.take_take]
                        rw [h1, List.drop_take]
                        have h2 : after = f :: (ys' ++ [p]) := by
                          have := congrArg (f :: ·) hys_eq
                          simpa [hafter_eq] using this
                        have hsub : t - 1 - n = ys'.length + 1 := by omega
                        change after.take (t - 1 - n) = f :: ys'
                        rw [h2, hsub, List.take_succ_cons, List.take_append_of_le_length (le_refl _), List.take_length]
                      have hbrk' : breakPure a.dir chunk (f :: ys') = some .noGap := by
                        unfold breakPure
                        rw [hlast, hys']
                        dsimp only
                        rw [ite_eq_right hgate1, ite_eq_right hgate2]
                        simpa [hmode_ng, hys'] using hobs
                      have hn_in' : n ∈ sizes pre'.length := by
                        simp only [sizes, List.mem_map, List.mem_range]
                        exact ⟨m, by rw [hpre'_len]; omega, rfl⟩
                      have ch_ys' : (f :: ys').IsChain links :=
                        (List.isChain_append.mp (show ((f :: ys') ++ [p]).IsChain links from ch_after)).1
                      obtain ⟨c0, hc0⟩ := cutAt_exists a.dir f ys' ys'.length ch_ys' hf_dir
                      unfold atTime at hprev_none
                      simp only [Bind.bind, Option.bind, Pure.pure, hpre'_head] at hprev_none
                      have hfn := List.findSome?_eq_none_iff.mp hprev_none n hn_in'
                      simp only [hpre'_chunk, hpre'_drop, hbrk', hseg, List.head?_cons, List.tail_cons,
                        List.length_cons, Nat.add_sub_cancel, ite_true, hc0] at hfn
                      contradiction
            obtain ⟨c', hc', hk_ex⟩ := observed_anchor a.dir f p ys' (chunk.length + 1) chunk.length
              ch_after (hg_after a.dir) hf_dir nt_after hold hnewHit
            have hcut_eq : cutAt a.dir f (ys' ++ [p]) (ys'.length + 1) = some c := by
              rwa [← hys_eq, hys_len]
            rw [hcut_eq] at hc'; cases hc'
            have hfrac_after : fracIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 after.tail = some k := by
              rw [hys_eq, ← hys_len]
              exact observed_frac_last a.dir f p ys' (chunk.length + 1) chunk.length
                ch_after (hg_after a.dir) hf_dir hold hnewHit
            have hfrac_full : fracIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 full_xs = some k := by
              have hsplit : after.tail ++ full_xs.drop k = full_xs := by
                rw [htail_take, List.take_append_drop]
              rw [← hsplit]
              exact fracIdx_append a.dir _ _ 1 k _ _ hfrac_after
            have hcut_full : cutAt a.dir f full_xs k = some c :=
              cutAt_take_eq a.dir f full_xs k c (htail_take ▸ hcut)
            have hred_full : reduce a.dir f full_xs = some c := by
              simp [reduce, hfrac_full, hcut_full]
            obtain ⟨ch_red, hg_red, hst_red⟩ := geometry_both_of_A2 a.dir f full_xs c ch_full hg_full hf_dir hred_full
            refine ⟨fun _ => by simp only [Option.getD_some]; omega, ?_, ?_, ?_⟩
            · simp only [reduceB, ite_true]
              exact (edit_good .up (k - c.extra) (c.apply full_xs) ch_red (hg_red .up)).1
            · intro d'
              simp only [reduceB, ite_true]
              exact (edit_good d' (k - c.extra) (c.apply full_xs) ch_red (hg_red d')).2.1
            · exact nodup_reduceB c f k full_xs hst_red nd_full (some .noGap)
          · have hne : some r ≠ some .noGap := fun h => hr_ng (Option.some.inj h)
            rw [ite_eq_right hr_ng] at hcut
            cases hcut
            refine ⟨fun h => absurd h hne, ?_, ?_, ?_⟩
            · simpa [reduceB, hne, Cut.apply] using ch_full
            · intro d'; simpa [reduceB, hne, Cut.apply] using hg_full d'
            · simpa [reduceB, hne, Cut.apply] using nd_full

theorem anchored_of_good (ps : List (Pen P)) (fuel : Nat)
    (ch : ps.IsChain links) (hg : ∀ d, geometry d ps) (nd : (starts ps).Nodup) :
    anchored ps fuel := by
  induction fuel generalizing ps with
  | zero => trivial
  | succ f ih =>
    simp only [anchored]
    cases hw : winner 0 0 ps with
    | none => trivial
    | some w =>
      obtain ⟨hbound, ch', hg', nd'⟩ := winner_step ps w ch hg nd hw
      exact ⟨hbound, ih _ ch' hg' nd'⟩

/-- B3（无并列前提下的 M4b 延拓稳定）：不再需要 `anchored` 证书前提。
无并列采用全列起价互异 `(starts pens).Nodup`（已证经收缩保持）。 -/
theorem B3 (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) (nd : (starts pens).Nodup) :
    confirmedRows (traceB (pens.take k) start) <+: confirmedRows (traceB pens start) := by
  apply stable_of_anchored pens k start
  set ps := (pens.take k).drop start
  have hsub : ps.Sublist pens := (List.drop_sublist start (pens.take k)).trans (List.take_sublist k pens)
  have ch' : ps.IsChain links := (ch.take k).drop start
  have hg' : ∀ d, geometry d ps := fun d p hp => hg d p (hsub.mem hp)
  have nd' : (starts ps).Nodup := nd.sublist (hsub.map _)
  exact anchored_of_good ps ps.length ch' hg' nd'

end FM33.Absorb.B

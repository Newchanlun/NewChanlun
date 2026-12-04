import ChanExplore.AbsorbBProof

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
  obtain ⟨c,h,ex,_⟩ := A1_forward d f _ k ch hr nt hk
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

end FM33.Absorb.B

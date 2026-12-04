import ChanExplore.AbsorbB

namespace FM33.Absorb.B
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

theorem splice_ends {a b g : Pen P} (h : splice? a b = some g) :
    g.start = a.start ∧ g.stop.pivot = b.stop.pivot := by
  unfold splice? at h
  split at h
  · cases h; exact ⟨rfl,rfl⟩
  · contradiction

theorem splice_fits (d : Dir) {a b g : Pen P} (inc : a.range.contains b.range)
    (h : splice? a b = some g) (fit : fits d a) : fits d g := by
  obtain ⟨s,t⟩ := splice_ends h
  rw [cap_fits] at fit ⊢
  cases d <;> simp_all [advances,Bar.contains,Pen.range] <;> grind

theorem bridge {a x b : Pen P} {bs : List (Pen P)} (ch : (a::x::b::bs).IsChain links) :
    ∃ g, splice? a b = some g := by
  obtain ⟨ax,xb⟩ := List.isChain_cons_cons.mp ch
  have xx := (List.isChain_cons_cons.mp xb).1
  have same : b.dir = a.dir := by
    exact other_dir (dir_next xx) (Ne.symm (dir_next ax))
  have sep := (pen_sep a).2; have sep' := (pen_sep x).2
  change a.stop.pivot = x.start.pivot at ax
  change x.stop.pivot = b.start.pivot at xx
  rw [ax] at sep; rw [xx] at sep'
  obtain ⟨g,hh,_⟩ := splice_ready a b same (by omega)
  exact ⟨g,hh⟩

theorem step_good (d : Dir) {a x b g : Pen P} {bs : List (Pen P)}
    (ch : (a::x::b::bs).IsChain links) (hg : geometry d (a::x::b::bs))
    (inc : a.range.contains b.range) (sp : splice? a b = some g) :
    (g::bs).IsChain links ∧ geometry d (g::bs) := by
  obtain ⟨hs,he⟩ := splice_ends sp
  have cg : (g::bs).IsChain links := by
    cases bs with
    | nil => simp
    | cons u us =>
      obtain ⟨bu,hu⟩ := List.isChain_cons_cons.mp ch.tail.tail
      exact List.isChain_cons_cons.mpr ⟨by simpa only [links,he] using bu,hu⟩
  have gg : geometry d (g::bs) := by
    intro p hp rev
    rcases List.mem_cons.mp hp with rfl | mem
    · apply splice_fits d inc sp
      exact hg a (by simp) (by simpa only [Pen.dir,hs] using rev)
    · exact hg p (by simp [mem]) rev
  exact ⟨cg,gg⟩

theorem sweep_good (d : Dir) (a : Pen P) (xs : List (Pen P))
    (ch : (a::xs).IsChain links) (hg : geometry d (a::xs)) :
    let c := sweep a xs
    c.head.start = a.start ∧ (c.apply xs).IsChain links ∧ geometry d (c.apply xs) := by
  induction xs using List.twoStepInduction generalizing a with
  | nil => exact ⟨rfl,ch,hg⟩
  | singleton x => exact ⟨rfl,ch,hg⟩
  | cons_cons x b bs ih _ =>
    by_cases inc : a.range.contains b.range
    · obtain ⟨g,sp⟩ := bridge ch
      obtain ⟨hs,he⟩ := splice_ends sp
      obtain ⟨cg,gg⟩ := step_good d ch hg inc sp
      obtain ⟨s,c,h⟩ := ih g cg gg
      simp only [sweep,ite_eq_left inc,sp,Cut.apply,List.drop_succ_cons]
      exact ⟨s.trans hs,c,h⟩
    · simpa [sweep,inc,Cut.apply] using And.intro (rfl : a.start = a.start) (And.intro ch hg)

theorem edit_good (d : Dir) (j : Nat) (ps : List (Pen P))
    (ch : ps.IsChain links) (hg : geometry d ps) :
    let qs := (edit j ps).1
    qs.IsChain links ∧ geometry d qs ∧ qs.head?.map Pen.start = ps.head?.map Pen.start := by
  induction j generalizing ps with
  | zero =>
    cases ps with
    | nil => exact ⟨ch,hg,rfl⟩
    | cons a xs =>
      obtain ⟨s,c,g⟩ := sweep_good d a xs ch hg
      exact ⟨c,g, congrArg some s⟩
  | succ j ih =>
    cases ps with
    | nil => exact ⟨ch,hg,rfl⟩
    | cons a xs =>
      obtain ⟨c,g,s⟩ := ih xs ch.tail (fun p hp => hg p (by simp [hp]))
      simp only [edit]
      refine ⟨?_,?_,rfl⟩
      · cases hh : (edit j xs).1 with
        | nil => simp
        | cons b bs =>
          cases xs with
          | nil => simp [edit] at hh
          | cons x xs =>
            simp [hh] at s
            exact List.isChain_cons_cons.mpr ⟨by simpa only [links,s] using (List.isChain_cons_cons.mp ch).1,hh ▸ c⟩
      · intro p hp r
        rcases List.mem_cons.mp hp with rfl | mem
        · exact hg p (by simp) r
        · exact g p mem r

theorem B1 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P) (k : Nat)
    (ch : (f::xs).IsChain links) (hg : geometry d (f::xs)) (hr : f.dir ≠ d)
    (nt : noTie d f.start.pivot.extreme xs) (rc : reduce d f xs = some c) :
    let qs := (reduceB c (some .noGap) k xs).1
    qs.IsChain links ∧ geometry d qs ∧ qs.head?.map Pen.dir = some f.dir := by
  obtain ⟨ch',hg',hd⟩ := A2 d f xs c ch hg hr nt rc
  obtain ⟨u,v,w⟩ := edit_good d (k-c.extra) _ ch' hg'
  refine ⟨u,v,?_⟩
  change ((edit _ _).1.head?).map Pen.dir = _
  rw [← hd]
  simpa [Function.comp_def,Pen.dir,Cut.apply] using congrArg (Option.map (fun (s : RetainedFractal P) => if s.pivot.kind = .bottom then Dir.up else Dir.down)) w
theorem one_merge (d : Dir) {a b g : Pen P} (m : FeatureElem P) (i : Nat)
    (fit : fits d a) (fit' : fits d b) (mr : m.range = a.range)
    (inc : a.range.contains b.range) (sp : splice? a b = some g) :
    ∃ n, pushFeature d (elem b i) [m] = [n] ∧ n.range = g.range := by
  obtain ⟨hs,he⟩ := splice_ends sp
  have yes : hasInclusion m.range (elem b i).range := Or.inl (mr ▸ inc)
  simp only [pushFeature,ite_eq_left yes,List.cons.injEq,and_true]
  cases d <;> simp_all [elem,mergePair,Bar.contains,Pen.range,fits,near,far] <;> grind

theorem sweep_fold (d : Dir) (a : Pen P) (xs : List (Pen P)) (i : Nat) (m : FeatureElem P)
    (ch : (a::xs).IsChain links) (hg : geometry d (a::xs)) (hr : a.dir ≠ d)
    (mr : m.range = a.range) :
    ∃ n, pushPens d (i+1) [m] (xs.take (sweep a xs).extra) = [n] ∧ n.range = (sweep a xs).head.range := by
  induction xs using List.twoStepInduction generalizing a i m with
  | nil => exact ⟨m,rfl,mr⟩
  | singleton x => exact ⟨m,rfl,mr⟩
  | cons_cons x b bs ih _ =>
    by_cases inc : a.range.contains b.range
    · obtain ⟨g,sp⟩ := bridge ch
      obtain ⟨hs,_⟩ := splice_ends sp
      obtain ⟨cg,gg⟩ := step_good d ch hg inc sp
      have xd := other_dir (dir_next (List.isChain_cons_cons.mp ch).1) hr
      have bd : b.dir ≠ d := by simpa [xd,ne_comm] using dir_next (List.isChain_cons_cons.mp ch.tail).1
      obtain ⟨n,hp,hn⟩ := one_merge d m (i+2) (hg a (by simp) hr) (hg b (by simp) bd) mr inc sp
      obtain ⟨v,vr,vh⟩ := ih g (i+2) n cg gg (by simpa only [Pen.dir,hs] using hr) hn
      simp only [sweep,ite_eq_left inc,sp,List.take_succ_cons,pushPens,xd,ite_eq_right (not_not_intro (rfl : d = d)),ite_eq_left bd,hp]
      exact ⟨v,vr,vh⟩
    · simp only [sweep,ite_eq_right inc,List.take_zero,pushPens]
      exact ⟨m,rfl,mr⟩

theorem B2 (d : Dir) (a : Pen P) (xs : List (Pen P)) (i : Nat)
    (ch : (a::xs).IsChain links) (hg : geometry d (a::xs)) (hr : a.dir ≠ d) :
    ∃ n, pushPens d (i+1) [elem a i] (xs.take (sweep a xs).extra) = [n] ∧
      n.range = (sweep a xs).head.range :=
  sweep_fold d a xs i (elem a i) ch hg hr rfl
end FM33.Absorb.B

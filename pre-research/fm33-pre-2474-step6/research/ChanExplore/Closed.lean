import ChanExplore.Scans
namespace FM33
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

def near (d : Dir) (r : Bar P) := if d = .up then r.hi else r.lo
def far (d : Dir) (r : Bar P) := if d = .up then r.lo else r.hi
def liftL (d : Dir) (L e : P) := if advances d L e then e else L
def rightTurn (d : Dir) (xs : List (FeatureElem P)) : Bool :=
  match xs.reverse with
  | a::b::_ => if d = .up then a.range.strictDown b.range else a.range.strictUp b.range
  | _ => false
def fits (d : Dir) (p : Pen P) : Prop :=
  near d p.range = p.start.pivot.extreme ∧ far d p.range = p.stop.pivot.extreme

theorem single_step (d : Dir) (m e : FeatureElem P)
    (cap : advances d (near d m.range) (near d e.range) = false) :
    let u := pushFeature d e [m]
    (rightTurn d u = true ↔ near d e.range ≠ near d m.range ∧
      advances d.flip (far d m.range) (far d e.range) = true) ∧
    (rightTurn d u = false → ∃ n, u = [n] ∧ near d n.range = near d m.range ∧
      far d n.range = liftL d (far d m.range) (far d e.range)) := by
  dsimp only
  cases d <;> by_cases inc : hasInclusion m.range e.range <;>
    simp [pushFeature, inc, rightTurn, mergePair, near, far, liftL, advances, Dir.flip,
      Bar.strictUp, Bar.strictDown] at cap ⊢ <;>
    simp only [hasInclusion, Bar.contains] at inc <;> grind
#print axioms single_step

-- 指标只要求反向笔方向与价格包络一致，不限制顺向笔的振幅。
def geometry (d : Dir) (xs : List (Pen P)) :=
  ∀ p ∈ xs, p.dir ≠ d → fits d p

def links (p q : Pen P) := p.stop.pivot = q.start.pivot

theorem forward_fits (d : Dir) (p : Pen P) (hd : p.dir ≠ d)
    (h : advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true) : fits d p := by
  cases dd : p.dir <;> cases d <;> simp_all [fits, near, far, Pen.range, advances, max_def, min_def]; grind
#print axioms forward_fits

theorem valid_forward (p : Pen P) (r : PenRule) (bars : List (MergedBar P))
    (h : ValidPenPair r bars p.start.pivot p.stop.pivot) :
    advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true := by
  obtain ⟨hk,_,_,_,ho,_⟩ := h
  cases ha : p.start.pivot.kind <;> cases hb : p.stop.pivot.kind <;>
    simp_all [Pen.dir, LocalFractal.extreme, advances, Bar.strictUp] <;>
    grind [p.start.pivot.middle.range.ordered, p.stop.pivot.middle.range.ordered]
#print axioms valid_forward

theorem connected_valid_forward (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (xs : List (LocalFractal P))
    (h : (a.pivot::xs).IsChain (ValidPenPair r bars)) :
    ∀ p ∈ connectPivots a xs, advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true := by
  induction xs generalizing a with
  | nil => simp [connectPivots]
  | cons b bs ih =>
    obtain ⟨ab,tail⟩ := List.isChain_cons_cons.mp h
    simp only [connectPivots, dite_eq_left (show a.pivot.kind ≠ b.kind ∧ a.pivot.first+3 ≤ b.first from ⟨ab.1,ab.2.1⟩)]
    intro p hp
    rcases List.mem_cons.mp hp with eq | mem
    · subst p; exact valid_forward _ r bars ab
    · exact ih _ tail p mem
#print axioms connected_valid_forward

theorem main_latched (d : Dir) (tip base : P) (xs : List (Pen P)) (i : Nat)
    (u v : List (FeatureElem P)) (c : Bool) :
    observeBreak d .noGap tip base i u v true c xs = scanMain d tip base xs := by
  induction xs generalizing i u v c with
  | nil => rfl
  | cons p ps ih =>
    simp [observeBreak, scanMain, ih, Bool.and_eq_true]
#print axioms main_latched

private theorem step_of_pen (d : Dir) (tip L : P) (m : FeatureElem P) (p : Pen P) (i : Nat)
    (hn : near d m.range = tip) (hf : far d m.range = L) (hp : fits d p)
    (cap : advances d tip p.start.pivot.extreme = false) :
    let u := pushFeature d (elem p i) [m]
    (rightTurn d u = true ↔ p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme = true) ∧
    (rightTurn d u = false → ∃ n, u = [n] ∧ near d n.range = tip ∧
      far d n.range = liftL d L p.stop.pivot.extreme) := by
  obtain ⟨ha,hb⟩ := hp
  simpa only [elem, hn, hf, ha, hb] using
    single_step d m (elem p i) (by simpa only [elem, hn, ha] using cap)
#print axioms step_of_pen

private theorem fracAux (d : Dir) (tip base : P) (xs : List (Pen P)) (a : Pen P)
    (cap : advances d tip a.stop.pivot.extreme = false)
    (hc : (a :: xs).IsChain links) (hg : geometry d xs)
    (L : P) (m : FeatureElem P)
    (hn : near d m.range = tip) (hf : far d m.range = L)
    (i : Nat) (v : List (FeatureElem P)) (c : Bool) :
    observeBreakFractal d .noGap tip base i [m] v false c xs = scanFractal d tip L xs := by
  induction xs generalizing a L m i v c with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨link,chain⟩ := List.isChain_cons_cons.mp hc
    have cp : advances d tip p.start.pivot.extreme = false := by rwa [← (show a.stop.pivot = _ from link)]
    have gs : geometry d ps := fun q hq => hg q (List.mem_cons_of_mem _ hq)
    by_cases abort : advances d tip p.stop.pivot.extreme = true
    · simp [observeBreakFractal, scanFractal, abort]
    have cab := Bool.eq_false_iff.mpr abort
    specialize ih p cab chain gs
    by_cases rev : p.dir ≠ d
    · have ⟨on,off⟩ := step_of_pen d tip L m p i hn hf (hg p (by simp) rev) cp
      let u := pushFeature d (elem p i) [m]
      change rightTurn d u = true ↔ _ at on
      by_cases rt : rightTurn d u = true
      · have crit := on.mp rt
        have rt' := rt
        unfold rightTurn u elem at rt'
        cases hu : (pushFeature d (elem p i) [m]).reverse with
        | nil => simp [elem] at hu; simp [hu] at rt'
        | cons x rest =>
          unfold elem at hu
          cases rest with
          | nil => simp [hu] at rt'
          | cons y ys =>
            simp [hu] at rt'
            simp [observeBreakFractal, scanFractal, cab, rev, hu,
              rt', crit.1, crit.2]
      · have neg := Bool.eq_false_iff.mpr rt
        obtain ⟨n,hu,ht,he⟩ := off neg
        have no := mt on.mpr rt
        have recur := ih _ n ht he (i+1) v (c || recentFeatureTurn d.flip v)
        unfold elem at hu
        unfold liftL at recur
        simp [observeBreakFractal, scanFractal, cab, rev, hu, no, recur]
    · have eq := not_not.mp rev
      have recur := ih L m hn hf (i+1)
      simp [observeBreakFractal, scanFractal, cab, eq, recur]
#print axioms fracAux

theorem T2 (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d) :
    observeBreakFractal d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanFractal d f.start.pivot.extreme f.stop.pivot.extreme xs := by
  obtain ⟨hn,hf⟩ := hg f (by simp) hr
  have cap : advances d f.start.pivot.extreme f.stop.pivot.extreme = false := by
    rw [← hn, ← hf]
    cases d <;> simp [near,far,advances,f.range.ordered]
  exact fracAux d _ _ xs f cap hc (fun p h => hg p (List.mem_cons_of_mem _ h)) _ _ hn hf i [] false
#print axioms T2
end FM33

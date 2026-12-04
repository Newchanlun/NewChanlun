import ChanExplore.Closed
namespace FM33
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

def follows (p q : Pen P) := p.dir ≠ q.dir ∧ p.stop.pivot = q.start.pivot

private def room (d : Dir) (t b : P) (m : FeatureElem P) :=
  if d = .up then max t b ≤ m.range.hi ∧ min t b ≤ m.range.lo
  else m.range.lo ≤ min t b ∧ m.range.hi ≤ max t b

private theorem rawStep (d : Dir) (t b : P) (m : FeatureElem P) (p : Pen P) (i : Nat)
    (hm : room d t b m)
    (hs : advances d t p.start.pivot.extreme = false)
    (he : advances d t p.stop.pivot.extreme = false) :
    let u := pushFeature d (elem p i) [m]
    (advances d.flip b p.stop.pivot.extreme = true → p.start.pivot.extreme ≠ t → rightTurn d u = true) ∧
    (rightTurn d u = false → ∃ n, u = [n] ∧ room d t b n) := by
  have cap : advances d (near d m.range) (near d (elem p i).range) = false := by
    cases d <;> simp_all [room,advances,near,elem,Pen.range] <;> grind
  have ⟨on,off⟩ := single_step d m (elem p i) cap
  constructor
  · intro cross ne
    apply on.mpr
    cases d <;> simp_all [room,advances,near,far,elem,Pen.range,Dir.flip] <;> grind
  · intro no
    obtain ⟨n,hu,hn,hf⟩ := off no
    refine ⟨n,hu,?_⟩
    cases d <;> simp_all [room,near,far,liftL,advances] <;> grind
#print axioms rawStep

private theorem rawAux (d : Dir) (t b : P) (a : Pen P) (xs : List (Pen P)) (i : Nat)
    (m : FeatureElem P) (v : List (FeatureElem P)) (c : Bool)
    (hc : (a :: xs).IsChain follows) (hm : room d t b m)
    (cap : a.dir = d → advances d t a.stop.pivot.extreme = false) :
    observeBreak d .noGap t b i [m] v false c xs = scanMain d t b xs := by
  induction xs generalizing a i m v c with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨⟨alt,link⟩,chain⟩ := List.isChain_cons_cons.mp hc
    by_cases abort : advances d t p.stop.pivot.extreme = true
    · simp [observeBreak,scanMain,abort]
    have he := Bool.eq_false_iff.mpr abort
    by_cases rev : p.dir ≠ d
    · have ad : a.dir = d := by cases h : a.dir <;> cases h' : p.dir <;> cases d <;> simp_all
      have hs := cap ad
      rw [link] at hs
      have ⟨hit,off⟩ := rawStep d t b m p i hm hs he
      by_cases rt : rightTurn d (pushFeature d (elem p i) [m]) = true
      · unfold rightTurn elem at rt
        cases hu : (pushFeature d (elem p i) [m]).reverse with
        | nil => unfold elem at hu; simp [hu] at rt
        | cons x rest =>
          unfold elem at hu
          cases rest with
          | nil => simp [hu] at rt
          | cons y ys =>
            cases d <;> simp_all [observeBreak,scanMain,main_latched]
      · obtain ⟨n,hu,room'⟩ := off (Bool.eq_false_iff.mpr rt)
        have recur := ih p (i+1) n v (c || recentFeatureTurn d.flip v) chain room' (fun _ => he)
        unfold elem at hu
        by_cases cross : advances d.flip b p.stop.pivot.extreme = true
        · have tie := not_not.mp (fun h => rt (hit cross h))
          simp [observeBreak,scanMain,he,rev,hu,cross,tie]
        · simp [observeBreak,scanMain,he,rev,hu,cross,recur]
    · have eq := not_not.mp rev
      simp [observeBreak,scanMain,he,eq,ih p (i+1) m _ _ chain hm (fun _ => he)]
#print axioms rawAux

/-- 即使把方向不合价格的异类分型接成笔，原主线仍有闭式。 -/
theorem T1 (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hc : (f::xs).IsChain follows) (hr : f.dir ≠ d) :
    observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanMain d f.start.pivot.extreme f.stop.pivot.extreme xs :=
  rawAux d _ _ f xs i _ [] false hc (by cases d <;> simp [room,elem,Pen.range]) (fun eq => (hr eq).elim)
#print axioms T1
end FM33

import Contexts
namespace CQ
inductive Axis where | first | second deriving DecidableEq, Repr
def coord (j : Axis) (m : M) := match j with | .first => m.1 | .second => m.2
def other (j : Axis) (m : M) := match j with | .first => m.2 | .second => m.1
def pack (j : Axis) (a b : ℚ) : M := match j with | .first => (a,b) | .second => (b,a)
def response (h : Hist) (s : M) := up (code (half h (realize s)))
theorem orthant (h : Hist) (s : M) : response h s = true ↔ -(code h).1<s.1 ∧ -(code h).2<s.2 := by
  unfold response; rw [halfCode,rightInverse]; simp only [up,decide_eq_true_eq]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-- In oriented coordinates the calibration sets a threshold on j, and clears the other gate. -/
theorem pin (h : Hist) (j : Axis) (t u : ℚ) (hu : -other j (code h)<u) :
    response h (pack j (-t) u) = true ↔ t<coord j (code h) := by
  rw [orthant]
  cases j <;> simp only [pack,coord,other] at hu ⊢
  · simp only [neg_lt_neg_iff,and_iff_left hu]
  · simp only [neg_lt_neg_iff,and_iff_right hu]

/-- The root response to a family of actual siblings gives the full lower cut of either coordinate. -/
theorem lowerCut (h : Hist) (j : Axis) (t : ℚ) :
    t<coord j (code h) ↔ ∃ u : ℚ, response h (pack j (-t) u)=true := by
  constructor
  · intro ht; exact ⟨1-other j (code h),(pin _ _ _ _ (by linarith)).mpr ht⟩
  · rintro ⟨u,hu⟩; rw [orthant] at hu
    cases j <;> simp only [pack,coord,neg_lt_neg_iff] at hu ⊢
    exacts [hu.1,hu.2]

def cut (j : Axis) (a b : M) := min (coord j a) (coord j b)
def liftOther (j : Axis) (a b : M) := (1/8 : ℚ) - min (other j a) (other j b)
def offset (j : Axis) (a b : M) := pack j (-(cut j a b)) (liftOther j a b)
def sibling (j : Axis) (a b : M) := realize (offset j a b)
theorem rootCoordinates (h : Hist) (j : Axis) (a b : M) :
    let z := code (half h (sibling j a b))
    coord j z = (coord j (code h)-cut j a b)/2 ∧
    other j z = (other j (code h)+liftOther j a b)/2 := by
  dsimp only
  rw [halfCode,sibling,rightInverse]
  cases j <;> simp [offset,pack,coord,other,sub_eq_add_neg]

theorem separateAt (j : Axis) (h k : Hist) (ne : coord j (code h) ≠ coord j (code k)) :
    let s := sibling j (code h) (code k)
    up (code (half h s)) ≠ up (code (half k s)) := by
  let x:=coord j (code h); let y:=coord j (code k)
  let a:=other j (code h); let b:=other j (code k)
  have p : -a < 1/8-min a b := by linarith [min_le_left a b]
  have q : -b < 1/8-min a b := by linarith [min_le_right a b]
  have e := pin h j (cut j (code h) (code k)) (liftOther j (code h) (code k)) p
  have f := pin k j (cut j (code h) (code k)) (liftOther j (code h) (code k)) q
  dsimp only
  intro same
  change response h (offset j (code h) (code k)) = response k (offset j (code h) (code k)) at same
  change response h (offset j (code h) (code k)) = true ↔ min x y < x at e
  change response k (offset j (code h) (code k)) = true ↔ min x y < y at f
  rw [same,f] at e
  rcases lt_or_gt_of_ne ne with l|r
  · rw [min_eq_left (show x≤y from l.le)] at e
    exact (lt_irrefl x) (e.mp l)
  · rw [min_eq_right (show y≤x from r.le)] at e
    exact (lt_irrefl y) (e.mpr r)

def pick (a b : M) := if a.1=b.1 then Axis.second else Axis.first
theorem picked {a b : M} (d : a≠b) : coord (pick a b) a ≠ coord (pick a b) b := by
  unfold pick; split <;> rename_i h
  · exact fun k => d (Prod.ext h k)
  · exact h
end CQ

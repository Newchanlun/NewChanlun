import Quotient
namespace CQ
theorem realizedSupply (m : M) : Multi.Permit.Domain (realize m).val ∧ code (realize m)=m :=
  ⟨Multi.Permit.coneAdmitted (realize m).property,rightInverse m⟩
/-- Native upward responses as the complete open upper quadrant in sibling coordinates. -/
theorem nativeOrthant (h : Hist) (s : M) :
    full (half h (realize s))=some .separatedUp ↔ -(code h).1<s.1 ∧ -(code h).2<s.2 := by
  rw [←orthant]
  change Multi.br _ = some _ ↔ up _ = true
  rw [fullRead]; cases up (code (half h (realize s))) <;> decide +kernel

/-- Orient the chosen coordinate from the lesser input to the greater.
    Here the two actual native roots meet an equality and strict separation respectively. -/
theorem tieAndPass (j : Axis) (h k : Hist) (lt : coord j (code h)<coord j (code k)) :
    let s := sibling j (code h) (code k)
    coord j (code (half h s))=0 ∧ 0<coord j (code (half k s)) ∧
      1/16≤other j (code (half h s)) ∧ 1/16≤other j (code (half k s)) ∧
      full (half h s)=some .expansionUp ∧ full (half k s)=some .separatedUp := by
  dsimp only
  have x := rootCoordinates h j (code h) (code k)
  have y := rootCoordinates k j (code h) (code k)
  have l := min_le_left (other j (code h)) (other j (code k))
  have r := min_le_right (other j (code h)) (other j (code k))
  simp only [cut,min_eq_left lt.le,liftOther] at x y
  have a := pin h j (cut j (code h) (code k)) (liftOther j (code h) (code k)) (by unfold liftOther; linarith)
  have b := pin k j (cut j (code h) (code k)) (liftOther j (code h) (code k)) (by unfold liftOther; linarith)
  have a' := fun (q : response h (offset j (code h) (code k)) = true) =>
    (lt_irrefl (coord j (code h))) (by simpa only [cut,min_eq_left lt.le] using a.mp q)
  have b' := b.mpr (by simpa only [cut,min_eq_left lt.le] using lt)
  change up (code (half h (sibling j (code h) (code k)))) ≠ true at a'
  change up (code (half k (sibling j (code h) (code k)))) = true at b'
  refine ⟨by linarith [x.1],by linarith [y.1],by linarith [x.2],by linarith [y.2],?_,?_⟩
  · unfold full; rw [fullRead,Bool.eq_false_iff.mpr a']; rfl
  · unfold full; rw [fullRead,b']; rfl

namespace Sample
open Multi
def a := priceHist 1 (32+1/16) (32+1/16) (by decide +kernel) (by unfold near; decide +kernel) (by unfold near; decide +kernel)
def b := priceHist 2 (32+1/16) (32+1/16) (by decide +kernel) (by unfold near; decide +kernel) (by unfold near; decide +kernel)
def aliasA := priceHist 2 (32+1/32) (32+1/32) (by decide +kernel) (by unfold near; decide +kernel) (by unfold near; decide +kernel)
def c := priceHist 1 (32+1/16) (32+1/8) (by decide +kernel) (by unfold near; decide +kernel) (by unfold near; decide +kernel)
theorem ca : code a = (1/16,1/16) := by unfold a; rw [priceCode]; norm_num
theorem cb : code b = (1/8,1/8) := by unfold b; rw [priceCode]; norm_num
theorem calias : code aliasA = (1/16,1/16) := by unfold aliasA; rw [priceCode]; norm_num
theorem cc : code c = (1/16,1/8) := by unfold c; rw [priceCode]; norm_num
theorem doubled (i : Multi.Tick) : b.val i=2*a.val i := by simp only [a,b,priceHist,one_mul]
theorem sameNow : native a=native b := sigAcc _ _ |>.mpr (by rw [ca,cb]; decide +kernel)
theorem interchangeable : SameCtx native a aliasA := (nativeQuot _ _).mpr (ca.trans calias.symm)
theorem distinctAlias : a.val 96 ≠ aliasA.val 96 := by
  change 1 * Multi.tape (1/2) 96 ≠ 2 * Multi.tape (1/2) 96
  rw [Multi.Patch.val96]; decide +kernel
def s := sibling .first (code a) (code b)
theorem cs : code s = (-1/16,1/16) := by unfold s sibling; rw [rightInverse,ca,cb]; decide +kernel
theorem roots : code (half a s)=(0,1/16) ∧ code (half b s)=(1/32,3/32) := by
  rw [halfCode,halfCode,cs,ca,cb]; decide +kernel
theorem readings :
    full (half a s)=some .expansionUp ∧ closedTail (half a s)=some .expansionUp ∧
    full (half b s)=some .separatedUp ∧ closedTail (half b s)=some .separatedUp := by
  unfold full closedTail; rw [fullRead,endedRead,fullRead,endedRead,roots.1,roots.2]; decide +kernel
theorem distinguish : native (half a s) ≠ native (half b s) := fun e => by
  have d := (sigAcc _ _).mp e; rw [roots.1,roots.2] at d; exact (by decide +kernel : up (0,1/16) ≠ up (1/32,3/32)) d
def t := sibling .second (code a) (code c)
theorem secondOnly : (code a).1=(code c).1 ∧ native a=native c ∧ native (half a t)≠native (half c t) := by
  refine ⟨by rw [ca,cc],(sigAcc _ _).mpr (by rw [ca,cc]; decide +kernel),?_⟩
  intro e; exact separateAt .second a c (by rw [ca,cc]; decide +kernel) ((sigAcc _ _).mp e)
end Sample
end CQ

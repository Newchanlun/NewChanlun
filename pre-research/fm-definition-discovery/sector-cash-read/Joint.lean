import Witness
import ChanLab.Proved.Fin.FundFills
namespace CrossCash
open FundFills CQ Multi Multi.Patch

def venue : Venue := ⟨1,1,by decide,by decide,fun _ _ => 0,fun _ _ _ => le_rfl⟩
def buy (c : ℚ) : Order := ⟨.buy,1,c⟩
def authorized (c : ℚ) : State := {book := fresh c, first := .buy, begun := true, live := some (buy c)}
def bookAt (h : Hist) (c : ℚ) := settle venue (authorized c) (h.val 241) 1
def filled (h : Hist) (c : ℚ) : Prop := (bookAt h c).book.shares = 1

theorem baseEnd : tape (1/2) 241 = 52 := by rw [←Multi.Fast.halfEq]; decide +kernel
theorem endPos (h : Hist) : 0 < h.val 241 := by
  rcases h.property with ⟨r,hr,a,b,_,_,e⟩
  rw [e]; change 0<r*tape (1/2) 241; rw [baseEnd]; positivity

theorem fillTest (h : Hist) (c : ℚ) : filled h c ↔ h.val 241 ≤ c := by
  change 0 + fill venue (fresh c) (buy c) (h.val 241) 1 = 1 ↔ _
  rw [Nat.zero_add]
  change fill venue (fresh c) (buy c) (h.val 241) 1 = (buy c).left ↔ _
  rw [full_iff]
  simp [buy,legal,crosses,lot,fresh,venue,cashMove,charge,endPos,sub_nonneg,←sub_eq_add_neg]

theorem priceRecovered (h k : Hist) (eq : ∀ c : ℚ, 0<c → (filled h c ↔ filled k c)) :
    h.val 241 = k.val 241 := by
  have atH := eq _ (endPos h)
  have atK := eq _ (endPos k)
  simp only [fillTest] at atH atK
  exact le_antisymm (atK.mpr le_rfl) (atH.mp le_rfl)

theorem reconstruct (h k : Hist) (m : code h = code k) (e : h.val 241 = k.val 241) : h=k := by
  obtain ⟨r,hr,a,b,_,_,hrep⟩ := h.property
  obtain ⟨s,hs,a',b',_,_,krep⟩ := k.property
  rw [hrep,krep] at e
  change r*tape (1/2) 241=s*tape (1/2) 241 at e
  rw [baseEnd] at e
  have rs : r=s := by linarith
  subst s
  have mx := congrArg Prod.fst m
  have my := congrArg Prod.snd m
  change h.val 180-h.val 96=k.val 180-k.val 96 at mx
  change h.val 228-h.val 96=k.val 228-k.val 96 at my
  rw [hrep,krep] at mx my
  change r*a-r*tape (1/2) 96=r*a'-r*tape (1/2) 96 at mx
  change r*b-r*tape (1/2) 96=r*b'-r*tape (1/2) 96 at my
  have aa := mul_left_cancel₀ hr.ne' (sub_left_inj.mp mx)
  have bb := mul_left_cancel₀ hr.ne' (sub_left_inj.mp my)
  apply Subtype.ext
  rw [hrep,krep,aa,bb]

theorem jointIff (h k : Hist) :
    (SameCtx native h k ∧ ∀ c : ℚ, 0<c → (filled h c ↔ filled k c)) ↔ h = k := by
  constructor
  · rintro ⟨he,ee⟩; exact reconstruct h k ((nativeQuot _ _).mp he) (priceRecovered h k ee)
  · rintro rfl; exact ⟨fun _ => rfl,fun _ _ => Iff.rfl⟩

def receipt (s : State) := (s.book.shares,s.book.cash,s.live.map (·.left))
theorem control : SameCtx native Sample.a Sample.aliasA ∧
    receipt (bookAt Sample.a 60) = (1,8,none) ∧
    receipt (bookAt Sample.aliasA 60) = (0,60,some 1) := by
  refine ⟨Sample.interchangeable,?_,?_⟩ <;> change receipt (settle venue (authorized 60) (_ * tape (1/2) 241) 1) = _ <;> rw [baseEnd] <;> decide +kernel
#print axioms jointIff
#print axioms control
end CrossCash

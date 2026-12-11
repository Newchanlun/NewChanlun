import Worlds
open QSC.Markets
namespace SectorTree.Worlds
def route (w : World) (name : Stock) := root.Route (fun u => br u w = br root w) name

theorem pairRoute {N} {G : Tree N → Prop} {name : N} (x y : Tree N) :
    (pair x y).Route G name ↔ G (pair x y) ∧ (x.Route G name ∨ y.Route G name) := by
  apply and_congr_right
  intro _
  change (∃ i : Fin 2, (if i=0 then x else y).Route G name) ↔ _
  constructor
  · rintro ⟨i,h⟩
    by_cases e : i=0
    · exact Or.inl (by simpa [e] using h)
    · exact Or.inr (by simpa [e] using h)
  · rintro (h|h)
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩

private theorem lRoute (G : Tree Stock → Prop) (nm : Stock) :
    L.Route G nm ↔ G L ∧ ((Tree.leaf Stock.a : Tree Stock).Route G nm ∨ (Tree.leaf Stock.b : Tree Stock).Route G nm) :=
  pairRoute _ _
private theorem rRoute (G : Tree Stock → Prop) (nm : Stock) :
    R.Route G nm ↔ G R ∧ ((Tree.leaf Stock.c : Tree Stock).Route G nm ∨ (Tree.leaf Stock.d : Tree Stock).Route G nm) :=
  pairRoute _ _

def seen (w : World) := (root.quote (feed w),L.quote (feed w),R.quote (feed w))
theorem sameSeen : seen .mixed = seen .swap :=
  Prod.ext ((rawRoot .mixed).trans (rawRoot .swap).symm) (Prod.ext sameSectors.1 sameSectors.2)

/-- There is exactly one reachable stock in each market, and the names differ.
    The stationary root and *both* intermediate tapes are the observer's inputs. -/
theorem twinRoutes (nm : Stock) : (route .mixed nm ↔ nm=.c) ∧ (route .swap nm ↔ nm=.d) := by
  obtain ⟨_,_,hl,hr,hp⟩ := namedCounter
  obtain ⟨hmc,hmd,hsc,hsd⟩ := rightFlip
  have sl : br L .swap = none := by unfold br; rw [← sameSectors.1]; exact hl
  have sr : br R .swap = some .expansionUp := by unfold br; rw [← sameSectors.2]; exact hr
  have sp : br root .swap = some .expansionUp := by
    unfold br; rw [← (show root.quote (feed .mixed) = root.quote (feed .swap) from congrArg Prod.fst sameSeen)]
    exact hp
  constructor
  · change (pair L R).Route (fun u => br u .mixed = br root .mixed) nm ↔ _
    rw [pairRoute,lRoute,rRoute]
    change (_ ∧ ((br L .mixed = _ ∧ _) ∨ (br R .mixed = _ ∧
      ((br (.leaf .c) .mixed = _ ∧ Stock.c=nm) ∨ (br (.leaf .d) .mixed = _ ∧ Stock.d=nm))))) ↔ _
    simp [show br (pair L R) .mixed = _ from hp,hp,hl,hr,hmc,hmd,eq_comm]
  · change (pair L R).Route (fun u => br u .swap = br root .swap) nm ↔ _
    rw [pairRoute,lRoute,rRoute]
    change (_ ∧ ((br L .swap = _ ∧ _) ∨ (br R .swap = _ ∧
      ((br (.leaf .c) .swap = _ ∧ Stock.c=nm) ∨ (br (.leaf .d) .swap = _ ∧ Stock.d=nm))))) ↔ _
    simp [show br (pair L R) .swap = _ from sp,sp,sl,sr,hsc,hsd,eq_comm]

theorem noNamedSelector : ¬ ∃ pick : (Quotes × Quotes × Quotes) → Stock,
    route .mixed (pick (seen .mixed)) ∧ route .swap (pick (seen .swap)) := by
  rintro ⟨pick,m,n⟩
  have h₁ := (twinRoutes _).1.mp m
  have h₂ := (twinRoutes _).2.mp n
  rw [sameSeen] at h₁
  exact Stock.noConfusion (h₁.symm.trans h₂)
end SectorTree.Worlds

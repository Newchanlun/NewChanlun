module
public import Family
namespace SessionResult
open SessionRead NewClockTree
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Dynamics
@[expose] public section
def anchorSpec : ForceSpec := {spec with window := {srcWindow with
  anchor := some (⟨8,13,by decide⟩,⟨11700,12100,by decide⟩)}}
def anchoredLabel (h : List ℚ) := TrendDiv (rule standard) (analysis standard .confirmed)
  0 0 h .down anchorSpec .strict
def primeLegs : AltSeq ℚ := ⟨completed N,by decide +kernel⟩
theorem dailyInputs :
    primeLegs.items=completed L ∧
    (primeLegs.items.map fun s => (s.source.first,s.source.last)) =
    [(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13)] ∧
    primeLegs.items.all (fun s => s.priceDir? == some s.dir) := by decide +kernel

theorem priceBandVerdict (D : ℚ) (a : dlo ≤ D) (b : D ≤ dhi) :
    let n := (tape D 17 18).take 16
    let l := (tape D 18 18).take 16
    stage? standard n .confirmed=stage? standard l .confirmed ∧
    trace standard n .confirmed=some pos ∧ trace standard l .confirmed=some pos ∧
    anchoredLabel n=false ∧ anchoredLabel l=true ∧
    (FinClockFrame.frame? n).isNone ∧ (FinClockFrame.frame? l).isNone ∧
    trace standard n .canonical=some cut ∧ trace standard l .canonical=some cut := by
  dsimp only
  obtain ⟨hn,hl⟩ := quarterBand D a b
  rw [hn,hl]
  exact ⟨exactStage ..,traces.1,traces.2.1,by decide +kernel,by decide +kernel,
    oldClock.2.2.1,oldClock.2.2.2,traces.2.2.2.2.1,traces.2.2.2.2.2⟩

end
end SessionResult

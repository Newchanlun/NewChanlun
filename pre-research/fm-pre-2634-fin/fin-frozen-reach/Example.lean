module
public import FrozenResult
namespace FrozenReach.Example
open FinClockFrame Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Dynamics
@[expose] public section
def prices : List ℚ := [150,160,151,158,148,149,128,130,116,123,100]
def zones (zs : List (Center ℚ)) :=
  zs.map fun z => (z.start,z.stop,z.zZone.hull.lo,z.zZone.hull.hi)
structure Accounting where
  lastPivot : Option Nat
  cuts : List Nat
  registered : List (Nat × Nat × ℚ × ℚ)
  inScope : List (Nat × Nat × ℚ × ℚ)
  downWindow : Bool
  deriving DecidableEq, Repr
def account (h : List ℚ) (since : Nat) : Option Accounting := (frame? h).map fun f =>
  ⟨f.opened,f.stage.marks,zones f.stage.ledger.centers,
    zones (DivGeometry.sameScope f.stage since h.length),
    (DivGeometry.trendWindow? f since .down).isSome⟩
def two : List (Nat × Nat × ℚ × ℚ) := [(0,4,(150:ℚ),160),(5,8,116,149)]
/-- 正价格、逐拍极值无缺、两座外缘严格分离的中枢实际入账；同拍改 since 仍得不到双枢趋势窗。 -/
theorem realSeparation :
    prices.all (fun p => decide (0<p)) ∧
    (pivots prices).map LocalFractal.extremeAt = List.range' 1 9 ∧
    account (prices.take 10) 0 = some ⟨some 8,[0,4],two,[],false⟩ ∧
    account (prices.take 10) 4 = some ⟨some 8,[0,4],two,[(5,8,116,149)],false⟩ ∧
    account prices 4 = some ⟨some 9,[0,4,8],two,[],false⟩ := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel
end
end FrozenReach.Example

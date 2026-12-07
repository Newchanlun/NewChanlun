import Chan.Audit.Literal.OrderAndCenter

open Chan.Audit.Literal

namespace AuditProbe.B3

def coreZ : CenterCore := { zd := 10, zg := 20 }

def segs : List DirectedSeg :=
  [ { dir := .up, startPrice := 15, endPrice := 30, lo := 15, hi := 30 }
  , { dir := .down, startPrice := 30, endPrice := 20, lo := 20, hi := 30 }
  ]

theorem refute_b3_literalThirdDisjointFromOscillation :
    ¬ b3_literalThirdDisjointFromOscillation := by
  intro h
  have hstep := (h coreZ segs 0).1
  have hbuy : b3_thirdBuyAtLiteral coreZ segs 0 := by decide
  have hosc : b3_touchesCenterOscillation coreZ
      { dir := .down, startPrice := 30, endPrice := 20, lo := 20, hi := 30 } := by decide
  exact hstep hbuy hosc

#print axioms refute_b3_literalThirdDisjointFromOscillation

end AuditProbe.B3

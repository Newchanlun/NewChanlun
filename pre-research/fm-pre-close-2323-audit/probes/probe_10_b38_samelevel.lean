import Chan.Audit.Literal.OrderAndCenter

open Chan.Audit.Literal

namespace AuditProbe.B38_2

def traceSameLevel : B38SequentialCentersTrace :=
  { c1Seg1 := { dir := .up,   startPrice := 10, endPrice := 20, lo := 10, hi := 20 }
    c1Seg2 := { dir := .down, startPrice := 20, endPrice := 10, lo := 10, hi := 20 }
    c1Seg3 := { dir := .up,   startPrice := 10, endPrice := 20, lo := 10, hi := 20 }
    c1 := { level := 1, startT := 0, endT := 3, dd := 10, zd := 10, zg := 20, gg := 20 }
    bridgeSegs := []
    c2Seg1 := { dir := .down, startPrice := 20, endPrice := 10, lo := 10, hi := 20 }
    c2Seg2 := { dir := .up,   startPrice := 10, endPrice := 20, lo := 10, hi := 20 }
    c2Seg3 := { dir := .down, startPrice := 20, endPrice := 10, lo := 10, hi := 20 }
    c2 := { level := 1, startT := 3, endT := 6, dd := 10, zd := 10, zg := 20, gg := 20 } }

theorem refute_b38_centerTheorem2ExhaustiveSameLevelDecompLiteral :
    ¬ b38_centerTheorem2ExhaustiveSameLevelDecompLiteral := by
  intro h
  have hpre : b38_validSameLevelDecompChain traceSameLevel := by decide
  have hconcl := h traceSameLevel hpre
  exact absurd hconcl (by decide)

#print axioms refute_b38_centerTheorem2ExhaustiveSameLevelDecompLiteral

end AuditProbe.B38_2

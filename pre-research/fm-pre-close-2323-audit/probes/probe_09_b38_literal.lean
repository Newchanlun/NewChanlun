import Chan.Audit.Literal.OrderAndCenter

open Chan.Audit.Literal

namespace AuditProbe.B38_1

def traceLiteral : B38SequentialCentersTrace :=
  { c1Seg1 := { dir := .down, startPrice := 20, endPrice := 10, lo := 10, hi := 20 }
    c1Seg2 := { dir := .up,   startPrice := 10, endPrice := 20, lo := 10, hi := 20 }
    c1Seg3 := { dir := .down, startPrice := 20, endPrice := 10, lo := 10, hi := 20 }
    c1 := { level := 1, startT := 0, endT := 3, dd := 10, zd := 10, zg := 20, gg := 20 }
    bridgeSegs :=
      [ { dir := .up, startPrice := 10, endPrice := 30, lo := 10, hi := 30 } ]
    c2Seg1 := { dir := .down, startPrice := 30, endPrice := 20, lo := 20, hi := 30 }
    c2Seg2 := { dir := .up,   startPrice := 20, endPrice := 25, lo := 20, hi := 25 }
    c2Seg3 := { dir := .down, startPrice := 25, endPrice := 18, lo := 18, hi := 25 }
    c2 := { level := 1, startT := 4, endT := 7, dd := 18, zd := 20, zg := 25, gg := 30 } }

theorem refute_b38_centerTheorem2ExhaustiveLiteral :
    ¬ b38_centerTheorem2ExhaustiveLiteral := by
  intro h
  have hpre : b38_validLiteralDestructionChain traceLiteral := by decide
  have hconcl := h traceLiteral hpre
  exact absurd hconcl (by decide)

#print axioms refute_b38_centerTheorem2ExhaustiveLiteral

end AuditProbe.B38_1

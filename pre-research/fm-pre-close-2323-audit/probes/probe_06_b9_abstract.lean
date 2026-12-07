import Chan.Audit.Literal.OrderAndCenter

open Chan.Audit.Literal

namespace AuditProbe.B9_2

def s1 : DirectedSeg := { dir := .up, startPrice := 0, endPrice := 16, lo := 0, hi := 16 }
def s2 : DirectedSeg := { dir := .down, startPrice := 16, endPrice := 6, lo := 6, hi := 20 }

theorem refute_b9_standardizedAlwaysConnectedLiteral :
    ¬ b9_standardizedAlwaysConnectedLiteral := by
  intro h
  have hpre : b9_adjacentValidConnectedSegs s1 s2 := by decide
  have hconcl := h s1 s2 hpre
  exact absurd hconcl (by decide)

#print axioms refute_b9_standardizedAlwaysConnectedLiteral

end AuditProbe.B9_2

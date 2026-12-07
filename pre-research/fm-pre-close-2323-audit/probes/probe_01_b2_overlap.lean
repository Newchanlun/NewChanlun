import Chan.Audit.Literal.OrderAndCenter

open Chan.Audit.Literal

namespace AuditProbe.B2_1

def segA : DirectedSeg := { dir := .up, startPrice := 10, endPrice := 20, lo := 10, hi := 20 }
def segB : DirectedSeg := { dir := .down, startPrice := 20, endPrice := 0, lo := 0, hi := 20 }
def segC : DirectedSeg := { dir := .up, startPrice := 0, endPrice := 5, lo := 0, hi := 5 }

theorem refute_b2_reply019ConnectedThreeAlwaysOverlapLiteral :
    ¬ b2_reply019ConnectedThreeAlwaysOverlapLiteral := by
  intro h
  have hpre : b2_connectedAltTriple segA segB segC := by decide
  have hconcl : b2_tripleCommonOverlap segA.toRange segB.toRange segC.toRange :=
    h segA segB segC hpre
  exact absurd hconcl (by decide)

#print axioms refute_b2_reply019ConnectedThreeAlwaysOverlapLiteral

end AuditProbe.B2_1

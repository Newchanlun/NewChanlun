import Chan.Audit.Literal.OrderAndCenter

open Chan.Audit.Literal

namespace AuditProbe.B9_1

def st1 : List PenStroke :=
  [ { startPrice := 0, endPrice := 15 }
  , { startPrice := 15, endPrice := 10 }
  , { startPrice := 10, endPrice := 16 }
  ]

def st2 : List PenStroke :=
  [ { startPrice := 16, endPrice := 8 }
  , { startPrice := 8, endPrice := 20 }
  , { startPrice := 20, endPrice := 6 }
  ]

theorem refute_b9_standardizedStrokeSegsAlwaysConnectedLiteral :
    ¬ b9_standardizedStrokeSegsAlwaysConnectedLiteral := by
  intro h
  have hpre : b9_adjacentDestroyedSegPair .up st1 st2 [] := by decide
  have hconcl := h .up st1 st2 [] hpre
  change (16 : Int) = 20 at hconcl
  exact absurd hconcl (by decide)

#print axioms refute_b9_standardizedStrokeSegsAlwaysConnectedLiteral

end AuditProbe.B9_1

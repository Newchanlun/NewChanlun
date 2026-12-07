import Chan.Audit.Literal.OrderAndCenter

open Chan.Audit.Literal

namespace AuditProbe.B2_3

def strokes : List PenStroke :=
  [ { startPrice := 0, endPrice := 10 }
  , { startPrice := 10, endPrice := 4 }
  , { startPrice := 4, endPrice := 12 }
  , { startPrice := 12, endPrice := 1 }
  , { startPrice := 1, endPrice := 3 }
  , { startPrice := 3, endPrice := 2 }
  , { startPrice := 2, endPrice := 15 }
  ]

theorem refute_b2_lesson67SameUpSegAlwaysOverlapsLiteral :
    ¬ b2_lesson67SameUpSegAlwaysOverlapsLiteral := by
  intro h
  have hpre : b2_lesson67SameUpSegAdjacentPair strokes 7 1 := by decide
  have hconcl := h strokes 7 1 hpre
  dsimp [strokes, nthStrokeOpt, penStrokeLo, penStrokeHi, intMax, intMin] at hconcl
  exact absurd hconcl (by decide)

#print axioms refute_b2_lesson67SameUpSegAlwaysOverlapsLiteral

end AuditProbe.B2_3

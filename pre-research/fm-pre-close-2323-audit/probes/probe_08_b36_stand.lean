import Chan.Audit.Literal.PenAndSegment

open Chan.Audit.Literal

namespace AuditProbe.B36

def k1 : KBar := { lo := 10, hi := 20 }
def k2 : KBar := { lo := 5,  hi := 15 }
def k3 : KBar := { lo := 8,  hi := 18 }
def confirmBars : List KBar := [{ lo := 21, hi := 30 }]
def followUp : List KBar := [{ lo := 0, hi := 25 }]

theorem refute_b36_standAboveEdgeEnsuresPenBeforeFailureLiteral :
    ¬ b36_standAboveEdgeEnsuresPenBeforeFailureLiteral := by
  intro h
  have hpre : b36_closedPostStandFailureTraceBool k1 k2 k3 confirmBars followUp = true := by
    decide
  have hconcl := h k1 k2 k3 confirmBars followUp hpre
  exact absurd hconcl (by decide)

#print axioms refute_b36_standAboveEdgeEnsuresPenBeforeFailureLiteral

end AuditProbe.B36

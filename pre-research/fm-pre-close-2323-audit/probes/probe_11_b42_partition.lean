import Chan.Audit.Literal.PenAndSegment

open Chan.Audit.Literal

namespace AuditProbe.B42

theorem refute_b42_penProofCasesPartitionLiteral :
    ¬ b42_penProofCasesPartitionLiteral := by
  intro h
  have h01 := (h 0 1).1
  exact absurd h01 (by decide)

#print axioms refute_b42_penProofCasesPartitionLiteral

end AuditProbe.B42

import Chan.Audit.Literal.SignalsAndLevels

open Chan.Audit.Literal

namespace AuditProbe.B23

def t1 : CompletedWave := { isUp := true, lo := 0, hi := 10 }

def base (n : Nat) : Int := -10 * Int.ofNat (n + 1)

def centerAt (n : Nat) : B23CenterWitness :=
  { s1 := { isUp := true,  lo := base n - 5, hi := base n - 1 }
    s2 := { isUp := false, lo := base n - 4, hi := base n - 1 }
    s3 := { isUp := true,  lo := base n - 4, hi := base n - 2 } }

def bInit : B23Connector :=
  .subWave { isUp := false, lo := -15, hi := 10 }

def linkAt (n : Nat) : B23Connector :=
  .subWave { isUp := false, lo := base (n + 1) - 5, hi := base n - 2 }

theorem refute_b23_unconditionalHigherCenterWithoutLivenessLiteral :
    ¬ b23_unconditionalHigherCenterWithoutLivenessLiteral := by
  intro h
  have hpre : b23_validPostCompletedDownTrendTrace t1 bInit centerAt linkAt := by
    refine ⟨rfl, by decide, by decide, by decide, ?_⟩
    intro n
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [b23_validUpCenterWitness, b23_validAltWaveSeqBool, b23_adjacentWavesConnect,
        b23_tripleOverlapsBool, waveMax3, waveMin3, centerAt, base]
    · simp [b23_validDownConnector, B23CenterWitness.exitPrice, B23CenterWitness.entryPrice,
        centerAt, linkAt, base]
      omega
    · simp [B23CenterWitness.entryPrice, B23CenterWitness.zd, centerAt, base]
      omega
    · simp [B23CenterWitness.zd, centerAt, base]
      omega
  have hconcl := h t1 bInit centerAt linkAt hpre
  rcases hconcl with ⟨h0, _⟩ | ⟨n, hdd, _⟩
  · simp [t1, B23CenterWitness.gg, centerAt, base] at h0
  · simp [B23CenterWitness.dd, B23CenterWitness.gg, centerAt, base] at hdd
    omega

#print axioms refute_b23_unconditionalHigherCenterWithoutLivenessLiteral

end AuditProbe.B23

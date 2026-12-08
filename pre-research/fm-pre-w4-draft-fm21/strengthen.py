from pathlib import Path
p=Path(__file__).with_name('Fm21Witnesses.lean')
s=p.read_text()
pos=s.index('/-- 在两层局部规范塔')
s=s[:pos]+'''private theorem confirmation_omitted_interface : InterfaceLaws confirmationOmitted := by
  intro A B _ _ k xs ys f past i j
  have hl : InterfaceLaws exactTriples :=
    Chan.Proofs.InterfaceLaws.sameLevel_interfaceLaws 1 _
      (Chan.Proofs.InterfaceLaws.sameLevel_zero_interfaceLaws noCapRule)
  have h := hl k xs ys f past i j
  by_cases hk : k = 0
  · simp only [checkStageInterfaceLaws, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [checkStageInterfaceLaws, confirmationOmitted, hk, h.1.1.1.1, h.1.1.1.2,
      h.1.1.2.1, h.1.2.1]
  · simpa [checkStageInterfaceLaws, confirmationOmitted, hk, BlockRule.preferred,
      BlockRule.ends] using h

''' + s[pos:]
s=s.replace('    IsLocalCanonical confirmationTower = true ∧\n','    InterfaceLaws confirmationOmitted ∧ IsLocalCanonical confirmationTower = true ∧\n')
s=s.replace('    firstFlag confirmationOmitted confirmationTower 1 = some true :=\n  by decide +kernel','    firstFlag confirmationOmitted confirmationTower 1 = some true :=\n  ⟨confirmation_omitted_interface, by decide +kernel⟩')
p.write_text(s)

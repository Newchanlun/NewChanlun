from pathlib import Path
p=Path(__file__).with_name('Fm21Witnesses.lean')
s=p.read_text()
old='''  · simp only [checkStageInterfaceLaws, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [checkStageInterfaceLaws, confirmationOmitted, hk, h.1.1.1.1, h.1.1.1.2,
      h.1.1.2.1, h.1.2.1]
  · simpa [checkStageInterfaceLaws, confirmationOmitted, hk, BlockRule.preferred,
      BlockRule.ends] using h'''
new='''  · subst k
    simp only [checkStageInterfaceLaws, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [checkStageInterfaceLaws, confirmationOmitted, decide_eq_true_eq] using
      And.intro (And.intro h.1.1.1 h.1.1.2.1) h.1.2.1
  · have hb : (k != 0) = true := by simpa using hk
    simpa [checkStageInterfaceLaws, confirmationOmitted, hb, BlockRule.preferred,
      BlockRule.ends, decide_eq_true_eq] using h'''
assert old in s
p.write_text(s.replace(old,new))

from pathlib import Path
d = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm83/draft/formal_math/Chan/Audit")
f = d/'Separation/Fm83Windows.lean'
s = f.read_text().replace('    actual := fun z hz => ((finished extend).inside z hz).2.2','''    actual := fun z hz =>
      let h := (finished extend).inside z hz
      ⟨h.2.1.trans (finished extend).bounded.2, h.2.2⟩''')
s = s.replace('      subst b\n      rfl','      subst b\n      cases extend <;> decide +kernel',1)
s = s.replace('    subst j\n    decide +kernel\n\ndef frameExtended','''    subst j
    change 9 < history.length ∧ (9 = 9 ∨ 9 + 1 = 9)
    decide +kernel

def frameExtended''')
f.write_text(s)
f = d/'Math/Fm83NestLiteral.lean'
s = f.read_text()
s = s.replace('    subst j\n    decide +kernel\n\ndef topLedger','''    subst j
    change 9 < hW1.length ∧ (9 = 9 ∨ 9 + 1 = 9)
    decide +kernel

def topLedger''')
s = s.replace('    subst j\n    decide +kernel\n\ndef analyse','''    subst j
    change 8 < hW1.length ∧ (7 = 8 ∨ 7 + 1 = 8)
    decide +kernel

def analyse''')
f.write_text(s)
f = d/'Separation/Fm83Consol.lean'
s = f.read_text().replace('open Chan.Defs.Signal Chan.Defs.Dynamics','open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry')
a = s.index('/-- B-17。同一个')
s = s[:a] + '''/-- 附录第 1 条。在 W13a 上，对任意确认后缀，事后确认的真值已经包含
沿向上离开侧返回核沿的检验。用此前件再推出同一越沿读数，只是抽取已使用的结果。 -/
theorem b16_confirmationUsesOwnReturnGuard (tail : List ℚ)
    (h : postHoc tail = true) :
    tail.any (fun p => !ahead .up p (edge .up z13a.core)) = true := by
  have hon : DivOnline witnessRule analysis 0 0 w13aH .up spec .strict = true := by
    decide +kernel
  have hframe : analysis 0 w13aH = some w13aAFrame := rfl
  have hbounds : bounds? w13aH spec.window.later = some (7,11) := by decide +kernel
  have hcenter : (sameScope w13aAFrame.stage 0 w13aH.length).getLast? = some z13a := by
    decide +kernel
  simp only [postHoc, DivConfirmed, DivCrossedCore, confirmedBy, hon, hframe, hbounds,
    hcenter, Bool.true_and, Option.any_some, Bool.and_eq_true] at h
  exact h.1

''' + s[a:]
f.write_text(s)


from pathlib import Path
d = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm83/draft/formal_math/Chan/Audit/Separation")
for name in ('Fm83Consol', 'Fm83Nest'):
    f = d / (name + '.lean')
    s = f.read_text()
    s = s.replace('public import Chan.Defs.Dynamics.Divergence\n', 'public import Chan.Defs.Dynamics.Divergence\npublic import Chan.Proofs.RealEndpoints\n')
    s = s.replace('open Chan.Defs.Alt', 'open Chan.Defs Chan.Proofs.RealEndpoints Chan.Defs.Alt')
    f.write_text(s)
f = d / 'Fm83Windows.lean'
s = f.read_text().replace('open Chan.Defs.Alt', 'open Chan.Defs Chan.Defs.Alt')
f.write_text(s)
f = d / 'Fm83TrendKind.lean'
s = f.read_text().replace('open Chan.Defs.Alt', 'open Chan.Defs Chan.Defs.Alt')
s = s.replace('  Seg.ofRange d ⟨lo, hi, ordered⟩ ⟨i, i+1, Nat.le_succ i⟩', '''  let r : Bar Int := ⟨lo, hi, ordered⟩
  let source : Span := ⟨i,i+1,Nat.le_succ i⟩
  match d with
  | .up => Seg.ofBounds .up r source lo hi ⟨le_rfl, ordered⟩ ⟨ordered, le_rfl⟩
  | .down => Seg.ofBounds .down r source hi lo ⟨ordered, le_rfl⟩ ⟨le_rfl, ordered⟩''')
f.write_text(s)
f = d / 'Fm83Turn.lean'
s = f.read_text().replace('open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Proofs.RealEndpoints', 'open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry Chan.Proofs.RealEndpoints')
a = s.index('/-- B-21。同一个 W2 构造行情中')
s = s[:a] + '''def analyseW1WithoutSmall : DivAnalysis anySeededRule := fun depth h =>
  if hh : depth = 0 ∧ h = hW1 then some (hh.1 ▸ hh.2 ▸ frame0_hW2_noDiv)
  else analyseW1 depth h

/-- B-21。在 W1 行情和大级完成块不变的条件下，换用无开段的低层前缀帧，
低层在线背驰和小级触发均为假，大级无本级背驰转折仍为真。 -/
theorem b21_bigTurnWithoutSmallTrigger :
    DivOnline anySeededRule analyseW1WithoutSmall 0 0 hW1 .up specW1 .strict = false ∧
    SmallDivTriggersBigTurn anySeededRule analyseW1WithoutSmall 0 1 0 12 hW1 tailW1
      .up specW1 .strict = false ∧
    TurnWithoutSameLevelDiv anySeededRule analyseW1WithoutSmall 1 0 hW1 tailW1
      .up specW1 .strict = true := by
  decide +kernel

end Chan.Audit.Separation.Fm83Turn
'''
f.write_text(s)


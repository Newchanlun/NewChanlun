from pathlib import Path as P
s=P('build/bridge/formal_math/Chan/Proofs/RealEndpoints.lean').read_text()
section=s[s.index('private theorem ofPens'):s.index('private theorem go_ok')]
section=section.replace('private theorem next_spec {cfg : SegRuleConfig}', 'private theorem next_spec {cfg : SegRuleConfig} (hnm : cfg ≠ .main)').replace('    dsimp only at h','    dsimp only at h\n    simp only [ite_eq_right hnm] at h').replace('private theorem walk_ok (cfg : SegRuleConfig)', 'private theorem walk_ok (cfg : SegRuleConfig) (hnm : cfg ≠ .main)').replace(':= next_spec hn',':= next_spec hnm hn')
out='import Chan.Defs.Base.Segment\nopen Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt\nnamespace Arms\nvariable {P : Type _} [LinearOrder P]\n'+section+'''
theorem nonmain_alternates (cfg : SegRuleConfig) (hnm : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    (segmentTrace cfg pens start).IsChain (fun s t => s.a.dir ≠ t.a.dir) := by
  simpa only [segmentTrace,ite_eq_right hnm] using
    (walk_ok cfg hnm start (pens.drop start) (pens.drop start).length).1
end Arms
'''
P('scripts/Arms.lean').write_text(out)

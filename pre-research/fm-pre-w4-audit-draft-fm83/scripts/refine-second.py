from pathlib import Path
d = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm83/draft/formal_math/Chan/Audit")
f = d/'Separation/Fm83Windows.lean'
s = f.read_text()
a = s.index('  inside := by')
z = s.index('  ordered :=', a)
s = s[:a] + '''  inside := by
    intro z hz
    cases extend <;> simp at hz
    all_goals rcases hz with rfl | rfl
    all_goals decide +kernel
''' + s[z:]
s = s.replace('    accounts := by intro b hb; simpa only [List.mem_singleton] at hb; subst b; rfl','''    accounts := by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst b
      rfl''')
s = s.replace('    cases hj\n    decide +kernel','''    have he := Option.some.inj hj
    subst j
    decide +kernel''')
f.write_text(s)
f = d/'Math/Fm83NestLiteral.lean'
s = f.read_text().replace('open Chan.Defs.Alt', 'open Chan.Defs Chan.Defs.Alt')
s = s.replace('    cases hj\n    decide +kernel','''    have he := Option.some.inj hj
    subst j
    decide +kernel''')
f.write_text(s)
f = d/'Separation/Fm83Consol.lean'
s = f.read_text()
a = s.index('end Chan.Audit.Separation.Fm83Consol')
s = s[:a] + '''/-- B-17。同一个单枢前缀上，追加价格 5 从核上侧跳到核下侧；
越沿确认成立，离散样本落核不成立。这两个读数不分类后继走势。 -/
theorem b17_crossingNeedNotTouch :
    postHoc [5] = true ∧
    DivTouchedCore witnessRule analysis 0 0 w13aH [5] .up spec .strict = false := by
  decide +kernel

''' + s[a:]
f.write_text(s)


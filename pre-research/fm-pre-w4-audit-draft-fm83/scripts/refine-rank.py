from pathlib import Path
p = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm83/draft/formal_math/Chan/Audit/Separation/Fm83Windows.lean")
s = p.read_text().replace('public import Chan.Audit.Separation.Fm83Consol','public import Chan.Audit.Separation.Fm83Consol\npublic import Chan.Audit.Separation.Fm83Turn')
s = s.replace('set_option maxRecDepth', 'open Chan.Audit.Separation.Fm83Turn (anySeededRule)\n\nset_option maxRecDepth')
a = s.index('def stage (')
z = s.index('def w16PH')
m = s[a:z].replace('witnessRule','anySeededRule')
m = m.replace('    legal := by intro _ _; rfl','    legal := by decide +kernel')
m = m.replace('def analysis : DivAnalysis', '''def atFrame {k h} (f : DivFrame anySeededRule k h) (j : Nat) (xs : List ℚ) :
    Option (DivFrame anySeededRule j xs) :=
  if hd : k = j then if hh : h = xs then some (hd ▸ hh ▸ f) else none else none

def analysis : DivAnalysis''')
m = m.replace('(oneFrame history frame k h).orElse (fun _ => oneFrame extended frameExtended k h)',
              '(atFrame frame k h).orElse (fun _ => atFrame frameExtended k h)')
s = s[:a] + m + s[z:]
p.write_text(s)


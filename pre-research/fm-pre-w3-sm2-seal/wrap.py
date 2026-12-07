from pathlib import Path
import re
t=Path('Fm2596TimelineStmts.lean').read_text()
p=t[t.index('public section\n\n/-! ## 换'):].replace('end Chan.Proofs.RhythmTimelineBasics','end SealExact')
p=re.sub(r':= by\s+sorry',':= by PLACEHOLDER',p)
proofs=[
'exact Seal.ri d o',
'exact ⟨(Seal.fields d o h).1,(Seal.fields d o h).2.1,(Seal.fields d o h).2.2.1,(Seal.fields d o h).2.2.2.2⟩',
'exact Seal.absorb d o k h','exact Seal.selfRestore d','exact Seal.firstReset d judge o h side k','exact Seal.atOrigin d judge side',
'exact Seal.exclusive d judge k','exact Seal.bounded d judge side k h','exact Seal.anchor d judge cut o','exact Seal.noAnchor d judge cut',
'exact Seal.selfAnchor d judge side k h','exact Seal.monoAnchor d judge hc h h\'','exact Seal.resetAnchor d judge o h cut',
'exact Seal.resetLine d judge o h cut','exact Seal.lineFixed d judge cut o ha he','exact Seal.some_iff d judge cut',
'apply covered _ _ k cut _ hkc hc; cases side <;> simp_all [event]',
'exact Seal.atHit d judge .up k h','exact Seal.atHit d judge .down k h',
'''have hl := (Seal.ri d o).mp (by simp [he])
  have hh := he
  simp [Decomposition.reorigin?,hl] at hh
  subst e
  apply single d judge o hl
  · simpa [event] using hit
  · intro k hk
    exact uniq k (by simpa [event] using hk)''',
'exact timeline_prefix d judge judge\' cut h','exact Seal.step d judge hc hnew ha hb','exact Seal.globalEnd d judge .up cut h','exact Seal.globalEnd d judge .down cut h','exact Seal.notBoth d judge cut h','exact Seal.faithful d judge cut h','exact Seal.uniqueRead d judge cut h hr']
assert p.count('PLACEHOLDER')==len(proofs)==27
for pr in proofs:p=p.replace('PLACEHOLDER','\n  '+pr,1)
Path('formal_math/SealExact.lean').write_text('''module
public import DomainProof
namespace SealExact
open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Signal.Collide Chan.Proofs.RhythmTimelineBasics Chan.Proofs.RhythmBasics
universe u
variable {P : Type u} [LinearOrder P]
'''+p)

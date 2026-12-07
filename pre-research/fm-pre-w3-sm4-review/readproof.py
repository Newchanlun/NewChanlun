from pathlib import Path
p=Path('formal_math');s=(p/'ReadLaws.lean').read_text()
s=s[s.index('theorem mid'):s.index('theorem agree')].replace('old3Line? .latestActive','rhythmTimeline? (.active f)').replace('old3Anchor? .latestActive','rhythmAnchor? (.active f)').replace('old3Anchor? .latestPoint','rhythmAnchor? .latestPoint').replace('old3Line?', 'rhythmTimeline?').replace('old3Anchor?', 'rhythmAnchor?').replace('d j .latestActive','d j (.active f)').replace('noneAcross d j c .latestActive','noneAcross d j (.active f) c').replace('forcedEnd _ _ _ _','endLive _ _ f _ _').replace('(mid _ _ _)','(mid _ _ f _)').replace('faithful d j c','faithful d j f c').replace('(noneAcross _ _ _ _)','(noneAcross d j (.active f) c)')
s='''module
public import More
@[expose] public section
namespace T
open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Signal.Collide Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics
variable {P : Type _} [LinearOrder P]
variable (d : Decomposition P) (j : StrengthJudge P) (f : Fn P)
'''+s.replace('noneAcross d j c .latestActive','noneAcross d j (.active f) c')+'end T\n'
s=s.replace('noneAcross d j c (.active f)','noneAcross d j (.active f) c').replace('  constructor\n','  change rhythmAnchor? (.active f) d j c = none ↔ rhythmAnchor? .latestPoint d j c = none at hn\n  constructor\n',1)
(p/'NewRead.lean').write_text(s)


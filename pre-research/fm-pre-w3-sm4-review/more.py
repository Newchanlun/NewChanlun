from pathlib import Path
p=Path('formal_math');s=(p/'ReadLaws.lean').read_text().split('theorem forcedEnd')[0].replace('public import Active\npublic import LivePolicy','public import NewCore').replace('namespace R','namespace T').replace('old3Anchor?', 'rhythmAnchor?').replace('old3Line?', 'rhythmTimeline?').replace('(p : OldPolicy)', '(p : RhythmPolicy P)').replace('[hit,','[R.hit,')
a=(p/'ReadLaws.lean').read_text()
i=a.index('      obtain ⟨_,_,s,e,hp,he,hv⟩'); k=a.index('  · simp [old3Anchor?',i)
agree=a[i:k].replace('      ','  ',1)
s+='''theorem liveIsLatest (c a : Nat) (hi : originActive d j a c = true) (hn : NoOverlap d j c) :
    oldAnchor? d j c = some a := by
  obtain ⟨h1,hc,_⟩ := R.liveInfo _ _ hi
'''+ '\n'.join((l[4:] if l.startswith('      ') else l) for l in agree.replace(':= liveInfo',':= R.liveInfo').replace('hc,h1,liveHit','hc,h1,R.liveHit').splitlines())+'\n'
s+=Path('MoreTail.txt').read_text()
(p/'More.lean').write_text(s)

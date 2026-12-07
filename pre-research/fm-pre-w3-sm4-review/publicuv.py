from pathlib import Path
s=Path('formal_math/KernelUV.lean').read_text()
s=s.replace('example :','example :',1)
s=s.replace('example : (data[0]', '''open Chan.Defs.Signal ChanTest.RhythmTimelineWitnesses
def agrees (d : Decomposition Nat) (w : StrengthJudge Nat) (c : Nat) :=
  [false,true].all fun v => unionChoose v d w c == oracle (if v then .unionOldCenter else .unionLatest) d w c
example : (data[0]''').replace('agreeUV d w c','agrees d w c')
Path('formal_math/PublicUV.lean').write_text(s)


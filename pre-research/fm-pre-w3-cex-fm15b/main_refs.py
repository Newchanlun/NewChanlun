from pathlib import Path
import subprocess as sp
repo='/Users/silencehan/Projects/NewChanlun'
head=Path('main-head.txt').read_text().strip()
mods=['ChanTest.Fm10bParity','Chan.Proofs.DirectionReadersStructure','Chan.Proofs.CleanSplitUpper','Chan.Proofs.RealEndpoints','Chan.Proofs.InterfaceLaws','Chan.Proofs.SameLevelSearchLead','ChanTest.Closeout2320Regressions','Chan.Defs.Alt.Basic','Chan.Defs.Alt.Zigzag','Chan.Defs.Center.Center']
for m in mods:
 p='formal_math/'+m.replace('.','/')+'.lean'
 b=sp.check_output(['git','-C',repo,'show',head+':'+p])
 assert b==Path('build',p).read_bytes(),p
 print('主干与基线逐字一致',p)
q=r'^(private |public |protected |@\[simp\] )*(theorem|lemma) .*([Ff]lip|[Pp]arity|[Oo]pposite|[Jj]oin|[Pp]riceDir|altSeq_|[Zz]ig[Ss]tart|[Zz]ig[Ee]nd|[Zz]igzag_|[Dd]ualSeg|[Dd]ualAltSeq|[Ss]eg_mapEmb|[Ss]pan_join|[Ww]ithSource)'
with Path('main-hits.txt').open('w') as o: sp.run(['git','-C',repo,'grep','-n','-E',q,head,'--','formal_math/**/*.lean'],stdout=o,check=True)


from pathlib import Path
import re,subprocess as sp
r=Path('/var/tmp/fm-pre-verify-2643-r1/repo')
base='f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d'
fs=sp.check_output(['git','-C',str(r),'ls-tree','-r','--name-only',base,'formal_math']).decode().splitlines()
rx=r'(?ms)^(?:(?:public|protected) )?(?:theorem|lemma)\s+([\w.\'?]+)\s*(.*?)(?=\n\S|\Z)'
probes=r'macdSeq.*(?:HasSum|fine[AB]|signedSum|firstValue)|HasSum.*macd|centerMapEmb.*(?:\bdual\b|embUndual)|(?:dropLast|DelayedCausal).*klineNormalize|klineNormalize.*(?:dropLast|DelayedCausal)|fm30(?:Settled|Delay)|macdSecondDiffKernel|IsMaximalMacd|macdExpResponse|fineA.*fineB'
count=0
for f in fs:
 if not f.endswith('.lean'): continue
 src=(r/f).read_text()
 for m in re.finditer(rx,src):
  header=m[2].split(':= by')[0]
  count+=1
  if re.search(probes,header,re.S): print(f,src[:m.start()].count('\n')+1,m[1],' '.join(header.split())[:280])
print('基线搜索顶层 theorem/lemma 标头数',count)

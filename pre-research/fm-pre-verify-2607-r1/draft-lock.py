from pathlib import Path
import subprocess as sp,re,json
repo="/Volumes/AgentStorage/fm/work/verify-2607-r1"
def blob(rev,p):
    return sp.check_output(['git','-C',repo,'show',rev+':'+p])
mirror='bd2ff000147809ec4f0b3db5df0dce7e3368fc4c'
t=blob(mirror,'pre-research/fm-pre-w3-rhythm-decl/gate-draft.log').decode()
raw=re.findall(r'^FM RED env LOCK_UNLISTED formal_math/Chan/Defs/Signal/Rhythm\.lean:(\S+) 现算 ([0-9a-f]{64})$',t,re.M)
a,h=[json.loads(blob(c,'formal_math/statement-lock.json')) for c in ['703d9e2c18c6b604016e41f6fcc149f0f4abe38e','31444e8cde4f5d4ffff422545ee134df4a89469e']]
new={k:h[k] for k in h.keys()-a.keys()}
print('草稿第 7 步摘要',len(raw),'与当前新增的全体键值逐一相等',dict(raw)==new)

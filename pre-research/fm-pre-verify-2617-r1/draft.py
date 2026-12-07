from gen import *
import json
entries=json.loads((D/'findings.json').read_text())
paras=[]
for file,start,end,new,why,*clip in entries:
 f=D/'body.md' if file=='body' else lookup[file]
 lines=f.read_text().splitlines()[start-1:end]
 old=''.join(v.strip().removeprefix('/-- ').removesuffix(' -/').removeprefix('- ') for v in lines)
 if file=='body' and start==29:old=old[old.index('`handBoundaries`'):]
 if clip:old=old[:old.index(clip[0])+len(clip[0])]
 label=('PR 正文' if file=='body' else f.name)+':'+str(start)+(f' 至 {end}' if start!=end else '')
 if file=='body' and start==28:
  # 这行是两个冒号引出的一个句子，保留完整原句。
  pass
 paras.append(f'**{label}**\n\n原句：{old}\n\n替换：{new}\n\n依据：{why}')
(D/'replacements.md').write_text('\n\n'.join(paras)+'\n')


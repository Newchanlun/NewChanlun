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
 if file!='body':
  frag=f'#L{start}'+(f'-L{end}' if start!=end else '')
  label=f'[{label}](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/{f.relative_to(W)}{frag})'
 paras.append(f'**{label}**\n\n原句：{old}\n\n替换：{new}\n\n依据：{why}')
(D/'replacements.md').write_text('\n\n'.join(paras)+'\n')


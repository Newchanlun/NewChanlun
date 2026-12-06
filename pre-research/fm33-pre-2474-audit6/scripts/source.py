from pathlib import Path as P
root=P('/Users/silencehan/Projects/NewChanlun/docs/chanlun/text/blog'); out=[]
for i in [62,65,67,71,77,78,79,81,64]:
 f=root/f'{i:03}-第{i}课.md'; ls=f.read_text().splitlines()
 bounds=[k for k,l in enumerate(ls,1) if '↑正文' in l]
 print(f.name,bounds)
 end=bounds[0];out.append(f'\n### {f.name}，正文界 {end}\n')
 for k,l in enumerate(ls[:end-1],1):
  if any(w in l for w in ['包含','相等','相同','第一笔的结束','合并','缺口','网友','逆势']):
   out+=[f'{k}: {l}']
P('evidence/blog-lines.md').write_text('\n\n'.join(out)+'\n')

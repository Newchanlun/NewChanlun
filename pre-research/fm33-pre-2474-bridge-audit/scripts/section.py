"""把核实完的一项写回审计正文，方括号标记展开成原文。"""
from pathlib import Path
import re,sys
i,title,result,short=sys.argv[1:]
p=Path('AUDIT.md'); body=sys.stdin.read()
def quote(m):
    file,n=m.groups()
    src=Path('build/src')/file
    lines=src.read_text().splitlines(); k=next(j for j,l in enumerate(lines) if re.match(r'(private )?(theorem|def|abbrev) '+n+r'(?: |$)',l))
    sig=[]
    for l in lines[k:]:
        z=re.search(r' :=(?: by)?$',l)
        if z: sig.append(l[:z.start()]);break
        sig.append(l)
    return f'`{file}:{k+1}`\n\n```lean\n'+'\n'.join(sig)+'\n```'
body=re.sub(r'\[原文:([^ ]+) (\w+)\]',quote,body).rstrip()
s=p.read_text().replace(f'| R{i} | 待核 | |',f'| R{i} | {result} | {short} |').replace(f'## R{i}\n\n待核。',f'## R{i} {title}\n\n**{result}。** '+body)
p.write_text(s)


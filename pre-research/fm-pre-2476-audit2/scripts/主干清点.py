from pathlib import Path
import re,os,subprocess,json,sys
from 词法 import noc
R=os.environ['R'];ref=Path('logs/远端.txt').read_text().split()[0]
def git(*a):return subprocess.check_output(['git','-C',R,*a])
paths=git('ls-tree','-rz','--name-only',ref,'--','formal_math').decode().split('\0')
keys=r'(?<![\w])(?:carryNineRule|CarryNineParams\.default|nineAt|RestartPolicy)(?![\w])'
decl=re.compile(r'^\s*(?:@\[[^\n]*?\]\s*)?(?:(?:noncomputable|private|protected|scoped|unsafe|public|partial)\s+)*(?:(def|theorem|lemma|abbrev|structure|class|inductive|instance|example|opaque)\s*([^\s(:{]+)?|(#\w+|end|section|variable|namespace|open|import|set_option)\b)')
lock=json.loads(git('show',ref+':formal_math/statement-lock.json'));out=[];summary={}
for path in paths:
 if not path.endswith('.lean') or not re.match(r'formal_math/(Chan/|Chan(?:Test|Explore|Dyn|Challenge)/|[^/]+\.lean$)',path):continue
 raw=git('show',ref+':'+path).decode();clean=noc(raw)
 if not re.search(keys,clean):continue
 active='';rows={}
 for i,line in enumerate(clean.splitlines(),1):
  m=decl.match(line) if not line.startswith(' ') else None
  if m:active=(i,(m[1]+' '+(m[2] or '') if m[1] and m[1]!='example' else (m[1] or m[3])))
  if re.search(keys,line) and active:
   rows.setdefault(active,[]).append((i,','.join(sorted(set(re.findall(keys,line))))))
 out.append('\n### '+path+'\n');summary[path]=len(rows)
 for (start,s),hits in rows.items():out.append(f'- {start} `{s}`：'+ '；'.join(f'{i} {words}' for i,words in hits))
Path('logs/声明逐项.md').write_text('# 主干声明逐项：'+ref+'\n\n路径从仓根起。首数为声明行，后面列各词直接出现的行。排除注释、字符串，匿名 example 以行号区分。\n'+'\n'.join(out)+'\n')
print('\n'.join(f'{k} {v}' for k,v in summary.items()))
print('锁名相关：')
for k in lock:
 if re.search(r'(?<!\w)(?:carryNineRule|CarryNineParams|nineAt|RestartPolicy)(?!\w)',k):print(k)
for path in ['formal_math/formalization.yaml','formal_math/HISTORY.md']:
 lines=git('show',ref+':'+path).decode().splitlines();print(path)
 for i,l in enumerate(lines,1):
  if re.search(keys+'|九段|2320',l):print(i,l[:70])

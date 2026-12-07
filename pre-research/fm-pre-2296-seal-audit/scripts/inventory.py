from pathlib import Path
from collections import Counter,defaultdict
import json,yaml,re,subprocess
w=Path(__file__).resolve().parents[1]; c=w/'checkout'; f=c/'formal_math'; logs=w/'logs'
def git(*a):return subprocess.check_output(['git','-C',str(c),*a],text=True)
def scrub(t):
    out=[];i=0;depth=0
    while i<len(t):
        if t[i:i+2]=='/-' and (depth or True):depth+=1;i+=2;out.append('  ');continue
        if depth and t[i:i+2]=='-/':depth-=1;i+=2;out.append('  ');continue
        if not depth and t[i:i+2]=='--':
            j=t.find('\n',i);j=len(t) if j==-1 else j;out.append(' '*(j-i));i=j;continue
        out.append('\n' if t[i]=='\n' else ' ' if depth else t[i]);i+=1
    return ''.join(out)
defs=[]; scans=defaultdict(list)
for p in sorted(f.rglob('*.lean')):
    path=p.relative_to(f).as_posix()
    if path.startswith(('verification/','sources/')):continue
    lines=scrub(p.read_text()).splitlines();ns=[];last=''
    pat=r'^\s*(?:@\[.*?\]\s*)?(?:(?:private|noncomputable|protected|public|partial)\s+)*(def|theorem|lemma|structure|inductive|abbrev|instance|example|class)\s+([^\s:({\[]+)?'
    ids=[k for k,l in enumerate(lines) if re.match(pat,l)]
    for i,l in enumerate(lines):
        t=l.strip()
        if re.match(r'^namespace ',t):ns.append(t.split()[1])
        elif t=='section' or t.startswith('section '):ns.append('')
        elif re.fullmatch(r'end(?:\s+[\w.]+)?',t) and ns:ns.pop()
        m=re.match(pat,l)
        if m:
            name=m[2] or '(anonymous)';last='.'.join([x for x in ns if x]+[name]);end=next((k for k in ids if k>i),len(lines));blob='\n'.join(lines[i:end]).strip()
            head=blob.split(':=')[0]; defs.append(dict(name=last,kind=m[1],file=path,line=i+1,head=' '.join(head.split())[:480]))
            if '∃!' in head or 'ExistsUnique' in head or 'total_unique_of_fun' in blob:
                scans['unique'].append([path,i+1,last,' '.join(head.split())[:800]])
            if m[1] in ('theorem','lemma','example'):
                proof=blob.partition(':=')[2].strip()
                if re.match(r'^(?:by\s+)?(?:exact\s+|assumption\b|[a-zA-Z_][\w]*\s*(?:$|\n))',proof):
                    scans['direct'].append([path,i+1,last,' '.join(head.split())[:700],' '.join(proof.split())[:180]])
            if m[1] in ('structure','class'):
                for j,ln in enumerate(lines[i+1:end],i+2):
                    if re.match(r'^  [\w\x27?]+\s*:',ln) and re.search(r'(?:Bool|Nat|Rat|Int|ℚ|ℕ|ℤ|\bP\b|→ Prop)',ln):scans['fields'].append([path,j,last,ln.strip()])
        if re.search(r'[:→]\s*(?:Bool|Nat|Rat|Int|ℕ|ℤ|ℚ)\b',l) or re.search(r'[:→]\s*(?:ℕ|ℚ|ℤ)\W',l):scans['scalars'].append([path,i+1,last,t[:240]])
(logs/'symbols.json').write_text(json.dumps(defs,ensure_ascii=False,separators=(",",":")))
for k,v in scans.items():
    (logs/(k+'.txt')).write_text('\n'.join('\t'.join(map(str,row)) for row in v)+'\n')
a=yaml.safe_load((f/'formalization.yaml').read_text()); lock=json.loads((f/'statement-lock.json').read_text())
history=(f/'HISTORY.md').read_text().splitlines()
for i,r in enumerate(a):
    dates=[j+1 for j,l in enumerate(history) if re.search(r'(?<!\w)B-'+str(i+1)+r'(?!\d)',l)]
    print(r['id'],'H:',dates[:8], 'R:',(r['history_revision'] or '')[:205], 'L:',','.join(s.rsplit('.',1)[-1] for s in r['literal_lean_defs']), 'no key:',[x for x in r['literal_lean_defs'] if x not in lock])
print('mismatch:',[r['id'] for r in a if r['audit_status']!=r['target_audit_status']])
print('missing module files:',sorted({m for r in a for m in r['target_modules'] if m.startswith('Chan.') and not (f/Path(*m.split('.'))).with_suffix('.lean').exists()}))
print('nonempty revisions:',sum(bool(r['history_revision']) for r in a),'literal refs:',sum(len(r['literal_lean_defs']) for r in a))
sha0='525dc7f3ebed4b5e2aadf1629c36eaa824402b84'
def sl(sha):return json.loads(git('show',sha+':formal_math/statement-lock.json'))
def diff(a,b):return (len(b.keys()-a.keys()),len(a.keys()-b.keys()),sum(a[x]!=b[x] for x in a.keys()&b.keys()))
with open(logs/'lock-changes.txt','w') as o:
    old=sl(sha0)
    for sha in git('log','--reverse','--first-parent','--format=%H',sha0+'..HEAD','--','formal_math/statement-lock.json').splitlines():
        new=sl(sha);print(git('show','-s','--format=%h %s',sha).strip(),*diff(old,new),len(new),file=o);old=new
    print('基准至审计头 净新增 净删除 同名变值',diff(sl(sha0),lock),len(lock),file=o)
    for n in ['Chan.Defs.Signal.Decomposition','Chan.Defs.Alt.Seg','Chan.Defs.Level.Stage','Chan.Defs.Level.LevelTower','Chan.Defs.Signal.StageLedger']:
        v=[x for x in lock if x==n or x.startswith(n+'.')];print(n,len(v),', '.join(v),file=o)

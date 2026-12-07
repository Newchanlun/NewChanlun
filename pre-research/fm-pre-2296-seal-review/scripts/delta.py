from pathlib import Path
import subprocess as s,json,re
def git(*args):return s.check_output(['git','-C','checkout',*args]).decode()
p='formal_math/statement-lock.json';b='525dc7f3ebed4b5e2aadf1629c36eaa824402b84';h='4f151271be6c716cac7cea797d02f02b5a54b4cd'
def lock(c):return json.loads(git('show',c+':'+p))
a,z=lock(b),lock(h);assert a==lock('06e305cdcf64fa42abc6e916f07ee5dea053743f')
cs=git('log','--reverse','--first-parent','--format=%H',b+'..'+h,'--',p).split()
hist={}; seq=[];fs=['新增','删除','同名变值']
def cmp(a,z):return [z.keys()-a.keys(),a.keys()-z.keys(),{k for k in a.keys()&z.keys() if a[k]!=z[k]}]
for c in cs:
    mid=lock(c);subj=git('show','-s','--format=%s',c).strip();pr=int(re.search(r'\(#(\d+)\)$',subj)[1]);d=cmp(lock(c+'^'),mid)
    seq.append(c[:10]+' '+subj+' '+' '.join(str(len(x)) for x in [*d,mid]))
    for t,ks in zip(fs,d):
        for k in ks:hist.setdefault(k,[]).append([pr,t])
d=cmp(a,z);rows=[dict(key=k,status=t,history=hist[k],old=a.get(k),new=z.get(k)) for t,ks in zip(fs,d) for k in sorted(ks)]
Path('logs/差集.json').write_text(json.dumps(rows,ensure_ascii=False,indent=1)+'\n')
ref=Path('logs/上轮清单.txt').read_text().splitlines()
assert ref[:8]==seq
assert z==lock('2a84466a7c39fa2648c9824e885c6e912e8103cd')
for line in ref[9:]:
    prefix,n,items=line.split(' ',2); assert {k for k in z if k==prefix or k.startswith(prefix+'.')}==set(items.split(', ')); assert int(n)==len(items.split(', '))
print(*seq,sep='\n');print('净差', [len(x) for x in d],len(a),len(z));print('审计逐次计数和五族现存键相符，审计头与本头全体 JSON 键值相等。该日志没有列全197键。')
for r in rows: print(r['status'],r['history'],r['key'])

import pathlib,re,subprocess,yaml
p=pathlib.Path(__file__).resolve().parents[1]
body=(p/'logs/正文.md').read_text()
prior=(p.parent/'fm-pre-verify-2601-r2/核验.md').read_text()
old,new=re.findall(r'^  ```text\n  (.+)\n  ```$',body,re.M)[-2:]
assert '把「'+old+'」换为：「'+new+'」。' in prior
def read(rev,path):
 return subprocess.check_output(['git','-C',p/'src','show',rev+':formal_math/'+path]).decode()
for path in ('formalization.yaml','HISTORY.md'):
 a,b,c=[read(x,path) for x in ('07bb4f3625bd','b543c21afdb8','HEAD')]
 assert a.count(old)==1 and a.replace(old,new)==b==c
 print(path,next(i for i,l in enumerate(c.splitlines(),1) if new in l))
rows=yaml.safe_load(read('HEAD','formalization.yaml'))
hist=re.findall(r'^- \*\*(B-\d+)\*\*（[^）]+）：(.+)$',read('HEAD','HISTORY.md'),re.M)
norm=lambda x:x.replace('`','').replace('**','')
assert [(r['id'],norm(r['history_revision'])) for r in rows if r.get('history_revision')]==[(k,norm(v)) for k,v in hist]
assert len(hist)==35 and len(rows)==46
print('条目',len(rows),'非空历史逐条相符',len(hist),'不一致 0；两文件除 B-1 一次替换外逐字未变')

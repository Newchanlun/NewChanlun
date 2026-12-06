from pathlib import Path
import subprocess,re
r=Path('/Volumes/AgentStorage/fm/tmp/fm-pre-2487-leading')
a=Path(__file__).parent
base='76b852ba9d1aff378247fbde25e6d690de0356e9'
repo='/Users/silencehan/Projects/NewChanlun'
mirror='/Volumes/AgentStorage/fm/tmp/pre-research-mirror-git'
m='124526e0f9aed3c00ee22780882218117dd0e990'
def git(repo,*args):
 return subprocess.check_output(['git','-C',repo,*args])
main=[p for p in (r/'formal_math').rglob('*') if p.is_file() and 'Leading2487' not in p.parts]
for p in main:
 k=str(p.relative_to(r));assert git(repo,'show',f'{base}:{k}')==p.read_bytes()==(a/'build'/k).read_bytes(),k
print(f'研究所用基线逐文件字节相同：{len(main)}')
files=[p for p in r.rglob('*') if p.is_file() and 'build' not in p.relative_to(r).parts and not any(s.startswith('.') for s in p.relative_to(r).parts)]
count=0
for k in git(mirror,'ls-tree','-r','--name-only',m,'pre-research/fm-pre-2487-leading').decode().splitlines():
 p=r/Path(k).relative_to('pre-research/fm-pre-2487-leading');assert p.read_bytes()==git(mirror,'show',m+':'+k),k
 count+=1
print(f'指定镜像树逐文件字节相同：{count}')
src=a/'build/formal_math/ChanExplore/Leading2487'
files=[p for p in src.glob('*.lean') if p.name!='AuditAllAxioms.lean']
pats=[r'\bsorry\b',r'\badmit\b',r'\bnative_decide\b',r'(?m)^\s*(?:private\s+|protected\s+)?axiom\s+',r'\bunsafe\b',r'\bpartial\b',r'\bimplemented_by\b',r'\bextern\b',r'\bofReduceBool\b',r'\btrustCompiler\b',chr(0x2014)]
for p in files:
 for pat in pats: assert not re.search(pat,p.read_text()),(p.name,pat)
print(f'源码禁词与标点：{len(files)} 份，{len(pats)} 项，零命中')
log=(a/'logs/build.log').read_text()
print('通过的模块数：',len(re.findall(r'^\[OK\]',log,re.M)))
assert not re.search(r'(?:^|:\s)(warning|error):',log,re.M)
print('编译警告和错误：零')

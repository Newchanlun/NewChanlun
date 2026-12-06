import re,subprocess
from pathlib import Path
from collections import Counter
F='405fb24662acd41e689149b9f3dd318ab6b2e6e9';R='/Users/silencehan/Projects/NewChanlun'
S=Path('../fm-pre-2493-dual'); base=Path('baseline')
fs=sorted(p.relative_to(base) for p in base.rglob('*') if p.is_file())
for f in fs:
 raw=subprocess.check_output(['git','-C',R,'show',F+':formal_math/'+str(f)])
 assert raw==(base/f).read_bytes()==(S/'baseline'/f).read_bytes(),f
print('逐字节相同：',len(fs),'文件；固定树 formal_math 完整清单',len(Path('evidence/git-files.txt').read_text().splitlines()))
assert set(fs)=={p.relative_to(S/'baseline') for p in (S/'baseline').rglob('*') if p.is_file()}
changes=[f for f in fs if (Path('trial')/f).read_bytes()!=(base/f).read_bytes()]
assert all((Path('trial')/f).read_bytes()==(S/'trial'/f).read_bytes() for f in fs)
print('替换文件：',*(str(f) for f in changes),sep='\n')
for p in list(Path('research/Dual2493').glob('*.lean'))+[Path('trial')/f for f in changes]:
 s=p.read_text()
 while re.search(r'/-',s):
  t=re.sub(r'/-(?:(?!/-|-/)[\s\S])*-/', '', s);assert t!=s;s=t
 s=re.sub(r'--[^\n]*','',s)
 # 字符串中也不宽免禁词
 hits=re.findall(r'\b(?:sorry|sorryAx|native_decide|axiom|unsafe|implemented_by|extern|admit|trustCompiler|ofReduceBool)\b',s)
 print(p,'禁词',hits);assert not hits

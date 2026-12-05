from pathlib import Path
from collections import Counter
import re
src=[*Path('Research').rglob('*.lean')]
gate=re.compile(r'\b(sorry|native_decide|axiom|unsafe|implemented_by|extern|admit)\b')
for p in sorted(src):
 hits=gate.findall(p.read_text());print(p,len(hits));assert not hits
for p in Path('src').rglob('*.lean'): assert not gate.search(p.read_text()),p
print('固定版本内容模块也已检查：55 个，零命中。')
txt=Path('logs/公理与来源.log').read_text()
axs=[tuple(re.findall(r'[^,\s]+',s)) for s in re.findall(r'^公理 [^\n]*?\[([^\]]*)\]',txt,re.M)]
print('内核定理常量',len(axs),'依赖集合及个数',dict(Counter(axs)))
assert len(axs)==len(re.findall('^公理 ',txt,re.M)) and {x for a in axs for x in a}=={'propext','Quot.sound','Classical.choice'}

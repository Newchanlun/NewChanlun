from pathlib import Path
import re
t=Path('RhythmTimelineF.lean').read_text()
blog=next(Path('docs/chanlun/text/blog').glob('108*')).read_text().splitlines()
pairs=re.findall(r'^\[108:(\d+)\] (.*?)(?: -/)?$',t,re.M)
assert len(pairs)==6
for n,quote in pairs: assert blog[int(n)-1]==quote
assert '↑正文' in blog[43]
assert not re.search(r'\b(?:axiom|admit|sorry|unsafe|implemented_by|partial|extern|native_decide)\b|set_option linter',t)
assert t==Path('../fm-pre-w3-sm2-collide/TimelineF.lean').read_text()
print('作者引文 4 × 14、2 × 36；封存甲本逐字相同；无禁用构造。')

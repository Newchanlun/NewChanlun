import re
from pathlib import Path
src=Path('c2596.md').read_text().splitlines()
checked={x.split('@',1)[1] for x in Path('Check.lean').read_text().splitlines() if x.startswith('#check @')}
ns={'Chan.Proofs.PenStateMachine','Chan.Proofs.RhythmBasics','Chan.Proofs.RhythmTimelineBasics','ChanTest.RhythmTimelineWitnesses'}
symbols=set()
for i in [7,11,12,13,14,23,24,25,26,27,28,32,36,37,38,62]:
    for name in re.findall(r'`([^`]+)`',src[i-1]):
        if ':' in name or name in ns: continue
        matches={x for x in checked if x==name or x.endswith('.'+name)}
        assert len(matches)==1,(i,name,matches)
        symbols.update(matches)
print('草稿点名的不重复声明',len(symbols))
print('逐名匹配成功；外部模块检查声明总数',len(checked))

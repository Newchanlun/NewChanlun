"""与原件逐字比较定义摘录，以及三个 theorem 名和完整签名。"""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
a = Path(sys.argv[1]).read_text()
b = Path(sys.argv[2]).read_text()
parts = {
    'NineDraftA.lean': (a.partition('/-! ## 四、第 1 项')[0]
        + a[a.index('section Item4\n'):a.index('/-- [R(丙)] 桥 2 乙侧')]
        + 'end Item4\nend Scratch.W5M9\n'),
    'NineDraft.lean': b.partition('section Statements')[0]+'\nend Scratch.WF1M9Rev\n',
}
def statement(source,name):
    first=source.index('theorem '+name+' ')
    return source[first:source.index(' := by\n',first)]
for file,content in parts.items():
    if (here/'src'/file).read_text() != content:
        raise SystemExit('不同的上游定义：'+file)
repaired=(here/'src/NineRepair.lean').read_text()
for name,source in [('bridge2_jia_same_cut',a),('bridge2_033_16_base',b),('bridge2_033_16_tower',b)]:
    if statement(source,name)!=statement(repaired,name):
        raise SystemExit('不同的上游陈述：'+name)
    print('原签名一致：',name)
print('A、B 两份相关定义摘录与原件逐字一致。')

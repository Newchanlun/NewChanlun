from pathlib import Path
import re,sys
from collections import defaultdict
tactics = defaultdict(list)
for s,n,t in re.findall(r'^(YES|NO):([^:]+):(\w+)$',Path("probes.log").read_text(),re.M):
    if s=='YES': tactics[n].append(t)
note = """1 辅助。对偶保留确定原区间所需的两个端点。
1 正项。双对偶的端点还原，故反身性可闭合。
1 辅助。包含方向不变；已有私有同题 C。
1 辅助。旧向下缺口成为新向上缺口；已有私有同题 U。
1 辅助。旧向上缺口成为新向下缺口；已有私有同题 D。
1 辅助。两端同向升降互换；已有私有同题 S。
1 辅助。由 S 交换实参即得，降不是带缺口的升。
2 辅助。相等像的两向弱序可反射回原价。
2 辅助。严格升价不会被嵌入合并；不是在测试常值函数。
2 辅助。相等像区间的两个端点分别可反推。
2 辅助。恒等映射保持两个端点。
2 辅助。先 f 后 g，等式两侧以相同次序作用到两端。
1、2 辅助。换价与交换高低端点可交换。
2 辅助。只把给定嵌入当成量化器，不主张任意量化器都反射序。
2 正项。覆盖允许端点相等，双向成立。
2 正项。向上缺口要求严格不等，相触不放行。
2 正项。向下缺口的两项顺序正确。
2 正项。两端严格升，不要求区间分离。
2 正项。两端严格降，不要求区间分离。
2 辅助。阈值也随区间取像。
2 辅助。比较的是区间高点和同一换价后的阈值。
3 辅助。同一表的全部端点比较与自身相等。
3 辅助。等长与四种比较都可反向读取。
3 辅助。中间表的同一下标联结前后两次比较。
3 辅助。逐项映射不改变等长条件或比较矩阵。
3 压缩关键。实算锁定 compress，含空表、相等价和相触。
3 应用。两段共同相交只取决于四个端点的顺序。
3 应用。空表为假，非空表逐步取最大低点与最小高点。
3 正项。原式只量化零层价格类型，不能覆盖任意宇宙上的原表。""".splitlines()
names=re.findall(r'^theorem (\S+)',Path('Fm14Stmts.lean').read_text(),re.M)
assert len(names)==len(note)==29
def row(n,count,detail='',decision=None):
    decision=decision or ('须改' if n in names[14:19]+[names[-1]] else '可冻结')
    bound='格 0 至 4'+('，长 0 至 3' if n in names[21:] and n!=names[26] else '')
    why=note[names.index(n)]
    if n in names[14:19]: why='2 正项。有限实例方向正确；签名只接同宇宙嵌入，漏掉锁定 OrderEmb 的跨层实例。'
    path=Path('REPORT.md')
    probes='、'.join(tactics[n]) or '都不行'
    line=f'| `{n}` | 无反例；{bound}；{count}{detail} | {probes} | {decision} | {why} |'
    prior=[s for s in path.read_text().splitlines() if s.startswith(f'| `{n}` |')]
    if prior:
        assert prior==[line];return
    with path.open('a') as out: out.write(line+'\n')
if __name__=='__main__':
    for n,c,b in re.findall(r'^ROW (\S+) (\d+) (\d+)$',Path('enum.log').read_text(),re.M):
        if n in names[:21]:
            assert int(b)==0;row(n,c)


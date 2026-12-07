from pathlib import Path
import sys,re
names=re.findall(r'^theorem (\S+)', Path('Fm15BStmts.lean').read_text(),re.M)
p=Path('probes.log').read_text()
assert 'True : Prop' in p and 'error:' not in p
notes=[
'两方向均非平凡。直接引用 Chan.Proofs.DirectionReadersStructure.dir_flip_flip。',
'两方向无不动点，私有 ChanTest.Fm10bParity.not_flip 为反向不等。',
'两方向的四对输入同时覆盖等与不等。私有 ChanTest.Fm10bParity.opposite 给出单向。',
'跨度包络端点取 min、max，对易。',
'包络幂等，不是跨度相等的假设。',
'四个有向不等式均取到了等号和严格两种情况。',
'对偶两次后经 embUndual 回到原类型，比较整段；Chan.Proofs.InterfaceLaws.dualSeg_inj 仅为单射。',
'增、减、平端均有。直接引用 Chan.Proofs.RealEndpoints.priceDir?_dualSeg。',
'增、减、平端均有。Chan.Proofs.RealEndpoints.priceDir?_mapEmb 同题但仅同宇宙。原稿允许 u、v 独立，不能直接引用，不应缩窄原稿。',
'恒等映射比较全记录，是计算律。',
'复合与依次换价比较全记录，含非恒等换价。',
'比较两条路径的反序段，来源与真实端价也参与相等。',
'翻转方向与调换区间上下界抵消；几何起点的底层值保留。',
'同样保留几何终点，不把入口出口当极值。',
'换价后的几何起点为旧起点的像。',
'换价后的几何终点为旧终点的像。',
'组成序列的唯一数据为 items，交替证明无关；同表重新构造与不同表对照。',
'可展开成 List.length_map；非空也可达。ChanTest.Closeout2320Regressions.w4_empty_direction 仅为空表。',
'可展开成 List.length_map，且返回值本身携带交替证明。',
'比较整序列，覆盖空序列和非空两方向；表上逐段对合。',
'换价与对偶在整表上交换，返回对象不是长度投影。',
'相邻下标均存在才判，后继方向是前向的反向。List.isChain_iff_getElem 给出邻位关系。',
'两个有效下标可同、可逆序；同向和反向均有。私有 Chan.Proofs.DirectionReadersStructure.altSeq_dir_period 是位移版。',
'不同跨度的投影也相等；定义性，不空洞。',
'整个值域保持，不只是是否重叠；定义性。',
'保持真实端价的净方向，含平端 none。',
'同时保持几何起点与终点；不是段记录相等。',
'改写保持已交替的列表；原文给单向保持，非交替的列表不是有效前提。',
'改写保持已共端的列表；没有交替前提，故也检查同向列表。原文为单向保持。',
'上下界含等号，私有同题 Chan.Proofs.CleanSplit.zigStart_mem_range。',
'上下界含等号，私有同题 Chan.Proofs.CleanSplit.zigEnd_mem_range。',
'相邻几何共端给出实际公共价，不要求入口出口相等。',
'比较上下界本身；公共交为空时也检验两条等式。',
'有交、无交、只触一个价都出现；没有把同向三段误当输入。',
'向上首段，p₀ ≤ p₃；等号属于有交。',
'向下首段，p₃ ≤ p₀；不等方向正确。',
'原存在式有见证，但没有真实共端、非极值或实际第四端价的条件，无关跳空亦能过。属 (c)，不是对存在命题的否证。']
def write_row(i,n,h,verdict='可冻结'):
 t='、'.join(t for t in 'rfl decide simp omega grind aesop'.split() if f'未关 {i} {t}\n' not in p) or '无'
 item=4 if i<=23 else 7 if i<=29 else '5、6' if i<=36 else 8
 tag=notes[i-1]
 dst=Path('REPORT.md')
 if f'|{i}|‘' in dst.read_text() or f'|{i}|'+chr(96) in dst.read_text(): return
 with dst.open('a') as o: print(f'|{i}|'+chr(96)+names[i-1]+chr(96)+f'|{item}|{n:,}|{h:,}|{t}|{verdict}。{tag}|',file=o,flush=True)
if __name__=='__main__':
 ids=list(map(int,sys.argv[2:]))
 rows=[l.split() for l in Path(sys.argv[1]).read_text().splitlines() if l.startswith('行 ')]
 for i in ids:
  a=[r for r in rows if int(r[2])==i]
  assert a and all(int(x[5])==0 for x in a)
  write_row(i,sum(int(x[3]) for x in a),sum(int(x[4]) for x in a),'须改' if i==37 else '可冻结')


from pathlib import Path
from collections import Counter,defaultdict
import json
w=Path(__file__).resolve().parents[1]; L=w/'logs'; f=w/'checkout/formal_math'
d = {'DivergenceObs':'预先填入事前、事后真假，不是从行情计算的背驰或转折。','NestLevelRecord':'层数和时间是输入；同级背驰与小转大两项直接是自由标签。','B31PairwiseLeaveCase':'两个已算力度及两个回拉答案均由构造者填写，不能证明同势函数产生该反例。','M19bD0StrengthenedPullbackModel':'参数化响应关系，三项定律是明示额外假设，不是分析器算出的实际回拉。','SecondBuyCandidate':'价格是输入；首吻和次级双段完成是无推导的自由标签。','BottomThirdSellScenario':'价格是输入；底背驰结论由 Bool 填入。','UpTrendCandidate':'完成、第三买、非背驰布尔值及不交枢数量均是上游未绑定的汇总。','CompletedWave':'方向与区间是波段输入，不直接决定相邻交叠或新枢；未证这种输入都来自实际走势。','CenterMetrics':'允许构造没有来源的统计；B38 反例的判断还须比较核与外缘，不能用自由填表证明产生该表的行情。','TrackedKBar':'允许直接构造；指标追溯结论应另查是否实际经合并构造，不能以字段存在认证原始下标归属。','ScanHit':'自由构造结果记录；scanStep:96 至 111 分支计算 hasExp，实际调用不是外给答案。','Path':'该测试空间的 seeds 是预填真值，能测试递推不能证明正式成核。','Decomposition':'正深度直接构造时，收笔方向无来源约束；其余字段受账本等条件限制，详见乙3。','BlockRule':'可替换规则函数；可给空规则。需要可达性时另须规则定理。','PenRule':'策略阈值和开关，非判定的输出。','CarryNineParams':'搜索前导是策略开关。','DynamicsInputs':'观测、读数器、预算及界是模型输入；假设是命名 Prop，不能把模型界当作行情既有保证。','CausalPotential':'势是模型输入；依赖历史的函数并非事先供应一次背驰答案。','AsyncAgentSystem':'活跃时刻及响应是外给的行为模型，不是从行情恢复行为的算法。','ZeroAxisBoundData':'指定价格及包络界的条件数据；只核 DIF 结论，不可用于 DEA。','RevisionCount':'修订度量的记录，不是局部与全局分解差异已算出的证明。','RestImpulseReadings':'终速及正变差是读数记录；必须用构造函数生成时才能断言来自给定路径。','Center':'中枢记录有几何证书，不等于直接把成核结论填成 Bool。'}
rows=[x.split('\t') for x in (L/'fields.txt').read_text().splitlines()]; tbl=[]
for p,i,n,b in rows:
 k=n.split('.')[-1]
 note=d.get(k)
 if not note:
  if p.startswith('Chan/Audit/Literal'):note='字面有限数据模型中的价、界或下标；类型可直接构造，单项不是待证的推论。'
  elif p.startswith(('ChanDyn','Chan/Hypotheses','Chan/Proxy')):note='模型系数、轨迹或观测输出；未将其单值当作要证的返回结论。'
  elif p.startswith(('ChanTest','ChanExplore','Chan/Proofs')):note='试验输入、工作记录或统计量；不作为同一行情自动产生该记录的证据。'
  else:note='对象、原始可观测量、映射、几何范围或下标；构造及调用仍须满足所属类型的其他字段，不凭自由填入反推存在性。'
 tbl.append(f'| {p}:{i} | `{n}`，`{b}` | {note} |')
(L/'绑定判读.md').write_text('# 字段候选逐行判读\n\n词法命中 '+str(len(tbl))+' 行，逐行列判读。标量语法列表还包含返回类型、读取下标与证明局部名，不能当作 1928 个独立缺陷。名称中的路径按目标提交解释。\n\n|源行|结构和字段|判断|\n|:--|:--|:--|\n'+'\n'.join(tbl)+'\n')
s=defaultdict(set);lock=json.loads((f/'statement-lock.json').read_text())
for l in (L/'kernel-scan.txt').read_text().splitlines():
 t=l.split('\t')
 if t[0]=='REF' and t[2] in lock:s[t[1]].add(t[2])
a,b=s['Chan.Defs.Alt.Seg'],s['Chan.Defs.Signal.Decomposition']
(L/'F2直接依赖.txt').write_text(f'Seg {len(a)}；Decomposition {len(b)}；交集 {len(a&b)}；并集 {len(a|b)}\n'+'\n'.join(f'{n}\t'+','.join(k for k,v in s.items() if n in v) for n in sorted(a|b))+'\n')

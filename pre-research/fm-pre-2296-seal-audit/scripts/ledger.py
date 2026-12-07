from pathlib import Path
import json,yaml,collections,re
w=Path(__file__).resolve().parents[1];f=w/'checkout/formal_math';s=json.loads((w/'logs/symbols.json').read_text());lock=json.loads((f/'statement-lock.json').read_text());a=yaml.safe_load((f/'formalization.yaml').read_text());h=(f/'HISTORY.md').read_text().splitlines();yl=(f/'formalization.yaml').read_text().splitlines()
rows="""
Level.carryNineRule Level.noCapRule Level.sameLevelRule|三规则不是同前提下直接矛盾；现有比较回归在 ChanTest。
Center.CanSeedCenter Center.window?|重叠作条件，不把相连或方向交替当充分条件。067 的反例用独立笔列模型。
Center.thirdAt Order.overlaps Base.hasInclusion Dynamics.forceWeaker|核可单点，第三类严格；力度另有 strict/nonStrict 两档，不能把台账的“不大于”当唯一实现。
Level.ValidDecomp Level.IsLocalCanonical Signal.firstPoint|合法与规范分开；信号带分解。测试含分离，不在 Audit。
Base.BaseInterface Base.klineOverlapBase Base.tickBase|四种起点可换。基底优劣和跨基底稳定性是另一个判断。
Base.segmentTrace Base.parseSegments|.main 走新解析，其他三档的对照在 Proofs 与 ChanTest。
Base.ValidPenDecomp Base.penOnlineState Base.parsePens|已反驳的是唯一性与任何当下皆有状态，不是所有笔规则已经两两分离。
Order.Quantizer Order.Quantizer.mapBar|精确序；取整是显式单调映射。容差非传递的命题不等于已证的否定。
Alt.AltSeq Alt.Seg Alt.Zigzag|上层不强求共端；价格和范围分别记录。不是主线分段本身被反驳。
Signal.secondStrength?|版本四的一类点后回试；不是完整的所有二类入口，见乙9。
Center.thirdAt Signal.thirdGeometry Signal.thirdPoint Signal.BreakoutRetest|纯几何、真实第三类、模板分开；CenterChoice 的有条件比较不是整组原命题的反例。
Limits.WeakSafetySpec Limits.UnboundedWeakSafetySpec|是规格而非无条件获利定理。
Signal.phaseAt Signal.oscillationPoint Signal.thirdPoint|有阶段和分支；未找到完备性已证的审计项。
Signal.thirdPoint Signal.thirdGeometry|几何不保证后市破底，审计字面场景里底背驰可自由输入。
Dynamics.TrendDiv Dynamics.ConsolDiv|趋势与盘整分开，比较窗口仍依赖所给分解。
Dynamics.DivOnline Dynamics.DivConfirmed|在线与事后确认互异。Audit 内的自由标志存在命题并非否定定理。
|规范保证在 Chan.Hypotheses.DivReturnsToCenterHyp；Defs 的 DivCrossedCore 只给几何事件。两条反模型在 ChanTest.DynamicsCrossingWitnesses，不在指定双目录。
Dynamics.DivGeometry.confirmedCase? Dynamics.trendEndClassify|优先单标签，非物理机制互斥穷尽定理。
Dynamics.DivGeometry.trendWindowOfDecomp? Dynamics.divJudge|实际读取所给分解的窗，并不强制该分解规范。
Dynamics.NestedDivChain Dynamics.StrictNestedDivChain|主谓词允许跳层和等跨度；不是台账首句所说一律逐级到零且严格收缩。
Dynamics.SmallDivTriggersBigTurn Dynamics.trendEndClassify|两个语境不互代；相交且互不蕴含的实例在 ChanTest，不在 Audit。
Level.classifyTrend Level.TrendFormingProspect|完成态与形成态不同。
|没有在 Defs 定位与本组“完成后至少同级或更高”相配的完整正向声明；LivenessHyp 是命名活性条件，并非该结论。
Limits.DecompExistsSpec Limits.CanonicalUniqueSpec Limits.BoundedTerminationSpec Limits.WeakSafetySpec|四种规格分列；非四个无条件真理。
NA|均线系统按 §1.4 排除；EMA、MACD、面积在 Proxy，另有受锁字面计算，不把命题定义算反模型。
Base.BaseLevel Base.BaseLevel.atMost|带标签的深度；不支持直接跨基底比较。
NA|术语治理，非行情反例；尚无拟议 Glossary 与门12，不能据此说一词一义已查。
Path.PendingCandidates Path.RevisionCount Level.IsLocalCanonical|精确有限像是须给证书的接口，不是所有输入都已构造该表。
Base.BaseInterface Level.BlockRule|基底与规则可换，“唯一最好”无目标函数。
NA|公理与断言分类属元台账；实际命名假设在 Hypotheses，未看到所列 Axioms 模块或全表四态映射。
NA|证明史与动力学假设分层；033:26 的模型在 Literal，不能替历史文本补一条已证定理。
Level.IsLocalCanonical Limits.CanonicalUniqueSpec|定规范、比切点，非任意函数的输出唯一。
NA|利润最大化缺策略空间，属排除或不可证伪。
NA|未限定对象的全称宣称或开放问题，不作普适定理。
NA|概率数字没有样本分母，不能以 Lean 否定历史频率。
Base.ValidPenPair Base.parsePens|合法笔另查端点异性、跨度及包络，不由站稳单项推出。未找到同名的边沿必要性一般引理。
|Literal 有计数分类，Defs 未见相应的 Zn 中点条件越界规格；九段规则不等于该命题。
Center.zZone Order.relPos Order.RelPos.Holds|核心与教义外缘分列；只否定所写字面分类，不替补出的每一种分类背书。
NA|绝对与概率语气需按文本拆分，非价格数据反模型。
NA|权证底线排除。
NA|十二个历史判例属数据回归；sources/cases 有实物，非 Audit/Cases 全量完成证明。
|仅有 077:44 两字面分支未成划分的否定；没有在 Defs 定位三项勘误各自对应的修复声明组合，一般成笔条件不替代它。
NA|原文未交付与开放问题登记。
NA|作者归属是文献校验，不是 Lean 反例。
NA|预案与实际行情要取样核对，不作全称否定。
NA|点位与时间类比按 §1.4 排除。
""".strip().splitlines()
assert len(rows)==len(a)==46
def symbol(n):
 cand=[d for d in s if d['name']=='Chan.Defs.'+n]
 assert len(cand)==1 and cand[0]['name'] in lock,(n,cand)
 d=cand[0];return f"`{d['name']}` ({d['file']}:{d['line']})"
cats=collections.defaultdict(list); table=[];raw=norm=0
def strip(t):return t.replace('`','').replace('**','')
for i,(r,line) in enumerate(zip(a,rows),1):
 names,detail=line.split('|');audit=[d for d in s if d['kind']=='theorem' and re.search(f'\\.refute_b{i}_',d['name']) and d['file'].startswith('Chan/Audit/Math/')]
 cat='该组性质不适用' if names=='NA' else ('反例与修复都有' if names and audit else '只有反例' if audit else '只有修复' if names else '都没有')
 cats[cat].append(i)
 refs='；'.join(symbol(n) for n in names.split()) if names and names!='NA' else ('不要求' if names else '未定位')
 au='；'.join(f"`{d['name']}` ({d['file']}:{d['line']})" for d in audit) or ('不要求数学否定' if names=='NA' else '未定位')
 y=next(j for j,l in enumerate(yl,1) if l==f'- id: "B-{i}"')
 hi=next(((j,l) for j,l in enumerate(h,1) if l.startswith(f'- **B-{i}**')),None)
 if hi and r['history_revision']:
  hh=hi[1].split('：',1)[1];raw+=hh==r['history_revision'];norm+=strip(hh)==strip(r['history_revision'])
 cites='、'.join(c['cite'] for c in r['citations'])
 table.append(f"| B-{i}，{cat} | {au} | {refs} | YAML:{y}；"+(f"HISTORY:{hi[0]}" if hi else '无修订段')+f"；{cites} | {detail} |")
print('分组',dict(cats),'逐字一致',raw,'去格式一致',norm)
(w/'logs/46组.md').write_text('## 46 组双目录核对\n\n分类只认能对题的 Audit 已证反例或否定，以及能对题的 Defs 修复定义。只有部分分支落地的，在最后一栏限定，不据一例替全组结案。纯文献、经验、排除与审计专属项目不强求一对声明。Literal 中 `def … : Prop` 只立命题，不计证明。下列行号以固定提交为准，引用级别和全文见同组 YAML。\n\n'+'\n'.join(f'* {k}（{len(v)}）：'+ '、'.join(f'B-{i}' for i in v) for k,v in cats.items())+'\n\n|组别|Audit 反例或否定|Defs 修复或参数|修订理由位置与原典课行|限制|\n|:--|:--|:--|:--|:--|\n'+'\n'.join(table)+'\n')

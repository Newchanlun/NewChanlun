from pathlib import Path as P
import json,collections
read=lambda s:P(s).read_text()
rows=json.loads(read('logs/逐键判定.json')); ds=json.loads(read('logs/差集.json'))
old={l.split('\t',2)[1]:l.split('\t',2)[2] for l in read('logs/旧核类型.txt').splitlines() if l.startswith('TYPE\t')}
new={l.split('\t',3)[1]:l.split('\t',3)[2:] for l in read('logs/内核原始.txt').splitlines() if l.startswith('TYPE\t')}
assert {d['key'] for d in ds if d['old']}==old.keys() and {d['key'] for d in ds if d['new']}==new.keys()
assert (len(ds),len(rows),len(old),len(new))==(197,194,54,194)
types=[];refs=collections.defaultdict(list)
for line in read('logs/内核原始.txt').splitlines():
 if line.startswith('REF\t'):
  _,k,n,m,tt,th=line.split('\t');refs[k].append((n,m,tt,th))
for d in sorted(ds,key=lambda d:d['key']):
 k=d['key'];types+=['',k+'　'+d['status'],'旧：'+old.get(k,'无此键'),'新：'+'　'.join(new.get(k,['无此键']))]
P('logs/内核类型.txt').write_text('旧为 #2451 合入头，新为指定审阅头。Lean 漂亮信息中的省略号是证明项的显示省略。签名相同仍容许定义体改变。\n'+'\n'.join(types)+'\n')
out=['每行依次给出引用者、所属模块、是否在其类型中直接出现、引用者是否 theorem。取项目类型、定义体、归纳体至构造子，不透开不透明定理证明；没有直接命中不等于没有间接见证。']
for k in sorted(new):
 out+=['',k+'（'+str(len(refs[k]))+' 条）']+['\t'.join(row) for row in sorted(refs[k])]
P('logs/内核引用.txt').write_text('\n'.join(out)+'\n')
named=[]
for k in sorted(new):
 a=sorted(n for n,m,intyp,th in refs[k] if intyp=='true' and th=='true' and n.startswith(('Chan.Proofs.','ChanTest.','Chan.Audit.Math.')) and '._' not in n and '.match_' not in n and '.eq_' not in n)
 named += [k+'　'+(str(len(a))+' 项' if a else '无直接具名定理类型命中；见所属结构族'),*['  '+n for n in a]]
P('logs/逐名定理.txt').write_text('只列本键直接出现在项目证明、审计数学或测试区的非私有具名定理类型里的情况。不能由零直接引用推出无见证。\n'+'\n'.join(named)+'\n')
prs=[(2488,'#2475、#2486','fcdc2e0a49','PASS',7447281718,'0 / 0 / 2'),(2512,'#2493、#2500','54a0463dbd','PASS+NOTES',7459503779,'8 / 0 / 0'),(2518,'#2493、#2500','41bbcc2341','PASS+NOTES',7460701224,'35 / 6 / 48'),(2522,'#2474、#2517','ebdc014df8','PASS+NOTES',7461700022,'31 / 0 / 5'),(2528,'#2476、#2515','08415b6bdc','PASS',7463086583,'68 / 0 / 0'),(2537,'#2478、#2484','bc59e74cc4','PASS+NOTES',7465475495,'1 / 1 / 0'),(2540,'#2487、#2539','2c2333b2c2','PASS+NOTES',7466068730,'2 / 0 / 0'),(2569,'#2321 R-7、#2558','779188dc97','PASS',7471324099,'2 / 0 / 0')]
p=[read('scripts/摘要.md'),'''## 证据、方法和历史基线

**已用命令或 Lean 核实**：Git 的固定对象、八次顺序差分、完整 JSON 键值、两个版本的内核类型、现头直接引用、七步、本文另写的 Lean 例。**读源码得出**：各定义在什么条件下承诺什么、裁定与台账的关系、引文归属、若换读法的影响和逐键裁定。历史 PR 的绑定与结论读取其原始评论，没有把历史验收人跑过的检查写成本次运行。**未能核实**：文末逐项列出。下文“未见矛盾”指给定版本的源码和列明的证据，不是对 Lean 一致性的元证明。

[上一次正式验收](https://github.com/Newchanlun/NewChanlun/pull/2451#issuecomment-7432201989) 绑定 `06e305cdcf64fa42abc6e916f07ee5dea053743f`，它和合入头 `525dc7f3ebed4b5e2aadf1629c36eaa824402b84` 的声明锁完整相等。本轮以合入头为旧值，对比指定新头的 JSON 键集合及共有键的值。与[封闸审计原件](https://github.com/Newchanlun/NewChanlun/tree/c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae/pre-research/fm-pre-2296-seal-audit)一致：其日志可逐字对照八次计数、逐名对照五个结构族；它不是 197 键的逐名表。另比对审计头 `2a84466a7c39fa2648c9824e885c6e912e8103cd` 与指定头，整个字典相等，因此两轮差集逐键同值。#2512 新增的四个 fromSeg 临时证明在 #2518 又删掉，不计净删除；同一新增键后续换值也不重复计数。

|改锁 PR|裁定、实施|最后非作者记录的头|过去的判定|该次新增 / 删除 / 变值|
|:---|:---|:---|:---|:---|''']
for n,dec,sh,v,i,c in prs:p.append(f'|[#{n} 正文及历轮记录](logs/票{n}.md)|{dec}|`{sh}`|[{v}](https://github.com/Newchanlun/NewChanlun/pull/{n}#issuecomment-{i})|{c}|')
p+=['','[原票与收窄裁定](logs/票2296.md)；[冻结输入](logs/输入7471485952.md)；[§3.6、§3.7 和八项原文](logs/计划条款.md)；[上轮审计全文](logs/上轮审计.md)；[#2595 的实际差分](logs/2595源码差分.txt)。',read('scripts/families.md'),read('scripts/rubric.md'),'''## 194 个现存键的逐名判定

按职责编组，每个键只计一次。“源码”相对 formal_math/；私有名、消去器、辅助证明的行号是生成它的源声明。地位列是对当前键本身的判定，不把父层风险一律传给生成码。每个键的变化原因和正反见证取本行及该组正文；机器派生项本身没有独立的金融命题。类型与单射、判别、展开等式是这些项自身可核的证明；直接及间接引用不能区分哪次行情真的成立。若换读法，先依冻结输入表区分改定义、只改调用方和只需重编。''']
for g in '甲乙丙丁戊己庚':
 rs=sorted((r for r in rows if r['g']==g),key=lambda r:(r['parent'],r['key']))
 p+=['',f'### {g}组逐键：{len(rs)} 项','','|声明全名|变动与 PR|源码|本键的含义与变化|地位|','|:---|:---|:---|:---|:---|']
 for r in rs:
  k=r['key'];why='、'.join('#'+str(e[0]) for e in r['history']);loc=r['module']+'.lean:'+str(r['line'])
  p.append(f"| `{k}` | {r['status']} {why} | `{loc}` | {r['role']} | {r['result']} {r['notes']} |")
p+=['',read('scripts/收尾.md')]
P('封闸审阅.md').write_text('\n'.join(p))
print('差集、旧、新、直接引用',len(ds),len(old),len(new),sum(map(len,refs.values())))

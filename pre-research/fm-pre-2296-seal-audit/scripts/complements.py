from pathlib import Path
import re, json, yaml
w=Path(__file__).resolve().parents[1];L=w/'logs';f=w/'checkout/formal_math'
ps=[p for p in sorted(f.rglob('*.lean')) if p.relative_to(f).parts[0] not in ('verification','sources')]
(L/'imports.txt').write_text(''.join(p.relative_to(f).as_posix()+'\t'+', '.join(re.findall(r'^(?:public )?import (?:all )?(\S+)',p.read_text(),re.M))+'\n' for p in ps))
r=yaml.safe_load((f/'formalization.yaml').read_text())
ds={1:'已有多规则与 ChanTest 的具体切点见证；不是三个规则一般地互相矛盾。',4:'须在不同合法分解上比较信号，不能用规范塔唯一性代替。',5:'四种基底是四个不同索引类型；基底优劣无通用判据。',6:'主线已改 SegLand；与每种历史划段候选的比较并非全在 Audit。',7:'R-7 的字面否定已入 Audit/Math；未完成的是各参数规则的整组分离而非 R-7。',8:'精确序、取整映射不等于已证旧容差关系的非传递性。',10:'有一类后回试的三分；无本级一类入口应单列，见乙9。',11:'Audit 有 F0/F1 的条件关系；其他命名借用或 U-3 不是同一个对照。',12:'弱安全只对配准对象；无全程交易选择、盈利或二臂普遍分离证明。',13:'有震荡和确认两个谓词，缺据以称整套事件分类已完备的证据。',14:'第三类卖的几何与后续破底需同窗比，填入底背驰标签不算同价流证出。',15:'已参数化趋势与盘整，部分同帧窗口的历史强主张未有两臂证明。',16:'自由布尔能造逻辑分离，不是因果历史与后验延拓同源分离。',17:'ChanTest 有反模型、Hypotheses 有修正版；状态和目标未同步，亦不在指定 Audit/Defs 两处。',18:'有标签优先级和不同窗的见证；首次入枢、整窗及优先次序三项未全参数化。',19:'给定分解可取窗；台账首句仍写规范分解唯一给窗。',20:'两档右端约束有见证，但原存在陈述不能自动改成逐层必背驰。',21:'有两机制相交但互不蕴含的测试；不是在 Audit 归档的全套分离。',22:'完成态与形成中可分别定义，但不等于比较发生在同一时点或完备。',24:'四类规格并存；T1、T2、T3 不是同一结论，活性到终结尚缺实质桥。',25:'属代理和审计线，不能把均线/MACD 的局部实例当作全部主线结论。',26:'带基底标签的级别不等于实际图表周期，仍需登记比较域。',27:'是术语表与实际用法的分离，不宜等一条数值反例替代词表。',28:'候选有限像要给证书，不等于任意历史都能独立给出所有备选。',29:'可换实例不能推出唯一最佳，后者缺评价函数。',30:'属断言治理；存在命名假设不等于全组公理表已登记。',31:'局部比较与 M19b 强假设是不同层，模型参数自由填写不能担保同一行情。',32:'局部规范唯一是带规则条件的定理，不是无条件记数法同构。',37:'Literal 有计数组及窗口区别，未找到相配的 Defs 条件越界规格。',39:'语气和频率需分开登记，不是可由单条价格列分离的数学项。'}
rows=[]
for row in r:
 if row['target_audit_status']==row['audit_status']:continue
 n=int(row['id'].split('-')[1]);rows.append(f"| B-{n} | 空 | {row['target_audit_status']} | {ds[n]} |")
assert len(rows)==len(ds)==30
(L/'30组状态差额.md').write_text('# 实际状态为空、目标为已分离的 30 组\n\n下列是对补登或补证对象的判读，不表示该组完全未实施。原典课行、修订位置与逐组声明名见 46组.md。\n\n|组|实际|目标|不得省掉的限定或差额|\n|:--|:--|:--|:--|\n'+'\n'.join(rows)+'\n')
plan=(L/'master-plan.md').read_text().splitlines()
src=[(i,t) for i,t in enumerate(plan,1) if re.match(r'^\| B-\d+ \|',t) and 69<i<122]
assert len(src)==46
rec=(L/'46组.md').read_text().splitlines()
for j,(i,t) in enumerate(src,1):
 idx=next(k for k,l in enumerate(rec) if l.startswith(f'| B-{j}，'))
 p=t.split('|'); rec[idx]=rec[idx].replace(f'| B-{j}，',f'| B-{j}（计划:{i}，{p[3].strip()}），')
(L/'46组.md').write_text('\n'.join(rec)+'\n')

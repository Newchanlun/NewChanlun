from pathlib import Path as P
import re
p=P('AUDIT.md');s=p.read_text()
s=s.replace('无此前第六步独审结果可沿用。','无此前第六步独审结果可沿用。判例期望取自第四、第五步独审，严格版的旧证明与 #2500 终态取自对应独审，均在相应项标出；本轮量化、编译及反例数据另行生成。票面及历次审计回报留于 logs/issue-body.json、logs/issue.txt。')
s=s.replace('文件亦逐字节相同。','文件亦逐字节相同。').replace('step5/NEW4/ChanExplore/Step5Variants.lean','fm33-pre-2474-step5/NEW4/ChanExplore/Step5Variants.lean')
s=s.replace('原始首笔终点突破口径','原始首笔终点突破口径')
s=s.replace('在 79 上图以旧笔规则解析','在 79 上图以旧笔规则解析')
assert all(s.count(f'\n## R{k} ')==1 for k in range(1,12));assert '待核' not in s and '待填' not in s
for f in ['axioms','arms','ablations','bridge','clock-check','combo-decoupled-all','combo-scan','combined-lock','counter','decoupled-combo','grid-formal_math','grid-research','kernel-formal_math','kernel-research','lemma-bridge','lemma-combo','patched','premises','rebuild']:
 assert P('logs/'+f+'.exit').read_text().strip()=='0',f
assert P('logs/combo.exit').read_text().strip()!='0'
P('logs/checks.log').write_text('退出码汇总（组合旧证明的非零退出即 R10 的原始打回证据）\n'+''.join(f'{f.stem}: {f.read_text().strip()}\n' for f in sorted(P('logs').glob('*.exit'))))
assert s.count('```')%2==0
p.write_text(s.replace('未重跑作者 1 至 11 笔全量','执行命令与证据入口见 REPRO.md；各次编译退出码汇总于 logs/checks.log。未重跑作者 1 至 11 笔全量'))

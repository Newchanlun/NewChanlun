from pathlib import Path
import re
titles='重编与卫生 定义与行为 八项结构性质 与现行的关系 三条候选的关系 上层成核与自动性 第一级及以上 读数 原文 旧教义旁证 主干影响清点 五句结论'.split()
intro='# #2476 第二步非作者独审\n\n首次清点时本目录不存在。前两次中断没有可沿用的结论、脚本、日志或编译物。被审源码与报告位于同级目录 `fm-pre-2476-step2/`；下文的 `Defs`、`Laws`、`Relations`、`Witnesses`、`CrossCheck` 指其中 `formal_math/ChanExplore/CleanSplit2476/` 的对应 Lean 文件。读数均以段数计，切点为右开边界。\n\n'
tab='| 项目 | 结果 | 要点 |\n|:---|:---|:---|\n'; body=''
for i,t in enumerate(titles,1):
 p=Path(f'sections/R{i}.md')
 v,key,detail=p.read_text().strip().split('\n',2) if p.exists() else ('待核',t,'待核。')
 tab+=f'| R{i} | {v} | {key} |\n'
 def sig(m):
  name=m[1]
  for f in Path('formal_math/ChanExplore/CleanSplit2476').glob('*.lean'):
   a=re.search(r'^theorem '+name+r'\b[\s\S]*? :=(?= by|\n)',f.read_text(),re.M)
   if a:return a[0][:-3]
  raise ValueError(name)
 detail=re.sub(r'@@(\w+)',sig,detail)
 body+=f'\n## R{i} {t}\n\n**{v}。**\n\n'+detail.strip()+'\n'
end=Path('sections/边界.txt')
Path('AUDIT.md').write_text(intro+tab+body+'\n## 审计人没有核的\n\n'+(end.read_text() if end.exists() else '待结项。\n')+'\n镜像提交 SHA：'+(Path('sections/回执.txt').read_text().strip() if Path('sections/回执.txt').exists() else '见本次镜像同步回执。')+'\n')

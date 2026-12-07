from pathlib import Path
import json,re
p=Path
gate=p('logs/private-gate.log').read_text()
code=p('logs/private-exit.txt').read_text().strip()
assert code=='0' and gate.rstrip().endswith('FM RESULT GREEN 七步全绿')
steps=re.findall(r'^FM STEP (\d+) (\S+) GREEN ([0-9.]+)s (.*)$',gate,re.M)
assert len(steps)==7
pr=json.loads(p('pr.json').read_text())
closing=json.loads(p('logs/closing.json').read_text())
assert all(pr[k]==v for k,v in closing.items())
assert 'acd29594bf85431ada5fe198b5e261c01bff5556' in p('logs/收尾引用.txt').read_text()
checks=json.loads(p('logs/checks.json').read_text())
assert {c['name'] for c in checks}=={'ci-ok','DevSkim','formal-math-pr'}
assert all(c['head_sha']==pr['headRefOid'] for c in checks)
assert p('logs/probe-exit.txt').read_text().strip()=='0'
with p('核验.md').open('a') as f:
 print('\n| 隔离运行步骤 | 秒 | 实测 |\n|:---|---:|:---|',file=f)
 for i,name,t,data in steps:
  if name=='auditor':data='审计器构建 14 个作业，'+data.split('sha256=')[-1]
  if name=='build':data='3774 个作业，'+data
  print(f'| {i} {name} | {t} | {data} |',file=f)
 print('\n隔离运行七步全绿，总退出码 0。复用本次构建产物另跑 对象.lean，退出码 0：两个全名均通过 Lean 名称检查，固定的真实力度回调在两份分解上均为真，切点 8 一买从假变真。W14 的定理类型也直接输出了同一输入对应 2 段与 1 段。',file=f)
 print('\n## 托管检查及核验边界\n',p('logs/收尾时间.txt').read_text().strip(),' 取现头检查。PR 正文及远端头未变。开工后远端 main 因 #2575 前进至 acd29594bf85431ada5fe198b5e261c01bff5556，仅修改 .github/scripts/s-session-test-weights.tsv 与 .github/workflows/ci.yml。现头不含这次主干更新，本次七步及检查不绑定新基线。\n',sep='',file=f)
 for c in sorted(checks,key=lambda x:x['name']):
  print(f"* {c['name']}：{c['id']}，app.id {c['app_id']}，{c['status']}，{c['conclusion'] or '尚无终态'}。",file=f)
 print('\n未核实事项：首次共享缓存指纹变化的外部原因不明；本轮没有重新进行 170 个全名的全量 #check，也未重复第一轮已核的本地四文件 DevSkim 扫描。参与者模型以委派说明与署名为据。',file=f)

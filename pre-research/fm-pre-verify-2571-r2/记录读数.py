from pathlib import Path
import json,re
w=Path.cwd()
r=(w/'闸门.log').read_text()
rc=(w/'闸门退出码.txt').read_text().strip()
names=('ci-ok','DevSkim','formal-math-pr')
checks=json.loads((w/'检查.json').read_text())
check=lambda c:f"| {c['name']} | {c['id']} | {c['app']} | {c['status']} / {c['conclusion'] or '尚无结论'} |"
end=json.loads((w/'收尾PR.json').read_text())
start=json.loads((w/'PR.json').read_text())
assert end['head']==start['headRefOid'] and end['body']==start['body']
main=(w/'远端主干.txt').read_text().split()[0]
with (w/'核验.md').open('a') as f:
 print('\n## 本头独立七步读数\n',file=f)
 for item in re.findall(r'^FM STEP .+$',r,re.M):
  item=item.split(' binary=')[0]
  print('*',item,file=f)
 print('\nLake 构建任务数：',re.search(r'Build completed successfully \((\d+) jobs\)\.(?=\nFM STEP 6)',r)[1],'。总退出码：',rc,'。',sep='',file=f)
 print('\n## 收尾远端检查\n',file=f)
 print((w/'检查时间.txt').read_text().strip(),'读取指定 head_sha 上的 check-run。PR 头和正文均未变化。远端 main 为',main,'。\n',file=f)
 print('| 检查 | check-run ID | app.id | 状态 |\n|:---|:---|:---|:---|',file=f)
 for n in names:
  matches=[c for c in checks if c['head']==end['head'] and c['name']==n]
  if not matches: print('|',n,'| 缺失 | | |',file=f)
  for c in matches:print(check(c),file=f)
 print('\n## 未核实事项\n\n未测逐模块内存峰值、L > 80 的步数分布与最坏步数紧性。公理依赖与仓外逐声明对账复用第一轮，不计作本轮新实测。共享缓存指纹变化的具体成因未确定。',file=f)

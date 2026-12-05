from pathlib import Path
import re
report=Path('evidence/REPORT.md').read_text().splitlines()
raw=Path('refs/038-第38课.md').read_text().splitlines()
for i,s in enumerate(report):
 m=re.match(r'^- \*\*`038-第38课.md:(\d+)`',s)
 if not m:continue
 n=int(m[1]); q=report[i+1].strip().removeprefix('> ')
 assert q in raw[n-1] and n<44 and not re.search(r'[（(](?:娇注|注)[：:]|^注：',raw[n-1])
 print(f'{n} 正文连续逐字一致；非行首注，所引片段无行内注')
 if n==22:
  q2=report[i+2].split('三字：')[1][:-1];assert q2 in raw[n-1];print('22 括号异文另列，不据其判作者归属')
assert '↑正文' in raw[43] and raw[299] in report[next(i for i,x in enumerate(report) if x.startswith('  - `038-第38课.md:300`'))]
print('44 为界，300 为答疑原行')

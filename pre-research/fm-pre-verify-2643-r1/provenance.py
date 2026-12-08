from pathlib import Path
import re,subprocess as sp
s=Path('body.md').read_text()
m='../pre-research-mirror-git'
def show(ref,f):
 return sp.check_output(['git','-C',m,'show',ref+':'+f]).decode()
for d,c in re.findall(r'`(pre-research/[^\x60]+?)/`（提交 `([0-9a-f]{40})`）',s)+[('pre-research/fm-pre-w4-docprecheck-b1b','211526d6145e771e0308fe2a6a89ebdddef93540')]:
 f=d+'/REPORT.md'
 a=show(c,f)
 print(c,d,a.splitlines()[0])
 for line in a.splitlines():
  if ('须改' in line and ('0' in line or '零' in line)) or '17 处' in line:
   print(line[:280]);break
for d in ['fm-pre-w4-l1-supp-20-40a','fm-pre-w4-l1-fm30-delay','fm-pre-w4-l1-fm30-settled']:
 a=show('HEAD','pre-research/'+d+'/REPORT.md')
 print(d)
 for l in a.splitlines():
  if '轮' in l or ('证出' in l and '条' in l):print(l[:200])

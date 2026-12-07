from pathlib import Path
import re,sys
s=Path('PublicChecks.lean').read_text().split('-- #'+sys.argv[1]+'\n')[1].split('-- #')[0]
for name in re.findall(r'#check @(\S+)',s):
    base,_,short=name.rpartition('.')
    p=Path('formal_math')/(base.replace('.','/')+'.lean')
    if not p.is_file(): continue
    data=p.read_text()
    m=re.search(r'^(?:theorem|def|abbrev) '+re.escape(short)+r'\s[\s\S]*? :=',data,re.M)
    if m: print('第'+str(data[:m.start()].count('\n')+1)+'行', ' '.join(m[0][:-3].split()))

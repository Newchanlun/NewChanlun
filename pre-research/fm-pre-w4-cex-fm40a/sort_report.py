from ledger import *
p=D/'REPORT.md'
head,table=p.read_text().split('|:---|:---|:---|:---|:---|\n',1)
rows=table.strip().splitlines()
byname={re.match(r'^\| `(\w+)`',r)[1]:r for r in rows}
assert len(rows)==len(byname)==62 and set(byname)==set(names)
p.write_text(head+'|:---|:---|:---|:---|:---|\n'+'\n'.join(byname[n] for n in names)+'\n')


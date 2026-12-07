import json,subprocess,sys
from pathlib import Path
names=json.loads(Path('probes.json').read_text())
rows=json.loads(Path('rows.json').read_text())
assert len(rows)==len(names)==27
expected=(list(map(int,sys.argv[1:])) or list(range(1,28)))
proc=subprocess.Popen(['orb','bash','lean-orb.sh','--run','../../Enum.lean',*sys.argv[1:]],stdout=subprocess.PIPE,text=True)
with open('enum.log','a',buffering=1) as log,open('REPORT.md','a',buffering=1) as report:
    used=0
    for line in proc.stdout:
        log.write(line)
        print(line,end='',flush=True)
        row=line.strip().split()
        if not(len(row)==4 and all(v.isdigit() for v in row)):continue
        idx,n,pre,bad=map(int,row)
        assert idx==expected[used] and n and pre
        used+=1
        name=list(names)[idx-1]
        bound,note=rows[idx-1]
        tac='、'.join(names[name]) or '六项均未证完'
        assert not bad, (idx,n,pre,bad)
        report.write(f'| `{name}` | 无反例；{bound}；{n:,} 组，其中 {pre:,} 组前提成立 | {tac} | 可冻结 | {note} |\n')
    status=proc.wait()
assert status==0 and used==len(expected),(status,used)

from pathlib import Path
import subprocess, re, sys, bisect, collections
d=Path(__file__).resolve().parent
report=d/'REPORT.md'
names=re.findall(r'(?m)^theorem (\S+)',(d/'Fm12Stmts.lean').read_text())
notes=(d/'notes.txt').read_text().strip().splitlines()
assert len(names)==len(notes)==51
probe=collections.defaultdict(list)
for tac in ['rfl','decide','simp','omega','grind','aesop']:
    file=d/f'Probe_{tac}.lean'
    starts=[i for i,l in enumerate(file.read_text().splitlines(),1) if l.startswith('example ')]
    assert len(starts)==51
    log=(d/f'logs/Probe_{tac}.log').read_text()
    errors=[int(x) for x in re.findall(r'(?m)^.*?\.lean:(\d+):\d+: error(?:\([^)]*\))?:',log)]
    assert all(x>=starts[0] for x in errors)
    failed={bisect.bisect_right(starts,e) for e in errors}
    for i in range(1,52):
        if i not in failed: probe[i].append(tac)
enum=(d/'Enumerate.lean').read_text()
parts=re.split(r'(?m)(?=^def test\d+ )',enum)
assert len(parts)==52
for i in range(1,52):
    if f'| `{names[i-1]}` |' in report.read_text(): continue
    f=d/'build'/f'Enum{i:02}.lean'
    f.write_text(parts[0]+parts[i])
    p=subprocess.run(['orb','bash',str(d/'lean_task.sh'),str(f.relative_to(d))],cwd=d,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (d/f'logs/enum-{i:02}.log').write_text(p.stdout)
    if p.returncode: sys.exit(f'第 {i} 条精化失败：{p.stdout[:2400]}')
    values=[int(x) for line in p.stdout.splitlines() if line.startswith('(') for x in re.findall(r'\d+',line)]
    assert len(values)==16,(i,p.stdout)
    count=sum(values[::2]);bad=sum(values[1::2])
    assert count>0 and bad==0,(i,values)
    note=notes[i-1]
    b='k=1…4，双序'
    if i in [22,23,24,27,28,29,30,31,32,33,34,35,49,50]: b+='，表长 0…3'
    if i==45:b+='，全嵌入'
    if i>=47:b+='，全单调自映射'
    row=f'| `{names[i-1]}` | 无反例；{b}；{count:,} | '+('、'.join(probe[i]) or '都不行')+f' | 可冻结 | {note} |\n'
    with report.open('a') as f: f.write(row)
    print(i,names[i-1],count,flush=True)


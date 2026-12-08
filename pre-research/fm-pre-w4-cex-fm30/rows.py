from pathlib import Path
import json,re,subprocess,sys,os
rows=json.loads(Path('probes.json').read_text())
bounds='R R B A R R R R R R R R×C R×C R R R A S×C S×C P P P×C T B M² R L'.split()
notes=[
'项 1；输入 [0,0]、[1,1] 的输出有相邻项，不靠空列成立。',
'项 1；[0,0] 到 [1,1] 严格上升，倒序严格下降。',
'项 1；相等区间含而不严格，两个不同单价可严格而不含。',
'项 2；任取 [1,2]，低高下标都为 0。',
'项 2；[0,0]、[1,1] 满足前提且生成两个独立来源。',
'项 2；第一次可真合并，第二次方向任取，只比较值域。',
'项 2；不同单价保长，相等单价会缩短，两侧都取到。',
'项 3；空输入和单根分别检验等价式的两种真值组合。',
'项 3；相等两根使不等式严格，不相含两根取等号。',
'项 3；两根相等时输出只有一项，该项 rawCount 为 2。',
'项 3；两个不同单价产生相接跨度，不靠单项成链。',
'项 3；取 [1,2] 及其 singleton 0，head? 前提成立。',
'项 3；取 [1,2] 及其 singleton 0，getLast? 前提成立。',
'项 7；向上合并 [0,3]、[1,2] 后低价来自第 1 根。',
'项 7；同一合并的高价来自第 0 根，低高来源可分开。',
'项 7 的较弱推论；低、高各自寻找跨度内见证，不要求同根。',
'项 5；空前缀追加 [1,2] 确立递推起点。',
'项 5；xs=[[0,3]]、a=其 singleton 0、b=[1,2]，两前提成立。',
'项 5；xs=[[0,0]]、a=其 singleton 0、b=[1,1]，两前提成立。',
'项 5；三个逐升单价后再追加，受保护前缀可有两项。',
'项 5；追加包含时长度不变，不含时增加。',
'项 5；xs=[[0,3]]，a=其 singleton 0，追加 [1,2] 后同位置跨度向右长。',
'补充项；首对 [0,0]、[1,1] 满足前提，含首对可见判例反向对照。',
'项 4；包含与非包含两类区间均经两种严格嵌入检验。',
'项 4；比较整个结构，两个来源可倒置或重叠，两极值下标可乱填。',
'项 4；比较整个合并列表，不仅检查价格。',
'项 4；扰动来源与极值字段，包含和非包含两侧都可取到。']
tacs=['rfl','decide','simp','omega','grind','aesop']
errs={}
for t in tacs:
    log=Path('probe_'+t+'.log').read_text()
    assert 'unknown tactic' not in log.lower() and 'maximum number of errors' not in log.lower()
    loc=[int(x) for x in re.findall(r'Probe_'+t+r'\.lean:(\d+):\d+: error:',log)]
    assert all(any(s<=i<=e for _,_,s,e in rows) for i in loc)
    errs[t]=loc
for i,name,start,end in rows:
    with open('enum.log','a') as out:
        run=subprocess.run(['orb','bash',str(Path('one.sh').resolve()),str(i)],capture_output=True,text=True)
        out.write(run.stdout+run.stderr)
    if run.returncode: raise SystemExit(run.stdout+run.stderr)
    vals=[[int(t) for t in l.split()] for l in run.stdout.splitlines() if re.fullmatch(r'\d+ \d+ \d+ \d+',l)]
    assert len(vals)==2 and [v[1] for v in vals]==[4,3] and all(v[0]==i for v in vals),run.stdout
    total=sum(v[2] for v in vals);live=sum(v[3] for v in vals)
    assert 0<live<=total
    tactics='、'.join(t for t in tacs if not any(start<=l<=end for l in errs[t])) or '都不行'
    decision='可冻结'
    with open('REPORT.md','a') as out:
        out.write(f'| `{name}` | 无反例；{bounds[i-1]}，{total:,} 组'+(f'，前提命中 {live:,}' if live<total else '')+f' | {tactics} | {decision} | {notes[i-1]} |\n')
    print(i,name,total,live,tactics,flush=True)

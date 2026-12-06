from pathlib import Path
import re
from itertools import groupby
rows=[s.split('|') for s in Path('logs/rows.log').read_text().splitlines()]
lookup={(r[0],r[1]):r for r in rows}
rr=['一同','一九','一无','二同','二九','二无']
def cells(s):
    return [] if not s else [v.split(':') for v in s.split(',')]
def edge(s):
    return ', '.join(f'[{a},{b}):{k}' for a,b,k in cells(s)) or '[]'
def seg(s):
    return ', '.join(f'[{a},{b}]{k}' for a,b,k in cells(s)) or '[]'
def fmtcore(s):
    return '；'.join(f'{i}:[{a},{b}]' for i,a,b in cells(s)) or '无'
def table(title,head,items):
    return '\n'.join(['# '+title,'','|'+ '|'.join(head)+'|','|'+':--|'*len(head)]+['|'+'|'.join(r)+'|' for r in items])+'\n'
full=[]; tags=[]
for w, grouped in groupby(rows,key=lambda r:r[0]):
    for r in grouped:
        if r[1]=='主':continue
        full.append([w,r[1],r[2],edge(r[3]),seg(r[4]),'/'.join(r[5:8]),fmtcore(r[11]),edge(r[8]),r[9] or '无',r[10] or '无'])
        tags.append([w,r[1]]+[fmtcore(s) for s in r[11:]])
Path('evidence/六规则逐格数值.md').write_text(table('六规则逐格数值（从零起算的窗口起点）',['见证','规则','层深','底层完整行走','上层段','交替/共端/无逆向','甲式全部窗口','第二行','底层确认','第二行确认'],full))
Path('evidence/四式全窗口.md').write_text(table('四式全窗口（起点:闭核；无即无任何合格三窗）',['见证','规则','甲','乙','丙','丁'],tags))
rep=Path('../fm-pre-2493-units/REPORT.md').read_text().split('### 4.1 C.1')[1].split('### 4.4')[0]
def matchrules(s):
    if '三条规则' in s:return rr[:3] if '设计一' in s else rr[3:]
    return [('一' if n=='1' else '二')+{'SameLevel0':'同','Carry':'九','NoCap':'无'}[code] for n,code in re.findall(r'd([12])(SameLevel0|Carry|NoCap)',s)]
def parseedge(s):return [tuple(v) for v in re.findall(r'\[(\d+),(\d+)\):([LC])',s)]
def parseseg(s):return [tuple(v) for v in re.findall(r'\[(\d+),(\d+)\]([↑↓])',s)]
count=0; main=0
for line in rep.splitlines():
    if not line.startswith('|'):continue
    row=[x.replace('`','').replace('**','').strip() for x in line.strip('|').split('|')]
    if len(row)!=7 or row[2] in ['层深'] or row[0].startswith('---'):continue
    if row[0]:w=row[0].split('<br>')[0]
    if '主干' in row[1]:
        arr=re.findall(r'\[([0-9,]*)\]',row[3])
        assert arr==lookup[w,'主'][2:],(w,arr);main+=1;continue
    names=matchrules(row[1]);assert names,row
    for n in names:
        r=lookup[w,n]
        assert row[2]==r[2] and parseedge(row[3])==list(map(tuple,cells(r[3]))),(w,n,'切点')
        assert parseseg(row[4])==list(map(tuple,cells(r[4]))),(w,n,'粗段')
        cs=re.findall(r'\[(\d+),(\d+)\]',row[5])
        if cs: assert cs[:1]==[tuple(cells(r[11])[0][1:])],(w,n,'核')
        else: assert not r[11],(w,n,'无核')
        assert parseedge(row[5])==list(map(tuple,cells(r[8]))),(w,n,'升层')
        flags=[{'T':'true','F':'false'}[v] for v in re.findall('[TF]',row[6])]
        if flags: assert flags==r[5:8],(w,n,'形状')
        else: assert row[6]=='参照' and r[2]=='0'
        count+=1
print(f'三张表：主干三规则切点对照 {main} 行；双类规则展开后核对 {count} 行，结构化数值一致。')

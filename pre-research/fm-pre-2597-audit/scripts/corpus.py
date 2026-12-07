from pathlib import Path
import re
D=Path('checkout/docs/chanlun/text/blog')
R=Path('checkout/pre-research/fm-pre-2597-second')
pat=r'(第二[个類类]?(?:的)?[买卖賣買]|二[买卖]|[2２][买卖]|二[、三]{1,3}类|一[、二]{1,3}类|第一、二、三|第二、三|一[、，]二|二[、，]三|小(?:级别)?转大(?:级别)?|小背驰.大转折)'
fs=sorted(D.glob('[0-9][0-9][0-9]*.md'))
with open('logs/正文检索.txt','w') as out:
 for f in fs:
    lines=f.read_text().splitlines()
    for i,s in enumerate(lines,1):
        if '↑正文' in s: break
        if re.search(pat,s) and not re.match(r'^\s*[（(](?:娇|注|编者)',s):
            print(f.name[:3]+':'+str(i),s,file=out)
refs=set()
for p in [R/'REPORT.md',*R.rglob('*.lean')]:
    for m in re.finditer(r'(?<!\d)(\d{3}):(\d+)(?:\s*[-至]\s*(\d+))?',p.read_text()):
        l,a,b=m.groups(); refs.add((l,int(a),int(b or a)))
for l,a,b in [('101',22,42),('043',14,14),('044',52,54),('056',50,58),('054',18,26),('072',40,46),('060',48,52),('021',38,48),('057',36,40)]: refs.add((l,a,b))
for l,ns in {'016':[62], '021':[38], '025':[38], '027':[16,18,20,66,68],
             '041':[30], '044':[24,26,30], '049':[34,46], '053':[18,26,32],
             '056':[48], '060':[54,58], '072':[48,52], '079':[98,112,116],
             '082':[20], '086':[70], '088':[30,32], '090':[20,22,26,30],
             '099':[18,20,24], '101':[18], '107':[66]}.items():
    for i in ns:refs.add((l,i,i))
with open('logs/引句原行.txt','w') as out:
 for l in sorted({r[0] for r in refs}):
    f=next(D.glob(l+'-*.md')); lines=f.read_text().splitlines()
    print(l,'分界',next((i for i,s in enumerate(lines,1) if '↑正文' in s),None),file=out)
    for i in sorted({i for ll,a,b in refs if ll==l for i in range(a,b+1)}):
        if i<=len(lines) and lines[i-1]:print(f'{l}:{i} {lines[i-1]}',file=out)
print('课文件',len(fs))

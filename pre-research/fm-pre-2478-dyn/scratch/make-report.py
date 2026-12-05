from pathlib import Path
import re
w=Path('.')
s=(w/'scratch/report.in').read_text()
mods=[w/'ChanExplore'/('B17'+n+'.lean') for n in ['Cross','Market','Models','Suffix']]
proofs=[]
full=[]
for p in mods:
    text=p.read_text()
    found=[]
    for m in re.finditer(r'^theorem (\w+)',text,re.M):
        start=m.start()
        post=text[start:]
        end=re.search(r' :=(?: by\b|\n  fun\b)',post)
        assert end, m.group(1)
        header=post[:end.start()]
        found.append(header)
        full.append(header)
    proofs.append(f'### [{p.name}]({p.as_posix()})\n\n```lean\n'+'\n\n'.join(found)+'\n```')
assert len(full)==27
s=s.replace('@@STATEMENTS@@','\n\n'.join(proofs)).replace('@@ABBREVS@@',mods[0].read_text().split('abbrev Test',1)[1].split('/--',1)[0].rstrip())
s=s.replace('```lean\n := Chan.Defs.Path.History','```lean\nabbrev Test := Chan.Defs.Path.History')
orig='\n'.join((w/'sources/Dynamics.lean').read_text().splitlines()[100:114]); s=s.replace('@@ORIGINAL@@',orig)
quotes={
'Q29_16':('029',16,None),
'Q29_30':('029',30,'该背驰段出现第一类买点发生反弹，显然，该反弹一定触及最后一个中枢的DD=min(dn)，也就是围绕该中枢震荡的最低点'),
'Q29_38':('029',38,'当反弹至少要重新触及最后一个中枢，这样，将发生转折，也就是出现盘整与上涨两种情况'),
'Q29_52':('029',52,'是否重新回抽最后一个中枢里，如果不能，那第一种情况的可能就很大了'),
'Q98':('098',16,None),
'Q24_46':('024',46,'一旦出现背驰，其回跌，一定至少重新回到B 段的中枢里'),
'Q24_44':('024',44,'其后的次级别回跌并不重新回到前面的中枢里'),
'Q17':('017',60,'对于下跌的走势来说，一旦完成，只能转化为上涨与盘整'),
'Q33_34':('033',34,'这就如同向天上抛球，力度大的如果还抛不高，那怎么能算力度大？'),
'Q33_a':('033',26,'对a+A+b+B+c，背驰的大概意思就是c段的力度比b的小了。'),
'Q33_b':('033',26,'对于' if False else '对无论向上或向下离开的，都有相同的回拉作用')}
for key,(num,ln,quote) in quotes.items():
    lines=next((w/'sources').glob(num+'-*.md')).read_text().splitlines()
    a=lines[ln-1]
    assert ln < next(i for i,l in enumerate(lines,1) if '↑正文' in l)
    assert '缠中说禅' in lines[11] and not re.search(r'[(（][^）)]{0,3}注[:：]',a)
    assert quote is None or quote in a, (key,quote,a)
    s=s.replace('@@'+key+'@@',quote or a)
assert '@@' not in s and '\u2014' not in s
assert orig in s and all(h in s for h in full) and 'abbrev Test :=' in s
(w/'REPORT.md').write_text(s)

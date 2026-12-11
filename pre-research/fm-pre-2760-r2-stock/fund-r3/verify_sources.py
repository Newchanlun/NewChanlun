"""按指定 Git 语料版本，重算 Unicode 原文区间与准入表等级。只读指定仓。"""
from pathlib import Path
from subprocess import check_output
import json
import sys
from fractions import Fraction as Q

repo=Path(sys.argv[1]).resolve()
rev='3e405c318cab255d489c39f8c11a07b8232dd5b7'
def git(*args): return check_output(['git','-c','core.quotepath=false','-C',str(repo),*args],text=True)
def show(path): return git('show',rev+':'+path)
base='docs/chanlun/text/blog/'
files=git('ls-tree','-r','--name-only',rev,base).splitlines()
lessons={Path(p).name[:3]:p for p in files if Path(p).name[:3].isdigit() and p.endswith('.md')}
# 000 + 001..108；标题索引不计。
assert len(lessons)==109
groups = {}
for tier,fn in [('T1','admit/candidate/tier1_candidate'),('增补','admit-supplement/candidate/supplement_candidate')]:
    for row in map(json.loads,show('formal_math/sources/'+fn+'.jsonl').splitlines()):
        groups[tier,row['lesson'],row['line']]=row['author_spans']
quotes=[
 ('000',24,'利用一切值得利用的波动把持有成本往0甚至负数干下去的机会','T1'),
 ('031',22,'如何把一个小级别的持有逐步转化为大级别的持有，又如何退出','增补'),
 ('031',24,'当成本为0以前，要把成本变为0；当成本变成0以后，就要挣股票','T1'),
 ('031',24,'直到股票见到历史性大顶，也就是至少出现月线以上的卖点','T1'),
 ('031',26,'但每次短差，一定不能增加股票的数量，这样，成本才可能真的降下来','增补'),
 ('031',26,'这股票该买多少，该占总体资金多少，一开始就应该研究好，投入以后就不能再增加。','增补'),
 ('031',28,'把成本降为0。这样，原来投入的资金就全部收回来了。','增补'),
 ('031',28,'也就是利用每一个短差，上面抛了以后，都全部回补','增补'),
 ('031',30,'而资金，就可以不断增加参与的股票种类','增补'),
 ('031',169,'成本为0前，只补进相同的数量，仓位不增加。成本为0后，抛出后，跌回来，就把抛出的钱，全补进去','二级'),
 ('035',30,'T+1的情况下，按1分钟以下级别的操作，就面临着不能顺利兑现的风险','增补'),
 ('035',30,'不足以让交易成本、交易误差等相对买卖点间波幅足够小','增补'),
 ('040',20,'每一重都对应着一定的资金与筹码','二级'),
 ('040',22,'而每一层次的操作都是独立又在一个整体的操作中','增补'),
 ('048',18,'无风险是可以创造出来的，0成本就是绝对的无风险。','T1'),
 ('048',20,'因此，在一个大牛市中，筹码的积累甚至更重要。','二级'),
 ('026',32,'唯一的可能，就是你拥有一个负价格的凭证','二级'),
 ('049',50,'但如果从最严格的机械化操作意义上说，那么只有围绕操作级别中枢震荡的差价才是最安全的，因为肯定能做出来，而且绝对不会丢失筹码。','T1'),
 ('049',52,'注意，前提是中枢震荡依旧，一旦出现第三类卖点，就不能回补了，用中枢震荡力度判断的方法，完全可以避开其后可能出现第三类卖点的震荡。','增补'),
 ('049',64,'还有，在中枢震荡中，本质上是应该全仓操作的，也就是在中枢上方全部抛出筹码，在下方如数接回','二级'),
 ('049',64,'但这有一个风险，就是中枢震荡后，不一定就能出现第三类买点，可以直接出现第三类卖点就下跌，这在理论与实际中都是完全允许的。','T1'),
 ('049',64,'如果完全按照以上缠中说禅操作模式，就不存在这个问题了。','二级'),
 ('049',66,'宁愿抛错了，也要严格按方法来','T1'),
 ('020',60,'其低点不跌破ZG，则构成第三类买点','T1'),
 ('054',24,'由于d1=g2，那么d2g2这段就属于[d1,g1]中枢的震荡。','T1'),
]
print('# 原典逐字核对\n\n版本 `'+rev+'`；109 篇，区间为原行 Unicode 零起点右开。等级取 author_spans。\n')
print('|位置|作者、等级及区间|原话|\n|---|---|---|')
for lesson,n,s,expect in quotes:
    ls=show(lessons[lesson]).splitlines()
    line=ls[n-1]
    i=line.index(s); j=i+len(s)
    tier=next((t for t in ('T1','增补') if any(a<=i and j<=b for a,b in groups.get((t,lesson,n),[]))),'二级')
    assert tier==expect,(lesson,n,tier,expect)
    boundary=(28 if lesson=="000" else next(k for k,l in enumerate(ls,1) if "↑正文" in l))
    if n<boundary: who='作者正文'
    else:
        assert (lesson,n)==('031',169) and line.startswith('==') and '[匿名]' in ls[166]
        who='作者答疑，非同课167网友问句'
    assert not line.startswith(('（注：','(娇注：')) and '娇注' not in s
    if (lesson,n)==('049',52): assert j<=64 or i>=88
    print(f'|{lesson}:{n}|{who}·{tier} [{i},{j})|{s}|')
assert Q(1005,1020)==Q(67,68) and Q(1014,1020)==Q(169,170)
assert [min(150,c//10//100*100) for c in (1650,2050)]==[100,150]
assert [min(150,c//10)//100*100 for c in (1650,2050)]==[100,100]
assert 100*2*(Q(19,2)-9)/9 + 100*Q(1,2)*(Q(19,2)-Q(21,2))/Q(21,2)==Q(400,63)
assert 99*Q('11.6')-1120+Q('6.12')+5==Q('39.52')
print('\n独立有理数复算：两组成本比、两种整手算法、两回合差 400/63、99 股成本增量 39.52 均符合正文。')

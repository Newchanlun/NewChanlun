from pathlib import Path
import re,collections,sys,itertools
here=Path(__file__).resolve().parent
subject=here.parent/'fm-pre-splitnine'
def combine(src,header,out):
    lines=(here/src).read_text().splitlines()
    assert lines[-1]=='COMPLETE 60'
    data={i:{} for i in range(9,13)}
    for line in lines:
        if not line.startswith('ROW '): continue
        m=re.fullmatch(r'ROW 4 (\d+) (\d+) (\d+) (\d+) #\[([\d, ]+)\]',line)
        a,b,d,n=map(int,m.groups()[:4]);vals=list(map(int,m.group(5).split(',')))
        assert len(vals)==len(header.split()) and (a,b,d) not in data[n]
        data[n][a,b,d]=vals
    universe={(a,b,c) for a,b,c in itertools.product(range(5),repeat=3) if a<b>c or a>b<c}
    assert all(set(v)==universe for v in data.values())
    tab={k:list(map(sum,zip(*v.values()))) for k,v in data.items()}
    (here/out).write_text('n '+header+'\n'+''.join(f'{k} '+ ' '.join(map(str,v))+'\n' for k,v in tab.items()))
    return tab
dh='N C0 C1 C2plus S0 S1 S2plus Cseed Sseed Sonly Conly extraBad collapseDiff expandDiff C_L1row S_L1row L1diff legalUnfiltered unseeded notLast prefixFacts localFail canonLost tiesOrAscendFail'
d=combine('direct-shards.log',dh,'direct.log')
s=combine('state-shards.log','N freshUnseeded midUnseeded lastUnseeded','state.log')
if len(sys.argv)>1:
    c=combine('confirm-shards.log','N prefixFacts missedFacts badPreferenceOrIllegal currentFacts','confirm.log')
    assert all(c[n][0]==r[0] for n,r in d.items())
else:c={}
auth=(subject/'ENUM_S3_S4.log').read_text()
buckets=re.split(r'^=== vmax=0\.\.(\d+) len=(\d+) ===\n',auth,flags=re.M)[1:]
gold={(int(v),int(n)):b for v,n,b in zip(buckets[::3],buckets[1::3],buckets[2::3])}
D={};comments=[]
for v in (4,5):
    lines=(here/f'finite{v}.log').read_text().splitlines()
    for line in lines[1:]:
        z=dict(zip(lines[0].split(),map(int,line.split()),strict=True));n=z['n'];assert v==z['v']
        b=gold[v,n]; depth=re.search(r'^\[S3 depth\] (.+)$',b,re.M).group(1)
        seeds=re.search(r'^\[S3 L1 center\] (.+)$',b,re.M).group(1)
        cuts=re.search(r'^\[S3 collapse\] (.+)$',b,re.M).group(1)
        reg=re.search(r'^\[S4 split vs regroup\] (.+)$',b,re.M).group(1)
        def vals(r,s): return list(map(int,re.search(r,s).groups()))
        assert z['N']==int(re.search(r'^total=(\d+)$',b,re.M).group(1))
        for k,p in [('C','carry'),('S','split')]:
            assert [z[k+str(i)] for i in (0,1,2)]+[0]==vals(p+r': d0=(\d+) d1=(\d+) d2=(\d+) d3\+=(\d+)',depth)
        assert [z['Cseed'],z['Sseed'],z['Sonly'],z['extraBad'],z['Conly'],z['badThird']]==vals(r'carry: any=(\d+) .*?split: any=(\d+) .*?extra_split=(\d+) \(lastUnseeded=(\d+)\) \| extra_carry=(\d+) \| all_split_lastUnseeded=(\d+)',seeds)
        assert [z['collapseDiff']]==vals(r'l0_collapse_diff=(\d+)',cuts)
        assert [z['regDiff']]==vals(r' diff=(\d+)',reg)
        if v==4 and n<=12:
            dd=dict(zip(dh.split(),d[n]));keys='N C0 C1 S0 S1 Cseed Sseed Sonly Conly extraBad collapseDiff C_L1row S_L1row L1diff'.split()
            assert all(dd[k]==z[k] for k in keys)
            assert dd['C2plus']==z['C2'] and dd['S2plus']==z['S2'] and s[n][0]==dd['N']
        D[v,n]=z
        comments.append(f"{v} {n} {z['N']} {z['Sonly']} {z['extraBad']} {100*z['extraBad']/z['Sonly']:.6f}% {z['regDiff']} {z['XOR']} {z['noGateDiff']}")
assert len(D)==9
(here/'comparison.log').write_text('v n chains extraL1Chains thirdUnseededAmongExtra percent regroupDifferent chainwiseXOR counterfactualDifferent\n'+'\n'.join(comments)+'\nAUTHOR_ENUM_MATCH: all nine buckets; DIRECT_LEAN_MATCH: all four requested buckets\n')
a=(here/'AXIOMS.log').read_text()
pub=[l.split()[-1] for l in (here/'PUBLIC.log').read_text().splitlines()]
v=re.findall(r"'ChanExplore\.SplitNine\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",a)
assert set(pub)=={name for name,_ in v} and len(v)==len(pub)==28
allowed={'propext','Quot.sound','Classical.choice'}
cnt=collections.Counter()
for _,ax in v:
    aset={tok.strip() for tok in ax.split(',')};assert aset<=allowed;cnt[','.join(sorted(aset))]+=1
raw=(subject/'samples_splitnine.txt').read_text().splitlines()
stat=[f'axioms: 28/28 allowed; {dict(cnt)}',f'authors sample records: {len(raw)}; distinct input prices: {len(set(l.split(" | ")[0] for l in raw))}']
for mode in ['default','wfail']:
    a=(here/f'BUILD.{mode}.log').read_text()
    w=len(re.findall(r'(?im)\bwarning:',a))
    assert 'Build completed successfully (3652 jobs).' in a
    stat.append(f'build {mode}: 3652 jobs, warning diagnostics={w}')
(here/'quality.log').write_text('\n'.join(stat)+'\n')
print('ok',len(d),len(s),len(c),len(D),len(v))

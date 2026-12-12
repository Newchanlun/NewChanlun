"""校验来源、完整性、规则读数及双栏归属。不读取候选执行器、行情输出或预跑日志。"""
from pathlib import Path
from hashlib import sha256
from runpy import run_path
import json,re,subprocess
from functools import cache
from collections import Counter
root=Path(__file__).resolve().parent
def rows(txt): return [json.loads(l) for l in txt.splitlines()]
def git(*args): return subprocess.check_output(['git',*args]).decode()
def read(name): return (root/name).read_text()
bd=json.loads(read('previous-inputs.json'))
rev=bd['main'].removeprefix('git:commit:')
assert re.fullmatch('[0-9a-f]{40}',rev) and bd['main']=='git:commit:'+rev
def get(p): return git('show',rev+':'+p)
for p,oid in bd['paths'].items():
    obj=rev+':'+p
    assert 'git:'+git('cat-file','-t',obj).strip()+':'+git('rev-parse',obj).strip()==oid,p
fm='formal_math/sources/cases/fm60a/'
cases = {r['case_id']:r for r in rows(get(fm+'author-statements/kernel-cases.jsonl'))}
mkt = {r['case_id']:r for r in rows(get(fm+'market/cases-digitized.jsonl'))}
allSt={(c['case_id'],s['statement_id']):s for c in cases.values() for s in c['author_statements']}
paths=git('ls-tree','-rz','--name-only',rev,'docs/chanlun/text/blog').split('\0')
blogs={Path(p).name[:3]:p for p in paths if re.search(r'/\d{3}-[^/]+\.md$',p)}
assert len(blogs)==109
@cache
def lines(les): return get(blogs[les]).splitlines()
keys=('lesson','line','char_span','quote','zone','speaker','tier')
def checkrefs(actual,expected):
    assert len(actual)==len(expected)
    for a,c in zip(actual,expected):
        assert all(a[k]==c[k] for k in keys)
        line=lines(a['lesson'])[a['line']-1]
        i,j=a['char_span'];assert 0<=i<j<=len(line) and line[i:j]==a['quote']
        if a['speaker']=='作者':
            assert not re.search(r'[（(](?:娇|编者)?注[：:]',a['quote']),a
            if a['zone']=='正文': assert a['line'] < next((n for n,l in enumerate(lines(a['lesson']),1) if '↑正文' in l),10**8)
entries=rows(read('expect.jsonl')); coverage=rows(read('statement-coverage.jsonl')); metric=json.loads(read('measure-contract.json'))
E={e['entry_id']:e for e in entries}
assert set(E)=={'S0','S1','S2','S3','E01b'}|{f'E{i:02}' for i in range(1,10)}|{f'D{i:02}' for i in range(1,13)}
assert len(entries)==len(E)==26
for c in coverage:
    key=(c['case_id'],c['statement_id']);s=allSt[key];source=cases[key[0]]
    checkrefs(c['source_refs'],[source['cites'][r['cite']] for r in s['refs']])
    assert c['source_tier']==s['evidence_tier'] and c['effective_tier']==s['effective_tier_with_dependencies']
    for a,r in zip(c['source_refs'],s['refs']):
        assert a['speaker']=='作者' and a['literal']==r['literal'] and r['literal'] in a['quote']
    assert c['destination'] in set(E)|{None}
assert Counter((c['case_id'],c['statement_id']) for c in coverage)==Counter(allSt.keys())
assert len(coverage)==72 and len(cases)==9 and len(mkt)==12
for e in entries:
    if e['entry_id'].startswith('D'):
        q=mkt[e['case_id']];checkrefs(e['source_refs'],q['cites']);assert e['source_claim']==q['assertion']
        assert not e['data_target_ready']
        windows=[fm+'market/'+name for name in [q['window_file']]+[v['file'] for v in q['extra_windows']]]
        assert [e['window_path'],*e['other_available_windows']]==windows
        for p in windows: git('cat-file','-e',rev+':'+p)
locks=json.loads(get('formal_math/statement-lock.json'))
for e in entries:
    assert all(locks.get(k,'')[:16]==v for k,v in e.get('depends_on_locked',{}).items())
readings=[r for e in entries for r in e.get('readings',[])];R={r['reading_id']:r for r in readings}
assert len(R)==len(readings)==100
assert Counter(r['tag'] for r in readings)=={'N':51,'R(rC)':27,'R(rS)':22}
targets={a['id']:a for e in entries for a in e.get('source_targets',[])}
assert len(targets)==sum(len(e.get('source_targets',[])) for e in entries)
for e in entries:
    for a in e.get('source_targets',[]):
        assert all(('FM60A-'+st.split('.')[0],st.split('.')[1]) in allSt for st in a['statements'])
        for k in a['compare_to']:
            assert k.startswith(e['entry_id']+'.') and R[k]['target']==a['id']
    for r in e.get('readings',[]):
        label=r['tag']
        if label in ('R(rC)','R(rS)'): assert label[2:4] in r['theorem'] and isinstance(e['rule_instances'],dict)
        assert r['target'] is None or r['reading_id'] in targets[r['target']]['compare_to']
        assert r['provenance']=='预跑稿定理陈述；已知回归基准'
for c in coverage:
    st=c['case_id'][-3:]+'.'+c['statement_id']
    assert set(c['targets'])=={k for k,a in targets.items() if st in a['statements']}
assert targets['E01/g2']['expect']=='g2 是三卖（真）。' and R['E01.fourSeg_N.4']['expected_lean']=='some false'
assert metric['event']['unit']==['k','side'] and metric['seed']['unit']=='n'
assert metric['event']['priority']==['formal','fourSeg','nonCandidate']
# 这三件是已预跑基准的证据；缺任何一件，都不能验证这份期望声明。
refs=bd['historical_v2']['required_files']
def bound_source(kind):
    ref=refs[kind]
    data=(root/ref['path']).read_bytes()
    if len(data)!=ref['bytes'] or 'sha256:'+sha256(data).hexdigest()!=ref['sha256']:
        raise ValueError(f"来源内容与绑定不符：{ref['path']}")
    return data.decode('utf-8')

v2=rows(bound_source('expect'))
old_coverage=rows(bound_source('coverage'))
kernel=bound_source('kernel')
old_rows=[r for e in v2 for r in e.get('readings',[])]
by_id={r['reading_id']:r for r in old_rows}
assert len(old_rows)==len(by_id)==len(R) and by_id.keys()==R.keys()
assert Counter((x['case_id'],x['statement_id']) for x in old_coverage)==Counter(allSt.keys())
# 沿用旧 v2 解析器，对整个顶层合取项判等；不编译、执行或重新生成预期。
lp=run_path(str(root/'leanparse.py'))
by_theorem={}
for rid,r in R.items():
    for field in ('lean_expr','expected_lean','lean_prop','tag','theorem'):
        if r.get(field)!=by_id[rid].get(field):
            raise ValueError(f"{rid}: {field} 与绑定的旧 v2 不同")
    ns,_,name=r['theorem'].rpartition('.')
    assert ns=='ChanTest.Fm60bKernelCases'
    prop=r.get('lean_prop') or (r['lean_expr']+' = '+r['expected_lean'])
    by_theorem.setdefault(name,[]).append(lp['norm'](prop))
for name,props in by_theorem.items():
    stmt=lp['theorem_statement'](kernel,name)
    assert set(props)==set(lp['conjuncts'](stmt)),f'{name}：读数与内核陈述的顶层合取项不符'
print(f'{rev[:12]}：26 条、100 个既有基准、9 例 72 条作者陈述、12 个市场窗口案例核对通过；未运行回归。')

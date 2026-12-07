from pathlib import Path
import json,sys,subprocess as sp
t=Path(__file__).resolve().parent
b='a12c0e897f0361073503f9b34d051be8c5631173';h='42fba2571d54e66ead584f25156190d3bea9fcdc'
n=sys.argv[1]
log=(t/f'gate{n}.log').read_text()
steps=[i for i in log.splitlines() if i.startswith('FM STEP ')]
assert len(steps)==7 and all(i.startswith(f'FM STEP {j} ') and ' GREEN ' in i for j,i in enumerate(steps,1))
assert 'FM RESULT GREEN 七步全绿' in log
assert f'trusted={b} base={b} head={h}' in log
assert '退出码 0' in (t/f'serialization-{n}.log').read_text()
assert '基线外新增 0' in (t/'scan-result.log').read_text()
assert (t/'precheck.log').read_text().strip()==f'PRECHECK GREEN OK {h} role=decl'
raw=sp.check_output(['gh','pr','view','2607','--repo','Newchanlun/NewChanlun','--json','baseRefOid,baseRefName,headRefOid,body'])
(t/'before-post.json').write_bytes(raw)
state=json.loads(raw)
assert state['headRefOid']==h and state['baseRefName']=='main', state['headRefOid']
assert state['body']==json.loads((t/'pr.json').read_text())['body'], '发评前正文已变动，须重核'
current=state['baseRefOid']
obs=('开工与发评前的 PR 头均为绑定 head。'
    +('发评前远端 main 仍为绑定基线。' if current==b else f'发评前远端 main 已前进到 `{current}`。本结论仅绑定上列基线。'))
report=(t/'report-template.md').read_text().replace('@GATE@','\n'.join(steps+['FM RESULT GREEN 七步全绿'])).replace('@REFS@',obs)
(t/'COMMENT.md').write_text(report.rstrip()+'\n')

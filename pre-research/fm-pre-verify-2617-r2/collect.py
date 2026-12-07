from facts import B,H,D,git
import json
import re
import subprocess

REPO='Newchanlun/NewChanlun'
RUN=47911922425
JOB=146951421797
def gh(*args):
    return subprocess.check_output(['gh',*args])
def capture():
    rows = json.loads(gh('api','repos/'+REPO+'/commits/'+H+'/check-runs','--paginate','--slurp'))
    found=[c for page in rows for c in page['check_runs'] if c['name']=='formal-math-pr']
    assert len(found)==1
    c=found[0]
    rec={k:c[k] for k in ('name','id','head_sha','status','conclusion','details_url','completed_at')}
    rec['app']=c['app']['id']
    (D/'check.json').write_text(json.dumps(rec,ensure_ascii=False)+'\n')
    print(json.dumps(rec,ensure_ascii=False))
    assert c['id']==JOB and c['head_sha']==H and rec['app']==15368
    assert c['details_url'].endswith(f'/actions/runs/{RUN}/job/{JOB}')
    if c['status']!='completed':
        raise SystemExit('作业尚未完成。')
    meta=json.loads(gh('run','view',str(RUN),'--repo',REPO,'--json','event,databaseId,headSha'))
    assert meta['event']=='pull_request_target' and meta['databaseId']==RUN
    (D/'run.json').write_text(json.dumps(meta)+'\n')
    raw=gh('run','view',str(RUN),'--repo',REPO,'--job',str(JOB),'--log')
    (D/'ci.raw').write_bytes(raw)
    rows=[m[1] for line in raw.decode().splitlines() if (m:=re.search(r'Z\s+(FM(?:_CI)? (?:PREFLIGHT_OK|MODE|RUNNER|STEP|RESULT|GREEN|RED|FAULT)\b.*)$',line))]
    text='\n'.join(rows)
    (D/'ci-lines.txt').write_text(text+'\n')
    print(text)
    assert c['conclusion']=='success'
    blob=git('rev-parse',B+':formal_math/verification/runner/run.py').decode().strip()
    assert len(rows)==12
    assert rows[0]==f'FM_CI PREFLIGHT_OK mode=pr base={B} head={H}'
    assert rows[1].startswith(f'FM MODE baseline trusted={B} base={B} head={H} ')
    assert rows[2]==f'FM RUNNER blob={blob} from={B}:formal_math/verification/runner/run.py'
    for i,stage in enumerate(('precheck','fetch','auditor','headers','shape','build','env'),1):
        assert rows[i+2].startswith(f'FM STEP {i} {stage} GREEN ')
    assert 'role=proof' in rows[3] and rows[9].endswith('3628 条锁行')
    assert rows[-2]=='FM RESULT GREEN 七步全绿'
    assert rows[-1]==f'FM_CI GREEN mode=pr base={B} head={H}'
    lead=f'[运行 {RUN}，作业 {JOB}]({c["details_url"]}) 的事件为 \x60pull_request_target\x60，应用 ID 为 \x6015368\x60，作业结论 \x60completed/success\x60。下列为该作业的日志原行（去掉时间戳和作业名前缀）；运行器 blob 与绑定基线上的 Git 对象一致。'
    doc=(D/'review.md').read_text().replace('{结论}','PASS').replace('{托管说明}',lead).replace('{原始行}',text)
    (D/'REPORT.md').write_text(doc)
if __name__=='__main__': capture()


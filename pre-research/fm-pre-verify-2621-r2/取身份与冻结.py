from pathlib import Path
import subprocess as sp, json, concurrent.futures as cf
root = Path(__file__).resolve().parent
def api(path, *args):
    return sp.check_output(['gh','api','repos/Newchanlun/NewChanlun/'+path,*args])
def get(path):
    return json.loads(api(path))
H='1bcce746b8c4c419299472561f1a925aa3f0fb88'
F='9a6678c0a5b06b429356e7abf44271d2fb046486'
O='39632e5bae5ee962d951d7dff5b8f42ff52f5b77'
def check(pair):
    cid,name=pair
    obj=get('check-runs/'+str(cid))
    row={k:obj[k] for k in ['id','name','status','conclusion','head_sha']}
    row['app_id']=obj['app']['id']
    assert (row['id'],row['name'],row['status'],row['conclusion'],row['head_sha'])==(cid,name,'completed','success',H),row
    if name=='formal-math-pr':assert row['app_id']==15368
    return row
def freeze(name):
    data=api(f'contents/pack/w3-stmts/{name}?ref={F}','-H','Accept: application/vnd.github.raw')
    if 'R1.' in name:
        (root/(name+'.raw')).write_bytes(data)
    else:
        assert data == (root.parent/'fm-pre-verify-2621-r1'/name).read_bytes()
def previous_comments():
    details=json.loads(sp.check_output(['gh','api','--paginate','--slurp','repos/Newchanlun/NewChanlun/issues/2621/comments?per_page=100']))
    reviews=json.loads(sp.check_output(['gh','api','--paginate','--slurp','repos/Newchanlun/NewChanlun/pulls/2621/reviews?per_page=100']))
    return ([c['id'] for pg in details for c in pg],[c['id'] for pg in reviews for c in pg])
with cf.ThreadPoolExecutor(max_workers=8) as pool:
    checks=pool.map(check,[(147066599863,'ci-ok'),(147066236260,'DevSkim'),(147066222583,'formal-math-pr')])
    files=pool.map(freeze,[f'Fm2596Timeline{x}{suffix}.lean' for x in ['Frozen','Witnesses'] for suffix in ['','R1']])
    run=pool.submit(get,'actions/runs/47944477634')
    job=pool.submit(get,'actions/jobs/147066222583')
    pack=pool.submit(get,'commits/pack/w3-stmts')
    discussion=pool.submit(previous_comments)
    list(files)
    r=run.result(); j=job.result(); p=pack.result()
    assert r['event']=='pull_request_target' and r['id']==j['run_id']==47944477634
    assert j['name']=='formal-math-pr' and j['status']=='completed' and j['conclusion']=='success'
    assert j['check_run_url'].endswith('/147066222583')
    assert p['sha']==F and p['parents'][0]['sha']==O
    assert {(f['status'],f['filename']) for f in p['files']}=={('added','pack/w3-stmts/Fm2596Timeline'+k+'R1.lean') for k in ['Frozen','Witnesses']} | {('modified','pack/w3-stmts/SHA256SUMS')}
    result={'检查':list(checks),'运行':r['id'],'事件':r['event'],'作业':j['id'],'冻结件分支':p['sha'],'原冻结提交':O,'现有普通评论与审阅编号':discussion.result()}
    print(json.dumps(result,ensure_ascii=False,indent=2))

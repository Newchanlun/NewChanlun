"""第二段：python3 取托管记录.py 作业 <job_id> 或 python3 取托管记录.py 运行 <run_id>。只取证、填稿，不发评。"""
from pathlib import Path
import json,re,subprocess,sys
D=Path(__file__).resolve().parent
repo='Newchanlun/NewChanlun'
H='e602606c9c71f515f38a207bf1e2af0117421e03'
B='a6d35343b5f2b951467e40bd0edb765ee8e93712'
R=Path.home()/'OrbStack/ubuntu/var/tmp/verify-2621-r1'
def fail(msg):raise SystemExit(msg)
def api(route,*args):
    return subprocess.check_output(['gh','api',f'repos/{repo}/{route}',*args])
def query(route):
    return json.loads(api(route))
def store(name,x):
    (D/name).write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
def fill(text):
    s=(D/'评论草稿.md').read_text()
    if s.count('{{GATE}}')!=1:fail('草稿应当恰有一个待填项')
    (D/'待发布评论.md').write_text(s.replace('{{GATE}}',text))
def main():
    if len(sys.argv)!=3 or sys.argv[1] not in ('运行','作业') or not sys.argv[2].isascii() or not sys.argv[2].isdigit():
        fail(__doc__)
    mode,num=sys.argv[1],int(sys.argv[2])
    if mode=='运行':
        pages=json.loads(api(f'actions/runs/{num}/jobs?filter=latest&per_page=100','--paginate','--slurp'))
        matches=[j for page in pages for j in page['jobs'] if j['name']=='formal-math-pr']
        if len(matches)!=1:fail('指定运行没有唯一的 formal-math-pr 作业')
        job=matches[0]
        if job['run_id']!=num:fail('作业不属指定运行')
    else:job=query(f'actions/jobs/{num}')
    jid=job['id'];rid=job['run_id']
    run=query(f'actions/runs/{rid}')
    cid=int(job['check_run_url'].rsplit('/',1)[1]);check=query(f'check-runs/{cid}')
    if job['name']!='formal-math-pr' or check['id']!=cid or check['name']!='formal-math-pr' or run['id']!=rid:
        fail('作业、检查与运行不能绑定')
    store('托管身份.json',{'job':{k:job[k] for k in ('id','run_id','name','status','conclusion','check_run_url','html_url')},'run':{k:run[k] for k in ('id','event','head_sha','html_url')},'check':{**{k:check[k] for k in ('id','name','status','conclusion','head_sha','details_url')},'app':check['app']['id']}})
    if run['event']!='pull_request_target' or check['app']['id']!=15368 or check['head_sha']!=H:
        fail('事件、应用或受检头不对，不能采用此检查')
    if check['status']!='completed' or job['status']!='completed':fail('作业尚未完成')
    raw=api(f'actions/jobs/{jid}/logs')
    (R/'2621-作业原始日志.txt').write_bytes(raw)
    t=raw.decode('utf-8-sig')
    # 只纳入 Actions 顶层输出；不采纳 echo 脚本、比较器子日志、其他步骤转述或命令模板。
    msgs=[re.sub(r'^\d{4}-\d\d-\d\dT\S+Z +','',line) for line in t.splitlines()]
    lines=[l for l in msgs if re.match(r'^(FM_CI (?:PREFLIGHT_OK|GREEN|RED|FAULT|PREFLIGHT_FAILED)\b|FM (?:MODE|RUNNER|STEP|RESULT|RED|FAULT)\b)',l)]
    (D/'托管摘录.txt').write_text('\n'.join(lines)+'\n')
    if check['conclusion']!='success' or job['conclusion']!='success':
        fail('检查未成功。先按原始日志区分候选导致的 BLOCK 与设施导致的 INFRA，再据实填写第 1 项；不自动发评。')
    runner=subprocess.check_output(['git','-C',R,'rev-parse',B+':formal_math/verification/runner/run.py'],text=True).strip()
    patterns=[f'FM_CI PREFLIGHT_OK mode=pr base={B} head={H}',
              f'FM MODE baseline trusted={B} base={B} head={H}(?: .+)?',
              re.escape(f'FM RUNNER blob={runner} from={B}:formal_math/verification/runner/run.py')]
    for i,n in enumerate(['precheck','fetch','auditor','headers','shape','build','env'],1):
        note=r'role=proof' if i==1 else (r'[0-9]+ 个模块，3664 条锁行' if i==7 else r'[^\n]*')
        patterns.append(fr'FM STEP {i} {n} GREEN \d+(?:\.\d+)?s '+note)
    patterns+=['FM RESULT GREEN 七步全绿',f'FM_CI GREEN mode=pr base={B} head={H}']
    if len(lines)!=len(patterns) or any(not re.fullmatch(p,l) for p,l in zip(patterns,lines)):
        fail('日志结果或顺序不匹配。查看托管摘录和作业原始日志，不自动发布。')
    ev=f"[托管运行 {rid}]({run['html_url']})，[formal-math-pr 作业 {jid}]({job['html_url']})。事件 pull_request_target，检查 {cid}，应用 15368，completed/success，受检头 {H}。\n\n"+'\x60\x60\x60text\n'+'\n'.join(lines)+'\n\x60\x60\x60'
    fill(ev)
    print('托管元数据与 12 行结果已核实，待发布评论已生成。')
if __name__=='__main__':main()


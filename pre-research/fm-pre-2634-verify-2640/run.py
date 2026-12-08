"""只监看本次任务的子进程；意外从源码编译 Mathlib 时停止。"""
import subprocess as sp,sys,os,time,signal,re,json
from pathlib import Path
root=Path('/var/tmp/fm-pre-2634-verify-2640')
e=root/'evidence'
e.mkdir(exist_ok=True)
repo=root/'repo'
lab=repo/'formal_lab'
sm=['python3','-I','formal_lab/tools/sm.py']
ad=['python3','-I','formal_lab/tools/lab.py']
s='ChanLabTools.SmallModelSamples'
def run(tag, cmd, cwd=repo, limit=None):
    start=time.monotonic()
    with (e/(tag+'.log')).open('w') as log:
        p=sp.Popen(cmd,cwd=cwd,stdout=log,stderr=sp.STDOUT,start_new_session=True)
        stop=None
        try:
            while p.poll() is None:
                if limit and time.monotonic()-start>=limit: stop='超时'
                for entry in Path('/proc').iterdir():
                    if not entry.name.isdigit(): continue
                    try:
                        if os.getpgid(int(entry.name))!=p.pid: continue
                        args=(entry/'cmdline').read_bytes().split(b'\0')
                        if Path(os.fsdecode(args[0])).name=='lean' and any((b'/Mathlib/' in a or a.startswith(b'Mathlib/')) and a.endswith(b'.lean') for a in args): stop='Mathlib 源码编译'
                    except (ProcessLookupError,FileNotFoundError,PermissionError): pass
                if stop:
                    os.killpg(p.pid,signal.SIGKILL)
                    p.wait()
                    break
                time.sleep(.25)
        finally:
            if p.poll() is None:
                os.killpg(p.pid,signal.SIGTERM)
                p.wait()
    record=dict(tag=tag,cmd=cmd,cwd=str(cwd),rc=p.returncode,sec=round(time.monotonic()-start,2),stop=stop)
    with (e/'execution.jsonl').open('a') as f: print(json.dumps(record,ensure_ascii=False),file=f)
    print(tag,record['rc'],record['sec'],stop,flush=True)
    if stop=='Mathlib 源码编译': sys.exit(78)
    return p.returncode
def require(tag,cmd,cwd=repo):
    rc=run(tag,cmd,cwd)
    if rc: sys.exit(1)
mode=sys.argv[1]
if mode=='base':
    assert not (repo/'formal_math/.lake/build').exists()
    require('main-before',['lake','build','--wfail'],repo/'formal_math')
elif mode=='lab':
    require('research-build',['lake','build','--wfail','ChanLab','ChanLabTools'],lab)
    run('admit',ad+['admit','--check'])
    run('lab-selftest',ad+['selftest'])
    run('sm-selftest',sm+['selftest'])
elif mode=='tables':
    for n in range(1,9):
        require('table-'+str(n),sm+['table','--space','zigzag','--len',str(n),'--out',str(root/f'table-{n}.jsonl')])
elif mode=='cases':
    for tag,cmd,lens in [('overlap',['falsify','--pred',s+'.allTriplesOverlap'],'3..5'),('separate',['separate','--a',s+'.coreLow','--b',s+'.hullLow'],'3..4'),('nine',['falsify','--pred',s+'.nineLast'],'9..9')]:
        out=e/(tag+'.json')
        rc=run(tag,sm+cmd+['--import',s,'--len',lens,'--out',str(out)],limit=1800 if tag=='nine' else None)
        if rc==0:
            witness=json.loads(out.read_text())['witness']['file']
            run(tag+'-kernel',['lake','env','lean',witness],lab)
elif mode=='emit':
    require('emit',sm+['falsify','--pred',s+'.allTriplesOverlap','--import',s,'--len','3..5','--emit','Probe','--out',str(e/'emitted.json')])
    run('emit-admit',ad+['admit','--check'])
elif mode=='end':
    run('main-after',['lake','build','--wfail'],repo/'formal_math')
    run('main-status',['git','status','--short','--untracked-files=no','--','formal_math/'])
else:
    tag,wd,*cmd=sys.argv[1:]
    sys.exit(run(tag,cmd,repo/wd))

from pathlib import Path
import subprocess as sp, sys, time
root=Path(__file__).resolve().parent
runner="/Volumes/AgentStorage/fm/work/verify-2607-r3/formal_math/verification/runner/run.py"
def others():
    pids=[]
    for f in Path('/proc').glob('[0-9]*/cmdline'):
        try:
            a=f.read_bytes().decode().split('\0')
            if Path(a[0]).name.startswith('python') and any(v.endswith('/verification/runner/run.py') and v!=runner for v in a):
                pids.append(f.parent.name)
        except (OSError,UnicodeError): pass
    return pids
n=sys.argv[1]
busy=others()
if busy: print('等待运行器',busy,flush=True)
while others(): time.sleep(2)
if n=='3':
    quiet=time.monotonic()
    while time.monotonic()-quiet < 75:
        if others(): quiet=time.monotonic()
        time.sleep(2)
unit='fm-review-2607-r3-'+n
cmd=['systemd-run','--quiet','--wait','--pipe','--uid=silencehan','--unit='+unit,'-p','MemoryMax=10G','-p','AllowedCPUs=0-3','/bin/bash',str(root/'gate.sh'),n]
with (root/f'gate{n}.log').open('x') as out,(root/f'gate{n}.stderr.log').open('x') as err:
    job=sp.Popen(cmd,stdout=out,stderr=err)
    while job.poll() is None:
        if busy:=others():
            print('发现其他运行器，停止本次以便重跑',busy,flush=True)
            sp.run(['systemctl','stop',unit]);job.wait();sys.exit(75)
        time.sleep(2)
print('退出码',job.returncode,flush=True)
sys.exit(job.returncode)

from pathlib import Path
import datetime,subprocess,time,sys
p=Path("/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2600-r1")
unit="fm-verify-2600-r1-serial"
myrunner="/Volumes/AgentStorage/fm/work/verify-2600-r1/formal_math/verification/runner/run.py"
def others():
    found=[]
    for f in Path("/proc").glob("[0-9]*/cmdline"):
        try:
            a=f.read_bytes().split(b"\0")
            argv=[v.decode() for v in a]
            if Path(argv[0]).name.startswith("python") and any(x.endswith("verification/runner/run.py") and x!=myrunner for x in argv):
                found.append(int(f.parent.name))
        except (OSError,UnicodeError,IndexError):
            continue
    return sorted(found)
def tell(msg):
    print(datetime.datetime.now(datetime.timezone.utc).isoformat(),msg,flush=True)
before=None
while (busy:=others()):
    if before!=busy: tell(f"等待其他闸门 {busy}")
    before=busy
    time.sleep(2)
cmd=["systemd-run","--quiet","--wait","--pipe","--uid=silencehan","--unit="+unit,
     "-p","MemoryMax=10G","-p","AllowedCPUs=0-3","/bin/bash",str(p/"gate.sh"),"2"]
tell("无其他运行器，启动完整串行核验")
with (p/"gate2.log").open("w") as out,(p/"gate2.err").open("w") as err:
    job=subprocess.Popen(cmd,stdout=out,stderr=err)
    frozen=False
    while job.poll() is None:
        busy=others()
        if busy and not frozen:
            subprocess.run(["systemctl","freeze",unit],check=True)
            frozen=True
            tell(f"只冻结本任务，外部闸门 {busy}")
        elif not busy and frozen:
            subprocess.run(["systemctl","thaw",unit],check=True)
            frozen=False
            tell("外部闸门已退出，恢复本任务")
        time.sleep(1)
    tell(f"运行器退出 {job.returncode}")
    sys.exit(job.returncode)


from pathlib import Path
import datetime, os, subprocess, sys, time
root = Path(__file__).resolve().parent
ram = Path("/var/tmp/verify-2600-r6-ram")
runner = "/Volumes/AgentStorage/fm/work/verify-2600-r6/formal_math/verification/runner/run.py"
def others():
    result = []
    for path in Path("/proc").glob("[0-9]*/cmdline"):
        try:
            args = path.read_bytes().decode().split("\0")
            if Path(args[0]).name.startswith("python") and any(x.endswith("verification/runner/run.py") and x != runner for x in args):
                result.append(int(path.parent.name))
        except (OSError, UnicodeError, IndexError):
            continue
    return sorted(result)
def note(msg):
    print(datetime.datetime.now(datetime.timezone.utc).isoformat(), msg, flush=True)
n = int(sys.argv[1])
while others():
    note(f"等待其他运行器 {others()}")
    time.sleep(10)
unit=f"fm-verify-2600-r6-gate-{n}"
cmd=["systemd-run","--quiet","--wait","--pipe","--uid=silencehan","--unit="+unit,"-p","MemoryMax=10G","-p","AllowedCPUs=0-3","/bin/bash",str(root/"gate.sh"),str(n)]
note(f"从第 1 步开始，工作目录 gate-{n}")
with (root/f"gate{n}.log").open("x") as out, (root/f"gate{n}.stderr.log").open("x") as err:
    job=subprocess.Popen(cmd, stdout=out, stderr=err)
    while job.poll() is None:
        if busy:=others():
            note(f"发现其他运行器 {busy}，只停止本任务，须由第 1 步重跑")
            subprocess.run(["systemctl","stop",unit])
            job.wait()
            sys.exit(75)
        time.sleep(1)
    note(f"运行器退出 {job.returncode}")
    sys.exit(job.returncode)

import os, signal, subprocess, sys
from pathlib import Path

root = Path("/var/tmp/fm-pre-w4-docprecheck-b1b")
targets = ["Chan.Proofs.CenterBasicsDual","Chan.Proofs.ProxyKernelMacd","ChanTest.ProxyKernelMacdWitnesses","Chan.Proofs.KlineBasicsDelay","ChanTest.KlineBasicsDelayWitnesses","Chan.Proofs.KlineBasicsSettled","ChanTest.KlineBasicsSettledWitnesses"]
cmd = 'export FM_TMPDIR="$1/tmp" LEAN_NUM_THREADS=4; source "$1/scripts/fm_env.sh" && cd "$1/formal_math" && shift && exec lake -v build --wfail "$@"'
with subprocess.Popen(['bash', '-c', cmd, 'w4-audit', str(root), *targets], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, start_new_session=True, bufsize=1) as process:
    for line in process.stdout:
        print(line, end='', flush=True)
        if 'Building Mathlib' in line or 'Read-only file system' in line or 'cloning ' in line.casefold():
            os.killpg(process.pid, signal.SIGTERM)
            print('任务保护：已中止 Lake', flush=True)
            break
    rc = process.wait()
    print(f'LAKE_EXIT={rc}', flush=True)
    sys.exit(rc)


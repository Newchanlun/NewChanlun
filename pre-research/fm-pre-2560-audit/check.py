from pathlib import Path
import sys,os,subprocess,time,re
root=Path(__file__).resolve().parent
src=root/'build/formal_math'
out=root/'build/obj'
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean'
cache=Path('/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages')
env=dict(os.environ,LEAN_PATH=':'.join(str(p) for p in [out,*sorted(cache.glob('*/.lake/build/lib/lean'))]))
def run(base,mod):
    op=out/(mod.replace('.','/')+'.olean')
    op.parent.mkdir(parents=True,exist_ok=True)
    source=base/(mod.replace('.','/')+'.lean')
    label=mod
    t=time.monotonic()
    with (root/'logs'/(mod+'.log')).open('w') as log:
        proc=subprocess.run([lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true','-R',base,'-o',op,source],env=env,stdout=log,stderr=subprocess.STDOUT)
    info=f'{label}\t{proc.returncode}\t{time.monotonic()-t:.3f}'
    print(info,flush=True)
    with (root/'logs/times.log').open('a') as f: print(info,file=f)
    if proc.returncode:
        print((root/'logs'/(mod+'.log')).read_text()[-3500:])
        sys.exit(proc.returncode)
if sys.argv[1:] == ['base']:
    done=set()
    def deps(m):
        if m in done:return
        for x in re.findall(r'^(?:public )?import (Chan\.[\w.]+)',(src/(m.replace('.','/')+'.lean')).read_text(),re.M): deps(x)
        run(src,m); done.add(m)
    deps('Chan.Proofs.PenBridge')
    for m in 'PenCommon R5_Budget INV_P123 INV1_Decomp StateCriterion INV2_Dual TU12_R10_Uniqueness R5_StepWitnesses'.split(): run(root/'inventory',m)
else:
    for m in sys.argv[1:]:run(root,m)

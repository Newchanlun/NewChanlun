from pathlib import Path
import subprocess,sys,os,re
from graphlib import TopologicalSorter
root=Path(__file__).resolve().parent
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean'
ro=Path('/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages')
def runlean(libs,args,**kw):
    env=os.environ.copy()
    env.update(LEAN_PATH=os.pathsep.join(map(str,[*libs,*sorted(ro.glob('*/.lake/build/lib/lean'))])),TMPDIR=str(root/'build'))
    return subprocess.run([str(lean),'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-Dlinter.unusedVariables=true',*map(str,args)],env=env,**kw)
def compile(src,out,extra=(),only=None):
    fs={'.'.join(p.relative_to(src).with_suffix('').parts):p for p in sorted(src.rglob('*.lean'))}
    def deps(p):
        # 去掉文档块再识别导入，避免文档示例冒充导入。
        s=re.sub(r'/\-.*?\-/','',p.read_text(),flags=re.S)
        return set(re.findall(r'^(?:(?:public|meta) +)*import +(?:all +)?([\w.]+)',s,re.M)) & fs.keys()
    failed=[]
    for m in TopologicalSorter({m:deps(p) for m,p in fs.items()}).static_order():
        if only and m not in only: continue
        p=fs[m]
        dest=out/p.relative_to(src).with_suffix('.olean'); dest.parent.mkdir(parents=True,exist_ok=True)
        print('编译',m,flush=True)
        result=runlean([out,*extra],[f'--root={src}','-o',dest,p],cwd=src)
        if result.returncode: failed.append(m)
    print('结果',len(only or fs),'个模块；失败',failed,flush=True)
    return not failed
if __name__=='__main__':
    phase=sys.argv[1]
    if phase=='base': ok=compile(root/'src',root/'build/base')
    elif phase=='swap': ok=compile(root/'build/swap-src',root/'build/swap')
    elif phase=='research': ok=compile(root/'Research',root/'build/research',[root/'build/base'])
    else: raise ValueError(phase)
    sys.exit(not ok)

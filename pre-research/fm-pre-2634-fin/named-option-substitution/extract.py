"""把指定提交中定价模块的项目源依赖按编译顺序导出。"""
import pathlib, re, subprocess, sys
r=pathlib.Path(__file__).resolve().parent
rev='35f7f226a1eecd18a61377ff5de415575333ee14'
done=set(); out=[]
def visit(m):
    if m in done: return
    done.add(m)
    f=m.replace('.','/')+'.lean'
    root='formal_lab' if m.startswith('ChanLab.') else 'formal_math'
    b=subprocess.check_output(['git','-C',sys.argv[1],'show',f'{rev}:{root}/{f}'])
    dst=r/'src'/f; dst.parent.mkdir(exist_ok=True,parents=True); dst.write_bytes(b)
    for d in re.findall(r'^\s*(?:(?:public|meta|private)\s+)*import\s+(Chan(?:Lab)?\.[.\w]+)',b.decode(),re.M): visit(d)
    out.append(f)
visit('ChanLab.Proved.Fin.Pricing.CallReplication')
(r/'upstream.list').write_text('\n'.join(out)+'\n')

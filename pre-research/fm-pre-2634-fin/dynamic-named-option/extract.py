"""从冻结项目对象导出项目源的传递闭包，不导出任何预编译件。"""
import pathlib, re, subprocess, sys
r = pathlib.Path(__file__).resolve().parent
rev = '26020cdc763f342e9eaaa6cfab8a093f9b8bf024'
done = set()
order = []
def visit(m):
    if m in done: return
    done.add(m)
    f = m.replace('.', '/') + '.lean'
    root = 'formal_lab' if m.startswith('ChanLab.') else 'formal_math'
    b = subprocess.check_output(['git','-C',sys.argv[1],'show',f'{rev}:{root}/{f}'])
    dst = r/'src'/f
    dst.parent.mkdir(exist_ok=True, parents=True)
    dst.write_bytes(b)
    for d in re.findall(r'^\s*(?:(?:public|meta|private)\s+)*import\s+(Chan(?:Lab)?\.[.\w]+)',b.decode(),re.M): visit(d)
    order.append(f)
visit('ChanLab.Proved.Fin.Portfolio.NamedOption')
visit('ChanLab.Proved.Fin.StockVoices')
(r/'upstream.list').write_text('\n'.join(order)+'\n')

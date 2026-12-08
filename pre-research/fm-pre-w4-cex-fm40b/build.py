import pathlib, re, subprocess, sys
seen = set()

def visit(mod):
    if mod in seen:
        return
    seen.add(mod)
    name = mod.replace('.', '/')
    src = pathlib.Path(name + '.lean')
    if not src.is_file():
        return
    out = pathlib.Path('.lake/build/lib/lean') / (name + '.olean')
    for item in re.findall(r'^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.]+)', src.read_text(), re.M):
        visit(item)
    if out.is_file() and out.stat().st_mtime >= src.stat().st_mtime:
        return
    out.parent.mkdir(parents=True, exist_ok=True)
    print('基线模块', mod, flush=True)
    subprocess.run(['lean', '-o', str(out), str(src)], check=True)

for m in sys.argv[1:]:
    visit(m)

from pathlib import Path
import re, subprocess, sys, json

root = Path('/var/tmp/fm-pre-w4-closeout-proof')
groups = {
    2622: ['CenterBasics', 'CenterBasicsWitnesses', 'CenterBasicsDual'],
    2623: ['KlineBasics', 'KlineBasicsWitnesses', 'KlineBasicsDelay', 'KlineBasicsDelayWitnesses', 'KlineBasicsSettled', 'KlineBasicsSettledWitnesses'],
    2624: ['ProxyKernel', 'ProxyKernelWitnesses', 'ProxyKernelMacd', 'ProxyKernelMacdWitnesses'],
    2625: ['StructImpulseBasics', 'StructImpulseWitnesses'],
}
paths = {f.stem:f for f in (root/'formal_math').rglob('*.lean') if f.is_file()}
decls, counts = {}, {}
for module, f in paths.items():
    namespace = []
    lines = f.read_text().splitlines()
    for i,line in enumerate(lines,1):
        if m := re.match(r'^namespace (\S+)',line):
            namespace.append(m[1])
        elif (m := re.match(r'^end (\S+)',line)) and namespace and m[1] in (namespace[-1], namespace[-1].split('.')[-1]):
            namespace.pop()
        elif m := re.match(r'^(?:noncomputable )?(theorem|def|abbrev|structure|inductive) (\S+)',line):
            name = m[2].rstrip(':').split('(')[0]
            key = '.'.join([*namespace,name.removeprefix('_root_.')]) if not name.startswith('_root_.') else name.removeprefix('_root_.')
            decls.setdefault(key,[]).append([str(f.relative_to(root)),i])
    counts[module] = sum(bool(re.match(r'^theorem\s',l)) for l in lines)
if sys.argv[1] == 'counts':
    print(subprocess.check_output(['git','-C',root,'rev-parse','HEAD'],text=True).strip())
    for n,mods in groups.items():
        for m in mods:
            print(n,paths[m].relative_to(root),counts[m])
elif sys.argv[1] == 'index':
    print(json.dumps(decls,ensure_ascii=False))
elif sys.argv[1] == 'read':
    for mod in sys.argv[2:]:
        f = paths[mod]
        print(f.relative_to(root))
        print(f.read_text())

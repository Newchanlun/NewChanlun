from gen import *
for f in files:
 lines=clean(f.read_text()).splitlines()
 heads=Counter(line.split()[0] for line in lines if line.strip() and line==line.lstrip() and not line.startswith('--'))
 print(f.stem,' '.join(f'{n}:{c}' for n,c in sorted(heads.items())))


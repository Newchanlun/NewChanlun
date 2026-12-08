from pathlib import Path
import subprocess as sp,sys,re
root=Path(sys.argv[1])
g=lambda *a: sp.check_output(['git',*a],text=True).splitlines()
for pr,rev in [(2636,'ce46b9dbd552095e368e2dd0253bb966b048b5d2'),(2635,'f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d')]:
    paths=g('diff','--name-status',rev+'^',rev,'--','formal_math')
    print(pr,len(paths),{p.split()[0] for p in paths},'all Lean',all(p.endswith('.lean') for p in paths))
for rev in ['6ee0c9cdf6ba31283d94883f2830aa833cde8109','f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d','69eba28b275f6512b3423a0a5cc75033322d4752']:
    paths=g('ls-tree','-r','--name-only',rev,'formal_math')
    print(rev,sum(x.endswith('.lean') and not x.startswith('formal_math/verification/') for x in paths))
for p in (root/'up.txt').read_text().splitlines():
    s=Path(p).read_text()
    doc=re.search(r'/-!(.*?)-/',s,re.S)
    print(p,' '.join(doc[1].split()) if doc else s[:420])

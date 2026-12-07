from pathlib import Path
import subprocess as s,yaml
r=Path('/Volumes/AgentStorage/fm/work/verify-2607-r2')
def rows(c):
    data=s.check_output(['git','-C',r,'show',c+':formal_math/formalization.yaml'])
    return {x['id']:x for x in yaml.safe_load(data)}
a=rows('703d9e2c18c6b604016e41f6fcc149f0f4abe38e')
b=rows('dacdab9ead1f96e4abd55bf39a8cc9207fd17d37')
print('主干 YAML 改动条目',sorted(k for k in a.keys()|b.keys() if a.get(k)!=b.get(k)))

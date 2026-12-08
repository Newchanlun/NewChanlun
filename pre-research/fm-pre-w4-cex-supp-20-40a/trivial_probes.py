#!/usr/bin/env python3
"""每次只给一个原签名和一个原样战术，单独启动 Lean。"""
import re
import subprocess
from pathlib import Path

task=Path("/var/tmp/fm-pre-w4-cex-supp-20-40a")
out=Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-supp-20-40a")
forms={}
for stem in ('Fm20SuppStmts','Fm40aSuppStmts'):
    src=(task/(stem+'.lean')).read_text()
    pat=re.compile(r"(?:^/--[^\n]*\n)?^theorem (\w+)\b[\s\S]*? := by\n  sorry\n",re.M)
    hits=list(pat.finditer(src))
    assert len(hits)==(2 if stem.startswith('Fm20') else 5)
    for h in hits:
        forms[h.group(1)]=(
            pat.sub(lambda m: m.group(0) if m.group(1)==h.group(1) else '',src),
            h.group(0))
for tactic in ('rfl','decide','simp','omega','grind','aesop'):
    for name,(src,form) in forms.items():
        changed=src.replace(form,form.replace('  sorry\n',f'  {tactic}\n'))
        if tactic=='aesop':
            changed=changed.replace('\n\npublic section','\nimport Aesop\n\npublic section',1) if src.startswith('module\n\npublic import Chan.Proofs.CenterBasics') else changed.replace('\n\n@[expose] public section','\nimport Aesop\n\n@[expose] public section',1)
        probe=task/'SingleProbe.lean'
        probe.write_text(changed)
        res=subprocess.run(['bash',str(out/'lean_review.sh'),str(probe)],
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(tactic,name, '证完' if res.returncode==0 else '未证完',flush=True)
        print('\n'.join(res.stdout.splitlines()[3:]),flush=True)
        assert 'unexpected token' not in res.stdout and 'unknown tactic' not in res.stdout, res.stdout
        if res.returncode:
            assert 'error:' in res.stdout, res.stdout

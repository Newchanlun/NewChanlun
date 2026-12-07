from pathlib import Path
import subprocess as s,re,json
b='525dc7f3ebed4b5e2aadf1629c36eaa824402b84';v='/var/tmp/fm-pre-2296-seal-review-volume';d=v+'/old'
roots=['Chan.Defs.Base.Segment','Chan.Defs.Center.Center','Chan.Defs.Dynamics.Divergence','Chan.Defs.Limits.Liveness','Chan.Hypotheses.Dynamics']
seen=set();order=[]
def visit(n):
 if n in seen:return
 seen.add(n);p=n.replace('.','/')+'.lean'
 if s.run(['orb','test','-f',d+'/'+p[:-5]+'.olean']).returncode==0:return
 c=s.check_output(['git','-C','checkout','show',b+':formal_math/'+p])
 for sub in re.findall(r'^(?:public )?import (?:all )?(Chan\.[\w.]+)',c.decode(),re.M):visit(sub)
 s.run(['orb','mkdir','-p',str(Path(d,p).parent)],check=True);s.run(['orb','tee',d+'/'+p],input=c,stdout=s.DEVNULL,check=True);order.append(p)
for n in roots: visit(n)
src='module\nimport Lean\n'+''.join('import all '+n+'\n' for n in roots)
ks=[r['key'] for r in json.loads(Path('logs/差集.json').read_text()) if r['old']]
src+='open Lean Meta Elab Command\nrun_cmd liftTermElabM do\n  let env ← getEnv\n  let keys := #['+', '.join(json.dumps(k) for k in ks)+']\n  for (n, ci) in env.constants.toList do\n    if keys.contains n.toString then\n      let typ ← ppExpr ci.type\n      IO.println s!"TYPE\\t{n}\\t{(toString typ).replace "\\n" " "}"\n'
s.run(['orb','tee',d+'/Types.lean'],input=src.encode(),stdout=s.DEVNULL,check=True)
script='set -eu; cd "$1"; lp="$PWD"; for p in "$2"/packages/*/.lake/build/lib/lean; do lp="$lp:$p"; done; export LEAN_PATH="$lp"; lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"; shift 2; for f; do "$lean" -o "${f%.lean}.olean" "$f"; done; "$lean" Types.lean'
s.run(['orb','bash','-c',script,'_',d,v,*order],check=True)

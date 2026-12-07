from pathlib import Path
import subprocess as s,re,shlex
w=Path.cwd();vol='/var/tmp/fm-pre-2296-seal-review-volume';out=vol+'/old';base='525dc7f3ebed4b5e2aadf1629c36eaa824402b84'
s.run(['orb','mkdir','-m','700',out],check=True)
seen=set();order=[]
def extract(n):
 if n in seen:return
 seen.add(n);p=n.replace('.','/')+'.lean';v=s.check_output(['git','-C','checkout','show',base+':formal_math/'+p]);s.run(['orb','mkdir','-p',str(Path(out,p).parent)],check=True);s.run(['orb','tee',out+'/'+p],input=v,stdout=s.DEVNULL,check=True)
 for m in re.findall(r'^(?:public )?import (?:all )?(Chan\.[\w.]+)',v.decode(),re.M):extract(m)
 order.append(p)
extract('Chan.Defs.Base.Segment')
script='set -eu; cd "$1"; lp="$PWD"; for p in "$2"/packages/*/.lake/build/lib/lean; do lp="$lp:$p"; done; export LEAN_PATH="$lp"; lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"; shift 2; for f; do "$lean" -o "${f%.lean}.olean" "$f"; done;'
s.run(['orb','bash','-c',script,'_',out,vol,*order],check=True)
q='module\nimport all Chan.Defs.Base.Segment\nset_option pp.proofs true\n#check @Chan.Defs.Base.alternateRanges._proof_7\n#check @Chan.Defs.Base.parseSegments.match_1\n#print Chan.Defs.Base.parseSegments\n'
s.run(['orb','tee',out+'/Old.lean'],input=q.encode(),stdout=s.DEVNULL,check=True)
s.run(['orb','bash','-c',script.split('shift 2')[0]+' "$lean" Old.lean','_',out,vol],check=True)

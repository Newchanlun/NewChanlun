from pathlib import Path
import re
dest=Path("refs-src");dest.mkdir(exist_ok=True)
meta=Path("FrozenCompare.lean").read_text().split("def verifyFrozen",1)[1].split("run_meta verifyFrozen",1)[0]
checks=["import Lean"]
ops=[]
for p in sorted(Path("pack/w3-stmts").glob("Fm1[2345]*.lean")):
    original=p.read_text()
    ns=re.search("^namespace (.*)$",original,re.M)[1]
    replaced=original.replace("namespace "+ns+"\n","namespace Review2600."+ns+"\n").replace("end "+ns+"\n","end Review2600."+ns+"\n")
    (dest/(p.name)).write_text(replaced)
    checks+=["import "+ns,"import "+p.stem]
    for kind,n in re.findall(r"^(?:@\[expose\] )?(theorem|def|abbrev) (\S+)",original,re.M):
        ops.append(f"run_meta verifyFrozen "+chr(96)+ns+"."+n+" "+chr(96)+"Review2600."+ns+"."+n+(" false" if kind=="theorem" else " true"))
checks+=["open Lean Meta","def verifyFrozen"+meta,*ops]
Path("OriginalCompare.lean").write_text("\n".join(checks)+"\n")


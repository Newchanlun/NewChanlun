from pathlib import Path
import subprocess
d=Path(__file__).resolve().parent
mirror=d.parent/"pre-research-mirror-git"
r2="d681176ca940b7e95dc28deec176ff1f600b6c6b:pre-research/fm-pre-verify-2600-r2/"
r3="d05c48c1691b07515523baf2aedfae1e47b0fada:pre-research/fm-pre-verify-2600-r3/"
def show(path): return subprocess.check_output(["git","-C",mirror,"show",path])
(d/"r3-before.json").write_bytes(show(r3+"before-post.json"))
for name in ["gate.sh","serial.py","targets.sh","original-check.sh","lean-check.sh","run-originals.sh","OriginalCompare.lean","Axioms.lean","read-lean.py"]:
    data=show(r2+name)
    if name.endswith(".sh") or name=="serial.py":
        data=data.replace(b"2600-r2",b"2600-r5").replace(b"cf482eae3b411769f6e7de4813453fdbf59e94ec",b"a4984f9c1204ea7bc6bc12c4c78be0175323e3f0").replace(b"09315a3c1862ce5947233cebb954d99804fa5e6f",b"c27f31d66244c15e1d5b1242970afff839edd47f")
        if name in ("targets.sh","original-check.sh","lean-check.sh"):
            data=data.replace(b"/targeted",b"/gate-$N/audited").replace(b"-ram/objects",b"-ram/gate-$N/audited/.lake/build/lib/lean")
    (d/name).write_bytes(data)


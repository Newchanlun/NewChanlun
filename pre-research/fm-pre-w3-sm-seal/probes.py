from pathlib import Path
import re,bisect
original=Path("Fm2596RhythmStmts.lean").read_text()
names=re.findall(r"^theorem (\S+)",original,re.M)
for t in ["rfl","decide","simp","omega","grind","aesop"]:
    s=Path(f"formal_math/Probe_{t}.lean").read_text()
    starts=[i for i,line in enumerate(s.splitlines(),1) if line.startswith("example ")]
    log=Path(f"probe_{t}.log").read_text()
    errors=[int(i) for i in re.findall(rf"^Probe_{t}\.lean:(\d+):\d+: error:", log,re.M)]
    assert all(i>=starts[0] for i in errors)
    failed={bisect.bisect_right(starts,i)-1 for i in errors}
    print(t, "单步成功",[(i+1,n) for i,n in enumerate(names) if i not in failed],"失败数",len(failed))

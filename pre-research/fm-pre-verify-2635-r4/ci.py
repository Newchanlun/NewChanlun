from pathlib import Path
import json,re
from git_check import B,H
def read(p): return json.loads(Path(p).read_text())
job=read("check.json"); run=read("run.json")
assert (job["app_id"],job["name"],job["id"],job["status"],job["conclusion"],job["head_sha"])==(15368,"formal-math-pr",147210821375,"completed","success",H)
assert (run["event"],run["databaseId"],run["headSha"],run["conclusion"])==("pull_request_target",47987319175,H,"success")
lines=[]
for raw in Path("job.log").read_text().splitlines():
    m=re.match(r'^formal-math-pr\t[^\t]*\t\S+ (FM(?:_CI (?:PREFLIGHT_OK|GREEN)| MODE| RUNNER| STEP [1-7]| RESULT) .+)$',raw)
    if m: lines.append(m[1])
assert len(lines)==12
assert lines[0]==f"FM_CI PREFLIGHT_OK mode=pr base={B} head={H}"
assert lines[1].startswith(f"FM MODE baseline trusted={B} base={B} head={H} ")
runner=next(x.split()[1] for x in Path("git-check.log").read_text().splitlines() if x.startswith("run.py "))
assert lines[2]==f"FM RUNNER blob={runner} from={B}:formal_math/verification/runner/run.py"
for i,line in enumerate(lines[3:10],1):
    assert re.match(f"FM STEP {i} [a-z]+ GREEN ",line)
assert lines[3].endswith("role=proof")
assert lines[9].endswith("180 个模块，3664 条锁行")
assert lines[10]=="FM RESULT GREEN 七步全绿"
assert lines[11]==f"FM_CI GREEN mode=pr base={B} head={H}"
print("\n".join(lines))

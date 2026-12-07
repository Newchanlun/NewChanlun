from pathlib import Path
import subprocess as sp, json, re, yaml, difflib
root=Path(__file__).resolve().parent
r1=root.parent/"fm-pre-verify-2620-r1"
clone="/var/tmp/verify-2620-r1"
mirror=str(root.parent/"pre-research-mirror-git")
base="dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7"
first="4e848488cffcc345963be9565e85a2dec3378778"
head="bfa12e3552f26941a7edb8b4edc5ffc0a3a0ac27"
mirror1="2610177d7bec9214642163bec6fc384dae4c3a7f"
def git(*args,repo=clone):
    return sp.check_output(["git","-C",repo,*args])
def blob(rev,path):
    return git("show",rev+":"+path)
def oid(rev):
    return git("rev-parse",rev).decode().strip()
assert oid(head+"^")==first and oid(first+"^")==base
assert git("merge-base",head,base).decode().strip()==base
patch=sp.check_output(["git","patch-id","--stable"],input=git("diff",base,head)).decode().split()[0]
assert patch=="55e80cc74ee21d2eb74adeff8a031ef6431d3086"
print("基线、首轮、返修的父子链成立；稳定补丁号",patch)
for name in ["阻断与替换.md","body.md","证据.lean","证据.log"]:
    assert git("show",mirror1+":pre-research/fm-pre-verify-2620-r1/"+name,repo=mirror)==(r1/name).read_bytes()
sent=(r1/"阻断与替换.md").read_text()
old1,old2=re.findall(r"^\*\*原句\*\*：(.*)$",sent,re.M)
new1,new2=re.findall(r"^\*\*替换句\*\*：(.*)$",sent,re.M)
hi="formal_math/HISTORY.md"; ya="formal_math/formalization.yaml"
shape=git("diff","--numstat",first,head).decode().splitlines()
assert shape==["1\t1\t"+hi,"1\t1\t"+ya]
for path in [hi,ya]:
    a,z=blob(first,path),blob(head,path)
    assert a.count(old1.encode())==1 and z.count(new1.encode())==1
    assert a.replace(old1.encode(),new1.encode())==z
    print(path,"原句唯一，按首轮替换句替换后整份文件与返修逐字节一致。")
history=blob(head,hi).decode().splitlines()
records=yaml.safe_load(blob(head,ya))
for label in ["B-7","B-27"]:
    rows=[r["history_revision"] for r in records if r["id"]==label]
    lines=[l.split("）：",1)[1].replace(chr(96),"") for l in history if l.startswith("- **"+label+"**")]
    assert rows==lines and len(rows)==1
    print(label,"YAML 解析后与 HISTORY 正文去反引号完全相同。")
rh="formal_math/Chan/Defs/Signal/RhythmTimeline.lean"
sl="formal_math/statement-lock.json"; dev=".github/devskim-reviewed-1488.json"
for name in [rh,sl,dev]:
    one,two=oid(first+":"+name),oid(head+":"+name)
    assert one==two
    print(name,"两头同一对象",two)
stats={p:(int(i),int(j)) for row in git("diff","--numstat",base,head).decode().splitlines() for i,j,p in [row.split("\t")]}
body=(root/"body.md").read_text()
oldbody=(r1/"body.md").read_text()
assert oldbody.count(old2)==1 and body.count(new2)==1 and old2 not in body
assert {p:(int(i),int(j)) for p,i,j in re.findall(r"^\| `([^`]+)`(?:（新增）)? \| (\d+) \| (\d+) \|$",body,re.M)}==stats
assert stats=={rh:(81,0),sl:(36,0),dev:(1,1),hi:(2,2),ya:(3,2)}
assert sorted(git("diff","--name-status",base,head).decode().splitlines())==sorted(("A" if f==rh else "M")+"\t"+f for f in stats)
(root/"正文差分.txt").write_text("".join(difflib.unified_diff(oldbody.splitlines(True),body.splitlines(True),fromfile="首轮正文",tofile="本轮正文")))
print("新头 numstat 与正文五行逐一相等；首轮正文的两种策略引导句已逐字替换。")
pre=(root/"precheck.log").read_text().strip()
assert pre=="PRECHECK GREEN OK "+head+" role=decl" and pre in body
print(pre)
checks={147036470299:"ci-ok",147036382937:"DevSkim",147036184231:"formal-math-pr"}
for number,name in checks.items():
    obj=json.loads((root/f"check-{number}.json").read_text())
    assert (obj["id"],obj["name"],obj["app_id"],obj["head_sha"],obj["status"],obj["conclusion"])==(number,name,15368,head,"completed","success")
run=json.loads((root/"run.json").read_text())
assert (run["databaseId"],run["event"],run["headSha"],run["status"],run["conclusion"])==(47935864731,"pull_request_target",head,"completed","success")
lines=re.findall(r"Z (FM(?:_CI PREFLIGHT_OK| MODE| RUNNER| STEP [1-7]| RESULT|_CI GREEN) [^\n]+)",(root/"hosted.log").read_text())
runner=oid(base+":formal_math/verification/runner/run.py")
assert len(lines)==12
assert lines[0]==f"FM_CI PREFLIGHT_OK mode=pr base={base} head={head}"
assert lines[1]==f"FM MODE baseline trusted={base} base={base} head={head} 受信代码取自基线"
assert lines[2]==f"FM RUNNER blob={runner} from={base}:formal_math/verification/runner/run.py"
for idx,kind in enumerate(["precheck","fetch","auditor","headers","shape","build","env"],1):
    assert lines[idx+2].startswith(f"FM STEP {idx} {kind} GREEN ")
assert lines[3].endswith("role=decl") and lines[9].endswith("151 个模块，3664 条锁行")
assert lines[10]=="FM RESULT GREEN 七步全绿" and lines[11]==f"FM_CI GREEN mode=pr base={base} head={head}"
(root/"七步.log").write_text("\n".join(lines)+"\n")
assert "no findings beyond the baseline" in (root/"devskim-summary.log").read_text()
print("托管事件、基线、头、受信对象、七步、锁行数及三个检查状态均匹配。")


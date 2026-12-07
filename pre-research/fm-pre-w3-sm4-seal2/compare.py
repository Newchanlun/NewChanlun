from pathlib import Path
import re
import subprocess as sp

def read(name):
    return Path(name).read_bytes()

old = read("RhythmTimelineF3.lean")
new = read("RhythmTimelineF4.lean")
mirror = "../pre-research-mirror-git"
commit = "894f38f8e4068461947aa7d81d44d27a53542eb9"
def original(path):
    return sp.check_output(["git", "-C", mirror, "show",
                            commit + ":pre-research/fm-pre-w3-sm4-review/" + path])
report = original("REPORT.md").decode()
assert original("formal_math/ChanTest/RhythmTimelineWitnesses.lean") == read("formal_math/ChanTest/RhythmTimelineWitnesses.lean")
assert original("formal_math/Extra.lean") == read("formal_math/Extra.lean")
before, after = re.search(r"3\. 阻断。15 至 16 原句：「(.*?)」替换：「(.*?)」", report).groups()
before = before.replace("传入的 ", "传入的\n").encode()
after = after.encode()
assert old.count(before) == 1
assert old.replace(before, after) == new
ref = "具体规则见 " + chr(96) + "rhythmAnchor?" + chr(96) + "。"
assert after + ref.encode() in new
def strip(data):
    comments = re.findall(rb"/-.*?-/", data, re.S)
    assert all(x.count(b"/-") == 1 for x in comments)
    s = re.sub(rb"/-.*?-/", b"", data, flags=re.S)
    assert all(t not in s for t in (b"/-", b"-/", b"--", b'"'))
    return s
assert strip(old) == strip(new)
print(f"首轮原句替换后全文逐字节相同，交叉引用保留。去注释后 {len(strip(new))} 字节相同。")

s3 = read("Fm2596TimelineStmts3.lean")
s4 = read("Fm2596TimelineStmts4.lean")
names = ["rhythmAnchor?_active_fallback", "active_representation_iff"]
left = s4
blocks = []
for name in names:
    needle = b"\ntheorem " + name.encode() + b" "
    assert left.count(needle) == 1
    at = left.index(needle)
    start = left.rindex(b"\n/--", 0, at)
    end = left.index(b" := by sorry\n", at) + len(b" := by sorry\n")
    blocks.append(left[at+1:end].split(b" := by sorry")[0].decode())
    left = left[:start] + left[end:]
assert left == s3
assert len(re.findall(rb"^theorem ", s4, re.M)) == 43
assert len(re.findall(rb"^def ", s4, re.M)) == 4
print("仅两处插入；移去两条和各自文档串后与 41 条原件逐字节相同。")
header = """module
public import Extra
public section
namespace Chan.Proofs.RhythmTimelineBasics
open Chan.Defs.Alt Chan.Defs.Signal Chan.Proofs.RhythmBasics
universe u
variable {P : Type u} [LinearOrder P]

"""
proofs = [""" := by
  have h0 : d.reorigin? 0 = some (T.zero d) := by
    simp [Decomposition.reorigin?, T.zero, Collide.reset]
  have eq : T.zero d = e := Option.some.inj (h0.symm.trans he)
  exact Extra.fallback d judge cut choose (eq ▸ bad)
""", """ := by
  exact Extra.range_iff d judge r
"""]
end = "".join("#print axioms " + n + "\n" for n in names)
Path("formal_math/SealTwo.lean").write_text(header + "\n".join(s+p for s,p in zip(blocks, proofs))
    + "\n" + end + "\nend Chan.Proofs.RhythmTimelineBasics\n")

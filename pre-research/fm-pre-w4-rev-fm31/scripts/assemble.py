import re
from pathlib import Path

def read(name):
    return Path(f"input-{name}.lean").read_text()

original = read("Fm31Stmts")
revised = read("Fm31Stmts.revised")
additions = read("Fm31Stmts.additions")
left, right = "end\n\nend Chan.Proofs.FractalBasics\n", "@[expose] public section\n\n"
assert revised.endswith(left) and additions.endswith(left)
helper = re.search(r"/-- 按分型输出序号.*?\n\n", original, re.S)[0]
raw_def = re.search(r"/-- 输入是原始 K 线，归并后按分型输出序号.*?\n\n", original, re.S)[0]
changed_raw_def = re.search(r"/-- 输入是原始 K 线，归并后按分型输出序号.*?\n\n", revised, re.S)[0]
revised = revised.replace(changed_raw_def, helper + raw_def)
endpoint = """
/-- 顶分型的极值价格是三根价格包络的上端，底分型的极值价格是下端。 -/
theorem fm31_localFractal_extreme_eq_endpoint (f : LocalFractal P) :
    f.extreme = (match f.kind with | .top => f.range.hi | .bottom => f.range.lo) := by sorry

"""
final = revised.removesuffix(left) + additions.split(right, 1)[1].removesuffix(left) + endpoint.lstrip("\n") + left
block = re.compile(r"(/-- .*? -/\n(?:theorem|def|abbrev) (\w+)[\s\S]*?)(?=\n\n|\Z)")
get = lambda src: {name: data for data, name in block.findall(src)}
old, new = get(original), get(final)
kept = set(old) & set(new)
assert len([n for n in kept if old[n].split("\n")[1].startswith("theorem ")]) == 7
assert all(old[n] == new[n] for n in kept)
assert len(re.findall(r"^theorem ", final, re.M)) == 18
Path("Fm31Stmts.lean").write_text(final)

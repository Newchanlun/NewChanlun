import hashlib
import re
import subprocess
from pathlib import Path

REPO = Path("/var/tmp/fm-pre-verify-2655-r2/NewChanlun")
BASE1 = "c0fee55a1bc7de5a157c81b8a39c31fadf63305e"
HEAD1 = "4c6eaaad7b45a932b32c9ea74e8132770e7f47f3"
REWORK = "43dc42ea1dcdefc17b0797dd9b1aa4af8d6680df"
BASE2 = "45472a75a0f72140f85ebdad99d4d9bc54fa38c6"
HEAD2 = "8eb020aa93b61554864f1bf0107e0cd1fa9e449e"
MAIN_NOW = "a06feb0796521f1967f36332409f061ce59fff92"
FM21_HEAD = "6ab9a63baeaefb14eb906e08dd6bd6d98b8c53fd"


def git(*args, text=True):
    res = subprocess.run(
        ["git", "--no-pager", *args],
        cwd=REPO,
        capture_output=True,
        check=True,
        text=text,
    )
    return res.stdout


print("=== 1. Patch-ID & Runner Blob ===")
diff_new = git("diff", BASE2, HEAD2, text=False)
pid = subprocess.run(
    ["git", "patch-id", "--stable"],
    input=diff_new,
    capture_output=True,
    check=True,
).stdout.decode().strip()
print(f"patch-id: {pid}")
run_py_blob = git("rev-parse", f"{BASE2}:formal_math/verification/runner/run.py").strip()
print(f"run.py blob at BASE2: {run_py_blob}")

print("\n=== 2. Rework Diff & Pure Merge ===")
raw_a = git("diff", "--raw", "-z", "--no-renames", "--no-abbrev", BASE1, REWORK, text=False)
raw_b = git("diff", "--raw", "-z", "--no-renames", "--no-abbrev", BASE2, HEAD2, text=False)
print(f"raw_a len={len(raw_a)} sha256={hashlib.sha256(raw_a).hexdigest()}")
print(f"raw_b len={len(raw_b)} sha256={hashlib.sha256(raw_b).hexdigest()}")
print(f"raw_a == raw_b: {raw_a == raw_b}")

rework_files = git("diff", "--name-only", HEAD1, REWORK).splitlines()
print(f"rework files ({len(rework_files)}): {rework_files}")

ltb_r1 = git("show", f"{HEAD1}:formal_math/Chan/Proofs/LevelTowerBasics.lean").splitlines()
ltb_r2 = git("show", f"{REWORK}:formal_math/Chan/Proofs/LevelTowerBasics.lean").splitlines()
ltb_h2 = git("show", f"{HEAD2}:formal_math/Chan/Proofs/LevelTowerBasics.lean").splitlines()
print(f"LTB line counts: HEAD1={len(ltb_r1)}, REWORK={len(ltb_r2)}, HEAD2={len(ltb_h2)}")
print(f"LTB REWORK == HEAD2: {ltb_r2 == ltb_h2}")
diff_lines = [i + 1 for i, (a, b) in enumerate(zip(ltb_r1, ltb_r2)) if a != b]
print(f"LTB changed 1-based line numbers (HEAD1 -> REWORK): {diff_lines}")

pr_paths = set(git("diff", "--name-only", BASE2, HEAD2).splitlines())
main_mid_paths = set(git("diff", "--name-only", BASE1, BASE2).splitlines())
main_after_paths = set(git("diff", "--name-only", BASE2, MAIN_NOW).splitlines())
print(f"PR paths ({len(pr_paths)}): {sorted(pr_paths)}")
print(f"BASE1..BASE2 paths ({len(main_mid_paths)}): {sorted(main_mid_paths)}")
print(f"Intersection(PR, BASE1..BASE2): {sorted(pr_paths & main_mid_paths)}")
print(f"formal_math/ in BASE1..BASE2: {sorted(p for p in main_mid_paths if p.startswith('formal_math/'))}")
print(f"formal_math/ in BASE2..MAIN_NOW: {sorted(p for p in main_after_paths if p.startswith('formal_math/'))}")

# Check other 6 files blob equality between HEAD1 and HEAD2
print("\n=== 2b. Other 6 files blob identity HEAD1 vs HEAD2 ===")
for p in sorted(pr_paths):
    b1 = git("rev-parse", f"{HEAD1}:{p}").strip()
    b2 = git("rev-parse", f"{HEAD2}:{p}").strip()
    print(f"  {p}: same={b1 == b2} ({b1[:12]} -> {b2[:12]})")

print("\n=== 3. Exact Line Comparison for B1 ===")
exp_1046 = "/-- 对任意塔快照函数 snap、历史 h、原始切点 j 与切点行下标 lo ≤ hi（第 k 个切点行是 (snap h).cuts[k]?，按本模块口径对应层号 k + 1），"
exp_1048 = "则第 lo 个切点行同样满足 cutPresent snap lo j h = true 且 Chan.Defs.Path.Confirmed (cutPresent snap lo j) h。"
act_1046 = ltb_h2[1045]
act_1048 = ltb_h2[1047]
print(f"Line 1046 actual  : {act_1046}")
print(f"Line 1046 expected: {exp_1046}")
print(f"Line 1046 EXACT MATCH: {act_1046 == exp_1046}")
print(f"Line 1048 actual  : {act_1048}")
print(f"Line 1048 expected: {exp_1048}")
print(f"Line 1048 EXACT MATCH: {act_1048 == exp_1048}")

print("\n=== 5. Regression checks on LTB & PR body ===")
text_h2 = "\n".join(ltb_h2) + "\n"
pub_thm = len(re.findall(r"^theorem\b", text_h2, re.M))
pub_def = len(re.findall(r"^(?:(?:@\[expose\]\s+)?(?:public\s+)?(?:noncomputable\s+)?)(?:def|abbrev)\b", text_h2, re.M))
priv_thm = len(re.findall(r"^private\s+theorem\b", text_h2, re.M))
priv_def = len(re.findall(r"^private\s+(?:noncomputable\s+)?(?:def|abbrev)\b", text_h2, re.M))
print(f"LTB counts at HEAD2: lines={len(ltb_h2)}, pub_thm={pub_thm}, pub_def={pub_def}, priv_thm={priv_thm}, priv_def={priv_def}")

forbid_re = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|extern|implemented_by|partial|set_option)\b|#eval\b|^import\s+Mathlib\s*$", re.M)
forbid_hits = forbid_re.findall(text_h2)
print(f"LTB forbidden hits at HEAD2: {forbid_hits}")

def strip_docs(s: str) -> str:
    s = re.sub(r"/--.*?-\/", "", s, flags=re.S)
    s = re.sub(r"/-!.*?-\/", "", s, flags=re.S)
    return "\n".join(line for line in s.splitlines() if line.strip())

fm21_text = git("show", f"{FM21_HEAD}:formal_math/Chan/Proofs/LevelTowerBasics.lean")
print(f"LTB stripped(HEAD2) == stripped(FM21_HEAD): {strip_docs(text_h2) == strip_docs(fm21_text)}")

# Count docstring blocks changed between FM21_HEAD and HEAD2
doc_re = re.compile(r"(/--.*?-\/|/-!.*?-\/)", flags=re.S)
docs_fm21 = doc_re.findall(fm21_text)
docs_h1 = doc_re.findall("\n".join(ltb_r1) + "\n")
docs_h2 = doc_re.findall(text_h2)
print(f"Doc block counts: FM21={len(docs_fm21)}, HEAD1={len(docs_h1)}, HEAD2={len(docs_h2)}")
changed_h1 = sum(1 for a, b in zip(docs_fm21, docs_h1) if a != b)
changed_h2 = sum(1 for a, b in zip(docs_fm21, docs_h2) if a != b)
changed_h1_h2 = [i for i, (a, b) in enumerate(zip(docs_h1, docs_h2)) if a != b]
print(f"Doc blocks changed vs FM21: HEAD1={changed_h1}, HEAD2={changed_h2}; changed HEAD1->HEAD2 indices={changed_h1_h2}")

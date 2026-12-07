import re
from pathlib import Path

frozen = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-rhythm/Fm2596RhythmFrozen.lean").read_text()
actual = Path("/Volumes/AgentStorage/fm/work/w3-rhythm-proof/formal_math/Chan/Proofs/RhythmBasics.lean").read_text()

def extract_thms(text):
    sigs = {}
    for m in re.finditer(r'(?m)^theorem\s+(\S+)(.*?):=\s*by', text, re.S):
        name, sig = m.group(1), m.group(2)
        sigs[name] = re.sub(r'\s+', ' ', sig).strip()
    return sigs

fsigs = extract_thms(frozen)
asigs = extract_thms(actual)

print(f"Frozen theorems: {len(fsigs)}, Actual public theorems: {len(asigs)}")
assert set(fsigs.keys()) == set(asigs.keys()), f"Diff keys: {set(fsigs.keys()) ^ set(asigs.keys())}"
for name in fsigs:
    if fsigs[name] != asigs[name]:
        print(f"MISMATCH in {name}:\n  FROZEN: {fsigs[name]}\n  ACTUAL: {asigs[name]}")
        raise SystemExit(1)
print("ALL 17 THEOREM SIGNATURES MATCH CHARACTER-FOR-CHARACTER!")

# Check rhythmStep and thirdOn verbatim
f_defs = frozen[frozen.index("/-! ## 辅助定义 -/"):frozen.index("/-! ## 构造的结局 -/")].strip()
a_defs = actual[actual.index("/-! ## 辅助定义 -/"):actual.index("\nend\n\nprivate def outcomeEvent")].strip()
assert f_defs == a_defs, f"Defs mismatch:\nFROZEN:\n{f_defs}\nACTUAL:\n{a_defs}"
print("BOTH HELPER DEFS MATCH VERBATIM!")

# Check public decls count (lines starting with def/theorem/inductive/structure/abbrev without private)
pub_decls = re.findall(r'(?m)^(def|theorem|inductive|structure|abbrev)\s+(\S+)', actual)
print(f"Total public decls ({len(pub_decls)}): {[x[1] for x in pub_decls]}")
assert len(pub_decls) == 19

# Check banned docstring words
banned = ["全部", "均", "仅当", "最小", "主干已有", "本 PR", "——", "—"]
for m in re.finditer(r'/--(.*?)-/', actual, re.S):
    doc = m.group(1)
    for w in banned:
        if w in doc:
            print(f"BANNED WORD {w!r} in doc: {doc.strip()}")
            raise SystemExit(1)
print("NO BANNED WORDS IN DOCSTRINGS!")

# Check no forbidden Lean constructs
forbad = ["axiom ", "sorry", "admit", "native_decide", "unsafe ", "extern", "implemented_by", "partial ", "set_option linter", "#eval"]
for w in forbad:
    if w in actual:
        print(f"FORBIDDEN CONSTRUCT {w!r} found!")
        raise SystemExit(1)
print("NO FORBIDDEN LEAN CONSTRUCTS!")

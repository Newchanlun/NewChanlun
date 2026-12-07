import re
from pathlib import Path

collide = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-rhythm/Collide.lean").read_text()
draft = Path("/Volumes/AgentStorage/fm/work/w3-rhythm-proof/formal_math/Chan/Proofs/RhythmBlindDraft.lean").read_text()
hands = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-rhythm/Hands.lean").read_text()
wit = Path("/Volumes/AgentStorage/fm/work/w3-rhythm-proof/formal_math/ChanTest/RhythmWitnesses.lean").read_text()

def strip_docs_and_headers(s):
    s = re.sub(r'/--.*?-/', '', s, flags=re.S)
    s = re.sub(r'/-!.*?-/', '', s, flags=re.S)
    return s

# Check Hands.lean vs RhythmWitnesses.lean (everything after `set_option maxRecDepth 16384` up to `end`)
h_body = strip_docs_and_headers(hands.split("set_option maxRecDepth 16384", 1)[1].rsplit("end HandCases", 1)[0])
w_body = strip_docs_and_headers(wit.split("set_option maxRecDepth 16384", 1)[1].rsplit("end ChanTest.RhythmWitnesses", 1)[0])

h_norm = [l.strip() for l in h_body.splitlines() if l.strip()]
w_norm = [l.strip() for l in w_body.splitlines() if l.strip()]
assert h_norm == w_norm, f"Hands mismatch!\nH: {h_norm}\nW: {w_norm}"
print(f"Hands.lean vs RhythmWitnesses.lean: 100% IDENTICAL ({len(w_norm)} non-empty code lines)!")

# Check Collide.lean F section vs RhythmBlindDraft.lean F section
c_f = strip_docs_and_headers(collide.split("variable {P : Type u} [LinearOrder P]", 1)[1].split("end Chan.Defs.Signal.F", 1)[0])
d_f = strip_docs_and_headers(draft.split("/-! ## 甲方稿定义 -/", 1)[1].split("/-! ## 对应映射 -/", 1)[0])
cf_norm = [l.strip() for l in c_f.splitlines() if l.strip()]
df_norm = [l.strip() for l in d_f.splitlines() if l.strip()]
assert cf_norm == df_norm, f"Collide F mismatch!\nC: {cf_norm}\nD: {df_norm}"
print(f"Collide.lean F section vs RhythmBlindDraft.lean: 100% IDENTICAL ({len(df_norm)} non-empty code lines)!")

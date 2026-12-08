import re, sys

frozen_path = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm21/Fm21Frozen.lean"
impl_path = "/var/tmp/fm-pre-w4-l1-fm21/repo/formal_math/Chan/Proofs/LevelTowerBasics.lean"
wit_frozen = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm21/Fm21Witnesses.lean"
wit_impl = "/var/tmp/fm-pre-w4-l1-fm21/repo/formal_math/ChanTest/LevelTowerWitnesses.lean"

with open(frozen_path) as f:
    frozen = f.read()
with open(impl_path) as f:
    impl = f.read()
with open(wit_impl) as f:
    wimpl = f.read()

# 1. Check forbidden tokens
forbidden = [
    r'\baxiom\b', r'\bsorry\b', r'\badmit\b', r'\bnative_decide\b',
    r'\bunsafe\b', r'\bextern\b', r'\bimplemented_by\b', r'\bpartial\b',
    r'set_option\s+linter', r'#eval\b'
]
for name, txt in [("LevelTowerBasics.lean", impl), ("LevelTowerWitnesses.lean", wimpl)]:
    for pat in forbidden:
        # strip docstrings/comments? No, check raw text first
        ms = re.findall(pat, txt)
        if ms:
            print(f"FORBIDDEN in {name}: {pat} -> {ms}")

# 2. Extract public decls in impl
lines = impl.splitlines()
in_pub = False
pub_decls = []
for idx, line in enumerate(lines, 1):
    s = line.strip()
    if s in ("@[expose] public section", "public section"):
        in_pub = True
        continue
    if s == "end":
        in_pub = False
        continue
    if in_pub and re.match(r'^(theorem|def|abbrev|lemma|structure|inductive|class)\s+', s):
        pub_decls.append((idx, s.split()[0], s.split()[1]))

print("Public decls in LevelTowerBasics.lean:", pub_decls)

# 3. Extract exact signatures & docstrings from frozen and check exact substring match in impl
# Split frozen by top-level docstrings before theorem/def
blocks = re.findall(r'(/--.*?-/)\n((?:theorem|def)\s+\w+.*?)(?=\n\n/--|\n\nend )', frozen, re.S)
print(f"Frozen blocks found: {len(blocks)}")
for doc, body in blocks:
    if body.startswith("def "):
        expected = doc + "\n" + body.strip()
        ok = expected in impl
        name = body.split()[1]
        print(f"  def {name}: exact_match={ok}")
        if not ok:
            print("    EXPECTED:", repr(expected))
    else:
        # theorem: everything up to `:= by`
        sig = body.split(":= by")[0] + ":= by"
        expected = doc + "\n" + sig
        ok = expected in impl
        name = body.split()[1]
        print(f"  theorem {name}: exact_match={ok}")
        if not ok:
            print("    EXPECTED:", repr(expected))

# 4. Compute proof line counts for the 8 theorems in LevelTowerBasics.lean
thm_names = [
    "realized_stage_alternates_iff_odd_nonlast",
    "valid_tower_threefold_and_base_width",
    "stage_segment_eq_direct_coarsen",
    "local_canonical_restart_cuts_iff",
    "realized_stage_seam",
    "confirmed_present_cut_descends",
    "parent_has_unique_rightmost_descendant",
    "empty_canonical_iff_all_valid_empty",
]
print("\nTheorem line ranges and proof body line counts:")
for i, name in enumerate(thm_names):
    m = re.search(rf'^theorem {name}\b', impl, re.M)
    start_line = impl[:m.start()].count('\n') + 1
    by_idx = impl.index(':= by\n', m.start())
    body_start = impl[:by_idx].count('\n') + 2
    # find end: next blank line + /-- or end
    rest = impl[by_idx + len(':= by\n'):]
    end_m = re.search(r'\n\n(?:/--|end\b)', rest)
    body_text = rest[:end_m.start()]
    body_lines = body_text.count('\n') + 1
    print(f"  {name}: start={start_line}, body_start={body_start}, proof_lines={body_lines}")

print(f"\nLine counts: LevelTowerBasics.lean={len(lines)}, LevelTowerWitnesses.lean={len(wimpl.splitlines())}")

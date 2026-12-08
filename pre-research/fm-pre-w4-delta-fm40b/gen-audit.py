from pathlib import Path
import re

task = Path("/var/tmp/fm-pre-w4-delta-fm40b")
p = task / "StructImpulseBasics.lean"
names = ("endpoint_trilemma", "cutAdditive_all_singles_zero", "single_scopes_agree_on_local",
         "inside_profile", "sumSingles_profile", "incoming_profile", "fixed_rest_profile",
         "compensated_profile", "incoming_at_first", "incoming_same_value_iff")
tactics = ("rfl", "decide", "simp", "omega", "grind", "aesop")
source = p.read_text().replace("public import Chan.Defs.Dynamics.StructImpulse",
    "public import Chan.Defs.Dynamics.StructImpulse\nimport Aesop")
for name in names:
    pattern = rf"(?ms)^theorem {name}\b.*? := by sorry"
    match = re.search(pattern, source)
    assert match, name
    header = re.sub(rf"^theorem {name}", "example", match[0]).removesuffix(" := by sorry")
    probes = []
    for tactic in tactics:
        probes.append(f'''set_option maxHeartbeats 50000 in
{header} := by
  first
  | {tactic}; done
  | fail "未关闭：{name} / {tactic}"
''')
    insert_at = match.start()
    doc = re.search(r"(?s)/--(?:(?!-/).)*-/\s*$", source[:insert_at])
    if doc:
        insert_at = doc.start()
    source = source[:insert_at] + "\n".join(probes) + "\n" + source[insert_at:]
(task / "Probe.lean").write_text(source)

w = ("inside_cut_fails_both", "summed_singles_separate", "incoming_separates_scopes",
     "fixed_rest_fails_both", "compensated_zero_separates",
     "raw_unimodal_positive_peak_is_insufficient", "common_branch_nontrivial",
     "dip_formula_closed", "uniform_gap_closed", "caseBPathReadings", "caseCPathReadings",
     "caseB_original_comparators", "caseC_original_comparators")
(task / "Audit.lean").write_text("import ChanTest.StructImpulseWitnesses\n\n" +
    "\n".join(f"#print axioms ChanTest.StructImpulseWitnesses.{n}" for n in w)+"\n")

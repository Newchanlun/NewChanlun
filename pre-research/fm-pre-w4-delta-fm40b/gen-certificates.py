from pathlib import Path

task = Path("/var/tmp/fm-pre-w4-delta-fm40b")
lines = ["""import ChanTest.StructImpulseWitnesses
import Mathlib.Tactic.Linarith

namespace DeltaCertificate
open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Proofs.StructImpulseBasics ChanTest.StructImpulseWitnesses

def bent (d : Dir) (a b : Nat) (h : a < b) (p q : ℚ) : ImpulseLeg :=
  let s := Seg.ofBounds d ⟨min p q - 1, max p q + 1, by
      have hm : min p q ≤ max p q := min_le_max
      linarith⟩ ⟨a,b,Nat.le_of_lt h⟩ p q
    ⟨by have hp := min_le_left p q; linarith, by have hp := le_max_left p q; linarith⟩
    ⟨by have hq := min_le_right p q; linarith, by have hq := le_max_right p q; linarith⟩
  ⟨s, DirectedEndpoints.fromSeg s, h⟩

theorem zeros_reachable (d : Dir) (test : Option (ImpulseLeg → ℚ)) :
    WindowLocal (fun _ _ => 0) ∧ CutAdditive d (fun _ _ => 0) ∧
      SingleZero test (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v w; rfl
  · intro u w a b h; change (0 : ℚ) = 0 + 0; decide +kernel
  · intro u w hw ht; rfl
"""]
names = ["zeros_reachable"]
for d, p, q, r, t, z0, z1 in (("up",2,0,"1/2","7/2","-1","0"),
                                ("down",-2,0,"-1/2","-7/2","1","0")):
    sign = d
    anti = "down" if d=="up" else "up"
    a, b, h, x = [f"{n}_{d}" for n in ("first", "last", "extra", "pair")]
    A, B = f"(single {a})", f"(single {b})"
    lines.append(f"""
def {a} := bent .{d} 2 3 (by decide) ({p}) ({q})
def {b} := bent .{anti} 4 7 (by decide) ({r}) ({t})
def {h} := bent .{d} 7 8 (by decide) ({z0}) ({z1})
def {x} : ImpulseWindow := ⟨{a}, [{b}], by decide +kernel⟩
def triple_{d} : ImpulseWindow := ⟨{a}, [{b},{h}], by decide +kernel⟩
theorem triple_values_{d} :
    speeds .{d} triple_{d} = [-2,1,1] ∧
    impulseZero .endpointDiff .{d} (-1/2) triple_{d} = 3/2 ∧
    impulseZero .posVar .{d} (-1/2) triple_{d} = 3 := by decide +kernel

theorem sum_{d} (test : Option (ImpulseLeg → ℚ)) :
    ¬ SingleZero test (sumSingles .{d}) := by
  intro hz
  cases test with
  | none =>
    have he := hz 0 {B} rfl trivial
    exact (by decide +kernel : sumSingles .{d} 0 {B} ≠ 0) he
  | some s =>
    have he := hz (s {b}) {B} rfl rfl
    exact (by decide +kernel : sumSingles .{d} 0 {B} ≠ 0) he

theorem comp_{d} (s : ImpulseLeg → ℚ) :
    ¬ WindowLocal (compensated .{d} s) := by
  intro hl
  have he := hl 0 (-2) {B}
  have h0 : impulseZero .endpointDiff .{d} 0 {B} = 1 := by decide +kernel
  have h1 : impulseZero .endpointDiff .{d} (-2) {B} = 3 := by decide +kernel
  unfold compensated at he
  rw [h0,h1] at he
  linarith
""")
    names += [f"triple_values_{d}", f"sum_{d}", f"comp_{d}"]
    for k in ("endpointDiff","posVar"):
        s = f"{k}_{d}"
        ki = f"impulseIn .{k} .{d}"
        kz = f"impulseZero .{k} .{d}"
        fixed = f"{kz} 0"
        lines.append(f"""
theorem inside_cut_{s} : ¬ CutAdditive .{d} (fun _ => {ki}) := by
  intro ha
  have he := ha 0 {x} {A} {B} ⟨rfl,rfl⟩
  exact (by decide +kernel : {ki} {x} ≠ {ki} {A} + {ki} {B}) he

theorem from_rest_cut_{s} : ¬ CutAdditive .{d} (fun _ => {fixed}) := by
  intro ha
  have he := ha 0 {x} {A} {B} ⟨rfl,rfl⟩
  exact (by decide +kernel : {fixed} {x} ≠ {fixed} {A} + {fixed} {B}) he

theorem from_rest_single_{s} (test : Option (ImpulseLeg → ℚ)) :
    ¬ SingleZero test (fun _ => {fixed}) := by
  intro hz
  have hn : {fixed} {B} ≠ 0 := by decide +kernel
  cases test with
  | none => exact hn (hz 0 {B} rfl trivial)
  | some f => exact hn (hz (f {b}) {B} rfl rfl)

theorem incoming_bad_{s} : ¬ WindowLocal ({kz}) ∧ ¬ SingleZero none ({kz}) := by
  constructor
  · intro hl
    exact (by decide +kernel : {kz} 0 {B} ≠ {kz} (-2) {B}) (hl 0 (-2) {B})
  · intro hz
    exact (by decide +kernel : {kz} 0 {B} ≠ 0) (hz 0 {B} rfl trivial)
""")
        names += [f"{n}_{s}" for n in ("inside_cut","from_rest_cut","from_rest_single","incoming_bad")]
lines.append("\n".join("#print axioms " + n for n in names))
lines.append("end DeltaCertificate")
(task / "Certificates.lean").write_text("\n".join(lines)+"\n")

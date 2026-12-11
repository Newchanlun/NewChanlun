import Cone
open SectorTree QSC
namespace Multi.Patch
set_option maxRecDepth 24000
open Fast Criterion
attribute [local irreducible] tall short
theorem twoGates (ok : GridOK) {v : Tape} (h : Cone v) :
    sig v = if strict v then tall else short := by
  obtain ⟨r,hr,a,b,ha,hb,rfl⟩ := h
  rw [scaled _ _ hr,classify ok ha hb]
  have he : strict (fun i => r*boxTape a b i) ↔ 32<a ∧ 32<b := by
    have h96 : boxTape a b 96 = 32 := val96
    have h180 : boxTape a b 180 = a := rfl
    have h228 : boxTape a b 228 = b := rfl
    simp only [strict,h96,h180,h228,mul_lt_mul_iff_of_pos_left hr]
  simp [cls,he]
theorem distinct : tall ≠ short := by
  intro h
  exact (by decide : (some .separatedUp : Option Chan.Defs.Order.RelPos) ≠ some .expansionUp)
    (labelTall.symm.trans ((congrArg (fun (s : Signature) => s.full.branch) h).trans labelShort))
theorem patchBranch (ok : GridOK) {v : Tape} (h : Cone v) :
    br v = if strict v then some .separatedUp else some .expansionUp := by
  change ChanLab.Fin.Xidx.fullBranch _ = _
  rw [←native_branch]; change (sig v).full.branch = _
  rw [twoGates ok h]; split <;> first | exact labelTall | exact labelShort
theorem strictClosed : Closed strict := by
  intro n w hw f h; exact ⟨keepLT hw f (fun i => (h i).1),keepLT hw f (fun i => (h i).2)⟩
/-- Exact path for the disjunctive branch: its complement (both tests strict) is convex. -/
theorem expansionDownTree (ok : GridOK) : Down Cone br (some .expansionUp) := by
  apply (descentCriterion Cone coneClosed br _).2
  intro n w hw f h
  have d := coneClosed w hw f (fun i => (h i).1)
  have st := strictClosed w hw f (fun i => by
    by_contra hn; exact (h i).2 (by rw [patchBranch ok (h i).1,ite_eq_right hn]))
  exact ⟨d,by rw [patchBranch ok d,ite_eq_left st]; decide⟩
theorem fullSignatureDownTree (ok : GridOK) : Down Cone sig short := by
  apply (descentCriterion Cone coneClosed sig _).2
  intro n w hw f h
  have d := coneClosed w hw f (fun i => (h i).1)
  have st := strictClosed w hw f (fun i => by
    by_contra hn; exact (h i).2 (by rw [twoGates ok (h i).1,ite_eq_right hn]))
  exact ⟨d,by rw [twoGates ok d,ite_eq_left st]; exact distinct⟩
end Multi.Patch

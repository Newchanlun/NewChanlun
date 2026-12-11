import Counter
import ReplayWord
import Criterion
open SectorTree QCert QSC
namespace Multi.Permit
open Logged Fast Criterion
def piv := (result.getD none).getD []
theorem replays : Prog.replay program log = some (some piv) := by
  have e := validReplay
  unfold ready at e
  cases h : result with
  | none => simp [h] at e
  | some p =>
    cases p with
    | none => simp [h] at e
    | some ks => change result = _; rw [h]; simp [piv,h]
def pairs : List (Tick × Tick) := [(16,52),(52,4),(4,96),(96,144),(52,180),(180,144),(52,228),(228,144)]
def positive (v : Tape) := ∀i, 0<v i
def background (v : Tape) := pairs.all fun (a,b) => decide (v a < v b)
def vote (v : Tape) := Prog.verify (orc v) program log = some (some piv)
def Domain (v : Tape) := positive v ∧ background v=true ∧ vote v
theorem voteIff (v : Tape) : vote v ↔ Prog.holds (orc v) log=true := by
  unfold vote Prog.verify
  by_cases h : Prog.holds (orc v) log=true <;> simp [h,replays]
theorem domainClosed : Closed Domain := by
  intro n w hw f hf
  refine ⟨fun t => Finset.sum_pos (fun i _ => mul_pos (hw i) ((hf i).1 t)) Finset.univ_nonempty,?_,?_⟩
  · apply List.all_eq_true.mpr
    rintro ⟨a,b⟩ e
    apply decide_eq_true
    exact keepLT hw f (fun i => of_decide_eq_true (List.all_eq_true.mp (hf i).2.1 _ e))
  · exact keepWord hw f _ _ _ (fun i => (hf i).2.2)
def ibg (z : Tick → ℤ) := pairs.all fun (a,b) => decide (z a < z b)
def ipos (z : Tick → ℤ) := times.all fun i => decide (0<z i)
def icheck (z : Tick → ℤ) (l : Prog.Log (Query Tick)) := Prog.holds (oracle (pointBar z)) l
theorem fromInt {z : Tick → ℤ} {v : Tape} (h : ∀ i,money (z i)=v i)
    (hp : ipos z = true) (hb : ibg z = true) (hl : icheck z log = true) : Domain v := by
  have order : Weak z v := fun i j => by rw [←h i, ←h j]; exact (emb.le_iff _ _).symm
  refine ⟨?_,?_,(voteIff v).2 ?_⟩
  · intro i; rw [←h i]
    have p : 0<z i := of_decide_eq_true (List.all_eq_true.mp hp i (List.mem_finRange i))
    exact div_pos (by exact_mod_cast p) (by decide +kernel)
  · apply List.all_eq_true.mpr
    rintro ⟨a,b⟩ e
    have p : z a < z b := of_decide_eq_true (List.all_eq_true.mp hb _ e)
    exact decide_eq_true (lt_of_not_ge (fun hn => (not_le_of_gt p) ((order b a).mpr hn)))
  · change Prog.holds (oracle (pointBar v)) log = true
    rw [←sameOracle order]; exact hl
/-- Leaves 0,1 are the first genuine branch flip; leaves 2..5 span the square.
    Last member supports the signature-only control. -/
def sources := [iA,iB,small 2540 2540,small 2540 2580,small 2580 2540,small 2580 2580,patched right 2480 2880]
end Multi.Permit

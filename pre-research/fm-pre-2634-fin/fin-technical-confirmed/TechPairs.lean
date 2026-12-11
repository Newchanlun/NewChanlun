module
public import TechGeometry
import Mathlib.Tactic
namespace FinTechnical
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Dynamics Chan.Defs.Signal
open Chan.Proofs.CenterBasics ChanLab.Signal ConfirmedTick
@[expose] public section

theorem pairBlock {xs : List S} (sh : Shape xs) {p q : Center ℚ}
    (pc : xs.extract p.start p.stop = p.cover) (qc : xs.extract q.start q.stop=q.cover)
    (fs : firstSeedIn xs p.stop xs.length=some q.start) : BlocksPair xs p q := by
  intro d b l eb el gap sep prog
  have small := shortLead sh fs
  have next : q.start=p.stop+1 := by omega
  have same : l=b := by rw [show q.start-1=p.stop by omega,eb] at el; exact (Option.some.inj el).symm
  subst l
  have bound := (List.getElem?_eq_some_iff.mp eb).1
  have len : p.start+3 ≤ p.stop := by simp [Center.stop,Center.cover]
  let v := xs[p.stop-2]'(by omega)
  let x := xs[p.stop-1]'(by omega)
  have hv : xs[p.stop-2]?=some v := List.getElem?_eq_getElem (by omega)
  have hx : xs[p.stop-1]?=some x := List.getElem?_eq_getElem (by omega)
  have mem {k : Nat} {s : S} (lo : p.start ≤ k) (hi : k<p.stop) (cell : xs[k]?=some s) : s ∈ p.cover := by
    rw [←pc]; apply List.mem_of_getElem? (i:=k-p.start)
    simpa [List.extract,List.getElem?_take,show k-p.start<p.stop-p.start by omega,List.getElem?_drop,
      show p.start+(k-p.start)=k by omega] using cell
  have vals (k : Nat) (hk : k<q.stop-q.start) : xs[q.start+k]?=q.cover[k]? := by
    rw [←qc,List.extract,List.getElem?_take,ite_eq_left hk,List.getElem?_drop]
  have eqA : xs[q.start]?=some q.a := by simpa [Center.cover] using vals 0 (by simp [Center.stop,Center.cover])
  have eqB : xs[q.start+1]?=some q.b := by simpa [Center.cover] using vals 1 (by simp [Center.stop,Center.cover])
  have vx := linkAt sh (p.stop-2) hv (b:=x) (by rwa [show p.stop-2+1=p.stop-1 by omega])
  have xb := linkAt sh (p.stop-1) hx (b:=b) (by rwa [show p.stop-1+1=p.stop by omega])
  have ba := linkAt sh p.stop eb (b:=q.a) (next ▸ eqA)
  have ab := linkAt sh q.start eqA eqB
  have triple := earlier d (mem (by omega) (by omega) hv) (mem (by omega) (by omega) hx)
    vx xb ba ab (sh.moves _ (List.mem_of_getElem? hx)) (sh.moves _ (List.mem_of_getElem? eb))
    (sh.moves _ (List.mem_of_getElem? eqA)) sep prog
  have no := (firstSeedIn_some_info fs).2.2.2 p.stop le_rfl gap
  rw [next] at eqA eqB
  simp [CanSeedCenter,eb,eqA,eqB,triple] at no

theorem realGreedy {xs : List S} (sh : Shape xs) (pos : Nat) :
    (greedyCenters .maxExt xs pos xs.length).IsChain (BlocksPair xs) := by
  generalize fuel : xs.length-pos=n
  induction n using Nat.strong_induction_on generalizing pos with
  | ind n rec =>
    rw [greedyCenters]
    split
    · simp
    · rename_i s seed; dsimp only; split
      · simp
      · rename_i p wp; split
        · rename_i inc
          let stop := centerStop .maxExt xs s xs.length
          have size := firstSeedIn_some_info seed
          have less : xs.length-stop < xs.length-pos := by
            have bounds := (win_fields_exact wp).2.2.2.2; dsimp [stop]; omega
          have ih := rec (xs.length-stop) (by omega) stop rfl
          have sp := (win_fields_exact wp).2.1
          have pc : xs.extract p.start p.stop=p.cover := by
            obtain ⟨st,en,c,_⟩ := win_fields_exact wp; simpa [st,en] using c
          cases eq : greedyCenters .maxExt xs stop xs.length with
          | nil => simp
          | cons q rest =>
            have ⟨fs,qc⟩ := greedyHead (show (greedyCenters .maxExt xs stop xs.length).head?=some q by rw [eq]; rfl)
            rw [eq] at ih
            exact List.isChain_cons_cons.mpr ⟨pairBlock sh pc qc (by simpa only [sp] using fs),ih⟩
        · simp

end
end FinTechnical

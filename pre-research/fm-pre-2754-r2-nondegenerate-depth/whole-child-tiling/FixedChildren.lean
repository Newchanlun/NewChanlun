import FixedLaw
import ConfirmedCover
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanLab.Tower
namespace R2.Whole
universe u
variable {P : Type u} [LinearOrder P] {xs : List (Seg P)}
private theorem walk_children {r : BlockRule.{u}} (seeded : LawSeeded r) (k : Nat) (fs : List (Finished xs)) :
    ∀ (cs past : List Nat) (a : Nat), confirmedWalk r k xs past a=cs →
      fs.map (fun f=>(f.first,f.stop))=(a::cs).zip cs → ∀ f∈fs,f.centers≠[] := by
  induction fs with
  | nil=>simp
  | cons b rest ih=>
    intro cs past a row eq f fam
    cases cs with
    | nil=>simp at eq
    | cons j tail=>
      rcases confirmedWalk_cases r k xs past a with emp|⟨t,win,_,step⟩
      · simp [row] at emp
      rw [row] at step; obtain ⟨rfl,tailEq⟩:=List.cons.inj step
      simp only [List.map_cons,List.zip_cons_cons,List.cons.injEq,Prod.mk.injEq] at eq
      rcases List.mem_cons.mp fam with rfl|mem
      · obtain ⟨sc,hm⟩:=winner_mem r k xs win
        obtain ⟨_,_,score⟩:=mem_ends r k xs hm
        exact R2.Atomize.nonempty_of_rank seeded (past:=past) (k:=k) (i:=a) (j:=j) eq.1.1 eq.1.2 (by simp [score])
      · exact ih _ (a::past) j tailEq.symm eq.2 f mem

theorem confirmed_fixed_iff {r : BlockRule.{u}} (seeded : LawSeeded r) (k : Nat)
    (fs : List (Finished xs)) (actual : fs.map (fun f=>(f.first,f.stop))=(marks r k xs).zip (confirmedRow r k xs)) :
    FixedCover xs fs ↔ ∀ c∈fs,(classifyTrend c).isSome=true :=
  fixed_feasible_iff fs (walk_children seeded k fs _ [] 0 rfl actual)
#print axioms confirmed_fixed_iff
end R2.Whole

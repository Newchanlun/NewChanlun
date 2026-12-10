import DirectionalRead
import Chan.Proofs.CanonicalTowerExistence
namespace R2.Directional
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open ChanLab.Tower ChanLab.Signal
universe u
variable {P : Type u} [LinearOrder P]

def readPairs (pol : CenterPolicy) (xs : List (Seg P)) : Nat → List Nat → List (Option Marked)
  | _,[] => []
  | a,j::js => mark pol xs a j :: readPairs pol xs j js

def rowRead (pol : CenterPolicy) (xs : List (Seg P)) (k : Nat := 0) :=
  readPairs pol xs 0 (confirmedRow (carryNineRule CarryNineParams.default) k xs)

theorem row_success (pol : CenterPolicy) (xs : List (Seg P)) (k : Nat) :
    ∀ m ∈ rowRead pol xs k, m.isSome = true := by
  let r := carryNineRule CarryNineParams.default
  have walk : ∀ (cs past : List Nat) (a : Nat), confirmedWalk r k xs past a = cs →
      ∀ m ∈ readPairs pol xs a cs, m.isSome = true := by
    intro cs; induction cs with
    | nil => simp [readPairs]
    | cons j js ih =>
      intro past a eq m hm
      rcases confirmedWalk_cases r k xs past a with empty|⟨t,win,_,step⟩
      · simp [eq] at empty
      rw [eq] at step
      obtain ⟨rfl,tail⟩ := List.cons.inj step
      obtain ⟨sc,hm'⟩ := winner_mem r k xs win
      obtain ⟨_,_,hscore⟩ := mem_ends r k xs hm'
      rcases List.mem_cons.mp hm with rfl|later
      · obtain ⟨q,hq,_⟩ := ranked_read_total pol xs a j (k:=k) (past:=past) (by change (r.rank k xs past a j).isSome = true; simp [hscore])
        simp [mark,hq]
      · exact ih (a::past) j tail.symm m later
  exact walk _ [] 0 rfl

theorem stableRow (pol : CenterPolicy) {xs ys : List (Seg P)} (pre : xs <+: ys) (k : Nat) :
    rowRead pol xs k <+: rowRead pol ys k := by
  let r := carryNineRule CarryNineParams.default
  have both := confirmedRow_mono carryNine_default_interfaceLaws carry_det k pre
  have geo := confirmedWalk_geometry r k xs [] 0 (Nat.zero_le _)
  have inductionStep : ∀ (cs ds : List Nat) (a : Nat), cs <+: ds → (∀ j ∈ cs, j ≤ xs.length) →
      readPairs pol xs a cs <+: readPairs pol ys a ds := by
    intro cs; induction cs with
    | nil => simp [readPairs]
    | cons j js ih =>
      intro ds a hp bd
      obtain ⟨tail,rfl⟩ := hp
      simp only [List.cons_append,readPairs,List.cons_prefix_cons]
      exact ⟨stableMark pol pre a j (bd j List.mem_cons_self),
        ih _ j (List.prefix_append _ _) (fun z hz => bd z (List.mem_cons_of_mem _ hz))⟩
  exact inductionStep _ _ 0 both (fun j hj => geo.2 j (List.mem_cons_of_mem _ hj))

#print axioms row_success
#print axioms stableRow
end R2.Directional

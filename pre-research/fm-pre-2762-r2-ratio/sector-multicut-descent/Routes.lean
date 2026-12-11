import Findings
open QSC SectorTree
namespace Multi.Scene
open Patch Criterion
def pathBit {N} [DecidableEq N] (p : Tree N ℚ → Bool) (name : N) : Tree N ℚ → Bool
  | t@(.leaf b) => p t && (b==name)
  | t@(.node _ _ kids) => p t && (List.finRange _).any (fun i => pathBit p name (kids i))
theorem bitIff {N} [DecidableEq N] (p : Tree N ℚ → Bool) (name : N) (t : Tree N ℚ) :
    pathBit p name t = true ↔ t.Route (fun u => p u=true) name := by
  induction t with
  | leaf b => simp [pathBit,Tree.Route]
  | node w hw kids ih =>
    simp only [pathBit,Tree.Route,Bool.and_eq_true,List.any_eq_true]
    apply and_congr_right; intro _
    constructor
    · rintro ⟨i,_,b⟩; exact ⟨i,(ih i).mp b⟩
    · rintro ⟨i,b⟩; exact ⟨i,List.mem_finRange i,(ih i).mpr b⟩
def branchTag (tr : Bool) : Option Chan.Defs.Order.RelPos := if tr then some .separatedUp else some .expansionUp
def mark (tr : Bool) (v : Tape) := decide (strict v) == tr
private theorem atNode {v : Tape} (h : Cone v) (tr : Bool) : br v=branchTag tr ↔ mark tr v=true := by
  rw [coneBranch h]; cases tr <;> by_cases k : strict v <;> simp [branchTag,mark,k]
theorem convert {N} [DecidableEq N] (v : N → Tape) (t : Tree N ℚ) (name : N) (tr : Bool)
    (ha : t.All (Cone ∘ v)) : t.Route (fun u => br (u.quote v)=branchTag tr) name ↔
    pathBit (fun u => mark tr (u.quote v)) name t = true := by
  rw [bitIff]
  induction t with
  | leaf b => exact and_congr_left (fun _ => atNode ha tr)
  | node w hw kids ih =>
    change (_ ∧ ∃ i, _) ↔ (_ ∧ ∃ i, _)
    exact and_congr (atNode (lifted Cone coneClosed v (.node w hw kids) ha) tr)
      (exists_congr (fun i => ih i (ha i)))
theorem leavesGood (tr : Bool) : (root tr).All (Cone ∘ f) := by
  cases tr <;> intro i <;> fin_cases i <;> intro j <;> fin_cases j <;> exact good _
set_option maxRecDepth 180000
set_option maxHeartbeats 0
theorem normalizedRoute (n : Fin 4) :
    (root false).Route (fun u => br (u.quote f)=br ((root false).quote f)) n ↔ n=2 := by
  rw [readRoot,show (if false=true then some .separatedUp else some .expansionUp)=branchTag false from rfl,
    convert _ _ _ _ (leavesGood false)]
  fin_cases n <;> decide +kernel
theorem rawNoRoute (n : Fin 4) :
    ¬ (root true).Route (fun u => br (u.quote f)=br ((root true).quote f)) n := by
  rw [readRoot,show (if true=true then some .separatedUp else some .expansionUp)=branchTag true from rfl,
    convert _ _ _ _ (leavesGood true)]
  fin_cases n <;> decide +kernel
end Multi.Scene

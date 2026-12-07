import Chan.Proofs.TowerCloseout
import Chan.Proofs.PenSublist
import Chan.Proofs.DivergenceCloseout
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Signal Chan.Defs.Level Chan.Defs.Base Chan.Defs.Limits Chan.Defs.Dynamics
section
example {r : BlockRule} {base : AltSeq Int} {dir : CoarseDirPolicy}
    (t : LevelTower r dir base) (k : Nat) (cert) (d : Decomposition Int)
    (h : Decomposition.ofTowerStage? t k cert = some d) :
    d.closingDir? = t.closingDir? k  := by apply Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq <;> assumption
end
section
example {p : CarryNineParams} {xs : List (Seg Int)} {past : List Nat} {k i j : Nat}
    (hr : (carryNineRule p).rank k xs past i j = some 0)
    (hc : atCarryCap p xs i j = false) :
    (carryNineRule p).confirmed k xs past i j = false  := by apply Chan.Proofs.TowerCloseout.carryNine_ordinary_unconfirmed <;> assumption
end
section
example {p : CarryNineParams} {xs : List (Seg Int)} {past : List Nat} {k i j seed : Nat}
    (hr : (carryNineRule p).rank k xs past i j = some 0)
    (hs : carrySeed? p xs (carryStart p i) = some seed) (hj : j < seed+9) :
    (carryNineRule p).confirmed k xs past i j = false  := by apply Chan.Proofs.TowerCloseout.carryNine_beforeCap_unconfirmed <;> assumption
end
section
variable {P : Type _} [LinearOrder P]
example (r : PenRule) (bs : List (MergedBar P)) (tie : PenTiePolicy) :
    penPivots r bs tie ⊆ scanLocalFractals bs  := by apply Chan.Proofs.PenSublist.penPivots_subset_scanLocalFractals <;> assumption
end
section
variable {P : Type _} [LinearOrder P]
example (r : PenRule) (bs : List (MergedBar P)) (tie : PenTiePolicy) :
    (penPivots r bs tie).Sublist (scanLocalFractals bs)  := by apply Chan.Proofs.PenSublist.penPivots_sublist <;> assumption
end
section
example {P : Type} [LinearOrder P] (r : BlockRule.{0}) (rs : StageReader P r) (b : Decomposition P → Prop) :
    WeakSafetySpec r rs b → UnboundedWeakSafetySpec r rs b  := by apply Chan.Proofs.DivergenceCloseout.weakSafety_imp_unbounded <;> assumption
end
section
example (x : ℕ → ℚ) (z : Center ℚ) (buy : Nat)
    (b : x buy = z.a.range.lo) (before : buy < z.c.source.first)
    (realized : ∃ t, z.c.source.first ≤ t ∧ t ≤ z.c.source.last ∧ x t = z.c.range.hi) :
    ∃ t, buy < t ∧ z.c.source.first ≤ t ∧ t ≤ z.c.source.last ∧ x buy ≤ x t  := by apply Chan.Proofs.DivergenceCloseout.weakSafety_exit_in_third_leg <;> assumption
end

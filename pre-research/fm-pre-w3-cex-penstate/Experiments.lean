import Chan.Defs.Base.Pen
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt

def point (xs : List Nat) : List (MergedBar Nat) :=
  xs.zipIdx.map fun (p,i) => MergedBar.singleton ⟨p,p,Nat.le_refl p⟩ i

def step (xs : List Nat) (p : Nat) (s t : PenOnlineState) : Prop :=
  let bars := point xs
  let b := MergedBar.singleton ⟨p,p,Nat.le_refl p⟩ xs.length
  IsInclusionFree (bars ++ [b]) ∧ penOnlineState oldPenRule bars = some s ∧
    penOnlineState oldPenRule (bars ++ [b]) = some t
instance (xs : List Nat) (p : Nat) (s t : PenOnlineState) : Decidable (step xs p s t) := by
  unfold step
  infer_instance

abbrev UF : PenOnlineState := ⟨.up,.forming⟩
abbrev UE : PenOnlineState := ⟨.up,.extending⟩
abbrev DF : PenOnlineState := ⟨.down,.forming⟩
abbrev DE : PenOnlineState := ⟨.down,.extending⟩

example : step [1,0,1,0] 1 UF UF := by decide
example : step [1,0,1,0] 2 UF UE := by decide
example : step [2,1,2,1] 0 UF DE := by decide
example : step [1,0,1] 0 UE UF := by decide
example : step [1,0,1] 2 UE UE := by decide
example : step [2,1,2] 0 UE DE := by decide
example : step [1,2,1,2] 1 DF DF := by decide
example : step [1,2,1,2] 0 DF DE := by decide
example : step [0,1,0,1] 2 DF UE := by decide
example : step [1,2,1] 2 DE DF := by decide
example : step [1,2,1] 0 DE DE := by decide
example : step [0,1,0] 2 DE UE := by decide

-- 新根没有跌破旧底，却确认了中心距为四的顶：只挡破底不能修复上延行。
example : step [1,0,1,2,3,4] 3 UE DE := by decide

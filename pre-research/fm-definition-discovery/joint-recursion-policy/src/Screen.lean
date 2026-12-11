import Address
open Chan.Defs.Limits R2.AllDepth
namespace Joint
abbrev History := Node → List ℚ
def history (z : Bool) (q : Nat) : History := fun n => prefixOf (tape z n) q

theorem sameHistory (q : Nat) (hq : q≤1104) : history true q = history false q := by
  funext n
  unfold history prefixOf
  congr 1
  funext j
  exact (pre true n q hq j j.isLt).trans (pre false n q hq j j.isLt).symm

-- 直接输入各节点已经实收的等长表，不接收匿名未来分支。
def EligibleH (h : History) (s : Stock) : Prop :=
  let q := (h .root).length
  let g := Node.group (sector s)
  let a := Node.single s
  let rel := fun (x y : Node) (j : Nat) => (h x)[j]! / (h y)[j]!
  2≤q ∧ 1<(readHistory (h .root) 1).length ∧ 1<(readHistory (h g) 1).length ∧
  51<(readHistory (h a) 0).length ∧ 1<(readHistory (h a) 1).length ∧
  rel g .root (q-2)<rel g .root (q-1) ∧ rel a g (q-2)<rel a g (q-1)
instance (h : History) (s : Stock) : Decidable (EligibleH h s) := by unfold EligibleH;infer_instance
def paths (h : History) := [Stock.a,.b,.c,.d].filter (fun s => decide (EligibleH h s))

theorem eligible_obs (z : Bool) {q : Nat} (hq : 2≤q) (s : Stock) :
    EligibleH (history z q) s ↔ Eligible z q s := by
  have v (n : Node) (i : Nat) (le : i<q) : (history z q n)[i]! = tape z n i := by
    simp [history,prefixOf,getElem!_pos,le]
  have len : (history z q .root).length=q := by simp [history,prefixOf]
  simp only [EligibleH,len,v _ _ (show q-2<q by omega),v _ _ (show q-1<q by omega)]
  rfl

theorem onlyPath (z : Bool) : paths (history z 1104)=[.a] := by
  have H (s : Stock) := (eligible_obs z (by decide : 2≤1104) s).trans (address z s)
  simp [paths,H]
theorem noPath (z : Bool) : paths (history z 1103)=[] := by
  have H (s : Stock) : ¬EligibleH (history z 1103) s := fun e => waiting z s ((eligible_obs z (by decide) s).mp e)
  simp [paths,H]
theorem quote0 (z : Bool) : tape z (.single .a) 0=100 := by
  cases z <;> decide +kernel
theorem quote1 (z : Bool) : tape z (.single .a) 1103=142 := by
  simp [compilePrice,spine,shift,ticks.2.1]
theorem quote2 (z : Bool) : tape z (.single .a) 1104=(if z then 145 else 139) := by
  simp [compilePrice,spine,shift]
theorem ratios (z : Bool) :
    ratio z (.group .west) .root 1102=156/196 ∧ ratio z (.group .west) .root 1103=162/202 ∧
    ratio z (.single .a) (.group .west) 1102=136/156 ∧ ratio z (.single .a) (.group .west) 1103=142/162 := by
  norm_num [ratio,compilePrice,spine,shift,ticks.1,ticks.2.1]

theorem sources (z : Bool) :
    (∀ n, Source (tape z n) 1104 1 1 441 651 882) ∧
    Source (tape z (.single .a)) 1104 0 51 1071 1081 1092 ∧
    Source (tape z (.single .a)) 1104 0 31 651 661 672 := by
  have one (n : Node) (k i : Nat) (hk : k<2) (hh : deadline (k+1) (i+1)≤1104) :=
    source z n (q:=1104) (by decide) hk ((saved_iff z n (by decide) hk).mpr hh)
  exact ⟨fun n=>one n 1 1 (by decide) (by decide),one _ 0 51 (by decide) (by decide),
    one _ 0 31 (by decide) (by decide)⟩
#print axioms onlyPath
#print axioms sources
end Joint

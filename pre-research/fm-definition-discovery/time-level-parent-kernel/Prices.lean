import Stair
namespace KernelBridge
open Cross Reach
theorem above (k : Nat) : 1 < price k := by have hk : 0 ≤ (k:Q) := Nat.cast_nonneg _; unfold price; linarith
theorem raw_positive (k t : Nat) : ∀ p ∈ quotes k t, 0 < p := by
  intro p hp
  simp only [quotes,List.mem_append,List.mem_flatMap,List.mem_singleton] at hp
  rcases hp with (((a|b)|⟨h,_,c⟩)|⟨h,_,d⟩)|rfl
  · have all : ∀ p ∈ warm9, 0<p := by decide +kernel
    exact all p a
  · have all : ∀ p ∈ leap9, 0<p := by decide +kernel
    exact all p b
  · have pos := above h
    simp [step10] at c
    rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> linarith
  · have pos := above k
    by_cases cond : h%2=0 <;> simp [flat9,cond] at d <;>
      rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> linarith
  · have pos := above k
    split <;> linarith

/-- 分流之前的源价不只是顶点相同，实际封出最后一个台阶的反向报价也相同。 -/
theorem fork_raw (k d : Nat) : quotes k 0 <+: quotes k 8 ∧ quotes k 0 <+: quotes (k+d+1) 0 := by
  let a := warm9 ++ leap9 ++ (List.range k).flatMap (fun h => step10 (price h))
  have eq : quotes k 0 = a ++ [price k-1] := by simp [quotes,a]
  rw [eq]
  constructor
  · change a ++ [price k-1] <+: (a ++ _ ) ++ _
    conv_rhs => rw [List.append_assoc]
    apply (List.prefix_append_right_inj a).mpr
    exact List.cons_prefix_cons.mpr ⟨rfl,List.nil_prefix⟩
  · have range : List.range (k+d+1) = List.range k ++ k :: ((List.range d).map (fun i => k+i+1)) := by
      rw [show k+d+1=k+(d+1) by omega,List.range_add,List.range_succ_eq_map]
      simp [Function.comp_def,Nat.add_assoc]
    let tail := (List.range d).map (fun i => k+i+1)
    let post := tail.flatMap (fun h => step10 (price h))
    have ee : quotes (k+d+1) 0 = a ++ (step10 (price k) ++ post ++ [price (k+d+1)-1]) := by
      simp [a,tail,post,quotes,range,List.append_assoc]
    rw [ee]
    apply (List.prefix_append_right_inj a).mpr
    exact List.cons_prefix_cons.mpr ⟨rfl,List.nil_prefix⟩
end KernelBridge

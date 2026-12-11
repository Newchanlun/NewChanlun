import Named.Capacity

/-! 开包消费：从本账实成读两重不同终值，既覆盖三个退出，也覆盖一直未退出。 -/
namespace LedgerReadout
open Named ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication ChanLab.Fin.GreeksTwoRows

def A (i : Fin 2) : Account := if i=0 then ⟨100,100⟩ else ⟨800,200⟩
def desk : Flow := ⟨300,6,3⟩

theorem available : Joint .covered 0 A desk := by
  apply (allocation_iff _ _ _ (fun i => by unfold A; split <;> norm_num)).mp
  decide +kernel

noncomputable def row (a : Account) : ℝ × ℝ × ℝ × ℝ :=
  let W := marked (endBook 0 a (order a.shares)) 81
  (W (some (0,0)), W (some (0,1)), W (some (0,2)), W none)

private theorem readBook (a : Account) (q : Nat) (hq : a.shares = 100*q) (hb : 0 ≤ a.cash) :
    Fill .covered 0 a (order a.shares) ∧
    row a = (a.cash,a.cash+900*a.shares,a.cash+6000*a.shares,a.cash+1706*a.shares) := by
  have hk : a.shares/100 = q := by omega
  refine ⟨by simpa only [order,hk] using makeFills .covered 0 a q hq hb (by simp),?_⟩
  have tr := ((exactFlow 0 a (order a.shares)).mpr
     ⟨rfl,by simp only [order,hk]; exact hq,rfl⟩).2
  have hseen (v : Leaf) : seen 0 v = none := by cases v <;> simp [seen]
  have h (v : Leaf) : marked (endBook 0 a (order a.shares)) 81 v =
       a.cash+a.shares*terminalStock v := by
    rw [tr 81 v (Fin.le_last _) (hseen v)]
    simp [marked,shareBook,ChanLab.Fin.CallReplication.quote,lastStock]
  simp [row,h,terminalStock,underlying,expiry.2.1,mul_comm]

theorem namedRows :
    Fill .covered 0 (A 0) ⟨100,2,1⟩ ∧ Fill .covered 0 (A 1) ⟨200,4,2⟩ ∧
    row (A 0) = (100,90100,600100,170700) ∧ row (A 1) = (800,180800,1200800,342000) := by
  have a := readBook (A 0) 1 (by decide) (by norm_num [A])
  have b := readBook (A 1) 2 (by decide) (by norm_num [A])
  exact ⟨a.1,b.1,by rw [a.2]; norm_num [A],by rw [b.2]; norm_num [A]⟩

#print axioms available
#print axioms namedRows
end LedgerReadout

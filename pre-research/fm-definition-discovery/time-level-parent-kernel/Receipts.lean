import Bridge
namespace KernelBridge
open Cross Reach Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower

/-- 直接投影冻结消费口 read 的回执，不以另一套发布器检验它。 -/
theorem fired_read (k : Nat) (hk : 2 ≤ k) :
    ∃ r, read k 8 = some r ∧ r.parents.length = k+10 ∧
      r.second = [k+10] ∧ r.upperRaw = [0,90+10*k] ∧ r.upper.length=1 := by
  obtain ⟨a,s,g,ha,hs,sz,row,nxt,raw,len⟩ := issued k hk
  have stopLen : (stops k 8).length=k+10 := by simp [stops]
  simp [Reach.read,readTape,ha,hs,row,nxt,raw,stopLen,sz,len]
  
theorem silent_read (k : Nat) (hk : 2 ≤ k) :
    ∃ r, read k 0 = some r ∧ r.parents.length=2+k ∧ r.second=[] ∧ r.upper=[] := by
  obtain ⟨a,s,ha,hs,_,sz,row,_⟩ := two_levels hk (show 0≤8 by decide)
  have stopLen : (stops k 0).length=2+k := by simp [stops];omega
  simp [Reach.read,readTape,ha,hs,row,stopLen,sz]
  
/-- 对任意 M，两个原始延拓共享含确认拍的前缀；再各收八个实发父块，一个确发，一个仍不发。 -/
theorem receipt_fork (M : Nat) :
    ∃ k, M < 2+k ∧ quotes k 0 <+: quotes k 8 ∧ quotes k 0 <+: quotes (k+8) 0 ∧
      (∀ p ∈ quotes k 8, 0<p) ∧ (∀ p ∈ quotes (k+8) 0, 0<p) ∧
      ∃ r a b, read k 0 = some r ∧ r.parents.length=2+k ∧ r.second=[] ∧
        read k 8=some a ∧ read (k+8) 0=some b ∧
        a.parents.length=r.parents.length+8 ∧ b.parents.length=a.parents.length ∧
        a.second=[k+10] ∧ a.upperRaw=[0,90+10*k] ∧ b.second=[] := by
  let k := M+2
  have hk : 2≤k := by dsimp [k];omega
  obtain ⟨left,right⟩ := fork_raw k 7
  obtain ⟨r,rr,szr,sr,_⟩ := silent_read k hk
  obtain ⟨a,ra,sza,sa,ua,_⟩ := fired_read k hk
  obtain ⟨b,rb,szb,sb,_⟩ := silent_read (k+8) (by omega)
  exact ⟨k,by dsimp [k];omega,left,right,raw_positive _ _,raw_positive _ _,r,a,b,rr,szr,sr,
    ra,rb,by omega,by omega,sa,ua,sb⟩

#print axioms native_parents
#print axioms beyond
#print axioms first_at
#print axioms receipt_fork
end KernelBridge

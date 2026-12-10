import Envelope
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower R2.CanonDeep
namespace R2.RowZero
/-- 普通 AltSeq 允许跳空：每条区间均宽 1；先逐阶下降至 [0,1]，其后九段在相同区间反复。 -/
def stairs (n i:Nat):Seg Nat:=
 let lo:=2*(n-i)
 let d:=if i%2=0 then Dir.up else Dir.down
 { dir:=d,range:=⟨lo,lo+1,by omega⟩,source:=⟨i,i+1,by omega⟩,
   entry:=if i%2=0 then lo else lo+1, exit:=if i%2=0 then lo+1 else lo,
   entryInside:=by split <;> simp, exitInside:=by split <;> simp }
def gaps (n:Nat):AltSeq Nat :=
 ⟨vlist (n+9) (stairs n),by
   rw [List.isChain_iff_getElem];intro i hi;simp only [vl_get,stairs];by_cases e:i%2=0
   · simp [e,show (i+1)%2≠0 by omega]
   · simp [e,show (i+1)%2=0 by omega]⟩
theorem gap_first (n:Nat) : firstSeedFrom (gaps n).items 0=some n := by
 have win (k:Nat) (hk:k<n) : (Center.window? (gaps n).items k (k+3)).isSome=false := by
   unfold gaps Center.window?
   simp only [vl_len,show ¬k+3>n+9 by omega,ite_false,slice (by omega : k+3≤n+9)]
   simp [vlist,List.ofFn_succ,stairs,seedBounds];omega
 have yes:(Center.window? (gaps n).items n (n+3)).isSome=true := by
   unfold gaps Center.window?
   simp only [vl_len,show ¬n+3>n+9 by omega,ite_false,slice (by omega : n+3≤n+9)]
   simp [vlist,List.ofFn_succ,stairs,seedBounds]
 have hx:=first_exists _ yes
 obtain ⟨s,hs⟩:=Option.isSome_iff_exists.mp hx
 have si:=firstSeedFrom_info hs
 have e:s=n:=by
   rcases lt_trichotomy s n with hl|he|hg
   · have e:=win s hl;rw [si.2.1] at e;contradiction
   · exact he
   · have e:=si.2.2 n (by omega) hg;rw [yes] at e;contradiction
 simpa [e] using hs
theorem gap_cap (n:Nat) : atCarryCap prm (gaps n).items 0 (n+9)=true := by
 unfold atCarryCap;rw [seedEq,gap_first]
 simp only [Option.any_some,beq_self_eq_true,Bool.true_and]
 unfold gaps Center.window?
 simp only [vl_len,lt_self_iff_false,ite_false,slice (le_refl (n+9))]
 simp [vlist,List.ofFn_succ,stairs,seedBounds,overlaps]
/-- 任意晚的真实确认：没有共端条件，任意常数 K 之后才出现第一块是可能的。 -/
theorem noGeneralCap (n:Nat) : ∃ j, n+3≤j ∧ rule.confirmed 0 (gaps n).items [] 0 j=true := by
 by_contra! he
 have prior (t:Nat) (h:t<n+9):rule.confirmed 0 (gaps n).items [] 0 t=false:=by
   by_cases hn:n+3≤t
   · exact Bool.eq_false_iff.mpr (he t hn)
   · apply Bool.eq_false_iff.mpr;intro hc;rw [formula] at hc
     rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1 with hu|cap
     · obtain ⟨z,hz,ht⟩:=class_seed (beq_iff_eq.mp hu);rw [gap_first] at hz;cases hz;omega
     · unfold atCarryCap at cap;rw [seedEq,gap_first] at cap;simp at cap;omega
 have hc:=bare (xs:=(gaps n).items) (p:=[]) (i:=0) prior
 rw [flag,gap_cap,Bool.or_true] at hc;exact he (n+9) (by omega) hc
#print axioms noGeneralCap
end R2.RowZero

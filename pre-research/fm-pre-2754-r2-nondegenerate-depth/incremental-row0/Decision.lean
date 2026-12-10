import EndLocal
import ChanLab.Proved.Tower.BlockLengthBounds
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower R2.CanonDeep
namespace R2.RowZero
set_option linter.unusedSimpArgs false
variable {P:Type} [LinearOrder P]
def flag (xs:List (Seg P)) (i j:Nat) := carryClass prm xs [] i j==some 1 || atCarryCap prm xs i j
theorem bare {xs:List (Seg P)} {p:List Nat} {i j:Nat} (hn:∀t<j,rule.confirmed 0 xs p i t=false):
 rule.confirmed 0 xs p i j=flag xs i j := by
 have noc:∀t, t<j→carryClass prm xs p i t ≠ some 1 := by
   intro t
   induction t using Nat.strong_induction_on with
   | ind t ih=>
     intro ht he
     have nu:upgrades xs p i t=false := by
       simp [upgrades,List.any_eq_false]
       intro a ha;exact ih a ha (by omega)
     have cf:=hn t ht
     rw [formula,he,nu] at cf;contradiction
 have nu:upgrades xs p i j=false:=by simp [upgrades,List.any_eq_false];exact noc
 rw [formula,nu];simp only [Bool.not_false,Bool.and_true];rfl
theorem flag_shift (pre xs:List (Seg P)) (i j:Nat):flag (pre++xs) (pre.length+i) (pre.length+j)=flag xs i j := by
 unfold flag;rw [classPre];congr 1
 unfold atCarryCap;rw [seedEq,seedEq,seedPre];cases firstSeedFrom xs i with
 | none=>rfl
 | some s=>simp [Nat.add_assoc,beqAdd,winPre]
theorem flag_local {xs ys:List (Seg P)} (hp:xs<+:ys) {i j:Nat} (hj:j≤xs.length):
 flag ys i j=flag xs i j := by
 unfold flag;rw [cap_local hp hj]
 have h:(carryClass prm ys [] i j==some 1)=(carryClass prm xs [] i j==some 1):= by
   apply Bool.eq_iff_iff.mpr;simp only [beq_iff_eq];exact class_local hp hj
 rw [h]
theorem bounded {zz:Zigzag P} {p:List Nat} {i j:Nat} (hc:rule.confirmed 0 zz.val.items p i j=true):
 j≤i+19 := by
 rw [formula] at hc
 obtain ⟨hf,_⟩:=Bool.and_eq_true_iff.mp hc
 rcases Bool.or_eq_true_iff.mp hf with hu|hcap
 · have hh:=zigzag_upgrade_block_length_le_19 zz (beq_iff_eq.mp hu);omega
 · unfold atCarryCap at hcap;rw [seedEq] at hcap
   cases hs:firstSeedFrom zz.val.items i with
   | none=>simp [hs] at hcap
   | some s=>
     simp [hs] at hcap
     rcases zigzag_firstSeedFrom_le_succ zz hs with he|he <;> omega

/-- 在已记住的第一成核位置判断新末端，免算 winner、普通得分与历史升秩扫描。 -/
def probe (xs:List (Seg P)) (s:Nat):Bool :=
 let j:=xs.length
 if s+9≤j && (Center.window? xs s (s+9)).isSome then j==s+9
 else earlyTimingPullback xs s j && blockExtWithin 9 xs
theorem exactProbe (xs:List (Seg P)) :
 (firstSeedFrom xs 0).any (probe xs)=flag xs 0 xs.length := by
 unfold flag carryClass atCarryCap
 simp only [seedEq]
 cases hs:firstSeedFrom xs 0 with
 | none=>simp
 | some s=>
   obtain ⟨z,hz⟩:=Option.isSome_iff_exists.mp (firstSeedFrom_info hs).2.1
   have hb: s+3≤xs.length:=(window?_le_len hz).2
   simp only [Option.bind_eq_bind,Option.bind_some,Option.any_some,
     show ¬(xs.length>xs.length) by omega, show ¬(xs.length<s+3) by omega,
     decide_false,Bool.or_self,Bool.false_eq_true,ite_false]
   unfold probe
   have ex:xs.extract 0 xs.length=xs:=by simp
   rw [ex]
   by_cases ce:s+9≤xs.length ∧ (Center.window? xs s (s+9)).isSome=true
   · have hit:(decide (s+9≤xs.length) && (Center.window? xs s (s+9)).isSome)=true:=by simp [ce.1,ce.2]
     by_cases eq:xs.length=s+9
     · simp [ce.1,ce.2,eq]
     · simp [ce.1,ce.2,eq]
   · have miss:(decide (s+9≤xs.length) && (Center.window? xs s (s+9)).isSome)=false:=by simpa using ce
     have cap:(xs.length==s+9 && (Center.window? xs s xs.length).isSome)=false:=by
       by_cases eq:xs.length=s+9
       · have hn:(Center.window? xs s (s+9)).isSome=false:=by apply Bool.eq_false_iff.mpr;intro h;exact ce ⟨by omega,h⟩
         simp [eq,hn]
       · simp [eq]
     change _= ((_==some 1) || _)
     rw [cap,miss];dsimp only
     change _ = ((if earlyTimingPullback xs s xs.length && blockExtWithin 9 xs then some 1 else _) == some 1 || false)
     split <;> simp_all [CarryNineParams.default,CarryNineParams.carryBound,prm]
     split <;> simp_all

/-- 无首核时只查新落在末端的那个三段窗口。 -/
def advanceSeed (xs:List (Seg P)) (cached:Option Nat):Option Nat :=
 cached.orElse fun _=>let j:=xs.length
                       if 3≤j && (Center.window? xs (j-3) j).isSome then some (j-3) else none
theorem first_exists (xs:List (Seg P)) {s:Nat}
 (hz:(Center.window? xs s (s+3)).isSome=true): (firstSeedFrom xs 0).isSome=true := by
 cases hs:firstSeedFrom xs 0 with
 | some z=>rfl
 | none=>
   unfold firstSeedFrom at hs
   obtain ⟨z,h⟩:=Option.isSome_iff_exists.mp hz
   have len:=(window?_le_len h).2
   have no:=(List.find?_eq_none.mp hs) s (by simp;omega)
   simp [h] at no
theorem seedStep (xs:List (Seg P)) (a:Seg P):
 advanceSeed (xs++[a]) (firstSeedFrom xs 0)=firstSeedFrom (xs++[a]) 0 := by
 have hp:xs<+:xs++[a]:=List.prefix_append _ _
 cases old:firstSeedFrom xs 0 with
 | some u=>rw [firstSeedFrom_prefix hp old];rfl
 | none=>
   cases fresh:firstSeedFrom (xs++[a]) 0 with
   | some z=>
     have hw:=(firstSeedFrom_info fresh).2.1
     obtain ⟨c,hc⟩:=Option.isSome_iff_exists.mp hw
     have hb:=(window?_le_len hc).2
     have hn:¬z+3≤xs.length:=fun h=>by have e:=seed_back hp fresh h;rw [old] at e;contradiction
     simp only [List.length_append,List.length_singleton] at hb
     have eq:z+3=xs.length+1:=by omega
     have eq':(xs++[a]).length=z+3:=by simp [eq]
     simp [advanceSeed,eq',hc]
   | none=>
     unfold advanceSeed;dsimp only
     split
     · rename_i yes;simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
       let j:=(xs++[a]).length
       have eq:j-3+3=j:=by have hh:3≤j:=yes.1;omega
       have hw:(Center.window? (xs++[a]) (j-3) (j-3+3)).isSome=true:=by rw [eq];exact yes.2
       have hn:=first_exists _ hw;rw [fresh] at hn;contradiction
     · rfl
#print axioms exactProbe
#print axioms bounded
end R2.RowZero

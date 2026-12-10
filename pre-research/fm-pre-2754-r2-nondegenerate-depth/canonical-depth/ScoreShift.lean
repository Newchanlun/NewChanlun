import Shift
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.InterfaceLaws
namespace R2.CanonDeep
variable {P:Type} [LinearOrder P]
abbrev prm:=CarryNineParams.default
abbrev rule:=carryNineRule prm
theorem seedEq (xs:List (Seg P)) (i:Nat) : carrySeed? prm xs (carryStart prm i)=firstSeedFrom xs i := rfl
theorem nineEndPre (pre xs:List (Seg P)) (i:Nat) :
    nineEnd? prm (pre++xs) (pre.length+i)=(nineEnd? prm xs i).map (pre.length+·) := by
  unfold nineEnd?
  rw [ninePre]; cases nineAt xs i <;> simp [Nat.add_assoc]
theorem classPre (pre xs:List (Seg P)) (past:List Nat) (i j:Nat) :
   carryClass prm (pre++xs) past (pre.length+i) (pre.length+j)=carryClass prm xs past i j := by
  unfold carryClass; simp only [seedEq,seedPre]
  cases firstSeedFrom xs i with
  | none=>rfl
  | some a=>
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,List.length_append,Nat.add_assoc,
      Nat.add_lt_add_iff_left,Nat.add_le_add_iff_left,winPre,Option.isSome_map,
      nineEndPre,earlyPre,slicePre,getPre]
    have eqB : (pre.length+j != pre.length+(a+9)) = (j != a+9) := by
      simp only [bne,beqAdd]
    rw [eqB]
    have hh : ((nineEnd? prm xs a).map (pre.length+·) == some (pre.length+j)) = (nineEnd? prm xs a == some j) := by
      cases nineEnd? prm xs a with | none=>rfl | some v=>exact beqAdd _ _ _
    rw [hh]
    cases Center.window? xs a j <;> cases xs[j]? <;> rfl
theorem smallClass {pre xs:List (Seg P)} {i j:Nat} (past:List Nat) (hj:j<pre.length) :
    carryClass prm (pre++xs) past (pre.length+i) j=none := by
  unfold carryClass; rw [seedEq,seedPre]
  cases firstSeedFrom xs i with
  | none=>rfl
  | some a=>simp [show j<pre.length+a+3 by omega]
theorem scorePre (pre xs:List (Seg P)) (past:List Nat) (i j:Nat) :
    carryScore prm (pre++xs) past (pre.length+i) (pre.length+j)=carryScore prm xs past i j := by
  unfold carryScore
  rw [classPre, List.range_add,List.any_append]
  have hf : (List.range pre.length).any (fun t=>carryClass prm (pre++xs) past (pre.length+i) t == some 1) = false := by
    simp [List.any_eq_false]
    intro x hx; rw [smallClass past hx]; simp
  simp [hf,List.any_map,Function.comp_def,classPre]
#print axioms scorePre
end R2.CanonDeep

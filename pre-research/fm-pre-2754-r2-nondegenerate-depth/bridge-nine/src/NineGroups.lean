module
public import NineBlocks
@[expose] public section
namespace Nine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Path Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CleanSplit Chan.Proofs.CenterBasics
open Scratch.WF1M9Rev
universe u
variable {P : Type u} [LinearOrder P]

theorem seedOfLong {xs : List (Seg P)} {s j : Nat} {z : Center P}
    (hz : Center.window? xs s j = some z) : CanSeedCenter xs s = true := by
  have hf := win_fields hz
  have hp : xs.extract s j <+: xs.drop s := List.take_prefix _ _
  rw [hf.1] at hp
  obtain ⟨rest,hd⟩ := hp
  have w : (Center.window? xs s (s+3)).isSome = true := by
    simp only [Center.window?, show ¬(s+3>xs.length) by omega, ↓reduceIte, List.extract,
      show s+3-s=3 by omega, ← hd]
    simp [Center.cover,z.seed]
  exact canSeedCenter_of_window3 w

abbrev Group {xs : List (Seg P)} (p : TrendTypeParams) (k i e : Nat) (w : Bool) (q : List Nat) :=
    ttGroup? p bingRule1 k xs q i = some (e,w,true) ∧
    ttKind? p bingRule1 k xs q i = some .consolidation

theorem groupsBottom (zz : Zigzag P) (p : TrendTypeParams)
    (len : zz.val.items.length = 9) (w0 : CanSeedCenter zz.val.items 0 = true)
    (w3 : CanSeedCenter zz.val.items 3 = true) (w6 : CanSeedCenter zz.val.items 6 = true) :
    ∀ q, Group (xs:=zz.val.items) p 0 0 3 true q ∧ Group (xs:=zz.val.items) p 0 3 6 true q ∧
    Group (xs:=zz.val.items) p 0 6 9 false q := by
  let xs := zz.val.items
  have hw9 (q : List Nat) : subWalk bingRule1 0 xs q 9 = [] :=
    walkNil _ _ _ _ _ (endsLast _ _ _ _ _ len.le)
  have hw6 (q : List Nat) : subWalk bingRule1 0 xs q 6 = [(9,true)] := by
    rw [bingStep (by decide : 0≤1) w6,hw9]
  have hw3 (q : List Nat) : subWalk bingRule1 0 xs q 3 = [(6,true),(9,true)] := by
    rw [bingStep (by decide : 0≤1) w3,hw6]
  have hw0 (q : List Nat) : subWalk bingRule1 0 xs q 0 = [(3,true),(6,true),(9,true)] := by
    rw [bingStep (by decide : 0≤1) w0,hw3]
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ((canSeedCenter_iff_window3 _ _).1 w0)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ((canSeedCenter_iff_window3 _ _).1 w3)
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp ((canSeedCenter_iff_window3 _ _).1 w6)
  have ca : blockCenters xs 0 3 = [a] := centersThree ha
  have cb : blockCenters xs 3 6 = [b] := centersThree hb
  have cc : blockCenters xs 6 9 = [c] := centersThree hc
  have ab := group3 a b c (noChain (adjacentNoGap zz ha hb))
  have bc := group2 b c (noChain (adjacentNoGap zz hb hc))
  have local0 : subCenterLists xs 0 [(3,true),(6,true),(9,true)] = Three a b c := by
    change [blockCenters xs 0 3,blockCenters xs 3 6,blockCenters xs 6 9] = _
    rw [ca,cb,cc]
  have local3 : subCenterLists xs 3 [(6,true),(9,true)] = [[b],[c]] := by
    change [blockCenters xs 3 6,blockCenters xs 6 9] = _; rw [cb,cc]
  have local6 : subCenterLists xs 6 [(9,true)] = [[c]] := by
    change [blockCenters xs 6 9] = _; rw [cc]
  intro q
  have r0 : subRun p bingRule1 0 xs q 0 = some ([(3,true),(6,true),(9,true)],true) := by
    cases pc : p.past <;> simp [subRun,pc,hw0,afterStart]
  have r3 : subRun p bingRule1 0 xs q 3 = some ([(6,true),(9,true)],true) := by
    cases pc : p.past <;> simp [subRun,pc,hw0,hw3,afterStart]
  have r6 : subRun p bingRule1 0 xs q 6 = some ([(9,true)],true) := by
    cases pc : p.past <;> simp [subRun,pc,hw0,hw6,afterStart]
  change Group (xs:=xs) _ _ _ _ _ _ ∧ Group (xs:=xs) _ _ _ _ _ _ ∧ Group (xs:=xs) _ _ _ _ _ _
  simp only [Group,ttKind?,ttCenters,ttSubCenters,ttGroup?,r0,r3,r6,local0,local3,local6,ab,bc]
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩

theorem groupUpper {xs : List (Seg P)} (p : TrendTypeParams)
    (len : xs.length=3) (w : CanSeedCenter xs 0 = true) (q : List Nat) :
    Group (xs:=xs) p 1 0 3 false q := by
  have hw3 (q : List Nat) : subWalk bingRule1 1 xs q 3 = [] :=
    walkNil _ _ _ _ _ (endsLast _ _ _ _ _ len.le)
  have hw0 (q : List Nat) : subWalk bingRule1 1 xs q 0 = [(3,true)] := by
    rw [bingStep (by decide : 1≤1) w,hw3]
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ((canSeedCenter_iff_window3 _ _).1 w)
  have ca : blockCenters xs 0 3 = [a] := centersThree ha
  have r0 : subRun p bingRule1 1 xs q 0 = some ([(3,true)],true) := by
    cases pc : p.past <;> simp [subRun,pc,hw0,afterStart]
  have local0 : subCenterLists xs 0 [(3,true)] = [[a]] := by change [blockCenters xs 0 3] = _; rw [ca]
  simp only [Group,ttKind?,ttCenters,ttSubCenters,ttGroup?,r0,local0]
  exact ⟨rfl,rfl⟩
end Nine

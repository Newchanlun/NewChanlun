import Stamps
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.InterfaceLaws
namespace R2.CanonDeep
variable {P:Type} [LinearOrder P]
theorem earlyMs (k h:Nat) (hh:0<h) (xs:List (Seg P)) (seed j:Nat) :
 earlyTimingPullback (xs.map (ms k h)) seed j=earlyTimingPullback xs seed j := by
  unfold earlyTimingPullback; dsimp only; rw [take_map]
  congr 1; funext extra; rw [winMs]
  cases hw:Center.window? (xs.take j) seed (seed+3+extra) with
  | none=>rfl
  | some z=>
    simp only [Option.map_some,depMs _ _ hh,seedMs]
    cases (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)).bind
      (fun x => firstSeedFrom (xs.take j) (x+1)) with
    | none=>rfl
    | some n=>simp only [Option.any_some,winMs]; cases Center.window? (xs.take j) n j <;> simp [mcCov,expMs]
theorem endMs (k h:Nat) (xs:List (Seg P)) (a:Nat) :
 nineEnd? prm (xs.map (ms k h)) a=nineEnd? prm xs a := by unfold nineEnd?;rw [nineMs]
theorem classMs (k h:Nat) (hh:0<h) (xs:List (Seg P)) (past:List Nat) (i j:Nat) :
 carryClass prm (xs.map (ms k h)) past i j=carryClass prm xs past i j := by
  unfold carryClass; simp only [seedEq,seedMs,Option.bind_eq_bind,List.length_map]
  cases hs:firstSeedFrom xs i with
  | none=>rfl
  | some a=>
    simp only [Option.bind_some,winMs,Option.isSome_map,endMs,earlyMs _ _ hh,extract_map,boundMs,List.getElem?_map]
    cases Center.window? xs a j <;> cases xs[j]? <;> rfl
theorem scoreMs (k h:Nat) (hh:0<h) (xs:List (Seg P)) (past:List Nat) (i j:Nat) :
 carryScore prm (xs.map (ms k h)) past i j=carryScore prm xs past i j := by simp only [carryScore,classMs _ _ hh]
end R2.CanonDeep

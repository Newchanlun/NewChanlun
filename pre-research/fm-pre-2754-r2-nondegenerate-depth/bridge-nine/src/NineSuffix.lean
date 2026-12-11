module
public import NineGroups
@[expose] public section
namespace Nine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Path Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CleanSplit Chan.Proofs.CenterBasics
open Scratch.WF1M9Rev
universe u
variable {P : Type u} [LinearOrder P]

theorem noSeedWalk (xs : List (Seg P)) (q : List Nat) (i : Nat) (h : CanSeedCenter xs i = false) :
    subWalk bingRule 0 xs q i = [] := by
  apply walkNil; apply endsNoRank; intro j
  have hn : (Center.window? xs i (i+3)).isSome = false := by
    apply Bool.eq_false_iff.mpr; intro hw; rw [canSeedCenter_of_window3 hw] at h; contradiction
  by_cases e : j=i+3 <;> simp [bingRule,sameLevelRule,e,hn]

theorem directStep (xs : List (Seg P)) (p : List Nat) (i : Nat) (h : CanSeedCenter xs i = true) :
    subWalk bingRule 0 xs p i = (i+3,true)::subWalk bingRule 0 xs (i::p) (i+3) := by
  have w := (canSeedCenter_iff_window3 _ _).1 h
  obtain ⟨z,hw⟩ := Option.isSome_iff_exists.mp w
  have rr : ∀ j, bingRule.rank 0 xs p i j = if j=i+3 then some 0 else none := by
    intro j;by_cases e : j=i+3 <;> simp [bingRule,sameLevelRule,e,w]
  rw [walkCons _ _ _ _ _ _ (onlyEnd _ _ (by omega) (window?_le_len hw).2 rr).2]
  simp [bingRule,sameLevelRule,w]

theorem directPast (xs : List (Seg P)) (p q : List Nat) (i : Nat) :
    subWalk bingRule 0 xs p i = subWalk bingRule 0 xs q i := by
  cases h : CanSeedCenter xs i with
  | false => rw [noSeedWalk _ _ _ h,noSeedWalk _ _ _ h]
  | true =>
    rw [directStep _ _ _ h,directStep _ q _ h,directPast xs (i::p) (i::q) (i+3)]
termination_by xs.length-i
decreasing_by
  obtain ⟨z,hz⟩:=Option.isSome_iff_exists.mp ((canSeedCenter_iff_window3 _ _).1 h)
  have := (window?_le_len hz).2;omega

theorem groupMany (a b : Center P) (rest : List (List (Center P))) (nc : chainDir? [a,b]=none) :
    groupLen ([a]::[b]::rest) = 1 := by
  have hn : joinsUpTo ([a]::[b]::rest) 2 = false := by
    simpa [joinsUpTo] using congrArg Option.isSome nc
  unfold groupLen
  have hh : ([a]::[b]::rest).length-1 = rest.length+1 := by simp
  rw [hh,List.range_eq_range',List.range'_succ]; simp [hn]

theorem subCentersCons (xs : List (Seg P)) (i j : Nat) (b : Bool) (w : List (Nat × Bool)) :
    subCenterLists xs i ((j,b)::w) = blockCenters xs i j :: subCenterLists xs j w := rfl

theorem readOne (zz : Zigzag P) (p : TrendTypeParams) (i : Nat) (q : List Nat)
    (hi : CanSeedCenter zz.val.items i = true)
    (aligned : subRun p bingRule 0 zz.val.items q i =
      some (subWalk bingRule 0 zz.val.items q i,true)) :
    ttGroup? p bingRule 0 zz.val.items q i =
       some (i+3,CanSeedCenter zz.val.items (i+3),true) ∧
    ttKind? p bingRule 0 zz.val.items q i = some .consolidation := by
  let xs := zz.val.items
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ((canSeedCenter_iff_window3 _ _).1 hi)
  have c1 := centersThree ha
  rw [directStep _ _ _ hi] at aligned
  cases h : CanSeedCenter zz.val.items (i+3) with
  | false =>
    rw [noSeedWalk _ _ _ h] at aligned
    simp only [ttGroup?,ttKind?,ttCenters,ttSubCenters,aligned,subCentersCons,c1]
    exact ⟨rfl,rfl⟩
  | true =>
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ((canSeedCenter_iff_window3 _ _).1 h)
    have c2 := centersThree hb
    have nc := noChain (adjacentNoGap zz ha hb)
    rw [directStep _ _ _ h] at aligned
    simp only [ttGroup?,ttKind?,ttCenters,ttSubCenters,aligned,subCentersCons,c1,c2,groupMany _ _ _ nc]
    exact ⟨rfl,rfl⟩

theorem startHere (i : Nat) (l : List (Nat × Bool)) : afterStart i i l = some (l,true) := by
  cases l with
  | nil => simp [afterStart]
  | cons v vs => obtain ⟨n,b⟩:=v; simp [afterStart]

theorem baseAny (zz : Zigzag P) (p : TrendTypeParams)
    (w : (Center.window? zz.val.items 0 9).isSome=true) (h6 : CanSeedCenter zz.val.items 6=true) :
    ∀ i ∈ [0,3,6], ∀ q, ttGroup? p bingRule 0 zz.val.items q i =
      some (i+3,CanSeedCenter zz.val.items (i+3),true) ∧
      ttKind? p bingRule 0 zz.val.items q i = some .consolidation := by
  obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp w
  have h0:=seedOfLong ha
  have h3:=zigzag_window9_imp_mid_seed zz w
  intro i hi q
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  have h : CanSeedCenter zz.val.items i = true := by rcases hi with rfl|rfl|rfl <;> assumption
  apply readOne _ _ _ _ h
  cases hp : p.past with
  | relay => simp [subRun,hp]
  | ownRow =>
    simp only [subRun,hp]
    rcases hi with rfl|rfl|rfl
    · simpa [startHere] using congrArg (fun t : List (Nat × Bool) => some (t,true)) (directPast zz.val.items [] q 0)
    · rw [directStep _ [] _ h0]; simp [afterStart,startHere,directPast zz.val.items [0] q 3]
    · rw [directStep _ [] _ h0,directStep _ [0] _ h3]; simp [afterStart,startHere,directPast zz.val.items [3,0] q 6]

theorem carryHead (zz : Zigzag P) (dir : CoarseDirPolicy)
    (w : (Center.window? zz.val.items 0 9).isSome=true)
    (t : LocalCanonicalDecomp C dir zz.val) :
    ∃ rest, t.val.cuts.head? = some (0::9::rest) := by
  obtain ⟨z,hz⟩:=Option.isSome_iff_exists.mp w
  have len := (window?_le_len hz).2
  have win := (carryWins (firstOfSeed (seedOfLong hz)) (zigzag_window9_imp_nineAt zz w) [] 0).1
  have rr := run_of_localCanonical t.val t.property.2
  generalize ee : t.val.cuts = rows at rr ⊢
  cases rr with
  | top he => change C.ends 0 zz.val.items [] 0 = [] at he; simp [winners,he] at win
  | @next _ _ row tail lc up asc chk _ =>
    obtain ⟨rs,rfl,hw⟩:=blocks_walk C 0 zz.val.items chk
    cases hw with
    | stop he => simp [winners,he] at win
    | @step _ _ j js hw _ =>
      have ej : j=9 := by simpa [hw] using win
      subst j
      have hr := (ascend_info (Stage.bottom zz.val) row _ up asc).2
      refine ⟨js.map (fun idx => (Stage.bottom zz.val).raw[idx]?.getD 0),?_⟩
      rw [hr]
      simp [Stage.bottom,List.getElem?_range (show 9 < zz.val.items.length+1 by omega)]

end Nine

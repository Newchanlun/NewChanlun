import ChanExplore.ParityAlt
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Path Chan.Defs.Level Chan.Defs.Center
open PreTower.TopZero ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup ChanExplore.SplitNine
open ChanExplore.DropNine ChanExplore.LevelRelations ChanExplore.ExpandUpper ChanExplore.ParityAlt
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Independent2476
def t_k6Pure9_carryDef : LevelTower carryDef .firstSegment k6Pure9.val :=
  ⟨⟨[⟨[0, 9], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_k6Pure9_carryDef = true ∧ IsTopZeroCanonical t_k6Pure9_carryDef = true := by decide +kernel
def t_k6Pure9_splitNineRule : LevelTower splitNineRule .firstSegment k6Pure9.val :=
  ⟨⟨[⟨[0, 3, 6, 9], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_k6Pure9_splitNineRule = true ∧ IsTopZeroCanonical t_k6Pure9_splitNineRule = true := by decide +kernel
def t_k6Pure9_regroupRule : LevelTower regroupRule .firstSegment k6Pure9.val :=
  ⟨⟨[⟨[0, 3, 6, 9], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_k6Pure9_regroupRule = true ∧ IsTopZeroCanonical t_k6Pure9_regroupRule = true := by decide +kernel
def t_k6Pure9_dropRule : LevelTower dropRule .firstSegment k6Pure9.val :=
  ⟨⟨[⟨[0, 3, 6, 9], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_k6Pure9_dropRule = true ∧ IsTopZeroCanonical t_k6Pure9_dropRule = true := by decide +kernel
def t_k3dWitness_carryDef : LevelTower carryDef .firstSegment k3dWitness.val :=
  ⟨⟨[⟨[0, 9], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_k3dWitness_carryDef = true ∧ IsTopZeroCanonical t_k3dWitness_carryDef = true := by decide +kernel
def t_k3dWitness_splitNineRule : LevelTower splitNineRule .firstSegment k3dWitness.val :=
  ⟨⟨[⟨[0, 3, 6, 9], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_k3dWitness_splitNineRule = true ∧ IsTopZeroCanonical t_k3dWitness_splitNineRule = true := by decide +kernel
def t_k3dWitness_regroupRule : LevelTower regroupRule .firstSegment k3dWitness.val :=
  ⟨⟨[], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_k3dWitness_regroupRule = true ∧ IsTopZeroCanonical t_k3dWitness_regroupRule = true := by decide +kernel
def t_k3dWitness_dropRule : LevelTower dropRule .firstSegment k3dWitness.val :=
  ⟨⟨[⟨[0, 3, 6], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_k3dWitness_dropRule = true ∧ IsTopZeroCanonical t_k3dWitness_dropRule = true := by decide +kernel
def t_gNonAlt8_carryDef : LevelTower carryDef .firstSegment gNonAlt8.val :=
  ⟨⟨[⟨[0, 4, 7], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_gNonAlt8_carryDef = true ∧ IsTopZeroCanonical t_gNonAlt8_carryDef = true := by decide +kernel
def t_gNonAlt8_splitNineRule : LevelTower splitNineRule .firstSegment gNonAlt8.val :=
  ⟨⟨[⟨[0, 4, 7], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_gNonAlt8_splitNineRule = true ∧ IsTopZeroCanonical t_gNonAlt8_splitNineRule = true := by decide +kernel
def t_gNonAlt8_regroupRule : LevelTower regroupRule .firstSegment gNonAlt8.val :=
  ⟨⟨[⟨[0, 4, 7], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_gNonAlt8_regroupRule = true ∧ IsTopZeroCanonical t_gNonAlt8_regroupRule = true := by decide +kernel
def t_gNonAlt8_dropRule : LevelTower dropRule .firstSegment gNonAlt8.val :=
  ⟨⟨[⟨[0, 4, 7], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_gNonAlt8_dropRule = true ∧ IsTopZeroCanonical t_gNonAlt8_dropRule = true := by decide +kernel
def t_depth2Witness13_carryDef : LevelTower carryDef .firstSegment depth2Witness13.val :=
  ⟨⟨[⟨[0, 9, 12], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_depth2Witness13_carryDef = true ∧ IsTopZeroCanonical t_depth2Witness13_carryDef = true := by decide +kernel
def t_depth2Witness13_splitNineRule : LevelTower splitNineRule .firstSegment depth2Witness13.val :=
  ⟨⟨[⟨[0, 3, 6, 9, 12], by decide, by decide, by decide⟩, ⟨[0, 9], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_depth2Witness13_splitNineRule = true ∧ IsTopZeroCanonical t_depth2Witness13_splitNineRule = true := by decide +kernel
def t_depth2Witness13_regroupRule : LevelTower regroupRule .firstSegment depth2Witness13.val :=
  ⟨⟨[⟨[0, 3, 6, 9, 12], by decide, by decide, by decide⟩, ⟨[0, 9], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_depth2Witness13_regroupRule = true ∧ IsTopZeroCanonical t_depth2Witness13_regroupRule = true := by decide +kernel
def t_depth2Witness13_dropRule : LevelTower dropRule .firstSegment depth2Witness13.val :=
  ⟨⟨[⟨[0, 3, 6, 9, 12], by decide, by decide, by decide⟩, ⟨[0, 9], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_depth2Witness13_dropRule = true ∧ IsTopZeroCanonical t_depth2Witness13_dropRule = true := by decide +kernel
def t_l1SplitVsRegroupDrop13_carryDef : LevelTower carryDef .firstSegment l1SplitVsRegroupDrop13.val :=
  ⟨⟨[⟨[0, 9, 12], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_l1SplitVsRegroupDrop13_carryDef = true ∧ IsTopZeroCanonical t_l1SplitVsRegroupDrop13_carryDef = true := by decide +kernel
def t_l1SplitVsRegroupDrop13_splitNineRule : LevelTower splitNineRule .firstSegment l1SplitVsRegroupDrop13.val :=
  ⟨⟨[⟨[0, 3, 6, 9, 12], by decide, by decide, by decide⟩, ⟨[0, 9], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_l1SplitVsRegroupDrop13_splitNineRule = true ∧ IsTopZeroCanonical t_l1SplitVsRegroupDrop13_splitNineRule = true := by decide +kernel
def t_l1SplitVsRegroupDrop13_regroupRule : LevelTower regroupRule .firstSegment l1SplitVsRegroupDrop13.val :=
  ⟨⟨[⟨[0, 3, 6, 11], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_l1SplitVsRegroupDrop13_regroupRule = true ∧ IsTopZeroCanonical t_l1SplitVsRegroupDrop13_regroupRule = true := by decide +kernel
def t_l1SplitVsRegroupDrop13_dropRule : LevelTower dropRule .firstSegment l1SplitVsRegroupDrop13.val :=
  ⟨⟨[⟨[0, 3, 6, 12], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_l1SplitVsRegroupDrop13_dropRule = true ∧ IsTopZeroCanonical t_l1SplitVsRegroupDrop13_dropRule = true := by decide +kernel
def t_l1RegroupVsDrop15_carryDef : LevelTower carryDef .firstSegment l1RegroupVsDrop15.val :=
  ⟨⟨[⟨[0, 9, 14], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_l1RegroupVsDrop15_carryDef = true ∧ IsTopZeroCanonical t_l1RegroupVsDrop15_carryDef = true := by decide +kernel
def t_l1RegroupVsDrop15_splitNineRule : LevelTower splitNineRule .firstSegment l1RegroupVsDrop15.val :=
  ⟨⟨[⟨[0, 3, 6, 9, 14], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_l1RegroupVsDrop15_splitNineRule = true ∧ IsTopZeroCanonical t_l1RegroupVsDrop15_splitNineRule = true := by decide +kernel
def t_l1RegroupVsDrop15_regroupRule : LevelTower regroupRule .firstSegment l1RegroupVsDrop15.val :=
  ⟨⟨[⟨[0, 3, 6, 11, 14], by decide, by decide, by decide⟩, ⟨[0, 11], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_l1RegroupVsDrop15_regroupRule = true ∧ IsTopZeroCanonical t_l1RegroupVsDrop15_regroupRule = true := by decide +kernel
def t_l1RegroupVsDrop15_dropRule : LevelTower dropRule .firstSegment l1RegroupVsDrop15.val :=
  ⟨⟨[⟨[0, 3, 6, 14], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩
example : ValidDecomp t_l1RegroupVsDrop15_dropRule = true ∧ IsTopZeroCanonical t_l1RegroupVsDrop15_dropRule = true := by decide +kernel

def six := segsOfPrices [0,3,2,3,0,1,0]
example : ((Center.window? six 0 3).bind fun a => (Center.window? six 3 6).map (expandsWith a)) = some true ∧
    HasExpansionPairIn six = false ∧ HasConstructiveIn six = false := by decide +kernel

def corePair (xs : List (Seg Nat)) (i : Nat) :=
  (Center.window? xs i (i+3)).map (fun z => (z.core.lo,z.core.hi))
#eval ([0,3,6].map (corePair k3dWitness.val.items), [0,3,6].map (corePair k6Pure9.val.items))

def SeedLaw (r : BlockRule.{0}) : Prop :=
  ∀ k (xs : List (Seg Nat)) p i j, (!(r.rank k xs p i j).isSome ||
    (decide (i+3 ≤ j) && (List.range (j-i-2)).any (fun n => CanSeedCenter xs (i+n)))) = true
theorem seedLength (r : BlockRule.{0}) (h : SeedLaw r) (k : Nat) (xs : List (Seg Nat))
    (p : List Nat) (i j sc : Nat) (hr : r.rank k xs p i j = some sc) : i+3 ≤ j := by
  have hs := h k xs p i j
  apply of_decide_eq_true
  exact (Bool.and_eq_true_iff.mp (show
        (decide (i+3 ≤ j) && (List.range (j-i-2)).any (fun n => CanSeedCenter xs (i+n))) = true by
          simpa [hr] using hs)).1

theorem shortThree (r : BlockRule.{0}) (xs : List (Seg Nat)) (k i a b j u v w : Nat)
    (p q h : List Nat) (hlt : j-i < 9)
    (h1 : r.rank k xs p i a = some u) (h2 : r.rank k xs q a b = some v)
    (h3 : r.rank k xs h b j = some w) : ¬ MinThree r ∧ ¬ SeedLaw r := by
  constructor
  · intro m
    exact e_no_minThree_triSplit_of_lt_nine hlt ⟨a,b,m k xs p i a u h1,m k xs q a b v h2,m k xs h b j w h3⟩
  · intro m
    exact e_no_minThree_triSplit_of_lt_nine hlt ⟨a,b,seedLength r m k xs p i a u h1,
      seedLength r m k xs q a b v h2,seedLength r m k xs h b j w h3⟩
end Independent2476

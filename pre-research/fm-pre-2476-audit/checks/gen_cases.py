from pathlib import Path
header='''import ChanExplore.ParityAlt
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Path Chan.Defs.Level Chan.Defs.Center
open PreTower.TopZero ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup ChanExplore.SplitNine
open ChanExplore.DropNine ChanExplore.LevelRelations ChanExplore.ExpandUpper ChanExplore.ParityAlt
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Independent2476
'''
text=header
rules=['carryDef','splitNineRule','regroupRule','dropRule']
cases={
'k6Pure9': [[[0,9]],[[0,3,6,9]],[[0,3,6,9]],[[0,3,6,9]]],
'k3dWitness': [[[0,9]],[[0,3,6,9]],[],[[0,3,6]]],
'gNonAlt8':[[[0,4,7]]]*4,
'depth2Witness13': [[[0,9,12]]]+[[[0,3,6,9,12],[0,9]]]*3,
'l1SplitVsRegroupDrop13': [[[0,9,12]],[[0,3,6,9,12],[0,9]],[[0,3,6,11]],[[0,3,6,12]]],
'l1RegroupVsDrop15': [[[0,9,14]],[[0,3,6,9,14]],[[0,3,6,11,14],[0,11]],[[0,3,6,14]]]}
for z,rows4 in cases.items():
 for r,rows in zip(rules,rows4):
  name='t_'+z+'_'+r
  cut='['+', '.join('⟨'+str(row)+', by decide, by decide, by decide⟩' for row in rows)+']'
  text+=f'def {name} : LevelTower {r} .firstSegment {z}.val :=\n  ⟨⟨{cut}, by decide⟩, by decide, by decide⟩\n'
  text+=f'example : ValidDecomp {name} = true ∧ IsTopZeroCanonical {name} = true := by decide +kernel\n'
text+='''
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
  simpa [hr] using (show decide (i+3 ≤ j) = true from by
    simpa [hr] using (Bool.and_eq_true_iff.mp (show
        (decide (i+3 ≤ j) && (List.range (j-i-2)).any (fun n => CanSeedCenter xs (i+n))) = true by
          simpa [hr] using hs)).1)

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
'''
text=text.replace('simpa [hr] using (show decide (i+3 ≤ j) = true from by\n    simpa [hr] using (Bool.and_eq_true_iff.mp (show','apply of_decide_eq_true\n  exact (Bool.and_eq_true_iff.mp (show').replace('simpa [hr] using hs)).1)','simpa [hr] using hs)).1')
Path('checks/Witnesses.lean').write_text(text)

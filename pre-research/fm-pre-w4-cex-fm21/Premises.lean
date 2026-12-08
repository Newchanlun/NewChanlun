import Fm21Stmts
import Fm21Witnesses
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanTest.LevelTowerWitnesses Chan.Proofs.LevelTowerBasics
namespace FM21Review
set_option maxRecDepth 100000
def actual (r : BlockRule.{0}) {base : AltSeq Nat} (t : LevelTower r policy base) :=
  t.stages?.any fun (lv,top) => (lv.map Prod.fst ++ [top]).length == 3 &&
    ((lv.map Prod.fst ++ [top])[1]?).any (fun s => s.items.length == 4) &&
    t.cuts[0]? == some [0,3,6,9,12] && top.items.length == 1
example : actual exactTriples rightmostTower = true ∧ ValidDecomp rightmostTower = true := by decide +kernel
example : MinThree exactTriples :=
  sameLevel_minThree 1 _ (sameLevel_minThree 0 _ nocap_minThree)
def retop := rightmostTower.stages?.any fun (_,st) =>
  st.items[0]? == BlockRule.coarsen alternating12.items 0 9 policy &&
    st.raw[0]? == some 0 && st.raw[1]? == some 9 && st.items[0]?.isSome
example : retop = true := by decide +kernel
example : DepthShiftRank exactTriples (sameLevelRule 0 noCapRule) 1 := by
 intro A inst j xs past i e
 cases j with
 | zero => rfl
 | succ j => simp [exactTriples,sameLevelRule]

-- 超过塔高：原底层静默，而请求的绝对深度 1 可以成块。
abbrev atOne := sameLevelRule 1 (silentRule.{0})
def three : AltSeq Nat := ⟨prices [0,1,0,1],by decide⟩
example : IsLocalCanonical (emptyTower atOne policy three) = true ∧
    (sameLevelRule 0 silentRule).ends 0 three.items [] 0 = [(3,0)] := by decide +kernel
example : DepthShiftRank atOne (sameLevelRule 0 silentRule) 1 := by
 intro A inst j xs past i e
 cases j with
 | zero => rfl
 | succ j => simp [atOne,sameLevelRule]
end FM21Review

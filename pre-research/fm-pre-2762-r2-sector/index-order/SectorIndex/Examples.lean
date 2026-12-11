import SectorIndex.Reader

namespace R2.SectorIndex
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Base
open Chan.Proofs.SymmetryBasics Chan.Proofs.InterfaceLaws ChanLab.Tower ChanLab.Signal
open Chan.Proofs.CanonicalTower
variable {T : Type}

/-- 两股折点互补，分别在分界价的上面、下面走平；没有一股单独复制参照全序。 -/
def components (r : T → ℚ) (m : ℚ) (i : Bool) (s : T) : ℚ :=
  if i then 1 + max (r s-m) 0 else 1 + min (r s) m

theorem splitAligned (r : T → ℚ) (m : ℚ) : Aligned r (components r m) := by
  constructor
  · intro s t h i; cases i
    · exact add_le_add_right (min_le_min_right m h) 1
    · exact add_le_add_right (max_le_max_right (0:ℚ) (sub_le_sub_right h m)) 1
  · intro s t h
    by_cases low : r s < m
    · refine ⟨false,?_⟩
      change 1+min (r s) m < 1+min (r t) m
      rw [min_eq_left low.le]; linarith only [lt_min h low]
    · refine ⟨true,?_⟩
      change 1+max (r s-m) 0 < 1+max (r t-m) 0
      rw [max_eq_left (by linarith),max_eq_left (by linarith)]; linarith

def weights (i : Bool) : ℚ := if i then 1 else 2
theorem posWeights : Positive weights := by intro i; cases i <;> decide

def sumAt (z m : ℚ) := 2*(1+min z m)+(1+max (z-m) 0)
theorem sumEq (r : T → ℚ) (m : ℚ) (t : T) :
    basket weights (components r m) t = sumAt (r t) m := by
  simp [basket,components,weights,sumAt]; ring

abbrev Tick := Fin 82
/-- 已审 82 顶点参考折线的有理数报价；只复用价列，不用期权模型。 -/
def ref82 (t : Tick) : ℚ := 1000+220*(t.val%2:Nat)+6*t.val
def ix82 := basket weights (components ref82 1300)
theorem sum82 (t : Tick) : ix82 t = sumAt (ref82 t) 1300 := sumEq .. 
theorem order82 : Same ref82 ix82 := (universal ..).2 (splitAligned ..) weights posWeights

set_option maxRecDepth 60000
set_option maxHeartbeats 8000000

def oldBase : AltSeq ℚ := ⟨poly ref82,by decide +kernel⟩
def idxBase : AltSeq ℚ := ⟨poly ix82,(sameAlt _ _ order82).1 oldBase.alternating⟩

def row0 : List Nat := [0,9,18,27,36,45,54,63,72,81]
def observedTwo (s : AltSeq ℚ) : Prop :=
 (canonicalCuts RRule .firstSegment s).take 2 = [row0,[0,72]] ∧
 (confirmedCuts RRule .firstSegment s).take 2 = [row0,[0,72]]
theorem readTwo : observedTwo oldBase ∧ observedTwo idxBase := by
  unfold observedTwo; decide +kernel

theorem fullIso : TowerStructIso RRule .firstSegment oldBase idxBase :=
  ChanLab.Option.Ratio.towerStructIso_carry_default_of_sameSegOrderType _ (commonOrder _ _ order82)

theorem positive82 (t : Tick) (i : Bool) : 0<ref82 t ∧ 0<components ref82 1300 i t := by
  have q : 0 < ref82 t := by unfold ref82; positivity
  refine ⟨q,?_⟩
  cases i <;> simp [components] <;> positivity

/-- 第一股在高价区走平，第二股在低价区走平。 -/
theorem partsFlatten :
    ref82 15 < ref82 17 ∧ components ref82 1300 false 15 = components ref82 1300 false 17 ∧
    ref82 0 < ref82 2 ∧ components ref82 1300 true 0 = components ref82 1300 true 2 := by decide +kernel

end R2.SectorIndex

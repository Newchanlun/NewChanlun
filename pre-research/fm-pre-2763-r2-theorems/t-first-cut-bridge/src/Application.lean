module
public import Books
public import Many
public import Chan.Proofs.TowerCloseout

@[expose] public section
namespace CutBridge
open Chan.Defs Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096

theorem allClosingAgree (w : World) :
    (book w .split).closingDir? = (book w .join).closingDir?  := by
  have c (r : Route) := Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq
    (tower w r) 1 (certify w r) (book w r) (consumed w r).1
  rw [c .split,c .join]
  rfl

def shortWorld (separated : Bool) : World := if separated then .gap else .touch

/-- 将通式直接应用到两条真实塔上：不是只在某个力度实例上枚举出相同布尔数。 -/
theorem onParsedBooks (g : Bool) (r : ForceRecipe) (m : ForceCompareMode) (hist : List ℚ) :
    isFirstBuy (book (shortWorld g) .join) (divJudge r m hist) 16 =
    (isFirstBuy (book (shortWorld g) .split) (divJudge r m hist) 16 && g) := by
  let w := shortWorld g
  let s := book w .split
  let j := book w .join
  let p := s.ledger.completed[0]'(by cases g <;> decide +kernel)
  let q := s.ledger.completed[1]'(by cases g <;> decide +kernel)
  let b := j.ledger.completed[0]'(by cases g <;> decide +kernel)
  let cs := centers w
  let u := cs[0]'(by cases g <;> decide +kernel)
  let v := cs[1]'(by cases g <;> decide +kernel)
  let x := cs[2]'(by cases g <;> decide +kernel)
  let z := cs[3]'(by cases g <;> decide +kernel)
  have H := joinBuyAnyLength s j 16 p q b v x [u] [z]
    (by cases g <;> decide +kernel) (by cases g <;> decide +kernel)
    (by cases g <;> decide +kernel) (by cases g <;> decide +kernel) (by cases g <;> decide +kernel)
    (by cases g <;> decide +kernel) (by cases g <;> decide +kernel)
    (by cases g <;> decide +kernel) (by cases g <;> decide +kernel)
    (by cases g <;> decide +kernel) (by cases g <;> decide +kernel) (by cases g <;> decide +kernel)
    (by cases g <;> decide +kernel) (by cases g <;> decide +kernel) (allClosingAgree w)
    (by cases g <;> decide +kernel) (by cases g <;> decide +kernel) r m hist
  have h : decide (down v x) = g := by cases g <;> decide +kernel
  simpa only [h] using H

end CutBridge

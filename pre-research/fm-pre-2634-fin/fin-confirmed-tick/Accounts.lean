module
public import Window
public import Result
namespace ConfirmedTick.Accounts
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Dynamics
open FinClockFrame (rule pivots)
open NewClockTree SessionResult
@[expose] public section

/-- 在一个实际成功的逐拍帧上同时列出外缘、正式趋势侧门、连接段实价及最终窗口。 -/
structure TickBill where
  opened : Option Nat
  marks : List Nat
  scope : List SessionRead.Zone
  separated : Bool
  bridge : Option (Nat × Nat × ℚ × ℚ)
  trend : Bool
  deriving Repr, DecidableEq

def bill (h : List ℚ) (side : Dir) : Option TickBill := (frame? h).map fun f =>
  let zs := DivGeometry.sameScope f.stage 0 h.length
  let bridge := do
    let q::p::_ := zs.reverse | none
    guard (p.stop<q.start)
    let b ← f.stage.steps[p.stop]?
    let l ← f.stage.steps[q.start-1]?
    let first ← h[b.source.first]?
    let last ← h[l.source.last]?
    pure (b.source.first,l.source.last,first,last)
  ⟨f.opened,f.stage.marks,zs.map SessionRead.zone,DivGeometry.trendSide side zs,bridge,
    (DivGeometry.trendWindow? f 0 side).isSome⟩

def densePrices : List ℚ := [150,160,151,158,148,149,128,130,116,123,100]
def mirror := densePrices.map (fun p => 300-p)

/-- 同一股票树、行权价及截至第 15 拍的股票历史；逐拍读法与固定日段各自独立取价。 -/
theorem crossedReaders (w : Leaf) (hw : 15≤w.val) :
    let n := timed 17 w
    let l := timed 18 w
    (frame? n).isNone ∧ (frame? l).isNone ∧
    (FinClockFrame.frame? n).isNone ∧ (FinClockFrame.frame? l).isNone ∧
    SessionRead.trace SessionRead.standard n .canonical=some cut ∧
    SessionRead.trace SessionRead.standard l .canonical=some cut ∧
    SessionRead.trace SessionRead.standard n .confirmed=some pos ∧
    SessionRead.trace SessionRead.standard l .confirmed=some pos ∧
    TrendDiv rule analysis 0 0 n .down spec .strict=false ∧
    TrendDiv rule analysis 0 0 l .down spec .strict=false ∧
    (label n).1=false ∧ (label l).1=true := by
  dsimp only; rw [(atom w hw).1,(atom w hw).2]
  exact ⟨by decide +kernel,by decide +kernel,oldClock.2.2.1,oldClock.2.2.2,
    traces.2.2.2.2.1,traces.2.2.2.2.2,traces.1,traces.2.1,neverTrend ..,neverTrend ..,
    congrArg Prod.fst opposite.2.2.1,congrArg Prod.fst opposite.2.2.2.1⟩

end
end ConfirmedTick.Accounts

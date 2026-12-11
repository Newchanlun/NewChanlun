import Cases
import ChanLab.Proved.Fin.Xidx.TwoCenters

namespace QCert.Selected
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center ChanLab.Fin.Xidx
open QCert QCert.Cases

/-- 已接到目标带的原生实选器；段与两枢价格判断均由目标带自身作出。 -/
theorem selected_exact (xs : List ℚ) (rct : Receipt (xs.map point).length) {ks}
    (ok : Prog.verify (oracle (xs.map point).get)
      (readyQ pol oldPenRule (List.finRange (xs.map point).length)) rct = some (some ks)) :
    ((consume pol oldPenRule (xs.map point) rct).map
      (fun ps => let ss := (parseSegments .main ps 0).items; branch ss ss.length)) =
      some (fullBranch xs) := by
  rw [consume_exact pol oldPenRule .preferEarlier _ _ ok]
  rfl

def braid : List Int → List Int
  | [] => []
  | a::as => 4*a :: ((a::as).zip as).flatMap (fun (u,v) =>
      [4*u+3*(v-u),4*u+(v-u),4*v])
def market (z : List Int) := (stairs (braid z)).map (fun k => (k.lo : ℚ))
def mA := market [5,23,8,27,9,40,29,46,28,49]
def mB := market [5,12,8,15,11,18,14,21,17,25]
def windows (xs : List ℚ) :=
  (ChanLab.Signal.greedyCenters .maxExt (parse xs) 0 (parse xs).length).map
    (fun z => (z.start,z.stop,z.a.source.first,z.cover.getLast?.map (fun s => s.source.last)))
def branchName : RelPos → String
  | .separatedUp => "上涨" | .expansionUp => "向上扩展" | .separatedDown => "下跌"
  | .expansionDown => "向下扩展" | .coresOverlap => "核重叠"
#eval (mA.length,(pens mA).length,(parse mA).length,windows mA,(fullBranch mA).map branchName)
#eval (mB.length,(pens mB).length,(parse mB).length,windows mB,(fullBranch mB).map branchName)
#eval (Prog.holds (oracle (mB.map point).get) (issue pol oldPenRule (mA.map point)),
  (consume pol oldPenRule (mB.map point) (issue pol oldPenRule (mA.map point))).isSome)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
/-- 同一原 K→笔回执不足以传递恰选两枢：新造的两带均为 111 拍，相邻边均可连。 -/
theorem two_center_boundary :
    mA.length = 111 ∧ mB.length = 111 ∧
    (consume pol oldPenRule (mB.map point) (issue pol oldPenRule (mA.map point))).isSome = true ∧
    (pens mA).map QCert.nativeRow = (pens mB).map QCert.nativeRow ∧
    (pens mA).length = 27 ∧ (parse mA).length = 7 ∧ (parse mB).length = 5 ∧
    windows mA = [(0,3,1,some 61),(3,7,61,some 109)] ∧
    windows mB = [(0,3,1,some 61)] ∧
    fullBranch mA = some .expansionUp ∧ fullBranch mB = none := by decide +kernel

end QCert.Selected

import HighControl
import CutCheck

namespace QSC.Markets
open Chan.Defs.Base ChanLab.Fin.Xidx QCert QCert.Selected
private def expect (ok : Bool) (tag : String) : IO Unit := do
  unless ok do throw (IO.userError ("回归失败：" ++ tag))
  IO.println ("通过：" ++ tag)

def regression : IO Unit := do
  expect (orig == (true,false,true,false)) "单模型：原甲乙各签自己，不互签"
  expect (localWord A == some [(81,85,true),(89,93,true),(81,89,false)] &&
    localWord B == some [(81,85,true),(89,93,true),(81,89,true),(93,85,true)] &&
    localCheck == some (some 0,some 2,false,false,false)) "原生局部：两份词、交叉拒签与截短拒签"
  expect (backendStats == some (28,79,78,79,84,false) && !frontHits 5 21 &&
    [307,308,309].all (fun q : ℚ => pointCase (variant q) == (true,true) && variant q 21 == 308))
    "真实端点 5/21 的小于、等于、大于共签同一结构；前后均不询问这一对"
  expect (inactive.all (fun (_,_,a,b) => a && b) && A 8 == 188) "无关拍 3/8 两侧翻序"
  expect (bstats == some (84,false) && !frontHits 89 81 &&
    ([531,532,533,535] : List ℚ).all (fun q => oldOK (at89 q) && sameSigProbe (at89 q)) &&
    select (at89 531) == some wanted && select (at89 532) == some other && wanted != other &&
    select (change (at89 531) 3 190) == some wanted && select (change (at89 533) 3 186) == some other)
    "84 个背景原子不含 81/89；只改第89拍，闭界签原生不同段、尾与枢；非单坐标限制"
  expect (select (at89 535) == some other && select (at89 (1063/2)) == some wanted &&
      select (at89 (1065/2)) == some other && select (at89 540) == some other &&
      (select (at89 530)).isNone && (select (at89 541)).isNone) "未作出票模板的目标也可通过（含分数）"
  expect (!suppressTie && !lieAboutBranch && !check (variant 307) logA.dropLast &&
    (select (at89 532) logA.dropLast).isNone) "缺并列臂、伪分支、截断原票均拒"
  expect (oldOK B && (select B).isNone && oldOK (change (variant 307) 81 521) &&
    pointCase (change (variant 307) 81 521) == (false,true)) "拒签区分真反例与保守漏签"
  expect (highProbe == some (0,false,true) && highSame &&
    localWord highControl == some [(81,85,true),(89,93,true),(81,89,true),(93,85,false)])
    "低端等号仍须验另一端；不并也可能得到与并入相同的完整下游签名"
  expect (firstWorkSplit == some 23 &&
    ((List.range 28).find? (fun n => pref (pens mA) n != pref (pens mB) n)) == some 24 &&
    ((List.range 112).find? (fun n => cutView (mA.take n) != cutView (mB.take n))) == some 99)
    "最早工作列/原笔前缀/原K前缀：23/24/99"
end QSC.Markets

def main : IO Unit := QSC.Markets.regression

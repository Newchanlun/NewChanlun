module

public import ChanLab.Proved.Base.QueryCertificate

/-! 可反复区分三件事：全窗弱序与回执、合法守卫与规范票、没有笔票与没有笔。 -/

@[expose] public section

namespace ChanLab.Base.QueryCertificate.Examples
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

def pol : InitIncludePolicy := ⟨.up⟩
def pt (x : Int) : Bar Int := ⟨x,x,le_rfl⟩
def bar (a b : Int) (h : a ≤ b) : Bar Int := ⟨a,b,h⟩
def mixed (v h : Int) (e : 14 ≤ h) : List (Bar Int) :=
  ([10,0,2,v,8,10,16].map pt) ++ [bar 14 h e] ++
  [12,10,8,5,1,3,6,9,12,19,14].map pt
def A := mixed 4 16 (by decide)
def B := mixed 7 16 (by decide)
def lateTop := mixed 4 17 (by decide)
def disp (p : Pen Int) := (p.dir == .up,p.source.first,p.source.last)
def penRows (xs : List (Bar Int)) := (parsePens oldPenRule (klineNormalize pol xs)).map disp
def gA := penLog pol oldPenRule A

-- 只有最后一个「高点是否严格更新」的答案不同。
def baseTie : List (Bar Int) := [bar 2 5 (by decide),bar 1 5 (by decide)]
def brokeTie : List (Bar Int) := [bar 2 5 (by decide),bar 1 6 (by decide)]
def diffWalk : List (Bar Int) := [bar 2 5 (by decide),bar 2 4 (by decide)]
def np := normQ pol (List.finRange 2)
def short := Prog.record (oracle baseTie.get) np
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- 两带在第 3/14 拍的次序翻转，回执仍通过；第 6/7 拍并列留早。 -/
theorem sparse_nontrivial :
    (A[3]).lo < (A[14]).lo ∧ (B[14]).lo < (B[3]).lo ∧
    gA.any (fun (q,_) => (q.lhs.val = 3 && q.rhs.val = 14) ||
      (q.lhs.val = 14 && q.rhs.val = 3)) = false ∧
    (consumePens pol oldPenRule B gA).map (List.map disp) =
      some [(true,1,6),(false,6,12),(true,12,17)] ∧
    penRows lateTop = [(true,1,7),(false,7,12),(true,12,17)] ∧
    (consumePens pol oldPenRule lateTop gA).isNone = true := by decide +kernel

/-- 互换并列高点的两个拍号：问题数、各题真值都对，但不是该程序问过的题。 -/
def swapped : Receipt 2 :=
  short.dropLast ++ [(⟨.hi,.lt,⟨1,by decide⟩,⟨0,by decide⟩⟩,false)]

theorem guardAndPath :
    swapped.length = short.length ∧ Prog.holds (oracle baseTie.get) swapped = true ∧
    consumeNormalize pol baseTie swapped = none ∧
    Prog.holds (oracle brokeTie.get) short.dropLast = true ∧
    consumeNormalize pol brokeTie short.dropLast = none ∧
    (klineNormalize pol baseTie).map MergedBar.highAt = [0] ∧
    (klineNormalize pol brokeTie).map MergedBar.highAt = [1] ∧
    klineNormalize pol baseTie = klineNormalize pol diffWalk ∧
    Prog.holds (oracle diffWalk.get) short = false := by decide +kernel

def tooClose := ([5,1,9,2,11,3,13,4,14,10] : List Int).map pt
theorem outside_is_not_empty :
    issuePens pol oldPenRule tooClose = none ∧
    consumePens pol oldPenRule tooClose (penLog pol oldPenRule tooClose) = none ∧
    penRows tooClose = [(true,1,8)] ∧
    (consumePens pol oldPenRule ([] : List (Bar Int)) []) = some [] := by decide +kernel

end ChanLab.Base.QueryCertificate.Examples

module

public import ChanLab.Proved.Fin.Xidx.Tape

/-! # 从原 K 实取两个中枢，再读第 20 课的走势分支

从段 0 起取完整 maxExt 账本；仅在恰好两枢时读两者的 `zZone`。核用首、第三段，
外缘只用与首段同向的 Z 段（博文 020:52、54、58）。`ended` 在同一份 242 拍解析结果上
剔除开放尾段。行内原 K 末拍是覆盖段来源的右端，不是在线确认时刻。
-/

namespace ChanLab.Fin.Xidx
open Chan.Defs Chan.Defs.Order Chan.Defs.Center Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Base
open ChanLab.Signal

@[expose] public section

/-- 板块与两只具名股各自使用同一个读法。 -/
def branch (ss : List (Seg ℚ)) (hi : Nat) : Option RelPos :=
  match greedyCenters .maxExt ss 0 hi with
  | [a,b] => some (relPos a.zZone b.zZone)
  | _ => none

def fullBranch (p : List ℚ) := branch (parse p) (parse p).length

inductive Extent where | full | ended
  deriving DecidableEq, Repr

def trace (p : List ℚ) := segmentTrace .main (pens p) 0

def stop (p : List ℚ) : Extent → Nat
  | .full => (parse p).length
  | .ended => (((trace p).map (·.endedBy.isSome)).takeWhile id).length

structure CenterRow where
  start : Nat
  stop : Nat
  firstTick : Nat
  lastTick : Option Nat
  zd : ℚ
  zg : ℚ
  dd : ℚ
  gg : ℚ
  zStarts : List Nat
  deriving DecidableEq, Repr

def row (z : Center ℚ) : CenterRow :=
  ⟨z.start, z.stop, z.a.source.first, z.cover.getLast?.map (fun s => s.source.last),
   z.zZone.core.lo, z.zZone.core.hi, z.zZone.hull.lo, z.zZone.hull.hi,
   z.zSegs.map (fun s => s.source.first)⟩

def book (ss : List (Seg ℚ)) (hi : Nat) := (greedyCenters .maxExt ss 0 hi).map row

def stockBranch : World → RelPos | .a => .separatedUp | .b => .expansionUp | .c => .expansionDown
def basketBranch : World → RelPos | .a => .expansionUp | .b => .separatedUp | .c => .separatedDown

/-- 下标窗右开、源拍两端均含。去尾仅收短后枢的段窗与末源拍。 -/
def expectedBook (w : World) (basket : Bool) (e : Extent) : List CenterRow :=
  let n := if w == .a && basket then 10 else 8
  let hi := if e == .full then n else n-1
  let last := some (if e == .full then 240 else if w == .a then 228 else 204)
  match w, basket with
  | .a, false => [⟨0,4,4,some 144,12,28,10,30,[4,52]⟩, ⟨4,hi,144,last,36,50,31,52,[144,216]⟩]
  | .a, true  => [⟨0,6,4,some 144,12,28,10,32,[4,52,96]⟩, ⟨6,hi,144,last,36,50,31,52,[144,216]⟩]
  | .b, false => [⟨0,4,4,some 124,15,30,7,35,[4,28]⟩, ⟨4,hi,124,last,41,50,32,56,[124,148]⟩]
  | .b, true  => [⟨0,4,4,some 124,15,30,7,35,[4,28]⟩, ⟨4,hi,124,last,41,49,37,50,[124,192]⟩]
  | .c, false => [⟨0,4,4,some 124,30,45,25,53,[4,28]⟩, ⟨4,hi,124,last,10,19,4,28,[124,148]⟩]
  | .c, true  => [⟨0,4,4,some 124,30,45,25,53,[4,28]⟩, ⟨4,hi,124,last,11,19,10,23,[124,192]⟩]

end
public section

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- 全带的笔数与终止标记：每列恰好最后一个段开放。 -/
theorem traceShape (w : World) :
    (pens (P w)).length = 54 ∧ (pens (Q w)).length = 54 ∧ (pens (B w)).length = 56 ∧
    ((trace (P w)).map (·.endedBy.isSome)) = List.replicate 7 true ++ [false] ∧
    ((trace (Q w)).map (·.endedBy.isSome)) = List.replicate 7 true ++ [false] ∧
    ((trace (B w)).map (·.endedBy.isSome)) =
       List.replicate (if w == .a then 9 else 7) true ++ [false] := by
  cases w <;> decide +kernel

/-- 由终止标记取连续前缀的真实右界，可直接交给同一个选枢器。 -/
theorem endedStops (w : World) :
    stop (P w) .ended = 7 ∧ stop (Q w) .ended = 7 ∧
    stop (B w) .ended = (if w == .a then 9 else 7) := by
  obtain ⟨_,_,_,p,q,b⟩ := traceShape w
  simp only [stop, p, q, b]
  cases w <;> decide

/-- 九条原带的全部 18 个账本，逐项含两枢源窗、核、同向 Z 外缘及成员起拍。 -/
theorem centerBooks (w : World) (e : Extent) :
    book (parse (P w)) (stop (P w) e) = expectedBook w false e ∧
    book (parse (Q w)) (stop (Q w) e) = expectedBook w false e ∧
    book (parse (B w)) (stop (B w) e) = expectedBook w true e := by
  obtain ⟨p,q,b⟩ := segmentTables w
  cases e with
  | full => simp only [stop, p, q, b]; cases w <;> decide +kernel
  | ended =>
    obtain ⟨hp,hq,hb⟩ := endedStops w
    rw [p,q,b,hp,hq,hb]; cases w <;> decide +kernel

/-- 020:58 在甲由上涨转向上扩展，乙反向，丙由向下扩展转下跌；全段与去尾同读。 -/
theorem branchFlip (w : World) (e : Extent) :
    branch (parse (P w)) (stop (P w) e) = some (stockBranch w) ∧
    branch (parse (Q w)) (stop (Q w) e) = some (stockBranch w) ∧
    branch (parse (B w)) (stop (B w) e) = some (basketBranch w) ∧ stockBranch w ≠ basketBranch w := by
  obtain ⟨p,q,b⟩ := segmentTables w
  cases e with
  | full => simp only [stop, p, q, b]; cases w <;> decide +kernel
  | ended =>
    obtain ⟨hp,hq,hb⟩ := endedStops w
    rw [p,q,b,hp,hq,hb]; cases w <;> decide +kernel

/-- 甲：任取同一块规，两股全字段同构；篮子 10 段、个股 8 段，已违反同构的等长项。 -/
theorem ruleSeparation (r : BlockRule) :
    StructIso r (parse (P .a)) (parse (Q .a)) ∧ ¬ StructIso r (parse (B .a)) (parse (P .a)) := by
  obtain ⟨p,q,b⟩ := segmentTables .a
  rw [p,q,b]
  exact ⟨structIso_refl _ _, fun h =>
    (by decide +kernel : (expectedBasket .a).length ≠ (expectedStock .a).length) h.1⟩

end
end ChanLab.Fin.Xidx

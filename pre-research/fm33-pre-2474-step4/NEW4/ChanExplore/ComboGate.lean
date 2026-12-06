import ChanExplore.Combo
import ChanExplore.ComboHull
import ChanExplore.RawValid

namespace FM33.ComboGate

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Absorb (Cut Row Win sizes cutAt openRow)
open FM33.Absorb.B (reduceB shift rowAt)
open FM33.Combo (breakPure81 atTime81 winner81 walkB81 traceB81)
open FM33.ComboHull (HullRow attachHull projHull)
open FM33.Table2474 (SegRow projRows)
open FM33.Step4 (rawSlice RawSegValid RawValid RawValidAll)
variable {P : Type _} [LinearOrder P]

/-- 原始笔列从下标 `i` 起是否存在至少三笔且原始前三笔有公共交（`065:48`）。 -/
def rawStartValid (origPens : List (Pen P)) (i : Nat) : Bool :=
  match origPens.drop i with
  | a :: b :: c :: _ => decide (overlapsList a.range [b.range, c.range])
  | _ => false

/-- 原始笔列切片 `[s, e)` 是否不越界且通过主干 `segmentOfPens`。 -/
def rawSliceValid (origPens : List (Pen P)) (s e : Nat) (reason : Option SegTermKind) : Bool :=
  decide (s < e ∧ e ≤ origPens.length) &&
    (segmentOfPens s reason (rawSlice origPens s e)).isSome

theorem rawSliceValid_iff_rawSegValid (origPens : List (Pen P)) (s e : Nat) (reason : Option SegTermKind) :
    rawSliceValid origPens s e reason = true ↔ RawSegValid origPens (s, e, reason) := by
  simp [rawSliceValid, RawSegValid, and_assoc]

/-- 附加在组合候选分界确认上的原始笔门类型。 -/
abbrev RawGate (P : Type _) [LinearOrder P] :=
  List (Pen P) → (Nat → Nat) → Nat → SegTermKind → Bool

/-- 无门（退化为组合候选 7）。 -/
def gateNone : RawGate P := fun _ _ _ _ => true

/-- `ComboGateNext` 门：转折点 `pos n` 起的原始前三笔必须有公共交。 -/
def gateNext : RawGate P := fun origPens pos n _ =>
  rawStartValid origPens (pos n)

/-- `ComboGateCur` 门（附加对比）：被确认结束的那一段 `[pos 0, pos n)` 的原始切片必须通过 `segmentOfPens`。 -/
def gateCur : RawGate P := fun origPens pos n r =>
  rawSliceValid origPens (pos 0) (pos n) (some r)

/-- `ComboGateBoth` 门：同时要求新段起点原始前三笔有公共交，且被确认结束段原始切片通过 `segmentOfPens`。 -/
def gateBoth : RawGate P := fun origPens pos n r =>
  rawStartValid origPens (pos n) && rawSliceValid origPens (pos 0) (pos n) (some r)

/-- 通用加门单刻候选选择：门不通过则跳过该候选继续扫描。 -/
def atTimeGate (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) : Option (Win P) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakPure81 a.dir chunk after
    let s ← segmentOfPens 0 (some r) chunk
    if g origPens pos n r then
      let f ← after.head?
      let k := after.length - 1
      let c ← if r = .noGap then cutAt a.dir f after.tail k else some ⟨f, 0⟩
      return ⟨⟨s, n, some k⟩, n, c⟩
    else none

/-- 按确认时刻取最早通过门并确认的候选。 -/
def winnerGate (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) : Option (Win P) :=
  ps.inits.findSome? (atTimeGate g origPens pos)

/-- 通用加门主循环。 -/
def walkGate (g : RawGate P) (origPens : List (Pen P)) (pos : Nat → Nat)
    (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel + 1 =>
    match winnerGate g origPens pos ps with
    | none => (openRow 0 0 ps).toList.map (rowAt pos)
    | some w =>
      let k := w.row.confirmIdx.getD 0
      let (qs, h) := reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size + 1))
      rowAt pos w.row :: walkGate g origPens (shift pos w.size w.cut.extra (k - w.cut.extra) h) qs fuel

/-- 通用加门轨迹入口。 -/
def traceGate (g : RawGate P) (origPens : List (Pen P)) (start : Nat) : List (Row P) :=
  let ps := origPens.drop start
  walkGate g origPens (start + ·) ps ps.length

/-- 通用加门 `ComboHull` 入口：保留切点并附挂覆盖原始笔的实际高低区间。 -/
def traceGateHull (g : RawGate P) (origPens : List (Pen P)) (start : Nat) : List (HullRow P) :=
  (traceGate g origPens start).map (attachHull origPens)

-- 具名加门候选入口

def traceGateNext (origPens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceGate gateNext origPens start

def traceGateBoth (origPens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceGate gateBoth origPens start

def traceGateCur (origPens : List (Pen P)) (start : Nat) : List (Row P) :=
  traceGate gateCur origPens start

def runGateNext (origPens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceGateNext origPens start)

def runGateBoth (origPens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceGateBoth origPens start)

def runGateCur (origPens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceGateCur origPens start)

def traceGateNextHull (origPens : List (Pen P)) (start : Nat) : List (HullRow P) :=
  traceGateHull gateNext origPens start

def traceGateBothHull (origPens : List (Pen P)) (start : Nat) : List (HullRow P) :=
  traceGateHull gateBoth origPens start

def traceGateCurHull (origPens : List (Pen P)) (start : Nat) : List (HullRow P) :=
  traceGateHull gateCur origPens start

/-! ## 无门退化为组合候选 7 -/

theorem atTimeGate_none (origPens : List (Pen P)) (pos : Nat → Nat) (ps : List (Pen P)) :
    atTimeGate gateNone origPens pos ps = atTime81 0 0 ps := by
  simp [atTimeGate, gateNone, atTime81]

theorem winnerGate_none (origPens : List (Pen P)) (pos : Nat → Nat) (ps : List (Pen P)) :
    winnerGate gateNone origPens pos ps = winner81 0 0 ps := by
  unfold winnerGate winner81
  congr 1
  funext xs
  exact atTimeGate_none origPens pos xs

theorem walkGate_none (origPens : List (Pen P)) (pos : Nat → Nat) (ps : List (Pen P)) (fuel : Nat) :
    walkGate gateNone origPens pos ps fuel = walkB81 pos ps fuel := by
  induction fuel generalizing pos ps with
  | zero => rfl
  | succ f ih =>
    simp only [walkGate, walkB81, winnerGate_none]
    cases winner81 0 0 ps with
    | none => rfl
    | some w => simp only [ih]

theorem traceGate_none (origPens : List (Pen P)) (start : Nat) :
    traceGate gateNone origPens start = traceB81 origPens start :=
  walkGate_none origPens (start + ·) (origPens.drop start) (origPens.drop start).length

end FM33.ComboGate

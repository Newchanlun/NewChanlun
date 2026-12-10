import Chan.Defs.Base.Pen
import Chan.Defs.Path.History
namespace Chan.Exec

open Chan.Defs.Path

universe u v w x

section Framework

variable {A : Type u} {B : Type v}

/-- 纯函数增量机（经典 Moore 机，单步不读位置）。需要原始下标的执行体在状态里自带计数器。 -/
structure Machine (A : Type u) (B : Type v) where
  State : Type w
  init : State
  step : State → A → State
  read : State → B

/-- 从初值吃进整段历史。 -/
def Machine.run (m : Machine.{u, v, w} A B) (h : History A) : m.State := h.foldl m.step m.init

/-- 增量读数。 -/
def Machine.eval (m : Machine.{u, v, w} A B) (h : History A) : B := m.read (m.run h)

/-- [N] 精化映射：在每个前缀上，增量读数等于批量重算（待证清单第 1 项的统一形状）。 -/
def Refines (m : Machine.{u, v, w} A B) (batch : History A → B) : Prop :=
  ∀ h, m.eval h = batch h

end Framework
end Chan.Exec
namespace Chan.Exec

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path

universe u

section Layers

variable {P : Type u} [LinearOrder P]

/-- 包含处理执行体状态：已落定部分（逆序）、待定末根、当前合并方向、已到达根数。 -/
structure KlineState (P : Type u) [LinearOrder P] where
  doneRev : List (MergedBar P)
  pending : Option (MergedBar P)
  dir : Dir
  count : Nat

/-- 初值：开头方向由策略给定。 -/
def KlineState.init (policy : InitIncludePolicy) : KlineState P := ⟨[], none, policy.initial, 0⟩

/-- 单步：只拿待定末根与新根比较，与 `klineNormalize.loop` 逐步对应。 -/
def KlineState.step (s : KlineState P) (b : Bar P) : KlineState P :=
  match s.pending with
  | none => ⟨s.doneRev, some (MergedBar.singleton b s.count), s.dir, s.count + 1⟩
  | some a =>
    let next := MergedBar.singleton b s.count
    if hasInclusion a.range b then ⟨s.doneRev, some (mergePair s.dir a next), s.dir, s.count + 1⟩
    else ⟨a :: s.doneRev, some next, if a.range.hi < b.hi then .up else .down, s.count + 1⟩

/-- 读数：已落定部分接待定末根。 -/
def KlineState.read (s : KlineState P) : List (MergedBar P) :=
  match s.pending with
  | none => []
  | some a => (a :: s.doneRev).reverse

/-- 包含处理执行体。 -/
def klineMachine (policy : InitIncludePolicy) : Machine.{u, u, u} (Bar P) (List (MergedBar P)) where
  State := KlineState P
  init := KlineState.init policy
  step := KlineState.step
  read := KlineState.read

/-- [U（笔层全称）] K 线层精化：包含处理执行体在每个前缀上等于 `klineNormalize`。 -/
theorem klineMachine_refines (policy : InitIncludePolicy) :
    Refines (klineMachine (P := P) policy) (klineNormalize policy) := by
  have loop_eq : ∀ (xs : List (Bar P)) (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
      (a : MergedBar P),
      KlineState.read (xs.foldl KlineState.step (⟨doneRev, some a, dir, i⟩ : KlineState P)) =
        klineNormalize.loop i dir doneRev a xs := by
    intro xs
    induction xs with
    | nil => intro i dir doneRev a; simp [KlineState.read, klineNormalize.loop]
    | cons b bs ih =>
      intro i dir doneRev a
      simp only [List.foldl_cons, KlineState.step, klineNormalize.loop]
      split_ifs <;> exact ih _ _ _ _
  intro h
  cases h with
  | nil => rfl
  | cons y ys => exact loop_eq ys 1 policy.initial [] (MergedBar.singleton y 0)

/-- 末三根合并 K 线上的窗口分型（至多一个）；`i` 为左根在合并序列中的下标。复用主干扫描器。 -/
def window3 (i : Nat) (a b c : MergedBar P) : List (LocalFractal P) := scanFractalsFrom i [a, b, c]

/-- 分型执行体状态：包含处理状态与右翼已落定的分型（逆序）。 -/
structure FractalState (P : Type u) [LinearOrder P] where
  kline : KlineState P
  settledRev : List (LocalFractal P)

/-- 初值。 -/
def FractalState.init (policy : InitIncludePolicy) : FractalState P := ⟨KlineState.init policy, []⟩

/-- 单步：旧待定根刚落定时，以它为右翼的窗口从此不变，并入已落定分型。 -/
def FractalState.step (s : FractalState P) (b : Bar P) : FractalState P :=
  let k' := s.kline.step b
  if k'.doneRev.length = s.kline.doneRev.length + 1 then
    match k'.doneRev with
    | c :: b' :: a :: _ => ⟨k', (window3 (k'.doneRev.length - 3) a b' c).reverse ++ s.settledRev⟩
    | _ => ⟨k', s.settledRev⟩
  else ⟨k', s.settledRev⟩

/-- 读数：已落定分型接末窗口（右翼为待定根）。 -/
def FractalState.read (s : FractalState P) : List (LocalFractal P) :=
  let bars := s.kline.read
  s.settledRev.reverse ++
    match bars.reverse with
    | c :: b :: a :: _ => window3 (bars.length - 3) a b c
    | _ => []

/-- 分型执行体。 -/
def fractalMachine (policy : InitIncludePolicy) : Machine.{u, u, u} (Bar P) (List (LocalFractal P)) where
  State := FractalState P
  init := FractalState.init policy
  step := FractalState.step
  read := FractalState.read
/-- 笔执行参数：笔规则与破平策略。执行体对二者参数化。 -/
structure PenExecParams where
  rule : PenRule
  tie : PenTiePolicy
  deriving DecidableEq

/-- 笔执行体状态：分型状态、已落定分型上的在线折栈（`penPivots.stepPivots` 的左折）与已并入个数。 -/
structure PenState (P : Type u) [LinearOrder P] where
  fractal : FractalState P
  stack : List (PenPivotCluster P)
  folded : Nat

/-- 初值。 -/
def PenState.init (policy : InitIncludePolicy) : PenState P := ⟨FractalState.init policy, [], 0⟩

/-- 单步：只把新落定的分型并入折栈。连边只读两端中心之间的合并 K 线（`validPenPair_congr_take`）。 -/
def PenState.step (p : PenExecParams) (s : PenState P) (b : Bar P) : PenState P :=
  let f' := s.fractal.step b
  let bars := f'.kline.read
  let edge := fun y z => decide (ValidPenPair p.rule bars y z)
  let fresh := (f'.settledRev.take (f'.settledRev.length - s.folded)).reverse
  ⟨f', fresh.foldl (penPivots.stepPivots edge) s.stack, f'.settledRev.length⟩

/-- 端点读数：末窗口分型临时并栈，取锚链后做全局饱和修补（与 `penPivots` 同一燃料）。
本层有两处非局部环节：全局饱和修补，以及折栈回溯（可一直回到栈底，见撤销族）。 -/
def PenState.pivots (p : PenExecParams) (s : PenState P) : List (LocalFractal P) :=
  let bars := s.fractal.kline.read
  let allPivots := s.fractal.read
  let edge := fun y z => decide (ValidPenPair p.rule bars y z)
  let stack := (allPivots.drop s.folded).foldl (penPivots.stepPivots edge) s.stack
  let anchor := stack.head?.map (fun c => (c.first.1 :: c.first.2).reverse)
  penPivots.saturatePivots p.tie edge allPivots (2 * allPivots.length ^ 2 + 1) (anchor.getD [])

/-- 笔读数。 -/
def PenState.read (p : PenExecParams) (s : PenState P) : List (Pen P) :=
  match s.pivots p with
  | [] => []
  | f :: fs => connectPivots ⟨f, none, by simp⟩ fs

/-- 笔执行体。 -/
def penMachine (policy : InitIncludePolicy) (p : PenExecParams) :
    Machine.{u, u, u} (Bar P) (List (Pen P)) where
  State := PenState P
  init := PenState.init policy
  step := PenState.step p
  read := PenState.read p

end Layers
end Chan.Exec

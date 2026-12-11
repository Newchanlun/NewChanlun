module

public import Chan.Proofs.InterfaceLaws
public import Chan.Proofs.TrendTypeBasics
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Defs.Level.SameLevelSearchLead
public import Chan.Defs.Signal.Phase

/-!
# W5 M9 草稿（#2754）：走势类型层 `trendTypeRule` 候选定义与待证陈述

本机起草件，不入库。定义级声明不冻结；全部定理以 `sorry` 占位，只过类型检查。
标签：U = 对一切（满足所列接口前提的）块规则；R(rule) = 只对指定规则；M = 具体模型或见证；N = 不涉规则。

## 候选定义的公共骨架

- 子规则 `sub` 在同一层段列上**从 0 起**按占优块尾贪心行走（`subBlocks`），得到子块列；
  不从本规则的块首 `i` 起走，因为原子口径下本规则的切点可以落在子块内部（见报告 §2.3）。
- 每个子块按 `UnitPolicy` 读成若干「单元」（起、止、中枢）：
  `rep` 取块内贪心极大中枢列的末枢、整块一个单元（候选甲口径，字面「子规则块串成」）；
  `atomic` 把块内贪心极大中枢列逐枢拆成原子单元（与 #2752 `AtomicBlock` 口径对应）。
- 单元流上取「极大同向分离链」：相邻单元中枢的 `zZone.hull` 满足 `gapUp`（或 `gapDown`）就接续，
  方向必须一致；第一个不接续的单元是「终结单元」。
- `rank` 对块尾 `j` 函数式：只有链尾一个候选；默认（`openTail = false`）要求终结单元已出现。
- `confirmed` 要求链已终结，且起点不晚于链尾的所有子块都被子规则确认。
- `past` 不读：子规则的历史由从 0 起的重走自行给出。
-/

@[expose] public section

namespace Scratch.W5M9

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.TrendTypeBasics

universe u

section Defs

variable {P : Type u} [LinearOrder P]

/-! ## 一、子规则行走 -/

/-- 子规则自 `i` 起的下一切点：占优块尾中最小者。子规则满足 `DeterministicRule` 时即唯一占优块尾。 -/
def subNext? (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    Option Nat :=
  ((sub.ends k xs past i).filter (fun q => sub.preferred k xs past i q.1)).head?.map Prod.fst

/-- 带燃料的子规则贪心行走；每项是（块首、块尾、该块首处的逆序既往切点）。 -/
def subBlocksAux (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) :
    Nat → List Nat → Nat → List (Nat × Nat × List Nat)
  | 0, _, _ => []
  | fuel + 1, past, i =>
    match subNext? sub k xs past i with
    | none => []
    | some j => if i < j then (i, j, past) :: subBlocksAux sub k xs fuel (i :: past) j else []

/-- 子规则在本层段列上从 0 起的规范行走（燃料为段数加一，足够）。 -/
def subBlocks (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) : List (Nat × Nat × List Nat) :=
  subBlocksAux sub k xs (xs.length + 1) [] 0

/-- 由行走得到的切点行，以 0 开头。 -/
def subRow (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) : List Nat :=
  0 :: (subBlocks sub k xs).map (fun q => q.2.1)

/-! ## 二、块内中枢与单元 -/

/-- 在 `[pos, hi)` 内最早的三段成核点（与 #2752 `firstSeedIn` 同口径）。 -/
def firstSeedIn (xs : List (Seg P)) (pos hi : Nat) : Option Nat :=
  if pos + 3 ≤ hi then
    ((List.range (hi - 2 - pos)).map (pos + ·)).find? (fun s => CanSeedCenter xs s)
  else none

/-- 块 `[pos, hi)` 内的贪心极大中枢列：最早成核、沿固定核延伸到脱核或块尾，再从其右界续找
（与 #2752 `greedyCenters .maxExt` 同口径，此处用燃料代替良基递归）。 -/
def blockCentersAux (xs : List (Seg P)) (hi : Nat) : Nat → Nat → List (Center P)
  | 0, _ => []
  | fuel + 1, pos =>
    match firstSeedIn xs pos hi with
    | none => []
    | some s =>
      let stop := min hi (s + extRun xs s)
      match Center.window? xs s stop with
      | none => []
      | some z => if pos < stop then z :: blockCentersAux xs hi fuel stop else []

def blockCenters (xs : List (Seg P)) (a b : Nat) : List (Center P) :=
  blockCentersAux xs b (b - a + 1) a

/-- 子块读成单元的口径。 -/
inductive UnitPolicy where
  /-- 候选甲（字面口径）：整块一个单元，代表枢取块内贪心极大中枢列末项（#2752 `blockRepCenter?`）。 -/
  | rep
  /-- 候选乙（原子口径）：块内每个贪心极大中枢一个单元，前枢单元止于该枢右界，末枢单元止于块尾。 -/
  | atomic
  deriving DecidableEq

/-- 把块 `[a, b)` 的中枢列切成原子单元：前枢止于自身右界，末枢止于 `b`。 -/
def atomize (a b : Nat) : List (Center P) → List (Nat × Nat × Center P)
  | [] => []
  | [z] => [(a, b, z)]
  | z :: z' :: rest => (a, z.stop, z) :: atomize z.stop b (z' :: rest)

def blockUnits (pol : UnitPolicy) (xs : List (Seg P)) (a b : Nat) : List (Nat × Nat × Center P) :=
  match pol with
  | .rep =>
    match (blockCenters xs a b).getLast? with
    | some z => [(a, b, z)]
    | none => []
  | .atomic => atomize a b (blockCenters xs a b)

/-- 子块列逐块展开为单元流；遇到读不出中枢的子块即截断，不跳过。 -/
def unitsOfBlocks (pol : UnitPolicy) (xs : List (Seg P)) :
    List (Nat × Nat × List Nat) → List (Nat × Nat × Center P)
  | [] => []
  | (a, b, _) :: rest =>
    match blockUnits pol xs a b with
    | [] => []
    | us => us ++ unitsOfBlocks pol xs rest

/-! ## 三、接续与极大链 -/

/-- 走势类型层的参数：单元口径、可选连接段门（#2752 `requireConn`）、末尾是否给未终结的临时块。 -/
structure TrendTypeParams where
  units : UnitPolicy
  requireConn : Bool
  openTail : Bool
  deriving DecidableEq

/-- 候选甲：字面口径。 -/
def TrendTypeParams.repA : TrendTypeParams := ⟨.rep, false, false⟩
/-- 候选乙：原子口径。 -/
def TrendTypeParams.atomicB : TrendTypeParams := ⟨.atomic, false, false⟩

/-- 相邻两枢的接续方向：复用 FM-24 的 `zZone.hull` 跳空判据；`requireConn` 另要求两枢不紧挨。 -/
def joinKind (requireConn : Bool) (z1 z2 : Center P) : Option TrendKind :=
  if requireConn && !(decide (z1.stop < z2.start)) then none
  else if decide (gapUp z1.zZone.hull z2.zZone.hull) then some .uptrend
  else if decide (gapDown z1.zZone.hull z2.zZone.hull) then some .downtrend
  else none

/-- 沿固定方向 `d` 吸收同向接续单元；返回（链尾、是否已见终结单元）。 -/
def chainFrom (rc : Bool) (d : TrendKind) (prev : Center P) (prevStop : Nat) :
    List (Nat × Nat × Center P) → Nat × Bool
  | [] => (prevStop, false)
  | (_, s, z) :: rest =>
    if joinKind rc prev z == some d then chainFrom rc d z s rest else (prevStop, true)

/-- 单元流首项起的极大同向链：（形态、链尾、是否已终结）。 -/
def chainHead? (rc : Bool) : List (Nat × Nat × Center P) → Option (TrendKind × Nat × Bool)
  | [] => none
  | [(_, s, _)] => some (.consolidation, s, false)
  | (_, s1, z1) :: (_, s2, z2) :: rest =>
    match joinKind rc z1 z2 with
    | none => some (.consolidation, s1, true)
    | some d =>
      let r := chainFrom rc d z2 s2 rest
      some (d, r.1, r.2)

/-- 本层段列上全部单元。 -/
def unitStream (p : TrendTypeParams) (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) :
    List (Nat × Nat × Center P) :=
  unitsOfBlocks p.units xs (subBlocks sub k xs)

/-- 自单元首 `i` 起的走势类型读数；`i` 不是单元首时无值。 -/
def trendTypeAt? (p : TrendTypeParams) (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (i : Nat) : Option (TrendKind × Nat × Bool) :=
  chainHead? p.requireConn ((unitStream p sub k xs).dropWhile (fun q => q.1 != i))

/-- 块尾：已终结，或 `openTail` 时取临时链尾。 -/
def trendTypeEnd? (p : TrendTypeParams) (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (i : Nat) : Option Nat :=
  match trendTypeAt? p sub k xs i with
  | some (_, e, closed) => if closed || p.openTail then some e else none
  | none => none

/-- 已确认：链已终结，且起点不晚于链尾的全部子块都被子规则确认（含终结单元所在子块）。 -/
def trendTypeConfirmed (p : TrendTypeParams) (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (i j : Nat) : Bool :=
  (match trendTypeAt? p sub k xs i with
   | some (_, e, true) => j == e
   | _ => false) &&
  (subBlocks sub k xs).all (fun q => !(decide (q.1 ≤ j)) || sub.confirmed k xs q.2.2 q.1 q.2.1)

end Defs

/-- 走势类型层规则实例（参数化）：块 = 子规则块读成的单元串成的极大走势类型。 -/
def trendTypeRuleWith (p : TrendTypeParams) (sub : BlockRule.{u}) : BlockRule.{u} where
  rank k xs _past i j :=
    match trendTypeEnd? p sub k xs i with
    | some e => if j == e then some 0 else none
    | none => none
  confirmed k xs _past i j := trendTypeConfirmed p sub k xs i j

/-- 票面名：取字面口径（候选甲）。原子口径见 `trendTypeRuleAtomic`。 -/
abbrev trendTypeRule (sub : BlockRule.{u}) : BlockRule.{u} := trendTypeRuleWith .repA sub
abbrev trendTypeRuleAtomic (sub : BlockRule.{u}) : BlockRule.{u} := trendTypeRuleWith .atomicB sub

/-- 走势类型形态读数器。 -/
def trendKindAt? {P : Type u} [LinearOrder P] (p : TrendTypeParams) (sub : BlockRule.{u}) (k : Nat)
    (xs : List (Seg P)) (i : Nat) : Option TrendKind :=
  (trendTypeAt? p sub k xs i).map (·.1)

/-- 规则甲：现行冻结默认九段规则。 -/
abbrev ruleJia : BlockRule.{u} := carryNineRule CarryNineParams.default

/-- 规则丙（038:26 的同级别分解候选）：目标层三段成核即完成、带前导搜索；深度 0 不读子规则。 -/
abbrev ruleBing (sub0 : BlockRule.{u}) : BlockRule.{u} := sameLevelSearchLeadRule 0 sub0

section Item4

variable {P : Type u} [LinearOrder P]

/-- 「一般来说」的显式化：九段延伸且三凸包相交（`nineAt`），中间两个三段窗口各自成核，
且第九段之后还有成核位置（给乙提供终结单元）。原文的限定不在结论里消失，而是作为前提挂出。 -/
structure NineGeneric (xs : List (Seg P)) (i : Nat) : Prop where
  nine : nineAt xs i = true
  seed3 : CanSeedCenter xs (i + 3) = true
  seed6 : CanSeedCenter xs (i + 6) = true
  after : ∃ s, i + 9 ≤ s ∧ CanSeedCenter xs s = true

/-- 甲在九段内不被途径二抢先截块：同为「一般来说」的显式前提。 -/
def NoEarlyUpgrade (xs : List (Seg P)) (i : Nat) : Prop :=
  ∀ j, j < i + 9 → earlyTimingPullback xs i j = false

end Item4
end Scratch.W5M9

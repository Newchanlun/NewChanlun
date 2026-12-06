import Chan.Proofs.CanonicalTowerExistence

/-!
# 票 #2476 第二步：洁净九段三分规则 `cleanSplitRule` 与对照规则定义

本文件基于主干固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 的 `Chan.Defs` 与 `Chan.Proofs`，
在探索命名空间 `ChanExplore.CleanSplit2476` 内定义：
1. 候选块规则 `cleanSplitRule`（`cleanNineAt`、`CleanSplitState`、`stepCleanSplitState`、
   `cleanSplitClass`、`cleanSplitScore`、`cleanSplitConfirmed`）；
2. 与主干现行默认九段规则 `carryNineRule CarryNineParams.default` 对应的切点展开与合并算子
   `expandCleanNineSplits`、`collapseCleanNineSplits`；
3. 第一步研究的两个结构合法对照规则 `regroupRule` 与 `dropRule` 的忠实定义（原样沿用
   `fm-pre-2476-nine` 中 `Regroup.lean` 与 `DropNine.lean` 的规则体）；
4. 可计算规范塔求值器 `evalLocalRow`、`evalTowerCuts` 及具体段列与折线构造辅助函数。
-/

namespace ChanExplore.CleanSplit2476

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section CleanSplitDef

variable {P : Type u} [LinearOrder P]

/-- 洁净九段判定：位置 `seed` 处现行 `nineAt` 成立，且按 3+3+3 切开后三组各自在闭区间口径下
    满足主干 `Center.CanSeedCenter`。 -/
def cleanNineAt (xs : List (Seg P)) (seed : Nat) : Bool :=
  nineAt xs seed &&
    Center.CanSeedCenter xs seed &&
    Center.CanSeedCenter xs (seed + 3) &&
    Center.CanSeedCenter xs (seed + 6)

/-- 位置 `i` 在段列 `xs` 上是否触发洁净九段三分（首核 `s` 满足 `cleanNineAt xs s = true`）。 -/
def isCleanNineUpgradeAt (xs : List (Seg P)) (i : Nat) : Bool :=
  (firstSeedFrom xs i).any (cleanNineAt xs)

/-- 洁净九段三分状态机：由 `BlockRule` 的 `past` 重建当前块首 `i` 处于三分三块中的哪一段。 -/
inductive CleanSplitState where
  | fresh
  | mid (e2 e3 : Nat)
  | last (e3 : Nat)
  | invalid
  deriving DecidableEq

/-- 沿一条块首步进 `cur → next` 更新洁净三分状态：
    - 九段窗口成立且 `cleanNineAt` 成立：唯一合法首块尾为 `s + 3`，推进至 `.mid (s + 6) (s + 9)`；
    - 九段窗口成立但 `cleanNineAt` 不成立（含某组不成核的 `nineAt` 升级与普通九段封顶）：
      保持主干现行记成一块，唯一合法块尾为 `s + 9`，推进回 `.fresh`；
    - 未满九段窗口：仅当首核已在当前段列脱核（`s + extRun xs s < xs.length`）时允许步进回 `.fresh`，
      确保任意非 `.invalid` 状态在前缀延拓下保持不变。 -/
def stepCleanSplitState (xs : List (Seg P)) (st : CleanSplitState) (cur next : Nat) :
    CleanSplitState :=
  if !(cur < next && next ≤ xs.length) then .invalid
  else match st with
  | .invalid => .invalid
  | .mid e2 e3 => if next == e2 then .last e3 else .invalid
  | .last e3 => if next == e3 then .fresh else .invalid
  | .fresh =>
    match firstSeedFrom xs cur with
    | none => .invalid
    | some s =>
      if (Center.window? xs s (s + 9)).isSome then
        if cleanNineAt xs s then
          if next == s + 3 then .mid (s + 6) (s + 9) else .invalid
        else
          if next == s + 9 then .fresh else .invalid
      else
        if s + extRun xs s < xs.length then .fresh else .invalid

/-- 沿升序块首链 `p_0, p_1, ..., i` 推进状态机。 -/
def walkCleanSplitState (xs : List (Seg P)) : CleanSplitState → List Nat → CleanSplitState
  | st, [] => st
  | st, [_] => st
  | st, cur :: next :: rest =>
    walkCleanSplitState xs (stepCleanSplitState xs st cur next) (next :: rest)

/-- 由 `BlockRule` 的逆序既往块首 `past` 和当前块首 `i` 重建状态。 -/
def evalCleanSplitState (xs : List (Seg P)) (past : List Nat) (i : Nat) : CleanSplitState :=
  walkCleanSplitState xs .fresh (past.reverse ++ [i])

/-- `cleanSplitRule` 的块类别（`some 1` 为升级或途径二，`some 0` 为普通九段封顶或未满九段脱核）：
    在 `.fresh` 状态下与 `carryClass CarryNineParams.default` 逐条件一致，唯一差别是当
    `cleanNineAt xs seed = true` 时，将块尾由 `seed + 9` 改为 `seed + 3`，再由 `.mid`、`.last`
    依次给出 `[seed + 3, seed + 6)` 与 `[seed + 6, seed + 9)`。 -/
def cleanSplitClass (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  if j > xs.length || j ≤ i then none
  else match evalCleanSplitState xs past i with
  | .invalid => none
  | .mid e2 _ => if j == e2 then some 1 else none
  | .last e3 => if j == e3 then some 1 else none
  | .fresh =>
    match firstSeedFrom xs i with
    | none => none
    | some seed =>
      if j < seed + 3 then none
      else
        let cap := seed + 9
        if cleanNineAt xs seed then
          if j == seed + 3 then some 1 else none
        else if cap ≤ j && (Center.window? xs seed cap).isSome then
          if j != cap then none
          else if nineAt xs seed then some 1 else some 0
        else if earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j) then some 1
        else if cap ≤ j then none
        else
          match Center.window? xs seed j, xs[j]? with
          | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
          | _, _ => none

/-- 优先级打分（与主干 `carryScore` 同构）：首个 `some 1` 得 2，后续 `some 1` 得 1，`some 0` 得 0。 -/
def cleanSplitScore (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  match cleanSplitClass xs past i j with
  | some 1 => some (if (List.range j).any (fun t => cleanSplitClass xs past i t == some 1) then 1 else 2)
  | some 0 => some 0
  | _ => none

/-- 在线确认标志（与主干 `carryNineRule CarryNineParams.default` 对齐）：
    - 首个升级块（得分 2，涵盖洁净三分后的三块、非洁净 `nineAt` 整块、最早途径二块）立即确认；
    - 在 `.fresh` 状态下，没有更早 `some 1` 的普通九段封顶块（`atCarryCap`）照现行确认。 -/
def cleanSplitConfirmed (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Bool :=
  cleanSplitScore xs past i j == some 2 ||
    (evalCleanSplitState xs past i == .fresh &&
      atCarryCap CarryNineParams.default xs i j &&
      !(List.range j).any (fun t => cleanSplitClass xs past i t == some 1))

/-- 洁净九段三分候选块规则 `cleanSplitRule`。 -/
def cleanSplitRule : BlockRule.{u} where
  rank _ xs past i j := cleanSplitScore xs past i j
  confirmed _ xs past i j := cleanSplitConfirmed xs past i j

/-- 将现行默认九段规则在 `xs` 上的切点行中的每个洁净九段升级块 `[i, s+9)` 展开为
    `[i, s+3, s+6, s+9]`，其余块（含某组不成核的九段升级块）保持原样。 -/
def expandCleanNineSplits (xs : List (Seg P)) : List Nat → List Nat
  | [] => []
  | [i] => [i]
  | i :: j :: rest =>
    match firstSeedFrom xs i with
    | some s =>
      if cleanNineAt xs s && j == s + 9 then
        i :: (s + 3) :: (s + 6) :: expandCleanNineSplits xs (j :: rest)
      else
        i :: expandCleanNineSplits xs (j :: rest)
    | none => i :: expandCleanNineSplits xs (j :: rest)

/-- 逆操作：将 `cleanSplitRule` 切点行中的每个洁净九段三分块组
    `i :: (s+3) :: (s+6) :: (s+9) :: rest` 合并回 `i :: (s+9) :: rest`。 -/
def collapseCleanNineSplits (xs : List (Seg P)) : List Nat → List Nat
  | [] => []
  | [i] => [i]
  | i :: j1 :: rest =>
    match firstSeedFrom xs i with
    | some s =>
      if cleanNineAt xs s && j1 == s + 3 then
        match rest with
        | [] => [i, j1]
        | [j2] => [i, j1, j2]
        | j2 :: j3 :: tail =>
          if j2 == s + 6 && j3 == s + 9 then
            i :: collapseCleanNineSplits xs (j3 :: tail)
          else i :: collapseCleanNineSplits xs (j1 :: j2 :: j3 :: tail)
      else i :: collapseCleanNineSplits xs (j1 :: rest)
    | none => i :: collapseCleanNineSplits xs (j1 :: rest)
termination_by l => l.length

end CleanSplitDef

section Step1ReferenceRules

variable {P : Type u} [LinearOrder P]

/-- 合法奇数三分法谓词（原样沿用第一步 `Nine.lean`）。 -/
def ValidTriSplit (n : Nat) (t : Nat × Nat × Nat) : Prop :=
  t.1 + t.2.1 + t.2.2 = n ∧ 3 ≤ t.1 ∧ 3 ≤ t.2.1 ∧ 3 ≤ t.2.2 ∧
    t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2 % 2 = 1

/-- 穷举全部合法奇数三分法的列表（原样沿用第一步 `Nine.lean`）。 -/
def validTriSplits (n : Nat) : List (Nat × Nat × Nat) :=
  (List.range (n + 1)).flatMap fun a =>
    (List.range (n + 1)).flatMap fun b =>
      let c := n - a - b
      if a + b + c = n ∧ 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 then
        [(a, b, c)]
      else []

/-- 区间 `[l, r)` 内是否存在可成核三段窗口（原样沿用第一步 `Nine.lean`）。 -/
def hasSeedIn (xs : List (Seg P)) (l r : Nat) : Bool :=
  decide (l + 3 ≤ r) &&
    (List.range (r - l - 2)).any (fun d => Center.CanSeedCenter xs (l + d))

/-- 三组粗化凸包是否有公共交（原样沿用第一步 `Nine.lean`）。 -/
def triHullsOverlap (xs : List (Seg P)) (i a b c : Nat) : Bool :=
  let dir := CoarseDirPolicy.firstSegment
  match BlockRule.coarsen xs i (i + a) dir,
        BlockRule.coarsen xs (i + a) (i + a + b) dir,
        BlockRule.coarsen xs (i + a + b) (i + a + b + c) dir with
  | some g1, some g2, some g3 => decide (overlapsList g1.range [g2.range, g3.range])
  | _, _, _ => false

/-- 第一步对照规则 `regroupRule`：最早合法奇数三分法搜索。 -/
def firstRegroupSplit? (xs : List (Seg P)) (s : Nat) : Option (Nat × Nat × Nat) :=
  (List.range (xs.length - s + 1)).findSome? fun n =>
    if (Center.window? xs s (s + n)).isSome then
      (validTriSplits n).find? fun (a, b, c) =>
        hasSeedIn xs s (s + a) &&
        hasSeedIn xs (s + a) (s + a + b) &&
        hasSeedIn xs (s + a + b) (s + a + b + c) &&
        triHullsOverlap xs s a b c
    else none

/-- `regroupRule` 状态机。 -/
inductive RegroupState where
  | fresh
  | mid (e2 e3 : Nat)
  | last (e3 : Nat)
  | invalid
  deriving DecidableEq

/-- `regroupRule` 状态转移。 -/
def stepRegroupState (xs : List (Seg P)) (st : RegroupState) (cur next : Nat) : RegroupState :=
  if !(cur < next && next ≤ xs.length) then .invalid
  else match st with
  | .invalid => .invalid
  | .mid e2 e3 => if next == e2 then .last e3 else .invalid
  | .last e3 => if next == e3 then .fresh else .invalid
  | .fresh =>
    match firstSeedFrom xs cur with
    | none => .invalid
    | some s =>
      match firstRegroupSplit? xs s with
      | some (a, b, c) =>
        if next == s + a then .mid (s + a + b) (s + a + b + c) else .invalid
      | none =>
        if s + extRun xs s < xs.length then .fresh else .invalid

/-- 沿块首链推进 `regroupRule` 状态。 -/
def walkRegroupState (xs : List (Seg P)) : RegroupState → List Nat → RegroupState
  | st, [] => st
  | st, [_] => st
  | st, cur :: next :: rest =>
    walkRegroupState xs (stepRegroupState xs st cur next) (next :: rest)

/-- 由 `past` 重建 `regroupRule` 状态。 -/
def evalRegroupState (xs : List (Seg P)) (past : List Nat) (i : Nat) : RegroupState :=
  walkRegroupState xs .fresh (past.reverse ++ [i])

/-- `regroupRule` 块类别。 -/
def regroupClass (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  if j > xs.length || j ≤ i then none
  else match evalRegroupState xs past i with
  | .invalid => none
  | .mid e2 _ => if j == e2 then some 1 else none
  | .last e3 => if j == e3 then some 1 else none
  | .fresh =>
    match firstSeedFrom xs i with
    | none => none
    | some s =>
      if j < s + 3 then none
      else match firstRegroupSplit? xs s with
      | some (a, _, _) => if j == s + a then some 1 else none
      | none =>
        if earlyTimingPullback xs s j && blockExtWithin 9 (xs.extract i j) then some 1
        else
          match Center.window? xs s j, xs[j]? with
          | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
          | _, _ => none

/-- `regroupRule` 优先级打分。 -/
def regroupScore (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  match regroupClass xs past i j with
  | some 1 => some (if (List.range j).any (fun t => regroupClass xs past i t == some 1) then 1 else 2)
  | some 0 => some 0
  | _ => none

/-- `regroupRule` 确认标志。 -/
def regroupConfirmed (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Bool :=
  regroupScore xs past i j == some 2

/-- 第一步对照块规则 `regroupRule`。 -/
def regroupRule : BlockRule.{u} where
  rank _ xs past i j := regroupScore xs past i j
  confirmed _ xs past i j := regroupConfirmed xs past i j

/-- 第一步对照规则 `dropRule` 状态机。 -/
inductive DropState where
  | ready (minStart : Nat)
  | emit3 (e2 e3 : Nat)
  | emit2 (e2 nextMin : Nat)
  | invalid
  deriving DecidableEq

/-- `dropRule` 状态转移。 -/
def stepDropState (xs : List (Seg P)) (st : DropState) (cur next : Nat) : DropState :=
  if !(cur < next && next ≤ xs.length) then .invalid
  else match st with
  | .invalid => .invalid
  | .emit3 e2 e3 => if next == e2 then .emit2 e3 e3 else .invalid
  | .emit2 e2 nextMin => if next == e2 then .ready nextMin else .invalid
  | .ready minStart =>
    if minStart < cur then .invalid
    else match firstSeedFrom xs minStart with
    | none => .invalid
    | some s =>
      if (Center.window? xs s (s + 9)).isSome then
        if next == s + 3 then
          match Center.CanSeedCenter xs (s + 3), Center.CanSeedCenter xs (s + 6) with
          | true, true => .emit3 (s + 6) (s + 9)
          | true, false => .emit2 (s + 6) (s + 9)
          | false, true => .emit2 (s + 9) (s + 9)
          | false, false => .ready (s + 9)
        else .invalid
      else
        if s + extRun xs s < xs.length then .ready next else .invalid

/-- 沿块首链推进 `dropRule` 状态。 -/
def walkDropState (xs : List (Seg P)) : DropState → List Nat → DropState
  | st, [] => st
  | st, [_] => st
  | st, cur :: next :: rest =>
    walkDropState xs (stepDropState xs st cur next) (next :: rest)

/-- 由 `past` 重建 `dropRule` 状态。 -/
def evalDropState (xs : List (Seg P)) (past : List Nat) (i : Nat) : DropState :=
  match past.reverse ++ [i] with
  | [] => .invalid
  | p0 :: _ => walkDropState xs (.ready p0) (past.reverse ++ [i])

/-- `dropRule` 块类别。 -/
def dropClass (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  if j > xs.length || j ≤ i then none
  else match evalDropState xs past i with
  | .invalid => none
  | .emit3 e2 _ => if j == e2 then some 1 else none
  | .emit2 e2 _ => if j == e2 then some 1 else none
  | .ready minStart =>
    if minStart < i then none
    else match firstSeedFrom xs minStart with
    | none => none
    | some seed =>
      if j < seed + 3 then none
      else
        let cap := seed + 9
        if (Center.window? xs seed cap).isSome then
          if j == seed + 3 then some 1 else none
        else if earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j) then some 1
        else if cap ≤ j then none
        else
          match Center.window? xs seed j, xs[j]? with
          | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
          | _, _ => none

/-- `dropRule` 优先级打分。 -/
def dropScore (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  match dropClass xs past i j with
  | some 1 => some (if (List.range j).any (fun t => dropClass xs past i t == some 1) then 1 else 2)
  | some 0 => some 0
  | _ => none

/-- `dropRule` 确认标志。 -/
def dropConfirmed (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Bool :=
  dropScore xs past i j == some 2

/-- 第一步对照块规则 `dropRule`。 -/
def dropRule : BlockRule.{u} where
  rank _ xs past i j := dropScore xs past i j
  confirmed _ xs past i j := dropConfirmed xs past i j

end Step1ReferenceRules

section ComputableEval

variable {P : Type u} [LinearOrder P]

/-- 单步唯一占优块尾求值器。 -/
def evalUniqueWinner (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) : Option Nat :=
  match winners r k xs past i with
  | [j] => some j
  | _ => none

/-- 燃料驱动的单层局部切点行求值器。 -/
def evalWalkFuel (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) :
    Nat → List Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, past, i =>
    match evalUniqueWinner r k xs past i with
    | none => []
    | some j => j :: evalWalkFuel r k xs fuel (i :: past) j

/-- 单层从起点 0 出发的局部切点行求值器。 -/
def evalLocalRow (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) : List Nat :=
  0 :: evalWalkFuel r k xs (xs.length + 1) [] 0

/-- 燃料驱动的逐层规范塔切点表求值器。 -/
def evalTowerFuel (r : BlockRule.{u}) (dir : CoarseDirPolicy) :
    Nat → Nat → Stage P → List (List Nat)
  | 0, _, _ => []
  | fuel + 1, k, s =>
    let lc := evalLocalRow r k s.items
    if lc.length < 2 then []
    else
      let row := lc.map (fun idx => s.raw[idx]?.getD 0)
      match s.ascend dir row with
      | none => []
      | some (_, up) => row :: evalTowerFuel r dir fuel (k + 1) up

/-- 任意底层 `AltSeq` 上给定块规则的规范塔原始切点表求值器。 -/
def evalTowerCuts (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :
    List (List Nat) :=
  evalTowerFuel r dir (base.items.length + 1) 0 (Stage.bottom base)

/-- 用价格折线顶点序列构造 `List (Seg Nat)`。 -/
def segsOfPrices (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    ⟨if a < b then .up else .down,
     ⟨min a b, max a b, le_trans (min_le_left _ _) (le_max_left _ _)⟩,
     ⟨i, i + 1, by omega⟩⟩

/-- 从 `(dirIsUp, lo, hi)` 列表构造一般段列 `List (Seg Nat)`（可用于非共端段列）。 -/
def segsOfSpecs (specs : List (Bool × Nat × Nat)) : List (Seg Nat) :=
  specs.zipIdx.map fun ((isUp, lo, hi), i) =>
    ⟨if isUp then .up else .down,
     ⟨min lo hi, max lo hi, le_trans (min_le_left _ _) (le_max_left _ _)⟩,
     ⟨i, i + 1, by omega⟩⟩

/-- 价格序列是否严格交替折线。 -/
def isStrictZigzagPrices : List Nat → Bool
  | [] => true
  | [_] => true
  | [a, b] => decide (a ≠ b)
  | a :: b :: c :: rest =>
    decide (a ≠ b) && decide ((a < b && c < b) || (b < a && b < c)) &&
      isStrictZigzagPrices (b :: c :: rest)

/-- 将已由内核验证的切点表包装成真正的 `LevelTower`。 -/
def mkTowerOfCuts (r : BlockRule.{0}) (dir : CoarseDirPolicy) (base : AltSeq Nat)
    (rows : List (List Nat))
    (hrows : rows.all (fun row => decide (2 ≤ row.length) &&
      decide (row.IsChain (· < ·)) &&
      row.all (fun x => decide (x ≤ base.items.length)) &&
      decide (row.head? = some 0)) = true)
    (hnest : (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j)) = true)
    (hreal : (realize dir (Stage.bottom base) rows).isSome = true) :
    LevelTower r dir base := by
  have hmem_row : ∀ row ∈ rows,
      2 ≤ row.length ∧ row.IsChain (· < ·) ∧ (∀ x ∈ row, x ≤ base.items.length) ∧ row.head? = some 0 := by
    intro row hmem
    have h := List.all_eq_true.mp hrows row hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  let chains : List (CutChain base.items.length) :=
    rows.attach.map fun ⟨row, hmem⟩ =>
      let h := hmem_row row hmem
      ⟨row, List.ne_nil_of_length_pos (by omega), h.2.1, h.2.2.1⟩
  have hmarks : chains.map CutChain.marks = rows := by
    simp [chains]
  have hnested : ∀ p ∈ chains.zip chains.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks := by
    intro p hp j hj
    have hmap : (chains.zip chains.tail).map (fun q => (q.1.marks, q.2.marks)) =
        rows.zip rows.tail := by
      have hz : ∀ (l : List (CutChain base.items.length)),
          (l.zip l.tail).map (fun q => (q.1.marks, q.2.marks)) =
            (l.map CutChain.marks).zip (l.map CutChain.marks).tail := by
        intro l
        cases l with
        | nil => rfl
        | cons a tl =>
          simp only [List.tail_cons, List.map_cons]
          induction tl generalizing a with
          | nil => rfl
          | cons b rest ih =>
            simp only [List.zip_cons_cons, List.map_cons, ih b]
      rw [hz chains, hmarks]
    have hmem_pair : (p.1.marks, p.2.marks) ∈ rows.zip rows.tail := by
      rw [← hmap]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have hsub := List.all_eq_true.mp hnest (p.1.marks, p.2.marks) hmem_pair
    have hct := List.all_eq_true.mp hsub j hj
    exact List.contains_iff_mem.mp hct
  have hanch : ∀ c ∈ chains, c.anchoredZero := by
    intro c hc
    obtain ⟨⟨row, hmem⟩, _, rfl⟩ := List.mem_map.mp hc
    exact (hmem_row row hmem).2.2.2
  exact ⟨⟨chains, hnested⟩, hanch, by simpa only [hmarks] using hreal⟩

end ComputableEval

end ChanExplore.CleanSplit2476

import ChanExplore.Nine

namespace ChanExplore.NineK6

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center ChanExplore.Nine

/-!
# K6（塔的对照与具体输入求值）

本模块只用全终止递归（无 `partial def`）对四条规则在代表性输入上求值并由内核验证。
-/

/-- 单层贪心走一步，收集从 `0` 起的唯一占优局部切点列。 -/
def greedyRowStep (r : BlockRule.{0}) (k : Nat) (xs : List (Seg Nat))
    (past : List Nat) (i : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    let es := r.ends k xs past i
    match (es.filter (fun e => r.preferred k xs past i e.1)).map Prod.fst with
    | [j] => j :: greedyRowStep r k xs (i :: past) j fuel
    | _ => []

/-- 逐层贪心构造塔的原始切点行表、各层升层后的段区间列表，以及顶层 `i > 0` 是否有块。 -/
def evalTowerAux (r : BlockRule.{0}) (k : Nat) (s : Stage Nat) :
    Nat → List (List Nat) × List (List (Nat × Nat)) × Bool
  | 0 => ([], [], false)
  | fuel + 1 =>
    let tail := greedyRowStep r k s.items [] 0 s.items.length
    match tail with
    | [] =>
      let topNonZero := (List.range s.items.length).any fun i =>
        decide (0 < i) && !(r.ends k s.items [] i).isEmpty
      ([], [], topNonZero)
    | _ :: _ =>
      let lc := 0 :: tail
      let raw := lc.map (fun idx => s.raw[idx]?.getD 0)
      match s.ascend .firstSegment raw with
      | none => ([], [], true)
      | some (_, up) =>
        let (rows, stages, badTop) := evalTowerAux r (k + 1) up fuel
        let ranges := up.items.map (fun seg => (seg.range.lo, seg.range.hi))
        (raw :: rows, ranges :: stages, badTop)

/-- 在底层 `AltSeq Nat` 上求值塔：返回 `(原始切点行表, 各上层段区间列表, 顶层非零起点是否有块)`。 -/
def evalTower (r : BlockRule.{0}) (base : AltSeq Nat) :
    List (List Nat) × List (List (Nat × Nat)) × Bool :=
  evalTowerAux r 0 (Stage.bottom base) (base.items.length + 1)

def carryDef : BlockRule.{0} := carryNineRule CarryNineParams.default
def sl0Carry : BlockRule.{0} := sameLevelRule 0 carryDef
def sl1Carry : BlockRule.{0} := sameLevelRule 1 carryDef
def sl1NoCap : BlockRule.{0} := sameLevelRule 1 noCapRule

/-- 输入 1（9 段）：纯九段同核、三组各自成核。 -/
def k6Pure9 : Zigzag Nat :=
  ⟨⟨segsOfPrices [0, 1, 0, 1, 0, 1, 0, 1, 0, 1], by decide⟩, by decide⟩

/-- 输入 2（9 段，即 K3d）：九段同核、最后一组不成核。 -/
def k6LastFail9 : Zigzag Nat := k3dWitness

/-- 输入 3（9 段，即 K5/069:423）：三组各自成核且三凸包重合，但九段不围绕同一个核。 -/
def k6General9 : Zigzag Nat := k5GeneralWitness

/-- 输入 4（10 段，069:423 + 第 10 段脱核）：`sameLevelRule 1 carryDef` 认出第 1 层块 `[0, 9]`。 -/
def k6General10 : Zigzag Nat :=
  ⟨⟨segsOfPrices [0, 1, 0, 3, 2, 3, 0, 1, 0, 3, 2], by decide⟩, by decide⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 核验输入 1（`[0,1,0,1,0,1,0,1,0,1]`）上各规则的塔与升级标签。 -/
theorem k6_eval_pure9 :
    carryClass CarryNineParams.default k6Pure9.val.items [] 0 9 = some 1 ∧
    carryScore CarryNineParams.default k6Pure9.val.items [] 0 9 = some 2 ∧
    evalTower carryDef k6Pure9.val = ([[0, 9]], [[(0, 1)]], false) ∧
    evalTower noCapRule k6Pure9.val = ([], [], false) ∧
    evalTower sl0Carry k6Pure9.val = ([[0, 3, 6, 9]], [[(0, 1), (0, 1), (0, 1)]], false) ∧
    evalTower sl1Carry k6Pure9.val = ([[0, 9]], [[(0, 1)]], false) ∧
    evalTower sl1NoCap k6Pure9.val = ([], [], false) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 核验输入 2（`[0,2,0,2,0,3,2,3,0,1]`）上各规则的塔。 -/
theorem k6_eval_lastFail9 :
    carryClass CarryNineParams.default k6LastFail9.val.items [] 0 9 = some 1 ∧
    evalTower carryDef k6LastFail9.val = ([[0, 9]], [[(0, 3)]], false) ∧
    evalTower noCapRule k6LastFail9.val = ([], [], true) ∧
    evalTower sl0Carry k6LastFail9.val = ([[0, 3, 6]], [[(0, 2), (0, 3)]], false) ∧
    evalTower sl1Carry k6LastFail9.val = ([[0, 9]], [[(0, 3)]], false) ∧
    evalTower sl1NoCap k6LastFail9.val = ([], [], true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 核验输入 3（`[0,1,0,1,0,1,0,3,2,3]`，9 段 069:423 一般情形）上各规则的塔。 -/
theorem k6_eval_general9 :
    evalTower carryDef k6General9.val = ([[0, 7]], [[(0, 3)]], false) ∧
    evalTower noCapRule k6General9.val = ([[0, 7]], [[(0, 3)]], false) ∧
    evalTower sl0Carry k6General9.val = ([[0, 3, 6, 9]], [[(0, 1), (0, 1), (0, 3)]], false) ∧
    evalTower sl1Carry k6General9.val = ([[0, 7]], [[(0, 3)]], false) ∧
    evalTower sl1NoCap k6General9.val = ([[0, 7]], [[(0, 3)]], false) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- 核验输入 4（`[0,1,0,3,2,3,0,1,0,3,2]`，10 段 069:423 一般情形）上各规则的塔。 -/
theorem k6_eval_general10 :
    evalTower carryDef k6General10.val = ([[0, 3, 6, 9]], [[(0, 3), (0, 3), (0, 3)]], false) ∧
    evalTower noCapRule k6General10.val = ([], [], true) ∧
    evalTower sl0Carry k6General10.val = ([[0, 3, 6, 9]], [[(0, 3), (0, 3), (0, 3)]], false) ∧
    evalTower sl1Carry k6General10.val =
      ([[0, 3, 6, 9], [0, 9]], [[(0, 3), (0, 3), (0, 3)], [(0, 3)]], false) ∧
    evalTower sl1NoCap k6General10.val = ([], [], true) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `k6Pure9` 在默认九段规则下的真实 `LevelTower`：切点行只有第 0 层 `[0, 9]`，升层后顶层恰含 1 个段。 -/
def k6Pure9CarryTower : LevelTower carryDef .firstSegment k6Pure9.val :=
  ⟨⟨[⟨[0, 9], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem k6_pure9_carry_tower_is_single_upper_seg :
    k6Pure9CarryTower.cuts = [[0, 9]] ∧
    ValidDecomp k6Pure9CarryTower = true ∧
    IsLocalCanonical k6Pure9CarryTower = true ∧
    (k6Pure9CarryTower.stages?.map (fun p => p.2.items.length)) = some 1 ∧
    carryClass CarryNineParams.default k6Pure9.val.items [] 0 9 = some 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

#eval ("Pure9",    [evalTower carryDef k6Pure9.val,    evalTower noCapRule k6Pure9.val,    evalTower sl0Carry k6Pure9.val,    evalTower sl1Carry k6Pure9.val,    evalTower sl1NoCap k6Pure9.val])
#eval ("LastFail9",[evalTower carryDef k6LastFail9.val,evalTower noCapRule k6LastFail9.val,evalTower sl0Carry k6LastFail9.val,evalTower sl1Carry k6LastFail9.val,evalTower sl1NoCap k6LastFail9.val])
#eval ("General9", [evalTower carryDef k6General9.val, evalTower noCapRule k6General9.val, evalTower sl0Carry k6General9.val, evalTower sl1Carry k6General9.val, evalTower sl1NoCap k6General9.val])
#eval ("General10",[evalTower carryDef k6General10.val,evalTower noCapRule k6General10.val,evalTower sl0Carry k6General10.val,evalTower sl1Carry k6General10.val,evalTower sl1NoCap k6General10.val])

end ChanExplore.NineK6

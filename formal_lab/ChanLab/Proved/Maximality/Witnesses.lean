module

public import ChanLab.Proved.Maximality.Defs
public import ChanLab.Proved.Tower.Evaluator
public import Chan.Proofs.CanonicalTowerExistence

/-!
# #2755 中枢极大性：内核判例

1. `anyRowAWitness12`：W5 判例 `WF2VcandA.hit_candidateA_firstBuy`（草稿 `WF2VcandA_kernel.lean`）的前 12 段。
   单块切点行 `[0, 12]` 在默认九段规则 `R` 下合法（途径二升级块，但不是首个升级块尾），规范切点行是 `[7, 10]`。
   账本取前枢 `[0, 4)` 与左端后移的后枢 `[6, 10)`，两枢都满足候选 A，一买为真。
   它说明推断 A 的规范行前提不可省（`ChanLab.Refuted.Maximality.AnyRowAFirstPointFalse`）。
2. `forcedBWitness12`：强制式 B 下一类点仍可达。单块 `[0, 12)`（块规则不限，此处用接受任意块的规则），
   中枢 `[1, 4)`、`[7, 10)`，末枢恰三段、`c` 恰两段，与 `ChanLab.Maximality.ForcedBFirstPointShape` 的形状一致，
   说明该定理的结论不是空真。
-/

namespace ChanLab.Maximality

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal

@[expose] public section

/-- 12 段折线 `[15, 27, 25, 26, 8, 21, 5, 11, 9, 11, 4, 8, 3]`。 -/
def anyRowAWitness12 : Zigzag Nat :=
  ⟨⟨Chan.Proofs.CanonicalTower.prices [15, 27, 25, 26, 8, 21, 5, 11, 9, 11, 4, 8, 3],
    by decide +kernel⟩, by decide +kernel⟩

/-- 单块切点行 `[0, 12]`，账本中枢 `[0, 4)` 与 `[6, 10)`，观察起点 12。 -/
def anyRowADecomp12 : Decomposition Nat :=
  let r : BlockRule.{0} := carryR
  let xs := anyRowAWitness12.toAltSeq.items
  let z1 := (Center.window? xs 0 4).get (by decide +kernel)
  let z2 := (Center.window? xs 6 10).get (by decide +kernel)
  let b : Finished xs :=
    ⟨0, 12, by decide +kernel, [z1, z2], by decide +kernel, by decide +kernel, by decide +kernel⟩
  let L : StageLedger r 0 xs [0, 12] :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg xs[i.val]
      legal := by decide +kernel
      completed := [b]
      aligned := rfl
      centers := [z1, z2]
      chronological := by decide +kernel
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by decide +kernel
      origin := 12
      originBounded := by decide +kernel }
  ⟨0, r, xs, [0, 12], L, fun i => xs[i]?.map Seg.dir, fun _ _ => rfl⟩

/-- 12 段折线 `[30, 37, 35, 36, 24, 25, 21, 23, 5, 12, 2, 4, 0]`。 -/
def forcedBWitness12 : Zigzag Nat :=
  ⟨⟨Chan.Proofs.CanonicalTower.prices [30, 37, 35, 36, 24, 25, 21, 23, 5, 12, 2, 4, 0],
    by decide +kernel⟩, by decide +kernel⟩

/-- 接受任意块的规则：强制式 B 的结论不读块规则。 -/
def wholeBlockRule : BlockRule.{0} where
  rank _ _ _ _ _ := some 0
  confirmed _ _ _ _ _ := true

/-- 单块 `[0, 12)`，账本中枢 `[1, 4)` 与 `[7, 10)`，观察起点 12。 -/
def forcedBDecomp12 : Decomposition Nat :=
  let xs := forcedBWitness12.toAltSeq.items
  let z1 := (Center.window? xs 1 4).get (by decide +kernel)
  let z2 := (Center.window? xs 7 10).get (by decide +kernel)
  let b : Finished xs :=
    ⟨0, 12, by decide +kernel, [z1, z2], by decide +kernel, by decide +kernel, by decide +kernel⟩
  let L : StageLedger wholeBlockRule 0 xs [0, 12] :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg xs[i.val]
      legal := by decide +kernel
      completed := [b]
      aligned := rfl
      centers := [z1, z2]
      chronological := by decide +kernel
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by decide +kernel
      origin := 12
      originBounded := by decide +kernel }
  ⟨0, wholeBlockRule, xs, [0, 12], L, fun i => xs[i]?.map Seg.dir, fun _ _ => rfl⟩

end

public section

/-- 非规范切点行上候选 A 合法账本的一买为真；规范切点行是 `[7, 10]`。 -/
theorem anyRowADecomp12_facts :
    ChanLab.Tower.walkRow (carryR : BlockRule.{0}) 0 anyRowAWitness12.toAltSeq.items [] 0 = [7, 10] ∧
    anyRowADecomp12.depth = 0 ∧ anyRowADecomp12.rule = carryR ∧
    anyRowADecomp12.steps = anyRowAWitness12.toAltSeq.items ∧
    maximalA anyRowADecomp12 = true ∧ finMaximalA anyRowADecomp12 = true ∧
    firstPoint anyRowADecomp12 trueJudge .up 12 = true := by
  refine ⟨by decide +kernel, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 强制式 B（两种读法）合法账本上一买为真，末枢恰三段、`c` 恰两段。 -/
theorem forcedBDecomp12_facts :
    forcedBDecomp12.depth = 0 ∧ forcedBDecomp12.steps = forcedBWitness12.toAltSeq.items ∧
    maximalBx forcedBDecomp12 = true ∧ finMaximalBx forcedBDecomp12 = true ∧
    firstPoint forcedBDecomp12 trueJudge .up 12 = true ∧
    (forcedBDecomp12.ledger.centers.map fun z => (z.start, z.stop)) = [(1, 4), (7, 10)] := by
  refine ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end

end ChanLab.Maximality

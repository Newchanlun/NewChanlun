import YiTarget
namespace Yi.Consumer
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center
open Chan.Proofs.CanonicalTower
open Scratch.W5M9
set_option maxRecDepth 200000
set_option maxHeartbeats 15000000

-- 0 和 13 都不能当场起核：0 前导到 1，13 前导到 14。
def path : Zigzag Nat := ⟨⟨prices [5,15,0,4,2,5,1,6,2,8,3,6,2,5,4,9,8,10],
  by decide +kernel⟩,by decide +kernel⟩
def short : Zigzag Nat := ⟨⟨prices [5,15,0,4,2,5,1,6,2,8,3,6,2,5,4,9,8],
  by decide +kernel⟩,by decide +kernel⟩
abbrev xs := path.val.items
abbrev ys := short.val.items
abbrev lead : BlockRule.{0} := ruleBing ruleJia
abbrev direct : BlockRule.{0} := sameLevelRule 0 ruleJia
abbrev closed : BlockRule.{0} := R .repA ruleJia

theorem fixture : NineGeneric xs 4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, 14, by decide, by decide +kernel⟩

-- 真实非零切点来自全局行。即使把直接入口单独放到末格后方，也拒绝第 13 处。
theorem paths :
    CanSeedCenter xs 0 = false ∧ firstSeedFrom xs 0 = some 1 ∧
    CanSeedCenter xs 13 = false ∧ firstSeedFrom xs 13 = some 14 ∧
    subRow lead 0 xs = [0,4,7,10,13,17] ∧ subRow closed 0 xs = [0,4,7,10,13] ∧
    subRow direct 0 xs = [0] ∧ subNext? direct 0 xs [10,7,4,0] 13 = none ∧
    subNext? lead 0 xs [10,7,4,0] 13 = some 17 := by decide +kernel

theorem readings :
    ([4,7,10].map (trendTypeAt? .repA lead 0 xs)) =
      [some (.consolidation,7,true),some (.consolidation,10,true),some (.consolidation,13,true)] ∧
    closed.confirmed 0 xs [7,4,0] 10 13 = true := by decide +kernel

-- 截掉最后一个报价：后缀已有三段但全不成核，最后一格仍可读形态，却未关闭或发布。
theorem shortControl :
    nineAt ys 4 = true ∧ CanSeedCenter ys 7 = true ∧ CanSeedCenter ys 10 = true ∧
    firstSeedFrom ys 13 = none ∧
    subRow lead 0 ys = [0,4,7,10,13] ∧ subRow closed 0 ys = [0,4,7,10] ∧
    trendTypeAt? .repA lead 0 ys 10 = some (.consolidation,13,false) ∧
    closed.confirmed 0 ys [7,4,0] 10 13 = false := by decide +kernel

theorem notAfter : ¬ ∃ s, 13 ≤ s ∧ CanSeedCenter ys s = true := by
  intro h
  obtain ⟨s,hs⟩ := existsFirst h
  rw [shortControl.2.2.2.1] at hs
  contradiction

-- 不从预选常量回填粗段。对三个实际 coarsen 结果单独核验价域和共同成核。
def rangeAt (a b : Nat) : Option (Nat × Nat) :=
  (BlockRule.coarsen xs a b .firstSegment).map fun s => (s.range.lo,s.range.hi)

theorem actualCoarse :
    rangeAt 4 7 = some (1,6) ∧ rangeAt 7 10 = some (2,8) ∧ rangeAt 10 13 = some (2,6) ∧
    (do let a ← BlockRule.coarsen xs 4 7 .firstSegment
        let b ← BlockRule.coarsen xs 7 10 .firstSegment
        let c ← BlockRule.coarsen xs 10 13 .firstSegment
        pure (CanSeedCenter [a,b,c] 0)) = some true := by decide +kernel

-- 用同一输入从原 theorem 的全部原前提出发，提取三个真实粗段；不以样本代替全称证明。
theorem fromOriginal (dir : CoarseDirPolicy) :
    ∃ a b c : Seg Nat, BlockRule.coarsen xs 4 7 dir = some a ∧
    BlockRule.coarsen xs 7 10 dir = some b ∧ BlockRule.coarsen xs 10 13 dir = some c ∧
    CanSeedCenter [a,b,c] 0 = true :=
  (bridge2_yi_three_consolidations .repA ruleJia rfl path 4 (by decide +kernel) fixture dir).2.2

#print axioms Scratch.W5M9.bridge2_yi_three_consolidations
#print axioms Yi.threeClosed
#print axioms Yi.coarsened
#print axioms Yi.atTarget
#print axioms paths
#print axioms shortControl
#print axioms notAfter
#print axioms readings
#print axioms actualCoarse
#print axioms fromOriginal
end Yi.Consumer

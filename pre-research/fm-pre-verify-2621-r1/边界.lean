import Chan.Proofs.RhythmTimelineBasics
import ChanTest.RhythmTimelineWitnesses
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open ChanTest.RhythmWitnesses ChanTest.RhythmTimelineWitnesses
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

-- 两次调用与第一次成功后再调用的区别
example : ((extended.reorigin? 25).bind (fun e => e.reorigin? 0)).isSome = false ∧
    (extended.reorigin? 0).isSome = true := by decide +kernel

-- 只有两次都选出起点时才比较下标；段末之后不再选出。
example : rhythmAnchor? .latestPoint extended j 24 = some 19 ∧
    rhythmAnchor? .latestPoint extended j 25 = none := by decide +kernel

-- 公共构造器接受少于两个中枢的合法调用
example : (Four.block 100 0 1 (by decide) (by decide) (by decide) (by decide)).centers.length = 0 := by decide +kernel
example : (W17.block 100 0 1 (by decide) (by decide) (by decide) (by decide)).centers.length = 0 := by decide +kernel
example : (W29.block 100 0 1 (by decide) (by decide) (by decide) (by decide)).centers.length = 0 := by decide +kernel

-- 只核起止下标的秩函数，不核路径、深度或以往块首
example : rr.rank 7 ([] : List (Seg Nat)) [100] 0 8 = some 0 := by decide +kernel
example : W17.rule.rank 7 ([] : List (Seg Nat)) [100] 0 8 = some 0 := by decide +kernel
example : W29.rule.rank 7 ([] : List (Seg Nat)) [100] 0 8 = some 0 := by decide +kernel

-- 无活动的越界点并不回到过去的一类点
example : W17.path.steps.length = 17 ∧ firstPointAt W17.path j .down 16 = true ∧
    ((List.range 19).any fun k => Chan.Proofs.RhythmTimelineBasics.originActive W17.path j k 18) = false ∧
    unionChoose false W17.path j 18 = none ∧ unionChoose true W17.path j 18 = none := by decide +kernel

-- 常值的是选择函数，不是活动策略
example : firstPointAt W17.path j .up 17 = false ∧ firstPointAt W17.path j .down 17 = false ∧
    rhythmAnchor? (.active fun _ _ _ => some 8) W17.path j 16 = some 16 ∧
    rhythmAnchor? (.active fun _ _ _ => some 8) W17.path j 17 = some 8 := by decide +kernel

-- 另核判例文档中固定路径及终态的数值
example : extended.ledger.centers.map (·.start) = [0,4,9,15,19] ∧
    Four.zs.length = 8 ∧ W17.zs.length = 4 ∧ W29.zs.length = 7 ∧
    W29.path.steps.length = 29 ∧ Four.path.steps.length = 40 := by decide +kernel
#check Chan.Proofs.RhythmBasics.rhythm_step

-- 不重叠时两种返回值相等，但不保证选出起点。
example : Chan.Proofs.RhythmTimelineBasics.NoOverlap W17.path j 0 := by
  intro o o' s s' hlt hcut
  omega
example : rhythmAnchor? .latestPoint W17.path j 0 = none ∧
    rhythmAnchor? (.active fun _ _ _ => some 8) W17.path j 0 = none ∧
    rhythmAnchor? .latestActive W17.path j 0 = none := by decide +kernel
#check Chan.Proofs.RhythmBasics.rhythmAt?_isSome_of_le
#check Chan.Proofs.RhythmBasics.rhythmAt?_origin_bottom_iff
#check Chan.Proofs.RhythmBasics.rhythmAt?_eq_middle_iff


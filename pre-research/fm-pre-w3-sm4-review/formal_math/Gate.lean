import Sample
open Chan.Defs.Alt Chan.Defs.Signal ChanTest.RhythmTimelineWitnesses ChanTest.RhythmWitnesses
open Chan.Proofs.RhythmTimelineBasics
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
/-- 已有两个活动起点，在新卖点上选择函数建议 8，接口返回 19。 -/
example : firstPointAt extended j .down 19 = true ∧ originActive extended j 8 19 = true ∧
    rhythmAnchor? (.active fun _ _ _ => some 8) extended j 19 = some 19 := by decide +kernel
/-- 最近点策略在有效观察切点返回已失败的 19，尽管 8 仍在进行。 -/
example : rhythmAnchor? .latestPoint extended j 24 = some 19 ∧ originActive extended j 19 24 = false ∧
    originActive extended j 8 24 = true := by decide +kernel
/-- 两个具名策略均可取四种阶段，锚可有可无，越界时皆无值。 -/
example : [RhythmPolicy.latestPoint,.latestActive].all (fun p =>
    (rhythmTimeline? p buyDone j 7 == none) && (rhythmTimeline? p buyDone j 8 == some .bottom) &&
    (rhythmTimeline? p buyDone j 14 == some .middle) && (rhythmTimeline? p sellDone j 8 == some .top) &&
    (rhythmAnchor? p buyDone j 7 == none) && (rhythmAnchor? p buyDone j 8 == some 8) &&
    (rhythmAnchor? p buyDone j 15 == none) && (rhythmTimeline? p buyDone j 15 == none)) = true := by decide +kernel

import Sample
open Chan.Defs.Signal Chan.Defs.Alt ChanTest.RhythmWitnesses ChanTest.RhythmTimelineWitnesses Sweep
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
def other : StrengthJudge Nat := fun _ _ a b => a != b
/-- 两力度在此分解至 17 的每个一类点相同；非新点双活时，函数可在没有用到的参数上主动区分两力度。 -/
example : (List.range 18).all (fun k => [Dir.up,.down].all fun s =>
    firstPointAt W17.path j s k == firstPointAt W17.path other s k) = true ∧
    rhythmTimeline? (.active readJudge) W17.path j 17 = some .bottom ∧
    rhythmTimeline? (.active readJudge) W17.path other 17 = some .top := by decide +kernel
/-- 返回预设起点本会改变选择；归零后，两次均取 8。 -/
example : (W17.path.reorigin? 16).any (fun e => readOrigin e j 17 == some 16 &&
    rhythmAnchor? (.active readOrigin) e j 17 == some 8) = true ∧
    rhythmAnchor? (.active readOrigin) W17.path j 17 = some 8 := by decide +kernel
/-- 同一有效非新切点分别试已结、越界、非点、活动起点及无建议。 -/
example : [some 24,some 1000,some 1,some 8,none].map (fun x =>
    rhythmAnchor? (.active fun _ _ _ => x) W29.path j 29) =
    [some 16,some 16,some 16,some 8,some 16] := by decide +kernel


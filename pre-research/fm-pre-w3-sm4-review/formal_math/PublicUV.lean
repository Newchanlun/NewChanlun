import Sample
open Sweep
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open Chan.Defs.Signal ChanTest.RhythmTimelineWitnesses
def agrees (d : Decomposition Nat) (w : StrengthJudge Nat) (c : Nat) :=
  [false,true].all fun v => unionChoose v d w c == oracle (if v then .unionOldCenter else .unionLatest) d w c
example : (data[0]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[1]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[2]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[3]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[4]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[5]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[6]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[7]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[8]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[9]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[10]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[11]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[12]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[13]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[14]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[15]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[16]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[17]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[18]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[19]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[20]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[21]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[22]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[23]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[24]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[25]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[26]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[27]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[28]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[29]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[30]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[31]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[32]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel
example : (data[33]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agrees d w c) = true := by decide +kernel

from pathlib import Path
s='''import Sample
open Sweep
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
'''
for i in range(34):
 s+=f'example : (data[{i}]?).all (fun d => judges.all fun w => (List.range (d.steps.length+2)).all fun c => agreeUV d w c) = true := by decide +kernel\n'
Path('formal_math/KernelUV.lean').write_text(s)

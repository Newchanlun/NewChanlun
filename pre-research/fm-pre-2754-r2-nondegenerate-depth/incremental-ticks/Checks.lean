import Cases
open R2.IncrementalTicks R2.StreamDepth Chan.Defs.Limits
-- 逐笔驱动；每个输出给出最新封口事件、当前活动尾及真实读数。
def inspectInputs (ps:List ℚ) := (ps.foldl (fun (acc:Watch 0 ×List (Option (Nat×Nat×ℚ×ℚ) × Option (Nat×Nat×ℚ×ℚ))) p=>
 let w:=acc.1
 let a:=point p w.seen
 let ev:=(next w.core a).2
 let w':=inputPrice 0 w p
 (w',(ev.map brief,(live w'.core.val).map brief)::acc.2)) (start,[])).2.reverse
#eval inspectInputs [12,12,13,13,12,12,14]
#eval ([10,11,19,20]:List Nat).map fun n=>(n,(sample 0 (prefixOf (pathAt 0) n)).row)

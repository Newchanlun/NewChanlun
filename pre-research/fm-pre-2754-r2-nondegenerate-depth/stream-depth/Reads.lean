import Infinite
open Chan.Defs.Limits R2.StreamDepth
-- 在核心已证一般式之外，直接调用构造的 reader 看首次转向成交。
#eval ([10,11,19,20] : List Nat).map fun n=>(n,reader.val.confirmedOn 0 (prefixOf (pathAt 0) n))

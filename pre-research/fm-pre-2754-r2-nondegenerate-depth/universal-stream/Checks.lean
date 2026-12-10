import Universal
open Chan.Defs.Limits R2.UniversalStream R2.StreamDepth
#eval List.range 10 |>.map x
#eval ([1,9,81,729]:List Nat).map fun i=>(i,x i)
-- 实际调用读数器（非调用数量公式）。
#eval ([10,11,19,20] : List Nat).map fun n=>(n,reader.val.confirmedOn 0 (prefixOf x n))

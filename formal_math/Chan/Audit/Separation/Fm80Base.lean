module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Level.CarryNine

/-! # FM-80：同源 K 线和成交的最低层中枢 -/

@[expose] public section

namespace Chan.Audit.Separation.Fm80Base

open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

def prices : List Int := [0, 10, 2, 8, 4, 9]

def packets : List (List Int) := prices.map fun p => [p, p+1, p, p+1]

def ticks : List (Tick Int) := packets.flatten.zipIdx |>.map fun (price, time) => ⟨time, price⟩

def bars : List (Bar Int) := packets.filterMap fun
  | [] => none
  | p :: ps => some (hullInterval ⟨p, p, le_rfl⟩ (ps.map fun q => ⟨q, q, le_rfl⟩))

def firstCore (xs : List (Seg Int)) : Option (Nat × Int × Int) := do
  let i ← firstSeedFrom xs 0
  let z ← Center.window? xs i (i + 3)
  return (i, z.core.lo, z.core.hi)

/-- B-5：同一成交序列按每四笔聚合成六根 K 线。线段、分型直连、K 线重叠与
逐成交基底的首核依次为无、`[4, 9]`、`[2, 9]` 和 `[0, 1]`。
比较的是这组数据上的首核，不比较跨基底带标签的级别。 -/
theorem firstCentersFromOneFeed :
    firstCore ((segmentBase (P := Int) ⟨.up⟩).build bars).seq.items = none ∧
    firstCore ((fractalDirectBase (P := Int) ⟨.up⟩).build bars).seq.items = some (0, 4, 9) ∧
    firstCore ((klineOverlapBase (P := Int) ⟨.up⟩).build bars).seq.items = some (0, 2, 9) ∧
    firstCore ((tickBase (P := Int)).build ⟨ticks, by decide⟩).seq.items = some (0, 0, 1) := by
  decide +kernel

end Chan.Audit.Separation.Fm80Base

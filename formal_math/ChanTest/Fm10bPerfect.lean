module

public import ChanTest.Fm10bChoiceCases

/-!
# #2296 语义裁定第 4 项的完美块覆盖与卡住判例

本模块承接 `2296-witness-r1` 中的 `Perfect.lean`，提供以 `Center.CanSeedCenter` 判定成核窗、
以两端极值刻画严格版与宽松版完美块及最大覆盖切法的纯函数定义，并给出六条有限输入判例定理。
-/

@[expose] public section

namespace ChanTest.Fm10bPerfect

open Chan.Defs Chan.Defs.Alt

/-- 折线价位数组、对应段列及各起点能否成核的预计算缓存。 -/
structure Path where
  prices : Array Nat
  steps : List (Seg Nat)
  seeds : Array Bool
  deriving Inhabited

/-- 从价位列表构造 `Path`，用 `Center.CanSeedCenter` 标记每个起点。 -/
def path (ps : List Nat) : Path :=
  let xs := ChanTest.Fm10bChoiceCases.poly ps
  ⟨ps.toArray, xs, (List.range xs.length).toArray.map (Center.CanSeedCenter xs)⟩

/-- 按预计算数组 `p.seeds` 检查下标 `k ∈ [i, j - 2)` 内是否存在成核起点。 -/
def hasSeed (p : Path) (i j : Nat) : Bool :=
  ((List.range (j-i-2)).map (i + ·)).any (fun k => p.seeds[k]!)

/-- 0 为不合格，1 为仅宽松版，2 为严格版。中间极值不含首尾。 -/
def endpointKind (up : Bool) (a d lo hi : Nat) : Nat :=
  if up then
    if a < d && a ≤ lo && hi ≤ d then
      if a < lo && hi < d then 2 else 1
    else 0
  else
    if d < a && d ≤ lo && hi ≤ a then
      if d < lo && hi < a then 2 else 1
    else 0

/-- 判断 `[i, j)` 的完美块档位：须至少三段、下标未越界且含成核窗，返回 0、1 或 2。 -/
def perfectKind (p : Path) (i j : Nat) : Nat :=
  if i+3 ≤ j && j < p.prices.size && hasSeed p i j then
    let a := p.prices[i]!
    let b := p.prices[i+1]!
    let d := p.prices[j]!
    let middle := p.prices.extract (i+2) j
    endpointKind (a < b) a d (middle.foldl min b) (middle.foldl max b)
  else 0

/-- 严格版与宽松版的合法完美块邻接表及各自最大可达右端。 -/
structure Edges where
  strict : Array (List Nat)
  loose : Array (List Nat)
  strictRight : Nat
  looseRight : Nat
  deriving Inhabited

/-- 扫描折线全部起点，生成严格版与宽松版的合法完美块边表及最大右端。 -/
def edges (p : Path) : Edges := Id.run do
  let n := p.steps.length
  let mut strict := #[]
  let mut loose := #[]
  let mut strictRight := 0
  let mut looseRight := 0
  for i in List.range (n+1) do
    let mut ss := []
    let mut ls := []
    if i+3 ≤ n then
      let a := p.prices[i]!
      let b := p.prices[i+1]!
      let up : Bool := a < b
      let c := p.prices[i+2]!
      let mut lo := min b c
      let mut hi := max b c
      let mut seen := false
      for j in [i+3:n+1] do
        seen := seen || p.seeds[j-3]!
        if (up && lo < a) || (!up && a < hi) then break
        let d := p.prices[j]!
        if seen then
          let k := endpointKind up a d lo hi
          if k > 0 then
            ls := j :: ls
            looseRight := max looseRight j
          if k == 2 then
            ss := j :: ss
            strictRight := max strictRight j
        lo := min lo d
        hi := max hi d
    strict := strict.push ss.reverse
    loose := loose.push ls.reverse
  return ⟨strict,loose,strictRight,looseRight⟩

/-- 按阈值 `threshold` 逐对直接调用 `perfectKind` 构造邻接表，供对照核验。 -/
def directEdges (p : Path) (threshold : Nat) : Array (List Nat) :=
  (List.range p.prices.size).toArray.map fun i =>
    (List.range p.prices.size).filter fun j => threshold ≤ perfectKind p i j

/-- 固定起点 0 沿合法边表能到达的最大右端及全部达到该右端的切点链。 -/
structure Cover where
  stop : Nat
  cuts : List (List Nat)
  deriving Inhabited

/-- 自右向左动态规划，计算从 0 起的最大覆盖右端及全部最优切法。 -/
def maxCover (table : Array (List Nat)) : Cover := Id.run do
  let mut solutions : Array Cover := Array.replicate table.size default
  for i in (List.range table.size).reverse do
    let mut best := i
    let mut paths := [[i]]
    for j in table[i]! do
      let next := solutions[j]!
      if best < next.stop then
        best := next.stop
        paths := next.cuts.map (i :: ·)
      else if best == next.stop then
        paths := paths ++ next.cuts.map (i :: ·)
    solutions := solutions.set! i ⟨best,paths⟩
  return solutions[0]!

/-- 判断切点列表 `a` 的所有元素是否均包含在 `b` 中。 -/
def subsetCuts (a b : List Nat) : Bool := a.all b.contains

/-- 判断切法集合 `cs` 中是否存在一对切点集互不包含的切法。 -/
def incomparable (cs : List (List Nat)) : Bool :=
  cs.any fun a => cs.any fun b => !subsetCuts a b && !subsetCuts b a

/-- 判断到达 `stop` 后剩余尾巴是否仍不少于三段且含成核窗。 -/
def stuck (p : Path) (stop : Nat) : Bool :=
  stop+3 ≤ p.steps.length && hasSeed p stop p.steps.length

/-- 自由起点必须实际切出一块；没有块时保留原来的未覆盖输入。 -/
def freeCover (e : Edges) (strict : Bool) : Nat :=
  if strict then e.strictRight else e.looseRight

/-- 窗口有三段且能成核是调用前提；1 到 4 是按首段方向归一后的形态。 -/
def windowShape (p : Path) (i : Nat) : Nat :=
  let a := p.prices[i]!
  let b := p.prices[i+1]!
  let c := p.prices[i+2]!
  let d := p.prices[i+3]!
  let grows : Bool := if a < b then b < d else d < b
  let holds : Bool := if a < b then a < c else c < a
  if grows then if holds then 1 else 3 else if holds then 2 else 4

/-- 后续不足两段时编码 3（缺一段）、4（缺两段）。 -/
def shapeTwoAfter (p : Path) (i : Nat) : Nat :=
  if i+4 ≥ p.prices.size then 4
  else if i+5 ≥ p.prices.size then 3
  else
    let a := p.prices[i]!
    let b := p.prices[i+1]!
    let c := p.prices[i+2]!
    let e := p.prices[i+4]!
    let f := p.prices[i+5]!
    if (if a < b then e < c else c < e) then 0
    else if (if a < b then b < f else f < b) then 1
    else 2

/-- 判例：`perfectKind (path [0, 2, 1, 3]) 0 3 = 2`（严格版完美块）。 -/
theorem perfectKind_strict_case : perfectKind (path [0,2,1,3]) 0 3 = 2 := by decide +kernel

/-- 判例：`perfectKind (path [0, 2, 0, 3]) 0 3 = 1`（仅宽松版完美块）。 -/
theorem perfectKind_loose_case : perfectKind (path [0,2,0,3]) 0 3 = 1 := by decide +kernel

/-- 判例：`perfectKind (path [0, 1, 0, 3, 2, 4, 3, 5, 4, 6]) 0 9 = 1`（仅宽松版完美块）。 -/
theorem perfectKind_long_loose_case :
    perfectKind (path [0,1,0,3,2,4,3,5,4,6]) 0 9 = 1 := by decide +kernel

/-- 判例：`perfectKind (path [0, 4, 1, 3]) 0 3 = 0`（不合格块）。 -/
theorem perfectKind_invalid_case : perfectKind (path [0,4,1,3]) 0 3 = 0 := by decide +kernel

/-- 判例：`stuck (path [0, 4, 1, 3]) 0 = true`。 -/
theorem stuck_case : stuck (path [0,4,1,3]) 0 = true := by decide +kernel

/-- 判例：`[0, 4, 1, 3]` 的起点 0 经生产定义 `Center.CanSeedCenter` 判为成核，
且 `windowShape (path [0, 4, 1, 3]) 0 = 2`。前半句把判例绑定到真实段列；
`windowShape` 本身只读价位。 -/
theorem windowShape_case :
    Center.CanSeedCenter (path [0,4,1,3]).steps 0 = true ∧
      windowShape (path [0,4,1,3]) 0 = 2 := by decide +kernel

end ChanTest.Fm10bPerfect

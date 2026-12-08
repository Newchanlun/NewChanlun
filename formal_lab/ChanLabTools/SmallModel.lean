module

public import Chan.Defs.Alt.Zigzag
public import Chan.Proofs.CanonicalTowerExistence
public import Lean.Data.Json

@[expose] public section

namespace ChanLabTools.SmallModel

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level Lean

abbrev Segs := List (Seg Nat)

def zigzag? (prices : List Nat) : Option (Zigzag Nat) := do
  let xs := Chan.Proofs.CanonicalTower.prices prices
  if ha : xs.IsChain (fun a b => a.dir ≠ b.dir) then
    if hz : ∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart then
      return ⟨⟨xs, ha⟩, hz⟩
    else none
  else none

/-- 按字典序生成稠密序型。若缺的排名多于剩余位置，该前缀不能补全。 -/
def visitZigzag (n : Nat) (emit : Array Nat → Bool → IO Unit) : IO Unit := do
  for a in [:n+1] do
    for b in [:n+1] do
      if a != b then
        visit (n-1) #[a, b] b (1 <<< a ||| 1 <<< b) (max a b) 2 (b < a) (a < b)
where
  visit (remaining : Nat) (key : Array Nat) (prev used top seen : Nat)
      (up dir0 : Bool) : IO Unit := do
    if top + 1 - seen > remaining then return
    match remaining with
    | 0 => emit key dir0
    | k+1 =>
      let low := if up then prev+1 else 0
      let high := if up then min (n+1) (seen+k+1) else prev
      for x in [low:high] do
        let bit := 1 <<< x
        let fresh := used &&& bit == 0
        if fresh || top + 1 - seen ≤ k then
          visit k (key.push x) x (used ||| bit) (max top x)
            (if fresh then seen+1 else seen) (!up) dir0

/-- 空间接口。一般段表会有不同的键与骨架，暂不接入。 -/
structure Space where
  visit : Nat → (Array Nat → Bool → Segs → IO Unit) → IO Unit

def zigzagSpace : Space where
  visit n emit := visitZigzag n fun key up => do
    let some z := zigzag? key.toList
      | throw (IO.userError "序型无法构造为主线 Zigzag")
    emit key up z.toAltSeq.items

def dirName (up : Bool) : String := if up then "up" else "down"

def withTriple (xs : Segs) (i : Nat) (f : Seg Nat → Seg Nat → Seg Nat → Bool) : Bool :=
  match xs[i]?, xs[i+1]?, xs[i+2]? with
  | some a, some b, some c => f a b c
  | _, _, _ => false

def tripleOverlap (xs : Segs) (i : Nat) : Bool :=
  withTriple xs i fun a b c => decide (overlapsList a.range [b.range, c.range])

def againstNext (xs : Segs) (i j : Nat) (f : Center Nat → Seg Nat → Bool) : Bool :=
  match Center.window? xs i j, xs[j]? with
  | some z, some s => f z s
  | _, _ => false

def atCenter (xs : Segs) (i j : Nat) (f : Center Nat → Bool) : Bool :=
  ((Center.window? xs i j).map f).getD false

/-- 编码只给主线的五种分类编号，不重新比较价位。 -/
def relCode : RelPos → Nat
  | .separatedUp => 0
  | .separatedDown => 1
  | .expansionUp => 2
  | .expansionDown => 3
  | .coresOverlap => 4

def adjacentSeedRel (xs : Segs) (i : Nat) : Option Nat := do
  let left ← Center.window? xs i (i+3)
  let right ← Center.window? xs (i+3) (i+6)
  return relCode (relPos left.zZone right.zZone)

def encodeBool (b : Bool) : String := if b then "true" else "false"

def encodeNat := (toString : Nat → String)

def encodeOptionNat (n : Option Nat) : String := (n.map encodeNat).getD "null"

/-- 每行只构段一次。逐行写出，不在内存里积累整表。 -/
def writeRows (n expected : Nat) (values : Segs → Array String) : IO Unit := do
  let out ← IO.getStdout
  let count ← IO.mkRef 0
  zigzagSpace.visit n fun key up xs => do
    let cells := String.intercalate "," (values xs).toList
    out.putStrLn ("{\"key\":" ++ (toJson key).compress ++ ",\"dir0\":\"" ++
      dirName up ++ "\",\"v\":[" ++ cells ++ "]}")
    count.modify (·+1)
  unless (← count.get) == expected do
    throw (IO.userError "实际表行数与独立序型计数不符")

structure Hit where
  key : Array Nat
  dir0 : String
  values : Array Json
  deriving ToJson

structure Scan where
  length : Nat
  instances : Nat := 0
  differences : Nat := 0
  first : Option Hit := none
  deriving ToJson

/-- 每个序型可派生多组输入。只为命中项保留最先遇到的键和值。 -/
def scanInstances (n expected slots : Nat)
    (cases : Zigzag Nat → ((Array (Nat × Array Json)) → IO Unit) → IO Unit) :
    IO (Nat × Array Scan) := do
  let shapes ← IO.mkRef 0
  let instances ← IO.mkRef 0
  let counts ← IO.mkRef (Array.replicate slots ({length := n} : Scan))
  visitZigzag n fun key up => do
    let some z := zigzag? key.toList
      | throw (IO.userError "序型无法构造为主线 Zigzag")
    shapes.modify (·+1)
    cases z fun hits => do
      instances.modify (·+1)
      unless hits.isEmpty do
        counts.modify fun acc => hits.foldl (init := acc) fun acc (i, values) =>
          acc.modify i fun s => { s with
            differences := s.differences + 1
            first := s.first.orElse (fun _ => some ⟨key, dirName up, values⟩) }
  let shapes ← shapes.get
  unless shapes == expected do
    throw (IO.userError "实际序型数与独立序型计数不符")
  let total ← instances.get
  return (shapes, (← counts.get).map (fun s => {s with instances := total}))

/-- 一遍扫描可同时检验多个性质，找出首个反例后仍计完这一长度。 -/
def scan (n expected : Nat) (checks : Array (Segs → Option (Array Json))) : IO (Array Scan) := do
  let (_, results) ← scanInstances n expected checks.size fun z emit =>
    emit <| (checks.mapIdx fun i test => (test z.toAltSeq.items).map (i, ·)).filterMap id
  return results

def falsifies (p : Segs → Bool) (xs : Segs) : Option (Array Json) :=
  if p xs then none else some #[toJson false]

def differs {α : Type} [DecidableEq α] [ToJson α] (a b : Segs → α)
    (xs : Segs) : Option (Array Json) :=
  let left := a xs
  let right := b xs
  if left ≠ right then some #[toJson left, toJson right] else none

/-- 一行保存一个序型的各位置位图，位置按 0 至 n-1 排列。
越界列不求值；读表端根据每列的窗口恢复「不适用」。 -/
def writeLocalRows (n expected : Nat) (cells : Array (Nat × (Segs → Nat → Bool))) : IO Unit := do
  let out ← IO.getStdout
  let count ← IO.mkRef 0
  zigzagSpace.visit n fun key _ xs => do
    let values := (List.range n).map fun i =>
      toString (cells.foldl (init := (0 : Nat)) fun acc (hi, cell) =>
        (acc <<< 1) ||| (if i + hi ≤ n && cell xs i then 1 else 0))
    out.putStrLn (toString n ++ "\t" ++ (toJson key).compress ++ "\t" ++ String.intercalate " " values)
    count.modify (·+1)
  unless (← count.get) == expected do
    throw (IO.userError "实际对象表的序型数与独立计数不符")

/-- 仅枚举首价位落在 `[firstLo, firstHi)` 的稠密序型，顺序与 `visitZigzag` 的外层循环一致。 -/
def visitZigzagRange (n firstLo firstHi : Nat) (emit : Array Nat → Bool → IO Unit) : IO Unit := do
  for a in [firstLo : min (n + 1) firstHi] do
    for b in [:n+1] do
      if a != b then
        visit (n-1) #[a, b] b (1 <<< a ||| 1 <<< b) (max a b) 2 (b < a) (a < b)
where
  visit (remaining : Nat) (key : Array Nat) (prev used top seen : Nat)
      (up dir0 : Bool) : IO Unit := do
    if top + 1 - seen > remaining then return
    match remaining with
    | 0 => emit key dir0
    | k+1 =>
      let low := if up then prev+1 else 0
      let high := if up then min (n+1) (seen+k+1) else prev
      for x in [low:high] do
        let bit := 1 <<< x
        let fresh := used &&& bit == 0
        if fresh || top + 1 - seen ≤ k then
          visit k (key.push x) x (used ||| bit) (max top x)
            (if fresh then seen+1 else seen) (!up) dir0

/-- 按位图函数写出首价位在 `[firstLo, firstHi)` 的局部对象行，不检查总计数（由合流端核验）。 -/
def writeLocalMaskRange (n firstLo firstHi : Nat) (maskAt : Nat → Segs → Nat → Nat) : IO Unit := do
  let out ← IO.getStdout
  visitZigzagRange n firstLo firstHi fun key _ => do
    let some z := zigzag? key.toList
      | throw (IO.userError "序型无法构造为主线 Zigzag")
    let xs := z.toAltSeq.items
    let values := (List.range n).map fun i => toString (maskAt n xs i)
    out.putStrLn (toString n ++ "\t" ++ (toJson key).compress ++ "\t" ++ String.intercalate " " values)

/-- 按位图函数写出整长度的局部对象行，并核对序型计数。 -/
def writeLocalMaskRows (n expected : Nat) (maskAt : Nat → Segs → Nat → Nat) : IO Unit := do
  let out ← IO.getStdout
  let count ← IO.mkRef 0
  zigzagSpace.visit n fun key _ xs => do
    let values := (List.range n).map fun i => toString (maskAt n xs i)
    out.putStrLn (toString n ++ "\t" ++ (toJson key).compress ++ "\t" ++ String.intercalate " " values)
    count.modify (·+1)
  unless (← count.get) == expected do
    throw (IO.userError "实际对象表的序型数与独立计数不符")

/-- 将 `key[i .. i + w]`（共 `w + 1` 个价位）的稠密排名编码为单个自然数（每价位占 4 位，要求 `w ≤ 14`）。 -/
def denseSliceCode (key : Array Nat) (i w : Nat) : Nat := Id.run do
  let mut used : Nat := 0
  for k in [0 : w + 1] do
    used := used ||| (1 <<< key[i + k]!)
  let mut code : Nat := 0
  for k in [0 : w + 1] do
    let v := key[i + k]!
    let mut rank : Nat := 0
    let mut m := used &&& ((1 <<< v) - 1)
    while m != 0 do
      rank := rank + (m &&& 1)
      m := m >>> 1
    code := (code <<< 4) ||| rank
  return code

/-- 按（位置，窗口稠密序型）键缓存塔窗口首元。同一位置上两段窗口序型相同时，段的 `source` 也相同，
两者只差一个严格保序嵌入，依据 `ChanLab.Tower` 的保序不变定理取值相同。 -/
def memoTower (cache : IO.Ref (Std.HashMap (Nat × Nat) (Option Nat))) (code : Nat × Nat)
    (compute : Unit → Option Nat) : IO (Option Nat) := do
  match (← cache.get).get? code with
  | some v => return v
  | none =>
    let v := compute ()
    cache.modify (·.insert code v)
    return v

/-- 按 `IO` 位图函数写出首价位在 `[firstLo, firstHi)` 的局部对象行。 -/
def writeLocalMaskRangeIO (n firstLo firstHi : Nat)
    (maskAt : Array Nat → Nat → Segs → Nat → IO Nat) : IO Unit := do
  let out ← IO.getStdout
  visitZigzagRange n firstLo firstHi fun key _ => do
    let some z := zigzag? key.toList
      | throw (IO.userError "序型无法构造为主线 Zigzag")
    let xs := z.toAltSeq.items
    let mut parts : Array String := Array.mkEmpty n
    for i in [0 : n] do
      parts := parts.push (toString (← maskAt key n xs i))
    out.putStrLn (toString n ++ "\t" ++ (toJson key).compress ++ "\t" ++ String.intercalate " " parts.toList)

/-- 按 `IO` 位图函数写出整长度的局部对象行，并核对序型计数。 -/
def writeLocalMaskRowsIO (n expected : Nat)
    (maskAt : Array Nat → Nat → Segs → Nat → IO Nat) : IO Unit := do
  let out ← IO.getStdout
  let count ← IO.mkRef 0
  zigzagSpace.visit n fun key _ xs => do
    let mut parts : Array String := Array.mkEmpty n
    for i in [0 : n] do
      parts := parts.push (toString (← maskAt key n xs i))
    out.putStrLn (toString n ++ "\t" ++ (toJson key).compress ++ "\t" ++ String.intercalate " " parts.toList)
    count.modify (·+1)
  unless (← count.get) == expected do
    throw (IO.userError "实际对象表的序型数与独立计数不符")

end ChanLabTools.SmallModel

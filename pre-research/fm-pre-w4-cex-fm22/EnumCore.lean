import Chan.Defs.Level.CarryNine
import Chan.Defs.Alt.Zigzag

/-!
FM-22 反例先行：有界穷举引擎。全部判定直接调用主干定义（基线 93e86d55），不另写语义。
本文件只做 `#eval` 计数，不进库。
-/

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level

namespace Cex22

/-- 构造段：方向、值域、来源与端价均可独立指定；`fl` 为真时入口价取高端、出口价取低端（端价乱填但合法）。 -/
def mkSeg (d : Dir) (lo hi i : Nat) (fl : Bool) : Seg Nat :=
  if h : lo ≤ hi then
    match fl with
    | false => ⟨d, ⟨lo, hi, h⟩, ⟨i, i + 2, by omega⟩, lo, hi, ⟨le_refl _, h⟩, ⟨h, le_refl _⟩⟩
    | true => ⟨d, ⟨lo, hi, h⟩, ⟨i, i, Nat.le_refl _⟩, hi, lo, ⟨h, le_refl _⟩, ⟨le_refl _, h⟩⟩
  else
    ⟨d, ⟨hi, hi, le_refl _⟩, ⟨i, i, Nat.le_refl _⟩, hi, hi, ⟨le_refl _, le_refl _⟩, ⟨le_refl _, le_refl _⟩⟩

def allParams : List CarryNineParams := do
  let t ← [TimingPolicy.seeded, .coreBroken]
  let e ← [EntryPolicy.mayIncludeFirst, .requireEntry]
  let s ← [false, true]
  pure ⟨t, .afterNine, e, s⟩

def isZig (xs : List (Seg Nat)) : Bool :=
  (xs.zip xs.tail).all fun (a, b) => a.dir != b.dir && a.zigEnd == b.zigStart

def c2 (xs : List (Seg Nat)) : Bool :=
  allParams.all fun p => (List.range (xs.length + 2)).all fun i =>
    CarryBounded (carryNineRule.{0} p) p.carryBound 0 xs [] i

def rhs3a (xs : List (Seg Nat)) (seed : Nat) : Option (Nat × Bool) :=
  (Center.window? xs seed (seed + extRun xs seed)).bind fun z =>
    (z.departureIndex? .up xs <|> z.departureIndex? .down xs).map fun k =>
      (z.stop, hasExpansionAfter xs z k)

def rhs3b (xs : List (Seg Nat)) (seed : Nat) : Option (Nat × Bool) :=
  (Center.window? xs seed (seed + extRun xs seed)).bind fun z =>
    (z.departureIndex? .up xs <|> z.departureIndex? .down xs).map fun _ => (z.stop, false)

def isExp (r : RelPos) : Bool := r == .expansionUp || r == .expansionDown

def concl4 (xs : List (Seg Nat)) (seed j : Nat) : Bool :=
  decide (j ≤ xs.length) && (List.range (xs.length + 1)).any fun st =>
    match Center.window? xs seed st with
    | none => false
    | some z => z.stop == st && decide (z.cover.length ≤ 9) && [Dir.up, Dir.down].any fun d =>
        (List.range (xs.length + 2)).any fun k => z.thirdAt d xs k &&
          match firstSeedFrom xs (k + 1) with
          | none => false
          | some n => match Center.window? xs n j with
            | none => false
            | some next => decide (next.cover.length ≤ 9) && isExp (relPos z.zZone next.zZone)

def concl4b (p : CarryNineParams) (xs : List (Seg Nat)) (i j : Nat) : Bool :=
  match carrySeed? p xs (carryStart p i) with
  | none => false
  | some seed =>
    (j == seed + 9 && (Center.window? xs seed (seed + 9)).isSome && nineAt xs seed) ||
    (earlyTimingPullback xs seed j && blockExtWithin p.carryBound (xs.extract i j))

structure Stats where
  n : Nat := 0
  zig : Nat := 0
  f2 : Nat := 0
  f3a : Nat := 0
  f3b : Nat := 0
  f3c : Nat := 0
  f4a : Nat := 0
  f4b : Nat := 0
  hit3a : Nat := 0
  hit3b : Nat := 0
  hit3cT : Nat := 0
  hit3cF : Nat := 0
  hitPull : Nat := 0
  hitUp : Nat := 0
  hitUpNine : Nat := 0
  hitUpPull : Nat := 0
  maxExt : Nat := 0
  firstFail : List String := []
  deriving Inhabited

def descr (xs : List (Seg Nat)) : String :=
  toString (xs.map fun s => (if s.dir == .up then "U" else "D", s.range.lo, s.range.hi))

/-- 对单个段列跑全部检查；`deep` 为假时只跑第 2 项与第 4b 项（长段列用）。 -/
def check (deep : Bool) (st : Stats) (xs : List (Seg Nat)) : Stats := Id.run do
  let mut s := st
  s := { s with n := s.n + 1 }
  let L := xs.length
  let z := isZig xs
  if z then s := { s with zig := s.zig + 1 }
  -- 第 2 项
  if !c2 xs then
    s := { s with f2 := s.f2 + 1, firstFail := s.firstFail ++ ["c2 " ++ descr xs] }
  -- 最大实际块内延伸（非空洞计数）
  for p in allParams do
    for i in List.range (L + 1) do
      for e in (carryNineRule.{0} p).ends 0 xs [] i do
        for b in List.range (e.1 - i) do
          let v := extRun (xs.extract i e.1) b
          if v > s.maxExt then s := { s with maxExt := v }
  -- 第 4b 项
  for p in allParams do
    for i in List.range (L + 2) do
      for j in List.range (L + 3) do
        if carryClass p xs [] i j == some 1 then
          s := { s with hitUp := s.hitUp + 1 }
          if !concl4b p xs i j then
            s := { s with f4b := s.f4b + 1, firstFail := s.firstFail ++ [s!"c4b {descr xs} i={i} j={j}"] }
  if deep then
    for seed in List.range (L + 2) do
      let a := firstBreakOrExpand? xs seed true
      if a.isSome then s := { s with hit3a := s.hit3a + 1 }
      if a != rhs3a xs seed then
        s := { s with f3a := s.f3a + 1, firstFail := s.firstFail ++ [s!"c3a {descr xs} seed={seed}"] }
      let b := firstOnlineBreakOrExpand? xs seed true
      if b.isSome then s := { s with hit3b := s.hit3b + 1 }
      if b != rhs3b xs seed then
        s := { s with f3b := s.f3b + 1, firstFail := s.firstFail ++ [s!"c3b {descr xs} seed={seed}"] }
      if z then
        let f := firstBreakOrExpand? xs seed false
        if a.isSome then s := { s with hit3cT := s.hit3cT + 1 }
        if f.isSome then s := { s with hit3cF := s.hit3cF + 1 }
        if f != a then
          s := { s with f3c := s.f3c + 1, firstFail := s.firstFail ++ [s!"c3c {descr xs} seed={seed}"] }
      for j in List.range (L + 3) do
        if earlyTimingPullback xs seed j then
          s := { s with hitPull := s.hitPull + 1 }
          if !concl4 xs seed j then
            s := { s with f4a := s.f4a + 1, firstFail := s.firstFail ++ [s!"c4a {descr xs} seed={seed} j={j}"] }
  return s

def report (name : String) (s : Stats) : IO Unit := do
  IO.println s!"[{name}] n={s.n} zig={s.zig} fail2={s.f2} fail3a={s.f3a} fail3b={s.f3b} fail3c={s.f3c} fail4a={s.f4a} fail4b={s.f4b}"
  IO.println s!"[{name}] hit3a={s.hit3a} hit3b={s.hit3b} hit3c(T)={s.hit3cT} hit3c(F)={s.hit3cF} pullback={s.hitPull} upgrade={s.hitUp} maxBlockExt={s.maxExt}"
  for f in s.firstFail.take 5 do IO.println s!"[{name}] FAIL {f}"

/-- 一般字段域：方向任意、值域任意（含单点）、端价乱填，逐位置独立。 -/
def segTypes (V : Nat) (flips : List Bool) : List (Dir × Nat × Nat × Bool) := do
  let d ← [Dir.up, Dir.down]
  let lo ← List.range (V + 1)
  let hi ← (List.range (V + 1)).filter (lo ≤ ·)
  let f ← flips
  pure (d, lo, hi, f)

partial def genAll (types : List (Dir × Nat × Nat × Bool)) (L : Nat) (deep : Bool)
    (acc : List (Seg Nat)) (st : Stats) : Stats :=
  let st := check deep st acc.reverse
  if acc.length ≥ L then st
  else types.foldl (fun s (d, lo, hi, f) => genAll types L deep (mkSeg d lo hi acc.length f :: acc) s) st

/-- 端点相接的折线域：`strict` 为真时相邻价严格不等、方向由价差定；为假时允许平段，方向按起向严格交替。 -/
partial def genPoly (V L : Nat) (strict : Bool) (deep : Bool) (startUp : Bool)
    (ps : List Nat) (st : Stats) : Stats :=
  let prices := ps.reverse
  let segs := ((prices.zip prices.tail).zipIdx).map fun ((a, b), i) =>
    let up := if strict then decide (a < b) else (if i % 2 == 0 then startUp else !startUp)
    mkSeg (if up then .up else .down) (min a b) (max a b) i false
  let st := if prices.length ≥ 2 then check deep st segs else st
  if prices.length ≥ L + 1 then st
  else
    let k := prices.length - 1
    let last := ps.head!
    let wantUp := if k % 2 == 0 then startUp else !startUp
    (List.range (V + 1)).foldl (fun s q =>
      let ok := if strict then (if wantUp then last < q else q < last)
                else (if wantUp then last ≤ q else q ≤ last)
      if ok then genPoly V L strict deep startUp (q :: ps) s else s) st

def runPoly (V L : Nat) (strict deep : Bool) : Stats :=
  (List.range (V + 1)).foldl (fun s p0 =>
    [true, false].foldl (fun s u => genPoly V L strict deep u [p0] s) s) {}

end Cex22

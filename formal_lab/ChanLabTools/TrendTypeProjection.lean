module

public import ChanLabTools.SmallModel
public import ChanLab.Proved.TrendType.SettledRowProjection
public import Lean.Data.Json

/-!
# 规范已确认行原子块投影的求值入口（#2634 走势类型层投影）

只提供研究工具，不进入定理库依赖。逐条输入调用主线 `Zigzag` 构造、`settledConfirmedRow 0`、
`greedyCenters .maxExt` 与 #2752 的 `boundsOfCuts`，并在 `xs.take n` 上逐项判定 `AtomicBlock`
的四项义务（`bounded`、`inside`、`tightStop`、`accounted`）。

两种判定并行给出：
1. 逐块归因：普通单枢块投影为 `[a, b)` 持唯一中枢，途径二双枢块拆为 `[a, z1.stop)` 与
   `[z1.stop, b)`；中枢列不是 1 或 2 个时记为块形不支持。
2. 陈述精确判定：若某原子块列满足 `SettledRowAtomicProjectionZigzag` 的结论，则由 `tightStop`
   与首尾相接，各块止点等于其中枢止点、首块起点为 0、其余起点等于前块止点，故候选唯一，
   由中枢列拼接完全确定。逐条输入上的存在量词因此可以只检查这一个候选。
-/

@[expose] public section

namespace ChanLabTools.TrendTypeProjection

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanLab.Tower ChanLab.TrendType ChanLab.Signal Lean

/-- 候选原子块的数据部分。 -/
structure Cand where
  first : Nat
  stop : Nat
  center : Center Nat

def boundedOk (ys : List (Seg Nat)) (c : Cand) : Bool :=
  decide (c.first < c.stop ∧ c.stop ≤ ys.length)

def insideOk (ys : List (Seg Nat)) (c : Cand) : Bool :=
  decide (c.first ≤ c.center.start ∧ c.center.stop ≤ c.stop) &&
    decide (ys.extract c.center.start c.center.stop = c.center.cover)

def tightOk (c : Cand) : Bool :=
  c.center.stop == c.stop

def accountedOk (ys : List (Seg Nat)) (c : Cand) : Bool :=
  (List.range c.stop).all fun i =>
    !(decide (c.first ≤ i) && decide (i + 3 ≤ c.stop) && CanSeedCenter ys i) ||
      decide (i < c.center.stop ∧ c.center.start < i + 3)

/-- 单个候选的义务失败标签（空表示四项全过）。 -/
def candFailures (ys : List (Seg Nat)) (c : Cand) : List String :=
  (if boundedOk ys c then [] else ["bounded"]) ++
  (if insideOk ys c then [] else ["inside"]) ++
  (if tightOk c then [] else ["tightStop"]) ++
  (if accountedOk ys c then [] else ["accounted"])

/-- 逐块归因：返回块形标签与候选原子块。 -/
def blockCands (xs : List (Seg Nat)) (a b : Nat) : String × List Cand :=
  match greedyCenters .maxExt xs a b with
  | [] => ("empty", [])
  | [z] => ("single", [⟨a, b, z⟩])
  | [z1, z2] => ("pair", [⟨a, z1.stop, z1⟩, ⟨z1.stop, b, z2⟩])
  | _ => ("many", [])

/-- 由中枢列拼接确定的唯一候选：止点取中枢止点，起点取前块止点。 -/
def uniqueCands (cs : List (Center Nat)) : List Cand :=
  go 0 cs
where
  go (first : Nat) : List (Center Nat) → List Cand
    | [] => []
    | z :: zs => ⟨first, z.stop, z⟩ :: go z.stop zs

structure Tally where
  inputs : Nat := 0
  nonZigzag : Nat := 0
  vacuous : Nat := 0
  checked : Nat := 0
  blocks : Nat := 0
  single : Nat := 0
  pair : Nat := 0
  capSingle : Nat := 0
  atoms : Nat := 0
  maxBlocks : Nat := 0
  exactFail : Nat := 0
  attribFail : Nat := 0
  disagree : Nat := 0
  failKinds : List (String × Nat) := []
  firstFail : Option String := none
  deriving ToJson

def bump (kinds : List (String × Nat)) (k : String) : List (String × Nat) :=
  if kinds.any (·.1 == k) then kinds.map fun (n, c) => if n == k then (n, c + 1) else (n, c)
  else kinds ++ [(k, 1)]

/-- 单条输入的判定结果。 -/
structure Verdict where
  vacuous : Bool
  blocks : Nat
  single : Nat
  pair : Nat
  capSingle : Nat
  atoms : Nat
  exactOk : Bool
  attribFailures : List String

def checkZigzag (zz : Zigzag Nat) : Verdict :=
  let xs := zz.toAltSeq.items
  let cuts := settledConfirmedRow 0 xs
  if cuts.isEmpty then ⟨true, 0, 0, 0, 0, 0, true, []⟩ else
  let n := cuts.getLastD 0
  let ys := xs.take n
  let bounds := boundsOfCuts cuts
  let per := bounds.map fun (a, b) => (a, b, blockCands xs a b)
  let shapeFails := per.filterMap fun (_, _, s, _) =>
    if s == "single" || s == "pair" then none else some ("shape:" ++ s)
  let cands := per.flatMap fun (_, _, _, l) => l
  let candFails := per.flatMap fun (_, _, s, l) =>
    l.flatMap fun c => (candFailures ys c).map fun f => s ++ ":" ++ f
  let attrib := shapeFails ++ candFails
  let centers := bounds.flatMap fun (a, b) => greedyCenters .maxExt xs a b
  let uc := uniqueCands centers
  let exactOk :=
    !uc.isEmpty &&
    (uc.getLast?.map Cand.stop == some n) &&
    uc.all fun c => (candFailures ys c).isEmpty
  let single := (per.filter fun (_, _, s, _) => s == "single").length
  let capSingle := (per.filter fun (a, b, s, _) =>
    s == "single" && (firstSeedFrom xs a).any (fun seed => b == seed + 9)).length
  ⟨false, bounds.length, single, (per.filter fun (_, _, s, _) => s == "pair").length,
    capSingle, cands.length, exactOk, attrib⟩

def parseKey (line : String) : Option (List Nat) :=
  (line.splitOn ",").mapM fun (s : String) => s.trimAscii.toString.toNat?

def step (t : Tally) (key : List Nat) : Tally :=
  let t := { t with inputs := t.inputs + 1 }
  match ChanLabTools.SmallModel.zigzag? key with
  | none =>
    { t with nonZigzag := t.nonZigzag + 1,
             firstFail := t.firstFail <|> some s!"nonZigzag {key}" }
  | some zz =>
    let v := checkZigzag zz
    if v.vacuous then { t with vacuous := t.vacuous + 1 } else
    let attribBad := !v.attribFailures.isEmpty
    let kinds := v.attribFailures.foldl bump t.failKinds
    let kinds := if v.exactOk then kinds else bump kinds "exact"
    { t with
      checked := t.checked + 1
      blocks := t.blocks + v.blocks
      single := t.single + v.single
      pair := t.pair + v.pair
      capSingle := t.capSingle + v.capSingle
      atoms := t.atoms + v.atoms
      maxBlocks := max t.maxBlocks v.blocks
      exactFail := t.exactFail + (if v.exactOk then 0 else 1)
      attribFail := t.attribFail + (if attribBad then 1 else 0)
      disagree := t.disagree + (if attribBad == !v.exactOk then 0 else 1)
      failKinds := kinds
      firstFail :=
        if v.exactOk && !attribBad then t.firstFail
        else t.firstFail <|> some s!"{key} {v.attribFailures}" }

/-- 读取逗号分隔的价位键文件，逐行判定，返回一行 JSON 汇总。 -/
def evalFile (path : String) : IO String := do
  let text ← IO.FS.readFile path
  let mut t : Tally := {}
  for line in text.splitOn "\n" do
    if !line.trimAscii.isEmpty then
      match parseKey line with
      | none => throw (IO.userError s!"无法解析的输入行：{line}")
      | some key => t := step t key
  return (toJson t).compress

/-- 逐个处理键文件，结果写到同名 `.out`；已有结果的文件跳过，便于分次续跑。 -/
def runFiles (paths : List String) : IO Unit := do
  for p in paths do
    let out := p ++ ".out"
    if ← System.FilePath.pathExists out then continue
    let r ← evalFile p
    IO.FS.writeFile (out ++ ".tmp") (r ++ "\n")
    IO.FS.rename (out ++ ".tmp") out
    IO.println s!"{p} {r}"
    (← IO.getStdout).flush

end ChanLabTools.TrendTypeProjection

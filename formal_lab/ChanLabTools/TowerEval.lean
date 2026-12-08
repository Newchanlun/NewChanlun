module

public import ChanLab.Proved.Tower.Evaluator
public import ChanLabTools.SmallModel

/-!
# 级别塔求值入口与小模型塔层数统计工具

用法：
1. 在 Lean 文件或交互会话中可 `#eval ChanLabTools.TowerEval.formatTower "carry" [0, 1, 0, 1, 0, 1, 0, 1, 0]`；
2. 命令行单条求值（在 `formal_lab/` 下）：
   `printf 'import ChanLabTools.TowerEval\n#eval ChanLabTools.TowerEval.printTower "carry" [0,2,0,2,0,3,2,3,0,1]\n' | lake env lean --stdin`；
3. 命令行批量统计 `zigzag` 空间各长度三条规则的塔层数分布与耗时：
   调用 `ChanLabTools.TowerEval.censusLength n` 或 `ChanLabTools.TowerEval.runMain ["census", "3", "9"]`。
-/

@[expose] public section

namespace ChanLabTools.TowerEval

open Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower ChanLabTools.SmallModel

/-- 按名称取现行三条主线块规则（及可选 1 级同级别规则）。 -/
def ruleByName : String → Option BlockRule.{0}
  | "carry" | "carryNine" | "carry_default" => some (carryNineRule CarryNineParams.default)
  | "nocap" | "noCap" => some noCapRule
  | "same0" | "sameLevel0" => some (sameLevelRule 0 (carryNineRule CarryNineParams.default))
  | "same1" | "sameLevel1" => some (sameLevelRule 1 (carryNineRule CarryNineParams.default))
  | _ => none

/-- 由折线价位表构造 `AltSeq Nat` 并计算规范级别塔各层原始切点。 -/
def evalPrices (ruleName : String) (ps : List Nat) : Option (List (List Nat)) :=
  match ruleByName ruleName, zigzag? ps with
  | some r, some z => some (canonicalCuts r .firstSegment z.toAltSeq)
  | _, _ => none

/-- 格式化单条折线的各层切点输出，供 `#eval` 或终端直接阅读。 -/
def formatTower (ruleName : String) (ps : List Nat) : String :=
  match ruleByName ruleName with
  | none => s!"未知规则名：{ruleName}（支持 carry、nocap、same0、same1）"
  | some r =>
    match zigzag? ps with
    | none => s!"价位序列不是合法交替折线：{ps}"
    | some z =>
      let cuts := canonicalCuts r .firstSegment z.toAltSeq
      let lines := cuts.zipIdx.map fun (row, lv) => s!"  L{lv + 1}: {row}"
      let body := if lines.isEmpty then "  （空塔，0 层）" else String.intercalate "\n" lines
      s!"规则={ruleName} 价位={ps} 层数={cuts.length}\n{body}"

/-- 打印单条折线在指定规则下的各层切点。 -/
def printTower (ruleName : String) (ps : List Nat) : IO Unit :=
  IO.println (formatTower ruleName ps)

/-- 解析逗号分隔的自然数列表。 -/
def parsePrices (s : String) : Option (List Nat) :=
  let parts := s.splitOn ","
  parts.mapM fun tok => tok.trimAscii.toString.toNat?

def addBucket (arr : Array Nat) (d : Nat) : Array Nat :=
  let idx := min d 3
  arr.set! idx (arr[idx]! + 1)

/-- 对长度 `n` 的 `zigzag` 全部序型统计三条规则的塔层数分布（0、1、2、3+ 层）与各规则耗时。 -/
def censusLength (n : Nat) : IO Unit := do
  let carry := carryNineRule CarryNineParams.default
  let same0 := sameLevelRule 0 carry
  let rules : Array (String × BlockRule.{0}) := #[
    ("carry", carry),
    ("nocap", noCapRule),
    ("same0", same0)
  ]
  for (name, r) in rules do
    let t0 ← IO.monoMsNow
    let totalRef ← IO.mkRef (0 : Nat)
    let bucketsRef ← IO.mkRef #[0, 0, 0, 0]
    let firstTwoRef ← IO.mkRef (none : Option (Array Nat × List (List Nat)))
    visitZigzag n fun key _ => do
      let some z := zigzag? key.toList
        | throw (IO.userError "序型无法构造为主线 Zigzag")
      let cuts := canonicalCuts r .firstSegment z.toAltSeq
      totalRef.modify (· + 1)
      bucketsRef.modify fun b => addBucket b cuts.length
      if cuts.length ≥ 2 then
        if (← firstTwoRef.get).isNone then
          firstTwoRef.set (some (key, cuts))
    let t1 ← IO.monoMsNow
    let total ← totalRef.get
    let b ← bucketsRef.get
    let sample ← firstTwoRef.get
    let sampleStr := match sample with
      | none => "none"
      | some (k, c) => s!"{k.toList} -> {c}"
    IO.println s!"len={n} rule={name} total={total} d0={b[0]!} d1={b[1]!} d2={b[2]!} d3+={b[3]!} ms={t1 - t0} sample2={sampleStr}"

/-- 命令行入口实现：`eval <规则名> <逗号分隔价位>` 或 `census <起始段数> <结束段数>`。 -/
def runMain (args : List String) : IO Unit := do
  match args with
  | ["eval", ruleName, pricesStr] =>
    match parsePrices pricesStr with
    | none => throw (IO.userError s!"无法解析价位序列：{pricesStr}")
    | some ps => printTower ruleName ps
  | ["census", loStr, hiStr] =>
    match loStr.toNat?, hiStr.toNat? with
    | some lo, some hi =>
      for n in [lo : hi + 1] do
        censusLength n
    | _, _ => throw (IO.userError s!"无效长度范围：{loStr}..{hiStr}")
  | _ =>
    IO.println "用法："
    IO.println "  eval <carry|nocap|same0|same1> <p0,p1,...>"
    IO.println "  census <lo> <hi>"

end ChanLabTools.TowerEval

import ChanExplore.TopZero

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order
open PreTower.TopZero

def decode (p i : Nat) : Seg Nat :=
  let l := p % 100 / 10
  let h := p % 10
  ⟨if p ≥ 100 then .up else .down,
    ⟨min l h, max l h, (min_le_left _ _).trans (le_max_left _ _)⟩,
    ⟨i, i + 1, by omega⟩⟩

def buildRows (r : BlockRule) (k : Nat) (s : Stage Nat) : Nat → Except String (List (List Nat))
  | 0 => throw "升层未终止"
  | fuel + 1 => do
    let mut rev := [0]
    for _ in List.range (s.items.length + 1) do
      let i := rev.head!
      let es := r.ends k s.items rev.tail i
      if es.isEmpty then break
      match es.filter (fun e => r.preferred k s.items rev.tail i e.1) with
      | [(j, _)] => rev := j :: rev
      | _ => throw "占优块尾不唯一"
    if rev.tail.isEmpty then return []
    let raw := rev.reverse.map (s.raw[·]!)
    let some (_, upper) := s.ascend .firstSegment raw | throw "升层失败"
    return raw :: (← buildRows r (k + 1) upper fuel)

def certifyRow (n : Nat) (row : List Nat) : Except String (CutChain n) := do
  if hn : row ≠ [] then
    if hi : row.IsChain (· < ·) then
      if hb : ∀ i ∈ row, i ≤ n then return ⟨row, hn, hi, hb⟩
  throw "切点行证书检查失败"

def actualTowers (r : BlockRule) (xs : List (Seg Nat)) (raw : List (List Nat)) :
    Except String (Bool × Bool × List (List Nat)) := do
  if h : xs.IsChain (fun a b => a.dir ≠ b.dir) then
    let base : AltSeq Nat := ⟨xs, h⟩
    let rows ← raw.mapM (certifyRow xs.length)
    if hn : ∀ p ∈ rows.zip rows.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks then
      if ha : ∀ row ∈ rows, row.anchoredZero then
        if hr : (realize .firstSegment (Stage.bottom base) (rows.map CutChain.marks)).isSome = true then
          let t : LevelTower r .firstSegment base := ⟨⟨rows, hn⟩, ha, hr⟩
          return (IsTopZeroCanonical t, IsLocalCanonical t, t.cuts)
    throw "塔证书检查失败"
  throw "Z 样本不交替"

def generalStage (r : BlockRule) (s : Stage Nat) (rows : List (List Nat)) :
    Except String (Bool × Bool × List (List Nat)) := do
  let some (levels, top) := realize .firstSegment s rows | throw "一般 Stage 还原失败"
  let valid := levels.zipIdx.all fun entry =>
    DeterministicBlocks r entry.2 entry.1.1.items entry.1.2
  let zero := (r.ends levels.length top.items [] 0).isEmpty
  let all := (List.range top.items.length).all (fun i => (r.ends levels.length top.items [] i).isEmpty)
  return (valid && zero, valid && all, rows)

def ruleAt (i : Nat) : BlockRule :=
  let c := carryNineRule CarryNineParams.default
  ([c, noCapRule, sameLevelRule 0 c, sameLevelRule 0 noCapRule,
    sameLevelRule 1 c, sameLevelRule 1 noCapRule][i]?).getD c

def oracle (family : String) (rule n : Nat) (codes : List Nat) : Except String (List Nat) := do
  let xs := codes.zipIdx.map (fun (v, i) => decode v i)
  unless xs.length == n do throw "样本段数错误"
  let s : Stage Nat := ⟨xs, List.range (n+1)⟩
  let r := ruleAt rule
  let rows ← buildRows r 0 s (n+1)
  let (newOk, oldOk, cuts) ←
    if family == "U" then generalStage r s rows else actualTowers r xs rows
  unless newOk do throw "Lean 新规范拒绝还原出的切点表"
  let i := if cuts.isEmpty then
    (((List.range n).drop 1).find? (fun j => !(r.ends 0 xs [] j).isEmpty)).getD 0 else 0
  return [oldOk.toNat, i, cuts.isEmpty.toNat, cuts.length] ++
    cuts.flatMap (fun row => row.length :: row)

set_option maxHeartbeats 0 in
def main (args : List String) : IO Unit := do
  let inp ← IO.FS.readFile args[0]!
  let mut counts : Array Nat := Array.replicate 18 0
  for line in inp.trimAscii.toString.splitOn "\n" do
    let fields := line.splitOn "\t"
    let family := fields[1]!
    let rule := fields[2]!.toNat!
    let n := fields[3]!.toNat!
    let got ← match oracle family rule n ((fields.getLast!.splitOn " ").map String.toNat!) with
      | .ok x => pure x
      | .error e => throw <| IO.userError s!"{e}\n{line}"
    let want := ((fields.drop 4).dropLast).map String.toNat!
    unless got == want do throw <| IO.userError s!"对拍失败\n{line}\nC++={want}\nLean={got}"
    let idx := (if family == "Z4" then 0 else if family == "Z5" then 6 else 12) + rule
    counts := counts.modify idx (·+1)
  for (fam, j) in ["Z4", "Z5", "U"].zipIdx do
    IO.println s!"{fam} C/N/S0C/S0N/S1C/S1N：{(counts.toList.drop (6*j)).take 6}"
  IO.println s!"通过 {counts.toList.sum} 条（规则×输入）：旧规范接受性、最小非零起点、空塔及全部切点行一致。"

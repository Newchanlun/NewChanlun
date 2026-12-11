import ChanLab.Refuted.Signal.NT17Technical

/-! 从每个原 K 前缀重新解析笔；只有整份笔表相等时才复用段与确认行。拍号从 0 起。 -/
namespace Replay
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower
open ChanLab.Signal.NT17Reversal (rule coarseDir)
open ChanLab.Signal.NT17Technical

def fromPens (ps : List (Pen ℚ)) : AltSeq ℚ :=
  let full := parseSegments .main ps 0
  let n := ((segmentTrace .main ps 0).takeWhile (·.endedBy.isSome)).length
  ⟨full.items.take n,full.alternating.prefix (List.take_prefix _ _)⟩

example (q : List ℚ) : fromPens (pens q) = closed q := rfl

def readRow (b : AltSeq ℚ) := (b.items.length,(confirmedCuts rule coarseDir b)[1]?)

def controls : IO Unit := do
  let without := quotes.take 1709
  let flat := without ++ [32]
  for (label,q,n,right,hasCert) in [("856",quotes.take 857,69,false,false), ("868",quotes.take 869,70,false,false),
      ("869",quotes.take 870,71,false,false), ("1708",without,140,false,false), ("1709",quotes,141,true,true),
      ("末拍改平",flat,140,false,false), ("反向翼顺延一拍",flat ++ quotes.drop 1709,141,true,true),
      ("开头多报一个 39",39 :: quotes,141,true,false)] do
    let (count,row) := readRow (closed q)
    let expected := if n < 71 then none else if right then some [0,71,141] else some [0,71]
    unless count == n && row == expected do throw <| IO.userError s!"{label}: {count} / {repr row}"
    let cert := (certificate q).isSome
    unless cert == hasCert do throw <| IO.userError s!"{label}: 证书 {cert}"
    IO.println s!"{label}: {q.length} 拍，{count} 条已终止，确认行 {repr row}，证书 {cert}"

def clock : IO Unit := do
  let q := quotes
  let mut last := none
  let mut readout := none
  for i in [:q.length] do
    let ps := pens (q.take (i+1))
    let row := if last == some ps then readout else (readRow (fromPens ps)).2
    let expected := if i < 869 then none else if i < 1709 then some [0,71] else some [0,71,141]
    unless row == expected do throw <| IO.userError s!"第 {i} 拍：{repr row}"
    if i == 0 || row != readout then IO.println s!"第 {i} 拍：{repr row}"
    last := some ps
    readout := row
  IO.println s!"已核全部 {q.length} 个前缀"
end Replay

def main : List String → IO Unit
  | [] => Replay.clock
  | ["controls"] => Replay.controls
  | _ => throw <| IO.userError "用法：Clock.lean [controls]"

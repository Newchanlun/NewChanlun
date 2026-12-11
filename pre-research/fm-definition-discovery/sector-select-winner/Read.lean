import RunTree
import Select
import Mathlib.Data.Rat.Cast.Order
open Lean Regroup Pick
namespace WinnerIO
structure Row where
  name : String
  q : ℚ
  p : ℚ
  f : ℚ
  hq : 0<q
  hp : 0<p
  hf : 0<f

def rat (j : Json) : Except String ℚ := do
  let text ← match j with
    | .str s => pure s
    | _ => pure (toString (← j.getInt?))
  match text.splitOn "/" with
  | [s] =>
    let some z := s.toInt? | throw "须为整数或精确分数"
    return z
  | [s,t] =>
    let some z := s.toInt? | throw "分子须为整数"
    let some n := t.toNat? | throw "分母须为正整数"
    if n=0 then throw "零分母"
    return (z:ℚ)/(n:ℚ)
  | _ => throw "须为整数或精确分数"
def readRow (j : Json) : Except String Row := do
  let [n,x,y,z] := (←j.getArr?).toList | throw "报价行为 [名字,有效数量,期初价,期末价]"
  let name ← n.getStr?
  if name.isEmpty then throw "空股票名"
  let q ← rat x; let p ← rat y; let f ← rat z
  if h : 0<q ∧ 0<p ∧ 0<f then return ⟨name,q,p,f,h.1,h.2.1,h.2.2⟩
  else throw "有效数量及两拍价都须为正"
def market (xs : List Row) : Market (Fin xs.length) ℚ :=
  ⟨fun i => (xs.get i).q,fun i => (xs.get i).p,fun i => (xs.get i).f,fun i => (xs.get i).hq,
    fun i => (xs.get i).hp,fun i => (xs.get i).hf⟩
def lookup (xs : List Row) (name : String) : Except String (Fin xs.length) :=
  match (List.finRange xs.length).find? (fun i => (xs.get i).name==name) with
  | some i => .ok i
  | none => .error ("非原成分："++name)
partial def asTree (xs : List Row) (j : Json) : Except String (Packed (Fin xs.length)) := do
  match j with
  | .str n => let i ← lookup xs n; return ⟨{i},.leaf i⟩
  | .arr a => assemble (←a.toList.mapM (asTree xs))
  | _ => throw "树只接受股票名字或非空真分叉数组"
def readSet (xs : List Row) (j : Json) : Except String (Finset (Fin xs.length)) := do
  let names ← (←j.getArr?).toList.mapM (fun a => a.getStr? >>= lookup xs)
  if !names.Nodup then throw "证书子组含重复股票"
  return names.toFinset

def steps (xs : List Row) (i : Fin xs.length) : {S : Finset (Fin xs.length)} → Regroup.Tree S → List Json
  | S, t =>
    let here := Json.mkObj [("members",toJson ((S.sort (·≤·)).map fun j => (xs.get j).name)),
      ("rate",toJson (toString ((market xs).rate S)))]
    match t with
    | .leaf _ => [here]
    | .node p kids => here :: ((ordered p).findSome? (fun b =>
        if i∈b.val then some (steps xs i (kids b.val b.property)) else none)).getD []

def report (xs : List Row) {S : Finset (Fin xs.length)} (t : Regroup.Tree S) : Json := Id.run do
  let m := market xs
  let name := fun (i : Fin xs.length) => (xs.get i).name
  let selected := fun b => ((wins m b t).sort (·≤·)).map name
  let st := selected .strict; let weak := selected .weak
  let stOne := chooseOne m .strict t; let wkOne := chooseOne m .weak t
  return Json.mkObj [("tree",render name t),("rootRate",toJson (toString (m.rate S))),
    ("strictWinner",toJson (stOne.map name)),("strictAll",toJson st),("weakWinner",toJson (wkOne.map name)),("weakAll",toJson weak),
    ("strictPath",toJson (stOne.map fun i => steps xs i t)),("weakPath",toJson (wkOne.map fun i => steps xs i t))]

def emitFailure (xs : List Row) {S A B : Finset (Fin xs.length)} (h : packet (market xs) S A B) : Json := Id.run do
  let names := fun (C : Finset (Fin xs.length)) => (C.sort (·≤·)).map fun i => (xs.get i).name
  let rate := fun C => toString ((market xs).rate C)
  let outside := S \ (A∪B)
  return Json.mkObj [("guaranteed",toJson false),("A",toJson (names A)),("B",toJson (names B)),
    ("rateA",toJson (rate A)),("rateB",toJson (rate B)),("outside",toJson (names outside)),
    ("outsideRate",if outside.Nonempty then toJson (rate outside) else Json.null),
    ("actual",report xs (plant (market xs) h comb))]
def read (cmd : String) (j : Json) : Except String Json := do
  let xs ← (←(←j.getObjVal? "quotes").getArr?).toList.mapM readRow
  if xs.isEmpty then throw "空根"
  if !(xs.map Row.name).Nodup then throw "重复股票名"
  let S : Finset (Fin xs.length) := Finset.univ
  let m := market xs
  match cmd with
  | "select" =>
    let t ← asTree xs (←j.getObjVal? "tree")
    if _e : t.support=S then return report xs t.tree
    else throw "指定树未覆盖原成分全集"
  | "guarantee" =>
    match findPair m S with
    | none => return Json.mkObj [("guaranteed",toJson true),("rootRate",toJson (toString (m.rate S)))]
    | some q => return emitFailure xs q.property
  | "certify" =>
    let A ← readSet xs (←j.getObjVal? "A"); let B ← readSet xs (←j.getObjVal? "B")
    if h : packet m S A B then return emitFailure xs h
    else throw "两组不满足非空、不交、等倍率且不低于根的证书条件"
  | _ => throw "select | guarantee | certify"
end WinnerIO
def main (args : List String) : IO Unit := do
  let [cmd,file] := args | throw (IO.userError "select | guarantee | certify  行情.json")
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let r ← IO.ofExcept (WinnerIO.read cmd j)
  IO.println r.compress

import ChanLab.Proved.Fin.Regroup
import Lean.Data.Json
import Mathlib.Data.Rat.Cast.Order
open Lean ChanLab.Fin.Regroup
namespace WinnerIO
structure Row where
  name : String
  amount : ℚ
  p : ℚ
  f : ℚ
  ha : 0<amount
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
def readRow (byAmount : Bool) (j : Json) : Except String Row := do
  let [n,x,y,z] := (←j.getArr?).toList | throw "每行须为 [股名,数量或期初金额,期初价,期末价]"
  let name ← n.getStr?
  if name.isEmpty then throw "空股票名"
  let q ← rat x; let p ← rat y; let f ← rat z
  if h : 0<q ∧ 0<p ∧ 0<f then
    if byAmount then return ⟨name,q,p,f,h.1,h.2.1,h.2.2⟩
    return ⟨name,q*p,p,f,mul_pos h.1 h.2.1,h.2.1,h.2.2⟩
  else throw "数量或期初金额及两拍价都须为正"
def market (xs : List Row) : Market (Fin xs.length) ℚ :=
  Market.ofAmounts (fun i => (xs.get i).amount) (fun i => (xs.get i).p) (fun i => (xs.get i).f) (fun i => (xs.get i).ha)
    (fun i => (xs.get i).hp) (fun i => (xs.get i).hf)
def lookup (xs : List Row) (name : String) : Except String (Fin xs.length) :=
  match (List.finRange xs.length).find? (fun i => (xs.get i).name==name) with
  | some i => .ok i
  | none => .error ("非原成分："++name)
/-- 真分叉的叶集逐层严格变小；叶数给合法树的解析深度上界。 -/
def asTree (xs : List Row) : Nat → Json → Except String (Packed (Fin xs.length))
  | 0, _ => throw "树比成分数更深，不是真分叉"
  | _+1, .str n => do let i ← lookup xs n; return ⟨{i},.leaf i⟩
  | fuel+1, .arr a => do assemble (←a.toList.mapM (asTree xs fuel))
  | _+1, _ => throw "树只接受股票名字或真分叉数组"
def readSet (xs : List Row) (j : Json) : Except String (Finset (Fin xs.length)) := do
  let names ← (←j.getArr?).toList.mapM (fun a => a.getStr? >>= lookup xs)
  if !names.Nodup then throw "证书子组含重复股票"
  return names.toFinset

def render {I : Type} [LinearOrder I] (name : I → String) : {S : Finset I} → ChanLab.Fin.Regroup.Tree S → Lean.Json
  | _, .leaf i => .str (name i)
  | _, .node p kids => .arr (((ordered p).map (fun b => render name (kids b.val b.property))).toArray)

def names (xs : List Row) (g : Finset (Fin xs.length)) :=
  (g.sort (·≤·)).map fun j => (xs.get j).name

def quoteRow (xs : List Row) (q : EdgeQuotes (Fin xs.length) ℚ) := Json.mkObj [
  ("parent",toJson (names xs q.parent)),("child",toJson (names xs q.child)),
  ("parentAmount",toJson [toString q.parentStart,toString q.parentFinish]),
  ("childAmount",toJson [toString q.childStart,toString q.childFinish]),
  ("atStart",toJson (toString q.atStart)),("atFinish",toJson (toString q.atFinish))]

def report (xs : List Row) {S : Finset (Fin xs.length)} (t : ChanLab.Fin.Regroup.Tree S) : Json := Id.run do
  let m := market xs
  let name := fun (i : Fin xs.length) => (xs.get i).name
  let node := fun (s : Finset (Fin xs.length)) => Json.mkObj [
    ("members",toJson (names xs s)),("rate",toJson (toString (m.rate s)))]
  let fields := fun k (tag : String) =>
    let pick := readWinner? m (fun _ => 1) k t
    [(tag++"Winner",toJson (pick.map fun w => name w.1)),
     (tag++"All",toJson (names xs (wins m k t))),
     (tag++"Path",toJson (pick.map fun w => node S :: w.2.map (fun e => node e.child))),
     (tag++"Edges",toJson (pick.map fun w => w.2.map (quoteRow xs)))]
  return Json.mkObj ([("tree",render name t),("rootRate",toJson (toString (m.rate S)))] ++
    fields .strict "strict" ++ fields .weak "weak")

def named (xs : List Row) {S : Finset (Fin xs.length)} (t : ChanLab.Fin.Regroup.Tree S) (i : Fin xs.length) (hi : i∈S) := Id.run do
  let m := market xs
  let row := fun k =>
    let (someTree,everyTree) := namedBounds m k S i hi
    Json.mkObj [("fixed",toJson (decide (i∈wins m k t))),("someTree",toJson someTree),("everyTree",toJson everyTree)]
  return Json.mkObj [("name",toJson (xs.get i).name),("tree",render (fun j => (xs.get j).name) t),
    ("edges",toJson ((readEdges m (fun _ => 1) t i hi).map (quoteRow xs))),
    ("strict",row .strict),("weak",row .weak)]

def emitFailure (xs : List Row) {S A B : Finset (Fin xs.length)} (h : packet (market xs) S A B) : Json := Id.run do
  let names := fun (C : Finset (Fin xs.length)) => (C.sort (·≤·)).map fun i => (xs.get i).name
  let rate := fun C => toString ((market xs).rate C)
  let outside := S \ (A∪B)
  return Json.mkObj [("guaranteed",toJson false),("A",toJson (names A)),("B",toJson (names B)),
    ("rateA",toJson (rate A)),("rateB",toJson (rate B)),("outside",toJson (names outside)),
    ("outsideRate",if outside.Nonempty then toJson (rate outside) else Json.null),
    ("actual",report xs (plant (market xs) h comb))]
def read (cmd : String) (j : Json) : Except String Json := do
  let (byAmount,rows) ← match (j.getObjVal? "quotes").toOption, (j.getObjVal? "amounts").toOption with
    | some q, none => pure (false,q)
    | none, some a => pure (true,a)
    | _, _ => throw "请给 quotes（数量）或 amounts（期初金额），二选一"
  let xs ← (←rows.getArr?).toList.mapM (readRow byAmount)
  if xs.isEmpty then throw "空根"
  if !(xs.map Row.name).Nodup then throw "重复股票名"
  let S : Finset (Fin xs.length) := Finset.univ
  let m := market xs
  match cmd with
  | "named" | "select" =>
    let t ← asTree xs xs.length (←j.getObjVal? "tree")
    if _e : t.support=S then
      if cmd=="select" then return report xs t.tree
      let i ← lookup xs (←(←j.getObjVal? "target").getStr?)
      return named xs t.tree i (by rw [_e]; exact Finset.mem_univ i)
    else throw "指定树未覆盖原成分全集"
  | "guarantee" =>
    match findPair m S with
    | none => return Json.mkObj [("guaranteed",toJson true),("rootRate",toJson (toString (m.rate S)))]
    | some q => return emitFailure xs q.property
  | "certify" =>
    let A ← readSet xs (←j.getObjVal? "A"); let B ← readSet xs (←j.getObjVal? "B")
    if h : packet m S A B then return emitFailure xs h
    else throw "两组不满足非空、不交、等倍率且不低于根的证书条件"
  | _ => throw "named | select | guarantee | certify"
end WinnerIO
def main (args : List String) : IO Unit := do
  let [cmd,file] := args | throw (IO.userError "named | select | guarantee | certify  行情.json")
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let r ← IO.ofExcept (WinnerIO.read cmd j)
  IO.println r.compress

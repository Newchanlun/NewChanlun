import Chan.Proofs.CanonicalTowerHistory
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
namespace FM21Review.Prices
def step (s : Nat) := (48271*s)%2147483647
def gen (seed n : Nat) := Id.run do
 let mut s := seed
 let mut p := 600
 let mut ps := [p]
 for i in List.range n do
  s := step s
  let m := 1+(s%19)
  p := if i%2 == 0 then p+m else p-m
  ps := p::ps
 return ps.reverse
def nextEnd (xs : List (Seg Nat)) (i : Nat) :=
  (firstSeedFrom xs i).bind (fun z => (firstOnlineBreakOrExpand? xs z false).map Prod.fst)
def row (xs : List (Seg Nat)) := Id.run do
 let mut i := 0
 let mut cuts := [0]
 for _ in List.range (xs.length/3) do
   match nextEnd xs i with
   | none => break
   | some j => i := j; cuts := j::cuts
 return cuts.reverse
def search : IO Unit := do
 for i in List.range 100 do
  let ps := gen (i+5) 58
  let xs := prices ps
  let r := row xs
  if r.length ≥ 6 then
   let st : Stage Nat := ⟨xs,List.range (xs.length+1)⟩
   if let some (_,u) := st.ascend .firstSegment r then
    if let some e := nextEnd u.items 0 then
     IO.println s!"种子={i+5} 价位={ps} 首行={r} 上层局部尾={e} 上层原始尾={u.raw[e]?}"; return
 IO.println "100 个样本无命中"
#eval search
end FM21Review.Prices

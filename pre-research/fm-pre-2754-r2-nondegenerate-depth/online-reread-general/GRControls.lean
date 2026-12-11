import GRConsume

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open R2.StreamDepth R2.Nested R2.Delayed R2.Whole R2.WholeDeep R2.AllDepth
namespace R2.GeneralRead.Controls

/-- 在开头多报两次同价；零基报价时标会移动，段号不移动。 -/
def lag (h : List ℚ) : List ℚ := [h[0]!,h[0]!] ++ h

/-- 原 result 的返回位置和父对象直接来自同一次调用。 -/
def ledger (s : S) (k : Nat) := (result k s).map fun (p,fs)=>(p, fs.map fun (f : Finished s.items)=>
  ((f.first,f.stop), f.centers.map Center.start))
def inspect (h : List ℚ) := Id.run do
  let s := Stage.bottom (closedTicks h)
  let z := run 0 (finiteInputs h 0)
  let upper := z.next.map fun fr=>fr.map fun u=>(u.raw,u.items.map fun seg=>(seg.source.first,seg.source.last))
  let full := (rise 0 s).map Stage.raw
  let old := (liftPrefix s z.saved).map Stage.raw
  return (h.length,s.items.length,z.saved,ledger s 0,upper,old,full)

/-- 第五栏按事件逐项列出上层原段界和各段覆盖的零基报价时标。 -/
private def check (h : List ℚ) (expected : Nat × Nat × Table ×
    Option (List Nat × List ((Nat×Nat) × List Nat)) ×
    List (Option (List Nat × List (Nat×Nat))) × Option (List Nat) × Option (List Nat)) : IO Unit := do
  let got := inspect (lag h)
  if !(expected == got) then throw <| IO.userError s!"实账不符：{repr got}"
  IO.println (repr got)

private def f0 := ((0,21),[1,7,12,18])
private def f1 := ((21,42),[22,28,33,39])
private def u1 : Option (List Nat × List (Nat×Nat)) := some ([0,21],[(0,23)])
private def u2 : Option (List Nat × List (Nat×Nat)) := some ([0,21,42],[(0,23),(23,44)])

#eval check p33 (35,31,[(0,21)],some ([2,3],[f0,((21,31),[22,28])]),
  [u1],some [0,21],some [0,21,31])
#eval check p44 (46,42,[(0,21)],some ([2,4],[f0,f1]),[u1],some [0,21],some [0,21,42])
#eval check p53 (55,51,[(0,21)],none,[u1],some [0,21],none)
#eval check (market.take 54) (56,52,[(0,21),(21,42)],some ([2,4,5],[f0,f1,((42,52),[43,49])]),
  [u1,u2],some [0,21,42],some [0,21,42,52])
#eval check (market.take 65) (67,63,[(0,21),(21,42)],some ([2,4,6],[f0,f1,((42,63),[43,49,54,60])]),
  [u1,u2],some [0,21,42],some [0,21,42,63])

end R2.GeneralRead.Controls

import AuditBase
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt FM

def centerOf {P : Type} [LinearOrder P] (s : Seg P) : Center P :=
  ⟨0,s,s,s,[],by simpa [Center.seedBounds] using s.range.ordered,by simp⟩

def bridge (n : Nat) : Counts := Id.run do
  let mut t := init
  let ws := (segs 4 .up false).map centerOf
  for s in alts (fun d => segs 4 d false) n do
    if h : ∀ p ∈ s.items.zip s.items.tail, p.1.zigEnd = p.2.zigStart then
      let z : Zigzag (Fin 4) := ⟨s,h⟩
      let xs := z.toAltSeq.items
      for i in [:6] do
        let ep := match xs[i]?,xs[i+2]? with
          | some a, some c => if a.dir = .up then decide (a.zigStart ≤ c.zigEnd) else decide (c.zigEnd ≤ a.zigStart)
          | _,_ => false
        t := put t 44 (Center.CanSeedCenter xs i == ep)
        if let some a := xs[i]? then
          if let some b := xs[i+1]? then
            for w in ws do
              t := put t 45 (decide ((w.thirdBuyEvent a b ↔ b.dir = .down ∧ w.core.hi < b.zigEnd) ∧
                        (w.thirdSellEvent a b ↔ b.dir = .up ∧ b.zigEnd < w.core.lo)))
              t := put t (if decide (w.thirdBuyEvent a b) then 46 else 47) true
              t := put t (if decide (w.thirdSellEvent a b) then 48 else 49) true
  return t
#eval do
  for n in [:5] do emit s!"桥{n}" (bridge n)


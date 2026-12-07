import Chan.Defs.Base.Pen
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
def alphabet4 : List (Bar Nat) := [⟨0,0,by decide⟩, ⟨1,2,by decide⟩, ⟨2,2,by decide⟩, ⟨3,3,by decide⟩]
def sid : Option PenOnlineState → Nat
  | none => 4
  | some ⟨.up,.forming⟩ => 0
  | some ⟨.down,.forming⟩ => 1
  | some ⟨.up,.extending⟩ => 2
  | some ⟨.down,.extending⟩ => 3
def walk (alph : List (Bar Nat)) (tab lens : IO.Ref (Array Nat)) (left : Nat)
    (raw : List (Bar Nat)) : IO Unit := do
  if !raw.isEmpty then
    for p in [Dir.up,.down] do
      let full := klineNormalize ⟨p⟩ raw
      lens.modify fun a => a.modify full.length (· + 1)
      let before := full.dropLast
      let mut k := 0
      for r in [oldPenRule,newPenRule,sixBarPenRule] do
        for tie in [PenTiePolicy.preferEarlier,.preferLater] do
          let s := sid (penOnlineState r before tie)
          let t := sid (penOnlineState r full tie)
          tab.modify fun a => a.modify (k*25+s*5+t) (·+1)
          if (s==0 || s==2) && t==1 || (s==1 || s==3) && t==0 then
            IO.println s!"命中 {raw.map fun b => (b.lo,b.hi)} 配置 {k} 状态 {s} {t}"
          k := k+1
  match left with
  | 0 => pure ()
  | n+1 => for x in alph do walk alph tab lens n (raw ++ [x])

def main (args : List String) : IO Unit := do
  let depth := (args[0]?.getD "8").toNat!
  let count := (args[1]?.getD "4").toNat!
  let tab ← IO.mkRef (Array.replicate 150 0)
  let lens ← IO.mkRef (Array.replicate (depth+1) 0)
  walk (alphabet4.take count) tab lens depth []
  IO.println s!"合并长度 {←lens.get}"
  IO.println s!"状态矩阵 {←tab.get}"

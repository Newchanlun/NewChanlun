import Chan.Defs.Base.Pen
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
def ns (s : String) : List (List Nat) :=
  ((s.trimAscii.toString.splitOn " ").filter (· != "")).map fun x => (x.splitOn ",").map String.toNat!
def repcode : Option PenOnlineState → Nat
  | none => 4
  | some ⟨.up,.forming⟩ => 0
  | some ⟨.down,.forming⟩ => 1
  | some ⟨.up,.extending⟩ => 2
  | some ⟨.down,.extending⟩ => 3
def main : IO Unit := do
  let lines ← IO.FS.lines "../replay.txt"
  let rs := [oldPenRule,newPenRule,sixBarPenRule,disjointFractalPenRule newPenRule,
    disjointFractalPenRule sixBarPenRule,disjointFractalPenRule oldPenRule,⟨3,8,false⟩,⟨3,7,true⟩]
  for line in lines do
    let fields := line.splitOn "|"
    let raw : List (Bar Nat) := (ns fields[0]!).map fun q =>
      ⟨min q[0]! q[1]!,max q[0]! q[1]!, (min_le_left ..).trans (le_max_left ..)⟩
    for p in [0,1] do
      let bs := klineNormalize ⟨if p==0 then .down else .up⟩ raw
      unless bs.map (fun x => [x.range.lo,x.range.hi,x.lowAt,x.highAt]) == ns fields[1+2*p]! do
        throw (IO.userError "规范化对拍不一致")
      let mut out := #[]
      for r in rs do
        for t in [PenTiePolicy.preferEarlier,.preferLater] do
          for s in [bs.dropLast,bs] do
            let c := ((penPivots r s t).getLast?.map fun f => f.center+1).getD 0
            out := out.push [c,repcode (penOnlineState r s t)]
      unless out.toList == ns fields[2+2*p]! do throw (IO.userError "尾端或状态不一致")
  IO.println s!"主干逐项相等：原始列 {lines.size}，前后状态与尾端 {lines.size*64} 组。"

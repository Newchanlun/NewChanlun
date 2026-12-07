import Guard
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Proofs.PenStateMachine
def readBars (str : String) : List (MergedBar Nat) :=
  let ds := str.toList.toArray
  (List.range (ds.size/2)).map fun i =>
    let l := (ds[2*i]!).toNat - 48
    let h := (ds[2*i+1]!).toNat - 48
    MergedBar.singleton ⟨l,max l h,Nat.le_max_left ..⟩ i
def sid (s : PenOnlineState) : Nat :=
  (if s.dir = .up then 0 else 2) + (if s.phase = .forming then 0 else 1)
def main : IO Unit := do
  let lines ← IO.FS.lines "../../guard-groups.txt"
  let mut kept := 0
  let mut removed := 0
  let mut rows := #[0,0,0,0]
  let mut truth := #[]
  let states : List PenOnlineState := [⟨.up,.forming⟩,⟨.up,.extending⟩,⟨.down,.forming⟩,⟨.down,.extending⟩]
  for s in states do
    for t in states do
      let src := s == t || (if s.phase == .extending then t.phase == .forming && t.dir == s.dir else t.phase == .extending)
      unless (allowed091 s t) == src do throw (IO.userError "连接表不符")
      truth := truth.push src
  for line in lines do
    let [rule,S,T,E,V,K,B,N,w] := line.splitOn " " | throw (IO.userError "格式")
    let r := if rule.toNat! < 2 then oldPenRule else newPenRule
    let tie := if rule.toNat! % 2 == 0 then PenTiePolicy.preferEarlier else .preferLater
    let bs := readBars w
    let pre := bs.dropLast
    let some b := bs.getLast? | throw (IO.userError "空样本")
    let some s := penOnlineState r pre tie | throw (IO.userError "空前态")
    let some t := penOnlineState r (pre ++ [b]) tie | throw (IO.userError "空后态")
    let some f := (penPivots r pre tie).getLast? | throw (IO.userError "空前尾")
    let some g := (penPivots r (pre ++ [b]) tie).getLast? | throw (IO.userError "空后尾")
    let top := f.kind == .top
    let broken := if top then b.range.hi > f.extreme else b.range.lo < f.extreme
    unless sid s == S.toNat! && sid t == T.toNat! &&
        (f.center == g.center) == (E == "1") && (g.center+1 == pre.length) == (V == "1") &&
        top == (K == "1") && decide broken == (B == "1") do
      throw (IO.userError s!"分组失配 {line}")
    if oneEvent091 r tie pre b s then
      unless allowed091 s t do throw (IO.userError s!"带前提的反例 {line}")
      rows := rows.modify (sid s) (·+N.toNat!)
      kept := kept + N.toNat!
    else
      if allowed091 s t then throw (IO.userError s!"原表内输入被排除 {line}")
      removed := removed + N.toNat!
  IO.println s!"连接表按上构、上延、下构、下延顺序：{truth}"
  IO.println s!"分组 {lines.size}，有值 {kept+removed}，前提成立 {kept}，排除 {removed}，前提内反例 0"
  IO.println s!"前提内逐行配置数：{rows}"

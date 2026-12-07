import Chan.Defs.Base.Pen

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

namespace Audit
def decode (word : String) : List (MergedBar Nat) :=
  let digits := word.toList.toArray
  (List.range (digits.size / 2)).map fun i =>
    let l := (digits[2*i]!).toNat - '0'.toNat
    let h := (digits[2*i+1]!).toNat - '0'.toNat
    MergedBar.singleton ⟨l,max l h,Nat.le_max_left ..⟩ i

def index : Option PenOnlineState → Nat
  | none => 4
  | some s =>
    (if s.dir = .up then 0 else 2) + (if s.phase = .forming then 0 else 1)

def candidateState (bars : List (MergedBar Nat)) (f : LocalFractal Nat) : Nat := Id.run do
  let suffix := bars.drop (f.center+1)
  let ahead := if f.kind = .bottom then Dir.up else Dir.down
  let back := ahead.flip
  let tip := fun d (k : MergedBar Nat) => if d = Dir.up then k.range.hi else k.range.lo
  let reaches := fun d x (k : MergedBar Nat) => if d = Dir.up then x < k.range.hi else k.range.lo < x
  let d := if suffix.any (fun k => decide (reaches back f.extreme k)) then back else ahead
  let e := match suffix.reverse with
    | [] => true
    | last :: prior => prior.all (fun k => decide (reaches d (tip d k) last))
  return index (some ⟨d, if e then .extending else .forming⟩)

def keyOf (r : PenRule) (bs : List (MergedBar Nat)) : Nat := Id.run do
  let fs := scanLocalFractals bs
  let mut k := bs.length * 2^40
  for f in fs do
    let top := if f.kind = .top then 5 else 0
    k := k + (1 + 4*(top+f.extreme) + candidateState bs f) * 2^(6*(f.center-1))
    for g in fs do
      if ValidPenPair r bs f g then
        let bit := if f.center = 2 then 2 else g.center-5
        k := k + 2^(36+bit)
  return k
end Audit

def main : IO Unit := do
  let out ← IO.FS.Handle.mk "../../oracle.out" .write
  let lines ← IO.FS.lines "../reps.txt"
  for line in lines do
    let [key,word] := line.splitOn " " | throw (IO.userError "输入格式错误")
    let bs := Audit.decode word
    let k := key.toNat!
    unless decide (IsInclusionFree bs) && Audit.keyOf oldPenRule bs == k && Audit.keyOf newPenRule bs == k do
      throw (IO.userError s!"签名不一致：{line}")
    let mut result := s!"{k}"
    for r in [oldPenRule,newPenRule] do
      for tie in [PenTiePolicy.preferEarlier,.preferLater] do
        let f := (penPivots r bs tie).getLast?
        let actual := Audit.index (penOnlineState r bs tie)
        unless actual == ((f.map (Audit.candidateState bs)).getD 4) do
          throw (IO.userError s!"尾端状态不一致：{line}")
        result := result ++ s!" {actual} {(f.map LocalFractal.center).getD 0}"
    out.putStrLn result
  IO.println s!"已核 {lines.size} 个签名，逐签名调用主干两套规则、两种破平。"

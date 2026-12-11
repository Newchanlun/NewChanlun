import Windows
namespace QCert.Cases
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open QCert

def pol : InitIncludePolicy := ⟨.up⟩
def pt (x : Int) : Bar Int := ⟨x,x,le_rfl⟩
def bar (a b : Int) (h : a ≤ b := by decide) : Bar Int := ⟨a,b,h⟩
def mixed (v h : Int) (e : 14 ≤ h) : List (Bar Int) :=
  ([10,0,2,v,8,10,16].map pt) ++ [bar 14 h e] ++
  [12,10,8,5,1,3,6,9,12,19,14].map pt
def A := mixed 4 16 (by decide)
def B := mixed 7 16 (by decide)
def lateTop := mixed 4 17 (by decide)
def disp (p : Pen Int) := (p.dir == .up,p.source.first,p.source.last)
def penRows (xs : List (Bar Int)) := (parsePens oldPenRule (klineNormalize pol xs)).map disp
def gA := issue pol oldPenRule A

#eval (gA.length,gA.eraseDups.length,penRows A,penRows B,penRows lateTop)
#eval (consume pol oldPenRule B gA).map (List.map disp)
#eval (consume pol oldPenRule lateTop gA).isSome

-- 只有最后一个「高点是否严格更新」的答案不同。
def baseTie : List (Bar Int) := [bar 2 5,bar 1 5]
def brokeTie : List (Bar Int) := [bar 2 5,bar 1 6]
def diffWalk : List (Bar Int) := [bar 2 5,bar 2 4]
def np := normQ pol (List.finRange 2)
def short := Prog.record (oracle baseTie.get) np
#eval short
#eval (Prog.holds (oracle brokeTie.get) short.dropLast,
  Prog.holds (oracle brokeTie.get) short,(klineNormalize pol brokeTie).map MergedBar.highAt)
#eval klineNormalize pol baseTie == klineNormalize pol diffWalk
#eval Prog.holds (oracle diffWalk.get) short

/-- 每股独立合成 4 个严格单调小步；报价单位取 1/4 格计为整数。 -/
def stairs (z : List Int) : List (Bar Int) :=
  match z with
  | a::b::rs =>
    let legs := (a::b::rs).zip (b::rs)
    let body := legs.flatMap fun (u,v) => (List.range 4).map (fun j => 4*u + (v-u)*j)
    let last := legs.getLast!
    ((4*a+(if a<b then 1 else -1)) :: body ++
       [4*last.2,4*last.2+(if last.1<last.2 then -1 else 1)]).map pt
  | _ => []
def rise := stairs [0,10,4,14,8,18,12,22]
def turn := stairs [0,10,4,14,1,8,0,7]
def segRows (xs : List (Bar Int)) := (((segmentBase pol oldPenRule 0 .main).build xs).seq.items).map
  (fun s => (s.dir == .up,s.source.first,s.source.last))
#eval (rise.length,penRows rise,segRows rise,segRows turn)
#eval (Prog.holds (oracle turn.get) (issue pol oldPenRule rise),
  (consume pol oldPenRule turn (issue pol oldPenRule rise)).isSome)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- 两带在第 3/14 拍的次序翻转，回执仍通过；第 6/7 拍并列留早。 -/
theorem sparse_nontrivial :
    (A[3]).lo < (A[14]).lo ∧ (B[14]).lo < (B[3]).lo ∧
    gA.any (fun (q,_) => (q.lhs.val = 3 && q.rhs.val = 14) ||
      (q.lhs.val = 14 && q.rhs.val = 3)) = false ∧
    (consume pol oldPenRule B gA).map (List.map disp) =
      some [(true,1,6),(false,6,12),(true,12,17)] ∧
    penRows lateTop = [(true,1,7),(false,7,12),(true,12,17)] ∧
    (consume pol oldPenRule lateTop gA).isNone = true := by decide +kernel

theorem guard_is_essential :
    short.getLast? = some (⟨.hi,.lt,⟨0,by decide⟩,⟨1,by decide⟩⟩,false) ∧
    Prog.holds (oracle brokeTie.get) short.dropLast = true ∧
    Prog.holds (oracle brokeTie.get) short = false ∧
    Prog.verify (oracle brokeTie.get) np short.dropLast = none ∧
    (klineNormalize pol baseTie).map MergedBar.highAt = [0] ∧
    (klineNormalize pol brokeTie).map MergedBar.highAt = [1] := by decide +kernel

theorem different_path_same_output :
    klineNormalize pol baseTie = klineNormalize pol diffWalk ∧
    Prog.holds (oracle diffWalk.get) short = false := by decide +kernel

theorem rejects_bad_receipts :
    Prog.verify (oracle baseTie.get) np short.reverse = none ∧
    Prog.verify (oracle baseTie.get) np (short ++ short) = none ∧
    Prog.verify (oracle baseTie.get) np short.dropLast = none ∧
    Prog.verify (oracle baseTie.get) np (short.map (fun (q,b) => (q,!b))) = none := by decide +kernel

def tooClose := ([5,1,9,2,11,3,13,4,14,10] : List Int).map pt
theorem outside_is_not_empty :
    consume pol oldPenRule tooClose (issue pol oldPenRule tooClose) = none ∧
    penRows tooClose = [(true,1,8)] ∧
    (consume pol oldPenRule ([] : List (Bar Int)) []) = some [] := by decide +kernel

theorem other_policies :
    (klineNormalize ⟨.down⟩ baseTie).map (fun b => (b.lowAt,b.highAt)) = [(1,0)] ∧
    (consume pol (disjointFractalPenRule oldPenRule) B (issue pol (disjointFractalPenRule oldPenRule) A)).map
      (List.map disp) = some [(true,1,6),(false,6,12),(true,12,17)] := by decide +kernel

theorem downstream_separates :
    Prog.holds (oracle turn.get) (issue pol oldPenRule rise) = true ∧
    (consume pol oldPenRule turn (issue pol oldPenRule rise)).isSome = true ∧
    penRows rise = penRows turn ∧
    segRows rise = [(true,1,29)] ∧ segRows turn = [(true,1,13),(false,13,25)] := by decide +kernel
end QCert.Cases

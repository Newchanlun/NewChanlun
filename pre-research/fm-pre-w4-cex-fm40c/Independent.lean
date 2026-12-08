import Mathlib.Tactic.Linarith
import Fm40cStmts
import ChanTest.StructImpulseWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Dynamics Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Proofs.ForceSpecBasics Chan.Proofs.StructImpulseBasics Chan.Proofs.InterfaceLaws

set_option maxRecDepth 2048
set_option maxHeartbeats 300000
namespace Independent

def vals : List ℚ := [-1, 0, 3/2]
def dirs : List Dir := [.up, .down]
def kinds : List ReadingKind := [.endpointDiff, .posVar]
def modes : List EndpointConv := [.interiorOnly, .withPredecessor, .fromRest]
def words (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => (words alphabet n).flatMap fun l => alphabet.map (· :: l)
def histories := (List.range 6).flatMap (words vals)

def spans : List Span :=
  (List.range 7).flatMap fun i => (List.range 7).filterMap fun j =>
    if h : i ≤ j then some ⟨i,j,h⟩ else none

def win (s t : Span) (h : s.last ≤ t.first) (a : Option (Span × Bar ℚ) := none) : ForceWindow :=
  ⟨s,t,a,h⟩
def own (s : Span) (l : ForceLeg) : ForceWindow :=
  match l with
  | .earlier => win s ⟨s.last,s.last,Nat.le_refl _⟩ (Nat.le_refl _)
  | .later => win ⟨s.first,s.first,Nat.le_refl _⟩ s (Nat.le_refl _)
def windows : List ForceWindow := spans.flatMap fun s => spans.filterMap fun t =>
  if ht : s.last ≤ t.first then some (win s t ht) else none

def scheds : List (Nat → Option (Nat × Nat)) :=
  [fun _ => none,
   fun t => if t = 0 then none else some (t-1,t),
   fun t => some (0,t),
   fun t => if t ≥ 2 then some (0,2) else none,
   fun t => match t with
      | 0 => some (0,1) | 1 => some (1,1) | 2 => some (1,0)
      | 3 => some (1,3) | _ => some (1,2),
   fun t => if t % 2 = 0 then some (0,t) else none]
def potentials := pricePotential :: (scheds.map scheduledSpeedPotential) ++ [clippedPotential]
def shifts : List ℚ := [-2, 1/2, 2]
def scales : List ℚ := [1/2, 1, 3/2]

/-- 三列各自记录失败数与首次触发的历史和跨度。 -/
def table : IO Unit := do
  IO.println s!"histories={histories.length} spans={spans.length} windows={windows.length}"
  for (p,pot) in potentials.zipIdx |>.map (fun (p,i) => (i,p)) do
    for (ki,k) in kinds.zipIdx |>.map (fun (k,i) => (i,k)) do
      for (ei,e) in modes.zipIdx |>.map (fun (e,i) => (i,e)) do
        let mut count := (0,0,0,0)
        let mut bad := (0,0,0)
        for h in histories do
          let hs := shifts.map (fun b => (b,h.map (·+b)))
          let ha := scales.flatMap fun a => hs.map fun (b,_) => (a,h.map (fun x => a*x+b))
          let hm := h.map Neg.neg
          for s in spans do
            for l in [ForceLeg.earlier,.later] do
              let spec := (ForceRecipe.mk pot k e).atWindow (own s l)
              for dir in dirs do
                let r := evalForce spec h dir l
                count := (count.1+hs.length, count.2.1+ha.length, count.2.2.1+1,
                  count.2.2.2+(if r.isNone then 1 else 0))
                for (_,hh) in hs do
                  if evalForce spec hh dir l != r then bad := (bad.1+1,bad.2.1,bad.2.2)
                for (a,hh) in ha do
                  if evalForce spec hh dir l != r.map (a*·) then bad := (bad.1,bad.2.1+1,bad.2.2)
                if evalForce spec hm dir.flip l != r then bad := (bad.1,bad.2.1,bad.2.2+1)
        IO.println s!"配方 {p} {ki} {ei}：平移、仿射、镜像及基准无值 {count}，差异 {bad}"
        let expectShift := p == 7 || (p == 0 && ei == 2)
        if (bad.1 > 0) != expectShift || (bad.2.1 > 0) != expectShift || (bad.2.2 > 0) != (p == 7) then
          throw (IO.userError "矩阵与断言不符")

def compare : IO Unit := do
  let mut count := 0
  let mut missing := 0
  let mut ties := 0
  let mut strict := 0
  for pot in [pricePotential, unitSpeedPotential, clippedPotential] do
    for k in kinds do
      for e in modes do
        let r : ForceRecipe := ⟨pot,k,e⟩
        for h in histories do
          for w in windows do
            let spec := r.atWindow w
            for d in dirs do
              let p := forceWeaker .strict spec h d
              let q := forceWeaker .nonStrict spec h d
              count := count+1
              match evalForce spec h d .earlier, evalForce spec h d .later with
              | some a, some b =>
                if a == b then ties := ties+1
                if p then strict := strict+1
                if (p,q) != (decide (b<a), decide (b≤a)) || (p && !q) then
                  throw (IO.userError "比较违例")
              | _, _ =>
                missing := missing+1
                if p || q then throw (IO.userError "无值却报告减弱")
  IO.println s!"比较：共 {count}，任一缺值 {missing}，相等 {ties}，严格为真 {strict}"

def fA (x : ℚ) := 2*x+1
def fB (x : ℚ) := x + max x 0
def fC (x : ℚ) := 2*x - max x 0
def embA : OrderEmb ℚ ℚ := OrderEmb.strict fA (by intro x y h; unfold fA; linarith)
def embB : OrderEmb ℚ ℚ := OrderEmb.strict fB (by
  intro x y h
  exact add_lt_add_of_lt_of_le h (max_le_max h.le le_rfl))
def embC : OrderEmb ℚ ℚ := OrderEmb.strict fC (by
  intro x y h
  unfold fC
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy <;>
    simp [max_eq_right hx, max_eq_right hy, max_eq_left hx, max_eq_left hy] <;> linarith)

/-- 中枢由任意三条共享种子核的段构成，独立改变核、外缘、more 与标签。 -/
def bars : List (Bar ℚ) := vals.flatMap fun p => vals.filterMap fun q =>
  if h : p ≤ q then some ⟨p,q,h⟩ else none
def seg (d : Dir) (v : Bar ℚ) : Seg ℚ :=
  Seg.ofBounds d v ⟨0,1,by decide⟩ v.hi v.lo ⟨v.ordered,le_rfl⟩ ⟨le_rfl,v.ordered⟩
def mkCenter (p q r : Bar ℚ) (extra : Option (Bar ℚ)) : Option (Chan.Defs.Center ℚ) :=
  let a := seg .up p
  let b := seg .down q
  let c := seg .down r
  if hs : (Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2 then
    let base : Chan.Defs.Center ℚ := ⟨4,a,b,c,[],hs,by simp⟩
    match extra with
    | none => some base
    | some v =>
      let e := seg .up v
      if he : overlaps base.core e.range then
        let ext : ∀ s ∈ [e], overlaps base.core s.range := by
          intro s h
          simp only [List.mem_singleton] at h
          subst s
          exact he
        some ⟨4,a,b,c,[e],hs,ext⟩
      else none
  else none
def centers : List (Chan.Defs.Center ℚ) := bars.flatMap fun p => bars.flatMap fun q => bars.flatMap fun r =>
  [mkCenter p q r none, mkCenter p q r (some ⟨-1,3/2,by decide +kernel⟩)].filterMap id
def shape : IO Unit := do
  let mut nb := 0
  let mut np := 0
  let mut nx := 0
  let mut nt := 0
  let mut nz := 0
  let mut nm := 0
  for f in [embA,embB,embC] do
    for h in histories do
      let ht := h.map f.apply
      for s in spans do
        nb := nb+1
        if DivGeometry.bounds? ht s != (DivGeometry.bounds? h s).map (fun (x,y) => (f.apply x,f.apply y)) then
          throw (IO.userError "bounds?")
        for d in dirs do
          np := np+1
          if DivGeometry.progresses ht s d != DivGeometry.progresses h s d then
            throw (IO.userError "progresses")
          for t in spans do
            nx := nx+1
            if MakesNewExtreme ht d s t != MakesNewExtreme h d s t then
              throw (IO.userError "MakesNewExtreme")
    for z in centers do
      for x in vals ++ [-2, 1/3, 2] do
        nt := nt+1
        if DivGeometry.touches (centerMapEmb f z) (f.apply x) != DivGeometry.touches z x then
          throw (IO.userError "touches")
    let pairs := centers.flatMap fun z => centers.map fun y => [z,y]
    for zs in [] :: (centers.map (fun z => [z])) ++ pairs ++
        (pairs.map fun zs => zs ++ zs.take 1) do
      for d in dirs do
        nz := nz+1
        if DivGeometry.trendSide d (zs.map (centerMapEmb f)) != DivGeometry.trendSide d zs then
          throw (IO.userError "trendSide")
    let ws := (windows.filter fun w => w.later.last ≤ 2).flatMap fun w =>
      w :: ((spans.take 3).flatMap fun s => bars.map fun a => {w with anchor := some (s,a)})
    for w in ws do
      for v in ws do
        nm := nm+1
        if DivGeometry.matchesWindow (mapWindowPrices f w) (mapWindowPrices f v) != DivGeometry.matchesWindow w v then
          throw (IO.userError "matchesWindow")
  IO.println s!"形态：bounds={nb} progresses={np} newExtreme={nx} touches={nt} trendSide={nz} matchesWindow={nm}；中枢数 {centers.length}"


def tagged (d : Dir) (i j : Nat) (ij : i < j) (p q : ℚ) : ImpulseLeg :=
  let s := Seg.ofBounds d ⟨min p q,max p q,min_le_max⟩
    ⟨i,j,Nat.le_of_lt ij⟩ p q
    ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩
  ⟨s,DirectedEndpoints.fromSeg s,ij⟩

def aLeg (p q : ℚ) := tagged .up 2 3 (by decide) p q
def bLeg (q r : ℚ) := tagged .down 4 6 (by decide) q r
def cLeg (r s : ℚ) := tagged .up 6 7 (by decide) r s
def pLeg (o p : ℚ) := tagged .down 0 1 (by decide) o p

def shapeWin (n : Nat) (p q r s : ℚ) : ImpulseWindow :=
  if n = 1 then ⟨aLeg p q,[],List.IsChain.singleton _⟩
  else if n = 2 then ⟨aLeg p q,[bLeg q r],by
    simp [List.isChain_cons_cons,ImpulseLeg.followedBy,aLeg,bLeg,tagged,Seg.ofBounds]⟩
  else ⟨aLeg p q,[bLeg q r,cLeg r s],by
    simp [List.isChain_cons_cons,ImpulseLeg.followedBy,aLeg,bLeg,cLeg,tagged,Seg.ofBounds]⟩

theorem preAdj (n : Nat) (o p q r s : ℚ) :
    (pLeg o p).followedBy (shapeWin n p q r s).first := by
  unfold shapeWin
  split
  · simp [ImpulseLeg.followedBy,pLeg,aLeg,tagged,Seg.ofBounds]
  · split <;> simp [ImpulseLeg.followedBy,pLeg,aLeg,tagged,Seg.ofBounds]

def point (xs : List ℚ) (i : Nat) := xs[i]?.getD 0
def lw (n : Nat) (x : List ℚ) := shapeWin n (point x 1) (point x 2) (point x 3) (point x 4)
def lp (x : List ℚ) := pLeg (point x 0) (point x 1)
def lpre (n : Nat) (d : Dir) (x : List ℚ) : ℚ :=
  impulsePre .posVar d (lp x) (lw n x) (preAdj n ..)
def ldi (n : Nat) (d : Dir) (x : List ℚ) :=
  speedIncrements ((lw n x).first.speedAlong d) (speeds d (lw n x)).tail
def ldp (n : Nat) (d : Dir) (x : List ℚ) :=
  speedIncrements ((lp x).speedAlong d) (speeds d (lw n x))
def closeBranch (xs ys : List ℚ) := @decide (CommonSpeedBranch xs ys) (by unfold CommonSpeedBranch; infer_instance)
def exactBranch (xs ys : List ℚ) := (xs.zip ys).all fun (x,y) => decide (0 ≤ x*y)

def linear : IO Unit := do
  let cs : List (ℚ × ℚ) := [(0,0),(0,1),(1,0),(1,1),(1/2,2)]
  for n in [1,2,3] do
    let paths := if n = 3 then (words vals 4).map (0 :: ·) else words vals (n+2)
    let mut total := 0
    let mut inside := 0
    let mut withPre := 0
    let mut zeroInc := 0
    let mut equalEnds := 0
    let mut missingPre := 0
    for d in dirs do
      for x in paths do
        for y in paths do
          let xi := ldi n d x
          let yi := ldi n d y
          let xp := ldp n d x
          let yp := ldp n d y
          let bi := closeBranch xi yi
          let bp := closeBranch xp yp
          if xi.length != yi.length || xp.length != yp.length ||
            bi != exactBranch xi yi || bp != exactBranch xp yp then
            throw (IO.userError "同支语义不一致")
          for (a,b) in cs do
            let z := x.zipWith (fun u v => a*u + b*v) y
            let zero := (xi++yi++xp++yp).contains 0
            let eq := (List.range n).any fun i => point x (i+1) == point x (i+2) ||
              point y (i+1) == point y (i+2) || point z (i+1) == point z (i+2)
            total := total+1
            if zero then zeroInc := zeroInc+1
            if eq then equalEnds := equalEnds+1
            if bi then
              -- 同一个窗既可配前驱，也可不供前驱；窗内式只用后者。
              missingPre := missingPre+1
              inside := inside+1
              let v := fun h => impulseIn .posVar d (lw n h)
              if v z != a*v x + b*v y then throw (IO.userError "窗内正变差违例")
            if bp then
              withPre := withPre+1
              if lpre n d z != a*lpre n d x + b*lpre n d y then
                throw (IO.userError "前驱正变差违例")
    IO.println s!"线性：{n} 段，候选 {total}，窗内同支 {inside}（全按缺前驱窗也可取值），前驱同支 {withPre}，零增量 {zeroInc}，等端价 {equalEnds}，窗内无前驱 {missingPre}"

def eSmall : List ℚ := [1/1000,1/100,1/10,1/2,1,3/2,2,6]
def dips : IO Unit := do
  let m := impulseFromRest .up mergedDipWindow
  if decide (m ≠ ⟨2,2⟩) then throw (IO.userError "合并读数")
  for e in eSmall do
    if he : 0 < e then
      let r := impulseFromRest .up (dipWindow e he)
      if decide (r ≠ ⟨1+e,6+2*e⟩) || !(decide (4 < r.positiveVariation-m.positiveVariation)) then
        throw (IO.userError "回吐式")
      if decide (r ≠ impulseFromRest .up (ChanTest.StructImpulseWitnesses.dip e he)) then
        throw (IO.userError "与主干参数窗不同")
      IO.println s!"回吐：{e}，末速 {r.terminalSpeed}，正变差 {r.positiveVariation}，末速差 {m.terminalSpeed-r.terminalSpeed}"
  for δ in eSmall do
    let e := min (δ/2) (1/4)
    if he : 0 < e then
      let r := impulseFromRest .up (dipWindow e he)
      unless decide (e < δ ∧ (1/2 : ℚ) < m.terminalSpeed-r.terminalSpeed ∧
          4 < r.positiveVariation-m.positiveVariation) do
        throw (IO.userError "任意邻域候选失败")
    else throw (IO.userError "邻域候选不为正")
  IO.println s!"邻域：{eSmall.length} 个半径，均用 min (δ/2) (1/4)"

def sigs : IO Unit := do
  let spansData : List (List ℚ × Span × Dir) :=
    [([-2,1,2,-2],⟨1,3,by decide⟩,.up),([-2,1,-1,-2],⟨2,3,by decide⟩,.down),
      ([1],⟨0,0,by decide⟩,.up)]
  let rs := [pricePotential,unitSpeedPotential,clippedPotential].flatMap fun p =>
    kinds.flatMap fun k => modes.map fun e => ForceRecipe.mk p k e
  let ss := rs.map fun r => spansData.map fun (h,s,d) =>
    evalForce (r.atWindow (own s .earlier)) h d .earlier
  let mut n := 0
  let mut cs := (0,0,0)
  for (x,i) in ss.zipIdx do
    for y in ss.drop (i+1) do
      let hits := (x.zip y).map fun (v,w) =>
        match v,w with | some a,some b => a != b | _,_ => false
      n := n+1
      match hits.idxOf? true with
      | some 0 => cs := (cs.1+1,cs.2.1,cs.2.2)
      | some 1 => cs := (cs.1,cs.2.1+1,cs.2.2)
      | some 2 => cs := (cs.1,cs.2.1,cs.2.2+1)
      | _ => throw (IO.userError "有未分离配方")
  IO.println s!"分离：{ss.length} 配方，{n} 对，首个有效分离输入分布 {cs}"
  for (s,i) in ss.zipIdx do IO.println s!"{i}: {repr s}"

def run : IO Unit := do
  table
  compare
  shape
  linear
  dips
  sigs

end Independent

def main : IO Unit := Independent.run

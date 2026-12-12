module

public import Chan.Proofs.CenterBasics
public import Chan.Proofs.CanonicalTowerBase

/-!
# 中枢窗口的累加读数（#2756）

只在同一段列上追加段时复用延伸律；追加原 K 线可能撤销已有段，不满足该前件。
中枢的固定核、同向 Z 外缘与第三类事件分别对照主干 `zZone` 及 `thirdAt`。
-/

@[expose] public section

namespace Chan.Exec

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center

universe u

section CenterExec

variable {P : Type u} [LinearOrder P]

/-- 中枢累加器：起点、成核首段方向、固定核、Z 段凸包与覆盖段数。逐段延伸时只更新凸包与段数，不保存覆盖段本身。 -/
structure CenterAcc (P : Type u) [LinearOrder P] where
  start : Nat
  dir : Dir
  core : Bar P
  zHull : Bar P
  len : Nat
  inside : zHull.contains core

/-- 吸收一段：计入段数；与成核首段同向时并入 Z 段凸包（与 `zSegs` 的筛选一致）。 -/
def CenterAcc.absorb (acc : CenterAcc P) (s : Seg P) : CenterAcc P :=
  if s.dir = acc.dir then
    ⟨acc.start, acc.dir, acc.core,
      ⟨min acc.zHull.lo s.range.lo, max acc.zHull.hi s.range.hi,
        le_trans (min_le_left _ _) (le_trans acc.zHull.ordered (le_max_left _ _))⟩,
      acc.len + 1,
      ⟨le_trans (min_le_left _ _) acc.inside.1, le_trans acc.inside.2 (le_max_left _ _)⟩⟩
  else ⟨acc.start, acc.dir, acc.core, acc.zHull, acc.len + 1, acc.inside⟩

/-- 从中枢对象建累加器（同输入版本的入口）。 -/
def CenterAcc.ofCenter (z : Center P) : CenterAcc P :=
  z.cover.foldl CenterAcc.absorb ⟨z.start, z.a.dir, z.core, z.core, 0, ⟨le_refl _, le_refl _⟩⟩

/-- 从段列位置 `i` 起三段成核。 -/
def CenterAcc.seed? (xs : List (Seg P)) (i : Nat) : Option (CenterAcc P) :=
  match xs[i]?, xs[i+1]?, xs[i+2]? with
  | some a, some b, some c =>
    if k : (seedBounds a b c).1 ≤ (seedBounds a b c).2 then
      some ([a, b, c].foldl CenterAcc.absorb
        ⟨i, a.dir, ⟨_, _, k⟩, ⟨_, _, k⟩, 0, ⟨le_refl _, le_refl _⟩⟩)
    else none
  | _, _, _ => none

/-- 延伸一段：须与固定核相交。 -/
def CenterAcc.extend? (acc : CenterAcc P) (s : Seg P) : Option (CenterAcc P) :=
  if overlaps acc.core s.range then some (acc.absorb s) else none

/-- 覆盖范围的右开边界。 -/
def CenterAcc.stop (acc : CenterAcc P) : Nat := acc.start + acc.len

/-- 执行读数：核与 Z 段凸包。 -/
def CenterAcc.zZone (acc : CenterAcc P) : CoreHull P := ⟨acc.core, acc.zHull, acc.inside⟩

/-- 按窗口 `[i, j)` 逐段累加；越界或不足三段不成。 -/
def CenterAcc.ofWindow? (xs : List (Seg P)) (i j : Nat) : Option (CenterAcc P) :=
  if xs.length < j ∨ j < i + 3 then none
  else (xs.extract (i + 3) j).foldl (fun acc? s => acc?.bind (·.extend? s)) (CenterAcc.seed? xs i)

/-- 执行版纯几何定位：只读起点、终点、核，在两个候选位置上判定。 -/
def CenterAcc.shapeAt (acc : CenterAcc P) (d : Dir) (xs : List (Seg P)) (k : Nat) : Bool :=
  match xs[k]?, xs[k+1]? with
  | some leave, some back =>
    match d with
    | .up => (k + 1 == acc.stop || (k == acc.stop && decide (strictAbove leave.range acc.core.hi))) &&
        decide (acc.core.hi < leave.range.hi ∧ back.dir = .down ∧ strictAbove back.range acc.core.hi)
    | .down => (k + 1 == acc.stop || (k == acc.stop && decide (strictBelow leave.range acc.core.lo))) &&
        decide (leave.range.lo < acc.core.lo ∧ back.dir = .up ∧ strictBelow back.range acc.core.lo)
  | _, _ => false

/-- 与主干相同：先取最早成立的形状位置，再核对三段时序门。 -/
def CenterAcc.thirdAt (acc : CenterAcc P) (d : Dir) (xs : List (Seg P)) (k : Nat) : Bool :=
  decide (acc.start + 3 ≤ k) &&
    (if acc.shapeAt d xs (acc.stop - 1) then k == acc.stop - 1
     else k == acc.stop && acc.shapeAt d xs acc.stop)

/-- 同输入的执行版 `zZone`。 -/
def execZZone (z : Center P) : CoreHull P := (CenterAcc.ofCenter z).zZone

/-- 给定中枢对象时，先核对其覆盖段与当前段列一致。 -/
def execThirdAt (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) : Bool :=
  decide (xs.extract z.start z.stop = z.cover) && (CenterAcc.ofCenter z).thirdAt d xs k

/-- 同输入同输出（`zZone`）：对任意中枢，执行读数等于 `Chan.Defs.Center.zZone`。 -/
theorem execZZone_eq (z : Center P) : execZZone z = z.zZone := by
  have key : ∀ (l : List (Seg P)) (acc : CenterAcc P),
      (l.foldl CenterAcc.absorb acc).zZone =
        (l.filter (fun s => decide (s.dir = acc.dir))).foldl (fun y s => ⟨y.core,
          ⟨min y.hull.lo s.range.lo, max y.hull.hi s.range.hi,
            le_trans (min_le_left _ _) (le_trans y.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) y.inside.1, le_trans y.inside.2 (le_max_left _ _)⟩) acc.zZone := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons s l ih =>
      intro acc
      have hdir : (acc.absorb s).dir = acc.dir := by
        unfold CenterAcc.absorb; split <;> rfl
      by_cases hs : s.dir = acc.dir
      · rw [List.foldl_cons, ih, hdir, List.filter_cons_of_pos (by simpa using hs), List.foldl_cons]
        congr 1
        simp [CenterAcc.absorb, hs, CenterAcc.zZone]
      · rw [List.foldl_cons, ih, hdir, List.filter_cons_of_neg (by simpa using hs)]
        congr 1
        simp [CenterAcc.absorb, hs, CenterAcc.zZone]
  unfold execZZone CenterAcc.ofCenter
  rw [key]
  rfl

end CenterExec
end Chan.Exec

namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order
universe u
variable {P:Type u} [LinearOrder P]
theorem absorbFields (a:CenterAcc P) (s:Seg P): (a.absorb s).start=a.start ∧ (a.absorb s).core=a.core ∧ (a.absorb s).dir=a.dir ∧ (a.absorb s).len=a.len+1:=by
 unfold CenterAcc.absorb;split <;> exact ⟨rfl,rfl,rfl,rfl⟩
theorem accFields (a:CenterAcc P) (ls:List (Seg P)):
 let b:=ls.foldl CenterAcc.absorb a
 b.start=a.start ∧ b.core=a.core ∧ b.dir=a.dir ∧ b.len=a.len+ls.length:=by
 induction ls generalizing a with
 | nil=>simp
 | cons s t ih=>
   dsimp only [List.foldl_cons,List.length_cons]
   obtain ⟨hs,hc,hd,hl⟩:=ih (a.absorb s)
   obtain ⟨s1,s2,s3,s4⟩:=absorbFields a s
   exact ⟨hs.trans s1,hc.trans s2,hd.trans s3,by rw [hl,s4];omega⟩
theorem ofFields (z:Center P):
 (CenterAcc.ofCenter z).start=z.start ∧ (CenterAcc.ofCenter z).core=z.core ∧ (CenterAcc.ofCenter z).stop=z.stop:=by
 unfold CenterAcc.ofCenter
 obtain ⟨hs,hc,_,hl⟩:=accFields (⟨z.start,z.a.dir,z.core,z.core,0,le_refl _,le_refl _⟩:CenterAcc P) z.cover
 exact ⟨hs,hc,by unfold CenterAcc.stop Center.stop;rw [hs,hl];simp⟩
theorem slotEq (z:Center P) (d:Dir) (xs:List (Seg P)) (k:Nat):
 z.thirdShapeAt d xs k = (decide (xs.extract z.start z.stop=z.cover) && (CenterAcc.ofCenter z).shapeAt d xs k):=by
 rw [thirdShapeAt,CenterAcc.shapeAt];rw [(ofFields z).2.2,(ofFields z).2.1];rfl
theorem execThirdAt_eq (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) :
    execThirdAt z d xs k = z.thirdAt d xs k := by
 simp only [execThirdAt,CenterAcc.thirdAt,thirdAt,firstShapeIndex?,List.find?_cons,List.find?_nil,slotEq,
   (ofFields z).1,(ofFields z).2.2]
 generalize decide (xs.extract z.start z.stop=z.cover)=c
 generalize decide (z.start+3≤k)=g
 generalize (CenterAcc.ofCenter z).shapeAt d xs (z.stop-1)=early
 generalize (CenterAcc.ofCenter z).shapeAt d xs z.stop=late
 cases c <;> cases g <;> cases early <;> cases late <;> simp [eq_comm]
end Chan.Exec

namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order
universe u
variable {P:Type u} [LinearOrder P]
abbrev tryOne (a:Option (CenterAcc P)) (s:Seg P):Option (CenterAcc P):=a.bind (·.extend? s)
theorem foldEmpty (ls:List (Seg P)):ls.foldl tryOne (none:Option (CenterAcc P))=none:=by induction ls <;> simp_all
theorem foldValid (a:CenterAcc P) (ls:List (Seg P)):
 ls.foldl tryOne (some a)=(if ∀s∈ls,overlaps a.core s.range then some (ls.foldl CenterAcc.absorb a) else none):=by
 induction ls generalizing a with
 | nil=>simp
 | cons b t ih=>
   simp only [List.foldl_cons,tryOne,Option.bind_some,CenterAcc.extend?]
   by_cases hb:overlaps a.core b.range
   · simp only [hb,ite_true,ih,(absorbFields a b).2.1,List.forall_mem_cons,true_and]
   · simp only [hb,ite_false,foldEmpty,List.forall_mem_cons,false_and]
theorem dropSlice {A:Type u} (xs:List A) (i j:Nat):
 (xs.extract i j).drop 3=xs.extract (i+3) j:=by
 simp only [List.extract,List.drop_take,List.drop_drop];congr 1
theorem fullWindow (xs:List (Seg P)) (i j:Nat):
 CenterAcc.ofWindow? xs i j=(Center.window? xs i j).map CenterAcc.ofCenter:=by
 by_cases over:xs.length<j
 · simp [CenterAcc.ofWindow?,Center.window?,over]
 by_cases short:j<i+3
 · have bad:window? xs i j=none:=by
     cases w:window? xs i j with
     | none=>rfl
     | some z=>have := Chan.Proofs.CanonicalTower.win_fields w;omega
   simp [CenterAcc.ofWindow?,bad,short]
 have sz:(xs.extract i j).length=j-i:=by simp [List.extract];omega
 obtain ⟨a,b,c,tail,cut⟩:∃a b c t,xs.extract i j=a::b::c::t:=by
   rcases w:xs.extract i j with _|⟨a,l⟩ <;> rw [w] at sz
   · simp at sz;omega
   rcases l with _|⟨b,l⟩
   · simp at sz;omega
   rcases l with _|⟨c,t⟩
   · simp at sz;omega
   exact ⟨_,_,_,_,rfl⟩
 have atIndex (n:Nat) (h:n<3):(xs.extract i j)[n]?=xs[i+n]?:=by
   simp [List.extract,List.getElem?_drop,show n<j-i by omega]
 have ha:=atIndex 0 (by decide);have hb:=atIndex 1 (by decide);have hc:=atIndex 2 (by decide)
 rw [cut] at ha hb hc;simp at ha hb hc
 have ht:xs.extract (i+3) j=tail:=by rw [←dropSlice,cut];rfl
 simp only [CenterAcc.ofWindow?,over,short,or_self,ite_false,ht,CenterAcc.seed?,←ha,←hb,←hc,
   Center.window?,cut]
 by_cases k:(seedBounds a b c).1≤(seedBounds a b c).2
 · simp only [k,↓reduceDIte]
   let initial:CenterAcc P:=⟨i,a.dir,⟨_,_,k⟩,⟨_,_,k⟩,0,le_refl _,le_refl _⟩
   let acc:CenterAcc P:=[a,b,c].foldl CenterAcc.absorb initial
   have core:acc.core=initial.core:=(accFields initial _).2.1
   change tail.foldl tryOne (some acc)=_
   rw [foldValid,core]
   split
   all_goals rfl
 · simp only [k,↓reduceDIte,Option.map_none];exact foldEmpty _
theorem ofWindow_eq_window (xs : List (Seg P)) (i j : Nat) :
    (CenterAcc.ofWindow? xs i j).map (fun acc => (acc.start, acc.stop, acc.zZone)) =
      (Center.window? xs i j).map (fun z => (z.start, z.stop, z.zZone)) := by
 rw [fullWindow];cases window? xs i j with
 | none=>rfl
 | some z=>have zz:(CenterAcc.ofCenter z).zZone=z.zZone:=execZZone_eq z
           simp only [Option.map_some,(ofFields z).1,(ofFields z).2.2,zz]
theorem ofWindow_relPos_eq (xs ys : List (Seg P)) (i j i' j' : Nat) (acc₁ acc₂ : CenterAcc P)
    (z w : Center P) (h1 : CenterAcc.ofWindow? xs i j = some acc₁) (h2 : CenterAcc.ofWindow? ys i' j' = some acc₂)
    (hz : Center.window? xs i j = some z) (hw : Center.window? ys i' j' = some w) :
    relPos acc₁.zZone acc₂.zZone = relPos z.zZone w.zZone := by
  have e1 := ofWindow_eq_window xs i j
  have e2 := ofWindow_eq_window ys i' j'
  rw [h1, hz] at e1
  rw [h2, hw] at e2
  simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at e1 e2
  rw [e1.2.2, e2.2.2]

end Chan.Exec

namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Proofs.CenterBasics
universe u
variable {P:Type u} [LinearOrder P]
theorem sliceSame {A:Type u} (xs ys:List A) (i j:Nat) (endOK:j≤xs.length):
 (xs++ys).extract i j=xs.extract i j:=by
 unfold List.extract
 rw [←List.drop_take,←List.drop_take,List.take_append_of_le_length endOK]
theorem windowFields {xs:List (Seg P)} {i j:Nat} {z:Center P} (hit:Center.window? xs i j=some z):
 z.start=i ∧ z.stop=j ∧ j≤xs.length ∧ xs.extract i j=z.cover:=by
 have w:=Chan.Proofs.CanonicalTower.win_fields hit
 have h:=(window?_cover hit).1
 have eq:=congrArg List.length w.1
 simp only [List.extract,List.length_take,List.length_drop] at eq
 exact ⟨h,by unfold Center.stop;rw [h];omega,w.2.2,w.1⟩
theorem ofWindow_thirdAt_append (xs ys : List (Seg P)) (i j : Nat) (z : Center P) (acc : CenterAcc P)
    (hz : Center.window? xs i j = some z) (hacc : CenterAcc.ofWindow? xs i j = some acc)
    (d : Dir) (k : Nat) :
    acc.thirdAt d (xs ++ ys) k = z.thirdAt d (xs ++ ys) k := by
 rw [fullWindow,hz,Option.map_some] at hacc
 cases Option.some.inj hacc
 obtain ⟨h1,h2,h3,h4⟩:=windowFields hz
 have hp:(xs++ys).extract z.start z.stop=z.cover:=by rw [h1,h2,sliceSame _ _ _ _ h3,h4]
 simpa only [execThirdAt,hp,decide_true,Bool.true_and] using execThirdAt_eq z d (xs++ys) k
theorem slotStable (z:Center P) (d:Dir) (xs ys:List (Seg P)) (k:Nat) (inCover:z.stop≤xs.length) (hk:k+2≤xs.length):
 z.thirdShapeAt d (xs++ys) k=z.thirdShapeAt d xs k:=by
 simp only [thirdShapeAt,sliceSame _ _ _ _ inCover,List.getElem?_append_left (show k<xs.length by omega),List.getElem?_append_left (show k+1<xs.length by omega)]
theorem thirdAt_append_stable (z : Center P) (d : Dir) (xs ys : List (Seg P)) (k : Nat)
    (hk : k + 2 ≤ xs.length) :
    z.thirdAt d (xs ++ ys) k = z.thirdAt d xs k := by
 apply Bool.eq_iff_iff.mpr
 rw [thirdAt_iff,thirdAt_iff]
 by_cases h:z.stop≤k+1
 · have hstop:z.start+3≤z.stop:=by simp only [Center.stop,Center.cover,List.length_cons];omega
   rw [slotStable _ _ _ _ _ (by omega) hk,slotStable _ _ _ _ _ (by omega) (by omega)]
 · have h1:k+1≠z.stop:=by omega
   have h2:k≠z.stop:=by omega
   simp only [h1,h2,false_and,or_false,and_false]
theorem sliceSucc {A:Type u} (xs:List A) (i j:Nat) (h:i≤j) (hj:j<xs.length):
 xs.extract i (j+1)=xs.extract i j++[xs[j]]:=by
 unfold List.extract
 rw [show j+1-i=(j-i)+1 by omega,List.take_succ_eq_append_getElem (by simp;omega),List.getElem_drop]
 simp only [show i+(j-i)=j by omega]
theorem ofWindow_succ (xs : List (Seg P)) (i j : Nat) (hj : i + 3 ≤ j) (hlen : j < xs.length) :
    CenterAcc.ofWindow? xs i (j + 1) = (CenterAcc.ofWindow? xs i j).bind (·.extend? xs[j]) := by
 have n1:¬(xs.length<j+1 ∨ j+1<i+3):=by omega
 have n2:¬(xs.length<j ∨ j<i+3):=by omega
 simp only [CenterAcc.ofWindow?,n1,n2,ite_false,sliceSucc _ _ _ hj hlen,List.foldl_append,List.foldl_cons,List.foldl_nil]
end Chan.Exec

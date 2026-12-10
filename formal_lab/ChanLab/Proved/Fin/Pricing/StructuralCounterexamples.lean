module

public import ChanLab.Proved.Signal.StructIso
public import ChanLab.Proved.Tower.Polyline

/-! # 购权定价可以保住单层缠论结构，却翻转两点价格次序

`witnessA`、`witnessB` 用两个逐点定价模型，把同一套深度 0 结构读数与
顶点 0、2 的价格翻序放在同一个见证中；`converseFalse` 用 A 否证逆向蕴涵。
模型由 Fin 研究者指定：`t` 是从零起的观察步，正股报价和购权权利金均为按一单位标的计的有理数价格。
A 的行权价为 9，每步时间项递减 1/10；B 在所列五点上用行权价 90、每步递减 1 的线性式。
这两个有限模型不是原典的定价定律；候选切点不是已确认块。
-/

namespace ChanLab.Fin.F4

@[expose] public section

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def Sa : List ℚ := [10,11,201/20,13,12]
def Oa : List ℚ := [3/2,12/5,27/20,21/5,31/10]
def Sb : List ℚ := [100,120,101,140,130]
def Ob : List ℚ := [15,34,14,52,41]
def Va (t : Nat) (s : ℚ) : ℚ := max (s-9) 0 + (5-(t:ℚ))/10
def Vb (t : Nat) (s : ℚ) : ℚ := s-90+5-(t:ℚ)
abbrev segs := segsOfPts (P:=ℚ)
def prices (f : Nat → ℚ → ℚ) (ss : List ℚ) := ss.zipIdx.map fun (s,t) => f t s
theorem pricingA : prices Va Sa = Oa := by decide +kernel
theorem pricingB : prices Vb Sb = Ob := by decide +kernel
theorem strictA : Sa.Nodup ∧ Oa.Nodup ∧ Sa[0] < Sa[2] ∧ Oa[2] < Oa[0] := by decide +kernel
theorem strictB : Sb.Nodup ∧ Ob.Nodup ∧ Sb[0] < Sb[2] ∧ Ob[2] < Ob[0] := by decide +kernel

def proj (v : List ℚ) := (walkRow RRule.{0} 0 (segs v) [] 0,
  (greedyCenters .maxExt (segs v) 0 3).map (fun z => (z.start,z.stop)))
theorem cutsAndCenters :
    proj Sa = ([3], [(0,3)]) ∧ proj Oa = ([3], [(0,3)]) ∧
    proj Sb = ([3], [(0,3)]) ∧ proj Ob = ([3], [(0,3)]) := by decide +kernel

private theorem notSameAt02 {xs ys : List (Seg ℚ)} {a b c d : Seg ℚ}
    (ha : xs[0]? = some a) (hb : xs[1]? = some b)
    (hc : ys[0]? = some c) (hd : ys[1]? = some d)
    (h : segEnd a 2 ≤ segEnd b 3) (h' : ¬segEnd c 2 ≤ segEnd d 3) :
    ¬ SameSegOrderType xs ys := by
  intro hyp
  exact h' ((hyp.2.2 0 1 a b c d ha hb hc hd 2 3).mp h)
theorem notSamea : ¬ SameSegOrderType (segs Sa) (segs Oa) :=
  notSameAt02 (a:=(segs Sa)[0]) (b:=(segs Sa)[1]) (c:=(segs Oa)[0]) (d:=(segs Oa)[1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem notSameb : ¬ SameSegOrderType (segs Sb) (segs Ob) :=
  notSameAt02 (a:=(segs Sb)[0]) (b:=(segs Sb)[1]) (c:=(segs Ob)[0]) (d:=(segs Ob)[1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
end
end ChanLab.Fin.F4

namespace ChanLab.Fin.F4

@[expose] public section

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower
open ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

inductive Book | sa | oa | sb | ob
def Book.raw : Book → List ℚ | .sa => Sa | .oa => Oa | .sb => Sb | .ob => Ob
abbrev Book.xs (b : Book) := segs b.raw
theorem len (b : Book) : b.xs.length = 4 := by cases b <;> decide +kernel

def srcDir (b : Book) := b.xs.map fun s => (s.source.first,s.source.last,s.dir)
theorem indexed (b : Book) : srcDir b =
    [(0,1,.up),(1,2,.down),(2,3,.up),(3,4,.down)] := by cases b <;> decide +kernel

theorem dirEq (a b : Book) (i : Nat) :
    a.xs[i]?.map Seg.dir = b.xs[i]?.map Seg.dir := by
  by_cases h : i < 4
  · have hfin : ∀ j : Fin 4, a.xs[j.val]?.map Seg.dir = b.xs[j.val]?.map Seg.dir := by
      cases a <;> cases b <;> decide +kernel
    exact hfin ⟨i,h⟩
  · simp [List.getElem?_eq_none (by rw [len]; omega : a.xs.length ≤ i),
      List.getElem?_eq_none (by rw [len]; omega : b.xs.length ≤ i)]

private theorem wins (b : Book) (k : Nat) (p : List Nat) (i : Nat) :
    winners RRule.{0} k b.xs p i = if i=0 then [3] else [] := by
  by_cases h : i < 4
  · change winners RRule.{0} 0 b.xs [] i = _
    have hfin : ∀ j : Fin 4, winners RRule.{0} 0 b.xs [] j.val =
        if j.val = 0 then [3] else [] := by cases b <;> decide +kernel
    exact hfin ⟨i,h⟩
  · have he : RRule.{0}.ends k b.xs p i = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨j,sc⟩ hm
      have hh := mem_ends RRule.{0} k b.xs hm
      have hl := len b
      omega
    have h0 : i ≠ 0 := by omega
    simp [winners, he, h0]

theorem row (b : Book) (k : Nat) (p : List Nat) (i : Nat) :
    walkRow RRule.{0} k b.xs p i = if i=0 then [3] else [] := by
  by_cases hi : i = 0
  · subst i
    have h3 : walkRow RRule.{0} k b.xs (0 :: p) 3 = [] := by
      rw [walkRow, wins]; rfl
    rw [walkRow, wins]; simpa using h3
  · rw [walkRow, wins]; simp [hi]

theorem confirmed (b : Book) (k : Nat) : confirmedRow RRule.{0} k b.xs = [] := by
  unfold confirmedRow
  rw [confirmedWalk, wins]
  have hh : RRule.{0}.confirmed k b.xs [] 0 3 = false := by
    change RRule.{0}.confirmed 0 b.xs [] 0 3 = false
    cases b <;> decide +kernel
  simp [hh]

theorem window (b : Book) (s j : Nat) :
    (Center.window? b.xs s j).isSome = decide (s=0 ∧ j=3) := by
  by_cases hb : s < 5 ∧ j < 5
  · have hf : ∀ x y : Fin 5, (Center.window? b.xs x.val y.val).isSome =
        decide (x.val=0 ∧ y.val=3) := by cases b <;> decide +kernel
    exact hf ⟨s,hb.1⟩ ⟨j,hb.2⟩
  · have hn : ¬(s=0 ∧ j=3) := by omega
    cases hw : Center.window? b.xs s j with
    | none => simp [hn]
    | some z =>
      have hz := win_fields_exact hw
      have hl := len b
      omega

private theorem seed (b : Book) (s : Nat) : CanSeedCenter b.xs s = true ↔ s=0 := by
  by_cases h : s < 4
  · have hf : ∀ i : Fin 4, CanSeedCenter b.xs i.val = true ↔ i.val=0 := by
      cases b <;> decide +kernel
    exact hf ⟨s,h⟩
  · have hx : b.xs[s]? = none := List.getElem?_eq_none (by rw [len]; omega)
    have hs : s ≠ 0 := by omega
    simp [CanSeedCenter, hx, hs]

private theorem firstSeed (b : Book) (pos hi : Nat) :
    firstSeedIn b.xs pos hi = if pos=0 ∧ 3 ≤ hi then some 0 else none := by
  cases h : firstSeedIn b.xs pos hi with
  | some s =>
    have ⟨hp,hh,hc,_⟩ := firstSeedIn_some_info h
    have hs := (seed b s).mp hc
    simp [hs, show pos=0 by omega, show 3≤hi by omega]
  | none =>
    split
    · rename_i hyp
      have hn := firstSeedIn_none_iff b.xs pos hi h 0 (by omega) (by omega)
      rw [(seed b 0).mpr rfl] at hn; contradiction
    · rfl

theorem centers (b : Book) (pol : CenterPolicy) (pos hi : Nat) :
    (greedyCenters pol b.xs pos hi).map (fun z => (z.start,z.stop)) =
    if pos=0 ∧ 3 ≤ hi then [(0,3)] else [] := by
  by_cases hy : pos = 0 ∧ 3 ≤ hi
  · obtain ⟨rfl,hh⟩ := hy
    have hs : firstSeedIn b.xs 0 hi = some 0 := by simp [firstSeed, hh]
    have hr : extRun b.xs 0 = 3 := by cases b <;> decide +kernel
    have hstop : centerStop pol b.xs 0 hi = 3 := by cases pol <;> simp [centerStop,hr,hh]
    have hs3 : firstSeedIn b.xs 3 hi = none := by simp [firstSeed]
    have tail0 : greedyCenters pol b.xs 3 hi = [] := by rw [greedyCenters.eq_def, hs3]
    rw [greedyCenters.eq_def]
    split
    · rename_i hn
      rw [hs] at hn; contradiction
    · rename_i s he
      rw [hs] at he
      obtain rfl : 0 = s := Option.some.inj he
      simp only [hstop,tail0, Nat.zero_lt_succ, ↓reduceDIte]
      cases hw : Center.window? b.xs 0 3 with
      | none =>
        have hp := window b 0 3; rw [hw] at hp; contradiction
      | some z =>
        have hz := win_fields_exact hw
        simp [hz.1,hz.2.1,hh]
  · have hfs : firstSeedIn b.xs pos hi = none := by rw [firstSeed]; simp [hy]
    rw [greedyCenters.eq_def,hfs]; simp [hy]
end
end ChanLab.Fin.F4

namespace ChanLab.Fin.F4

@[expose] public section

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

structure Readout where
  phase : Option Phase
  geometry : Bool
  third : Bool
  thirdBuy : Bool
  thirdSell : Bool
  pseudoBuy : Bool
  pseudoSell : Bool
  osc : Bool
  oscBuy : Bool
  oscSell : Bool
  confirmedBuy : Bool
  confirmedSell : Bool
  deriving DecidableEq

def obs (d : Decomposition ℚ) (cut : Nat) (side : Dir) : Readout :=
  ⟨phaseAt d cut, thirdGeometry d side cut, thirdPoint d side cut, isThirdBuy d cut,
  isThirdSell d cut, isPseudoThirdBuy d cut, isPseudoThirdSell d cut,
  oscillationPoint d side cut, isOscillationBuy d cut, isOscillationSell d cut,
  isConfirmedOscillationBuy d cut, isConfirmedOscillationSell d cut⟩
abbrev dec0 (b : Book) (pol : CenterPolicy) (o : Nat) :=
  decompAtDepth0? pol RRule.{0} o b.xs
def obsAt (b : Book) (pol : CenterPolicy) (o c : Nat) (s : Dir) :=
  (dec0 b pol o).map (fun d => obs d c s)

private theorem outOfRange (d : Decomposition ℚ) (c : Nat) (side : Dir)
    (h : d.steps.length + 2 ≤ c) :
    obs d c side = ⟨none,false,false,false,false,false,false,false,false,false,false,false⟩ := by
  have hc : d.steps.length < c := by omega
  have hp : phaseAt d c = none := by simp [phaseAt, hc]
  have hprice : d.prices? (c-2) = none := by
    simp [Decomposition.prices?, show ¬c-2 < d.steps.length by omega]
  have geo : ∀ s, thirdGeometry d s c = false := by
    intro s
    cases hr : d.recent d.origin c <;> simp [thirdGeometry, hprice,hr]
  simp [obs, hp, geo, thirdPoint, isThirdBuy, isThirdSell, isPseudoThirdBuy, isPseudoThirdSell,
    oscillationPoint, isOscillationBuy, isOscillationSell, isConfirmedOscillationBuy,
    isConfirmedOscillationSell]

private theorem decompLen (b : Book) (pol : CenterPolicy) (o : Nat) (d : Decomposition ℚ)
    (h : dec0 b pol o = some d) : d.steps.length = 4 := by
  unfold dec0 decompAtDepth0? at h
  dsimp only at h
  split at h
  · contradiction
  · injection h with hd; subst d; exact len b

private theorem invalidOrigin (b : Book) (pol : CenterPolicy) (o : Nat) (h : 4 < o) :
    dec0 b pol o = none := by
  unfold dec0 decompAtDepth0? certifyStage
  simp [show ¬o ≤ b.xs.length by rw [len]; omega]

/-- 界内确实生成分解；相等的信号不是“两边都没有账本”。 -/
theorem certified (b : Book) (pol : CenterPolicy) :
    ∀ o : Fin 5, (dec0 b pol o.val).isSome = true := by
  cases b <;> cases pol <;> decide +kernel

/-- 起点 0 的五个有效切点：初三次尚未成核；成核后从震荡进入离开。 -/
theorem phases (b : Book) (pol : CenterPolicy) :
    (dec0 b pol 0).map (fun d => (List.range 5).map (phaseAt d)) =
      some [some .transition, some .transition, some .transition, some .oscillation, some .departure] := by
  cases b <;> cases pol <;> decide +kernel

private theorem boundedObs (b : Book) (pol : CenterPolicy) (side : Dir) :
    ∀ o : Fin 5, ∀ c : Fin 6, obsAt b pol o.val c.val side = obsAt .sa pol o.val c.val side := by
  cases b <;> cases pol <;> cases side <;> decide +kernel

theorem fullIso (a b : Book) : StructIso RRule.{0} a.xs b.xs := by
  refine ⟨(len a).trans (len b).symm, dirEq a b, ?_, ?_, ?_, ?_, ?_⟩
  · intro k p i; rw [row, row]
  · intro k; rw [confirmed, confirmed]
  · intro s j; rw [window, window]
  · intro pol pos hi; rw [centers, centers]
  · intro pol o
    by_cases ho : o < 5
    · have bounded : ∀ c : Fin 6, ∀ side, obsAt a pol o c.val side = obsAt b pol o c.val side :=
        fun c s => (boundedObs a pol s ⟨o,ho⟩ c).trans (boundedObs b pol s ⟨o,ho⟩ c).symm
      generalize h1 : decompAtDepth0? pol RRule.{0} o a.xs = z1
      generalize h2 : decompAtDepth0? pol RRule.{0} o b.xs = z2
      change dec0 a pol o = z1 at h1
      change dec0 b pol o = z2 at h2
      cases z1 with
      | none =>
        cases z2 with
        | none => trivial
        | some d2 => have hh := bounded 0 .up; simp [obsAt,h1,h2] at hh
      | some d1 =>
        cases z2 with
        | none => have hh := bounded 0 .up; simp [obsAt,h1,h2] at hh
        | some d2 =>
          intro cut side
          have hobs : obs d1 cut side = obs d2 cut side := by
            by_cases hc : cut < 6
            · have hh := bounded ⟨cut,hc⟩ side
              simpa only [obsAt,h1,h2,Option.map_some,Option.some.injEq] using hh
            · have l1 := decompLen a pol o d1 h1
              have l2 := decompLen b pol o d2 h2
              rw [outOfRange _ _ _ (by omega), outOfRange _ _ _ (by omega)]
          simpa only [obs,Readout.mk.injEq] using hobs
    · have h1 := invalidOrigin a pol o (by omega)
      have h2 := invalidOrigin b pol o (by omega)
      unfold dec0 at h1 h2
      rw [h1,h2]; trivial
end
end ChanLab.Fin.F4

namespace ChanLab.Fin.F4

@[expose] public section

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center ChanLab.Signal
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- 三段核的两个边界，以及紧随其后第四段的最低点。 -/
def bands (v : List ℚ) : Option (ℚ × ℚ × ℚ) := do
  let z ← Center.window? (segs v) 0 3
  let s ← (segs v)[3]?
  pure (z.core.lo, z.core.hi, s.range.lo)

theorem fourBands : bands Sa = some (201/20,11,12) ∧ bands Oa = some (3/2,12/5,31/10) ∧
    bands Sb = some (101,120,130) ∧ bands Ob = some (15,34,41) := by decide +kernel

/-- 在五个编号顶点上直接检验一切 ≤ 比较是否由逐点定价保持。 -/
def keepsOrder (v : Nat → ℚ → ℚ) (e : Fin 5 → ℚ) : Prop :=
  ∀ u w : Fin 5, e u ≤ e w ↔ v u.val (e u) ≤ v w.val (e w)
theorem flipA : ¬ keepsOrder Va (fun i => Sa[i.val]'(by have h := i.isLt; exact h)) := by
  intro h; exact (by decide +kernel : ¬Va 0 Sa[0] ≤ Va 2 Sa[2]) ((h 0 2).mp (by decide +kernel))
theorem flipB : ¬ keepsOrder Vb (fun i => Sb[i.val]'(by have h := i.isLt; exact h)) := by
  intro h; exact (by decide +kernel : ¬Vb 0 Sb[0] ≤ Vb 2 Sb[2]) ((h 0 2).mp (by decide +kernel))

theorem witnessA : prices Va Sa = Oa ∧ StructIso RRule.{0} (segs Sa) (segs Oa) ∧
    ¬ SameSegOrderType (segs Sa) (segs Oa) :=
  ⟨pricingA, fullIso .sa .oa, notSamea⟩
theorem witnessB : prices Vb Sb = Ob ∧ StructIso RRule.{0} (segs Sb) (segs Ob) ∧
    ¬ SameSegOrderType (segs Sb) (segs Ob) :=
  ⟨pricingB, fullIso .sb .ob, notSameb⟩
/-- 首选定价已经足以否证逆向蕴涵；不用把两组样本的相等视为一般定理。 -/
theorem converseFalse : ¬ ∀ ss : List ℚ,
    StructIso RRule.{0} (segs ss) (segs (prices Va ss)) →
    SameSegOrderType (segs ss) (segs (prices Va ss)) := by
  intro hall
  have h := hall Sa
  rw [pricingA] at h
  exact notSamea (h witnessA.2.1)

end
end ChanLab.Fin.F4

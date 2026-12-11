module

public import ChanLab.Proved.Base.TernaryResidual.Orbit
public import ChanLab.Proved.Base.OrderInvariance

/-! 三档原始区间窗的段空查询。先固定包含初向、旧笔破平和段规则，再比较所有共同后缀。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt
open Chan.Proofs.KlineBasics

abbrev RawBar := Bar (Fin 3)
def point (p : Fin 3) : RawBar := ⟨p,p,le_rfl⟩
def upperInterval : RawBar := ⟨1,2,by decide⟩

/-- 从空历史反复报点 0、点 1；n 是完整周期数，不是棒数。 -/
abbrev period := Orbit.low
def RightEq (x y : List RawBar) : Prop := ∀ z, observe (x++z) = observe (y++z)

/-- 低带周期族恰占 12 个右类；后缀是任意三档原始区间棒。 -/
theorem periods_iff (i j : Nat) : RightEq (period i) (period j) ↔ min i 11 = min j 11 := by
  constructor
  · intro he
    by_contra bad
    have every (u : List RawBar) : observe (period (min i 11)++u)=observe (period (min j 11)++u):=
      ((Orbit.clipped i u).symm.trans (he u)).trans (Orbit.clipped j u)
    rcases lt_or_gt_of_ne bad with l|r
    · obtain ⟨u,neq⟩:=Orbit.sep _ _ l (Nat.min_le_right ..);exact neq (every u)
    · obtain ⟨u,neq⟩:=Orbit.sep _ _ r (Nat.min_le_right ..);exact neq (every u).symm
  · intro eq u;rw [Orbit.clipped i u,Orbit.clipped j u,eq]

/-- 可把三档嵌回任意真实价格域；复用 Base 对合并、笔和原生段表的保序性。 -/
theorem rows_map {P Q : Type} [LinearOrder P] [LinearOrder Q] (f : OrderEmb P Q)
    (pol : InitIncludePolicy) (tie : PenTiePolicy) (w : List (Bar P)) :
    rows pol tie (w.map (mapBarEmb f)) = (rows pol tie w).map (mapSegment f) := by
  simp only [rows,klineNormalize_mapEmb,parsePens_mapEmb,segmentTrace_mapEmb]

theorem emptyAt_map {P Q : Type} [LinearOrder P] [LinearOrder Q] (f : OrderEmb P Q)
    (pol : InitIncludePolicy) (tie : PenTiePolicy) (w : List (Bar P)) :
    emptyAt pol tie (w.map (mapBarEmb f)) = emptyAt pol tie w := by
  simp only [emptyAt,rows_map,List.isEmpty_map]

theorem price_periods_iff {P : Type} [LinearOrder P] (f : OrderEmb (Fin 3) P) (i j : Nat) :
    (∀ z : List RawBar,
      observe ((period i ++ z).map (mapBarEmb f)) = observe ((period j ++ z).map (mapBarEmb f))) ↔
      min i 11 = min j 11 := by
  simpa only [observe,emptyAt_map,RightEq] using periods_iff i j

def mixed := period 10 ++ [upperInterval]

/-- 每个 Lₙ 对空后缀与点 0 同答，包括尚未进入永久非空类的 11 个代表。 -/
theorem period_two_reads (n : Nat) : observe (period n ++ []) = observe (period n ++ [point 0]) := by
  by_cases h : n < 11
  · have small : ∀ k : Fin 11, observe (period k.val ++ []) = observe (period k.val ++ [point 0]) :=
      by decide +kernel
    exact small ⟨n,h⟩
  · rw [permanently_nonempty _ (by omega),permanently_nonempty _ (by omega)]

theorem mixed_two_reads : observe (mixed ++ []) = false ∧ observe (mixed ++ [point 0]) = true := by
  decide +kernel

theorem mixed_outside (n : Nat) : ¬RightEq mixed (period n) := by
  intro h
  have eq := ((h []).trans (period_two_reads n)).trans (h [point 0]).symm
  rw [mixed_two_reads.1,mixed_two_reads.2] at eq
  contradiction

/-- 13 个可达前缀；每个代表对应它对全部后缀的布尔应答函数。 -/
def representative (i : Fin 13) : List RawBar := if i.val < 12 then period i.val else mixed

theorem thirteen_distinct :
    Function.Injective (fun i : Fin 13 => fun z : List RawBar => observe (representative i ++ z)) := by
  intro i j h
  have same : RightEq (representative i) (representative j) := congrFun h
  by_cases a : i.val < 12 <;> by_cases b : j.val < 12
  · simp only [representative,ite_eq_left a,ite_eq_left b] at same
    have eq := (periods_iff _ _).mp same
    rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)] at eq
    exact Fin.ext eq
  · simp only [representative,ite_eq_left a,ite_eq_right b] at same
    exact False.elim (mixed_outside _ (fun z => (same z).symm))
  · simp only [representative,ite_eq_right a,ite_eq_left b] at same
    exact False.elim (mixed_outside _ same)
  · apply Fin.ext; omega

def six : List RawBar := [point 0,⟨0,1,by decide⟩,⟨0,2,by decide⟩,point 1,upperInterval,point 2]
theorem covers (a : RawBar) : a ∈ six := by rcases a with ⟨lo,hi,h⟩; revert lo hi; decide +kernel

def separates (tie : PenTiePolicy) (z : List RawBar) :=
  emptyAt ⟨.up⟩ tie (period 10 ++ z) != emptyAt ⟨.up⟩ tie (period 11 ++ z)

theorem shorter (z : List RawBar) (hz : z.length < 2) : separates .preferEarlier z = false := by
  match z with
  | [] => decide +kernel
  | [a] =>
    have all : six.all (fun a => !(separates .preferEarlier [a])) = true := by decide +kernel
    simpa using List.all_eq_true.mp all a (covers a)
  | _::_::_ => simp only [List.length_cons] at hz; omega

/-- 对全部 36 个双棒后缀：取早恰有 4 个分离，取晚一个也不分。 -/
theorem two_bar_probes (a b : RawBar) :
    separates .preferEarlier [a,b] = (a.hi == 2 && a.lo < 2 && b.lo == 0 && b.hi < 2) ∧
    separates .preferLater [a,b] = false := by
  have ha := covers a
  have hb := covers b
  simp only [six,List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with h|h|h|h|h|h <;> subst a
  all_goals rcases hb with h|h|h|h|h|h <;> subst b
  all_goals constructor <;> decide +kernel

/-- 去除待定尾棒后，第 i 个已封分型的中心及其原折栈前后高度。 -/
def sealedStep? (pol : InitIncludePolicy) (h : List RawBar) (i : Nat) :=
  let ds := scanLocalFractals (Guard.stableBars pol h)
  ds[i]?.map fun x =>
    let s := Drop.walkPre pol h (ds.take i)
    (x.center,s.length,(penPivots.stepPivots (Drop.E pol h) s x).length)

theorem sealedStep_sound (pol : InitIncludePolicy) (h : List RawBar) (i center before after : Nat)
    (ev : sealedStep? pol h i = some (center,before,after)) (deep : 5 ≤ before)
    (down : after < before) : Drop.SealedDrop pol h := by
  unfold sealedStep? at ev
  generalize dsE : scanLocalFractals (Guard.stableBars pol h) = ds at ev
  obtain ⟨x,get,ok⟩ := Option.map_eq_some_iff.mp ev
  simp only [Prod.mk.injEq] at ok
  refine ⟨ds.take i,x,ds.drop (i+1),?_,ok.2.1 ▸ deep,?_⟩
  · rw [dsE]; have z := List.take_append_drop i ds
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp get).1,
      (List.getElem?_eq_some_iff.mp get).2] at z
    exact z.symm
  · rw [ok.2.1,ok.2.2]; exact down

end ChanLab.Base.TernaryResidual

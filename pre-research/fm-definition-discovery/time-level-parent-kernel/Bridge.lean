import Cuts
import Prices
namespace KernelBridge
open Cross Reach Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower
open Chan.Proofs.CanonicalTower

private theorem pairs (i : Nat) (cs : List Nat) : rowBlockPairs i cs = (i::cs).zip cs := by
  induction cs generalizing i with
  | nil => rfl
  | cons j js ih => simp [rowBlockPairs,ih]

private theorem stage_from (a : AltSeq Q) {cs : List Nat} {bs : List S}
    (non : cs ≠ []) (row : confirmedRow rule 0 a.items = cs)
    (blocks : (rowBlockPairs 0 cs).mapM
        (fun ij => BlockRule.coarsen a.items ij.1 ij.2 .firstSegment) = some bs) :
    next 0 (Stage.bottom a) = some (0::cs,⟨bs,0::cs⟩) ∧
    Good a.items.length (⟨bs,0::cs⟩ : Stage Q) := by
  cases cs with
  | nil => contradiction
  | cons j js =>
    have geo := confirmedWalk_geometry rule 0 a.items [] 0 (Nat.zero_le _)
    change confirmedWalk rule 0 a.items [] 0 = j::js at row
    rw [row] at geo
    obtain ⟨bb,eq,asc,gd,_⟩ := ascend_chain .firstSegment (good_bottom a) geo.1 geo.2
    rw [pairs] at blocks
    have he : bb=bs := Option.some.inj (eq.symm.trans blocks)
    subst bb
    have mp := bottom_map_raw a geo.2
    rw [mp] at asc gd
    constructor
    · have rb : confirmedRow rule 0 (Stage.bottom a).items=j::js := row
      simpa only [next,rb,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,mp] using asc
    · exact gd

/-- 无几何或分块前提：直接从审定的原始价格生成器到原生父阶段、价域和成员切点。 -/
theorem native_parents (k t : Nat) :
    ∃ (a : AltSeq Q) (bs : List S),
      alt? (tape k t) = some a ∧ confirmedRow rule 0 a.items = stops k t ∧
      next 0 (Stage.bottom a) = some (0::stops k t,⟨bs,0::stops k t⟩) ∧
      Good a.items.length (⟨bs,0::stops k t⟩ : Stage Q) ∧ Bands bs k t := by
  obtain ⟨a,ha,base⟩ := raw_base k t
  obtain ⟨bs,ti,co,hb⟩ := layout [] (groups k t) (groupsFit k t)
  simp only [List.nil_append,List.length_nil,cuts_formula,←base] at ti co
  have row := tiling_walk ti []
  change confirmedRow rule 0 a.items = stops k t at row
  have both := stage_from a (by simp [stops]) row co
  exact ⟨a,bs,ha,row,both.1,both.2,flds hb⟩

theorem two_levels {k t : Nat} (hk : 2 ≤ k) (ht : t ≤ 8) :
    ∃ (a : AltSeq Q) (s : Stage Q),
      alt? (tape k t) = some a ∧ next 0 (Stage.bottom a) = some (0::stops k t,s) ∧
      s.raw = 0::stops k t ∧ s.items.length = 2+k+t ∧
      confirmedRow rule 1 s.items = (if t=8 then [k+10] else []) ∧
      Good a.items.length s := by
  obtain ⟨a,bs,ha,_,hs,g,b⟩ := native_parents k t
  exact ⟨a,⟨bs,0::stops k t⟩,ha,hs,rfl,b.1,stair_confirmed hk ht b,g⟩

private theorem last_raw (k : Nat) :
    (0 :: stops k 8)[k+10]? = some (90+10*k) := by
  change (((0::[9,18]) ++ _) ++ _)[k+10]? = some _
  rw [List.getElem?_append_right (by simp)]
  simp
  omega

/-- 首发实际升层。局部成员 [0,k+10)，底层右开边界 90+10k。 -/
theorem issued (k : Nat) (hk : 2 ≤ k) :
    ∃ (a : AltSeq Q) (s g : Stage Q),
      alt? (tape k 8) = some a ∧ next 0 (Stage.bottom a) = some (0::stops k 8,s) ∧
      s.items.length=k+10 ∧ confirmedRow rule 1 s.items = [k+10] ∧
      next 1 s = some ([0,k+10],g) ∧ g.raw=[0,90+10*k] ∧ g.items.length=1 := by
  obtain ⟨a,s,ha,hs,raw,len,row,good⟩ := two_levels hk (Nat.le_refl 8)
  simp only [↓reduceIte] at row
  have geo := confirmedWalk_geometry rule 1 s.items [] 0 (Nat.zero_le _)
  change confirmedWalk rule 1 s.items [] 0=[k+10] at row
  rw [row] at geo
  obtain ⟨be,_,asc,_,bl⟩ := ascend_chain .firstSegment good geo.1 geo.2
  have mp : [0,k+10].map (fun i => s.raw[i]?.getD 0) = [0,90+10*k] := by
    change [s.raw[0]?.getD 0,s.raw[k+10]?.getD 0] = _
    rw [raw,last_raw]; rfl
  rw [mp] at asc
  refine ⟨a,s,⟨be,[0,90+10*k]⟩,ha,hs,by omega,row,?_,rfl,bl⟩
  have rb : confirmedRow rule 1 s.items = [k+10] := row
  simpa only [next,rb,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,mp] using asc

/-- 任意给定父片期限 M，给出原始正价证人：最终确发，首块超过 M。 -/
theorem beyond (M : Nat) :
    ∃ k, M < k+10 ∧ (∀ p ∈ quotes k 8, 0<p) ∧
      ∃ (a : AltSeq Q) (s g : Stage Q),
        alt? (tape k 8) = some a ∧ next 0 (Stage.bottom a) = some (0::stops k 8,s) ∧
        s.items.length=k+10 ∧ confirmedRow rule 1 s.items=[k+10] ∧
        next 1 s=some ([0,k+10],g) ∧ g.raw=[0,90+10*k] ∧ g.items.length=1 :=
  ⟨M+2,by omega,raw_positive _ _,issued _ (by omega)⟩

/-- 每个较短的实发父前缀都不可能曾经发过另一块。
    直接取已实现父流的前 n 项，连未列作单独案例的停拍处也涵盖。 -/
theorem short_silent {xs : List S} {j n : Nat} (row : confirmedRow rule 1 xs=[j]) (hn : n<j) :
    confirmedRow rule 1 (xs.take n) = [] := by
  have inc := confirmedRow_mono (Chan.Proofs.InterfaceLaws.carryNine_interfaceLaws _) carry_det
    1 (List.take_prefix n xs)
  change confirmedRow rule 1 (xs.take n) <+: confirmedRow rule 1 xs at inc
  rw [row] at inc
  cases eq : confirmedRow rule 1 (xs.take n) with
  | nil => rfl
  | cons a rest =>
    rw [eq] at inc
    have e := (List.cons_prefix_cons.mp inc).1
    obtain rfl := e
    have bound := (confirmedWalk_geometry rule 1 (xs.take n) [] 0 (Nat.zero_le _)).2
    change confirmedWalk rule 1 (xs.take n) [] 0 = a::rest at eq
    rw [eq] at bound
    have le := bound a (by simp)
    simp only [List.length_take] at le
    omega

theorem first_at (M : Nat) :
    let k := M+2
    ∃ (a : AltSeq Q) (s g : Stage Q),
      alt? (tape k 8) = some a ∧ next 0 (Stage.bottom a) = some (0::stops k 8,s) ∧
      (∀ n < k+10, confirmedRow rule 1 (s.items.take n)=[]) ∧
      confirmedRow rule 1 s.items=[k+10] ∧ next 1 s=some ([0,k+10],g) ∧
      s.items.length=k+10 ∧ M<s.items.length ∧ g.raw=[0,90+10*k] := by
  dsimp only
  obtain ⟨a,s,g,ha,h0,sz,row,h1,gr,_⟩ := issued (M+2) (by omega)
  exact ⟨a,s,g,ha,h0,fun _ hn => short_silent row hn,row,h1,sz,by omega,gr⟩

end KernelBridge

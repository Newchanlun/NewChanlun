module

public import ChanLab.Refuted.Signal.NT16Forward

/-! # 调用同一个来源时钟判据：215 笔验真、216 笔验伪
独审仅在 NT-17 报价带前补 72 个平价 40，再用末尾新高 41 区分「没有涨」与「对错了报价」。 -/

@[expose] public section

namespace ChanLabTools.NT16SourceClockCases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Limits
open Chan.Proofs.CanonicalTower ChanLab.Signal ChanLab.Tower
open ChanLab.Signal.NT17Reversal ChanLab.Signal.NT16Forward
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

def beforeClose : List ℚ := List.replicate 72 40 ++ (left ++ right)
def shifted := beforeClose ++ [32]
abbrev bs := extract shifted
def tw : LevelTower rule coarseDir bs :=
  ⟨⟨[⟨lowerCuts,by decide +kernel,by decide +kernel,by decide +kernel⟩,
     ⟨[0,71,141],by decide +kernel,by decide +kernel,by decide +kernel⟩],
    by decide +kernel⟩,by decide +kernel,by decide +kernel⟩
theorem actualShift : canonicalTower? rule coarseDir bs = some tw := by
  obtain ⟨w,hw,_,hc⟩ := canonicalTower?_isSome rule coarseDir carry_det carry_minThree bs
  have cuts : canonicalCuts rule coarseDir bs = cutRows := by decide +kernel
  have eq : w = tw := levelTower_eq_of_sameCuts (hc.trans cuts : w.cuts = tw.cuts)
  exact eq ▸ hw

abbrev bookS := Decomposition.ofTowerStage? tw 1 (certifyStage centerPolicy rule 1 0)
theorem bookOk : bookS.isSome := by decide +kernel
def acct := bookS.get bookOk
def l := acct.ledger.completed[0]'(by decide +kernel)
def r := acct.ledger.completed[1]'(by decide +kernel)
theorem turn71 : TurnAt bs 1 71 := by
  have read : decompAtDepth? centerPolicy rule coarseDir 1 0 bs = some acct := by
    unfold decompAtDepth?
    rw [actualShift]
    exact (Option.some_get bookOk).symm
  refine ⟨tw,0,acct,actualShift,read,(l,r),?_,?_,?_,?_,?_,?_,?_,?_,141,?_,by decide,by decide⟩ <;> decide +kernel


example : shifted = List.replicate 72 40 ++ history := by simp [shifted,beforeClose,history,List.append_assoc]

/-- b=71 两侧的来源区间、端点价和范围；不仅读索引相同与否。 -/
theorem sourceReads : shifted.length = 215 ∧ bs.items.length = 141 ∧
    bs.items[70]?.map spanRead = some (142,143,6,2,2,6) ∧
    bs.items[71]?.map spanRead = some (143,144,2,16,2,16) ∧
    shifted[71]? = some 40 ∧ shifted[143]? = some 2 ∧ shifted[144]? = some 16 := by decide +kernel

/-- 正控：同一个 iff 的充分方向在真实报价 143 取价 2、下一拍取价 16。 -/
theorem accepted215 : SourcedSafe shifted ⟨143, by decide +kernel⟩ := by
  apply (sourcedCriterion beforeClose 32 _).mpr
  refine ⟨⟨1,71,turn71,?_⟩,⟨⟨144,by decide +kernel⟩,by decide,?_⟩⟩
  · unfold AtQuote; decide +kernel
  · decide +kernel

/-- 215 笔时两种同号误读都失败：摆界 143 越过底摆末端；报价 71 已是全带最高价。 -/
example : ¬ Safe (fun x m i => ∃ n ≥ beforeClose.length+1, TurnAt (extract (prefixOf x n)) m i)
    (fun _ => True) shifted 143 := by
  intro h
  obtain ⟨⟨m,ht⟩,_⟩ := (twoClockCriterion beforeClose 32 ⟨143,by decide +kernel⟩ TurnAt).mp h
  have lim := interior ht
  change 143 < bs.items.length at lim
  rw [sourceReads.2.1] at lim
  omega

example : ¬ Safe (fun x m i => ∃ n ≥ beforeClose.length+1, TurnAt (extract (prefixOf x n)) m i)
    (fun _ => True) shifted 71 := by
  intro h
  obtain ⟨_,e,_,higher⟩ := (twoClockCriterion beforeClose 32 ⟨71,by decide +kernel⟩ TurnAt).mp h
  have cap : ∀ q ∈ shifted, q ≤ 40 := by decide +kernel
  change shifted[71] < shifted[e.val] at higher
  have val : shifted[71] = 40 := by decide +kernel
  rw [val] at higher
  exact (not_lt_of_ge (cap _ (List.getElem_mem _))) higher

abbrev next := shifted ++ [41]
abbrev t71 : Fin next.length := ⟨71, by decide +kernel⟩

theorem sameBase : extract next = bs := by decide +kernel

theorem laterHigher : SeenHigher next t71 :=
  ⟨⟨215, by decide +kernel⟩, by decide, by decide +kernel⟩

/-- 错用同号会放行：摆界 71 有转折，报价 71 之后也确有更高价。只在本例检验裸数值。 -/
example : Safe (fun x m i => ∃ n ≥ next.length, TurnAt (extract (prefixOf x n)) m i)
    (fun _ => True) next 71 := by
  intro x hc _
  refine ⟨1,⟨next.length,le_rfl,?_⟩,(forcedPrice next t71).mpr laterHigher x hc⟩
  rw [show prefixOf x next.length = next from hc,sameBase]
  exact turn71

/-- 负控：新高 41 已经发生，只有来源未对上；同一个 iff 的必要方向拒绝报价 71。 -/
theorem rejected216 : ¬ SourcedSafe next t71 := by
  intro safe
  obtain ⟨⟨_,b,_,pair⟩,_⟩ := (sourcedCriterion shifted 41 t71).mp safe
  rw [show extract (shifted ++ [41]) = bs from sameBase] at pair
  have absent : ∀ a ∈ bs.items, a.source.last ≠ 71 := by decide +kernel
  have hl := pair.2.1
  cases hp : bs.items[b-1]? with
  | none => simp [hp] at hl
  | some a =>
    simp [hp] at hl
    exact (absent a (List.mem_of_getElem? hp)) hl.1

end ChanLabTools.NT16SourceClockCases

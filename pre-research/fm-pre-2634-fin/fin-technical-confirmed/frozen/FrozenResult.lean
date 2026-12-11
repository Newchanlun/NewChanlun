module
public import Scope
public import Chan.Proofs.KlineBasics
public import Chan.Proofs.PenInvariantsBase
import Mathlib.Tactic
namespace FrozenReach
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase
open FinClockFrame
@[expose] public section

/-- 已确认极值的右邻来自已经观测到的更晚一拍。用原始来源，不用合并 K 线下标代替。 -/
theorem rightNeighbor {h : List ℚ} {a : LocalFractal ℚ} (ha : a ∈ pivots h) :
    a.extremeAt+1 < h.length := by
  let raw := h.map (fun x => (⟨x,x,le_rfl⟩ : Bar ℚ))
  let bs := klineNormalize ⟨.up⟩ raw
  obtain ⟨_,em,er⟩ := scanLocalFractals_bars_getElem? bs ha
  obtain ⟨_,hm⟩ := List.getElem?_eq_some_iff.mp em
  obtain ⟨ir,hr⟩ := List.getElem?_eq_some_iff.mp er
  have link : a.middle.source.last+1=a.right.source.first := by
    have e := List.isChain_iff_getElem.mp (klineNormalize_source_chain ⟨.up⟩ raw) a.center ir
    change bs[a.center].source.last+1=bs[a.first+2].source.first at e
    simpa only [hm,hr] using e
  obtain ⟨rlo,_,_,get,_⟩ := klineNormalize_lowAt ⟨.up⟩ raw _ (List.mem_of_getElem? er)
  have right := (List.getElem?_eq_some_iff.mp get).1
  change a.right.lowAt < raw.length at right
  rw [show raw.length=h.length by simp [raw]] at right
  cases k : a.kind with
  | top =>
    have mid := (klineNormalize_highAt ⟨.up⟩ raw _ (List.mem_of_getElem? em)).2.1
    simp only [LocalFractal.extremeAt,k]; omega
  | bottom =>
    have mid := (klineNormalize_lowAt ⟨.up⟩ raw _ (List.mem_of_getElem? em)).2.1
    simp only [LocalFractal.extremeAt,k]; omega

theorem confirmedLag {h : List ℚ} {f : DivFrame rule 0 h} (ok : frame? h=some f) :
    f.opened.getD 0+1<h.length := by
  unfold frame? at ok; dsimp only at ok
  split at ok
  · contradiction
  · rename_i j last
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp (List.mem_of_getLast? last)
    have hj := rightNeighbor ha
    rw [ea] at hj
    split at ok
    · contradiction
    · split at ok
      · contradiction
      · split at ok
        · split at ok
          · split at ok
            · cases Option.some.inj ok; exact hj
            · contradiction
          · contradiction
        · contradiction

theorem polylineVisible {ps : List ℚ} {n : Nat} (later : ps.length<n) :
    ∀ s ∈ ChanLab.Tower.segsOfPts ps, s.source.last+1<n := by
  intro s hs
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hs
  simp only [ChanLab.Tower.segsOfPts,List.length_map,List.length_zipIdx,List.length_zip,List.length_tail] at hk
  simp only [ChanLab.Tower.segsOfPts,List.getElem_map,List.getElem_zipIdx,Seg.ofBounds]
  omega

/-- 冻结构帧器返回的任何一张实账，在任意起点的同域过滤后至多一枢。 -/
theorem scopeAtMostOne {h : List ℚ} {f : DivFrame rule 0 h} (ok : frame? h=some f) (since : Nat) :
    (DivGeometry.sameScope f.stage since h.length).length≤1 := by
  have e := (stageOrigin ok).symm
  have lag := confirmedLag ok
  apply canonicalScope h.length since e
  apply polylineVisible
  simp only [List.length_take]; omega

theorem noWindow {h : List ℚ} {f : DivFrame rule 0 h} (ok : frame? h=some f)
    (since : Nat) (side : Dir) : DivGeometry.trendWindow? f since side=none := by
  have limit := scopeAtMostOne ok since
  have no : DivGeometry.trendSide side (DivGeometry.sameScope f.stage since h.length)=false := by
    unfold DivGeometry.trendSide; simp [show ¬2≤(DivGeometry.sameScope f.stage since h.length).length by omega]
  simp only [DivGeometry.trendWindow?,no]; rfl

/-- 不限价格、起点、方向、力度规格或比较模式；没有推迟到后续定价的可达窗口。 -/
theorem neverTrend (h : List ℚ) (since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    TrendDiv rule analysis 0 since h side spec mode=false := by
  unfold TrendDiv; change (frame? h).any _=false
  cases ok : frame? h with
  | none => rfl
  | some f => change (DivGeometry.trendWindow? f since side).any _=false; rw [noWindow ok]; rfl

/-- 同一个读器仍可报盘整背驰；一切在线真值都来自那一支。 -/
theorem onlineIsConsol (h : List ℚ) (since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    DivOnline rule analysis 0 since h side spec mode =
      ConsolDiv rule analysis 0 since h side spec mode := by
  simp [DivOnline,neverTrend]

end
end FrozenReach

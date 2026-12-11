module
public import Block
public import PriceBand
namespace FinTrend
open ChanLab.Fin.FiniteCallMarket Chan.Defs Chan.Defs.Alt Chan.Defs.Dynamics FinClockFrame
@[expose] public section

theorem tapeAt {m t : Time} {v : Leaf} {i : Nat} {y : ℚ} (he : (tape m t v)[i]? = some y) :
    ∃ w : Time, w.val=i ∧ w≤t ∧ tick m w v = y := by
  simp only [tape,List.getElem?_ofFn] at he
  split at he
  · rename_i h
    exact ⟨⟨i,by have := t.isLt; omega⟩,rfl,(show i≤t.val by omega),Option.some.inj he⟩
  · contradiction

theorem flatTape (m t : Time) (v : Leaf) : FlatAfter (tape m t v) (cut m v) (pay m v) := by
  intro i y hi he
  obtain ⟨w,rfl,_,rfl⟩ := tapeAt he
  exact afterCut _ _ _ hi

theorem crossingTape (m t : Time) (v : Leaf) {p : ℚ} (lo : 69329 ≤ p) (hi : p ≤ 76117) :
    CrossesBefore (tape m t v) (cut m v) p := by
  intro i a b hk ha hb
  obtain ⟨s,hs,_,rfl⟩ := tapeAt ha
  obtain ⟨u,hu,_,rfl⟩ := tapeAt hb
  have B := parityBand m s v (by omega)
  have C := parityBand m u v (by omega)
  by_cases h : i%2=0
  · exact ⟨(min_le_left ..).trans ((B.1 (by omega)).trans lo),(hi.trans (C.2 (by omega))).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans ((C.1 (by omega)).trans lo),(hi.trans (B.2 (by omega))).trans (le_max_left ..)⟩

/-- 同一条非退化公共带在所有期限、叶、正式已读中枢外缘内。
到期后价格列如继续取值只是现金；期前结论不需要这一延拓。 -/
theorem commonBand (m t : Time) (v : Leaf) {f : DivFrame rule 0 (tape m t v)}
    (hf : frame? (tape m t v) = some f) (z : Center ℚ) (hz : z ∈ f.stage.ledger.centers) :
    z.zZone.hull.lo ≤ 69329 ∧ 76117 ≤ z.zZone.hull.hi := by
  have c (p : ℚ) (a : 69329 ≤ p) (b : p ≤ 76117) :=
    centers_cross (spans_cross (flatTape m t v) (crossingTape m t v a b) hf) z hz
  exact ⟨(c _ le_rfl (by norm_num)).1,(c _ (by norm_num) le_rfl).2⟩

theorem noTrendWindow (m t : Time) (v : Leaf) {f : DivFrame rule 0 (tape m t v)}
    (hf : frame? (tape m t v) = some f) (since : Nat) (side : Dir) :
    DivGeometry.trendWindow? f since side = none :=
  noWindow (flatTape m t v) (crossingTape m t v (p:=72000) (by norm_num) (by norm_num)) hf since side

theorem marketNoTrend (m t : Time) (v : Leaf) (since : Nat) (side : Dir) (s : ForceSpec)
    (mode : ForceCompareMode) :
    TrendDiv rule analysis 0 since (tape m t v) side s mode = false :=
  noTrend (flatTape m t v) (crossingTape m t v (p:=72000) (by norm_num) (by norm_num)) since side s mode

theorem sameSource (m n t : Time) (v : Leaf) (since : Nat) (side : Dir) (a b : ForceSpec)
    (m₁ m₂ : ForceCompareMode) :
    TrendDiv rule analysis 0 since (tape m t v) side a m₁ = false ∧
    TrendDiv rule analysis 0 since (tape n t v) side b m₂ = false :=
  ⟨marketNoTrend .., marketNoTrend ..⟩
/-- 在线总谓词保留盘背支路。不能由趋势不可达推出所有正式确认皆假。 -/
theorem online_eq_consol (m t : Time) (v : Leaf) (since : Nat) (side : Dir)
    (s : ForceSpec) (mode : ForceCompareMode) :
    DivOnline rule analysis 0 since (tape m t v) side s mode =
    ConsolDiv rule analysis 0 since (tape m t v) side s mode := by
  simp only [DivOnline,marketNoTrend,Bool.false_or]
end
end FinTrend

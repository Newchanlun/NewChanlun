module
public import ClockFrame
public import Chan.Proofs.KlineBasics
public import Chan.Proofs.PenInvariantsBase
public import Chan.Proofs.FractalBasics
public import Chan.Proofs.CenterBasics
namespace FinTrend
open FinClockFrame Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Center
open Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase Chan.Proofs.FractalBasics Chan.Proofs.CenterBasics
@[expose] public section
def inside (p : ℚ) (b : Bar ℚ) := b.lo ≤ p ∧ p ≤ b.hi
def FlatAfter (h : List ℚ) (k : Nat) (x : ℚ) := ∀ i y, k ≤ i → h[i]? = some y → y=x
def CrossesBefore (h : List ℚ) (k : Nat) (p : ℚ) := ∀ i a b, i+1 < k → h[i]? = some a →
    h[i+1]? = some b → min a b ≤ p ∧ p ≤ max a b

/-- 常价尾不能为自己的首拍（或更晚）确认一个极值；用中根与右根的真实原拍核对。 -/
theorem pivot_before {h : List ℚ} {k : Nat} {x : ℚ} (flat : FlatAfter h k x)
    {f : LocalFractal ℚ} (hf : f ∈ pivots h) : f.extremeAt < k := by
  let raw := h.map (fun p => (⟨p,p,le_rfl⟩ : Bar ℚ))
  let bs := klineNormalize ⟨.up⟩ raw
  obtain ⟨_,em,er⟩ := scanLocalFractals_bars_getElem? bs hf
  obtain ⟨im,hmid⟩ := List.getElem?_eq_some_iff.mp em
  obtain ⟨ir,hright⟩ := List.getElem?_eq_some_iff.mp er
  have link : f.middle.source.last+1 = f.right.source.first := by
    have a := List.isChain_iff_getElem.mp (klineNormalize_source_chain ⟨.up⟩ raw) f.center ir
    change bs[f.center].source.last+1 = bs[f.first+2].source.first at a
    simpa only [hmid,hright] using a
  have get {i : Nat} {b : Bar ℚ} (e : raw[i]? = some b) (hi : k ≤ i) : b.lo=x ∧ b.hi=x := by
    change (h.map _)[i]? = some b at e
    rw [List.getElem?_map] at e
    obtain ⟨y,hy,hyb⟩ := Option.map_eq_some_iff.mp e
    subst b
    exact ⟨flat i y hi hy,flat i y hi hy⟩
  by_contra hneg
  have shape := fm31_classifyTriple_eq_some_iff_shape .. |>.mp f.shape
  cases kind : f.kind with
  | top =>
    have hstart : k ≤ f.middle.highAt := by simpa [LocalFractal.extremeAt,kind] using (Nat.le_of_not_gt hneg)
    obtain ⟨_,hb,mb,me,mv⟩ := klineNormalize_highAt ⟨.up⟩ raw _ (List.mem_of_getElem? em)
    obtain ⟨ha,_,rb,re,rv⟩ := klineNormalize_highAt ⟨.up⟩ raw _ (List.mem_of_getElem? er)
    have hm := (get me hstart).2; have hr := (get re (by omega)).2
    rw [kind] at shape
    have down : f.right.range.hi < f.middle.range.hi := shape.2.2
    linarith
  | bottom =>
    have hstart : k ≤ f.middle.lowAt := by simpa [LocalFractal.extremeAt,kind] using (Nat.le_of_not_gt hneg)
    obtain ⟨_,hb,mb,me,mv⟩ := klineNormalize_lowAt ⟨.up⟩ raw _ (List.mem_of_getElem? em)
    obtain ⟨ha,_,rb,re,rv⟩ := klineNormalize_lowAt ⟨.up⟩ raw _ (List.mem_of_getElem? er)
    have hm := (get me hstart).1; have hr := (get re (by omega)).1
    rw [kind] at shape
    have up : f.middle.range.lo < f.right.range.lo := shape.2.1
    linarith

theorem framePivot {h : List ℚ} {f : DivFrame rule 0 h} (ok : frame? h = some f) :
    ∃ a ∈ pivots h, f.opened = some a.extremeAt := by
  unfold frame? at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i j last
    have hj := List.mem_of_getLast? last
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp hj
    split at ok
    · contradiction
    · split at ok
      · contradiction
      · split at ok
        · split at ok
          · split at ok
            · cases Option.some.inj ok
              exact ⟨a,ha,congrArg some ea.symm⟩
            · contradiction
          · contradiction
        · contradiction

theorem frameSteps {h : List ℚ} {f : DivFrame rule 0 h} (ok : frame? h = some f) :
    f.stage.steps = ChanLab.Tower.segsOfPts (h.take (f.opened.getD 0 + 1)) := by
  have e := (stageOrigin ok).symm
  unfold stage? ChanLab.Signal.decompAtDepth0? at e
  dsimp only at e; split at e
  · contradiction
  · exact (congrArg Decomposition.steps (Option.some.inj e)).symm

end
end FinTrend

import GridConstruct.Realize

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Path Chan.Defs.Limits Chan.Defs.Order
open Chan.Proofs.InterfaceLaws ChanLab.Tower
open Scratch.WF1M9RevLive R2.CanonDeep R2.StreamDepth R2.GridRealization

namespace IndependentGrid2754

/-- 两档三笔：虽笔数大于档数，两个相同的 5 仍回到同一上档。
    由 fit 的接口和严格性推出具体整条带，不预设分配方法。 -/
theorem repeats : ∃ f : OrderEmb ℚ ℚ,
    ([5,2,5] : List ℚ).map f.apply = [3,5/2,3] := by
  obtain ⟨f,h⟩ := fit ([5,2,5] : List ℚ) 2 (by decide) (5/2) (1/2) (by norm_num)
  obtain ⟨i,hi⟩ := h 2 (by simp)
  obtain ⟨j,hj⟩ := h 5 (by simp)
  have lt : f.apply 2 < f.apply 5 := monoE f (by norm_num)
  rw [hi,hj] at lt
  refine ⟨f,?_⟩
  have ordQ : (i.val : ℚ) < (j.val : ℚ) := by linarith
  have ordN : i.val < j.val := by exact_mod_cast ordQ
  have i0 : i.val = 0 := by omega
  have j1 : j.val = 1 := by omega
  norm_num [hi,hj,i0,j1]

/-- 精确容量 G=83，恰好触及两层充分条件；读数和证书使用同一份 h。 -/
theorem twoAtThreshold (a δ : ℚ) (hd : 0 < δ) :
  ∃ h : History ℚ, h.length = 83 ∧ (∀ q ∈ h, ∃ i : Fin 83, q = a + δ*(i.val:ℚ)) ∧
  (closedTicks h).items.length = 81 ∧ reader.val.confirmedOn 1 h = [(0,81)] ∧
  ∃ s t : Stage ℚ, Through 1 (Stage.bottom (closedTicks h)) s ∧
    CertifiedAt s t (marks 1 81) (marks 1 9) ∧
    ∃ b : Finished s.items, b.first = 0 ∧ b.stop = 9 ∧
      s.raw[b.first]? = some 0 ∧ s.raw[b.stop]? = some 81 ∧ classifyTrend b = some .uptrend :=
  gridRealizes 1 83 a δ hd (by decide)

theorem actualTopUp (f : OrderEmb ℚ ℚ) (k : Nat) :
    (R2.BoundedStream.sm f (st (R2.UniversalStream.edge (k+1)) 1 (width k))).items.map trendOf =
    [some .uptrend] := by
  have one : (st (R2.UniversalStream.edge (k+1)) 1 (width k)).items =
      [seg (R2.UniversalStream.edge (k+1) 0) 0 (width k)] := by
    simp [st,items,vlist,List.ofFn_succ]
  unfold R2.BoundedStream.sm
  rw [one]
  simp only [List.map_cons,List.map_nil,R2.BoundedStream.trendSeg]
  rw [netSeg _ (R2.UniversalStream.strict (k+1) 1 0 (by decide)), R2.UniversalStream.alternatingKind]
  rfl

#print axioms actualTopUp
#print axioms repeats
#print axioms twoAtThreshold
end IndependentGrid2754

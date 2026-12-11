module
public import ClockFrame
public import MarketRows

namespace FinClockResult
open FinClockFrame FinClockMarket ChanLab.Fin.FiniteCallMarket
open Chan.Defs.Alt Chan.Defs.Dynamics Chan.Defs.Base
@[expose] public section

/-- 第5拍前缀：力度读数与创新高，另列完整盘背、在线及两种确认。 -/
def forcePair (h : List ℚ) :=
  (evalForce spec h .up .earlier,evalForce spec h .up .later,MakesNewExtreme h .up w.earlier w.later)
def label (h : List ℚ) (mode : ForceCompareMode) :=
  (TrendDiv rule analysis 0 0 h .up spec mode, ConsolDivEntry rule analysis 0 0 h .up spec mode,
   ConsolDivRepeat rule analysis 0 0 h .up spec mode, ConsolDiv rule analysis 0 0 h .up spec mode,
   DivOnline rule analysis 0 0 h .up spec mode)
def confirm (h tail : List ℚ) :=
  (DivConfirmed rule analysis 0 0 h tail .up spec .strict,DivTouchedCore rule analysis 0 0 h tail .up spec .strict)

theorem sameInputs :
    A.take 5 = L.take 5 ∧
    (∀ i j : Fin 6, A[i.val]! ≤ A[j.val]! ↔ L[i.val]! ≤ L[j.val]!) ∧
    (pivots (A.take 6)).map (fun p => (p.extremeAt,p.source.last)) =
      [(1,2),(2,3),(3,4),(4,5)] ∧
    (pivots (L.take 6)).map (fun p => (p.extremeAt,p.source.last)) =
      [(1,2),(2,3),(3,4),(4,5)] ∧
    diag (A.take 6) = some ⟨some 4,[0],[(0,4,65351,76520)],none,some (src w)⟩ ∧
    diag (L.take 6) = diag (A.take 6) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro i j; fin_cases i <;> fin_cases j <;> decide +kernel

-- 两张合约的已完成正式分解是同一个值，不仅是核同宽或坐标碰巧相同。
theorem sameStage : ((frame? (A.take 6)).map (·.stage)) = ((frame? (L.take 6)).map (·.stage)) := by
  have get (h : List ℚ) (hd : diag h = some ⟨some 4,[0],[(0,4,65351,76520)],none,some (src w)⟩) :
      (frame? h).map (·.stage) = stage? (h.take 5) := by
    cases e : frame? h with
    | none => simp [diag,e] at hd
    | some f =>
      have ho : f.opened = some 4 := by simpa [diag,e] using congrArg (fun x => x.bind FrameTrace.opened) hd
      simpa [e,ho] using stageOrigin e
  rw [get _ sameInputs.2.2.2.2.1,get _ (sameInputs.2.2.2.2.2.trans sameInputs.2.2.2.2.1)]
  exact congrArg stage? sameInputs.1

theorem strictSplit :
    forcePair (A.take 6) = (some 11271,some 11270,true) ∧
    forcePair (L.take 6) = (some 11271,some 11271,true) ∧
    label (A.take 6) .strict = (false,false,true,true,true) ∧
    label (L.take 6) .strict = (false,false,false,false,false) ∧
    (∀ k : Fin 6, DivOnline rule analysis 0 0 (A.take k) .up spec .strict = false) ∧
    label (L.take 6) .nonStrict = (false,false,true,true,true) := by decide +kernel

theorem confirmationSplit :
    confirm (A.take 6) [] = (false,false) ∧
    confirm (A.take 6) (A.drop 6) = (true,true) ∧
    confirm (L.take 6) (L.drop 6) = (false,false) ∧
    (65351:ℚ) ≤ A[6]! ∧ A[6]! ≤ 76520 ∧ 65351 ≤ L[6]! ∧ L[6]! ≤ 76520 := by decide +kernel

theorem sameSourceFlip (v : Leaf) (hv : seen 6 v = none) :
    let h := (short v).take 6
    let g := (long v).take 6
    (frame? h).map (·.stage) = (frame? g).map (·.stage) ∧
    ConsolDivRepeat rule analysis 0 0 h .up spec .strict = true ∧
    ConsolDivRepeat rule analysis 0 0 g .up spec .strict = false ∧
    ConsolDiv rule analysis 0 0 h .up spec .strict = true ∧
    ConsolDiv rule analysis 0 0 g .up spec .strict = false ∧
    DivConfirmed rule analysis 0 0 h ((short v).drop 6) .up spec .strict = true ∧
    DivConfirmed rule analysis 0 0 g ((long v).drop 6) .up spec .strict = false := by
  dsimp only
  obtain ⟨ha,hl,_⟩ := rowsOnAtom v hv
  rw [ha,hl]
  exact ⟨sameStage,by decide +kernel⟩

/-- 若在线端点和锚定账本已固定，正式确认对下一拍报价的精确阈值。
近月已越过上沿创新高，再落至核上沿或以下必未刷新极值；实际触核另需不低于核下沿。 -/
theorem nextQuote (x : ℚ) :
    confirm (A.take 6) [x] = (decide (x ≤ 76520),decide (65351 ≤ x ∧ x ≤ 76520)) ∧
    confirm (L.take 6) [x] = (false,false) := by
  have leanA : DivOnline rule analysis 0 0 (A.take 6) .up spec .strict = true := by decide +kernel
  have leanL : DivOnline rule analysis 0 0 (L.take 6) .up spec .strict = false := by decide +kernel
  have hb : DivGeometry.bounds? (A.take 6) spec.window.later = some (65453,76723) := by decide +kernel
  have hc : ((analysis 0 (A.take 6)).bind (fun f => (DivGeometry.sameScope f.stage 0
      (A.take 6).length).getLast?)).map (fun z => (z.core.lo,z.core.hi)) = some (65351,76520) := by decide +kernel
  cases he : analysis 0 (A.take 6) with
  | none => simp [he] at hc
  | some f =>
    cases hz : (DivGeometry.sameScope f.stage 0 (A.take 6).length).getLast? with
    | none => simp only [he,Option.bind_some,hz,Option.map_none,reduceCtorEq] at hc
    | some z =>
      simp only [he,Option.bind_some,hz,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hc
      unfold confirm DivConfirmed DivCrossedCore DivTouchedCore DivGeometry.confirmedBy
      simp only [leanA,leanL,Bool.true_and,Bool.false_and,he,hz,hb, Option.any_some, List.any_cons,
        List.any_nil, Bool.or_false, List.all_cons, List.all_nil,Bool.and_true,
        DivGeometry.touches,Chan.Defs.Signal.ahead,Chan.Defs.Signal.edge,DivGeometry.extremum,hc.1,hc.2]
      by_cases h : x ≤ 76520
      · have v : ¬ (76723:ℚ) < x := by linarith
        have u := not_lt.mpr h
        simp [h,u,v]
      · have u := lt_of_not_ge h
        simp [h,u]

end
end FinClockResult

module
public import RepeatFlip
public import Information
namespace FinClockResult
open FinClockFrame FinClockMarket FinClockInfo ChanLab.Fin.FiniteCallMarket
open Chan.Defs.Alt Chan.Defs.Dynamics
@[expose] public section
/-- 此处两种切点账都没有块尾；单枢来自尾部账本，不是已完成的高一级块。 -/
theorem blockClock :
    let xs := ChanLab.Tower.segsOfPts (A.take 5)
    ChanLab.Tower.walkRow rule 0 xs [] 0 = [] ∧ ChanLab.Tower.confirmedRow rule 0 xs = [] ∧
    ((frame? (A.take 6)).map (fun f => f.stage.ledger.completed.length)) = some 0 ∧
    ((frame? (L.take 6)).map (fun f => f.stage.ledger.completed.length)) = some 0 := by decide +kernel

def hasRepeat (h : List ℚ) := (frame? h).any fun f =>
  (DivGeometry.consolWindowPair f 0 .up).2.isSome

/-- 不靠事先指定一个尚未结束的窗：在更早前缀中，完整分解根本不给上涨再离窗。 -/
theorem firstAvailable :
    (∀ n : Fin 6, hasRepeat (A.take n) = false ∧ hasRepeat (L.take n) = false) ∧
    hasRepeat (A.take 6) = true ∧ hasRepeat (L.take 6) = true := by decide +kernel

/-- 观测当拍就可裁定在线差异，任意后继均不改变这项历史事实。 -/
theorem onlineAtFive (v : Leaf) (hv : seen 5 v = none) :
    label ((short v).take 6) .strict = (false,false,true,true,true) ∧
    label ((long v).take 6) .strict = (false,false,false,false,false) := by
  obtain ⟨ha,hl⟩ := observedFive v hv
  rw [ha,hl]
  exact ⟨strictSplit.2.2.1,strictSplit.2.2.2.1⟩

theorem allSuccessors (v : Leaf) (hv : seen 5 v = none) :
    seen 6 v = none ∨ ∃ z : Side, v = some (5,z) := by
  cases v with
  | none => exact Or.inl rfl
  | some b =>
    obtain ⟨i,z⟩ := b
    by_cases h : i.val < 6
    · have h₀ : ¬ i.val < 5 := by
        intro hi
        have q : seen 5 (some (i,z)) = some (i,z) := ite_eq_left hi
        rw [q] at hv
        contradiction
      have hi : i = (5:Pre) := Fin.ext (show i.val = 5 by omega)
      exact Or.inr ⟨z,by rw [hi]⟩
    · exact Or.inl (ite_eq_right h)

/-- 第5→6拍若离开主路径，三个吸收后继按实际定价盘分别结算确认。 -/
theorem afterExit (z : Side) :
    let v : Leaf := some (5,z)
    confirm ((short v).take 6) ((short v).drop 6) = (decide (z.val < 2),false) ∧
    confirm ((long v).take 6) ((long v).drop 6) = (false,false) := by
  dsimp only
  have e : seen 5 (some (5,z)) = none := by simp [seen]
  obtain ⟨ha,hl⟩ := observedFive _ e
  rw [ha,hl,(tails z).1,(tails z).2]
  obtain ⟨hs,hf⟩ := nextQuote (ClockSeam.cents (sideCall z))
  rw [hs,hf]
  fin_cases z <;> norm_num [ClockSeam.cents, sideCall,payoff,underlying,Fin.isValue,Matrix.cons_val]

/-- 决定树：在线一真一假。下一拍默认确认在高吸收叶失败；实际落核只在继续主路径时成立。 -/
theorem confirmationAtSix (v : Leaf) (hv : seen 5 v = none) :
    confirm ((short v).take 6) ((short v).drop 6) =
      (decide (v ≠ some (5,2)), (seen 6 v).isNone) ∧
    confirm ((long v).take 6) ((long v).drop 6) = (false,false) := by
  rcases allSuccessors _ hv with live | ⟨z,rfl⟩
  · obtain ⟨ha,hl,_⟩ := rowsOnAtom v live
    have ne : v ≠ some (5,2) := by rintro rfl; exact (by decide +kernel : seen 6 (some (5,2)) ≠ none) live
    simpa [live,ne,ha,hl] using (And.intro confirmationSplit.2.1 confirmationSplit.2.2.1)
  · have e := afterExit z
    fin_cases z <;> simpa [seen,Fin.isValue] using e

end
end FinClockResult

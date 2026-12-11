module

public import ChanLab.Proved.Signal.NT16Price.Read
import Mathlib.Tactic.IntervalCases

/-! # 两个首读时钟：74 笔首次读到指定报价，另带到 75 笔才首次读到任何正式三买。 -/

@[expose] public section
namespace ChanLab.Signal.NT16Price
open Chan.Defs Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Limits
open NT17Reversal (rule coarseDir)
open NT16Forward (Compatible SeenHigher extendWith extract)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- 保留所有已见报价；带结束后在 11.40 和 11.45 之间逐笔交替。 -/
def extend (ps : List ℚ) : InfPath ℚ :=
  extendWith ps (fun i => if i % 2 = 0 then 57/5 else 229/20)

abbrev bad := extend counter

theorem quoteClock :
    counter.length = 74 ∧ calibration.length = 74 ∧ counter.take 64 = calibration.take 64 ∧
    counter.drop 72 = [58/5,23/2] ∧ calibration.drop 72 = [58/5,13] ∧
    (∀ q ∈ counter, 0 < q) ∧ Compatible bad counter := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,NT16Forward.fullCylinder _ _⟩

private theorem tail {ps : List ℚ} {e : Nat} (h : ps.length ≤ e) :
    0 < extend ps e ∧ extend ps e < 23/2 ∧ extend ps e ≠ extend ps (e+1) := by
  have h' : ps.length ≤ e+1 := by omega
  simp only [extend,extendWith,List.getElem?_eq_none h,List.getElem?_eq_none h',Option.getD_none]
  rcases Nat.mod_two_eq_zero_or_one e with he|he <;> simp [he,Nat.add_mod] <;> decide +kernel

theorem strictlyBelowSamePoint {e : Nat} (he : 72 < e) :
    0 < bad e ∧ bad e < bad 72 ∧ bad e ≠ bad (e+1) := by
  by_cases at73 : e = 73
  · subst e; decide +kernel
  · obtain ⟨pos,lo,ne⟩ := tail (ps:=counter) (e:=e) (by rw [quoteClock.1]; omega)
    exact ⟨pos,lo.trans (by decide +kernel),ne⟩

/-- 已发出同一个 p 的报价前缀。给定路径族时，必须由调用者证明它接纳坏延拓。 -/
theorem admittedFailure (H : InfPath ℚ → Prop) (h : H bad) :
    FirstRead counter 72 ∧ ¬ (∀ x, Compatible x counter → H x → ∃ e > 72, x 72 < x e) := by
  refine ⟨firstRead74 _ (Or.inl rfl),?_⟩
  intro all
  obtain ⟨e,he,higher⟩ := all bad quoteClock.2.2.2.2.2.2 h
  exact (strictlyBelowSamePoint he).2.1.not_gt higher

/-- 在不限制相容后市时，复用 forcedPrice 把坏延拓还原为前缀价格读数；
校准带第 74 笔已经高于同一个点。 -/
theorem priceSplit :
    ¬ SeenHigher counter ⟨72,by decide +kernel⟩ ∧ SeenHigher calibration ⟨72,by decide +kernel⟩ := by
  constructor
  · intro seen
    have forced := (NT16Forward.forcedPrice _ _).2 seen
    exact (admittedFailure (fun _ => True) trivial).2 fun x hc _ => forced x hc
  · exact ⟨⟨73,by decide +kernel⟩,by decide,by decide +kernel⟩

/-- 只问任一正式三买是否出现：所有实际正层、起点零、切点 0…段数；
不按底段界或原报价筛选。 -/
def anyThird (ps : List ℚ) : Bool :=
  (canonicalTower? rule coarseDir (extract ps)).any fun w =>
    (List.range w.cuts.length).any fun k =>
      (book ps (k+1)).any fun d => (List.range (d.steps.length+1)).any (isThirdBuy d)

theorem firstAnywhere (n : Nat) (hn : n ≤ 75) :
    anyThird (shortBlock.take n) = decide (n = 75) := by
  interval_cases n <;> decide +kernel

theorem shortPoint :
    shortBlock.length = 75 ∧ (∀ q ∈ shortBlock, 0 < q) ∧
    hits shortBlock = [(1,8,67,72)] ∧ shortBlock.drop 72 = [58/5,57/5,23/2] ∧
    (book shortBlock 1).any (fun d => isThirdBuy d 8) = true ∧
    rule.confirmed 0 (extract shortBlock).items [54,45,36,27,18,9,0] 63 67 = false := by
  decide +kernel

theorem shortNoHigher {e : Nat} (he : 72 < e) :
    0 < extend shortBlock e ∧ extend shortBlock e < extend shortBlock 72 ∧
      extend shortBlock e ≠ extend shortBlock (e+1) := by
  by_cases before : e < 75
  · rcases (show e = 73 ∨ e = 74 by omega) with rfl|rfl <;> decide +kernel
  · obtain ⟨pos,lo,ne⟩ := tail (ps:=shortBlock) (e:=e) (by rw [shortPoint.1]; omega)
    exact ⟨pos,lo.trans (by decide +kernel),ne⟩

end ChanLab.Signal.NT16Price

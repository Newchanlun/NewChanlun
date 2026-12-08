module

public import ChanLab.Proved.Tower.Evaluator
public import Chan.Proofs.CanonicalTowerExistence

/-!
# 规范级别塔求值器的内核判例

本模块以 `decide +kernel` 验证 `canonicalCuts` 在四类具体折线上的求值结果：
1. 短折线（2 段）无一级块；
2. #2318 八段来回 `0,1` 折线在三条现行规则下的切点；
3. #2476 九段同核见证 `0,2,0,2,0,3,2,3,0,1` 在三条现行规则下的切点；
4. 13 段折线在默认九段规则下构成两层规范塔 `[[0, 3, 6, 9, 12], [0, 9]]`。
-/

namespace ChanLab.Tower

open Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower

@[expose] public section

/-- 2 段短折线 `0,1,0`。 -/
def short2Seq : AltSeq Nat :=
  ⟨prices [0, 1, 0], by decide +kernel⟩

/-- #2318 八段来回 `0,1` 折线。 -/
def osc8Seq : AltSeq Nat :=
  ⟨prices [0, 1, 0, 1, 0, 1, 0, 1, 0], by decide +kernel⟩

/-- #2476 九段同核见证 `0,2,0,2,0,3,2,3,0,1`。 -/
def witness2476Seq : AltSeq Nat :=
  ⟨prices [0, 2, 0, 2, 0, 3, 2, 3, 0, 1], by decide +kernel⟩

/-- 13 段两层规范塔折线 `2,4,3,6,5,6,3,4,3,10,9,10,7,8`。 -/
def twoLevel13Seq : AltSeq Nat :=
  ⟨prices [2, 4, 3, 6, 5, 6, 3, 4, 3, 10, 9, 10, 7, 8], by decide +kernel⟩

end

public section

/-- 判例 1：2 段短折线在默认九段规则下无一级块。 -/
theorem case_short2_carry :
    canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment short2Seq = [] := by
  decide +kernel

/-- 判例 2：2 段短折线在 0 级同级别规则下无一级块。 -/
theorem case_short2_same0 :
    canonicalCuts (sameLevelRule 0 (carryNineRule CarryNineParams.default))
      .firstSegment short2Seq = [] := by
  decide +kernel

/-- 判例 3：#2318 八段来回在默认九段规则下为零块（全留 8 段尾部）。 -/
theorem case_osc8_carry :
    canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment osc8Seq = [] := by
  decide +kernel

/-- 判例 4：#2318 八段来回在无上限规则下为零块（全留 8 段尾部）。 -/
theorem case_osc8_nocap :
    canonicalCuts noCapRule .firstSegment osc8Seq = [] := by
  decide +kernel

/-- 判例 5：#2318 八段来回在 0 级同级别规则下切出 3+3（留 2 段尾部）。 -/
theorem case_osc8_same0 :
    canonicalCuts (sameLevelRule 0 (carryNineRule CarryNineParams.default))
      .firstSegment osc8Seq = [[0, 3, 6]] := by
  decide +kernel

/-- 判例 6：#2476 九段同核见证在默认九段规则下整九段进位为单块 `[0, 9]`。 -/
theorem case_witness2476_carry :
    canonicalCuts (carryNineRule CarryNineParams.default)
      .firstSegment witness2476Seq = [[0, 9]] := by
  decide +kernel

/-- 判例 7：#2476 九段同核见证在无上限规则下为零块。 -/
theorem case_witness2476_nocap :
    canonicalCuts noCapRule .firstSegment witness2476Seq = [] := by
  decide +kernel

/-- 判例 8：#2476 九段同核见证在 0 级同级别规则下切出 `[0, 3, 6]`（第三组不成核）。 -/
theorem case_witness2476_same0 :
    canonicalCuts (sameLevelRule 0 (carryNineRule CarryNineParams.default))
      .firstSegment witness2476Seq = [[0, 3, 6]] := by
  decide +kernel

/-- 判例 9：13 段折线在默认九段规则下构成两层规范塔 `[[0, 3, 6, 9, 12], [0, 9]]`。 -/
theorem case_twoLevel_carry :
    canonicalCuts (carryNineRule CarryNineParams.default)
      .firstSegment twoLevel13Seq = [[0, 3, 6, 9, 12], [0, 9]] := by
  decide +kernel

end

end ChanLab.Tower

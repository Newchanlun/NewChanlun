/-! ## 第 7、8 项见证（追加，核验工位建议）：抹除不是声明式语义强制的 -/

private theorem sublist_11_0369 {α : Type _} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) :
    [a0, a3, a6, a9].Sublist [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] :=
  .cons_cons a0 (.cons a1 (.cons a2 (.cons_cons a3 (.cons a4 (.cons a5 (.cons_cons a6
    (.cons a7 (.cons a8 (.cons_cons a9 (.cons a10 .slnil))))))))))

private theorem sublist_of_len11_0369 {α : Type _} (xs : List α) (h : xs.length = 11) :
    [xs[0]'(by omega), xs[3]'(by omega), xs[6]'(by omega), xs[9]'(by omega)].Sublist xs := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ |
    ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact sublist_11_0369 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10

/-- 手给输入：28 根六价点价无包含列 `erasureFull28`（前 25 根是 `fm32_witness_dropLast_erased_all_rules` 的前缀）。
老笔规则下 `parsePens` 在整列上两种破平都输出空笔表（前缀已报出的笔全部撤销），而保留前缀三笔并续接到顶 `5` 的端点链
（中心 `1, 10, 19, 25`）仍满足 `ValidPenDecomp`：整列笔表被抹除是解析器的回溯取舍，不是声明式合法性所强制。 -/
theorem fm32_witness_erasure_not_forced_by_validPenDecomp :
    let bars := mkMergedPoints erasureFull28
    let fs := scanLocalFractals bars
    let keep := [fs[0]'(by decide), fs[3]'(by decide), fs[6]'(by decide), fs[9]'(by decide)]
    IsInclusionFree bars ∧
    keep.map LocalFractal.center = [1, 10, 19, 25] ∧
    ValidPenDecomp oldPenRule bars keep ∧
    (parsePens oldPenRule (mkMergedPoints erasurePref25) .preferEarlier).dropLast ≠ [] ∧
    parsePens oldPenRule bars .preferEarlier = [] ∧
    parsePens oldPenRule bars .preferLater = [] := by
  dsimp only
  have hfs : (scanLocalFractals (mkMergedPoints erasureFull28)).length = 11 := by decide +kernel
  have hsub := sublist_of_len11_0369 (scanLocalFractals (mkMergedPoints erasureFull28)) hfs
  refine ⟨by decide +kernel, by decide +kernel,
    ⟨hsub, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

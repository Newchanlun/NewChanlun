
-- 此文件接在 counterexamples.lean 后编译，复用其私有分解与中枢。
theorem verify_same_decomp_distinct_windows :
    let get := Chan.Defs.Dynamics.DivGeometry.trendWindowOfDecomp? b19Decomp b19Prev b19Curr
    let x := get ⟨7, 8, by decide⟩
    let y := get ⟨7, 9, by decide⟩
    x.isSome = true ∧ y.isSome = true ∧ x ≠ y := by decide +kernel

-- 序号无重复但不代表对象身份在延拓前后不变。按倒序读时，索引零换了对象。
theorem verify_address_not_stable_by_type :
    (Chan.Defs.Path.RevisionCount.measure ([10,20] : List Nat) [30]
      [0] (by decide) id (fun xs k => xs.reverse[k]?)).rewritten = 1 := by decide

-- 保持旧项不变、新增、改写、撤销各一项，只有后两项计数，取其最深层。
theorem verify_count_by_key :
    let readAt := fun (h : List Unit) (k : Nat) =>
      (if h.isEmpty then [some 10,none,some 20,some 99] else [some 10,some 42,some 30,none])[k]?.join
    Chan.Defs.Path.RevisionCount.measure [] [()] [0,1,2,3] (by decide) id readAt = ⟨2,some 3⟩ := by decide
example {P : Type u} [LinearOrder P] {r : BlockRule} {dir : CoarseDirPolicy}
    {base : AltSeq P} (t : LevelTower r dir base) : ¬ IsGlobalCanonical (fun _ _ => True) t :=
  fun h => h.2 t h.1 trivial

section
variable (p : GlobalPref)
#check_failure GlobalPrefLaws p
end

#check @Chan.Defs.Level.IsGlobalCanonical
#check @Chan.Defs.Path.RevisionCount
#check @Chan.Defs.Level.IsGlobalCanonicalBy
#check @Chan.Defs.Dynamics.DivGeometry.span?
#check @Chan.Defs.Alt.Span.last

module

public import Chan.Proofs.KlineBasicsSettled

@[expose] public section

namespace ChanTest.KlineBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path Chan.Proofs.KlineBasics

def fm30SettledLow : Bar (Fin 2) := ⟨0, 0, by decide⟩
def fm30SettledHigh : Bar (Fin 2) := ⟨1, 1, by decide⟩
def fm30SettledWide : Bar (Fin 2) := ⟨0, 1, by decide⟩
def fm30SettledPolicies : List InitIncludePolicy := [⟨.up⟩, ⟨.down⟩]

/-- 在 `[低,低,高,高]` 上，两种初始方向下按原始下标 1 读落定项末端值域：读到第 2 根无值，读到第 3 根与读完 4 根均为 `some (0,0)`。 -/
theorem fm30Settled_end_delay_witness :
    let h := [fm30SettledLow, fm30SettledLow, fm30SettledHigh, fm30SettledHigh]
    let i := 1
    i + 1 < h.length ∧
      fm30SettledPolicies.map (fun p =>
        (fm30SettledRangeAtEnd p (h.take (i + 0 + 1)) i,
         fm30SettledRangeAtEnd p (h.take (i + 1 + 1)) i,
         fm30SettledRangeAtEnd p h i)) =
       [(none, some (0, 0), some (0, 0)), (none, some (0, 0), some (0, 0))] := by
  decide +kernel

/-- 在 `[低,低,高,高]` 上，两种初始方向下读取落定列的输出下标 0：读到第 2 根无值，读到第 3、4 根得到同一个落定项。 -/
theorem fm30Settled_index_window_witness :
    let h := [fm30SettledLow, fm30SettledLow, fm30SettledHigh, fm30SettledHigh]
    let a : MergedBar (Fin 2) := ⟨fm30SettledLow, ⟨0, 1, by decide⟩, 0, 0⟩
    fm30SettledPolicies.map (fun p =>
      ((klineNormalize p (h.take 2)).dropLast[0]?,
       (klineNormalize p (h.take 3)).dropLast[0]?,
       (klineNormalize p h).dropLast[0]?)) =
      [(none, some a, some a), (none, some a, some a)] := by
  decide +kernel

/-- 从一根 `[0,1]` 起，向上策略追加 `[1,1]` 后唯一合并项的值域为 `[1,1]`；向下策略追加 `[0,0]` 后唯一合并项的值域为 `[0,0]`。两例的来源末端都从 0 变为 1。 -/
theorem fm30Settled_pending_rewrite_witness :
    ([(⟨.up⟩, fm30SettledHigh), (⟨.down⟩, fm30SettledLow)] : List (InitIncludePolicy × Bar (Fin 2))).map
      (fun (p, b) =>
        let key := fun (a : MergedBar (Fin 2)) => (a.range.lo, a.range.hi, a.source.last)
        ((klineNormalize p [fm30SettledWide]).map key, (klineNormalize p [fm30SettledWide, b]).map key)) =
      [([(0, 1, 0)], [(1, 1, 1)]), ([(0, 1, 0)], [(0, 0, 1)])] := by
  decide +kernel

def fm30SettledByOwner (p : InitIncludePolicy) (h : History (Bar (Fin 2))) (i : Nat) :
    Option (Fin 2 × Fin 2) :=
  (((klineNormalize p h).dropLast).find? fun a =>
    decide (a.source.first ≤ i ∧ i ≤ a.source.last)).map fun a => (a.range.lo, a.range.hi)

def fm30SettledByOutput (p : InitIncludePolicy) (h : History (Bar (Fin 2))) (j : Nat) :
    Option (Fin 2 × Fin 2) :=
  ((klineNormalize p h).dropLast[j]?).map fun a => (a.range.lo, a.range.hi)

/-- 按归属或输出下标读落定值域时，一步前缀都可能没有全历史中的值。 -/
theorem fm30Settled_other_index_one_counterexample :
    let h := [fm30SettledLow, fm30SettledLow, fm30SettledHigh]
    let i := 0
    i + 1 < h.length ∧
      fm30SettledPolicies.map (fun p =>
        let cut := h.take (i + 1 + 1)
        ((fm30SettledByOwner p cut i, fm30SettledByOwner p h i),
         (fm30SettledByOutput p cut i, fm30SettledByOutput p h i))) =
      [((none, some (0, 0)), (none, some (0, 0))),
       ((none, some (0, 0)), (none, some (0, 0)))] := by
  decide +kernel

end ChanTest.KlineBasicsWitnesses

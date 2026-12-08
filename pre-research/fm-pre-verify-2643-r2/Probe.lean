import Chan.Proofs.ProxyKernelMacd

open Chan.Proxy Chan.Proofs.ProxyKernel

private def p := MacdParams.firstValue 1 3 3 (by decide)
private def x : ℕ → ℚ
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | _ => 0

example : [0,1,2].map (fun t => (macdSeq p x t).hist) = [0,1,1] := by decide +kernel
example : (macdSeq p x 3).hist < 0 := by decide +kernel

-- 接平时，第 0 柱能通过，仍允许从第 1 柱开始。
example : IsMaximalMacdColorRun true true p x 0 2 := by
  refine ⟨by decide, ?_, ⟨0, by decide, by decide, ?_⟩, Or.inl rfl, ?_⟩
  · intro k _ hk
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl <;> change (0 : ℚ) ≤ _ <;> decide +kernel
  · decide +kernel
  · change ¬ (0 : ℚ) ≤ _
    decide +kernel

-- 分别删去左右一柱，窗口内部仍合格，但各有一个邻柱能延长。
example : ¬ IsMaximalMacdColorRun true true p x 0 1 := by
  intro h
  exact h.2.2.2.2 (by change (0 : ℚ) ≤ _; decide +kernel)
example : ¬ IsMaximalMacdColorRun true true p x 1 2 := by
  intro h
  rcases h.2.2.2.1 with hz | hleft
  · contradiction
  · exact hleft (by change (0 : ℚ) ≤ _; decide +kernel)

private def pf (fast : ℕ+) (h : fast < 5) : MacdParams :=
  ⟨fast, 5, 3, h, .priorState 0, .atZero 0, .atZero 0⟩
private def path (a b c : ℚ) : ℕ → ℚ
  | 0 => a
  | 1 => b
  | _ => c
example : macdSeedBoundary (pf 1 (by decide)) (path 3 2 99) 0 = 6 ∧
    macdSeedBoundary (pf 3 (by decide)) (path 3 2 99) 0 = 3 ∧
    macdSeedBoundary (pf 3 (by decide)) (path 3 100 (-40)) 0 = 3 := by decide +kernel
example : macdSeedBoundary p (path 0 2 99) 1 = 1 ∧
    macdSeedBoundary p (path 0 2 99) 2 = 1 ∧
    macdSeedBoundary p (path 0 2 (-7)) 2 = 1 ∧
    macdSeedBoundary p (path 0 4 99) 2 = 2 := by decide +kernel

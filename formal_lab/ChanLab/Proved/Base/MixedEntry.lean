module

public import ChanLab.Proved.Base.MixedEntry.Quiet
public import ChanLab.Proved.Base.MixedEntry.Separation

/-! 给定三档原始前史，检验是否能交给五态续读器；为五态与全域下界分别返回可回放的共同后缀。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual.MixedEntry
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Path

/-- 入口检查只运行一次。成功后，每个原始后缀的空位等于五态续读的输出。 -/
theorem streaming {p h q} (pass : admit p h = some q) (u : List RawBar) :
    emptyAt p .preferEarlier (h ++ u) = out (u.foldl next q) :=
  rightCode (admitOK pass) u

/-- 三档可取任意三个严格递增的真实报价；开放尾和正式笔规则沿用原生读数。 -/
theorem price_streaming {P : Type} [LinearOrder P] (f : OrderEmb (Fin 3) P)
    {p h q} (pass : admit p h = some q) (u : List RawBar) :
    emptyAt p .preferEarlier ((h ++ u).map (mapBarEmb f)) = out (u.foldl next q) := by
  rw [emptyAt_map, streaming pass]

/-- Sₘ 先报 m 根交替的点 2、1，再报 24 根交替的点 0、1。 -/
def seed (m : Nat) : List RawBar := Bank.alt 2 1 m ++ Bank.alt 0 1 24

theorem seed_reads (u : List RawBar) :
    observe (seed 10 ++ u) = out (u.foldl next .one) :=
  streaming (p := ⟨.up⟩) (h := seed 10) (by decide +kernel) u

/-- 从 S₁₀ 出发，所有可达前史按所有未来的原生答案恰分五类。 -/
theorem exactFive (x y : List RawBar) :
    RightEq (seed 10 ++ x) (seed 10 ++ y) ↔ x.foldl next .one = y.foldl next .one := by
  simp only [RightEq, List.append_assoc, seed_reads, List.foldl_append]
  exact futureEq _ _

def phaseProbe (q t : Q) : Option (List RawBar) :=
  [[], [point 0], [point 1], [⟨0,2,by decide⟩,point 0]].find? fun u =>
    out (u.foldl next q) != out (u.foldl next t)

/-- 返回实际原始后缀；即使该后缀为空，也与「没有分离串」区别。 -/
theorem phaseProbe_separates (q t : Q) (ne : q ≠ t) :
    ∃ u, phaseProbe q t = some u ∧
      observe ((seed 10 ++ representatives q) ++ u) ≠
      observe ((seed 10 ++ representatives t) ++ u) := by
  simp only [List.append_assoc, seed_reads, List.foldl_append, realized]
  cases q <;> cases t <;> first | contradiction | exact ⟨_, rfl, by decide⟩

/-- 135 个点棒代表来自科研冻件；另外一个代表含有真实的非点棒 [1,2]。 -/
def extra := seed 10 ++ [upperInterval]
abbrev Index := Option (Fin 135)
def rawPrefix : Index → List RawBar | none => extra | some i => Bank.prefixAt i
def future (h : List RawBar) (u : List RawBar) := observe (h ++ u)

/-- 独审发现的碰撞：旧查询树给两边同一叶号 116，点 1 令旧代表出现向上开放段。 -/
theorem collision :
    Bank.observe (future extra) Bank.tree = 116 ∧
    ([extra, Bank.prefixAt 116, extra ++ [point 1], Bank.prefixAt 116 ++ [point 1]].map
      (fun h => (rows ⟨.up⟩ .preferEarlier h).map (fun r => (r.a.dir, r.endedBy.isSome)))) =
      [[], [], [], [(.up,false)]] := by
  constructor
  · have code : future extra = fun u => out (u.foldl next .upper) := by
      funext u
      exact streaming (p := ⟨.up⟩) (h := extra) (by decide +kernel) u
    rw [code]; decide +kernel
  · decide +kernel

/-- 旧代表之间沿用原查询树；新代表落在叶号 116，用点 1 区分两者。 -/
def witness : Index → Index → Option (List RawBar)
  | some i, some j => Bank.witness i j
  | none, none => none
  | none, some i | some i, none =>
    if i = 116 then some [point 1]
    else Bank.firstDiff (future extra) (future (Bank.prefixAt i)) Bank.tree

set_option maxRecDepth 22000 in
theorem witness_separates (i j : Index) (ne : i ≠ j) :
    ∃ u, witness i j = some u ∧ future (rawPrefix i) u ≠ future (rawPrefix j) u := by
  have more (k : Fin 135) :
      ∃ u, witness none (some k) = some u ∧ future extra u ≠ future (Bank.prefixAt k) u := by
    by_cases h : k = 116
    · subst k; exact ⟨[point 1], rfl, by decide +kernel⟩
    · have diff : Bank.observe (future extra) Bank.tree ≠
          Bank.observe (future (Bank.prefixAt k)) Bank.tree := by
        rw [collision.1, show Bank.observe (future (Bank.prefixAt k)) Bank.tree = k.val from Bank.score k]
        exact fun eq => h (Fin.ext eq.symm)
      simpa only [witness, ite_eq_right h] using Bank.found _ _ _ diff
  cases i with
  | none =>
    cases j with
    | none => exact (ne rfl).elim
    | some k => exact more k
  | some k =>
    cases j with
    | none => obtain ⟨u, hit, sep⟩ := more k; exact ⟨u, hit, Ne.symm sep⟩
    | some l => exact Bank.witnesses k l (fun eq => ne (congrArg some eq))

/-- 初向上、取早、开放尾计行。任何对所有前史正确的确定机都至少有 136 个可达状态。 -/
theorem lower136 {S : Type} (initial : S) (step : S → RawBar → S) (read : S → Bool)
    (correct : ∀ h, observe h = read (h.foldl step initial)) :
    Function.Injective (fun i : Index => (rawPrefix i).foldl step initial) := by
  intro i j eq
  by_contra ne
  obtain ⟨u, _, sep⟩ := witness_separates i j ne
  exact sep (by simp only [future, correct, List.foldl_append, eq])

end ChanLab.Base.TernaryResidual.MixedEntry

module

public import Chan.Defs.Base.Fractal
public import Chan.Defs.Path.History
import Chan.Proofs.HistoryBasics
import Chan.Proofs.KlineBasics
import Chan.Proofs.PenInvariantsBase

namespace Chan.Proofs.FractalBasics

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path

variable {P : Type*} [LinearOrder P]

@[expose] public section

/-- 四种方向形状各自为两对相邻 K 线指定严格方向；每对的高、低端点沿该对指定的方向同时严格升或降，不另对首尾两根作比较。 -/
abbrev tripleShape (a b c : Bar P) : TripleKind → Prop
  | .rising => a.strictUp b ∧ b.strictUp c
  | .falling => a.strictDown b ∧ b.strictDown c
  | .top => a.strictUp b ∧ b.strictDown c
  | .bottom => a.strictDown b ∧ b.strictUp c

/-- 扫描任意合并 K 线列表，返回中心合并下标为 `i` 的首个局部分型，无匹配则返回 `none`。 -/
def fm31MergedCenterAt (h : History (MergedBar P)) (i : Nat) : Option (LocalFractal P) :=
  (scanLocalFractals h).find? fun f => f.center == i

/-- 对输入的合并 K 线列表，若 `fm31MergedCenterAt h i` 找到中心合并下标为 `i` 的局部分型则返回 `true`，否则返回 `false`。 -/
def fm31MergedHasCenterAt (h : History (MergedBar P)) (i : Nat) : Bool :=
  (fm31MergedCenterAt h i).isSome

/-- 返回 `fm31MergedCenterAt h i` 在合并 K 线列表的扫描结果中找到的首个匹配分型的种类，无匹配则返回 `none`。 -/
def fm31MergedKindAt (h : History (MergedBar P)) (i : Nat) : Option FractalKind :=
  (fm31MergedCenterAt h i).map LocalFractal.kind

/-- 返回 `fm31MergedCenterAt h i` 在合并 K 线列表的扫描结果中找到的首个匹配分型的极值价格，不读取极值下标；无匹配则返回 `none`。 -/
def fm31MergedExtremeAt (h : History (MergedBar P)) (i : Nat) : Option P :=
  (fm31MergedCenterAt h i).map LocalFractal.extreme

/-- 扫描任意合并 K 线列表，统计中心合并下标不大于 `i` 的局部分型个数，无匹配则返回 `0`。 -/
def fm31MergedCountUpTo (h : History (MergedBar P)) (i : Nat) : Nat :=
  ((scanLocalFractals h).filter fun f => decide (f.center ≤ i)).length

/-- 按初始包含策略 `p` 归并原始 K 线历史并扫描，不去掉归并末项；返回中心合并项的原始来源末端为 `i` 的首个局部分型，无匹配则返回 `none`。 -/
def fm31RawSettledCenterAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option (LocalFractal P) :=
  (scanLocalFractals (klineNormalize p h)).find? fun f => f.middle.source.last == i

/-- 若 `fm31RawSettledCenterAtEnd p h i` 在原始 K 线历史归并后的扫描中找到中心合并项的原始来源末端为 `i` 的局部分型，则返回 `true`，
否则返回 `false`。 -/
def fm31RawSettledHasCenterAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) : Bool :=
  (fm31RawSettledCenterAtEnd p h i).isSome

/-- 返回 `fm31RawSettledCenterAtEnd p h i` 在原始 K 线历史归并后的扫描中按中心合并项的原始来源末端 `i` 找到的首个匹配分型的种类，
无匹配则返回 `none`。 -/
def fm31RawSettledKindAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option FractalKind :=
  (fm31RawSettledCenterAtEnd p h i).map LocalFractal.kind

/-- 返回 `fm31RawSettledCenterAtEnd p h i` 在原始 K 线历史归并后的扫描中按中心合并项的原始来源末端 `i` 找到的首个匹配分型的极值价格，
无匹配则返回 `none`。 -/
def fm31RawSettledExtremeAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option P :=
  (fm31RawSettledCenterAtEnd p h i).map LocalFractal.extreme

/-- 扫描任意合并 K 线列表，按从零起算的分型输出序号 `j` 读取整个局部分型，序号越界则返回 `none`。 -/
def fm31MergedOutputAt (h : History (MergedBar P)) (j : Nat) : Option (LocalFractal P) :=
  (scanLocalFractals h)[j]?

/-- 按初始包含策略 `p` 归并原始 K 线历史并扫描，不去掉归并末项；按从零起算的分型输出序号 `j` 读取整个局部分型，序号越界则返回 `none`。 -/
def fm31RawOutputAt (p : InitIncludePolicy) (h : History (Bar P)) (j : Nat) :
    Option (LocalFractal P) :=
  fm31MergedOutputAt (klineNormalize p h) j

/-- 按初始包含策略 `p` 归并原始 K 线历史并扫描，不去掉归并末项；统计中心合并项的原始来源末端不大于 `i` 的局部分型个数，无匹配则返回 `0`。 -/
def fm31RawSettledCountUpToEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) : Nat :=
  ((scanLocalFractals (klineNormalize p h)).filter fun f =>
    decide (f.middle.source.last ≤ i)).length

/-- 按初始包含策略 `p` 归并原始 K 线历史，去掉归并结果的末项再扫描；返回右根合并项的原始来源末端为 `i` 的首个局部分型，无匹配则返回 `none`。 -/
def fm31RawSettledFractalAtRightEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option (LocalFractal P) :=
  (scanLocalFractals (klineNormalize p h).dropLast).find? fun f => f.right.source.last == i

end

private theorem strictUp_not_strictDown {a b : Bar P} (h : a.strictUp b) : ¬ a.strictDown b :=
  fun hd => lt_asymm h.1 hd.1

private theorem scanFractalsFrom_append_tail_ge (i : Nat) (xs ys : List (MergedBar P)) :
    ∃ tail : List (LocalFractal P),
      scanFractalsFrom i (xs ++ ys) = scanFractalsFrom i xs ++ tail ∧
      ∀ f ∈ tail, i + xs.length ≤ f.first + 2 := by
  match xs with
  | [] =>
    refine ⟨scanFractalsFrom i ys, by simp [scanFractalsFrom], fun f hf => ?_⟩
    have hge : i ≤ f.first := (Chan.Proofs.PenInvariantsBase.scanFractalsFrom_spec i _).2 f hf |>.1
    simp only [List.length_nil]; omega
  | [a] =>
    refine ⟨scanFractalsFrom i (a :: ys), by simp [scanFractalsFrom], fun f hf => ?_⟩
    have hge : i ≤ f.first := (Chan.Proofs.PenInvariantsBase.scanFractalsFrom_spec i _).2 f hf |>.1
    simp only [List.length_singleton]; omega
  | [a, b] =>
    refine ⟨scanFractalsFrom i (a :: b :: ys), by simp [scanFractalsFrom], fun f hf => ?_⟩
    have hge : i ≤ f.first := (Chan.Proofs.PenInvariantsBase.scanFractalsFrom_spec i _).2 f hf |>.1
    simp only [List.length_cons, List.length_nil]; omega
  | a :: b :: c :: rest =>
    obtain ⟨tail, htail_eq, htail_ge⟩ := scanFractalsFrom_append_tail_ge (i + 1) (b :: c :: rest) ys
    simp only [List.cons_append] at htail_eq
    refine ⟨tail, ?_, ?_⟩
    · simp only [List.cons_append, scanFractalsFrom]
      split
      · simp only [htail_eq, List.cons_append]
      · simp only [htail_eq, List.cons_append]
      · exact htail_eq
    · intro f hf
      have hge := htail_ge f hf
      simp only [List.length_cons] at hge ⊢
      omega
termination_by xs.length

private theorem scanLocalFractals_append_tail_ge (xs ys : History (MergedBar P)) :
    ∃ tail : List (LocalFractal P),
      scanLocalFractals (xs ++ ys) = scanLocalFractals xs ++ tail ∧
      ∀ f ∈ tail, xs.length ≤ f.first + 2 := by
  simpa [scanLocalFractals] using scanFractalsFrom_append_tail_ge 0 xs ys

private theorem klineNormalize_dropLast_snoc_cases (p : InitIncludePolicy) (xs : History (Bar P))
    (b : Bar P) :
    (klineNormalize p (xs ++ [b])).dropLast = (klineNormalize p xs).dropLast ∨
      ∃ a, (klineNormalize p xs).getLast? = some a ∧
        a.source.last + 1 = xs.length ∧
        (klineNormalize p (xs ++ [b])).dropLast = (klineNormalize p xs).dropLast ++ [a] := by
  open Chan.Proofs.KlineBasics in
  cases xs with
  | nil =>
    left
    rfl
  | cons x rest =>
    set L := klineNormalize p (x :: rest)
    have hL_ne : L ≠ [] := fun hnil => by
      have := (klineNormalize_eq_nil_iff p (x :: rest)).mp hnil
      cases this
    obtain ⟨a, ha⟩ : ∃ a, L.getLast? = some a := Option.ne_none_iff_exists'.mp (by
      simpa [List.getLast?_eq_none_iff] using hL_ne)
    have hL_eq : L = L.dropLast ++ [a] := by
      have hlast : L.getLast hL_ne = a := by
        rw [List.getLast?_eq_some_getLast hL_ne] at ha
        exact Option.some.inj ha
      rw [← hlast]
      exact (List.dropLast_append_getLast hL_ne).symm
    by_cases hinc : hasInclusion a.range b
    · left
      have hsnoc := klineNormalize_snoc_of_inclusion p (x :: rest) b a ha hinc
      rw [hsnoc]
      simp [L]
    · right
      have hsnoc := klineNormalize_snoc_of_not_inclusion p (x :: rest) b a ha hinc
      have hsrc := klineNormalize_getLast_source p (x :: rest) a ha
      refine ⟨a, ha, hsrc, ?_⟩
      rw [hsnoc, List.dropLast_concat]
      exact hL_eq

private theorem klineNormalize_dropLast_append_tail_ge (p : InitIncludePolicy)
    (xs ys : History (Bar P)) :
    ∃ tail : List (MergedBar P),
      (klineNormalize p (xs ++ ys)).dropLast = (klineNormalize p xs).dropLast ++ tail ∧
      ∀ m ∈ tail, xs.length ≤ m.source.last + 1 := by
  induction ys generalizing xs with
  | nil =>
    exact ⟨[], by simp, fun m hm => by cases hm⟩
  | cons b bs ih =>
    have happ : xs ++ b :: bs = (xs ++ [b]) ++ bs := by simp [List.append_assoc]
    rw [happ]
    obtain ⟨tail, htail_eq, htail_ge⟩ := ih (xs ++ [b])
    rcases klineNormalize_dropLast_snoc_cases p xs b with hsame | ⟨a, _, ha_last, hpush⟩
    · refine ⟨tail, ?_, ?_⟩
      · rw [htail_eq, hsame]
      · intro m hm
        have hge := htail_ge m hm
        simp only [List.length_append, List.length_singleton] at hge
        omega
    · refine ⟨a :: tail, ?_, ?_⟩
      · rw [htail_eq, hpush, List.append_assoc]
        rfl
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · omega
        · have hge := htail_ge m hm'
          simp only [List.length_append, List.length_singleton] at hge
          omega

private theorem classifyTriple_congr_right {a b c c' : Bar P}
    (hu : b.strictUp c ↔ b.strictUp c') (hd : b.strictDown c ↔ b.strictDown c') :
    classifyTriple a b c = classifyTriple a b c' := by
  unfold classifyTriple
  simp only [hu, hd]

private theorem scanFractalsFrom_append_last_forall₂ (idx : Nat) (pref : List (MergedBar P))
    (a a' : MergedBar P)
    (hdir : ∀ prev, pref.getLast? = some prev →
      (prev.range.strictUp a.range ↔ prev.range.strictUp a'.range) ∧
      (prev.range.strictDown a.range ↔ prev.range.strictDown a'.range)) :
    List.Forall₂ (fun f₁ f₂ => f₁.middle = f₂.middle ∧ f₁.kind = f₂.kind)
      (scanFractalsFrom idx (pref ++ [a]))
      (scanFractalsFrom idx (pref ++ [a'])) := by
  match pref with
  | [] =>
    simp [scanFractalsFrom]
  | [x] =>
    simp [scanFractalsFrom]
  | [x, y] =>
    obtain ⟨hu, hd⟩ := hdir y rfl
    have hcls : classifyTriple x.range y.range a.range = classifyTriple x.range y.range a'.range :=
      classifyTriple_congr_right hu hd
    simp only [List.cons_append, List.nil_append, scanFractalsFrom]
    split <;> split
    all_goals try exact List.Forall₂.cons ⟨rfl, rfl⟩ List.Forall₂.nil
    all_goals try exact List.Forall₂.nil
    all_goals exfalso; simp_all
  | x :: y :: z :: rest =>
    have hdir' : ∀ prev, (y :: z :: rest).getLast? = some prev →
        (prev.range.strictUp a.range ↔ prev.range.strictUp a'.range) ∧
        (prev.range.strictDown a.range ↔ prev.range.strictDown a'.range) := fun prev hp =>
      hdir prev (by simpa using hp)
    have ih := scanFractalsFrom_append_last_forall₂ (idx + 1) (y :: z :: rest) a a' hdir'
    simp only [List.cons_append] at ih
    simp only [List.cons_append, scanFractalsFrom]
    split
    · exact List.Forall₂.cons ⟨rfl, rfl⟩ ih
    · exact List.Forall₂.cons ⟨rfl, rfl⟩ ih
    · exact ih
termination_by pref.length

private theorem klineNormalize_snoc_inclusion_preserves_dir (p : InitIncludePolicy)
    (xs : History (Bar P)) (b : Bar P) (a : MergedBar P)
    (ha : (klineNormalize p xs).getLast? = some a) :
    let a1 := mergePair (Chan.Proofs.KlineBasics.lastDir p (klineNormalize p xs)) a
      (MergedBar.singleton b xs.length)
    ∀ prev, (klineNormalize p xs).dropLast.getLast? = some prev →
      (prev.range.strictUp a.range ↔ prev.range.strictUp a1.range) ∧
      (prev.range.strictDown a.range ↔ prev.range.strictDown a1.range) := by
  intro a1 prev hprev
  set L := klineNormalize p xs
  have hL_ne : L ≠ [] := by
    intro hnil
    rw [hnil] at ha
    cases ha
  have hL_eq : L = L.dropLast ++ [a] := by
    have hlast : L.getLast hL_ne = a := by
      rw [List.getLast?_eq_some_getLast hL_ne] at ha
      exact Option.some.inj ha
    rw [← hlast]
    exact (List.dropLast_append_getLast hL_ne).symm
  have hdL_ne : L.dropLast ≠ [] := by
    intro hnil
    rw [hnil] at hprev
    cases hprev
  set pref0 := L.dropLast.dropLast
  have hdL_eq : L.dropLast = pref0 ++ [prev] := by
    have hlast : L.dropLast.getLast hdL_ne = prev := by
      rw [List.getLast?_eq_some_getLast hdL_ne] at hprev
      exact Option.some.inj hprev
    rw [← hlast]
    exact (List.dropLast_append_getLast hdL_ne).symm
  have hL_two : L = pref0 ++ [prev, a] := by
    calc
      L = L.dropLast ++ [a] := hL_eq
      _ = (pref0 ++ [prev]) ++ [a] := by rw [hdL_eq]
      _ = pref0 ++ [prev, a] := by simp [List.append_assoc]
  have hL_rev : L.reverse = a :: prev :: pref0.reverse := by
    rw [hL_two, List.reverse_append]
    rfl
  have hldir : Chan.Proofs.KlineBasics.lastDir p L =
      if prev.range.hi < a.range.hi then .up else .down := by
    simp only [Chan.Proofs.KlineBasics.lastDir, hL_rev]
  have hadj : prev.range.strictUp a.range ∨ prev.range.strictDown a.range := by
    have hchain := Chan.Proofs.KlineBasics.klineNormalize_adjacent_strict p xs
    change L.IsChain _ at hchain
    rw [hL_two] at hchain
    have htail : [prev, a].IsChain (fun u v => u.range.strictUp v.range ∨ u.range.strictDown v.range) :=
      (List.isChain_append.mp hchain).2.1
    exact (List.isChain_cons_cons.mp htail).1
  rcases hadj with hup | hdn
  · have hdir_up : Chan.Proofs.KlineBasics.lastDir p L = .up := by
      simp only [hldir, hup.2, ↓reduceIte]
    have hup1 : prev.range.strictUp a1.range := by
      have ha1 : a1 = mergePair .up a (MergedBar.singleton b xs.length) := by
        simp only [a1, L] at *
        rw [hdir_up]
      rw [ha1]
      exact ⟨lt_of_lt_of_le hup.1 (le_max_left _ _), lt_of_lt_of_le hup.2 (le_max_left _ _)⟩
    exact ⟨⟨fun _ => hup1, fun _ => hup⟩,
      ⟨fun hd => False.elim (strictUp_not_strictDown hup hd),
       fun hd => False.elim (strictUp_not_strictDown hup1 hd)⟩⟩
  · have hnhi : ¬ prev.range.hi < a.range.hi := not_lt_of_gt hdn.2
    have hdir_dn : Chan.Proofs.KlineBasics.lastDir p L = .down := by
      simp only [hldir, hnhi, ↓reduceIte]
    have hdn1 : prev.range.strictDown a1.range := by
      have ha1 : a1 = mergePair .down a (MergedBar.singleton b xs.length) := by
        simp only [a1, L] at *
        rw [hdir_dn]
      rw [ha1]
      exact ⟨lt_of_le_of_lt (min_le_left _ _) hdn.1, lt_of_le_of_lt (min_le_left _ _) hdn.2⟩
    exact ⟨⟨fun hu => False.elim (strictUp_not_strictDown hu hdn),
            fun hu => False.elim (strictUp_not_strictDown hu hdn1)⟩,
      ⟨fun _ => hdn1, fun _ => hdn⟩⟩

private theorem klineNormalize_append_last_decomp (p : InitIncludePolicy)
    (xs ys : History (Bar P)) (hxs : xs ≠ []) :
    ∃ a a' : MergedBar P, ∃ rest : List (MergedBar P),
      klineNormalize p xs = (klineNormalize p xs).dropLast ++ [a] ∧
      klineNormalize p (xs ++ ys) = (klineNormalize p xs).dropLast ++ a' :: rest ∧
      xs.length ≤ a'.source.last + 1 ∧
      (∀ m ∈ rest, xs.length ≤ m.source.last + 1) ∧
      (∀ prev, (klineNormalize p xs).dropLast.getLast? = some prev →
        (prev.range.strictUp a.range ↔ prev.range.strictUp a'.range) ∧
        (prev.range.strictDown a.range ↔ prev.range.strictDown a'.range)) := by
  open Chan.Proofs.KlineBasics in
  induction ys generalizing xs with
  | nil =>
    set L := klineNormalize p xs
    have hL_ne : L ≠ [] := fun hnil => hxs ((klineNormalize_eq_nil_iff p xs).mp hnil)
    obtain ⟨a, ha⟩ : ∃ a, L.getLast? = some a := Option.ne_none_iff_exists'.mp (by
      simpa [List.getLast?_eq_none_iff] using hL_ne)
    have hL_eq : L = L.dropLast ++ [a] := by
      have hlast : L.getLast hL_ne = a := by
        rw [List.getLast?_eq_some_getLast hL_ne] at ha
        exact Option.some.inj ha
      rw [← hlast]
      exact (List.dropLast_append_getLast hL_ne).symm
    have hsrc := klineNormalize_getLast_source p xs a ha
    refine ⟨a, a, [], hL_eq, (by simpa using hL_eq), (by omega), (fun m hm => by cases hm),
      fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  | cons b bs ih =>
    set L := klineNormalize p xs
    have hL_ne : L ≠ [] := fun hnil => hxs ((klineNormalize_eq_nil_iff p xs).mp hnil)
    obtain ⟨a, ha⟩ : ∃ a, L.getLast? = some a := Option.ne_none_iff_exists'.mp (by
      simpa [List.getLast?_eq_none_iff] using hL_ne)
    have hL_eq : L = L.dropLast ++ [a] := by
      have hlast : L.getLast hL_ne = a := by
        rw [List.getLast?_eq_some_getLast hL_ne] at ha
        exact Option.some.inj ha
      rw [← hlast]
      exact (List.dropLast_append_getLast hL_ne).symm
    have hsrc := klineNormalize_getLast_source p xs a ha
    have happ : xs ++ b :: bs = (xs ++ [b]) ++ bs := by simp [List.append_assoc]
    have hxsb_ne : xs ++ [b] ≠ [] := by simp
    obtain ⟨a1, a', rest', hL1_eq, hL2_eq, ha'_ge, hrest'_ge, hdir'⟩ := ih (xs ++ [b]) hxsb_ne
    by_cases hinc : hasInclusion a.range b
    · have hsnoc := klineNormalize_snoc_of_inclusion p xs b a ha hinc
      have hd_eq : (klineNormalize p (xs ++ [b])).dropLast = L.dropLast := by
        rw [hsnoc]; simp [L]
      have ha1_eq : a1 = mergePair (lastDir p L) a (MergedBar.singleton b xs.length) := by
        have hboth : L.dropLast ++ [a1] = L.dropLast ++
            [mergePair (lastDir p L) a (MergedBar.singleton b xs.length)] := by
          calc
            L.dropLast ++ [a1] = (klineNormalize p (xs ++ [b])).dropLast ++ [a1] := by rw [hd_eq]
            _ = klineNormalize p (xs ++ [b]) := hL1_eq.symm
            _ = L.dropLast ++ [mergePair (lastDir p L) a (MergedBar.singleton b xs.length)] := hsnoc
        exact List.singleton_inj.mp (List.append_cancel_left hboth)
      have hdir1 := klineNormalize_snoc_inclusion_preserves_dir p xs b a ha
      refine ⟨a, a', rest', hL_eq, ?_, ?_, ?_, ?_⟩
      · rw [happ, hL2_eq, hd_eq]
      · simp only [List.length_append, List.length_singleton] at ha'_ge
        omega
      · intro m hm
        have hge := hrest'_ge m hm
        simp only [List.length_append, List.length_singleton] at hge
        omega
      · intro prev hprev
        have h1 := hdir1 prev hprev
        have h2 := hdir' prev (by rw [hd_eq]; exact hprev)
        rw [ha1_eq] at h2
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · have hsnoc := klineNormalize_snoc_of_not_inclusion p xs b a ha hinc
      have hd_eq : (klineNormalize p (xs ++ [b])).dropLast = L.dropLast ++ [a] := by
        rw [hsnoc, List.dropLast_concat]
        exact hL_eq
      refine ⟨a, a, a' :: rest', hL_eq, ?_, by omega, ?_, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
      · rw [happ, hL2_eq, hd_eq, List.append_assoc]
        rfl
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · simp only [List.length_append, List.length_singleton] at ha'_ge
          omega
        · have hge := hrest'_ge m hm'
          simp only [List.length_append, List.length_singleton] at hge
          omega

private theorem raw_settled_scan_core_eq (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat)
    (hi : i + 1 < h.length) :
    ∃ s2 fTail : List (LocalFractal P),
      scanLocalFractals (klineNormalize p h) = s2 ++ fTail ∧
      List.Forall₂ (fun f₁ f₂ => f₁.middle = f₂.middle ∧ f₁.kind = f₂.kind)
        (scanLocalFractals (klineNormalize p (h.take (i + 1 + 1)))) s2 ∧
      ∀ f ∈ fTail, i < f.middle.source.last := by
  set xs := h.take (i + 1 + 1)
  set ys := h.drop (i + 1 + 1)
  have hxy : xs ++ ys = h := List.take_append_drop (i + 1 + 1) h
  have hxs_len : xs.length = i + 2 := by
    simp only [xs, List.length_take]
    omega
  have hxs_ne : xs ≠ [] := by
    intro hnil
    rw [hnil] at hxs_len
    simp at hxs_len
  obtain ⟨a, a', rest, hL1_eq, hL2_eq, ha'_ge, hrest_ge, hdir⟩ :=
    klineNormalize_append_last_decomp p xs ys hxs_ne
  set pref := (klineNormalize p xs).dropLast
  have hL2_h : klineNormalize p h = (pref ++ [a']) ++ rest := by
    rw [← hxy, hL2_eq, List.append_assoc]
    rfl
  obtain ⟨fTail, hfTail_eq, hfTail_ge⟩ := scanLocalFractals_append_tail_ge (pref ++ [a']) rest
  refine ⟨scanLocalFractals (pref ++ [a']), fTail, ?_, ?_, ?_⟩
  · rw [hL2_h, hfTail_eq]
  · rw [hL1_eq]
    exact scanFractalsFrom_append_last_forall₂ 0 pref a a' hdir
  · intro f hf
    have hf_mem : f ∈ scanLocalFractals (klineNormalize p h) := by
      rw [hL2_h, hfTail_eq]
      exact List.mem_append_right _ hf
    have hmid_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem?
      (klineNormalize p h) hf_mem).2.1
    have hge_idx : (pref ++ [a']).length ≤ f.first + 2 := hfTail_ge f hf
    have hcenter_ge : pref.length ≤ f.center := by
      simp only [List.length_append, List.length_singleton, LocalFractal.center] at hge_idx ⊢
      omega
    have hL2_h' : klineNormalize p h = pref ++ (a' :: rest) := by
      rw [← hxy, hL2_eq]
    rw [hL2_h', List.getElem?_append_right hcenter_ge] at hmid_get
    have hmid_mem : f.middle ∈ a' :: rest := List.mem_of_getElem? hmid_get
    rcases List.mem_cons.mp hmid_mem with hma | hmrest
    · rw [hma]
      omega
    · have hge := hrest_ge f.middle hmrest
      omega

private theorem forall₂_find?_core_rel {s1 s2 : List (LocalFractal P)}
    (hrel : List.Forall₂ (fun f₁ f₂ => f₁.middle = f₂.middle ∧ f₁.kind = f₂.kind) s1 s2)
    (i : Nat) :
    Option.Rel (fun f₁ f₂ => f₁.middle = f₂.middle ∧ f₁.kind = f₂.kind)
      (s1.find? fun f => f.middle.source.last == i)
      (s2.find? fun f => f.middle.source.last == i) := by
  induction hrel with
  | nil =>
    exact Option.Rel.none
  | cons hab _ ih =>
    simp only [List.find?_cons, hab.1]
    cases (‹LocalFractal P›.middle.source.last == i) with
    | true => exact Option.Rel.some hab
    | false => exact ih

private theorem option_rel_isSome {α : Type*} {R : α → α → Prop} {o1 o2 : Option α}
    (h : Option.Rel R o1 o2) : o1.isSome = o2.isSome := by
  cases h <;> rfl

private theorem option_rel_map_eq {α β : Type*} {R : α → α → Prop} {g : α → β}
    {o1 o2 : Option α} (h : Option.Rel R o1 o2) (hg : ∀ a b, R a b → g a = g b) :
    o1.map g = o2.map g := by
  cases h with
  | none => rfl
  | some hab => exact congrArg some (hg _ _ hab)

private theorem forall₂_filter_length_eq {α : Type*} {R : α → α → Prop} {q : α → Bool}
    {s1 s2 : List α} (h : List.Forall₂ R s1 s2) (hq : ∀ a b, R a b → q a = q b) :
    (s1.filter q).length = (s2.filter q).length := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
    simp only [List.filter_cons, hq _ _ hab]
    cases q _ <;> simp [ih]

private theorem exists_lt_of_nontrivial [Nontrivial P] : ∃ a b : P, a < b := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne P
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h⟩
  · exact ⟨y, x, h⟩

private theorem klineNormalize_low_high_replicate (p : InitIncludePolicy)
    {a b : P} (hab : a < b) (n : Nat) :
    let low : Bar P := ⟨a, a, le_refl a⟩
    let high : Bar P := ⟨b, b, le_refl b⟩
    ∃ r : MergedBar P,
      klineNormalize p ([low, high] ++ List.replicate (n + 1) low) =
        [MergedBar.singleton low 0, MergedBar.singleton high 1, r] ∧
      r.range = low ∧ r.source.last = n + 2 := by
  open Chan.Proofs.KlineBasics in
  intro low high
  induction n with
  | zero =>
    have hnot1 : ¬ hasInclusion low high := by
      rintro (⟨_, hba⟩ | ⟨hba, _⟩) <;> exact not_le_of_gt hab hba
    have hnot2 : ¬ hasInclusion high low := by
      rintro (⟨hba, _⟩ | ⟨_, hba⟩) <;> exact not_le_of_gt hab hba
    have hchain : ([low, high, low] : List (Bar P)).IsChain (fun u v => ¬ hasInclusion u v) :=
      List.isChain_cons_cons.mpr ⟨hnot1,
        List.isChain_cons_cons.mpr ⟨hnot2, List.isChain_singleton _⟩⟩
    have hnorm := klineNormalize_of_inclusionFree p [low, high, low] hchain
    refine ⟨MergedBar.singleton low 2, ?_, rfl, rfl⟩
    simpa [List.zipIdx] using hnorm
  | succ n ih =>
    obtain ⟨r, hr_eq, hr_range, hr_last⟩ := ih
    set pref : History (Bar P) := [low, high] ++ List.replicate (n + 1) low
    have hrep : [low, high] ++ List.replicate (n + 2) low = pref ++ [low] := by
      simp only [pref, List.append_assoc]
      congr 1
      rw [show n + 2 = (n + 1) + 1 from rfl, List.replicate_add]
      rfl
    have hpref_len : pref.length = n + 3 := by
      simp only [pref, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
      omega
    have hlast? : (klineNormalize p pref).getLast? = some r := by
      rw [hr_eq]
      rfl
    have hinc : hasInclusion r.range low := by
      rw [hr_range]
      exact Or.inl ⟨le_refl a, le_refl a⟩
    have hsnoc := klineNormalize_snoc_of_inclusion p pref low r hlast? hinc
    set d := lastDir p (klineNormalize p pref)
    refine ⟨mergePair d r (MergedBar.singleton low pref.length), ?_, ?_, ?_⟩
    · rw [hrep, hsnoc, hr_eq]
      rfl
    · cases d <;> simp [mergePair, MergedBar.singleton, hr_range, low]
    · cases d <;> simp [mergePair, MergedBar.singleton, Chan.Defs.Alt.Span.join, hr_last, hpref_len]

public section

/-- 分类器返回某种形状，当且仅当满足该形状的两步严格方向判据。 -/
theorem fm31_classifyTriple_eq_some_iff_shape (a b c : Bar P) (kind : TripleKind) :
    classifyTriple a b c = some kind ↔ tripleShape a b c kind := by
  constructor
  · intro h
    unfold classifyTriple at h
    split_ifs at h
    all_goals cases h; exact ⟨‹_›, ‹_›⟩
  · intro h
    unfold classifyTriple
    cases kind with
    | rising =>
      rcases h with ⟨hab, hbc⟩
      split_ifs; rfl
    | top =>
      rcases h with ⟨hab, hbc⟩
      have hnbcu : ¬ b.strictUp c := fun hu => strictUp_not_strictDown hu hbc
      split_ifs; rfl
    | falling =>
      rcases h with ⟨hab, hbc⟩
      have hnabu : ¬ a.strictUp b := fun hu => strictUp_not_strictDown hu hab
      split_ifs; rfl
    | bottom =>
      rcases h with ⟨hab, hbc⟩
      have hnabu : ¬ a.strictUp b := fun hu => strictUp_not_strictDown hu hab
      have hnbcd : ¬ b.strictDown c := strictUp_not_strictDown hbc
      split_ifs; rfl

/-- 相邻两对均无包含时，四种方向形状恰有一种成立。首尾无包含不是前提。 -/
theorem fm31_classifyTriple_adjacent_unique_shape (a b c : Bar P)
    (_hab : ¬ hasInclusion a b) (_hbc : ¬ hasInclusion b c) :
    ∃ kind, tripleShape a b c kind ∧
      ∀ other, tripleShape a b c other → other = kind := by
  have huniq : ∀ k1 k2, tripleShape a b c k1 → tripleShape a b c k2 → k2 = k1 := by
    intro k1 k2 h1 h2
    have e1 := (fm31_classifyTriple_eq_some_iff_shape a b c k1).mpr h1
    have e2 := (fm31_classifyTriple_eq_some_iff_shape a b c k2).mpr h2
    exact Option.some.inj (e2.symm.trans e1)
  rcases (Chan.Proofs.KlineBasics.not_hasInclusion_iff_strict a b).mp _hab with habu | habd <;>
    rcases (Chan.Proofs.KlineBasics.not_hasInclusion_iff_strict b c).mp _hbc with hbcu | hbcd
  · exact ⟨.rising, ⟨habu, hbcu⟩, fun other ho => huniq .rising other ⟨habu, hbcu⟩ ho⟩
  · exact ⟨.top, ⟨habu, hbcd⟩, fun other ho => huniq .top other ⟨habu, hbcd⟩ ho⟩
  · exact ⟨.bottom, ⟨habd, hbcu⟩, fun other ho => huniq .bottom other ⟨habd, hbcu⟩ ho⟩
  · exact ⟨.falling, ⟨habd, hbcd⟩, fun other ho => huniq .falling other ⟨habd, hbcd⟩ ho⟩

/-- 顶分型的极值价格是三根价格包络的上端，底分型的极值价格是下端。 -/
theorem fm31_localFractal_extreme_eq_endpoint (f : LocalFractal P) :
    f.extreme = (match f.kind with | .top => f.range.hi | .bottom => f.range.lo) := by
  cases hk : f.kind with
  | top =>
    have hshape := f.shape
    rw [hk] at hshape
    obtain ⟨hlm, hmr⟩ := (fm31_classifyTriple_eq_some_iff_shape _ _ _ .top).mp hshape
    simp only [LocalFractal.extreme, LocalFractal.range, hullInterval, hk, List.foldl_cons,
      List.foldl_nil]
    rw [max_eq_left (le_of_lt hlm.2), max_eq_left (le_of_lt hmr.2)]
  | bottom =>
    have hshape := f.shape
    rw [hk] at hshape
    obtain ⟨hlm, hmr⟩ := (fm31_classifyTriple_eq_some_iff_shape _ _ _ .bottom).mp hshape
    simp only [LocalFractal.extreme, LocalFractal.range, hullInterval, hk, List.foldl_cons,
      List.foldl_nil]
    rw [min_eq_left (le_of_lt hlm.1), min_eq_left (le_of_lt hmr.1)]

/-- 对任意 `LocalFractal`，其极值价格位于三根 K 线价格包络的闭区间内。 -/
theorem fm31_localFractal_extreme_in_range (f : LocalFractal P) :
    f.range.lo ≤ f.extreme ∧ f.extreme ≤ f.range.hi := by
  rw [fm31_localFractal_extreme_eq_endpoint f]
  cases f.kind with
  | top => exact ⟨f.range.ordered, le_refl _⟩
  | bottom => exact ⟨le_refl _, f.range.ordered⟩

/-- 对任意两个合并 K 线列表 `xs` 和 `ys`，`scanLocalFractals xs` 是 `scanLocalFractals (xs ++ ys)` 的前缀。 -/
theorem fm31_merged_scan_append_prefix (xs ys : History (MergedBar P)) :
    scanLocalFractals xs <+: scanLocalFractals (xs ++ ys) := by
  obtain ⟨tail, htail_eq, _⟩ := scanLocalFractals_append_tail_ge xs ys
  exact ⟨tail, htail_eq.symm⟩

/-- 对任意两个合并 K 线列表 `xs` 和 `ys`，若扫描 `xs` 的输出在从零起算的下标 `j` 处为 `some f`，
扫描 `xs ++ ys` 的输出在相同下标处仍为 `some f`。 -/
theorem fm31_merged_output_append (xs ys : History (MergedBar P))
    (j : Nat) (f : LocalFractal P)
    (_hf : (scanLocalFractals xs)[j]? = some f) :
    (scanLocalFractals (xs ++ ys))[j]? = some f := by
  obtain ⟨tail, htail_eq, _⟩ := scanLocalFractals_append_tail_ge xs ys
  have hj : j < (scanLocalFractals xs).length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at _hf
    cases _hf
  rw [htail_eq, List.getElem?_append_left hj, _hf]

/-- `fm31MergedCenterAt` 以合并中心下标 `i` 读取整个局部分型；对任意含有合并下标 `i + 1` 的合并 K 线列表，比较截至 `i + 1` 的前缀与全列，读数相同。 -/
theorem fm31_merged_center_causal_one :
    DelayedCausal (fm31MergedCenterAt (P := P)) 1 := by
  intro h i hi
  set xs := h.take (i + 1 + 1)
  set ys := h.drop (i + 1 + 1)
  have hxy : xs ++ ys = h := List.take_append_drop (i + 1 + 1) h
  have hxs_len : xs.length = i + 2 := by
    simp only [xs, List.length_take]
    omega
  obtain ⟨tail, htail_eq, htail_ge⟩ := scanLocalFractals_append_tail_ge xs ys
  have htail_none : tail.find? (fun f => f.center == i) = none := by
    rw [List.find?_eq_none]
    intro f hf
    have hge := htail_ge f hf
    simp only [LocalFractal.center, beq_iff_eq]
    omega
  unfold fm31MergedCenterAt
  rw [← hxy, htail_eq, List.find?_append, htail_none, Option.or_none]

/-- `fm31MergedHasCenterAt` 以合并中心下标 `i` 读取有无分型；对任意含有合并下标 `i + 1` 的合并 K 线列表，比较截至 `i + 1` 的前缀与全列，读数相同。 -/
theorem fm31_merged_hasCenter_causal_one :
    DelayedCausal (fm31MergedHasCenterAt (P := P)) 1 := by
  intro h i hi
  exact congrArg Option.isSome (fm31_merged_center_causal_one h i hi)

/-- `fm31MergedKindAt` 以合并中心下标 `i` 读取分型种类；对任意含有合并下标 `i + 1` 的合并 K 线列表，比较截至 `i + 1` 的前缀与全列，读数相同。 -/
theorem fm31_merged_kind_causal_one :
    DelayedCausal (fm31MergedKindAt (P := P)) 1 := by
  intro h i hi
  exact congrArg (Option.map LocalFractal.kind) (fm31_merged_center_causal_one h i hi)

/-- `fm31MergedExtremeAt` 以合并中心下标 `i` 读取极值价格；对任意含有合并下标 `i + 1` 的合并 K 线列表，比较截至 `i + 1` 的前缀与全列，读数相同。 -/
theorem fm31_merged_extreme_causal_one :
    DelayedCausal (fm31MergedExtremeAt (P := P)) 1 := by
  intro h i hi
  exact congrArg (Option.map LocalFractal.extreme) (fm31_merged_center_causal_one h i hi)

/-- `fm31MergedCountUpTo` 统计中心合并下标不大于 `i` 的局部分型；
对任意含有合并下标 `i + 1` 的合并 K 线列表，比较截至 `i + 1` 的前缀与全列，计数相同。 -/
theorem fm31_merged_countUpTo_causal_one :
    DelayedCausal (fm31MergedCountUpTo (P := P)) 1 := by
  intro h i hi
  set xs := h.take (i + 1 + 1)
  set ys := h.drop (i + 1 + 1)
  have hxy : xs ++ ys = h := List.take_append_drop (i + 1 + 1) h
  have hxs_len : xs.length = i + 2 := by
    simp only [xs, List.length_take]
    omega
  obtain ⟨tail, htail_eq, htail_ge⟩ := scanLocalFractals_append_tail_ge xs ys
  have htail_nil : tail.filter (fun f => decide (f.center ≤ i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf hle
    have hge := htail_ge f hf
    have hle' : f.first + 1 ≤ i := of_decide_eq_true hle
    omega
  unfold fm31MergedCountUpTo
  rw [← hxy, htail_eq, List.filter_append, htail_nil, List.append_nil]

/-- 对原始 K 线历史 `xs` 及其末尾追加 `ys` 的延拓，以同一初始包含策略分别归并，各去掉末项再扫描，原历史的扫描结果是延拓后扫描结果的前缀。 -/
theorem fm31_raw_settled_scan_append_prefix (p : InitIncludePolicy)
    (xs ys : History (Bar P)) :
    scanLocalFractals (klineNormalize p xs).dropLast <+:
      scanLocalFractals (klineNormalize p (xs ++ ys)).dropLast := by
  obtain ⟨tail, htail_eq, _⟩ := klineNormalize_dropLast_append_tail_ge p xs ys
  rw [htail_eq]
  exact fm31_merged_scan_append_prefix (klineNormalize p xs).dropLast tail

/-- 固定任一初始包含策略，若原始 K 线历史含有原始下标 `i + 1`，
`fm31RawSettledFractalAtRightEnd` 在截至该下标的前缀与全历史上读数相同：两边均先归并并去掉末项再扫描，按右根合并项的原始来源末端 `i` 读取整个局部分型。 -/
theorem fm31_raw_settled_fractal_at_rightEnd_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledFractalAtRightEnd (P := P) p) 1 := by
  intro h i hi
  set xs := h.take (i + 1 + 1)
  set ys := h.drop (i + 1 + 1)
  have hxy : xs ++ ys = h := List.take_append_drop (i + 1 + 1) h
  have hxs_len : xs.length = i + 2 := by
    simp only [xs, List.length_take]
    omega
  obtain ⟨mTail, hmTail_eq, hmTail_ge⟩ := klineNormalize_dropLast_append_tail_ge p xs ys
  set L1 := (klineNormalize p xs).dropLast
  set L2 := (klineNormalize p h).dropLast
  have hL2 : L2 = L1 ++ mTail := by
    simpa only [L1, L2, hxy] using hmTail_eq
  obtain ⟨fTail, hfTail_eq, hfTail_ge⟩ := scanLocalFractals_append_tail_ge L1 mTail
  have hscan : scanLocalFractals L2 = scanLocalFractals L1 ++ fTail := by
    rw [hL2, hfTail_eq]
  have hfTail_none : fTail.find? (fun f => f.right.source.last == i) = none := by
    rw [List.find?_eq_none]
    intro f hf
    have hf_mem : f ∈ scanLocalFractals L2 := by
      rw [hscan]
      exact List.mem_append_right _ hf
    have hright_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? L2 hf_mem).2.2
    have hge_idx : L1.length ≤ f.first + 2 := hfTail_ge f hf
    rw [hL2, List.getElem?_append_right hge_idx] at hright_get
    have hright_mem : f.right ∈ mTail := List.mem_of_getElem? hright_get
    have hlast_ge := hmTail_ge f.right hright_mem
    simp only [beq_iff_eq]
    omega
  unfold fm31RawSettledFractalAtRightEnd
  change (scanLocalFractals L1).find? _ = (scanLocalFractals L2).find? _
  rw [hscan, List.find?_append, hfTail_none, Option.or_none]

/-- 固定任一初始包含策略，若原始 K 线历史含有原始下标 `i + 1`，`fm31RawSettledHasCenterAtEnd` 在截至该下标的前缀与全历史上读数相同；
它扫描完整归并结果，读取是否有中心合并项的原始来源末端为 `i` 的局部分型。 -/
theorem fm31_raw_settled_hasCenter_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledHasCenterAtEnd (P := P) p) 1 := by
  intro h i hi
  obtain ⟨s2, fTail, hscan, hrel, htail_gt⟩ := raw_settled_scan_core_eq p h i hi
  have hfTail_none : fTail.find? (fun f => f.middle.source.last == i) = none := by
    rw [List.find?_eq_none]
    intro f hf
    have hgt := htail_gt f hf
    simp only [beq_iff_eq]
    omega
  have hopt := forall₂_find?_core_rel hrel i
  unfold fm31RawSettledHasCenterAtEnd fm31RawSettledCenterAtEnd
  rw [hscan, List.find?_append, hfTail_none, Option.or_none]
  exact option_rel_isSome hopt

/-- 固定任一初始包含策略，若原始 K 线历史含有原始下标 `i + 1`，`fm31RawSettledKindAtEnd` 在截至该下标的前缀与全历史上读数相同；
它扫描完整归并结果，按中心合并项的原始来源末端 `i` 读取分型种类。 -/
theorem fm31_raw_settled_kind_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledKindAtEnd (P := P) p) 1 := by
  intro h i hi
  obtain ⟨s2, fTail, hscan, hrel, htail_gt⟩ := raw_settled_scan_core_eq p h i hi
  have hfTail_none : fTail.find? (fun f => f.middle.source.last == i) = none := by
    rw [List.find?_eq_none]
    intro f hf
    have hgt := htail_gt f hf
    simp only [beq_iff_eq]
    omega
  have hopt := forall₂_find?_core_rel hrel i
  unfold fm31RawSettledKindAtEnd fm31RawSettledCenterAtEnd
  rw [hscan, List.find?_append, hfTail_none, Option.or_none]
  exact option_rel_map_eq hopt (fun _ _ hab => hab.2)

/-- 固定任一初始包含策略，若原始 K 线历史含有原始下标 `i + 1`，`fm31RawSettledExtremeAtEnd` 在截至该下标的前缀与全历史上读数相同；
它扫描完整归并结果，按中心合并项的原始来源末端 `i` 读取分型极值价格。 -/
theorem fm31_raw_settled_extreme_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledExtremeAtEnd (P := P) p) 1 := by
  intro h i hi
  obtain ⟨s2, fTail, hscan, hrel, htail_gt⟩ := raw_settled_scan_core_eq p h i hi
  have hfTail_none : fTail.find? (fun f => f.middle.source.last == i) = none := by
    rw [List.find?_eq_none]
    intro f hf
    have hgt := htail_gt f hf
    simp only [beq_iff_eq]
    omega
  have hopt := forall₂_find?_core_rel hrel i
  unfold fm31RawSettledExtremeAtEnd fm31RawSettledCenterAtEnd
  rw [hscan, List.find?_append, hfTail_none, Option.or_none]
  exact option_rel_map_eq hopt (fun _ _ hab => by simp only [LocalFractal.extreme, hab.1, hab.2])

/-- 固定任一初始包含策略，若原始 K 线历史含有原始下标 `i + 1`，`fm31RawSettledCountUpToEnd` 在截至该下标的前缀与全历史上计数相同；
它扫描完整归并结果，统计中心合并项的原始来源末端不大于 `i` 的局部分型个数。 -/
theorem fm31_raw_settled_countUpToEnd_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledCountUpToEnd (P := P) p) 1 := by
  intro h i hi
  obtain ⟨s2, fTail, hscan, hrel, htail_gt⟩ := raw_settled_scan_core_eq p h i hi
  have hfTail_nil : fTail.filter (fun f => decide (f.middle.source.last ≤ i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf hle
    have hgt := htail_gt f hf
    have hle' : f.middle.source.last ≤ i := of_decide_eq_true hle
    omega
  unfold fm31RawSettledCountUpToEnd
  rw [hscan, List.filter_append, hfTail_nil, List.append_nil]
  exact forall₂_filter_length_eq hrel (fun _ _ hab => by simp only [hab.1])

/-- 若价格类型至少有两个不同值，则对每种初始包含策略和每个自然数 `k`，
按分型输出序号 `j` 读取整个局部分型的 `fm31RawOutputAt` 不满足延迟 `k`：存在原始 K 线历史和输出序号 `j`，使原始下标 `j + k` 存在，
但截至该原始下标的前缀与全历史在输出序号 `j` 的读数不同。 -/
theorem fm31_raw_output_unbounded [Nontrivial P] (p : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm31RawOutputAt (P := P) p) k := by
  intro hdc
  set m := max k 2
  have hm_ge : 2 ≤ m := le_max_right k 2
  have hdc_m : DelayedCausal (fm31RawOutputAt (P := P) p) m :=
    Chan.Proofs.HistoryBasics.delayedCausal_of_le hdc (le_max_left k 2)
  set n := m - 2
  have hm_eq : m = n + 2 := by omega
  obtain ⟨a, b, hab⟩ := exists_lt_of_nontrivial (P := P)
  let low : Bar P := ⟨a, a, le_refl a⟩
  let high : Bar P := ⟨b, b, le_refl b⟩
  let h : History (Bar P) := [low, high] ++ List.replicate (n + 2) low
  have hlt : 0 + m < h.length := by
    simp only [h, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  have htake : h.take (0 + m + 1) = [low, high] ++ List.replicate (n + 1) low := by
    have hidx : 0 + m + 1 = n + 3 := by omega
    rw [hidx]
    simp only [h, List.take_append, List.length_cons, List.length_nil, List.take_replicate]
    have hmin : min (n + 3 - 2) (n + 2) = n + 1 := by omega
    rw [hmin]
    simp
  have heq := hdc_m h 0 hlt
  rw [htake] at heq
  obtain ⟨r1, hr1_eq, hr1_range, hr1_last⟩ := klineNormalize_low_high_replicate p hab n
  obtain ⟨r2, hr2_eq, hr2_range, hr2_last⟩ := klineNormalize_low_high_replicate p hab (n + 1)
  have hcls1 : classifyTriple (MergedBar.singleton low 0).range
      (MergedBar.singleton high 1).range r1.range = some .top := by
    rw [fm31_classifyTriple_eq_some_iff_shape, hr1_range]
    exact ⟨⟨hab, hab⟩, ⟨hab, hab⟩⟩
  have hcls2 : classifyTriple (MergedBar.singleton low 0).range
      (MergedBar.singleton high 1).range r2.range = some .top := by
    rw [fm31_classifyTriple_eq_some_iff_shape, hr2_range]
    exact ⟨⟨hab, hab⟩, ⟨hab, hab⟩⟩
  have hs1 : scanLocalFractals [MergedBar.singleton low 0, MergedBar.singleton high 1, r1] =
      [⟨0, MergedBar.singleton low 0, MergedBar.singleton high 1, r1, .top, hcls1⟩] := by
    simp only [scanLocalFractals, scanFractalsFrom]
    split
    · rfl
    · rename_i heq'; rw [hcls1] at heq'; cases heq'
    · rename_i hne _; exact False.elim (hne hcls1)
  have hs2 : scanLocalFractals [MergedBar.singleton low 0, MergedBar.singleton high 1, r2] =
      [⟨0, MergedBar.singleton low 0, MergedBar.singleton high 1, r2, .top, hcls2⟩] := by
    simp only [scanLocalFractals, scanFractalsFrom]
    split
    · rfl
    · rename_i heq'; rw [hcls2] at heq'; cases heq'
    · rename_i hne _; exact False.elim (hne hcls2)
  have heq_last := congrArg (Option.map fun f => f.right.source.last) heq
  simp only [fm31RawOutputAt, fm31MergedOutputAt, h] at heq_last
  rw [hr1_eq, hr2_eq, hs1, hs2] at heq_last
  simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, hr1_last, hr2_last] at heq_last
  omega

end

end Chan.Proofs.FractalBasics

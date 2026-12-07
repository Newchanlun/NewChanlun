module

public import ChanTest.Fm10bChoiceCases

/-!
# #2296 语义裁定第 4 项的奇偶律与凸包接缝见证

本模块承接 `2296-witness-r1` 中的 `Parity.lean`，使用真实粗化定义 `BlockRule.coarsen`，
证明：底层方向交替时，非末块全为奇数长当且仅当上层方向交替（`O1`），且奇数长切片首末段同向（`O2`）；
底层共端时，相邻两块在底层的接缝相等（`O3`）。另给出
仅靠全奇数长不足以保持上级共端的四段反例与最小性（`O4Witness`、`O4Counter`、`O4Minimal`），
以及补充端点极值条件 `HullAtEnds` 后的保持定理与 `B3` 推论（`O4Sufficient`、`O5`、`O5B3`）。
-/

@[expose] public section

namespace ChanTest.Fm10bParity

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center
open Chan.Audit.Separation.CenterChoice (Alternating Joined fixedFirstPairThirdControl B3 extract_get)

variable {P : Type _} [LinearOrder P]

/-- 从 0 起以严格递增切点划分 `xs` 的一个前缀为 `m` 块的上层行，每块由 `BlockRule.coarsen ... .firstSegment` 真实粗化得到。 -/
structure CutRow (xs : List (Seg P)) (m : Nat) where
  cut : Nat → Nat
  anchored : cut 0 = 0
  strict : ∀ i < m, cut i < cut (i+1)
  bounded : ∀ i ≤ m, cut i ≤ xs.length
  upper : Fin m → Seg P
  coarsened : ∀ i : Fin m, BlockRule.coarsen xs (cut i) (cut (i+1)) .firstSegment = some (upper i)

variable {xs : List (Seg P)} {m : Nat}

/-- 粗化后的上层段列表。 -/
def CutRow.items (r : CutRow xs m) : List (Seg P) := List.ofFn r.upper

/-- 第 `i` 块对应的底层首段。 -/
def CutRow.first (r : CutRow xs m) (i : Fin m) : Seg P :=
  xs[r.cut i]'(lt_of_lt_of_le (r.strict i i.isLt) (r.bounded (i+1) (by omega)))

/-- 第 `i` 块对应的底层末段。 -/
def CutRow.last (r : CutRow xs m) (i : Fin m) : Seg P :=
  xs[r.cut (i+1)-1]'(by
    have := r.strict i i.isLt
    have := r.bounded (i+1) (by omega)
    omega)

/-- 所有非末块的长度均为奇数。 -/
def OddNonfinal (r : CutRow xs m) : Prop :=
  ∀ i, i + 1 < m → (r.cut (i+1) - r.cut i) % 2 = 1

/-- 每块粗化段的 `zigStart` 与 `zigEnd` 分别等于该块底层首段起点与底层末段终点。 -/
def HullAtEnds (r : CutRow xs m) : Prop :=
  ∀ i : Fin m, (r.upper i).zigStart = (r.first i).zigStart ∧
    (r.upper i).zigEnd = (r.last i).zigEnd

/-- 行内全部块的长度均为奇数。 -/
def AllOdd (r : CutRow xs m) : Prop :=
  ∀ i < m, (r.cut (i+1) - r.cut i) % 2 = 1

private theorem opposite {a b : Dir} (h : a ≠ b) : b = a.flip := by
  cases a <;> cases b <;> simp_all [Dir.flip]

private theorem flip_flip (d : Dir) : d.flip.flip = d := by cases d <;> rfl

private theorem not_flip (d : Dir) : d ≠ d.flip := by cases d <;> decide

private theorem dir_period (ha : Alternating xs) (i n : Nat) (h : i+n < xs.length) :
    xs[i+n].dir = if n % 2 = 0 then xs[i]'(by omega) |>.dir else xs[i]'(by omega) |>.dir.flip := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : i+n < xs.length := by omega
    have he : xs[i+n+1].dir = xs[i+n].dir.flip := opposite
      (ha (List.getElem?_eq_getElem hn) (List.getElem?_eq_getElem (by omega)))
    have hn' := ih hn
    have he' : xs[i+(n+1)].dir = xs[i+n].dir.flip := he
    rw [he', hn']
    by_cases hp : n % 2 = 0
    · have hs : (n+1)%2 ≠ 0 := by omega
      simp [hp, hs]
    · have hs : (n+1)%2 = 0 := by omega
      simp [hp, hs, flip_flip]

private theorem firstExtract {i j : Nat} (hij : i < j) (hj : j ≤ xs.length) :
    ∃ tail, xs.extract i j = xs[i]'(by omega) :: tail := by
  have h0 := extract_get (xs := xs) (i := i) (j := j) (k := i) (Nat.le_refl i) hij
  rw [Nat.sub_self, List.getElem?_eq_getElem (by omega : i < xs.length)] at h0
  cases hx : xs.extract i j with
  | nil => simp [hx] at h0
  | cons a t =>
    have he : a = xs[i]'(by omega) := by simpa [hx] using h0
    exact ⟨t, by rw [he]⟩

/-- 只要 `i < j ≤ xs.length`，按 `.firstSegment` 策略调用 `BlockRule.coarsen` 必返回某个粗化段。 -/
theorem coarsenExists {i j : Nat} (hij : i < j) (hj : j ≤ xs.length) :
    ∃ s, BlockRule.coarsen xs i j .firstSegment = some s := by
  obtain ⟨tail, ht⟩ := firstExtract (xs := xs) hij hj
  simp [BlockRule.coarsen, hij, hj, ht]

/-- `CutRow` 中第 `i` 块粗化段的方向等于该块底层首段的方向。 -/
theorem CutRow.dir_first (r : CutRow xs m) (i : Fin m) :
    (r.upper i).dir = (r.first i).dir := by
  have hij := r.strict i i.isLt
  have hj := r.bounded (i+1) (by omega)
  obtain ⟨tail, htail⟩ := firstExtract (xs := xs) hij hj
  have hc := r.coarsened i
  rw [BlockRule.coarsen, ite_eq_left ⟨hij,hj⟩, htail] at hc
  exact (congrArg Seg.dir (Option.some.inj hc)).symm

private theorem upperGet (r : CutRow xs m) (i : Nat) (hi : i < m) :
    r.items[i]? = some (r.upper ⟨i,hi⟩) := by
  rw [List.getElem?_eq_getElem (by simpa [CutRow.items] using hi)]
  simp [CutRow.items]

private theorem paired (r : CutRow xs m) {R : Seg P → Seg P → Prop} :
    (∀ ⦃i a b⦄, r.items[i]? = some a → r.items[i+1]? = some b → R a b) ↔
    ∀ (i : Nat) (h : i+1 < m), R (r.upper ⟨i,by omega⟩) (r.upper ⟨i+1,h⟩) := by
  constructor
  · intro h i hi
    exact h (upperGet r i (by omega)) (upperGet r (i+1) hi)
  · intro h i a b ha hb
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hb
    have him : i+1 < m := by simpa [CutRow.items] using hi
    rw [upperGet r i (by omega)] at ha
    rw [upperGet r (i+1) him] at hb
    cases ha
    cases hb
    exact h i him

/-- 在底层 `Alternating xs` 下，上层行 `r.items` 方向交替当且仅当所有非末块均为奇数长。 -/
theorem O1 (r : CutRow xs m) (ha : Alternating xs) :
    Alternating r.items ↔ OddNonfinal r := by
  rw [Alternating, paired]
  constructor <;> intro h i hi
  all_goals
    have hlt := r.strict i (by omega)
    have ht : r.cut (i+1) < xs.length :=
      lt_of_lt_of_le (r.strict (i+1) hi) (r.bounded (i+2) (by omega))
    have he : r.cut i + (r.cut (i+1) - r.cut i) = r.cut (i+1) := by omega
    have hh := dir_period ha (r.cut i) (r.cut (i+1)-r.cut i) (by omega)
    have hd : (r.first ⟨i+1,hi⟩).dir =
        if (r.cut (i+1)-r.cut i)%2 = 0 then (r.first ⟨i,by omega⟩).dir
        else (r.first ⟨i,by omega⟩).dir.flip := by
      simpa [CutRow.first, he] using hh
  · have hn := h i hi
    rw [r.dir_first, r.dir_first] at hn
    have hne : (r.cut (i+1)-r.cut i)%2 ≠ 0 := by
      intro hz
      simp [hz] at hd
      exact hn hd.symm
    omega
  · have hod := h i hi
    have hne : (r.cut (i+1)-r.cut i)%2 ≠ 0 := by omega
    rw [r.dir_first, r.dir_first, hd, ite_eq_right hne]
    exact not_flip _

/-- 在 `Alternating xs` 下，任意奇数长切片 `[i, j)` 的首段与末段同向。 -/
theorem O2 (ha : Alternating xs) {i j : Nat} (hij : i < j) (hj : j ≤ xs.length)
    (hodd : (j-i)%2 = 1) :
    (xs[i]'(by omega)).dir = (xs[j-1]'(by omega)).dir := by
  have he : i + (j-i-1) = j-1 := by omega
  have hm : (j-i-1)%2 = 0 := by omega
  have hh := dir_period ha i (j-i-1) (by omega)
  simpa [he, hm] using hh.symm

/-- 在底层 `Joined xs` 下，第 `i` 块底层末段终点等于第 `i + 1` 块底层首段起点。 -/
theorem O3 (r : CutRow xs m) (hj : Joined xs) (i : Nat) (hi : i+1 < m) :
    (r.last ⟨i,by omega⟩).zigEnd = (r.first ⟨i+1,hi⟩).zigStart := by
  have hp := r.strict i (by omega)
  have hnext := r.strict (i+1) hi
  have hbound := r.bounded (i+1+1) (by omega)
  have he : r.cut (i+1)-1+1 = r.cut (i+1) := by omega
  apply hj (n := r.cut (i+1)-1)
  · exact List.getElem?_eq_getElem (by omega)
  · rw [he]
    exact List.getElem?_eq_getElem (by omega)

/-- 待否证命题：底层交替且共端、全块奇数长即自动保证粗化后的上层行共端。 -/
def O4Claim : Prop :=
  ∀ (P : Type) [LinearOrder P] (xs : List (Seg P)) (m : Nat) (r : CutRow xs m),
    Alternating xs → Joined xs → AllOdd r → Joined r.items

/-- 四段交替共端折线 `[0, 3, 1, 2, 0]`，用作 `O4Claim` 的最短反例输入。 -/
def counterXs := ChanTest.Fm10bChoiceCases.poly [0,3,1,2,0]

/-- 将四段输入切为 `[0, 3)` 与 `[3, 4)` 两奇数块的切点函数。 -/
def counterCut (i : Nat) : Nat := if i == 0 then 0 else if i == 1 then 3 else 4

/-- `counterXs` 按 `counterCut` 真实粗化得到的两块上层行。 -/
def counterRow : CutRow counterXs 2 where
  cut := counterCut
  anchored := by decide
  strict i hi := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide
  bounded i hi := by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  upper i := if i.val == 0 then Seg.ofBounds .up ⟨0,3,by decide⟩ ⟨0,3,by decide⟩ 0 2 (by decide) (by decide)
    else ChanTest.Fm10bChoiceCases.seg .down 2 0 3
  coarsened i := by
    have hi := i.isLt
    have hd : i.val = 0 ∨ i.val = 1 := by omega
    rcases hd with h | h
    · have he : i = ⟨0,by decide⟩ := Fin.ext h
      rw [he]
      decide
    · have he : i = ⟨1,by decide⟩ := Fin.ext h
      rw [he]
      decide

private theorem joinedOfChain (h : xs.IsChain (fun a b => a.zigEnd = b.zigStart)) :
    Joined xs := by
  intro n a b ha hb
  obtain ⟨_,ha'⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hn,hb'⟩ := List.getElem?_eq_some_iff.mp hb
  simpa only [ha',hb'] using List.isChain_iff_getElem.mp h n hn

/-- 证明 `counterXs` 交替且共端、`counterRow` 全块奇数长，但粗化后的上层行不满足 `Joined`。 -/
theorem O4Witness : Alternating counterXs ∧ Joined counterXs ∧
    AllOdd counterRow ∧ ¬ Joined counterRow.items := by
  refine ⟨ChanTest.Fm10bChoiceCases.alternating_of_chain _ (by decide), joinedOfChain (by decide), ?_, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · intro h
    have hc := (paired counterRow).mp h 0 (by decide)
    exact (by decide : ¬ (counterRow.upper ⟨0,by decide⟩).zigEnd =
      (counterRow.upper ⟨1,by decide⟩).zigStart) hc

/-- 由 `O4Witness` 否证 `O4Claim`。 -/
theorem O4Counter : ¬ O4Claim :=
  fun h => O4Witness.2.2.2 (h Nat counterXs 2 counterRow O4Witness.1 O4Witness.2.1 O4Witness.2.2.1)

private theorem singletonCoarse {i : Nat} (hi : i < xs.length) :
    BlockRule.coarsen xs i (i+1) .firstSegment = some xs[i] := by
  have hj : i+1 ≤ xs.length := by omega
  obtain ⟨tail, ht⟩ := firstExtract (xs := xs) (Nat.lt_succ_self i) hj
  have hlen : (xs.extract i (i+1)).length = 1 := by simp; omega
  have hz : tail = [] := by simpa [ht] using hlen
  simp [BlockRule.coarsen, hj, ht, hz, CoarseDirPolicy.dirOf, hullInterval]

private theorem singletonEnds (r : CutRow xs m) (i : Fin m) (hc : r.cut (i+1) = r.cut i+1) :
    (r.upper i).zigStart = (r.first i).zigStart ∧ (r.upper i).zigEnd = (r.last i).zigEnd := by
  have hp := r.strict i i.isLt
  have hb := r.bounded (i+1) (by omega)
  have hs := r.coarsened i
  rw [hc, singletonCoarse (by omega)] at hs
  have he : r.cut (i+1)-1 = r.cut i := by omega
  have hf : r.first i = r.last i := by simp [CutRow.first, CutRow.last, he]
  rw [← Option.some.inj hs, ← hf]
  exact ⟨rfl,rfl⟩

/-- 反例长度最小性：底层少于 4 段时，若底层共端且 `AllOdd r`，则粗化后的上层行必满足 `Joined`。 -/
theorem O4Minimal (r : CutRow xs m) (hj : Joined xs) (ho : AllOdd r) (hl : xs.length < 4) :
    Joined r.items := by
  rw [Joined,paired]
  intro i hi
  have h₁ := r.strict i (by omega)
  have h₂ := r.strict (i+1) hi
  have h₃ := r.bounded (i+1+1) (by omega)
  have o₁ := ho i (by omega)
  have o₂ := ho (i+1) hi
  have hc₁ : r.cut (i+1) = r.cut i+1 := by omega
  have hc₂ : r.cut (i+1+1) = r.cut (i+1)+1 := by omega
  rw [(singletonEnds r ⟨i,by omega⟩ hc₁).2, (singletonEnds r ⟨i+1,hi⟩ hc₂).1]
  exact O3 r hj i hi

/-- 充分条件：在底层共端与 `HullAtEnds r` 下，粗化后的上层行满足 `Joined`。 -/
theorem O4Sufficient (r : CutRow xs m) (hj : Joined xs) (he : HullAtEnds r) :
    Joined r.items := by
  rw [Joined, paired]
  intro i hi
  rw [(he ⟨i,by omega⟩).2, (he ⟨i+1,hi⟩).1]
  exact O3 r hj i hi

/-- 底层交替且共端，并满足 `OddNonfinal r` 与 `HullAtEnds r` 时，上层行同时保持交替与共端。 -/
theorem O5 (r : CutRow xs m) (ha : Alternating xs) (hj : Joined xs)
    (ho : OddNonfinal r) (he : HullAtEnds r) : Alternating r.items ∧ Joined r.items :=
  ⟨(O1 r ha).mpr ho, O4Sufficient r hj he⟩

/-- 在 `O5` 条件下，上层行 `r.items` 上 `fixedFirstPairThirdControl` 与 `Center.thirdAt` 逐点相等。 -/
theorem O5B3 (r : CutRow xs m) (ha : Alternating xs) (hj : Joined xs)
    (ho : OddNonfinal r) (he : HullAtEnds r) (z : Center P) (d : Dir) (k : Nat) :
    fixedFirstPairThirdControl z d r.items k = z.thirdAt d r.items k :=
  B3 z d r.items k (O5 r ha hj ho he).1 (O5 r ha hj ho he).2

end ChanTest.Fm10bParity

module

public import Chan.Defs.Level.Canonical
public import Chan.Proofs.CanonicalTowerBase
public import Chan.Defs.Limits.Liveness

/-!
# WF1M9RevLive：#2754 第 7 项完成块流活性定理的证明（m9b，修订工位；草稿，不冻结）

`BlockId` 至 `SettledPrefixUnbounded` 的定义逐字复制自 `Scratch/WF1M9RevRule.lean`（脚本按行截取）。
读数器取第 `d` 行从行首起每块都 `Settled` 的最长前缀（经典选择，不可计算）；`sound`、`prefix_mono`、`chained`、
`anchored` 由规范塔切点唯一、塔行严格递增且从 0 起直接得到。主文件中同名定理以 `sorry` 占位。
-/

@[expose] public section

namespace Scratch.WF1M9RevLive

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower

universe u

variable {P : Type u} [LinearOrder P]

/-- 跨前缀、跨层不变的块身份：层深与底层原始坐标下的左闭右开边界。 -/
structure BlockId where
  depth : Nat
  first : Nat
  stop : Nat
  deriving DecidableEq

/-- 切点表第 `b.depth` 行含相邻切点 `b.first, b.stop`。 -/
def InCanonRow (cuts : List (List Nat)) (b : BlockId) : Prop :=
  ∃ row, cuts[b.depth]? = some row ∧ (b.first, b.stop) ∈ row.zip row.tail

/-- 观察式稳定：块在历史 `h` 的一切延拓（含 `h` 自身）的规范塔里都在。 -/
def Settled (rule : BlockRule.{u}) (dir : CoarseDirPolicy) (extract : History P → AltSeq P)
    (h : History P) (b : BlockId) : Prop :=
  ∀ h', h <+: h' → ∀ t : LocalCanonicalDecomp rule dir (extract h'), InCanonRow t.val.cuts b

/-- 统一完成块流形状（接口复核候选，层深作第一参数，与受锁 `StageReader` 一致）：
读数随前缀延长只在尾部追加，同层首尾相接，首块从原始坐标 0 起。 -/
structure BlockStream (A : Type u) where
  confirmedOn : Nat → History A → List (Nat × Nat)
  prefix_mono : ∀ d h t, confirmedOn d h <+: confirmedOn d (h ++ t)
  chained : ∀ d h, (confirmedOn d h).IsChain (fun p q => p.2 = q.1)
  anchored : ∀ d h p, (confirmedOn d h).head? = some p → p.1 = 0

/-- 读出的块都观察式稳定（独立命题，不进结构体）。 -/
def BlockStream.SoundFor (S : BlockStream P) (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extract : History P → AltSeq P) : Prop :=
  ∀ d h, ∀ q ∈ S.confirmedOn d h, Settled rule dir extract h ⟨d, q.1, q.2⟩

/-- m9b 的完成块流 = 满足 `SoundFor` 的统一块流。 -/
abbrev CompletedBlockStream (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extract : History P → AltSeq P) :=
  { S : BlockStream P // S.SoundFor rule dir extract }

/-- 活性前提（只读观察稳定性）：沿无限路径，第 `d` 行从行首起连续稳定的块数无界。 -/
def SettledPrefixUnbounded (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extract : History P → AltSeq P) (x : InfPath P) (d : Nat) : Prop :=
  ∀ N, ∃ n row, (∀ t : LocalCanonicalDecomp rule dir (extract (prefixOf x n)), t.val.cuts[d]? = some row) ∧
    N < row.length ∧ ∀ k < N, ∀ a b, row[k]? = some a → row[k+1]? = some b →
      Settled rule dir extract (prefixOf x n) ⟨d, a, b⟩


/-! ## 列表辅助引理 -/

/-- 相邻切点对。 -/
def pairs (row : List Nat) : List (Nat × Nat) := row.zip row.tail

theorem mem_takeWhile_imp' {α : Type _} {p : α → Bool} : ∀ {l : List α} {x : α},
    x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: l, x, h => by
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha] at h
      rcases List.mem_cons.mp h with rfl | h'
      · exact ha
      · exact mem_takeWhile_imp' h'
    · rw [List.takeWhile_cons_of_neg ha] at h
      simp at h

theorem prefix_takeWhile {α : Type _} (p : α → Bool) : ∀ (L M : List α), L <+: M →
    (∀ q ∈ L, p q = true) → L <+: M.takeWhile p
  | [], _, _, _ => List.nil_prefix
  | a :: L, M, hLM, hp => by
    obtain ⟨M', rfl⟩ : ∃ M', M = a :: M' := by
      obtain ⟨t, ht⟩ := hLM
      exact ⟨L ++ t, ht.symm⟩
    have hL : L <+: M' := (List.prefix_cons_inj a).mp hLM
    have ha : p a = true := hp a (by simp)
    rw [List.takeWhile_cons_of_pos ha]
    exact (List.prefix_cons_inj a).mpr
      (prefix_takeWhile p L M' hL (fun q hq => hp q (List.mem_cons_of_mem a hq)))

theorem isChain_of_append {α : Type _} {R : α → α → Prop} : ∀ (l t : List α),
    (l ++ t).IsChain R → l.IsChain R
  | [], _, _ => List.IsChain.nil
  | [a], _, _ => List.IsChain.singleton a
  | a :: b :: l, t, h => by
    simp only [List.cons_append, List.isChain_cons_cons] at h ⊢
    exact ⟨h.1, isChain_of_append (b :: l) t (by simpa using h.2)⟩

theorem isChain_of_prefix {α : Type _} {R : α → α → Prop} {l l' : List α} (h : l.IsChain R)
    (hp : l' <+: l) : l'.IsChain R := by
  obtain ⟨t, rfl⟩ := hp
  exact isChain_of_append l' t h

theorem pairs_chain : ∀ row : List Nat, (pairs row).IsChain (fun p q => p.2 = q.1)
  | [] => List.IsChain.nil
  | [_] => List.IsChain.nil
  | [_, _] => List.IsChain.singleton _
  | a :: b :: c :: l => by
    have h1 : pairs (a :: b :: c :: l) = (a, b) :: (b, c) :: pairs (c :: l) := rfl
    have h2 : pairs (b :: c :: l) = (b, c) :: pairs (c :: l) := rfl
    rw [h1, List.isChain_cons_cons]
    refine ⟨rfl, ?_⟩
    rw [← h2]
    exact pairs_chain (b :: c :: l)

theorem lt_of_mem_chain : ∀ (c : Nat) (rest : List Nat), (c :: rest).IsChain (· < ·) → ∀ x ∈ rest, c < x
  | _, [], _, x, hx => by simp at hx
  | c, r :: rest, h, x, hx => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (lt_of_mem_chain r rest h.2 x hx')

theorem lt_of_mem_pairs : ∀ (row : List Nat), row.IsChain (· < ·) → ∀ q ∈ pairs row, q.1 < q.2
  | [], _, q, hq => by simp [pairs] at hq
  | [_], _, q, hq => by simp [pairs] at hq
  | a :: b :: l, h, q, hq => by
    rw [List.isChain_cons_cons] at h
    have he : pairs (a :: b :: l) = (a, b) :: pairs (b :: l) := rfl
    rw [he] at hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact h.1
    · exact lt_of_mem_pairs (b :: l) h.2 q hq'

theorem ge_of_chain : ∀ (L : List (Nat × Nat)) (s : Nat), L.IsChain (fun p q => p.2 = q.1) →
    (∀ q ∈ L, q.1 < q.2) → (∀ q, L.head? = some q → s ≤ q.1) → ∀ q ∈ L, s ≤ q.1
  | [], _, _, _, _, q, hq => by simp at hq
  | [a], _, _, _, hh, q, hq => by
    simp at hq
    subst hq
    exact hh _ rfl
  | a :: b :: L, s, hc, hlt, hh, q, hq => by
    rw [List.isChain_cons_cons] at hc
    have ha : s ≤ a.1 := hh a rfl
    have hab : a.1 < a.2 := hlt a (by simp)
    have h1 := hc.1
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ha
    · refine ge_of_chain (b :: L) s hc.2 (fun q hq => hlt q (List.mem_cons_of_mem a hq)) ?_ q hq'
      intro q' hq'
      simp at hq'
      subst hq'
      omega

theorem prefix_pairs : ∀ (L : List (Nat × Nat)) (c : Nat) (rest : List Nat),
    (c :: rest).IsChain (· < ·) → L.IsChain (fun p q => p.2 = q.1) → (∀ q ∈ L, q.1 < q.2) →
    (∀ q, L.head? = some q → q.1 = c) → (∀ q ∈ L, q ∈ pairs (c :: rest)) → L <+: pairs (c :: rest)
  | [], _, _, _, _, _, _, _ => List.nil_prefix
  | (q1, q2) :: L', c, rest, hrow, hc, hlt, hh, hmem => by
    have hq1 : q1 = c := hh (q1, q2) rfl
    subst hq1
    cases rest with
    | nil => exact absurd (hmem (q1, q2) (by simp)) (by simp [pairs])
    | cons r rest' =>
      rw [List.isChain_cons_cons] at hrow
      have hcr : q1 < r := hrow.1
      have hgt : ∀ x ∈ r :: rest', q1 < x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hcr
        · exact lt_trans hcr (lt_of_mem_chain r rest' hrow.2 x hx')
      have hpe : pairs (q1 :: r :: rest') = (q1, r) :: pairs (r :: rest') := rfl
      have hm := hmem (q1, q2) (by simp)
      rw [hpe] at hm
      have hq2 : q2 = r := by
        rcases List.mem_cons.mp hm with h | h
        · exact (Prod.mk.inj h).2
        · have := hgt q1 (List.of_mem_zip h).1
          omega
      subst hq2
      rw [hpe]
      refine (List.prefix_cons_inj (q1, q2)).mpr ?_
      have hc' : L'.IsChain (fun p q => p.2 = q.1) := isChain_of_append [(q1, q2)] L' (by simpa using hc) |> fun _ => by
        cases L' with
        | nil => exact List.IsChain.nil
        | cons b L'' => exact (List.isChain_cons_cons.mp hc).2
      have hlt' : ∀ q ∈ L', q.1 < q.2 := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
      have hh' : ∀ q, L'.head? = some q → q.1 = q2 := by
        intro q hq
        cases L' with
        | nil => simp at hq
        | cons b L'' =>
          simp at hq
          subst hq
          exact (List.isChain_cons_cons.mp hc).1.symm
      have hge := ge_of_chain L' q2 hc' hlt' (fun q hq => (hh' q hq).symm ▸ le_refl q2)
      refine prefix_pairs L' q2 rest' hrow.2 hc' hlt' hh' ?_
      intro q hq
      have hm2 := hmem q (List.mem_cons_of_mem _ hq)
      rw [hpe] at hm2
      rcases List.mem_cons.mp hm2 with h | h
      · have h1 := hge q hq
        rw [h] at h1
        simp at h1
        omega
      · exact h

theorem head_takeWhile_pairs {p : Nat × Nat → Bool} {row : List Nat} (h0 : row.head? = some 0) :
    ∀ q, ((pairs row).takeWhile p).head? = some q → q.1 = 0 := by
  intro q hq
  rcases row with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at h0
  · simp [pairs] at hq
  · simp at h0
    subst h0
    have he : pairs (0 :: b :: l) = (0, b) :: pairs (b :: l) := rfl
    rw [he, List.takeWhile_cons] at hq
    split at hq
    · simp at hq
      subst hq
      rfl
    · simp at hq

theorem le_length_takeWhile {α : Type _} (p : α → Bool) : ∀ (l : List α) (N : Nat), N ≤ l.length →
    (∀ k < N, ∀ q, l[k]? = some q → p q = true) → N ≤ (l.takeWhile p).length
  | _, 0, _, _ => Nat.zero_le _
  | [], _ + 1, hN, _ => by simp at hN
  | a :: l, N + 1, hN, hp => by
    have ha : p a = true := hp 0 (by omega) a rfl
    rw [List.takeWhile_cons_of_pos ha, List.length_cons]
    have := le_length_takeWhile p l N (by simp at hN; omega)
      (fun k hk q hq => hp (k + 1) (by omega) q (by simpa using hq))
    omega

/-! ## 塔行与读数器 -/

section Live

variable {rule : BlockRule.{u}} {dir : CoarseDirPolicy} {extract : History P → AltSeq P}

open Classical

theorem row_props {base : AltSeq P} (t : LevelTower rule dir base) {d : Nat} {row : List Nat}
    (h : t.cuts[d]? = some row) : row.IsChain (· < ·) ∧ row.head? = some 0 := by
  unfold LevelTower.cuts at h
  rw [List.getElem?_map] at h
  cases hc : t.partition.rows[d]? with
  | none => rw [hc] at h; cases h
  | some cc =>
    rw [hc] at h
    simp at h
    subst h
    exact ⟨cc.increasing, t.anchored cc (List.mem_of_getElem? hc)⟩

theorem settled_mono {h h' : History P} {b : BlockId} (hs : Settled rule dir extract h b)
    (hh : h <+: h') : Settled rule dir extract h' b :=
  fun h'' hh'' t => hs h'' (hh.trans hh'') t

/-- 给定切点表时，第 `d` 行从行首起每块都稳定的最长前缀。 -/
noncomputable def rowRead (rule : BlockRule.{u}) (dir : CoarseDirPolicy) (extract : History P → AltSeq P)
    (h : History P) (d : Nat) (cuts : List (List Nat)) : List (Nat × Nat) :=
  match cuts[d]? with
  | some row => (pairs row).takeWhile (fun q => decide (Settled rule dir extract h ⟨d, q.1, q.2⟩))
  | none => []

/-- 读数器：取历史 `h` 上任一规范塔（切点唯一，选哪座都一样）的 `rowRead`。 -/
noncomputable def settledRead (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extract : History P → AltSeq P) (d : Nat) (h : History P) : List (Nat × Nat) :=
  if hx : Nonempty (LocalCanonicalDecomp rule dir (extract h)) then
    rowRead rule dir extract h d (Classical.choice hx).val.cuts
  else []

theorem settledRead_eq {h : History P} (t : LocalCanonicalDecomp rule dir (extract h)) (d : Nat) :
    settledRead rule dir extract d h = rowRead rule dir extract h d t.val.cuts := by
  unfold settledRead
  split
  · rename_i hx
    have hcu : (Classical.choice hx).val.cuts = t.val.cuts := sameCuts_of_localCanonicalDecomp _ _
    rw [hcu]
  · rename_i hx
    exact absurd ⟨t⟩ hx

theorem rowRead_some {h : History P} {d : Nat} {cuts : List (List Nat)} {row : List Nat}
    (hrow : cuts[d]? = some row) :
    rowRead rule dir extract h d cuts =
      (pairs row).takeWhile (fun q => decide (Settled rule dir extract h ⟨d, q.1, q.2⟩)) := by
  unfold rowRead
  rw [hrow]

theorem rowRead_none {h : History P} {d : Nat} {cuts : List (List Nat)} (hrow : cuts[d]? = none) :
    rowRead rule dir extract h d cuts = [] := by
  unfold rowRead
  rw [hrow]

theorem rowRead_settled {h : History P} {d : Nat} {cuts : List (List Nat)} :
    ∀ q ∈ rowRead rule dir extract h d cuts, Settled rule dir extract h ⟨d, q.1, q.2⟩ := by
  intro q hq
  cases hrow : cuts[d]? with
  | none => rw [rowRead_none hrow] at hq; simp at hq
  | some row =>
    rw [rowRead_some hrow] at hq
    have hd := mem_takeWhile_imp' hq
    simp only [decide_eq_true_eq] at hd
    exact hd

theorem rowRead_chain {h : History P} (T : LocalCanonicalDecomp rule dir (extract h)) (d : Nat) :
    (rowRead rule dir extract h d T.val.cuts).IsChain (fun p q => p.2 = q.1) := by
  cases hrow : T.val.cuts[d]? with
  | none => rw [rowRead_none hrow]; exact List.IsChain.nil
  | some row =>
    rw [rowRead_some hrow]
    exact isChain_of_prefix (pairs_chain row) (List.takeWhile_prefix _)

theorem rowRead_head {h : History P} (T : LocalCanonicalDecomp rule dir (extract h)) (d : Nat) :
    ∀ q, (rowRead rule dir extract h d T.val.cuts).head? = some q → q.1 = 0 := by
  intro q hq
  cases hrow : T.val.cuts[d]? with
  | none => rw [rowRead_none hrow] at hq; simp at hq
  | some row =>
    rw [rowRead_some hrow] at hq
    exact head_takeWhile_pairs (row_props T.val hrow).2 q hq

theorem rowRead_prefix {h h' : History P} (hh : h <+: h') (d : Nat)
    (T : LocalCanonicalDecomp rule dir (extract h)) (T' : LocalCanonicalDecomp rule dir (extract h')) :
    rowRead rule dir extract h d T.val.cuts <+: rowRead rule dir extract h' d T'.val.cuts := by
  have hset := rowRead_settled (rule := rule) (dir := dir) (extract := extract) (h := h) (d := d)
    (cuts := T.val.cuts)
  have hhead := rowRead_head T d
  cases hrow : T.val.cuts[d]? with
  | none => rw [rowRead_none hrow]; exact List.nil_prefix
  | some row =>
    obtain ⟨hinc, _⟩ := row_props T.val hrow
    rw [rowRead_some hrow] at hset hhead ⊢
    generalize hLd : (pairs row).takeWhile
      (fun q => decide (Settled rule dir extract h ⟨d, q.1, q.2⟩)) = L at hset hhead ⊢
    have hpre : L <+: pairs row := by rw [← hLd]; exact List.takeWhile_prefix _
    cases L with
    | nil => exact List.nil_prefix
    | cons q0 L' =>
      obtain ⟨row', hrow', -⟩ := hset q0 (by simp) h' hh T'
      rw [rowRead_some hrow']
      obtain ⟨hinc', h0'⟩ := row_props T'.val hrow'
      obtain ⟨rest, hrest⟩ : ∃ rest, row' = 0 :: rest := by
        cases row' with
        | nil => simp at h0'
        | cons a rest =>
          simp at h0'
          exact ⟨rest, by rw [h0']⟩
      subst hrest
      apply prefix_takeWhile
      · apply prefix_pairs _ 0 rest hinc'
        · exact isChain_of_prefix (pairs_chain row) hpre
        · intro q hq
          exact lt_of_mem_pairs row hinc q (hpre.subset hq)
        · exact hhead
        · intro q hq
          obtain ⟨row'', hrow'', hmem⟩ := hset q hq h' hh T'
          rw [hrow'] at hrow''
          cases hrow''
          exact hmem
      · intro q hq
        exact decide_eq_true (settled_mono (hset q hq) hh)

theorem rowRead_len {h : History P} {d : Nat} {row : List Nat} {N : Nat}
    (T : LocalCanonicalDecomp rule dir (extract h)) (hrow : T.val.cuts[d]? = some row)
    (hlen : N < row.length)
    (hset : ∀ k < N, ∀ a b, row[k]? = some a → row[k+1]? = some b →
      Settled rule dir extract h ⟨d, a, b⟩) :
    N ≤ (rowRead rule dir extract h d T.val.cuts).length := by
  rw [rowRead_some hrow]
  apply le_length_takeWhile
  · simp [pairs]
    omega
  · intro k hk q hq
    have hz := List.getElem?_zip_eq_some.mp hq
    rw [List.getElem?_tail] at hz
    exact decide_eq_true (hset k hk q.1 q.2 hz.1 hz.2)

end Live

/-! ## 第 7 项主定理 -/

/-- [U，接口定理] 完成块流的存在与活性（数学复核改写）。（已证） -/
theorem completedBlockStream_live (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extract : History P → AltSeq P) (hd : DeterministicRule rule) (hm : MinThree rule) :
    ∃ S : CompletedBlockStream rule dir extract, ∀ x d, SettledPrefixUnbounded rule dir extract x d →
      ∀ N, ∃ n, N ≤ (S.val.confirmedOn d (prefixOf x n)).length := by
  have hex : ∀ h : History P, Nonempty (LocalCanonicalDecomp rule dir (extract h)) := fun h => by
    obtain ⟨a, _⟩ := localCanonical_exists_unique (dir := dir) (base := extract h) hd (hm (A := P))
    exact ⟨a⟩
  let S : BlockStream P :=
    { confirmedOn := fun d h => settledRead rule dir extract d h
      prefix_mono := fun d h t => by
        show settledRead rule dir extract d h <+: settledRead rule dir extract d (h ++ t)
        obtain ⟨T⟩ := hex h
        obtain ⟨T'⟩ := hex (h ++ t)
        rw [settledRead_eq T, settledRead_eq T']
        exact rowRead_prefix (List.prefix_append h t) d T T'
      chained := fun d h => by
        show (settledRead rule dir extract d h).IsChain (fun p q => p.2 = q.1)
        obtain ⟨T⟩ := hex h
        rw [settledRead_eq T]
        exact rowRead_chain T d
      anchored := fun d h q hq => by
        obtain ⟨T⟩ := hex h
        have hq' : (rowRead rule dir extract h d T.val.cuts).head? = some q := by
          rw [← settledRead_eq T]
          exact hq
        exact rowRead_head T d q hq' }
  refine ⟨⟨S, fun d h q hq => ?_⟩, fun x d hlive N => ?_⟩
  · obtain ⟨T⟩ := hex h
    have hq' : q ∈ rowRead rule dir extract h d T.val.cuts := by
      rw [← settledRead_eq T]
      exact hq
    exact rowRead_settled q hq'
  · obtain ⟨n, row, hrow, hlen, hset⟩ := hlive N
    obtain ⟨T⟩ := hex (prefixOf x n)
    refine ⟨n, ?_⟩
    show N ≤ (settledRead rule dir extract d (prefixOf x n)).length
    rw [settledRead_eq T]
    exact rowRead_len T (hrow T) hlen hset

end Scratch.WF1M9RevLive

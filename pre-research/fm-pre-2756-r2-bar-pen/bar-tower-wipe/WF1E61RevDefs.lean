module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Limits.Liveness

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# WF1E61RevDefs：FM-61（#2756）接口层候选的 Defs-only 过检件（修订合稿工位，本机草稿，不入库）

本文件只导入 `Chan.Defs` 下的锁定模块（`Chan.Defs.Base.Instance`、`Chan.Defs.Limits.Liveness`），
正文与 `Scratch/WF1E61RevExec.lean`「接口层候选」一节逐字相同（同一片段文件拼接），
用来证明这些声明可整体落在 `Chan/Defs`（`decl` 角色、可入声明锁），不需要 `Chan.Proofs` 或 `Chan.Exec`。
-/

@[expose] public section

/-! ## 接口层候选（decl 角色，本节只依赖 `Chan.Defs`）

目标布局（候选，不冻结）：`HistoryFeed`、四个适配、`BaseLaws`、接口性质（`OneStepWipe`、`NeverErases` 等）
放 `Chan/Defs/Base/Feed.lean`（命名空间 `Chan.Defs.Base`）；`CanonicalUniqueSpecAt`、`StageReaderAt`、
`CompletedBlockStreamAt`、`BasePrefixStableAt` 与可执行塔原语 `ruleWinners`、`ruleWalk`、`ruleRow`
放 `Chan/Defs/Limits/BlockStream.lean`（命名空间 `Chan.Defs.Limits`），走 `decl` PR，与 #2754 共审。
`Scratch/WF1E61RevDefs.lean` 只导入 `Chan.Defs` 模块，以同一文本单独过检；本草稿为单文件检查仍放在 `Chan.Exec`。

标签口径（沿用 #2753）：U 指块规则全称；不涉块规则、对一切笔规则、破平与包含策略成立的记「U（笔层全称）」；
只对某个基底实例全称的记「U（基底名）」；R 只用于规则或参数受限；M 为具体模型或见证族；N 为不涉缠论规则的纯框架陈述。 -/

namespace Chan.Exec

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path Chan.Defs.Level Chan.Defs.Limits

universe u v

section Feed

variable {P : Type u} [LinearOrder P] {tag : BaseTag}

/-- `History` 前缀流适配：原子类型、前缀封闭的合法性与喂入。异构输入（如逐笔的严格增时子类型）
由 `legal` 承担。#2709 所说的输出共端律 `IsZigzagAlt` 不入接口。 -/
structure HistoryFeed (b : BaseInterface tag P) where
  Atom : Type u
  legal : History Atom → Bool
  legal_nil : legal [] = true
  legal_prefix : ∀ h t, legal (h ++ t) = true → legal h = true
  feed : (h : History Atom) → legal h = true → b.Input

/-- 前缀读数：不合法历史读空列。 -/
def HistoryFeed.outSeq {b : BaseInterface tag P} (F : HistoryFeed b) (h : History F.Atom) : AltSeq P :=
  if hl : F.legal h = true then (b.build (F.feed h hl)).seq else ⟨[], .nil⟩

/-- 线段基底的平凡适配。 -/
def segmentFeed (policy : InitIncludePolicy) (r : PenRule) (start : Nat) (cfg : SegRuleConfig) :
    HistoryFeed (segmentBase (P := P) policy r start cfg) where
  Atom := Bar P
  legal _ := true
  legal_nil := rfl
  legal_prefix _ _ _ := rfl
  feed h _ := h

/-- 分型直连基底的适配。 -/
def fractalDirectFeed (policy : InitIncludePolicy) : HistoryFeed (fractalDirectBase (P := P) policy) where
  Atom := Bar P
  legal _ := true
  legal_nil := rfl
  legal_prefix _ _ _ := rfl
  feed h _ := h

/-- K 线重叠基底的适配。 -/
def klineOverlapFeed (policy : InitIncludePolicy) : HistoryFeed (klineOverlapBase (P := P) policy) where
  Atom := Bar P
  legal _ := true
  legal_nil := rfl
  legal_prefix _ _ _ := rfl
  feed h _ := h

/-- 逐笔基底的适配：合法即成交下标严格递增；前缀封闭由链的左截取给出。 -/
def tickFeed : HistoryFeed (tickBase (P := P)) where
  Atom := Tick P
  legal h := decide (h.IsChain (fun a b => a.time < b.time))
  legal_nil := by simp
  legal_prefix h t ht := by
    simp only [decide_eq_true_eq] at ht ⊢
    exact ht.left_of_append
  feed h hl := (⟨h, of_decide_eq_true hl⟩ : { ts : List (Tick P) // ts.IsChain (fun a b => a.time < b.time) })

/-- 候选接口律（只收四种基底都满足的一条）：空历史读空列。 -/
structure BaseLaws {b : BaseInterface tag P} (F : HistoryFeed b) : Prop where
  empty : (F.outSeq []).items = []

/-- 前缀读数的第 `j` 段。 -/
def HistoryFeed.segAt {b : BaseInterface tag P} (F : HistoryFeed b) (h : History F.Atom) (j : Nat) :
    Option (Seg P) :=
  (F.outSeq h).items[j]?

/-- 单步抹空（接口性质，取代起草件 `ErasesAfterDelay`）：对任意 `k`，有合法历史 `h` 与一个原子 `a`，
`h` 上已有至少 `k` 段，追加 `a` 后整列读空。量的是段数，不是原子个数，所以不受口吃影响。 -/
def OneStepWipe {b : BaseInterface tag P} (F : HistoryFeed b) : Prop :=
  ∀ k, ∃ (h : History F.Atom) (a : F.Atom), F.legal (h ++ [a]) = true ∧
    k ≤ (F.outSeq h).items.length ∧ (F.outSeq (h ++ [a])).items = []

/-- 一旦非空，永不变空（接口性质）。 -/
def NeverErases {b : BaseInterface tag P} (F : HistoryFeed b) : Prop :=
  ∀ h t, F.legal (h ++ t) = true → (F.outSeq h).items ≠ [] → (F.outSeq (h ++ t)).items ≠ []

/-- 出现过一次抹空：某合法历史的某个前缀上有第 0 段，整列却读空。 -/
def ErasesOnce {b : BaseInterface tag P} (F : HistoryFeed b) : Prop :=
  ∃ (h : History F.Atom) (L : Nat), F.legal h = true ∧ (F.segAt (h.take L) 0).isSome ∧ (F.outSeq h).items = []

/-- 任一合法历史都可被某个延拓抹空（反例先行 T9 的猜想形状；只登记，不是票面待证项）。 -/
def UniversallyErasable {b : BaseInterface tag P} (F : HistoryFeed b) : Prop :=
  ∀ h, F.legal h = true → ∃ t, F.legal (h ++ t) = true ∧ (F.outSeq (h ++ t)).items = []

/-- [退役，保留只为陈述其缺陷] 起草件 `ErasesAfterDelay` 原式。`d` 只是前缀长减 `i + 1`，`i` 不受约束；
见 `erasesAfterDelay_iff_prefixLength` 与 `erasesAfterDelay_of_stutterNeutral`。 -/
def ErasesAfterDelay {b : BaseInterface tag P} (F : HistoryFeed b) : Prop :=
  ∀ k, ∃ (h : History F.Atom) (i d : Nat), F.legal h = true ∧ k ≤ d ∧ i + d < h.length ∧
    (F.segAt (h.take (i + d + 1)) 0).isSome ∧ (F.outSeq h).items = []

/-- [退役，保留只为陈述其缺陷] 反例先行建议的 `ErasesAfterSurvival` 原式（按原子个数计存活）。
见 `erasesAfterSurvival_of_stutterNeutral`：一次抹空加一处口吃即可满足。 -/
def ErasesAfterSurvival {b : BaseInterface tag P} (F : HistoryFeed b) : Prop :=
  ∀ k, ∃ (h : History F.Atom) (i d : Nat), F.legal h = true ∧ k ≤ d ∧ i + d < h.length ∧
    (∀ e ≤ d, (F.segAt (h.take (i + e + 1)) 0).isSome) ∧ (F.outSeq h).items = []

/-- 口吃中性：在 `pre ++ a :: post` 的 `a` 之后插入任意 `q` 个 `a`，合法性与段数都不变。 -/
def StutterNeutral {b : BaseInterface tag P} (F : HistoryFeed b) (pre : History F.Atom) (a : F.Atom)
    (post : History F.Atom) : Prop :=
  ∀ q, F.legal (pre ++ a :: (List.replicate q a ++ post)) = F.legal (pre ++ a :: post) ∧
    (F.outSeq (pre ++ a :: (List.replicate q a ++ post))).items.length = (F.outSeq (pre ++ a :: post)).items.length

/-- [N] 第 0 段存在等价于读数非空。 -/
theorem HistoryFeed.segAt_zero_isSome_iff {b : BaseInterface tag P} (F : HistoryFeed b) (h : History F.Atom) :
    (F.segAt h 0).isSome = true ↔ (F.outSeq h).items ≠ [] := by
  unfold HistoryFeed.segAt
  cases (F.outSeq h).items with
  | nil => simp
  | cons x xs => simp

/-- [N] 起草件 `ErasesAfterDelay` 的「延迟」只是前缀长度：它等价于「对任意 `k`，有一个长于 `k` 的前缀
有第 0 段而整列读空」。文档串原称「该前缀至少比整列短 `k` 根」，公式并不表达这一条。 -/
theorem erasesAfterDelay_iff_prefixLength {b : BaseInterface tag P} (F : HistoryFeed b) :
    ErasesAfterDelay F ↔ ∀ k, ∃ (h : History F.Atom) (L : Nat), F.legal h = true ∧ k < L ∧
      (F.segAt (h.take L) 0).isSome ∧ (F.outSeq h).items = [] := by
  constructor
  · intro hd k
    obtain ⟨h, i, d, hl, hk, _, hs, he⟩ := hd k
    exact ⟨h, i + d + 1, hl, by omega, hs, he⟩
  · intro hp k
    obtain ⟨h, L, hl, hk, hs, he⟩ := hp k
    have hlt : L < h.length := by
      by_contra hge
      rw [List.take_of_length_le (by omega)] at hs
      exact ((F.segAt_zero_isSome_iff h).mp hs) he
    refine ⟨h, 0, L - 1, hl, by omega, by omega, ?_, he⟩
    have e : 0 + (L - 1) + 1 = L := by omega
    rw [e]
    exact hs

/-- [N] 单步抹空蕴含出现过一次抹空。 -/
theorem erasesOnce_of_oneStepWipe {b : BaseInterface tag P} (F : HistoryFeed b) (hw : OneStepWipe F) :
    ErasesOnce F := by
  obtain ⟨h, a, hl, hk, he⟩ := hw 1
  refine ⟨h ++ [a], h.length, hl, ?_, he⟩
  rw [List.take_left' rfl]
  apply (F.segAt_zero_isSome_iff h).mpr
  intro hn
  rw [hn] at hk
  simp at hk

/-- [N] 原式延迟后撤销蕴含出现过一次抹空。 -/
theorem erasesOnce_of_erasesAfterDelay {b : BaseInterface tag P} (F : HistoryFeed b)
    (hd : ErasesAfterDelay F) : ErasesOnce F := by
  obtain ⟨h, i, d, hl, _, _, hs, he⟩ := hd 0
  exact ⟨h, i + d + 1, hl, hs, he⟩

/-- [N] 存活版蕴含原式（取 `e = d`）。 -/
theorem erasesAfterDelay_of_erasesAfterSurvival {b : BaseInterface tag P} (F : HistoryFeed b)
    (hs : ErasesAfterSurvival F) : ErasesAfterDelay F := by
  intro k
  obtain ⟨h, i, d, hl, hk, hlt, hall, he⟩ := hs k
  exact ⟨h, i, d, hl, hk, hlt, hall d (le_refl d), he⟩

/-- [N] 永不变空排除任何一次抹空。 -/
theorem not_erasesOnce_of_neverErases {b : BaseInterface tag P} (F : HistoryFeed b) (hn : NeverErases F) :
    ¬ ErasesOnce F := by
  rintro ⟨h, L, hl, hs, he⟩
  have hl' : F.legal (h.take L ++ h.drop L) = true := by rw [List.take_append_drop]; exact hl
  have := hn (h.take L) (h.drop L) hl' ((F.segAt_zero_isSome_iff _).mp hs)
  rw [List.take_append_drop] at this
  exact this he

/-- [N] 推论：永不变空的基底既不单步抹空，也不满足两种退役形状。 -/
theorem not_oneStepWipe_of_neverErases {b : BaseInterface tag P} (F : HistoryFeed b) (hn : NeverErases F) :
    ¬ OneStepWipe F ∧ ¬ ErasesAfterDelay F ∧ ¬ ErasesAfterSurvival F :=
  ⟨fun hw => not_erasesOnce_of_neverErases F hn (erasesOnce_of_oneStepWipe F hw),
   fun hd => not_erasesOnce_of_neverErases F hn (erasesOnce_of_erasesAfterDelay F hd),
   fun hs => not_erasesOnce_of_neverErases F hn
     (erasesOnce_of_erasesAfterDelay F (erasesAfterDelay_of_erasesAfterSurvival F hs))⟩

/-- 列表引理：`replicate k a ++ post` 的前 `e ≤ k` 项是 `replicate e a`。 -/
theorem take_replicate_append {α : Type v} (a : α) (post : List α) :
    ∀ {e k : Nat}, e ≤ k → (List.replicate k a ++ post).take e = List.replicate e a
  | 0, _, _ => by simp
  | e + 1, 0, he => absurd he (by omega)
  | e + 1, k + 1, he => by
    rw [List.replicate_succ, List.cons_append, List.take_succ_cons,
      take_replicate_append a post (Nat.le_of_succ_le_succ he), List.replicate_succ]

/-- 列表引理：口吃历史长 `|pre| + e + 1` 的前缀就是口吃 `e` 次的 `pre ++ [a]`。 -/
theorem take_stutter {α : Type v} (pre : List α) (a : α) (post : List α) {e k : Nat} (he : e ≤ k) :
    (pre ++ a :: (List.replicate k a ++ post)).take (pre.length + e + 1) =
      pre ++ a :: (List.replicate e a ++ []) := by
  induction pre with
  | nil =>
    rw [List.nil_append, List.length_nil, Nat.zero_add, List.take_succ_cons, List.nil_append,
      List.append_nil, take_replicate_append a post he]
  | cons x xs ih =>
    rw [List.cons_append, List.length_cons, show xs.length + 1 + e + 1 = (xs.length + e + 1) + 1 by omega,
      List.take_succ_cons, ih, List.cons_append]

/-- [N] 口吃假象（存活版）：一次抹空，若抹空前那一段首次出现的位置 `a` 处口吃中性，则 `ErasesAfterSurvival` 成立。
所以按原子个数计的「存活」与「延迟」都只等价于「出现过一次抹空」，不承载 fm33 的延迟信息。 -/
theorem erasesAfterSurvival_of_stutterNeutral {b : BaseInterface tag P} (F : HistoryFeed b)
    (pre : History F.Atom) (a : F.Atom) (post : History F.Atom)
    (hl : F.legal (pre ++ a :: post) = true) (hseg : (F.outSeq (pre ++ [a])).items ≠ [])
    (hnil : (F.outSeq (pre ++ a :: post)).items = [])
    (hs : StutterNeutral F pre a post) (hs0 : StutterNeutral F pre a []) :
    ErasesAfterSurvival F := by
  intro k
  refine ⟨pre ++ a :: (List.replicate k a ++ post), pre.length, k, (hs k).1.trans hl, le_refl k, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  · intro e he
    rw [take_stutter pre a post he]
    apply (F.segAt_zero_isSome_iff _).mpr
    intro hn
    have hlen := (hs0 e).2
    rw [hn] at hlen
    exact hseg (List.eq_nil_of_length_eq_zero hlen.symm)
  · have hlen := (hs k).2
    rw [hnil] at hlen
    exact List.eq_nil_of_length_eq_zero hlen

/-- [N] 口吃假象（原式）：同一前提下起草件 `ErasesAfterDelay` 也成立。 -/
theorem erasesAfterDelay_of_stutterNeutral {b : BaseInterface tag P} (F : HistoryFeed b)
    (pre : History F.Atom) (a : F.Atom) (post : History F.Atom)
    (hl : F.legal (pre ++ a :: post) = true) (hseg : (F.outSeq (pre ++ [a])).items ≠ [])
    (hnil : (F.outSeq (pre ++ a :: post)).items = [])
    (hs : StutterNeutral F pre a post) (hs0 : StutterNeutral F pre a []) :
    ErasesAfterDelay F :=
  erasesAfterDelay_of_erasesAfterSurvival F
    (erasesAfterSurvival_of_stutterNeutral F pre a post hl hseg hnil hs hs0)

/-- 锁定 `CanonicalUniqueSpec` 的原子泛化版：抽取器的原子类型任意。 -/
def CanonicalUniqueSpecAt {A : Type v} (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extract : History A → AltSeq P) : Prop :=
  InterfaceLaws rule → ∀ h, ∃ a : LocalCanonicalDecomp rule dir (extract h),
    ∀ c : LocalCanonicalDecomp rule dir (extract h), a.val.sameCuts c.val

/-- [N] 泛化版在原子为价格时就是锁定版（定义相等），故只新增、不改锁。 -/
theorem canonicalUniqueSpecAt_eq_locked (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extract : History P → AltSeq P) :
    CanonicalUniqueSpecAt rule dir extract = CanonicalUniqueSpec rule dir extract := rfl

/-- 异构基底的规范唯一规格：泛化版代入 `F.outSeq`（#2709 第 3b 项「受锁接口层」缺口的具体位置）。 -/
def CanonicalUniqueSpecOn (rule : BlockRule.{u}) (dir : CoarseDirPolicy) {b : BaseInterface tag P}
    (F : HistoryFeed b) : Prop :=
  CanonicalUniqueSpecAt rule dir F.outSeq

/-- 锁定 `StageReader` 的原子泛化版。 -/
abbrev StageReaderAt (A : Type v) (P : Type u) [LinearOrder P] (rule : BlockRule.{u}) :=
  (depth : Nat) → History A → {d : Chan.Defs.Signal.Decomposition P // d.rule = rule ∧ d.depth = depth}

/-- [N] 泛化版在原子为价格时就是锁定版。 -/
theorem stageReaderAt_eq_locked (rule : BlockRule.{u}) : StageReaderAt P P rule = StageReader P rule := rfl

end Feed

section Blocks

variable {P : Type u} [LinearOrder P]

/-- 块身份（#2754 m9b `BlockId` 副本）：层深与底层段坐标下的左闭右开边界。 -/
structure BlockId where
  depth : Nat
  first : Nat
  stop : Nat
  deriving DecidableEq

/-- m9b `InCanonRow` 副本。 -/
def InCanonRow (cuts : List (List Nat)) (b : BlockId) : Prop :=
  ∃ row, cuts[b.depth]? = some row ∧ (b.first, b.stop) ∈ row.zip row.tail

/-- 完成块流（m9b `CompletedBlockStream` 的原子泛化版，字段照抄 m9b；取代起草件单层 `BlockStream`）。
坐标一律是 `extract h` 的段下标，`sound` 把块钉在一切延拓的局部规范塔上。 -/
structure CompletedBlockStreamAt {A : Type v} (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extract : History A → AltSeq P) where
  read : History A → Nat → List BlockId
  depthOk : ∀ h d, ∀ b ∈ read h d, b.depth = d
  sound : ∀ h d, ∀ b ∈ read h d, ∀ h', h <+: h' →
    ∀ t : LocalCanonicalDecomp rule dir (extract h'), InCanonRow t.val.cuts b
  monotone : ∀ h h' d, h <+: h' → read h d <+: read h' d
  chained : ∀ h d, (read h d).IsChain (fun a b => a.stop = b.first)
  anchored : ∀ h d b, (read h d).head? = some b → b.first = 0

/-- 异构基底的完成块流：直接代入 `F.outSeq`。 -/
abbrev CompletedBlockStreamOn {tag : BaseTag} {b : BaseInterface tag P} (rule : BlockRule.{u})
    (dir : CoarseDirPolicy) (F : HistoryFeed b) :=
  CompletedBlockStreamAt rule dir F.outSeq

/-- 起草件单层 `BlockStream.confirmedOn` 的形状：按层投影为坐标对。 -/
def CompletedBlockStreamAt.level {A : Type v} {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extract : History A → AltSeq P} (S : CompletedBlockStreamAt rule dir extract) (d : Nat)
    (h : History A) : List (Nat × Nat) :=
  (S.read h d).map fun b => (b.first, b.stop)

/-- [N] 投影保留起草件 `BlockStream.prefix_mono`。 -/
theorem CompletedBlockStreamAt.level_prefix_mono {A : Type v} {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extract : History A → AltSeq P} (S : CompletedBlockStreamAt rule dir extract) (d : Nat)
    (h t : History A) : S.level d h <+: S.level d (h ++ t) :=
  (S.monotone h (h ++ t) d (List.prefix_append h t)).map _

/-- [N] 投影保留起草件 `BlockStream.chained`。 -/
theorem CompletedBlockStreamAt.level_chained {A : Type v} {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extract : History A → AltSeq P} (S : CompletedBlockStreamAt rule dir extract) (d : Nat)
    (h : History A) : (S.level d h).IsChain (fun p q => p.2 = q.1) := by
  unfold CompletedBlockStreamAt.level
  exact List.isChain_map_of_isChain (fun b : BlockId => (b.first, b.stop)) (fun _ _ hab => hab)
    (S.chained h d)

/-- [N] 真空性：若任一历史都可被某个延拓抹空，且空底层有一座不含任何块的局部规范塔，
则任何可靠的完成块流在每个前缀、每层都读空。线段基底上若 `UniversallyErasable` 成立（T9），
K 线级可靠完成块流只能是空流。 -/
theorem CompletedBlockStreamAt.read_eq_nil_of_wipeable {A : Type v} {rule : BlockRule.{u}}
    {dir : CoarseDirPolicy} {extract : History A → AltSeq P} (S : CompletedBlockStreamAt rule dir extract)
    (hwipe : ∀ h, ∃ t, (extract (h ++ t)).items = [])
    (hcanon : ∀ s : AltSeq P, s.items = [] →
      ∃ c : LocalCanonicalDecomp rule dir s, ∀ b, ¬ InCanonRow c.val.cuts b)
    (h : History A) (d : Nat) : S.read h d = [] := by
  cases hr : S.read h d with
  | nil => rfl
  | cons b bs =>
    exfalso
    obtain ⟨t, ht⟩ := hwipe h
    obtain ⟨c, hc⟩ := hcanon (extract (h ++ t)) ht
    have hb : b ∈ S.read h d := by rw [hr]; exact List.mem_cons_self
    exact hc b (S.sound h d b hb (h ++ t) (List.prefix_append h t) c)

/-- m9b `BasePrefixStable` 的原子泛化版。 -/
def BasePrefixStableAt {A : Type v} (extract : History A → AltSeq P) (lag : Nat) : Prop :=
  ∀ h h' : History A, h <+: h' →
    (extract h).items.take ((extract h).items.length - lag) <+: (extract h').items

/-- [N] 若任意长的段列都能被某个延拓抹空，则 m9b 的底层前缀稳定前提对一切 `lag` 为假。 -/
theorem not_basePrefixStable_of_erasable {A : Type v} (extract : History A → AltSeq P)
    (herase : ∀ k, ∃ h t, k < (extract h).items.length ∧ (extract (h ++ t)).items = [])
    (lag : Nat) : ¬ BasePrefixStableAt extract lag := by
  intro hs
  obtain ⟨h, t, hk, he⟩ := herase lag
  have hp := hs h (h ++ t) (List.prefix_append h t)
  rw [he] at hp
  rcases List.take_eq_nil_iff.mp (List.prefix_nil.mp hp) with h0 | h0
  · omega
  · rw [h0] at hk
    simp at hk

/-- 可执行塔原语（定义层，候选唯一原语）：占优块尾表，与 `Chan.Proofs.CanonicalTower.winners` 同式。
块尾候选由 `BlockRule.ends` 产生，已含 `i < j ≤ 长度` 的守卫。 -/
def ruleWinners (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) (p : List Nat) (i : Nat) : List Nat :=
  ((r.ends k xs p i).filter (fun q => r.preferred k xs p i q.1)).map Prod.fst

/-- 一层占优行走的燃料版：唯一占优时前进，否则停。结构递归，便于 `decide`。 -/
def ruleWalk (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) : Nat → List Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, past, i =>
    match ruleWinners r k xs past i with
    | [j] => j :: ruleWalk r k xs fuel (i :: past) j
    | _ => []

/-- 一层切点行（本层坐标，以 0 开头；燃料取段数加一）。 -/
def ruleRow (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) : List Nat :=
  0 :: ruleWalk r k xs (xs.length + 1) [] 0

end Blocks

end Chan.Exec

-- AXIOMS-BEGIN（Scratch 专用，入库前删除）
#print axioms Chan.Exec.erasesAfterDelay_iff_prefixLength
#print axioms Chan.Exec.not_oneStepWipe_of_neverErases
#print axioms Chan.Exec.erasesAfterSurvival_of_stutterNeutral
#print axioms Chan.Exec.CompletedBlockStreamAt.read_eq_nil_of_wipeable
#print axioms Chan.Exec.not_basePrefixStable_of_erasable
-- AXIOMS-END

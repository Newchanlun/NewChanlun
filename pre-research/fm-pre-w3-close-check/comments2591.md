https://github.com/Newchanlun/NewChanlun/issues/2591#issuecomment-7481574287
## 立项草稿：Lean 陈述清单（未冻结）

主控（Claude Fable 5.2）按本票「做法」第 1 步写的陈述草稿，27 条 `theorem`，证明体都是 `sorry` 占位。文件 `Fm13Stmts.lean`，6989 字节，SHA-256 `bced83915632d4e25dd1d94a6dfde84a182b3214dfdb50ca9e7c71dbbe7ccdec`。

- 已做：在主干 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 的 `formal_math` 源码上，本机断网用 `lake env lean` 过了类型检查（Lean 4.36.0，只读包缓存），除 `sorry` 警告外没有其他输出。
- 未做：非作者的反例先行与平凡战术探针。过了那一步才冻结；冻结版另发评论并附摘要。
- 命名空间、文件名与辅助定义是草稿，冻结前可以改。入库时证明进 `formal_math/Chan/Proofs/`。

```lean
module

public import Chan.Defs.Path.History

public section

namespace Chan.Proofs.HistoryBasics

open Chan.Defs.Path

variable {A B : Type*}

/-! ## 已确认 -/

theorem confirmed_append {f : History A → B} {h : History A} (hc : Confirmed f h)
    (t : History A) : Confirmed f (h ++ t) := by sorry

theorem confirmed_of_isPrefix {f : History A → B} {h t : History A} (hc : Confirmed f h)
    (hp : IsPrefix h t) : Confirmed f t ∧ f t = f h := by sorry

theorem confirmed_iff_forall_extension (f : History A → B) (h : History A) :
    Confirmed f h ↔ ∀ t, IsPrefix h t → f t = f h := by sorry

theorem confirmedOn_of_confirmed {f : History A → B} {h : History A} (hc : Confirmed f h)
    (samples : List (History A)) : ConfirmedOn samples f h := by sorry

theorem confirmed_iff_forall_confirmedOn (f : History A → B) (h : History A) :
    Confirmed f h ↔ ∀ samples : List (History A), ConfirmedOn samples f h := by sorry

/-! ## 候选集合 -/

theorem pendingCandidates_mem {f : History A → B} {h : History A} {legal : History A → Prop}
    [inst : PendingCandidates f h legal] (tail : History A) (hl : legal (h ++ tail)) :
    f (h ++ tail) ∈ inst.values := by sorry

theorem pendingCandidates_witness {f : History A → B} {h : History A} {legal : History A → Prop}
    [inst : PendingCandidates f h legal] {b : B} (hb : b ∈ inst.values) :
    ∃ tail, legal (h ++ tail) ∧ f (h ++ tail) = b := by sorry

theorem finiteImage_values_perm {possible : B → Prop} (i j : FiniteImage possible) :
    i.values.Perm j.values := by sorry

theorem confirmed_iff_values_eq_singleton (f : History A → B) (h : History A)
    [inst : PendingCandidates f h (fun _ => True)] :
    Confirmed f h ↔ inst.values = [f h] := by sorry

theorem sampleCandidatesOn_subset [DecidableEq B] (legal : History A → Bool)
    (f : History A → B) (h : History A) (samples : List (History A))
    [inst : PendingCandidates f h (fun x => legal x = true)] :
    ∀ b ∈ sampleCandidatesOn legal f h samples, b ∈ inst.values := by sorry

theorem sampleCandidatesOn_nodup [DecidableEq B] (legal : History A → Bool)
    (f : History A → B) (h : History A) (samples : List (History A)) :
    (sampleCandidatesOn legal f h samples).Nodup := by sorry

/-! ## 修订量 -/

theorem revision_rewritten_eq_zero_iff {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).rewritten = 0 ↔
      ∀ k ∈ addresses, (readAt h k).isSome → readAt (h ++ tail) k = readAt h k := by sorry

theorem revision_deepest_eq_none_iff {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).deepest = none ↔
      (RevisionCount.measure h tail addresses distinct level readAt).rewritten = 0 := by sorry

theorem revision_zero_of_confirmed {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B)
    (hc : ∀ k ∈ addresses, Confirmed (fun x => readAt x k) h) :
    RevisionCount.measure h tail addresses distinct level readAt = ⟨0, none⟩ := by sorry

theorem revision_nil_tail {Key : Type*} [DecidableEq B] (h : History A)
    (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    RevisionCount.measure h [] addresses distinct level readAt = ⟨0, none⟩ := by sorry

theorem revision_rewritten_le {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).rewritten ≤
      addresses.length := by sorry

theorem revision_deepest_spec {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) {d : Nat}
    (hd : (RevisionCount.measure h tail addresses distinct level readAt).deepest = some d) :
    (∃ k ∈ addresses, level k = d ∧ (readAt h k).isSome ∧ readAt h k ≠ readAt (h ++ tail) k) ∧
      ∀ k ∈ addresses, (readAt h k).isSome → readAt h k ≠ readAt (h ++ tail) k →
        level k ≤ d := by sorry

/-- 修订量随延拓无界的例子：每个地址读出当前历史长度，追加一项就改写所有旧地址。 -/
theorem revision_unbounded (n : Nat) :
    ∃ (h : History Unit) (addresses : List Nat) (distinct : addresses.Nodup),
      (RevisionCount.measure h [()] addresses distinct (fun k => k)
        (fun x k => if k < x.length then some x.length else none)).rewritten = n := by sorry

/-! ## 延迟因果 -/

theorem delayedCausal_succ {f : History A → Nat → B} {k : Nat} (hk : DelayedCausal f k) :
    DelayedCausal f (k + 1) := by sorry

theorem delayedCausal_of_le {f : History A → Nat → B} {k k' : Nat} (hk : DelayedCausal f k)
    (hle : k ≤ k') : DelayedCausal f k' := by sorry

theorem delayedCausal_iff_confirmed (f : History A → Nat → B) (k : Nat) :
    DelayedCausal f k ↔
      ∀ (h : History A) (i : Nat), i + k < h.length → Confirmed (fun x => f x i) h := by sorry

theorem delayedCausalOn_of_delayedCausal {f : History A → Nat → B} {k : Nat}
    (hk : DelayedCausal f k) (samples : List (History A)) :
    DelayedCausalOn samples f k := by sorry

/-- 非因果分析函数的反例：读数取整条历史的长度，对任何延迟都不满足延迟因果。 -/
theorem not_delayedCausal_length (k : Nat) :
    ¬ DelayedCausal (fun (h : History Unit) (_ : Nat) => h.length) k := by sorry

/-! ## 极限稳定 -/

theorem limitStableTo_unique {f : History A → B} {stream : Nat → A} {v w : B}
    (hv : LimitStableTo f stream v) (hw : LimitStableTo f stream w) : v = w := by sorry

theorem limitStableTo_of_confirmed_prefix {f : History A → B} {stream : Nat → A} {n : Nat}
    (hc : Confirmed f (List.ofFn (fun i : Fin n => stream i.val))) :
    LimitStableTo f stream (f (List.ofFn (fun i : Fin n => stream i.val))) := by sorry

theorem limitStableTo_iff_stableBetween (f : History A → B) (stream : Nat → A) (v : B) :
    LimitStableTo f stream v ↔
      ∃ n, f (List.ofFn (fun i : Fin n => stream i.val)) = v ∧
        ∀ m, StableBetween f stream n m := by sorry

theorem limitStableTo_iff_spectrum_singleton (f : History A → B) (stream : Nat → A) (v : B)
    [s : TailSpectrum (fun n => f (List.ofFn (fun i : Fin n => stream i.val)))] :
    LimitStableTo f stream v ↔ s.recurrent.values = [v] := by sorry

end Chan.Proofs.HistoryBasics
```


https://github.com/Newchanlun/NewChanlun/issues/2591#issuecomment-7483659281
## 冻结陈述清单

非作者反例先行（Mac，`gpt-6.2-astra`，`xhigh`）的结论：草稿 27 条可冻结 27 条，须改 0 条，须删 0 条；界内检查 3,770,475 组外层输入，没有反例；162 次单战术探针没有一条被一步证完；核验者判断票面六项都已覆盖。报告：https://github.com/Newchanlun/NewChanlun/blob/cb81bce6f16b6886e6804b62af4ebc6c39c0bbf4/pre-research/fm-pre-w3-cex-fm13/REPORT.md 。下面的文件与立项草稿逐字节相同。

### `Fm13Stmts.lean`

27 条 `theorem`，6989 字节，SHA-256 `bced83915632d4e25dd1d94a6dfde84a182b3214dfdb50ca9e7c71dbbe7ccdec`。

```lean
module

public import Chan.Defs.Path.History

public section

namespace Chan.Proofs.HistoryBasics

open Chan.Defs.Path

variable {A B : Type*}

/-! ## 已确认 -/

theorem confirmed_append {f : History A → B} {h : History A} (hc : Confirmed f h)
    (t : History A) : Confirmed f (h ++ t) := by sorry

theorem confirmed_of_isPrefix {f : History A → B} {h t : History A} (hc : Confirmed f h)
    (hp : IsPrefix h t) : Confirmed f t ∧ f t = f h := by sorry

theorem confirmed_iff_forall_extension (f : History A → B) (h : History A) :
    Confirmed f h ↔ ∀ t, IsPrefix h t → f t = f h := by sorry

theorem confirmedOn_of_confirmed {f : History A → B} {h : History A} (hc : Confirmed f h)
    (samples : List (History A)) : ConfirmedOn samples f h := by sorry

theorem confirmed_iff_forall_confirmedOn (f : History A → B) (h : History A) :
    Confirmed f h ↔ ∀ samples : List (History A), ConfirmedOn samples f h := by sorry

/-! ## 候选集合 -/

theorem pendingCandidates_mem {f : History A → B} {h : History A} {legal : History A → Prop}
    [inst : PendingCandidates f h legal] (tail : History A) (hl : legal (h ++ tail)) :
    f (h ++ tail) ∈ inst.values := by sorry

theorem pendingCandidates_witness {f : History A → B} {h : History A} {legal : History A → Prop}
    [inst : PendingCandidates f h legal] {b : B} (hb : b ∈ inst.values) :
    ∃ tail, legal (h ++ tail) ∧ f (h ++ tail) = b := by sorry

theorem finiteImage_values_perm {possible : B → Prop} (i j : FiniteImage possible) :
    i.values.Perm j.values := by sorry

theorem confirmed_iff_values_eq_singleton (f : History A → B) (h : History A)
    [inst : PendingCandidates f h (fun _ => True)] :
    Confirmed f h ↔ inst.values = [f h] := by sorry

theorem sampleCandidatesOn_subset [DecidableEq B] (legal : History A → Bool)
    (f : History A → B) (h : History A) (samples : List (History A))
    [inst : PendingCandidates f h (fun x => legal x = true)] :
    ∀ b ∈ sampleCandidatesOn legal f h samples, b ∈ inst.values := by sorry

theorem sampleCandidatesOn_nodup [DecidableEq B] (legal : History A → Bool)
    (f : History A → B) (h : History A) (samples : List (History A)) :
    (sampleCandidatesOn legal f h samples).Nodup := by sorry

/-! ## 修订量 -/

theorem revision_rewritten_eq_zero_iff {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).rewritten = 0 ↔
      ∀ k ∈ addresses, (readAt h k).isSome → readAt (h ++ tail) k = readAt h k := by sorry

theorem revision_deepest_eq_none_iff {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).deepest = none ↔
      (RevisionCount.measure h tail addresses distinct level readAt).rewritten = 0 := by sorry

theorem revision_zero_of_confirmed {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B)
    (hc : ∀ k ∈ addresses, Confirmed (fun x => readAt x k) h) :
    RevisionCount.measure h tail addresses distinct level readAt = ⟨0, none⟩ := by sorry

theorem revision_nil_tail {Key : Type*} [DecidableEq B] (h : History A)
    (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    RevisionCount.measure h [] addresses distinct level readAt = ⟨0, none⟩ := by sorry

theorem revision_rewritten_le {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).rewritten ≤
      addresses.length := by sorry

theorem revision_deepest_spec {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) {d : Nat}
    (hd : (RevisionCount.measure h tail addresses distinct level readAt).deepest = some d) :
    (∃ k ∈ addresses, level k = d ∧ (readAt h k).isSome ∧ readAt h k ≠ readAt (h ++ tail) k) ∧
      ∀ k ∈ addresses, (readAt h k).isSome → readAt h k ≠ readAt (h ++ tail) k →
        level k ≤ d := by sorry

/-- 修订量随延拓无界的例子：每个地址读出当前历史长度，追加一项就改写所有旧地址。 -/
theorem revision_unbounded (n : Nat) :
    ∃ (h : History Unit) (addresses : List Nat) (distinct : addresses.Nodup),
      (RevisionCount.measure h [()] addresses distinct (fun k => k)
        (fun x k => if k < x.length then some x.length else none)).rewritten = n := by sorry

/-! ## 延迟因果 -/

theorem delayedCausal_succ {f : History A → Nat → B} {k : Nat} (hk : DelayedCausal f k) :
    DelayedCausal f (k + 1) := by sorry

theorem delayedCausal_of_le {f : History A → Nat → B} {k k' : Nat} (hk : DelayedCausal f k)
    (hle : k ≤ k') : DelayedCausal f k' := by sorry

theorem delayedCausal_iff_confirmed (f : History A → Nat → B) (k : Nat) :
    DelayedCausal f k ↔
      ∀ (h : History A) (i : Nat), i + k < h.length → Confirmed (fun x => f x i) h := by sorry

theorem delayedCausalOn_of_delayedCausal {f : History A → Nat → B} {k : Nat}
    (hk : DelayedCausal f k) (samples : List (History A)) :
    DelayedCausalOn samples f k := by sorry

/-- 非因果分析函数的反例：读数取整条历史的长度，对任何延迟都不满足延迟因果。 -/
theorem not_delayedCausal_length (k : Nat) :
    ¬ DelayedCausal (fun (h : History Unit) (_ : Nat) => h.length) k := by sorry

/-! ## 极限稳定 -/

theorem limitStableTo_unique {f : History A → B} {stream : Nat → A} {v w : B}
    (hv : LimitStableTo f stream v) (hw : LimitStableTo f stream w) : v = w := by sorry

theorem limitStableTo_of_confirmed_prefix {f : History A → B} {stream : Nat → A} {n : Nat}
    (hc : Confirmed f (List.ofFn (fun i : Fin n => stream i.val))) :
    LimitStableTo f stream (f (List.ofFn (fun i : Fin n => stream i.val))) := by sorry

theorem limitStableTo_iff_stableBetween (f : History A → B) (stream : Nat → A) (v : B) :
    LimitStableTo f stream v ↔
      ∃ n, f (List.ofFn (fun i : Fin n => stream i.val)) = v ∧
        ∀ m, StableBetween f stream n m := by sorry

theorem limitStableTo_iff_spectrum_singleton (f : History A → B) (stream : Nat → A) (v : B)
    [s : TailSpectrum (fun n => f (List.ofFn (fun i : Fin n => stream i.val)))] :
    LimitStableTo f stream v ↔ s.recurrent.values = [v] := by sorry

end Chan.Proofs.HistoryBasics
```

冻结之后：入库定理的名字、绑定元与类型须与上面逐条一致，只把 `by sorry` 换成证明；可以加 `private` 辅助引理。证不出不改陈述，交不可证报告。


https://github.com/Newchanlun/NewChanlun/issues/2591#issuecomment-7484248464
## 第一级证明的结果与主控的证明后核对

**阶梯读数（冻结 27 条）**：第一级（Mac，请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）证出 27 条，未证出 0 条。按作者的逐条表，24 条第一轮证出，3 条第二轮证出（`confirmed_iff_forall_confirmedOn`、`revision_unbounded`、`limitStableTo_of_confirmed_prefix`）。没有定理升到第二级。

**分支**：`proof/fm13-history-basics`，头 `2e35f8deb18d8bd9e6c68ccc3b6933f6287360df`，基线是主干 `4f151271be6c716cac7cea797d02f02b5a54b4cd`，三个提交，差分是新增 `formal_math/Chan/Proofs/HistoryBasics.lean` 一个文件（364 行）。未开 PR。

**主控在本机核对的事项**（主控是陈述的作者，不是证明的作者）：

- 用脚本把分支文件与冻结文件 `Fm13Stmts.lean`（SHA-256 `bced83915632d4e25dd1d94a6dfde84a182b3214dfdb50ca9e7c71dbbe7ccdec`）逐条比对：去掉注释、规范化空白后，27 条 `theorem` 的签名（名字到 `:=` 之前）相同；分支文件另有 1 条 `private theorem`，没有冻结清单以外的公开声明。
- 在分支头的 `formal_math` 源码上，本机断网 `lake build --wfail Chan.Proofs.HistoryBasics` 退出 0（Lean 4.36.0，只读包缓存）。
- 对 27 条定理逐条 `#print axioms`：5 条不依赖任何公理，其余出现的公理只有 `propext`、`Classical.choice`、`Quot.sound`。
- 在分支文件里检索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`partial`、`extern`、`set_option`、`#eval`，没有命中。

**作者回报、主控没有复核的事项**：全包 `lake build --wfail` 退出 0（首次 4 线程构建时 `ChanTest.Fm2500RealEndpoints` 与 `ChanExplore.PenBudgetExhaustive` 以 137 退出，改单线程逐个构建后再跑全包通过）；依赖用只读金源的只读绑定；任务目录镜像提交 `134a19796fdc4ca36aaf59af323490cd2cfe48f8`。预检在作者的稀疏部分克隆上没有跑成（`PRECHECK FAULT GIT a661678e15c3e567d559c4329f3785c1c7af1bf9 对象缺失`，该对象是 `.github/workflows/formal-math.yml`），留给七步闸门。

**下一步**：与 #2590、#2592、#2593 甲组的证明分支合成一张 PR，跑七步闸门，送非作者独立核验。


https://github.com/Newchanlun/NewChanlun/issues/2591#issuecomment-7484656988
本票的证明分支已与另外三张票的证明分支合成 PR #2600（头 `916353180ee9fe04fc55eadd01e1ed82776edb21`，基线 `cf482eae3b411769f6e7de4813453fdbf59e94ec`），已派非作者独立核验。

https://github.com/Newchanlun/NewChanlun/issues/2591#issuecomment-7487602511
## PR #2600 已合入

- 合入提交（squash）：`703d9e2c18c6b604016e41f6fcc149f0f4abe38e`，已在 `origin/main` 的历史里；PR 读回 `state=MERGED`、`mergedAt=2026-12-07T15:45:53Z`、`baseRefName=main`。合入命令带 `--match-head-commit cd9e89935693e3babb67f89b83fc11cb8a7240bd`。
- 合入所依据的非作者独立核验：https://github.com/Newchanlun/NewChanlun/pull/2600#issuecomment-7487382992 （`PASS`，绑定头 `cd9e89935693e3babb67f89b83fc11cb8a7240bd`、基线 `cbad303db76b8496c8764e51ff1494ce2008c9f9`、`patch-id` `3a3d853a82e213ee043517163842a48082b2e613`）。合入时主干仍是该基线；该头上 `ci-ok`（check-run `146754229745`）与 `DevSkim`（check-run `146753817543`）都由 App `15368` 给出 `completed/success`。
- 这张 PR 先后派了六轮非作者核验，PR 上有五条核验记录：前两轮 `BLOCK`（文档串四处与正文三句的措辞），第三轮 `PASS`；之后因主干前进追平三次，各派一轮独立重验，其中第一次追平的那一轮在出结论前因主干再次前进被取消，后两轮都是 `PASS`。
- 合入提交的 `formal_math` 子树的树对象与核验过的头相同（`08198de01555ab55c0d752f1de53976de5fb4a65`）。

本票待证清单各项的定理已在主干。票暂不关：涉及台账登记的收尾随 W3 的台账批次做。




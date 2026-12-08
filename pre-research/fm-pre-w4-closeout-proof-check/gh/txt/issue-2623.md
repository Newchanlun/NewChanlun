# issue-2623: [task] FM-30 M10 证明：K 线包含规范化的无包含、幂等、根数守恒、等变与前缀稳定
URL: https://github.com/Newchanlun/NewChanlun/issues/2623

## BODY

Part of #2293

## 目标

总计划第 2.4 节把 M10（`Chan/Defs/Base/Kline`）归 FM-30。模块的声明已入声明锁：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 上，我用正则从 `formal_math/Chan/Defs/Base/Kline.lean` 取出的 8 个顶层声明名（`def`、`abbrev`、`structure`）都在 `formal_math/statement-lock.json` 里。本票把计划附录列的定理证出来，把见证入库。

## 待证清单

下列各项是目标，不是已证事实。来源：总计划第 2.4、2.5、5.2 节（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）；#2296 计划附录 r2（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，该附录自述是规划稿，待证对象是目标，不是已证事实）。

1. `klineNormalize` 的输出满足 `IsInclusionFree`（附录第五节「规范化输出无包含」）。
2. 幂等：对输出的值域再规范化一次，值域列不变（附录第五节）。再规范化时初始方向怎么传、来源跨度与极值下标怎么对应，立项时定陈述形状。
3. 保持原始根数：输出各项的 `rawCount` 之和等于输入长度；各项来源跨度首尾相接，覆盖 `0` 到输入长度减一（附录第五节）。
4. 换价等变与镜像等变（附录第五节）。镜像一侧主干已有 `klineNormalize_dual`，见下一节。
5. 对前缀稳定：输入追加若干根后，原输出里除末项以外的各项不变（附录第五节）。附录在难点一栏写「末根合并方向依赖最近一次非包含步」，陈述要对着这一点写。
6. 见证：外包线吞掉最高价（附录第五节；总计划第 2.6 节 M10 一行说这个例子已在 FM-02 机检，主干 `formal_math/ChanExplore/Examples.lean` 第 88 至 127 行是搜索器上的版本）。本票把它写成现行 `klineNormalize` 上的内核判例。
7. 字段如实性：输出各项的 `lowAt`、`highAt` 落在自己的来源跨度内，且该下标处的原始 K 线实现该项的低价、高价。这一项是主控补充的，两份来源里没有；W3 的笔状态定理用到过这类前提（#2596）。

## 主干现状（`37cb70ab3d`，2026-12-08 检索）

- `formal_math/Chan/Proofs/PenInvariantsDual.lean` 有 `isInclusionFree_dualMergedBar_iff`（第 64 行）与 `klineNormalize_dual`（第 1205 行）。
- `formal_math/ChanTest/Fm10dBaseRegressions.lean` 有具体输入上的回归 `w1_klineNormalize_barKeys`（第 56 行）、`w1_klineNormalize_inclusionFree`（59）、`w1_klineNormalize_equal_cascade`（61）、`w1_klineNormalize_mirror_ok`（64）；`formal_math/ChanTest/PenBridge.lean` 有 `witness_kline_append_not_pen_prefix`（第 83 行）。
- 用定理名检索 `Chan/Proofs`、`ChanTest`、`Chan/Audit`、`ChanExplore`，没有命中第 1、2、3、5、7 项与换价等变的一般定理。这次检索只按名字找，立项时逐项对照主干，检索不替代那一步。

## 依赖

总计划第 5.2 节：FM-30 依赖 FM-12（#2590）、FM-13（#2591）、FM-14（#2592），三票已关闭。

## 做法

本票承接八步（总计划第 3.3 节）里的第 7、8 步，不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。走法沿用 W3（#2590 至 #2593、#2596）：

1. **立项。** 主控把待证清单每一项写成 Lean 陈述（`theorem … := by sorry`，本机过类型检查），贴在本票评论里。与主干已有定理同题的，直接引用主干定理，不另证。
2. **反例先行（总计划第 3.5 节）。** 非作者对每条陈述做有界穷举找反例、跑平凡战术探针、读陈述；穷举域要包含字段乱填但仍合法的输入。阻断清单封闭：有反例、前提不可满足、与票面对应项的意思不符、类型检查不过。搜到反例的陈述退回第 1 步，反例入 `ChanTest/`。
3. **冻结陈述。** 过了第 2 步的陈述文件进只放冻结件的孤立分支，SHA-256 贴在本票评论里。此后证不出不改陈述，交不可证报告（总计划第 3.8 节的模板）。
4. **证明。** 三级阶梯（用户 2026-12-07 在 W3 线程选定）：第一级 Mac 上 `gemini-4-neon`（`thought_level` 取 `high`）把冻结陈述跑一遍；第二级 Mac 上 `gpt-6.2-astra`（`reasoningEffort` 取 `xhigh`）只跑第一级失败的；第三级主控在本机串行；仍证不出交不可证报告。每一级至多试两次。各级尝试数与通过数记在本票。
5. **证明后审计。** 主控用脚本比对入库定理的签名与冻结件，本机编译，查 `#print axioms` 与禁用构造。
6. 证明进 `formal_math/Chan/Proofs/`，见证与反例进 `formal_math/ChanTest/`，分支角色 `proof`。发现受锁声明本身有问题时不改声明，在本票登记；确需新增受锁声明时从八步的第 1 步走，只增不改，开 `decl` 角色的 PR 之前在本票留评论。

## 验收

- 待证清单每一项有结论：定理（全限定名）、反例（内核见证），或未决（附不可证报告）。
- 入库 PR 的七步闸门通过；零 `sorry`、零 `native_decide`、零自定义公理。
- 非作者独立核验给出绑定 `head_sha`、`base_sha`、`base_branch` 与 `git patch-id --stable` 的 `PASS` 或 `PASS+NOTES` 后，由主控按 `.agents/playbooks/shipping.md` 合入。
- 各级尝试数与通过数贴在本票。
- 关票前发结论对账评论（起草、非作者核对、发布）。
- 需要动 `formalization.yaml` 或 `HISTORY.md` 的登记，由 `decl` 角色的收尾 PR 做，同批的票合成一批。


## COMMENTS

### Comment 1 | https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7501389937 | 2026-12-08T01:02:40Z | xy7365527-lang
## 立项：陈述草稿（27 条）

主控起草，基线主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`，本机断网沙箱里 `lake env lean` 过类型检查（证明体是 `sorry` 占位）。文件名 `Fm30Stmts.lean`，SHA-256 `a9256678f82d7efe70725d4b9cebe795f323a55d20070bcdce845c81afa42a2f`（对下面代码块的内容，结尾一个换行）。这是草稿，等反例先行之后才冻结。

对应票面待证清单：第一节对第 1 项，第二节对第 2 项，第三节对第 3 项，第四节对第 7 项，第五、六节对第 5 项，第八节对第 4 项的换价一侧（镜像一侧主干已有 `Chan.Proofs.PenInvariantsDual.klineNormalize_dual`，不重列）。第七节是主控补充的：初始方向只在首对包含时起作用。第五节的 `lastDir` 是为了把附录写的「末根合并方向依赖最近一次非包含步」写成只读输出的式子。

```lean
module

public import Chan.Defs.Base.Kline

@[expose] public section

namespace Chan.Proofs.KlineBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path

variable {P Q : Type _} [LinearOrder P] [LinearOrder Q]

/-! ## 辅助定义 -/

/-- 合并 K 线在严格换价下的像：只换值域，来源跨度与极值下标不变。 -/
def mapMergedBar (f : OrderEmb P Q) (b : MergedBar P) : MergedBar Q :=
  ⟨mapBarEmb f b.range, b.source, b.lowAt, b.highAt⟩

/-- 从规范化输出读出下一次包含合并要用的方向：输出不足两项时取初始方向，
否则比较末两项的高点。 -/
def lastDir (policy : InitIncludePolicy) (out : List (MergedBar P)) : Dir :=
  match out.reverse with
  | a :: prev :: _ => if prev.range.hi < a.range.hi then .up else .down
  | _ => policy.initial

/-! ## 一、输出无包含 -/

theorem klineNormalize_inclusionFree (policy : InitIncludePolicy) (xs : List (Bar P)) :
    IsInclusionFree (klineNormalize policy xs) := by sorry

theorem klineNormalize_adjacent_strict (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).IsChain
      (fun a b => a.range.strictUp b.range ∨ a.range.strictDown b.range) := by sorry

theorem not_hasInclusion_iff_strict (a b : Bar P) :
    ¬ hasInclusion a b ↔ a.strictUp b ∨ a.strictDown b := by sorry

/-! ## 二、无包含输入上是恒等；幂等 -/

theorem klineNormalize_singleton (policy : InitIncludePolicy) (x : Bar P) :
    klineNormalize policy [x] = [MergedBar.singleton x 0] := by sorry

theorem klineNormalize_of_inclusionFree (policy : InitIncludePolicy) (xs : List (Bar P))
    (h : xs.IsChain (fun a b => ¬ hasInclusion a b)) :
    klineNormalize policy xs = xs.zipIdx.map (fun p => MergedBar.singleton p.1 p.2) := by sorry

theorem klineNormalize_idempotent_range (p q : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize q ((klineNormalize p xs).map (·.range))).map (·.range) =
      (klineNormalize p xs).map (·.range) := by sorry

theorem klineNormalize_length_eq_iff (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).length = xs.length ↔
      xs.IsChain (fun a b => ¬ hasInclusion a b) := by sorry

/-! ## 三、原始根数与来源跨度 -/

theorem klineNormalize_eq_nil_iff (policy : InitIncludePolicy) (xs : List (Bar P)) :
    klineNormalize policy xs = [] ↔ xs = [] := by sorry

theorem klineNormalize_length_le (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).length ≤ xs.length := by sorry

theorem klineNormalize_rawCount_sum (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ((klineNormalize policy xs).map MergedBar.rawCount).sum = xs.length := by sorry

theorem klineNormalize_source_chain (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).IsChain (fun a b => a.source.last + 1 = b.source.first) := by sorry

theorem klineNormalize_head_source (policy : InitIncludePolicy) (xs : List (Bar P))
    (a : MergedBar P) (h : (klineNormalize policy xs).head? = some a) : a.source.first = 0 := by
  sorry

theorem klineNormalize_getLast_source (policy : InitIncludePolicy) (xs : List (Bar P))
    (a : MergedBar P) (h : (klineNormalize policy xs).getLast? = some a) :
    a.source.last + 1 = xs.length := by sorry

/-! ## 四、极值下标如实 -/

theorem klineNormalize_lowAt (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ∀ m ∈ klineNormalize policy xs, m.source.first ≤ m.lowAt ∧ m.lowAt ≤ m.source.last ∧
      ∃ b, xs[m.lowAt]? = some b ∧ b.lo = m.range.lo := by sorry

theorem klineNormalize_highAt (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ∀ m ∈ klineNormalize policy xs, m.source.first ≤ m.highAt ∧ m.highAt ≤ m.source.last ∧
      ∃ b, xs[m.highAt]? = some b ∧ b.hi = m.range.hi := by sorry

theorem klineNormalize_range_within_raw_hull (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ∀ m ∈ klineNormalize policy xs,
      (∃ i b, m.source.first ≤ i ∧ i ≤ m.source.last ∧ xs[i]? = some b ∧ b.lo ≤ m.range.lo) ∧
      (∃ i b, m.source.first ≤ i ∧ i ≤ m.source.last ∧ xs[i]? = some b ∧ m.range.hi ≤ b.hi) := by
  sorry

/-! ## 五、追加一根：只看输出就能续算 -/

theorem klineNormalize_snoc_nil (policy : InitIncludePolicy) (b : Bar P) :
    klineNormalize policy ([] ++ [b]) = [MergedBar.singleton b 0] := by sorry

theorem klineNormalize_snoc_of_inclusion (policy : InitIncludePolicy) (xs : List (Bar P))
    (b : Bar P) (a : MergedBar P) (ha : (klineNormalize policy xs).getLast? = some a)
    (h : hasInclusion a.range b) :
    klineNormalize policy (xs ++ [b]) =
      (klineNormalize policy xs).dropLast ++
        [mergePair (lastDir policy (klineNormalize policy xs)) a (MergedBar.singleton b xs.length)] := by
  sorry

theorem klineNormalize_snoc_of_not_inclusion (policy : InitIncludePolicy) (xs : List (Bar P))
    (b : Bar P) (a : MergedBar P) (ha : (klineNormalize policy xs).getLast? = some a)
    (h : ¬ hasInclusion a.range b) :
    klineNormalize policy (xs ++ [b]) =
      klineNormalize policy xs ++ [MergedBar.singleton b xs.length] := by sorry

/-! ## 六、前缀稳定 -/

theorem klineNormalize_dropLast_prefix (policy : InitIncludePolicy) (xs ys : List (Bar P)) :
    (klineNormalize policy xs).dropLast <+: klineNormalize policy (xs ++ ys) := by sorry

theorem klineNormalize_length_mono (policy : InitIncludePolicy) (xs ys : List (Bar P)) :
    (klineNormalize policy xs).length ≤ (klineNormalize policy (xs ++ ys)).length := by sorry

theorem klineNormalize_append_last_source_first (policy : InitIncludePolicy)
    (xs ys : List (Bar P)) (a : MergedBar P)
    (ha : (klineNormalize policy xs).getLast? = some a) :
    ∃ a', (klineNormalize policy (xs ++ ys))[(klineNormalize policy xs).length - 1]? = some a' ∧
      a'.source.first = a.source.first ∧ a.source.last ≤ a'.source.last := by sorry

/-! ## 七、初始方向只在首对包含时起作用 -/

theorem klineNormalize_policy_irrelevant (p q : InitIncludePolicy) (x y : Bar P)
    (rest : List (Bar P)) (h : ¬ hasInclusion x y) :
    klineNormalize p (x :: y :: rest) = klineNormalize q (x :: y :: rest) := by sorry

/-! ## 八、严格换价等变 -/

theorem hasInclusion_mapBarEmb (f : OrderEmb P Q) (a b : Bar P) :
    hasInclusion (mapBarEmb f a) (mapBarEmb f b) ↔ hasInclusion a b := by sorry

theorem mergePair_mapEmb (f : OrderEmb P Q) (d : Dir) (a b : MergedBar P) :
    mergePair d (mapMergedBar f a) (mapMergedBar f b) = mapMergedBar f (mergePair d a b) := by sorry

theorem klineNormalize_mapEmb (f : OrderEmb P Q) (policy : InitIncludePolicy) (xs : List (Bar P)) :
    klineNormalize policy (xs.map (mapBarEmb f)) =
      (klineNormalize policy xs).map (mapMergedBar f) := by sorry

theorem isInclusionFree_mapMergedBar_iff (f : OrderEmb P Q) (bars : List (MergedBar P)) :
    IsInclusionFree (bars.map (mapMergedBar f)) ↔ IsInclusionFree bars := by sorry

end Chan.Proofs.KlineBasics
```


### Comment 2 | https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7501390927 | 2026-12-08T01:02:43Z | xy7365527-lang
## 立项：判例草稿（6 条）

主控起草，同一基线。文件名 `Fm30Witnesses.lean`，SHA-256 `be6bcecd6959184fb058b5c5f081c61c306b69c2a0b07e6a821e95803e0b9423`（对下面代码块的内容，结尾一个换行）。6 条在本机把 `sorry` 换成 `decide +kernel` 后都编过。对应票面第 6 项（外包线吞掉最高价，其中 `swallowA` 的三根取自主干 `ChanExplore.outerDropsHigh_found` 的搜索结果，`swallowB` 是主控构造的非退化版本），以及第 5 项、第七节、取整不交换三处的边界。数字是构造的，不是原文图上的实测值。

```lean
module

public import Chan.Defs.Base.Kline

@[expose] public section

namespace ChanTest.KlineBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path

/-- 由低、高两价构造一根 K 线。 -/
def bar (lo hi : Nat) (h : lo ≤ hi) : Bar Nat := ⟨lo, hi, h⟩

/-- 输出各项的六个读数，依次是低、高、来源首、来源末、低点下标、高点下标。 -/
def keys (out : List (MergedBar Nat)) : List (List Nat) :=
  out.map (fun m => [m.range.lo, m.range.hi, m.source.first, m.source.last, m.lowAt, m.highAt])

/-! ## 外包线吞掉唯一最高价 -/

/-- 主干 `ChanExplore.outerDropsHigh_found` 搜到的三根：先严格下降，再来一根外包线。 -/
def swallowA : List (Bar Nat) :=
  [bar 1 1 (by decide), bar 0 0 (by decide), bar 0 2 (by decide)]

theorem swallowA_drops_unique_high :
    [keys (klineNormalize ⟨.up⟩ swallowA), keys (klineNormalize ⟨.down⟩ swallowA)] =
      [[[1, 1, 0, 0, 0, 0], [0, 0, 1, 2, 1, 1]], [[1, 1, 0, 0, 0, 0], [0, 0, 1, 2, 1, 1]]] := by sorry

/-- 同一现象的非退化版本：三根都不是单价。 -/
def swallowB : List (Bar Nat) :=
  [bar 8 11 (by decide), bar 5 10 (by decide), bar 3 12 (by decide)]

theorem swallowB_drops_unique_high :
    keys (klineNormalize ⟨.up⟩ swallowB) = [[8, 11, 0, 0, 0, 0], [3, 10, 1, 2, 2, 1]] ∧
      (swallowB.map (·.hi)).count 12 = 1 ∧ swallowB.all (fun b => decide (b.hi ≤ 12)) = true ∧
      (klineNormalize ⟨.up⟩ swallowB).all (fun m => decide (m.range.hi < 12)) = true := by sorry

/-! ## 初始方向在首对包含时改变输出 -/

def firstPairIncl : List (Bar Nat) := [bar 5 10 (by decide), bar 6 9 (by decide)]

theorem policy_matters_on_first_inclusion :
    [keys (klineNormalize ⟨.up⟩ firstPairIncl), keys (klineNormalize ⟨.down⟩ firstPairIncl)] =
      [[[6, 10, 0, 1, 1, 0]], [[5, 9, 0, 1, 0, 1]]] := by sorry

/-! ## 追加一根会改写末项，但不动更早的项 -/

def growBase : List (Bar Nat) := [bar 1 5 (by decide), bar 3 8 (by decide)]

theorem append_rewrites_last_only :
    [keys (klineNormalize ⟨.up⟩ growBase),
        keys (klineNormalize ⟨.up⟩ (growBase ++ [bar 4 7 (by decide)]))] =
      [[[1, 5, 0, 0, 0, 0], [3, 8, 1, 1, 1, 1]], [[1, 5, 0, 0, 0, 0], [4, 8, 1, 2, 2, 1]]] := by
  sorry

/-! ## 包含不传递：顺序合并的结果依赖次序 -/

/-- 第 0、1 根包含，第 1、2 根包含，第 0、2 根不包含。 -/
def nonTransitive : List (Bar Nat) :=
  [bar 2 6 (by decide), bar 1 9 (by decide), bar 3 8 (by decide)]

theorem inclusion_not_transitive :
    hasInclusion (bar 2 6 (by decide)) (bar 1 9 (by decide)) ∧
      hasInclusion (bar 1 9 (by decide)) (bar 3 8 (by decide)) ∧
      ¬ hasInclusion (bar 2 6 (by decide)) (bar 3 8 (by decide)) ∧
      keys (klineNormalize ⟨.up⟩ nonTransitive) = [[3, 9, 0, 2, 2, 1]] := by sorry

/-! ## 单调但不单射的取整会制造包含 -/

/-- 把价格除以 4 取整：单调，不保持严格序。 -/
def quarter : Quantizer Nat Nat := ⟨fun p => p / 4, fun h => Nat.div_le_div_right h⟩

def quantInput : List (Bar Nat) := [bar 1 5 (by decide), bar 2 9 (by decide)]

theorem quantizer_does_not_commute :
    (klineNormalize ⟨.up⟩ quantInput).length = 2 ∧
      (klineNormalize ⟨.up⟩ (quantInput.map quarter.mapBar)).length = 1 := by sorry

end ChanTest.KlineBasicsWitnesses
```


### Comment 3 | https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7501391940 | 2026-12-08T01:02:46Z | xy7365527-lang
## 反例先行任务书（派 Mac，`gpt-6.2-astra`，`reasoningEffort` 取 `xhigh`）

以下是任务书原文，贴在这里备查。

你是 #2623（FM-30）的非作者核验工位。本任务只做「反例先行」（缠论形式化总计划第 3.5 节）：对主控写的 Lean 陈述草稿逐条找反例、查是否空洞。不写入库证明。

## 对象

- 仓库 `Newchanlun/NewChanlun`，票 https://github.com/Newchanlun/NewChanlun/issues/2623 （先读票面的「待证清单」与「主干现状」）。
- 陈述草稿在该票评论 https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7501389937 的 Lean 代码块里，27 条 `theorem`，证明体是 `sorry` 占位。取法：`gh api repos/Newchanlun/NewChanlun/issues/comments/7501389937 -q .body`，截出 ```lean 与结尾 ``` 之间的内容存成 `Fm30Stmts.lean`。它的 SHA-256 应为 `a9256678f82d7efe70725d4b9cebe795f323a55d20070bcdce845c81afa42a2f`；对不上先检查行尾换行，仍对不上就停下报告。
- 判例草稿在评论 https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7501390927 的 Lean 代码块里，6 条，文件名 `Fm30Witnesses.lean`，SHA-256 `be6bcecd6959184fb058b5c5f081c61c306b69c2a0b07e6a821e95803e0b9423`，取法同上（评论号 7501390927）。对判例只做两件事：把 `sorry` 换成 `decide +kernel` 看能否编过；读它是否说明了注释所称的现象（例如两组「外包线吞掉唯一最高价」是否真的是唯一最高价不出现在任何输出项的高点上）。
- 基线：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 的 `formal_math/`。草稿在这个基线上已过类型检查（`lake env lean`）。

## 对每条 theorem 做三件事

1. **有界穷举找反例。** 价格类型取 `Fin k`（k 至少到 4），原始 K 线列长度至少到 5，两种初始方向都要跑， 在界内枚举全部输入，检查陈述的可判定版本（`decide`，或任务目录里的 `#eval` 枚举器）。带函数参数或类型类实例参数的陈述，手工构造至少两个实例检验。枚举界与检查过的输入个数写进报告。穷举域必须包含「字段乱填但仍合法」的输入：原始 K 线列任意（含单价 K 线、全相等、连续包含）；直接以 `MergedBar` 或 `List (MergedBar P)` 为参数的陈述（`mergePair_mapEmb`、`isInclusionFree_mapMergedBar_iff`、带 `lastDir` 的两条）要枚举 `source`、`lowAt`、`highAt` 乱填的输入；带 `OrderEmb` 的陈述手工给两个嵌入（例如 `Fin 3` 到 `Fin 5` 的两种严格增映射）。
2. **平凡战术探针。** 依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪一个一步证完。被一步证完不等于陈述有问题；你要判断它是否空洞（前提不可满足、结论恒真、量词次序使其平凡）。
3. **读陈述本身。** 前提是否可满足（给一个满足全部前提的具体实例）；是否漏前提；方向是否写反；与票面待证清单第几项对应；与主干已有定理是否同题（同题的给出主干定理的全限定名，并用 `#check` 核过）。

另外核三件事，结论写进「观察」：(1) 草稿第五节三条合起来是否给出了 `klineNormalize` 在追加一根时的完整递推（有没有漏的情形）；(2) 票面待证清单第 2 项「幂等」除了草稿第二节的写法，还有没有更强且成立的写法（例如连来源跨度与极值下标一起比较，需要怎样重排下标）；(3) 草稿与主干 `Chan.Proofs.PenInvariantsDual`、`Chan.Proofs.PenBridge`、`Chan.Proofs.PenStateMachine` 里已有的定理有没有同题的（含 `private` 的，给名字与行号）。

## 环境与纪律（照做）

- 你在 Mac（Apple Silicon）上。Mac 主检出 `/Users/silencehan/Projects/NewChanlun` 与 `/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix` 只读，不得修改、不得在其中 `git fetch` 或建工作树。共享依赖缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages` 与只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 不得写入、不得改权限。严禁从源码编译 Mathlib；看到 Lake 开始编译 Mathlib 立刻中止并报告。严禁触碰仓库里的旧目录 `formal/`。
- 先 `df -h` 看空间并写进报告。任务目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm30`（目录名必须以 `fm-pre-` 开头），只放报告、脚本、日志与陈述文件；外置盘空间紧，源码解包目录与构建产物放 OrbStack 原生文件系统（Linux 里的 `/var/tmp` 之类），用完删除。源码取法：`gh api repos/Newchanlun/NewChanlun/tarball/37cb70ab3d02c490e6c244e5d694de530c5bad6b > src.tar.gz` 后解包，只用其中的 `formal_math/` 与 `scripts/fm_env.sh`。
- 编译在 OrbStack 的 Linux 里用 Lean 4.36.0。依赖用只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`，以只读方式挂给本任务的 `formal_math/.lake/packages`（只读绑定或只读链接），不拷独占副本；Lake 若因此要写依赖目录，停止并报告，不改金源权限。做法细节见该提交 `formal_math/verification/runner/README.md` 里讲 Mac 依赖副本的一节。本任务不跑七步闸门。
- 每完成一条陈述的检查就把结论追加进任务目录的 `REPORT.md`，不要攒到最后。
- 每条 shell 命令保持短、单一用途；多行脚本先写成文件再运行；命令里不写 `rm -rf` 指向本任务目录以外的路径。后台任务没有结束之前不结束回合。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`。探索用的 `#eval` 与 `sorry` 只出现在任务目录的草稿里。
- 不要向主控提问后等待；拿不准的地方照你的判断做，在报告的「观察」一节写明。
- 只做核验：不推任何业务分支，不开 PR，不评论或改动任何 issue 与 PR。唯一允许的推送是收尾时运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm30"`，把任务目录同步到 `wip/fm-pre-research-mirror` 分支，并回报新提交的 SHA。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。

## 交付

任务目录里的 `REPORT.md`，结构固定：

1. 环境一节：Lean 版本、依赖用的哪种方式、陈述文件的 SHA-256 核对结果、磁盘读数。
2. 逐条表：`名字 | 穷举（无反例 / 有反例 / 未检，附枚举界与输入个数）| 探针（被哪个战术一步证完，或都不行）| 判断（可冻结 / 须改 / 须删）| 一句说明`。
3. 须改与须删各条的细节：反例给可直接编译的 Lean 片段（用 `decide`）；须改的给改后的完整签名，并自己过类型检查。
4. 遗漏：票面「待证清单」里有、草稿没有覆盖的项。
5. 观察：阻断清单之外的发现（含与主干同题的定理名）。

阻断清单是封闭的，只有这四种情形把一条陈述判为不能冻结：(a) 有反例；(b) 前提不可满足；(c) 与票面对应项的意思不符；(d) 类型检查不过。其余一律记为观察。

回复正文里直接写出：逐条表的统计（可冻结、须改、须删各几条）、每条须改或须删陈述的名字与完整的替换签名、与主干同题的定理清单、遗漏项、镜像提交 SHA。不要只写「见报告」，主控跨机读不到 Mac 的路径。最后一行写 `RESULT: <可冻结数>/<总数>，镜像 <SHA>`。


### Comment 4 | https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7501785862 | 2026-12-08T01:21:46Z | xy7365527-lang
反例先行结论与冻结（2026-12-08，W4 主控 Claude Fable 5.2）。

- 非作者核验（Mac `gpt-6.2-astra` `xhigh`）：27 条全部可冻结，须改 0、须删 0；6 条判例过 `decide +kernel`；无遗漏项。报告在 `wip/fm-pre-research-mirror` 提交 `ae9725341b6ab599904e69156b103def50b4a49d` 的 `pre-research/fm-pre-w4-cex-fm30/REPORT.md`。
- 冻结件在孤立分支 `pack/w4-stmts` 提交 `b9e3b7021380d5efcda86039c6e0eb5e1bd2f971`，内容与原草稿逐字节相同：`Fm30Frozen.lean` SHA-256 `a9256678f82d7efe70725d4b9cebe795f323a55d20070bcdce845c81afa42a2f`，`Fm30Witnesses.lean` SHA-256 `be6bcecd6959184fb058b5c5f081c61c306b69c2a0b07e6a821e95803e0b9423`。此后证不出不改陈述，交不可证报告。
- 核验方的观察：幂等可加强为第二遍第 `j` 项恰为 `MergedBar.singleton z[j].range j`；不重排就比较整条来源记录有两根 K 线的内核反例。不进本次冻结，证明工位可作引理用。
- 主干同题定理（镜像等变 `Chan.Proofs.PenInvariantsDual.klineNormalize_dual` 等）见报告，证明工位照用，不另证。


### Comment 5 | https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7502530981 | 2026-12-08T01:53:17Z | xy7365527-lang
证明阶梯第一级读数与证明后审计（2026-12-08，W4 主控 Claude Fable 5.2）。

- 第一级（Mac `gemini-4-neon`，`thought_level` 取 `high`）：27 条证出 27 条，全部第一轮；6 条判例全过 `decide +kernel`；第二、三级不需要。工位回报全包 `lake build --wfail` 退出 0。报告在 `wip/fm-pre-research-mirror` 提交 `1298817b8ccafd7e3ec5ab4c6e73590f6fefebb1` 的 `pre-research/fm-pre-w4-l1-fm30/`。
- 分支 `proof/fm-w4-fm30-kline-basics`，头 `6f8fc4e49a3e7c6f7fbe2ec6d66be443786643f8`，基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`；只新增 `formal_math/Chan/Proofs/KlineBasics.lean`（844 行）与 `formal_math/ChanTest/KlineBasicsWitnesses.lean`（83 行）。未开 PR，等批 1 其余票合批送审。
- 主控的证明后审计（本机）：签名比对脚本对冻结件 29 个声明与判例文件 15 个声明零差异、零多余公开声明；两个模块本机 `lake build --wfail` 通过；33 条定理与判例的 `#print axioms` 只有 `propext`、`Quot.sound`、`Classical.choice`；两文件里检索不到 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`、`set_option`。


### Comment 6 | https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7502982497 | 2026-12-08T02:10:48Z | xy7365527-lang
待证清单追加一项（2026-12-08，W4 主控 Claude Fable 5.2）。

- 来源：SafeCode 评估线程的建议，用户 2026-12-08 在 W4 线程答复「要」；已记入 #2293 图正文。
- 内容：M10（`klineNormalize`）带一条「最小确认延迟」读数：使 `Chan.Defs.Path.DelayedCausal`（`formal_math/Chan/Defs/Path/History.lean` 第 49 行）成立的最小延迟与再少一步不行的见证，或延迟无界的见证。这是目标，不是已证事实。
- 走法：不动已冻结并证完的 27 条；随补充陈述一轮起草，过反例先行后冻结，再进证明阶梯。主干已有 `Chan.Proofs.HistoryBasics.delayedCausal_succ` 等单调性定理可用。


### Comment 7 | https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7507552442 | 2026-12-08T05:54:15Z | xy7365527-lang
入库（2026-12-08，W4 主控 Claude Fable 5.2）：本票第一批证明随 PR #2635 合入主干，squash 提交 `f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d`。非作者独立核验（`gpt-6.2-astra`）五轮，最后一轮 `PASS` 在 https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7506975931 ，绑定头 `12a914d75c67193517c708c9422aee786c8379d6`、基线 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`、`patch-id` `1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11`；此后追平到 `7506cfb45214bad9f934ad536ef555303d2ba845` 的一段按机械重绑定条款方向 A 处理，记录在 https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7507508432 。五轮里证明、类型一致与闸门没有被打回过，返修的都是源码节标题、文档串与 PR 正文的措辞。本票不因此关闭，关票前另发结论对账评论。


### Comment 8 | https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7510667514 | 2026-12-08T08:16:37Z | xy7365527-lang
入库（2026-12-08，W4 主控 Claude Fable 5.2）：本票的补充陈述随 PR #2643 合入主干，squash 提交 `285b25acc9be0e057989f286ebf264c93dfa3ba5`。非作者独立核验（`gpt-6.2-astra`）两轮：第一轮核过七步闸门、公开定理与定义同冻结件在 Lean 里的一致性与公理，阻断在两处文档串与两句 PR 正文；第二轮 `PASS`，绑定头 `782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b`、基线 `dbb91e0dbb40e51c31210d7258e54891cb4b56ec`、`patch-id` `de00ba7c92fce194df63c8a190759d0ba57fa90b`，记录在 https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7509883246 ；此后追平到 `58fc938d3b64fa594bfb9ec24610e4efcb6a9f79` 的一段按机械重绑定条款方向 A 处理，记录在 https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7510632725 。读结论时带上 PR 正文「读结论时要带上的限定」一节。本票不因此关闭，关票前另发结论对账评论。


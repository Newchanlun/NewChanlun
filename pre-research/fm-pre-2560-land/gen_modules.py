#!/usr/bin/env python3
from pathlib import Path
import re

SRC = Path("/Volumes/AgentStorage/fm/work/fm-pre-2560-land/research-src")
DST = Path("/Volumes/AgentStorage/fm/work/fm-pre-2560-land/checkout/formal_math/Chan/Proofs")


def strip_print_axioms(text: str) -> str:
    lines = [ln for ln in text.splitlines() if not ln.strip().startswith("#print axioms")]
    return "\n".join(lines).rstrip() + "\n"


def privatize(text: str, names: list[str]) -> str:
    for name in names:
        pat = re.compile(rf"^(theorem|def|abbrev|structure) ({re.escape(name)}\b)", re.M)
        new_text, n = pat.subn(r"private \1 \2", text, count=1)
        assert n == 1, f"failed to privatize {name} (count={n})"
        text = new_text
    return text


def replace_doc_before(text: str, decl_prefix: str, new_doc: str) -> str:
    lines = text.splitlines()
    matches = [i for i, ln in enumerate(lines) if ln.startswith(decl_prefix)]
    assert len(matches) == 1, f"failed to find unique line starting with {decl_prefix!r} (count={len(matches)})"
    idx = matches[0]
    start = idx
    if idx > 0 and lines[idx - 1].rstrip().endswith("-/"):
        j = idx - 1
        while j >= 0 and not lines[j].lstrip().startswith("/--"):
            j -= 1
        assert j >= 0, f"unmatched doc comment before {decl_prefix!r}"
        start = j
    new_lines = lines[:start] + new_doc.rstrip().splitlines() + lines[idx:]
    return "\n".join(new_lines) + "\n"


# 1. PenInvariantsPolarity.lean (from INV_P123.lean)
def build_polarity():
    body = (SRC / "INV_P123.lean").read_text(encoding="utf-8")
    body = strip_print_axioms(body)
    body = body.replace("import R5_Budget\n\nnamespace Fm2560\n\nopen Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base", "")
    body = re.sub(r"\nend Fm2560\s*$", "\n", body)

    priv_names = [
        "equalExtreme_eq_true_iff",
        "equalExtreme_refl",
        "betterExtreme_irrefl",
        "betterExtreme_trans",
        "betterExtreme_of_equal_right",
        "betterExtreme_of_not_better",
        "rewindPivots_pol_inv",
        "stepPivots_pol_inv",
        "foldl_stepPivots_pol_inv",
        "ClusterMatchesTail",
        "StackTimeOrd",
        "StackBestInv",
    ]
    body = privatize(body, priv_names)

    body = replace_doc_before(
        body,
        "structure StackPolInv ",
        """/-- 栈的极性结构不变式：描述 `Chan.Defs.Base.PenPivotCluster` 栈非空、帧内成员与首代表满足
`Chan.Defs.Base.penPivots.equalExtreme`、相邻帧性质交替、且栈底性质等于 `k0`。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem betterExtreme_eq_true_iff ",
        """/-- 为 #2560 第 2 项与第 4 项提供极值比较展开引理：无额外前提，主干
`Chan.Defs.Base.penPivots.betterExtreme` 为真当且仅当同性质且顶取更高、底取更低。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem inv_p1_stack_bottom_kind ",
        """/-- 回答 #2560 第 4 项（INV-P1，不依赖第 1 项 R-5）：
前提为 `Chan.Defs.Base.scanLocalFractals bars = f0 :: fs`（无包含前提不需要）；
结论是在线折栈 `Chan.Defs.Base.penPivots.stepPivots` 的结果栈非空，且栈底帧首代表的性质恒等于
第一个局部分型 `f0` 的性质。
引用主干声明 `Chan.Defs.Base.scanLocalFractals`、`Chan.Defs.Base.ValidPenPair` 与
`Chan.Defs.Base.penPivots.stepPivots`。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem inv_p2_stack_bottom_monotone_replace ",
        """/-- 回答 #2560 第 4 项（INV-P2，不依赖第 1 项 R-5）：
前提为当前栈满足极性不变式 `StackPolInv k0 st`；结论是经单步
`Chan.Defs.Base.penPivots.stepPivots` 后仍满足 `StackPolInv k0`，且栈底帧首代表要么保持不变，
要么恰被本次输入 `x` 替换，并满足同性质且 `Chan.Defs.Base.penPivots.betterExtreme` 为真
（允许等值成员加入帧而不改变帧首代表）。
引用主干声明 `Chan.Defs.Base.penPivots.stepPivots` 与 `Chan.Defs.Base.penPivots.betterExtreme`。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem inv_p3_penPivots_has_global_best ",
        """/-- 回答 #2560 第 4 项（INV-P3 抽象最优形式，不依赖第 1 项 R-5）：
前提仅为 `Chan.Defs.Base.scanLocalFractals bars = f0 :: fs`（不要求无包含）；
结论是 `Chan.Defs.Base.penPivots` 输出链中存在与首分型同性质的分型 `c`，使得扫描表内没有任何
同性质分型按 `Chan.Defs.Base.penPivots.betterExtreme` 严格优于 `c`（允许等值）。
引用主干声明 `Chan.Defs.Base.scanLocalFractals`、`Chan.Defs.Base.penPivots` 与
`Chan.Defs.Base.penPivots.betterExtreme`。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem inv_p3_penPivots_has_global_extreme ",
        """/-- 回答 #2560 第 4 项（INV-P3 显式价格极值形式，不依赖第 1 项 R-5）：
前提仅为 `Chan.Defs.Base.scanLocalFractals bars = f0 :: fs`（不要求无包含）；
结论是 `Chan.Defs.Base.penPivots` 输出链中存在与首分型同性质的分型 `c`，首极性为顶时其极值不低于
全历史所有顶分型，首极性为底时其极值不高于全历史所有底分型（允许等值，不保证首个或唯一）。
引用主干声明 `Chan.Defs.Base.scanLocalFractals`、`Chan.Defs.Base.penPivots` 与
`Chan.Defs.Base.LocalFractal.extreme`。 -/""",
    )

    header = """module

public import Chan.Proofs.PenInvariantsBase

/-!
# 笔解析器栈底极性与全局最优极值不变式（#2560 第 4 项，INV-P1 至 INV-P3）

本模块形式化证明 #2560 第 4 项（INV-P1、INV-P2、INV-P3），仅依赖 `Chan.Proofs.PenInvariantsBase`，
不依赖第 1 项预算证明：
- `inv_p1_stack_bottom_kind`（INV-P1）：扫描非空时，在线折栈非空且栈底帧首代表与第一个局部分型同性质；
- `inv_p2_stack_bottom_monotone_replace`（INV-P2）：单步折栈保持栈极性不变式，栈底帧首代表仅被
  同性质且严格更优的新分型替换；
- `inv_p3_penPivots_has_global_best` 与 `inv_p3_penPivots_has_global_extreme`（INV-P3）：
  最终输出链含首极性的全历史最优极值（允许等值）。
-/

@[expose] public section

namespace Chan.Proofs.PenInvariantsPolarity

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base
open Chan.Proofs.PenInvariantsBase
"""
    out = header + body + "end Chan.Proofs.PenInvariantsPolarity\n"
    (DST / "PenInvariantsPolarity.lean").write_text(out, encoding="utf-8")


# 2. PenInvariantsDual.lean (from INV2_Dual.lean)
def build_dual():
    body = (SRC / "INV2_Dual.lean").read_text(encoding="utf-8")
    body = strip_print_axioms(body)
    body = body.replace(
        "import INV1_Decomp\n\nnamespace Fm2560\n\nopen Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path",
        "",
    )
    body = re.sub(r"\nend Fm2560\s*$", "\n", body)

    priv_names = [
        "dualBar_strictUp_iff",
        "dualBar_contains_iff",
        "hasInclusion_dualBar_iff",
        "dualCluster",
        "dualLocalFractal_extremeAt",
        "dualLocalFractal_center",
        "hullInterval_dual",
        "dualLocalFractal_range",
        "scanFractalsFrom_dual",
        "decide_validPenPair_dual",
        "betterExtreme_dual",
        "equalExtreme_dual",
        "preferPivot_dual",
        "penChoicesSaturatedOld_dual",
        "dualLocalFractal_injective",
        "penChoicesSaturated_dual",
        "penChainUndominated_dual",
    ]
    body = privatize(body, priv_names)

    body = replace_doc_before(
        body,
        "theorem classifyTriple_dual ",
        """/-- 回答 #2560 第 3 项（INV-2 辅助）：无额外前提，主干 `Chan.Defs.Base.classifyTriple` 在
`Chan.Defs.Path.dualBar` 价格对偶下与 `flipTriple` 交换。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem isInclusionFree_dualMergedBar_iff ",
        """/-- 回答 #2560 第 3 项（INV-2）并为第 5、6 项提供对偶桥梁：无额外前提，
`Chan.Defs.Base.IsInclusionFree` 在 `dualMergedBar` 下双向等价。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem dualLocalFractal_extreme ",
        """/-- 回答 #2560 第 3 项（INV-2）并为第 5、6 项提供对偶桥梁：无额外前提，
`dualLocalFractal` 对应的 `Chan.Defs.Base.LocalFractal.extreme` 恰为原极值的 `OrderDual.toDual`。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem scanLocalFractals_dual ",
        """/-- 回答 #2560 第 3 项（INV-2）并为第 5、6 项提供对偶桥梁：无额外前提，
`Chan.Defs.Base.scanLocalFractals` 在 `dualMergedBar` 与 `dualLocalFractal` 下严格等变。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem validPenPair_dual ",
        """/-- 回答 #2560 第 3 项（INV-2）并为第 5、6 项提供对偶桥梁：无额外前提，
`Chan.Defs.Base.ValidPenPair` 在 `dualMergedBar` 与 `dualLocalFractal` 下双向等价。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem inv2_penPivots_dual ",
        """/-- 回答 #2560 第 3 项（INV-2 之保留分型对偶，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，价格取 `OrderDual` 后
`Chan.Defs.Base.penPivots` 的输出等于原输出经 `dualLocalFractal` 逐项对偶（破平策略 `tie` 不变）。
引用主干声明 `Chan.Defs.Base.penPivots` 与 `Chan.Defs.Path.dualBar`。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem inv2_parsePens_dual ",
        """/-- 回答 #2560 第 3 项（INV-2 之笔序列对偶，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，价格取 `OrderDual` 后
`Chan.Defs.Base.parsePens` 的输出等于原输出经 `dualPen` 逐项对偶（破平策略 `tie` 不变）。
引用主干声明 `Chan.Defs.Base.parsePens`。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem inv2_penOnlineState_dual ",
        """/-- 回答 #2560 第 3 项（INV-2 之在线状态对偶，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，价格取 `OrderDual` 后
`Chan.Defs.Base.penOnlineState` 的输出等于原状态经 `dualOnlineState` 翻转方向、保持阶段。
引用主干声明 `Chan.Defs.Base.penOnlineState`。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem validPenDecompOld_dual ",
        """/-- 回答 #2560 第 3 项（INV-2 之旧版分解谓词对偶，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与分型列，无额外输入前提，旧版合法分解谓词
`Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld` 在序对偶下双向等价。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem inv2_validPenDecomp_dual ",
        """/-- 回答 #2560 第 3 项（INV-2 之强化分解谓词对偶，不依赖第 1 项 R-5）：
对任意线性序价格类型、笔规则、合并 K 线列与分型列，无额外输入前提，主干强化分解谓词
`Chan.Defs.Base.ValidPenDecomp`（S⁺）在序对偶下双向等价。
引用主干声明 `Chan.Defs.Base.ValidPenDecomp`。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem klineNormalize_dual ",
        """/-- 回答 #2560 第 3 项（INV-2 之包含处理对偶，不依赖第 1 项 R-5）：
对任意线性序价格类型、初始包含方向策略与原始 K 线列，无额外输入前提，翻转初始方向并对每根 K 线
取 `Chan.Defs.Path.dualBar` 后，`Chan.Defs.Base.klineNormalize` 等于原结果逐根取 `dualMergedBar`。
引用主干声明 `Chan.Defs.Base.klineNormalize` 与 `Chan.Defs.Path.dualBar`。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem inv2_parsePens_klineNormalize_dual ",
        """/-- 回答 #2560 第 3 项（INV-2 端到端对偶，不依赖第 1 项 R-5）：
对任意线性序价格类型、初始包含方向策略、笔规则、原始 K 线列与破平策略，无额外输入前提，
价格取 `OrderDual` 并翻转初始包含方向后，经 `Chan.Defs.Base.klineNormalize` 与
`Chan.Defs.Base.parsePens` 所得笔列等于原笔列经 `dualPen` 逐项对偶（破平策略 `tie` 不变）。
引用主干声明 `Chan.Defs.Base.parsePens`、`Chan.Defs.Base.klineNormalize` 与
`Chan.Defs.Path.dualBar`。 -/""",
    )

    header = """module

public import Chan.Defs.Path.Symmetry
public import Chan.Defs.Base.Pen
public import Chan.Proofs.PenInvariantsOldDecomp

/-!
# 笔解析器序对偶不变式（#2560 第 3 项，INV-2）

本模块形式化证明 #2560 第 3 项（INV-2 对偶性），仅依赖 `Chan.Defs.Path.Symmetry`、
`Chan.Defs.Base.Pen` 与 `Chan.Proofs.PenInvariantsOldDecomp`，不依赖第 1 项预算证明：
价格类型替换为 `OrderDual P`、合并 K 线取 `dualMergedBar`（基于 `Chan.Defs.Path.dualBar` 并交换
`lowAt` 与 `highAt`）、时间序与破平策略 `tie` 保持不变时，`Chan.Defs.Base.penPivots`、
`Chan.Defs.Base.parsePens`、`Chan.Defs.Base.penOnlineState`、`Chan.Defs.Base.ValidPenDecomp`
及 `Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld` 均严格等变或等价；配合
`Chan.Defs.Base.klineNormalize` 翻转初始包含方向后，端到端取笔同样严格等变。
-/

@[expose] public section

namespace Chan.Proofs.PenInvariantsDual

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenInvariantsOldDecomp
"""
    out = header + body + "end Chan.Proofs.PenInvariantsDual\n"
    (DST / "PenInvariantsDual.lean").write_text(out, encoding="utf-8")


# 3. PenInvariantsUniqueness.lean (from TU12_R10_Uniqueness.lean)
def build_uniqueness():
    body = (SRC / "TU12_R10_Uniqueness.lean").read_text(encoding="utf-8")
    body = strip_print_axioms(body)
    body = body.replace(
        "import INV2_Dual\n\nnamespace Fm2560\n\nopen Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path",
        "",
    )
    body = re.sub(r"\nend Fm2560\s*$", "\n", body)

    priv_names = [
        "strictUp_or_strictDown_of_not_hasInclusion",
        "hi_ne_of_not_hasInclusion",
        "strictUp_of_not_hasInclusion_hi_lt",
        "strictDown_of_not_hasInclusion_hi_gt",
        "isInclusionFree_adj",
        "exists_top_between_of_hi_gt",
        "exists_bottom_between_of_lo_lt",
        "top_range_hi_eq_extreme",
        "bottom_range_lo_eq_extreme",
        "isChain_getElem",
    ]
    body = privatize(body, priv_names)

    body = replace_doc_before(
        body,
        "theorem tu12_r10_unique_decomp_any_rule ",
        """/-- 回答 #2560 第 5 项（T-U1-2）与第 6 项（R-10）的统一条件唯一性主定理：
对任意线性序价格类型、任意笔规则 `r`（无论 `r.requireDisjointFractal` 为 `false` 还是 `true`）
与合并 K 线列 `bars`，前提为无包含 `Chan.Defs.Base.IsInclusionFree bars` 且全表
`Chan.Defs.Base.scanLocalFractals bars` 相邻两两满足 `Chan.Defs.Base.ValidPenPair`；
结论是旧版分解谓词 `Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld`（旧 S）与主干强化谓词
`Chan.Defs.Base.ValidPenDecomp`（S⁺）的唯一解均为全表，全表满足 S⁺，且任意破平策略下
`Chan.Defs.Base.penPivots` 的输出均为全表。
引用主干声明 `Chan.Defs.Base.IsInclusionFree`、`Chan.Defs.Base.scanLocalFractals`、
`Chan.Defs.Base.ValidPenPair`、`Chan.Defs.Base.ValidPenDecomp` 与 `Chan.Defs.Base.penPivots`。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem item5_tu12_unique_decomp ",
        """/-- 回答 #2560 第 5 项（T-U1-2）：
前提为不相交开关 `r.requireDisjointFractal = false`、无包含 `Chan.Defs.Base.IsInclusionFree bars`、
以及全表 `Chan.Defs.Base.scanLocalFractals bars` 相邻两两满足 `Chan.Defs.Base.ValidPenPair`；
结论是满足旧版分解谓词 `Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld`（旧 S）的分解恰为全表，
且全表满足主干强化谓词 `Chan.Defs.Base.ValidPenDecomp`（S⁺）。
引用主干声明 `Chan.Defs.Base.PenRule.requireDisjointFractal`、`Chan.Defs.Base.IsInclusionFree`、
`Chan.Defs.Base.scanLocalFractals`、`Chan.Defs.Base.ValidPenPair` 与 `Chan.Defs.Base.ValidPenDecomp`。 -/""",
    )
    body = replace_doc_before(
        body,
        "theorem item6_r10_unique_decomp_disjoint ",
        """/-- 回答 #2560 第 6 项（R-10）：
前提为不相交开关 `r.requireDisjointFractal = true`、无包含 `Chan.Defs.Base.IsInclusionFree bars`、
以及全表 `Chan.Defs.Base.scanLocalFractals bars` 相邻两两满足 `Chan.Defs.Base.ValidPenPair`；
结论是旧版分解谓词 `Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld`（旧 S）与主干强化谓词
`Chan.Defs.Base.ValidPenDecomp`（S⁺）的唯一解均恰为全表，且全表满足 S⁺。
引用主干声明 `Chan.Defs.Base.PenRule.requireDisjointFractal`、`Chan.Defs.Base.IsInclusionFree`、
`Chan.Defs.Base.scanLocalFractals`、`Chan.Defs.Base.ValidPenPair` 与 `Chan.Defs.Base.ValidPenDecomp`。 -/""",
    )

    header = """module

public import Chan.Proofs.PenInvariantsBase
public import Chan.Proofs.PenInvariantsOldDecomp
public import Chan.Proofs.PenInvariantsDecomp
public import Chan.Proofs.PenInvariantsDual

/-!
# 无包含全合法分型链的条件唯一性（#2560 第 5 项 T-U1-2 与第 6 项 R-10）

本模块形式化证明 #2560 第 5 项（T-U1-2）与第 6 项（R-10），并将两者统一为对任意
`Chan.Defs.Base.PenRule` 成立的强定理 `tu12_r10_unique_decomp_any_rule`：
保留无包含前提 `Chan.Defs.Base.IsInclusionFree`，在 `Chan.Defs.Base.scanLocalFractals` 相邻
两两满足 `Chan.Defs.Base.ValidPenPair` 时，显式区分旧版分解谓词
`Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld`（旧 S）与主干强化谓词
`Chan.Defs.Base.ValidPenDecomp`（S⁺），证出二者唯一解均为全表，且任意破平策略下的
`Chan.Defs.Base.penPivots` 输出均为全表。

开关为真的非空正例与被该开关拦截的负例见证见
`ChanTest.PenInvariantsWitnesses.witness_r10_disjoint_switch_separation`。
-/

@[expose] public section

namespace Chan.Proofs.PenInvariantsUniqueness

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenInvariantsBase
open Chan.Proofs.PenInvariantsOldDecomp
open Chan.Proofs.PenInvariantsDecomp
open Chan.Proofs.PenInvariantsDual
"""
    out = header + body + "end Chan.Proofs.PenInvariantsUniqueness\n"
    (DST / "PenInvariantsUniqueness.lean").write_text(out, encoding="utf-8")


if __name__ == "__main__":
    build_polarity()
    build_dual()
    build_uniqueness()
    print("GENERATED 3 MODULES OK")

#!/usr/bin/env python3
"""Mechanically construct merged Fm32Stmts.lean and Fm32Witnesses.lean preserving all unchanged lines verbatim."""

import hashlib
import pathlib

IN_DIR = pathlib.Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-rev-fm32/inputs")
OUT_DIR = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm32")

# 1. Fm32Stmts.lean: exact Fm32Stmts.draft.lean prefix + 2 fixed appended theorems
draft_stmts = (IN_DIR / "Fm32Stmts.draft.lean").read_text(encoding="utf-8")
marker_stmts = "\nend\n\nend Chan.Proofs.PenBasics\n"
assert draft_stmts.endswith(marker_stmts), "Unexpected ending of Fm32Stmts.draft.lean"
prefix_stmts = draft_stmts[: -len(marker_stmts)]

append_stmts = """

/-! ## 第 7 项（追加，核验工位建议、复核工位修订）：已报出且已去末的笔在至少 `k` 步延迟后被整体撤销（强形式） -/

/-- 若价格类型存在六个严格递增的值，则对任意笔规则、破平策略与自然数 `k`，存在无包含合并 K 线历史 `h`、合并下标 `i` 与不小于 `k` 的延迟 `d`，
使下标 `i + d` 在历史内，截到 `i + d` 的前缀上去掉末一笔后已有终点中心为 `i` 的笔且 `i` 是保留端点，
而整列上 `i` 不再是保留端点、笔表为空：前缀上已有的读数在至少 `k` 步之后被延拓撤销，不是读数起初不存在或计数只增。 -/
theorem fm32_merged_settled_pen_erased_after_delay (h6 : fm32HasSixOrdered P) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (MergedBar P)) (i d : Nat),
      IsInclusionFree h ∧ k ≤ d ∧ i + d < h.length ∧
      (fm32MergedSettledPenEndingAt r tie (h.take (i + d + 1)) i).isSome ∧
      fm32MergedHasPivotAt r tie (h.take (i + d + 1)) i = true ∧
      fm32MergedHasPivotAt r tie h i = false ∧
      parsePens r h tie = [] := by
  sorry

/-- 若价格类型存在六个严格递增的值，则对任意初始包含策略、笔规则、破平策略与自然数 `k`，存在原始 K 线历史 `h`、原始下标 `i` 与不小于 `k` 的延迟 `d`，
使下标 `i + d` 在历史内，截到 `i + d` 的前缀归并解析并去掉末一笔后已有终点中心原始来源末端为 `i` 的笔且该处是保留端点，
而整列上该处不再是保留端点、归并解析的笔表为空。 -/
theorem fm32_raw_settled_pen_erased_after_delay (h6 : fm32HasSixOrdered P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (Bar P)) (i d : Nat),
      k ≤ d ∧ i + d < h.length ∧
      (fm32RawSettledPenEndingAtEnd policy r tie (h.take (i + d + 1)) i).isSome ∧
      fm32RawHasPivotAtEnd policy r tie (h.take (i + d + 1)) i = true ∧
      fm32RawHasPivotAtEnd policy r tie h i = false ∧
      parsePens r (klineNormalize policy h) tie = [] := by
  sorry
"""

merged_stmts = prefix_stmts + append_stmts + marker_stmts
(OUT_DIR / "Fm32Stmts.lean").write_text(merged_stmts, encoding="utf-8")

# 2. Fm32Witnesses.lean: exact Fm32Witnesses.revised.lean prefix + optional witness #17
rev_wits = (IN_DIR / "Fm32Witnesses.revised.lean").read_text(encoding="utf-8")
marker_wits = "\nend\n\nend ChanTest.PenBasicsWitnesses\n"
assert rev_wits.endswith(marker_wits), "Unexpected ending of Fm32Witnesses.revised.lean"
prefix_wits = rev_wits[: -len(marker_wits)]

append_wits = """

/-! ## 第 4 项见证（追加，合稿工位补强）：站上边沿并出现非共根反向顶分型仍不成笔 -/

/-- 手给输入：6 根无包含点价列 `[1, 0, 1, 0, 2, 0]`。
首分型是中心在 `1` 的底分型（`first = 0`，`extreme = 0`，`fractalEdge = 1`），
随后在 `first = 3`（中心 `4`）处出现与底分型不共根且极值 `2` 严格高于 `fractalEdge = 1` 的顶分型，
但六种常用笔规则与两种破平、两种初始包含策略下 `parsePens` 均输出 0 笔。 -/
def standAboveWithTopRaw6 : List Nat := [1, 0, 1, 0, 2, 0]

/-- 在 `standAboveWithTopRaw6` 上，底分型之后已出现严格站上其 `fractalEdge` 且首根相距 3 的顶分型，
但在全部六种笔规则、两种破平与两种初始包含策略下仍产出 0 笔（跨度不足）。 -/
theorem fm32_witness_fractalEdge_not_sufficient_with_top :
    let m := mkMergedPoints standAboveWithTopRaw6
    let fs := scanLocalFractals m
    IsInclusionFree m ∧
    fs.length = 4 ∧
    (match fs[0]?, fs[3]? with
      | some a, some b =>
        decide (a.kind = .bottom ∧ a.first = 0 ∧ a.center = 1 ∧ a.extreme = 0 ∧ fractalEdge a = 1) &&
        decide (b.kind = .top ∧ b.first = 3 ∧ b.center = 4 ∧ b.extreme = 2) &&
        decide (a.first + 3 ≤ b.first ∧ fractalEdge a < b.extreme)
      | _, _ => false) = true ∧
    sixRules.all (fun r => bothTies.all (fun tie =>
      (parsePens r m tie).isEmpty &&
      bothPolicies.all (fun p =>
        (parsePens r (klineNormalize p (mkRawPoints standAboveWithTopRaw6)) tie).isEmpty))) = true := by
  decide +kernel
"""

merged_wits = prefix_wits + append_wits + marker_wits
(OUT_DIR / "Fm32Witnesses.lean").write_text(merged_wits, encoding="utf-8")

for name in ("Fm32Stmts.lean", "Fm32Witnesses.lean"):
    p = OUT_DIR / name
    data = p.read_bytes()
    print(f"{name}: {len(data)} bytes, sha256={hashlib.sha256(data).hexdigest()}")

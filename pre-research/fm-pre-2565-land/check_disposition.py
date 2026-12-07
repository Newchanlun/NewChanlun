#!/usr/bin/env python3
"""自动核对八份源文件的全部声明（公开定理 + 私有引理）与入库 10 个文件的去向表，
并生成符合全部口径约束的 PR 正文。"""
import pathlib
import re
import sys

LAND_DIR = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2565-land")
SRC_ROOT = LAND_DIR / "sources/pre-research"
REPO_FM = LAND_DIR / "repo/formal_math"

SRC_FILES = [
    "fm-pre-2556-div/Part1ExtremeRef.lean",
    "fm-pre-2556-div/Part2InternalBranch.lean",
    "fm-pre-2556-div/Part3NestedRightEnd.lean",
    "fm-pre-2556-div/Part4BoundedTerm.lean",
    "fm-pre-2556-div/Part5SmallToBig.lean",
    "fm-pre-2556-audit/AuditWindows.lean",
    "fm-pre-2556-audit/Replay2479.lean",
    "fm-pre-2556-audit/AuditContracts.lean",
]

DST_FILES = [
    ("Chan.Proofs.DivergenceLimitsExtremeRef", "Chan/Proofs/DivergenceLimitsExtremeRef.lean"),
    ("Chan.Proofs.DivergenceLimitsInternalBranch", "Chan/Proofs/DivergenceLimitsInternalBranch.lean"),
    ("Chan.Proofs.DivergenceLimitsNestedRightEnd", "Chan/Proofs/DivergenceLimitsNestedRightEnd.lean"),
    ("Chan.Proofs.DivergenceLimitsBoundedTerm", "Chan/Proofs/DivergenceLimitsBoundedTerm.lean"),
    ("Chan.Proofs.DivergenceLimitsSmallToBig", "Chan/Proofs/DivergenceLimitsSmallToBig.lean"),
    ("ChanTest.Fm2556ExtremeRefWitnesses", "ChanTest/Fm2556ExtremeRefWitnesses.lean"),
    ("ChanTest.Fm2556InternalBranchWitnesses", "ChanTest/Fm2556InternalBranchWitnesses.lean"),
    ("ChanTest.Fm2556Replay2479Witnesses", "ChanTest/Fm2556Replay2479Witnesses.lean"),
    ("ChanTest.Fm2556NestedAndLimitsWitnesses", "ChanTest/Fm2556NestedAndLimitsWitnesses.lean"),
    ("ChanTest.Fm2556SmallToBigWitnesses", "ChanTest/Fm2556SmallToBigWitnesses.lean"),
]

DECL_PAT = re.compile(r"^(private\s+)?(theorem|lemma|example)\s+([^\s:({]+)?")
NS_PAT = re.compile(r"^(namespace|end)\s+([^\s]+)")


def scan_decls(path: pathlib.Path):
    out = []
    ns = []
    for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        m_ns = NS_PAT.match(line)
        if m_ns:
            if m_ns.group(1) == "namespace":
                ns.append(m_ns.group(2))
            elif m_ns.group(1) == "end" and ns:
                ns.pop()
            continue
        m = DECL_PAT.match(line)
        if m:
            vis = "private" if m.group(1) else "public"
            name = m.group(3) or "<anon>"
            qual = ".".join(ns + [name]) if ns else name
            out.append((lineno, vis, name, qual))
    return out


def main():
    # 建立目标侧索引：按 (vis, short_name_or_subns) -> (dst_rel, dst_qual)
    dst_index = {}
    dst_total_pub = 0
    dst_total_priv = 0
    dst_file_stats = []
    for mod, rel in DST_FILES:
        p = REPO_FM / rel
        lines = len(p.read_text(encoding="utf-8").splitlines())
        decls = scan_decls(p)
        pub = sum(1 for _, v, _, _ in decls if v == "public")
        priv = sum(1 for _, v, _, _ in decls if v == "private")
        dst_total_pub += pub
        dst_total_priv += priv
        dst_file_stats.append((rel, mod, lines, pub, priv))
        for _, vis, name, qual in decls:
            # 去掉顶层模块名保留后缀（如 Poly.alternatingJoined 或 makesNewExtreme_mono_ref）
            suffix = qual[len(mod) + 1 :] if qual.startswith(mod + ".") else name
            key = (vis, suffix)
            if key in dst_index:
                raise SystemExit(f"DUPLICATE DST KEY: {key}: {dst_index[key]} vs {(rel, qual)}")
            dst_index[key] = (rel, qual)

    rows = []
    src_total_pub = 0
    src_total_priv = 0
    used_dst = set()

    for srel in SRC_FILES:
        decls = scan_decls(SRC_ROOT / srel)
        for lineno, vis, name, qual in decls:
            if vis == "public":
                src_total_pub += 1
            else:
                src_total_priv += 1
            # 剥离源顶层命名空间（Research2556.PartX / Audit2556.Replay2479 / Audit2556）
            for prefix in (
                "Research2556.Part1.",
                "Research2556.Part2.",
                "Research2556.Part3.",
                "Research2556.Part4.",
                "Research2556.Part5.",
                "Audit2556.Replay2479.",
                "Audit2556.",
            ):
                if qual.startswith(prefix):
                    suffix = qual[len(prefix) :]
                    break
            else:
                suffix = name
            key = (vis, suffix)
            if key not in dst_index:
                raise SystemExit(f"UNMAPPED SOURCE DECL: {srel}:{lineno} {vis} {qual} (key={key})")
            drel, dqual = dst_index[key]
            used_dst.add(key)
            rows.append((srel, lineno, vis, qual, drel, dqual))

    assert src_total_pub == dst_total_pub, f"pub mismatch {src_total_pub} != {dst_total_pub}"
    assert src_total_priv == dst_total_priv, f"priv mismatch {src_total_priv} != {dst_total_priv}"
    assert len(rows) == src_total_pub + src_total_priv
    assert len(used_dst) == len(dst_index), f"extra dst decls: {set(dst_index) - used_dst}"

    print(
        f"SELF-CHECK PASS: source pub={src_total_pub}, priv={src_total_priv}, total={len(rows)}; "
        f"dest pub={dst_total_pub}, priv={dst_total_priv}, total={len(dst_index)}; 1-to-1 bijection verified!"
    )

    # 写出可复用的去向表片段
    table_lines = [
        "| 源文件 | 行号 | 可见性 | 源声明名 | 入库主干路径 | 入库声明名 |",
        "|---|---:|---|---|---|---|",
    ]
    for srel, lineno, vis, qual, drel, dqual in rows:
        vis_zh = "公开" if vis == "public" else "私有"
        table_lines.append(f"| `{srel}` | {lineno} | {vis_zh} | `{qual}` | `formal_math/{drel}` | `{dqual}` |")
    (LAND_DIR / "disposition-table.md").write_text("\n".join(table_lines) + "\n", encoding="utf-8")

    stat_lines = [
        "| 主干路径 | 命名空间 | 行数 | 公开定理数 | 私有引理数 |",
        "|---|---|---:|---:|---:|",
    ]
    tot_lines = 0
    for rel, mod, lines, pub, priv in dst_file_stats:
        tot_lines += lines
        stat_lines.append(f"| `formal_math/{rel}` | `{mod}` | {lines} | {pub} | {priv} |")
    stat_lines.append(f"| **合计** | | **{tot_lines}** | **{dst_total_pub}** | **{dst_total_priv}** |")
    (LAND_DIR / "files-summary.md").write_text("\n".join(stat_lines) + "\n", encoding="utf-8")
    print("Wrote disposition-table.md and files-summary.md")


if __name__ == "__main__":
    main()

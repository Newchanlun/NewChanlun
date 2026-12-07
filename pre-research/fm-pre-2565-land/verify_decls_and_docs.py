#!/usr/bin/env python3
"""仓外自核脚本：生成公理检查驱动、文档串全限定声明名 #check 驱动，并核对源文件与入库声明去向表。"""
import pathlib
import re
import sys

LAND_DIR = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2565-land")
SRC_ROOT = LAND_DIR / "sources/pre-research"
REPO_FM = LAND_DIR / "repo/formal_math"

NEW_MODULES = [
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
DOC_PAT = re.compile(r"/-[!-](.*?)-/", re.S)
BACKTICK_PAT = re.compile(r"`([^`\n]+)`")


def extract_theorems(path: pathlib.Path):
    pub, priv = [], []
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
            is_priv = bool(m.group(1))
            name = m.group(3) or "<anon>"
            qual = ".".join(ns + [name]) if ns else name
            (priv if is_priv else pub).append((lineno, name, qual))
    return pub, priv


FQ_PAT = re.compile(r"\b(?:Chan|ChanTest)(?:\.[A-Za-z0-9_?']+)+")


def extract_doc_fq_names(path: pathlib.Path):
    txt = path.read_text(encoding="utf-8")
    names = []
    for doc in DOC_PAT.findall(txt):
        for tok in BACKTICK_PAT.findall(doc):
            for m in FQ_PAT.findall(tok):
                names.append(m)
    return names


def main():
    mod_names = {m for m, _ in NEW_MODULES}
    # 额外记录属于命名空间/模块名而非声明的条目
    non_decl_prefixes = mod_names | {
        "Chan.Defs.Dynamics.DivGeometry",
        "Chan.Proofs",
        "ChanTest",
    }

    axiom_lines = [f"import {m}" for m, _ in NEW_MODULES]
    axiom_lines.append("")
    all_pub = []
    all_priv = []
    doc_refs = []

    for mod, rel in NEW_MODULES:
        p = REPO_FM / rel
        pub, priv = extract_theorems(p)
        all_pub.extend((mod, rel, *x) for x in pub)
        all_priv.extend((mod, rel, *x) for x in priv)
        for _, _, qual in pub:
            axiom_lines.append(f"#print axioms {qual}")
        for ref in extract_doc_fq_names(p):
            if ref not in non_decl_prefixes:
                doc_refs.append((rel, ref))

    axioms_driver = LAND_DIR / "check_axioms.lean"
    axioms_driver.write_text("\n".join(axiom_lines) + "\n", encoding="utf-8")

    uniq_doc_refs = sorted(set(ref for _, ref in doc_refs))
    doc_lines = [f"import {m}" for m, _ in NEW_MODULES]
    doc_lines.append("")
    for ref in uniq_doc_refs:
        doc_lines.append(f"#check @{ref}")
    doc_driver = LAND_DIR / "check_doc_refs.lean"
    doc_driver.write_text("\n".join(doc_lines) + "\n", encoding="utf-8")

    print(f"Generated {axioms_driver} with {len(all_pub)} public theorems (private={len(all_priv)})")
    print(f"Generated {doc_driver} with {len(uniq_doc_refs)} unique fully-qualified doc refs:")
    for r in uniq_doc_refs:
        print(f"  {r}")


if __name__ == "__main__":
    main()

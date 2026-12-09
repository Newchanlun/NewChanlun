import re
from pathlib import Path

ROOT = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-draft-fm25/formal_math")
OUT = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm25/logs/signal_refs_index.txt")

KEYWORDS = [
    "isThirdBuy", "isThirdSell", "isPseudoThirdBuy", "isPseudoThirdSell",
    "thirdPoint", "thirdGeometry", "BreakoutRetest", "thirdAt", "thirdBuyAt", "thirdSellAt",
    "firstPoint", "isFirstBuy", "isFirstSell", "firstExit", "firstPointAt",
    "secondStrength?", "isSecondBuy", "isSecondSell", "SecondStrength",
    "oscillationPoint", "isOscillationBuy", "isOscillationSell",
    "isConfirmedOscillationBuy", "isConfirmedOscillationSell",
    "phaseAt", "Phase", "StageLedger", "Decomposition",
    "constructionOutcome?", "inConstruction", "rhythmAt?", "rhythmAnchor?", "rhythmTimeline?", "Rhythm",
    "classifyTrend", "Finished"
]
kw_re = re.compile("|".join(re.escape(k) for k in KEYWORDS))
decl_re = re.compile(r"^(?:@\[.*?\]\s*)?(?:private\s+|protected\s+)?(theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z0-9_.'?]+)")

lines_out = []
for sub in ["Chan/Proofs", "Chan/Audit", "ChanTest"]:
    for path in sorted((ROOT / sub).rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        if not kw_re.search(text):
            continue
        rel = path.relative_to(ROOT)
        flines = text.splitlines()
        ns = ""
        matches = []
        for idx, line in enumerate(flines, 1):
            m_ns = re.match(r"^namespace\s+(\S+)", line)
            if m_ns:
                ns = m_ns.group(1)
            m_d = decl_re.match(line)
            if m_d:
                kind, name = m_d.group(1), m_d.group(2)
                # collect signature until := or where
                sig_lines = [line]
                j = idx
                while j < len(flines) and ":=" not in sig_lines[-1] and not sig_lines[-1].strip().endswith("where") and j - idx < 12:
                    sig_lines.append(flines[j])
                    j += 1
                sig = " ".join(s.strip() for s in sig_lines)
                if ":=" in sig:
                    sig = sig.split(":=", 1)[0].strip()
                if kw_re.search(sig):
                    matches.append((idx, kind, f"{ns}.{name}" if ns else name, sig))
        if matches:
            lines_out.append(f"=== {rel} ({len(matches)} decls) ===")
            for ln, kind, fq, sig in matches:
                lines_out.append(f"  L{ln} [{kind}] {fq}")
                lines_out.append(f"      {sig}")

OUT.write_text("\n".join(lines_out), encoding="utf-8")
print(f"Wrote {len(lines_out)} lines to {OUT}")

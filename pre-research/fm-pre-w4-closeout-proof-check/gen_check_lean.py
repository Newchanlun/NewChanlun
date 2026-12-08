#!/usr/bin/env python3
import json, os, re

OUT_DIR = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-closeout-proof-check"
data = json.load(open(os.path.join(OUT_DIR, "extracted_names.json")))

modules = [
    "Chan.Defs.Center.Center",
    "Chan.Proofs.CenterBasics",
    "Chan.Proofs.CenterBasicsDual",
    "Chan.Proofs.CleanSplitBase",
    "Chan.Proofs.InterfaceLaws",
    "ChanTest.CenterBasicsWitnesses",
    "Chan.Proofs.KlineBasics",
    "Chan.Proofs.KlineBasicsDelay",
    "Chan.Proofs.KlineBasicsSettled",
    "Chan.Proofs.PenInvariantsDual",
    "ChanTest.KlineBasicsWitnesses",
    "ChanTest.KlineBasicsDelayWitnesses",
    "ChanTest.KlineBasicsSettledWitnesses",
    "Chan.Defs.Path.History",
    "Chan.Proxy.Ema",
    "Chan.Proxy.Macd",
    "Chan.Proxy.MaArea",
    "Chan.Proofs.ProxyKernel",
    "Chan.Proofs.ProxyKernelMacd",
    "Chan.Proofs.DivergenceCloseout",
    "ChanTest.Closeout2322Regressions",
    "ChanTest.ProxyKernelWitnesses",
    "ChanTest.ProxyKernelMacdWitnesses",
    "Chan.Proofs.StructImpulseBasics",
    "ChanTest.StructImpulseWitnesses",
]

lines = []
for m in modules:
    lines.append(f"import {m}")
lines.append("")
lines.append("set_option pp.universes false")
lines.append("set_option pp.proofs false")
lines.append("")

for name in data["all_names"]:
    lines.append(f"#check @{name}")

with open(os.path.join(OUT_DIR, "CheckAll.lean"), "w") as f:
    f.write("\n".join(lines) + "\n")

print("Wrote CheckAll.lean with", len(data["all_names"]), "#check lines")

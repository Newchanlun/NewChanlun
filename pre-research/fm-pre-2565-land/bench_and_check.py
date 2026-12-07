#!/usr/bin/env python3
"""在 Linux VM 中只读复用外部依赖缓存，按拓扑序编译 10 个新模块（记录耗时与 MaxRSS），
并运行仓外 #print axioms 与文档串全限定声明名 #check 驱动。"""
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time

LAND_DIR = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2565-land")
REPO_FM = LAND_DIR / "repo/formal_math"
PKG_ROOT = pathlib.Path("/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages")
OUT_DIR = pathlib.Path("/tmp/fm-2565-quick")

TARGETS = [
    "Chan.Proofs.DivergenceLimitsExtremeRef",
    "Chan.Proofs.DivergenceLimitsInternalBranch",
    "Chan.Proofs.DivergenceLimitsNestedRightEnd",
    "Chan.Proofs.DivergenceLimitsBoundedTerm",
    "Chan.Proofs.DivergenceLimitsSmallToBig",
    "ChanTest.Fm2556ExtremeRefWitnesses",
    "ChanTest.Fm2556InternalBranchWitnesses",
    "ChanTest.Fm2556Replay2479Witnesses",
    "ChanTest.Fm2556NestedAndLimitsWitnesses",
    "ChanTest.Fm2556SmallToBigWitnesses",
]

IMP_RE = re.compile(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)")


def mod_to_path(mod: str) -> pathlib.Path:
    return REPO_FM / (mod.replace(".", "/") + ".lean")


def run_with_rusage(cmd, env):
    t0 = time.monotonic()
    p = subprocess.Popen(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    stdout_b, stderr_b = p.communicate()
    # communicate() 已回收子进程，改为用独立子进程 + wait4 测精确 ru_maxrss
    raise RuntimeError("unused")


def run_lean_measured(cmd, env):
    t0 = time.monotonic()
    r_out, w_out = os.pipe()
    r_err, w_err = os.pipe()
    p = subprocess.Popen(cmd, env=env, stdout=w_out, stderr=w_err)
    os.close(w_out)
    os.close(w_err)
    out_chunks, err_chunks = [], []
    # 边读避免管道满
    import selectors
    sel = selectors.DefaultSelector()
    sel.register(r_out, selectors.EVENT_READ, out_chunks)
    sel.register(r_err, selectors.EVENT_READ, err_chunks)
    while sel.get_map():
        for key, _ in sel.select():
            chunk = os.read(key.fd, 65536)
            if not chunk:
                sel.unregister(key.fd)
                os.close(key.fd)
            else:
                key.data.append(chunk)
    sel.close()
    _, status, rusage = os.wait4(p.pid, 0)
    dt = time.monotonic() - t0
    rc = os.waitstatus_to_exitcode(status)
    p.returncode = rc
    # Linux ru_maxrss 单位为 KiB
    rss_mib = rusage.ru_maxrss / 1024.0
    return rc, dt, rss_mib, b"".join(out_chunks).decode("utf-8", "replace"), b"".join(err_chunks).decode("utf-8", "replace")


def main():
    if OUT_DIR.exists():
        shutil.rmtree(OUT_DIR)
    OUT_DIR.mkdir(parents=True)

    lean_bin = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
    lp_parts = [str(OUT_DIR)] + sorted(str(p) for p in PKG_ROOT.glob("*/.lake/build/lib/lean"))
    env = dict(os.environ, LEAN_PATH=":".join(lp_parts))

    visited, order = set(), []

    def dfs(mod):
        if mod in visited:
            return
        p = mod_to_path(mod)
        if not p.exists():
            return
        visited.add(mod)
        for line in p.read_text(encoding="utf-8").splitlines():
            m = IMP_RE.match(line.strip())
            if m:
                dfs(m.group(1))
        order.append(mod)

    for t in TARGETS:
        dfs(t)

    print(f"Building {len(order)} modules (39-slice -> 10 target modules)...")
    target_set = set(TARGETS)
    stats_lines = []

    for mod in order:
        src = mod_to_path(mod)
        olean = OUT_DIR / (mod.replace(".", "/") + ".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        cmd = [
            lean_bin,
            "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false",
            "-Dlinter.unusedVariables=true",
            "-DwarningAsError=true",
            f"--root={REPO_FM}",
            "-o",
            str(olean),
            str(src),
        ]
        rc, dt, rss_mib, out, err = run_lean_measured(cmd, env)
        if rc != 0:
            print(f"FAILED {mod} (rc={rc}):")
            if out:
                print(out)
            if err:
                print(err)
            sys.exit(1)
        if mod in target_set:
            line = f"{mod}\t{dt:.2f}s\t{rss_mib:.1f} MiB"
            stats_lines.append(line)
            print(f"OK {line}")

    (LAND_DIR / "module-perf.log").write_text("\n".join(stats_lines) + "\n", encoding="utf-8")

    # 1. 运行 #print axioms 驱动
    print("\n=== Running check_axioms.lean ===")
    rc, dt, rss_mib, out, err = run_lean_measured(
        [lean_bin, "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", str(LAND_DIR / "check_axioms.lean")],
        env,
    )
    (LAND_DIR / "axioms-raw.log").write_text(out + ("\n" + err if err else ""), encoding="utf-8")
    if rc != 0:
        print(f"AXIOMS CHECK FAILED rc={rc}")
        print(out)
        print(err)
        sys.exit(1)
    print(f"check_axioms.lean PASSED in {dt:.2f}s (MaxRSS {rss_mib:.1f} MiB)")

    # 汇总公理（支持 Lean 折行输出）
    ax_pat = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
    no_ax_pat = re.compile(r"'([^']+)' does not depend on any axioms")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    per_mod = {}
    total_checked = 0
    bad_axioms = []
    for m in ax_pat.finditer(out):
        name = m.group(1)
        axs = tuple(sorted(a.strip() for a in m.group(2).split(",") if a.strip()))
        total_checked += 1
        for a in axs:
            if a not in allowed:
                bad_axioms.append((name, a))
        mod = next((t for t in TARGETS if name.startswith(t + ".")), "OTHER")
        per_mod.setdefault(mod, {}).setdefault(axs, []).append(name)
    for m in no_ax_pat.finditer(out):
        name = m.group(1)
        axs = ()
        total_checked += 1
        mod = next((t for t in TARGETS if name.startswith(t + ".")), "OTHER")
        per_mod.setdefault(mod, {}).setdefault(axs, []).append(name)

    summary_lines = [f"Total checked theorems: {total_checked}", f"Disallowed axioms: {len(bad_axioms)}"]
    for t in TARGETS:
        groups = per_mod.get(t, {})
        cnt = sum(len(v) for v in groups.values())
        parts = []
        for axs, names in sorted(groups.items(), key=lambda kv: (len(kv[0]), kv[0])):
            label = "无公理" if not axs else ", ".join(axs)
            parts.append(f"{len(names)} 条（{label}）")
        summary_lines.append(f"- `{t}`（共 {cnt} 条公开定理）：{'；'.join(parts)}")
    summary_text = "\n".join(summary_lines) + "\n"
    (LAND_DIR / "axioms-summary.txt").write_text(summary_text, encoding="utf-8")
    print(summary_text)
    if bad_axioms:
        print("ERROR: disallowed axioms found:", bad_axioms)
        sys.exit(1)

    # 2. 运行文档串全限定声明名 #check 驱动
    print("=== Running check_doc_refs.lean ===")
    rc, dt, rss_mib, out, err = run_lean_measured(
        [lean_bin, "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", str(LAND_DIR / "check_doc_refs.lean")],
        env,
    )
    (LAND_DIR / "doc-refs-check.log").write_text(out + ("\n" + err if err else ""), encoding="utf-8")
    if rc != 0:
        print(f"DOC REFS CHECK FAILED rc={rc}")
        print(out)
        print(err)
        sys.exit(1)
    checked_count = sum(1 for l in out.splitlines() if " : " in l)
    print(f"check_doc_refs.lean PASSED in {dt:.2f}s (checked lines={checked_count}, MaxRSS {rss_mib:.1f} MiB)")

    shutil.rmtree(OUT_DIR)
    print("Cleaned up /tmp/fm-2565-quick. ALL LOCAL CHECKS PASSED!")


if __name__ == "__main__":
    main()

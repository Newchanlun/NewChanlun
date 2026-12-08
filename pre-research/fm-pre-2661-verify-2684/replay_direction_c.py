#!/usr/bin/env python3
"""按 PR #2684 中 .agents/playbooks/shipping.md 方向 C 全部条件精确回放既往 8 次追平。"""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
import yaml

REPO = Path("/var/tmp/fm-pre-2661-verify-2684/repo")
CHECK_RUNS_PATH = Path(sys.argv[1]) if len(sys.argv) > 1 else None

CASES = [
    {
        "label": "#2641",
        "pr": 2641,
        "verified_base": "6077b25898ea3c35859929537bc75219837f418e",
        "verified_head": "c22fc9818889658f915c516ffd6623e785571455",
        "new_base": "c0b5cffbd2ff443725cf380fc441773415401935",
        "new_head": "269ce23235c469365f6875a94839a75a064e62ee",
        "recorded_patch_id": "0b2a57d540646ea1a9a12a5988a9d89c42b72b20",
        "prev_verdict": "PASS+NOTES",
        "prev_comment": "https://github.com/Newchanlun/NewChanlun/pull/2641#issuecomment-7506753102",
        "prev_main_match": True,
        "check_key": "2641",
    },
    {
        "label": "#2644",
        "pr": 2644,
        "verified_base": "dbb91e0dbb40e51c31210d7258e54891cb4b56ec",
        "verified_head": "78bd371bd4e9ccdbe913bcd88f4493bb46283cbd",
        "new_base": "5310bd6b3e243f46c095e83f213e7281d05f0afb",
        "new_head": "8dde87bbca74145fbdba18cfb15e7f07f040dfad",
        "recorded_patch_id": "fb09034655b94dea22cfd5cd7365779db21d7ed4",
        "prev_verdict": "PASS+NOTES",
        "prev_comment": "https://github.com/Newchanlun/NewChanlun/pull/2644#issuecomment-7509717746",
        "prev_main_match": True,
        "check_key": "2644",
    },
    {
        "label": "#2654 (第1次)",
        "pr": 2654,
        "verified_base": "45472a75a0f72140f85ebdad99d4d9bc54fa38c6",
        "verified_head": "142e215f5c1d5a45d3ca3bca0c03d940441244c3",
        "new_base": "32dcee8581d27429a5b829b87372424c01d66611",
        "new_head": "830a08c6f89e0e3f517ebab09b8d7575071ba0eb",
        "recorded_patch_id": "ce30866967f32a6ffbdf0d0dcdbc8beb3591bffd",
        "prev_verdict": "PASS+NOTES",
        "prev_comment": "https://github.com/Newchanlun/NewChanlun/pull/2654#issuecomment-7517502380",
        "prev_main_match": True,
        "check_key": "2654-1",
    },
    {
        "label": "#2654 (第2次)",
        "pr": 2654,
        "verified_base": "45472a75a0f72140f85ebdad99d4d9bc54fa38c6",
        "verified_head": "142e215f5c1d5a45d3ca3bca0c03d940441244c3",
        "new_base": "96b43ebd206f2d9c7589cd8f99af294aa21abaa6",
        "new_head": "a678c5b9e3a9e049758f71e818785a24cf7f303c",
        "recorded_patch_id": "ce30866967f32a6ffbdf0d0dcdbc8beb3591bffd",
        "prev_verdict": "PASS+NOTES",
        "prev_comment": "https://github.com/Newchanlun/NewChanlun/pull/2654#issuecomment-7517720097",
        "prev_main_match": True,
        "check_key": "2654-2",
    },
    {
        "label": "#2663",
        "pr": 2663,
        "verified_base": "b39a675e24bd9bbc53292fc1e1b5f6d895dc138f",
        "verified_head": "6843702b8e7f793cd6d6a1c41b432a9691a4f89a",
        "new_base": "283e0c175dbc034ab6d477f886e9ff3f44cbb634",
        "new_head": "26292422fe785e2aa55f3d2f84108f5b239c3e40",
        "recorded_patch_id": "b4f286787143d69e5dadcf400dbe76ce02c3ede1",
        "prev_verdict": "PASS",
        "prev_comment": "https://github.com/Newchanlun/NewChanlun/pull/2663#issuecomment-7520003948",
        "prev_main_match": True,
        "check_key": "2663",
    },
    {
        "label": "#2665",
        "pr": 2665,
        "verified_base": "c5bd33b8445ed64567cadea0ccde83326f3b290a",
        "verified_head": "1c3c711ff5284e4aac03405b0d32e914f3c51709",
        "new_base": "fab255327932ae0df0fc1a72d2d60ed19b86da2b",
        "new_head": "6791ac5798a6eeb72720beafa5fb1c03445d801e",
        "recorded_patch_id": "3673763a8d7353a99873a292bfd654cdc59a2d34",
        "prev_verdict": "PASS",
        "prev_comment": "https://github.com/Newchanlun/NewChanlun/pull/2665#issuecomment-7525357952",
        "prev_main_match": True,
        "check_key": "2665",
    },
    {
        "label": "#2671",
        "pr": 2671,
        "verified_base": "c69a98bd5476a1e6ef9755700cfc9ae50572c5ca",
        "verified_head": "b71e8e085ccfdcd494e049bf20254bbce400c97b",
        "new_base": "c5bd33b8445ed64567cadea0ccde83326f3b290a",
        "new_head": "427d01c8ba32a8fdb7a045214638fed1d11a00e8",
        "recorded_patch_id": "17f20cdf57c7c9c8bd0df4881407d9153d19d378",
        "prev_verdict": "PASS+NOTES",
        "prev_comment": "https://github.com/Newchanlun/NewChanlun/pull/2671#issuecomment-7524660463",
        "prev_main_match": True,
        "check_key": "2671",
    },
    {
        "label": "#2681",
        "pr": 2681,
        "verified_base": "452c9276cf6bd2e8c57f393d39af854d80b6da55",
        "verified_head": "da90b7972d1fbc3afe57d3c6d83231a4bf641dc4",
        "new_base": "931fe91b72cac43d9a13d4e26d650a731cd3fc2f",
        "new_head": "fdb3cdfc7a699a10103bf3c71ea8fee320b126ca",
        "recorded_patch_id": "cd787665963141ff72e873905e18cd5e8430961d",
        "prev_verdict": "PASS",
        "prev_comment": "https://github.com/Newchanlun/NewChanlun/pull/2681#issuecomment-7529448064",
        "prev_main_match": True,
        "check_key": "2681",
    },
]

LAB_TRUSTED_RE = re.compile(
    r"^formal_lab/(lakefile\.toml|lakefile\.lean|lake-manifest\.json|lean-toolchain|\.gitignore)$",
    re.ASCII | re.IGNORECASE,
)

EXCLUDED_MAIN_RES = [
    re.compile(p, re.ASCII | re.IGNORECASE)
    for p in [
        r"^formal_lab(/|$)",
        r"^formal_math(/|$)",
        r"^\.github/workflows/formal-math\.yml$",
        r"^\.github/workflows/devskim\.yml$",
        r"^\.github/devskim(/|$)",
        r"^\.github/devskim-.*\.json$",
        r"^scripts(/|$)",
        r"^tests(/|$)",
        r"^s_session/tests(/|$)",
        r"^\.agents/playbooks/shipping\.md$",
        r"^AGENTS\.md$",
    ]
]

HIGH_RISK_LIVE_RES = [
    re.compile(p)
    for p in [
        r"^rust/src/bin/(x_|e_|b_|production_)[^/]*session[^/]*\.rs$",
        r"^rust/src/(economic_session|trading|funding_record)/",
        r"^rust/src/funding_record\.rs$",
        r"^trading_system/(live|execution)/",
        r"^trading_system/config/broker_config\.py$",
        r"^src/newchan/trading/",
        r"^tws_margin_check\.py$",
        r"^analysis/buy_28316_warrant\.py$",
    ]
]

HIGH_RISK_CRED_RES = [
    re.compile(p, re.IGNORECASE)
    for p in [
        r"\.(pem|key|p12|pfx|p8)$",
        r"(^|/)\.env(\.[^/]*)?$",
        r"(^|/)\.(envrc|netrc|npmrc|pypirc)$",
        r"(^|/)id_(rsa|ed25519|ecdsa|dsa)$",
        r"(^|/)(secrets?|credentials?)\.(json|ya?ml|toml|ini)$",
    ]
]


def git(*args, check=True):
    return subprocess.run(
        ["git", "-C", str(REPO), *args],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=check,
    )


def parse_raw_z(raw_bytes):
    parts = raw_bytes.split(b"\0")
    entries = []
    i = 0
    while i < len(parts):
        if not parts[i]:
            i += 1
            continue
        meta = parts[i].decode("utf-8")
        path = parts[i + 1].decode("utf-8")
        i += 2
        # :old_mode new_mode old_oid new_oid status
        m = meta.lstrip(":").split()
        old_mode, new_mode, old_oid, new_oid, status = m[0], m[1], m[2], m[3], m[4]
        entries.append({
            "old_mode": old_mode,
            "new_mode": new_mode,
            "old_oid": old_oid,
            "new_oid": new_oid,
            "status": status,
            "path": path,
        })
    return entries


def patch_id(a, b):
    diff_out = git("diff", a, b).stdout
    p = subprocess.run(["git", "patch-id", "--stable"], input=diff_out, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
    return p.stdout.decode("utf-8").strip().split()[0]


def is_ancestor(a, b):
    r = git("merge-base", "--is-ancestor", a, b, check=False)
    return r.returncode == 0


def rev_parse_tree(commit, subdir):
    r = git("rev-parse", "--verify", f"{commit}:{subdir}", check=False)
    return (r.returncode == 0, r.stdout.decode("utf-8").strip())


def check_ci_yml_contract(old_rev, new_rev, entry):
    reasons = []
    if entry["old_mode"] != "100644" or entry["new_mode"] != "100644":
        reasons.append(f"ci.yml 模式不是双端 100644 ({entry['old_mode']}->{entry['new_mode']})")
        return False, reasons
    old_txt = git("show", f"{old_rev}:.github/workflows/ci.yml").stdout.decode("utf-8")
    new_txt = git("show", f"{new_rev}:.github/workflows/ci.yml").stdout.decode("utf-8")
    old_doc = yaml.safe_load(old_txt)
    new_doc = yaml.safe_load(new_txt)
    old_top = {k: v for k, v in old_doc.items() if k != "jobs"}
    new_top = {k: v for k, v in new_doc.items() if k != "jobs"}
    if old_top != new_top:
        diff_keys = sorted(set(old_top) ^ set(new_top) | {k for k in set(old_top) & set(new_top) if old_top[k] != new_top[k]})
        reasons.append(f"ci.yml 非 jobs 顶层字段变化: {diff_keys}")
    old_jobs = old_doc.get("jobs", {})
    new_jobs = new_doc.get("jobs", {})
    for j in ("changes", "test", "ci-ok"):
        if old_jobs.get(j) != new_jobs.get(j):
            # 详细记录变化字段
            oj = old_jobs.get(j) or {}
            nj = new_jobs.get(j) or {}
            changed_fields = sorted(set(oj) ^ set(nj) | {k for k in set(oj) & set(nj) if oj[k] != nj[k]})
            reasons.append(f"ci.yml jobs.{j} 定义变化 (字段: {changed_fields})")
    return (len(reasons) == 0), reasons


def check_high_risk(path):
    for rx in HIGH_RISK_LIVE_RES:
        if rx.search(path):
            return f"实盘下单与资金({rx.pattern})"
    for rx in HIGH_RISK_CRED_RES:
        if rx.search(path):
            return f"密钥与凭证({rx.pattern})"
    return None


def main():
    check_runs = {}
    if CHECK_RUNS_PATH and CHECK_RUNS_PATH.exists():
        check_runs = json.loads(CHECK_RUNS_PATH.read_text(encoding="utf-8"))

    results = []
    for c in CASES:
        vb, vh, nb, nh = c["verified_base"], c["verified_head"], c["new_base"], c["new_head"]
        reasons = []
        details = {}

        pr_raw = git("diff", "--raw", "-z", "--no-renames", "--no-abbrev", vb, vh).stdout
        main_raw = git("diff", "--raw", "-z", "--no-renames", "--no-abbrev", vb, nb).stdout
        new_pr_raw = git("diff", "--raw", "-z", "--no-renames", "--no-abbrev", nb, nh).stdout

        pr_entries = parse_raw_z(pr_raw)
        main_entries = parse_raw_z(main_raw)
        pr_paths = [e["path"] for e in pr_entries]
        main_paths = [e["path"] for e in main_entries]

        details["pr_paths"] = pr_paths
        details["main_paths"] = main_paths

        # 1. 零交集
        overlap = sorted(set(pr_paths) & set(main_paths))
        if overlap:
            reasons.append(f"两侧路径有交集: {overlap}")

        # 1. 方向 C 本 PR 侧
        if not any(p.startswith("formal_lab/") for p in pr_paths):
            reasons.append("本 PR 缺少规范小写 formal_lab/ 路径")
        for e in pr_entries:
            p = e["path"]
            if not (p.startswith("formal_lab/") or p == ".github/devskim-reviewed-1488.json"):
                reasons.append(f"本 PR 路径越出方向 C 白名单: {p}")
            for side_name, mode in (("old", e["old_mode"]), ("new", e["new_mode"])):
                if mode not in ("000000", "100644", "100755"):
                    reasons.append(f"本 PR 路径 {p} {side_name}_mode 非普通文件: {mode}")
            if LAB_TRUSTED_RE.match(p):
                reasons.append(f"本 PR 触及研究库构建配置: {p}")

        # 1. 方向 C 追平侧
        ci_contract_info = None
        for e in main_entries:
            p = e["path"]
            # 受管祖先大小写变体
            if re.match(r"^\.github(/|$)", p, re.ASCII | re.IGNORECASE) and not p.startswith(".github/"):
                reasons.append(f"追平侧 .github 大小写变体: {p}")
            if re.match(r"^\.github/workflows(/|$)", p, re.ASCII | re.IGNORECASE) and not p.startswith(".github/workflows/"):
                reasons.append(f"追平侧 .github/workflows 大小写变体: {p}")
            if "/" not in p:
                reasons.append(f"追平侧命中根目录文件: {p}")
            for rx in EXCLUDED_MAIN_RES:
                if rx.match(p):
                    reasons.append(f"追平侧命中排除路径({rx.pattern}): {p}")
                    break
            if p == ".github/workflows/ci.yml":
                ok_ci, ci_reasons = check_ci_yml_contract(vb, nb, e)
                ci_contract_info = {"ok": ok_ci, "reasons": ci_reasons}
                if not ok_ci:
                    reasons.extend(ci_reasons)
        details["ci_contract"] = ci_contract_info

        # 2. 谱系四条祖先关系
        anc = {
            "vb_vh": is_ancestor(vb, vh),
            "vb_nb": is_ancestor(vb, nb),
            "nb_nh": is_ancestor(nb, nh),
            "vh_nh": is_ancestor(vh, nh),
        }
        details["ancestors"] = anc
        for k, v in anc.items():
            if not v:
                reasons.append(f"祖先关系不满足: {k}")

        # 2. 最终 squash 树逐字节恒等
        raw_equal = (pr_raw == new_pr_raw)
        details["raw_equal"] = raw_equal
        details["pr_raw_sha256"] = hashlib.sha256(pr_raw).hexdigest()
        details["new_pr_raw_sha256"] = hashlib.sha256(new_pr_raw).hexdigest()
        if not raw_equal:
            reasons.append("最终树 --raw -z 差分不逐字节相等")

        # 2. patch-id
        pid_old = patch_id(vb, vh)
        pid_new = patch_id(nb, nh)
        details["patch_id_old"] = pid_old
        details["patch_id_new"] = pid_new
        details["patch_id_recorded"] = c["recorded_patch_id"]
        if pid_new != c["recorded_patch_id"] or pid_old != c["recorded_patch_id"]:
            reasons.append(f"patch-id 不一致: old={pid_old}, new={pid_new}, recorded={c['recorded_patch_id']}")

        # 2. 两棵树对象 ID
        ok_vh_lab, t_vh_lab = rev_parse_tree(vh, "formal_lab")
        ok_nh_lab, t_nh_lab = rev_parse_tree(nh, "formal_lab")
        ok_vh_fm, t_vh_fm = rev_parse_tree(vh, "formal_math")
        ok_nh_fm, t_nh_fm = rev_parse_tree(nh, "formal_math")
        details["trees"] = {
            "vh_lab": [ok_vh_lab, t_vh_lab],
            "nh_lab": [ok_nh_lab, t_nh_lab],
            "vh_fm": [ok_vh_fm, t_vh_fm],
            "nh_fm": [ok_nh_fm, t_nh_fm],
        }
        if not (ok_vh_lab and ok_nh_lab and t_vh_lab == t_nh_lab):
            reasons.append(f"formal_lab 树对象 ID 不一致: {t_vh_lab} vs {t_nh_lab}")
        if not (ok_vh_fm and ok_nh_fm and t_vh_fm == t_nh_fm):
            reasons.append(f"formal_math 树对象 ID 不一致: {t_vh_fm} vs {t_nh_fm}")

        # 3. 高风险路径
        hr_hits = []
        for p in sorted(set(pr_paths) | set(main_paths)):
            hit = check_high_risk(p)
            if hit:
                hr_hits.append((p, hit))
        details["high_risk_hits"] = hr_hits
        if hr_hits:
            reasons.append(f"命中高风险路径: {hr_hits}")

        # 5. 新头必需检查
        cr = check_runs.get(c["check_key"], {}).get("selected", [])
        ci_ok_pass = any(r["name"] == "ci-ok" and r["app_id"] == 15368 and r["status"] == "completed" and r["conclusion"] == "success" for r in cr)
        devskim_pass = any(r["name"] == "DevSkim" and r["app_id"] == 15368 and r["status"] == "completed" and r["conclusion"] == "success" for r in cr)
        details["checks"] = {"ci_ok_pass": ci_ok_pass, "devskim_pass": devskim_pass, "runs": cr}
        if not (ci_ok_pass and devskim_pass):
            reasons.append(f"新头必需检查未全部由 App 15368 通过 (ci-ok={ci_ok_pass}, DevSkim={devskim_pass})")

        hit_c = (len(reasons) == 0)
        results.append({
            "label": c["label"],
            "pr": c["pr"],
            "verified_head": vh,
            "new_head": nh,
            "verified_base": vb,
            "new_base": nb,
            "hit_direction_c": hit_c,
            "reasons": reasons,
            "prev_verdict": c["prev_verdict"],
            "prev_comment": c["prev_comment"],
            "details": details,
        })

    print(json.dumps(results, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()

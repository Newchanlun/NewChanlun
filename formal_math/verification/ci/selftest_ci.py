#!/usr/bin/env python3
"""#2315（FM-06）CI 流水线端到端自测套件（运行于 Linux + bwrap + Lean 4.36.0）。

覆盖 #2315 评论 7176006564 全部六条硬要求与 precheck.py 形状约束：
  T1  工作流静态审计（无 paths 过滤、pull_request_target、contents: read、全 SHA 钉选、
      无表达式注入进 run:、受保护环境）+ 全部 .sh `bash -n`
  T2  仓内模式与 precheck.py 合规（ci/ 与 formal-math.yml 全 100644、无禁止 Lake 名、
      未放行报 TRUST_UNAPPROVED、放行绿）
  T3  materialize.py 非 -I 隔离拒绝
  T4  非 formal_math PR（追平 main）快速路径绿
  T5  非 formal_math PR（落后 main，唯一 merge-base）快速路径绿
  T6  要求 1 必红：proof/* 改 .github/workflows/formal-math.yml -> PATH_SCOPE + TRUSTED_DRIFT
  T7  要求 6 默认红：infra/* 改 ci/ 无放行 -> TRUST_UNAPPROVED
  T8  要求 6 放行绿：同提交带 --trusted-change-approved 跑完 run.py + lake check + comparator
  T9  落后 main 且改了 formal_math -> NOT_ANCESTOR 红
  T10 合法 proof/* PR 全流程绿（run.py 七步 + lake check + 正式 ChanChallenge 两段隔离 comparator）
  T11 含 admit 的 proof/* PR 必红
  T12 要求 4 必红：正式 comparator.json 含非空 definition_names -> 门 5 拒收
  T13 要求 4 必红：正式 comparator.json 含非标准公理 sorryAx -> 门 5 拒收
  T14 要求 4 隔离核验：materialize.py challenge 物理不含任何证明目录文件
  T15 要求 3 隔离核验：bwrap_pkgbind.sh 剥除 --share-net、双参 --chmod、未注入 fail-closed 且沙箱内无法写只读依赖目录
  T16 mode=main 快进快速路径与完整主干门
  T17 B2 回归：mode=main 非快进回退禁止快速路径，强制重型门
  T18 B1 回归：损坏 ChallengeFalse.lean.in 时 comparator.sh 必须判红（不得假绿）
  T19 C1 回归：comparator 封闭顶层键白名单、双配置共存、非法 challenge_module、有 ChanChallenge 缺配置必红
  T20 R21 清单包 Git 取料自检：忽略规则、原始追踪字节、索引标记、隔离 Git 配置和只读绑定计划
  T21 R21 取料与门 5：五个内容根与两个顶层模块、配置来源、原样空锚与缺配置红
  T22 R21 调用协议：自举与放行、私有工作目录、唯一绿行、退出码优先
  T23 #2551 回归：run_lake_check.sh --log 实时流式落盘输出、保留真实退出码与写日志 fail-loud

用法：
  python3 -I formal_math/verification/ci/selftest_ci.py [--repo <仓库根目录>] [--static-only]
"""
import sys

if not sys.flags.isolated:
    import posix
    try:
        posix.write(2, b"selftest_ci.py must run with python3 -I\n")
    except BaseException:  # noqa: BLE001
        pass
    posix._exit(2)

import hashlib  # noqa: E402
import json  # noqa: E402
import os  # noqa: E402
import re  # noqa: E402
import shutil  # noqa: E402
import stat  # noqa: E402
import subprocess  # noqa: E402
import tempfile  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_REPO = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
GIT_ENV = {
    "PATH": os.environ.get("PATH", os.defpath),
    "LC_ALL": "C",
    "GIT_AUTHOR_NAME": "CI Selftest",
    "GIT_AUTHOR_EMAIL": "selftest@example.invalid",
    "GIT_COMMITTER_NAME": "CI Selftest",
    "GIT_COMMITTER_EMAIL": "selftest@example.invalid",
    "GIT_NO_REPLACE_OBJECTS": "1",
    "GIT_CONFIG_NOSYSTEM": "1",
    "GIT_CONFIG_GLOBAL": os.devnull,
    "GIT_GRAFT_FILE": os.devnull,
    "GIT_TERMINAL_PROMPT": "0",
}


def run(argv, cwd=None, env=None, check=False):
    p = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if check and p.returncode != 0:
        raise AssertionError(f"命令失败 ({p.returncode}): {argv}\nSTDOUT:\n{p.stdout}\nSTDERR:\n{p.stderr}")
    return p


def git(repo, *args):
    return run(["git", "-C", repo, *args], env=GIT_ENV, check=True).stdout.strip()


def write_text(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    os.chmod(path, 0o644)


def copy_tree_files(src_root, dst_root):
    for dirpath, _, filenames in os.walk(src_root):
        for fn in filenames:
            src = os.path.join(dirpath, fn)
            rel = os.path.relpath(src, src_root)
            dst = os.path.join(dst_root, rel)
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            shutil.copyfile(src, dst)
            os.chmod(dst, 0o644)


EXPECTED_PRT_TYPES = ["opened", "synchronize", "reopened"]


def _strip_yaml_comment(line):
    in_single = False
    in_double = False
    i = 0
    while i < len(line):
        ch = line[i]
        if ch == "'" and not in_double:
            in_single = not in_single
        elif ch == '"' and not in_single:
            in_double = not in_double
        elif ch == "\\" and in_double:
            i += 2
            continue
        elif ch == "#" and not in_single and not in_double:
            if i == 0 or line[i - 1].isspace():
                return line[:i]
        i += 1
    return line


_ON_EMPTY_MAP_RE = re.compile(r"^([A-Za-z][A-Za-z0-9_.-]*):$")
_ON_SINGLE_QUOTED_RE = re.compile(r"^([A-Za-z][A-Za-z0-9_.-]*):\s+'[^']*'$")
_ON_PLAIN_SCALAR_RE = re.compile(r"^([A-Za-z][A-Za-z0-9_.-]*):\s+([A-Za-z0-9][A-Za-z0-9_./-]*)$")
_ON_INLINE_LIST_RE = re.compile(
    r"^([A-Za-z][A-Za-z0-9_.-]*):\s+\[(?:\s*([A-Za-z0-9][A-Za-z0-9_./-]*(?:\s*,\s*[A-Za-z0-9][A-Za-z0-9_./-]*)*)\s*)?\]$"
)
_ON_BLOCK_ITEM_RE = re.compile(r"^-\s+([A-Za-z0-9][A-Za-z0-9_./-]*)$")


def _parse_on_subset_line(stripped):
    """白名单文法校验 on 区块内单行，拒绝锚点、标签、块标量、引号键、空列表项等一切未支持语法。"""
    m = _ON_EMPTY_MAP_RE.fullmatch(stripped)
    if m:
        return ("map_empty", m.group(1), None)
    m = _ON_INLINE_LIST_RE.fullmatch(stripped)
    if m:
        items = [x.strip() for x in m.group(2).split(",")] if m.group(2) else []
        return ("map_list", m.group(1), items)
    m = _ON_SINGLE_QUOTED_RE.fullmatch(stripped)
    if m:
        return ("map_scalar", m.group(1), None)
    m = _ON_PLAIN_SCALAR_RE.fullmatch(stripped)
    if m:
        return ("map_scalar", m.group(1), None)
    m = _ON_BLOCK_ITEM_RE.fullmatch(stripped)
    if m:
        return ("list_item", None, m.group(1))
    raise AssertionError(f"on 区块出现超出无 PyYAML 白名单文法的行: {stripped}")


def _parse_on_block_no_yaml(wf):
    """无 PyYAML 时按严格正面文法与缩进栈将顶层 on 区块解析为等价 Python dict/list（遇任何未支持或歧义语法即 fail-closed）。"""
    lines = wf.splitlines()
    on_active = False
    found_on = 0
    on_map = None
    # 栈元素: [indent, node_kind("map"|"list"), container, last_empty_key]
    stack = []
    for line in lines:
        raw = _strip_yaml_comment(line).rstrip()
        if not raw.strip():
            continue
        assert "\t" not in line[:len(line) - len(line.lstrip())], "无 PyYAML 解析器拒绝 Tab 缩进"
        indent = len(raw) - len(raw.lstrip(" "))
        stripped = raw.lstrip(" ")
        if not on_active:
            if indent == 0:
                key, sep, val = stripped.partition(":")
                if sep and key.strip().strip("'\"") in ("on", "true", "True", "TRUE"):
                    assert key == "on" and not val.strip(), f"无法安全解析顶层 on 写法: {stripped}"
                    found_on += 1
                    on_active = True
                    on_map = {}
                    stack = []
            continue
        if indent == 0:
            on_active = False
            key, sep, val = stripped.partition(":")
            if sep and key.strip().strip("'\"") in ("on", "true", "True", "TRUE"):
                assert key == "on" and not val.strip(), f"无法安全解析顶层 on 写法: {stripped}"
                found_on += 1
                on_active = True
                on_map = {}
                stack = []
            continue
        kind, key, val = _parse_on_subset_line(stripped)
        if not stack:
            assert kind != "list_item", f"on 区块顶层不允许列表项: {stripped}"
            stack.append([indent, "map", on_map, None])
        elif indent > stack[-1][0]:
            parent_indent, parent_kind, parent_obj, pending_key = stack[-1]
            assert parent_kind == "map" and pending_key is not None, f"非法子缩进（前驱非空值映射键）: {stripped}"
            child = [] if kind == "list_item" else {}
            parent_obj[pending_key] = child
            stack[-1][3] = None
            stack.append([indent, "list" if kind == "list_item" else "map", child, None])
        else:
            while stack and stack[-1][0] > indent:
                stack.pop()
            assert stack and stack[-1][0] == indent, f"on 区块缩进不一致或非法回退: {stripped}"
        cur_indent, cur_kind, cur_obj, _ = stack[-1]
        if cur_kind == "list":
            assert kind == "list_item", f"块列表内混入非列表项: {stripped}"
            cur_obj.append(val)
            stack[-1][3] = None
        else:
            assert kind != "list_item", f"映射块内混入裸列表项: {stripped}"
            if cur_obj is on_map:
                assert kind == "map_empty", f"on 顶层事件仅接受无内联值的简单键块: {stripped}"
            assert key not in cur_obj, f"on 区块存在重复键: {key}"
            if kind == "map_empty":
                cur_obj[key] = None
                stack[-1][3] = key
            elif kind == "map_list":
                cur_obj[key] = val
                stack[-1][3] = None
            else:
                cur_obj[key] = val
                stack[-1][3] = None
    assert found_on == 1 and isinstance(on_map, dict), f"顶层 on 块数异常: {found_on}"
    return on_map


def _extract_prt_types_no_yaml(wf):
    on_map = _parse_on_block_no_yaml(wf)
    assert "pull_request_target" in on_map and isinstance(on_map["pull_request_target"], dict), (
        "on.pull_request_target 缺失或不是映射"
    )
    prt_cfg = on_map["pull_request_target"]
    assert "paths" not in prt_cfg and "paths-ignore" not in prt_cfg, "pull_request_target 禁止 paths 过滤"
    prt_types = prt_cfg.get("types")
    assert isinstance(prt_types, list), f"on.pull_request_target.types 须为列表，实际: {prt_types!r}"
    for it in prt_types:
        assert isinstance(it, str) and re.fullmatch(r"[A-Za-z0-9_]+", it), f"非法 types 项: {it!r}"
    return prt_types


def _assert_no_yaml_rejects(wf_text, label):
    try:
        got = _extract_prt_types_no_yaml(wf_text)
    except AssertionError:
        return
    assert got != EXPECTED_PRT_TYPES, f"无 PyYAML 解析器误放行反例（{label}）: {got}"


def test_t1_workflow_and_shell(repo):
    wf_path = os.path.join(repo, ".github", "workflows", "formal-math.yml")
    with open(wf_path, encoding="utf-8") as f:
        wf = f.read()

    # 无 PyYAML 白名单缩进栈解析器正反控，无论本机是否装 PyYAML 均执行。
    assert _extract_prt_types_no_yaml(wf) == EXPECTED_PRT_TYPES, (
        f"无 PyYAML 解析结果不符: {_extract_prt_types_no_yaml(wf)}"
    )
    block_list_ok = wf.replace(
        "    types: [opened, synchronize, reopened]",
        "    types:\n      - opened\n      - synchronize\n      - reopened",
        1,
    )
    assert block_list_ok != wf and _extract_prt_types_no_yaml(block_list_ok) == EXPECTED_PRT_TYPES
    bad_branch_indent = wf.replace(
        "    branches: [main]",
        "    branches:\n        - main\n      - release",
        1,
    )
    assert bad_branch_indent != wf, "未能构造 branches 缩进不一致反例"
    _assert_no_yaml_rejects(bad_branch_indent, "branches 块列表缩进不一致")
    bad_push_dash = wf.replace(
        "  push:\n    branches: [main]",
        "  push: -",
        1,
    )
    assert bad_push_dash != wf, "未能构造 push: - 非法事件反例"
    _assert_no_yaml_rejects(bad_push_dash, "push: - 非法事件写法")
    bad_scalar_dash = wf.replace(
        "        type: string",
        "        type: -",
        1,
    )
    assert bad_scalar_dash != wf, "未能构造标量单独短横反例"
    _assert_no_yaml_rejects(bad_scalar_dash, "普通标量为单独短横")
    spoof_comment = wf.replace(
        "types: [opened, synchronize, reopened]",
        "types: [opened, reopened] # types: [opened, synchronize, reopened]",
        1,
    )
    assert spoof_comment != wf, "未能构造注释伪造反例"
    _assert_no_yaml_rejects(spoof_comment, "行尾注释伪造")
    with_ready = wf.replace(
        "types: [opened, synchronize, reopened]",
        "types: [opened, synchronize, reopened, ready_for_review]",
        1,
    )
    _assert_no_yaml_rejects(with_ready, "额外 ready_for_review")
    empty_comma_item = wf.replace(
        "types: [opened, synchronize, reopened]",
        "types: [opened, , synchronize, reopened]",
        1,
    )
    assert empty_comma_item != wf, "未能构造空列表项反例"
    _assert_no_yaml_rejects(empty_comma_item, "内联列表逗号间空项")
    anchored_block = wf.replace(
        "        description: '配合 trusted_change_approved 放行指定 infra PR（留空则跑 main 主干门）'",
        "        description: &desc |\n          fake_key: fake_value",
        1,
    )
    assert anchored_block != wf, "未能构造带锚点块标量反例"
    _assert_no_yaml_rejects(anchored_block, "带锚点块标量")
    tagged_block = wf.replace(
        "        description: '配合 trusted_change_approved 放行指定 infra PR（留空则跑 main 主干门）'",
        "        description: !!str |\n          fake_key: fake_value",
        1,
    )
    assert tagged_block != wf, "未能构造带标签块标量反例"
    _assert_no_yaml_rejects(tagged_block, "带标签块标量")
    quoted_and_block = wf.replace(
        "  pull_request_target:\n    branches: [main]\n    types: [opened, synchronize, reopened]",
        '  "pull_request_target":\n    branches: [main]\n    types: [opened, reopened]',
        1,
    ).replace(
        "        description: '配合 trusted_change_approved 放行指定 infra PR（留空则跑 main 主干门）'",
        "        description: |\n          pull_request_target:\n            types: [opened, synchronize, reopened]",
        1,
    )
    assert quoted_and_block != wf, "未能构造引号键与块标量伪造反例"
    _assert_no_yaml_rejects(quoted_and_block, "引号键加块标量正文伪造")
    nested_fake = (
        "on:\n"
        "  workflow_dispatch:\n"
        "    inputs:\n"
        "      pull_request_target:\n"
        "        types: [opened, synchronize, reopened]\n"
    )
    _assert_no_yaml_rejects(nested_fake, "非直接子键嵌套 pull_request_target")

    # 若有 PyYAML 则同时做语法解析
    try:
        import yaml  # type: ignore
        parsed = yaml.safe_load(wf)
        assert isinstance(parsed, dict), "workflow 顶层不是对象"
        on_block = parsed.get(True) or parsed.get("on")
        assert isinstance(on_block, dict), "缺少 on 区块"
        assert "pull_request_target" in on_block, "缺少 pull_request_target"
        assert "pull_request" not in on_block, "不得使用 on.pull_request 触发必需检查"
        prt_cfg = on_block.get("pull_request_target") or {}
        assert "paths" not in prt_cfg, "pull_request_target 禁止 paths 过滤"
        prt_types = prt_cfg.get("types") or []
        assert prt_types == EXPECTED_PRT_TYPES, (
            f"pull_request_target.types 应避免 ready_for_review 重复触发重型作业，实际: {prt_types}"
        )
        assert "paths" not in (on_block.get("push") or {}), "push 禁止 paths 过滤"
        assert parsed.get("permissions") == {"contents": "read"}, "permissions 必须严格为 contents: read"
        assert "concurrency" not in parsed, "不得使用顶层共享 concurrency（防 paranoid 阻塞主干/放行门）"
        jobs = parsed.get("jobs") or {}
        assert set(jobs.keys()) >= {"formal-math-pr", "formal-math-trusted-release", "formal-math-main", "formal-math-paranoid"}
        assert jobs["formal-math-trusted-release"].get("environment") == "formal-math-trusted-change"
        # 四个作业各自独立 concurrency 组，所有 dispatch 限定 main；push 门绑定触发提交。
        groups = {}
        for jname in ("formal-math-pr", "formal-math-trusted-release", "formal-math-main", "formal-math-paranoid"):
            conc = jobs[jname].get("concurrency") or {}
            assert conc.get("group"), f"{jname} 缺少作业级 concurrency.group"
            groups[jname] = conc["group"]
        assert len(set(groups.values())) == 4, f"作业并发组碰撞: {groups}"
        for jname in ("formal-math-trusted-release", "formal-math-main", "formal-math-paranoid"):
            assert "github.ref == 'refs/heads/main'" in str(jobs[jname].get("if", "")), \
                f"{jname} 缺少 github.ref == 'refs/heads/main' 约束"
        assert wf.count("::add-mask::$auth") == 2, "fetch_pr 须对 $auth 做 ::add-mask::"
        # 检查所有 uses 均为 40 位 SHA 钉选、checkout 不保留凭据、run: 不直接插值不可信表达式
        bad_expr = re.compile(r"\$\{\{\s*(github\.event\.pull_request\.|inputs\.)")
        for jname, jdef in jobs.items():
            for step in jdef.get("steps", []):
                if "uses" in step:
                    assert re.fullmatch(r"[^@]+@[0-9a-f]{40}", step["uses"]), f"{jname} action 未钉选 SHA: {step['uses']}"
                    if step["uses"].startswith("actions/checkout@"):
                        opts = step["with"]
                        want = "${{ github.sha }}" if jname == "formal-math-main" else "main"
                        assert opts["ref"] == want and opts["persist-credentials"] is False
                if "run" in step:
                    assert not bad_expr.search(step["run"]), f"{jname} step.run 含未隔离表达式: {step['name']}"
    except ImportError:
        assert "pull_request_target:" in wf
        assert _extract_prt_types_no_yaml(wf) == EXPECTED_PRT_TYPES, "pull_request_target.types 应仅含 opened/synchronize/reopened"
        assert not re.search(r"(?m)^\s*paths(?:-ignore)?:", wf)
        assert "environment: formal-math-trusted-change" in wf
        assert wf.count("::add-mask::$auth") == 2
        for m in re.finditer(r"uses:\s*(\S+)", wf):
            assert re.fullmatch(r"[^@]+@[0-9a-f]{40}", m.group(1)), f"action 未钉选 SHA: {m.group(1)}"
    assert wf.count('if [ "$PR_HEAD_REPO" != "$REPO_FULL" ]') == 1
    assert wf.count("--phase heavy --mode pr --trusted-change-approved") == 1
    assert wf.count("--phase heavy --mode main") == 1

    # 全部 .sh 做 bash -n
    ci_dir = os.path.join(repo, "formal_math", "verification", "ci")
    sh_files = [os.path.join(ci_dir, fn) for fn in sorted(os.listdir(ci_dir)) if fn.endswith(".sh")]
    assert len(sh_files) >= 6, f".sh 数量过少: {sh_files}"
    for p in sh_files:
        run(["bash", "-n", p], check=True)
    # 全仓工作流与 ci/ 下文件在磁盘上无执行位，且 ci/ 内不含 LAKE_NAMES 原名
    lake_names = {"lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain", ".lake"}
    for root in (ci_dir,):
        for dp, _, fns in os.walk(root):
            for fn in fns:
                assert fn.lower() not in lake_names, f"ci/ 下禁止出现 Lake 配置原名: {fn}"
                fp = os.path.join(dp, fn)
                mode = stat.S_IMODE(os.lstat(fp).st_mode)
                assert (mode & 0o111) == 0, f"formal_math 下不允许执行位: {fp} ({oct(mode)})"
    wf_mode = stat.S_IMODE(os.lstat(wf_path).st_mode)
    assert (wf_mode & 0o111) == 0, f"formal-math.yml 不允许执行位 ({oct(wf_mode)})"


def test_t2_precheck_compliance(repo):
    """核对当前仓库 HEAD（及其父提交）对 precheck.py 的形状与放行规则完全合规。"""
    precheck = os.path.join(repo, "formal_math", "verification", "precheck", "precheck.py")
    if not os.path.isfile(precheck):
        raise AssertionError(f"缺少 precheck.py: {precheck}")
    head = git(repo, "rev-parse", "HEAD")
    # 1) 自身对自身：整棵 formal_math 形状与模式必须 100% 绿
    p_self = run([sys.executable, "-I", precheck, repo, head, head, "main"])
    assert p_self.returncode == 0 and p_self.stdout.strip() == f"PRECHECK GREEN OK {head} role=-", \
        f"T2 整树形状失败: {p_self.returncode}\n{p_self.stdout}\n{p_self.stderr}"
    # 2) 仅在当前提交是 #2315 纯增量时测父提交；不把后续混合合入当成 infra。
    parent_p = run(["git", "-C", repo, "rev-parse", "--verify", "--quiet", "HEAD^^{commit}"], env=GIT_ENV)
    if parent_p.returncode == 0:
        parent = parent_p.stdout.strip()
        diff_names = git(repo, "diff", "--name-only", f"{parent}..{head}").splitlines()
        if diff_names and all(p == ".github/workflows/formal-math.yml" or
                              p.startswith("formal_math/verification/ci/") for p in diff_names):
            p_red = run([sys.executable, "-I", precheck, repo, parent, head, "infra/t2-check"])
            assert p_red.returncode == 1 and "TRUST_UNAPPROVED" in p_red.stdout, \
                f"T2 未放行应报 TRUST_UNAPPROVED: {p_red.returncode}\n{p_red.stdout}"
            p_ok = run([sys.executable, "-I", precheck, "--trusted-change-approved", repo, parent, head, "infra/t2-check"])
            assert p_ok.returncode == 0 and p_ok.stdout.strip() == f"PRECHECK GREEN OK {head} role=infra", \
                f"T2 放行应绿: {p_ok.returncode}\n{p_ok.stdout}\n{p_ok.stderr}"


def test_t3_materialize_isolated(repo):
    mat = os.path.join(repo, "formal_math", "verification", "ci", "materialize.py")
    p = run([sys.executable, mat, "configs"])
    assert p.returncode == 2, f"不带 -I 期望退 2，实际 {p.returncode}"


def build_mini_repo(src_repo, tmp):
    mini = os.path.join(tmp, "mini-repo")
    os.makedirs(mini)
    git(mini, "init", "-b", "main")

    # 拷贝 #2312 过审的 precheck、runner、auditor 以及本票 ci/ 与 formal-math.yml
    for rel in (
        "formal_math/verification/precheck/precheck.py",
        "formal_math/verification/runner/run.py",
        ".github/workflows/formal-math.yml",
        "scripts/fm_env.sh",
    ):
        src = os.path.join(src_repo, rel)
        dst = os.path.join(mini, rel)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copyfile(src, dst)
        os.chmod(dst, 0o644)

    copy_tree_files(os.path.join(src_repo, "formal_math/verification/auditor"),
                    os.path.join(mini, "formal_math/verification/auditor"))
    copy_tree_files(os.path.join(src_repo, "formal_math/verification/ci"),
                    os.path.join(mini, "formal_math/verification/ci"))

    # 构造只依赖 Lean 核心（packages=[]）的最小合规 formal_math 包，含 ChanChallenge 与 comparator.json
    write_text(os.path.join(mini, "formal_math/lean-toolchain"), "leanprover/lean4:v4.36.0\n")
    write_text(os.path.join(mini, "formal_math/lakefile.toml"), """name = "chan"
version = "0.1.0"
defaultTargets = ["Chan", "ChanTest", "ChanChallenge"]

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
linter.unusedVariables = true

[[lean_lib]]
name = "Chan"
globs = ["Chan.*"]

[[lean_lib]]
name = "ChanTest"
roots = ["ChanTest.Probe"]
globs = ["ChanTest.+"]

[[lean_lib]]
name = "ChanChallenge"
globs = ["ChanChallenge.+"]
""")
    write_text(os.path.join(mini, "formal_math/lake-manifest.json"), json.dumps({
        "version": "1.3.0",
        "packagesDir": ".lake/packages",
        "packages": [],
        "name": "chan",
        "lakeDir": ".lake",
        "fixedToolchain": False,
    }, indent=1) + "\n")
    write_text(os.path.join(mini, "formal_math/README.md"), "# mini\n")
    write_text(os.path.join(mini, "formal_math/HISTORY.md"), "# history\n")
    write_text(os.path.join(mini, "formal_math/formalization.yaml"), "{}\n")
    write_text(os.path.join(mini, "formal_math/garbage-signoffs.yaml"), "{}\n")

    write_text(os.path.join(mini, "formal_math/Chan/Defs/Val.lean"), """module

@[expose] public section

namespace Chan.Defs

def double (n : Nat) : Nat := n + n

end Chan.Defs
""")
    write_text(os.path.join(mini, "formal_math/Chan/Thm/Basic.lean"), """module

public import Chan.Defs.Val

public section

namespace Chan.Thm

theorem double_eq (n : Nat) : Chan.Defs.double n = n + n := rfl

end Chan.Thm
""")
    write_text(os.path.join(mini, "formal_math/ChanChallenge/Goal.lean"), """module

public import Chan.Defs.Val

public section

namespace Chan.Thm

theorem double_eq (n : Nat) : Chan.Defs.double n = n + n := by
  exact Eq.refl _

end Chan.Thm
""")
    write_text(os.path.join(mini, "formal_math/ChanTest/Probe.lean"), """module

/-- 门禁每次先读这个私有定理的证明体，再审计包里的声明。 -/
private theorem gateProofProbe : (1 : Nat) < 2 := by decide
""")
    write_text(os.path.join(mini, "formal_math/Chan.lean"), """module

public import Chan.Defs.Val
public import Chan.Thm.Basic
""")
    # 先用空锁算一次真实锁哈希，确保基线 statement-lock.json 严格匹配
    write_text(os.path.join(mini, "formal_math/statement-lock.json"), "{}\n")
    write_text(os.path.join(mini, "formal_math/verification/comparator.json"), json.dumps({
        "challenge_module": "ChanChallenge.Goal",
        "solution_module": "Chan.Thm.Basic",
        "theorem_names": ["Chan.Thm.double_eq"],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }, indent=2) + "\n")
    write_text(os.path.join(mini, "docs/init.txt"), "init\n")

    git(mini, "add", ".")
    git(mini, "commit", "-m", "init mini")
    c0 = git(mini, "rev-parse", "HEAD")

    # 借 run.py 算出 Chan.Defs.double 的精确锁哈希并回写基线
    pkg_dir = os.path.join(tmp, "empty-pkgs")
    os.makedirs(pkg_dir, exist_ok=True)
    wd = os.path.join(tmp, "wd-lock")
    p = run([sys.executable, "-I", os.path.join(mini, "formal_math/verification/runner/run.py"),
             "--repo", mini, "--base", c0, "--head", c0, "--branch", "main",
             "--workdir", wd, "--packages", pkg_dir])
    assert p.returncode == 1, f"期望缺锁判红，实际 {p.returncode}\n{p.stdout}\n{p.stderr}"
    locks = {}
    for line in p.stdout.splitlines():
        m = re.match(r"FM RED env LOCK_UNLISTED [^:]+:(\S+) 现算 ([0-9a-f]{64})", line)
        if m:
            locks[m.group(1)] = m.group(2)
    assert "Chan.Defs.double" in locks, f"未提取到锁哈希: {p.stdout}"
    shutil.rmtree(wd)

    write_text(os.path.join(mini, "formal_math/statement-lock.json"), json.dumps(locks, sort_keys=True, indent=2) + "\n")
    git(mini, "add", "formal_math/statement-lock.json")
    git(mini, "commit", "--amend", "--no-edit")
    base = git(mini, "rev-parse", "HEAD")
    return mini, base, pkg_dir


def package_fixture(tmp):
    pkg_dir = os.path.join(tmp, "packages")
    pkg = os.path.join(pkg_dir, "sample")
    os.makedirs(pkg)
    git(pkg, "init", "-b", "main")
    write_text(os.path.join(pkg, "sentinel.txt"), "immutable\n")
    write_text(os.path.join(pkg, ".gitignore"), "ignored-output\n")
    write_text(os.path.join(pkg, "lakefile.toml"), 'name = "sample"\n')
    git(pkg, "add", ".")
    git(pkg, "commit", "-m", "dependency fixture")
    rev = git(pkg, "rev-parse", "HEAD")
    manifest = os.path.join(tmp, "test-manifest.json")
    write_text(manifest, json.dumps({"packages": [{
        "name": "sample", "type": "git", "rev": rev,
        "configFile": "lakefile.toml", "url": "https://example.invalid/sample",
    }]}))
    return pkg_dir, pkg, manifest


def package_wrapper(repo, tmp, pkg_dir, manifest, binary):
    wrap = os.path.join(tmp, "wrapper.sh")
    lake_dir = os.path.join(tmp, "fake-proj/.lake")
    run(["bash", os.path.join(repo, "formal_math/verification/ci/bwrap_pkgbind.sh"),
         "--emit", wrap, "--lake-dir", lake_dir, "--packages", pkg_dir,
         "--manifest", manifest, "--bwrap", binary, "--offline"], check=True)
    return wrap, lake_dir


def test_t15_bwrap_pkgbind_ro_offline(repo, tmp):
    pkg_dir, pkg, manifest = package_fixture(tmp)
    git(pkg, "config", "http.extraHeader", "local-only-sentinel")
    os.mkdir(os.path.join(pkg_dir, "unlisted"))
    wrap, lake_dir = package_wrapper(repo, tmp, pkg_dir, manifest, shutil.which("bwrap"))
    p = run([
        "env", "-i", wrap, "--ro-bind", "/", "/", "--tmpfs", "/tmp",
        "--dev", "/dev", "--proc", "/proc", "--bind", lake_dir, lake_dir,
        "--clearenv", "--setenv", "PATH", "/usr/bin:/bin",
        "--unshare-all", "--die-with-parent", "--new-session", "--share-net",
        "--", "/bin/sh", "-eu", "-c", """
        test -z "$(awk 'NR>2 && $1 != "lo:" {print $1}' /proc/net/dev)"
        grep -qx immutable "$1/sample/sentinel.txt"
        test ! -e "$1/unlisted"
        ! grep -q local-only-sentinel "$1/sample/.git/config"
        git -C "$1/sample" cat-file -t HEAD
        if touch "$1/sample/pwned" 2>/dev/null; then exit 11; fi
        """, "test", lake_dir + "/packages",
    ])
    assert p.returncode == 0, f"T15 失败 ({p.returncode}): {p.stdout}\n{p.stderr}"


def test_t20_packages(repo, tmp):
    pkg_dir, pkg, manifest = package_fixture(tmp)
    mat = os.path.join(repo, "formal_math/verification/ci/materialize.py")
    args = [sys.executable, "-I", mat, "verify-packages", "--file", manifest, "--packages", pkg_dir]
    write_text(os.path.join(pkg, "ignored-output"), "由受信 .gitignore 排除\n")
    for name in ("Demo.olean", "Demo.trace"):
        write_text(os.path.join(pkg, ".lake/build/lib/lean", name), name)
    with open(os.path.join(pkg, ".git/config"), "rb") as stream:
        config_before = stream.read()
    run(args, check=True)
    with open(os.path.join(pkg, ".git/config"), "rb") as stream:
        assert stream.read() == config_before
    git(pkg, "update-index", "--assume-unchanged", "sentinel.txt")
    assert run(args).returncode == 2
    git(pkg, "update-index", "--no-assume-unchanged", "sentinel.txt")
    write_text(os.path.join(pkg, "sentinel.txt"), "tracked-but-different\n")
    assert run(args).returncode == 2
    write_text(os.path.join(pkg, "sentinel.txt"), "immutable\n")
    for rel in (".git/objects/info/alternates", "extra.txt"):
        path = os.path.join(pkg, rel)
        write_text(path, "test\n")
        assert run(args).returncode == 2
        os.unlink(path)
    git(pkg, "config", "http.extraHeader", "local-only-sentinel")
    result = run(args)
    assert result.returncode == 2 and "local-only-sentinel" not in result.stderr
    os.mkdir(os.path.join(pkg_dir, "unlisted"))
    wrap, lake_dir = package_wrapper(repo, tmp, pkg_dir, manifest, "/bin/echo")
    opts = ["env", "-i", wrap, "--ro-bind", "/", "/", "--bind", lake_dir, lake_dir]
    p = run([*opts, "--chmod", "0755", "--share-net", "--share-net", "--clearenv", "--unshare-all",
             "--chdir", os.path.dirname(lake_dir), "--", "/bin/true"], check=True)
    assert p.stdout.count("--share-net") == 1 and "--chmod 0755 --share-net" in p.stdout
    assert "--ro-bind / /" not in p.stdout and "--disable-userns" in p.stdout
    assert f'{wrap}.git/sample {lake_dir}/packages/sample/.git' in p.stdout, p.stdout
    assert f"{pkg} {lake_dir}/packages/sample" in p.stdout and "unlisted" not in p.stdout
    with open(f"{wrap}.git/sample/config", encoding="utf-8") as stream:
        assert "local-only-sentinel" not in stream.read()
    assert run([*opts, "--clearenv", "--", "/bin/true"]).returncode == 2
    assert run([*opts, "--clearenv", "--unshare-all", "/bin/true"]).returncode == 2

    # 回归（#2315）：非 root 下 prepare_packages.sh 必须先移入同父目录再冻结只读并原子发布，
    # 避免跨父目录移动只读目录触发 EACCES；重复发布到已存在目录须退 2。
    prep_tmp = os.path.join(tmp, "prepare-packages-test")
    os.mkdir(prep_tmp)
    _, clean_pkg, clean_manifest = package_fixture(prep_tmp)
    mini_repo = os.path.join(prep_tmp, "repo")
    os.makedirs(os.path.join(mini_repo, "formal_math"))
    git(mini_repo, "init", "-b", "main")
    write_text(
        os.path.join(mini_repo, "formal_math/lakefile.toml"),
        'name = "demo"\n[[require]]\nname = "sample"\n',
    )
    with open(clean_manifest, encoding="utf-8") as stream:
        manifest_text = stream.read()
    write_text(os.path.join(mini_repo, "formal_math/lake-manifest.json"), manifest_text)
    write_text(os.path.join(mini_repo, "formal_math/lean-toolchain"), "leanprover/lean4:v4.36.0\n")
    git(mini_repo, "add", ".")
    git(mini_repo, "commit", "-m", "baseline configs")
    base_rev = git(mini_repo, "rev-parse", "HEAD")

    stub_bin = os.path.join(prep_tmp, "bin")
    os.mkdir(stub_bin)
    lake_stub = os.path.join(stub_bin, "lake")
    write_text(
        lake_stub,
        f"#!/bin/sh\nset -eu\n"
        f'[ "$*" = "exe cache get" ] || exit 9\n'
        f"mkdir -p .lake/packages\n"
        f'cp -R "{clean_pkg}" .lake/packages/sample\n',
    )
    os.chmod(lake_stub, 0o755)

    out_parent = os.path.join(prep_tmp, "publish-root")
    out_dir = os.path.join(out_parent, "fm-packages")
    prep_env = dict(os.environ, PATH=f"{stub_bin}:{os.environ.get('PATH', '')}")
    prep_script = os.path.join(repo, "formal_math/verification/ci/prepare_packages.sh")
    try:
        res = run(
            ["bash", prep_script, "--repo", mini_repo, "--base", base_rev, "--out", out_dir + "/"],
            env=prep_env,
            check=True,
        )
        assert "FM_CI PACKAGES_OK count=1" in res.stdout, res.stdout
        assert os.path.isfile(os.path.join(out_dir, "sample/sentinel.txt"))
        assert (stat.S_IMODE(os.lstat(out_dir).st_mode) & 0o222) == 0
        for dp, dns, fns in os.walk(out_dir):
            for entry in (*dns, *fns):
                fp = os.path.join(dp, entry)
                assert (stat.S_IMODE(os.lstat(fp).st_mode) & 0o222) == 0, f"未剥除写位: {fp}"
        leftovers = [n for n in os.listdir(out_parent) if n.startswith("fm-dep-")]
        assert not leftovers, f"发布后残留临时目录: {leftovers}"
        dup = run(
            ["bash", prep_script, "--repo", mini_repo, "--base", base_rev, "--out", out_dir],
            env=prep_env,
        )
        assert dup.returncode == 2, f"已存在输出目录应退 2，实际 {dup.returncode}\n{dup.stdout}\n{dup.stderr}"

        # 含不可读 0300 子目录时，冻结遍历必须中止发布且不留 fm-dep-* 暂存目录
        bad_stub_bin = os.path.join(prep_tmp, "bin-unreadable")
        os.mkdir(bad_stub_bin)
        bad_lake = os.path.join(bad_stub_bin, "lake")
        write_text(
            bad_lake,
            f"#!/bin/sh\nset -eu\n"
            f'[ "$*" = "exe cache get" ] || exit 9\n'
            f"mkdir -p .lake/packages\n"
            f'cp -R "{clean_pkg}" .lake/packages/sample\n'
            f"mkdir -p .lake/packages/sample/.git/unreadable_dir\n"
            f"printf 'writable\\n' > .lake/packages/sample/.git/unreadable_dir/f.txt\n"
            f"chmod 0600 .lake/packages/sample/.git/unreadable_dir/f.txt\n"
            f"chmod 0300 .lake/packages/sample/.git/unreadable_dir\n",
        )
        os.chmod(bad_lake, 0o755)
        bad_out = os.path.join(out_parent, "fm-packages-unreadable")
        bad_env = dict(os.environ, PATH=f"{bad_stub_bin}:{os.environ.get('PATH', '')}")
        bad_res = run(
            ["bash", prep_script, "--repo", mini_repo, "--base", base_rev, "--out", bad_out],
            env=bad_env,
        )
        assert bad_res.returncode != 0, f"含 0300 不可读目录应中止发布: {bad_res.stdout}\n{bad_res.stderr}"
        assert not os.path.lexists(bad_out), f"失败发布不得产出目标目录: {bad_out}"
        leftovers2 = [n for n in os.listdir(out_parent) if n.startswith("fm-dep-")]
        assert not leftovers2, f"失败清理后残留临时目录: {leftovers2}"

        # 回归（#2315）：解包后存在 .olean 时，prepare_packages.sh 必须以 --no-build --no-cache query
        # 预热全部包模块并修复缺失或 15 字节非标准 .hash 边车，再冻结写位；query 失败时中止发布且无残留。
        prewarm_stub_bin = os.path.join(prep_tmp, "bin-prewarm")
        os.mkdir(prewarm_stub_bin)
        query_log = os.path.join(prep_tmp, "prewarm-query.log")
        prewarm_lake = os.path.join(prewarm_stub_bin, "lake")
        write_text(
            prewarm_lake,
            f"#!/bin/sh\nset -eu\n"
            f'if [ "$*" = "exe cache get" ]; then\n'
            f"  mkdir -p .lake/packages\n"
            f'  cp -R "{clean_pkg}" .lake/packages/sample\n'
            f"  mkdir -p .lake/packages/sample/.lake/build/lib/lean/Sub\n"
            f"  printf 'demo-olean' > .lake/packages/sample/.lake/build/lib/lean/Demo.olean\n"
            f"  printf '985716560142465' > .lake/packages/sample/.lake/build/lib/lean/Demo.olean.hash\n"
            f"  printf 'sub-olean' > .lake/packages/sample/.lake/build/lib/lean/Sub/Mod.olean\n"
            f"  exit 0\n"
            f"fi\n"
            f'[ "${{1:-}}" = "--no-build" ] && [ "${{2:-}}" = "--no-cache" ] && [ "${{3:-}}" = "query" ] || exit 9\n'
            f'[ "${{GIT_ALLOW_PROTOCOL+x}}" = "x" ] && [ -z "${{GIT_ALLOW_PROTOCOL}}" ] || exit 10\n'
            f"shift 3\n"
            f'printf "%s\\n" "$*" > "{query_log}"\n'
            f"printf '0985716560142465' > .lake/packages/sample/.lake/build/lib/lean/Demo.olean.hash\n"
            f"printf '0123456789abcdef' > .lake/packages/sample/.lake/build/lib/lean/Sub/Mod.olean.hash\n"
            f'for t in "$@"; do\n'
            f'  printf "%s\\n" "$t"\n'
            f"done\n",
        )
        os.chmod(prewarm_lake, 0o755)
        prewarm_out = os.path.join(out_parent, "fm-packages-prewarm")
        prewarm_env = dict(os.environ, PATH=f"{prewarm_stub_bin}:{os.environ.get('PATH', '')}")
        prewarm_res = run(
            ["bash", prep_script, "--repo", mini_repo, "--base", base_rev, "--out", prewarm_out],
            env=prewarm_env,
            check=True,
        )
        assert "prewarmed 2 package module(s) across 1 batch(es)" in prewarm_res.stdout, prewarm_res.stdout
        assert "FM_CI PACKAGES_OK count=1" in prewarm_res.stdout, prewarm_res.stdout
        with open(query_log, encoding="utf-8") as stream:
            assert stream.read().strip() == "@sample/+Demo:olean @sample/+Sub.Mod:olean"
        demo_hash = os.path.join(prewarm_out, "sample/.lake/build/lib/lean/Demo.olean.hash")
        sub_hash = os.path.join(prewarm_out, "sample/.lake/build/lib/lean/Sub/Mod.olean.hash")
        with open(demo_hash, encoding="utf-8") as stream:
            assert stream.read() == "0985716560142465"
        with open(sub_hash, encoding="utf-8") as stream:
            assert stream.read() == "0123456789abcdef"
        assert (stat.S_IMODE(os.lstat(demo_hash).st_mode) & 0o222) == 0
        assert (stat.S_IMODE(os.lstat(sub_hash).st_mode) & 0o222) == 0
        assert not [n for n in os.listdir(out_parent) if n.startswith("fm-dep-")]

        # query 失败或返回行数不匹配时必须中止发布且不残留暂存目录
        for case_name, query_body in (
            ("fail", "echo 'prewarm boom' >&2; exit 1"),
            ("short", 'printf "only-one-line\\n"'),
        ):
            fail_bin = os.path.join(prep_tmp, f"bin-prewarm-{case_name}")
            os.mkdir(fail_bin)
            fail_lake = os.path.join(fail_bin, "lake")
            write_text(
                fail_lake,
                f"#!/bin/sh\nset -eu\n"
                f'if [ "$*" = "exe cache get" ]; then\n'
                f"  mkdir -p .lake/packages\n"
                f'  cp -R "{clean_pkg}" .lake/packages/sample\n'
                f"  mkdir -p .lake/packages/sample/.lake/build/lib/lean/Sub\n"
                f"  printf 'a' > .lake/packages/sample/.lake/build/lib/lean/Demo.olean\n"
                f"  printf 'b' > .lake/packages/sample/.lake/build/lib/lean/Sub/Mod.olean\n"
                f"  exit 0\n"
                f"fi\n"
                f"{query_body}\n",
            )
            os.chmod(fail_lake, 0o755)
            fail_out = os.path.join(out_parent, f"fm-packages-prewarm-{case_name}")
            fail_env = dict(os.environ, PATH=f"{fail_bin}:{os.environ.get('PATH', '')}")
            fail_res = run(
                ["bash", prep_script, "--repo", mini_repo, "--base", base_rev, "--out", fail_out],
                env=fail_env,
            )
            assert fail_res.returncode != 0, f"prewarm {case_name} 应失败退出"
            assert not os.path.lexists(fail_out), f"prewarm {case_name} 失败不得产出目标目录"
            assert not [n for n in os.listdir(out_parent) if n.startswith("fm-dep-")]
    finally:
        for target_dir in (out_dir, os.path.join(out_parent, "fm-packages-prewarm")):
            if os.path.exists(target_dir):
                for dp, dns, fns in os.walk(target_dir):
                    os.chmod(dp, stat.S_IMODE(os.lstat(dp).st_mode) | 0o700)
                    for fn in fns:
                        fp = os.path.join(dp, fn)
                        os.chmod(fp, stat.S_IMODE(os.lstat(fp).st_mode) | 0o600)


def test_t21_material_inputs(repo, tmp):
    mini = os.path.join(tmp, "material")
    os.mkdir(mini)
    git(mini, "init", "-b", "main")
    fm = os.path.join(mini, "formal_math")
    for rel in ("Chan.lean", "ChanExplore.lean", "Chan/Defs/Demo.lean", "ChanDyn/Demo.lean",
                "ChanTest/Demo.lean", "ChanExplore/Demo.lean"):
        write_text(os.path.join(fm, rel), "module\n")
    anchor = os.path.join(fm, "ChanChallenge/BuildAnchor.lean")
    original = "module\n-- 业务模块落地前保留 ChanChallenge/，供 Lake 扫描默认目标。\n"
    write_text(anchor, original)
    write_text(os.path.join(fm, "lakefile.toml"), 'name = "base"\n')
    write_text(os.path.join(fm, "lake-manifest.json"), '{"packages": []}\n')
    write_text(os.path.join(fm, "lean-toolchain"), "leanprover/lean4:v4.36.0\n")
    git(mini, "add", ".")
    git(mini, "commit", "-m", "baseline shape")
    base = git(mini, "rev-parse", "HEAD")
    write_text(os.path.join(fm, "lakefile.toml"), 'name = "approved"\n')
    git(mini, "commit", "-am", "approved config change")
    head = git(mini, "rev-parse", "HEAD")
    mat = [sys.executable, "-I", os.path.join(repo, "formal_math/verification/ci/materialize.py")]
    shared = ["--repo", mini, "--base", base, "--head", head]
    audited, challenge = (os.path.join(tmp, name) for name in ("audited", "challenge"))
    run([*mat, "audited", *shared, "--out", audited], check=True)
    run([*mat, "challenge", *shared, "--config-rev", head, "--out", challenge], check=True)
    assert sorted(os.listdir(audited)) == sorted([
        ".lake", "Chan", "Chan.lean", "ChanExplore", "ChanExplore.lean", "ChanChallenge", "ChanDyn", "ChanTest",
        "lakefile.toml", "lake-manifest.json", "lean-toolchain",
    ])
    assert sorted(os.listdir(challenge)) == sorted([
        ".lake", "Chan", "ChanChallenge", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
    ])
    for dest, text in ((audited, 'name = "base"\n'), (challenge, 'name = "approved"\n')):
        with open(os.path.join(dest, "lakefile.toml"), encoding="utf-8") as stream:
            assert stream.read() == text
    cmp_args = [*mat, "comparator-input", "--repo", mini, "--out", os.path.join(tmp, "cmp.json"), "--rev"]
    assert run([*cmp_args, head], check=True).stdout == "SAMPLE_ONLY\n"
    write_text(anchor, original + "public theorem new_claim : True := True.intro\n")
    git(mini, "commit", "-am", "alter the challenge anchor")
    assert run([*cmp_args, "HEAD"]).returncode == 1
    config_rel = "formal_math/verification/comparator.json"
    config = json.dumps({
        "challenge_module": "ChanChallenge.BuildAnchor",
        "solution_module": "Chan.Thm.Demo",
        "theorem_names": ["new_claim"],
        "definition_names": [],
        "permitted_axioms": [],
    }) + "\n"
    write_text(os.path.join(mini, config_rel), config)
    git(mini, "add", config_rel)
    git(mini, "commit", "-m", "add formal comparator config")
    taken = run([*cmp_args, "HEAD"], check=True)
    assert taken.stdout == "FORMAL\n", f"正式取料只能输出状态行: {taken.stdout!r}"
    with open(os.path.join(tmp, "cmp.json"), encoding="utf-8") as stream:
        assert stream.read() == config
    run([*mat, "validate-comparator-config", "--file", os.path.join(tmp, "cmp.json")], check=True)
    for bad_sol in (
        "Chan.Defs.Demo",
        "Chan.Hypotheses.Demo",
        "Chan.Audit.Literal.Demo",
        "ChanChallenge.Other",
        "Chan.Defs",
        "ChanChallenge",
    ):
        bad_cfg = os.path.join(tmp, f"bad-sol-{bad_sol.replace('.', '_')}.json")
        write_text(bad_cfg, json.dumps({
            "challenge_module": "ChanChallenge.BuildAnchor",
            "solution_module": bad_sol,
            "theorem_names": ["new_claim"],
            "definition_names": [],
            "permitted_axioms": [],
        }) + "\n")
        res = run([*mat, "validate-comparator-config", "--file", bad_cfg])
        assert res.returncode == 1, f"解答落在挑战取料范围应拒收 ({bad_sol}): rc={res.returncode}\n{res.stdout}\n{res.stderr}"
        res_sample = run([*mat, "validate-comparator-config", "--allow-sample-modules", "--file", bad_cfg])
        assert res_sample.returncode == 1, f"样板标记也不得放行挑战目录解答 ({bad_sol}): rc={res_sample.returncode}"
    blob = run([*mat, "blob", "--repo", mini, "--rev", "HEAD", "--path", config_rel,
                "--out", os.path.join(tmp, "cfg-blob.json")], check=True)
    assert blob.stdout == git(mini, "rev-parse", "HEAD:" + config_rel) + "\n"
    write_text(os.path.join(fm, "ChanExplore/README.md"), "not a module\n")
    git(mini, "add", ".")
    git(mini, "commit", "-m", "bad content path")
    assert run([*mat, "audited", "--repo", mini, "--base", base, "--head", "HEAD",
                "--out", os.path.join(tmp, "bad")]).returncode == 1


def test_t22_runner_protocol(repo, tmp):
    mini, pkg = (os.path.join(tmp, n) for n in ("protocol-repo", "protocol-packages"))
    os.mkdir(mini)
    os.mkdir(pkg)
    git(mini, "init", "-b", "main")
    entry = os.path.join(mini, "formal_math/verification/runner/run.py")
    script = """
import os, sys
assert sys.flags.isolated
assert sys.argv[1:3] == ["--trusted-change-approved", "--bootstrap-trusted-from"]
path = sys.argv[sys.argv.index("--workdir") + 1]
assert not os.path.lexists(path)
os.mkdir(path, 0o700)
print("sentinel on stderr", file=sys.stderr)
"""
    gate = os.path.join(repo, "formal_math/verification/ci/run_pr_gate.sh")
    for suffix, want in [
        ('print("FM RESULT GREEN 七步全绿")', 0),
        ('print("FM RESULT GREEN 七步全绿"); sys.exit(1)', 1),
        ('print("FM RESULT GREEN 七步全绿"); sys.exit(2)', 2),
        ('print("FM RESULT GREEN 七步全绿\\n")', 2),
        ('print("FM RESULT GREEN 七步全绿\\nFM RESULT GREEN 七步全绿")', 2),
    ]:
        write_text(entry, script + suffix + "\n")
        git(mini, "add", ".")
        git(mini, "commit", "-m", "runner protocol fixture")
        p = run(["bash", gate, "--phase", "heavy", "--trusted-change-approved", "--bootstrap-trusted-from", "HEAD",
                 "--repo", mini, "--base", "HEAD", "--head", "HEAD", "--branch", "infra/test",
                 "--packages", pkg, "--log-dir", os.path.join(tmp, "logs"), "--skip-lake-check", "--skip-comparator"])
        assert p.returncode == want, (p.returncode, want, p.stdout, p.stderr)
        with open(os.path.join(tmp, "logs/run.stderr"), encoding="utf-8") as stream:
            assert stream.read() == "sentinel on stderr\n"


def run_mini_suite(repo, tmp):
    mini, base, pkg_dir = build_mini_repo(repo, tmp)
    gate = os.path.join(mini, "formal_math/verification/ci/run_pr_gate.sh")
    comp = os.path.join(mini, "formal_math/verification/ci/comparator.sh")
    mat = os.path.join(mini, "formal_math/verification/ci/materialize.py")

    def make_branch_commit(bname, start_rev, edits):
        git(mini, "checkout", "-B", bname, start_rev)
        for rel, content in edits.items():
            write_text(os.path.join(mini, rel), content)
        git(mini, "add", *edits.keys())
        git(mini, "commit", "-m", f"test {bname}")
        sha = git(mini, "rev-parse", "HEAD")
        git(mini, "checkout", "main")
        return sha

    # T4: 非 formal_math PR（追平 main）快速路径绿
    c_nonfm = make_branch_commit("feat/docs-only", base, {"docs/note.txt": "hello\n"})
    out4 = os.path.join(tmp, "t4.out")
    p = run(["bash", gate, "--phase", "preflight", "--mode", "pr",
             "--repo", mini, "--base", base, "--head", c_nonfm, "--branch", "feat/docs-only",
             "--output-file", out4], check=True)
    assert "FM_CI FAST_PATH_GREEN" in p.stdout, p.stdout
    assert "need_heavy=false" in open(out4).read()
    print("PASS T4_NON_FM_PR_FAST_PATH_UPTODATE")

    # T5: 非 formal_math PR（落后 main，唯一 merge-base）快速路径绿
    c_main2 = make_branch_commit("main", base, {"docs/main-advance.txt": "m2\n"})
    c_behind_nonfm = make_branch_commit("feat/behind-docs", base, {"docs/behind.txt": "b\n"})
    out5 = os.path.join(tmp, "t5.out")
    p = run(["bash", gate, "--phase", "preflight", "--mode", "pr",
             "--repo", mini, "--base", c_main2, "--head", c_behind_nonfm, "--branch", "feat/behind-docs",
             "--output-file", out5], check=True)
    assert "FM_CI FAST_PATH_GREEN" in p.stdout, p.stdout
    assert "need_heavy=false" in open(out5).read()
    print("PASS T5_NON_FM_PR_FAST_PATH_BEHIND_MAIN")

    # T6: 要求 1 必红 —— proof/* 改 .github/workflows/formal-math.yml
    c_evil_wf = make_branch_commit("proof/evil-wf", c_main2, {
        ".github/workflows/formal-math.yml": "name: pwned\non: push\njobs: {}\n"
    })
    p = run(["bash", gate, "--phase", "preflight", "--mode", "pr",
             "--repo", mini, "--base", c_main2, "--head", c_evil_wf, "--branch", "proof/evil-wf"])
    assert p.returncode == 1, f"T6 期望退 1，实际 {p.returncode}\n{p.stdout}\n{p.stderr}"
    assert "PATH_SCOPE" in p.stdout and "TRUSTED_DRIFT" in p.stdout, p.stdout
    print("PASS T6_PROOF_EDITS_WORKFLOW_RED")

    # T7 & T8: 要求 6 —— infra/* 改受信目录默认红（TRUST_UNAPPROVED），带放行全流程绿
    c_infra = make_branch_commit("infra/doc-tweak", c_main2, {
        "formal_math/verification/ci/README.md": "# tweaked\n"
    })
    p = run(["bash", gate, "--phase", "preflight", "--mode", "pr",
             "--repo", mini, "--base", c_main2, "--head", c_infra, "--branch", "infra/doc-tweak"])
    assert p.returncode == 1 and "TRUST_UNAPPROVED" in p.stdout, f"T7 失败: {p.returncode}\n{p.stdout}\n{p.stderr}"
    print("PASS T7_INFRA_UNAPPROVED_RED")

    p = run(["bash", gate, "--phase", "all", "--mode", "pr", "--trusted-change-approved",
             "--repo", mini, "--base", c_main2, "--head", c_infra, "--branch", "infra/doc-tweak",
             "--packages", pkg_dir], check=True)
    assert "FM_CI GREEN" in p.stdout, p.stdout
    print("PASS T8_INFRA_APPROVED_GREEN")

    # T9: 落后 main 且改了 formal_math -> NOT_ANCESTOR 红
    c_stale_proof = make_branch_commit("proof/stale", base, {
        "formal_math/Chan/Thm/Basic.lean": """module

public import Chan.Defs.Val

public section

namespace Chan.Thm

theorem double_eq (n : Nat) : Chan.Defs.double n = n + n := rfl
theorem extra_zero : 0 = 0 := rfl

end Chan.Thm
"""
    })
    p = run(["bash", gate, "--phase", "preflight", "--mode", "pr",
             "--repo", mini, "--base", c_main2, "--head", c_stale_proof, "--branch", "proof/stale"])
    assert p.returncode == 2 and "NOT_ANCESTOR" in p.stderr, f"T9 失败: {p.returncode}\n{p.stdout}\n{p.stderr}"
    print("PASS T9_PROOF_BEHIND_MAIN_RED")

    # T10: 合法 proof/* PR 全流程绿（run.py 七步 + lake check + 正式两段隔离 comparator）
    c_good_proof = make_branch_commit("proof/good-thm", c_main2, {
        "formal_math/Chan/Thm/Basic.lean": """module

public import Chan.Defs.Val

public section

namespace Chan.Thm

theorem double_eq (n : Nat) : Chan.Defs.double n = n + n := by
  rfl

theorem extra_ok (n : Nat) : n + 0 = n := Nat.add_zero n

end Chan.Thm
"""
    })
    p = run(["bash", gate, "--phase", "all", "--mode", "pr",
             "--repo", mini, "--base", c_main2, "--head", c_good_proof, "--branch", "proof/good-thm",
             "--packages", pkg_dir], check=True)
    assert "FM_CI GREEN" in p.stdout and "Your solution is okay!" in p.stdout, p.stdout
    print("PASS T10_PROOF_GREEN_FULL")

    # T11: 含 admit 的 proof/* PR 必红
    c_bad_sorry = make_branch_commit("proof/bad-sorry", c_main2, {
        "formal_math/Chan/Thm/Basic.lean": """module

public import Chan.Defs.Val

public section

namespace Chan.Thm

theorem double_eq (n : Nat) : Chan.Defs.double n = n + n := by
  admit

end Chan.Thm
"""
    })
    p = run(["bash", gate, "--phase", "all", "--mode", "pr",
             "--repo", mini, "--base", c_main2, "--head", c_bad_sorry, "--branch", "proof/bad-sorry",
             "--packages", pkg_dir])
    assert p.returncode == 1 and "SHAPE_FORBIDDEN" in p.stdout, f"T11 失败: {p.returncode}\n{p.stdout}\n{p.stderr}"
    print("PASS T11_PROOF_SORRY_RED")

    # T12: 要求 4 必红 —— 正式 comparator.json 含非空 definition_names
    c_defhole = make_branch_commit("infra/defhole-cfg", c_main2, {
        "formal_math/verification/comparator.json": json.dumps({
            "challenge_module": "ChanChallenge.Goal",
            "solution_module": "Chan.Thm.Basic",
            "theorem_names": ["Chan.Thm.double_eq"],
            "definition_names": ["Chan.Defs.double"],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        }, indent=2) + "\n"
    })
    p = run(["bash", comp, "--skip-samples",
             "--repo", mini, "--base", c_main2, "--head", c_defhole, "--packages", pkg_dir])
    assert p.returncode == 1, f"T12 期望退 1，实际 {p.returncode}\n{p.stdout}\n{p.stderr}"
    print("PASS T12_COMPARATOR_DEFHOLE_FORMAL_RED")

    # T13: 要求 4 必红 —— permitted_axioms 含非标准公理 sorryAx
    c_bad_ax = make_branch_commit("infra/bad-ax-cfg", c_main2, {
        "formal_math/verification/comparator.json": json.dumps({
            "challenge_module": "ChanChallenge.Goal",
            "solution_module": "Chan.Thm.Basic",
            "theorem_names": ["Chan.Thm.double_eq"],
            "definition_names": [],
            "permitted_axioms": ["propext", "sorryAx"],
        }, indent=2) + "\n"
    })
    p = run(["bash", comp, "--skip-samples",
             "--repo", mini, "--base", c_main2, "--head", c_bad_ax, "--packages", pkg_dir])
    assert p.returncode == 1, f"T13 期望退 1，实际 {p.returncode}\n{p.stdout}\n{p.stderr}"
    print("PASS T13_COMPARATOR_BAD_AXIOM_RED")

    # T14: 要求 4 隔离核验 —— challenge 目录物理不含任何证明/测试文件
    chal_out = os.path.join(tmp, "t14-chal")
    run([sys.executable, "-I", mat, "challenge",
         "--repo", mini, "--base", c_main2, "--head", c_good_proof, "--out", chal_out], check=True)
    assert os.path.isfile(os.path.join(chal_out, "ChanChallenge/Goal.lean"))
    assert os.path.isfile(os.path.join(chal_out, "Chan/Defs/Val.lean"))
    for forbidden in ("Chan/Thm", "Chan/Proofs", "Chan/Exec", "Chan/Final", "Chan.lean",
                      "ChanTest", "ChanDyn", "ChanExplore", "ChanExplore.lean"):
        assert not os.path.exists(os.path.join(chal_out, forbidden)), f"T14 挑战目录泄露证明路径: {forbidden}"
    print("PASS T14_COMPARATOR_CHALLENGE_ISOLATION")

    # T16: mode=main 快速路径（未改动 formal_math）与完整主干门（无 --before）
    out16 = os.path.join(tmp, "t16.out")
    p = run(["bash", gate, "--phase", "preflight", "--mode", "main", "--before", base,
             "--repo", mini, "--base", c_main2, "--head", c_main2, "--branch", "main",
             "--output-file", out16], check=True)
    assert "FM_CI FAST_PATH_GREEN" in p.stdout and "need_heavy=false" in open(out16).read(), p.stdout

    p = run(["bash", gate, "--phase", "all", "--mode", "main",
             "--repo", mini, "--base", c_main2, "--head", c_main2, "--branch", "main",
             "--packages", pkg_dir], check=True)
    assert "FM_CI GREEN" in p.stdout and "Your solution is okay!" in p.stdout, p.stdout
    print("PASS T16_MAIN_FAST_PATH_AND_FULL")

    # T17 (B2 回归): mode=main 非快进回退（before 改了 formal_math，head 回退到旧提交）禁止快速路径
    c_main_fm = make_branch_commit("infra/main-fm-change", c_main2, {
        "formal_math/README.md": "# changed on main\n"
    })
    out17 = os.path.join(tmp, "t17.out")
    p = run(["bash", gate, "--phase", "preflight", "--mode", "main", "--before", c_main_fm,
             "--repo", mini, "--base", c_main2, "--head", c_main2, "--branch", "main",
             "--output-file", out17], check=True)
    assert "FM_CI PREFLIGHT_OK" in p.stdout and "need_heavy=true" in open(out17).read(), p.stdout
    print("PASS T17_B2_MAIN_ROLLBACK_NO_FAST_PATH")

    # T18 (B1 回归): 破坏 ChallengeFalse.lean.in 导致挑战构建失败时，comparator.sh 必须判红（不得假绿）
    broken_ci = os.path.join(tmp, "t18-broken-ci")
    copy_tree_files(os.path.join(repo, "formal_math/verification/ci"), broken_ci)
    write_text(os.path.join(broken_ci, "comparator/Sample/ChallengeFalse.lean.in"), "BROKEN SYNTAX ::::\n")
    p = run(["bash", os.path.join(broken_ci, "comparator.sh")])
    assert p.returncode == 1 and "挑战构建或导出失败" in p.stdout, \
        f"T18 B1 回归失败: rc={p.returncode}\n{p.stdout}\n{p.stderr}"
    print("PASS T18_B1_COMPARATOR_CHAL_FAIL_NO_FALSE_GREEN")

    # T19 (C1 回归): 封闭顶层键白名单、双配置共存、非法 challenge_module、有 ChanChallenge 缺配置必红
    base_cfg = {
        "challenge_module": "ChanChallenge.Goal",
        "solution_module": "Chan.Thm.Basic",
        "theorem_names": ["Chan.Thm.double_eq"],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }
    for extra_k, extra_v in (
        ("external_kernels", {"e": ["/bin/true"]}),
        ("external_kernels?", {"e": ["/bin/true"]}),
        ("enable_nanoda", True),
        ("enable_nanoda", False),
        ("enable_nanoda?", True),
        ("unknown_key", 123),
    ):
        cf = os.path.join(tmp, f"t19_{extra_k.replace('?', 'q')}_{str(extra_v)[:3]}.json")
        write_text(cf, json.dumps({**base_cfg, extra_k: extra_v}))
        p = run([sys.executable, "-I", mat, "validate-comparator-config", "--file", cf])
        assert p.returncode == 1, f"T19 应拒白名单外键 {extra_k}: rc={p.returncode}\n{p.stdout}\n{p.stderr}"

    c_dual = make_branch_commit("infra/dual-cfg", c_main2, {
        "formal_math/comparator.json": json.dumps(base_cfg) + "\n"
    })
    p = run(["bash", comp, "--skip-samples", "--repo", mini, "--base", c_main2, "--head", c_dual, "--packages", pkg_dir])
    assert p.returncode == 1, f"T19 双配置共存应退 1，实际 {p.returncode}"

    c_bad_chal = make_branch_commit("infra/bad-chal-mod", c_main2, {
        "formal_math/verification/comparator.json": json.dumps({
            **base_cfg, "challenge_module": "Chan.Thm.Basic", "solution_module": "ChanChallenge.Goal"
        }) + "\n"
    })
    p = run(["bash", comp, "--skip-samples", "--repo", mini, "--base", c_main2, "--head", c_bad_chal, "--packages", pkg_dir])
    assert p.returncode == 1, f"T19 非声明目录 challenge_module 应退 1，实际 {p.returncode}"

    git(mini, "checkout", "-B", "infra/no-comp-cfg", c_main2)
    git(mini, "rm", "formal_math/verification/comparator.json")
    git(mini, "commit", "-m", "rm comparator.json while ChanChallenge exists")
    c_no_cfg = git(mini, "rev-parse", "HEAD")
    git(mini, "checkout", "main")
    p = run(["bash", comp, "--skip-samples", "--repo", mini, "--base", c_main2, "--head", c_no_cfg, "--packages", pkg_dir])
    assert p.returncode == 1, f"T19 存在 ChanChallenge 却缺 comparator.json 应退 1，实际 {p.returncode}"
    print("PASS T19_C1_COMPARATOR_CLOSED_SCHEMA_AND_GUARDS")


def test_t23_lake_check_streaming(repo, tmp):
    """#2551 回归：run_lake_check.sh --log 须边运行边流式落盘与输出，且保留 run_cmd 真实退出码。"""
    import select
    import signal
    import time

    script = os.path.join(repo, "formal_math/verification/ci/run_lake_check.sh")
    stub_repo = os.path.join(tmp, "repo")
    pkg_dir = os.path.join(tmp, "pkgs")
    bin_dir = os.path.join(tmp, "bin")
    os.makedirs(stub_repo)
    os.makedirs(pkg_dir)
    os.makedirs(bin_dir)

    git(stub_repo, "init", "-b", "main")
    write_text(os.path.join(stub_repo, "formal_math/lean-toolchain"), "leanprover/lean4:v4.36.0\n")
    write_text(os.path.join(stub_repo, "formal_math/lakefile.toml"), 'name = "stub"\n')
    write_text(os.path.join(stub_repo, "formal_math/lake-manifest.json"), '{"packages":[]}\n')
    write_text(os.path.join(stub_repo, "formal_math/Chan.lean"), "module\n")
    git(stub_repo, "add", ".")
    git(stub_repo, "commit", "-m", "stub base")
    base = git(stub_repo, "rev-parse", "HEAD")

    # 桩工具：验证 run_lake_check.sh 自身流式管道，不依赖真实 Lean / Linux /usr/bin/time -v。
    write_text(os.path.join(bin_dir, "lean"), "#!/usr/bin/env bash\necho 'Lean (version 4.36.0, stub)'\n")
    write_text(os.path.join(bin_dir, "bwrap"), "#!/usr/bin/env bash\nexit 0\n")
    write_text(
        os.path.join(bin_dir, "timeout"),
        "#!/usr/bin/env bash\n"
        "while [ \"$#\" -gt 0 ]; do\n"
        "  case \"$1\" in\n"
        "    --signal=*|--kill-after=*) shift ;;\n"
        "    --signal|--kill-after) shift 2 ;;\n"
        "    *) break ;;\n"
        "  esac\n"
        "done\n"
        "shift\n"
        "if [ \"${1:-}\" = /usr/bin/time ] && [ \"${2:-}\" = -v ]; then shift 2; fi\n"
        "exec \"$@\"\n",
    )
    write_text(
        os.path.join(bin_dir, "lake"),
        "#!/usr/bin/env bash\n"
        "if [ -n \"${STUB_BULK_BYTES:-}\" ]; then\n"
        "  python3 -I -c 'import sys; n = int(sys.argv[1]); line = (\"x\" * 1023 + \"\\n\")\n"
        "q, r = divmod(n, 1024)\n"
        "for _ in range(q): sys.stdout.write(line)\n"
        "if r: sys.stdout.write(\"y\" * r)\n"
        "sys.stdout.flush()' \"$STUB_BULK_BYTES\"\n"
        "  exit \"${STUB_EXIT:-0}\"\n"
        "fi\n"
        "printf '  step1\\\\raw %%s 100%%  \\n'\n"
        "if [ -n \"${STUB_PID_FILE:-}\" ]; then\n"
        "  printf '%s\\n' \"$$\" > \"${STUB_PID_FILE}.tmp\"\n"
        "  mv \"${STUB_PID_FILE}.tmp\" \"$STUB_PID_FILE\"\n"
        "fi\n"
        "if [ -n \"${STUB_GATE_FILE:-}\" ]; then\n"
        "  i=0\n"
        "  while [ ! -e \"$STUB_GATE_FILE\" ] && [ \"$i\" -lt 200 ]; do\n"
        "    sleep 0.05\n"
        "    i=$((i + 1))\n"
        "  done\n"
        "fi\n"
        "if [ -n \"${STUB_TAIL:-}\" ]; then printf '%s' \"$STUB_TAIL\"; fi\n"
        "exit \"${STUB_EXIT:-0}\"\n",
    )
    for name in ("lean", "bwrap", "timeout", "lake"):
        os.chmod(os.path.join(bin_dir, name), 0o755)

    def make_env(extra):
        env = dict(os.environ)
        env["PATH"] = bin_dir + os.pathsep + env.get("PATH", "/usr/bin:/bin")
        env.update(extra)
        return env

    def read_line_with_timeout(stream, deadline_sec=8.0):
        buf = bytearray()
        end = time.monotonic() + deadline_sec
        while time.monotonic() < end:
            ready, _, _ = select.select([stream], [], [], max(0.05, end - time.monotonic()))
            if not ready:
                continue
            ch = os.read(stream.fileno(), 1)
            if not ch:
                break
            buf.extend(ch)
            if ch == b"\n":
                break
        return buf.decode("utf-8", errors="replace")

    # 子例 1：子进程仍在阻塞时，首行已实时到达 stdout 并落盘，且保留前导/尾随空白、反斜杠、% 与末尾无换行行。
    log1 = os.path.join(tmp, "stream-ok.log")
    gate1 = os.path.join(tmp, "gate1.go")
    p1 = subprocess.Popen(
        ["bash", script, "--repo", stub_repo, "--base", base, "--head", base,
         "--packages", pkg_dir, "--log", log1],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        env=make_env({"STUB_GATE_FILE": gate1, "STUB_TAIL": "tail-no-nl", "STUB_EXIT": "0"}),
    )
    try:
        first = read_line_with_timeout(p1.stdout)
        assert first == "[lake check]   step1\\raw %s 100%  \n", f"T23 首行未实时流式输出或被转义: {first!r}"
        end_log = time.monotonic() + 5.0
        log_ready = False
        while time.monotonic() < end_log:
            if os.path.isfile(log1) and "  step1\\raw %s 100%  \n" in open(log1, encoding="utf-8").read():
                log_ready = True
                break
            time.sleep(0.02)
        assert p1.poll() is None, "T23 断言实时性失效：双端收到首行前进程已退出"
        assert log_ready, "T23 首行未在阻塞期内实时落盘到 --log"
        write_text(gate1, "go\n")
        rest_out, err1 = p1.communicate(timeout=10)
    finally:
        if p1.poll() is None:
            p1.kill()
            p1.wait()
    assert p1.returncode == 0, f"T23 正常流式退出码错误: rc={p1.returncode} err={err1!r}"
    assert rest_out.decode("utf-8") == "[lake check] tail-no-nl\n", f"T23 尾行输出不符: {rest_out!r}"
    assert open(log1, encoding="utf-8").read() == "  step1\\raw %s 100%  \ntail-no-nl", "T23 日志文件内容不符"

    # 子例 2：run_cmd 非零退出码（42）必须原样保留，不能被 tee / while 吞成 0。
    log2 = os.path.join(tmp, "stream-rc42.log")
    p2 = run(
        ["bash", script, "--repo", stub_repo, "--base", base, "--head", base,
         "--packages", pkg_dir, "--log", log2],
        env=make_env({"STUB_TAIL": "fail-line\n", "STUB_EXIT": "42"}),
    )
    assert p2.returncode == 42, f"T23 未保留非零退出码 42: rc={p2.returncode}\n{p2.stdout}\n{p2.stderr}"
    assert "[lake check] fail-line\n" in p2.stdout and "fail-line\n" in open(log2, encoding="utf-8").read()

    # 子例 3：子进程运行中被 SIGKILL 强杀，前置行已流式落盘且退出码非零（137）。
    log3 = os.path.join(tmp, "stream-kill.log")
    gate3 = os.path.join(tmp, "gate3.go")
    pid3 = os.path.join(tmp, "stub3.pid")
    p3 = subprocess.Popen(
        ["bash", script, "--repo", stub_repo, "--base", base, "--head", base,
         "--packages", pkg_dir, "--log", log3],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        env=make_env({"STUB_GATE_FILE": gate3, "STUB_PID_FILE": pid3}),
    )
    try:
        first3 = read_line_with_timeout(p3.stdout)
        assert first3 == "[lake check]   step1\\raw %s 100%  \n", f"T23 SIGKILL 用例未实时收到首行: {first3!r}"
        end_wait = time.monotonic() + 5.0
        while not os.path.isfile(pid3) and time.monotonic() < end_wait:
            time.sleep(0.02)
        assert os.path.isfile(pid3), "T23 未生成 stub pid 文件"
        os.kill(int(open(pid3, encoding="utf-8").read().strip()), signal.SIGKILL)
        _, err3 = p3.communicate(timeout=10)
    finally:
        if p3.poll() is None:
            p3.kill()
            p3.wait()
    assert p3.returncode == 137, f"T23 SIGKILL 退出码期望 137，实际 {p3.returncode} err={err3!r}"
    assert "  step1\\raw %s 100%  \n" in open(log3, encoding="utf-8").read(), "T23 强杀后前置日志丢失"

    # 子例 4：--log 指向目录（无法写入文件）时须 fail-loud 退非零。
    bad_log_dir = os.path.join(tmp, "log-is-a-dir")
    os.mkdir(bad_log_dir)
    p4 = run(
        ["bash", script, "--repo", stub_repo, "--base", base, "--head", base,
         "--packages", pkg_dir, "--log", bad_log_dir],
        env=make_env({"STUB_EXIT": "0"}),
    )
    assert p4.returncode != 0, f"T23 --log 为目录时应 fail-loud 退非零，实际 {p4.returncode}"

    # 子例 5：run_cmd 返回 0 但 tee 写日志失败时，须通过 PIPESTATUS[1] fail-loud 退非零。
    fail_tee_bin = os.path.join(tmp, "bin-fail-tee")
    os.mkdir(fail_tee_bin)
    write_text(os.path.join(fail_tee_bin, "tee"), "#!/usr/bin/env bash\ncat >/dev/null\nexit 17\n")
    os.chmod(os.path.join(fail_tee_bin, "tee"), 0o755)
    log5 = os.path.join(tmp, "stream-tee-fail.log")
    env5 = make_env({"STUB_EXIT": "0"})
    env5["PATH"] = fail_tee_bin + os.pathsep + env5["PATH"]
    p5 = run(
        ["bash", script, "--repo", stub_repo, "--base", base, "--head", base,
         "--packages", pkg_dir, "--log", log5],
        env=env5,
    )
    assert p5.returncode == 17, f"T23 tee 失败时应透传退出码 17，实际 {p5.returncode}\n{p5.stdout}\n{p5.stderr}"

    # 子例 6：不传 --log 时直接透传 stdout 与原退出码。
    p6 = run(
        ["bash", script, "--repo", stub_repo, "--base", base, "--head", base, "--packages", pkg_dir],
        env=make_env({"STUB_TAIL": "plain-line\n", "STUB_EXIT": "7"}),
    )
    assert p6.returncode == 7 and "plain-line\n" in p6.stdout, f"T23 无 --log 路径异常: rc={p6.returncode}\n{p6.stdout}"

    # 子例 7：stdout 读端提前关闭且输出 2 MiB，不得反向 SIGPIPE 截断 --log 或改写上游非零退出码。
    for label, stub_exit, expect_exact in (("rc42", "42", 42), ("rc0", "0", None)):
        log7 = os.path.join(tmp, f"stream-closed-stdout-{label}.log")
        r_fd, w_fd = os.pipe()
        os.close(r_fd)
        try:
            p7 = subprocess.run(
                ["bash", script, "--repo", stub_repo, "--base", base, "--head", base,
                 "--packages", pkg_dir, "--log", log7],
                stdout=w_fd, stderr=subprocess.PIPE,
                env=make_env({"STUB_BULK_BYTES": "2048000", "STUB_EXIT": stub_exit}),
                timeout=30,
            )
        finally:
            os.close(w_fd)
        got_size = os.path.getsize(log7) if os.path.isfile(log7) else -1
        assert got_size == 2_048_000, f"T23({label}) stdout 关闭后日志被截断: {got_size}/2048000"
        if expect_exact is not None:
            assert p7.returncode == expect_exact, (
                f"T23({label}) stdout 关闭后未保留原退出码 {expect_exact}，实际 {p7.returncode}"
            )
        else:
            assert p7.returncode != 0, f"T23({label}) run_cmd=0 且 stdout 关闭时应 fail-loud 退非零"


def main(argv):
    repo = DEFAULT_REPO
    static_only = "--static-only" in argv
    argv = [arg for arg in argv if arg != "--static-only"]
    if len(argv) == 2 and argv[0] == "--repo":
        repo = os.path.abspath(argv[1])
    elif argv:
        sys.stderr.write("用法: python3 -I selftest_ci.py [--repo <仓库>] [--static-only]\n")
        return 2

    test_t1_workflow_and_shell(repo)
    print("PASS T1_WORKFLOW_AND_SHELL")
    test_t3_materialize_isolated(repo)
    print("PASS T3_MATERIALIZE_ISOLATED")

    with tempfile.TemporaryDirectory(prefix="fm-ci-selftest-") as tmp:
        tmp = os.path.realpath(tmp)
        pkg_tmp, run_tmp, stream_tmp = (os.path.join(tmp, name) for name in ("packages-test", "runner-test", "stream-test"))
        os.mkdir(pkg_tmp)
        os.mkdir(run_tmp)
        os.mkdir(stream_tmp)
        test_t20_packages(repo, pkg_tmp)
        print("PASS T20_PACKAGE_PINS_AND_BINDS")
        test_t21_material_inputs(repo, tmp)
        print("PASS T21_R21_MATERIAL_AND_CHALLENGE_ANCHOR")
        test_t22_runner_protocol(repo, run_tmp)
        print("PASS T22_R21_RUNNER_PROTOCOL")
        test_t23_lake_check_streaming(repo, stream_tmp)
        print("PASS T23_LAKE_CHECK_STREAMING")
        if static_only:
            print("CI_SELFTEST_STATIC_PASS")
            return 0
        test_t2_precheck_compliance(repo)
        print("PASS T2_PRECHECK_COMPLIANCE")
        test_t15_bwrap_pkgbind_ro_offline(repo, tmp)
        print("PASS T15_BWRAP_PKGBIND_RO_OFFLINE")
        run_mini_suite(repo, tmp)

    print("CI_SELFTEST_ALL_PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

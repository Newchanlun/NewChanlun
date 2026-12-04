# 独立纯数学包

## 当前可用入口（仅限已受信工作树）

本目录按 `#2312` 分片合入，当前提交包含包骨架、静态预检（`verification/precheck/`）、Lean 审计器（`verification/auditor/`）与门禁自测夹具。`scripts/` 下的本地环境脚本 `fm_env.sh` 与完整七步运行脚本 `run.py` 随 `#2312` 后续分片交付，当前提交暂不可用。

在具备 Python 3.8+、内核 `close_range(2)`（Linux 5.9+ / glibc 2.34+）与 `/usr/bin/prlimit` 内存硬限额的 Linux 受信仓库根目录（且非 Linux PID 1 进程）可直接运行当前已交付的预检与预检自测（不要在未受信的候选 PR 检出里执行 `lake build`）：

```sh
python3 -I formal_math/verification/precheck/selftest.py
python3 -I formal_math/verification/precheck/precheck.py \
  "$reviewer_repo" "$base" "$head" "$branch"
```

在已配置好受信 Lean/Lake 工具链与缓存的受信工作树内，也可直接构建本包：

```sh
(cd formal_math && lake exe cache get && lake build --wfail)
```

完整七步审阅流程（由独立受信基线检出运行 `verification/runner/run.py`）与 `scripts/` 下的本地环境脚本 `fm_env.sh` 待后续分片合入后启用。

## 包结构

- `Chan/` 是主库，现有 `Chan/Smoke.lean` 检查工具链与 Mathlib 名称。后续可信定义在 `Chan/Defs/`，命名假设在 `Chan/Hypotheses/`；定理、证明、审计和可执行纯函数分别进 `Thm/`、`Proofs/`、`Audit/`、`Exec/`。
- `ChanTest/` 是随全包构建的见证与反例库。小判例用 `decide`，不借助原生执行证明。研究库、陈述镜像和可运行小模型分别预留给 `ChanDyn/`、`ChanChallenge/` 和 `ChanExplore/`。
- `formalization.yaml` 登记原文断言与 Lean 声明，`HISTORY.md` 记录修订和理由，`statement-lock.json` 预留给声明锁门禁。
- [verification/](verification/README.md) 存放门禁实现与后续分片交付的夹具与运行脚本。红夹具故意含禁用构造，不编入任何 Lean 库。

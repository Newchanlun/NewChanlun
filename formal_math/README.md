# 独立纯数学包

## 本地开发：仅限已受信工作树

在已受信的仓库根目录取预编译缓存并构建；不要在未受信的候选 PR 检出里执行：

```sh
source scripts/fm_env.sh && (cd formal_math && lake exe cache get && lake build --wfail)
```

## PR 审阅：从独立的受信基线检出启动

切到独立的受信基线检出，用受控环境和该检出里的运行器。`--repo` 必须指向评审方控制的只读镜像或受信本地对象库。预检与宿主 Git 命令在沙箱外读取对象库和仓库级配置，严禁使用候选方提供或可写的 `.git` 目录与配置。

共享宿主必须先施加覆盖整次审阅及其子进程的内存硬限额，例如示例中由 `guard.sh` 设置的 cgroup v2 `memory.max`，或使用有独立整任务内存硬限额的 VM／容器。单进程 `RLIMIT_AS` 和每 0.2 秒采样不能防止采样之间的瞬时宿主 OOM。

```sh
cd "$trusted_checkout" || exit 1
env -i HOME="$HOME" ELAN_HOME="$trusted_elan_home" PATH=/usr/bin:/bin \
  /usr/bin/flock /home/workspace/fm/lean.lock /home/workspace/fm/guard.sh \
  python3 -I "$trusted_checkout/formal_math/verification/runner/run.py" \
    --repo "$reviewer_repo" --base "$base" --head "$head" --branch "$branch" \
    --workdir "$workdir" --packages "$packages"
```

审阅前不要 `source scripts/fm_env.sh`，也不要在候选检出里执行 `lake build` 或运行候选的 `run.py`。完整参数、宿主要求和自测入口见 [verification/runner/README.md](verification/runner/README.md)。

## 包结构

- `Chan/` 是主库，现有 `Chan/Smoke.lean` 检查工具链与 Mathlib 名称。后续可信定义在 `Chan/Defs/`，命名假设在 `Chan/Hypotheses/`；定理、证明、审计和可执行纯函数分别进 `Thm/`、`Proofs/`、`Audit/`、`Exec/`。
- `ChanTest/` 是随全包构建的见证与反例库。小判例用 `decide`，不借助原生执行证明。研究库、陈述镜像和可运行小模型分别预留给 `ChanDyn/`、`ChanChallenge/` 和 `ChanExplore/`。
- `formalization.yaml` 登记原文断言与 Lean 声明，`HISTORY.md` 记录修订和理由，`statement-lock.json` 预留给声明锁门禁。
- [verification/](verification/README.md) 存放门禁与自测夹具。红夹具故意含禁用构造，不编入任何 Lean 库。
- [formal_lab/](../formal_lab/README.md) 是独立研究库，存放待升格的证明、反例与未决陈述。

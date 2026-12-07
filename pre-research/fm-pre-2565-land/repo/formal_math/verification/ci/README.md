# formal_math CI 门禁流水线（#2315 FM-06）

> **基线：#2312 R21（`c2c7018905`），Lean 4.36.0。合入后须在 GitHub Actions 托管 runner 验收真红绿。**
> `.github/workflows/ci.yml` 与现有分支保护必需检查（`ci-ok`、`DevSkim`；见 #2433）均未修改。

本目录落地 #2315 评论 `7176006564` 的六条硬要求。先运行 R21 静态预检；走重型路径时，依次运行 R21 七步、`lake check` 和 `lake comparator`。

## 文件清单（仓内一律 100644 模式）

按 `precheck.py` 的 `MODE` 与 `LAKE_FILE` 规则，`formal_math/` 下所有文件均为 `100644` 普通文件（无执行位），且除包根与 `verification/auditor/` 外不出现 `lakefile.toml`、`lake-manifest.json`、`lean-toolchain` 等 Lake 配置原名。

| 文件 | 作用 | 调用方式 |
|---|---|---|
| `.github/workflows/formal-math.yml` | 四个作业：`formal-math-pr`、`formal-math-trusted-release`、`formal-math-main`、`formal-math-paranoid` | GitHub Actions |
| `run_pr_gate.sh` | 统一受信入口，分 `preflight`（快速路径 + 静态预检）与 `heavy`（`run.py` + 门 4 + 门 5）两段 | `bash formal_math/verification/ci/run_pr_gate.sh ...` |
| `materialize.py` | 纯 git 原始对象取料器（`ls-tree` + `cat-file --batch`，无视 `.gitattributes`）与门 5 配置严格校验器 | `python3 -I formal_math/verification/ci/materialize.py ...` |
| `prepare_packages.sh` | 联网段末步：仅用基线配置预取，核验清单包及其 Git 工作树后冻结发布 | `bash formal_math/verification/ci/prepare_packages.sh ...` |
| `bwrap_pkgbind.sh` | 在仓外写 `0700` 的 `COMPARATOR_BWRAP`：逐包只读挂载、合成 Git 元数据、断网 | `bash formal_math/verification/ci/bwrap_pkgbind.sh ...` |
| `run_lake_check.sh` | 门 4：在独立干净目录离线运行 `lake check`（或 `--paranoid`），验证宿主机 `.lake/packages` 保持空挂载点 | `bash formal_math/verification/ci/run_lake_check.sh ...` |
| `comparator.sh` | 门 5：样板两段隔离自检 + 正式配置两段隔离比对（挑战目录物理不含任何证明文件） | `bash formal_math/verification/ci/comparator.sh ...` |
| `install_elan.sh` | 钉选版本 `elan` 安装（`v4.4.0` + sha256 校验） | `bash formal_math/verification/ci/install_elan.sh` |
| `sandbox_setup.sh` | 验证 Git ≥ 2.30、`prlimit`、私有挂载空间的 tmpfs 字节/inode 配额、bwrap 用户命名空间、seccomp、断网与清环境 | `bash formal_math/verification/ci/sandbox_setup.sh` |
| `comparator/` | comparator 样板（`*.in` 模板与三份 JSON 配置，运行期复制到仓外临时目录） | 由 `comparator.sh` 调用 |
| `selftest_ci.py` | 端到端离线 CI 自测套件（覆盖全部六条硬要求、必绿与必红场景） | `python3 -I formal_math/verification/ci/selftest_ci.py ...` |

## 六条硬要求逐条对照

1. **必需检查由主干版本工作流产生**：`formal-math-pr` 挂在 `pull_request_target` 上（工作流与脚本永远取自 `main`），拒绝 fork PR，仅通过一次性 `http.extraheader` 拉取 `refs/pull/<N>/head` 的 git 对象并校验 SHA，绝不检出、绝不在沙箱外执行 PR 任何文件。`proof/*` 分支修改 `.github/workflows/formal-math.yml` 会在 `preflight` 阶段 2 秒内以 `PATH_SCOPE` + `TRUSTED_DRIFT` 判红。
2. **非受管改动快速通过**：工作流不设路径过滤。PR 用受信预检核对唯一的 `merge-base..head`；主干用推送触发提交和其实际前序，仅在快进时核对差异。受管范围无变更且树形合法才跳过重型门。预检退 0 且绿行完整才算过；退 1 是规则判红，退 2 是无法判定。
3. **依赖快照与审计工作区独立**：联网预取只用主干基线配置。`actions/cache` 只缓存 `~/.cache/mathlib` 下载内容；每个作业另在自己的临时目录校验清单包，再把完整预编译产物连同 Git 工作树冻结发布。从三个门使用的沙箱只看得到清单包、合成 Git 配置和所需对象/索引，看不到原始凭据配置或清单外目录。
4. **正式挑战和解答分离**：唯一配置位置为 `verification/comparator.json`（相对于 `formal_math/`）。配置禁止非空 `definition_names`、非标准公理、外部检查器和其他未知键。挑战目录只取 `Chan/Defs`、`Chan/Hypotheses`、`Chan/Audit/Literal`、`ChanChallenge`；离线构建后按同一 Lake 工作区实际解析的路径只读导出，再交另一目录比对。R21 的原样空锚文件只用于构建占位；只有无正式挑战（含仅此空锚）才只跑正反样板。有真实挑战而无配置直接判红。
5. **PR 与主干共用重型三门**：`run.py` 以 `python3 -I` 调用，由其建私有目录；stderr 单独落盘，外层设总超时。只有退出 0 且有唯一的末行 `FM RESULT GREEN 七步全绿` 才进 `lake check` 和 `lake comparator`。
6. **受信放行只从保护环境进入**：自动 PR 永不读取标签、正文或评论来授权。唯一放行通道是主干 `workflow_dispatch`、受保护环境 `formal-math-trusted-change` 审批、绑定 PR 号与完整 head SHA。执行入口始终是主干脚本。若 R21 预检确认是获批的 `infra`，离线三门使用同一组被审配置；联网段仍只预取主干依赖。需要尚未预取的新包版本或新工具链时，走另行审核的依赖发布或工具链自举，不按旧配置放行。

## 本地检查

`python3 -I formal_math/verification/ci/selftest_ci.py --static-only` 只用临时 Git 仓库与命令替身，检查工作流、依赖指纹和挂载计划、五个内容根、空锚及进程协议，可在 macOS 上运行。合入依赖票后，在 Linux、R21 所需的 sandbox 和钉选工具链就绪时去掉 `--static-only`，运行真沙箱和 Lean 样板。

工作流中的 `ELAN_SHA256` 是公开发行包的校验和值。保留 YAML 未加引号的标量：仓库钉选的 DevSkim 1.0.90 中，DS173237 匹配带引号的长十六进制串，DS117838 要求同一行有相应的凭据命名模式，这行两项皆不匹配。

## 上线到 GitHub 后的实跑核对清单（未核实项）

以下项目依赖 `.github/workflows/formal-math.yml` 合入 `main` 后在 GitHub 托管环境实跑确认：

1. **受保护环境配置**：在 GitHub 仓库 Settings 中创建环境 `formal-math-trusted-change`，配置必需审批人（仓库维护者）并限定仅 `main` 分支可部署。
2. **`pull_request_target` 必需检查行为**：开测试 PR 实测 `formal-math-pr` 能否设为 `main` 分支保护的必需检查，并核对检查挂载在哪个提交上（`head.sha` 或 `base.sha`）。若 GitHub 限制 `pull_request_target` 检查无法作为必需检查挂到 PR head，退路是由宿主侧可验证状态通道代发 commit status。
3. **`enforce_admins` 下放行 `infra/*` PR 的合入闭环**：若 `formal-math-pr` 成为分支保护必需检查且 `enforce_admins: true` 保持开启，修改受信文件的 `infra/*` PR 在自动 `formal-math-pr` 上会保持红灯，届时需要决定由宿主侧通道发布可验证放行状态，还是由受保护环境审批后的通道发状态。
4. **红绿各一次验收（留存 run 链接）**：
   - 非 `formal_math/` PR：触发 `formal-math-pr` 快速路径绿；
   - `proof/*` 改动 `.github/workflows/formal-math.yml`：触发 `formal-math-pr` 红（`PATH_SCOPE` + `TRUSTED_DRIFT`）；
   - `proof/*` 写入 `#2312` 必红样本（如 `sorry`/`admit`）：触发 `formal-math-pr` 红；
   - 合法 `proof/*` 改动：触发 `formal-math-pr` 全流程绿（`run.py` + `lake check` + `comparator.sh`）；
   - `push: main` 与 `workflow_dispatch`（含可选 `paranoid`）：记录实测耗时、峰值内存与磁盘（特别是 `ubuntu-24.04` 16 GiB 内存下 `nanoda` 是否 OOM）。

# #2633 FM 研究库骨架

分支：`infra/fm-lab-skeleton`。头提交：`9da84a4a46de4fc298edd63118dcc0e24921c855`。基线：无 blob 稀疏克隆时的 `origin/main`，`d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`。分支已普通推送，GitHub API 读回同一 SHA；未开 PR，未修改或评论 issue 与 PR。

## 实现

- `formal_lab/` 是独立 Lean 包 `chanlab`，默认仅构建 `ChanLab`、`ChanLabTools`。依赖布置取探查报告的乙，共用本任务的 `formal_math/.lake/packages`。首次以 `MATHLIB_NO_CACHE_ON_UPDATE=1` 让 Lake 生成清单，再用正式命令构建。
- `lab.py admit` 审模块头、导入、文本和严格构建，随后从本轮 Lean 私有环境读内核声明、检查公理闭包与条目形态。计算陈述摘要、引用分类等台账字段；`--check` 检查字节级规范但不写台账。按模块追踪声明，保留原命名空间也不会绕过检查。
- `status` 支持声明、主题、形态和过期筛选；`stale` 串行重建各台账模块，标记失败模块、不删条目；`brief` 可直接贴入任务书。反例、分离路径、不可证报告研究项和预研 Lean 件的落位见研究库 README。
- 台账共 **69 条**：`#2493` 的 67 条具名定理（公开 60、私有 7），另有 `Seed` 的已否证与未决各一条。结构字段的投影等生成定理经过公理检查，不作为手写研究条目重复登记。其余五个预研文件未搬。
- `formal_math/` 唯一改动是 README「包结构」末尾的一行指路。`.github/` 无差异；CI 作业不在本票实施范围。

## 自查

在 OrbStack Linux aarch64 的 `/var/tmp/fm-2633-lab-skeleton/` 使用 Lean 4.36.0，`LEAN_NUM_THREADS=4`，串行构建。下表命令在加载 `scripts/fm_env.sh` 后执行。推送前验收绑定头提交 `9da84a4a46de4fc298edd63118dcc0e24921c855`。

| 命令 | 退出码 | 结果 |
| :--- | ---: | :--- |
| `df -h`（Mac 开工） | 0 | 系统数据卷 30 GiB 可用，AgentStorage 19 GiB 可用，OrbStack 挂载 40 GiB 可用。 |
| `df -h /var/tmp`（Orb 开工及复制后） | 0、0 | Btrfs 可用空间 39 GB、31 GB；只复制一份依赖。 |
| `source scripts/fm_env.sh` | 0 | 找到已安装的钉选工具链，未安装新工具。 |
| `cd formal_math && lake build --wfail`（初建） | 0 | 建好当前基线的主包。 |
| `cd formal_lab && MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail ChanLab ChanLabTools`（生成清单） | 1 | Lake 已生成清单；最初 Seed 对命题别名直接用 `decide`，找不到 `Decidable`。改为先展开别名。 |
| `cd formal_lab && lake build --wfail ChanLab ChanLabTools` | 0 | 按正式参数构建两个目标。 |
| `python3 -I formal_lab/tools/lab.py admit` | 0 | `LAB GREEN OK 69`，写回 69 行。 |
| `python3 -I formal_math/verification/precheck/precheck.py "$PWD" <基线> <头> infra/fm-lab-skeleton` | 0 | `PRECHECK GREEN OK`，角色 `infra`。实际 SHA 见页首与日志。 |
| `python3 -I formal_lab/tools/lab.py admit --check` | 0 | `LAB GREEN OK 69`。 |
| `python3 -I formal_lab/tools/lab.py selftest` | 0 | `LAB SELFTEST GREEN 26/26`；含反向导入、私有环境公理、形态、台账篡改、过期恢复及升格保留摘要。 |
| `cd formal_math && lake build --wfail`（回访） | 0 | 退出 0，Lean 源文件编译调用增量 0。 |
| `python3 -I formal_lab/tools/lab.py status --decl Chan.Defs.Alt.Seg --topic Units2493 --json` | 0 | 返回引用该声明的研究条目。 |
| `python3 -I formal_lab/tools/lab.py brief` | 0 | 输出固定任务书提示。 |
| `python3 -I formal_lab/tools/lab.py stale` | 0 | 正式台账过期 0 条，内容无变更。 |
| `git diff --exit-code HEAD -- formal_lab formal_math .github` | 0 | 上述验收未改变提交内容。 |
| `git push origin HEAD:refs/heads/infra/fm-lab-skeleton` | 128、128、0 | Orb 内无推送认证，Mac 默认 Git HTTPS 又遇 TLS 错误；保持同一个 Orb 检出，Mac Git 改用 HTTP/1.1 与已登录的 GitHub CLI 凭据助手后推送成功。 |
| `gh api repos/Newchanlun/NewChanlun/git/ref/heads/infra/fm-lab-skeleton --jq '.object.sha'` | 0 | Git HTTPS 读回偶发 TLS 错误，改用 GitHub API 确认头 SHA 一致。 |

原始结果见 `logs/`。构建在断网、仅任务目录可写的 Linux 沙箱中执行；实际 `packages` 与 `mathlib` 均解析到该任务内的独占副本。Lean 包装器会立即终止针对 Mathlib 源码的编译调用；本轮未触发。未跑七步闸门、Rust 工具链、SafeCode 或 macOS 原生构建。

## 与任务书的差异及观察

1. 探查确认可搬的 `Interface.lean` 原件未采用 `module` 语法。为同时满足新包规则与保留原陈述，除移动文件外，只加了 `module`，把两条既有导入改为 `public import`，加一对可见性区段。命名空间、定义、陈述和证明原文不动；差异见 `logs/interface.diff.log`。
2. `base_commit` 记录最近改变主包内容（不计 README）的提交，本候选为 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`，不同于克隆时的仓库头。这样验证研究库自己的提交时，台账不会因新头自指，也不会因仓库中无关改动要求重写。
3. 环境门拒绝手写的 `unsafe`、`partial`、`implemented_by` 和 `extern`。Lean 自己生成的归纳类型 `ctorIdx` 及正常递归的编译影子按主线审计器的方法辨认，不把编译产物误判为手写声明。
4. 任务报告正本留在 `fm-2633-lab-skeleton/`。镜像脚本只收入 `fm-pre-*` 与 `fm33-pre-*`，所以另留同名加 `fm-pre-` 前缀的归档副本供脚本同步；不改镜像脚本。同步读数见 `logs/mirror-sync.log`。

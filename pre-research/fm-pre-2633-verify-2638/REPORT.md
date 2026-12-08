独立验收：PASS+NOTES

verifier: `gpt-6.2-astra`，`xhigh`，非作者独立进程  
head_sha: `9bbd5f71b2af733c5e9c64d79ef25bf1083bb7e9`  
base_sha: `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`  
base_branch: `main`  
patch_id: `99acc098f613613915e1caa7b1ee104e0a1405c9`

1. 范围通过。`git diff --name-status <base> <head>` 列出 31 个新增文件，全在 `formal_lab/`。
2. 自查通过。`admit --check` 退出 0，唯一输出为 `LAB GREEN OK 69`；`selftest` 退出 0，26/26，每项均得到要求的结果，两项附加诊断见观察。
3. 入库检查通过。临时副本未改时为绿；六种样本各自运行 `admit --check` 均退出 1：甲私有引理含 `sorry` 报 `BUILD_WFAIL`，乙已登记定理引用命名空间外公理报 `ENV_AXIOM_DEP`，丙 `native_decide` 报 `ENV_AXIOM_DEP`，丁手改 `pure` 报 `LEDGER_COMPUTED`，戊把否定改为 `X → True` 报 `PROOF_TYPE`，己经 `ReviewBridge` 间接导入工具库报 `IMPORT_CLOSURE`。
4. 主线隔离通过。主线、研究库、主线三次严格构建均退出 0；末次只有 `Replayed Chan.Smoke`，没有重编。153 个主线包 `.olean` 的文件标识、大小和修改时间均未变；主线跟踪文件与清单也未变。
5. 搬迁保真通过。与 `900487ace94e0f0eb3486660da73c1df6eb0a144` 的 `Explore/ChanExplore/Units2493/Interface.lean` 相比，仅有 `module`、两条 `public import`、`@[expose] public section` 及配对的 `end`；只对原件施加这些改动，所得字节与候选件完全相同。
6. 文档命令通过。照抄 README，四个动作均退出 0：`status` 返回 46 条逐条符合过滤条件的记录；`admit` 写回后复查仍为 69 条；`stale` 为 0 条且无条目丢失；`brief` 输出可贴入任务书的分类及入库说明。

**观察**

`selftest` 红例的“预期”是必须出现的诊断，绿例则要求没有诊断。两行的实际红码集合比所列预期多一项：`axiom` 多报 `ENV_AXIOM_DEP`，`native_decide` 多报 `ENV_AXIOM`。前者同时检出自定义公理及其依赖，后者同时检出原生判定生成的公理及其使用者；两例都按要求拒收。建议把红例的列名改为“必含诊断”，避免把它读成精确列表。

开工时 PR 头与上述 head 一致。证据取自 OrbStack Linux 上的独立稀疏克隆与独占依赖副本，Lean 4.36.0，`LEAN_NUM_THREADS=4`，未采用作者的运行结果。

## 证据与复核入口

[已发布的 PR 评论](https://github.com/Newchanlun/NewChanlun/pull/2638#issuecomment-7504652130)。验收以 [#2633](https://github.com/Newchanlun/NewChanlun/issues/2633) 票面、两条主控评论和六项封闭清单为准。托管 CI 由主控另核。

**开工磁盘。** 首条命令 `df -h` 的完整输出在 `logs/initial-df.log`。Mac 数据卷可用 61 GiB，AgentStorage 可用 19 GiB，Orb 原生卷可用 58 GiB。只在 Orb 原生卷复制一份预编译依赖，完成时该卷可用 37 GiB。依赖入口、Mathlib 目录及副本内部链接均指向本任务目录，见 `logs/prep.log`。两套包从没有本地构建产物的状态开始，依赖来自预编译金源。

| 要查什么 | 直接证据 |
| :--- | :--- |
| 冻结差分和路径 | `logs/patch-id.log`、`logs/paths.log` |
| 原始自查输出，含两条附加诊断 | `logs/admit-check.log`、`logs/selftest.log`、`logs/commands.log` |
| 六个独立反例的判定 | `logs/probes-baseline.log`、`logs/probe-{a,b-registered,c,d,e,f}.log`，每例对应 `probes/*.diff.txt` |
| 主线是否重编 | `logs/main-first.log`、`logs/lab-build.log`、`logs/main-second.log`；三个 `logs/main-*.txt` 列出每个产物的 inode、字节数、纳秒修改时间 |
| 旧源码与新源码的完整差异 | `logs/migration-compare.log`。旧文件完整路径 `pre-research/fm-pre-2493-units/Explore/ChanExplore/Units2493/Interface.lean` |
| README 四个动作的原始输出 | `logs/readme-*.log`，查询结果与独立筛选的比对见 `logs/summary.log` |

乙样本引用的 `ChanExplore.Units2493.coarsenUnit_singleton` 是冻结台账第 11 行的独立定理。己样本的 `ReviewBridge` 不在研究库或工具库的命名空间内，只有检查传递导入才能报出 `IMPORT_CLOSURE`。在干净冻结检出的根目录，对照相应补丁可重建样本；六个样本均未提交。

Mac 本地正本为 `/Volumes/AgentStorage/fm/tmp/fm-2633-verify-2638/`。现有同步脚本只索引以 `fm-pre-` 或 `fm33-pre-` 开头的目录，故镜像入口使用 `pre-research/fm-pre-2633-verify-2638/`，与本地正本共享同一份报告和日志。


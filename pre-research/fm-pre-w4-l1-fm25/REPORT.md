# FM-25（#2708）证明阶梯第一级完成报告

任务：票 #2708（仓库 `Newchanlun/NewChanlun`，FM-25，M15 买卖点谓词族）证明阶梯第一级。
分支：`proof/fm-w4-fm25`（基于主干 `8852fec33e6a2750b45f803e6a93bb354efb75fe`）。
头提交：`6330ca3e4d0b51e74fd3ee3297b3722174ab63da`。

## 核验与构建摘要

- 任务书 SHA-256：`c92e5722fc8ca4dd2f9a479dcda34e9aa77def182bb519a7382c6db9b88b55b4`（一致）。
- `Fm25Frozen.lean` SHA-256：`3ba678146afd720dd3d55554fd0f6da6a07ea901f0b25c330a43fc775f34a937`（一致）。
- `Fm25Witnesses.lean` SHA-256：`8ac31d04457cd3aaf3a75ca5edd040d0ffb80d55ab8ba5faedbe8df9534872ef`（一致，原样入库，未改动任何行）。
- 依赖方式：将只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以 `cp -a` 拷入 OrbStack 原生文件系统作为本任务独占只读副本（`/var/tmp/fm-pre-w4-l1-fm25/formal_math/.lake/packages`），未写金源，未从源码编译 Mathlib，收尾前已确认无挂载点并彻底清理。
- 磁盘读数（作业初期 Mac `/` 可用 57Gi，`/Volumes/AgentStorage` 可用 19Gi，OrbStack `/` 可用 54G；收尾清理后 OrbStack `/` 可用 54G）。
- 成果统计：36 条陈述证出 36/36（全部第 1 轮证出，零 `sorry`，零非标准公理）；18 条见证通过 18/18（标准公理，零 `sorryAx`）。
- 两个入库文件行数：`formal_math/Chan/Proofs/SignalBasics.lean` 1136 行；`formal_math/ChanTest/SignalWitnesses.lean` 610 行（未改任何行）。
- 全包 `LEAN_NUM_THREADS=4 lake build --wfail` 退出码：0（4000 jobs，日志见 `full_lake_build.log`）。

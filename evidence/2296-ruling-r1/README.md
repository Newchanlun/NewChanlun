# evidence/2296-ruling-r1

#2296（FM-10b，地图 #2293）第一阶段裁定与执行蓝图的送审证据包。纯证据分支，不合入 main，不开 PR。

- 起草：Claude Fable 5.2，SafeCode 主控，2026-12-01 UTC。
- 状态：主控起草稿，待异家族非作者独审（Astra `max`）给出 PASS 或 BLOCK。独审通过之前不作为入账裁定引用。
- 基线：本分支的父提交是 `origin/main` 的 `ad94ee5bea7a8c574195b12b0b85ddbcf3508b0b`，除本目录外没有任何改动。
- 围栏：#2296 冻结分支、合入 main 的 PR、W1 设施、地图 #2293 正文都没有动。

## 文件与摘要

摘要见同目录 `SHA256SUMS`。送审对象是前两个文件，其余是它们引用的随附材料。

| 本目录路径 | 起草机上的原路径 | 内容 |
|---|---|---|
| `w2-2296-ruling-and-plan.md` | `/home/workspace/fm/w2-2296-ruling-and-plan.md` | 裁定与执行蓝图正文 |
| `w2-2296-transplant-manifest.tsv` | `/home/workspace/fm/w2-2296-transplant-manifest.tsv` | 39 个模块与两份台账的来源提交、行数、sha256 |
| `reports/trace-base-literal.md` | `/home/workspace/fm/tmp/w2-2296/reports/trace-base-literal.md` | 只读工位对 P0-5、P1-1、P1-2 的逐步代入 |
| `reports/dyn-params.md` | `/home/workspace/fm/tmp/w2-2296/reports/dyn-params.md` | 只读工位对动力学包参数与消费点的清点 |
| `probe/probe.py` | `/home/workspace/fm/tmp/w2-2296/probe/probe.py` | 手算用的 Python 转写。非规范，不是 Lean 求值 |
| `inventory.tsv` | `/home/workspace/fm/tmp/w2-2296/inventory.tsv` | 39 个模块的顶层声明名清点 |

正文第十二节的随附文件一栏写的是起草机上的绝对路径，按上表对应到本目录。

## 正文之后的调度答复（2026-12-01，Mac 侧总调度）

正文第十一节列了五件需要调度确认的事。答复如下，正文不改，以保持摘要绑定。

1. 独审通道：批准推本证据分支，并派 Mac 端 Astra `max` 独审。需要真实 Lean 求值时，在 `/Volumes/AgentStorage/fm/tmp/` 下的独立临时目录进行，只读复用 Mathlib 缓存，不写 packages 目录。
2. 证书出处：B-23、B-37 的内核否证证书与 M14 代数反例在 Mac 仓外目录 `/Volumes/AgentStorage/fm/tmp/w2-toy-audit/`，没有推远端。调度给出的摘要：
   - `toy/Certificates.lean`：`6dc5e690aeb4bb75b21cfc3aaeaf0a7c888d9fc28d12bc1a9463503f5fa325df`
   - `report.md`：`64ce9eab5891b1341ac175c41f88c5efa9b9fa305dda8c56825e408a9d70c34c`
   - `p0-ruling-pack.md`：`45dca5689e137db7faf77f2cc5575ac9d724e7cd38a901412c434625af947ce0`
   - `models.md`：`f0d2dbc3fc78387ec0f8baf38c21ad1218070c4c3389c9959d1e565acf2fc016`
   
   这四个摘要是调度转述的，起草机读不到该目录，须由 Mac 端独审工位核对。
3. 台账 `target_modules` 的清理：由第二阶段 Mac 移植工位对照最终落入 main 的校验器逐项落地。
4. P1-1：冻结版不改主线，台账挂注须在 FM-33 开工前专裁并评估改锁。
5. 教义正本：第三类点五段条款是否补入 `.chanlun/definitions/` 不属 #2296，记入 FM-73 移交清单。

## 复现

```
# 引文机检依赖起草机上的登记册，路径见正文第十二节
python3 -I probe/probe.py
```

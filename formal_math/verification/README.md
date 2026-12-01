# formal_math 门禁目录

| 位置 | 状态 | 内容 |
|---|---|---|
| [`precheck/`](precheck/README.md) | 已交付 | 第 1 步预检：纯 Python 加 git，唯一承担对抗断言的自写代码 |
| `auditor/` | 待第 1b 包交付，本提交暂不可用 | 只依赖 Lean 核心的独立审计程序包（第 4 步头部、第 5 步源码形状、第 7 步环境层与声明锁） |
| `garbage-signoffs.yaml` | 已交付 | 签注文件，归属见 [`precheck/README.md`](precheck/README.md) |
| `must_red/`、`must_green/`、`must_unknown/`、`report_cases/` | 待第 2/4 包交付，本提交暂不可用 | 门禁夹具与审阅报告回归样本（#2312 评论 7164343103 要求保留） |
| `runner/` | 待第 4/4 包交付，本提交暂不可用 | 运行脚本 `run.py`（七步）、自测 `selftest.py`、夹具归属表 `fixtures.tsv` 与完整门禁文档 |

旧实现（`run_gates.py`、`SourceGates.lean`、`Perimeter.lean`、`Inventory.lean`、两份名单等）已在本 PR 基线之前移除
（最后一版见 `594e49b5ec` 的 `formal_math/verification/`，当时的说明文档也在那里）；本轮 #2312 拆包仅从当前基线分批交付上表组件。

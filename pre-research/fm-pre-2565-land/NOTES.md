# fm-pre-2565-land 实施归档说明

- 关联票号：#2565（第一部分，角色 `proof`）
- PR 链接：https://github.com/Newchanlun/NewChanlun/pull/2568
- 分支名：`proof/2565-divergence-limits`
- 基线主干提交：`7839cd90b09f9342f091d49d69c942c249323b8e`
- 头提交 SHA：`8a767cdcbd1f34c9c83773a715fabed129618679`
- `git patch-id --stable`：`b5031a0abf0ba03a30c6efa6042579ac32c87bbe`
- 新增文件：10 个（`Chan/Proofs/` 5 个、`ChanTest/` 5 个），合计 5,181 行、91 条公开定理与见证、36 条私有引理、0 条匿名 `example`。
- 去向表自核：八份源文件合计 127 条声明（91 公开 + 36 私有）与入库 127 条声明严格一一对应，见 `check_disposition.py` 与 `disposition-table.md`。
- 七步闸门：退出码 0（`FM RESULT GREEN 七步全绿`），`statement-lock.json` 零差分，详见 `gate-7step-stdout.log` 与 `gate-7step-stderr.log`。
- 公理核查：全部 91 条新增公开定理逐条 `#print axioms` 通过，仅依赖 Lean 标准三公理子集，详见 `axioms-summary.txt` 与 `axioms-raw.log`。
- 文档串引用核查：全部 53 个文档串反引号内全限定声明名经 `check_doc_refs.lean` `#check` 通过，详见 `doc-refs-check.log`。
- 单模块构建耗时与内存峰值：详见 `module-perf.log`（均在 2 秒内与 1.1 GiB 内）。

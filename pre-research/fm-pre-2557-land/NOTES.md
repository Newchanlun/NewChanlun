# fm-pre-2557-land 实施归档说明

- 关联票号：#2557
- PR 链接：https://github.com/Newchanlun/NewChanlun/pull/2563
- 分支名：`proof/2557-closeout-regressions`
- 基线主干提交：`74f4d38f7e3ded7075ea71effb9f2c0ef46e5e47`
- 头提交 SHA：`299890b4eec78045f94551165b4b5dcf9beba0bb`
- `git patch-id --stable`：`9e466b95287d28b2c9d804be83b2e93dc357bc1a`
- 新增文件：11 个（`Chan/Proofs/` 3 个、`ChanTest/` 7 个、`ChanExplore/` 1 个），合计 5,271 行、228 条公开定理、26 条私有定理、0 条匿名 `example`。
- 拆分说明：Mac 本机原件 `Fm10dRegression.lean`（92 条断言）在单文件并行内核核检下触发沙箱 64 GiB 虚拟地址空间线程创建失败（退出码 134），拆分为 `Fm10dBaseRegressions.lean`（前 46 条）与 `Fm10dBaseRegressionsB.lean`（后 46 条）后在沙箱完整通过。
- 七步闸门：退出码 0（`FM RESULT GREEN 七步全绿`），详见 `gate-7step.log`。
- 公理核查：全部 228 条新增公开定理逐条 `#print axioms` 通过，仅依赖 Lean 标准三公理子集，详见 `axioms-summary.txt` 与 `axioms-raw.log`。

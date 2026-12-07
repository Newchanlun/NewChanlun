# fm-pre-2557-rework 返修归档说明

- PR 链接：https://github.com/Newchanlun/NewChanlun/pull/2563
- 分支名：`proof/2557-closeout-regressions`
- 基线主干提交：`74f4d38f7e3ded7075ea71effb9f2c0ef46e5e47`
- 首个提交：`299890b4eec78045f94551165b4b5dcf9beba0bb`
- 返修头提交：`c7260462d65f3cfcdae941e41f218b4997d980b1`
- `git diff origin/main HEAD | git patch-id --stable`：`12031f3a236aef9592da59694a4d55761216d6cf`
- 核验依据：镜像分支 `wip/fm-pre-research-mirror` 提交 `899bb6586e2b410a84094c97bb22c177d5354e0f` 的 `pre-research/fm-pre-verify-2563/`
- 注释剥离不变性：全部 11 个新增 `.lean` 文件相对 `299890b4ee` 逐字相同，详见 `comment-only-check.log`
- 文档串全限定声明名 Lean `#check`：全部通过（退出码 0），详见 `doc_refs_check.lean` 与 `doc-refs-check.log`
- 253 条源声明去向表自核：253/253 全部名字对名字覆盖（0 缺失），详见 `verify_pr_body.py` 与 `pr-body-check.log`
- 七步闸门（`role=proof`）：退出码 0（`FM RESULT GREEN 七步全绿`，`statement-lock.json` 零差分），详见 `gate.log`

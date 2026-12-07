# fm-pre-2557-rework2 第二次返修归档说明

- PR 链接：https://github.com/Newchanlun/NewChanlun/pull/2563
- 分支名：`proof/2557-closeout-regressions`
- 上一轮头提交：`c7260462d65f3cfcdae941e41f218b4997d980b1`
- 本轮文档串提交：`3efbca191bca53c5db98317bbb5ae81c4f2224a2`
- 并入主干（新基线）：`d1e9d5a95b9ed5317a2efa902717d828219fe81b`
- 合并后新头提交：`4af5f9bc8875bb7e0dc8f9c447bec8937797ba88`
- 稳定补丁标识（`git diff d1e9d5a95b9ed5317a2efa902717d828219fe81b 4af5f9bc8875bb7e0dc8f9c447bec8937797ba88 | git patch-id --stable`）：`be5de62643a8eba1d0884e23caa1e7e0ef4db4e4`
- 核验依据：镜像分支 `wip/fm-pre-research-mirror` 提交 `04d177c684ec83d006e126973d35f332edb76f8c` 的 `pre-research/fm-pre-verify-2563-r2/`
- 注释剥除不变性：全部 11 个新增 `.lean` 文件相对 `c7260462d6` 与首个提交 `299890b4ee` 均逐字相同，仅改 3 个文件 14 处文档串，详见 `comment-only-check.log` 与 `rework2-diff.txt`
- 文档串声明 `#check`：28 条 `#check` 全部通过（退出码 0），详见 `doc_refs_check.lean`、`doc-refs-check.log` 与 `doc-refs-exit.txt`
- PR 正文校验：通过，详见 `pr-body-new.md`、`pr-body-diff.txt` 与 `pr-body-check.log`
- 七步闸门（`role=proof`，新基线 `d1e9d5a95b`）：退出码 0（`FM RESULT GREEN 七步全绿`，94 个模块，3562 条锁行，`statement-lock.json` 零差分），详见 `gate.log` 与 `gate-exit.txt`

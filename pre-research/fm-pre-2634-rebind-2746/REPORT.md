# PR #2746 非作者重绑定核验报告

状态：重绑定核验 PASS，六项阻断检查全部通过。

- verifier：kimi-k3.1-pro，Mac 独立进程，非追平作者
- verified_head：2c67218f854db66703fcad8676a7aec9ddb7bd4d
- verified_base：be33c71054fd4473c18ef4f9968ebc760bcebbd5
- new_head：212f5b53a0d28aa77d9e3758b81ea7075792da1c
- new_base：1003df70fb14f6b63fd1eb06b862ffc1f16fc607
- 已验收 patch_id：1747c2fec5e3e7468b5754822e8e1520f313f53c
- 隔离克隆：OrbStack Linux `/var/tmp/fm-pre-2634-rebind-2746/repo`，无 blob 克隆，无工作树。

## 当前核验记录

1. 谱系：四条指定祖先命令退出码均为 0；`git ls-remote origin refs/heads/main` 读到 `1003df70fb14f6b63fd1eb06b862ffc1f16fc607`，与 `new_base` 相同，祖先命令退出码为 0。
2. PR 本身字节：两段名称清单相同，`cmp` 退出码 0；排除台账后的 raw diff 逐字节相同，`cmp` 退出码 0；新台账差分删除行 0，新增行 123，与已验收新增行排序后相同，`cmp` 退出码 0。`new_base..new_head` 的 patch-id 为 `1ac8ee3f20ee53fd3f90d938db5fdc44a0087448`，已验收值复算仍为 `1747c2fec5e3e7468b5754822e8e1520f313f53c`。
3. 主干形式化：`scripts` 与两个指定 workflow 的改动路径为空，退出码 0；`formal_math` 的 MDRT 改动为空，退出码 0；`formal_lab` 历史恰含 #2728、#2740、#2741 三个指定 squash 提交，集合对拍退出码 0。
4. 台账合并：新头 1005 行，新基线 882 行，已验收新增 123 行；逐行 JSON 全部合法，name 严格升序且无重名，基线全部原行按原相对次序保留，其余恰为 123 条已验收新增行；完整期望台账逐行对拍相同，脚本退出码 0。
5. 新头检查：通过。重新读取新头全部 check-run 后，`ci-ok` check-run `148903675492`、`DevSkim` check-run `148902224561`、`formal-lab` check-run `148902224007` 均存在，均由 App 15368 报告 `completed/success`；`gh api` 与核对脚本退出码均为 0。
6. 人工确认路径：按 shipping.md 两类正则核对两个范围，`verified_base..new_base` 共 39 个路径条目，`new_base..new_head` 共 15 个路径条目，均无命中，脚本退出码 0。

证据日志：`verify_git.log`、`validate_ledger.log`、`validate_checks.log`、`validate_paths.log`。

## 复现方式

- Git 与台账证据：`orb bash /Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2746/verify_git.sh`
- 台账语义核对：`orb python3 /Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2746/validate_ledger.py`
- 检查项核对：`python3 /Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2746/validate_checks.py`
- 人工确认路径核对：`python3 /Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2746/validate_paths.py`

PR 当前状态读数：OPEN，baseRefName 为 main，headRefOid 为 212f5b53a0d28aa77d9e3758b81ea7075792da1c。

## 最终结论与评论

重绑定核验：PASS。

评论已发布：https://github.com/Newchanlun/NewChanlun/pull/2746#issuecomment-7575492585

最终评论正文保存于 `comment_draft.md`。

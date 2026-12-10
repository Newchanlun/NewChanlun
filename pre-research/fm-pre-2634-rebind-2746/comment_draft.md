重绑定核验：PASS
verifier：kimi-k3.1-pro，Mac 独立进程，非追平作者
head_sha：212f5b53a0d28aa77d9e3758b81ea7075792da1c
base_sha：1003df70fb14f6b63fd1eb06b862ffc1f16fc607
base_branch：main
patch_id：1ac8ee3f20ee53fd3f90d938db5fdc44a0087448（已验收值：1747c2fec5e3e7468b5754822e8e1520f313f53c）
verified_head -> new_head：2c67218f854db66703fcad8676a7aec9ddb7bd4d -> 212f5b53a0d28aa77d9e3758b81ea7075792da1c
verified_base -> new_base：be33c71054fd4473c18ef4f9968ebc760bcebbd5 -> 1003df70fb14f6b63fd1eb06b862ffc1f16fc607

PR 改动除台账上下文外与已验收版本逐字节相同，台账按条目名合并正确，研究库在新主线上通过，原 [窄复核 PASS+NOTES](https://github.com/Newchanlun/NewChanlun/pull/2746#issuecomment-7575148627) 据此适用于 new_head。

1. 谱系：通过。四对指定 `git merge-base --is-ancestor` 退出码依次为 0、0、0、0；`git ls-remote origin refs/heads/main` 退出码 0，读到 1003df70fb14f6b63fd1eb06b862ffc1f16fc607，`new_base` 对其祖先检查退出码 0。
2. PR 本身的字节：通过。两段 `git diff --name-only` 对拍退出码 0；排除台账后两段 `git diff --raw --no-renames --no-abbrev` 对拍退出码 0；新台账差分删除行 0，新增行 123，与已验收新增行排序后对拍退出码 0。
3. 追平形式化改动：通过。指定 `scripts` 与 workflow 的 `git diff --name-only` 退出码 0 且输出为空；`formal_math` 的 MDRT 查询退出码 0 且输出为空；`formal_lab` 的 `git log --format=%H` 退出码 0，提交集恰为 #2728、#2740、#2741，集合对拍退出码 0。
4. 台账合并：通过。核对脚本退出码 0；新头 1005 行，等于新基线 882 行加 123；逐行 JSON 合法，name 严格升序且无重名，新基线全部原行原序保留，其余恰为已验收 123 行，完整排序合并对拍相同。
5. 新头检查：通过。重新执行 `gh api --paginate` 与核对脚本，退出码均为 0；ci-ok check-run 148903675492、DevSkim check-run 148902224561、formal-lab check-run 148902224007 均存在，且均为 App 15368 的 completed/success。
6. 人工确认路径：通过。按 shipping.md 的两类路径正则核对两个范围，脚本退出码 0，命中数均为 0。

观察
- patch_id 的变化仅来自台账上下文变化，PR 非台账字节与台账新增行均已逐字节对拍通过，属预期。
- 核验时 origin/main 等于 new_base，未观察到 new_base 之后的主干前进。

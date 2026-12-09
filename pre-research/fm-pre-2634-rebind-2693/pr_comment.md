重绑定核验：PASS
verifier: gemini-4-neon / medium，Mac 独立进程，非追平作者
head_sha: 620aabbacf775b91685940280f2e804390a8de30
base_sha: c0247745046a49115e8cd6aee9ac6279c791eead
base_branch: main
patch_id: ce5b3bb8a1e2901974ebd8b17e2c4c35aef2cb20
verified_head -> new_head: bd166f9656cf34aabbc1f5b6b175c501b6a3f9d0 -> 620aabbacf775b91685940280f2e804390a8de30
verified_base -> new_base: e5cc437a8884bdab33d85c76bb1093618b98c27f -> c0247745046a49115e8cd6aee9ac6279c791eead

说明：三个 Lean 文件与已验收版本逐字节相同，台账按主干 283 行与本 PR 新增 41 行逐字节并集并按 name 排序合并，原 `PASS+NOTES`（https://github.com/Newchanlun/NewChanlun/pull/2693#issuecomment-7537250801）据此适用于 `new_head`。

1. 谱系：通过；`git merge-base --is-ancestor` 四对提交全部退出 0，且 `git ls-remote origin refs/heads/main`（退出 0）返回 `c0247745046a49115e8cd6aee9ac6279c791eead` 与 `new_base` 一致。
2. 改动面：通过；`git diff --name-only c0247745046a49115e8cd6aee9ac6279c791eead 620aabbacf775b91685940280f2e804390a8de30`（退出 0）恰为三个 Lean 文件与 `formal_lab/ledger.jsonl`，三个 Lean 文件在 `verified_head` 与 `new_head` 上 `git rev-parse` blob 均相同（退出 0）。
3. 台账合并：通过；独立脚本 `verify_git_and_ledger.py`（退出 0）核对 `new_head` 台账共 324 行，恰为 `new_base` 283 行与 `verified_base..verified_head` 新增 41 行的逐字节并集，无删除行，无重复 `name`，按 `name` 升序排列，文件以单个换行结尾。
4. 研究库构建与公理：通过；`cd formal_lab && lake build --wfail ChanLab ChanLabTools` 退出 0（1940 jobs），`python3 -I formal_lab/tools/lab.py admit --check` 退出 0 且输出 `LAB GREEN OK 324`（台账 SHA-256 前后一致，未改写工作树），`lake env lean check_axioms.lean` 退出 0 且两条目标定理公理均为 `[propext, Classical.choice, Quot.sound]`。
5. 主线已有文件未改：通过；`git diff --name-only --diff-filter=MDRT e5cc437a8884bdab33d85c76bb1093618b98c27f c0247745046a49115e8cd6aee9ac6279c791eead -- formal_math` 退出 0 且输出为空（仅含 9 个新增文件）。
6. 新头检查：通过；`gh api "repos/Newchanlun/NewChanlun/commits/620aabbacf775b91685940280f2e804390a8de30/check-runs?per_page=100"` 退出 0，`ci-ok`（ID `147973966469`）与 `DevSkim`（ID `147972421734`）均存在且由 App `15368`（`github-actions`）报 `completed/success`。

## 观察

- `git diff c0247745046a49115e8cd6aee9ac6279c791eead 620aabbacf775b91685940280f2e804390a8de30 | git patch-id --stable` 实测为 `ce5b3bb8a1e2901974ebd8b17e2c4c35aef2cb20`，与任务书一致。
- 核验结束前复查 `git ls-remote`，`refs/heads/main` 仍为 `c0247745046a49115e8cd6aee9ac6279c791eead`，`refs/pull/2693/head` 仍为 `620aabbacf775b91685940280f2e804390a8de30`。
- `formal_lab` 构建在 OrbStack 原生文件系统独占依赖副本上完成，未触碰只读金源与共享主检出。

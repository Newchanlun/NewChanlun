重绑定核验：PASS

verifier: gemini-4-neon / medium，Mac 独立进程，非作者
head_sha: fdb3cdfc7a699a10103bf3c71ea8fee320b126ca
base_sha: 931fe91b72cac43d9a13d4e26d650a731cd3fc2f
base_branch: main
patch_id: a7a7bed052dac32dcbb6fd08c18bb697b69b0276
verified_head -> new_head: da90b7972d1fbc3afe57d3c6d83231a4bf641dc4 -> fdb3cdfc7a699a10103bf3c71ea8fee320b126ca
verified_base -> new_base: 452c9276cf6bd2e8c57f393d39af854d80b6da55 -> 931fe91b72cac43d9a13d4e26d650a731cd3fc2f

说明：三个 Lean 文件与已验收版本逐字节一致，台账按 `new_base` 既有 229 行与 `verified_head` 相对 `verified_base` 新增 42 行合并并按名字排序，原 `PASS+NOTES`（https://github.com/Newchanlun/NewChanlun/pull/2681#issuecomment-7529178396）据此适用于 `new_head`。

1. 谱系：通过；`git merge-base --is-ancestor` 四对均退出 0，`git ls-remote origin refs/heads/main` 核验前后均返回 `931fe91b72cac43d9a13d4e26d650a731cd3fc2f`（退出码 0）。
2. 改动面：通过；`git diff --name-only 931fe91b72cac43d9a13d4e26d650a731cd3fc2f fdb3cdfc7a699a10103bf3c71ea8fee320b126ca` 恰为指定 4 个路径（退出码 0），三个 Lean 文件在 `verified_head` 与 `new_head` 上 blob 哈希逐一相同（退出码 0）。
3. 台账合并：通过；`python3 -I check_git_and_ledger.py` 核验 `new_head` 台账恰为 `new_base` 229 行与 `verified_head` 相对 `verified_base` 新增 42 行的逐字节并集（无删除、无交集、共 271 行、无重复名字、按名字升序，退出码 0）。
4. 入库检查：通过；`cd formal_lab && lake build --wfail ChanLab ChanLabTools` 退出 0（1932 jobs），`python3 -I formal_lab/tools/lab.py admit --check` 输出 `LAB GREEN OK 271` 且台账 SHA-256 前后不变（退出码 0），`python3 -I formal_lab/tools/lab.py selftest` 末行输出 `LAB SELFTEST GREEN 45/45`（退出码 0）。
5. 公理：通过；`cd formal_lab && lake env lean check_axioms.lean` 退出 0，四个定理仅依赖 `propext`、`Classical.choice`、`Quot.sound` 子集（`carry_unconfirmed_tower_rewritten` 仅依赖 `propext`、`Quot.sound`）。
6. 连累主线：通过；首次 `cd formal_math && lake build --wfail` 退出 0（3966 jobs），全套核验后第二次 `cd formal_math && lake build --wfail` 退出 0 且无任何 `Chan` 模块重编（仅重放 `Chan.Smoke` 信息），`git status --porcelain -- formal_math/` 输出为空（退出码 0）。

### 观察

- `patch_id` 由 `cd787665963141ff72e873905e18cd5e8430961d` 变为 `a7a7bed052dac32dcbb6fd08c18bb697b69b0276`，实测仅源于合入 PR #2679 后 `formal_lab/ledger.jsonl` 上下文行变化，三个 Lean 文件内容未发生任何改动。
- 核验过程全程在 OrbStack Linux 独立稀疏克隆与独占依赖副本上运行，未触碰共享主检出与只读金源缓存。

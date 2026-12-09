重绑定核验：PASS
verifier: gemini-4-neon / medium，Mac 独立进程，非追平作者
head_sha: 0982cd2b9fbba2175969222a6e086581dfef2d5e
base_sha: 1603cfa04e30afed960cab17f53e6468de7b2b9e
base_branch: main
patch_id: 8a130ee9e863b3040475b96cead2a3409dca3bce
verified_head -> new_head: 3c4ccd2bf01152453e6cf2f9a789ae092a6ba512 -> 0982cd2b9fbba2175969222a6e086581dfef2d5e
verified_base -> new_base: a7d34a231e55075ebb8886ba50d5214f4a81d9f2 -> 1603cfa04e30afed960cab17f53e6468de7b2b9e

PR 改动与已验收版本逐字节相同，研究库在新主线上通过，原 `PASS+NOTES`（https://github.com/Newchanlun/NewChanlun/pull/2706#issuecomment-7546431916 ）据此适用于 `new_head`。

1. 谱系：通过。四对 `git merge-base --is-ancestor` 退出码均为 0；`git ls-remote origin refs/heads/main` 退出码 0，读得 `1603cfa04e30afed960cab17f53e6468de7b2b9e`，与 `new_base` 一致。
2. 改动面与 patch-id：通过。`git diff --name-only <new_base> <new_head>`（退出码 0）恰为 `formal_lab/ChanLab/Proved/Tower/SettledConfirm.lean`、`formal_lab/ChanLab/Proved/Tower/SettledConfirmCases.lean`、`formal_lab/ChanLabTools/TowerSettled.lean` 与 `formal_lab/ledger.jsonl`；两端 `git diff --raw --no-renames --no-abbrev`（退出码均为 0）经 `cmp -s` 退出码 0；`git diff <new_base> <new_head> | git patch-id --stable`（退出码 0）得 `8a130ee9e863b3040475b96cead2a3409dca3bce`。
3. 追平范围：通过。`git diff --name-only <verified_base> <new_base> -- formal_lab scripts`（退出码 0）输出为空；`git diff --name-only --diff-filter=MDRT <verified_base> <new_base> -- formal_math`（退出码 0）仅含 `formal_math/README.md`。
4. 研究库新头验证：通过。`cd formal_lab && lake build --wfail ChanLab ChanLabTools`（`LEAN_NUM_THREADS=4`，退出码 0，1946 项全过）；`python3 -I formal_lab/tools/lab.py admit --check`（退出码 0）输出 `LAB GREEN OK 363` 且台账 SHA-256 不变；`lake env lean` 查 `#print axioms`（退出码 0）两条定理均只依赖 `[propext, Classical.choice, Quot.sound]`。
5. 新头检查：通过。`gh api --paginate "repos/Newchanlun/NewChanlun/commits/0982cd2b9fbba2175969222a6e086581dfef2d5e/check-runs?per_page=100"`（退出码 0）确认三项均由 App `15368` 报 `completed/success`：`ci-ok`（ID `148189375537`）、`DevSkim`（ID `148187317917`）、`formal-lab`（ID `148187319449`）。
6. 人工确认路径：通过。以 `.agents/playbooks/shipping.md` 正则核对 `verified_base..new_base`（67 路径）与 `new_base..new_head`（4 路径），命令退出码 0，两类高风险路径均 0 命中。

### 观察

- 主干在 `verified_base..new_base` 区间对 `formal_math/` 的全部变更为新增 6 个 Lean 文件（`Chan/Proofs/SegmentBasics.lean`、`Chan/Proofs/SegmentBasicsMain.lean`、`Chan/Proofs/TrendTypeBasics.lean`、`ChanTest/SegmentBasicsMainRefutation.lean`、`ChanTest/SegmentBasicsWitnesses.lean`、`ChanTest/TrendTypeWitnesses.lean`）及修改 `formal_math/README.md`，未改动任何已有 Lean 文件或 `formal_lab/`、`scripts/`。
- 本地构建全程复用 OrbStack 原生文件系统上的独占预编译依赖副本，未触碰金源且未从源码重编 Mathlib。
- 首次从 promisor remote 按需拉取历史 blob 及查询 GitHub API 时分别遇到一次偶发 TLS/EOF 抖动，直接重试即成功，不影响核验结果。

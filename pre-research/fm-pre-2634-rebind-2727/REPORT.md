# PR #2727 追平主干并合并台账后的非作者重绑定核验报告

## 结论

重绑定核验：PASS

- verifier: `gemini-4-neon / medium，Mac 独立进程，非追平作者`
- head_sha: `f3f4335d354c33be2bd18d054143282b58dabc6b`
- base_sha: `9e22483bcd9ee74b3d92558fb7123bb9df6b9727`
- base_branch: `main`
- patch_id: `186b699c3438c963a8c00deb55bb527b217fc012`（已验收值：`86e1fb79aaab946849556a00952c5101947956c3`）
- verified_head -> new_head: `57502f7374a9a86c577840a79b33a7b7c24d8c94 -> f3f4335d354c33be2bd18d054143282b58dabc6b`
- verified_base -> new_base: `6fd8e944a2048893c5fcc6058b3117702352b7b1 -> 9e22483bcd9ee74b3d92558fb7123bb9df6b9727`
- 原验收结论：https://github.com/Newchanlun/NewChanlun/pull/2727#issuecomment-7568773315

## 核验环境与证据文件

- 隔离克隆位置：OrbStack Linux（`ubuntu`）`/var/tmp/fm-pre-2634-rebind-2727/repo`（`git clone --filter=blob:none --no-checkout`，核验后清理），未对共享主检出 `/Users/silencehan/Projects/NewChanlun` 作任何写操作。
- 脚本与日志：
  - `verify_rebind.py` 与 `verify_git.log`：执行阻断项 1、2、3、4、6 全部核验，退出码 `0`。
  - `check_ci.py` 与 `check_ci.log`：执行阻断项 5 核验，退出码 `0`。

## 六项阻断清单逐项核验

1. 谱系：通过。`git merge-base --is-ancestor` 对 `(verified_base, verified_head)`、`(verified_head, new_head)`、`(new_base, new_head)`、`(verified_base, new_base)` 及 `(new_base, remote_main)` 均退出 `0`；`git ls-remote origin refs/heads/main` 读得 `9e22483bcd9ee74b3d92558fb7123bb9df6b9727`。
2. PR 本身字节不变：通过。`git diff --name-only` 两段均为同一 9 个文件；排除 `formal_lab/ledger.jsonl` 后 `git diff --raw --no-renames --no-abbrev -- . ':!formal_lab/ledger.jsonl'` 逐字节相等；`new_base..new_head` 台账差分新增 60 行、删除 0 行，新增行排序后与 `verified_base..verified_head` 新增行排序后逐字节相等；`patch-id` 分别为 `86e1fb79aaab946849556a00952c5101947956c3` 与 `186b699c3438c963a8c00deb55bb527b217fc012`。
3. 追平形式化改动边界：通过。`scripts`、`.github/workflows/formal-lab.yml`、`.github/workflows/formal-math.yml` 在 `verified_base..new_base` 无改动；`formal_math/` 在 `--diff-filter=MDRT` 下为空（仅新增 4 个 Lean 文件）；`formal_lab` 在 `verified_base..new_base` 的提交恰为 `332aad854eddfc4e79bf2f9fc4427e20de81840d`（#2724）、`a39ce54c533a148bcb4d9bf4053afd927cc5fbc3`（#2723）、`091ae68fa907c77d3bdc802e00765bd58bfc0bfb`（#2720）。
4. 台账合并正确性：通过。`new_head:formal_lab/ledger.jsonl` 共 691 行（`new_base` 631 行加 60 行），逐行合法 JSON，按 `name` 严格升序且无重名，`new_base` 全部 631 行原样出现且相对次序不变，其余 60 行与已验收新增行逐字节一致。
5. 新头检查通过：通过。`new_head` 上 `ci-ok`（ID `148744514366`）、`DevSkim`（ID `148742410320`）、`formal-lab`（ID `148742410140`）全部存在且均由 App `15368` 报 `completed/success`。
6. 人工确认路径：通过。`verified_base..new_base`（100 路径）与 `new_base..new_head`（9 路径）全部未命中仓内 `.agents/playbooks/shipping.md` 所列「实盘下单与资金」与「密钥与凭证」两类路径。

## 观察

- 核验结束时远端 `origin/main` 仍位于 `9e22483bcd9ee74b3d92558fb7123bb9df6b9727`，与 `new_base` 一致。
- `verified_base..new_base` 在 `formal_math/` 下新增的 4 个文件为：`formal_math/Chan/Proofs/BaseInstanceBasics.lean`、`formal_math/Chan/Proofs/SignalBasics.lean`、`formal_math/ChanTest/BaseInstanceWitnesses.lean`、`formal_math/ChanTest/SignalWitnesses.lean`。

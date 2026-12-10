# PR #2741 非作者重绑定核验报告

结论：重绑定核验 PASS+NOTES。六项阻断条件均未命中，原 `PASS+NOTES` 结论适用于 `new_head`。

- verifier：kimi-k3.1-pro，Mac 独立进程，非追平作者
- PR：https://github.com/Newchanlun/NewChanlun/pull/2741
- 本轮评论：https://github.com/Newchanlun/NewChanlun/pull/2741#issuecomment-7572760668
- 原验收：https://github.com/Newchanlun/NewChanlun/pull/2741#issuecomment-7572448608
- verified_head：`25821a7f31057af05658b9b25e12786717caf1c1`
- verified_base：`71b85f9ff3cfeaf26ff053a489f1ba4845c034c3`
- new_head：`cb04557d2b90f31fbae77be87ceda34666fb91a3`
- new_base：`8616ec120110454ca9bb262dd1404949776b53d8`
- base_branch：`main`
- 已验收 patch_id：`1d49347878e98dce9cd04d4176de8ce1e78ea0b4`
- 新头 patch_id：`94e587e3d81aa517ddccbecbb808fcccadbad9e8`

## 第 1 项：谱系

结果：通过，未命中阻断。

四对 `git merge-base --is-ancestor` 均退出 0：

1. `verified_base -> verified_head`
2. `verified_head -> new_head`
3. `new_base -> new_head`
4. `verified_base -> new_base`

`git ls-remote origin refs/heads/main` 退出 0，读到 `8616ec120110454ca9bb262dd1404949776b53d8`，与 `new_base` 相同。追加的 `new_base -> 当前 origin/main` 祖先检查退出 0。

## 第 2 项：PR 本身的字节

结果：通过，未命中阻断。

- 两组 `git diff --name-only` 均退出 0，输出逐字节相同，均为 9 条路径。
- 排除 `formal_lab/ledger.jsonl` 后，两组 `git diff --raw --no-renames --no-abbrev` 均退出 0，输出均为 1227 字节，SHA-256 均为 `8e7d7950ff55863195bd0d9e16eb11f39ec9043f4c10d7affc17f1e1ca599332`。
- 已验收台账差分新增 41 行、删除 0 行；新头台账差分新增 41 行、删除 0 行。
- 两段台账新增行分别按字节排序后完全相同。
- 两个 `git diff | git patch-id --stable` 管道的各段命令均退出 0。新 patch_id 的变化仅来自台账上下文，符合任务书预期。

## 第 3 项：追平引入的形式化改动

结果：通过，未命中阻断。

- `git diff --name-only <verified_base> <new_base> -- scripts .github/workflows/formal-lab.yml .github/workflows/formal-math.yml` 退出 0，输出为空。
- `git diff --name-only --diff-filter=MDRT <verified_base> <new_base> -- formal_math` 退出 0，输出为空，只允许新增的约束成立。
- `git log --format=%H <verified_base>..<new_base> -- formal_lab` 退出 0，恰列出 `40c5bb24a196d9af407740481f090f3783362a25` 与 `1dc6713610aad0afd611dc88a90defd18c2372b2`，分别对应 #2740 与 #2728。

## 第 4 项：台账合并

结果：通过，未命中阻断。

`git show <new_head>:formal_lab/ledger.jsonl` 退出 0。脚本逐行核对得到：

- 新基线 841 行，新头 882 行，满足 `841 + 41 = 882`。
- 882 行均为合法 JSON，均含字符串 `name` 字段。
- `name` 严格升序，无重名。
- 新基线的 841 行全部原样出现，相对次序不变。
- 其余 41 行与已验收版本新增的 41 行逐项相同。

## 第 5 项：新头检查

结果：通过，未命中阻断。

`gh api --paginate repos/Newchanlun/NewChanlun/commits/cb04557d2b90f31fbae77be87ceda34666fb91a3/check-runs?per_page=100` 退出 0。最终核对结果：

- `ci-ok`：check-run ID `148839076323`，App `15368`，`completed/success`。
- `DevSkim`：check-run ID `148837500910`，App `15368`，`completed/success`。
- `formal-lab`：check-run ID `148837501408`，App `15368`，`completed/success`。

`formal-lab` 初次读取为 `in_progress`，持续等待后取得最终成功结果。该检查在新头上重新构建研究库并执行入库检查，因此研究库与合并后的台账在新主线上成立。

## 第 6 项：人工确认路径

结果：通过，未命中阻断。

按 `.agents/playbooks/shipping.md` 的两类正则，对 `git diff --raw -z --no-renames --no-abbrev` 枚举的全部路径检查：

- `verified_base..new_base`：31 条真实改动路径。
- `new_base..new_head`：9 条真实改动路径。
- 「实盘下单与资金」命中 0 条。
- 「密钥与凭证」命中 0 条。

## 证据文件

- `verify.py`：谱系、差异、台账与高风险路径核对脚本。
- `verify.log`：上述命令、退出码和判定日志。
- `summary.json`：机器可读汇总。
- `verify_checks.py`：新头三项 check-run 核对脚本。
- `check-runs-final.json`、`checks-summary.json`、`checks-verify.log`：最终检查证据。
- `names-*.txt`、`raw-*.txt`、`ledger-diff-*.patch`、`ledger-added-*-sorted.jsonl`：逐字节比较输入。
- `ledger-new-base.jsonl`、`ledger-new-head.jsonl`：台账快照。

本轮未运行 Lean 依赖安装或本地构建，依任务书以新头上的 `formal-lab` 检查作为研究库在新主线上构建与入库的证据。

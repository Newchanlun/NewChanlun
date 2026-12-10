重绑定核验：PASS+NOTES

verifier：kimi-k3.1-pro，Mac 独立进程，非追平作者
head_sha：`cb04557d2b90f31fbae77be87ceda34666fb91a3`
base_sha：`8616ec120110454ca9bb262dd1404949776b53d8`
base_branch：`main`
patch_id：`94e587e3d81aa517ddccbecbb808fcccadbad9e8`（`new_base..new_head`；已验收值 `1d49347878e98dce9cd04d4176de8ce1e78ea0b4`）
verified_head -> new_head：`25821a7f31057af05658b9b25e12786717caf1c1 -> cb04557d2b90f31fbae77be87ceda34666fb91a3`
verified_base -> new_base：`71b85f9ff3cfeaf26ff053a489f1ba4845c034c3 -> 8616ec120110454ca9bb262dd1404949776b53d8`

PR 改动除台账上下文外与已验收版本逐字节相同，台账按条目名合并正确，研究库在新主线上通过，原 `PASS+NOTES`（https://github.com/Newchanlun/NewChanlun/pull/2741#issuecomment-7572448608 ）据此适用于 `new_head`。

1. 谱系：通过。四对指定 `git merge-base --is-ancestor` 均退出 0；`git ls-remote origin refs/heads/main` 退出 0，读到 `8616ec120110454ca9bb262dd1404949776b53d8`，追加的 `new_base` 到当前主干祖先检查退出 0。
2. PR 本身的字节：通过。两组 `git diff --name-only` 均退出 0 且输出相同；两组排除台账的 `git diff --raw --no-renames --no-abbrev` 均退出 0，输出逐字节相同，SHA-256 均为 `8e7d7950ff55863195bd0d9e16eb11f39ec9043f4c10d7affc17f1e1ca599332`；台账差分命令均退出 0，新头新增 41 行、删除 0 行，新增行排序后与已验收版本逐字节相同。
3. 追平形式化改动：通过。指定 `scripts` 与两个工作流的 `git diff --name-only` 退出 0 且为空；`formal_math` 的 `--diff-filter=MDRT` 检查退出 0 且为空；`git log --format=%H <verified_base>..<new_base> -- formal_lab` 退出 0，恰列出 #2740 的 `40c5bb24a196d9af407740481f090f3783362a25` 与 #2728 的 `1dc6713610aad0afd611dc88a90defd18c2372b2`。
4. 台账合并：通过。`git show <new_head>:formal_lab/ledger.jsonl` 退出 0；新头 882 行等于新基线 841 行加 41 行，每行均为合法 JSON，`name` 严格升序且无重名，新基线全部行原样保序出现，其余 41 行恰为已验收新增行。
5. 新头检查：通过。`gh api --paginate repos/Newchanlun/NewChanlun/commits/cb04557d2b90f31fbae77be87ceda34666fb91a3/check-runs?per_page=100` 退出 0；`ci-ok` ID `148839076323`、`DevSkim` ID `148837500910`、`formal-lab` ID `148837501408` 均由 App `15368` 报告 `completed/success`。
6. 人工确认路径：通过。两个区间的 `git diff --raw -z --no-renames --no-abbrev` 均退出 0，分别枚举 31 条与 9 条真实改动路径，按 `.agents/playbooks/shipping.md` 两类正则核对，「实盘下单与资金」及「密钥与凭证」均命中 0 条。

观察

- 新 patch_id 与已验收值不同，原因是台账上下文行变化；排除台账后的原始差异逐字节相同，符合任务书预期。
- 核验时 `origin/main` 仍等于 `new_base`，主干未在其后前进。
- `formal-lab` 初次读取为 `in_progress`，等待后取得成功结果，未超过 60 分钟。
- 原验收的 NOTES 保留；本轮没有新增阻断发现。

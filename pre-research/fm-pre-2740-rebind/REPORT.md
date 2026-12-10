# PR #2740 追平主干后非作者重绑定核验报告

重绑定核验：PASS

- 仓库：`Newchanlun/NewChanlun`
- PR：https://github.com/Newchanlun/NewChanlun/pull/2740
- 本轮核验评论：https://github.com/Newchanlun/NewChanlun/pull/2740#issuecomment-7571958965
- 原独立验收记录：https://github.com/Newchanlun/NewChanlun/pull/2740#issuecomment-7571668799
- verifier：`gemini-4-neon / medium，Mac 独立进程，非追平作者`
- head_sha：`d571fc969c894a7ecd01ce6763909cf991d48a99`
- base_sha：`e02dc5471b0c007ff81702f443f86fb82cfa2491`
- base_branch：`main`
- patch_id：`413a58f1764d838837c11c73382620733235eb86`
- verified_head -> new_head：`60e2dfa8f8f14c85a213a10c1d3ae33e28334ec0 -> d571fc969c894a7ecd01ce6763909cf991d48a99`
- verified_base -> new_base：`be33c71054fd4473c18ef4f9968ebc760bcebbd5 -> e02dc5471b0c007ff81702f443f86fb82cfa2491`

## 结论摘要

PR 改动与已验收版本逐字节相同，新工具在新主线上自测与入库检查通过，六项封闭阻断清单全部未命中，原 `PASS+NOTES`（https://github.com/Newchanlun/NewChanlun/pull/2740#issuecomment-7571668799 ）据此适用于 `new_head`。

## 六项阻断清单逐项核验结果

1. **谱系**：通过。
   - `git merge-base --is-ancestor be33c71054fd4473c18ef4f9968ebc760bcebbd5 60e2dfa8f8f14c85a213a10c1d3ae33e28334ec0` 退出 0。
   - `git merge-base --is-ancestor 60e2dfa8f8f14c85a213a10c1d3ae33e28334ec0 d571fc969c894a7ecd01ce6763909cf991d48a99` 退出 0。
   - `git merge-base --is-ancestor e02dc5471b0c007ff81702f443f86fb82cfa2491 d571fc969c894a7ecd01ce6763909cf991d48a99` 退出 0。
   - `git merge-base --is-ancestor be33c71054fd4473c18ef4f9968ebc760bcebbd5 e02dc5471b0c007ff81702f443f86fb82cfa2491` 退出 0。
   - 核验时 `git ls-remote origin refs/heads/main` 为 `e02dc5471b0c007ff81702f443f86fb82cfa2491`，与 `new_base` 一致且满足祖先关系。
2. **PR 本身字节恒等**：通过。
   - `git diff --raw --no-renames --no-abbrev` 在 `new_base..new_head` 与 `verified_base..verified_head` 逐字节一致，仅涉及 4 个文件：`formal_lab/README.md`、`formal_lab/tools/Audit.lean`、`formal_lab/tools/lab.py`、`formal_lab/tools/selftest/impact_indirect.lean.txt`。
   - `git diff <new_base> <new_head> | git patch-id --stable` 输出 `413a58f1764d838837c11c73382620733235eb86`，与原验收一致。
3. **追平改动范围**：通过。
   - `verified_base..new_base` 对 `formal_math`、`scripts`、`.github/workflows/formal-lab.yml`、`.github/workflows/formal-math.yml` 差分为空。
   - `git log --format=%H <verified_base>..<new_base> -- formal_lab` 仅返回 `1dc6713610aad0afd611dc88a90defd18c2372b2`（#2728）。
   - `verified_base..new_base` 对 `formal_lab/tools` 与 `formal_lab/README.md` 差分为空。
4. **台账**：通过。
   - `git diff <new_base> <new_head> -- formal_lab/ledger.jsonl` 为空。
5. **新头检查**：通过。
   - 在 `new_head`（`d571fc969c894a7ecd01ce6763909cf991d48a99`）上三项 check-run 均存在，且均由 GitHub Actions App `15368` 报 `completed/success`：
     - `ci-ok`：check-run ID `148820115401`（`2026-12-10T01:30:59Z` 至 `01:31:02Z`）
     - `DevSkim`：check-run ID `148818422098`（`2026-12-10T01:27:28Z` 至 `01:28:10Z`）
     - `formal-lab`：check-run ID `148818422213`（`2026-12-10T01:27:28Z` 至 `01:39:56Z`）
6. **人工确认路径**：通过。
   - `verified_base..new_base` 与 `new_base..new_head` 合并共 20 个唯一路径，对照 `new_base:.agents/playbooks/shipping.md` 列出的「实盘下单与资金」与「密钥与凭证」两类路径规则均零命中。

## 观察

- 核验结束时远端 `origin/main` 仍为 `e02dc5471b0c007ff81702f443f86fb82cfa2491`，主干未进一步前进。
- `verified_base..new_base` 仅包含 2 个主干提交：`1dc6713610aad0afd611dc88a90defd18c2372b2`（#2728）与 `e02dc5471b0c007ff81702f443f86fb82cfa2491`（#2737），均与本 PR 的 4 个改动文件无交集。
- `formal-lab`（`148818422213`）顺利完成，证明新工具在含 #2728 新增台账的新主线上自测与入库检查通过。

## 留存文件

- 核对脚本：`verify_rebind.sh`
- git 核对日志：`verify_git.log`
- check-runs 原始快照：`check_runs.json`
- PR 评论正文：`pr_comment.md`
- 本报告：`REPORT.md`

# PR #2684 重绑定核验报告

重绑定核验：PASS

- PR：https://github.com/Newchanlun/NewChanlun/pull/2684
- 评论链接：https://github.com/Newchanlun/NewChanlun/pull/2684#issuecomment-7531877984
- 原验收评论：https://github.com/Newchanlun/NewChanlun/pull/2684#issuecomment-7531686351
- verifier：`gemini-4-neon / medium，Mac 独立进程，非作者`
- head_sha：`0300a6fcde1afbb20507b554820d4d2418264089`
- base_sha：`63598a946fa7ece940ca57d92cb6bf16bc9fa26e`
- base_branch：`main`
- patch_id：`13cf71fc7309d4925c15a0f41141127cdbbc35d3`
- verified_head -> new_head：`95e822985f24bf5969ac9bde5919f8d8dc4ace3b -> 0300a6fcde1afbb20507b554820d4d2418264089`
- verified_base -> new_base：`85116cdac6f24c2e9e1516e1834097f9758e5dbf -> 63598a946fa7ece940ca57d92cb6bf16bc9fa26e`

## 阻断清单逐项核验结果

1. 谱系：PASS
   - `git merge-base --is-ancestor 85116cdac6f24c2e9e1516e1834097f9758e5dbf 95e822985f24bf5969ac9bde5919f8d8dc4ace3b`：exit 0
   - `git merge-base --is-ancestor 95e822985f24bf5969ac9bde5919f8d8dc4ace3b 0300a6fcde1afbb20507b554820d4d2418264089`：exit 0
   - `git merge-base --is-ancestor 63598a946fa7ece940ca57d92cb6bf16bc9fa26e 0300a6fcde1afbb20507b554820d4d2418264089`：exit 0
   - `git merge-base --is-ancestor 85116cdac6f24c2e9e1516e1834097f9758e5dbf 63598a946fa7ece940ca57d92cb6bf16bc9fa26e`：exit 0
   - `git ls-remote origin refs/heads/main`：exit 0，返回 `63598a946fa7ece940ca57d92cb6bf16bc9fa26e`（CI 完成后复核仍一致）
2. 最终树差分：PASS
   - `git diff --raw --no-renames --no-abbrev 63598a946fa7ece940ca57d92cb6bf16bc9fa26e 0300a6fcde1afbb20507b554820d4d2418264089` 与 `85116cdac6f24c2e9e1516e1834097f9758e5dbf 95e822985f24bf5969ac9bde5919f8d8dc4ace3b` 均输出：
     `:100644 100644 98122435e2fd91d08758269c1ef400e827bca645 99eaff823bf442d89a7b41553e2471f69b324b9e M	.agents/playbooks/shipping.md`
   - `cmp -s raw_new.txt raw_old.txt`：exit 0
   - `git diff 63598a946fa7ece940ca57d92cb6bf16bc9fa26e 0300a6fcde1afbb20507b554820d4d2418264089 | git patch-id --stable`：exit 0，输出 `13cf71fc7309d4925c15a0f41141127cdbbc35d3`
3. 追平碰了本 PR 的文件：PASS
   - `git --no-pager diff --name-only 85116cdac6f24c2e9e1516e1834097f9758e5dbf 63598a946fa7ece940ca57d92cb6bf16bc9fa26e`：exit 0，涉及 7 个文件：
     - `.github/scripts/s-session-test-weights.tsv`
     - `.github/scripts/test-feature-delta.sh`
     - `.github/scripts/test-shard.py`
     - `.github/scripts/test_native_prebuilt_bin.py`
     - `.github/scripts/test_test_shard.py`
     - `.github/workflows/ci.yml`
     - `rust/src/bin/s_session_v3/state.rs`
   - `grep -Fx ".agents/playbooks/shipping.md"`：exit 1（未命中）
4. 新头检查：PASS
   - `gh api repos/Newchanlun/NewChanlun/commits/0300a6fcde1afbb20507b554820d4d2418264089/check-runs --paginate`：exit 0
   - `ci-ok`：ID `147829790131`，`app.id` `15368`，`completed` / `success`（`2026-12-08T21:29:03Z`）
   - `DevSkim`：ID `147827224176`，`app.id` `15368`，`completed` / `success`（`2026-12-08T21:25:58Z`）

## 观察

- `new_head`（`0300a6fcde1afbb20507b554820d4d2418264089`）为干净的双亲合并提交（父母 `95e82298` 与 `63598a94`），未引入额外改动。
- 核验全程在 OrbStack Linux 无 blob 克隆 `/var/tmp/fm-pre-2661-rebind-2684/repo` 中完成，未触碰共享主检出 `/Users/silencehan/Projects/NewChanlun`，收尾已清理临时克隆目录。

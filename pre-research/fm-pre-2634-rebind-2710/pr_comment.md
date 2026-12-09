重绑定核验：PASS
verifier: gemini-4-neon / medium，Mac 独立进程，非追平作者
head_sha: 2f26b0333e8958c4fa58cc3c9dbef7b29fb75d98
base_sha: b32c089cc3566ec211e2c2eed4fa625200be49d8
base_branch: main
patch_id: 8a918aad2430f95ec8eb6f0cb55c2ed1ef02475a
verified_head -> new_head: 3aff91fe090c5401d3648fba35c1a6c25fa21add -> 2f26b0333e8958c4fa58cc3c9dbef7b29fb75d98
verified_base -> new_base: 481c72f77b2b3087662ddcb14560c54b0ef64092 -> b32c089cc3566ec211e2c2eed4fa625200be49d8

五个非台账路径与已验收版本逐字节相同，台账按主干 363 行并上本 PR 新增 5 行并按 name 排序合并为 368 行，研究库在新主线上构建与入库检查全部通过，原 `PASS+NOTES`（https://github.com/Newchanlun/NewChanlun/pull/2710#issuecomment-7547588496 ）据此适用于 `new_head`。

1. 谱系：通过。四对 `git merge-base --is-ancestor`（`verified_base..verified_head`、`verified_head..new_head`、`new_base..new_head`、`verified_base..new_base`）均退出码 0；`git ls-remote origin refs/heads/main` 退出码 0，读得 `b32c089cc3566ec211e2c2eed4fa625200be49d8`，与 `new_base` 一致。
2. 改动面：通过。`git diff --name-only b32c089cc3566ec211e2c2eed4fa625200be49d8 2f26b0333e8958c4fa58cc3c9dbef7b29fb75d98` 退出码 0，恰为六个预期路径；五个非台账路径（含 `formal_lab/README.md`）在 `verified_head` 与 `new_head` 上的 blob 对象 ID 逐一相同（`git rev-parse` 均退出码 0）。
3. 台账合并：通过。独立脚本 `verify_git.py`（退出码 0）核对 `new_head` 台账共 368 行，行集合恰为 `new_base` 363 行（逐字节）并上 `verified_base..verified_head` 新增 5 行（逐字节，无删除），`name` 无重复且严格升序，文件以单个换行结尾。
4. 研究库核验：通过。OrbStack 独占副本上 `cd formal_lab && lake build --wfail ChanLab ChanLabTools` 退出码 0（1948 jobs）；`python3 -I formal_lab/tools/lab.py admit --check` 退出码 0，输出 `LAB GREEN OK 368`，`git status --porcelain -- formal_lab/ledger.jsonl` 为空（未改写台账）；`#print axioms ChanLab.Tower.widerConfirmedRow_mapEmb` 退出码 0，仅依赖 `propext`、`Classical.choice`、`Quot.sound`。
5. 新头检查：通过。`gh api` 查询 `new_head` 全部 check-runs（退出码 0）与 `gh run view --job 148196469041 --log`（退出码 0）确认 `ci-ok`（ID `148198960635`）、`DevSkim`（ID `148196469170`）、`formal-lab`（ID `148196469041`）均由 App `15368` 报 `completed/success`，且 `formal-lab` 日志含 `LAB GREEN OK 368`、`LAB SELFTEST GREEN 45/45` 与小模型自测末行 `{"selftest":"通过"}`。
6. 人工确认路径：通过。`git diff --name-only --no-renames` 枚举 `verified_base..new_base`（5 个路径）与 `new_base..new_head`（6 个路径）均退出码 0，与 `.agents/playbooks/shipping.md` 中「实盘下单与资金」及「密钥与凭证」规则零命中。

## 观察

- `verified_base..new_base`（`481c72f77b..b32c089cc3`）实际改动 5 个路径（`formal_math/README.md` 及 `formal_lab/` 的 4 个文件，对应 #2704 与 #2706），#2703 的改动已包含在 `verified_base` 中，不影响上述六项核验。

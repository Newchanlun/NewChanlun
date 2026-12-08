独立验收：BLOCK

verifier: gpt-6.2-astra（xhigh）  
head_sha: `4775b43c6a3d959a37edfd8227a5abe0145fecbb`  
base_sha: `6077b25898ea3c35859929537bc75219837f418e`  
base_branch: `main`  
patch_id: `1bc3c554473fd30e2d1b590eb02875fb0e570fcd`

1. 通过。冻结提交间的 `git diff --name-only` 和 `git diff | git patch-id --stable` 均退出 0，差分仅含 `formal_lab/README.md`、`formal_lab/tools/lab.py`。
2. 通过。`lab.py admit --check`、`lab.py selftest`、`sm.py selftest` 均以 `python3 -I` 运行，均退出 0，末行依次为 `LAB GREEN OK 69`、`LAB SELFTEST GREEN 29/29`、`{"selftest":"通过"}`；检查前后台账的 45,659 字节完全相同。
3. 通过。分别从 head 和 base 建立仅追加 `formal_math/HISTORY.md` 的本地提交，`admit --check` 在 head 一侧报 `LAB GREEN OK 69`（退出 0），在 base 一侧报 69 条 `LEDGER_COMPUTED … base_commit`（退出 1）；两侧均未改写台账。
4. 通过。分别把同一行的基线置零、换成已存在的非祖先提交、仅翻转 `pure`、删除基线字段，四次 `admit --check` 均报该条目 `LEDGER_COMPUTED`（均退出 1）。非祖先提交 `0635f170` 已用 `git merge-base --is-ancestor` 确认（退出 1）。
5. 通过。把 `TwoPlusTwo` 的陈述从 `2 + 2 = 4` 改成 `2 + 2 = 5` 后，`lab.py admit` 退出 0。仅该行的摘要和基线变化，基线从 `37cb70ab` 更新为最近改变 `formal_math/` 的 `ce46b9db`；其余 68 行的全部字段不变。
6. **阻断，仅历史要求一句。** [README 第 48 行](https://github.com/Newchanlun/NewChanlun/blob/4775b43c6a3d959a37edfd8227a5abe0145fecbb/formal_lab/README.md#L48) 写「检出须带完整提交历史……浅克隆不行」。同一冻结 head 在 Git 确认为浅历史、但仍能追到台账基线时，`admit --check` 仍报 `LAB GREEN OK 69`（退出 0）；把边界收至 HEAD，才报 69 条基线错误（退出 1）。首次入库的 `admit` 与自定义词汇表的 `sm.py table` 均退出 0，行为与其余文档相符。

**第 6 项复现。** 在冻结 head 的完整历史独立克隆中加载工具链。以下只限制子进程看见的 Git 历史，不改克隆的提交或配置。以台账现值为边界时，`git rev-list --parents -1` 只返回该提交本身，在此进程内已无法继续追到其父提交。

```sh
(
  export GIT_SHALLOW_FILE="$(mktemp)"
  trap 'rm -f "$GIT_SHALLOW_FILE"' EXIT
  printf '%s\n' 37cb70ab3d02c490e6c244e5d694de530c5bad6b > "$GIT_SHALLOW_FILE"
  git rev-parse --is-shallow-repository
  git rev-list --parents -1 37cb70ab3d02c490e6c244e5d694de530c5bad6b
  python3 -I formal_lab/tools/lab.py admit --check
  git rev-parse HEAD > "$GIT_SHALLOW_FILE"
  python3 -I formal_lab/tools/lab.py admit --check
)
```

建议只改文案：「建议检出完整提交历史（可用无 blob 的部分克隆）。若浅历史截断了从 HEAD 到任一台账基线的祖先链，检查会报错。」无需修改准入逻辑。

**观察。** 自定义词汇表用同一个常量列验证了 `backed_by`：填存在但与列无关的 `Nat.add_comm` 得 `true`，填不存在的声明得 `false`。原登记的主线前进缺陷已修复。

## 验收记录

[已发布的 PR 评论](https://github.com/Newchanlun/NewChanlun/pull/2641#issuecomment-7506447488)　[原缺陷登记](https://github.com/Newchanlun/NewChanlun/issues/2633#issuecomment-7506032664)

开工时 PR 指向上述 head。独立全历史稀疏克隆使用 `--filter=blob:none --no-checkout`，稀疏路径为 `formal_math formal_lab scripts`；默认 `git rev-parse --is-shallow-repository` 为 `false`。浅边界仅对子进程生效。使用 Orb 原生文件系统上的一份独占依赖，加载 `scripts/fm_env.sh` 后运行 Lean 4.36.0，`LEAN_NUM_THREADS=4`，构建串行。托管 CI 与七步闸门不在本次验收范围内。

第 3 项的精确单行夹具：从 head 派生 `ee1cbbf0471611affa4c9aab341a190d8d95f72a`，从 base 派生 `3e8e0496eb43969c173dc11603290171561aee0c`。两者的 `git diff --numstat HEAD^ HEAD` 均为 `1 0 formal_math/HISTORY.md`。详见 [单行推进日志](logs/03-single-line.log)、[修前 69 条报错](logs/03-one-base.log)及[修后绿行](logs/03-one-head.log)。这些本地提交没有推送。

复核第 6 项，见[保留台账祖先的浅边界](logs/06-history-enough.log)、[截断祖先的结果](logs/06-history-short.log)与[词汇表实际表头](logs/table-header.json)。其余命令、退出码、逐行比对与摘要差值见[运行记录](checks.log)；[独立夹具](验收.py)可复查构造细节。

## 开工磁盘余量

宿主运行 `df -h`：

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    60Gi    21%    459k  633M    0%   /
devfs                208Ki   208Ki     0Bi   100%     720     0  100%   /dev
/dev/disk3s6         926Gi    11Gi    60Gi    15%      11  633M    0%   /System/Volumes/VM
/dev/disk3s2         926Gi    15Gi    60Gi    21%    1.8k  633M    0%   /System/Volumes/Preboot
/dev/disk3s4         926Gi   932Mi    60Gi     2%     506  633M    0%   /System/Volumes/Update
/dev/disk1s2         500Mi   6.0Mi   483Mi     2%       1  4.9M    0%   /System/Volumes/xarts
/dev/disk1s1         500Mi   5.6Mi   483Mi     2%      38  4.9M    0%   /System/Volumes/iSCPreboot
/dev/disk1s3         500Mi   596Ki   483Mi     1%      60  4.9M    0%   /System/Volumes/Hardware
/dev/disk3s5         926Gi   821Gi    60Gi    94%     16M  633M    2%   /System/Volumes/Data
map auto_home          0Bi     0Bi     0Bi   100%       0     0     -   /System/Volumes/Data/home
/dev/disk7s1         931Gi   912Gi    19Gi    98%     12M  199M    6%   /Volumes/AgentStorage
/dev/disk2s1         5.0Gi   2.4Gi   2.6Gi    48%      64   28M    0%   /System/Volumes/Update/SFR/mnt1
/dev/disk5s1         520Mi   421Mi    96Mi    82%    2.0k  982k    0%   /Volumes/DuoPlus 1.0.25-arm64
/dev/disk3s1         926Gi    15Gi    60Gi    21%    459k  633M    0%   /System/Volumes/Update/mnt1
OrbStack:/OrbStack   114Gi    57Gi    57Gi    50%       0     0     -   /Users/silencehan/OrbStack
```

独立克隆创建前在 Orb 的 `/var/tmp` 运行 `df -h .`：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       115G   57G   58G  50% /
```


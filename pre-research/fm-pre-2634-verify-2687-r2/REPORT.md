# PR #2687 第二轮独立验收报告

- 结论：`独立验收：BLOCK`
- verifier：`gemini-4-neon / high，Mac 独立进程，非返修作者，与返修作者不同家族`
- 仓库：`Newchanlun/NewChanlun`
- PR：https://github.com/Newchanlun/NewChanlun/pull/2687
- 本轮评论：https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7534571348
- 第一轮评论：https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7533768138
- 第一轮 head：`31054bfa06205363ff2f7d9f4ce2d596ac1639a3`
- 第一轮 base：`325822d1db1b5ade6a91a78a498bcf6a606b3195`
- 返修提交：`2e2aa3d70873808439e00b0426b9a399e5fb358b`
- 本轮 head_sha：`063091e838244ba39d8f37ad88269a1b0d284860`
- 本轮 base_sha：`5c92e4ff4b39b0778f2afef6ddf7595388520719`
- base_branch：`main`
- patch_id：`c01a41246a61dbd59f6db898ba534ef686c7275d`（自算与任务书完全一致）

## 环境与磁盘快照

### macOS `df -h`

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    57Gi    22%    459k  601M    0%   /
/dev/disk3s5         926Gi   824Gi    57Gi    94%     16M  601M    0%   /System/Volumes/Data
/dev/disk7s1         931Gi   908Gi    23Gi    98%     13M  240M    5%   /Volumes/AgentStorage
OrbStack:/OrbStack   112Gi    58Gi    54Gi    52%       0     0     -   /Users/silencehan/OrbStack
```

### OrbStack Linux `df -h`

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       113G   58G   55G  52% /
mac             932G  909G   23G  98% /mnt/mac
```

- 独立克隆位置：OrbStack `/var/tmp/fm-pre-2634-verify-2687-r2/repo`（无 blob 稀疏克隆，仅检出 `formal_math formal_lab scripts`），并在 `/var/tmp/fm-pre-2634-verify-2687-r2/wt-31054bfa06` 与 `/var/tmp/fm-pre-2634-verify-2687-r2/wt-new-base` 开独立稀疏工作树。
- 依赖副本：从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`（7.3G）单次 `cp -a` 到 OrbStack 原生文件系统 `/var/tmp/fm-pre-2634-verify-2687-r2/packages`，三个工作树串行共用此独占副本，全程未触碰金源、未重编 Mathlib、未修改共享主检出 `/Users/silencehan/Projects/NewChanlun`。
- 工具链：经 `scripts/fm_env.sh` 解析为 `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` 与 `Lake version 5.0.0-src+611c117`，全程 `LEAN_NUM_THREADS=4` 且串行构建。

## 六项阻断清单逐项核验

### 第 1 项：返修越界（通过）

- 命令：`git --no-pager diff --name-only 31054bfa06205363ff2f7d9f4ce2d596ac1639a3 2e2aa3d70873808439e00b0426b9a399e5fb358b`，退出 0。
- 输出仅包含 5 个允许路径：`formal_lab/ChanLabTools/SmallModel.lean`、`formal_lab/README.md`、`formal_lab/tools/sm.py`、`formal_lab/tools/sm_mine.py`、`formal_lab/tools/smallmodel/tower.json`。
- 脚本 `scripts/check_item1_2.py` 退出 0，逐项逐行校验 `tower.json` 全部 24 项，确认仅每项末尾增加 `,"memo":true`，其余字段与字节无任何变化。

### 第 2 项：追平带进了别的东西（通过）

- 命令：`git --no-pager diff --name-only 325822d1db1b5ade6a91a78a498bcf6a606b3195 5c92e4ff4b39b0778f2afef6ddf7595388520719`，退出 0。
- 输出共 6 个路径，全部位于 `.github/`（`.github/scripts/*` 与 `.github/workflows/ci.yml`），不含 `formal_lab/`、`formal_math/` 或 `scripts/`。
- 命令：`diff -u <(git diff 31054bfa06205363ff2f7d9f4ce2d596ac1639a3 063091e838244ba39d8f37ad88269a1b0d284860 -- formal_lab formal_math) <(git diff 31054bfa06205363ff2f7d9f4ce2d596ac1639a3 2e2aa3d70873808439e00b0426b9a399e5fb358b -- formal_lab formal_math)`，退出 0，逐字节相同。

### 第 3 项：BLOCK 没修好（命中，BLOCK）

1. 第一轮三个属性与 `tower.json` 的 `NoCapHasW5+0` 无 `memo` 副本（`scripts/run_item3.py`，日志 `logs/item3.log`，退出 0）：
   - `ShadowNext+0` vs `DirectNext+0`：6 段 `0 / 3618` 差异，7 段 `0 / 53172` 差异。
   - `NoCapHasW5+0`（`memo: true`）vs `NoCapHasW5NoMemo+0`（去掉 `memo`）：6 段 `0 / 7236` 差异，7 段 `0 / 79758` 差异。
   - 未标 `memo` 的 `let` 与 `match` 重绑定 `i`：6 段均 `0 / 3618` 差异。
2. 新构造的标 `memo: true` 绑定绕过（`scripts/run_item3.py` 与 `scripts/item3_cli_repro.sh`，日志 `logs/item3.log`、`logs/item3_cli_repro.log`，均退出 0）：
   - `sm_mine.py:10` 定义 `MEMO_BINDER = re.compile(r"\b(?:fun|let|match|have|show|forall|exists|do)\b|=>|λ|∀|∃|←")`。
   - 绕过 A（纯核心语法依赖函数箭头 `(i : Fin 2) → ...`）：不命中 `MEMO_BINDER`。经官方 CLI `sm.py mine --len 7..7 --local bypass_fin_pi.json --import ChanLab.Proved.Tower.RowInvariance` 正常退出 0，`BypassFinPiPlain+0` 在全部 53172 个 7 段合法对象上恒为假（`always.json` 记 `!BypassFinPiPlain+0`），而标 `memo: true` 的同一命题 `BypassFinPiMemo+0` 错判 **4392 / 53172** 处（6 段同表共享错 **284 / 3618** 处）。首例 7 段见证 `key = [0,1,0,1,0,3,2,3]`、`i = 1`：直接 `lake env lean` `#eval` 得 `i = 0` 窗口为 `false`、`i = 1` 窗口为 `true`，原全称命题真值为 `false`，而对象表 `BypassFinPiMemo+0` 输出 `true`。
   - 绕过 B（`letI i : Nat := i + 1; ...`）：`\blet\b` 漏掉 `letI`，且 `sm.py` 生成代码本身即把 `letI` 置于作用域内。经官方 CLI `sm.py mine --len 7..7 --local bypass_leti.json --import ChanLab.Proved.Tower.RowInvariance` 正常退出 0，两列错 **9604 / 53172** 处（6 段同表共享错 **708 / 3618** 处）。首例 7 段见证 `key = [0,1,0,1,0,3,2,3]`、`i = 0`：直接 `#eval` 得 `true`，对象表 `BypassLetIMemo+0` 输出 `false`。
   - 绕过 C（`letI xs := xs.drop 1; ...`）：重绑定 `xs` 同样逃过 `MEMO_BINDER`，7 段错 **9604 / 53172** 处，6 段错 **708 / 3618** 处。

### 第 4 项：缓存键的依据不成立（通过）

- `formal_lab/ChanLabTools/SmallModel.lean:214-238`：`denseSliceCode key i w` 读取 `key[i..i+w]` 共 `w + 1` 个自然数，用任意精度 `Nat` 位掩码 `used` 计算每个价位的稠密排名 `rank ∈ {0, ..., w}`。`sm.py:890` 强制 `w ≤ 14`，故 `rank ≤ 14 < 16 = 2^4`，按 `code := (code <<< 4) ||| rank` 打包为 16 进制位串。`sm.py:896,925-931` 为每个不同 `(expr, w)` 分配独立缓存 `smShared{idx}Cache` 且在调用前以 `if i + w ≤ n` 护住，因此在固定 `w` 的同一缓存内，稠密序型到 `code` 严格单射，无碰撞、无越界、无溢出。
- `formal_math/Chan/Proofs/CanonicalTowerExistence.lean:542-546`：`CanonicalTower.prices` 给第 `k` 段赋予 `source = ⟨k, k+1, _⟩`，`dir = if a < b then .up else .down`，`range = ⟨min a b, max a b⟩`，`entry = a`，`exit = b`。
- 当两条折线在同一位置 `i` 具有相同的 `denseSliceCode key i w` 时，两段切片 `((xs₁.drop i).take w)` 与 `((xs₂.drop i).take w)` 具有相同的长度 `w`、逐段相同的 `source = ⟨i+t, i+t+1⟩` 及相同的稠密序型 `r = [r₀, ..., r_w]`。以 `r` 与 `source = ⟨i+t, i+t+1⟩` 构造公共段列 `baseSegs`，将 `r` 中去重排名 `0..m-1` 分别映射到两窗口排序去重价位并在线性尾部以 `+1` 延拓，即得两条 `Nat → Nat` 严格保序嵌入 `f₁, f₂ : OrderEmb Nat Nat`，且 `Seg.mapEmb` 保持 `source` 不变，从而 `(xs₁.drop i).take w = baseSegs.map (Seg.mapEmb f₁)`、`(xs₂.drop i).take w = baseSegs.map (Seg.mapEmb f₂)`。
- 由 `formal_lab/ChanLab/Proved/Tower/RowInvariance.lean` 已证定理 `walkRow_carry_default_mapEmb`、`walkRow_nocap_mapEmb`、`walkRow_sameLevel_zero_mapEmb` 及 `confirmedRow_*_mapEmb`，三条规则在 `walkRow` 与 `confirmedRow` 上的整列结果均相等，`.head?` 必然相同。主控的数学依据成立。

### 第 5 项：取值与自测（通过）

- `cd formal_lab && lake build --wfail ChanLab ChanLabTools`（日志 `logs/build_new_head.log`）：退出 0，`Build completed successfully (1934 jobs).`。
- `python3 -I formal_lab/tools/lab.py admit --check`（日志 `logs/admit_check.log`）：退出 0，输出 `LAB GREEN OK 283`。
- 7 段 `tower.json` `objects.tsv` 逐字节对拍（日志 `logs/item5_mine_new.log`、`logs/item5_mine_old.log`）：`new_head` 与 `31054bfa06` 均退出 0，`cmp` 退出 0，文件大小 1270294 字节，SHA-256 均为 `84d83e64bd7ca3369c6d8261eff43fb389f4fe8ae918b69a285572b19283d2f9`。
- `python3 -I formal_lab/tools/sm.py selftest`（日志 `logs/item5_selftest.log`）：退出 0，耗时 2 分 25 秒，末行 `{"selftest":"通过"}`。

### 第 6 项：默认行为变了（通过）

- `scripts/item6_default_behavior.sh`（日志 `logs/item6_default_behavior.log`）：退出 0。
- `new_head` 与 `new_base` 运行 `sm.py mine --len 3..6`：
  - `objects.tsv`：逐字节相同（663800 字节，`19052442a0d9def24af8f20b8a3062e4e6be757eae709cc566e3f22355a5677e`）
  - `always.json`：逐字节相同（1530 字节，`f99c4f08f887115ded5c2ff7ff0b271c1a7d29616aab37502270775e5dcde7a9`）
  - `classes.json`：逐字节相同（3417 字节，`bd1640abfdd37be23ebf151735f4fecc02b0c7fa14448e65055e62f8eb4d39b9`）
  - `Candidates.lean`：逐字节相同（16159 字节，`3bd41f4e0be612a8acde7f69bb3502de94aad837610a8655b9efcbb110e1a452`）
  - `candidates.jsonl`：逐字节相同（1468801 字节，`602920b14768672f04032d87e0783867c0bfcdb7f77d3555f54537440b6e3aed`）
  - `basis.jsonl`：去掉 `probe_ms` 后 43/43 行逐行相同。

## 观察

1. 表面语法黑名单 `MEMO_BINDER` 在结构上挡不住 Lean 4 丰富的绑定写法（`(x : T) →`、`Π`、`letI`、`haveI`、`by` 战术块内绑定等），建议改用结构化白名单或在 Lean 侧做绑定安全的共享，而不再依赖正则黑名单加文本替换。
2. `_local_mask_source` 对标 `memo` 的列未检查 `w ≤ span[1]`，若用户声明 `span[1] < w`，在 `i + span[1] ≤ n < i + w` 处共享变量返回 `none` 可能与原表达式在截断后缀上求值不符。当前 `tower.json` 24 项均满足 `w ≤ span[1]`。

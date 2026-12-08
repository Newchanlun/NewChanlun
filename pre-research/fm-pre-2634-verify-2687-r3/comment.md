独立验收：BLOCK

- verifier：gemini-4-neon / high，Mac 独立进程，非返修作者，与返修作者不同家族
- head_sha：0b5a755f33da38b85ae888734be6339644de8836
- base_sha：e5cc437a8884bdab33d85c76bb1093618b98c27f
- base_branch：main
- patch_id：39181418aff62a088cafa28a2a04b0ab6cb5fb8c

本轮范围：第一轮第 1、2、3、4、6、7 项（https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7533768138 ）与第二轮第 1、2、4、5、6 项（https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7534571348 ）对未改动部分的结论沿用，本轮审第二个返修提交 `3c8a8857bf553b6e6dc16cba0fa95359f77543e0` 与追平主干。

## 五项结果

1. 返修越界：通过。`git --no-pager diff --name-only 063091e838 3c8a8857bf`（退出 0）仅含 `formal_lab/README.md`、`formal_lab/tools/sm.py`、`formal_lab/tools/sm_mine.py`；`git --no-pager diff --name-only 5c92e4ff4b39b0778f2afef6ddf7595388520719 e5cc437a8884bdab33d85c76bb1093618b98c27f`（退出 0）仅含 `.github/workflows/ci.yml`；`git --no-pager diff 3c8a8857bf 0b5a755f33 -- formal_lab formal_math`（退出 0）输出为空。
2. 白名单仍可绕过：**命中，BLOCK**。实测 `run_item2.sh` 与 `test_item2_n6_and_eval.py`（均退出 0）：
   - 方向 1（塔首元正则匹配被绑定变量或从更大表达式截出子串）：通过。`fun`、`letI`、`(i : Fin 2) →`、`by` 均被 `load_local` 拒绝；紧贴前缀 `some(H)` 与后缀 `H0`、`H!` 及错参 `confirmedRow ... [] 0`、缺参 `walkRow` 均在 Lean 编译报错退出 1，未产出静默错值。
   - 方向 2（`\x00` 占位与源文本冲突）：通过。含原始 `\x00` 的命题能通过 `load_local`，但在 Lean 词法阶段无论是否标 `memo` 均报 `expected token` 退出 1，未产出错误对象表。
   - 方向 3（Unicode 或全角变体、注释、字符串字面量）：通过。`--`、`/- -/` 与字符串字面量均被 `load_local` 拒绝；正则未设 `re.ASCII`，全角数字 `５`/`３`、阿拉伯数字 `٥` 与 NBSP `\u00a0` 能过 `load_local` 但在 Lean 报 `expected token` 退出 1；塔首元内换行 `\n` 在 7 段上 `memo: true` 与 `memo: false` 逐字节一致（903932 字节）。
   - 方向 4（`!`、`¬` 与括号及相邻符号拼接）：通过。`!(H.isSome) = false`、`!H.isSome = false`、`¬(H = none)`、`¬H = none`、`¬¬(H.isSome = true)`、`(H == some 3) = true`、`(H != none) = true`、`(H.isSome && !H.isNone) = true`、`H.isSome = true ∧ ¬(H = some 5)` 在 6 段（7236 对象）与 7 段（79758 对象）上 `memo: true` 与 `memo: false` 差异均为 0。
   - 方向 5（`some`、`none` 等名字遮蔽）：通过。白名单不含任何绑定语法，同命题内无法遮蔽 `some`、`none`、`true`、`false`、`xs`、`i`；`some H ≠ none`、`take 05`、`take 0` 在 7 段上与不标 `memo` 逐字节一致。
   - **命中方向（塔窗口 `w > span[1]` 未受 `load_local` 约束）**：`load_local` 校验了 `max(heads) > 14` 却未校验 `max(heads) <= span[1]`，而 `_local_mask_source` 对标 `memo: true` 的共享项一律注入 `if i + w ≤ n then ... else none`。构造标 `"memo": true`、`w = 6`、`span = [0, 4]` 的属性可通过 `load_local` 并在 6 段（`let` 共享）与 7 段（缓存）对象表里相对同 `lean` 项不标 `memo` 及直接 `#eval` 静默产出大量错误取值（7 段错 7214/106344，6 段错 894/10854，复现见下）。
3. 白名单误伤：通过。`probe_load_local.py`（退出 0）证实 `tower.json` 全部 24 个属性载入无报错，`local.json` 全部 86 个属性均不标 `memo` 且默认挖掘行为与 `new_base` 逐字节一致。
4. 取值与自测：通过。`cd formal_lab && lake build --wfail ChanLab ChanLabTools` 退出 0（1934 jobs）；`python3 -I formal_lab/tools/lab.py admit --check` 退出 0 输出 `LAB GREEN OK 283`；`python3 -I formal_lab/tools/sm.py selftest` 退出 0，末行 `{"selftest":"通过"}`；`run_item4.sh` 退出 0，`new_head` 与 `31054bfa06` 运行 `sm.py mine --len 7..7 --local formal_lab/tools/smallmodel/tower.json --import ChanLab.Proved.Tower.RowInvariance` 的 `objects.tsv` 经 `cmp -s` 逐字节一致（SHA-256 均为 `84d83e64bd7ca3369c6d8261eff43fb389f4fe8ae918b69a285572b19283d2f9`）。
5. 默认行为变了：通过。`run_item5.sh` 退出 0，`new_head` 与 `new_base` 运行 `sm.py mine --len 3..6` 产出的 `objects.tsv`、`always.json`、`classes.json`、`Candidates.lean`、`candidates.jsonl` 经 `cmp -s` 全部逐字节一致，`basis.jsonl` 去掉 `probe_ms` 后 43 行逐行一致。

## 第 2 项：命中依据与可复现材料

问题位置：`formal_lab/tools/sm_mine.py:55-62`（`load_local` 的 `memo` 校验）与 `formal_lab/tools/sm.py:898, 919`（`_local_mask_source`）。

`load_local` 在校验标 `"memo": true` 的属性时，提取了全部塔首元窗口长度 `heads = [int(m[1]) for m in TOWER_HEAD.finditer(row["prop"])]` 并检查 `max(heads) > 14`，但未检查 `max(heads) > span[1]`。在 `_local_mask_source` 中，标 `memo` 的塔首元会被提升到列循环外并附带 `if i + w ≤ n then ... else none`，而各列自身按 `if i + span[1] ≤ n` 决定是否求值。当 `span[1] < w` 时，在满足 `i + span[1] ≤ n < i + w` 的对象位置上，`memo: true` 会把塔首元强行替换成 `none`，而 `memo: false` 与直接 `#eval` 则在截断后缀 `(xs.drop i).take w` 上正常求值，导致对象表静默出错。

### 复现材料

将下面数组保存为 `wide_w6_span4.json`：

```json
[
  {"id":"WideMemo+0","lean":"fun xs i => decide ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)","span":[0,4],"backed_by":"ChanLab.Tower.walkRow_carry_default_mapEmb","dual":"WideMemo+0","memo":true,"note":"w=6，span=[0,4]，memo=true"},
  {"id":"WidePlain+0","lean":"fun xs i => decide ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)","span":[0,4],"backed_by":"ChanLab.Tower.walkRow_carry_default_mapEmb","dual":"WidePlain+0","memo":false,"note":"同一命题，memo=false"}
]
```

命令：

```sh
python3 -I formal_lab/tools/sm.py mine \
  --len 7..7 \
  --local wide_w6_span4.json \
  --import ChanLab.Proved.Tower.RowInvariance \
  --out /tmp/repro-wide-span
```

实测结果：

- 命令正常退出 0（`load_local` 通过），`objects.tsv` 首行 `[true,true]`，在 7 段共 106344 个适用对象上，`WideMemo+0` 与 `WidePlain+0` 有 **7214 / 106344** 处取值不同。
- 首例 7 段见证为键 `[0,1,0,1,0,3,2,3]`、位置 `i = 2`：直接 `#eval` 原命题得 `head? = some 3`、`prop = true`，对象表中 `WidePlain+0` 为 `true`，`WideMemo+0` 为 `false`。
- 同命题在 6 段加入第二个同首元列触发 `let` 共享后，在 6 段共 10854 个适用对象上有 **894 / 10854** 处取值不同；首例 6 段见证为键 `[0,1,0,1,0,3,2]`、位置 `i = 1`，直接 `#eval` 得 `head? = some 4`、`prop = true`，`WidePlain+0` 为 `true`，`WideMemo+0` 为 `false`。
- 将 `.isSome = true` 换为 `.isNone = true` 时，`memo: true` 在上述同样 7214 处（7 段）与 894 处（6 段）将假错判为真；换成 `noCapRule`、`w = 6`、`span = [0, 5]` 时，6 段错 424/7236 处，7 段错 3540/79758 处。

## 观察

- 本轮语法白名单（`TOWER_HEAD` 与 `MEMO_REST`）本身已挡住全部已测绑定与语法注入方向，本轮命中仅因 `load_local` 漏了 `max(heads) > span[1]` 一条约束（第二轮验收观察曾提示过此项）。在 `sm_mine.py` 补上 `if max(heads) > span[1]: raise ValueError(...)` 并补进 `selftest` 即可闭环；同时建议给 `TOWER_HEAD` 与 `MEMO_REST` 加上 `re.ASCII` 并在替换前拒绝源文本自带 `\x00`，避免全角数字、NBSP 或 NUL 字节延迟到 Lean 编译期报错。
- `formal_lab/tools/sm.py:997` 在 `n >= 7` 分片执行中以 `"wb"` 打开分片文件传给 `lean.lean(..., output=sink)`，当 Lean 编译失败时，`Lean.run`（`sm.py:120`）会调用 `output.seek(0)` 与 `output.read()`，抛出 `io.UnsupportedOperation: read` 掩盖真实 Lean 诊断（与 `sm.py:961` 的 `"w+b"` 不一致）。
- 本轮验证报告、脚本与磁盘检查记录已保存在本机任务目录并同步至预研镜像。

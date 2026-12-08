独立验收：BLOCK

- verifier：gemini-4-neon / high，Mac 独立进程，非返修作者，与返修作者不同家族
- head_sha：063091e838244ba39d8f37ad88269a1b0d284860
- base_sha：5c92e4ff4b39b0778f2afef6ddf7595388520719
- base_branch：main
- patch_id：c01a41246a61dbd59f6db898ba534ef686c7275d

本轮范围：第一轮第 1、2、3、4、6、7 项对未改动部分的结论沿用（https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7533768138 ），本轮审返修提交 `2e2aa3d70873808439e00b0426b9a399e5fb358b` 与两次追平主干。

## 六项结果

1. 返修越界：通过。`git --no-pager diff --name-only 31054bfa06 2e2aa3d708` 退出 0，仅触及清单内 5 个路径；`check_item1_2.py` 退出 0，确认 `tower.json` 24 项除逐项加 `"memo":true` 外无任何改动。
2. 追平带进了别的东西：通过。`git --no-pager diff --name-only 325822d1db 5c92e4ff4b` 退出 0，仅含 `.github/` 下 6 个路径，不含 `formal_lab/`、`formal_math/`、`scripts/`；`diff -u <(git diff 31054bfa06 063091e838 -- formal_lab formal_math) <(git diff 31054bfa06 2e2aa3d708 -- formal_lab formal_math)` 退出 0。
3. BLOCK 没修好：**命中，BLOCK**。第一轮反例与未标 `memo` 绑定均一致（`run_item3.py` 退出 0，6 段 0/3618、7 段 0/53172，`NoCapHasW5+0` 与无 `memo` 副本 6 段 0/7236、7 段 0/79758），但新构造的标 `"memo": true` 绑定绕过（纯核心语法依赖箭头 `(i : Fin 2) → ...` 与 `letI` 重绑定 `i`/`xs`）全部逃过 `MEMO_BINDER` 校验并造成对象表大量取值错误（`item3_cli_repro.sh` 退出 0，7 段分别错 4392/53172 与 9604/53172 处，复现见下）。
4. 缓存键的依据不成立：通过。人工审计 `SmallModel.lean` 的 `denseSliceCode` 与 `memoTower`、`sm.py` 的 `_local_mask_source`、`CanonicalTower.prices` 及 `RowInvariance.lean` 退出 0：`w ≤ 14` 时 4 位编码对固定 `w` 严格单射无碰撞，同位置 `i` 下每段 `source` 均为 `⟨i+t, i+t+1⟩`，两段同稠密序型窗口均由公共稠密序型段列经 `Nat` 上严格保序嵌入 `Seg.mapEmb` 得到，由 `walkRow_*_mapEmb` 与 `confirmedRow_*_mapEmb` 直接推出结果相同。
5. 取值与自测：通过。`lake build --wfail ChanLab ChanLabTools` 退出 0（1934 jobs）；`python3 -I formal_lab/tools/lab.py admit --check` 退出 0 输出 `LAB GREEN OK 283`；`sm.py mine --len 7..7 --local formal_lab/tools/smallmodel/tower.json --import ChanLab.Proved.Tower.RowInvariance` 在 `new_head` 与 `31054bfa06` 的 `objects.tsv` 经 `cmp` 退出 0（SHA-256 均为 `84d83e64bd7ca3369c6d8261eff43fb389f4fe8ae918b69a285572b19283d2f9`）；`python3 -I formal_lab/tools/sm.py selftest` 退出 0，末行 `{"selftest":"通过"}`。
6. 默认行为变了：通过。`item6_default_behavior.sh` 退出 0：`new_head` 与 `new_base` 运行 `sm.py mine --len 3..6` 产出的 `objects.tsv`、`always.json`、`classes.json`、`Candidates.lean`、`candidates.jsonl` 逐字节一致，`basis.jsonl` 去掉 `probe_ms` 后 43 行逐行一致。

## 第 3 项：命中依据与可复现材料

问题位置：`formal_lab/tools/sm_mine.py:10` 的黑名单正则：

```python
MEMO_BINDER = re.compile(r"\b(?:fun|let|match|have|show|forall|exists|do)\b|=>|λ|∀|∃|←")
```

该正则漏掉了 Lean 4 中合法引入局部绑定且可遮蔽 `i` 或 `xs` 的写法，导致标 `"memo": true` 的属性仍被 `sm.py` 以纯文本 `prop.replace(expr, var)` 替换成外层 `(xs, i)` 的缓存值，对象表静默产出错误真值：

### 复现 1：纯 Lean 4 核心语法依赖函数箭头 `(i : Fin 2) → ...`

不依赖任何外部宏，`→` 不命中 `MEMO_BINDER`。将下面数组保存为 `bypass_fin_pi.json`：

```json
[
  {"id":"BypassFinPiMemo+0","lean":"fun xs i => decide ((i : Fin 2) → (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)","span":[0,6],"backed_by":"","dual":"BypassFinPiMemo+0","universe":0,"memo":true,"note":"纯核心语法依赖箭头绑定 Fin 2 类型的 i，并声明 memo。"},
  {"id":"BypassFinPiPlain+0","lean":"fun xs i => decide ((i : Fin 2) → (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)","span":[0,6],"backed_by":"","dual":"BypassFinPiPlain+0","universe":0,"memo":false,"note":"同一命题，不声明 memo。"}
]
```

命令：

```sh
python3 -I formal_lab/tools/sm.py mine --len 7..7 --local bypass_fin_pi.json --import ChanLab.Proved.Tower.RowInvariance --out /tmp/repro-fin-pi
```

结果：命令正常退出 0，`BypassFinPiPlain+0` 在全部 53172 个 7 段合法对象上恒为假（`always.json` 记为 `!BypassFinPiPlain+0`），而同命题标 `memo: true` 的 `BypassFinPiMemo+0` 在 **4392 / 53172** 个对象上错判为真（6 段与 `NoCapHasW5+0` 同表走 `let` 共享时错 **284 / 3618** 处）。首例 7 段见证为键 `[0,1,0,1,0,3,2,3]`、位置 `i = 1`：直接 `#eval` 得 `i = 0` 窗口无块（`false`）、`i = 1` 窗口有块（`true`），全称量词 `(i : Fin 2) → ...` 真值为 `false`，而对象表中 `BypassFinPiMemo+0` 取外层 `i = 1` 的共享变量得 `true`。

### 复现 2：`letI` 重绑定 `i` 或 `xs`

`\blet\b` 带右侧词边界，不匹配 `letI`（且 `sm.py` 生成代码本身即使用 `letI`，作用域内直接可用）。将下面数组保存为 `bypass_leti.json`：

```json
[
  {"id":"BypassLetIMemo+0","lean":"fun xs i => decide (letI i : Nat := i + 1; (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)","span":[0,6],"backed_by":"","dual":"BypassLetIMemo+0","universe":0,"memo":true,"note":"用 letI 重绑定 i，并声明 memo。"},
  {"id":"BypassLetIPlain+0","lean":"fun xs i => decide (letI i : Nat := i + 1; (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)","span":[0,6],"backed_by":"","dual":"BypassLetIPlain+0","universe":0,"memo":false,"note":"同一命题，不声明 memo。"}
]
```

运行同款 `sm.py mine --len 7..7` 正常退出 0，两列在 **9604 / 53172** 个对象上取值不同（6 段与 `NoCapHasW5+0` 同表走 `let` 共享时错 **708 / 3618** 处）。首例 7 段见证为键 `[0,1,0,1,0,3,2,3]`、位置 `i = 0`：直接 `#eval` 原命题得 `true`，对象表中 `BypassLetIMemo+0` 输出 `false`。将 `letI i : Nat := i + 1` 改为 `letI xs := xs.drop 1` 同样绕过，7 段错 9604/53172、6 段错 708/3618。

## 观察

- `sm_mine.py` 用正则黑名单禁止 `memo` 命题含绑定，在结构上难以穷尽 Lean 4 的全部绑定语法（如 `(x : T) →`、`Π`、`letI`、`haveI`、战术块 `by` 内绑定等）。若保留 `memo` 机制，建议改为白名单式结构校验（例如只允许顶层比较与有限布尔组合，或由 Lean 侧校验替换目标里的 `xs`、`i` 确为外层自由变量），避免靠表面黑名单兜底。
- `_local_mask_source` 未检查标 `memo` 属性的塔窗口宽度 `w` 是否不超过其 `span[1]`。若某属性声明 `span: [0, hi]` 且 `hi < w`，在 `i + hi ≤ n < i + w` 的边界位置，`smShared` 会因 `if i + w ≤ n` 返回 `none`，与直接对截断后缀 `(xs.drop i).take w` 求值可能不一致。现行 `tower.json` 全部 24 项均满足 `w ≤ span[1]`，未受此影响，但不妨在校验里一并约束 `w ≤ span[1]`。
- 磁盘检查与详细脚本日志已归档于本机任务目录并同步镜像。

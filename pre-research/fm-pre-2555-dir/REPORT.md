# 票 #2555 研究报告：深度至少为 1 时连接段与触边段的方向读取

## 零、任务信息与基线核验

- 研究执行人：gemini-4-neon
- 任务目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2555-dir/`
- 基线主干提交：`origin/main` = `f6012b17cb9b1f208b95c1fd444daa80a5776e47`（开工时实核，导出 `formal_math/` 至临时 `build/formal_math/` 只读编译，未修改主检出、只读 Mathlib 缓存或 `formal/`）
- 编译环境：`leanprover/lean4:v4.36.0`，统一编译参数 `lean -DautoImplicit=false -DwarningAsError=true`，只读依赖路径 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`
- 起点材料复编核验（来源分支 `wip/fm-pre-research-mirror` 提交 `5884d56ca20b911b724ae43faac7fbcdc3a7b903`）：
  1. `pre-research/fm-pre-close-2320-audit/Reachability.lean`（SHA-256：`ed2f594c2877523e5efe84f1d5d67bd568627e9e1358928b623a2cf9856088c0`）：对基线 `f6012b17cb` 编译命令 `python3 runlean.py build/BaselineReachability.lean`，退出码 `0`。见证 `fromTowerClosing` 与 `reachableOscillation` 在当前基线上继续成立。
  2. `pre-research/fm-pre-close-2320-audit/ReachableTrend.lean`（SHA-256：`fa6bbd1da30318ce95a234ddb38184cfb154ee02ba599dbd9cb88cd0aec64ad2`）：对基线 `f6012b17cb` 编译命令 `python3 runlean.py build/BaselineReachableTrend.lean`，退出码 `0`；`#print axioms` 显示 `Audit2320Trend.canon` 与 `Audit2320Trend.flipReachable` 均仅依赖 `[propext, Classical.choice, Quot.sound]`。见证在当前基线上继续成立。

---

## 一、并列候选 Lean 定义（验收项 1）

文件：`Research2555/Defs.lean`
SHA-256：`7055f0158346aa72b3a33e324038d79a03a22caff590666924993c7862d8273b`
编译命令：`python3 runlean.py --olean Research2555/Defs.lean`（退出码 `0`，日志 `logs/defs.log`）

### 1.1 方向读取器（`DirReader P := Decomposition P → Nat → Option Dir`）

在保留主干 `Seg.dir`、`Decomposition.closingDir?`、`Seg.priceDir?` 三个既有方向量的基础上，将自然衍生组合一并写成并列读取器：

| 候选编号 | Lean 名称 | 语义说明 |
|---|---|---|
| C1（起笔） | `readOpen` | 读取粗化段 `d.steps[i]?.map Seg.dir`（主干 `CoarseDirPolicy.firstSegment`） |
| C2（收笔） | `readClose` | 读取 `d.closingDir? i`（塔中该块对应底层末段方向） |
| C3（净价） | `readPrice` | 读取 `d.steps[i]?.bind Seg.priceDir?`（严格升取 `.up`，严格降取 `.down`，平端取 `none`） |
| C4（起收一致） | `readOpenClose` | 起笔与收笔均有值且相等时返回该方向，不一致返回 `none` |
| C5（起价一致） | `readOpenPrice` | 起笔与净价均有值且相等时返回该方向，否则返回 `none` |
| C6（收价一致） | `readClosePrice` | 收笔与净价均有值且相等时返回该方向，否则返回 `none` |
| C7（三者全一致） | `readAllThree` | 起笔、收笔、净价三者均有值且两两相等时返回该方向，否则返回 `none` |
| 对照反例（平端偏多） | `readPriceBiasUp` | `exit < entry` 取 `.down`，否则（含 `entry = exit`）取 `.up`，专用于第 3 节镜像等变反例 |

### 1.2 各读取点的参数化定义及与主干的关系

1. **一类买卖点连接段（`firstPoint`）**：
   - `firstPointWith (readLeave readConn : DirReader P)` 同时把离开段读取（主干 `d.closingDir? (cut-1)`）与连接段读取（主干 `connector.dir`）替换为参数；`firstPointConn readConn := firstPointWith readClose readConn` 固定离开段为主干收笔方向，仅参数化连接段，列出 `firstPoint_open` / `firstPoint_close` / `firstPoint_price` / `firstPoint_openClose` / `firstPoint_openPrice` / `firstPoint_closePrice` / `firstPoint_allThree` 七个并列定义。
   - 另增候选 C8 `firstPointNoConnDir readLeave`（简记 `firstPoint_noConnDir`）：不筛选单个连接段的方向，只在 `[prev.stop, z.start)` 范围内存有 `i` 使 `judge d z i (cut - 1)` 为真即放行，对应 `#2322` K-4 中 `divJudge` 把两枢间全部连接段合为单一 `b` 窗且与 `i` 无关的语义。
   - 与主干关系定理：`firstPointWith_main_eq` 证明 `firstPointWith readClose readOpen d judge side cut = firstPoint d judge side cut`（`#print axioms`：`[propext, Quot.sound]`）。
2. **中枢震荡买卖点触边段（`oscillationPoint`）与确认版**：
   - `oscillationPointWith (readTouch : DirReader P)` 将主干 `a.dir = side.flip` 替换为 `readTouch d (cut - 1) = some side.flip`，给出 `oscillationPoint_open` 至 `oscillationPoint_allThree` 七个并列定义。
   - 与主干关系定理：`oscillationPointWith_main_eq` 证明 `oscillationPointWith readOpen d side cut = oscillationPoint d side cut`（`#print axioms`：`[propext, Quot.sound]`）。
   - 另参数化确认版 `confirmedOscBuyWith` / `confirmedOscSellWith`，证明 `confirmedOscBuyWith_main_eq` 与 `confirmedOscSellWith_main_eq`（`#print axioms` 均为 `[propext, Quot.sound]`），用于第 5 节分析触边段与后继反转段的接缝耦合。
3. **活性假设成段方向（`LivenessHyp`）**：
   - `LivenessHypWith (readDir : DirReader Rat) (requirePathStrict : Bool)` 将 `s.dir = side` 替换为 `readDir d i.val = some side`，并保留对原始路径端点严格不等的开关。给出 `LivenessHyp_open`、`LivenessHyp_close`、`LivenessHyp_price`、`LivenessHyp_allThree` 四个并列候选。
   - 与主干关系定理：`livenessHypWith_main_iff` 证明 `LivenessHypWith readOpen true ↔ LivenessHyp`（`#print axioms`：`[propext, Classical.choice, Quot.sound]`）。注意：在历史绑定（`x s.source.first = s.entry` 且 `x s.source.last = s.exit`）下，主干 `LivenessHyp` 自身同时要求 `s.dir = side` 与路径严不等，本质上已等价于起价一致（`readOpenPrice`）。


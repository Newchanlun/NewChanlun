# 已有数学问题、判据与历史基线

[数学研究总纲](MASTER_PLAN.md)不限定选题。这里收录已有模型、判断特定主张的标准和历史交接依据。复核这些主张时保留原判据；换用别的模型或判据时，区分新结论与原结论。

> 计数基线：`origin/main@c5f22be38e`（治理票 `#2801`）。历史 v3.1 361 行回写草案见只读冻结附件 [legacy-v3.1-frozen.md](legacy-v3.1-frozen.md)。附件保留研究材料和历史索引，旧流程不再适用。

## 1. 现有数学对象与适用边界

以下是可改进的工作模型和已有证据。可以另选原语、表示或数学工具；要用新理论回答旧问题，须说明它如何对应原问题，哪些前提、量词和可知时刻得到保留，哪些已改变。既有读数供相应主张复核，按[工程保障](ASSURANCE.md) §2.4 区分证据强度。

<details>
<summary>展开 L0–L3 的候选表示、来源、有限见证和反例</summary>

| 层级 | 工作模型与数学对象 | 既有读数与源码锚点 |
|---|---|---|
| **L0 共同历史与来源** | `MergedBar` 保留极值下标，`Seg.source` 记录来源跨度；暂不改动 `formal_math/Chan/Defs/` 公共字段（保护 `formal_lab/ledger.jsonl` 中引用 `Chan.Defs.Alt.Seg` 的 1,017 条与引用 `Chan.Defs.Level.carryNineRule` 的 308 条） | 合并时未保留完整极值归属的三处位置：`formal_math/Chan/Defs/Base/Segment.lean` 第 74 行（特征序列合并）、第 268 行（笔凸包）与 `formal_math/Chan/Defs/Level/Rule.lean` 第 81 行（`coarsen`）。在此模型中用旁函数与正确性引理补足来源。 |
| **L1 序覆盖与序锥图册** | 候选表示为来源坐标上的**序锥图册（Order-Cone Atlas）**，按规则实际查询的原子比较规范形惰性开图。凡在存在侧被读的量均记录见证（`max` 用于 `≥`、`min` 用于 `≤`、真 `∨`、假 `∧`）。七元组 $Z=(s,B,J,I,W,\rho,\tau)$ 分别记录成核锚、核、几何支撑、登记本体、证据域、来源与可知时刻，允许支撑和证据重叠 | `HULL-339`、`HULL-771x2` 分别给出 2、4 个两两不可同片角点。独立参数模型有 $2^k$ 下界，任意 $k$ 的原始行情生成桥待证，不预枚举凸片；`ROUTE-123`、`ZZONE-123`、`ZZONE-159`、非共端区间对照 `NINE-9` 与 101,042 条 10 转折点共端折线穷举证明仅记锚或「锚 + 凸包来源」仍非凸；`formal_lab/ChanLab/Proved/Fin/Xidx/FixedWeights.md` 中不同全对弱序可有逐项相同的 47,532 次比较，同输出也可有不同执行轨迹；`FP-1251`（深度 1 阳性见证）显示不改动 `Chan/Defs` 公共字段即可给出严格一买与同末枢正式三卖。两者同拍、分读不同 `origin`；不代表严格先行。 |
| **L2 相对定价、条码与横纵递归** | 非空标量路径的下水平集条码剔除封顶的无限条，复用 `src/newchan/a_persistence_barcode.py` 第 168 行，折返量满足 $\Omega = \sum_{\text{finite}}(d-b)+\min(x_0,x_n)-\min x$，跨隙有限条数等于压缩字里完整 `LHL` 的个数；无向往返还须在首尾为 H 且含 L 时加一；固定非负权重、非零行与正价格时，横向相对价采用贡献份额 $\theta_{ji}=w_{ji}P_i/(WP)_j$（满足 $\theta_{GW}(P)=\theta_G(WP)\theta_W(P)$）与正齐次换序律 $\omega_U+\eta_F(s,u)=\omega_V^F+\eta_F(s,t)+\eta_F(t,u)$；资产方向区分 $n\ge 2$ 时的代数割圈对偶 $\dim\operatorname{cut}(K_n)=\dim\operatorname{cycle}(K_n)\iff n=4$ 与预算神经复形 $\partial\Delta^m$ 在对角模型中的空腔（$m\ge2$ 个对角约束 $x_i\ge a>0$ 加一个预算约束 $\sum x_i\le a+b$，$x_i\ge0$；额外预算 $b\in[a(m-2),a(m-1))$）；折叠定义为固定观察域并关系的传递性破裂见证点 | 87,380 条路径（4 值、长度 1–8，524,280 带隙）实测验证第一条条码恒等式全通、第二条在补 `H…L…H` 边界项后消除 `[3,0,3]` 等 117,640 反例；`2061524` 对 `2062514` 证明同有限条码仍可有不同穿越字，须外置来源路径；固定次序及带隙比较后，穿越字不变，折返量随价差线性变化；不预设经济角色必然四分，K4 割圈对偶与折叠恢复分开检验。 |
| **L3 多重赋格（操作层）** | 持久「重」、一次性「声部」与「腿」（术语依 `CONTEXT.md` 第 92、445 行，不用「子腿」）；时间 × 声部对消 Fubini 恒等式；带手数子格的非负整数流（取代实系数 1-链）；离散 Tanaka（内在价值穿越）与 [ADR 0077](../adr/0077-fund-real-fill-research.md) 资金恒等式 `Cf=I-R+F`、`cash+Cf+W=P` | 依 `CONTEXT.md` 第 29 行，重间不仲裁、允许反向，全视角不变集 $A_\forall$ 仅作报告分类不做准入门；`formal_lab/ChanLab/Proved/Fin/StockVoices/Controls.lean` 第 16–80 行（买 8、卖 9，手数 2 与 3，外部深度 (0,1) 不可行，(2,3) 唯一内配 6；逐路径深度 1 对比共同首拍深度至少 2）作非预见性硬回归。 |

</details>

## 2. 已知的科学问题

### 2.1 跨问题的联系

例如，两段低级别走势给出相同的摘要，接上相同的后续行情后，能否保证它们的高级别结构仍然相同？这里的高级别结构要能从原始行情独立定义。若直接用摘要定义它，结论就成了同义反复。

时间延拓、视角重述、级别升降、截面合成、操作更新（$T,V,L,X,O$）两两构成十种关系。**两两相容不意味着整体可实现。** 若出现同余与割都通过仍不可行的情形，或出现 K4 预算空腔，可以追问是否存在更高阶的障碍。交换表可用来描述这些关系，无须逐格填写。

若主张全链相容，须在同一原始生成路径上核对两种合法视角、截面合成与单一资源账。不相容时定位最早失败处。换原枢身份、拿局部见证冒充联合见证、文档数字偏离证据，均是应被拒绝的负控。

### 2.2 E0–E4 的问题与判据

编号只供引用。下列输入、预注册对照和否证条件用于判断对应的主张，不规定选题顺序，也不穷尽研究范围。可以直接攻克任何一题或提出新题；若结论依赖尚未解决的问题，按[工程保障](ASSURANCE.md) §2.2 说明前提。

#### E0　什么选锚规则和可知时钟能解释一类点的可达性？

承接 `formal_lab/ChanLab/Proved/Maximality/{CanonRowA,LedgerC,ForcedB}.lean`、四条底层不可达定理和深度 1 阳性见证 `FP-1251`。保持原样 `firstPoint` 和 `Chan/Defs` 公共字段，对照 C 账本、强制 B、退段改账、原账全合法起锚（含 `FP-1251`）四臂；第 37 课第三点另对照「同拍跨 `origin` 读」与「严格先行」。输入覆盖 827,976 条折线、`FP-1251` 和 FM-60 可核原典判例（排除 `market_only` 均线例 FM60A-003）。

若有参数无关的选锚与时钟律，可据此确定工作规则，无需改造公共字段。否则 `firstPoint` 的取舍留待教义裁定，E3 的正式行动目录暂不含一买。

#### E1　哪些比较足以确定结构？序锥图册能否给出表示定理？

承接 `HULL-339`、`HULL-771x2`、`ROUTE-123`、`ZZONE-123`、`ZZONE-159`、`NINE-9`、101,042 条折线穷举与 `FixedWeights.md` 的 47,532 项比较。检验规范比较轨迹对应的序锥上离散输出是否不变、折返量等指定力度是否线性。保留「规则切点」主对照与「极值定界」竞争臂。来源以旁函数及正确性引理给出，不动 `Seg`，无须预枚举 $2^k$ 凸片。

E1 的最终见证清单在 E0 判决后按其结果冻结；其他表示问题可独立研究。Python 见证逐一经本机 Lean 内核重放通过才记为 `kernel: finite`；任一探针出现不一致即停用 Python 移植并校准。若表示定理成立，序锥图册可在已证范围内作为共同单元。

#### E2　来源条码保留了什么？仅凭各标的的拍能否确定篮子走势？

承接 `src/newchan/a_persistence_barcode.py`、87,380 条路径（含 `[3,0,3]` 修复与 `2061524`/`2062514` 反例）及 `MixedEntry` 136 类下界。两条修正后条码恒等式过 Lean 内核可回答 `#2765`；另问要达到该下界，最少需要保留哪些字段。

只要存在「逐标的段表与来源全同、等权篮子规范塔不同」的见证，就能排除仅凭这些摘要在拍上合成。原题还要求找出最小见证。基准做法是在原始带上合成后再分解；能否用更小的充分表示替代原始带仍可研究。

#### E3　各重分别可行，何时能由同一资源账共同实现？

承接 `CONTEXT.md` 第 29 行、`Controls.lean` 第 16–80 行、ADR 0076/0077、离散 Tanaka 与期权换到期日的同前缀问题。小容量整数共同配额的判定须保留逐重分账、手数子格、逐前缀守恒及可行回执或不可行证书。区分 $\forall k\exists a$ 与 $\exists a\forall k$；$A_\forall$ 只作报告分类。

检验「可行 ⇔ 同余 + 割」。若成立，在已证域内得到相容性判据；若两项都通过仍不可行，则需解释额外的联合障碍。

#### E4　折叠能否恢复？K4 的代数性质能否解释经济角色？

承接 `roleProbe`、预算神经复形 $\partial\Delta^m$（空腔 $[a(m-2),a(m-1))$）、`docs/architecture/k4_reconstruction_research.md` 的 4 套冲突映射与 Au/Oil 相位共享反例。既定证据包括不依赖数据的顶点映射核对、合成价格带上的植入恢复与真实数据验证，对照裸覆盖交与带对象、前缀、相位的交。

出现 E–C 边、折叠泛滥或换代理不稳健，均撤回该模型的经济四分猜想，K4 仅保留代数割圈对偶。未触发三项否证条件时，只在所检观察域上保留折叠模型。

## 3. 既有台账与交接范围（#2801 基线）

<details>
<summary>展开历史台账、旧图与接续中的接口责任</summary>

- **台账铁律**：`formal_lab/ledger.jsonl` 在计数基线的全部 **2,411** 条记录（2,327 `proved` / 80 `refuted` / 4 `open`）及其全部内嵌 `source` 票号（`#2634` 2,293、`#2756` 211、`#2753` 208、`#2761` 165、`#2763` 95、`#2762` 69、`#2493` 67、`#2755` 47、`#2760` 39、`#2633` 2、`#2770` 2）**只增不改**；关票或降格图均不得删除、改写历史来源字段。
- **`#2753` 降格**：转为 W5 遗产收尾图，立即停止自动扩票与新研究挂入，**不开 5 张新 Wayfinder 轨图**；保留 `#2732` 与 v2 的 FM-62 关联义务不丢失，按移交事实收尾关闭、永不删除。
- **原 R2 线程交接**：不再恢复为第二总控，仅完成三项交接：① 原定义发现线与已核反例归档入研究枝 `vault/`；② `#2634` 第 31 批 PR（`#2800`）保全收口；③ 期权换到期日同前缀实验转 C 轨扩展层。
- **8 张开放子票处置（5 留旧图有限处理 / 3 题迁研究枝）**：

| 票号 | 处置 | 精确边界 |
|---|---|---|
| `#2757`（FM-60b） | 留旧图做完 | 工程回归交付，同时作为 E0/D 轨原典判例库（标明 `market_only` 边界）；研究枝只读引用。 |
| `#2770`（FM-P0） | 留旧图做完 | 守住 [ADR 0079](../adr/0079-sector-parity-rotation-research.md) 第 31 行 §4b 回写锚与兼容性收口；换到期日实验转 C 轨扩展层。 |
| `#2756`（M20） | 留旧图收完在途 | 交付全量/增量逐前缀对拍与在途批次；211 条台账来源不动；不再新增研究题。 |
| `#2754`（M9 补） | 留旧图，冻结待 E0 | 待 E0 判决后再决定有限接口收口或归档；`trendTypeRule` 与三桥不提前冻结。 |
| `#2758`（M15 余留） | 留旧图，冻结待 E0 | 避免在待决登记上继续堆定理；禁止全局改 `thirdAt` 救单例。 |
| `#2755`（中枢极大性） | 号留、题迁 E0 | 47 条台账（44 `proved` / 1 `refuted` / 2 `open`，含 `CanonRowA`、`LedgerC`、`ForcedB`）原地保留；开放题迁入研究枝 `blueprint.yaml` E0，旧票带迁出指针关闭。 |
| `#2765`（FM-42 力度） | 题迁 E2、票带指针关闭 | 台账零引用；与 E2 条码恒等式合流。 |
| `#2634`（小模型出题环） | 号留、机制迁研究枝 | 第 31 批 PR（`#2800`）收口后冻结票内刷引理；2,293 条台账来源不动；反例与联合可达性问题转入 `research/chan`。 |

</details>

## 4. 基线事实复现命令

§1 与 §3 所引台账、声明锁与定理数量在 `origin/main@c5f22be38e` 上由以下只读命令实测生成：

```sh
python3 -I -c '
import json, re, collections
from pathlib import Path
rows = [json.loads(l) for l in Path("formal_lab/ledger.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
print("ledger:", len(rows), dict(collections.Counter(r["kind"] for r in rows)))
src = collections.Counter()
for r in rows:
    for m in set(re.findall(r"#\d+", r.get("source", ""))):
        src[m] += 1
print("sources:", src.most_common())
print("refs_Seg:", sum(1 for r in rows if "Chan.Defs.Alt.Seg" in (r.get("refs_locked") or []) + (r.get("refs_unlocked") or [])))
print("refs_carryNineRule:", sum(1 for r in rows if "Chan.Defs.Level.carryNineRule" in (r.get("refs_locked") or []) + (r.get("refs_unlocked") or [])))
lock = json.loads(Path("formal_math/statement-lock.json").read_text(encoding="utf-8"))
print("statement_lock:", len(lock.get("declarations", lock)))
thm_re = re.compile(r"^\s*(?:private\s+|protected\s+)?theorem\b", re.M)
print("proof_theorems:", sum(len(thm_re.findall(f.read_text(encoding="utf-8"))) for f in Path("formal_math/Chan/Proofs").rglob("*.lean")))
'
```

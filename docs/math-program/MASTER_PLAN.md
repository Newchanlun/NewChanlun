# NewChanlun 新数学研究总计划（唯一正本）

> 正本：本文件是 NewChanlun 新数学研究总计划在 `main` 上的唯一总纲正本，与 [ADR 0080](../adr/0080-math-program-two-speed-research.md) 配套生效。
> 计数基线：`origin/main@c5f22be38e`（治理票 `#2801`）。历史 v3.1 361 行回写草案见只读冻结附件 [legacy-v3.1-frozen.md](legacy-v3.1-frozen.md)。
> 范围边界：本总纲仅约束数学研究与研究枝 `research/chan` 内 `math_program/` 的探索流程；不修改实盘交易规则、风控参数、生产代码或两类人工确认门（实盘下单与资金、密钥与凭证）。

## 1. 最高纲领与统一数学底座

### 1.1 总目标与黄金律

在同一份原始行情来源上，构造可核验的数学空间，使缠论结构、纵横向递归、截面关系与多重赋格成为少数原语及其相容条件的推论，同时精确刻画三类边界：

1. 哪些结构不能共同实现；
2. 哪些信息不可遗忘；
3. 哪些行动没有因果实现。

全计划遵守一条黄金律：**证据可以重叠，实现必须相容（限定于成交、逐仓与账），资源必须守恒。**

### 1.2 四层数学底座与两条硬防火墙

下表区分工作模型、有限见证与待证推广。既有读数是重放目标，按 §2.4 分别登记内核与独立复现等级；发现分歧须保留旧例并记录修正。

| 层级 | 定型原语与数学对象 | 既有读数与源码锚点 |
|---|---|---|
| **L0 共同历史与来源** | `MergedBar` 保留极值下标，`Seg.source` 记录来源跨度；暂不改动 `formal_math/Chan/Defs/` 公共字段（保护 `formal_lab/ledger.jsonl` 中引用 `Chan.Defs.Alt.Seg` 的 1,017 条与引用 `Chan.Defs.Level.carryNineRule` 的 308 条） | 合并时未保留完整极值归属的三处位置：`formal_math/Chan/Defs/Base/Segment.lean` 第 74 行（特征序列合并）、第 268 行（笔凸包）与 `formal_math/Chan/Defs/Level/Rule.lean` 第 81 行（`coarsen`）。来源一律写成旁函数与正确性引理。 |
| **L1 序覆盖与序锥图册** | 候选表示为来源坐标上的**序锥图册（Order-Cone Atlas）**，按规则实际查询的原子比较规范形惰性开图。凡在存在侧被读的量均记录见证（`max` 用于 `≥`、`min` 用于 `≤`、真 `∨`、假 `∧`）。七元组 $Z=(s,B,J,I,W,\rho,\tau)$ 分别记录成核锚、核、几何支撑、登记本体、证据域、来源与可知时刻，允许支撑和证据重叠 | `HULL-339`、`HULL-771x2` 分别给出 2、4 个两两不可同片角点。独立参数模型有 $2^k$ 下界，任意 $k$ 的原始行情生成桥待证，不预枚举凸片；`ROUTE-123`、`ZZONE-123`、`ZZONE-159`、非共端区间对照 `NINE-9` 与 101,042 条 10 转折点共端折线穷举证明仅记锚或「锚 + 凸包来源」仍非凸；`formal_lab/ChanLab/Proved/Fin/Xidx/FixedWeights.md` 中不同全对弱序可有逐项相同的 47,532 次比较，同输出也可有不同执行轨迹；`FP-1251`（深度 1 阳性见证）显示不改动 `Chan/Defs` 公共字段即可给出严格一买与同末枢正式三卖。两者同拍、分读不同 `origin`；不代表严格先行。 |
| **L2 相对定价、条码与横纵递归** | 非空标量路径的下水平集条码剔除封顶的无限条，复用 `src/newchan/a_persistence_barcode.py` 第 168 行，折返量满足 $\Omega = \sum_{\text{finite}}(d-b)+\min(x_0,x_n)-\min x$，跨隙有限条数等于压缩字里完整 `LHL` 的个数；无向往返还须在首尾为 H 且含 L 时加一；固定非负权重、非零行与正价格时，横向相对价采用贡献份额 $\theta_{ji}=w_{ji}P_i/(WP)_j$（满足 $\theta_{GW}(P)=\theta_G(WP)\theta_W(P)$）与正齐次换序律 $\omega_U+\eta_F(s,u)=\omega_V^F+\eta_F(s,t)+\eta_F(t,u)$；资产方向区分 $n\ge 2$ 时的代数割圈对偶 $\dim\operatorname{cut}(K_n)=\dim\operatorname{cycle}(K_n)\iff n=4$ 与预算神经复形 $\partial\Delta^m$ 在对角模型中的空腔（$m\ge2$ 个对角约束 $x_i\ge a>0$ 加一个预算约束 $\sum x_i\le a+b$，$x_i\ge0$；额外预算 $b\in[a(m-2),a(m-1))$）；折叠定义为固定观察域并关系的传递性破裂见证点 | 87,380 条路径（4 值、长度 1–8，524,280 带隙）实测验证第一条条码恒等式全通、第二条在补 `H…L…H` 边界项后消除 `[3,0,3]` 等 117,640 反例；`2061524` 对 `2062514` 证明同有限条码仍可有不同穿越字，须外置来源路径；固定次序及带隙比较后，穿越字不变，折返量随价差线性变化；不预设经济角色必然四分，K4 割圈对偶与折叠恢复分开检验。 |
| **L3 多重赋格（操作层）** | 持久「重」、一次性「声部」与「腿」（术语依 `CONTEXT.md` 第 92、445 行，不用「子腿」）；时间 × 声部对消 Fubini 恒等式；带手数子格的非负整数流（取代实系数 1-链）；离散 Tanaka（内在价值穿越）与 [ADR 0077](../adr/0077-fund-real-fill-research.md) 资金恒等式 `Cf=I-R+F`、`cash+Cf+W=P` | 依 `CONTEXT.md` 第 29 行，重间不仲裁、允许反向，全视角不变集 $A_\forall$ 仅作报告分类不做准入门；`formal_lab/ChanLab/Proved/Fin/StockVoices/Controls.lean` 第 16–80 行（买 8、卖 9，手数 2 与 3，外部深度 (0,1) 不可行，(2,3) 唯一内配 6；逐路径深度 1 对比共同首拍深度至少 2）作非预见性硬回归。 |

两条硬防火墙：

1. **结构不推出收益（$S\not\Rightarrow E$）**：折返预算不是可赚期望收益。研究层可在鞅模型下证明有界可预测策略期望毛收益为零而路径族具正折返量，严禁反向把结构折返当统计收益。
2. **扩展永不倒灌纯数学核**：金融定价、资金、期权与策略参数保留在扩展层，永不升入 `formal_math/`（沿用 `formal_lab/README.md` 第 63 行），由传递导入闭包与受限依赖路径机械锁死。

## 2. 三通道隔离与事件驱动研究机制

### 2.1 三通道隔离运行

| 通道 | 物理写面 | 是否走 Wayfinder / pstack | 最小工作单位与准入/退场门 |
|---|---|---|---|
| **第一速：自由数学探索** | `research/chan` 分支下的 `math_program/` | 否（依 [ADR 0080](../adr/0080-math-program-two-speed-research.md) 与 `AGENTS.md` 豁免） | 一次能区分两种解释的实验。允许 `sorry`（Statement-first）、竞争定义并存与显式弃权（`ABSTAIN`）。 |
| **第二速：可信数学正本** | `main` 下的 `formal_math/` 与 `formal_lab/` | 仅在升格交付时走精简 Shipping | 一组语义稳定的命题包（非单条引理）。硬门：① 冻结目标与正负控见证；② 零 `sorry`、标准公理白名单、声明锁/Comparator 机械保真与传递导入防火墙；③ 唯一一次跨模型家族非作者科学保真独审。 |
| **第三通道：工程与实盘** | `rust/`、`src/newchan/`、正式回测/OOS、实盘与凭据 | 是（全额恢复原有规则） | 任何触碰生产代码、Lean↔Rust 镜像、正式回测、实盘资金或凭据的动作自动退出研究豁免，恢复 Wayfinder、CI、Shipping 与两类人工确认门。 |

### 2.2 脚本先行的 7 步闭环、唯一主控与 6 道显式调用闸门

研究代码、`run.py` 与数学定义本身保持**模型无关**，严禁写入具体模型名或供应商名；具体模型配置仅在会话调度层弹性选择。**同一顶层主控从 Wave 0 连续负责到 Wave 3，不按阶段交接。** 主控负责调度、脚本、版本、互斥锁与跨节点同步，数学判决须经两道相互独立的制衡：

1. **实验判决与升格前跨家族盲审**：凡 E0–E4 决定性判决、重大压缩或第二速升格打包前，必派与当前主控/构造者不同模型家族的独立数学角色盲审，只提供冻结陈述与探针库，不提供证明叙事。
2. **`main` 升格 PR 异家族非作者签发 `verdict`**：凡主控参与起草或编辑、目标为 `main` 的 PR，必由异模型家族非作者在独立进程与独立 worktree 核验并签发 Shipping 机器可读 `verdict` 行。

7 步执行闭环按以下顺序推进：

1. **下题与指纹**：固定陈述指纹、枚举域、判定函数、计数单位、杀死判据与决策差。
2. **脚本穷举与最小化**：优先用本地纯算力跑穷举器、移植解释器、反例最小化器或整数规划。
3. **快广批量搜索**：在脚本给出的搜索域内批量产出定义变体、反例配方与候选引理，落入 MAP-Elites 非支配生态位档案。
4. **重型构造与内核穿障**：分别承担「机制、不变量与独立复算」及「原生生成桥、一般证明与内核核验」。
5. **跨模型家族盲审反攻**：反攻者只接收冻结陈述与探针库，不接收作者证明叙事。
6. **交换角色压缩与一页路线图**：删冗余前提、合并特例、输出承重定理短表。
7. **第二速升格**：通过机械保真与唯一一次跨模型家族非作者科学独审后，从最新 `main` 切分支走 Shipping 入主干。

**6 道显式调用闸门（不设重型调用周预算上限，保留全部效率与工程护栏）**：

1. **下题门**：缺少陈述指纹、枚举域、判定函数、计数单位、杀死判据或决策差任一项时，禁止调用任何模型。
2. **脚本先行门**：有限域全称命题未穷举到预注册界（共端折线默认穷举到 10 个转折点）前，禁止重型模型调用。
3. **三合一升舱门**：仅当「脚本到界仍无判决」「快广搜索连续 2 批无新生态位」「该陈述承重」三项同时成立时，才解锁重型构造调用。独立盲审与主干独审是必经核验，不以构造升舱条件代替。
4. **窗口与内存门**：重型调用单次租约 90 分钟（绑定源码版本、理由与时限），仅在出现新增证据时续一次。同一陈述连续 2 个窗口无新引理过内核即停泊为 `OPEN/ABSTAIN`（弃权是一等结果）。任何 Lean 见证超过 8 GB RSS 或 10 分钟，先退回脚本最小化。本地 Lean 核验执行**全局单重型进程互斥锁**，按进程树完全退出释放（`-j1` 不算跨进程互斥）；远程轻节点每节点严格单并发，禁止在远程轻节点跑 `lake build` 或 `cargo test`。
5. **防复活门**：被否证陈述只能以新 ID 复活，且须机器验证旧反例违反新前提。每条谱系最多复活 2 次，超过后以否定结果结案。
6. **禁止递归升舱门**：顶层主控独占重型调度与可信 Lean runner；子任务与反例猎手禁止递归派发或直启重型任务，只能向上返回升舱申请。

### 2.3 事件驱动三拍节律与 5 条防造假压缩锁

全计划采用**纯事件与依赖驱动节拍**，不设日历排期，条件一满足即流转下一拍：

- **集中纠错回合（Correction Pass）**：出现下列任一事件时立即停开新题，执行全量 `vault/` 重放、刷新双轴核验等级、重钉 `main` 基线与总纲提交、校准计数单位，不做新数学：
  - 累计完成 2 批出题/反例猎手批次，或新入库 6 条探针；
  - `main` 总纲或受引声明指纹变化（出现 `stale` 标记）；
  - 任一核心实验（E0–E4）即将做第二速升格打包前。
- **压缩与一页路线图回合（Proof Compression & Roadmap）**：出现下列任一事件时立即停开新题：
  - 任一核心实验（E0–E4）产出决定性判决；
  - 活跃陈述超过 40 条；
  - 同一概念并存定义超过 3 个；
  - 自上次压缩新增 Lean 超过 3,000 行；
  - 同一引理重复证明 2 次；
  - 连续 2 批出题零决策变化。
- **单批噪声限额**：出题每批不超过 30 题；每轨每次压缩仅保留不超过 10 条承重定理。
- **5 条压缩防造假机械锁**：① 压缩前后陈述指纹集合一致（删除须记入 `dropped` 并由非作者签字）；② 保留定理前提不得变多；③ 公理集不变；④ 探针库全量重放结果不变；⑤ 代码行数与陈述数成对报告。

### 2.4 五大独立 Evaluator、双轴核验等级与十格交换表

1. **五大独立 Evaluator**（不合并为单一总分，用于驱动 MAP-Elites 非支配档案）：
   - **E-Gen（生成器）**：强制规范像非空，见证必须由真实管线从原始 K 线跑出，禁止手搭自由帧替代规范生成。
   - **E-Disc（区分器）**：报告竞争定义首次分叉的最小输入、枚举域、判定函数与计数单位。
   - **E-Joint（联合实现器）**：检查 $\exists h:\operatorname{Generated}_\Theta(h)\land A(h)\land B(h)\land C(h)$ 且联合见证落在同一张见证图内，防止局部证人冒充联合证人。
   - **E-Res（资源检查器）**：检查逐重分账不净额、整数手数格、逐前缀守恒、实成与现金门。
   - **E-Chain（证据链检查器）**：核查 Lean 与 Python 双实现在探针库上是否逐项一致、文档中的数字能否由探针重放得出、陈述指纹是否包含所引定义指纹、公理白名单与 `sorry` 状态，以及离线可达与在线可达双栏分列。
2. **双轴核验等级**：以两个正交维度登记，取代线性档位：
   - 内核维度：`kernel: none | finite | general`
   - 独立复现维度：`independent_replays: 0 | 1 | 2+`（附 `semantic_reviewed: bool`）
3. **有类型带缺口的十格（+ 惰性三元格）交换表**：五种关系 $(T,V,L,X,O)$（时间延拓、视角重述、级别升降、截面合成、操作更新）两两成十格。表头写死：**两两相容不意味着整体可实现。** 遇到高阶障碍（如 E3 同余与割全过仍不可行，或 K4 预算空腔）时惰性开启三元格。

## 3. 物理布局、跨节点同步与存量切割

### 3.1 同仓三段式布局与 5 条防双正本机械锁

基线时未启用合并队列，`main` 保留经典严格保护。五套工作流（`ci`、`devskim`、`formal-math`、`formal-lab` 和路径限定的 `ci-macos`）的分支推送触发器均仅匹配 `main`。**`research/chan` 仅在本地开发；只向经核实为私有的 `research-backup`（`Newchanlun/NewChanlun-research-backup`）推送备份。严禁推送至公开主仓 `Newchanlun/NewChanlun`（`origin`）。** 备份不承担开发、CI 或发布。

- **`main`**：唯一现役线与唯一总纲正本。包含 `AGENTS.md`（单句豁免）、`docs/adr/0080-math-program-two-speed-research.md`、`docs/math-program/MASTER_PLAN.md`、`docs/math-program/legacy-v3.1-frozen.md`、`formal_math/`、`formal_lab/`、`formal/` 及 `tests/test_retired_references.py`（禁入 `math_program/` 机械守卫）。
- **`research/chan`**：独立长期推论容器枝，推送至 GitHub 私有远端作备份，永不整枝合回 `main`。相对 `main` 唯一允许的写面为 `math_program/`，内部组织为 `PIN.md`、`blueprint.yaml`、`exchange/`、`lab/{Structure,CrossSection,Action,Bridge}/`（依次为 A 结构、B 截面、C 行动、D 桥接四轨）、`vault/<稳定ID>/`、`rounds/Rnn/` 与 `run.py`。
- **`origin/wip/fm-pre-research-mirror`**：保留历史预研证据库，不改写既有引用。

**5 条防双正本机械锁**：

1. [ADR 0080](../adr/0080-math-program-two-speed-research.md) 显式修订 [ADR 0004](../adr/0004-generation-constitution.md) 第 47–48 行，定性 `research/chan` 为长期推论容器而非现役线，内容属 [ADR 0012](../adr/0012-inference-layer-document-naming.md) 推论层，不得直作教义或 ADR 依据，同时承接 ADR 0076–0079 适用范围。
2. **单向流**：`main` 定期单向并入 `research/chan`；反向升格只能从最新 `main` 新切分支重写入库并走第二速审查。`tests/test_retired_references.py` 机械禁止 `main` 出现 `math_program/` 路径。
3. **写面隔离**：`research/chan` 相对 `main` 的差异只允许落在 `math_program/`，由 `run.py` 机械校验。
4. **只引用不复制**：`blueprint.yaml` 对 `main` 声明的依赖以「声明名 + 语句指纹 + 提交号」登记，漂移自动标 `stale` 且禁止升格；`PIN.md` 仅钉选 `baseMain` 与本总纲提交号，禁止重写总纲条款。
5. **升格即墓碑**：升格入 `main` 后，研究枝条目改写为 `promoted_to` 并冻结，以 `main` 为准。

### 3.2 跨节点单写多读同步协议

- **权威写端（本机）**：持有唯一 Git 写权与 Lean 4.36.0 单重型核验槽，大日志与 Lake 缓存复用 `/Volumes/AgentStorage` 既有缓存，不复制巨型 Mathlib 依赖。
- **远程轻节点**：独立的枚举分片按输入域分发，按稳定 ID 汇总并在本机重放。节点与模型路由仅在本机配置。各节点都是只读快照消费者，零 GitHub 凭据，仅读源码与运行临时 Python 验算，严禁运行 `lake build` 或 `cargo test`。发往远程轻节点的任务文本须经机械脱敏检查。
- **增量同步流程**：以双方公共基线提交（初始为 `c5f22be38e`）通过 Tailscale 私网传输 `git bundle create "$bundle" "$common..research/chan"`，接收端运行 `git bundle verify` 后发布独立只读快照（不改动正在读取的检出）。轻节点回传「实际源版本 + 读取声明 + 最小脚本 + 预期分离结果」，写端独立重放并追加回执。

### 3.3 `#2753` 降格、8 票切割、R2 交接与台账铁律

- **台账铁律**：`formal_lab/ledger.jsonl` 当前全部 **2,411** 条记录（2,327 `proved` / 80 `refuted` / 4 `open`）及其全部内嵌 `source` 票号（`#2634` 2,293、`#2756` 211、`#2753` 208、`#2761` 165、`#2763` 95、`#2762` 69、`#2493` 67、`#2755` 47、`#2760` 39、`#2633` 2、`#2770` 2）**只增不改**；关票或降格图均不得删除、改写历史来源字段。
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
| `#2634`（小模型出题环） | 号留、机制迁研究枝 | 第 31 批 PR（`#2800`）收口后冻结票内刷引理；2,293 条台账来源不动；在 `research/chan` 重塑为反例与联合可达性猎手。 |

## 4. 事件驱动执行拓扑与五炮启动实验（E0–E4）

### 4.1 波次流转拓扑

- **Wave 0（基建与正本落地）**：
  - **Wave 0a**：本总纲、`legacy-v3.1-frozen.md`、`ADR 0080`、`AGENTS.md` 单句豁免与 `tests/test_retired_references.py` 守卫经非作者独审与 Shipping 合入 `main`。
  - **Wave 0b**：建 `research/chan` 并推送 GitHub 私有远端；抢救并归档既有 Python 移植与四轮探针入 `vault/`；搭建 `blueprint.yaml`、`exchange/matrix.yaml` 与 `run.py`（含 5 大 Evaluator 与 Mac 单重型 Lean 互斥锁）；跑通正例与 3 个故意失败夹具（换原枢身份、局部证人冒充联合证人、文档数字漂移），通过增量 `git bundle` 同步只读快照给远程轻节点。
  - **Wave 0c**：在 `#2753` 与相关票登记切割、冻结与迁出指针，完成 R2 三项交接登记。
- **Wave 1（底盘定型）**：Wave 0b 全绿后立即并行点火 **E0** 与 **E1**（E1 最终见证清单在 E0 判决后冻结）。任一产出判决立即触发 Proof Compression & Roadmap；E1 判决解锁 E2、E3；两者均出判决即全面进入 Wave 2。
- **Wave 2（横纵与资源并进）**：并行点火 **E2** 与 **E3**；E2 出判决立即解锁 **E4**。E2/E3/E4 均有首轮读数后立即触发首次全链跨轨联测（同一原始生成路径 → 双合法视角 → 截面合成 → 单一资源账，定位最早失败点）。
- **Wave 3（收口与首批升格）**：执行集中 Correction Pass 与最终 Proof Compression & Roadmap，仅对语义稳定、全机械门通过的纯数学命题包发起第二速升格 PR，不达标不强行升格。

### 4.2 五炮决定性启动实验

| 炮序 | 触发前置 | 核心对象与四轮输入 | 预注册竞争臂与核验要求 | 判决对路线的改写 |
|---|---|---|---|---|
| **E0 一类点可达性与选锚时钟** | Wave 0b 绿 | 承接 `formal_lab/ChanLab/Proved/Maximality/{CanonRowA,LedgerC,ForcedB}.lean` 与四条底层不可达定理 + `FP-1251` 深度 1 阳性见证（暂不动 `Chan/Defs` 公共字段） | 原样 `firstPoint` + **四臂竞争**：C 账本 / 强制 B / 退段改账 / 原账全合法起锚（含 `FP-1251`）；并行对照第 37 课第三点「同拍跨 `origin` 读」vs「严格先行」两臂。输入覆盖 827,976 条折线、`FP-1251` 与 FM-60 可核原典判例（排除 `market_only` 均线例 FM60A-003）。 | 找到参数无关的选锚与时钟律则锁定工作规则且零公共字段改造继续推进；否则明确定位 `firstPoint` 门为教义裁定，E3 行动目录先不含一买。出判决即刻触发压缩与一页路线图。 |
| **E1 表示定理：序锥图册** | Wave 0b 绿（与 E0 并行） | 承接 `HULL-339`、`HULL-771x2`、`ROUTE-123`、`ZZONE-123`、`ZZONE-159`、`NINE-9`、101,042 条折线穷举与 `FixedWeights.md` 47,532 项比较 | 本机单重型 Lean 槽逐一重放 Python 见证，核验通过的升至 `kernel: finite`；验证规范比较轨迹序锥图册上离散输出不变、折返量等指定力度线性；保留「规则切点（主对照）」vs「极值定界（竞争臂）」；来源写成旁函数与正确性引理。 | 成立则将全计划「单元」正式定型为序锥图册，不预枚举 $2^k$ 凸片、不动 `Seg`；任一探针出现 Lean 与 Python 不一致则立即降级停用 Python 移植先校准。出判决即刻解锁 E2 与 E3。 |
| **E2 来源条码与拍的闭包** | E1 判决 | 承接 `src/newchan/a_persistence_barcode.py`、87,380 条路径实测（含 `[3,0,3]` 修复与 `2061524`/`2062514` 反例）及 `MixedEntry` 136 类下界 | 将修正后两条条码恒等式推过 Lean 内核；搜寻「逐标的段表与来源全同、等权篮子规范塔不同」最小见证；测 `MixedEntry` 下界最小必要字段。 | 恒等式入内核直接结案 `#2765` 问题；找到篮子分叉见证即坐实横向递归必须在原始带上合成后再分解，废除「在拍上合成」。出判决即刻解锁 E4。 |
| **E3 多重赋格与行动资源** | E1 判决（与 E2 并行） | 承接 `CONTEXT.md` 第 29 行、`Controls.lean` 第 16–80 行、ADR 0076/0077、离散 Tanaka 与 R2 期权换到期日实验 | 建小容量整数共同配额判定器（逐重分账、手数子格、逐前缀守恒、回执/不可行证书）；检验「可行 ⇔ 同余 + 割」；分列 $\forall k\exists a$ 与 $\exists a\forall k$；$A_\forall$ 只作报告分类。 | 等价成立即锁定唯一相容性判据；出现双条件全过仍不可行实例即在交换表惰性开启第一个三元格。 |
| **E4 折叠恢复与 K4 拓扑** | E2 判决 | 承接 `roleProbe`、预算神经复形 $\partial\Delta^m$（空腔 $[a(m-2),a(m-1))$）、`docs/architecture/k4_reconstruction_research.md` 4 套冲突映射与 Au/Oil 相位共享反例 | 三步实验：① 零数据静态核对 4 套冲突顶点映射；② 合成价格带植入折叠恢复；③ 真实数据验证。对照裸覆盖交与带对象/前缀/相位的交。 | 未触发三条否证条件（出现 E–C 边、折叠泛滥、换代理不稳健）则保留该观察域上的折叠模型；否则撤回该模型的经济四分猜想，K4 仅保留代数割圈对偶。 |

## 5. 基线事实复现命令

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

# FM-60a 原典判例材料（#2324）

先按判例号在 `inventory/cases.jsonl` 查出处和缺项，再按用途读取行情或作者陈述。两层证据各有边界：行情窗口重算日期和点位，作者陈述说明原文如何定性。结构回归所用的定义、补充前提、输入和预期结果由 FM-60b 另行指定。

| 产物 | 内容与来源 |
|---|---|
| [清点表](inventory/cases.jsonl)与[分类表](inventory/classification.jsonl) | 61 例全量索引。清点表沿用 [`2dc183e067`](https://github.com/Newchanlun/NewChanlun/tree/2dc183e067/fm60a-inventory) 初始状态，四分类表沿用 [`1febae9ef1`](https://github.com/Newchanlun/NewChanlun/tree/1febae9ef1/fm60a-kernel) 当时状态。可用数据以本目录两个交付子集为准。 |
| [甲批行情](market/cases-digitized.jsonl) | 从 [`818a679b02`](https://github.com/Newchanlun/NewChanlun/tree/818a679b02/fm60a-batch-a) 原样挑出 001–006、029、038、049、055、056、059 的 12 条记录与 19 个窗口文件。原 [取数脚本](https://github.com/Newchanlun/NewChanlun/blob/818a679b02/fm60a-batch-a/fetch.py) 和 [切窗脚本](https://github.com/Newchanlun/NewChanlun/blob/818a679b02/fm60a-batch-a/build.py) 留在证据分支；[清单](market/raw-manifest.json)保留相应原始来源记录与窗口摘要，不含原始下载。 |
| [作者陈述库](author-statements/kernel-cases.jsonl) | `1febae9ef1` 原件，011、012、020、021、026、027、028、031、043 共 9 例、72 条陈述、80 条引文。[定点复审及条件核销](https://github.com/Newchanlun/NewChanlun/issues/2324#issuecomment-7181303656)。读法见[格式说明](author-statements/SCHEMA.md)。 |

按条读取作者陈述时，同时沿依存关系和限定关系补齐语境。含传递依存后有 12 条为硬证据、42 条为混合、18 条为二级；需要提升二级材料时走 #2336。行情取样的时区、周期、复权和数据来源逐窗口登记，前复权值绑定取数时刻。点位未落入相应 K 线范围的记录保留，核对通过指重算一致，并不指每个原文点位都在 K 线内。证据分支未逐一核对数据接口许可，复用窗口须按相应来源许可处理。

## 留在证据分支的材料

- 乙批 [`8cebba511c`](https://github.com/Newchanlun/NewChanlun/blob/8cebba511c/fm60a-batch-b/probe.md) 未找到 2007–2008 年上证目标分钟线，只有探测记录。18 例纯实盘待补为：上证分钟 15 例、权证 007/008、三只个股日期 061。并非 18 例都缺分钟线。甲批另两例 009/010 缺中国人寿 5 分钟线，009 的日线旁证未纳入；这两例另列为兼有行情与内核需求，与下述 20 条旧格式记录重叠。
- 20 条旧格式记录与 9 条整理者建模草稿继续隔离在 `1febae9ef1` 的证据分支；主干候选只保留它们在清点表中的索引状态。分类表里的判例可能横跨行情与内核两种用途；5 例不可回归仍留索引。
- 105:518（052）带条件且行情待补；108:178（058）不可回归；081:30（031）已有作者陈述，0.08 点差尚无相应分钟行情核对。

## 本地核对

从仓库根目录运行。三个脚本只需 Python 标准库与 Git，不取行情、不调用 Lean。分别核对清点表、行情窗口与重算值，以及逐字引文、陈述结构和等级；退出 0 表示对应机检通过。历史 790 行准入表与当前入库表逐字节相同，语料和准入表自身的身份由门 11 核对。

```sh
python3 -I formal_math/sources/cases/fm60a/inventory/check.py
python3 -I formal_math/sources/cases/fm60a/market/check.py
python3 -I formal_math/sources/cases/fm60a/author-statements/check.py
python3 -I formal_math/verification/gate11/check_admit_identity.py
```

这些脚本不进入七步 Lean 门禁。主干候选分支须用 `decl/` 角色；`formal_math/sources/cases/` 由预检纳管，不进入 Lean 取料或声明锁。

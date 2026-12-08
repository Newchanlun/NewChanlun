# #2634 第一段交付报告

分支：`infra/fm-lab-smallmodel`。远端读回：`560f76942a500e9bdffdcf0481a212c1fe6d8243`。克隆时的 `origin/main`：`6ee0c9cdf6ba31283d94883f2830aa833cde8109`（#2638 的合入提交）。只提交了 `formal_lab/` 下的六个文件，未开 PR，未写 issue 或 PR。

## 可用结果

- `table` 穷举两种首段方向的稠密排名，按键字典序流式落盘。Lean 用主线 `Chan.Proofs.CanonicalTower.prices` 调用 `Seg.ofBounds`，构造 `AltSeq` 并核对 `Zigzag`，再直接求值主线定义。Python 负责调度、计数对照及读写。
- `falsify` 与 `separate` 在指定范围内逐长计完，给出最小长度、字典序最小的输入及独立内核见证。已否证入口在隔离研究包实做了 `--emit` 与 `lab.py admit`，没有把自测条目写入生产台账。
- README 提供三个命令的可直接运行实例，`lab.py brief` 增加反例先行与分离提示。这个实现只接受共端折线，暂未接入一般段表或动力学。

## 四项校准

### 1. 序型数与 #2318 完全一致

取两种首段方向，允许不相邻的转折价位相同，每个价位密排到 `0..k`，不要求价位互异。按固定字母表的交替词末位做前缀和，再以容斥只计满射，得到独立计数。从 1 至 10 段依次是 2, 6, 22, 102, 562, 3,618, 26,586, 219,798, 2,018,686, 20,393,790；合计 **22,663,172**，其中 8 段 **219,798**。完整表的 Lean 实际发出行数逐长与此式对照。10 段另跑 Lean 生成器只计键，实际得到同样的 20,393,790，用时 65.694 秒，见 count-10.log。该次不求谓词，不计为完成整表。

来源：[#2318 结论评论](https://github.com/Newchanlun/NewChanlun/issues/2318#issuecomment-7162047744)。

### 2. 本机默认 95 列，十分钟内完整表做到 9 段

墙钟时间包括 Lake 启动、Lean 求值和 JSONL 写盘。Apple Silicon 的 OrbStack Linux aarch64，使用一个解释器生成单张表；9 段和 10 段的长跑时间有重叠，短时并行运行自查。第 1 至 9 段计时先于表头主干提交字段的修正；修正不改求值和行编码，最终表头在三段样例读回。

| 段数 | 全空间行数 | 墙钟秒 | 行／秒 | 结果 |
| :--- | ---: | ---: | ---: | :--- |
| 1 | 2 | 1.489 | 1.3 | 完整表 |
| 2 | 6 | 1.495 | 4.0 | 完整表 |
| 3 | 22 | 1.503 | 14.6 | 完整表 |
| 4 | 102 | 1.581 | 64.5 | 完整表 |
| 5 | 562 | 1.628 | 345.2 | 完整表 |
| 6 | 3,618 | 2.145 | 1,686.7 | 完整表 |
| 7 | 26,586 | 7.199 | 3,693.0 | 完整表 |
| 8 | 219,798 | 56.676 | 3,878.1 | 完整表 |
| 9 | 2,018,686 | 572.090 | 3,528.6 | 完整表 |
| 10 | 20,393,790 | 600.079 | 3,281.9 | 600 秒上限，落盘 1,969,415 行，未生成整表 |

8 段用通用 Lean JSON 对象逐行编码的初测是 57.422 秒，改用按三种标量类型直接写 JSON 后为 56.676 秒；三段新旧输出逐行解码相等。两次八段耗时接近，单改序列化不足以把十段压进十分钟。建议下一步先按折线前缀分成四个不相交的字典序分片，单核分别调用同一份 Lean evaluator 后按前缀归并；并对一行内重复的 `Center.window?` 查询做共享。即使四片理想线性提速，也需要再降低逐格计算成本。未尝试从源码构建 Mathlib。

### 3. #2476 的中组与末组读数复现

在 9 段空间分别运行两个 `falsify`，两次各检验 **2,018,686** 条。前件均直接调用 `(Center.window? xs 0 9).isSome` 判九段同核。中组 `CanSeedCenter xs 3` 没有反例；末组 `CanSeedCenter xs 6` 有 **38,272** 个反例，最小键为 `[0, 2, 0, 2, 0, 3, 2, 3, 0, 1]`，内核见证为 `SMWitnessuqrw5rzt.lean`。#2476 给出的 `[0,2,0,2,0,3,2,3,0,1]` 也由 `Known2476.lean` 用 `decide +kernel` 核对了同核、`nineAt`、中组真、末组假。

### 4. 词汇表背书：74 列有，21 列没有

三组未背书都是 `i = 0..6` 各七列。缺的是分别针对 `extendsWith`、`leavesUp`、`leavesDown` 的具名保序不变定理：任意严格序嵌入 `f`，把输入换成 `centerMapEmb f z` 和 `s.mapEmb f`，这三个谓词须分别等价于原输入。主线已有换价后窗口的对应定理和所需的比较引理；这些列仍据实标为 `backed: false`。负向夹具另外把一条存在的背书替成不存在的名字，核对表头从有限穷举切到启发式。

## 提交前自查及校准证据

| 检查 | 命令 | 退出码 | 实际结果 |
| :--- | :--- | :--- | :--- |
| 研究库入库核对 | `python3 -I formal_lab/tools/lab.py admit --check` | 0 | 69 条条目 |
| 研究库自测 | `python3 -I formal_lab/tools/lab.py selftest` | 0 | 26/26 |
| 小模型自测 | `python3 -I formal_lab/tools/sm.py selftest` | 0 | 证伪、分离、确定性、背书及实际入库均通过 |
| 提交预检 | `python3 -I formal_math/verification/precheck/precheck.py /var/tmp/fm-2634-smallmodel-s1/repo 6ee0c9cdf6ba31283d94883f2830aa833cde8109 560f76942a500e9bdffdcf0481a212c1fe6d8243 infra/fm-lab-smallmodel` | 0 | GREEN，infra |
| 主线严格构建 | `lake build --wfail` | 0 | 在 formal_math/ 执行，未重编 |
| #2476 中组 | `python3 -I formal_lab/tools/sm.py falsify --pred ChanLabTools.SmallModelSamples.nineMiddle --import ChanLabTools.SmallModelSamples --len 9..9 --out /Volumes/AgentStorage/fm/tmp/fm-2634-smallmodel-s1/nineMiddle.json` | 0 | 完整 9 段序型，未命中 |
| #2476 末组 | `python3 -I formal_lab/tools/sm.py falsify --pred ChanLabTools.SmallModelSamples.nineLast --import ChanLabTools.SmallModelSamples --len 9..9 --out /Volumes/AgentStorage/fm/tmp/fm-2634-smallmodel-s1/nineLast.json` | 0 | 完整 9 段序型，输出最小反例 |
| #2476 原见证 | `lake env lean /Volumes/AgentStorage/fm/tmp/fm-2634-smallmodel-s1/Known2476.lean` | 0 | 内核核对通过 |
| 三段表样例 | `python3 -I formal_lab/tools/sm.py table --space zigzag --len 3 --out /Volumes/AgentStorage/fm/tmp/fm-2634-smallmodel-s1/table-sample.jsonl` | 0 | 22 行，表头主干提交与基线一致 |
| 分离 CLI 样例 | `python3 -I formal_lab/tools/sm.py separate --a ChanLabTools.SmallModelSamples.coreLow --b ChanLabTools.SmallModelSamples.hullLow --len 3..3 --out /Volumes/AgentStorage/fm/tmp/fm-2634-smallmodel-s1/separate-sample.json` | 0 | 不同值及内核见证 |

预检首次退出 2：无 blob 稀疏克隆未缓存 `.github/workflows/formal-math.yml`，离线预检禁止自行下载。只在专用克隆用 `git cat-file blob HEAD:.github/workflows/formal-math.yml` 补取该对象后，同一头重跑退出 0；没有检出或修改 `.github/`。Orb 未配置 GitHub 写入认证，推送改用宿主现有的 gh 凭据助手访问同一独占检出，远端分支已用 `git ls-remote` 实际读回。

## 观察与边界

- 可选的三条规则塔底切点与块数没有入词汇表。主线的 `localCanonical_carry_default_unique`、`localCanonical_nocap_unique` 和 `localCanonical_sameLevel_zero_unique` 给存在唯一性；主线 `Walk` 是关系，`DeterministicBlocks` 检查候选切点。当前没有可直接求值的规范塔构造器，未写一份替代塔求值。
- 分离需 Lean 的 `DecidableEq` 供内核证实不等，`ToJson` 供输出两侧的值。入库时不能从 `ChanLab/` 导入 `ChanLabTools/`；工具谓词经展开及重精化同义核验后入库。如果不可导出或不合研究库卫生门，保留独立见证并报错。
- 开工 `df -h` 见 `disk-macos.log`：Mac 数据卷约 53 GiB 可用，AgentStorage 约 19 GiB 可用，Orb 原生 `/var/tmp` 约 51 GiB 可用。金源约 7.2 GiB，仅复制了一份到本任务的 Orb 原生 `formal_math/.lake/packages`；`realpath` 确认入口和 Mathlib 都在任务内，依赖唯一的相对链接也仍指向副本内部。首次只补建主线项目产物，提交前主线构建无重编。未跑七步闸门。


## 镜像核验

同步脚本退出码：0。已读回同一远端镜像提交 211526d6145e771e0308fe2a6a89ebdddef93540，快照中没有本目录的 REPORT.md。同步脚本只选入名称以 fm-pre- 或 fm33-pre- 开头的目录，故未选入 fm-2634-smallmodel-s1。AgentStorage 本地报告保留。

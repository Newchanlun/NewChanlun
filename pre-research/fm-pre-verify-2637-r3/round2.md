# PR #2637 第二轮独立核验

**PASS+NOTES**。七处源码说明、四处指定正文返修与绑定头的七步闸门均核符。观察见末节。

核验者：gpt-6.2-astra，xhigh。开工时远端 PR 头为 05352f98e8ecba6f5c013ce3e626a69a597daea4，分支 audit/fm-w4-wave2，角色 audit。

* head_sha：`05352f98e8ecba6f5c013ce3e626a69a597daea4`
* base_sha：`6ee0c9cdf6ba31283d94883f2830aa833cde8109`
* base_branch：`main`
* git patch-id --stable：`2bbc9afae24d17fbce41234fae58a4bacefef619`

Mac 数据卷余 53 GiB，外置卷余 19 GiB，Orb 的 /var/tmp 余 51 GiB。发任务时的正文与开工时一致，13063 字节，SHA-256 759802490f7eed07799dd823d12f1156113b1999daec66f217e530665e420269。
## 第 1 项
运行 47982611375，作业 147195273334，事件 pull_request_target，formal-math-pr 的 app.id 为 15368，completed/success。gate.log 的 preflight、trusted、base、head 均与绑定匹配；隔离检出独立解析的 runner 对象为 ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0。七步均 GREEN，第 1 步 role=audit，第 7 步 168 个模块、3664 条锁行。

[托管运行 47982611375，作业 147195273334](https://github.com/Newchanlun/NewChanlun/actions/runs/47982611375/job/147195273334) 的原始结果行：

```text
FM_CI PREFLIGHT_OK mode=pr base=6ee0c9cdf6ba31283d94883f2830aa833cde8109 head=05352f98e8ecba6f5c013ce3e626a69a597daea4
FM MODE baseline trusted=6ee0c9cdf6ba31283d94883f2830aa833cde8109 base=6ee0c9cdf6ba31283d94883f2830aa833cde8109 head=05352f98e8ecba6f5c013ce3e626a69a597daea4 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=6ee0c9cdf6ba31283d94883f2830aa833cde8109:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.4s role=audit
FM STEP 2 fetch GREEN 1.8s 受信 840 个文件，内容 168 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 6.9s binary=/home/runner/work/_temp/fm-gate-r7GUZz/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.2s 168 个文件头
FM STEP 5 shape GREEN 266.8s 168 个文件分 41 组库导入，6829 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 270.1s 168 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 9.2s 168 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=6ee0c9cdf6ba31283d94883f2830aa833cde8109 head=05352f98e8ecba6f5c013ce3e626a69a597daea4
```

## 第 2 项
返修五文件七处全是注释；两份 raw -z 差分各 2209 字节，cmp 通过，绑定差分的 15 条路径全是 formal_math/Chan/Audit/ 下的新增项。两个父提交依次是返修头和绑定基线。重算 patch-id 为 2bbc9afae24d17fbce41234fae58a4bacefef619。

## 第 3、4 项：七处原句对照与内核实算

从第一轮评论第 1 至 7 条提取替换文字，在绑定头逐句匹配。以下路径均相对 `formal_math/Chan/Audit/`。Orb 内用 Lean 4.36.0 和独占依赖副本构建所需模块；外部导入先通过 Lake 的 `--no-build` 检查。以下读数均另以 `decide +kernel` 核过。

1. `Separation/Fm83Turn.lean:492`：「附录第 3 条。前缀截至时点 12，此时大级账本还没有完成块。加入后缀后，大级账本给出相邻的上涨块和盘整块，回看交界为时点 12。上涨块末段实价由 4 到 10，盘整块首段由 10 到 5；指定输入的三个终结标签均为假。」
第 3 项相同。第 4 项相符：前缀有 13 个价格样本，层 1 账本完成块数为 0；延拓账的两块为 [0,8)、[8,11)，分类依次为上涨、盘整。交界两段的（起时、止时、入价、出价）为 (7,12,4,10)、(12,13,10,5)。指定比较窗下三个终结标签依次为假、假、假。

2. `Separation/Fm83Windows.lean:9、11`：「FM-83：B-19 的同行情分解对照与 B-18 的两个终结实例」 「B-19 的两臂共用行情、段表与切点 [0,9]，只改变首枢覆盖。B-18 的独立离开例用第一臂追加 11；直接反转例另用 W16 的行情、规则和前后帧。两例不是保持同一输入的对照。」
第 3 项标题与说明均相同。第 4 项相符：两臂从同一 `history` 得到同一段表，两行切点均为 [0,9]。两臂首枢覆盖分别为 [0,3)、[0,4)，末枢均为 [5,8)。短枢臂用 `anySeededRule`，追加 [11] 得独立离开标签；W16 的第二个价是 3 而非 2，另用 `witnessRule`、`directAnalysis` 的前后帧，后缀为 [8,9]，反向三类标签为真。

3. `Math/Fm83Return.lean:36`：「见证使用 `sameLevelRule 0 noCapRule`。第 0 层按恰好三段成核判块，高于第 0 层不收块；作为低层参数传入的 `noCapRule` 在这里没有可达层。」
第 3 项相同。第 4 项相符：`sameLevelRule` 仅在自然数层号小于目标层时调用子规则；目标层 0 不存在这样的层号。目标层要求右端恰为左端加 3 且窗口能成核，高层返回无分。对 `bookT []` 从 0 起枚举块尾，层 0 得 [3]，层 1 得 []。

4. `Math/Fm83Return.lean:48`：「按 `i` 与 `i+1` 取两个端价，各自越界时取 0，再构造单步段；`observedFrom` 只枚举有对应样本的下标。」
第 3 项相同。第 4 项相符：两个端价分别经 `getD 0`；空表从 0 起得到 (0,0)，单样本 [5] 得 (5,0)。`observedFrom` 枚举长度为 `h.length - 2 - j` 的自然数范围；在 [5,6,7,8,9] 从 1 起只得到两段，端价为 (6,7)、(7,8)。

5. `Separation/Fm83Turn.lean:25`：「`rank` 只在 `i+3≤j≤xs.length` 且 [i,j) 内有可成核三段时给 `some 0`，否则给 `none`；`confirmed` 恒假。」
第 3 项相同。第 4 项相符：定义枚举的成核起点是从 i 到 j−3，另有长度和右界约束，`confirmed` 直接返回假。四段输入 `steps0_hW1` 的下标 1 能成核；固定左端 0，右端 4、5、2 的评分依次为 `some 0`、`none`、`none`，右端 4 也未确认。

6. `Math/Fm84B31.lean:45`：「B-31：指定行情上，中枢核为 [12,14]。向下离开力度为 9，后续样本回核；向上离开力度为 4，余下的价格段从 16 到 15，终点仍在核外。」
第 3 项相同。第 4 项相符：点 K 线经 `klineOverlapBase` 抽取价格段。核为 [12,14]，`observations` 为 (9,4,真,假)，第 6 号样本 13 在核内。上离之后恰余一段，原始下标 8 到 9，入价 16、出价 15，终价高于 14。

7. `Cases/Fm85AuthorCases.lean:9`：「第 54 课取陈述库的 18.5 元起点、触边等式和不触核关系，另选与它们相容的整数分值补全端点次序，构造局部折线。」
第 3 项相同。第 4 项相符：陈述库 FM60A-026 的 AS1、AS2、AS5 分别给出两处等式、18.5 元标尺与回试不触核；见证取 1850 分、g2=d1=1848、g4=d2=1846，d3 至 g3 为 1844 至 1847。将 d4 从 1843 单独改为 1845，它与 d3 的次序反转，两窗口的核仍为 [1848,1849]、[1848,1848]，离开段号仍同为 4。这些关系没有决定完整的整数价序。

## 第 5 项：正文四处返修与两个新章节

* 第 8 条：正文第 18 行的票与组由「#2630，B-24」改为「#2630，B-24、B-32」。第 9、10 条：保留原段，在现第 37、42 行各补入一段。第 11 条：在第 43 行替换原段内两句，其余说明保留。四段目标文字均与第一轮评论逐字匹配。
* 第 78 行：[第一轮评论](https://github.com/Newchanlun/NewChanlun/pull/2637#issuecomment-7505231173) 绑定头 `e0b11622d5113a07ed7ac698a15b4511e9d2dd8d`、基线 `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`，核验者为 gpt-6.2-astra，结论 BLOCK。原评记有七步绿、15 个模块构建通过、49 条公开定理逐条审查和 49 次公理输出。原评阻断为第 5 项的七处源码文档和第 6 项的四处正文，没有定理陈述或证明返修。B-20 的两个证书分别为主档与严格档的分离、全称式的反例；B-17 未对照早晚两种保证，B-22 未检验非背驰类向上，B-37 未做实际终结层。这些表述与原评一致。
* 第 80 行：`c254192782643cdd938e23afc22132d9a442b33b` 相对首轮头的五文件依次按 Turn、Windows、Return、B31、AuthorCases 计为 2、1、2、1、1 处，总计新增 8 行、删除 9 行。Turn 从 530 到 529 行，15 文件从 2522 到 2521 行。以三份草稿提交逐个取文件字节比较，第一轮 9 个完全相同，现为 7 个：Fm83TrendKind、Fm84B37、Fm84EmptyTower、Fm84M14、Fm84BasesAndRules、Fm84Pending、Fm84TiedCuts。退出相同集合的只有 Fm84B31 和 Fm85AuthorCases，各只有本轮的一处文档差异。
* 第 81 行所述第 8 至 11 条的动作与上述正文差分一致。第 82 行：读到主控返修执行时对绑定头 15 个路径逐一比对 blob，并把同一组路径转换为 15 个模块名一起交给 `lake build --wfail`；原始输出为 `bad=0 n=15`、`Build completed successfully (2243 jobs).`、`rc=0`。这与此前只指定五个返修模块的那次构建是两次执行。
* 第 86 行：#2638 合入时间为 2026-12-08 03:36:02 UTC，首轮评论发表于 03:52:15 UTC。提交 `6ee0c9cdf6ba31283d94883f2830aa833cde8109` 相对旧基线仅新增 31 个 `formal_lab/` 文件、修改 `.github/devskim-reviewed-1488.json`，无 `formal_math/` 变更。追平是一个双亲提交，双亲依次为返修提交与该基线。追平后 15 个路径全为新增，2521 行新增、0 行删除；补丁标识与第 2 项一致。

## 第 6 项与继承范围

七处替换没有新增「课号:行号」引文。仅 Turn 少一行，正文第 80 行明确标出旧表所属时点和新总数；49 个公开 `theorem` 的陈述、证明与首轮逐字节不变，未检出返修使首轮放行项失效。沿用第一轮评论在旧头对各定理的陈述、证明、公理、输入来源、手构对象及适用范围的结论；新头七步与本次改过的说明按本轮证据判。

## 观察

正文第 27 行还兑现了原有的待补链接。目标是 [#2631 的见证起草与核验评论](https://github.com/Newchanlun/NewChanlun/issues/2631#issuecomment-7504312631)，不是源码变更，也没有改变四处指定返修的内容。正文第 73 行仍保留首轮开始前的派审说明和旧头；两轮结果分别见第 76 行起的记录和本评论。

发评准备时远端 `main` 为 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`；本轮基线不更换。

[本轮镜像报告与证据](https://github.com/Newchanlun/NewChanlun/tree/0635f1709a33946255d11463b61fb9a7ec31e6a9/pre-research/fm-pre-verify-2637-r2)


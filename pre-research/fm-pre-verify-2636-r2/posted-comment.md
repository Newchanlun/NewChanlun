**BLOCK。** 第一轮要求的四处源码和五处正文均已照改；本轮七步闸门全绿。第 5 项仍有三个可复核的事实错误，都在 PR 正文「第一轮独审与返修」一节。只需订正正文。

核验者：非作者独立工位，`gpt-6.2-astra`，推理档位 `xhigh`。角色 `audit`。

```text
head_sha    dc50ea726ed52eeab5741b63b15dc9564ddc0634
base_sha    6ee0c9cdf6ba31283d94883f2830aa833cde8109
base_branch main
patch-id    c1a62dbd8ad05348e9dd7ea086e6016152114eee
```

### 第 1 项：托管七步通过

[运行 47980708045，作业 147189055464](https://github.com/Newchanlun/NewChanlun/actions/runs/47980708045/job/147189055464) 的事件为 `pull_request_target`。按上述头查到的 `formal-math-pr` 是同一作业，`app.id=15368`，`completed/success`。在独立稀疏检出对绑定基线执行 `git rev-parse <base>:formal_math/verification/runner/run.py`，结果与下面的 runner 对象号相同。以下为作业日志的结果行：

```text
FM_CI PREFLIGHT_OK mode=pr base=6ee0c9cdf6ba31283d94883f2830aa833cde8109 head=dc50ea726ed52eeab5741b63b15dc9564ddc0634
FM MODE baseline trusted=6ee0c9cdf6ba31283d94883f2830aa833cde8109 base=6ee0c9cdf6ba31283d94883f2830aa833cde8109 head=dc50ea726ed52eeab5741b63b15dc9564ddc0634 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=6ee0c9cdf6ba31283d94883f2830aa833cde8109:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.4s role=audit
FM STEP 2 fetch GREEN 1.7s 受信 840 个文件，内容 172 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 7.0s binary=/home/runner/work/_temp/fm-gate-2EZTrq/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.1s 172 个文件头
FM STEP 5 shape GREEN 250.6s 172 个文件分 38 组库导入，6760 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 273.1s 172 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 9.3s 172 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=6ee0c9cdf6ba31283d94883f2830aa833cde8109 head=dc50ea726ed52eeab5741b63b15dc9564ddc0634
```

### 第 2 项：返修没有夹带其他改动

逐块读取第一轮头 `3d41ce2a` 至返修提交 `5fcbf7e0` 的补丁，只有下列四个文档串，增加 4 行、删除 5 行。对 `d5c0e1ae..5fcbf7e0` 和 `6ee0c9cd..dc50ea72` 分别取 `git diff --raw -z --no-renames --no-abbrev`，两份都是 2906 字节，逐字节相同。绑定基线到头仅新增 `formal_math/Chan/Audit/` 下 19 个文件；没有修改既有文件。两组各自重算的稳定补丁标识都等于上面所列值。定理陈述和证明没有变化。

### 第 3、4 项：四处源码逐句符合第一轮要求，四句也各自符合见证

以下路径相对 `formal_math/Chan/Audit/`。四句分别与第一轮评论第 1 至 4 条的替换全文匹配。在 Orb 用预编译依赖和 Lean 4.36.0 做了四组 `decide +kernel` 检查，结果如下。

1. `Cases/SegmentStandardizationCase.lean:16`：「完整点价行情经主干老笔规则生成八笔。取已识别的前六笔时，第一段已确认；在原始行情刚到 44 的那根 K 线上，只识别出五笔，下一根到 53 后才识别出第六笔并确认第一段。」对原始 K 线前缀分别消包含、成老笔并取段：前 26 根末价 44，五笔，只一条开放段；前 27 根末价 53，六笔，首段已确认、次段开放。全表八笔，取其前六笔时首段以 `noGap` 确认。两种截取口径都相符。
2. `Math/SegmentBoundaryRefutation.lean:21`：「将端点价放大四倍，在每对端点之间插入三根点 K 线。相邻端点不等时，插值严格单调；本文件的八笔见证从底向上起笔，两翼位于相应极值的内侧。」按定义把累加列表反转后，相邻端点 a、b 之间四步的价差都为 b−a。八笔见证起首三价为 1、0、8，最后三价为 14、4、5。退化输入 `risingChainBars 0 [0]` 的七价为 1、0、0、0、0、0、1，零笔。相符。
3. `Separation/Fm80UpperScan.lean:24`：「用底层段表复现既有反例各价格区间的十倍缩放。」对塔产生的上层区间和 `ceS0_P1P2` 的十个区间逐项比较，两端分别恰为原值乘 10；例如 [0,1] 变为 [0,10]，[2,3] 变为 [20,30]。旧扫描器命中位置 6。相符。
4. `Separation/Fm82SecondBuy.lean:100`：「检查一买，从分解的已完成次级段表中取紧随其后的两段，检查方向依次为上、下，再读三个末价；不调用版本四信号。」第 103 至 110 行在 `cut-2` 检查一买，从 `d.steps` 取反弹与回试，验方向，再读三个末价；没有调用版本四的二买判定。已完成次级段是主干 `Chan/Defs/Signal/Phase.lean:36` 对输入的约定。两组回试分别返回 (14,17,13)、(14,17,15)；缺段、方向不合和切点不足均返回 `none`。相符。

### 第 5 项：五处正文已照改，返修记录有三句失实

将首轮 9462 字节正文、本轮 13412 字节正文和首轮评论并读。第 5、6、7、8、9 条给出的新文字，依次在本轮正文第 37、41、45、46、47 行逐字匹配。以下是全部阻断句及建议替换全文。

**1. 正文第 95 行：与草稿逐字节相同的是 13 个文件。**

原句：这四个文件现在与草稿的差别是被删的 `set_option` 行（前三个中的两个有）加这四处文档串；其余 15 个文件仍与草稿逐字节相同。

替换：与三份草稿相比，`SegmentStandardizationCase.lean` 和 `SegmentBoundaryRefutation.lean` 各删了 2 行 `set_option`，并各改一处文档串；`Fm80UpperScan.lean` 和 `Fm82SecondBuy.lean` 只改了文档串；`SegmentRuleSeparation.lean` 和 `Fm82Oscillation.lean` 分别只删了 14 行和 1 行 `set_option`。其余 13 个文件与草稿逐字节相同。

**2. 正文第 96 行：五项要求是三处替换、两处补写。**

原句：正文：「这些见证没有说的事」一节按评论第 5 至 9 条替换了两句、补了三句。

替换：正文：「这些见证没有说的事」一节按第一轮评论第 5、7、8 条各替换一处，按第 6、9 条各补写一处。

**3. 正文第 98 行：本机返修构建漏列了一个直接导入方。**

原句：主控在本机把改过的四个模块连同导入它们的模块带 `--wfail` 重编通过。

替换：主控在本机对改过的四个模块及三个导入方 `Fm82WeakSafety`、`Fm82BottomThirdSell`、`SegmentRuleSeparation` 运行 `lake build --wfail`，退出码为 0。另一个直接导入方 `Fm82Oscillation` 不在这次本机构建的目标或导入闭包内；本轮托管闸门已覆盖该模块。

三处的依据：

1. 将 19 个文件与正文指名的三份草稿 Git 对象逐字节比较。删选项波及四份，本轮改文档也波及四份，仅两份重合，共六份有差异。余下 13 份字节相同。`git.log` 有逐文件结果。
2. 第一轮第 5、7、8 条列有原句和替换句，对应旧正文第 37 行和第 44 行的前后两句；第 6、9 条明确只补写。首轮正文与本轮正文的实际差分也与此一致。
3. 主控返修执行记录中的 `lake build --wfail` 命令只有上述七个目标，输出 `Build completed successfully (1855 jobs).`、`rc=0`。`Separation/Fm82Oscillation.lean:3` 直接导入 `Fm82SecondBuy`，却不在这七个目标或其传递导入闭包内。本轮托管第 6 步检齐 172 个模块，不改变此前本机命令的覆盖面。

另核新章节的数字与追平经过：第一轮评论确属 `gpt-6.2-astra`，绑定 `3d41ce2a`，两类阻断，50 条定理逐条列明。两轮基线的内容模块都是 153，本 PR 加 19 得 172；[#2635 当时的作业](https://github.com/Newchanlun/NewChanlun/actions/runs/47972894422/job/147163120977) 在同一第一轮基线上核 161 个模块。#2632 合入早于本 PR 开启，只改三条 Rust 路径及 `.github/prod-banned-literals.txt`；#2638 新增 `formal_lab/` 并改 `.github/devskim-reviewed-1488.json`。两次合并提交的父提交、各组原始差分和补丁标识均与正文相符。初始头和返修头分别在作业 147161800187 和 147186913061 出现 `NOT_ANCESTOR`；第一轮合并头作业 147163157148 七步全绿，该头的 `ci-ok`、`DevSkim` 也是 success。

### 第 6 项及继承范围

返修只使 `SegmentBoundaryRefutation.lean` 从 67 行变为 66 行，19 个文件从 1360 行变为 1359 行；正文第 95 行已明确旧表属于返修前。四处源码替换没有新增课号与行号引文。首轮的「15 份与草稿相同」仅适用于旧头，新章节的误用已列入第 5 项。没有额外阻断。

继承[第一轮评论](https://github.com/Newchanlun/NewChanlun/pull/2636#issuecomment-7504863176)在头 `3d41ce2a727127a7068b85c2ec1b55c929cd5c78` 上对未改的 50 条定理陈述、证明、公理、输入来源、案例范围及导入分层的结论。观察：无另项。

发评前读回的 PR 头、正文 13412 字节及约定的 SHA-256 均未变；远端 main 为 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`。[镜像核验记录](https://github.com/Newchanlun/NewChanlun/tree/eb76dbb93bc405489ce365d21337264c9c8148d7/pre-research/fm-pre-verify-2636-r2)。

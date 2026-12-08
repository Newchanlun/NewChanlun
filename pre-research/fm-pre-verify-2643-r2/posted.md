**结论：PASS。** 第一轮的四处文字阻断均已消除。返修未改 Lean 声明或证明，合并追平未改 PR 差分，新头上的七步闸门全绿。

核验者：gpt-6.2-astra，xhigh，非作者独立进程。绑定：

```text
head_sha=782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b
base_sha=dbb91e0dbb40e51c31210d7258e54891cb4b56ec
base_branch=main
patch-id=de00ba7c92fce194df63c8a190759d0ba57fa90b
```

patch-id 在 Orb 独立稀疏检出用 `git diff "$base_sha" "$head_sha" | git patch-id --stable` 重算。

**1. 新头七步闸门：通过。** 绑定头的 check-runs API 返回 `formal-math-pr`，app.id 为 15368，状态为 `completed/success`，head_sha 与上面相同。该检查指向[运行 48005651802，作业 147271107144](https://github.com/Newchanlun/NewChanlun/actions/runs/48005651802/job/147271107144)，事件为 `pull_request_target`。用 `gh run view --job 147271107144 --log` 取得下列结果行。独立解析基线的 `formal_math/verification/runner/run.py` 得 blob `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，与日志一致。按 Git 树逐文件数内容模块：基线 195 个，加本 PR 的 7 个等于 202 个，与第 7 步一致。

```text
FM_CI PREFLIGHT_OK mode=pr base=dbb91e0dbb40e51c31210d7258e54891cb4b56ec head=782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b
FM MODE baseline trusted=dbb91e0dbb40e51c31210d7258e54891cb4b56ec base=dbb91e0dbb40e51c31210d7258e54891cb4b56ec head=782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=dbb91e0dbb40e51c31210d7258e54891cb4b56ec:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.6s role=proof
FM STEP 2 fetch GREEN 3.0s 受信 840 个文件，内容 202 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 10.6s binary=/home/runner/work/_temp/fm-gate-YjXhlF/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.2s 202 个文件头
FM STEP 5 shape GREEN 489.0s 202 个文件分 46 组库导入，7766 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 429.9s 202 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 13.8s 202 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=dbb91e0dbb40e51c31210d7258e54891cb4b56ec head=782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b
```

**2. 返修及追平：通过。** `9a120fd..75d2757` 只改变 `Chan/Proofs/ProxyKernelMacd.lean` 的两条单行文档串。在旧文件上仅做第一轮指定的两次替换，结果与返修提交及本轮头上的整个文件逐字节相同。合并提交的两个父提交依次是 `75d2757`、`dbb91e0`。祖先关系分别用 `git merge-base --is-ancestor` 检查：`f8464b4` 是 `75d2757` 和 `dbb91e0` 的祖先，`dbb91e0` 是 `782315a` 的祖先。对 `f8464b4..75d2757` 和 `dbb91e0..782315a` 各取 `git diff --raw -z --no-renames --no-abbrev`，两份输出均为 1035 字节，逐字节相同。本 PR 的 7 个路径与 #2637 的 15 个路径无交集。对两组源码按命名空间展开公开声明，无同名全限定声明；从两组模块分别递归读取仓内 import，均未到达另一组。

**3. 两处源码替换：均与第一轮替换句逐字相同。** 以下为改过的句子，文档串其余文字未改。

1. `IsMaximalMacdColorRun`（第 26 行）：「窗内各柱须通过指定的平柱规则，且至少一柱严格同色。若 `s > 0`，时刻 `s` 的柱须不通过。无论 `s` 是否为 0，时刻 `e+1` 的柱都须不通过。」
2. `macdSeedBoundary`（第 58 行）：「时刻 0 不读取后续价格：按各线的周期和播种方式求快、慢线初值，再以两者之差求信号线初值。从时刻 1 起，以首价和首步价差确定仿射基线。」

**4. 两处文档与定义体：均相符。** 在 Orb Ubuntu 用 Lean 4.36.0 和只读挂载的依赖缓存只构建 `Chan.Proofs.ProxyKernelMacd` 及其依赖。边界样例取本轮头上的定义，用 Lean 内核规约判定数值与不等式，未使用原生求值代证。

1. `IsMaximalMacdColorRun` 的左端是 `s = 0 ∨ ¬ macdColorStep … (h s)`，右端是不带例外的 `¬ macdColorStep … (h (e+1))`。取三线首值播种、周期 `(1,3,3)`、价格前四项 `[0,2,4,0]`，红向接平。内核算得前 3 柱为 `[0,1,1]`，第 3 时刻的柱为负。`(s,e)=(0,2)` 是极大组，即使第 0 柱能通过接平规则；`(0,1)` 因右邻柱能通过而失败；`(1,2)` 因左邻柱能通过而失败。
2. `macdSeedBoundary` 只取 `price 0` 和 `price (min t 1)`。在 `t=0` 两次都是首价，快、慢线独立初始化，差值输入信号线初始化。首价为 3、播种为 `(.priorState 0, .atZero 0, .atZero 0)` 时，固定慢线周期 5、信号周期 3，只把快线周期从 1 改为 3，边界倍柱从 6 变为 3；后者改变全部后续价格仍得 3。在 `t≥1`，斜率取 `price 1 - price 0`。内核样例用首值播种和周期 `(1,3,3)`：价格前缀 `[0,2,99]` 在时刻 1、2 的边界值都为 1。时刻 2 把第三价改为负 7 仍得 1；保留第三价 99、将第二价改为 4 则得 2。

**5. 正文替换及编辑范围：通过。** 取得 GitHub GraphQL 的两份 `userContentEdits` 正文。较早版本与第一轮所存正文逐字节相同，较新版本与本轮 `gh pr view` 正文逐字节相同（均按 CLI 带末尾换行的输出比）。在较早正文只代入第一轮第 3、4 条的完整替换句，再加独审说明段，结果逐字节等于较新正文。两处分别是「读结论时要带上的限定」所列价格域前提与下标，以及「本 PR 的文件与证明分支上的文件的差别」区分三个判例文件和四个证明文件的段落。新段所链评论正是本轮读取的第一轮评论；文字预审报告列出的旧替换串及返修 diff 均指向上述两个声明，返修提交全号也相同。两节各改一处属实。

**6. 继承范围及正文其余主张：通过。** [第一轮核验评论](https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7508701453) 绑定头 `9a120fdc3f69ea4256afaa41f14f261ca90f85dc`、基线 `f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d`。继承其对 25 条公开定理和 21 个公开定义与冻结件的一致性、公理及禁用记号、其余文档与边界、来源和同题检查的结论与限制；未将首轮旧头的 CI 当作本轮证据。新旧两对提交各自的 numstat 都是七个新增文件、1526 行、零删除，表中每文件行数仍相符。「17 处」说的是开 PR 前的预审改动，新段明确交代其中两处在第一轮独审后重改。未发现返修改坏此前已通过的项，或正文中有未交代的事实变化。

**观察。** 核验期间远端 main 为 `5310bd6b3e243f46c095e83f213e7281d05f0afb`，比绑定基线多两个提交，仅涉及 `rust/` 和 `.github/workflows/ci.yml`，未改 `formal_math/`。本结论只绑定上列头与基线，后续机械重绑定及合入时的 ci-ok、DevSkim 由主控处理。

发评前复读：PR 头与正文绑定未变（7105 字节，SHA-256 为 f04d93a8155fc1557d95d5f7900cb1cf74e7af7c1cc2dd308097241172156d6f）。远端 main 此时为 `58fc938d3b64fa594bfb9ec24610e4efcb6a9f79`。

[本轮核验镜像](https://github.com/Newchanlun/NewChanlun/tree/abf021f3ec683d2a54da96d02afc6780e9c1dd93/pre-research/fm-pre-verify-2643-r2)

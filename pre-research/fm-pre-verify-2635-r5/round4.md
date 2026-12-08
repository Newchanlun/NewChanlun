**结论：BLOCK。仅第 4 项有一处正文阻断。** 追平未改变本 PR 的八个文件；新头七步全绿，两组模块没有重名或交叉导入。需要改的是第 118 行对本轮核验范围的说明，不需要改 Lean 文件。

核验者：非作者，`gpt-6.2-astra`，`xhigh`。第四轮，角色 `proof`。

```text
head_sha       12a914d75c67193517c708c9422aee786c8379d6
base_sha       ce46b9dbd552095e368e2dd0253bb966b048b5d2
base_branch    main
patch-id       1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11
verified_head  9b1e4a171d8c430438e5b320117855f481cb56a3
new_head       12a914d75c67193517c708c9422aee786c8379d6
verified_base  6ee0c9cdf6ba31283d94883f2830aa833cde8109
new_base       ce46b9dbd552095e368e2dd0253bb966b048b5d2
```

**1. 追平纯度：通过。** 以下用 `VH`、`H`、`VB`、`B` 分别代表上述 verified_head、new_head、verified_base、new_base。命令在 OrbStack Linux 独立稀疏克隆上执行；GitHub 的目标分支是 `main`，来源分支是 `proof/fm-w4-batch1`。

| 命令 | 退出码与实际结果 |
|:--|:--|
| `git merge-base --is-ancestor "$VB" "$VH"` | 0，无输出 |
| `git merge-base --is-ancestor "$VB" "$B"` | 0，无输出 |
| `git merge-base --is-ancestor "$B" "$H"` | 0，无输出 |
| `git diff --raw -z --no-renames --no-abbrev`，分别取 `VB VH`、`B H`，两份输出按字节比较 | 两次 diff 均为 0；各 8 条、1156 字节；`cmp` 为 0，无输出 |
| `git diff "$B" "$H" \| git patch-id --stable` | 两段均为 0；补丁号为 `1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11`；对 `VB VH` 重算也相同 |
| `git diff --no-renames --name-only -z`，分别取 `B H`、`VB B`，取路径交集 | 两次均为 0；8 条与 19 条，交集为空。本 PR 的 8 条与 GitHub PR 文件列表相同 |
| `git diff --raw -z --no-renames --no-abbrev`，分别取 `VH H`、`VB B`，两份输出按字节比较 | 两次 diff 均为 0；各 19 条、2906 字节；`cmp` 为 0，无输出 |

新头恰有两个父提交，依次是 `VH` 和 `B`。`git merge-base "$B" "$H"` 返回 `B`。两边的 `--name-status` 都只有新增：本 PR 新增 8 个文件、4224 行，主干新增的 19 个文件全部在 `formal_math/Chan/Audit/`。

**2. 新头七步闸门：通过。** 按完整 `head_sha` 调用 commits/check-runs，`formal-math-pr` 返回本轮头、`app.id=15368`、`completed/success`，check-run ID 为 `147210821375`。[运行 47987319175，作业 147210821375](https://github.com/Newchanlun/NewChanlun/actions/runs/47987319175/job/147210821375) 的事件为 `pull_request_target`。从 `gh run view 47987319175 --repo Newchanlun/NewChanlun --job 147210821375 --log` 取到以下原行，仅去掉作业名、步骤名和时间戳：

```text
FM_CI PREFLIGHT_OK mode=pr base=ce46b9dbd552095e368e2dd0253bb966b048b5d2 head=12a914d75c67193517c708c9422aee786c8379d6
FM MODE baseline trusted=ce46b9dbd552095e368e2dd0253bb966b048b5d2 base=ce46b9dbd552095e368e2dd0253bb966b048b5d2 head=12a914d75c67193517c708c9422aee786c8379d6 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=ce46b9dbd552095e368e2dd0253bb966b048b5d2:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.6s role=proof
FM STEP 2 fetch GREEN 3.0s 受信 840 个文件，内容 180 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 10.5s binary=/home/runner/work/_temp/fm-gate-S9jkgC/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.2s 180 个文件头
FM STEP 5 shape GREEN 431.1s 180 个文件分 41 组库导入，7270 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 411.7s 180 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 13.8s 180 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=ce46b9dbd552095e368e2dd0253bb966b048b5d2 head=12a914d75c67193517c708c9422aee786c8379d6
```

`git rev-parse "$B:formal_math/verification/runner/run.py"` 返回 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，与日志一致。按五个 Lean 库的模块路径重数，`VB` 有 153 个模块，`B` 有 172 个，`H` 有 180 个，即 153＋19＋8。第 7 步的锁行数是 3664。

**3. 名字与导入：通过。** 在新头上逐文件解析两组源码的 `namespace`、`section` 与 `end`，比较显式顶层公开声明的全限定名。本 PR 的 8 个命名空间在 `Chan.Proofs.*`、`ChanTest.*` 下，共 322 个名字（265 个 theorem、56 个 def、1 个 abbrev）；主干新增的 19 个命名空间在 `Chan.Audit.*` 下，共 185 个名字（50 个 theorem、134 个 def、1 个 inductive）。命名空间、全限定声明名两项交集均为空。对新头 180 个项目模块解析 `import` 和 `public import` 并沿依赖遍历，两组之间两个方向均无直接或传递导入。

**4. 新写的两处正文：一处阻断。** 第 118 行写「只核追平与新头上的闸门」，但本轮还单独核验了正文。一个可区分的例子是第 83 行的开 PR 时补丁号：核对它需要读取开 PR 时的两棵树，不是拿本次追平两端做比较，也不是读取新头的闸门。任务第 5 项还要求通读其余正文，核对是否因本次订正而失实。

原句：主干这次的改动在 `formal_math/` 之内，不符合 `.agents/playbooks/shipping.md` 机械重绑定条款的方向 A（它要求追平带进来的改动不碰 `formal_math/`），所以追平后另派一轮非作者核验，只核追平与新头上的闸门。

替换：主干这次的改动在 `formal_math/` 之内，不符合 `.agents/playbooks/shipping.md` 机械重绑定条款的方向 A（它要求追平带进来的改动不碰 `formal_math/`），所以追平后另派一轮非作者核验：核对追平是否改变本 PR 的内容、两组模块有无重名或相互导入、新头上的七步闸门，以及本次正文改动是否属实、是否使其他段落失实。证明内容沿用前三轮的核验结论。

其余可核事实相符：

1. PR 建于 2026 年 12 月 8 日 02:34:54 UTC。发本评前，PR 的独审记录有三条，时间依次为 03:40:49、04:21:32、04:31:10 UTC；列在第 83 行的三个节均存在，各节链接、绑定和结论与原评吻合。开 PR 两端 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`、`9dcefb30090d8a74deb5080ed10b0608dbe068fe` 重算的 stable patch-id 为 `7dda4b75a7b977b07fc206171da1387b6182479d`，两个命令均退出 0。
2. 第三轮原评记载的模型、头、基线、补丁号和 `PASS+NOTES` 均与第 116 行一致。[PR #2636](https://github.com/Newchanlun/NewChanlun/pull/2636) 合入 `main` 的时间是 04:27:15 UTC，早于第三轮发评的 04:31:10 UTC；合入提交即 `B`。19 个文件均新增，不改已有文件。[该基线的 Shipping 条款第 19 至 22 行](https://github.com/Newchanlun/NewChanlun/blob/ce46b9dbd552095e368e2dd0253bb966b048b5d2/.agents/playbooks/shipping.md#L19-L22) 明确排除追平引入 `formal_math/` 改动，故当时确实不能走方向 A。第 118 行所写合并提交、raw 差分字节恒等、补丁号不变、8 与 19 条路径无交集，均由第 1 项独立复现。

**5. 正文其余部分：通过。** 将[第三轮保存的全文](https://github.com/Newchanlun/NewChanlun/blob/3e544e7ea62fc396e6a113b7ec559a915135a78b/pre-research/fm-pre-verify-2635-r3/body.md)与送审全文逐行比较，只有第 83 行替换和第 114 行起新增一节，再通读其余各节。161 个模块是第二轮旧头的读数，八个文件及其声明不因本次追平而变；没有发现这两处正文改动使其余陈述新增失实。

**继承范围。** [第一轮，BLOCK](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505009624)承担冻结类型、公理白名单、同题及源码说明核验；[第二轮，BLOCK](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505800463)核对十一处源码与七处正文返修，余下三句正文阻断；[第三轮，PASS+NOTES](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505982674)绑定 `9b1e4a171d8c430438e5b320117855f481cb56a3`，确认该三句已改并复核八份声明。本轮继承上述内容结论，没有重编证明。

**观察。** 本轮绑定后，主干又合入 #2640、#2639、#2642，至 `c0b5cffbd2ff443725cf380fc441773415401935`。这段差异在 `formal_lab/`、`rust/`、`.github/prod-banned-literals.txt` 和 `.github/workflows/ci.yml`，不碰 `formal_math/`。这一段的重绑定及合入时的 `ci-ok`、`DevSkim` 核对留给主控，不作为本轮阻断。

发评前复读：头仍为本轮头，正文 17738 字节，SHA-256 为 `d776bee5d954b52d97ad14e8df39851927c3f13f9e3e136eef210bd915fde6ad`，与送审正文逐字节相同。发评前读取远端 main（2026-12-08T05:18:37+00:00）：`7506cfb45214bad9f934ad536ef555303d2ba845`。[本轮核验记录与脚本](https://github.com/Newchanlun/NewChanlun/tree/4215f75cf91e4360a6b19b63019b36889ff3c9fe/pre-research/fm-pre-verify-2635-r4)。


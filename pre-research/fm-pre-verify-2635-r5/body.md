Refs #2622、#2623、#2624、#2625（map #2293 的 W4 批 1）。四条证明分支改的是互不相交的新文件，合成一张 PR 送核验。本 PR 不关票。

## 内容

`git diff --numstat 37cb70ab3d02c490e6c244e5d694de530c5bad6b 9dcefb30090d8a74deb5080ed10b0608dbe068fe` 是八个新增文件，共 4224 行，没有删除行。不改已有文件，不改 `formal_math/Chan/Defs/`、`formal_math/Chan/Hypotheses/`、`formal_math/Chan/Proxy/`、声明锁与台账。

下表的计数是对每个文件按行首匹配得到的：`theorem`、`def`（含 `noncomputable def`）、`abbrev`、`private theorem`、`private def`。八个文件里没有以 `instance`、`structure`、`inductive`、`class`、`lemma`、`opaque`、`axiom` 开头的顶层声明，没有 `set_option`。

| 文件 | 行数 | 公开 `theorem` | 公开 `def` | 公开 `abbrev` | `private theorem` | `private def` | 票 |
|---|---:|---:|---:|---:|---:|---:|---|
| `formal_math/Chan/Proofs/CenterBasics.lean` | 801 | 73 | 1 | 0 | 9 | 1 | #2622 |
| `formal_math/ChanTest/CenterBasicsWitnesses.lean` | 123 | 11 | 9 | 0 | 0 | 0 | #2622 |
| `formal_math/Chan/Proofs/KlineBasics.lean` | 844 | 27 | 2 | 0 | 27 | 4 | #2623 |
| `formal_math/ChanTest/KlineBasicsWitnesses.lean` | 83 | 6 | 9 | 0 | 0 | 0 | #2623 |
| `formal_math/Chan/Proofs/ProxyKernel.lean` | 1100 | 62 | 4 | 0 | 19 | 0 | #2624 |
| `formal_math/ChanTest/ProxyKernelWitnesses.lean` | 46 | 3 | 6 | 0 | 0 | 0 | #2624 |
| `formal_math/Chan/Proofs/StructImpulseBasics.lean` | 950 | 60 | 11 | 1 | 13 | 5 | #2625 |
| `formal_math/ChanTest/StructImpulseWitnesses.lean` | 277 | 23 | 14 | 0 | 0 | 0 | #2625 |

公开 `theorem` 合计 265 条：`Chan/Proofs/` 四个文件 222 条，`ChanTest/` 四个文件 43 条。

## 各文件的节

下面概述四个证明文件的主要章节，每条定理的前提与结论以文件为准。

- `CenterBasics.lean`（M5，`Chan/Defs/Center`）：核与两种外缘；Z 走势段；第三类事件的定位；买与卖互斥；延伸判据与离开；换价与对偶等变。
- `KlineBasics.lean`（M10，`Chan.Defs.Base.klineNormalize`）：输出无包含；相邻无包含时逐根保留，取值域后再规范化不改变值域；原始根数与来源跨度；极值下标如实；给定初始方向策略，追加一根可从已有输出续算；前缀稳定；初始方向只在首对包含时起作用；严格换价等变。
- `ProxyKernel.lean`（M16a，`Chan/Proxy` 的 `Ema`、`Macd`、`MaArea`）：指数均线的残差等于系数乘增量；柱和与变差；MACD 柱高等于系数乘 DEA 的增量；匀速与匀加速路径上的定态读数；零轴回拉界；均线面积；两条路径在粗收盘采样点相同，但 α < 1 的细周期 EMA 在时刻 3 将二者区分。
- `StructImpulseBasics.lean`（M16b，`Chan/Defs/Dynamics/StructImpulse`）：采样读数 `readSamples` 的代数；段速度；三种读数的望远镜式与相互关系；左闭约定下相邻窗可加；端点三难；从静止起算时正变差不小于峰值速度；固定组合型的端价线性与正变差分片。
- 四个 ChanTest 文件共有 43 条具体输入判例。StructImpulseWitnesses.lean 的 23 条也是闭判例；接受任意正有理回吐量的是辅助定义 dip，其中用 linarith 建立合法窗。修订稿 r1 的两条带参数定理没有入库。

两处读的时候要留意的限定：

- 端点三难一节里，`SingleZero` 带一个 `Option` 参数，把「单笔取零」的两种口径并列：`none` 查所有来速，`some s` 只查 `u = s w.first`。对任意 test，endpoint_trilemma 都要求 WindowLocal F、CutAdditive side F 和 SingleZero test F 才推出恒零。取 none 时，后两项已经足够，可以去掉 WindowLocal F。两种口径没有选定其一。
- `StructImpulseBasics.lean` 第七节里，三种端点差读数的线性以 `WindowPriceMix` 为前提；正变差的线性另带「逐项增量同号」的前提 `hbranch`，不是无条件的。

`formal_math/Chan/Proxy/` 的三个文件不在声明锁里（已记 #2598）。本 PR 不改它们；分支头上三个文件的 SHA-256 与冻结时记录的一致：`Ema.lean` `2b7a742c10651504540ed9a5230c26c6c9d914a94aa5a597deeaeed0a09bc1fd`，`MaArea.lean` `e4ed632a080a6b0cd51f8423a8df3c9d359c9ca692fde7ee5faeaef1f3d8e23f`，`Macd.lean` `b60ddb55cc8137b770580a564622eb34c6c4dfc57fdd1ed8932efb914c5d10ec`。

## 陈述的来源

冻结文件在孤立分支 `pack/w4-stmts`，目录 `pack/w4-stmts/`。前六个文件在提交 `2128f2267a8d7f89f070e3595f865651ce8cd38b` 上可取，后两个在提交 `d395dc1a1beaafa2acd56bb5c6edc16a023a3963` 上可取。

| 冻结文件 | SHA-256 | 冻结评论 |
|---|---|---|
| `Fm20Frozen.lean` | `3c6c560170b257836035b1282904ef34cedeecd228bb24a5c53bca7959bf5150` | https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7501784547 |
| `Fm20Witnesses.lean` | `5c8a0573edcbc176af6ca3c7f7bc663e39e7d2154306b90c1394ee433d240289` | 同上 |
| `Fm30Frozen.lean` | `a9256678f82d7efe70725d4b9cebe795f323a55d20070bcdce845c81afa42a2f` | https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7501785862 |
| `Fm30Witnesses.lean` | `be6bcecd6959184fb058b5c5f081c61c306b69c2a0b07e6a821e95803e0b9423` | 同上 |
| `Fm40aFrozen.lean` | `811566176cfe6fca7b1d73b04f1bdb6c18ea05c806bc63cc7ccbebf4966ed793` | https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7501873518 |
| `Fm40aWitnesses.lean` | `ad8f1cb616fd8a70e04f0be3cd3402cc8c6ccad11121ca7bd2114bd8bccb3337` | 同上 |
| `Fm40bFrozen.lean` | `ac9c27fc5cbfc328e6c3e4ac70da259d5c348f229c32462c9d82ffd4da335a5b` | https://github.com/Newchanlun/NewChanlun/issues/2625#issuecomment-7503034882 |
| `Fm40bWitnesses.lean` | `3f086c158e0e5cbc79187f4330d9077a1db7ccacedf485dada8873be1901f7a4` | 同上 |

每条陈述出自谁：

- `Fm20Frozen.lean`（73 条）：前一任 W4 主控（Claude Fable 5.2，线程 `mcp:f9230473-6119-4a4a-ade4-bdad8f490e73`）起草 73 条；非作者（`gpt-6.2-astra`）反例先行后，其中 1 条（`destroyed_imp_back_leaves`）换成核验者给的签名，其余 72 条不变。判例 11 条：前一任主控起草 8 条；现任主控（Claude Fable 5.2）依核验者的 `SourceTiming.lean` 补 3 条 `w054src_*`，并把原四条的节标题改成「仿 `054:24` 的数值」。
- `Fm30Frozen.lean`（27 条）与 `Fm30Witnesses.lean`（6 条）：前一任主控起草，反例先行（`gpt-6.2-astra`）的结论是 27 条可冻结 27 条，文件与草稿逐字节相同。
- `Fm40aFrozen.lean`（62 条）与 `Fm40aWitnesses.lean`（3 条）：前一任主控起草，反例先行（`gpt-6.2-astra`）的结论是 62 条可冻结 62 条。陈述文件与草稿逐字节相同；判例文件现任主控改了一处节标题。
- `Fm40bFrozen.lean`（60 条）：前一任主控起草 49 条。机械反例先行（`gpt-6.2-sol`）替换其中 3 条、新增 2 条；端点三难的形状专审（`gpt-6.2-astra`）改写 `endpoint_trilemma`、新增 9 条。即原稿 45 条未改、1 条改写、3 条替换、新增 11 条。专审工位自己写的部分另由一个 `gpt-6.2-sol` 进程做了增量反例先行，阻断 0。
- `Fm40bWitnesses.lean`（23 条）：前一任主控起草 6 条，其中 `readings_jump_across_merge` 的预期值算错，由机械核验工位更正；其余由两轮核验工位补入，证明体也由它们写完。现任主控只把导入与命名空间改成入库写法。

## 证明的作者与阶梯读数

- 四条证明分支的提交由 Mac 上的证明工位写出（请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）。分支头：`proof/fm-w4-fm20-center-basics` 为 `130bb38e6ed8d9d2e506a44f45c12b4ce156a8f5`，`proof/fm-w4-fm30-kline-basics` 为 `6f8fc4e49a3e7c6f7fbe2ec6d66be443786643f8`，`proof/fm-w4-fm40a-proxy-kernel` 为 `745259cd300ec6a11c1107604278fb275f2c00fb`，`proof/fm-w4-fm40b-struct-impulse` 为 `013da325dde307d95922650ec65ca5b0b4db043c`。
- 返修前，`StructImpulseWitnesses.lean` 与冻结件逐字节相同；当前头只替换了三行注释，证明体仍与冻结件相同，不是证明工位写的。另三个判例文件的证明体是证明工位把 `sorry` 换成 `decide +kernel`。
- 证明工位回报：FM-20、FM-30、FM-40a 三票都读过前一轮被主控中止的同任务工位留下的未提交草稿，抄用的部分在自己的克隆里重新编过。
- 阶梯读数（按证明工位的回报）：第一级 222 条里证出 222 条，其中第一轮 200 条、第二轮 22 条（#2622 为 67 与 6，#2623 为 27 与 0，#2624 为 54 与 8，#2625 为 52 与 8）；第二、三级没有用到；没有不可证报告。
- 主控把四条分支各用一个合并提交并入 `proof/fm-w4-batch1`，并入时没有改任何文件的内容：八个文件在头提交上的 blob 与各自分支头上的相同。

## 已做的检查

主控在本机（Lean 4.36.0，主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 的 `formal_math/` 副本加这八个文件）做的：

- 签名比对脚本逐条比较入库文件与冻结件的 `theorem` 签名和 `def`、`abbrev` 全文（按空白规范化）：四个证明文件零差异，没有冻结件以外的公开声明。判例文件里，`CenterBasicsWitnesses.lean` 按任务书删掉了重复的 `evens` 定义，改为导入并引用 `Chan.Proofs.CenterBasics.evens`，其余声明零差异；`StructImpulseWitnesses.lean` 与冻结件逐字节相同；另两个零差异。
- 八个模块一起 `lake build --wfail`，退出 0。
- 265 条公开定理逐条 `#print axioms`：只出现 `propext`、`Quot.sound`、`Classical.choice`。
- 八个文件里检索不到 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`、`set_option`，没有整包 `import Mathlib`。

没做的：主控没有在本机跑全包构建与七步闸门。四个证明工位各自回报在自己的分支头上全包 `lake build --wfail` 退出 0（3858 个作业），那是四条分支分别的结果，不是合并后头提交上的。合并头上的全包与闸门以托管 CI 的 `formal-math-pr` 为准。

## 留给核验的事

- 非作者独立核验：开 PR 时尚未做，现已做过三轮，见下文「第一轮独审与返修」「第二轮独审与正文订正」「第三轮独审与第三次追平」各节；结论绑定的 `head_sha`、`base_sha`、`base_branch` 与 `git patch-id --stable` 以各节与对应评论为准。开 PR 时的 `git diff 37cb70ab3d02c490e6c244e5d694de530c5bad6b 9dcefb30090d8a74deb5080ed10b0608dbe068fe | git patch-id --stable` 为 `7dda4b75a7b977b07fc206171da1387b6182479d`。
- CenterBasicsWitnesses.lean 第 19、94 行的节标题及第 22 行的节说明出现课行号 054:24。第一轮核验已对博文正本核过：正本第 24 行在正文分界前，署名缠中说禅，无行内注；原文说 `d1=g2` 时归震荡、若 `d1>g2` 则 `g2` 为第三类卖点；判例中的正式判定 `false` 来自 Lean 的 `start + 3 ≤ k`，不是原文裁定。
- #2622 的两条中枢对偶律和 #2624 的五条 MACD 补充陈述已在补充分支证完，不在本 PR，另行送审。

## 追平记录

开 PR 时主干已前进到 `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`（PR #2632，只改 `rust/` 与 `.github/prod-banned-literals.txt`，不碰 `formal_math/`），第一次 `formal-math-pr` 在预检处以 `NOT_ANCESTOR` 退出。主控用一个合并提交把分支追平：

- 头由 `9dcefb30090d8a74deb5080ed10b0608dbe068fe` 变为 `25f7bebb53895d491a4618eede89bb391db47676`，基线由 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 变为 `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`。
- `git diff --raw -z --no-renames --no-abbrev 37cb70ab3d02c490e6c244e5d694de530c5bad6b 9dcefb30090d8a74deb5080ed10b0608dbe068fe` 与 `git diff --raw -z --no-renames --no-abbrev d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d 25f7bebb53895d491a4618eede89bb391db47676` 逐字节相同；两个头上 `formal_math` 的树对象相同。
- `git diff d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d 25f7bebb53895d491a4618eede89bb391db47676 | git patch-id --stable` 仍为 `7dda4b75a7b977b07fc206171da1387b6182479d`。
- 新头上托管检查：`formal-math-pr` 七步全绿（第 1 步 `role=proof`，第 7 步 3664 条锁行），`ci-ok` 与 `DevSkim` 通过。

上文各节里出现的头 `9dcefb30090d8a74deb5080ed10b0608dbe068fe` 与基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 是追平前的那一组；核验绑定以本节的新头与新基线为准。

## 第一轮独审与返修

第一轮非作者独立核验（`gpt-6.2-astra`）绑定头 `25f7bebb53895d491a4618eede89bb391db47676`、基线 `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`，结论 `BLOCK`，记录在 https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505009624 。八个模块构建通过，265 条公开定理在 Lean 里与冻结类型一致，公理未越出白名单，七步闸门全绿。第一轮查到四个主干私有同题，但没有查到只改名字、未直接引用主干原定理的公开定理。阻断在十一处源码说明和七处 PR 正文。主控照评论给的替换句改：

- 源码：提交 `25cb738581a74b2e8cc7c443454f3480bb09ec59` 改 6 个文件共 11 行（`KlineBasics.lean` 两处节标题，`KlineBasicsWitnesses.lean` 三处节标题，`CenterBasicsWitnesses.lean` 一处节标题，`ProxyKernel.lean` 一处节标题，`StructImpulseBasics.lean` 一处文档串，`StructImpulseWitnesses.lean` 两处节标题与一处文档串），11 行新增、11 行删除，只动注释，定理陈述与证明不动。因此 `StructImpulseWitnesses.lean` 不再与冻结件逐字节相同，差别是这三行注释；上文「已做的检查」里说它与冻结件逐字节相同，是返修前的情况。各文件行数与条数不变。
- 正文：「各文件的节」「留给核验的事」两节按评论第 5 项的七条替换。
- 返修后主控在本机对八个模块运行 `lake build --wfail`，退出码为 0（本机的八个文件与头提交上的 blob 逐个核对相同）。签名比对脚本对八个文件与各自冻结件重跑：七个文件声明零差异；`CenterBasicsWitnesses.lean` 仍只有先前说明的 `evens` 一处差别。

## 第二次追平

第一轮独审发评前，主干已前进到 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`（PR #2638，新增 `formal_lab/` 并改 `.github/devskim-reviewed-1488.json`，不碰 `formal_math/`）。主控再用一个合并提交追平：新头 `9b1e4a171d8c430438e5b320117855f481cb56a3`，基线 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`；`git diff --numstat` 仍是八个新增文件 4224 行、没有删除行；`git diff 6ee0c9cdf6ba31283d94883f2830aa833cde8109 9b1e4a171d8c430438e5b320117855f481cb56a3 | git patch-id --stable` 为 `1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11`。第二轮核验绑定这个头与这个基线。

## 第二轮独审与正文订正

第二轮非作者独立核验（`gpt-6.2-astra`，窄核验）绑定头 `9b1e4a171d8c430438e5b320117855f481cb56a3`、基线 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`，结论 `BLOCK`，记录在 https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505800463 。它确认第一轮要求的十一处源码与七处正文都已按要求替换，新头的七步闸门全绿（第 7 步 161 个模块、3664 条锁行）；阻断只有正文三句与实际不符，不需要改 Lean 文件：「证明的作者与阶梯读数」一节说 `StructImpulseWitnesses.lean` 与冻结件逐字节相同，那只在返修前成立；「第一轮独审与返修」一节对第一轮同题检查的转述漏了它查到的四个主干私有同题；「第二次追平」一节把主干前进的时间写成返修期间，实际早于第一轮发评。主控已照评论给的三句替换改了正文，另把本节上方「返修后主控在本机……」一句改成如实的范围（原句写的是对五个文件复核，实际改了注释的是六个文件，当时漏了 `CenterBasicsWitnesses.lean`，现已对八个文件重跑）。这次只改正文，头提交、基线与 `patch-id` 都没有变。

## 第三轮独审与第三次追平

第三轮非作者独立核验（`gpt-6.2-astra`）绑定头 `9b1e4a171d8c430438e5b320117855f481cb56a3`、基线 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`、`patch-id` `1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11`，结论 `PASS+NOTES`，记录在 https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505982674 。

该评论发出前，主干已前进到 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`（PR #2636 合入，新增 `formal_math/Chan/Audit/` 下 19 个文件，不改已有文件）。主干这次的改动在 `formal_math/` 之内，不符合 `.agents/playbooks/shipping.md` 机械重绑定条款的方向 A（它要求追平带进来的改动不碰 `formal_math/`），所以追平后另派一轮非作者核验：核对追平是否改变本 PR 的内容、两组模块有无重名或相互导入、新头上的七步闸门，以及本次正文改动是否属实、是否使其他段落失实。证明内容沿用前三轮的核验结论。主控用一个合并提交追平：新头 `12a914d75c67193517c708c9422aee786c8379d6`，基线 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`；`git diff --raw -z --no-renames --no-abbrev` 在（`6ee0c9cdf6ba31283d94883f2830aa833cde8109`，`9b1e4a171d8c430438e5b320117855f481cb56a3`）与（`ce46b9dbd552095e368e2dd0253bb966b048b5d2`，`12a914d75c67193517c708c9422aee786c8379d6`）两组上逐字节相同；`git diff ce46b9dbd552095e368e2dd0253bb966b048b5d2 12a914d75c67193517c708c9422aee786c8379d6 | git patch-id --stable` 仍为 `1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11`。本 PR 的八个文件与 #2636 的 19 个文件路径不相交。

🤖 Generated with [Claude Code](https://claude.com/claude-code)


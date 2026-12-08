**结论：PASS+NOTES。第二轮的三句阻断均已按原建议订正，六项核验没有阻断。** 第 4 项的声明结论已独立复现；主控在本机实际执行了哪些命令，和本轮复现的结果分开记录。

核验者：非作者，`gpt-6.2-astra`，`xhigh`。第三轮，角色 `proof`。

```text
head_sha    9b1e4a171d8c430438e5b320117855f481cb56a3
base_sha    6ee0c9cdf6ba31283d94883f2830aa833cde8109
base_branch main
patch-id    1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11
```

**1. 绑定与托管检查：通过。** GitHub 返回上述头、基线和目标分支。Orb 独立稀疏克隆的合并基点也是上述基线；从两端运行 `git diff "$base" "$head" | git patch-id --stable` 得到上述值。按完整头 SHA 查询 check-runs：[formal-math-pr，编号 147190169606](https://github.com/Newchanlun/NewChanlun/actions/runs/47981048803/job/147190169606)，返回相同的 head_sha、app.id `15368`、`completed/success`。头与补丁未变，本轮没有重跑闸门。

**2. 三句是否照改：逐句通过。** 我从第二轮评论提取三对原句和替换句，逐一对照其镜像保存的旧正文与当前正文。以下为当前原句，三处均精确匹配，包括反引号和标点。

1. 第 65 行：「返修前，`StructImpulseWitnesses.lean` 与冻结件逐字节相同；当前头只替换了三行注释，证明体仍与冻结件相同，不是证明工位写的。」通过。
2. 第 100 行：「八个模块构建通过，265 条公开定理在 Lean 里与冻结类型一致，公理未越出白名单，七步闸门全绿。第一轮查到四个主干私有同题，但没有查到只改名字、未直接引用主干原定理的公开定理。阻断在十一处源码说明和七处 PR 正文。」通过。
3. 第 108 行：「第一轮独审发评前，主干已前进到 `6ee0c9cdf6ba31283d94883f2830aa833cde8109`（PR #2638，新增 `formal_lab/` 并改 `.github/devskim-reviewed-1488.json`，不碰 `formal_math/`）。」通过。

**3. 三句是否属实：逐句通过。**

1. **第 65 行，冻结件与证明体。** 直接比较 `d395dc1a:pack/w4-stmts/Fm40bWitnesses.lean` 与当前头的 `formal_math/ChanTest/StructImpulseWitnesses.lean`。冻结件、证明分支头 `013da325` 和第一轮头的该文件均为 blob `1d5a21c49a5bdeeff7c7561bdd5e486cd73e9950`。当前 blob 为 `4e396d7eb768de241c52ee9b92d131059e9bd4d6`；全文件差分仅第 71、163 行两处节标题与第 195 行一处文档注释。证明体在冻结件中已有，证明分支原样收入，返修也未改。
2. **第 100 行，私有同题与公开同陈述。** 直接读第一轮评论第 7 项，四个私有同题为 `PenStateMachine.normalized_free`、`RhythmBlindDraft.shapeOf`、`DirectionReadersStructure.dualCenter_extendsWith`、`SecondPointCandidatesMirror.dualCenter_extendsWith`（共同前缀 `Chan.Proofs.`）。两个公开方向特例都直接引用 `InterfaceLaws.thirdAt_dual`；其余所列公开候选的前提或结论不同。第一轮报告的是没有查到只改名且未直接引用的公开定理，并非没有私有同题。构建、265 条类型、公理和阻断数也与第一轮评论相符。
3. **第 108 行，主干前进的时间。** 2026 年 12 月 8 日 UTC，[#2638](https://github.com/Newchanlun/NewChanlun/pull/2638) 的 GitHub `mergedAt` 是 **03:36:02**，第一轮评论的 `created_at` 是 **03:40:49**，返修提交 `25cb738581a74b2e8cc7c443454f3480bb09ec59` 的 Git 提交者时间是 **03:43:25**。先合入，后发评，再返修。该 PR 的合入提交就是上述基线；文件清单只有 `formal_lab/` 下的新增文件及所列 DevSkim 文件的修改。

**4. 八份声明与冻结件：通过。** 按正文第 39 至 52 行的表，前六份从 `2128f226` 取，后两份从 `d395dc1a` 取。我在 Orb 用独立脚本读取冻结件和当前头的 Git 对象，逐个核公开声明名，去注释、规范化空白后比定理签名和 `def`、`abbrev` 全文。结果如下，括号内依次为当前公开定理、定义、缩写数：

| 票 | 证明文件 | 判例文件 |
|---|---|---|
| #2622 | CenterBasics（73、1、0），相同 | CenterBasicsWitnesses（11、9、0），仅去重 `evens` |
| #2623 | KlineBasics（27、2、0），相同 | KlineBasicsWitnesses（6、9、0），相同 |
| #2624 | ProxyKernel（62、4、0），相同 | ProxyKernelWitnesses（3、6、0），相同 |
| #2625 | StructImpulseBasics（60、11、1），相同 | StructImpulseWitnesses（23、14、0），相同 |

共 265 条公开定理、56 个公开定义、1 个公开缩写。七份零差异；第八份原有的本地 `evens` 与当前 `Chan.Proofs.CenterBasics.evens` 定义全文按上述口径相同。当前判例文件显式导入该模块并打开该名字，使用处仍是 `evens z.cover`，其余声明没有差异。主控所述本机 `lake build --wfail` 退出 0、核对本机 blob 和重跑八份脚本，属于其执行记录；本轮核验的是声明结论，未把托管成功或本轮脚本当作主控本机的调用日志。

**5. 新增的第二轮记录：可核部分通过。** 第 112 行的链接指向第二轮原评，模型、头、基线和 `BLOCK` 均吻合。原评确认十一处源码与七处正文已替换；第 7 步记 161 个模块、3664 条锁行；仅余上述三句正文，不要求改 Lean。两轮正文快照与 Git 对照也支持「只改正文」：头、基线、patch-id 三者均未变。

旧正文第 104 行确写「五个有冻结件的文件复核，声明零差异」，未列文件名。返修提交实际改六份；其中 `CenterBasicsWitnesses.lean` 改一行，且它是这六份中唯一对冻结件有公开声明差异的文件。因此「漏了它」与旧记录及差分吻合；旧脚本当时逐个打开了哪些文件、后来是否在主控本机重跑八份，仍属主控自述。

**6. 正文其余部分：未发现本次订正造成的新失实。** 将[第二轮保存的正文](https://github.com/Newchanlun/NewChanlun/blob/a8fd8972b659501c9b7931dfdc566afe6bca0a27/pre-research/fm-pre-verify-2635-r2/body.log)与当前全文对照。差异仅第 65、100、104、108 行及新增末节。第 68 行的八个 blob 指四分支并入时；第 74 行的整文件同字节已由第 102 行明确限定为返修前；两次追平各列自己的绑定。它们与新三句相容。

**继承范围。** [第一轮原评](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505009624)绑定头 `25f7bebb53895d491a4618eede89bb391db47676`，承担 265 条公开定理的 Lean 类型一致性、公理白名单及同题检查。[第二轮原评](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505800463)绑定头 `9b1e4a171d8c430438e5b320117855f481cb56a3`，承担十八处返修核对与该头的七步闸门日志。第三轮的第 4 项是重新逐声明比对，不是重新编译或公理审计。

**观察。** 第 83 行的「非作者独立核验尚未做」在第二轮留存的正文中已是旧时态；当前进度见两节独审记录。本次订正没有造成这处过时措辞，不列为阻断。

发评前复读同一响应中的头、基线、正文，正文 16156 字节，SHA-256 为 `016419cd19d9fc2389f78403cfcdbff3f8b3bda98f413126fe67c697a534feff`，与送审版本相同。发评前远端 main（2026-12-08T04:31:07Z）：`ce46b9dbd552095e368e2dd0253bb966b048b5d2`。[第三轮核验证据与脚本](https://github.com/Newchanlun/NewChanlun/tree/3e544e7ea62fc396e6a113b7ec559a915135a78b/pre-research/fm-pre-verify-2635-r3)。


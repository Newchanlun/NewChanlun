**第五轮结论：PASS。** 第四轮指出的唯一阻断已消除。第 118 行采用了第四轮原评给出的替换文字，正文其余部分逐字节未变。

核验者：非作者，`gpt-6.2-astra`，`xhigh`。被审角色：`proof`。

```text
head_sha     12a914d75c67193517c708c9422aee786c8379d6
base_sha     ce46b9dbd552095e368e2dd0253bb966b048b5d2
base_branch  main
patch-id     1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11
```

1. **绑定与托管检查：通过。** 开工先读 PR 头，与上述绑定相同。在 OrbStack Linux 独立稀疏克隆用 `git diff "$base" "$head" | git patch-id --stable` 重算，结果如上。按完整头 SHA 分页查询 check-runs，[formal-math-pr，编号 147210821375](https://github.com/Newchanlun/NewChanlun/actions/runs/47987319175/job/147210821375) 返回同一头，`app.id=15368`，状态为 `completed/success`。
2. **替换文字：通过。** 从第四轮原评直接取出「原句」和「替换」。旧句在当前正文已不存在，替换文字出现在第 118 行，与原评逐字节相同。现文如下：

   > 主干这次的改动在 `formal_math/` 之内，不符合 `.agents/playbooks/shipping.md` 机械重绑定条款的方向 A（它要求追平带进来的改动不碰 `formal_math/`），所以追平后另派一轮非作者核验：核对追平是否改变本 PR 的内容、两组模块有无重名或相互导入、新头上的七步闸门，以及本次正文改动是否属实、是否使其他段落失实。证明内容沿用前三轮的核验结论。

3. **与第四轮实际工作相符：通过。** 对照原评，第 1 项比较追平前后的八个文件；第 3 项核对两组模块的命名空间、公开声明名及双向直接和传递导入；第 2 项核对新头七步日志；第 4、5 项分别查新写正文的事实及其对其余段落的影响。原评「继承范围」明确沿用前三轮的证明内容结论，没有重编证明。
4. **正文仅此一处改动：通过。** 取 GitHub 编辑历史中相邻的两个全文版本（UTC 04:32:33、05:19:41，均为 2026 年 12 月 8 日），按 `gh pr view -q .body` 的行尾口径逐字节比对。前版与[第四轮镜像正文](https://github.com/Newchanlun/NewChanlun/blob/4215f75cf91e4360a6b19b63019b36889ff3c9fe/pre-research/fm-pre-verify-2635-r4/body.md)相同，17738 字节，SHA-256 为 `d776bee5d954b52d97ad14e8df39851927c3f13f9e3e136eef210bd915fde6ad`；后版与本轮送审正文相同，17928 字节，SHA-256 为 `e56805642766b0993d0cb24c5451ff36b36937b420b0e2967c94ce26b6d5fffc`。在前版按原评替换一次，结果等于后版全文；替换位置之前的 16763 字节、之后的 708 字节分别完全相同。
5. **其余段落没有因本次替换而失实：通过。** 通读正文后核对各段所指轮次：第 83 行列的是前三轮及各自的记录；第 102 行说明整份判例文件字节相同是返修前的情况；第 112 行的 161 个模块是第二轮旧头的读数。第 116 行的第三轮结论与第 118 行的第四轮核验范围相容。替换没有改变这些陈述的对象、时间或结论。

**继承范围。** 以下各轮的目标分支都是 `main`。证明内容继承前三轮；追平前后八个文件的字节比较、七步闸门日志和两组模块的重名及导入检查继承第四轮，本轮未重跑。

| 原评 | 绑定头 | 绑定基线 | 本轮采用的证据 |
| :-- | :-- | :-- | :-- |
| [第一轮，BLOCK](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505009624) | `25f7bebb53895d491a4618eede89bb391db47676` | `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d` | 265 条公开定理的冻结类型、公理白名单、同题及源码说明核验。 |
| [第二轮，BLOCK](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505800463) | `9b1e4a171d8c430438e5b320117855f481cb56a3` | `6ee0c9cdf6ba31283d94883f2830aa833cde8109` | 十一处源码说明与七处正文返修已落实，剩三句正文阻断。 |
| [第三轮，PASS+NOTES](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505982674) | `9b1e4a171d8c430438e5b320117855f481cb56a3` | `6ee0c9cdf6ba31283d94883f2830aa833cde8109` | 三句均已订正，独立复核八份文件的声明。 |
| [第四轮，BLOCK](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7506877486) | `12a914d75c67193517c708c9422aee786c8379d6` | `ce46b9dbd552095e368e2dd0253bb966b048b5d2` | 追平未改八个文件；两组无重名或相互导入；七步全绿，第 7 步 180 个模块、3664 条锁行。唯一阻断是上述第 118 行旧句。 |

**观察。** 从绑定基线到 `7506cfb45214bad9f934ad536ef555303d2ba845`，主干前进四个提交。逐个对第一父提交比较，四个提交都不改 `formal_math/`。本结论只绑定上列头和基线；后续追平的机械重绑定及合入时的 `ci-ok`、`DevSkim` 由主控处理。

发评前复读的头及正文与上述绑定一致。远端 `main`（2026-12-08 05:23:53 UTC）为 `7506cfb45214bad9f934ad536ef555303d2ba845`。[第五轮核验记录](https://github.com/Newchanlun/NewChanlun/tree/06ff7d19fd8b17c68f38392b33f90e1dcefbb7f5/pre-research/fm-pre-verify-2635-r5)。

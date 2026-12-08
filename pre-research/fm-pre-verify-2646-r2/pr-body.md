Refs #2626、#2627、#2628、#2629、#2630、#2631（map #2293 的 W4 审计线）。把已随 PR #2636、PR #2637 合入主干的审计线见证登记进台账。角色 `decl`。本 PR 不关票。

## 内容

`git diff --numstat dbb91e0dbb40e51c31210d7258e54891cb4b56ec e956ca00062f2fe2e4c91ec65f814017b205a08e` 是两个文件：`formal_math/formalization.yaml` 55 行新增、55 行删除，`formal_math/HISTORY.md` 1 行新增。不改任何 Lean 文件，不改声明锁。

用 `yaml.safe_load` 解析基线与头提交上的 `formalization.yaml` 做结构差分（46 个组，组的次序与每组的键序不变）：共 55 个组字段不同。

- `audit_status` 22 个，全部是由空改为 `已分离`：B-1、B-4、B-5、B-7、B-8、B-11、B-12、B-13、B-14、B-15、B-16、B-18、B-19、B-20、B-21、B-24、B-25、B-26、B-28、B-29、B-31、B-32。
- `history_revision` 32 个：上面 22 组，加 B-6、B-9、B-10、B-17、B-22、B-37、B-41、B-43、B-44、B-45。
- `exact_proposition` 1 个：B-16 的末句。

改动后 `audit_status` 的分布：`已分离` 22，`已否证` 7，`不可证伪` 5，`判例记录` 2，空 10（B-6、B-10、B-17、B-22、B-27、B-30、B-37、B-39、B-40、B-46）。其余字段（含 `target_audit_status`、`delivery_state`、`literal_lean_defs` 与全部引文）与基线相同。

## 登记的依据

各组登记成什么，依六张票上的结论评论：#2626 的 https://github.com/Newchanlun/NewChanlun/issues/2626#issuecomment-7503367040 ，#2627 的 https://github.com/Newchanlun/NewChanlun/issues/2627#issuecomment-7503443681 ，#2628 的 https://github.com/Newchanlun/NewChanlun/issues/2628#issuecomment-7503798659 ，#2629 的 https://github.com/Newchanlun/NewChanlun/issues/2629#issuecomment-7504078073 ，#2630 的 https://github.com/Newchanlun/NewChanlun/issues/2630#issuecomment-7504006801 ，#2631 的 https://github.com/Newchanlun/NewChanlun/issues/2631#issuecomment-7504312631 。各组 `history_revision` 里写的范围限定取自这些评论、两张 PR 正文的「这些见证没有说的事」一节与两张 PR 的独审评论。

## 没有做的

- B-6、B-10、B-17、B-22、B-37 的 `audit_status` 仍为空：它们的 `history_revision` 只记了已入库的部分证据与整组留空的原因。
- B-27、B-30、B-39 的 `target_audit_status` 没有改；B-10 的验收指针没有改，也没有新增字面层声明。这两件事留给 #2598。
- `delivery_state` 一个都没有改。

## 来源

起草是 Mac 上的子工位（请求的模型是 `gpt-6.2-sol`，`reasoningEffort` 取 `high`），提交 `6473e2febdd2304c35e99cb74cb04427c3965c1e`；它的报告在分支 `wip/fm-pre-research-mirror` 提交 `c288f87c8f3e9a25c27d2824e99a2f05b9750885` 的 `pre-research/fm-pre-w4-decl-audit/REPORT.md`。主控（Claude Fable 5.2）另加一个提交 `e956ca00062f2fe2e4c91ec65f814017b205a08e`：起草提交把 B-42 的 `delivery_state` 改成了台账里没有先例的新取值，主控把它改回基线的原值，并相应改了 `HISTORY.md` 新条目里的半句。

第一轮独审（https://github.com/Newchanlun/NewChanlun/pull/2646#issuecomment-7510175407 ）之后，主控照该评论给的替换句再加一个提交 `b28c21a6be44254c809305b7636d9b34c9ac15fe`：改 `formalization.yaml` 里 B-4、B-11、B-12、B-14、B-17、B-18、B-20、B-41 八组的 `history_revision` 各一处；`HISTORY.md` 去掉原先那一条总述条目，改为导言后一段，并补 B-25、B-41、B-43、B-44、B-45 五个逐组条目。「已做的检查」一节第二条也照该评论改过。因此上文「内容」一节里 `HISTORY.md` 1 行新增是该提交之前的数字。

## 已做的检查

- 上面的结构差分由主控用脚本算出。
- 起草工位回报：本批证据清单的 86 个不同全限定声明名，均已在 `dbb91e0dbb40e51c31210d7258e54891cb4b56ec` 源码中定位；在 `formal_math/verification/` 中未发现解析台账内容的脚本；在该基线与起草提交 `6473e2febdd2304c35e99cb74cb04427c3965c1e` 上，预检返回 `PRECHECK GREEN OK 6473e2febdd2304c35e99cb74cb04427c3965c1e role=decl`。这三项主控没有重做。
- 主控没有逐句核对 32 条 `history_revision` 与对应见证是否相符，这一项留给独审。

🤖 Generated with [Claude Code](https://claude.com/claude-code)


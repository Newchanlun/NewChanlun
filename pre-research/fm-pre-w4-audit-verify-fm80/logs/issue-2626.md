title:	[task] FM-80 审计线：结构主线（B-1 至 B-5）
state:	OPEN
author:	xy7365527-lang (逢亮)
labels:	wayfinder:task
comments:	2
assignees:	
projects:	
milestone:	
issue-type:	
parent:	Newchanlun/NewChanlun#2293
sub-issues:	
sub-issues-completed:	
blocked-by:	
blocking:	
number:	2626
--
Part of #2293

## 目标

审计线 FM-80：结构主线，清单 B 的 B-1 至 B-5。总计划第 2.4 节 MA 一行：审计线在所审对象的声明锁定之后全程并行。计划附录第二节：FM-80 至 FM-85 的反例搜索从批 1 起跑，入库随被审模块。本票把这几组里该有机检反例、分离见证或判例记录的条目补齐，并把各组在 `formal_math/formalization.yaml` 的审核状态登记到位。

总计划第 5.2 节给本票的例外：含 `020:44` 与第 54 课折线。

## 范围

来源：总计划第 2.4、2.5、5.2 节（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）；#2296 计划附录 r2（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，该附录自述是规划稿，待证对象是目标，不是已证事实）。

各组的主题与处置（总计划第 1.2 节），以及 #2296 封闸审计给的现状分类（照录 #2598 第 1 项；该票写明数字与分类出自审计报告，做之前逐项复核）：

| 组 | 主题 | 封闸审计的分类 |
|---|---|---|
| B-1 | 级别升高三套规则 | 只有修复 |
| B-2 | 三段相连必有重叠 | 反例与修复都有 |
| B-3 | 五个谓词的等号口径 | 反例与修复都有 |
| B-4 | 分解唯一与多样并存 | 只有修复 |
| B-5 | 递归基底四种说法 | 只有修复 |

计划附录第七节列的本票条目（#2296 那一轮裁定带来的，是目标，不是已证事实）：

1. `zone` 与 `zZone` 分类相反的见证入 `Separation`。
2. 上级层方向筛选与奇偶筛选的分离见证。
3. 上级层非候选位置旧扫描器与 `thirdAt` 不一致的见证。
4. `020:44` 的当且仅当在不重组分解下为假。
5. 第 54 课折线的双分解。

所审模块 M1、M4 至 M8、M10、M13 至 M15、M17（总计划第 1.2 节的落点栏）。

## 与 #2598 的关系

#2598（冻结差额清单）第 1 项「46 组的机检反例与修复补齐」与第 2 项「30 组实际审核状态为空、目标为已分离的登记」写明做的时候按项拆子票。本票承接这两项里落在本票各组的部分；#2598 的其余五项不在本票。

## 做法

1. **逐组对照主干。** 对每一组与附录的每个条目，查主干 `Chan/Audit/Literal`、`Chan/Audit/Math`、`Chan/Audit/Separation`、`ChanTest` 与两份台账里已有什么，给出逐条表：已有（全限定名）、缺、性质上不适用（写理由）。封闸审计报告在分支 `wip/fm-pre-research-mirror` 提交 `c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae` 的 `pre-research/fm-pre-2296-seal-audit/`。
2. **补缺。** 缺的条目由主控写成 Lean 陈述：具体输入上的内核判例，或一般的否证定理。见证的输入要从构造出的行情或段表经主干定义算出，不用自由布尔或自由数值顶替（#2598 第 3 项点名的那类对照不算数）。
3. **非作者核验。** 封闭清单：见证能否编译；它说明的是否就是该条目所称的分离或否定；输入是否如第 2 步所要求；引文课行号是否逐字、归属是否正确。
4. **入库。** 见证进 `Chan/Audit/Math`、`Chan/Audit/Separation`、`Chan/Audit/Cases` 或 `ChanTest`，分支角色 `audit`；随被审模块的证明票合批送审。要新增或改动 `Chan/Audit/Literal` 的字面版声明时，走 `decl` 角色的 PR 与非作者声明评审，只增不改。
5. **登记。** `formalization.yaml` 的 `audit_status` 与 `HISTORY.md` 由 `decl` 角色的收尾 PR 更新。

## 验收

- 本票每一组与附录每个条目有结论：已入库（全限定名）、性质上不适用（理由）、或未决（写明缺什么）。
- 入库 PR 的七步闸门通过；非作者独立核验给出绑定 `head_sha`、`base_sha`、`base_branch` 与 `git patch-id --stable` 的 `PASS` 或 `PASS+NOTES` 后，由主控按 `.agents/playbooks/shipping.md` 合入。
- 关票前发结论对账评论（起草、非作者核对、发布）。

## 依赖

总计划第 5.2 节：依赖 #2296（已关闭）与所审模块的声明锁。条目的入库时点随被审模块所在批次。


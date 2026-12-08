**PASS。** 第一轮要求的十处均已落实，未发现越界改动。两个接口律反例、价格时序、层级与判例读数均在新基线核符。此结论绑定以下补丁。

核验者：非作者独立进程，实际模型 `gpt-6.2-astra`，推理档位 `xhigh`，本 PR 角色 `decl`。

```text
head_sha    396e3232616b7fea5cf39b066b63e27ef42913ef
base_sha    285b25acc9be0e057989f286ebf264c93dfa3ba5
base_branch main
patch-id    9908935b5382a9a2ba92729b8e4c659537bcd0fa
```

### 1. 新头的托管七步均通过

按头调用 `gh api …/commits/396e3232616b7fea5cf39b066b63e27ef42913ef/check-runs --paginate`，取得 `formal-math-pr`：app.id 15368，head_sha 等于绑定头，completed/success。运行事件为 `pull_request_target`。以下各行从 [运行 48018016031 的作业 147311762584](https://github.com/Newchanlun/NewChanlun/actions/runs/48018016031/job/147311762584) 用 `gh run view --job … --log` 取得。Orb 检出中 `git rev-parse <base>:formal_math/verification/runner/run.py` 为 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，与作业日志一致。

```text
FM_CI PREFLIGHT_OK mode=pr base=285b25acc9be0e057989f286ebf264c93dfa3ba5 head=396e3232616b7fea5cf39b066b63e27ef42913ef
FM MODE baseline trusted=285b25acc9be0e057989f286ebf264c93dfa3ba5 base=285b25acc9be0e057989f286ebf264c93dfa3ba5 head=396e3232616b7fea5cf39b066b63e27ef42913ef 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=285b25acc9be0e057989f286ebf264c93dfa3ba5:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.6s role=decl
FM STEP 2 fetch GREEN 3.1s 受信 840 个文件，内容 202 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 11.0s binary=/home/runner/work/_temp/fm-gate-xr4BPl/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.2s 202 个文件头
FM STEP 5 shape GREEN 497.5s 202 个文件分 46 组库导入，7766 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 449.0s 202 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 14.6s 202 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=285b25acc9be0e057989f286ebf264c93dfa3ba5 head=396e3232616b7fea5cf39b066b63e27ef42913ef
```

### 2. 返修范围与追平

用 `yaml.safe_load` 比较第一轮头 `e956ca00` 与返修 `b28c21a6`：46 组的组号、组序和键序不变；只有下节八组的 `history_revision` 各改一处。按第一轮评论原句逐一替换后，生成的整份 YAML 与返修及本轮头的 blob 逐字节相同。其余文字、引号、空白、注释、引文，以及 `audit_status`、`target_audit_status`、`delivery_state`、`exact_proposition`、`literal_lean_defs` 均未变。返修仅两个路径，YAML +8/−8，HISTORY +7/−1；后者的逐字比较见第 5 项。

`git merge-base --is-ancestor` 成立：旧基线是返修与新基线的祖先，新基线是本轮头的祖先。返修的父是第一轮头；本轮头的两个父依次正是返修、新基线；本轮 merge-base 等于新基线。比较「旧基线到返修」与「新基线到本轮头」的 `git diff --raw -z --no-renames --no-abbrev`，两份各 252 字节，`cmp` 相等；两路径与旧基线至新基线的主干改动零交集。该段主干在 formal_math 下只新增七个证明或测试文件，未改此处引用的见证。

从新基线重算 `git diff "$base_sha" "$head_sha" | git patch-id --stable` 得到上方 patch-id。按字段重算：22 个 `audit_status` 全是空改已分离；32 个 `history_revision`；1 个 `exact_proposition`，只在 B-16，共 55 个组字段。当前两文件 numstat 为 YAML +55/−55、HISTORY +7/−0。

### 3、4. 八处现文及其证据

以下逐处摘录本轮头的替换文字。第 3 项按第一轮评论的实际组号配对；第 4 项独立读新基线的 Lean 声明、定义和文档串，并在 OrbStack Ubuntu 用钉选 Lean 4.36.0 编译所需 49 个项目模块（含传递依赖）。外部依赖从只读挂载取已有产物。独立探针 `Probe.lean` 以 `decide +kernel`、定义相等及反证核验，退出 0。

**B-4**（[台账第 279 行](https://github.com/Newchanlun/NewChanlun/blob/396e3232616b7fea5cf39b066b63e27ef42913ef/formal_math/formalization.yaml#L279)）。第 3 项：逐字相同。第 4 项：相符。

> 此例不替代 FM60A-026 至 FM60A-028 两种分解的原图复算。

[Fm80Decomp:69](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/Chan/Audit/Separation/Fm80Decomp.lean#L69) 用 16 个构造价格生成 15 段。同一规则、同一原始切点 15，拆分塔的三卖为真，合并塔为假，探针重算相同。[判例清单](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/sources/cases/fm60a/inventory/classification.jsonl#L26)中，026 给局部价序，027、028 给同图的两种分解；构造塔没有输入原图端点。

**B-11**（[台账第 907 行](https://github.com/Newchanlun/NewChanlun/blob/396e3232616b7fea5cf39b066b63e27ef42913ef/formal_math/formalization.yaml#L907)）。第 3 项：逐字相同。第 4 项：相符。

> 依 #2628 与 PR #2636，FM60A-026 的四段反事实构造只复现价序，形态成立而正式三卖判否；具体窗口首位不过时序门时后位不顶替，固定核模板与主干几何在同输入上分离。

[Fm82Lesson54:29](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/Chan/Audit/Cases/Fm82Lesson54.lean#L29) 在反事实折线 19、12、16、6、10 上得到形态真、正式三卖假；仅把末价改为 12，触边例形态即为假。[Fm82ThirdPoints:65](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/Chan/Audit/Separation/Fm82ThirdPoints.lean#L65) 的首选是下标 2，虽然后位 3 过时序门，两处正式事件仍都是假；同文件第 83 行起，固定核 [4,8] 的四种模板配置全假，主干几何为真。026 的 AS6 对应这个反事实价序。

**B-12**（[台账第 976 行](https://github.com/Newchanlun/NewChanlun/blob/396e3232616b7fea5cf39b066b63e27ef42913ef/formal_math/formalization.yaml#L976)）。第 3 项：逐字相同。第 4 项：相符。

> 在这条成枢后恒为 11 的指定路径上，买入后没有任何时刻的价格严格高于买价 14；未证明全路径的 WeakSafetySpec。

[Fm82WeakSafety:42](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/Chan/Audit/Separation/Fm82WeakSafety.lean#L42) 与探针：时刻 8、9、10、11 的价格依次为 14、12、14、11。成枢后的越界下标取默认值 11。第 61 行起的定理覆盖这条路径上所有 t>8，不只是抽查几个时刻；其量词不遍历路径。

**B-14**（[台账第 1055 行](https://github.com/Newchanlun/NewChanlun/blob/396e3232616b7fea5cf39b066b63e27ef42913ef/formal_math/formalization.yaml#L1055)）。第 3 项：逐字相同。第 4 项：相符。

> 依 #2628 与 PR #2636，旧视角在切点 9 报正式三卖；同一段表随后从 17 回落到 15，未破切点 8 的一买低点 14，新视角在这段结束的切点 10 报次强二买。两账均为手构且深度 1，旧账用 noCapRule、切点 [0]、起点 0，新账用 sampleRule、切点 [0,8]、起点 8。

[Fm82BottomThirdSell:29](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/Chan/Audit/Cases/Fm82BottomThirdSell.lean#L29) 与探针：切点 8 确认价 14 的一买，旧账在 9 报三卖；从切点 9 的 17 回落至 10 的 15，新账在 10 报 intermediate 二买。两账段表相等、深度均为 1。旧账的规则、切点、起点为 noCapRule、[0]、0，新账为 sampleRule、[0,8]、8；两条规则的等式由内核按定义核过。

**B-17**（[台账第 1201 行](https://github.com/Newchanlun/NewChanlun/blob/396e3232616b7fea5cf39b066b63e27ef42913ef/formal_math/formalization.yaml#L1201)）。第 3 项：逐字相同。第 4 项：相符。

> 依 #2629 与 PR #2637，已入库的部分证据：一例在手构分解、读层器和只认指定前缀的分析器下，趋势背驰后始终不越沿；另一例在手构单枢帧上追加价格 5，越沿确认成立而落核不成立。后一例所用的 witnessRule 不满足全称接口律。

[Fm83Return:146](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/Chan/Audit/Math/Fm83Return.lean#L146) 的分析器只收 0 层指定前缀，手构账与读层器配合；其趋势背驰为真，此后价格在 8、9 间交替，始终高于上沿 7。[Fm83Consol:170](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/Chan/Audit/Separation/Fm83Consol.lean#L170) 的单枢帧追加 [5]，确认真、落核假。另在空段表、恒等序嵌入、i=j=0 上，witnessRule.rank 仍给 some 1，而[Rule:111](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/Chan/Defs/Level/Rule.lean#L111)要求有分即有 i<j；探针从逐点判假构造了 ¬InterfaceLaws witnessRule 的证明。

**B-18**（[台账第 1260 行](https://github.com/Newchanlun/NewChanlun/blob/396e3232616b7fea5cf39b066b63e27ef42913ef/formal_math/formalization.yaml#L1260)）。第 3 项：逐字相同。第 4 项：相符。

> 独立 c 段例用 anySeededRule；无独立 c 段的反向三类例另用不满足全称接口律的 witnessRule。两例的行情、规则和前后帧都不同。三标签全假的另一例由延拓后的完成账回看定位，时点 12 的大级前缀账当时没有完成块。

[Fm83Windows:148](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/Chan/Audit/Separation/Fm83Windows.lean#L148) 的前后帧用 anySeededRule，在该行情追加 [11] 后独立离开标签真。第 223、324、347 行的另一对帧用 witnessRule，在另一前缀追加 [8,9]，完成块止于末枢覆盖尾，反向三类标签真。该规则的反例同 B-17。[Fm83Turn:494](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/Chan/Audit/Separation/Fm83Turn.lean#L494) 的第三例三标签全假；内核算出前缀截至 12，大级前缀账有 0 个完成块，延拓账有 2 个，交界回看为 12。

**B-20**（[台账第 1348 行](https://github.com/Newchanlun/NewChanlun/blob/396e3232616b7fea5cf39b066b63e27ef42913ef/formal_math/formalization.yaml#L1348)）。第 3 项：逐字相同。第 4 项：相符。

> 主档与严格档的对照手给层 2、0 的帧，所用 rule 不满足全称接口律。全称字面反例另用 anySeededRule，手给层 2、1、0 的帧并从行情读取背驰与转折。两例都不从一座规范塔逐层提取；全称否证不排除逐层同级背驰的候选链，也没有给出其正向存在见证。

[Fm83Nest:179](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/Chan/Audit/Separation/Fm83Nest.lean#L179) 手给层 2、0 的帧；相同跨度、同一 validLower，主档真、严格档假。rule 在相同空表反例给 some 0，探针证明 ¬InterfaceLaws rule。[Fm83NestLiteral:175](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/Chan/Audit/Math/Fm83NestLiteral.lean#L175) 的分析器另选 anySeededRule，层 2、1 选给定帧，层 0 复用 W1 的手构帧；record 调用 DivOnline 与 TurnWithoutSameLevelDiv。内核算得三层的同级背驰为真、假、真，中层的无本级背驰转折为真。第 216 行以此链反驳全称式，没有构造另一条逐层都背驰的链。

**B-41**（[台账第 2432 行](https://github.com/Newchanlun/NewChanlun/blob/396e3232616b7fea5cf39b066b63e27ef42913ef/formal_math/formalization.yaml#L2432)）。第 3 项：逐字相同。第 4 项：相符。

> 031 在把 5386.39 暂作低点的条件下固定两处低价，改变一根高价作分型探针；043 固定 6124 起点和四段框架作成核方向探针。均非历史行情。027、028 已有符号分解及对 g7 的不同作者判定，本批未重建末段内部；依赖原图端点、分钟行情或 MACD 输入的部分未作独立回放。

[Fm85AuthorCases:78](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/Chan/Audit/Cases/Fm85AuthorCases.lean#L78) 把 10:16 的 5386.39 暂作低点，另一低点为 5386.47；固定两翼，把一根高价从 5386.50 改为 5386.60，探针所得顶的原始下标从 2 变成 1。043 的四段从 6124 起，两个相反起笔方向的三段窗均成核。回查[作者陈述库](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/sources/cases/fm60a/author-statements/kernel-cases.jsonl)：027 的 AS5 判 g7 为三卖，028 的 AS7 判 d7g7 为中枢震荡、非三卖；不同的是分类。审计模块没有重建这段内部，031、043 的输入是合成探针。

### 5. HISTORY 的 40 项与 YAML 一一对应

[导言第 3 行](https://github.com/Newchanlun/NewChanlun/blob/396e3232616b7fea5cf39b066b63e27ef42913ef/formal_math/HISTORY.md#L3)规定逐组对应非空 `history_revision`。分别从两文件提取组号，两个有序序列完全相同，各 40 个、不重复，按数值递增：B-1 至 B-32、B-36 至 B-38、B-41 至 B-45。原有 35 个逐组条目的整行字节与相对次序不变。第一轮的总述条目已移除；导言后新增的第 5 行和另加的 B-25、41、43、44、45 五条与评论给出的替换内容逐字相同。删去这段、所占空行及五条，恰好恢复基线文件。

按组核对批次段：22 组从空改已分离；仍空的 10 组分别为部分证据 B-6、10、17、22、37 和 B-27、30、39、40、46；原已否证 B-2、3、9、23、36、38、42，原不可证伪 B-33、34、35、43、45，原判例记录 B-41、44，均未改。五组部分证据的缺项与 #2627 至 #2630 结论吻合。B-16 记在线与后验分离；B-17 的 D2 仍是 [Closeout2322Witnesses:511](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/ChanTest/Closeout2322Witnesses.lean#L511) 对任意自然数期限的否定。B-25 的组状态与 [M14 子命题的否证](https://github.com/Newchanlun/NewChanlun/blob/285b25acc9be0e057989f286ebf264c93dfa3ba5/formal_math/Chan/Audit/Math/Fm84M14.lean#L208) 分开；B-41 范围见上；B-43、44、45 分别对应未兑现预告与开放问题、编注与作者断言、开放预判与实证，各与本组登记一致。另从 GitHub 读取 [#2636](https://github.com/Newchanlun/NewChanlun/pull/2636)、[#2637](https://github.com/Newchanlun/NewChanlun/pull/2637) 的 mergeCommit，分别是 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`、`dbb91e0dbb40e51c31210d7258e54891cb4b56ec`，与批次段一致。

### 6. 正文只改了声明的两处

从 GitHub GraphQL 的 `userContentEdits` 取得全部两个版本，无下一页。按与 `gh pr view -q .body` 相同的尾换行比较：原版 3641 字节，与第一轮保存的正文相同；新版 4347 字节。把原版「已做的检查」第二条按第 10 条替换，再插入「第一轮独审（」段，逐字节得到新版。86 名现在明确限定为本批证据清单，脚本检查写成「未发现」，预检给出起草提交与回报原文。其后一项主控未重做的说明未改。

新段的评论链接、返修提交、八组名单、HISTORY 总述改段并增五项及正文第二条修改，均与实物相符。「内容」指定的旧提交对仍为 YAML +55/−55、HISTORY +1/−0；新段已明说后者是返修前数字。结构差分在新绑定仍是 55 项。其余正文没有因返修改变而失实。

### 7. 没有新课号或课行号引文

按组、按变动字段比新基线与头的课号及课行号出现次数，逐项相同；46 组的 `citations` 数组相同。相对第一轮，B-4、B-11 各去掉一处「第 54 课」，换入的是判例号。HISTORY 新段及五个新条目也没有新课号或课行号。第一轮已放行且与返修相邻的范围限定仍成立。

**继承范围。** [第一轮完整评论](https://github.com/Newchanlun/NewChanlun/pull/2646#issuecomment-7510175407) 绑定头 `e956ca00062f2fe2e4c91ec65f814017b205a08e`、基线 `dbb91e0dbb40e51c31210d7258e54891cb4b56ec`。22 个分离状态的逐组依据、32 条修订中未改的句子、既有引文、B-42 交付字段回退及未受影响的起草来源，沿用该轮结论；本轮重新裁定的是上列十处返修及新绑定的差分和闸门。

**观察。** 派审时的 `main` 为 `10cd29857b1805699638177e05324c6cf152c2e5`，是本轮基线的直接子提交，只改 `rust/`。此后的追平和机械重绑定、合入时的 `ci-ok` 与 DevSkim 由主控处理，不在本轮 PASS 内。

发评前读回：头与绑定相同；正文 4347 字节，SHA-256 为 `d21a5b76bd0af79ce69e067a1f608ee4ec15f20f08b4639a137ce270d083e7d2`；同次查询的远端 main 为 `10cd29857b1805699638177e05324c6cf152c2e5`。[镜像核验记录](https://github.com/Newchanlun/NewChanlun/blob/a5c444c13f4e01352e18cc8ffa1cb51308ec8f3f/pre-research/fm-pre-verify-2646-r2/REPORT.md)。

**第二轮核验：PASS。** 第一轮指定的两句已经逐字替换。两个枚举列出构造结局和走势阶段，三个函数才读取观察起点对应的那一次构造。新绑定的七步闸门首次运行全部通过。

核验者：非作者独立工位，`gpt-6.2-astra`，`xhigh`。分支 `decl/fm-w3-rhythm`，角色 `decl`。

```text
head_sha    755fbafe43e82031caa164f4163eb4f317a0e4e2
base_sha    dacdab9ead1f96e4abd55bf39a8cc9207fd17d37
base_branch main
patch-id    722ee0684ff4287a739336b57ce707f454eb204e
```

**返修与合并。** `git diff --numstat 31444e8c 81e835f7` 仅列 `formal_math/HISTORY.md` 和 `formal_math/formalization.yaml`，各 1 增 1 删。`81e835f7` 的唯一父提交是 `31444e8c`。从[第一轮 BLOCK 评论](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7487900894)取出两对原句和替换句，分别在旧文件上替换一次，结果与返修提交的两个完整文件逐字节相同。合并后的两个文件各保留对应新句一次。

`git show -s --format=%P` 给出的 head 两个父提交依次是 `81e835f726e3c5c5eb571c25a2ce2e1727ae9173` 和 `dacdab9ead1f96e4abd55bf39a8cc9207fd17d37`。`git merge-tree --write-tree` 对这两个父提交退出 0，输出 `08938c54b01b34bf626c5c45cd9ac6f4b6aaf959`，与 `head^{tree}` 完全相同，两份台账均无手工改树。

主干 `703d9e2c..dacdab9e` 的完整差分只有三项：`formal_math/Chan/Defs/Signal/Points.lean`（3 增 0 删）、`formal_math/HISTORY.md`（2 增 2 删）、`formal_math/formalization.yaml`（2 增 2 删）。两份台账改的是 B-10 和 B-21。`Points.lean:133,155,162` 的三处新增分别在 `secondStrength?`、`isSecondBuy`、`isSecondSell` 的文档串内；去掉这三个文档串，两版文件逐字节相同。主干这一步对声明锁及所列受信路径运行 `git diff --name-only`，输出为空。

**1. 七步闸门。** Apple Silicon Mac，Orb Linux aarch64，Lean 4.36.0。独立克隆检出绑定的基线，从基线执行 `python3 -I formal_math/verification/runner/run.py`；工作目录在 tmpfs，九个依赖包使用外置 APFS 独占副本。串行运行，`memory.max=10737418240`，退出 0。

```text
FM STEP 1 precheck GREEN 0.5s role=decl
FM STEP 2 fetch GREEN 8.0s 受信 840 个文件，内容 133 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 4.8s binary=/tmp/fm-pre-verify-2607-r2/gate-1/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369
FM STEP 4 headers GREEN 0.1s 133 个文件头
FM STEP 5 shape GREEN 175.6s 133 个文件分 35 组库导入，5452 条命令，124 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 121.0s 133 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 7.5s 133 个模块，3628 条锁行
FM RESULT GREEN 七步全绿
```

**2 至 4. 定义、声明锁、差分范围。** head 的 `Rhythm.lean` 与 `ba17b8449a677874ef511bc28338af17a7b13f02:pack/w3-stmts/draft/RhythmFused2.lean` 逐字节相同，实算 SHA-256 均为 `375af84a0ecdcc0e62294e8e2f91cb08e6a7e39438ac1c1f01535bdd679d3c5c`。定义本身的八项沿用[第二轮封闸 PASS](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7485492933)。新文件共 86 行，唯一导入为第 3 行 `public import Chan.Defs.Signal.Points`，禁用构造命中 0。

声明锁 3564 条变为 3628 条，删旧键 0、改旧值 0、新增 64。按全名相等或后接点号的子名统计，省略前缀 `Chan.Defs.Signal.`：`ConstructionOutcome` 23、`Rhythm` 23、`constructionOutcome?` 6、`inConstruction` 1、`instDecidableEqConstructionOutcome` 3、`instDecidableEqRhythm` 3、`rhythmAt?` 5，越界 0。基线与 head 均与按键排序、两空格缩进、保留 Unicode、末尾一个换行的 JSON 重编码逐字节相同。

`git diff "$base_sha" "$head_sha" | git patch-id --stable` 得到上列 patch-id。`git diff --name-status` 和 `--numstat` 的完整结果如下，未改 `formal_math/Chan/Defs/` 下任何已有文件。

```text
状态  增  删  路径
M      1   1  .github/devskim-reviewed-1488.json
A     86   0  formal_math/Chan/Defs/Signal/Rhythm.lean
M      1   1  formal_math/HISTORY.md
M      2   1  formal_math/formalization.yaml
M     64   0  formal_math/statement-lock.json
```

**5. DevSkim。** 相对新基线，复核清单只变了声明锁一项；其余 48 个文件项、顺序和顶层字段不变。锁文件实算 SHA-256 与登记值同为 `7e6ca09dcfe3bf4fa0dac83926b66b4f4cddcd28e782237681a22ea22461f9ca`，登记结果 3628 个。用 DevSkim `1.0.90+fb2d676ce4` 复扫上述五个差分文件：原始结果 3628 个，全部在声明锁上，逐项精确排除 3628 个。`scripts/devskim_sarif_gate.sh` 对仓内基线新增 0，退出 0。

**6. 台账。** `Rhythm.lean:17,65` 定义的是两个枚举；`:30` 在 `d.origin` 查一类点，`:60` 从该结果判断是否仍在构造，`:79` 在同一起点读取买卖两侧，均未寻找别的起点。分型版的区间和边沿分别在 `Fractal.lean:51,95`。HISTORY 只改 B-27 一行；YAML 只改 B-27 的 `history_revision` 和 `target_modules`，后者仅增加 `Chan.Defs.Signal.Rhythm`。HISTORY 冒号后的正文去反引号，与 YAML 修订文字完全相同；基线 B-27 及相邻 B-26 也是此对应关系。

**7. PR 正文。** 与第一轮正文快照逐行比较，新开头的两个提交和五文件增删数对应上表；新增两条提交说明分别对应上述逐句返修和自动合并树。新增的 SafeCode 六项按本轮绑定复核：定义摘要、声明锁计数、台账对应关系、patch-id 均如上；预检原样输出 `PRECHECK GREEN OK 755fbafe43e82031caa164f4163eb4f317a0e4e2 role=decl`；断网 `bwrap`、只读挂载依赖的 `lake build --wfail Chan.Defs.Signal.Rhythm` 退出 0。其余事实陈述未变，沿用[第一轮核验第 7 项](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7487900894)；文末仅多一个换行。

**观察。** 基线和 head 的 B-27 都已列 `Chan.Defs.Glossary`，两者均无同名的 `formal_math/Chan/Defs/Glossary.lean` 文件；本次新增的目标模块有对应文件。开工及发评前，PR 头均为上述 head。发评前远端 `main` 为 `dacdab9ead1f96e4abd55bf39a8cc9207fd17d37`，与绑定基线相同。


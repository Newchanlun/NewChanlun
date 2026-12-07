**第三轮独立重绑定：INFRA。** 三次七步闸门均因另一项闸门启动而按串行要求中止。第 6 步没有完成，第 7 步没有运行，本记录不能作为合入所需的 PASS。其余五项核验通过：唯一手工冲突的消解可逐字节重建，DevSkim 基线外新增 0。

核验者：非作者独立工位，`gpt-6.2-astra`，`xhigh`。分支 `decl/fm-w3-rhythm`，角色 `decl`。

```text
head_sha    42fba2571d54e66ead584f25156190d3bea9fcdc
base_sha    a12c0e897f0361073503f9b34d051be8c5631173
base_branch main
patch-id    bc53f3bb41605149674d9f6c954654bf0177e38d
```

**1. 合并与冲突。** `git rev-list --parents -n 1 "$head_sha"` 输出：

```text
42fba2571d54e66ead584f25156190d3bea9fcdc 755fbafe43e82031caa164f4163eb4f317a0e4e2 a12c0e897f0361073503f9b34d051be8c5631173
```

`git merge-tree --write-tree` 退出 1，生成树 `26f64c004e8e445d9d648079a236715db1f283ad`，仅报 `.github/devskim-reviewed-1488.json` 内容冲突。用 `git ls-tree -rz` 比较自动树和提交树，均为 6824 个叶路径；除该文件外，所有路径、模式、类型和对象 ID 相同。

清单中 50 项路径及次序与基线相同，顶层其余字段相同，唯一变项为 `formal_math/statement-lock.json`。取基线清单，仅把该项换成第一父提交的完整条目，再以紧凑分隔符编码并加一个换行，所得字节与 head 相同。基线同样编码也与其原件逐字节相同。

**2. 追平范围。** `git diff --name-status dacdab9e a12c0e89` 全部输出如下。指定受信路径、`formal_math/Chan/` 下的 Lean 文件、声明锁和两份台账均未命中。

```text
M  .github/devskim-reviewed-1488.json
A  formal_math/sources/admit-tier2/DEFERRED.md
A  formal_math/sources/admit-tier2/README.md
A  formal_math/sources/admit-tier2/SHA256SUMS
A  formal_math/sources/admit-tier2/SPEC-TIER2.md
A  formal_math/sources/admit-tier2/batch-0001.jsonl
A  formal_math/sources/admit-tier2/check_tier2.py
A  formal_math/sources/admit-tier2/selftest_tier2.py
```

**3. 七步闸门。** 独立检出绑定基线后执行其 `run.py`，工作目录为 tmpfs，九个依赖使用外置 APFS 独占副本。每次均等待其他运行器退出并从第 1 步开始。前两次遇到 #2604 启动下一轮，第三次遇到 #2610 开始核验；只中止了本任务。逐步结果及原始故障行：

```text
运行     1 precheck  2 fetch  3 auditor  4 headers  5 shape  6 build  7 env
第一次   GREEN       GREEN    GREEN      GREEN      SIGNAL   未运行   未运行
第二次   GREEN       GREEN    GREEN      GREEN      SIGNAL   未运行   未运行
第三次   GREEN       GREEN    GREEN      GREEN      GREEN    SIGNAL   未运行

第一次：FM FAULT shape SIGNAL - 运行脚本收到信号 15，中止
第二次：FM FAULT shape SIGNAL - 运行脚本收到信号 15，中止
第三次：FM FAULT build SIGNAL - 运行脚本收到信号 15，中止
```

**4. DevSkim。** 用本机缓存的 `devskim-scanner:1.0.90` 断网扫描五个差分文件，再运行 `scripts/devskim_sarif_gate.sh`：原始结果 3628，全部位于声明锁；清单登记 3628，精确匹配 3628，基线外新增 0，退出 0。锁文件实算 SHA-256 与清单登记值均为 `7e6ca09dcfe3bf4fa0dac83926b66b4f4cddcd28e782237681a22ea22461f9ca`。主干新增的 `formal_math/sources/admit-tier2/check_tier2.py` 完整条目原样保留。

**5. 复用第二轮结论。** `git rev-parse <提交>:<路径>` 在第二轮 head 与本轮 head 得到相同 blob：

```text
432b5fcf0ce0596010133241164658c25bb245f5  formal_math/Chan/Defs/Signal/Rhythm.lean
2a0cd228a72bb87d1ec820ff9e26ff763a01fcf2  formal_math/statement-lock.json
83d5e2deeafc2fbc3d30a65f666264da848f7c8c  formal_math/HISTORY.md
3020d4a466c8aa19a03e2986f8c3ee876f18583f  formal_math/formalization.yaml
```

据[第二轮 PASS 评论](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7488286629)与[第二轮证据](https://github.com/Newchanlun/NewChanlun/tree/1216429b448cb3e26aa4e02c563184473032f54a/pre-research/fm-pre-verify-2607-r2)：定义文件与封闸稿字节相同，SHA-256 为 `375af84a0ecdcc0e62294e8e2f91cb08e6a7e39438ac1c1f01535bdd679d3c5c`；声明锁从 3564 条增至 3628 条，旧键删除 0、改值 0，新增 64 条均在指定七个名字范围内，格式不变。台账仅改 B-27，两处文字符合定义；HISTORY 冒号后去反引号等于 YAML 的 `history_revision`。

**6. PR 正文。** 与第二轮发评前的正文快照比较，仅新正文第 5、35、56 至 63 行变化。开头两个提交号与绑定一致，`git diff --numstat` 实测如下，唯一新增文件为 `Rhythm.lean`，无已有定义文件改动。

```text
增  删  路径
 1   1  .github/devskim-reviewed-1488.json
86   0  formal_math/Chan/Defs/Signal/Rhythm.lean
 1   1  formal_math/HISTORY.md
 2   1  formal_math/formalization.yaml
64   0  formal_math/statement-lock.json
```

新增提交说明中的父序、PR #2608 的八个路径及唯一冲突与第 1、2 项一致。SafeCode 新增五项中，清单、摘要和 blob 对应第 1、4、5 项；预检实跑输出 `PRECHECK GREEN OK 42fba2571d54e66ead584f25156190d3bea9fcdc role=decl`；`git diff "$base_sha" "$head_sha" | git patch-id --stable` 重算值与正文一致。末项“本机没有 DevSkim 扫描镜像，没有复跑扫描门”指 SafeCode，是主控对其机器的记录；第 4 项是本轮在 Mac 上独立取得的扫描结果。

**观察。** 开工、发评前及收尾时，PR 头均为绑定 head。发评前 PR 的 `baseRefOid` 仍报绑定基线；收尾直接查询 `refs/heads/main` 得到 `922986af6a5e4fe707e261bd48fec89e9b8a0c7c`，比绑定基线前进 1 个提交。主干前进不改变本轮 INFRA。三次尝试已用完；主控需安排独占窗口，对拟合入的绑定另行取得完整的七步结果。


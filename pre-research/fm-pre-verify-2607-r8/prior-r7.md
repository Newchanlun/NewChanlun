**第七轮独立重绑定：PASS。** 两次追平均为 Git 自动合并，五个 PR 文件的原始差分与第六轮逐字节相同。托管七步全绿，声明锁 3628 行。

核验者：非作者独立工位，`gpt-6.2-astra`，`xhigh`。分支 `decl/fm-w3-rhythm`，角色 `decl`。

```text
head_sha    9203149f2236523ec18aaff94199eacefb710c33
base_sha    29704462153c598557809cf3fc97e40bc461f1cc
base_branch main
patch-id    bc53f3bb41605149674d9f6c954654bf0177e38d
```

**1. 两次合并均无手工改树。** `git rev-list --parents -n 1` 输出，每行依次为提交、第一父、第二父：

```text
4273468e528d652acbf53ca888af995699096dbb 7e0a72f92efeeaa861ce1c4ca7229608b99fa1da 04c0736130cf3785ff5d24df3347f795835b5761
9203149f2236523ec18aaff94199eacefb710c33 4273468e528d652acbf53ca888af995699096dbb 29704462153c598557809cf3fc97e40bc461f1cc
```

对两对父提交运行 `git merge-tree --write-tree`，均退出 0，输出依次为 `9220c3c0823085964f23969cee799965184b88fd`、`d00ce6a9053794eba742c74ff083531678ddca9e`，分别等于对应提交的 `^{tree}`。对第六、七轮各自 base 到 head 的 `git diff --raw -z --no-renames --no-abbrev`，`wc -c` 均为 657，`cmp` 退出 0。两轮 head 的 `formal_math` 树均为 `9da1ebcb166c3ce6117b91d502442b256af03d39`。`git diff "$base_sha" "$head_sha" | git patch-id --stable` 重算结果为上列 patch-id。

**2. 追平引入 11 个路径。** `git diff --name-status 642a0f86 29704462` 完整输出：

```text
M	.github/workflows/ci.yml
M	rust/src/bin/s_session_v2/content_store.rs
M	rust/src/bin/s_session_v3/admission_anchor.rs
M	rust/src/bin/s_session_v3/admission_private/mod.rs
M	rust/src/bin/s_session_v3/audit_budget.rs
M	rust/src/bin/s_session_v3/history.rs
M	rust/src/bin/s_session_v3/ordinary_materials.rs
M	rust/src/s_content.rs
M	rust/src/s_content/capture_allocation/work.rs
M	rust/src/s_content/job.rs
M	rust/src/s_content/path.rs
```

没有 `formal_math/` 下的路径，也没有指定受信路径。最后一段 `04c07361..29704462` 只改 `.github/workflows/ci.yml`：`sandcastle-ts` 将 Wayfinder 和 Sandcastle 的 Node 测试分两组并发运行，分别检查退出码。未改 formal_math 闸门、预检、DevSkim 或 `ci-ok` 的相关汇总条件。

**3. 托管七步闸门。** [运行 47889597529，作业 146875922560](https://github.com/Newchanlun/NewChanlun/actions/runs/47889597529/job/146875922560)。`formal-math-pr` 的 `app.id=15368`，`completed/success`，check-run 与运行的 head 均为本轮 head。事件为 `pull_request_target`；基线上的工作流 `.github/workflows/formal-math.yml` 的 blob 为 `a661678e15c3e567d559c4329f3785c1c7af1bf9`，沿用[第四轮](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7489485472)对「从受信主干检出、只取 PR 头对象」的核对。基线 `run.py` 的 blob 为 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，与日志相同。以下为本轮 `gh run view --job 146875922560 --log` 结果行，仅去掉作业前缀和时间戳：

```text
PRECHECK GREEN OK 9203149f2236523ec18aaff94199eacefb710c33 role=decl
FM_CI PREFLIGHT_OK mode=pr base=29704462153c598557809cf3fc97e40bc461f1cc head=9203149f2236523ec18aaff94199eacefb710c33
FM MODE baseline trusted=29704462153c598557809cf3fc97e40bc461f1cc base=29704462153c598557809cf3fc97e40bc461f1cc head=9203149f2236523ec18aaff94199eacefb710c33 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=29704462153c598557809cf3fc97e40bc461f1cc:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.5s role=decl
FM STEP 2 fetch GREEN 1.7s 受信 840 个文件，内容 142 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 7.3s binary=/home/runner/work/_temp/fm-gate-2hIrur/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.1s 142 个文件头
FM STEP 5 shape GREEN 257.7s 142 个文件分 37 组库导入，5899 条命令，132 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 239.3s 142 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 9.1s 142 个模块，3628 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=29704462153c598557809cf3fc97e40bc461f1cc head=9203149f2236523ec18aaff94199eacefb710c33
```

**4. PR 正文未变。** 当前正文与第六轮发评快照 `body-final.txt` 均为 11149 字节，`cmp` 退出 0。正文按明确的提交号记到 `7e0a72f9`，两次追平均未使这些陈述失实。

**5. 沿用前轮证据。** 据第 1、4 项，沿用[第六轮 PASS](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7491286271)对正文各句的核对及其所引记录：

* [第二轮](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7488286629)：定义文件 SHA-256 为 `375af84a0ecdcc0e62294e8e2f91cb08e6a7e39438ac1c1f01535bdd679d3c5c`；声明锁旧条目无删改，新增 64 条均在指定七名内，格式不变；两处台账只改 B-27，文字与定义相符且彼此对应。
* [第三轮](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7489324474)：DevSkim 复核清单只改声明锁一项，摘要与锁文件相符；扫描门精确匹配 3628 项，新增 0。
* [第五轮](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7490511162)指出的执行地点误述已由第六轮核实订正。[主控机械重绑定记录](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7491770382)绑定的是中间提交 `4273468e`。

**观察。** 发评前 PR 头未变，远端 `main` 仍为绑定的 `29704462153c598557809cf3fc97e40bc461f1cc`。


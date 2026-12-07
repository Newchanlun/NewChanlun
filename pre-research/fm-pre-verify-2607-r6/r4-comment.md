**第四轮独立重绑定：PASS。** 托管作业在指定基线和 PR 头上跑完七步，第 6 步构建了全部 133 个模块，第 7 步核对了 3628 条锁行。第三轮唯一的证据缺口已补齐。

核验者：非作者独立工位，`gpt-6.2-astra`，`xhigh`。分支 `decl/fm-w3-rhythm`，角色 `decl`。

```text
head_sha    42fba2571d54e66ead584f25156190d3bea9fcdc
base_sha    a12c0e897f0361073503f9b34d051be8c5631173
base_branch main
patch-id    bc53f3bb41605149674d9f6c954654bf0177e38d
```

**托管证据。** [运行 47864474206，作业 146786966065](https://github.com/Newchanlun/NewChanlun/actions/runs/47864474206/job/146786966065)。按提交查询，`formal-math-pr` 的 `app.id=15368`，状态为 `completed/success`。运行和作业的 `head_sha` 均等于上述 head；运行关联 PR #2607，事件为 `pull_request_target`，路径为 `.github/workflows/formal-math.yml`。

[基线工作流第 60 至 99 行](https://github.com/Newchanlun/NewChanlun/blob/a12c0e897f0361073503f9b34d051be8c5631173/.github/workflows/formal-math.yml#L60-L99)只检出 `main`，以检出提交作为 base；随后只抓取 PR 头对象到 `refs/fm-pr/head`，核对事件 SHA，不检出 PR 代码。独立克隆中 `git rev-parse` 得到的基线 `run.py` 对象号与日志的 `FM RUNNER blob` 相同。以下为作业原始结果行，已去掉时间戳和作业前缀：

```text
FM_CI PREFLIGHT_OK mode=pr base=a12c0e897f0361073503f9b34d051be8c5631173 head=42fba2571d54e66ead584f25156190d3bea9fcdc
FM_CI PACKAGES_OK count=9
FM MODE baseline trusted=a12c0e897f0361073503f9b34d051be8c5631173 base=a12c0e897f0361073503f9b34d051be8c5631173 head=42fba2571d54e66ead584f25156190d3bea9fcdc 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=a12c0e897f0361073503f9b34d051be8c5631173:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.4s role=decl
FM STEP 2 fetch GREEN 1.8s 受信 840 个文件，内容 133 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 7.2s binary=/home/runner/work/_temp/fm-gate-eQDIBs/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.1s 133 个文件头
FM STEP 5 shape GREEN 232.6s 133 个文件分 35 组库导入，5452 条命令，124 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 238.6s 133 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 8.7s 133 个模块，3628 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=a12c0e897f0361073503f9b34d051be8c5631173 head=42fba2571d54e66ead584f25156190d3bea9fcdc
```

**沿用证据。** 本轮重算的稳定 patch-id 如上。PR 头与第三轮相同，正文与第三轮发评前快照逐字节相同（8883 字节）。据[第三轮记录](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7489324474)，差分限于五个文件，二父合并仅 DevSkim 清单需手工消解，消解可逐字节重建；追平范围和正文相符，扫描门新增 0。第三轮确认四个文件的 blob 与第二轮相同，故沿用[第二轮 PASS](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7488286629)：定义文件摘要相符，声明锁无旧键删除或改值，新增 64 条均在七名范围内且格式不变，两处台账仅改 B-27，文字相符。

**观察。** 核验时远端 `main` 为 `922986af6a5e4fe707e261bd48fec89e9b8a0c7c`，较绑定基线前进 1 个提交。追平由主控处理；本结论绑定上列提交。


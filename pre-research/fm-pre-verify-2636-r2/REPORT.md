# PR #2636 第二轮独立核验

核验者：gpt-6.2-astra，xhigh。head_sha `dc50ea726ed52eeab5741b63b15dc9564ddc0634`，base_sha `6ee0c9cdf6ba31283d94883f2830aa833cde8109`，base_branch `main`。任务书 SHA-256 核符，起始 PR 头和分支 audit/fm-w4-wave1 核符。正文 13412 字节，摘要与任务书一致。开工时外置盘可用 19 GiB，Mac 系统数据盘 61 GiB，Orb /var/tmp 可用 58 G，详见 disk.log。

第 1 项通过。[托管运行 47980708045、作业 147189055464](https://github.com/Newchanlun/NewChanlun/actions/runs/47980708045/job/147189055464) 是 pull_request_target；绑定头的 formal-math-pr 由 app.id 15368 给出 completed/success。基线 Git 树独立解析 runner/run.py 得 ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0，与日志一致。gate.log 留存预检、基线、七步及总结果的原始结果行。第 1 步 role=audit，第 7 步 172 个模块、3664 条锁行。

第 2 项通过。git.log 记录稳定补丁标识 c1a62dbd8ad05348e9dd7ea086e6016152114eee。返修提交相对第一轮头只改四个 /-- 文档串，新增 4 行、删除 5 行。两组 `git diff --raw -z --no-renames --no-abbrev` 都是 2906 字节且逐字节相同。绑定差分只有 formal_math/Chan/Audit 下 19 个新增文件，没有修改既有文件，定理陈述和证明无差分。

第 3 项通过。逐处对读第一轮评论 1 至 4 条和返修提交的四个源码变更块，替换句相同。Fm80UpperScan 第 24 行只换首句，跨到第 25 行的后一句原样保留。

第 4 项通过。独占预编译依赖在 Orb 原生盘；先对外部导入做 lake build --no-build，再编本轮所需模块，未启动闸门。probe.sh 的四组 Lean 4.36.0 `decide +kernel` 检查均通过。B-9：前 26 根末价 44，五笔，段状态只含开放；前 27 根末价 53，六笔，段状态依次为确认、开放。完整行情八笔，取前六笔时首段为 noGap。B-6：从 4a 到 4b 的四步差都是 b-a；八笔见证左翼至底为 1 到 0，末底至右翼为 4 到 5；相等端点输入的中间为平价且零笔。附录 3：将十个上层区间逐一与 ceS0_P1P2 区间两端乘 10 比较均相等，命中下标 6。B-10：定义在 cut-2 判一买，取后面两段验上、下，按 cut-3、cut-2、cut-1 读末价；段完成是 StageLedger 输入约定。低回试和高回试分别返回 (14,17,13)、(14,17,15)；缺段、反弹方向不合、cut<3 均返回 none。

第 5 项阻断，仅三句话，原句和替换全文见 BLOCK.md。text.log 逐条匹配了第一轮第 5 至 9 条，三份草稿逐文件比对结果见 git.log。历史执行的七个目标及退出 0 见 local-rebuild.log；其中不含 Fm82Oscillation，七个目标的传递导入也不含它，见 local-imports.log。两次追平的提交与补丁无误，早期两次 NOT_ANCESTOR 分别记录在 early-preflight.log 与 repair-preflight.log。

第 6 项无另行阻断。只有 SegmentBoundaryRefutation 从 67 变 66 行，19 文件总计从 1360 变 1359；正文第 95 行对历史表已作限定。四处补丁没有新增课号与行号引文。旧头的 15 份草稿原样不能沿用，误用处已计入第 5 项。

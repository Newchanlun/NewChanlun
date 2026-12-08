独立验收：PASS

verifier: gpt-6.2-astra（xhigh）  
head_sha: `c22fc9818889658f915c516ffd6623e785571455`  
base_sha: `6077b25898ea3c35859929537bc75219837f418e`  
base_branch: `main`  
patch_id: `0b2a57d540646ea1a9a12a5988a9d89c42b72b20`

`formal_lab/tools` 的树与第一轮已验收的 `4775b43c6a` 相同，继承[第一轮第 1 至 5 项的结论](https://github.com/Newchanlun/NewChanlun/pull/2641#issuecomment-7506447488)。本轮实审 [README 第 48 行关于检出历史的一句](https://github.com/Newchanlun/NewChanlun/blob/c22fc9818889658f915c516ffd6623e785571455/formal_lab/README.md#L48)。开工时 PR 头与冻结 head 一致。

1. **增量范围：通过。** `git diff -U0 4775b43c6a c22fc98188` 只改上述一句；两端 `git rev-parse <提交>:formal_lab/tools` 均得 `c420e330ed3d755871678321a5c8b6bcb019eb51`；`git diff <base_sha> <head_sha> | git patch-id --stable` 与作者所报一致。各命令均退出 0。
2. **浅历史行为：通过。** 两种浅边界下，`git rev-parse --is-shallow-repository` 均返回 `true`（退出 0）。边界在台账基线 `37cb70ab` 时，`python3 -I formal_lab/tools/lab.py admit --check` 报 `LAB GREEN OK 69`（退出 0）；边界收至 HEAD 时，同一命令报 69 条 `LEDGER_COMPUTED … base_commit`（退出 1），按名称与受影响条目一一对应。恢复完整历史后原命令重跑即绿（退出 0）。
3. **首轮结论继承：通过。** 工具树相同；第 2 项恢复完整历史后的运行即为冻结 head 上的 `python3 -I formal_lab/tools/lab.py admit --check`，末行 `LAB GREEN OK 69`（退出 0）。

**观察：** 当前 69 条台账记录共用基线 `37cb70ab`，所以截断这条祖先链会同时影响全部 69 条。

[第二轮 PR 评论](https://github.com/Newchanlun/NewChanlun/pull/2641#issuecomment-7506645866)

## 开工磁盘余量

Mac 的 `df -h /Volumes/AgentStorage /private/tmp` 与 Orb 的 `df -h /var/tmp` 输出如下。宿主各卷的完整输出见 [host-df.log](host-df.log)。

```text
Filesystem      Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk7s1   931Gi   912Gi    19Gi    98%     12M  199M    6%   /Volumes/AgentStorage
/dev/disk3s5   926Gi   821Gi    60Gi    94%     16M  633M    2%   /System/Volumes/Data

Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       115G   57G   58G  50% /
```

## 复核入口

[增量原文与树对象](scope.log)来自独立的全历史稀疏克隆，稀疏路径为 `formal_math formal_lab scripts`。检出 head 的直接父提交是第一轮 head。宿主上的只读金源为 7.2 GiB；[依赖日志](deps.log)记录了 Orb 原生文件系统中唯一的依赖副本及 Mathlib 实际路径。

[三种历史条件和退出码](checks.log)来自同一检出、同一台账的三次串行运行，使用 Lean 4.36.0，`LEAN_NUM_THREADS=4`。用 `GIT_SHALLOW_FILE` 设置子进程可见的浅边界；`git merge-base --is-ancestor 37cb70ab HEAD` 在三种条件下依次退出 0、1、0。原始输出见[基线可达](reachable.log)、[链被截断](cut.log)和[恢复完整历史](restored.log)。[复现脚本](cases.sh)按条目名称核对红行，而非只数行数。

第一轮两个自测按任务约定继承，未重跑。托管 CI 另由主控核对。评论发布后，本轮 Orb 检出与依赖副本已清理。

独立验收：BLOCK

verifier: `gpt-6.2-astra / xhigh`  
head_sha: `6e09ecafa4e827754e96e3de1d1d8b48d01c9028`  
base_sha: `f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d`  
base_branch: `main`  
patch_id: `04efc91a1d882b2730783246efb4b60d993bfba1`

1. 通过。冻结差分共 7 个文件，全部位于 `formal_lab/`；未改台账或 `formal_lab/ChanLab/`。
2. 通过。两项 `lab.py` 自查分别输出 `LAB GREEN OK 69`、`LAB SELFTEST GREEN 29/29`；`sm.py selftest` 末行为 `{"selftest":"通过"}`，三项均退出 0。
3. **阻断。** 甲步报出 5 个 `redundant` 前提；逐个独立删参并重建，4 个退出 0，`rewindPivots_spec.hw_scan` 的 `lake build --wfail` 退出 1。
4. 通过。`AltBasics` 共 32 个 `necessary`，按输出序取第 1、5、9、13、17、21、25、29 条。八份原见证均经 `lake env lean` 退出 0；从原定理另写的 `decide +kernel` 检查也全部通过：其余前提为真，被删前提与结论各自为假。
5. 通过。原夹具覆盖四态；自制两条定理使用相同的前提和结论，证明取 `Or.inl h` 时为 `undecided`，改用 `Or.inr rfl` 时为 `redundant`，两次命令均退出 0。
6. 通过。两版六段表各有 3,618 个数据行，按原序逐行字节相同，表头也相同；`allTriplesOverlap` 的最小证伪键为 `[1, 0, 3, 2]`。
7. 通过。原样 head 在工具运行前后两次 `lake build --wfail` 均退出 0；后一次只重放 `Chan.Smoke` 消息，未重编任何 `Chan` 模块，`formal_math/` 受跟踪差分为空。

**第 3 项复现。** 在冻结 head 的独立临时副本中，从 [PenStateMachine.lean:1411](https://github.com/Newchanlun/NewChanlun/blob/6e09ecafa4e827754e96e3de1d1d8b48d01c9028/formal_math/Chan/Proofs/PenStateMachine.lean#L1411-L1413) 删除 `rewindPivots_spec` 的 `(hw_scan : w ∈ scanLocalFractals bars)`，并删除其 12 处调用的对应实参（11 处 `hw_scan`，1 处 `hz_scan`）。在 `formal_math/` 执行 `lake build --wfail`，第 1576、1676、2239、4001 行的调用者形参各报一次 ``Variable name `hw_scan` is not explicitly referenced``。可直接应用[删参补丁](https://github.com/Newchanlun/NewChanlun/blob/wip/fm-pre-research-mirror/pre-research/fm-pre-2634-verify-2644/mutation-5-diff.txt)，对照[严格构建日志](https://github.com/Newchanlun/NewChanlun/blob/wip/fm-pre-research-mirror/pre-research/fm-pre-2634-verify-2644/mutation-5.log)。

**观察。** 同一补丁用普通 `lake build` 退出 0。删参后证明能通过 Lean 内核，失败的是调用者的未使用变量检查；第 3 项明确要求连同下游通过 `--wfail`，故仍判 BLOCK。

[已发布的 PR 评论](https://github.com/Newchanlun/NewChanlun/pull/2644#issuecomment-7508224446)。开工时 PR 的实际头即上述冻结 head。验收依据为 #2634「第二段开工」评论与冻结的 `formal_lab/README.md`。

### 第 3 项逐条结果

每次从冻结 head 的原始主线源码开始，只在独立 `trial` 树中删除一处绑定及其对应实参，随后在 `formal_math/` 跑默认全目标 `lake build --wfail`。以下序号对应本目录 `mutation-N-diff.txt` 和 `mutation-N.log`。

| 序号 | 定理 | 前提 | 对应调用 | 退出码 |
|:---|:---|:---|---:|---:|
| 1 | `DivergenceLimitsExtremeRef.window_exit_implies_firstExit_of_extreme_at_end` | `_hlast` | 0 | 0 |
| 2 | `PenInvariantsUniqueness.item5_tu12_unique_decomp` | `_hdisj` | 0 | 0 |
| 3 | `PenInvariantsUniqueness.item6_r10_unique_decomp_disjoint` | `_hdisj` | 0 | 0 |
| 4 | `DivergenceLimitsExtremeRef.mem_samples_iff`（私有） | `_hw` | 14 | 0 |
| 5 | `PenStateMachine.rewindPivots_spec`（私有） | `hw_scan` | 12 | 1 |

阻断可在冻结 head 的一次性检出中复现：

```sh
git apply /实际证据目录/mutation-5-diff.txt
cd formal_math
lake build --wfail
```

### 第 4、5、6 项复核材料

`witnesses/selected.json` 保存抽中行的原序号、键和实参；`witnesses/Independent.lean` 只复用这些输入，从主线命题重新写出每一个应真或应假的断言。`witnesses/Inspect.lean` 和 `private-types.log` 记录第 25、29 条私有辅助声明的真实类型。八个原见证与独立重写文件的退出码见 `original-*.log` 和 `independent-eight.log`。

`fixture-addition.lean` 是两条自制夹具及删去前提后仍成立的独立证明。左支证明使用前提，在 1 至 3 段的 414 次实例检查后报未决；右支证明不使用前提，直接报多余。未改的原夹具独立运行得到多余 4、必要 3、未决 1、不支持 3，见 `four-states.log`。

`base-table.jsonl.gz` 与 `head-table.jsonl.gz` 为外置盘留存的原表。比较先剥离表头，再逐行比较字节，并检查两个数据流同时结束；没有忽略数据行中的任何字段。结果见 `table-comparison.log`。前、后两次主线构建日志为 `initial.log` 与 `final.log`。

### 构建环境与开工磁盘

在 OrbStack Linux 原生 `/var/tmp/fm-pre-2634-verify-2644/` 创建 `--filter=blob:none --no-checkout` 独立克隆，保留完整历史，稀疏路径为 `formal_math`、`formal_lab`、`scripts`。从金源复制唯一一份任务依赖，确认两个包的依赖入口及 Mathlib 真实路径都落到该副本，副本内无外指链接。首次从零构建主线及研究包。对照树仅以写时复制复用本次生成的主线构建产物；基线研究包从自身源码编译。使用 `scripts/fm_env.sh` 定位的 Lean 4.36.0、Lake 5.0.0，`LEAN_NUM_THREADS=4`。托管 CI 由主控另核。

开工时 Mac 的 `df -h /Users/silencehan/Projects/NewChanlun /Volumes/AgentStorage /private/tmp`：

```text
Filesystem      Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s5   926Gi   821Gi    60Gi    94%     16M  632M    2%   /System/Volumes/Data
/dev/disk7s1   931Gi   912Gi    19Gi    98%     12M  198M    6%   /Volumes/AgentStorage
/dev/disk3s5   926Gi   821Gi    60Gi    94%     16M  632M    2%   /System/Volumes/Data
```

复制依赖前 Orb 的 `df -h /var/tmp`：`/dev/vdb1 115G 57G 58G 50% /`；复制完成后为 `115G 64G 51G 56% /`。


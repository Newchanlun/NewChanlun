独立验收：PASS+NOTES

verifier: `gpt-6.2-astra / xhigh`  
head_sha: `560f76942a500e9bdffdcf0481a212c1fe6d8243`  
base_sha: `6ee0c9cdf6ba31283d94883f2830aa833cde8109`  
base_branch: `main`  
patch_id: `5d61110e747425e4b91c33d3aa2799f244647a39`

1. 范围：通过。独立稀疏克隆中，`git diff --name-status` 仅列出 `formal_lab/` 下 6 个文件；冻结差分的稳定 patch-id 与任务书一致。
2. 自查：通过。`lab.py admit --check` 输出 `LAB GREEN OK 69`，`lab.py selftest` 为 `GREEN 26/26`，`sm.py selftest` 为 `{"selftest":"通过"}`，三条均退出 0。
3. 主线定义：通过。逐项核对 95 个 Lean 项；[`SmallModel.lean:15-21`](https://github.com/Newchanlun/NewChanlun/blob/560f76942a500e9bdffdcf0481a212c1fe6d8243/formal_lab/ChanLabTools/SmallModel.lean#L15-L21) 通过主线 `prices → Seg.ofBounds` 构段并提交交替、共端证书，列值来自主线定义，没有另写端点判据。
4. 枚举：通过。按偏序逐层取极小元独算出 1 至 8 段分别为 `2, 6, 22, 102, 562, 3618, 26586, 219798`；八张实表逐行计数吻合，均无重复，前五张的全部键与独立笛卡尔积穷举集合相等。
5. 背书：通过。74 列对应的 8 条不同定理经主线 `lake env lean` 查验退出 0，陈述与各列所用定义相符；含其余 21 列的八张表及两类搜索结果均标为「启发式」。
6. 见证：通过。独立穷举得到前两例的最小键分别为 `[1,0,3,2]`、`[0,2,1,2]`；九段扫描 2,018,686 例，最小键为 `[0,2,0,2,0,3,2,3,0,1]`。三个生成件分别以 `lake env lean` 复核，均退出 0。
7. 入库：通过。临时研究包副本执行 `--emit Probe` 后，入库文件未导入 `ChanLabTools`，`admit --check` 输出 `LAB GREEN OK 70`；入库全称陈述与原谓词的对应陈述定义等价，在反例上以 `decide +kernel` 核对为假，退出 0。
8. 主线：通过。工具运行前后两次 `formal_math` 的 `lake build --wfail` 均退出 0；第二次仅回放 `Chan.Smoke` 的诊断，零模块重编，`formal_math/` 无跟踪文件变化。

**观察**：[`sm.py:200-215`](https://github.com/Newchanlun/NewChanlun/blob/560f76942a500e9bdffdcf0481a212c1fe6d8243/formal_lab/tools/sm.py#L200-L215) 对自定义词汇的 `backed_by` 只查声明名是否存在，不自动判断定理陈述是否匹配。上述背书结论针对本次逐项审过的默认词汇表；换用自定义表时须重新核对配对。

[已发布的 PR 评论](https://github.com/Newchanlun/NewChanlun/pull/2640#issuecomment-7505964836)。票面取自 [#2634 开工记录](https://github.com/Newchanlun/NewChanlun/issues/2634#issuecomment-7504993358)，序型口径见 [#2318 结论](https://github.com/Newchanlun/NewChanlun/issues/2318#issuecomment-7162047744)。开工时线上 PR 头与受审头相同。

## 复核依据

### 独立计数与全键

设下标 0、2、4 等为谷，1、3、5 等为峰。每个峰须高于相邻的谷。这给出一个有限偏序。把当前尚未取走的极小元的任一非空子集同时取走，赋予下一个排名。每条走到空集的路径都唯一给出一个无缺档的规范键，反过来，键的各等值层唯一还原这条路径。按已取走的下标集做动态规划，再乘 2 计入首段向下的镜像。这是 `fence.py` 的计数。1 至 5 段另用笛卡尔积逐个筛掉非满射、相邻相等和不交替的键，完整列表为 `keys-1.json` 至 `keys-5.json`。计数与键文件不导入受审工具。

### 默认词汇与背书

逐项核了 95 个 Lean 项。74 列使用 8 条不同的主线定理，另外 21 列是 `extendsWith`、`leavesUp`、`leavesDown` 三组。三段公共交定理虽然叫 `sameOrderType_overlapsList?`，但它的非空分支就是列所求的 `overlapsList`，已用 `Iff.rfl` 实核。窗口列的 `.isSome` 消去 `Option.map`；最早成核的存在列取同一结果的 `.isSome`；总成核数是在相同索引集上逐点应用 `canSeedCenter_mapEmb` 再计数。第三类事件和相邻两枢分类先由 `window?_mapEmb` 搬运窗口，前者再用 `thirdAt_mapEmb`，后者再用关于 `zZone` 的 `relPos_mapEmb`。其余列直接读取定理等式两侧对应的主线函数。定理签名与内核命令见 `evidence/backings.log` 和 `Backings.lean`。

段表入口在 `formal_lab/ChanLabTools/SmallModel.lean:15-21,49-53`。它调用 `formal_math/Chan/Proofs/CanonicalTowerExistence.lean:542-546` 的 `prices`，后者通过 `Seg.ofBounds` 提交实际端点在值域内的证书。还需交替和共端证书才能构成 `Zigzag`。每列读取这张段表；取窗、处理缺项和分类编码在 `SmallModel.lean:57-90`。

### 见证与主线隔离

九段固定谓词实际用时 28.98 秒，在 2,018,686 个实例上命中 38,272 个反例。两个短例逐长度的独立命中数与最小键见 `minimum.log`；与三次实际搜索的比较见 `evidence/verify-min.log`。各案 JSON 的 `witness.file` 记录了当时的绝对路径，归档中的 Lean 文件在 `evidence/` 同名可取。

入库验收在独立克隆内另复制一份 `formal_lab` 进行，两份研究包指向同一份本任务独占依赖。`EmitCheck.lean` 导入的是实际入库声明；先用 `Iff.rfl` 核对全称陈述，再在指定反例上以 `decide +kernel` 否定原谓词。主线前后两次构建的日志为 `evidence/main-before.log`、`evidence/main-after.log`，跟踪文件状态记录在 `evidence/main-status.log`。逐命令、运行目录、退出码和秒数见 `evidence/execution.log`。

### 环境与起始空间

Mac 启动时 `df -h` 原始输出如下。在 Orb 原生目录准备依赖前又从 Linux 内执行 `df -h`，当时可用 51 GiB（`df-orb.log`）。金源占 7.2 GiB；用 `cp -a` 派生一份副本，在 Orb 内核对 `packages`、`packages/mathlib` 的真实路径与内部链接，只给副本恢复属主写权限。工具链由 `scripts/fm_env.sh` 取得，为 Linux aarch64 的 Lean 4.36.0，全程设置 `LEAN_NUM_THREADS=4` 并串行运行 Lake 构建。

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    46Gi    26%    459k  487M    0%   /
devfs                208Ki   208Ki     0Bi   100%     718     0  100%   /dev
/dev/disk3s6         926Gi    11Gi    46Gi    19%      11  487M    0%   /System/Volumes/VM
/dev/disk3s2         926Gi    15Gi    46Gi    25%    1.8k  487M    0%   /System/Volumes/Preboot
/dev/disk3s4         926Gi   932Mi    46Gi     2%     506  487M    0%   /System/Volumes/Update
/dev/disk1s2         500Mi   6.0Mi   483Mi     2%       1  4.9M    0%   /System/Volumes/xarts
/dev/disk1s1         500Mi   5.6Mi   483Mi     2%      38  4.9M    0%   /System/Volumes/iSCPreboot
/dev/disk1s3         500Mi   596Ki   483Mi     1%      60  4.9M    0%   /System/Volumes/Hardware
/dev/disk3s5         926Gi   835Gi    46Gi    95%     16M  487M    3%   /System/Volumes/Data
map auto_home          0Bi     0Bi     0Bi   100%       0     0     -   /System/Volumes/Data/home
/dev/disk7s1         931Gi   912Gi    19Gi    98%     12M  199M    6%   /Volumes/AgentStorage
/dev/disk2s1         5.0Gi   2.4Gi   2.6Gi    48%      64   28M    0%   /System/Volumes/Update/SFR/mnt1
/dev/disk5s1         520Mi   421Mi    96Mi    82%    2.0k  982k    0%   /Volumes/DuoPlus 1.0.25-arm64
/dev/disk3s1         926Gi    15Gi    46Gi    26%    459k  487M    0%   /System/Volumes/Update/mnt1
OrbStack:/OrbStack   115Gi    71Gi    44Gi    62%       0     0     -   /Users/silencehan/OrbStack
```

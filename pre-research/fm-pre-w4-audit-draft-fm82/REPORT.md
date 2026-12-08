# FM-82 买卖点审计见证起草（#2628）

基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`；任务书 `40e6da81f92c85a2a50eeb6f013a04b766a1529a`，SHA-256 与任务书指纹一致。逐条复核依据为 #2628 票面与全部评论、#2598 第 1 至 3 项、#2557 票面与补记，以及清点镜像 `42349b247f9c67d510421ed94202e91dc9cdefb7`。总计划与附录路径来自票面；本稿以票面列明的六条附录事项为范围。

## 开工磁盘

macOS `df -h`：

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    38Gi    29%    459k  398M    0%   /
devfs                208Ki   208Ki     0Bi   100%     721     0  100%   /dev
/dev/disk3s6         926Gi    11Gi    38Gi    22%      11  398M    0%   /System/Volumes/VM
/dev/disk3s2         926Gi    15Gi    38Gi    29%    1.8k  398M    0%   /System/Volumes/Preboot
/dev/disk3s4         926Gi   932Mi    38Gi     3%     507  398M    0%   /System/Volumes/Update
/dev/disk1s2         500Mi   6.0Mi   483Mi     2%       1  4.9M    0%   /System/Volumes/xarts
/dev/disk1s1         500Mi   5.6Mi   483Mi     2%      38  4.9M    0%   /System/Volumes/iSCPreboot
/dev/disk1s3         500Mi   596Ki   483Mi     1%      60  4.9M    0%   /System/Volumes/Hardware
/dev/disk3s5         926Gi   843Gi    38Gi    96%     16M  398M    4%   /System/Volumes/Data
map auto_home          0Bi     0Bi     0Bi   100%       0     0     -   /System/Volumes/Data/home
/dev/disk7s1         931Gi   911Gi    20Gi    98%     12M  212M    5%   /Volumes/AgentStorage
/dev/disk2s1         5.0Gi   2.4Gi   2.6Gi    48%      64   28M    0%   /System/Volumes/Update/SFR/mnt1
/dev/disk5s1         520Mi   421Mi    96Mi    82%    2.0k  982k    0%   /Volumes/DuoPlus 1.0.25-arm64
/dev/disk3s1         926Gi    15Gi    38Gi    29%    459k  398M    0%   /System/Volumes/Update/mnt1
OrbStack:/OrbStack   115Gi    79Gi    36Gi    69%       0     0     -   /Users/silencehan/OrbStack
```

OrbStack `df -h /var/tmp`：原生盘 116G，已用 80G，可用 37G。

## B-11 与附录第 1 至 4 条

| 条目 | 结论、输入与全限定名 | 类型检查 |
| --- | --- | --- |
| B-11 固定首对 | 起草见证。五段交替不共端，窗口 [0, 3) 由 `Center.window?` 生成；同一位置结构事件为真而固定首对为假。 `Chan.Audit.Separation.Fm82ThirdPoints.fixedPairSeparates`、`Chan.Audit.Separation.Fm82ThirdPoints.refuteFixedPairUnderAlternating`。 | `logs/B11.log`，通过 |
| 附录 1 | 起草判例。取 g0、d1、g1、d2、g2 为 19、12、16、6、10，再将 g2 改为 12 作相触对照。`Chan.Audit.Cases.Fm82Lesson54.counterfactualFourLegSell`、`Chan.Audit.Cases.Fm82Lesson54.equalBoundaryStillOscillates`。四段及相触下标均由主干求值，非原图复算。 | 通过 |
| 附录 2 | 起草见证。折线 9、5、8、1、2、3；末两段同向。位置 2 和 3 形态均真，位置 3 通过时序门但不能接替位置 2。`Chan.Audit.Separation.Fm82ThirdPoints.firstShapeDoesNotFallThrough`。 | 通过 |
| 附录 3 | 起草见证。折线 1、8、4、9、3、10、9；同一核、段表和真实端价，起价 3 在前序凸包内但不在核 [4, 8] 内，正式几何真，固定核模板四种开关组合均假。`Chan.Audit.Separation.Fm82ThirdPoints.templateAndGeometry`。 | 通过 |
| 附录 4 | 既有并起草审计重述。分别变化起价、是否入账、层深；`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButEntryOutside`、`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButNotListed`、`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButOnlyPseudo`。 | 通过 |

台账建议：上述审计文件落地后 `audit_status: "已分离"`。证据建议用上表全限定名。第 54 课第 24 行核对的是 `docs/chanlun/text/blog/054-第54课.md` 正本：作者题署第 12 行，正文界线第 76 行；第 24 行没有行首或行内编者注，反事实末句为「当然，如果前面d1>g2，那g2就是第三类卖点了。」Lean 文档串不增加课行号。原文 g2 等于 d1 的走势与反事实分别计算。

归档建议：保留 `ChanTest.Closeout2320Regressions.w19a_third_segment_is_leave_current`、`w19b_third_segment_leaves_up_current`、`w16_breakout_retest_switches` 作回归；`ChanTest.Fm10bChoiceCases.B4Witness`、`B4Counter`、`missingStart`、`missingRecent`、`missingDepth` 同理先留。审计道自含重述构造，不向测试道反向导入。前两条固定首对证据与 B4Claim 的否证进入分离道；三个缺门回归的相应审计断言不把信号门退化成结构门。若收尾选择只在台账登记已有测试名，内核证据仍有效，但没有审计模块入口，且不会补出附录第 1 至 3 条的新增断言。若选择移除重复测试，须另查直接下游导入和原名使用；本稿不删、不改既有测试。

环境：采用任务专属挂载点绑定金源后单独重挂只读，`findmnt` 确认 `virtiofs ro`；使用 `scripts/fm_env.sh` 解析 Orb Linux 已安装的 Lean 4.36.0。基线依赖按导入拓扑用 `lake env` 下的 Lean 直接精化项目模块，外部只读预编译产物，不运行 Lake 的构建目标，不编译 Mathlib 源码。起草文件均用 `lake env lean` 检查。

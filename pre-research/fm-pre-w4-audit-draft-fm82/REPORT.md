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

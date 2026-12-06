# formal_math 纯静态预检（#2312 第一片）

`precheck.py` 判定一次合入是否只改了分支角色允许的路径、受信文件是否仍是基线那一份、被审提交里整棵 `formal_math/` 的形状是否合规。它是整套门禁里唯一承担**对抗断言**的自写代码：能构造出（基线、被审提交、分支名、放行开关）使它退 0、而某个受信文件与基线不同、或有角色之外的受管路径被改、或 `formal_math/` 下出现形状规则之外的条目，即为缺陷。

设计依据：`origin/evidence/2312-design-consult` @ `aedff2e010` 的备忘 3.1–3.4、3.7，#2312 评论 7175991382；第一轮独审 `origin/evidence/2312-precheck-review` @ `05c55cc941` 的 `precheck-review-r1.md`。

## 调用

```sh
python3 -I precheck.py [--trusted-change-approved] <仓库> <基线提交> <被审提交> <分支名>
```

- 只认这一种写法。放行开关只能是第一个参数且逐字相等；缩写、`--x=y`、重复、放在后面都算用法错误。仓库、基线、被审三个参数不得为空或以 `-` 开头，分支名不得以 `-` 开头。
- 基线和被审提交只接收 `HEAD`、完整引用名（`refs/...`）或完整提交对象名（40/64 位十六进制，大小写均接受并统一转小写）；不接受任何短引用名（包括分支短名、标签短名、`ORIG_HEAD` 等仓库级短名）、缩写对象名、附注标签、`git describe` 形式，以及 `HEAD~1` 之类会要求 Git 解引用或遍历历史的表达式。
- 放行开关只对 `infra` 角色有意义，其它角色给了也不起作用（有用例）。
- 需要 Python 3.8+、Git 2.30.0 或更新版本，以及支持内核 `close_range(2)`（Linux 5.9+ / glibc 2.34+）、`prctl(PR_SET_PDEATHSIG)`、`killpg(SIGKILL)` 与 `/usr/bin/prlimit` 的 Linux 环境，且不得直接作为 Linux PID 1 进程运行（Linux 内核对 PID 1 忽略 `SIG_DFL` 取消信号；以 PID 1 启动时预检直接报 `GIT pid1` 退 2 且不启动 Git）。先核验 Git 版本，再按文件系统真实路径定位并核验 `<仓库>` 自身的独立 Git 目录（工作树根 `.git` 目录或相对/绝对 gitfile、或裸仓库；先对原始路径做目录存在性检查再规范化，防止无效中间分量经 `..` 折叠到其他仓库），核验 `commondir`、`packed-refs` 与 `HEAD` 文件类型后以零输入 `cat-file --batch-check` 确认仓库目录与 `HEAD` 语法有效（跨 Git 2.30+ 均不递归解引用 `HEAD` 目标），所有后续 Git 命令均以 `--git-dir` 精确绑定，彻底禁用向上发现外层仓库。随后按 `HEAD`（先核验 `HEAD` 为普通文件或合法 `refs/...` 符号链接，非标准符号链接或 FIFO 等非常规文件一律报 `GIT` 退 2；保留单跳直接目标以区分未出生分支与失效符号引用链：Git ≥ 2.39 用 `symbolic-ref --no-recurse`，Git 2.30 至 2.38 先以 `O_NOFOLLOW` 读取 `HEAD` 单跳目标或区分合法 `refs/...` 符号链接 `HEAD`，仅在非 `ref:` 时才查 `symbolic-ref`，全程不递归触碰目标引用；无论符号或分离 `HEAD` 均先核验形态：分离 `HEAD` 以 `O_NOFOLLOW` 单次原子读取 `HEAD` 普通文件在同一快照内同时核验分离形态与完整对象名，随后仅对不可变对象名执行 `cat-file -e` 核验对象存在而不再二次读取 `HEAD`；符号 `HEAD` 在解析 `refs/...` 目标后尽最大努力复核直接目标与 `show-ref --verify --hash HEAD` 一致（命中可观测漂移时报 `GIT` 退 2；受 Git 文件引用后端跨文件无锁只读所限，不保证拦截解析窗口内的全部并发引用写入，严格快照隔离须传入不可变完整提交对象名，见「信任前提」与「不防什么」）） / `refs/...`（先以 `check-ref-format` 排除非法引用名报 `BAD_REV`，再在调用 Git 前按工作树引用归属（`refs/bisect/`、`refs/worktree/`、`refs/rewritten/` 只查工作树自身 `gitdir`，其余共享引用只查 `commondir`，并核验 `commondir` 与 `packed-refs` 为普通文件）自顶向下逐段核对已存在的引用目录与命中的松散引用及符号引用链的真实目录项字节名（已存在的父目录不得为符号链接，即使叶子仅在 `packed-refs` 中也立即报 `GIT`；叶子只接受普通松散引用文件与合法 `refs/...` 符号链接引用；在大小写不敏感文件系统上拒绝大小写折叠误命中并报 `BAD_REV`，非标准文件系统符号链接、FIFO 等非常规文件、读取失败、文件超 64 KiB、目标无法核验或链过深时一律报 `GIT` 退 2），最后经 `show-ref --verify --hash` 精确单引用查询，不做前缀展开，单次 Git 调用与常驻 `cat-file` 进程的单步读写及关闭等待均受超时约束，超时或中止时按进程组清理以防包装子进程残留；退 128 时以 O(1) 单引用 `symbolic-ref --quiet` 与 `show-ref` 错误诊断区分引用不存在报 `BAD_REV` 与引用损坏、悬空或符号引用目标缺失报 `GIT`，全程不调用 `rev-parse` 或 `for-each-ref`） / 与仓库对象哈希格式一致的完整对象名（40 位或 64 位十六进制，长度不符即报 `BAD_REV`）精确解析基线与被审提交的对象名。两者须先经 `cat-file --batch-check` 确认是提交且各不超过 1 MiB，并在祖先关系判断前即读取两端点正文、按统一提交头校验核对基线与被审提交的完整头区且复用解析出的根树与被审父列表（坏基线直接报 `GIT` 退 2，不会被 `NOT_ANCESTOR` 掩盖）。若两者相同，祖先检查无需回溯父链；否则从被审提交沿原始 `parent` 头往回找基线，复用常驻的 `cat-file --batch-check` 与 `cat-file --batch` 进程（基线、候选及祖先遍历读到的每份提交均经同一套提交头校验，核对首行 `tree` 与紧随其后的全部连续 `parent` 行）。每批最多 512 个未访问提交，先核对整批的对象类型、单提交 1 MiB 上限及累计 64 MiB 字节预算，再读取该批正文；新发现父提交在入队前受累计 100,000 个提交上限约束。任一预算超限报 `COMMIT_LIMIT` 退 2，不继续读正文或扩张队列。先按 Git 提交头文法核对每份已读提交空行前的全部头行（拦截头区内任意 NUL 字节与缺少换行的头行，顺序核对首行 `tree`、紧随其后的连续 `parent` 行、单个 `author` 行与 `committer` 行及二者的身份行格式，以及后续合法扩展头与其空格续行；身份行时间戳接受 Git 2.30+ 接受的显式正号与 `-0`，有意拒绝一切非零负号时间戳含 C `strtoumax` 按 `2^64` 回绕的值及超 `2^63-1` 的溢出值；扩展头名接受可见 ASCII 字符如 `HG:extra`，每个扩展头自身或其续行须含非 ASCII 空白值；拒绝重复或乱序的 `tree`/`parent`/`author`/`committer`、缺值或畸形头行，以及非扩展头后的续行；`tree`/`parent` 对象名须与当前提交同宽且为十六进制，大小写均接受并在比较与查询前统一转小写）；全部合法后才采信其中是否命中基线。坏头报 `GIT` 退 2，不从提交消息提取关系。已读树对象中的任何条目分别按 Git `protectNTFS`（反斜杠分段出现 `.`、`..`，或剥离数据流与尾点/尾空格后的 `.git`/`git~1`）与 `protectHFS`（仅剥离 Git 实际采用的 16 个 HFS 忽略码位后的 `.git`）独立判定，两套规则不叠加；命中者在受管过滤前即判 `TREE_FORM`（基线树则报 `BASE_FORM` 退 2），保留名目录不展开子树，但保留名条目仍按常规接受受管形状与对象类型/存在性核验；合法普通文件名（如 `git~2`、含 U+00AD 或 `.g<U+200C>it.`）照常放行。候选提交中每个受管条目的单项形状检查（模式、路径长度、Lake 配置名、ASCII 文法、大小写碰撞、顶层与内容根规则，其中路径长度与 Lake 配置名检查均独立于模式检查）在读出该条目时立即执行、早于其子树展开；路径已超长（单段超过 255 字节或全长超过 1,024 字节）的受管目录在入队前即剪枝，不再展开其子树（即使后续遍历子树或核对对象遇故障退 2，已查出的形状红项仍先输出）。不读暂存区或工作树，不检出，不写文件。
- 每条 Git 命令都设置 `GIT_ALLOW_PROTOCOL=""` 和 `-c protocol.allow=never`，禁用所有传输协议（Git 2.24 已支持）。支持 `GIT_NO_LAZY_FETCH=1` 的版本还会在尝试传输前短路；本地缺对象时退 2。子进程不读系统与全局配置，屏蔽替换对象和 grafts，沿用调用方的 `PATH` 并设置 `LC_ALL=C`。
- 每条 Git 命令还设置 `core.packedGitLimit=256m`、`pack.windowMemory=128m`、`core.deltaBaseCacheLimit=64m`，且强制在 Linux 下经 `/usr/bin/prlimit` 将 Git 子进程的地址空间硬限额封顶到 4 GiB（软限额取调用方已有软限额与新硬限额中的较小值）；非 Linux 环境、缺少 `prlimit` 或施加限额失败时，一律报 `GIT` 退 2，不降级为无进程级硬限额执行。

## 输出与退出码

| 退出码 | 含义 |
|---|---|
| 0 | 判定为绿，且绿行 `PRECHECK GREEN OK <被审提交> role=<角色或->` 已完整写到标准输出且未收到取消信号；调用方须同时核验退出码为 0 与绿行，不得仅凭标准输出判绿 |
| 1 | 判红。每条红行写到标准输出；红行写不出不改变结论 |
| 2 | 无法判定：参数无效、Git 版本不足、提交解析不出、基线不是祖先、基线树不规范、git 失败或输出无法解读、对象缺失、提交或树遍历超限、意外异常、绿行写不出。已查出的红行照样先写，再写一行 `PRECHECK FAULT` 到标准错误 |

- 行格式固定，一行一条：`PRECHECK RED <规则码> <路径或对象> <说明>`，`PRECHECK FAULT <故障码> <对象> <说明>`。根树本身的问题，对象一栏写 `-`。
- 路径或对象一栏按字节输出，空白、反斜杠、控制字符与非 ASCII 字节一律转义为 `\xNN`，单条记录先构造为不超过 4,096 字节（`PIPE_BUF`）的完整行后再单次写出（极端超长畸形对象名在完整转义单元边界截断并缀 `...`），在管道/FIFO 目标上满足内核 `PIPE_BUF` 原子性，保证每条只占一行且管道中途背压不会留下残行（普通文件等非管道目标不具备内核 `PIPE_BUF` 原子性，若触及配额或文件大小上限发生短写，预检按 `OUTPUT` 退 2，绝不退 0；正式门禁 `runner/run.py` 始终通过匿名管道采集输出）。
- 编码：脚本自己写的绿行、红行与故障行按 UTF-8 字节直接写文件描述符，不经 Python 文本层，不随 locale 变。仅预检独占且已设 `O_NONBLOCK` 的常驻 `cat-file` 私有输入管道走免信号非阻塞退避重试快路径（绝不修改调用方共享标准流标志，也不对共享描述符假设 `O_NONBLOCK` 不会被其它持有者并发清除）；所有调用方共享标准流与其余可中断描述符（管道、套接字、终端及可中断文件写入，即使带 `O_NONBLOCK` 亦不跳过定时保护）均经无异常空操作 `SIGALRM`（`SA_RESTART=0`）+ 单次内核 `write(2)`（`ITIMER_REAL` 或在无活跃 Git 子进程时经独立工作线程实测跨线程可用的 `pthread_kill` 看门狗；存在活跃 Git 子进程期间如转发 `stderr` 遇 `setitimer` 失败则直接放弃该次诊断而不启看门狗，避免异常路径遗留子进程；看门狗线程屏蔽 `SIGALRM` 与取消信号并在运行期 `pthread_kill` 失败时回退进程级 `os.kill(pid, SIGALRM)`，若二者皆失效且主线程仍阻塞超时则因已无活跃子进程而直接以退出码 2 失败闭合，绝不永久挂起）限制无进展写入阻塞时间（并对瞬时 `EAGAIN` 及未到期 `EINTR` 退避重试），原子区分「内核已写出」与「未写出即 `EINTR` 超时」，`_write_bounded` 将停表或恢复 `SIGALRM` 处理器失败传回调用方（确认定时器已停用后才恢复原处理器，避免活跃周期定时器命中 `SIG_DFL` 误杀进程），而 `main()` 写出最终绿行时执行「同步写后恢复不回滚、外部异步取消优先失败闭合」规则：仅发生同步的写后停表或恢复 `SIGALRM` 处理器失败且整行绿行已完整写入标准输出时，保持空操作 `SIGALRM` 处理器安全兜底并直接退 0，绝不矛盾地追加 `PRECHECK FAULT OUTPUT` 退 2（若此前写操作已遗留未恢复的 `SIGALRM` 状态，则在写出任何字节前即拒写并退 2）；外部取消信号（`SIGTERM`/`SIGINT`/`SIGHUP`）在活跃子进程清理完成后的屏蔽临界区内先排净屏蔽前已入队的 Python 取消回调并经 `sigpending()` 核验待决信号，仍在屏蔽期内交回内核 `SIG_DFL` 后再解除屏蔽（屏蔽、待决核验、交回 `SIG_DFL` 或解除屏蔽任一步失败均在写出任何绿行前按 `GIT` 故障退 2，绝不报绿），确保整个结果写出、满管道背压、`return` 与 `atexit`/解释器关闭全程由内核 `SIG_DFL` 直接按原信号非零终止，不存在未屏蔽切换窗口、不追加 `PRECHECK FAULT`、绝不吞掉取消信号退 0（调用方按退出码 0 与绿行双重核验，绝不将信号退出误判为绿）；且不因管道页槽占满时的 `poll(POLLOUT)` 假阴性误判不可写；该进程内信号超时边界只覆盖内核可中断等待，不覆盖失联硬挂载 NFS 等 `TASK_UNINTERRUPTIBLE`（D 态）不可中断系统调用（见「信任前提」与「不防什么」）。若调用方已占用 `SIGALRM`/`ITIMER_REAL`（自定义处理器、活动定时器、屏蔽或待处理信号）、无法独立核验定时器与信号占用状态，或运行环境既无可用 `ITIMER_REAL` 又无可用跨线程 `pthread_kill`（含无 `SIGALRM` 的不支持平台如原生 Windows），一律不修改调用方信号状态，对任何共享描述符拒绝进入无保护阻塞写并直接按超时放弃本次写出、保留退出码 2（此时不支持平台可能仅返回退出码 2 而不输出故障行，绝不挂起也不降级放行）。标准输出持续无进展阻塞或整批红行写出超过总墙钟预算（默认 5 秒）时红行停止余下输出但保留原判定或立即输出后续故障结论、绿行未完整写出则按 `OUTPUT` 退 2；标准错误关闭、断管、慢速间歇读取或持续阻塞不可写时受整次调用累计转发耗时总预算约束（含每次成功写出前的阻塞等待），预算耗尽后继续排空 Git 标准错误管道并丢弃剩余向下游的诊断转发（若此前转发停在半行，写出最终 `PRECHECK FAULT` 时自动前置换行以避免粘连），不阻塞判定、不耗尽 Git 超时预算且不影响退出码 2 返回。脚本作为独立 CLI 进程在启动任何 Git 子进程前须确认全部取消信号（含继承 `SIG_IGN` 或被屏蔽情形）均已注册受控处理器并解除屏蔽（注册或解除屏蔽被拒立即报 `GIT` 故障且不启动子进程），且 `waitid(WNOWAIT)`、`SIGCHLD` 默认处置（继承 `SIG_IGN` 时恢复为 `SIG_DFL`，存在非默认处理器或缺少 `SIGCHLD` 时拒绝启动）、`pthread_sigmask` 与零外部命令探针实测的 `killpg(SIGKILL)` 清理能力均可用，任一被拒立即报 `GIT` 故障且不启动子进程；在极短屏蔽取消信号的临界区内 `fork` 并立即登记每个独立会话 Git 子进程（子进程在 `setsid()` 后先绑定内核 `prctl(PR_SET_PDEATHSIG, SIGKILL)` 并复核父进程未先退出，再经 `fork` 前预热的内核 `close_range(2)` 直接关闭 `[3, keep_fd - 1]` 与 `[keep_fd + 1, UINT_MAX]` 两侧全部非标准描述符，不回退也不依赖可能不完整的 `/proc/self/fd` 或 `/dev/fd` 视图，内核 `prctl(PR_SET_PDEATHSIG)` 或 `close_range(2)` 不可用或失败时一律在 `execve` 前闭环报错退出），随后解除屏蔽并在同一截止时间约束下等待 `exec` 握手（子进程恢复原信号掩码并在启动超时或收到取消信号时同样强杀回收，绝不卡死在未完成启动的握手阶段）；在每次子进程结束（无论退出码是否为 `ok`）或关闭时统一在屏蔽取消信号下经 `waitid(WNOWAIT)` 核验归属后执行进程组强杀与限时回收，仅确认进程组已清扫且组长已回收或不存在时才回收组长并从活跃登记表注销（`waitid` 不可用或返回非 `ECHILD` 错误、`killpg` 非 `ESRCH` 错误或回收等待超时/失败均保留未回收组长与活跃登记以便后续有界重试安全核验归属，并报 `GIT` 清理故障，绝不报绿）；最终清理完成后仍在屏蔽期内排净屏蔽前已入队的 Python 取消回调、以 `sigpending()` 核验清理期间待决取消信号并将取消信号原子交回内核 `SIG_DFL` 后再解除屏蔽（任一步失败均在写出绿行前报 `GIT` 故障退 2，绝不恢复调用方 `SIG_IGN` 或阻塞掩码），确保清理期、输出背压与 `atexit`/解释器关闭期间到达的 `SIGTERM`/`SIGINT`/`SIGHUP` 均直接按原信号终止而绝不吞掉并输出绿行；收到首个取消信号时立即锁存取消态（后续重入取消信号不再二次抛异常打断退栈与子进程组清理），沿正常控制流统一清理全部活跃子进程组（不在信号处理器内重入锁或等待），再按原信号终止（若无法解除屏蔽以原信号终止则输出 `GIT` 故障并退 2，绝不退 0）。

## 单一视图：受管清单

预检对基线与被审提交各取一份**受管清单**，此后所有判定只读这两份清单与它们的集合差。建清单时先按 ASCII 小写匹配 `formal_math`、`scripts`（及其下名为 `fm_env.sh` 的脚本）、`.github`、`.github/workflows`（及其下名为 `formal-math.yml` 的工作流文件，若出现）。任何条目只差大小写都判 `PATH_GRAMMAR`，即使规范拼写的同名条目不存在；两侧提交都检查，不让这些变体被受管路径过滤跳过。

- **范围**：`formal_math` 根节点及其下全部条目（文件与目录节点都在内），加两个受信入口：`scripts/` 下的 `fm_env.sh`（#2312 第 3/4 包交付）和 #2315 预留在 `.github/workflows/` 下的 `formal-math.yml`；也检查它们的祖先目录节点。
- **读法**：确认提交对象类型和 1 MiB 上限后，用 `git cat-file --batch` 读取提交正文并经统一提交头校验解析首行根树对象名与全部连续 `parent` 行，不解引用根树。逐层走访时每批最多 512 个对象，先用 `git cat-file --batch-check` 核对对象类型与字节数。目录条目若指向非树对象，报 `TREE_FORM`，不请求正文。树正文用 `git cat-file --batch` 读，每批不超过 16 MiB，再按原始字节逐条解析「模式 空格 名字 NUL 对象名」。只沿受管范围往下读，不读取其它子树或任何 blob 正文。
- **预算**：单个 Git 树对象至多 16 MiB；每份提交清单各有 64 MiB 树字节、200,000 条树条目与 64 MiB 展开路径字节预算（重复树引用按路径计）。候选成为基线后仍用同样的单份预算。字节预算在请求树正文前核对，条目和展开路径预算随解析记账；任一超限立即报 `TREE_LIMIT`，退出 2。
- **为什么不用 `ls-tree`**：`ls-tree` 与 `cat-file -p` 会把模式规范化后再显示。实测（git 2.53）：一棵原始字节为 `100664 a` 的树，`ls-tree` 与 `cat-file -p` 都显示成 `100644`；审阅报告实测 `diff-tree` 同样如此，`040755` 显示成 `040000`。`cat-file --batch` 输出的是对象的原始内容，同一棵树在其输出里仍是 `100664 a\0…`，所以预检看到的模式就是对象里记录的模式。读取处逐个核对头行（对象名、类型、长度）、内容长度与结尾换行，并核对整段输出没有多余字节。
- **改动集合**：一条路径在两份清单里的（原始模式、对象名）不同，或只在一边出现，就是一条改动；目录节点的增删改同样算。仓库根下受信文件的三个祖先目录 `scripts`、`.github`、`.github/workflows` 除外：它们只受第 6 条形状约束，不进改动集合，也不过路径权限，因为它们的出现、消失与对象名变化都可能只是受管范围外的兄弟文件（如第一个 `ci.yml`）造成的。可检验的说法是：这三个条目的出现、消失、对象名变化，不会单独让任何分支变红；它们只要存在而原始模式不是 `40000`，任何分支都判 `MODE`；受信文件的增、删、改、换类型由受信文件自身那一条体现，祖先被换成非目录时，其下的受信文件随之从清单里消失，体现为受信文件被删。

## 规则

顺序固定。第 1 条不满足即退 2。第 2 条（被审清单的规范性）与第 6 条（被审清单的形状）对被审提交无条件执行，不看改动集合是否为空：基线里已有的形状问题，只要被审提交里还在，照样判红。改动集合为空只免去第 4、5 条的角色与放行判断；第 2、6 条都没有红项且改动集合为空时，不论分支名都绿。第 2、6 条在读基线清单之前做完，所以基线树不规范退 2 时，被审提交的红项已先报出。

| 码 | 规则 | 判什么 | 凭什么 |
|---|---|---|---|
| `NOT_ANCESTOR`（退 2） | 1 | 基线不是被审提交的祖先 | 在提交遍历预算内走完全部可达父提交，仍未遇到基线 |
| `TREE_FORM` | 2 | 被审提交里读到的某棵树（根树、受信文件的祖先目录、`formal_math` 下每一层）不规范：无法逐条解析（含空名、名字含 `/`、对象名截断、模式超过六位或不是八进制）；同一层条目名重复（不论同类异类）；未按 git 顺序严格递增；模式是目录的条目指向的对象不是树；清单里模式是文件的条目（子模块除外）指向的对象不是 blob | `cat-file --batch` 的原始字节；文件条目的类型取自 `cat-file --batch-check` |
| `BASE_FORM`（退 2） | 2 | 基线清单有上一行的任一问题。基线与被审清单走同一个检查函数，包括文件条目的对象类型；基线里被引用的对象缺失时报 `GIT`，同样退 2 | 同上 |
| `BRANCH_ROLE` | 2、4 | 分支名不合文法、解析不出角色，却改了受管路径 | 分支名参数对固定文法 `(decl\|proof\|audit\|infra)/W(/W)*` 全匹配，`W = [A-Za-z0-9]+([._-][A-Za-z0-9]+)*`。空后缀、`..`、首尾分隔符、空白、非 ASCII、多余前缀都不给角色 |
| `PATH_SCOPE` | 4、5 | 某条改动不在该角色的路径表里。两侧有一侧是文件时，路径须落在表项内（以 `/` 结尾的表项按字节前缀，其余逐字相等）；两侧都是目录或不存在时，目录须落在表项内或是某个表项的祖先目录 | 清单集合差 |
| `TRUST_UNAPPROVED` | 5 | `infra` 角色的改动集合碰了受信面（门禁目录节点本身或其下任一条目、七个受信文件），调用方没给放行开关 | 清单集合差 |
| `MODE` | 6 | `formal_math` 根节点不是 `40000` 目录，或其下有原始模式不是 `100644` 文件或 `40000` 目录的条目：符号链接、可执行位、子模块、`100664` 一类非规范文件模式、`040000` 一类带前导零的目录模式；两个仓库根下受信文件存在时不是 `100644`；它们的祖先目录 `scripts`、`.github`、`.github/workflows` 存在时原始模式不是 `40000`（换成符号链接、普通文件、子模块，或 `040000`、`40755` 一类非规范目录模式，都红；受信文件本身存不存在都一样） | 被审清单的原始模式串 |
| `EMPTY_TREE` | 6 | `formal_math` 下（含根节点）有目录节点不是任何文件的祖先，即目录节点集合多于文件路径的祖先集合。空子树、只含空子树的目录、空的 `formal_math` 都在内 | 被审清单 |
| `PATH_GRAMMAR` | 2、6 | 受管入口或其祖先使用了大小写变体；或 `formal_math/` 下某个路径段不合 `[A-Za-z0-9_]+([.-][A-Za-z0-9_]+)*`（隐藏名、空白、换行、非 ASCII、以点或连字符结尾、连续分隔符都进不来），或任一段超过 255 字节、仓库相对路径（含 `formal_math/`）超过 1,024 字节，或两条路径只差大小写 | 受管入口查两侧原始树，其余查被审清单 |
| `TOP_LEVEL` | 6 | `formal_math/` 顶层出现固定名字表以外的名字，或名字对了类型不对 | 被审清单 |
| `CONTENT_SHAPE` | 6 | 内容根 `Chan/`、`ChanTest/`、`ChanChallenge/`、`ChanDyn/`、`ChanExplore/` 下出现不合模块名文法 `[A-Za-z][A-Za-z0-9_]*` 的目录，或不是 `<模块名>.lean` 的文件 | 被审清单 |
| `LAKE_FILE` | 6 | `formal_math/` 下任何层级出现名为 `lakefile.toml`、`lakefile.lean`、`lake-manifest.json`、`lean-toolchain`、`.lake` 的条目（按 ASCII 小写比较），例外只有六个逐字写死的路径，且只放行其为 `100644` 文件：根上的 `lakefile.toml`、`lake-manifest.json`、`lean-toolchain`，以及 `verification/auditor/` 下同名的三个。例外路径若是目录也红 | 被审清单 |
| `TRUSTED_DRIFT` | 7 | 非 `infra` 角色下，某个受信文件或门禁目录节点在两份清单里的（原始模式、对象名）不同，缺失也算 | 两份清单逐路径比对。与 `PATH_SCOPE` 互为冗余，不依赖角色表写对 |

其它故障码：`USAGE`（参数）、`BAD_REV`（解析不出提交）、`GIT_VERSION`（版本不足或无法识别）、`GIT`（Git 启动或限额失败、非预期退出码、对象缺失、`cat-file` 输出与请求对不上）、`COMMIT_LIMIT`（单个提交超过 1 MiB，或祖先遍历超过累计提交数或字节预算）、`TREE_LIMIT`（树遍历超限）、`OUTPUT`（绿行写不出）、`INTERNAL`（意外异常）。

一份被审清单出现重复条目时，预检报 `TREE_FORM`，并以先出现的那一条为准继续判定其余规则；结论已经是红，后续红行只供参考。

### 受信面

受信文件包括 `formal_math/lakefile.toml`、`formal_math/lake-manifest.json`、`formal_math/lean-toolchain`、`formal_math/ChanTest/Probe.lean`（第 7 步环境审计探针）、`scripts/` 下的 `fm_env.sh`（#2312 第 3/4 包交付），以及仅为删除而保留的 `formal_math/.gitignore`。第七项是 #2315 预留的工作流 `formal-math.yml`，位于 `.github/workflows/`。外加门禁目录 `formal_math/verification/`，第 7 条按目录节点的对象名比较。

`formal_math/.gitignore` 是为清理现存文件留的口子：它在受信文件里，所以只有 `infra` 获放行后能动它；形状规则（`PATH_GRAMMAR`，隐藏名）照旧不许任何被审提交含它。两条合起来，效果是 `infra` 获放行后可以删除它，任何人都不能新增或保留它。文件删掉以后这一项可以从清单里去掉。

### 角色路径表（前缀均在 `formal_math/` 下，除另注）

| 角色 | 可改的路径 |
|---|---|
| `decl` | `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Audit/Literal/`、`Chan/Proxy/`、`ChanChallenge/`、`ChanDyn/`、`sources/`、`blueprint/`、`statement-lock.json`、`formalization.yaml`、`garbage-signoffs.yaml`、`HISTORY.md` |
| `proof` | `Chan/Thm/`、`Chan/Proofs/`、`Chan/Exec/`、`Chan/Final/`、`Chan/Final.lean`、`Chan.lean`、`ChanTest/`（不含受信文件 `ChanTest/Probe.lean`）、`ChanDyn/`、`ChanExplore/`、`ChanExplore.lean` |
| `audit` | `Chan/Audit/Math/`、`Chan/Audit/Separation/`、`Chan/Audit/Cases/`、`ChanTest/`（不含受信文件 `ChanTest/Probe.lean`） |
| `infra` | 受信面全部（七个受信文件，含探针 `ChanTest/Probe.lean`、仓库根下的两个与只为删除而列的 `.gitignore`，加 `verification/`），外加 `README.md`。`README.md` 不是受信文件，只改它不需要放行 |

除受显式排除的受信探针 `ChanTest/Probe.lean` 外，内容角色的表与受信面不相交，`infra` 的表里没有任何普通内容路径；`selftest.py` 对此有结构断言。

### `formal_math/` 顶层固定名字

目录：`Chan`、`ChanTest`、`ChanChallenge`、`ChanDyn`、`ChanExplore`、`verification`、`sources`、`blueprint`。
文件：`Chan.lean`、`ChanExplore.lean`、`lakefile.toml`、`lake-manifest.json`、`lean-toolchain`、`README.md`、`HISTORY.md`、`formalization.yaml`、`statement-lock.json`、`garbage-signoffs.yaml`。

`verification/`、`sources/`、`blueprint/` 内部查模式、空目录、路径段文法、大小写与 Lake 配置名。

## 信任前提

- **运行的必须是基线版本的脚本，并由主干版本的工作流触发。** 若由 PR 自己的工作流或 PR 自己的 `precheck.py` 执行，被审方可以直接改掉判定，本片的一切断言不成立。这一条归 #2315（`pull_request_target` 或宿主侧发布必需检查）。
- **放行开关的载体未定。** 本片只认命令行开关。谁有权给、如何保证它独立于写代码的代理（备忘 3.1：标签若能由执行器令牌打上就不独立），由后续片与 #2315 决定。
- **角色是分支名自报的。** 任何人都能起任一角色前缀的分支，预检只保证「声称是 X 角色的改动确实只碰了 X 的受管路径」。角色之间的约束（谁能开 `decl/*`）靠各自的评审流程。
- **基线与被审提交由调用方给出；需严格快照隔离时必须传入不可变完整提交对象名（40/64 位十六进制 SHA）。** 基线应当是合入目标 `main` 的当前提交。基线本身的形状问题（如现有的 `formal_math/.gitignore`）不阻止判定；基线的树对象不规范则退 2。预检以只读无锁方式读取标准 Git 文件引用后端：传入 `HEAD` 或 `refs/...` 等易变引用时，假定目标仓库的引用面在单次预检期间保持静默（正式门禁 `runner/run.py` 始终传入固定提交 SHA，不向预检传 `HEAD`）。
- git 可执行文件、仓库的 `.git` 目录（对象库、仓库级配置、shallow 信息）以及调用方提供的标准输出/标准错误目标假定位于本地管道、套接字、终端或可中断健康文件系统（正式门禁 `runner/run.py` 始终通过本地匿名管道采集输出）。预检屏蔽了替换对象、grafts、系统与全局配置，但仓库级配置仍由 git 读取。
- **受管范围以外的文件由 #2315 负责不被门禁流水线读取。** 仓库根的 `lakefile.toml`、`lakefile.lean`、`lean-toolchain`，`.github/workflows/` 下除 `formal-math.yml` 之外的工作流，`scripts/` 下除 `fm_env.sh` 之外的脚本，都不在预检的受管范围内，任何分支改它们（包括新增第一个、删除最后一个）预检都不因此判红；预检只要求 `scripts`、`.github`、`.github/workflows` 存在时是原始模式 `40000` 的目录。它们是否会被门禁流水线读取或执行，由 #2315 的工作流设计负责保证不读。

## 不防什么

- **能改受信文件的人**（`infra` 作者与放行者）。放行之后受信文件的改动正确与否，靠非作者对抗评审与制度。
- **文件内容。** 预检不读任何 blob 的内容：Lean 源码、`lake-manifest.json` 的字段、锁文件是否正确，都归后续片或评审。（文件条目指向的对象是不是 blob，预检自己查，见 `TREE_FORM`。）
- **受管范围以外的改动。** 无论分支名有没有角色，改其它工作流（如 `ci.yml`）、其它脚本、仓库根 `.gitattributes` 都不判红，新增第一个或删除最后一个也一样（受信文件的祖先目录因此出现或消失，不进改动集合）。
- **基线里本就不是目录、且路径本身不匹配角色放行规则的受管节点无法经预检恢复。** 若基线里 `formal_math` 或其下某个目录位置已经是符号链接、普通文件或子模块，且该节点本身不在当前角色的路径表内，任何角色（含放行的 `infra`）把它改回目录时，该节点报 `PATH_SCOPE`：第 4 条只对两侧都是目录或不存在的节点按祖先目录放行。落在角色已获准前缀内的节点（如 `proof` 恢复 `Chan/Thm/Sub` 为含合规 Lean 文件的目录）不受此限。正常主干不会出现这种基线（形状检查不许它合入），出现时由主控记账处理。受信文件的祖先目录不过路径权限，恢复它们不受此限。工作流能否影响 formal-math 作业归 #2315；`.gitattributes` 对检出的影响由取料片按 git 对象取料来规避（备忘 3.3 实现约束第一条）。
- **大小写不敏感的文件系统。** 预检在 Git 原始树上判定，拒绝受管入口和祖先的 ASCII 大小写变体，例如 `FORMAL_MATH/x` 会在根树节点 `FORMAL_MATH` 判红。`formal_math/` 内部只差大小写的两条路径和大小写变体的 Lake 配置名也会判红；不检查全仓其它路径的大小写冲突。后续取料按 Git 对象路径直接读，不依赖工作树检出。
- **受管范围以外的树对象畸形。** 根树与受信文件的祖先目录逐层核对，`formal_math` 整棵逐层核对；受管范围以外的子树不读。
- **中间提交。** 只比两端提交，中间提交里出现又删掉的东西不进被审树，不影响判定。
- **shallow 克隆或安全目录检查导致的误判。** 祖先关系查不到或 git 拒绝打开仓库时退 2，结论偏向失败，不会放行。
- **Linux 内核不可中断等待（`TASK_UNINTERRUPTIBLE` / D 态）。** 若标准输出、标准错误或仓库目录位于失联的硬挂载 NFS 或故障块设备上，内核级不可中断 `write(2)`/`open(2)`/`lstat(2)` 无法被任何进程内信号（包括 `SIGALRM` 与 `SIGKILL`）打断；单进程信号超时仅覆盖可中断阻塞等待，硬挂载网络文件系统故障须由外层门禁调度器或容器监督隔离。
- **非管道标准输出目标的短写与写后异步信号终止。** `PIPE_BUF`（4,096 字节）的全有或全无原子写入仅由内核对管道与 FIFO 提供；将标准输出重定向到接近磁盘配额或 `RLIMIT_FSIZE` 上限的普通文件时，单条绿行可能出现短写并按 `OUTPUT` 退 2（绝不退 0）。此外，外部异步取消信号（`SIGTERM`/`SIGINT`/`SIGHUP`/`SIGKILL`）在内核 `write(2)` 已把绿行写入输出缓冲区之后、进程结束之前到达时，进程偏向失败闭合以原信号非零终止；调用方须始终同时校验退出码 0 与绿行，不以标准输出内容替代退出码判定。
- **仓库引用面在单次预检解析窗口内的并发修改。** 预检只读不持有 Git 引用锁。分离 `HEAD` 通过单次 `O_NOFOLLOW` 读取在同一文件快照内取得形态与对象名；但符号 `HEAD`（`HEAD` 与目标分支分属不同文件）以及 `refs/...` 仍需跨文件或跨步骤解析，符号 `HEAD` 采信前的复核只提供尽最大努力的漂移检测，无法消除解析窗口内的一切并发写入（如切到指向同一提交的另一分支或 A-B-A 切换）。若仓库存在并发写者或非文件引用后端，调用方必须先固定并传入不可变的完整提交 SHA。
- **启动预检通过后的运行期内核策略撤权与多级孙进程。** 预检在启动任何 Git 工作负载前会先以零外部命令探针实测 `killpg(SIGKILL)` 清理能力，并为每个 Git 直接子进程在 `execve` 前绑定 `prctl(PR_SET_PDEATHSIG, SIGKILL)`（运行期若遇 `killpg` 持续返回 `EPERM`，清理阶段在保留未回收组长登记与故障上报的同时仍会尽最大努力向组长发送 `SIGKILL`，CLI 退出时内核亦立即向直接子进程递送 `SIGKILL`）。但 `PR_SET_PDEATHSIG` 仅约束直接子进程、不向更深层孙进程继承；若运行期间外部 LSM 或 seccomp 策略动态撤销已通过预检的 `killpg` 权限且子进程已经派生孙进程，全树兜底回收由外层容器 cgroup 或 subreaper 监督进程（如正式门禁 `runner/run.py`）承担。

## 与已删除的 `run_gates.py` 门 6b 对照

对照已删除脚本的历史版本 `594e49b5ec:formal_math/verification/run_gates.py` 第 503–582 行（`PATHS`、`initializes_empty_signoffs`、`gate6b`）。

| 项 | 旧 | 新 | 理由 |
|---|---|---|---|
| `infra` 的脚本 | `scripts/` 整个目录 | 只有 `scripts/` 下的 `fm_env.sh` | 受信文件逐个列全名，不用宽前缀（备忘第六节第三处） |
| `infra` 的工作流 | `.github/workflows/` 整个目录，连 `ci.yml` 也在内 | 只有 #2315 预留的 `formal-math.yml` | 同上 |
| `ChanExplore/`、`ChanExplore.lean` | `infra` | `proof` | R5-B1 的入口：`infra` 能同时改 `lakefile.toml` 与 `ChanExplore/` 下的 Lean 文件。`infra` 现在只能改受信面 |
| `lake-manifest.json`、`lean-toolchain` | 不属于任何角色 | `infra`，需放行 | 旧表下升级工具链或依赖无路可走；它们属于受信文件 |
| `decl` 改 `verification/garbage-signoffs.yaml` | 允许 | 不允许 | 门禁目录不给内容角色开口（备忘 3.3） |
| `infra` 改 `verification/garbage-signoffs.yaml` | 只在基线缺此文件时可新建为空 `{}`；基线已有时不许改删 | 获放行即可改删，与门禁目录其它文件一样 | 该文件归受信面后，它的改动走受信文件流程；特例逻辑 `initializes_empty_signoffs` 删去。见「待后续片处理」 |
| `formal_math/` 顶层的同名文件 | 无 | 路径规则为 `decl` 预留，文件还没迁入 | 当前文件仍在 `formal_math/verification/garbage-signoffs.yaml` |
| `formal_math/.gitignore` | 不属于任何角色 | `infra`，列为受信文件，需放行；形状规则仍判它红，所以实际只能删 | 为清理现存文件留的口子：没有它，删除现存文件的提交本身过不了预检 |
| 改受信面 | `infra` 直接通过 | `infra` 需放行开关 | 备忘 3.1 受信文件流程 |
| 分支名来源 | 读 `git symbolic-ref HEAD`；分离 HEAD 时读环境变量 `GITHUB_HEAD_REF`，两者都没有退 2 | 第 4 个命令行参数；不读 `HEAD` 也不读环境变量；空串合法，只是解析不出角色 | 门禁只审提交，输入显式化 |
| 分支名文法 | `前缀/` 后去掉空白非空即可 | 固定文法 | 备忘 3.3 第 2 条 |
| 无角色分支 | 一律红（`BRANCH_PREFIX`），不再做其它检查 | 只在改了受管路径时报 `BRANCH_ROLE`；形状检查对任何分支都无条件执行 | 预检只管受管范围 |
| 有角色分支改受管范围以外的路径 | 每条都判 `PATH_SCOPE`（如 `proof/x` 只改 Rust 目录里的非受管文件也红） | 不看：受管范围以外的路径（含因此出现或消失的受信文件祖先目录）不进改动集合，不做角色判断；被审清单形状无误时只改它们为绿，与受管改动一起改时也不报 | 预检只管受管范围；其它路径归各自的检查 |
| 改动集合 | 提交、暂存区、工作树三层 `diff --name-only`，再加全仓未跟踪文件 | 两端提交的受管清单集合差，目录节点与原始模式都在内 | 门禁只审提交；R5-B6 出在四层没对齐；R1-B1 至 B3 出在 `diff-tree` 看不见目录节点与非规范模式 |
| 基线 | `merge-base refs/remotes/origin/main HEAD`，可被 `ACCEPTED_LAYOUT` 覆盖 | 调用方给出，必须是祖先 | 备忘 3.3 第 1 条 |
| 符号链接 | 只查改动路径在工作树与暂存区里是不是链接 | 查被审提交整棵 `formal_math` 的原始模式 | R5-B6 |
| 整树形状 | 不查 | 第 2 条与第 6 条 | R5-B2、R5-B3、R1-B1、R1-B2、R1-B4 |
| 输出 | `GATE6b RED <路径>:1 <码> <说明>`，码为 `BRANCH_PREFIX`、`SYMLINK`、`PATH_SCOPE` | `PRECHECK RED <码> <路径> <说明>`，码见上表 | 本片的固定行格式 |

`decl`、`proof` 其余表项与 `audit` 整张表与旧表相同。

和备忘原型 `expT/preflight_proto.py` 的出入：原型把 `formal_math/README.md` 列为受信文件，这里按票面清单不列，只归 `infra`；原型的形状规则放行 `100755` 并跳过 `verification/` 内部，这里只放行 `100644`，`verification/` 内部也查；原型用 `ls-tree` 与 `diff-tree`，这里读原始树对象。

## 自举问题

首次落地时，#2309 基线 `a5cf477e00` 已有 `formal_math/`，但没有预检。#2312 按顺序分片引入受信面与基础内容，单一预检角色无法涵盖；按 `AGENTS.md` 与 `.agents/playbooks/shipping.md`（#2433）精简 pstack 合入口径，每片均须经非作者独立验证（精确 head 上记录 `PASS` 或 `PASS+NOTES` 及 `git patch-id --stable`）并通过仓库必需检查（`ci-ok`、`DevSkim` 与 strict 追平）后方可合入 `main`，并在 `#2312` 记账各片合入提交 SHA，不增设额外人工审批门。候选树的完整七步自举实测记录随 `#2312` 第 4/4 包运行器说明一并交付。

在真实仓库上试跑（被审 `594e49b5ec`），现有文件里有 17 处不合形状规则，规则不为它们放宽，见下一节。形状检查无条件执行，所以基线里这 17 处清理掉之前，任何分支的被审提交只要还含着它们都判红，包括只改受管范围以外路径的 PR；清理它们的那一个 `infra` 放行 PR 是第一个能变绿的。

- `formal_math/.gitignore`（顶层隐藏名，`PATH_GRAMMAR`）。
- `formal_math/verification/` 下已删除的旧门 1、门 2 夹具目录（`must_green` 与 `must_red`）里的 16 个 Lake 配置名文件（`LAKE_FILE`）：`must_green/g1/pins/formal_math/lean-toolchain`；`must_red/g1/` 下 `r4-manifest-path-source`、`r4-manifest-url`、`revision` 三处 `lake-manifest.json` 与 `toolchain` 一处 `lean-toolchain`；`must_red/g2/` 下 `lib-option`、`missing-option`、`r2-a5-build-config`、`r2-a6-build-config`、`r2-a6b-build-config`、`r2-a6c-build-config`、`r2-a6d-build-config`、`r4-p6a-lakefile-invalid-toml`、`r4-p6b-lakefile-more-lean-args`、`r4-p6c-lakefile-package-options`、`unimported-child` 十一处 `lakefile.toml`（均在各自的 `formal_math/` 子目录下）。

## 待后续片处理

- 垃圾声明签署表当前在 `formal_math/verification/garbage-signoffs.yaml`。若迁到 `formal_math/` 顶层预留的同名位置，分别用获放行的 `infra` 和 `decl` 两步处理，或记账放行。
- `formal_math/.gitignore` 不合形状规则。它只影响未跟踪文件，对按提交审的门禁没有作用，落地时已删除，仓库根 `.gitignore` 用 `/formal_math/.lake` 同时忽略目录和符号链接；受信文件清单中的兼容项可在后续移除。
- 历史试跑记录中的旧门 1、门 2 的 16 个 Lake 配置名夹具已在本基线之前随旧门禁清理，不再存在于仓库；后续若需配置类夹具，在自测里现造，不入库。
- 审计程序包落地时只能用 `verification/auditor/` 下那三个逐字写死的配置路径。
- `formal_math/Chan/Smoke.lean` 及 `Chan/` 根下的其它文件不属于任何角色，改它们在任何角色下都是 `PATH_SCOPE`（旧表同样如此）。
- 放行开关的载体与发布通道。
- 取料（备忘 3.3 第 8 条）、夹具单调（备忘 3.1 第 2 条）、运行骨架与七步顺序。
- 由主干版本工作流触发并设为必需检查（#2315）。

## 自测

```sh
TMPDIR=<有空间且允许执行的目录> python3 -I formal_math/verification/precheck/selftest.py
```

- 用例在临时目录（跟随 `TMPDIR`）里现造 git 仓库，仓库路径含非 ASCII 字符与空格；运行环境须为具备 `/usr/bin/prlimit` 内存硬限额的非 PID 1 Linux 环境，且临时目录须允许直接执行脚本（不得挂载为 `noexec`），自测启动与建夹具前会先实测可执行性，不可执行时报环境错误退 2，避免故障 git 包装夹具被 `PATH` 静默回退到系统 git。
- 树对象用 `hash-object -t tree --literally` 直接写原始字节，覆盖空子树、子模块、符号链接、非规范模式、重复或乱序条目、名字含 `/` 的条目、目录条目指向 blob、含换行的路径与 Git 保留路径名；暂存区与工作树里故意放了会被判红的内容（夹具包根下暂存的 `lakefile.lean`、掩盖提交里符号链接的普通文件），预检必须不受影响。
- 每个用例断言退出码与规则码集合；绿例逐字断言绿行。标准输出只许出现 `PRECHECK RED`、`PRECHECK GREEN` 行，标准错误里的 `PRECHECK` 行只许是故障行，错位即失败。参数、祖先、提交与树预算、引用边界、输出环境类用例另断言失败原因（包含 `Broken pipe`、`Bad file descriptor`、满写阻塞管道、fd 2 关闭与复用金丝雀、ASCII locale、非 Linux 平台拒跑、Linux 512 MiB 地址空间软限额继承、小容量管道背压、SHA-256 仓库与符号链接/FIFO 引用闭环）；角色路径表与受信面的不相交关系由 `tables()` 做结构断言。
- 自测合同：正常环境与 ASCII locale 下，预检全部符合预期时退 0，任一用例失败退 1，参数或运行环境不满足要求退 2。自测自己的输出按 UTF-8 字节写文件描述符，且禁用字节码写入（不残留 `__pycache__`）。自测在被破坏的输出环境下如何退出不在合同内。

# #2633 研究库开工前三项探查

基线：`Newchanlun/NewChanlun@37cb70ab3d02c490e6c244e5d694de530c5bad6b`。构建平台：OrbStack Ubuntu aarch64、Btrfs、Lean 4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）、Lake `5.0.0-src+611c117`；`LEAN_NUM_THREADS=4`，串行构建。

开工先执行 `df -h`，退出 0。Mac 系统数据卷可用 24 GiB，AgentStorage 可用 19 GiB。Orb 内另执行 `df -h .`，退出 0，`/var/tmp` 当时可用 29 GB，原生 Btrfs；AgentStorage 挂载可用 20 GB。详见 `logs/df-mac.log`、`logs/df-orb-start.log`。

`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git repo`、`git sparse-checkout set formal_math scripts .github`、`git checkout --detach 37cb70ab3d02c490e6c244e5d694de530c5bad6b` 和 `source scripts/fm_env.sh` 均成功。共享主检出只读。外置盘仅保留小文件与日志，实际构建目录为 `/var/tmp/fm-pre-2633-lab-probe/`。

## 一、Mathlib 能共用，首选乙

乙让 Lake 在 TOML 和清单中显式记录同一个包目录；丙也能复用，但真实落点藏在工作区符号链接里。两者均只新编 `ChanLab`，复用预编译 Mathlib 及先建好的 `Chan`。这种共用以钉选一致、缓存已准备、同一任务串行为前提，不把两个工作区的 `lake update` 当成可并发操作。

| 布置 | `lake build --wfail ChanLab` | 正式包写入和编译次数 | 研究包新增磁盘占用 |
| :--- | :--- | :--- | ---: |
| 甲，默认 | 退 1，0.085 秒。Lake 在 `formal_lab/.lake/packages/mathlib` 建本地仓库并准备 fetch 钉选提交；断网护栏在下载前止住。 | 正式包零写入；尚未进入 Lean 构建，不能算复用。 | 81,920 B |
| 乙，显式 `packagesDir = "../formal_math/.lake/packages"` | 退 0，1.341 秒，首次建清单禁用重复取缓存。 | 正式包零写入；`Chan` 与 Mathlib 源文件均零次调用。 | 1,953,792 B |
| 丙，`.lake/packages` 相对链接到正式包依赖目录 | 退 0，1.384 秒，首次建清单禁用重复取缓存。 | 正式包零写入；`Chan` 与 Mathlib 源文件均零次调用。 | 1,953,792 B |

字节数用 Linux `du -s -B1` 的构建前后差；不把已经复制到 Orb 的依赖或首次正式包产物重复计入研究包。正式包的完整文件快照含目录及文件路径、内容 SHA-256、mtime、ctime、模式；`.lake` 根 mtime 列在下表。快照前后逐条比较，并录入 `measure/*.diff.log`。

| 读取对象 | 前后 SHA-256，未变 | 前后 mtime，Unix 纳秒，未变 |
| :--- | :--- | :--- |
| 甲的 `formal_math/.lake` | `d6b3ded12cabab753d16f08d296a1a6d0629298b4213887b30f7a5bc9ec920bc` | `1796696638234696010` |
| 乙的 `formal_math/.lake` | `745b3b813d2711a986d511740468a1e733c17e986877faa629929e65895ab437` | `1796697139521713409` |
| 丙的 `formal_math/.lake` | `745b3b813d2711a986d511740468a1e733c17e986877faa629929e65895ab437` | `1796697015764199981` |
| 三种 `formal_math/lake-manifest.json` | `75988a86b1c609f9605aa8a4c7a3c4884d0bc0fe8cd8468f03341cccc3f83245` | `1796696150684340867` |

**清单。** 甲在 materialize 阶段失败，未生成。乙和丙都生成 `version: "1.3.0"`、`name: "chanlab"`、`lakeDir: ".lake"`、`fixedToolchain: false` 的研究库清单。直接依赖为 `{"type":"path","name":"chan","dir":"../formal_math","copy":false,"inherited":false,"manifestFile":"lake-manifest.json","configFile":"lakefile.toml","scope":""}`。Mathlib 为 `inherited: true` 的 Git 包，`inputRev: "v4.36.0"`，钉选 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`；另承袭 8 个传递包。两份清单的语义差异是 `packagesDir`：乙为 `../formal_math/.lake/packages`，丙为 `.lake/packages`。完整清单见 `measure/yi-final-lake-manifest.json`、`measure/bing-lake-manifest.json`。

**往返核对。** 乙、丙各自冷启动 `cd formal_math && lake build --wfail` 分别耗时 211.956、96.925 秒，均退出 0，各有 98 次 `Chan/` 源文件编译调用。接着建研究包，再回正式包跑同一命令，两种都退出 0、正式包文件零变化、编译器零调用；耗时分别 0.711、0.756 秒。乙已有清单后再次执行不带首次开关的 `lake build --wfail ChanLab`，退 0，耗时 0.412 秒，编译器零调用。无重编，无清单漂移。冷构建时长受共享主机负载影响，不用于比较乙丙速度。

**跨包展开与公理。** `ChanLab.seed_three` 以三个具体 `Seg Nat` 对 `Chan.Defs.Center.CanSeedCenter` 做 `by decide`，结果为真；跨包正常展开生产模块在 `@[expose] public section` 里的定义。`#print axioms` 显示 `seedBounds_same` 和 `seed_three` 都只依赖 `[propext]`，属于三个许可公理的子集。最小夹具初版把具体输入标成 `private`，乙已复用依赖，但公开定理的声明类型报 `Unknown identifier segment`，仅将夹具常量改为公开后通过。

### 取数方法和观察

- 先按基线 `formal_math/verification/runner/README.md` 的普通构建说明，将金源复制到任务的 Orb 原生目录。原始复制用时 317.997 秒，Linux `du -s -B1` 为 7,772,495,872 字节；仅给副本恢复属主写权限。一个 Btrfs reflink 副本在复制过程中遇到 `ENOSPC`，当时 Orb 可用 9.9 GB，本机数据卷可用约 10 GiB。停止复制，只清理未完成的副本；三种布置随后串行使用同一份任务独占快照，不与其他工位共用，不重复保留重缓存。分辨串行共用前后的变化以逐文件摘要和修改时间为准。
- 构建用断网的 Linux `bwrap`，只把任务目录挂成可写；实测 `/Volumes` 为 `ro`，任务目录为 `rw`。Lean 护栏拦截任何指向 Mathlib 源码的编译调用。金源、旧缓存、共享主检出都不作为可写依赖；没有跑七步、Rust 工具链及对外业务分支操作。
- 用本机 Lake 的 `lake --help` 和工具链自带 `Lake/Config/WorkspaceConfig.lean:23`、`Lake/Config/Defaults.lean:23` 确认选项名是 `packagesDir`，默认 `.lake/packages`；不是给每个 `[[require]]` 填缓存路径。三种配置的 `[leanOptions]` 与基线相同。
- 第一次无研究库清单且未禁用钩子时，乙、丙均尝试执行 Mathlib 的默认 `post_update` 缓存获取。初版隔离护栏把真实 Lean 放错了相对目录，导致正式包报 `unknown module prefix 'Init'`，缓存工具报 `leantar not found in Lean sysroot`。乙还在独占副本写了缓存工具的原生对象、哈希、可执行文件等，共 65 个文件或目录条目，净增 31,068,160 字节，逐条见 `attempts/initial/measure/yi.diff.log`；丙没有改动正式包树。原始失败保留在 `attempts/initial/`，不把它当作正式包或依赖本身的失败。
- 修正护栏的 Lean 相对路径后，按钉选 Mathlib 的 `lakefile.lean:193 至 222`，首次用 `MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail ChanLab`，让 Lake 生成清单，但不向网络要已备齐的缓存。带清单的乙另用原样命令验证。不建议在空缓存工作区关掉钩子，然后让 Lake 从源码补编 Mathlib。
- 结束样本编译后，`git diff --exit-code HEAD -- formal_math` 退 0，`git status --short -- formal_math` 无输出。正式包工作区保留在指定基线，仅测量用的 `.lake` 位于独占克隆。

## 二、仓库级 CI 与预检

**结论：** 同仓、目标为 `main`、只新增 `formal_lab/**` 的 PR 要过 `ci-ok` 和 `DevSkim`，并满足 strict 追平。`formal-math-pr` 照常触发，但实测在静态预检后走快路，不构建研究库；它不是本次读到的分支保护必需项。现有检查不会仅因目录新增或 `lab/` 前缀拦截这个 PR，但 CI 路径分类把它当作 Rust 输入变动，首次没有同 PR 的复用凭据时会启动完整 Rust 作业组。这是额外开销，不是研究库验证。

### 工作流与必需项

| 基线工作流 | 只加研究库时的行为 |
| :--- | :--- |
| `.github/workflows/ci.yml` | `pull_request` 指向 `main` 即触发，无事件级路径过滤。原样运行第 63 至 142 行的分类逻辑：`formal_lab/` 不在 `SKIP_RE` 或 `FORMAL_ONLY_RE`，输出 `3 3 3 true false`。第二个提交四个文件，输出 `4 3 3 true false`，README 命中旧白名单，三个研究库文件没有命中。已有同 PR 的合格指纹可在后续运行复用 Rust 结果。 |
| `.github/workflows/devskim.yml` | `pull_request` 指向 `main` 即触发，无事件级路径过滤。正常由成功 push 锚点及守卫条件选择增量，否则全扫。研究库不在扫描目录排除清单；是否命中特定规则由 DevSkim 扫描决定，本任务没有跑 DevSkim。 |
| `.github/workflows/formal-math.yml` | 第 18 至 24、52 至 165 行：`pull_request_target` 接收 `opened`、`synchronize`、`reopened`，没有事件级路径过滤；`formal-math-pr` 以受信代码取同仓 PR 提交对象，拒绝 fork，不检出 PR。启动预检后仅当 `need_heavy=true` 才装工具、备依赖并运行正式门禁，不包含 `formal_lab/`。 |
| 其余工作流 | `issue-1657-admission.yml` 的 PR 路径只列 admission 相关 Rust、合约、测试及工作流本身，不匹配。三个代理 PR 工作流只订阅 `labeled` 且各有专属标签判定。其余 7 个没有常规 PR 触发：两个 issue label 工作流，以及 macOS、历史回放、`issue-1640-diagnostic39g`、`p6-ledger35y`、`s4-source-proof31k`。 |

`ci-ok` 汇总 26 项，见 `ci.yml:2329 至 2388`：

- 固定成功：`changes`、`test`。
- Rust 组：`rust-check`、`rust-check-s-incremental`、`rust-test-default`、`rust-test-default-bins`、`rust-test-s-session`、`rust-test-s-session-coverage`、`rust-build-s-native-bin`、`rust-build-s-native-list`、`rust-build-s-session-bin`、`rust-build-s-economic-bin`、`rust-test-s-native`、`rust-test-s-native-coverage`、`rust-test-s-economic`、`rust-test-s-economic-coverage`、`rust-test-s-session-extra-groups`、`rust-test-production-session`、`rust-prod-artifact-hooks-1640`、`s-sequence-1488`、`s-fields-native-1488`、`s-fields-native-1488-lib`。仅 `rust=false` 时允许跳过。
- 其他：`s-observer`、`fixture-drift`、`sandcastle-ts`、`deepagents-pilot`，仅 `rust=false` 且 `formal_math_only=true` 时允许跳过。
- 不汇总 `rust-green`、`macos-session`、独立的 `DevSkim` 和 `formal-math-pr`。

`gh api repos/Newchanlun/NewChanlun/branches/main/protection/required_status_checks` 退出 0，实际返回 `strict=true`，`contexts` 和 `checks` 都只列 `ci-ok`、`DevSkim`。另查 `repos/Newchanlun/NewChanlun/rules/branches/main`，退出 0；筛选 `required_status_checks` 与 `workflows` 得到 `[]`。此为探查时远端读数，基线工作流只说明运行什么，不能代替分支保护查询。

**DevSkim 不需预先改审定清单。** `.github/devskim-reviewed-1488.json` 绑定已审具体文件字节与单条结果身份，`.github/devskim-baseline.json` 用具体 `rule|path|line` 键；两者都不是源码登记簿。新增文件本身不使既有条目失效；若实际出现未豁免发现，先处理发现，确认误报才审定到对应文件和结果。依据 `devskim.yml` 的扫描和零发现步骤、`scripts/devskim_reviewed_false_positives.py:24 至 75`。

### 六次 Linux 静态预检

命令：`python3 -I formal_math/verification/precheck/precheck.py "$PWD" "$base" "$head" "$branch"`，未带受信变更批准开关。仅研究库的提交为 `1c77bb8ad04bb7b0310de2440d3a4fbcc5327218`，另添一行 README 的提交为 `c5ba91ad878ac5cda585c795138bf5ec5e88dc1d`。

| 改动 | 分支 | 退出码 | 结果 |
| :--- | :--- | ---: | :--- |
| 仅研究库 | `lab/probe` | 0 | `PRECHECK GREEN OK … role=-` |
| 仅研究库 | `infra/probe` | 0 | `PRECHECK GREEN OK … role=infra` |
| 仅研究库 | `proof/probe` | 0 | `PRECHECK GREEN OK … role=proof` |
| 研究库及 README | `lab/probe` | 1 | `PRECHECK RED BRANCH_ROLE lab/probe 分支名解析不出角色，却改了 formal_math 或受信文件` |
| 研究库及 README | `infra/probe` | 0 | `PRECHECK GREEN OK … role=infra` |
| 研究库及 README | `proof/probe` | 1 | `PRECHECK RED PATH_SCOPE formal_math/README.md proof 角色不得改此路径（M）` |

再直接调用基线 `run_pr_gate.sh --phase preflight --mode pr --repo "$PWD" --base "$base" --head "$head" --branch lab/probe --output-file "$out"`：仅研究库退 0，`FM_CI FAST_PATH_GREEN`、`need_heavy=false`；混合改动退 1，`BRANCH_ROLE`。两组对照都没有运行七步。完整结果见 `logs/precheck.log`，分类器读数见 `logs/ci-classifier.log`。

**最小 CI 做法：** 用普通 `pull_request` 事件建独立 Linux 作业，在 `formal_lab/**` 或其基线依赖 `formal_math/**` 改动、且研究库存在时，用钉选 Lean 和预编译 Mathlib，执行 `cd formal_lab && lake build --wfail ChanLab`。不把研究源码交给受信 `pull_request_target` 作业，也不扩大七步门禁的路径范围。若要让它影响合入，优先在现有 `ci.yml` 里加路径输出和作业，接进 `ci-ok`，只在路径未命中时允许跳过；不用另设一个会因事件级路径过滤而永久挂起的 required check。把 `formal_lab/` 加进 Rust 非输入白名单是另外一件事，不等于给它加 Lean 覆盖。

## 三、#2493 搬迁样本：1/6 原样通过

源提交为 `900487ace94e0f0eb3486660da73c1df6eb0a144`，就在克隆的 `wip/fm-pre-research-mirror` 历史中，无需回退。只物化所需目录：`git archive "$sample" "$prefix/Explore" "$prefix/AuditAxioms.lean" "$prefix/REPORT.md" | tar -x -C "$task/sample"`，退出 0；没有下载整仓包。

源目录有 54 个 Lean 文件：5 个研究模块、1 个审计程序、48 个旧主干快照文件。后 48 个是原团队的对照依赖，不拿来替换本次指定基线；按相对路径与基线树核对，30 个逐字相同、18 个不同、无缺失。六个实际迁移对象共 **212 条具名源码定理**，含公开 163 条、私有 49 条；不计 Lean 生成的附加定理。旧快照另有 368 条具名源码定理，不计入分母。若只算带定理的研究模块，结果是 **1/5**。

第一次逐字放入时，Lake 按主干库根 `ChanExplore` 寻入研究模块，报 `error: no such file or directory (error code: 2)`，诊断中的目标路径在 `formal_math/ChanExplore/Units2493/`。把**模块**前缀移到 `ChanLabSample.Units2493`，仅替换 15 条导入的路径，不改 Lean 命名空间、声明、证明、判例输入。先跑 `lake build --wfail ChanLabSample`，再用 `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true -DwarningAsError=true --root=sample <文件>` 逐个复核；临时库全编退 1，5.566 秒。

| 文件 | 源码定理（公开/私有） | 原样局部编译 | 迁移工作量粗估 |
| :--- | ---: | :--- | :--- |
| `Interface.lean` | 67（60/7） | 退 0；零导入替换，源码逐字同旧文件，Lake 产出模块。 | 只需放到独立模块根，已验证。 |
| `Design1.lean` | 54（33/21） | 退 1；原折线构造 `segsOfPrices` 用了旧三字段 `Seg`，新构造器要七字段。 | 半天量级。先按已知相邻价位填入真实进出价及段内证书，再复跑原反例和所有本文件证明。 |
| `Design2.lean` | 59（38/21） | 退 1；上游 `Design1.olean` 未产出，自身精化还没开始。 | 先复编再估，预留 0 至半天排查下游。 |
| `ShapeAndRelation.lean` | 22（22/0） | 退 1；上游阻断。另逐字抽取该文件的 `mkSeg` 两行，仅导入主干 `Chan.Defs.Alt.Zigzag`，独立探针也退 1，确认存在第二处旧构造器。 | 半天至一天。先补真实或明确为代填的端点，再核对形状、对偶及反例，不能机械地把所有范围端点称作实测首尾价。 |
| `WitnessEval.lean` | 10（10/0） | 退 1；上游阻断。源码继续调用 `segsOfPrices`、`mkSeg`。 | 半天至一天。重跑全部内核判例，特别是共端与逆向见证；如果预期改变，先报告而不改陈述。 |
| `AuditAxioms.lean` | 0 | 退 1；上游阻断，审计尚未执行。 | 导入路径已机械更新；上游通过后复跑，核对审计覆盖与公理。 |

**失败分组按首次可观测原因，避免重复计数：** 签名变化 1 文件，依赖产物缺失 4 文件，声明改名 0，Lean `module` 私有／公开可见性 0，其他 0。形状文件的独立探针另外证实签名变化，不重复加到 5 个失败数里。最初 5 条模块路径错误来自 Lake 库根碰撞，经机械改名前缀后消失，不计作 Lean `module` 可见性错误。

签名变化原文（`Design1.lean:1038:4`，`ShapeAndRelation.lean:650` 的两行独立探针同报错）：

```text
Insufficient number of fields for `⟨...⟩` constructor: Constructor `Chan.Defs.Alt.Seg.mk` has 7 explicit field, but only 3 were provided
```

依赖阻断原文（`Design2.lean:1:0`）：

```text
error: object file '/var/tmp/fm-pre-2633-lab-probe/repo/formal_lab/.lake/build/lib/lean/ChanLabSample/Units2493/Design1.olean' of module ChanLabSample.Units2493.Design1 does not exist
```

**工作量判断：** 若现有定理和判例陈述可保持，按一名熟悉代码的 Lean 工位预留约 1.5 至 3 个工作日。优先处理两个已证实的 `Seg` 构造位置，逐层放开其余文件；若补入真实端点使旧见证的判定改变，属于需重新裁定的结果，不能在搬迁中改命题。原基线 `Seg` 只有 `dir`、`range`、`source`；#2500 的主干提交 `69364358c2186a1a38ee0d7148389b187cd94e33` 增加 `entry`、`exit`、`entryInside`、`exitInside`。未用旧定义、占位证明或放宽编译约束来解锁下游。逐文件原始日志见 `logs/sample-prefix-*.log`。

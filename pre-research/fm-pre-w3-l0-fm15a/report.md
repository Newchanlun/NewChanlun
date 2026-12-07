# FM-15 甲组证明报告（#2593）

1. 冻结文件：`pack/w3-stmts/Fm15AFrozen.lean`（提交 `777e7bb5ec5787b9c56178b63f0b127e2d551997`，SHA-256 `9a8b0c107ac562552f0ed3101e5901a0aff0ad7fb14f5bed888fc0c57ce88c84`，核对一致）。
2. 入库文件：`formal_math/Chan/Proofs/CutChainBasics.lean`（命名空间 `Chan.Proofs.CutChainBasics`）。
3. 统计：冻结 18 条中证出 18 条，未证出 0 条。
4. 分支：`proof/fm15-cutchain-basics`
5. 基线提交：`4f151271be6c716cac7cea797d02f02b5a54b4cd`
6. 头提交：`fc6832a517336e4a8a1a00bf6bfdb6d1e3d20206`
7. 依赖方式：macOS 根卷可用空间为 11 GiB（低于 12 GiB 阈值），未复制副本到 OrbStack `/var/tmp`，改为把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以只读符号链接方式挂到本任务 `formal_math/.lake/packages`，构建全程未修改金源权限或内容，也未从源码编译 Mathlib。
8. 全包 `lake build --wfail`：退出码 0（3800 jobs 全部完成；首次全包高并发编译时 `ChanExplore.PenBudgetExhaustive` 遇退出码 137，随后复用已有产物续跑全包 `lake build --wfail` 以退出码 0 完成）。
9. 预检 `python3 -I formal_math/verification/precheck/precheck.py`：在 macOS 上因无 Linux `/usr/bin/prlimit` 无法运行；在 OrbStack Linux 上拉齐本克隆缺少的 `.github/workflows/formal-math.yml` 对象后运行通过，输出 `PRECHECK GREEN OK fc6832a517336e4a8a1a00bf6bfdb6d1e3d20206 role=proof`，退出码 0。

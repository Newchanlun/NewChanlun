# FM-12 (#2590) 证明报告

## 基线与交付信息

- 分支：`proof/fm12-order-intervals`
- 基线提交：`4f151271be6c716cac7cea797d02f02b5a54b4cd`
- 头提交：`aee45941fcd0d9950a6c854ab4ae8a2b40512735`
- 冻结文件校验：
  - `Fm12Stmts.lean`：SHA-256 `db4844e1232ae472a10c41f05daa54892b26c5a2bca8bbc6107d658bcb562f75`（一致）
  - `Fm12Witnesses.lean`：SHA-256 `e3884c4da5950d2d950363ecd131d22e95cb8bd17e7f9a565b0a844c1314758c`（一致）
- 统计：冻结 56 条定理中证出 56 条，未证出 0 条。
- 全包构建：`lake build --wfail` 退出码 0（3802 jobs 全部完成）。
- 依赖方式：检查空间见 macOS 根卷可用约 10.50 GiB（不足 12 GiB），未拷贝依赖副本，改为将只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以只读符号链接方式挂给本任务 `formal_math/.lake/packages`。
- 预检结果：`PRECHECK GREEN OK aee45941fcd0d9950a6c854ab4ae8a2b40512735 role=proof`（退出码 0；因稀疏部分克隆初次缺 `.github/workflows/formal-math.yml` 单对象，仅按对象号补取该只读 blob 后于 OrbStack Linux 运行通过）。
- 额外机械核验：
  - 全部 52 + 9 个公开声明经 Lean 精化后的 `@Name : Type` 与冻结文件逐字节一致（见 `compare_elaborated.log`）。
  - 全部 56 条定理的 `#print axioms` 仅含标准公理子集（`propext`、`Classical.choice`、`Quot.sound`），无 `sorryAx` 与 `Lean.ofReduceBool`（见 `axioms_56.log`）。

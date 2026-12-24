# 旧 Rust 引擎与旧版 formal/ 归档索引（#2826）

用户已裁定旧引擎（含 `theta_v0` 及既有 `rust/` 实现）、`s_session/` Rust 会话外壳与旧版 `formal/`（Lean 4.31）不再可信、退役出仓，研发与形式化基线统一收口至新线 Lean 4.36 目录（`formal_math/`、`formal_lab/`）。

## 归档元数据

- **追踪工单**：[#2826](https://github.com/Newchanlun/NewChanlun/issues/2826)（继 `#1096` 旧引擎退役债务）
- **归档基线（`BASE_SHA`）**：`c7dde3877a20131c373ad8fff33058da4c55c3f2`
- **仓外归档目录**：`/Volumes/AgentStorage/repo-archive/c7dde3877a-legacy-rust-formal/`
- **逐字节核验报告**：`/Volumes/AgentStorage/repo-archive/c7dde3877a-legacy-rust-formal/archive-verification.json`（`1176` 文件，`51,665,967` 字节，`all_checks: PASS`）

## 归档分组

| 归档包 | 内容 | 文件数 | 字节数 |
|---|---|---:|---:|
| `archive/group1-rust.tar` | 原 `rust/` 全目录（含 `theta_v0`、PyO3 扩展、会话与历史实盘代码） | 731 | 38,073,632 |
| `archive/group2-formal.tar` | 原 `formal/` 全目录（旧版 Lean 4.31 形式化） | 167 | 4,322,226 |
| `archive/group3-s-session.tar` | 原 `s_session/` 全目录（Rust 会话运行外壳与测试夹具） | 217 | 8,064,072 |
| `archive/group4-legacy-wrappers.tar` | 仅服务旧 `rust/` / `formal/` 的工作流（`ci-macos.yml`、`history36h.yml`、`issue-1640-diagnostic39g.yml`、`issue-1657-admission.yml`、`p6-ledger35y.yml`、`s4-source-proof31k.yml`）、`.github/actions/rust-job-setup/`、Rust 专用 `.github/scripts/*`（保留 `ci-merge-group-guard.py` 及其单测）、`.github/1488-uo-*.txt`、`.github/prod-banned-literals.txt`、`scripts/check_fixture_drift.py`、`scripts/bench_rust_bi.py`、`tests/test_turn_class_column.py`、`tests/test_theta_pyo3_bridge.py`、`tests/test_nt_funding_records.py`、`tests/test_theta_nt_cost_provenance.py` 及 11 份 `newchan_rust` 包装/回测脚本 | 61 | 1,206,037 |

## 迁留的在役非 Rust 资产

- `src/newchan/policy_records/{segment-second,second-seq-scan-budget,tower-base}.json`：自原 `rust/src/theta_v0/policy_records/` 逐字节迁留，供纯 Python 策略加载器读取。
- `tests/test_tb02c_node_stdin.py`：自原 `s_session/tests/test_tb02c_node_stdin.py` 迁留（全仓 Node stdin 守卫），在 `ci.yml` 正常路径与 `formal_math_only` 快路径均继续运行。

## 取回与复核命令

```bash
# 只读复核归档完整性（不覆写 archive-verification.json；省略 --check-only 会重写核验报告）
python3 -I /Volumes/AgentStorage/repo-archive/c7dde3877a-legacy-rust-formal/verify_archive.py --check-only .

# 从 tar 解包单个文件或目录
tar -xf /Volumes/AgentStorage/repo-archive/c7dde3877a-legacy-rust-formal/archive/group1-rust.tar -C /tmp/restore rust/Cargo.toml

# 或直接从 git 历史读取
git show c7dde3877a20131c373ad8fff33058da4c55c3f2:formal/Origin/MainTheorem.lean
```

## 现役替代入口

- 新线 Lean 4.36 形式化正本：`formal_math/`
- 新线 Lean 4.36 研究实验库：`formal_lab/`
- 缠师原文权威链：`docs/chanlun/text/blog/`
- 教义正本 / 架构决策 / 词汇表：`.chanlun/definitions/`、`docs/adr/`、`CONTEXT.md`

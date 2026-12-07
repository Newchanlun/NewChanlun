# FM-14 乙组（#2592）段表小模型入库报告

## 关键提交与文件

- 分支：`proof/fm14-small-model-segs`
- 基线提交：`47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295`（已验证包含祖先提交 `703d9e2c18c6b604016e41f6fcc149f0f4abe38e`）
- 头提交：`ff8774d7ee4968f1f6c398a8f7497015e61a666e`
- 入库文件：`formal_math/Chan/Proofs/SmallModelSegs.lean`（193 行）
- 冻结文件核验：`pack/w3-stmts/Fm14BFrozen.lean`（提交 `9bd14c19b444ebd06f910451252eff7a74404a38`），SHA-256 为 `5d579f4cd29df8efead4337718aa668cbe0845dccce13a6a826ad26cd7534820`，核验一致。
- 草稿来源：分支 `wip/fm-pre-research-mirror` 提交 `de1fe80ac634fc0fe6041d44e10089a94492e7db` 下 `pre-research/fm-pre-w3-cex-fm14/`（`Design.lean` 与 `Charts.lean`）。

## 三条定理结果

1. `common_seg_model`：移植成功（移植自 `Design.lean`，将 `m`、`hi` 等 3 个未用变量改为匿名绑定以通过 `linter.unusedVariables`）。证明体 51 行（L104 到 L154，含声明共 55 行）。
2. `seg_model_exists`：移植成功（移植自 `Design.lean`）。证明体 13 行（L159 到 L171，含声明共 15 行）。
3. `seg_model_reduction`：移植成功（移植自 `Design.lean`）。证明体 9 行（L181 到 L189，含声明共 14 行）。

未证出项：无。

## private 声明清单

1. `charts`（L55 到 L81）：移植自 `Charts.lean`（与主干 `SymmetryBasics.lean` 同款）。
2. `price_map`（L83 到 L86）：陈述沿用 `Design.lean`，证明体改写为对 `Fin 4` 的四分支模式匹配，省去 `Mathlib.Tactic.FinCases` 导入。
3. `eqSeg`（L88 到 L94）：移植自 `Design.lean`。

## 构建与校验

- 依赖方式：在 OrbStack `ubuntu` 内通过 `mount --bind` 与 `mount -o remount,ro,bind` 将 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以只读方式挂载到 `formal_math/.lake/packages`，未复制依赖，未写入金源，构建完成后已 `umount` 卸载并经 `findmnt` 确认卸载完成。
- 签名对拍：`FrozenCheck.lean` 与 `ActualCheck.lean` 的 `#check` 输出逐字节一致；公开常量枚举仅含冻结清单的 4 个辅助定义与 3 条定理（以及 Lean 为定义自动生成的 `segShape.eq_1` 与 `segPrice.match_1`）。
- 公理核验：三条定理的 `#print axioms` 仅依赖 `[propext, Classical.choice, Quot.sound]`。
- 全包构建：分支头 `ff8774d7ee4968f1f6c398a8f7497015e61a666e` 上执行 `LEAN_NUM_THREADS=4 lake build --wfail`，3834 jobs 完成，退出码 `0`（日志见 `full-build.log`）。

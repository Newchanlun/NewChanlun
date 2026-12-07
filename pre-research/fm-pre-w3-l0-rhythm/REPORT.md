# #2596 第二、三组证明阶梯第一级报告（fm-pre-w3-l0-rhythm）

- 分支：`proof/fm-w3-rhythm-basics`
- 基线提交：`47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295`（已验证 `47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295` 为祖先）
- 头提交：`fac504ae43bd7b9a6fbcc3626af408057060800e`
- 冻结稿 SHA-256：`91aaaf80718d126a0284add7d72f5789d079a927e61caf3d39ae652e2ab6cd43`（与任务书核对一致）
- 依赖方式：OrbStack Ubuntu（Lean 4.36.0）内将只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以 `mount --bind` 加 `remount,ro,bind` 挂载至 `formal_math/.lake/packages`（`findmnt` 实报 `ro,relatime`），收尾已卸载。
- 全包 `LEAN_NUM_THREADS=4 lake build --wfail`：退出码 `0`（3838 jobs，日志见 `full_build.log`）。

## 甲类：17 条冻结定理（17/17 证出）

入库文件：`formal_math/Chan/Proofs/RhythmBasics.lean`（608 行）。两个辅助定义 `rhythmStep`、`thirdOn` 位于 `@[expose] public section`，17 条定理位于 `public section`。

| 序 | 定理名 | 结果 | 证明行数 | 第几轮 |
|---:|---|---|---:|---:|
| 1 | `constructionOutcome?_eq_none_iff` | 证出 | 26 | 1 |
| 2 | `constructionOutcome?_origin` | 证出 | 12 | 1 |
| 3 | `constructionOutcome?_settled` | 证出 | 40 | 1 |
| 4 | `inConstruction_iff` | 证出 | 1 | 1 |
| 5 | `inConstruction_of_le` | 证出 | 37 | 1 |
| 6 | `completed_imp_third` | 证出 | 41 | 1 |
| 7 | `failed_imp_third` | 证出 | 41 | 1 |
| 8 | `constructionOutcome?_sides_exclusive` | 证出 | 11 | 1 |
| 9 | `rhythmAt?_eq_bottom_iff` | 证出 | 10 | 1 |
| 10 | `rhythmAt?_eq_top_iff` | 证出 | 10 | 1 |
| 11 | `rhythmAt?_eq_middle_iff` | 证出 | 48 | 1 |
| 12 | `rhythmAt?_eq_none_iff` | 证出 | 9 | 1 |
| 13 | `rhythmAt?_origin_bottom_iff` | 证出 | 10 | 1 |
| 14 | `rhythmAt?_origin_top_iff` | 证出 | 10 | 1 |
| 15 | `rhythmAt?_isSome_of_le` | 证出 | 18 | 1 |
| 16 | `rhythm_step` | 证出 | 62 | 1 |
| 17 | `rhythm_middle_absorbing` | 证出 | 4 | 1 |

## 乙类：移植（2/2 成功）

1. 甲方稿与等价证明：`formal_math/Chan/Proofs/RhythmBlindDraft.lean`（274 行），来源 `wip/fm-pre-research-mirror` 提交 `08fa3fb38b3855a3a931156498f6269c9006f0db` 的 `pre-research/fm-pre-w3-sm-collide/formal_math/Collide.lean`。18 个公开声明（`ConstructionOutcome`、`Decomposition.inducedCenter?`、`inducedThird`、`constructionOutcome?`、`inConstruction`、`Rhythm`、`rhythmAt?`、`outF`、`outN`、`rhF`、`rhN`、`outLeft`、`outRight`、`rhLeft`、`rhRight`、`outcomeEq`、`insideEq`、`rhythmEq`）全部移植成功。
2. 手工见证：`formal_math/ChanTest/RhythmWitnesses.lean`（113 行），来源 `wip/fm-pre-research-mirror` 提交 `7cd9d1d8d36ebdef53d23a55e5c401e7472e4641` 的 `pre-research/fm-pre-w3-sm-seal/formal_math/Hands.lean`。17 个公开声明（13 个辅助数据定义与 4 条见证定理 `handBoundaries`、`fixedOrigin`、`guards`、`strictTouch`）全部移植成功。

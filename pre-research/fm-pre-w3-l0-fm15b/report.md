# #2593 FM-15 乙组（AltBasics）证明工位报告

- 分支：`proof/fm15-alt-basics`
- 基线提交：`703d9e2c18c6b604016e41f6fcc149f0f4abe38e`
- 头提交：`cb0ec6e42f9bed5ec8bceda162e27bd080325c53`
- 冻结文件 SHA-256：`30b6217014c9e82e969e0062aac2a3c647a2b2f2432fe1261ef29f548edc27f0`（核对一致）
- 入库文件：`formal_math/Chan/Proofs/AltBasics.lean`
- 统计：冻结 40 条定理中证出 40 条（其中 `nonzigzag_endpoint_criterion_fails` 为照抄冻结文件已带证明的见证），0 条未证出。
- 全包 `lake build --wfail` 退出码：0（3814 jobs，`LEAN_NUM_THREADS=4`，OrbStack Ubuntu Linux Lean 4.36.0）。
- 依赖方式：将只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以只读 bind mount 挂载至 `formal_math/.lake/packages`，收尾已卸载。
- 主干定理复用说明：
  - `dualSeg_priceDir?` 直接引用主干定理 `Chan.Proofs.RealEndpoints.priceDir?_dualSeg`。
  - `dir_flip_flip` 权衡后选择自证（1 行 `cases d <;> rfl`），避免为单条 1 行定理引入较重的 `Chan.Proofs.DirectionReadersStructure` 依赖。
  - `seg_mapEmb_priceDir?` 因跨宇宙层 `P : Type u`、`Q : Type v` 不能直接引用同宇宙层的 `Chan.Proofs.RealEndpoints.priceDir?_mapEmb`，已自证。
  - `reindex_source_chronology_and_shape` 结论使用主干定义 `Chan.Proofs.RealEndpoints.SameDirRange`。

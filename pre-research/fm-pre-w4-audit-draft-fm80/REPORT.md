# FM-80（#2626）结构主线审计见证

基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`。任务书来自 `40e6da81f92c85a2a50eeb6f013a04b766a1529a`，指定 SHA-256 已核；清点来自 `42349b247f9c67d510421ed94202e91dc9cdefb7`。已读 #2626、#2598、#2557 的票面和评论。

执行前 `df -h`：Mac 根卷可用 38 GiB，AgentStorage 可用 20 GiB；Orb 原生盘可用 37 GiB。完整读数见 `logs/df-mac.log`、`logs/clone.log`。Orb 原生盘稀疏浅检出；Lean 4.36.0 由 `scripts/fm_env.sh` 选取。首次复制尚未完成时误启动了 Lake，其在任务副本中试图物化依赖，未编译 Mathlib；已终止该尝试。最终将金源以只读 bind 挂到本任务 `formal_math/.lake/packages`，实际挂载标志 `ro`。用 `lake env lean` 仅编译需要的主干模块和草稿；Mathlib 使用既有产物。未运行七步闸门。

## 逐组结论

下表路径相对于 `draft/formal_math/`。建议值在相应证据经非作者核对及入库后生效；起草本身不改台账。

| 组 | 结论及定位 | 输入和检查 | audit_status 建议 |
|---|---|---|---|
| B-1 | 起草：`Chan.Audit.Separation.Fm80LevelRules.threeMainlineRules`、`threeLiteralReadouts`，见 `Chan/Audit/Separation/Fm80LevelRules.lean`。不限、九段和固定层三段首尾分别为 10、9、3。 | 同一组点 K 线经 `klineOverlapBase`、`Center.window?` 与三条 `BlockRule` 计算，字面段数来自九段覆盖。两条已过类型检查。 | 入库后建议 `已分离`，主证据为 `threeMainlineRules`。 |
| B-2 | 基线已有，维持：`Chan.Audit.Math.LiteralRefutations.refute_b2_reply019ConnectedThreeAlwaysOverlapLiteral`、`refute_b2_reply019NoBoundaryOnlyOverlapLiteral`、`refute_b2_lesson67SameUpSegAlwaysOverlapsLiteral`。 | 已在基线复核签名与构造，依次为无闭交三段、仅触边三段、七笔上线段中相邻向上笔不交。使用独立字面组件，未接主干成段；不当成新增见证。该基线模块已类型检查。 | 维持 `已否证`。 |
| B-3 | 基线已有，维持：`Chan.Audit.Math.LiteralRefutations.refute_b3_literalThirdDisjointFromOscillation`。 | 已在基线复核，从核 `[10, 20]` 与 `15, 30, 20` 两段得含等号的第三类买点与触核同真。仅否证该互斥命题，不覆盖组题名所列其他等号谓词。该基线模块已类型检查。 | 维持 `已否证`。 |

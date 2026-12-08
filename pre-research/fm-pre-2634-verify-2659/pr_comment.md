独立验收：PASS+NOTES
verifier：gemini-4-neon / high，Mac 独立进程，非作者，与实现者不同家族
head_sha：4b7fa655af790415da8eafb02ffc65201f24a783
base_sha：45472a75a0f72140f85ebdad99d4d9bc54fa38c6
base_branch：main
patch_id：793cfd825543a5383fdb46bac77a2d5b3d698fd5

1. 越界：通过。`git diff --name-status 45472a75a0..4b7fa655af` 退出 0，共 7 个文件全在 `formal_lab/` 下，未触及 `formal_lab/ledger.jsonl` 与 `formal_lab/ChanLab/`。
2. 自查不过：通过。在 `head_sha` 上 `lab.py admit --check` 退出 0 输出 `LAB GREEN OK 69`，`lab.py selftest` 退出 0 输出 `LAB SELFTEST GREEN 29/29`，`sm.py selftest` 退出 0 且末行 `{"selftest":"通过"}`。
3. 属性不是主线定义：通过。核查 `formal_lab/tools/smallmodel/local.json` 全部 78 项（归类 21 个模式），均调用 `Chan.Defs` 主线定义，仅做取下标、拆 `Option` 与阈值或枚举比对，自算价位或端点项数为 0。
4. 背书不实：通过。经 `lake env lean` 独立查验 `local.json`（50 项非空）与 `vocab.json`（95 项全非空）去重后的全部 13 条 `backed_by`，均存在于主线环境且为 `theorem`，类型陈述与对应求值定义的保序不变性相符（逐项核对表见镜像报告）。
5. 挖掘结果有假：通过。`sm.py mine --len 3..5` 退出 0（3,284 个对象、基 28 条），独立脚本重读 `objects.tsv` 逐对象校验 `basis.jsonl` 全部 44 个方向（含 16 条等价式双向），反例数为 0。
6. 约简丢了东西：通过。从 496 条未进基候选中按行序固定间隔（`floor(k*496/10)`，对应 `candidates.jsonl` 第 2、59、110、160、210、260、309、360、409、461 行）抽样 10 条及全量 496 条，经独立前向推理机验证均可由 `basis.jsonl` 与 `classes.json` 推出（即使禁止等价式平移亦 0 失败）。
7. 校准找不回：通过。`Triple+0`/`EndOverlap+0` 与 `Window3+0`/`Seed+0` 均落于 `classes.json` 首等价类（后者亦直接位于 `basis.jsonl` 第 1 行），`!Seed+0 -> Seed+1` 可由基规则第 18、21 条推出；`cd formal_lab && lake env lean <Candidates.lean>` 退出 0。
8. 弄坏旧功能或连累主线：通过。`sm.py table --space zigzag --len 6` 在 `head_sha` 产出 3,618 条数据行，与 `base_sha` 对比全部 3,618 条数据行逐字节一致且表头仅背书相关字段变化；先后两次 `cd formal_math && lake build --wfail` 均退出 0 且零 `Chan` 模块重编，`git status --porcelain -- formal_math` 为空。

### 观察

- 基中等价式在偏移 `+0` 与 `+1` 上各保留一份（作者已知），且上下对偶等价式 `sm_iff_pLeavesDown_p0_to_pGapDown2_p1` 与 `sm_iff_pLeavesUp_p0_to_pGapUp2_p1` 也在基中并存，后续送证明前需统一去重。
- `Reduction.equivalences()` 未排除 `always.json` 中的恒真文字（`!GapUp1+0..+2`、`!GapDown1+0..+2`），致使 `basis.jsonl` 第 12 至 16 行包含 5 条「恒真 ↔ 恒真」等价式。
- `local.json` 中 `Triple+0..+3` 调用 `overlapsList?` 而 `backed_by` 指向 `mapBarEmb_overlapsList`，`vocab.json` 中 `TripleOverlap@0..7` 调用 `overlapsList` 而 `backed_by` 指向 `sameOrderType_overlapsList?`；因 `overlapsList?` 为非空等价 `abbrev` 不构成背书不实，后续可顺手对齐。
- `ChanLabTools/MineProbe.lean` 中供 `--raw` 路径使用的 `classify` 未像 `classifyTimed` 那样在 `exact?` 前执行 `intro P _ z i h; try dsimp only [Nat.add_zero]`，两种模式的 `exact?` 行为略有差异。
- 完整验收报告、核对脚本与日志已归档至任务目录 `fm-pre-2634-verify-2659` 并同步至预研镜像。

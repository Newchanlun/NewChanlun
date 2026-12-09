# FM-51（#2730）修订与追加陈述的复核与合稿：任务书

你是票 #2730（FM-51，M19a 命名假设与条件定理）的复核与合稿工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2730 。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 背景

起草稿 25 条陈述、20 条见证（`gemini-4-neon`）。非作者反例先行（Claude Opus 5.5，本机）的结论：0 反例，前提都可满足；可冻结 21 条，须改 1 条，须删 3 条，建议追加 5 条。

- 须改：`exists_inefficient_identical_market_for_path` 里的 `¬ EfficientPriceMarket m value` 的估值由存在量词选取，对每个市场都成立，空洞；换成 `exists_efficient_identical_market_for_path`（固定估值 `lastTradeValue`，单人自我交易的市场能产生任意轨迹且满足价格有效）。
- 须删：`path_prop_iff_of_efficient_nonIdentical`（前提里 `∀ value` 使价格有效性不起作用，逻辑上等同 `nonIdenticalTrading_constrains_no_path`）、`path_prop_iff_of_fixed_lastTradeValue_nonIdentical`（与 `exists_efficient_nonIdentical_market_for_path` 一步互推）、`nonIdenticalTrading_constrains_no_path`（由 `exists_efficient_nonIdentical_market_for_path` 直接推出）。
- 追加：第 3 项的三条惯性界 `macd_dif_dea_le_at_top_of_inertia`、`price_rises_of_dea_gt_of_inertia`、`green_bar_before_top_of_dea_gt_of_inertia`（`stdMacd := MacdParams.firstValue 12 26 9`，`a` 是 `InertiaHyp` 的 `cap`，「见顶那根」读作 `price (t+1) ≤ price t`；反例先行实算 133 与 161 是两个级数的精确和，逐 `t` 的部分和严格小于它们）；`efficientPriceMarket_exists_value`（估值任取时价格有效性没有内容）；`core_hit_in_closed_window`（第 6 项的落核式：衰竭、回复、离开时在核外、窗口内步长不超过核宽，推出在显式窗口内落入闭核）。
- 见证（主控合并）：反例先行另写的两条见证 `wit_inertia_constants_closed_form`（常数闭式）、`wit_inertia_bounds_fail_without_inertia`（手给价格 `0, 2000, 4001, 6003` 后 5 根各跌 8 再走平，只有见顶那一步违反惯性 `a = 1`，三条界同时失效）与辅助定义 `stdMacdLocal`、`caseFPath`，主控把它们并进见证文件末尾一节，加了 `public import Chan.Proxy.Macd` 与 `open Chan.Proxy`；起草稿的 20 条见证一字未改。

主控的裁定：采纳上述替换、删除与追加。替换、追加与新见证出自 Claude，还没有经过非作者核验；你是 Gemini 家族的独立进程，请从严另做。

## 输入

- 修订件：分支 `pack/w4-stmts` 提交 `60ef700e31ab17f3a4d35cbab7a09c63ddd01024` 的 `pack/w4-stmts/draft/Fm51Stmts.revised.lean`（27 条，SHA-256 `da0a27978c00d91d239e0e4b61e9f5137064fad6ec3e077c0dead423a6806e9f`）与 `pack/w4-stmts/draft/Fm51Witnesses.revised.lean`（22 条见证，SHA-256 `9b6e47193fff434b48e40003c8f4b92d00017e86aec4bcd85ad62ae4d65c12fc`）。起草稿在提交 `94d49aba16e4d220ff30449b92ba3f2487204465` 的 `pack/w4-stmts/draft/Fm51Stmts.lean`、`Fm51Witnesses.lean`。
- 反例先行报告：提交 `60ef700e31ab17f3a4d35cbab7a09c63ddd01024` 的 `pack/w4-stmts/cex-local/fm51/REPORT.md`，常数实算脚本 `pack/w4-stmts/cex-local/fm51/inertia_macd_bounds.py`。先读全文，它是待核对象，不是证据。起草报告在分支 `wip/fm-pre-research-mirror` 提交 `cb09b3cd739b37ca45857d89a4f0cc393d7fe306` 的 `pre-research/fm-pre-w4-draft-fm51/REPORT.md`。
- 基线是主干 `2663371682bef0190d9b2f47372d38bd724701f3`。定义在 `formal_math/Chan/Hypotheses/Dynamics.lean` 与 `formal_math/Chan/Proxy/Macd.lean`。

## 第一件：非作者核验

1. **三条惯性界，本任务最要紧的一项。** 自己用精确有理数实算：`Chan.Proxy.macdSeq` 在 `MacdParams.firstValue 12 26 9` 下的 DIF、DEA 对逐根涨跌的核表示，常数 133、161 是否就是所称的级数和，三条陈述在穷举（路径长度到你算得动的界，涨跌的二阶差分不超过 `a`）里是否成立；「见顶那根」读作 `price (t+1) ≤ price t` 是否合理（反例先行说改读作首根不涨时 DIF 的上确界是 126）；第三条里「峰值」按 DEA 读、`s ≤ t` 的写法是否恰好。去惯性反例 `wit_inertia_bounds_fail_without_inertia` 是否真的只在见顶那一步违反惯性、三条界是否同时失效。
2. **第 2 项的改与删。** 读 `TaggedMarket`、`tradePrice`、`EfficientPriceMarket`、`NonIdenticalTrading` 与 `lastTradeValue` 的定义，核三条删除的理由（逻辑等同或一步互推）；核替换的 `exists_efficient_identical_market_for_path` 与追加的 `efficientPriceMarket_exists_value` 的意思与前提；若你认为某条删除不当，写明理由并给要保留的签名。
3. **`core_hit_in_closed_window`。** 逐个前提核是否可满足、是否恰好，穷举找反例；它与主干 D2 的否定结果（`ChanTest/Closeout2322Witnesses.lean` 的 `thm_returnUnderBudget_refuted_all_deadlines`）放在一起读不矛盾的原因是否就是步长前提。
4. 平凡战术探针：对追加与替换的 6 条陈述依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`。
5. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名。

## 第二件：合稿

1. `Fm51Stmts.lean`（命名空间 `Chan.Proofs.HypothesesBasics`）：以修订件为准，27 条 `theorem … := by sorry`；第一件查出阻断的用你的替换签名。核对修订件相对起草稿只动了上面说的几处（改 1、删 3、加 5），其余陈述与文档串一个字不改。
2. `Fm51Witnesses.lean`（命名空间 `ChanTest.HypothesesWitnesses`）：以修订件为准，核对它相对起草稿只做了上面说的追加（两条见证、两个辅助定义、一行导入、一行 `open`）。文档串不在本任务改（另有文字预审）。
3. 两份文件在基线上过类型检查；见证文件 `#print axioms` 无 `sorryAx`；交付文件里没有 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm51/`：`Fm51Stmts.lean`、`Fm51Witnesses.lean`、`REPORT.md`（第一件的逐条表、界与实例数、阻断与替换签名；第二件的合稿清单；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-rev-fm51"`，回复正文第一行写「修订与追加：可冻结 N 条，须改 N 条，须删 N 条；合稿共 N 条陈述、N 条见证」，随后写每条阻断的完整替换签名、第 1 至 4 点的判断、观察、两份文件的 SHA-256 与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-rev-fm51/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `2663371682bef0190d9b2f47372d38bd724701f3`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。Mac 上同时可能有别的工位在 `/var/tmp/` 下工作，不碰别人的目录与挂载点。
- 依赖：不拷 7.3 G 的副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载，删除前确认没有挂载点。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与修订文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 交付文件里禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。一般陈述保留 `by sorry`，见证的证明体要写完。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。所有 git 命令带 `--no-pager` 或设 `GIT_PAGER=cat`、`PAGER=cat`，交互式分页器会让任务卡住。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。

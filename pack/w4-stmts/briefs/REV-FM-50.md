# FM-50（#2669）修订陈述的复核与合稿：任务书

你是票 #2669（FM-50，M18 无限走势与可观测性）的复核与合稿工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2669 。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 背景

起草稿 25 条陈述、12 条见证（`gemini-4-neon`）。非作者反例先行（另一个 `gemini-4-neon` 进程）的结论：23 条可冻结；第 20 条 `weakSafety_of_unbounded_of_immediate_registration` 须改（前提 `hnoBot` 多余，排除了有最小元的价序）；第 25 条 `not_uniform_boundedTermination_of_minThree_tower` 须改（原陈述的 `hmin`、`hlen`、`hvalid` 与非空行条件全是死前提，结论不靠它们也成立，与它宣称的由三段下界推出不符）；建议追加第 26 条 `three_pow_le_add_perLayer_of_minThree_tower`（定量的逐层指数下界）。另指出见证文件两处事实性文档错与若干手给对象未写明。主控的裁定：采纳两条替换与一条追加。这三条出自反例先行工位，还没有经过非作者核验；你是 Claude 家族的独立进程，起草与反例先行都是 Gemini，请从严另做。

## 输入

- 起草稿：`git show 71d887fd413ec160980edbc898dc7cf59bb67b6a:pack/w4-stmts/draft/Fm50Stmts.lean`（SHA-256 `471885c7748ec95c202bd2d360e9806054bd822a179f5a1ed51332ee855a13fd`）、`…:pack/w4-stmts/draft/Fm50Witnesses.lean`（SHA-256 `6184a763653a6260c2044726c84ab01d77afbb82e62a9035491dd50e4646fd67`）。
- 修订件：`git show 5508dda7ba0c5a926aa0e69ef7cc8a64112b9de5:pack/w4-stmts/draft/Fm50Stmts.revised.lean`（26 条，SHA-256 `6e27ef176c7d39dfc886e562a044145b0e6b9603e6ee747fcb2b6bf6448709f6`）。
- 反例先行报告与内核脚本：分支 `wip/fm-pre-research-mirror` 提交 `0d9ec0528ce3fef3d6cb9c24e62bceab5e8bda7b` 的 `pre-research/fm-pre-w4-cex-fm50/REPORT.md`、`scripts/cex_kernel_proofs.lean`、`scripts/cex_kernel_extra.lean`。先读全文；它们是待核对象，不是证据。起草报告在同分支提交 `eb557ae63a4532358c6127526d826593745b541e` 的 `pre-research/fm-pre-w4-draft-fm50/REPORT.md`。
- 基线是主干 `93e86d558563463f1765b880ae1eb91b454ee6b6`。定义在 `formal_math/Chan/Defs/Limits/Liveness.lean`，相关证明在 `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean`、`DivergenceCloseout.lean`、`LevelTowerBasics.lean`、`CutChainBasics.lean`、`CanonicalTowerBase.lean`。

## 第一件：对三条新陈述做非作者反例先行

1. **新第 20 条。** 去掉 `hnoBot` 后在小模型上穷举（价序取 `Fin 2`、`Fin 3`、`Nat` 的前几个值，读层器取手给的几种开关），找反例；`hreg`（即时登记）是否确实必要（给去掉它的反例）；陈述与票面第 3 项「两读法反方向关系」的意思是否相符。
2. **新第 25 条。** 读 `BoundedTerminationSpec` 的量词次序。核：原陈述的死前提问题在新签名里是否真的消除了（逐个前提试删，删后是否仍可证；反例先行说在 `badNoLawsRule` 上删 `hmin` 后结论失败，重跑核实）；`hpend` 改成「对任意深度阈值存在路径在 `prefixOf x 1` 上于更深层有待决对象」后前提是否可满足（给满足全部前提的实例，最好用主干规则实例而不是手构规则）；`prefixOf x 1` 而不是 `prefixOf x 0` 的选择是否恰当。
3. **新第 26 条。** 定量下界 `3 ^ depth ≤ n + boundFn depth`：在小模型上核；各前提是否可满足、是否都必要（反例先行说缺任一条有反例，核实）；它与新第 25 条、与主干 `Chan.Proofs.CutChainBasics.threeFold_depth_bound` 的关系；注意 FM-21 的对账评论记了「已实现塔每个切点行的块列表非空」这一步此前没有成文（https://github.com/Newchanlun/NewChanlun/issues/2649#issuecomment-7521345038 第 4 项），反例先行说 `LevelTower.realized` 经 `Stage.ascend` 自动蕴含每行非空（`cex_kernel_extra.lean` 的 `levelTower_row_blocksOf_ne_nil`），核这一说法；属实的话写进观察，主控会把它记到 #2649 的留给后续里。
4. 平凡战术探针：对三条依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`。
5. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名。

## 第二件：合稿

1. `Fm50Stmts.lean`（命名空间 `Chan.Proofs.LivenessBasics`）：以修订件为准，26 条 `theorem … := by sorry` 加辅助定义；第一件查出阻断的用你的替换签名。除第 20、25、26 条外，其余 23 条与它们的辅助定义、文档串相对起草稿一个字不改（核对修订件确实只动了这三条）。
2. `Fm50Witnesses.lean`（命名空间 `ChanTest.LivenessWitnesses`）：证明体全部写完，不留 `sorry`。照反例先行报告观察 4 改掉两处事实性文档错（`bPos` 的长度、`bPosNatDecomp` 的段数，自己实算核对），手给的读层器与时钟在文档串里写明是手给的；`wit_minThree_tower_premises` 改成满足新第 25 条全部前提的实例（做不到就写明哪一条前提满足不了，并判断这是否意味着新第 25 条前提不可满足）；如果第一件里你构造了新第 26 条的前提实例，也加进来。其余见证照留。
3. 两份文件在主干基线上过类型检查；见证文件 `#print axioms` 无 `sorryAx`；交付文件里没有 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`。

## 产出

报告目录里放 `Fm50Stmts.lean`、`Fm50Witnesses.lean`、`REPORT.md`（第一件的逐条表、界与实例数、阻断与替换签名；第二件的合稿清单；观察；两份文件的 SHA-256）、脚本与日志。回复正文第一行写「3 条修订与追加陈述：可冻结 N 条，须改 N 条，须删 N 条；合稿共 N 条陈述、N 条见证」，随后写每条阻断的完整替换签名、第 2、3 点的判断、观察与两份文件的 SHA-256。

# FM-40b（#2625）反例先行

输入提交 `fadc7fd54bc2f654317ed33c0dc14a1c7eaf51ac`；主干基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`。任务书 SHA-256 已核对。

## 存储

```text
Filesystem        Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1   926Gi    15Gi    63Gi    20%    459k  656M    0%   /
/dev/disk7s1     931Gi   911Gi    20Gi    98%     12M  214M    5%   /Volumes/AgentStorage
```

## 逐条反例先行

原稿 49 条。按 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop` 顺序从同一原始目标独立开始，表中只列一步关闭者；其余为在该导入环境和 70000 心跳限额内未关闭。有限计数只计满足前件而接受检查的实例。段表是隔离脚本 `enumerate.py` 对基线定义的精确有理数投影，Lean 的实际定义另做内核核验，穷举不外推为无界证明。

列：编号、陈述、待证项、检查数、反例数、单步战术、可满足实例与判读。

1. `readSamples_nil`；第 1、2、5 项；6 例，反例 0；无。两种读法的空尾列，首值 2。兼容性基础式。`kind` 未量化为某一种，结论必为零是定义边界，不是前件空洞。
2. `readSamples_endpointDiff_eq`；第 1 项；120 例，反例 0；rfl。首值 1，尾列 [3, 2]。端点差为末减首，定义展开即得；公共接口可保留。
3. `readSamples_posVar_cons`；第 2、5 项；360 例，反例 0；无。首值 0，下一项 2，尾列 [1, 3]。正变差从左读，只有首跳单独提出，不漏后续跳跃。
4. `readSamples_endpointDiff_cons`；第 1、2 项；360 例，反例 0；无。首值 3，下一项 1，尾列 [2]。端点差首跳可负，末减首分解方向正确。
5. `readSamples_posVar_nonneg`；第 5 项；120 例，反例 0；无。首值 0，尾列 [2, -1]。非负是正部求和的保证。
6. `readSamples_endpointDiff_le_posVar`；第 5 项；120 例，反例 0；无。首值 0，尾列 [2, -1]。末值减首为 -1、正变差为 2；不可反向。
7. `readSamples_split`；第 2 项；612 例，反例 0；无。首值 1，`xs=[3]`、`y=2`、`ys=[4]`，两个读法均可。切点 `y` 首次计入前半；在后半仅作基速。
8. `readSamples_snoc_endpointDiff`；第 1、2 项；360 例，反例 0；无。首值 1，`xs=[3]`、`y=2`。添加尾点可减少端点差，正确。
9. `readSamples_snoc_posVar`；第 2、5 项；360 例，反例 0；无。首值 1，`xs=[3]`、`y=2`。添加尾点不能减少正变差，正确。
10. `readSamples_shift`；第 4 辅助 项；720 例，反例 0；无。首值 0，尾列 [2, -1]，平移 3。平移不变是速度样本性质；不是端价定理。
11. `readSamples_scale`；第 4 辅助 项；720 例，反例 0；无。首值 0，尾列 [2, -1]，尺度 1/2。正变差需要非负尺度；端点差可以任意符号。
12. `readSamples_endpointDiff_linear`；第 4 项；66,420 例，反例 0；无。`f₁=0,f₂=1,r₁=[2,0],r₂=[1,3],a=2,b=-1`。等长前件防 `zipWith` 截断；样本线性不是端价层覆盖。
13. `readSamples_posVar_subadditive`；第 4 辅助 项；7,380 例，反例 0；无。`f₁=f₂=0,r₁=[1],r₂=[-1]`。反向增量互抵时严格小于；不可改为相等。
14. `readSamples_posVar_ge_sample`；第 5 项；306 例，反例 0；无。首值 1、尾列 [3, -1]，取样本 3。对实际尾样本取界，首样本由非负式覆盖。
15. `readSamples_posVar_of_monotone`；第 5 项；34 例，反例 0；无。首值 0、尾列 [1, 2]。单调增含平步，因此正变差等于首末差。
16. `readSamples_posVar_of_antitone`；第 5 项；34 例，反例 0；无。首值 2、尾列 [1, 0]。正变差归零是非增的实质结果。
17. `readSamples_posVar_of_unimodal`；第 5 项；129 例，反例 0；无。首值 0，`up=[1,3],down=[2]`。峰值位置和两个链头衔接正确，亦容许全降。
18. `segSlope_mul_elapsed`；第 4 辅助 项；144 例，反例 0；无。跨度 [0, 4]、包络 [0, 10]、端价 2 与 6。历时严格正，乘回得价差；主干 W6 为实例。
19. `segSlope_pos_iff`；第 4 辅助 项；144 例，反例 0；无。同 18；把端价换 6 与 2 还可检反向。判断收益方向是价格，不是段的起笔字段；正历时前件足够。
20. `segSlope_eq_seg_prices`；第 4 项；144 例，反例 0；无。同 18；起笔方向亦可填 `.down`。`p.bound` 绑定实际记录价，正是所需桥梁；与 W6 不是同签名。
21. `speedAlong_down`；第 4 辅助 项；144 例，反例 0；rfl、aesop。同 18，可独立以 `.up` 或 `.down` 比较。`rfl` 和 `aesop` 均关闭；是比较方向的定义式，不空洞。
22. `speedAlong_flip`；第 4 辅助 项；288 例，反例 0；无。同 18，取 `.down`。翻两次的符号对称，不依赖起笔方向。
23. `speedAlong_linear`；第 4 项；5,832 例，反例 0；无。相同 [0, 2]，端价 (0, 2)、(1, 4)，系数 2、1，结果端价 (1, 8)。只需等跨度与价线性，不要求起笔相同；固定结构的通用局部引理。
24. `impulseIn_eq_readSamples`；第 1 辅助 项；191,952 例，反例 0；rfl、aesop。取窗 `wABC` 和两种读法。取 `speeds` 尾部是定义等价；定义式有用，不是恒等量词作弊。
25. `impulseZero_eq_readSamples`；第 1 辅助 项；575,856 例，反例 0；rfl、aesop。取 `wABC`，基速 2。从给定基速读完整样本列的定义接口。
26. `impulsePre_eq_impulseZero`；第 1、2 辅助 项；5,182,704 例，反例 0；rfl、aesop。前驱 `legA`，窗 `wBC`。相邻实际可满足；证据不参与数值是声明选择，不等于前件不可满足。
27. `impulseIn_endpointDiff`；第 1 项；95,976 例，反例 0；无。`wABC`，向上读得 -3。只读窗内，起算是首腿。
28. `impulsePre_endpointDiff`；第 1 项；2,591,352 例，反例 0；无。`legA` 接 `wBC`，向上读得 -3。前驱起算，反向不成立。
29. `impulseZero_endpointDiff`；第 1 项；287,928 例，反例 0；无。`wABC`，向上、基速 0，读得 2。任意基速不是默认值，W8 是固定基速的实例。
30. `impulseZero_endpointDiff_eq_in_add`；第 1 项；287,928 例，反例 0；无。`wABC`，向上、基速 0，首跳 5，窗内 -3。端点差需首跳带号。
31. `impulseZero_posVar_eq_in_add`；第 2、5 辅助 项；287,928 例，反例 0；无。`wABC`，向上、基速 0，首跳正部 5，窗内 3。正变差首跳用正部。
32. `impulseIn_single`；第 3 机械、6 项；144 例，反例 0；无。单腿 `legA`，两种读法均为零。`rest=[]` 可满足，窗内零只在单腿而非任意窗。
33. `impulseZero_single_endpointDiff`；第 1、6 项；216 例，反例 0；无。`single legA`，向上、基速 2 得 3。W8 的端点差分量是实例，不是通用陈述。
34. `impulseFromRest_terminalSpeed`；第 1、5 项；95,976 例，反例 0；无。`wABC` 向上，末态 2。末态量不是正变差；W7 至 W9 含具体实例。
35. `impulseFromRest_positiveVariation`；第 5 项；95,976 例，反例 0；rfl、aesop。`wABC` 向上，正变差 8。由定义展开即得；与负值或端点差不混为一谈。
36. `isConcat_adjacent`；第 2 项；94,608 例，反例 0；无。`wABC = single legA` 接 `wBC`。正式相邻性来自整窗证据，不需要窗间端价相等。
37. `impulseIn_concat`；第 2 项；378,432 例，反例 0；无。同 36；端点差 -3 = 0 + (-3)，正变差 3 = 0 + 3。后窗必显式用前驱，不是两个 `impulseIn` 相加。
38. `impulseZero_concat`；第 2 项；1,135,296 例，反例 0；无。同 36；前窗基速 0，端点差 2 = 5 + (-3)，正变差 8 = 5 + 3。基速只传给第一窗，不能把同一基速重置给后窗。
39. `impulsePre_concat`；第 2 项；10,217,664 例，反例 0；无。在 `legA` 前加相邻下腿 [0,1]、把 ABC 平移一格；任意已合法三段也可切 BC。相邻证据分别保证两个左端合法；同一个真实前驱，右半继续用前窗尾。
40. `endpoint_trilemma`；第 3 机械 项；6 例，反例 0；无。`F=0`；取任意具体三腿窗。前件可满足；窗内依赖由函数类型隐含。零定理有实质，本条未做形状裁定。
41. `additive_determined_by_singles`；第 3 机械 项；24 例，反例 0；无。`F=G` 都取窗腿数，二者有非零值。前件无需只取零函数；有限表格通过，不替代全称归纳。
42. `speed_sum_additive`；第 3 机械 项；189,216 例，反例 0；无。`wABC = single legA` 接 `wBC`，速度和 6 = 5 + 1。与非零可加读法相关，不自行改写成两两可满足判例。
43. `fromRest_positiveVariation_nonneg`；第 5 项；95,976 例，反例 0；无。`wABC` 向上，正变差 8。同时覆盖包含初始零的峰的非负侧。
44. `fromRest_terminal_le_positiveVariation`；第 5 项；95,976 例，反例 0；无。`wABC` 向上，末态 2、正变差 8。末段是峰上界的特例；可作为便捷推论，W9 有实例。
45. `fromRest_peak_le_positiveVariation`；第 5 项；285,192 例，反例 0；无。`wABC` 中 `legA`，取速度 5。逐段界即最大值界。若峰值以从静止的全序列定义，还要与 0 取最大。
46. `fromRest_positiveVariation_of_unimodal`；第 5 项；68,016 例，反例 0；无。`single legA` 向上，`up=[5],down=[]`。原式正确；当 `up=[]` 时峰可为虚拟零。另补字面实际段峰取等的前件。
47. `impulseZero_endpointDiff_linear`；第 4 项；314,496 例，反例 0；无。同段 [0, 2]，价 (0,2)、(1,4)，系数 2、1，基速可取 0。旧式假设末段速度已经线性，票面问的是固定组合型下端价线性；改用 `WindowPriceMix`。
48. `impulseIn_endpointDiff_linear`；第 4 项；78,624 例，反例 0；无。同 47；两腿时逐段价对应、有真实切分。旧式假设两端速度已经线性；改用 `WindowPriceMix`。
49. `impulseZero_posVar_linear_of_speeds`；第 4 项；34,944 例，反例 0；无。一腿 (0, 1) 与 (0, 2)，基速 1/2、尺度 2；新式也可取 `a=b=1`、两边增量均正。旧式只是速度正齐次，无法承担票面端价线性；改为同号分片价线性。固定组合型本身不足，见内核反例。

## 阻断裁定与覆盖对照

1. 望远镜式：`impulseIn_endpointDiff`、`impulsePre_endpointDiff`、`impulseZero_endpointDiff`。各自起算速度为首腿、真实前驱和给定基速；`impulseFromRest_terminalSpeed` 是零基速特例。
2. 左闭相邻可加：`isConcat_adjacent` 加 `impulseIn_concat`、`impulseZero_concat`、`impulsePre_concat`。两种 `ReadingKind` 均成立，后窗总使用前窗末腿为真实前驱。直接把两份窗内读数或两份从零读数相加均被原判例否定。
3. 端点三难：`endpoint_trilemma`、`additive_determined_by_singles`、`speed_sum_additive` 单列如下。具备核心归零陈述及两个配套陈述；草稿还没有把三个要求各命名成现行声明上的谓词，也没有完整的三组两两可满足正见证。移交专审工位决定形状；不据此把本轮判断写成第 3 项已经结清。
4. 固定组合型的价格线性：`segSlope_eq_seg_prices`、`speedAlong_linear` 是段级桥梁；改写 `impulseZero_endpointDiff_linear` 与 `impulseIn_endpointDiff_linear`，新增 `impulsePre_endpointDiff_linear`；将 `impulseZero_posVar_linear_of_speeds` 换成 `impulseZero_posVar_linear_on_common_branch`。原三条作为代数命题均未找到反例，但都没有直接表达价格层义务。正变差跨增量的零界不线性：同一上行单腿、历时 1，端价 `0→1`、`0→3`，基速分别取 2；叠加端价 `0→4`、基速 4。两窗正变差 `0,1`，叠加得 `0`，不是 `1`。新签名选用同符号增量配合非负系数，能保证每对增量使用同一个 `max` 分支。其 `L_in`、`L_pre` 版本分别将起算速度换成首腿、前驱速度并把相应无用首跳删去或复用第 26、31 条，不另外设默认值。
5. 峰值：`fromRest_peak_le_positiveVariation` 保证每腿速度都受界，`fromRest_positiveVariation_of_unimodal` 给出含初始零的峰值。单个速度为 `-1` 的窗，从静止起算的正变差是 `0`，不能无条件等于实际段峰。新增 `fromRest_positiveVariation_eq_peak_of_unimodal` 表达实际非负峰的取等。
6. 见证：原六条全部过内核。`caseA_predecessor_reverses_comparison` 恢复原表的 A 坐标和方向翻转；`caseB_slow_acceleration_reverses_comparison`、`caseC_single_leg_masks_speed`、`caseG_last_leg_slows_but_red_area_rises` 保留原表指定速度和口径差异，在原表未列全坐标时用新的共端合法路径。B、C 在当前结构族内用静止端点差作独立对照，不冒认原表未逐坐标复核的代理值。G 在同一新路径上独立内核检查标准首值播种 `(12,26,9)` 红柱和确实逆向；位移 `5/2 < 29/5`，均速 `5/6 < 29/20`。`readings_jump_across_merge` 配合 `readings_dip_formula` 与 `readings_uniform_gap_across_merge` 给出任意正小回吐的跨组合型间隔。该判例直接定义两类合法窗，未声称已证明生产分段器在这族路径上选择哪类窗。

**范围外和冗余。** `readSamples_shift`、`readSamples_scale`、`readSamples_posVar_subadditive` 是第 4 项的辅助性质，不是另一组交付义务；`fromRest_terminal_le_positiveVariation` 可由逐段峰值界推出；`readSamples_endpointDiff_eq`、`impulseIn_eq_readSamples`、`impulseZero_eq_readSamples`、`impulsePre_eq_impulseZero`、`impulseFromRest_positiveVariation` 是可直接展开的桥梁，建议留作后续证明接口，无须单独分派为难定理。不因一步战术或可推导而删除。不存在需无替代删除的原稿声明。

## 端点三难，仅机械复核

1. `endpoint_trilemma`：64 张二值表上有 4 张可加；只有零函数表同时在单腿取零，其 6 个窗均为零。原形状把“只读窗内”吸收到 `ImpulseWindow → ℚ` 的类型，把“存在非零值”放在结论的否面。`F≡0` 是真实可满足例。
2. `additive_determined_by_singles`：有 4 对可加且单腿相等的函数表；24 个检查无反例。真实范围可取 `F=G=窗长`，所以前提不要求函数只能取零。与第一条可以从同一个归纳导出。
3. `speed_sum_additive`：189,216 个相邻分割及比较方向实例，无反例。取 `wABC` 切在 `legA` 后，向上读 `6=5+1`。它只示范一种窗内可加读法，本身不陈述三项中恰有两项成立。

旁证 `impulseIn_single` 可支持单腿归零，已按机械项核过；原稿第 3 项的三条形状未改。函数域以同一合法三腿链的 6 个连续子窗为载体，筛出 4 个 `IsConcat` 切分。`F`、`G` 原型穷举二值表和适用前件，不把有限函数投影当作对任意函数的证明。

## 判例归因

`#eval` 给出 `11/10, 31/5, 1001/1000, 3001/500, 2, 2`。原断言单独重放时 `decide +kernel` 卡在结构相等的化简，增大递归深度也不改变该报错；但两个输入窗的相邻证据与修正后的原结构等式均直接通过内核。因此实质错误是预期正变差少算一次回吐，不是结构无效，也不需要更换判定方法。三腿速度 `[5, -ε, 1+ε]`，从零到首腿增 `5`，中途回吐不计正部，末段恢复贡献 `1+2ε`。取 `0<ε≤1/10`，合并的一腿值 `⟨2,2⟩` 与三腿之间的末态速度差至少 `9/10`、正变差差至少 `4`。

A、B、C、G 的原始分离性质和已知数值来自 [\[consult #2293\] Fable 5.2 审视「MACD背驰=形态学冲量」推论与动力学升级](t3-thread://v2/73699e82-066c-45c9-b9c4-d1d3e7c1c269/mcp:launch:51b4d633c01f2577d2b95ef82c39130cc09a07557ce60948d1efb0b885feaab7)。B 的同向腿速度 `3,1` 与 `1/2,4/5`，两种结构读法分别 `[-2,3/10]` 与 `[1,4/5]`；C 的单腿速度 5，后窗同向腿速度 `1/2,3/5`，两种读法为 `[0,1/10]` 与 `[5,3/5]`；G 同向腿 `3/2,3/2` 与 `3,3/10`，窗内端点差 `0,-27/10`，红柱判定相反。A 的窗内读数 `1,1/10`，带前驱 `5/2,13/5`。

## 主干重合

基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 的 `Chan/Proofs`、`ChanTest`、`Chan/Audit`、`ChanExplore`、`ChanDyn` 查到了 `ChanTest/Closeout2322Regressions.lean` 与 `ChanTest/Closeout2322Witnesses.lean` 两处相关引用，没有找到与原 49 条签名同题的通用定理。对直接同题的实例已用 `#check` 核实：

1. `ChanTest.Closeout2322Regressions.w6`，历时 4、端价 2 和 6、包络 0 到 10，速度 1；对应第 18 至 20 条的实例，不代替它们。
2. `ChanTest.Closeout2322Regressions.w7`，向下比较两单腿为 `⟨6,6⟩`、`⟨2,2⟩`；方向与从静止的同族实例，非新判例的整条重复。
3. `ChanTest.Closeout2322Regressions.w8`，向上速度 5、基速 2 时两种读法均得 3；对应第 33 条和正变差起算的实例。
4. `ChanTest.Closeout2322Regressions.w9`，`⟨2,8⟩`、`⟨4,9⟩`、`⟨4,4⟩`、`⟨5,73/8⟩`。和 `fromRest_two_readings_differ` 的第一分量是同一 `0→5→4→6` 路径；新判例第二分量用 `0→5` 单腿，且作为原六条的独立回归按任务书保留。主干其余分量不替代 A、B、C、G 的口径对照。

## 穷举边界与复跑

样本尾列长度 0 到 3，各有理值取 `{-1,0,1/2}`。通用线性系数取 `{-1,0,1}`，非负缩放另含 `1/2`；比较方向和读法各两种。合法窗长度 1 到 3，历时 1 或 2，段间同端时间或相隔一格。每段两端价独立取 `{-1,0,1/2}`、起笔方向独立于实际价差但相邻交替、端点证据严格绑定段端价；单腿计算检查紧包络和宽包络变体。前驱也枚举这两种历时、相邻方式和独立端价。窗数 47,988，分别 36、1296、46656；其中 12、720、32832 窗存在起笔与净价反向，0、864、41472 窗存在价不共端。价格线性子域使用 `{-1,1/2}` 的所有独立端价组合、1 到 3 段及混合系数，生成的结果价不重新截断。用绑定金源的 Lean 独立构造固定两段，四价各取三值，用 `decide +kernel` 核过另外 81 窗，逐窗确认 10 条真实定义的读数/拼接关系。脚本、日志均不需要外部构建依赖。

未改任何受锁声明。金源在隔离副本 `.lake/packages` 上 bind 并复挂为只读；只编译基线项目的导入闭包，从预编译依赖读取，未调用 Lake 编译 Mathlib、未跑七步闸门。

## 完整替换与新增签名

```lean
/-- 窗内确有非负峰值时，单峰正变差等于该段速度本身，不只是加零样本后的峰。 -/
theorem fromRest_positiveVariation_eq_peak_of_unimodal (side : Dir) (w : ImpulseWindow)
    (up down : List ℚ) (hsplit : speeds side w = up ++ down)
    (hup : ((0 : ℚ) :: up).IsChain (· ≤ ·))
    (hdown : (up.getLastD 0 :: down).IsChain (· ≥ ·))
    (peak : ImpulseLeg) (hmem : peak ∈ w.first :: w.rest)
    (hmax : ∀ l ∈ w.first :: w.rest, l.speedAlong side ≤ peak.speedAlong side)
    (hpeak : 0 ≤ peak.speedAlong side) :
    (impulseFromRest side w).positiveVariation = peak.speedAlong side := by sorry

/-! ## 七、固定组合型的端价线性与正变差分片 -/

/-- 结构方向及时间跨度固定；只有端价参与线性组合，包络不必相同。 -/
def LegPriceMix (a b : ℚ) (l l₁ l₂ : ImpulseLeg) : Prop :=
  l.seg.dir = l₁.seg.dir ∧ l.seg.dir = l₂.seg.dir ∧
  l.seg.source = l₁.seg.source ∧ l.seg.source = l₂.seg.source ∧
  l.prices.entry = a * l₁.prices.entry + b * l₂.prices.entry ∧
  l.prices.exit = a * l₁.prices.exit + b * l₂.prices.exit

/-- 同一段数，同位置的段分别满足 `LegPriceMix`。 -/
def WindowPriceMix (a b : ℚ) (w w₁ w₂ : ImpulseWindow) : Prop :=
  w.rest.length = w₁.rest.length ∧ w.rest.length = w₂.rest.length ∧
  ∀ t ∈ (w.first :: w.rest).zip ((w₁.first :: w₁.rest).zip (w₂.first :: w₂.rest)),
    LegPriceMix a b t.1 t.2.1 t.2.2

/-- 从基速出发，包含基速到首样本的增量。 -/
def speedIncrements (v : ℚ) (xs : List ℚ) : List ℚ :=
  List.zipWith (· - ·) xs (v :: xs)

theorem impulseZero_endpointDiff_linear (side : Dir) (a b v v₁ v₂ : ℚ)
    (w w₁ w₂ : ImpulseWindow) (hv : v = a * v₁ + b * v₂)
    (hmix : WindowPriceMix a b w w₁ w₂) :
    impulseZero .endpointDiff side v w =
      a * impulseZero .endpointDiff side v₁ w₁ + b * impulseZero .endpointDiff side v₂ w₂ := by sorry

theorem impulseIn_endpointDiff_linear (side : Dir) (a b : ℚ) (w w₁ w₂ : ImpulseWindow)
    (hmix : WindowPriceMix a b w w₁ w₂) :
    impulseIn .endpointDiff side w =
      a * impulseIn .endpointDiff side w₁ + b * impulseIn .endpointDiff side w₂ := by sorry

theorem impulsePre_endpointDiff_linear (side : Dir) (a b : ℚ) (w w₁ w₂ : ImpulseWindow)
    (p p₁ p₂ : ImpulseLeg) (hp : LegPriceMix a b p p₁ p₂)
    (adj : p.followedBy w.first) (adj₁ : p₁.followedBy w₁.first) (adj₂ : p₂.followedBy w₂.first)
    (hmix : WindowPriceMix a b w w₁ w₂) :
    impulsePre .endpointDiff side p w adj =
      a * impulsePre .endpointDiff side p₁ w₁ adj₁ + b * impulsePre .endpointDiff side p₂ w₂ adj₂ := by sorry

theorem impulseZero_posVar_linear_on_common_branch (side : Dir) (a b v v₁ v₂ : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w w₁ w₂ : ImpulseWindow)
    (hv : v = a * v₁ + b * v₂) (hmix : WindowPriceMix a b w w₁ w₂)
    (hbranch : ∀ t ∈ (speedIncrements v₁ (speeds side w₁)).zip
      (speedIncrements v₂ (speeds side w₂)),
      (0 ≤ t.1 ∧ 0 ≤ t.2) ∨ (t.1 ≤ 0 ∧ t.2 ≤ 0)) :
    impulseZero .posVar side v w =
      a * impulseZero .posVar side v₁ w₁ + b * impulseZero .posVar side v₂ w₂ := by sorry

```

## 统计和文件完整性

原 49 条共计 22,767,263 个合格实例，无反例；原始签名的 47 至 49 条另外检查 1,482,975、37,887、351 个速度投影，无反例。六种战术共 294 次；6 条至少一步通过，`rfl` 6 次、`aesop` 5 次，其余 0。均无前件不可满足或量词空洞。原稿 46 条保留、3 条替换、无直接删除，净新增 2 条，修订稿 51 条。判例 14 条均过 Lean 内核，`#print axioms` 只有 `propext`、`Classical.choice`、`Quot.sound`。

```text
00fccfff512941da60768828740af52119599bb7d3b71a9f15b734642127ee4b  Fm40bStmts.lean
940eb345ab56129298e9d8111934ff01dc4c5153e74dde76d4256a98e092367b  Fm40bWitnesses.lean
```

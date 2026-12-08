独立验收：PASS+NOTES
verifier: gemini-4-neon / high，Mac 独立进程，非作者，与作者不同家族
head_sha: da90b7972d1fbc3afe57d3c6d83231a4bf641dc4
base_sha: 452c9276cf6bd2e8c57f393d39af854d80b6da55
base_branch: main
patch_id: cd787665963141ff72e873905e18cd5e8430961d

1. 越界：PASS（注记：git diff --name-status 退出码 0，仅触及规定 4 个路径；ledger.jsonl 原有 176 行零删改且相对顺序不变，新增 42 行因 lab.py:45,451 强制按 name 字典序规范化而插入第 136 至 211 行之间，并非物理文件末尾）。
2. 构建、入库、自测：PASS（lake build --wfail ChanLab ChanLabTools 退出码 0，1926 jobs；lab.py admit --check 退出码 0 输出 LAB GREEN OK 218；lab.py selftest 退出码 0 末行 LAB SELFTEST GREEN 45/45；全程只读复用独占副本，未重编 Mathlib）。
3. 公理与禁用写法：PASS（3 个新文件扫描 sorry/native_decide/partial/unsafe/implemented_by/extern/axiom 零命中，grep 退出码 1；台账新增 42 条全部经 #print axioms 复核并由脚本断言退出码 0，仅依赖 propext、Classical.choice、Quot.sound 子集）。
4. 前提真伪与可满足性：PASS（主线 formal_math/ 与 Evaluator.lean 零改动；经 set_option pp.all true in #check 核实一般定理均引用主线与已合入原物；PrefixCases.lean 三条规则实例无额外前提且主线定理实例化满足全部前提组合）。
5. 陈述与正文一致性：PASS（10 条核心定理逐条核对均推出正文 Summary 主张：confirmedCuts_stable 对任意层 m 成立且结论落于延长后 base'，confirmedRow_mono 两边为短序列 xs 与长序列 ys；反面见证经独立 #eval 实测退出码 0，短 6 段 walkRow=[4]、confirmedRow=[]、canonicalCuts=[[0, 4]]，长 7 段 walkRow=[7]、canonicalCuts=[[0, 7]]，且 isPrefix=true）。
6. 定义名实相符与非空洞：PASS（独立编写 Lean 参照实现 refConfirmedRow 直接调用主线 winners 与 r.confirmed，不调用 confirmedWalk/confirmedRow，在 zigzag 4 至 7 段全部 30,868 个稠密序型、三条规则第 0 层共 92,604 次逐对象比对中 mismatches=0，退出码 0；九段规则 4 至 7 段 confirmedRow 非空序型数为 2,388，非空洞）。

### 观察

- **PR 远端头推进说明**：本验收严格针对冻结对 452c9276cf6bd2e8c57f393d39af854d80b6da55..da90b7972d1fbc3afe57d3c6d83231a4bf641dc4（patch_id 为 cd787665963141ff72e873905e18cd5e8430961d）。验收收尾前复查 PR #2681 元数据时，远端头已推进至 fdb3cdfc7a699a10103bf3c71ea8fee320b126ca（baseRefOid 变为 931fe91b72cac43d9a13d4e26d650a731cd3fc2f），上述结论仅绑定冻结对。
- **7 段九段规则 2,388 与 2,388 的关系**：独立重算 7 段（26,586 序型）得 walkRow 切点总数 9,212、confirmedRow 已确认切点总数 2,388（25.92%，maxConfLen=1）、去末段改写序型数 2,388（8.98%），与正文完全吻合。交叉计数为 both=2388、confOnly=0、rwOnly=0，二者在 7 段上严格一一对应（集合完全重合，对称差 0）。原因在于 7 段达不到九段封顶（seed + 9 >= 9），产生已确认切点的唯一路径是途径二（earlyTimingPullback）的最小成块长度 3 + 1 + 3 = 7，恰好在第 7 段刚凑齐后枢并触发评分 2 升级时，既覆盖了前 6 段评分 0 的普通脱核切点，又产出已确认切点 [7]；反之第 7 段唯一能改写前 6 段切点的机制也只能是途径二升级。该严格重合属于长度 7 的最小边界效应，到 8 段即不再一一对应。
- **改写发生在短序列已确认行为空的情形**：在 4 至 7 段上完全复现（全部 12 格 rwShortConfNonEmpty=0）。在 7 段以内这也是必然现象，因为九段规则在 4 至 6 段上 confirmedRow 恒为空（非空序型数均为 0），另两条规则 4 至 7 段无改写。
- **缠论语义下九段规则已确认判据的合理性与改进空间**：作为「不会被延拓改写」的安全充分条件，现行判据（首个升级，或单段脱核档无更早升级的九段封顶块）是合理的，符合缠论第 20 课「未确立新生或扩展前处于待定中阴态」的含义。但它对在线计算偏保守：未满九段的普通脱核块永远不被确认，哪怕后续已走出波动区间彻底分离的新生中枢且后枢已停延。实测 17 段严格交替上升趋势 [4,0,3,2,8,7,15,11,13,12,20,18,25,21,23,22,30,28]（三座波动分离中枢）在 carryNineRule 下 walkRow=[4, 14] 而 confirmedRow=[]，第一块永不确认导致整行确认被堵死。更自然的缠论已确认条件可增加「中枢新生确立」分支：普通脱核块离开后，若首个后继中枢已成核、与前枢波动区间彻底分离且自身已停延（脱核或满 9 段）且此前无升级，则确认前块；代价是判据需向右多看至后枢停延，不如现行定义局部紧凑。
- **其余细节**：ledger.jsonl 42 条新行按 name 字典序插入是 lab.py 强制约束，与 PR 正文「追加在末尾」的措辞略有出入但不改变原有 176 行任何字节；noCapRule 实例限定在宇宙 0（P : Type），与主线 nocap_interfaceLaws 一致。

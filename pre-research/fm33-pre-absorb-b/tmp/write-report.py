from pathlib import Path
import re, subprocess
r=Path.cwd()
def read(p): return (r/p).read_text().rstrip()
def block(s,lang='lean'): return '\n```'+lang+'\n'+s.strip()+'\n```\n'
def src(name): return read('NEW4/'+name+'.lean')
def sigs(s):
 for m in re.finditer(r'^theorem (\w+)\b',s,re.M):
  tail=s[m.start():]
  yield m[1],re.split(r' := by\b| :=\n',tail,maxsplit=1)[0]
report='''# FM-33 前置预研：M4b 收缩确认笔

五组真实 K 线求值均符合预期；B1、B2、B4 及昨晚两条边界见证已证，延拓稳定已证到「短输入的每次无缺口确认在收缩首笔后下标不超过 3」，从全局无并列推出该条件的 B3 仍未证，有并列的 B3′ 也未定。

## 五组实际划分

四元组为 **原起点顶点、原终点顶点、当前分界后笔列的零基确认下标、约化段笔数**。所以 `some 4` 是看完分界后第 **5** 根笔，不是看完 4 根。每组由有理数顶点插值生成真实点 K 线，经 `klineNormalize ⟨.up⟩` 与 `parsePens oldPenRule` 得到 11 根笔。下列 `exact=true` 逐笔核对方向与两端价格。五组顶点按顺序为：
'''
report+=block('\n'.join(re.findall(r'\("(.+?)",\[(.*?)\]\)',src('ChanTest/AbsorbEval'))[i][0]+'：'+x for i,(_,x) in enumerate(re.findall(r'\("(.+?)",\[(.*?)\]\)',src('ChanTest/AbsorbEval')))),'text')
report+=block(read('eval.log'),'text')
report+='''下图是唯一改变划分的一组：新段四根约化笔连成 3、6、7、10、11，开放段取前三笔。从原笔列回查完整起止分型（不是按相等价格猜顶点），得到：
'''
report+=block(read('lower-raw.log'),'text')
report+='''顶点 8 在原子路径 7→8→9→10 内；合成笔 7→10 隐去了它。因此「端点不是段内极值」说的是**原走势所经的价格**，不是说约化的三个笔区间仍能看到 9。B4 的第二段为开放段，这个见证并未断言已确认段也有该性质。

## 实现与定义

`winner 0 0` 原样复用 M4a：用真实 `breakPure` 在所有前缀里取最早确认，同刻取最短合格块。第一种情况沿用当刻 `w.cut` 的首笔处方；第二种情况 `atTime` 给出的处方是原首笔、净删 0，且不调用确认笔扫描。`reduceB` 的输入是**赢家已配对的处方、模式、时钟**，尾列 `xs` 不含分界首笔。首笔处方净删 `e` 后，确认笔在新序列的下标为 `k-e`，对它调用 `edit`。

第二次收缩比较闭区间的**单向包含**，每并一次就收紧区间再看下一根。每次用原 `splice?` 保留完整起分型和最后的止 pivot，按照 `Pen.linked` 重接止分型的 `previous`。共端链上的同向跨接必成功（`bridge`）；函数对无法构造跨接的非链输入停止。首笔处方仍遵守 M4a 的并列约定，而新增确认笔的包含比较允许等端。此处没有重跑合成笔的 `ValidPenPair` 认证。

每层 `pos` 是当前顶点到原输入顶点的映射，`shift` 在越过首笔、越过确认笔时分别计入各自净删量。这样，即使后来某段只跨过其中一个合并区间，也能回到正确的原终点。原始 K 线位置、约化段笔数和原笔顶点号是三种不同单位。

**模型定义原文**（`NEW4/ChanExplore/AbsorbB.lean`）：
'''
report+=block(src('ChanExplore/AbsorbB'))
report+='''## 定理状态与接续

| 项 | 状态 | 已验证的边界 |
|---|---|---|
| B1 | 已证 | 在 A2 的首笔前提下，第二次编辑任何下标都保留共端链、当前方向的 geometry 和首方向；不要求另加确认笔处的无并列。 |
| B2 | 已证 | 从确认笔的 singleton 栈出发，把实际并入范围内的各反向笔依次送入受检 `pushFeature d`，得到 singleton，且区间与合成确认笔相等。不比较 FeatureElem 的来源跨度。 |
| B3 无并列 | **未证** | `observed_anchor`、L1、L2、`stable_of_anchored`、`nodup_reduceB` 已证。缺原始输入假设到逐层 `anchored` 的桥，不把带证书定理算作 B3。 |
| B3′ 允许并列 | **未证，也未否定** | 有内核反例的是 L1 的无条件版本，并非 B3′。没有对 30,000 条样本复跑。 |
| B4 | 已证 | 整数同价路径上以内核归约认证端点、段内价格和两个短前缀；另用真实有理数 K 线复核相同坐标与价格。 |

**B3 已闭合的推理。** `edit_append` 对任意延拓后缀证明：要么新约化列严格等于旧约化列拼上该后缀、净删量不变，要么旧约化列至多 `j+2` 根。故 j=2 时至多 4 根（L1），甚至 j=3 时也至多 5 根。后一种情形按 L2 没有已确认行。前一种情形两侧的原顶点映射一致，归纳比较下一层。由此 `stable_of_anchored` 比较**完整已确认 Row 列**，不是只比较段数或终点。其前提仅检查旧输入一路走过的赢家，不引用未来输出。对满足该前提的带并列输入也有效。

**无并列从哪里进。** `observed_anchor` 已将真实 noGap 观察器与闭式接上：前一笔仍无命中、末笔转为命中，加上链、几何、noTie，则 `k = c.extra+2`。还须从 `winner = some w` 提取那一段、那一个最早前缀与上一时刻的观察器未命中。建议用 `List.findSome?_eq_some_iff` 展开两层选择；若同一候选前一时刻已有命中，则须说明入口和 chunk 不变、`segmentOfPens` 与 `cutAt` 当时亦成功，从而较早 `atTime` 不可能是 none。恰好 3 根 after 的入口单列处理：上一时刻只有首笔和一根同段向笔，可以用 `short_impossible`。还需把这份证据从确认前缀运到冻结处方配合的完整后缀，并递归传递双向几何与 links。无并列可用所有笔起价无重复（所有顶点价两两不同是更强条件）；`nodup_reduceB` 已证明这种起价条件经实际收缩保持。草稿只定义目标命题，无占位证明。
'''
report+=block(read('drafts/B3Targets.lean'))
report+='''**并列阻断的是哪一步。** 实测输入 `11,3,6,2,10,2,9,2,8,3,11,4,10` 在第 11 根原笔与第 12 根原笔两个前缀，约化后反从 8 根缩到 7 根，旧列不是新列前缀（`tied_L1_fails`）。下一步应分析较长旧列中哪些段已经确认、这些确认是否真的使用了会被重写的末端，不能再以「旧列很短」作为归纳理由。本次没有得到已确认 Row 改写的实例。

**昨晚两条边界。** `inspect` 的六项依次是实际 noGap 观察器、原分型闭式下标、约化主线下标、共端、反向几何、无并列。两次都是内核 `decide`。
- `[2,1,2,0]`：有共端、有几何，但有并列。原分型无命中，约化主线命中 2；失败的是去掉 noTie 的 **A1 逆向**。
- `[4,2,1,3]`：有共端、无并列，但无几何。两闭式都未命中，实际观察器却返回 noGap；失败的是 **T2 的观察器—闭式对应**，不是 A1 的闭式对应。`short_impossible` 排除 after 总长至多两笔的更短链。
'''
report+='\n## 证书、见证的定义原文\n'
for fname in ['ChanExplore/AbsorbBStable','ChanTest/AbsorbBoundary','ChanTest/AbsorbBWitness']:
 defs=re.findall(r'^def \w+.*?(?=\n\s*\n|\ntheorem |\nend )',src(fname),re.M|re.S)
 for d in defs: report+=block(d)
report+='\n## 全部新定理：陈述原文\n\n下面 33 条均已证；未证的 B3 / B3′ 单列于上面的目标草稿。\n'
for fname in ['ChanExplore/AbsorbBProof','ChanExplore/AbsorbBStable','ChanTest/AbsorbBoundary','ChanTest/AbsorbBWitness']:
 report+='\n### '+fname+'.lean\n'
 for _,s in sigs(src(fname)): report+=block(s)
report+='''\n## 构建、检查与范围

从 `fm33-pre-absorb/NEW4` 在本卷 `cp -cR` 克隆；packages 是共用只读链接，本目录有独立 build。开工 `df -h /Volumes/AgentStorage` 可用 16 GiB；交付树 `du -sh` 约 68 MiB（不跟随依赖链接）。运行包装器禁止向 FM 路径中本目录以外的位置写入。未操作分支、远端、PR 或票。

在本目录运行下列命令：

| 命令 | 实际结果 |
|---|---|
| `./run lake build` | 退出 0；3680 jobs，含缓存，详见 `build.log`。 |
| `./run lake build --wfail` | 退出 1；详见 `build-wfail.log`。三处底本警告：ByTime.lean 导入为 module 系统设计的 Mathlib.Data.List.Infix；AbsorbEval.lean 同类提示（Mathlib.Algebra.Order.Ring.Rat）；Position.lean:70:18 未使用的 simp 参数。失败目标含前两项的 irArts。新增文件无警告。 |
| `./run lake env lean ChanTest/AbsorbBEval.lean` | 五组实际输出见 `eval.log`。 |
| `./run lake env lean ../drafts/LowerRaw.lean` | 原分型回查、三个前缀与第二段实际止价见 `lower-raw.log`。 |
| `./run lake env lean ../drafts/CheckAxioms.lean` | 退出 0，33 条逐条 `#print axioms` 结果在 `AXIOMS.log`；全部是 propext、Classical.choice、Quot.sound 的子集。新模型与证明无 partial def、sorry、自定义公理、native_decide。 |
| `./run lake env lean ../drafts/B3Targets.lean` | 退出 0；只检查两个目标命题的类型，不建立两条定理。 |

在 `/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4` 与本次 NEW4 各自对整个 `Chan/Defs` 按相对路径排序、逐文件取 SHA-256；清单均为 27 项，`cmp Defs.original.sha256 Defs.copy.sha256` 退出 0，目录差异比较也无输出。未重做起草人的随机样本统计。
'''
report+='\n收尾开始（\x60date -u\x60）：'+read('wrap-start.utc')+'。报告写入（\x60date -u\x60）：'+subprocess.check_output(['date','-u'],text=True).strip()+'。\n'
(r/'REPORT.md').write_text(report)

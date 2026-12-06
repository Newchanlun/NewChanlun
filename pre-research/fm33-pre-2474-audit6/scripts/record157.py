from pathlib import Path as P
from report import done
from statements import sigs
import re
a=P('logs/axioms.log').read_text().splitlines(); counts=[x.split() for x in a if x.startswith('合计')];assert sum(int(x[2]) for x in counts)==876
priv=sum(len(x.split())>1 and x.split()[1].startswith('_private.') for x in a)
done(1,'支持但须加限定','六个新增证明模块干净；独立枚举草稿有 partial。',f"""以只读主检出 Git 对象 0e3f7ebcc228008d3c5a83478e91869aad74fb2b 为基准，scripts/checkfiles.py 按路径读取 git archive 文件内容逐字节比较：基线两个目录合计 956/956，研究目录内同名主干文件 67/67 一致（logs/base-files.log）。检出缓存的 origin/main 与开工时远端 refs/heads/main 都是 10a716ed31bc2134305d66f6c89575d5a1a89ca7；限定 formal_math 的 Git 差异为空，故此更新不改变研究基线或补丁。
    
由空 .lake/build 起步，复制研究源码，包依赖只链接只读 packages，Lean 4.36.0、autoImplicit=false、warningAsError=true；用 scripts/env.sh 在受限进程构建 ChanTest.Step6Verify 及全部传递依赖，六个目标模块全部编过，见 logs/rebuild.log、logs/rebuild.exit。没有编译 Mathlib 源文件。scripts/Scan.lean 不按声明名前缀筛选，而按环境登记的所属模块逐个取 thmInfo，调用 collectAxioms。依次 {', '.join(x[2] for x in counts)} 条，合计 876；按 _private. 前缀 {priv} 条，其余含自动生成项。逐条公理名在 logs/axioms.log，均在 propext、Classical.choice、Quot.sound 内。
    
六个模块、补丁整文件及 Patched26 的九个禁用词全无匹配。不能把这个结论扩大到整个实验草稿：Step6EnumFull.lean:100,307、Step6Random.lean:101 使用 partial，均是实验分类或枚举程序，不是所证定理和补丁的依赖。受信门自动生成的 _unsafe_rec 等名称也不等于作者在源码声明 unsafe。""")
data=[list(map(int,l.split())) for l in P('logs/enum.log').read_text().splitlines() if re.match(r'^[1-9] \d+ \d+ \d+ \d+$',l)]
total=[sum(row[i] for row in data) for i in range(1,5)];den,lm,ls,sm=total
print(total)
done(5,'支持但须加限定','第 12 项有两种已证幸存者，主干兼容性不是原文裁决。',sigs('step_confirm_strength observeTieBase_noGap_eq_main_of_allTies observeTieBase_noGap_eq_observeTieL_of_noTieInGap')+f"""

第一条比较单步布尔确认，含 L 的不变式；后两条是无缺口观察器，从指定初栈、两个锁存为 false 开始，在共端、反向首笔及该方向几何下成立。AllRevStartAtTip 与 NoTieInGap 是各自的充分条件，不是三种完整轨迹的全局强弱链。“间隙”按谓词是破 L 但不破 base，**可含 base 本身**，不是报告 §2.2 所称两端均开的区间。

独立实现 scripts/model.cpp.txt，读数 logs/enum.log。上行 [0,1,0,2,0,2,1,2,0]，并列笔落至 0，等于原 base 而低于收窄后的 1。主干与 SegLand 均只有 0→7 O；SegMin 给 0→3 N、3→8 O，与重新内核编译的 witness_A_gap8 同。全量整数价位 0 至 5，两方向，严格锯齿相邻不等，1 至 9 笔，每张顶点表一次，起点 0，比较含开放尾段的 (起,止,终类) 列：SegLand ≠ 主干 {lm:,}/{den:,}，SegLand ≠ SegMin {ls:,}/{den:,}，SegMin ≠ 主干 {sm:,}/{den:,}。分长度的全部分子分母见 R7。

SegMin 的 segMin_rawValidAll、segMin_stable_append、segMin_deterministic、segMin_wellformed 和 score_r2_segMin 见前一步源码及第五步独审 R4、R5；其 26 格同样满分。071:32 说“先破了第一笔的结束位置”，未在经过同侧并笔后、起价又与假设顶点并列的这组输入上对 base 和 L 作区分。兼容旧门给 V12b 一个工程理由，不能淘汰 V12a。在所定判法下二者并列，应保留参数与已证的一致域。""")
t='|笔数|顶点表数|Land ≠ 主干|Land ≠ Min|Min ≠ 主干|\n|--:|--:|--:|--:|--:|\n'+''.join('|'+'|'.join(f'{v:,}' for v in row)+'|\n' for row in data)
done(7,'支持但须加限定','1 至 9 笔 29,264 处差异全部可归类；一致域为充分条件。',f"""独立模型用原始顶点索引保存工作列，每次定向到上行后重新求同侧闭包含栈、观察时钟与胜者，再把保留的顶点送到下一段。枚举每个合法后继，不用作者的计数或分类代码。比较对象与 R5 相同。对每个分歧逐一关掉扫描改动、同笔优先、时钟、首笔并入、确认笔并入，并另切严格边界；以实际输出是否改变判原因。这个短域所有差异都由单项消融辨清，无须给多因设优先级。代码 scripts/model.cpp.txt，logs/enum.log。

{t}
总数 {den:,}，分歧 {lm:,}。单因 F_scan 15,448、F_absorb 0、C_strict 4,554、C_bndEq 9,212、S 50、T 0、多因 0、未归类 0；四个非零数之和为 29,264。等端导致的 9,212 计作边界选择，不计为正文强制。作者的全域 11 笔与随机长链表有另一个分母；本表不是对其全部逐数背书。定理比较的是更强的整张 Segment 列表，不是计数所比的三元组；AgreePathLand 沿执行路径，GlobalAgreeLand 要求全局后缀满足条件，均为充分条件，不能倒推相等时必未触发某因。

"""+sigs('segLandTrace_eq_main_of_agreePath segLandTrace_eq_main_of_globalAgree'))

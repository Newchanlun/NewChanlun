from report import done
from statements import sigs
from pathlib import Path as P
done(3,'支持但须加限定','一般定理成立；真实取笔还缺双向几何的通用证明。',sigs('segLand_rawValidAll segLand_stable_append segLand_deterministic segLand_wellformed')+"""

P : Type u，任意 u，实例为 LinearOrder P。RawValidAll 量化工作摘要的每一行，其原笔切片能由 segmentOfPens 重建，不排除开放尾段。良构还包括工作段与原切片的长度、奇偶、界内、原坐标连续、相邻方向相异、首行起点及非末行已确认。这两个陈述同时要求 H（相邻交接的是同一分型对象）、G（两方向 geometry）与合法起点。稳定锁已确认行的前缀，H、G 要求于**追加后的整链**；工作行版不要求起点界，Segment 版 patched_main_confirmed_stable 另需旧链起点合法。确定性是足够燃料时同一工作输入与规范轨迹相等，只要求剩余长度 ≤ fuel，不要 H 或 G。它们不是四个前提完全相同的命题，也不是给原 K 线追加后重新取笔的稳定性。

真实入口在 Chan/Defs/Base/Instance.lean:54 至 57，segmentBase 将 klineNormalize 的结果交 parsePens，再把笔表和调用方指定的 start 交 parseSegments。默认 start=0 总合法，显式 start 没有界证书。Pen.lean:279 至 284 将 penPivots 的非空结果交 connectPivots。第二步的研究模块 fm33-pre-2474-stability/NEW4/ChanExplore/ComboStable.lean:912 的 connectPivots_chain 对任意分型列表无条件成立。借它直接分类 parsePens 的两种结果，独审 scripts/Premises.lean 已实编，见 logs/premises.exit。共端可得，不能报作主干自带定理。

该研究模块 :930 的 connectPivots_geometry 却要求分型列已是 ValidPenPair r bars 链；Closed.lean:50 的 connected_valid_forward 亦取这个前提。主干 Pen 类型的间距和异类证书不是价格方向证书。逐查主干内容模块及此前各步对 penPivots、parsePens、ValidPenPair、geometry 的声明与调用，未找到 penPivots 输出总满足该关系，亦未找到直接给任意 parsePens 输出双向几何的定理。检索记录 logs/{pipeline-search,pivot-grep}.log。缺的是这个一般桥，并非观察到真实管线违反几何；给本次固定链则能逐笔验：scripts/Premises.lean 在 79 上图以旧笔规则解析，验证 H、G、start=0，并与 R4 的两段确认、一段开放配合排除空真。因此不能声称 segmentBase 在任意 K 线输入已继承四性质；燃料确定性不受该缺口影响。""")
root=P('/Users/silencehan/Projects/NewChanlun/docs/chanlun/text/blog')
quotes=[
(62,28,'也就是一K线的高低点全在另一K线的范围里','一般 K 线范围包含，支持按闭区间理解。'),
(65,18,'用[di,gi]记号第i根K线的最低和最高构成的区间','闭区间记法。摘引在行内娇注之前。'),
(65,26,'同样道理，gn>=gn-1与dn<=dn-1不可能同时成立。','上文假设是相邻两根不包含；在这一假设下排除两个非严格比较同时成立，故反向说明只要有一端等而另一端在内，就是包含。此处不靠末尾括注；:24 的“应去掉等于号”是行内注，不当正文。'),
(67,20,'关于特征序列，把每一元素看成是一K线，那么，如同一般K线图中找分型的方法，也存在所谓的包含关系，也可以对此进行非包含处理。','把 K 线处理引向特征列；不引末尾娇注。'),
(71,42,'但假设的转折点后的顶分型的元素，是可以应用包含关系的。','约束适用对象和分界，不重定边界。'),
(77,34,'如果没有包含关系，3个K线就可以决定一个分型','是分型前处理；:54 的相等可保留说的是同性质分型，不是区间包含。'),
(78,54,'对于第二种情况的第二特征序列的分型判断，必须严格按照包含关系的处理来','“严格按照”说的是必须遵守规则，不是两端改用严格不等。'),
(79,60,'34、56、78，其中前两者可以进行包含关系处理，因此可以合并为36','说明具体并首动作。'),
(79,64,'下图，由于9-10是78的包含关系，所以可以认为线段二延伸到了10','说明具体并确认笔效果；此格在两个端点均严格在内时即成立。')]
q=''
for n,k,txt,detail in quotes:
 ls=(root/f'{n:03}-第{n}课.md').read_text().splitlines();end=next(i for i,l in enumerate(ls,1) if '↑正文' in l)
 assert k<end and txt in ls[k-1] and not ls[k-1].startswith(('（注','(注','（娇','(娇'))
 q+=f'* {n:03}:{k}（正文界 {end}）：“{txt}”。{detail}\n'
done(6,'支持但须加限定','只排除了裸递归；一般包含有闭边界依据，严格 SegLand 尚缺通证。',"""两种单次版本在 score_r2_segLand 与 score_r2_segLandStrict 都是 4/4、5/5、17/17。递归版同样 26/26，却在 15 笔反例失败。独立折线模型 scripts/model.cpp.txt 实算 [4,3,4,1,5,2,4,1,5,3,8,7,8,3,4,1]，裸递归给 0→3 N、3→8 N、8→15 O。末段原前三笔区间是 [3,5]、[3,8]、[7,8]，最大下界 7 > 最小上界 5，虽在工作列成段，原切片不能成段。单次闭版给 0→3 N、3→12 N、12→15 O；与本轮重编的 witness_B_sweepBad15 相合。剔除对象是这里的 reduceB 递归，不是所有多次并入；若对第二次及以后的原切片复验、失败时保留原可行决定，就已是另一算法，不能以本例判死，也没有据此证明其余性质。

闭版与双端严格版在我穷举的 1,002,748 条链上都无原切片坏行、已确认三元组无追加一步回写（scripts/bounds.py、logs/bounds.log）；作者的 1 至 11 笔和长链抽样日志也未报这两版反例。第五步独审 R10 在 **SegMin 底** 对严格版重建四证明，本步 SegLand 底的严格版只给特定一致域定理，九笔共享底端见证已经证明域外并非恒等。有限实测与条件等价不能把四证明跨底移植。故闭版已达一般证明门；严格版是未被实测淘汰的备选，不是该底上已证并列者。也不能以缺证本身推断为假。

从博文正本逐行取证，包含候选行与正文界留在 evidence/blog-lines.md。下列均在界前，不是行首注，摘录不含行内编者注。

"""+q+"""
所以，若问题是 K 线和标准特征列的**区间包含**，正文支持闭，而不支持双端严格；若问题是 SegLand 的**确认笔编辑**是否必须在共端并列时执行，079:64 未给区分两种编辑的判例。前者给闭版正当理由，不能省掉从特征元素处理到改变笔表的这一步推论。

在主干，路径是 Chan/Defs/Order/Bar.lean:18 至 19（不是报告所写 Base/Bar.lean）→ Chan/Defs/Base/Kline.lean:33 至 36（“端点相等也算”，引 062:28）→ Segment.pushFeature 的双向 hasInclusion。editConfirmOnce 只查前者含后者，是同一基本关系的单向使用。HISTORY.md:7 与 formalization.yaml 的 B-3:180 至 184、207 将 K 线包含的非严格口径写入台账。其所列 075:105 是问题；答句在 075:107：“只要有一端相同，那必然是包含，两端相同那更是了，所以如果不是包含关系的，都必然不需要考虑相等关系。”在该课正文界 :54 后，仅为二级旁证。""")

from pathlib import Path
import json
sha="916353180ee9fe04fc55eadd01e1ed82776edb21"
docroot="https://github.com/Newchanlun/NewChanlun/blob/"+sha+"/formal_math/Chan/Proofs/"
out=[]
def cite(f,a,b,new,why):
    src=(Path("source")/(f+".lean")).read_text().splitlines()[a-1:b]
    old="\n".join(line.removeprefix("/-- ").removesuffix(" -/") for line in src)
    out.extend([f"**[{f}.lean:{a} 至 {b}]({docroot}{f}.lean#L{a}-L{b})**" if a!=b else f"**[{f}.lean:{a}]({docroot}{f}.lean#L{a})**",
                "","原句："+old,"","替换："+new,"","依据："+why,""])
cite("OrderIntervals",9,11,"本模块在线性序价格载体上证明区间包含与严格升降、\u0060Bar\u0060 与 \u0060NonemptyInterval\u0060 互转、两个区间的重叠与缺口、区间表的公共交和非空区间表的包络、相对位置及单调预处理映射的性质，并定义标签交换函数 \u0060relPosSwap\u0060。",
     "第 123 至 133 行的缺口命题取两个区间；第 217 至 336 行关于区间表的命题判公共交及包络。基线的 \u0060gapUp\u0060、\u0060gapDown\u0060 均为二元谓词。")
cite("CutChainBasics",8,10,"本模块定义单行块列表 \u0060blocksOf\u0060、跨行块列表 \u0060allBlocks\u0060 与相邻行三倍覆盖谓词 \u0060ThreeFold\u0060，证明单行块数与端点界、跨行层状性和 \u0060MultiAddress\u0060 的索引性质。相邻行三倍覆盖给出相邻行块数界；若首行每块另至少跨三个原始段，则有逐层块数界；若所考察行还有块，则有深度界。",
     "\u0060n = 1\u0060、唯一切点行为 \u0060[0,1]\u0060 时，相邻行条件真、该行有一块，但数量界成为 \u00601 ≤ 0\u0060，深度界成为 \u00603 ≤ 1\u0060。第 649、660 行的首行条件不能省。")
cite("CutChainBasics",29,29,"按 \u0060cuts.rows\u0060 的顺序，后一行（上一级）的每个块，至少包含前一行（下一级）的三个块。",
     "第 31 至 32 行对 \u0060p.2\u0060 的块逐个量化，在 \u0060p.1\u0060 中计数。依序取 \u0060[0,1,2,3]\u0060、\u0060[0,3]\u0060，后一行的一块包含前一行的三块，反向不成立。")
cite("HistoryBasics",213,213,"对任意 \u0060n\u0060，可取长度为 \u0060n\u0060 的历史和地址表 \u0060List.range n\u0060。每个旧地址原读数为 \u0060n\u0060，追加一个 \u0060()\u0060 后变为 \u0060n + 1\u0060，恰好改写 \u0060n\u0060 个地址。",
     "第 214 至 218 行固定追加一项，随 \u0060n\u0060 改变的是历史和地址表。固定地址表时，第 182 行的定理给出上界 \u0060addresses.length\u0060；读数函数在 \u0060k ≥ x.length\u0060 时返回 \u0060none\u0060。")
cite("SymmetryBasics",447,448,"固定 \u0060n\u0060。若对原域中每张长度为 \u0060n\u0060 的表 \u0060xs\u0060 和小格上每张同端点序型的表 \u0060ys\u0060，都有 \u0060Φ xs ↔ φ ys\u0060，且 \u0060φ\u0060 对 \u0060Fin (2 * n + 1)\u0060 上每张长度为 \u0060n\u0060 的表都成立，则 \u0060Φ\u0060 对原域中每张长度为 \u0060n\u0060 的表都成立。",
     "第 451 行的 \u0060hΦ\u0060 只约束 \u0060xs.length = n\u0060 的输入。取 \u0060n = 0\u0060、\u0060Φ xs := xs.length = 0\u0060、\u0060φ _ := True\u0060，签名前提成立，但在同一张单项表上两者真假不同。")
body=json.loads(Path("pr.json").read_text())["body"].splitlines()
out.extend(["**PR 正文第 19 行，陈述的来源**","","原句："+body[18],"",
            "替换：主控（Claude Fable 5.2）先起草 125 条陈述。非作者（\u0060gpt-6.2-astra\u0060）做反例核验与小模型设计评审后，主控按冻结评论修订草稿，并补入核验者给出的 5 个区间见证和评审补出的 3 条小模型陈述。冻结的 133 条见孤立分支 \u0060pack/w3-stmts\u0060 的提交 \u0060907fe04797fb00ff48ff659ed9ff2a50e3008b4b\u0060，目录 \u0060pack/w3-stmts/\u0060：","",
            "依据：四份立项草稿分别有 51、27、29、18 条。[#2590 冻结评论](https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7483658084)记载 5 个见证由核验者给出；[#2592 冻结评论](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7483955044)另外补入 \u0060common_bar_model\u0060、\u0060bar_natural_invariant\u0060、\u0060nonnatural_witness\u0060，并注明连带放宽的宇宙层没有逐条另验。","",
            "**PR 正文第 37 行，联动更正作者归属**","","原句："+body[36].split("。")[0]+"。","",
            "替换：主控起草立项陈述、整理评审补项并冻结清单，没有编写本 PR 的入库证明。","",
            "依据：五个补充见证和三条小模型补项不能一并归为主控原创；第 32 行对五份移植证明的说明与 [#2592 结果评论](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7484654240)一致。"])
Path("edits.md").write_text("\n".join(out)+"\n")


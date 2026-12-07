from pathlib import Path
import re
O=Path("../fm-pre-w3-sm3-review/formal_math")
s=(O/"ChanTest/RhythmTimelineWitnesses.lean").read_text().split("end ChanTest.RhythmTimelineWitnesses")[0]
q=(O/"Short.lean").read_text()
for n in (17,29):
 a=q.split("namespace W"+str(n)+"\n")[1].split("theorem split")[0]
 for key,line in [('xs','该持证路径的价格段。'),('zs','由指定覆盖窗读出的中枢。'),('block','用该块的两座中枢及其覆盖证明构造完成块。'),('rule','只核准下列完成块的秩零规则。'),('path','深度为零，端点及中枢均有证书的分解。')]:
  a=a.replace("def "+key+" ", "/-- "+line+" -/\ndef "+key+" ")
 s+="namespace W"+str(n)+"\n"+a+"end W"+str(n)+"\n"
s+=Path('WitnessTail.txt').read_text()
Path('formal_math/ChanTest/RhythmTimelineWitnesses.lean').write_text(s)


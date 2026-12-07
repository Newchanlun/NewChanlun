from pathlib import Path
import json
p=Path(__file__).parent/'findings.json'
a=json.loads(p.read_text())
a=[x for x in a if x[0]!='RhythmWitnesses' and (x[0],x[1])!=('body',29)]
a[0][4]='第 263 至 268 行只比较 max/min。Lean 验过折线 4→6→1→3：下端点的最大值为 4，上端点的最小值为 3，公共交为空。'
p.write_text(json.dumps(a,ensure_ascii=False,indent=1)+'\n')

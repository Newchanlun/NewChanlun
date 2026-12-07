import re,ast
from pathlib import Path
s=Path("sweep.log").read_text()
for col in ["live","bad","witnesses","layers","decs","positive","posBuy","posSell","fail","complete","posJudge","negJudge","edges"]:
    values=[ast.literal_eval(v.lstrip("#")) for v in re.findall(rf"\b{col} := (\#\[[^\]]*\]|\d+)",s)]
    assert len(values)==5,(col,values)
    print(col, list(map(sum,zip(*values))) if isinstance(values[0],list) else sum(values))

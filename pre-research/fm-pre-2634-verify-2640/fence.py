"""按相等价位的层拆解围栏偏序；不枚举价位串或调用受审代码。"""
from functools import lru_cache
import json
from pathlib import Path
def one_orientation(n):
    # 偶数下标为谷，奇数下标为峰。pre[i] 存 i 下方的直接邻居。
    pre=[0]*(n+1)
    for i in range(n):
        low,high=(i,i+1) if i%2==0 else (i+1,i)
        pre[high]|=1<<low
    full=(1<<(n+1))-1
    @lru_cache(None)
    def ways(done):
        if done==full: return 1
        available=sum(1<<i for i in range(n+1)
                      if not (done>>i)&1 and not (pre[i]&~done))
        ans=0
        layer=available
        while layer:
            ans+=ways(done|layer)
            layer=(layer-1)&available
        return ans
    return ways(0)
d=Path(__file__).parent
v=[2*one_orientation(n) for n in range(1,10)]
print(v)
assert v==json.loads((d/'counts.json').read_text())

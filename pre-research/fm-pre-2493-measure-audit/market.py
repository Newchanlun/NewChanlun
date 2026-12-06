from pathlib import Path
import sys,json,subprocess
import pandas as pd
sys.path.insert(0,str(Path('tmp_work/parser/src').resolve()))
from newchan.a_inclusion import merge_inclusion
from newchan.a_fractal import fractals_from_merged
from newchan.a_stroke import strokes_from_fractals
from newchan.a_segment_v1 import segments_from_strokes_v1
repo='/Users/silencehan/Projects/NewChanlun'
ref='405fb24662acd41e689149b9f3dd318ab6b2e6e9'
d=json.loads(subprocess.check_output(['git','-C',repo,'show',ref+':rust/tests/fixtures/issue1605/btc-20170817-20170831.json']))
df=pd.DataFrame({k:d[k+'s'] for k in ['open','high','low','close']})
m,to=merge_inclusion(df); f=fractals_from_merged(m); b=strokes_from_fractals(m,f,merged_to_raw=to)
s=[s for s in segments_from_strokes_v1(b) if s.confirmed]
print('bars merged fractals strokes confirmed_segments',len(df),len(m),len(f),len(b),len(s))
print('nonjoined',sum(a.ep1_price!=b.ep0_price for a,b in zip(s,s[1:])), 'nonalternating',sum(a.direction==b.direction for a,b in zip(s,s[1:])))
prices=sorted({p for seg in s for p in [seg.ep0_price,seg.ep1_price,seg.low,seg.high]})
with open('logs/btc-segs.txt','w') as out:
 for seg in s:
  print(*(prices.index(p) for p in (seg.ep0_price,seg.ep1_price,seg.low,seg.high)),1 if seg.direction=='up' else -1, file=out)

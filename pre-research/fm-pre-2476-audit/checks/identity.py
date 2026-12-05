from pathlib import Path
for label,pa,files in [('split','../fm-pre-splitnine/NEW4',['SplitNine','SplitNineLaws']),('regroup','../fm-pre-regroup/NEW4',['Regroup','RegroupLaws']),('2475','../fm-pre-2475-tower/Research',['TopZero','Rules','Greedy'])]:
 for mod in files:
  p=Path('ChanExplore')/(mod+'.lean'); a=Path('NEW4')/p;b=Path(pa)/p
  print(label,p,len(a.read_bytes()),'逐字节相同' if a.read_bytes()==b.read_bytes() else '不同')

from pathlib import Path
names=('ComboStable','ComboVariants','ComboVariantsAgree','ComboWellFormed')
for n in names:
 f=Path('ChanExplore')/(n+'.lean')
 assert (Path('NEW4')/f).read_bytes()==(Path('../fm33-pre-2474-stability/NEW4')/f).read_bytes()
 print(f,'第二步固定源码逐字节相同')

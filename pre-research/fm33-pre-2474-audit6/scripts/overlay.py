from pathlib import Path
p=Path('build/combo/formal_math/Chan/Defs/Base/Segment.lean')
s=p.read_text(); a,b=s.split('<<<<<<< ',1); b=b.split('\n',1)[1]; first,b=b.split('=======\n',1); second,b=b.split('>>>>>>> ',1); p.write_text(a+second+'\n'+first+b.split('\n',1)[1])

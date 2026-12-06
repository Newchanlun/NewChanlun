from pathlib import Path
s=Path('enum_2493.cpp').read_text().replace('MAXN = 84','MAXN = 256')
s=s.replace('if (((j - i) & 1) == 0)', 'if (gate != 3 && ((j - i) & 1) == 0)').replace('if (gate == 1) return true;', 'if (gate == 1 || gate == 3) return true;')
Path('tmp_work/engine.inc').write_text(s)

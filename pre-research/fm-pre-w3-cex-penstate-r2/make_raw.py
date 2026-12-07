from pathlib import Path
s=Path('hunt.c.txt').read_text()
s=s[:s.index('static void check(B*a')]+Path('raw_check.c.txt').read_text()+s[s.index('static int forming[]'):]
Path('build/raw.c').write_text(s)

from pathlib import Path
s=Path('hunt.c.txt').read_text()
s=s[:s.index('static void check(B*a')]+Path('replay.c.txt').read_text()+s[s.index('static int forming[]'):]
s=s[:s.index('}printf("统计')]+ '}return 0;}\n'
Path('build/replay.c').write_text(s)

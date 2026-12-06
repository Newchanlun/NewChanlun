from pathlib import Path
import re
def sig(name):
 for f in sorted(Path('build/research').glob('Chan*/*.lean')):
  s=f.read_text(); m=re.search(r'^(?:private )?(theorem|def|abbrev) '+re.escape(name)+r'(?=[ {(:\n]).*?(?=[ \t]*:=(?:[ \t]*$|[ \t]+(?:by|rfl)\b))',s,re.S|re.M)
  if m:return f'{f.relative_to("build/research")}:{s.count(chr(10),0,m.start())+1}\n\n```lean\n{m[0]}\n```'
 raise ValueError(name)
def sigs(names):return '\n\n'.join(map(sig,names.split()))
if __name__=='__main__':
 import sys
 print(sigs(' '.join(sys.argv[1:])))

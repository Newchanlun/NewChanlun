from pathlib import Path
import subprocess as s
from concurrent.futures import ThreadPoolExecutor
ref='405fb24662acd41e689149b9f3dd318ab6b2e6e9'
def check(p):
 b=s.check_output(['gh','api',f'repos/Newchanlun/NewChanlun/contents/{p}?ref={ref}','-H','Accept: application/vnd.github.raw'])
 assert p.read_bytes()==b,p
 return str(p)
files=sorted(p for p in Path('formal_math').rglob('*') if p.is_file() and 'Measure2493' not in p.parts and not (p.parent==Path('formal_math') and p.name.startswith('Audit')))
with ThreadPoolExecutor(4) as ex:
 for path in ex.map(check,files): print('OK',path,flush=True)
print('TOTAL',len(files))

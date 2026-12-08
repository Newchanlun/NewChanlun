from pathlib import Path
import re, subprocess, hashlib
for num, name, expected in [
    (7501389937, 'Fm30Stmts', 'a9256678f82d7efe70725d4b9cebe795f323a55d20070bcdce845c81afa42a2f'),
    (7501390927, 'Fm30Witnesses', 'be6bcecd6959184fb058b5c5f081c61c306b69c2a0b07e6a821e95803e0b9423')]:
    body=subprocess.check_output(['gh','api',f'repos/Newchanlun/NewChanlun/issues/comments/{num}','-q','.body'])
    src,=re.findall(rb'(?m)^' + bytes([96])*3 + rb'lean\n(.*?)^' + bytes([96])*3 + rb'\s*$', body, re.S)
    assert hashlib.sha256(src).hexdigest()==expected
    Path(name+'.lean').write_bytes(src)
    print(name,expected)

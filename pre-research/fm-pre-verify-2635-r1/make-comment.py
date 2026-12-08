from pathlib import Path
import re
d=Path(__file__).parent
def rd(n):return (d/n).read_text().rstrip()
lines=[re.search(r'\b(FM(?:_CI)? .*)$',line)[1] for line in rd('ci-steps.log').splitlines()]
assert len(lines)==12 and sum(x.startswith('FM STEP ') and ' GREEN ' in x for x in lines)==7
t=rd('comment-intro.md')+'\n\n'+chr(96)*3+'text\n'+'\n'.join(lines)+'\n'+chr(96)*3+'\n\n'+rd('comment-results.md')+'\n\n'+rd('corrections.md')+'\n'
(d/'COMMENT.md').write_text(t)

from pathlib import Path
import re,sys
def done(i,verdict,short,body):
 p=Path('AUDIT.md'); s=p.read_text(); s=re.sub(r'^\|R'+str(i)+r'\|[^\n]*',lambda m:f'|R{i}|{verdict}|{short}|',s,flags=re.M); s=re.sub(r'(^## R'+str(i)+r' [^\n]+\n)\n.*?(?=\n## )',lambda m:m[1]+'\n'+body.rstrip()+'\n',s,flags=re.S|re.M); p.write_text(s)
if __name__=='__main__': done(int(sys.argv[1]),sys.argv[2],sys.argv[3],sys.stdin.read())

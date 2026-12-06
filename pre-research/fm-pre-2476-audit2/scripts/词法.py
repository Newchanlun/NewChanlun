from pathlib import Path
import re
def noc(s):
 # 嵌套块注释、行注释与字符串分开，保留行列；字符串只用于词法边界。
 out=list(s);i=0;d=0;q=False
 def blank(i):
  if s[i]!='\n':out[i]=' '
 while i<len(s):
  pair=s[i:i+2]
  if d:
   if pair in ('/-','-/'):
    d+=1 if pair=='/-' else -1;blank(i);blank(i+1);i+=2;continue
   blank(i);i+=1;continue
  if q:
   blank(i)
   if s[i]=='\\' and i+1<len(s):blank(i+1);i+=2;continue
   if s[i]=='"':q=False
  elif pair=='/-':d=1;blank(i);blank(i+1);i+=2;continue
  elif pair=='--':
   while i<len(s) and s[i]!='\n':blank(i);i+=1
   continue
  elif s[i]=='"':q=True;blank(i)
  i+=1
 return ''.join(out)
if __name__=='__main__':
 for p in sorted(Path('formal_math/ChanExplore/CleanSplit2476').glob('*.lean')):
  print(p.name)
  for j,l in enumerate(noc(p.read_text()).splitlines(),1):
   if re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by|partial|opaque|extern|trustCompiler|ofReduceBool|run_tac|run_elab|macro|elab|initialize|set_option|attribute|unseal|unchecked|mkSorry|addDecl|ofReduceNat|compiler_override|implementedBy|evalExpr|noncomputable|irreducible_def)\b|^\s*#",l):print(j,l.strip())

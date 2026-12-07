from helpers import *
for f,mods in groups:
 old=defs(src/(f+'.lean')); new=[v for m in mods.split() for v in defs(ds[m][0].f)]
 od={v[1] for v in old};nd={v[1] for v in new}
 if f=='2320/Regressions':mp=dict(zip([v[1] for v in old if v[1] not in nd],[v[1] for v in new if v[1] not in od]))
 else:
  spec={
   '2320/Reachability':('path seg base zig rule row tower xs z led cert extracted d withDir','oscPath mkStepSeg oscBase oscZig oscRule oscRow oscTower oscXs oscCenter oscLedger oscCert oscExtracted oscDecomp oscillationWithDir'),
   '2320/ReachableTrend':('path seg base zig rule row row2 tower xs a b f led cert extracted d modified','trendPath mkStepSeg trendBase trendZig trendRule trendRow0 trendRow1 trendTower trendXs trendCenterA trendCenterB trendFinished trendLedger trendCert trendExtracted trendDecomp firstPointWithConnectorDir'),
   '2321/Regression':('bars abars dual view aview point w3a w5aa w5ba w6ba w7ca w10 w10a aPens segs','mkBars mkSingletonMerged dualBar segView penView pointBar w3Fractals w5aFractals scanBars w6bFractals w7cFractals w10Raw w10Std syntheticPens segsView'),
   '2322/inventory/CloseoutWitnesses':('mkSeg ruleAlways0','mkBoundSeg ruleAlwaysNone'),
   '2321/R9Tracking':('bs rule fs st','r9Bars r9Rule r9Fractals r9Stack')}
  v=spec.get(f,('',''));mp=dict(zip(v[0].split(),v[1].split()))
 def clean(v):
  return re.sub(r"\b[\w]+\b",lambda m:mp.get(m[0],m[0]),v)
 print('材料',f)
 for k,n,body in old:
  va=[v for v in new if v[1]==mp.get(n,n)]
  if not va or not n:continue
  if not any(norm(clean(body))==norm(v[2]) for v in va):
   a=tok(clean(body));bb=tok(va[0][2]);ops=[(''.join(a[i:j]),''.join(bb[p:q])) for op,i,j,p,q in D.SequenceMatcher(None,a,bb,autojunk=False).get_opcodes() if op!='equal']
   print(n,ops)

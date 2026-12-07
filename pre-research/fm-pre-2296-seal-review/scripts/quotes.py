from pathlib import Path
import re
root=Path('checkout/formal_math');blog=Path('checkout/docs/chanlun/text/blog')
files={'Alt/Basic':'Seg Seg.ofBounds Seg.priceDir? Seg.mapEmb dualSeg','Base/Segment':'segmentTrace segmentBreak atTimeMain parseSegments nextSegment Segment.toSeg alternateRanges observeBreakMain splicePen? markFirstAbsorb editConfirmOnce','Level/Rule':'BlockRule.coarsen','Signal/Phase':'DirectedEndpoints DirectedEndpoints.fromSeg','Dynamics/Divergence':'DivGeometry.leaveAt DivGeometry.consolWindowPair','Level/Canonical':'IsLocalCanonical','Limits/Liveness':'CanonicalUniqueSpec','Level/CleanSplit':'cleanNineAt cleanSplitRule','Level/SameLevelSearchLead':'sameLevelSearchLeadRule','../Hypotheses/Dynamics':'DivReturnsToCenterHyp','../Audit/Literal/MainlinePen':'b7_penDecompUniqueLiteral b7_penOnlineStateAlwaysSomeLiteral'}
for name,names in files.items():
 p=root/'Chan/Defs'/(name+'.lean');txt=p.read_text();lines=txt.splitlines()
 for n in names.split():
  mm=re.search(r'^(?:def|inductive|theorem|structure) '+re.escape(n)+r'(?=\s|\.)',txt,re.M)
  if not mm:continue
  start=txt.rfind('/--',0,mm.start());end=txt.rfind('-/',start,mm.start());doc=txt[start:end];pos=txt[:start].count('\n')+1
  for j,m in enumerate(doc.splitlines()):
   g=re.search(r'\[(二级旁证 )?(\d{3}):(\d+)\]\s*(.+?)\s*$',m)
   if not g:continue
   _,u,k,q=g.groups();q=q.strip()
   if q.startswith('「') and q.endswith('」'):q=q[1:-1]
   src=next(blog.glob(u+'-*.md')).read_text().splitlines();orig=src[int(k)-1];bound=next((i for i,z in enumerate(src,1) if '↑正文' in z),0)
   print(f'{name}:{pos+j}\t{n}\t{u}:{k}\t{bound}\t{q in orig}\t{q}\t{orig}')

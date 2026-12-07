from pathlib import Path
import re
s=Path("Stmts.lean").read_text()
old=Path("../fm-pre-w3-sm3-review/formal_math/ExactReview.lean").read_text()
oldblocks={m[1]:m[2].strip() for m in re.finditer(r"^theorem (\S+).*? := by\n(.*?)(?=\n\n(?:/|end))",old,re.M|re.S)}
s=s[s.index('public section\n\n/-! ## 换观察起点'):]
s='''module
public import Repr
namespace Chan.Proofs.RhythmTimelineBasics
open Chan.Defs.Alt Chan.Defs.Signal Chan.Proofs.RhythmBasics Chan.Defs.Signal.Collide
universe u
variable {P : Type u} [LinearOrder P]
'''+s
N=[m[1] for m in re.finditer(r'^theorem (\S+)',s,re.M)]
fix={
9:'exact T.spec d judge policy h',
11:'rw [T.defaultEq]; exact ExactReview.old3Anchor?_latestActive_eq_some_iff d judge cut o',
13:'exact T.valid d judge choose h hk hact',
14:'have eq : e = T.zero d := by simpa [Decomposition.reorigin?,T.zero,reset] using he.symm\n  subst e\n  exact T.pass d judge choose cut o (by simp [R.hit,hnew.1,hnew.2]) hc hact',
15:'rw [T.noneAcross]; exact Seal.noAnchor d judge cut',
16:'exact T.self d judge policy side k h',
26:"exact R.causal .latestPoint a b judge judge' hs hz hn hp cut h",
27:"rw [T.lineDefault,T.lineDefault]; exact R.causal .latestActive a b judge judge' hs hz hn hp cut h",
32:'exact T.mid d judge choose cut',
33:'exact T.faithful d judge choose cut',
34:'obtain ⟨s,_,hs⟩ := T.endLive d judge choose cut .up hu\n  cases s <;> simp_all',
35:'''obtain ⟨k,hk,hp,e,he,hi⟩ := (Seal.memberAct _ _ _ _).mp hu
  have hv : originActive d judge k cut = true := by simp [originActive,he,hi]
  have hc := (R.liveInfo _ _ hv).2.1
  have hn : rhythmAnchor? .latestPoint d judge cut ≠ none := by
    intro hh; rcases (Seal.noAnchor _ _ _).mp hh with h|h
    · omega
    · have := (h k hk).1; simp_all
  simp [FaithfulAt,hu,hd,hn]''',
36:'exact T.unique d judge choose cut h hr',
37:'exact T.repr d judge r hf hbuy hsell hboth',
39:'exact T.agree d judge choose cut h',
40:'exact T.lineAgree d judge choose cut h'}
for i,n in enumerate(N,1):
 if i in fix: body=fix[i]
 else:
  body=oldblocks[n]
  for a,b in [('R.self','T.self'),('R.fixed','T.fixed'),('R.has','T.has'),('R.supported','T.supported'),('R.lineAgree _ _ _ hn','T.lineAgree d judge _ cut hn')]: body=body.replace(a,b)
 # 抽取的首行由本脚本补回缩进
 s=re.sub(r'(^theorem '+re.escape(n)+r'\s.*? := by)\s+sorry',lambda m:m[1]+'\n  '+body,s,1,flags=re.M|re.S)
Path('formal_math/Verified.lean').write_text(s)


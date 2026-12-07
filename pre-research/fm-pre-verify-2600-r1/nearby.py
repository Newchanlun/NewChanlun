from pathlib import Path
import re
r=Path("/Volumes/AgentStorage/fm/work/verify-2600-r1/formal_math")
for p in sorted(r.glob("Chan*/**/*.lean")):
    s=re.sub(r"/-.*?-/|--[^\n]*","",p.read_text(),flags=re.S)
    for m in re.finditer(r"^(?:@\[[^\]]+\] )?(?:public )?(?:theorem|lemma)\s+(\S+)(.*?)(?::=\s*(?:by\b|$)|^(?:theorem|end|def)\b)",s,flags=re.S|re.M):
        name,typ=m.groups()
        if re.search(r'\b(?:overlaps(?:List)?\??|gap(?:Up|Down)|strict(?:Up|Down|Above|Below)|contains|relPos|hullInterval|interInterval|dualBar|NonemptyInterval|Confirmed(?:On)?|PendingCandidates|FiniteImage|sampleCandidatesOn|DelayedCausal(?:On)?|RevisionCount|LimitStableTo|TailSpectrum|StableBetween|MultiAddress|OrderEmb|CutChain|compress)\b',typ):
            print(p.relative_to(r),name," ".join(typ.split()))


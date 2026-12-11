import Quotient
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace Mixed
/-- 保守的批量入口检查；返回 none 就继续交给原机，不是判空。 -/
def named (p:InitIncludePolicy) (h:List B) (a b:Fr F):Option Q:=
  if coreB p h a b then
    if mark a=bottom then some .live
    else if mark a=weak ∧ earlyB (stableBars p h) b=true then some (encode (startAt p h)) else none
  else none
def admit (p:InitIncludePolicy) (h:List B):Option Q:=
  match R2.Wipe.anchor (base p h) with
  | a::b::_=>named p h a b
  | _=>none
theorem namedOK {p h a b q} (pass:named p h a b=some q):Entry p h q:=by
  unfold named at pass
  split at pass
  · rename_i c
    have cert:=coreOK c
    split at pass
    · rename_i head;cases pass;exact .strong cert.pin cert.deep cert.paths head
    · split at pass
      · rename_i ok;cases pass;exact .waiting (common cert ok.1 (earlyOK ok.2))
      · contradiction
  · contradiction
theorem admitOK {p h q} (pass:admit p h=some q):Entry p h q:=by
  unfold admit at pass;split at pass
  · exact namedOK pass
  · contradiction
theorem actual : [Examples.s 10, Examples.s 12, Examples.pos, Examples.s 16].map (admit pol)=
    [some .one,some .one,some .live,none]:=by decide +kernel
#print axioms admitOK
#print axioms actual
end Mixed

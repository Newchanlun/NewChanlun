import EntryCheck
import Witness
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked Mixed.Examples
namespace MixedConsumer
abbrev B:=Bar (Fin 3)
def raw (p:InitIncludePolicy) (w:List B):Bool:=
  (segmentTrace .main (parsePens oldPenRule (klineNormalize p w) .preferEarlier) 0).isEmpty
theorem bridge (p:InitIncludePolicy) (w:List B):raw p w=bit p .preferEarlier w:=by
  simp only [raw,bit,segView,List.isEmpty_map]
theorem dispatch {p h q} (s:Mixed.Entry p h q) (z:List B):raw p (h++z)=Mixed.out (z.foldl Mixed.next q):=by
  rw [bridge,Mixed.rightCode s]
theorem streaming {p h q} (pass:Mixed.admit p h=some q) (z:List B):
    raw p (h++z)=Mixed.out (z.foldl Mixed.next q):=dispatch (Mixed.admitOK pass) z
theorem exactFive (x y:List B):
    (∀u:List B,raw pol ((s 10++x)++u)=raw pol ((s 10++y)++u)) ↔ x.foldl Mixed.next .one=y.foldl Mixed.next .one:=by
  simpa only [bridge] using Mixed.exactMixed x y
theorem strongOrWeak (n:Nat):
    raw pol (s 10++R2.Head.repeatWord [A,C1] n)=true ∧ raw pol (pos++R2.Head.repeatWord [A,C1] n)=false :=by
  simpa only [bridge] using remoteBit n
theorem realRows :
    [s 10,s 12,pos,s 10++[D],s 10++[D,A]].map (fun w=>
      (segmentTrace .main (parsePens oldPenRule (klineNormalize pol w) .preferEarlier) 0).map (fun r=>(r.a.dir,r.endedBy.isSome)))=
    [[],[],[(.up,false)],[],[(.up,false)]] :=by decide +kernel
theorem outside:chk (s 16) Mixed.weak true=false ∧ chk (s 16) bottom false=false:=by decide +kernel
theorem lowerBound (i j:Fin 135) (ne:i≠j):∃u,MixedLower.witness i j=some u ∧ raw pol (MixedLower.prefixAt i++u)≠raw pol (MixedLower.prefixAt j++u):=
  MixedLower.witnesses i j ne
/-- 同长、同末十四根、当前皆空；改变第 5 根，决定追加点 0 后有没有开放段。 -/
theorem shortPair:
    let x:=MixedLower.prefixAt 5
    let y:=MixedLower.prefixAt 6
    x.take 4=y.take 4 ∧ x[4]?=some C1 ∧ y[4]?=some R2.TernObs.Market.E ∧
    x.drop 5=MixedLower.alt 0 1 14 ∧ y.drop 5=x.drop 5 ∧ x.length=19 ∧ y.length=19 ∧
    [x,y,x++[A],y++[A]].map (fun w=>
      (segmentTrace .main (parsePens oldPenRule (klineNormalize pol w) .preferEarlier) 0).map (fun r=>(r.a.dir,r.endedBy.isSome)))=
      [[],[],[(.up,false)],[]]:=by decide +kernel
#print axioms shortPair
#print axioms streaming
#print axioms dispatch
#print axioms exactFive
#print axioms strongOrWeak
#print axioms realRows
#print axioms lowerBound
end MixedConsumer

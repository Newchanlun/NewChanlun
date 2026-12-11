import Five
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
open T3Local Mixed.Examples
namespace Mixed
def sig (q:Q):List Bool := [[],[A],[C1],[wide,A]].map (fun z=>out (z.foldl next q))
theorem separated (q t:Q) (eq:sig q=sig t):q=t:=by cases q <;> cases t <;> first | rfl | contradiction
theorem futureEq (q t:Q):
  (∀u:List B,out (u.foldl next q)=out (u.foldl next t)) ↔ q=t :=by
  constructor
  · intro all;apply separated;apply List.map_congr_left;intro _ _;apply all
  · rintro rfl _;rfl
theorem liveLaw (u:List B):out (u.foldl next .live)=false:=by
  induction u with | nil=>rfl | cons a t ih=>exact ih
/-- 入口的控制信息只用于核验；从接手起，价棒逐根更新的机器只存一枚 Q。 -/
inductive Entry (p:InitIncludePolicy) (h:List B):Q→Prop
| waiting {a b:Fr F} : Waiting p h a b → Entry p h (encode (startAt p h))
| strong {a b:Fr F} : Pin (stableBars p h) a b → 5≤(base p h).length →
    TopTwo (Wide a b) (base p h) → mark a=bottom → Entry p h .live
| locked : Locked (base p h) → Entry p h .live
theorem rightCode {p h q} (z:Entry p h q) (u:List B):bit p .preferEarlier (h++u)=out (u.foldl next q):=by
  cases z with
  | waiting c=>exact five _ _ _ _ c _
  | strong pin deep paths f=>rw [permanentAt _ _ _ _ pin deep paths f,liveLaw]
  | locked l=>exact (allSuffixes _ _ _ l _).trans (liveLaw _).symm

theorem quotient {p h k q t} (s:Entry p h q) (v:Entry p k t):
    (∀u:List B,bit p .preferEarlier (h++u)=bit p .preferEarlier (k++u)) ↔ q=t:=by
  simp only [rightCode s,rightCode v];exact futureEq q t

def representatives : Q→List B
 | .zero=>[A] | .one=>[] | .upper=>[D] | .two=>[R2.TernObs.Market.E] | .live=>[D,A]
theorem realized (q:Q):(representatives q).foldl next .one=q:=by cases q <;> decide +kernel
theorem qStart:encode (startAt pol (s 10))=.one:=by decide +kernel
theorem extension (u:List B):bit pol .preferEarlier (s 10++u)=out (u.foldl next .one):=by
  obtain ⟨a,b,cert⟩:=hasWait checked.1;rw [five _ _ _ _ cert,qStart]
theorem exactMixed (h k:List B):
    (∀u:List B,bit pol .preferEarlier ((s 10++h)++u)=bit pol .preferEarlier ((s 10++k)++u)) ↔
        h.foldl next .one=k.foldl next .one :=by
  simp only [List.append_assoc,extension,List.foldl_append];exact futureEq _ _
theorem distinct (i j:Q) (ne:i≠j):Distinguishes (bit pol .preferEarlier) (s 10++representatives i) (s 10++representatives j):=by
  by_contra no
  have all:∀u:List B,bit pol .preferEarlier ((s 10++representatives i)++u)=bit pol .preferEarlier ((s 10++representatives j)++u):=by
    intro u;by_contra diff;exact no ⟨u,diff⟩
  exact ne (by simpa only [realized] using (exactMixed _ _).mp all)
theorem repOne (q:Q) (n:Nat) (fix:next q C1=q):(List.replicate n C1).foldl next q=q:=by
  induction n with | zero=>rfl | succ n ih=>simpa only [List.replicate_succ,List.foldl_cons,fix] using ih
/-- 同样长、当前均空、任意多根同一原始点价；下一根点 0 揭示此前的宽棒。 -/
theorem delayed (n:Nat):
    let v:=List.replicate n C1
    let a:=s 10++[C1]++v
    let b:=s 10++[D]++v
    bit pol .preferEarlier a=true ∧ bit pol .preferEarlier b=true ∧
    bit pol .preferEarlier (a++[A])=true ∧ bit pol .preferEarlier (b++[A])=false :=by
  dsimp only
  simp only [List.append_assoc,extension,List.foldl_cons,List.foldl_nil,List.foldl_append,
      show next .one C1=.one from rfl,show next .one D=.upper from rfl,
      repOne .one n (by decide),repOne .upper n (by decide)];decide
#print axioms quotient
#print axioms exactMixed
#print axioms distinct
#print axioms delayed
end Mixed

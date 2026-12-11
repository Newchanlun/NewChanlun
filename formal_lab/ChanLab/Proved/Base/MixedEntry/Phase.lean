module

public import ChanLab.Proved.Base.MixedEntry.Detector

/-! 从合格历史的原生读数交接到五态；最小性由四个原始后缀区分。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Fold Guard Drop Guard.Market Cycle.Checked
namespace MixedEntry
def reset (s:DState) :DState:={s with seen:=false}
def warmStep (s:DState) (b:B):DState:=reset (feed s b)
def idleStart (d:Chan.Defs.Alt.Dir):DState:=⟨none,none,none,d,false⟩
def pc (k:KlineState F):DState:=
  ⟨PenRead.Raw.takeR k.doneRev.tail,PenRead.Raw.takeR k.doneRev,k.pending.map MergedBar.range,k.dir,false⟩
theorem warm (p:InitIncludePolicy) (h:List B):startAt p h=h.foldl warmStep (idleStart p.initial):=by
  have warmProject (k:KlineState F) (b:B):pc (k.step b)=warmStep (pc k) b:=by
    rcases k with ⟨r,p,d,n⟩;cases p with
    | none=>rfl
    | some a=>by_cases z:hasInclusion a.range b <;>
              simp [pc,warmStep,reset,KlineState.step,PenRead.Raw.takeR,feed,z,PenRead.Raw.rangeComb,MergedBar.singleton]
  change pc (Cycle.stream p h)=_
  induction h using List.reverseRecOn with
  | nil=>rfl
  | append_singleton a b ih=>
    have step:Cycle.stream p (a++[b])=(Cycle.stream p a).step b:=by simp [Cycle.stream]
    rw [step,warmProject,ih,List.foldl_append];rfl
def mature (s:DState):Bool:=s.lag2.isSome && s.lag1.isSome && s.pending.isSome
theorem matureFrom {p h a b} (pin:Pin (stableBars p h) a b):mature (startAt p h)=true:=by
  let k:=Cycle.stream p h
  have mt:=pin.am;rw [←sealed] at mt
  change a∈scanLocalFractals k.doneRev.reverse at mt
  change (k.doneRev.tail.head?.map MergedBar.range).isSome && (k.doneRev.head?.map MergedBar.range).isSome && (k.pending.map MergedBar.range).isSome at *
  cases pend:k.pending with
  | none=>have z:k.doneRev=[]:=Cycle.sane p h pend;rw [z] at mt;contradiction
  | some bar=>cases r:k.doneRev with
    | nil=>rw [r] at mt;contradiction
    | cons c t=>cases t with
      | nil=>rw [r] at mt;contradiction
      | cons d t=>rfl
end MixedEntry
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.KlineBasics Fold Guard
namespace MixedEntry
def aim (d:Dir) (u v:B):Prop:=match d with| .up=>u.strictUp v|.down=>v.strictUp u
def Plain (s:DState):Prop:=
  (s.lag2.isSome → s.lag1.isSome) ∧ (s.lag1.isSome → s.pending.isSome) ∧
  (∀x∈s.lag2,∀y∈s.lag1,x.strictUp y ∨ y.strictUp x) ∧
  (∀x∈s.lag1,∀y∈s.pending,aim s.dir x y)
theorem geometryFeed (s:DState) (b:B) (g:Plain s):Plain (feed s b):=by
  have newAim {a b:B} (inc:¬hasInclusion a b):aim (if a.hi<b.hi then .up else .down) a b:=by
    rcases (not_hasInclusion_iff_strict a b).mp inc with up|down
    · simp [up.2,aim];exact up
    · simp [not_lt_of_gt down.2,aim];exact down
  have keepAim {d:Dir} {x y:B} (b:B) (ok:aim d x y):aim d x (PenRead.Raw.combine d y b):=by
    cases d with
    | up=>exact ⟨ok.1.trans_le (le_max_left _ _),ok.2.trans_le (le_max_left _ _)⟩
    | down=>exact ⟨(min_le_left _ _).trans_lt ok.1,(min_le_left _ _).trans_lt ok.2⟩
  rcases s with ⟨r,q,p,d,ok⟩
  cases p with
  | none=>have z:q=none:=by cases eq:q with | none=>rfl | some v=>have:=g.2.1 (by simp [eq]);contradiction
          subst q;have y:r=none:=by cases eq:r with | none=>rfl | some v=>have:=g.1 (by simp [eq]);contradiction
          subst r;simp [Plain,feed]
  | some a=>
    by_cases inc:hasInclusion a b
    · simp only [feed,inc,ite_true];refine ⟨g.1,fun _=>rfl,g.2.2.1,?_⟩
      intro x hx y hy;cases hy;exact keepAim b (g.2.2.2 x hx a rfl)
    · simp only [feed,inc,ite_false];refine ⟨fun _=>rfl,fun _=>rfl,?_,?_⟩
      · intro x hx y hy;cases hy;have t:=g.2.2.2 x hx a rfl
        cases d with | up=>exact Or.inl t | down=>exact Or.inr t
      · intro x hx y hy;cases hx;cases hy;exact newAim inc
theorem pStart (p:InitIncludePolicy) (h:List B):Plain (startAt p h):=by
  rw [warm];apply List.foldlRecOn h warmStep
  · simp [Plain,idleStart]
  · intro s g b _;exact geometryFeed s b g
theorem stayMature (s:DState) (b:B) (m:mature s=true):mature (feed s b)=true:=by
  rcases s with ⟨r,q,p,d,f⟩
  cases r <;> cases q <;> cases p <;> try contradiction
  simp only [feed];split <;> rfl
end MixedEntry
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order ScanCore Fold Guard Guard.Market Cycle.Checked
namespace MixedEntry
inductive Q | zero | one | upper | two | live deriving DecidableEq, Repr
def encode (s:DState):Q:=
  if !read s then .live else if s.pending=some A then .zero
  else if s.pending=some Guard.Market.E then .two else if s.pending=some D then .upper else .one
def out (q:Q):Bool:=decide (q≠.live)
def next (q:Q) (b:B):Q:=match q with
  | .live=>.live
  | .zero=>if b.hi≤1 then (if b.lo=1 then .one else .zero)
           else if b=wide then .zero else if b=D then .upper else .two
  | .one=>if b=A then .zero else if b=wide ∨ b=D then .upper else if b=Guard.Market.E then .two else .one
  | .upper=>if b.hi≤1 ∧ b.lo=0 then .live else if b=Guard.Market.E then .two else .upper
  | .two=>if b.hi≤1 then .live else .two
theorem readQ (s:DState):out (encode s)=read s:=by
  cases r:read s <;> simp only [encode,r,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
  · rfl
  · repeat' first | split | rfl
def rowOK (a b c:B) (d:Dir) (flag:Bool):Bool:=
  let s:DState:=⟨some a,some b,some c,d,flag⟩
  six.all fun v=>decide (encode (feed s v)=next (encode s) v)
def certified (a:B):Bool:=six.all fun b=>
  if a.strictUp b ∨ b.strictUp a then six.all fun c=>
    if b.strictUp c then rowOK a b c .up false && rowOK a b c .up true
    else if c.strictUp b then rowOK a b c .down false && rowOK a b c .down true else true
  else true
set_option maxHeartbeats 2000000
theorem masked (s:DState) (v:B) (g:Plain s) (mat:mature s=true):encode (feed s v)=next (encode s) v:=by
  have table : six.all certified=true:=by decide +kernel
  rcases s with ⟨r,q,p,d,flag⟩
  cases r with
  | none=>contradiction
  | some a=>cases q with
    | none=>contradiction
    | some b=>cases p with
      | none=>contradiction
      | some c=>
        have h:=List.all_eq_true.mp (List.all_eq_true.mp table a (covers a)) b (covers b)
        have ok:=g.2.2.1 a rfl b rfl;rw [ite_eq_left ok] at h
        have z:=List.all_eq_true.mp h c (covers c)
        have dir:=g.2.2.2 b rfl c rfl
        have f:rowOK a b c d flag=true:=by
          cases d with
          | up=>change b.strictUp c at dir;rw [ite_eq_left dir] at z;cases flag with | false=>exact (Bool.and_eq_true _ _).mp z |>.1 | true=>exact (Bool.and_eq_true _ _).mp z |>.2
          | down=>
            change c.strictUp b at dir
            have nd:¬ b.strictUp c:=fun h=>lt_asymm h.1 dir.1
            rw [ite_eq_right nd,ite_eq_left dir] at z
            cases flag with | false=>exact (Bool.and_eq_true _ _).mp z |>.1 | true=>exact (Bool.and_eq_true _ _).mp z |>.2
        exact of_decide_eq_true (List.all_eq_true.mp f v (covers v))

theorem compact (u:List B) (s:DState) (g:Plain s) (m:mature s=true):
    encode (u.foldl feed s)=u.foldl next (encode s):=by
  induction u generalizing s with
  | nil=>rfl
  | cons x t ih=>simp only [List.foldl_cons];rw [←masked s x g m];exact ih _ (geometryFeed _ _ g) (stayMature _ _ m)

theorem five (p:InitIncludePolicy) (h:List B) (a b:Fr F) (cert:Waiting p h a b) (u:List B):
    emptyAt p .preferEarlier (h++u)=out (u.foldl next (encode (startAt p h))):=by
  rw [waitingMachine _ _ _ _ cert,←readQ,compact u _ (pStart p h) (matureFrom cert.pin)]
end MixedEntry
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Fold Guard Guard.Market Cycle.Checked
open Drop
namespace MixedEntry
def sig (q:Q):List Bool := [[],[A],[C1],[wide,A]].map (fun z=>out (z.foldl next q))
theorem futureEq (q t:Q):
  (∀u:List B,out (u.foldl next q)=out (u.foldl next t)) ↔ q=t :=by
  have separated (q t:Q) (eq:sig q=sig t):q=t:=by cases q <;> cases t <;> first | rfl | contradiction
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
theorem rightCode {p h q} (z:Entry p h q) (u:List B):emptyAt p .preferEarlier (h++u)=out (u.foldl next q):=by
  cases z with
  | waiting c=>exact five _ _ _ _ c _
  | strong pin deep paths f=>rw [permanentAt _ _ _ _ pin deep paths f,liveLaw]
  | locked l=>exact (allSuffixes _ _ _ l _).trans (liveLaw _).symm

theorem quotient {p h k q t} (s:Entry p h q) (v:Entry p k t):
    (∀u:List B,emptyAt p .preferEarlier (h++u)=emptyAt p .preferEarlier (k++u)) ↔ q=t:=by
  simp only [rightCode s,rightCode v];exact futureEq q t

def representatives : Q→List B
 | .zero=>[A] | .one=>[] | .upper=>[D] | .two=>[Guard.Market.E] | .live=>[D,A]
theorem realized (q:Q):(representatives q).foldl next .one=q:=by cases q <;> decide +kernel
end MixedEntry
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Fold Guard Guard.Market Cycle.Checked
namespace MixedEntry
/-- 保守的批量入口检查；返回 none 就继续交给原机，不是判空。 -/
def named (p:InitIncludePolicy) (h:List B) (a b:Fr F):Option Q:=
  if coreB p h a b then
    if mark a=bottom then some .live
    else if mark a=weak ∧ earlyB (stableBars p h) b=true then some (encode (startAt p h)) else none
  else none
def admit (p:InitIncludePolicy) (h:List B):Option Q:=
  match Anchor.anchor (base p h) with
  | a::b::_=>named p h a b
  | _=>none
theorem admitOK {p h q} (pass:admit p h=some q):Entry p h q:=by
  have namedOK {p h a b q} (pass:named p h a b=some q):Entry p h q:=by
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
  unfold admit at pass;split at pass
  · exact namedOK pass
  · contradiction
end MixedEntry
end

end ChanLab.Base.TernaryResidual

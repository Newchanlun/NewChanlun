import Market
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs
namespace R2.Head
universe u v
variable {P:Type u} [LinearOrder P] {S:Type v}
abbrev L (P:Type u):=FractalKind×P
structure Reader (P:Type u) (S:Type v) where
 init:S
 add:S→L P→S
def val (m:Reader P S) (w:List (Fr P)):S:=w.foldl (fun z x=>m.add z (mark x)) m.init
theorem snoc (m:Reader P S) (w:List (Fr P)) (x:Fr P):val m (w++[x])=m.add (val m w) (mark x):=by simp [val]
def pred (e:Fr P→Fr P→Bool) (pool:List (Fr P)) (a:Fr P):=pool.find? (e · a)
def cand (e:Fr P→Fr P→Bool) (pool:List (Fr P)) (k:L P) (b x:Fr P):Option (Fr P×Fr P):=
 if mark x=k && e x b then (pred e pool x).map (·,x) else none
theorem ee (a b:Fr P):penPivots.equalExtreme a b=decide (mark a=mark b):=by apply Bool.eq_iff_iff.mpr;simp [penPivots.equalExtreme,mark]
theorem before (e:Fr P→Fr P→Bool) (pool:List (Fr P)) (a b:Fr P):beforeChoice e pool none a b=(a::pool).findSome? (cand e pool (mark a) b):=by
 simp only [beforeChoice,Option.isNone_none,ite_true,ee];rfl
/-- 真实优先级：从 [a,b,...] 反复只做已经选中的补首，直到首个不再补首的链。
    w 是停止时 b 左边的完整端点链；b 及其右侧不参与返回。 -/
inductive Run (e:Fr P→Fr P→Bool) (pool:List (Fr P)):Fr P→Fr P→List (Fr P)→Prop
 | stop {a b}:beforeChoice e pool none a b=none→Run e pool a b [a]
 | more {a b y x w}:beforeChoice e pool none a b=some (y,x)→Run e pool y x w→Run e pool a b (w++[x])
theorem unique {e:Fr P→Fr P→Bool} {pool:List (Fr P)} {a b:Fr P} {w t:List (Fr P)} (h:Run e pool a b w) (j:Run e pool a b t):w=t:=by
 induction h generalizing t with
 | stop h=>cases j with
           | stop=>rfl
           | more ht _=>rw [h] at ht;contradiction
 | more h _ ih=>cases j with
   | stop ht=>rw [h] at ht;contradiction
   | more ht j=>rw [h] at ht;cases ht;rw [ih j]
theorem trueStep (tie:PenTiePolicy) (e:Fr P→Fr P→Bool) (pool:List (Fr P)) (a b y x:Fr P) (t:List (Fr P))
 (next:beforeChoice e pool none a b=some (y,x)):
 penPivots.penRepair tie e pool none (a::b::t)=some (y::x::b::t):=by rw [fullSlot];simp [slot,next]
/-- 这里的 stop 只指本轮不再补首，随后原程序仍会尝试其他修补。 -/
inductive Actual (tie:PenTiePolicy) (e:Fr P→Fr P→Bool) (pool:List (Fr P)):
 List (Fr P)→List (Fr P)→Prop
 | done {a b t}:beforeChoice e pool none a b=none→Actual tie e pool (a::b::t) (a::b::t)
 | go {a b y x t q}:beforeChoice e pool none a b=some (y,x)→
    penPivots.penRepair tie e pool none (a::b::t)=some (y::x::b::t)→
    Actual tie e pool (y::x::b::t) q→Actual tie e pool (a::b::t) q
theorem traces {e:Fr P→Fr P→Bool} {pool:List (Fr P)} {a b:Fr P} {w:List (Fr P)}
 (r:Run e pool a b w) (tie:PenTiePolicy) (tail:List (Fr P)):Actual tie e pool (a::b::tail) (w++b::tail):=by
 induction r generalizing tail with
 | stop h=>exact .done h
 | more h _ ih=>exact .go h (trueStep tie _ _ _ _ _ _ _ h) (by simpa [List.append_assoc] using ih (_::tail))
def Rep (m:Reader P S) (e:Fr P→Fr P→Bool) (pool:List (Fr P)):Option (Fr P×Fr P)→Option S→Prop
 | none,none=>True
 | some (y,x),some s=>∃w,Run e pool y x w ∧ val m (w++[x])=s
 | _,_=>False
def Own (m:Reader P S) (e:Fr P→Fr P→Bool) (pool:List (Fr P)) (x:Fr P) (s:Option S):Prop:=
 Rep m e pool ((pred e pool x).map (·,x)) s
theorem represented (m:Reader P S) (e:Fr P→Fr P→Bool) (pool:List (Fr P)) (a b:Fr P) (q:Option S)
 (h:Rep m e pool (beforeChoice e pool none a b) q):
 ∃w,Run e pool a b w ∧ val m w=q.getD (m.add m.init (mark a)):=by
 cases z:beforeChoice e pool none a b with
 | none=>rw [z] at h;cases q with | none=>exact ⟨[a],.stop z,rfl⟩ | some=>exact h.elim
 | some p=>rcases p with ⟨y,x⟩;rw [z] at h;cases q with
          | none=>exact h.elim
          | some s=>obtain ⟨w,r,eq⟩:=h;exact ⟨_,.more z r,eq⟩
#print axioms traces
end R2.Head

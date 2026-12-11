import Physical
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics R2.Future R2.TernObs
namespace Mixed
def aim (d:Dir) (u v:B):Prop:=match d with| .up=>u.strictUp v|.down=>v.strictUp u
def Plain (s:DState):Prop:=
  (s.lag2.isSome → s.lag1.isSome) ∧ (s.lag1.isSome → s.pending.isSome) ∧
  (∀x∈s.lag2,∀y∈s.lag1,x.strictUp y ∨ y.strictUp x) ∧
  (∀x∈s.lag1,∀y∈s.pending,aim s.dir x y)
theorem keepAim {d:Dir} {x y:B} (b:B) (ok:aim d x y):aim d x (R2.SegEmpty.Raw.combine d y b):=by
  cases d with
  | up=>exact ⟨ok.1.trans_le (le_max_left _ _),ok.2.trans_le (le_max_left _ _)⟩
  | down=>exact ⟨(min_le_left _ _).trans_lt ok.1,(min_le_left _ _).trans_lt ok.2⟩
theorem newAim {a b:B} (inc:¬hasInclusion a b):aim (if a.hi<b.hi then .up else .down) a b:=by
  rcases (not_hasInclusion_iff_strict a b).mp inc with up|down
  · simp [up.2,aim];exact up
  · simp [not_lt_of_gt down.2,aim];exact down
theorem geometryFeed (s:DState) (b:B) (g:Plain s):Plain (feed s b):=by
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
end Mixed

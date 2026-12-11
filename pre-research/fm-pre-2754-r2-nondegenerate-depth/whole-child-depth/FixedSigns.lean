import WholeContract
import FixedLaw
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.TrendTypeBasics
open R2.Whole
namespace R2.WholeDeep
variable {P : Type} [LinearOrder P] {xs : List (Seg P)}
def trend (k : TrendKind) : Prop := k=.uptrend ∨ k=.downtrend
theorem hardSign (f g : Finished xs) (pre post : List (Center P))
    (eq : g.centers=pre++f.centers++post) {k q} (tk : trend k)
    (fK : classifyTrend f=some k) (gQ : classifyTrend g=some q) : k=q := by
  have two : 2≤f.centers.length := by
    rcases tk with rfl|rfl
    · exact ((classifyTrend_eq_uptrend_iff f).1 fK).1
    · exact ((classifyTrend_eq_downtrend_iff f).1 fK).1
  cases q with
  | consolidation=>
    have c : g.centers.length=1:=(classifyTrend_eq_consolidation_iff g).1 gQ
    rw [eq,List.length_append,List.length_append] at c;omega
  | uptrend=>
    have h:=((classifyTrend_eq_uptrend_iff g).1 gQ).2
    rw [eq] at h
    exact Option.some.inj (fK.symm.trans ((classifyTrend_eq_uptrend_iff f).2
      ⟨two,(List.isChain_append.mp (List.isChain_append.mp h).1).2.1⟩))
  | downtrend=>
    have h:=((classifyTrend_eq_downtrend_iff g).1 gQ).2
    rw [eq] at h
    exact Option.some.inj (fK.symm.trans ((classifyTrend_eq_downtrend_iff f).2
      ⟨two,(List.isChain_append.mp (List.isChain_append.mp h).1).2.1⟩))
def flag (j:Nat) : TrendKind := if j%2=0 then .uptrend else .downtrend
theorem trendFlag (i:Nat) : trend (flag i) := by unfold flag;split <;> simp [trend]
theorem flips (i:Nat) : flag i≠flag (i+1) := by unfold flag;split <;> split <;> (first|omega|decide)

theorem fixed_same {f g : Finished xs} (a : f.first=g.first) (b : f.stop=g.stop)
    (c : f.centers=g.centers) : f=g := by cases f;cases g;simp_all

theorem prescribed_self (f : Finished xs) (c : (classifyTrend f).isSome=true) :
    prescribed xs f.first f.stop f.centers=some f := by
 obtain ⟨k,h⟩:=Option.isSome_iff_exists.mp c
 obtain ⟨p,e⟩:=Option.isSome_iff_exists.mp ((prescribed_iff _ _ _ _).2 ⟨f,k,rfl,rfl,rfl,h⟩)
 obtain ⟨l,r,cs,_⟩:=fixed_hit e
 rwa [fixed_same l r cs] at e

/-- 实际子账表与已确认界逐项相符；不存在比较预置父切点的额外参数。 -/
structure Aligned (ms : List Nat) (fs : List (Finished xs)) : Prop where
  len : ms.length=fs.length+1
  start : ∀ (i:Nat) (hi:i<fs.length), ms[i]?=some fs[i].first
  stop : ∀ (i:Nat) (hi:i<fs.length), ms[i+1]?=some fs[i].stop
  kind : ∀ (i:Nat) (hi:i<fs.length), classifyTrend fs[i]=some (flag i)

def fixedF (xs : List (Seg P)) (ms : List Nat) (fs : List (Finished xs)) :=
    bookOracle xs ms (some (fs.map Finished.centers))

theorem single {ms : List Nat} {fs : List (Finished xs)} (h : Aligned ms fs) (i) (hi:i<fs.length) :
    fixedF xs ms fs i (i+1)=some fs[i] := by
  unfold fixedF bookOracle oracle
  rw [h.start i hi,h.stop i hi]
  have ext : (fs.map Finished.centers).extract i (i+1)=[fs[i].centers] := by
    apply List.ext_getElem
    · simp [List.extract];omega
    · intro j hj hy;have z:j=0:=by simpa using hy
      subst j;simp [List.extract]
  change prescribed _ _ _ _=_
  rw [ext];simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
  exact prescribed_self _ (Option.isSome_iff_exists.mpr ⟨_,h.kind _ hi⟩)

private theorem two_heads {A:Type _} (ls:List A) (i j:Nat) (ij:i+1<j) (jb:j≤ls.length) :
    ∃ ts,ls.extract i j=ls[i]::ls[i+1]::ts := by
  have l:i<ls.length:=by omega
  have l':i+1<ls.length:=by omega
  let ys:=ls.extract i j
  have yl:2≤ys.length:=by simp [ys];omega
  have q0 : ys[0]'(by omega)=ls[i] :=by simp [ys]
  have q1 : ys[1]'(by omega)=ls[i+1] :=by simp [ys]
  generalize yy:ls.extract i j=ys' at *
  change ∃ ts, ys'= _ :: _ :: ts
  have hk : ys=ys':=yy
  obtain ⟨a,t,he⟩:=List.exists_cons_of_length_pos (by omega:0<ys.length)
  obtain ⟨b,ts,ht⟩:=List.exists_cons_of_length_pos (by rw [he] at yl;simp at yl;omega:0<t.length)
  refine ⟨ts,?_⟩
  rw [←hk,he,ht];have e0:(ys[0]?)=some a :=by rw [he];rfl
  have e1:(ys[1]?)=some b:=by rw [he,ht];rfl
  have aa:a=ls[i]:=Option.some.inj (e0.symm.trans ((List.getElem?_eq_getElem (by omega)).trans (congrArg some q0)))
  have bb:b=ls[i+1]:=Option.some.inj (e1.symm.trans ((List.getElem?_eq_getElem (by omega)).trans (congrArg some q1)))
  rw [aa,bb]

theorem disallow {ms : List Nat} {fs : List (Finished xs)} (h : Aligned ms fs)
    (i j:Nat) (ij:i+1<j) (jb:j≤fs.length) : fixedF xs ms fs i j=none := by
 cases e:fixedF xs ms fs i j with
 | none=>rfl
 | some g=>
   obtain ⟨_,_,tg⟩:=oracle_hit e
   obtain ⟨q,kq⟩:=Option.isSome_iff_exists.mp tg
   have ex : (prescribed xs g.first g.stop ((fs.map Finished.centers).extract i j).flatten)=some g := by
     obtain ⟨l,r,_⟩:=oracle_hit e
     simpa [fixedF,bookOracle,oracle,l,r] using e
   have c:=(fixed_hit ex).2.2.1
   obtain ⟨ts,es⟩:=two_heads (fs.map Finished.centers) i j ij (by simpa using jb)
   rw [es] at c;simp only [List.getElem_map,List.flatten_cons] at c
   have a:= hardSign fs[i] g [] (fs[i+1].centers++ts.flatten)
     (by simpa using c) (trendFlag i) (h.kind i (by omega)) kq
   have b:= hardSign fs[i+1] g fs[i].centers ts.flatten
     (by simpa [List.append_assoc] using c) (trendFlag _) (h.kind (i+1) (by omega)) kq
   exact False.elim (flips i (a.trans b.symm))
end R2.WholeDeep

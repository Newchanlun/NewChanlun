import Online
import ChanLab.Proved.Tower.Prefix
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower
namespace R2.CanonDeep
theorem confirmed_cons {xs:List (Seg ℚ)} {k a j:Nat} {past:List Nat}
    (hw:winners rule k xs past a=[j]) (hc:rule.confirmed k xs past a j=true) :
    confirmedWalk rule k xs past a=j::confirmedWalk rule k xs (a::past) j := by
  rw [confirmedWalk]; split
  · rename_i b hb; rw [hw] at hb; have hb' := (List.cons.inj hb).1; subst b; simp [hc]
  · rename_i hn; exact (hn _ hw).elim
theorem confirmed_stop {xs:List (Seg ℚ)} {k a:Nat} {past:List Nat}
    (he:rule.ends k xs past a=[]) : confirmedWalk rule k xs past a=[] := by
  have hv : winners rule k xs past a=[] := by simp [winners,he]
  rw [confirmedWalk]; split
  · rename_i j hw; rw [hv] at hw; contradiction
  · rfl
theorem emittedWalk (w:Nat→E) {n h:Nat} (hh:0<h) (hw:Strict w n) (k m a:Nat)
    (ha:a+m=n) (past:List Nat) :
    confirmedWalk rule k (items (fine w) (9*n) h) past (9*a) =
      vlist m (fun j=>9*(a+j+1)) := by
  induction m generalizing a past with
  | zero=>
    apply confirmed_stop
    exact noEnds _ _ _ (by simp [items];omega)
  | succ m ih=>
    have ac:=rowAt w hh hw k a (by omega) past
    rw [confirmed_cons ac.2.2.2.2.2 ac.2.2.2.2.1,vl_succ]
    have eq:9*a+9 = 9*(a+1):=by omega
    rw [eq,ih (a+1) (by omega)]
    simp [Nat.add_left_comm,Nat.add_comm]
theorem emittedRow (w:Nat→E) {n h:Nat} (hh:0<h) (hw:Strict w n) (k:Nat) :
    0 :: confirmedRow rule k (items (fine w) (9*n) h) = marks n 9 := by
  unfold confirmedRow
  rw [show 0=9*0 from rfl,emittedWalk w hh hw k n 0 (by omega)]
  simp [marks,vl_succ,Nat.mul_comm]
theorem emittedGo (d h k fuel:Nat) (hh:0<h) (hf:d≤fuel) :
    confirmedCutsGo rule .firstSegment k (st (word d) (count d) h) fuel=rawRows d h := by
  induction d generalizing h k fuel with
  | zero=>
    cases fuel with
    | zero=>rfl
    | succ f=>
      have h0 : confirmedRow rule k (st (word 0) (count 0) h).items=[] :=
        confirmed_stop (noEnds _ _ _ (by simp [st,items,count]))
      simp [confirmedCutsGo,h0,rawRows]
  | succ d ih=>
    cases fuel with
    | zero=>omega
    | succ f=>
      have asc:=ascendRow (word d) (countPos d) hh (wordStrict d)
      let s:=st (word (d+1)) (count (d+1)) h
      have ac : 0::confirmedRow rule k s.items=marks (count d) 9 := emittedRow _ hh (wordStrict d) _
      have he:= (ascend_info _ _ _ _ asc).2
      cases hz:confirmedRow rule k s.items with
      | nil=>
        rw [hz] at ac
        have hl:=congrArg List.length ac
        simp only [List.length_cons,List.length_nil,marks,vl_len] at hl
        have:=countPos d;omega
      | cons j t=>
        rw [hz] at ac
        change confirmedCutsGo rule .firstSegment k s (f+1) = _
        change marks (count d) (9*h) = (marks (count d) 9).map (fun v=>s.raw[v]?.getD 0) at he
        have asc' : s.ascend .firstSegment _ = some (_,_) := asc
        rw [confirmedCutsGo,hz]
        dsimp only
        rw [ac,←he,asc']
        dsimp only
        rw [ih (9*h) (k+1) f (by omega) (by omega)]
        rfl
theorem emittedFinite (d:Nat) :
  ∃ (zz:Zigzag ℚ) (t:LocalCanonicalDecomp rule .firstSegment zz.val),
    zz.val.items=items (word d) (count d) 1 ∧ t.val.cuts=rawRows d 1 ∧
    confirmedCuts rule .firstSegment zz.val=t.val.cuts ∧
    ∀ base':AltSeq ℚ, zz.val.items <+: base'.items →
      ∀ (m:Nat) (row:List Nat), (t.val.cuts)[m]?=some row →
        (∃ cs,(canonicalCuts rule .firstSegment base')[m]?=some cs ∧ row <+: cs) ∧
        (∃ cs,(confirmedCuts rule .firstSegment base')[m]?=some cs ∧ row <+: cs) := by
  obtain ⟨zz,hz,t,hcuts,_,_⟩:=arbitraryCanonicalDepth d
  have hs : Stage.bottom zz.val=st (word d) (count d) 1 := by
    unfold Stage.bottom st;congr 1;rw [hz];apply List.ext_getElem (by simp [marks,items]);intro i _ _;simp [marks]
  have hcount (j:Nat) : j≤count j := by
    induction j with | zero=>decide | succ j ih=>rw [count]; have :=countPos j;omega
  have out : confirmedCuts rule .firstSegment zz.val=t.val.cuts := by
    rw [confirmedCuts,hs,hcuts]; apply emittedGo _ _ _ _ (by decide);simpa [hz,items] using hcount d
  refine ⟨zz,t,hz,hcuts,out,?_⟩
  intro base' hp m row hm
  exact confirmedCuts_stable (carryNine_interfaceLaws prm) carry_det hp m (out ▸ hm)
#print axioms emittedGo
#print axioms emittedFinite
end R2.CanonDeep

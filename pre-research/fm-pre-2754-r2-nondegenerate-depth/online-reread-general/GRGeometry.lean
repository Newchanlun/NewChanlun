import ADHistory

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Delayed R2.Whole R2.WholeDeep R2.LivePair R2.AllDepth
namespace R2.GeneralRead

def cuts (a : Table) := 0 :: a.map Prod.snd
def Fits (s : S) (a : Table) : Prop :=
  (cuts a).Pairwise (· < ·) ∧ ∀ i ∈ cuts a, i ≤ s.items.length

theorem fitsNil (s : S) : Fits s [] := by simp [Fits,cuts]
theorem cutsMono {a b : Table} (p : a <+: b) : cuts a <+: cuts b :=
  (List.prefix_cons_inj 0).mpr (p.map _)

theorem fitsSub {a b : Table} {s : S} (p : a <+: b) (v : Fits s b) : Fits s a :=
  ⟨v.1.sublist (cutsMono p).sublist, fun i hi=>v.2 i ((cutsMono p).subset hi)⟩

theorem fitsLater {s u : S} {a : Table} (v : Fits s a) (c : Compatible s u) : Fits u a :=
  ⟨v.1, fun i hi=>(v.2 i hi).trans c.1.length_le⟩

private theorem routeUp {e : Edges} {b i : Nat} {p : List Nat} (r : Route e b i p) :
    (i::p).IsChain (· < ·) := by
  induction r with
  | done => exact .singleton _
  | step h _ _ ih => exact .cons_cons h ih

private theorem pubUp {s : S} {k t : Nat} {p : List Nat} (rd : publishAt s k t=some p) :
    (0::p).Pairwise (· < ·) := by
  let ms := R2.Whole.marks rule k s.items
  change (netBank s.items ms).bind _ = _ at rd
  obtain ⟨bank,_,r⟩ := Option.bind_eq_some_iff.mp rd
  change (bank[t]?).bind _ = _ at r
  obtain ⟨u,_,r⟩ := Option.bind_eq_some_iff.mp r
  change (bank[t+1]?).bind _ = _ at r
  obtain ⟨v,_,r⟩ := Option.bind_eq_some_iff.mp r
  change (if Opp (classifyTrend u) (classifyTrend v) then solve _ (t+1) else none) = some p at r
  split at r
  · exact List.isChain_iff_pairwise.mp (routeUp (solve_best r).route)
  · contradiction

theorem offerFits (s : S) (k : Nat) : Fits s (offer k s) := by
  let ms := R2.Whole.marks rule k s.items
  change Fits s ((((publishAt s k (ms.length-3)).map _).map _).getD [])
  cases rd : publishAt s k (ms.length-3) with
  | none => exact fitsNil _
  | some p =>
    let f := fun j : Nat=>ms[j]!
    have bd (j) (hj : j∈0::p) : j<ms.length := by
      rcases List.mem_cons.mp hj with rfl|hj
      · exact Nat.zero_lt_succ _
      · exact (Nat.lt_succ_self _).trans (nextCutFits rd hj)
    have mf (j) (hj : j∈0::p) : f j=ms[j]'(bd j hj) := getElem!_pos _ _ _
    have mono := List.isChain_iff_pairwise.mp (true_bounds rule k s.items).1
    have order : ((0::p).map f).Pairwise (· < ·) := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (pubUp rd)
      intro a b ha hb lt
      rw [mf a ha,mf b hb]
      exact mono.rel_get_of_lt (a:=⟨a,_⟩) (b:=⟨b,_⟩) lt
    have eq : cuts (Scratch.WF1M9RevLive.pairs (0::p.map f)) = (0::p).map f := by
      simp only [cuts,Scratch.WF1M9RevLive.pairs,List.tail_cons]
      rw [List.map_snd_zip (by simp)]
      rfl
    change Fits s (Scratch.WF1M9RevLive.pairs (0::p.map f))
    unfold Fits; rw [eq]
    refine ⟨order,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    rw [mf _ hj]
    exact (true_bounds rule k s.items).2 _ (List.getElem_mem _)

def origin (s : S) (a : Table) := (cuts a).map fun i=>s.raw[i]?.getD 0
def segments (s : S) (a : Table) : Option (List (Seg ℚ)) :=
  ((cuts a).zip (cuts a).tail).mapM fun p=>BlockRule.coarsen s.items p.1 p.2 .firstSegment

private theorem mapRaw {s : S} {n : Nat} (g : Good n s) {a : Table} (v : Fits s a) :
    (cuts a).mapM (fun i=>s.raw[i]?)=some (origin s a) := by
  suffices ∀ l : List Nat, (∀ i ∈ l, i ≤ s.items.length) →
      l.mapM (fun i=>s.raw[i]?)=some (l.map fun i=>s.raw[i]?.getD 0) from this _ v.2
  intro l; induction l with
  | nil => intro _; rfl
  | cons i l ih =>
    intro h
    have bd := h i (by simp)
    have fit : i<s.raw.length := by rw [g.len]; omega
    simp [List.getElem?_eq_getElem fit, ih (fun j hj=>h j (by simp [hj]))]

theorem liftCert {s : S} {n : Nat} (g : Good n s) {a : Table} (v : Fits s a) (ne : a ≠ []) :
    ∃ u, liftPrefix s a=some u ∧ Good n u ∧ u.items.length=a.length ∧
      segments s a=some u.items ∧ u.raw=origin s a := by
  cases a with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨bs,co,asc,gu,len⟩ := ascend_chain .firstSegment g (List.isChain_iff_pairwise.mpr v.1) v.2
    refine ⟨_,?_,gu,by simpa using len,co,rfl⟩
    unfold liftPrefix
    rw [show (0::(x::xs).map Prod.snd).mapM (fun j=>s.raw[j]?) = some (origin s (x::xs)) from mapRaw g v]
    change (s.ascend .firstSegment (origin s (x::xs))).bind _=_
    rw [show s.ascend .firstSegment (origin s (x::xs))=_ from asc]; rfl

theorem liftMono {s t u w : S} {n m : Nat} {a b : Table}
    (gs : Good n s) (gt : Good m t) (v : Fits s a) (v' : Fits t b)
    (st : Compatible s t) (ab : a <+: b)
    (lu : liftPrefix s a=some u) (lw : liftPrefix t b=some w) :
    Compatible u w := by
  have an : a≠[] := by rintro rfl; rw [liftEmpty] at lu; contradiction
  have bn : b≠[] := by rintro rfl; rw [liftEmpty] at lw; contradiction
  obtain ⟨_,hu,_,_,seg,raw⟩ := liftCert gs v an
  obtain ⟨_,hw,_,_,seg',raw'⟩ := liftCert gt v' bn
  cases Option.some.inj (hu.symm.trans lu); cases Option.some.inj (hw.symm.trans lw)
  have cc := cutsMono ab
  refine ⟨mapM_prefix (zip_prefix cc (ab.map _)) ?_ seg seg',?_⟩
  · intro p hp
    apply coarsen_of_prefix st.1
    exact v.2 _ (List.mem_of_mem_tail (List.of_mem_zip hp).2)
  · rw [raw,raw']
    apply map_prefix cc
    intro i hi
    have endFit := v.2 _ hi
    have bound : i<s.raw.length := by rw [gs.len]; omega
    rw [getElem?_of_prefix st.2 bound]

theorem liftSame {s t : S} {n m : Nat} {a : Table}
    (gs : Good n s) (gt : Good m t) (v : Fits s a) (st : Compatible s t) :
    liftPrefix s a=liftPrefix t a := by
  by_cases e : a=[]
  · simp [e,liftEmpty]
  have v' := fitsLater v st
  obtain ⟨u,hu,gu,lu,_,_⟩ := liftCert gs v e
  obtain ⟨w,hw,gw,lw,_,_⟩ := liftCert gt v' e
  have c := liftMono gs gt v v' st (List.prefix_refl _) hu hw
  have ei := c.1.eq_of_length (lu.trans lw.symm)
  have er := c.2.eq_of_length (by rw [gu.len,gw.len,ei])
  rw [hu,hw]; cases u; cases w; congr

end R2.GeneralRead

import Chan.Defs.Limits.Liveness
import Chan.Defs.Level.NoCap
import Chan.Defs.Level.SameLevel

namespace PreTower
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level
universe u
variable {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
def winners (p : List Nat) (i : Nat) :=
  ((r.ends k xs p i).filter (fun q => r.preferred k xs p i q.1)).map Prod.fst

inductive Walk : List Nat → Nat → List Nat → Prop where
| stop {p i} : r.ends k xs p i = [] → Walk p i []
| step {p i j js} : winners r k xs p i = [j] → Walk (i::p) j js → Walk p i (j::js)

theorem walk_unique {p i a b} (ha : Walk r k xs p i a) (hb : Walk r k xs p i b) : a=b := by
  induction ha generalizing b with
  | stop h =>
    cases hb with
    | stop => rfl
    | step h' _ => simp [winners,h] at h'
  | step h _ ih =>
    cases hb with
    | stop h' => simp [winners,h'] at h
    | step h' ht =>
      rw [h] at h'
      simp only [List.cons.injEq, and_true] at h'
      subst_vars
      rw [ih ht]

theorem blocks_walk_aux (pre : List Nat) (i : Nat) (tail : List Nat)
    (h : DeterministicBlocks r k xs (pre ++ i :: tail) = true) :
    Walk r k xs pre.reverse i tail := by
  induction tail generalizing pre i with
  | nil =>
    have hh := (Bool.and_eq_true_iff.mp h).2
    have hh := List.all_eq_true.mp hh (i,pre.length) (List.mk_mem_zipIdx_iff_getElem?.mpr (by simp))
    simp at hh
    exact .stop hh
  | cons j js ih =>
    have hh := (Bool.and_eq_true_iff.mp h).2
    have hh := List.all_eq_true.mp hh (i,pre.length) (List.mk_mem_zipIdx_iff_getElem?.mpr (by simp))
    simp at hh
    apply Walk.step (j:=j) (by simpa [winners] using hh)
    simpa using ih (pre ++ [i]) j (by simpa using h)

theorem blocks_walk {marks} (h : DeterministicBlocks r k xs marks = true) :
    ∃ tail, marks = 0 :: tail ∧ Walk r k xs [] 0 tail := by
  have hh := (Bool.and_eq_true_iff.mp h).1
  cases marks with
  | nil => simp at hh
  | cons a t =>
    change decide ((a::t).head? = some 0) = true at hh
    simp at hh
    subst a
    exact ⟨t,rfl,blocks_walk_aux r k xs [] 0 t h⟩

theorem unique_local_row {a b} (ha : DeterministicBlocks r k xs a = true)
    (hb : DeterministicBlocks r k xs b = true) : a=b := by
  obtain ⟨ta,rfl,wa⟩ := blocks_walk r k xs ha
  obtain ⟨tb,rfl,wb⟩ := blocks_walk r k xs hb
  rw [walk_unique r k xs wa wb]

theorem mem_ends {p i j sc} (h : (j,sc) ∈ r.ends k xs p i) :
    i<j ∧ j≤xs.length ∧ r.rank k xs p i j = some sc := by
  obtain ⟨n,hn,hv⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hn
  split at hv
  next hp =>
    cases he : r.rank k xs p i n with
    | none => simp [he] at hv
    | some v => simp [he] at hv; obtain ⟨rfl,rfl⟩ := hv; exact ⟨hp,by omega,he⟩
  next => simp at hv

theorem winner_mem {p i j} (h : winners r k xs p i = [j]) :
    ∃ sc, (j,sc) ∈ r.ends k xs p i := by
  have hj : j ∈ winners r k xs p i := by simp [h]
  obtain ⟨⟨a,sc⟩,hm,eq⟩ := List.mem_map.mp hj
  subst j
  exact ⟨sc,(List.mem_filter.mp hm).1⟩

theorem walk_exists (hd : DeterministicRule r) (p : List Nat) (i : Nat) :
    ∃ tail, Walk r k xs p i tail := by
  by_cases he : r.ends k xs p i = []
  · exact ⟨[],.stop he⟩
  · have hl : (winners r k xs p i).length = 1 := by simpa [winners] using hd k xs p i he
    obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨sc,hm⟩ := winner_mem r k xs hj
    have ⟨hij,hjlen,_⟩ := mem_ends r k xs hm
    obtain ⟨tail,ht⟩ := walk_exists hd (i::p) j
    exact ⟨j::tail,.step hj ht⟩
termination_by xs.length-i

#print axioms unique_local_row
#print axioms walk_exists
variable {dir : CoarseDirPolicy}
theorem ascend_info (s : Stage P) (row lc : List Nat) (up : Stage P)
    (h : s.ascend dir row = some (lc,up)) :
    2≤lc.length ∧ row=lc.map (fun i => s.raw[i]?.getD 0) := by
  unfold Stage.ascend at h
  split at h
  · contradiction
  · rename_i good
    simp at good
    let cuts := row.map (fun j => s.raw.idxOf j)
    change ((cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 dir)).bind
      (fun bs => some (cuts,Stage.mk bs row)) = some (lc,up) at h
    generalize he : (cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 dir) = v at h
    cases v with
    | none => contradiction
    | some bs =>
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      constructor
      · simpa [cuts] using good.1
      · simp only [cuts,List.map_map]
        symm
        conv_rhs => rw [← List.map_id (l := row)]
        apply List.map_congr_left
        intro j hj
        have hm : j ∈ s.raw := by simpa using good.2 j hj
        simp [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm), List.getElem_idxOf]

inductive Run (dir : CoarseDirPolicy) : Nat → Stage P → List (List Nat) → Prop where
| top {k s} : r.ends k s.items [] 0 = [] → Run dir k s []
| next {k s row tail lc up} : s.ascend dir row = some (lc,up) →
    DeterministicBlocks r k s.items lc = true → Run dir (k+1) up tail → Run dir k s (row::tail)

theorem initial_nonempty {s : Stage P} {row lc up}
    (hs : s.ascend dir row = some (lc,up)) (hc : DeterministicBlocks r k s.items lc = true) :
    r.ends k s.items [] 0 ≠ [] := by
  obtain ⟨t,rfl,w⟩ := blocks_walk r k s.items hc
  have hl := (ascend_info s row _ up hs).1
  cases w with
  | stop => simp at hl
  | step h _ => intro e; simp [winners,e] at h

theorem run_unique {k : Nat} {s : Stage P} {a b}
    (ha : Run r dir k s a) (hb : Run r dir k s b) : a=b := by
  induction ha generalizing b with
  | top e =>
    cases hb with
    | top => rfl
    | next hs hc _ => exact False.elim (initial_nonempty r _ hs hc e)
  | next hs hc _ ih =>
    cases hb with
    | top e => exact False.elim (initial_nonempty r _ hs hc e)
    | next hs' hc' ht' =>
      have ec := unique_local_row r _ _ hc hc'
      subst_vars
      have er := (ascend_info _ _ _ _ hs).2.trans (ascend_info _ _ _ _ hs').2.symm
      subst_vars
      rw [hs] at hs'
      simp at hs'
      subst_vars
      rw [ih ht']

theorem run_of_realize {s top : Stage P} {rows lv} (hr : realize dir s rows = some (lv,top))
    (hrows : (lv.zipIdx k).all (fun e => DeterministicBlocks r e.2 e.1.1.items e.1.2) = true)
    (htop : (List.range top.items.length).all (fun i => (r.ends (k+lv.length) top.items [] i).isEmpty) = true) :
    Run r dir k s rows := by
  induction rows generalizing k s lv with
  | nil =>
    simp [realize] at hr
    obtain ⟨rfl,rfl⟩ := hr
    apply Run.top
    by_cases hl : 0 < s.items.length
    · simpa using List.all_eq_true.mp htop 0 (List.mem_range.mpr hl)
    · by_contra hn
      obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hn
      have := mem_ends r k s.items (p:=[]) (i:=0) (j:=p.1) (sc:=p.2) hp
      omega
  | cons row rows ih =>
    simp only [realize] at hr
    cases h : s.ascend dir row with
    | none => simp [h] at hr
    | some pair =>
      obtain ⟨lc,up⟩ := pair
      cases e : realize dir up rows with
      | none => simp [h,e] at hr
      | some pair =>
        obtain ⟨lv',top'⟩ := pair
        simp [h,e] at hr
        obtain ⟨rfl,rfl⟩ := hr
        simp only [List.zipIdx_cons,List.all_cons,Bool.and_eq_true_iff] at hrows
        exact .next h hrows.1 (ih (k+1) e hrows.2 (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htop))

theorem run_of_canonical {base : AltSeq P} (t : LevelTower r dir base) (hc : IsLocalCanonical t = true) :
    Run r dir 0 (Stage.bottom base) t.cuts := by
  unfold IsLocalCanonical LevelTower.stages? at hc
  split at hc
  · contradiction
  · rename_i lv top he
    exact run_of_realize r 0 he (Bool.and_eq_true_iff.mp hc).1 (by simpa using (Bool.and_eq_true_iff.mp hc).2)

theorem sameCuts_of_local {base : AltSeq P} (a b : LocalCanonicalDecomp r dir base) :
    a.val.sameCuts b.val := run_unique r (run_of_canonical r _ a.property.2) (run_of_canonical r _ b.property.2)

#print axioms sameCuts_of_local
end PreTower

namespace PreTower
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Path
universe v
variable {P : Type v} [LinearOrder P] (r : BlockRule.{v}) (k : Nat) (xs : List (Seg P))
def blockTest (marks : List Nat) (p : Nat × Nat) : Bool :=
  let past := (marks.take p.2).reverse
  match marks[p.2+1]? with
  | some j => decide (winners r k xs past p.1 = [j])
  | none => (r.ends k xs past p.1).isEmpty

theorem walk_checks (pre : List Nat) {i tail}
    (w : Walk r k xs pre.reverse i tail) :
    ((i::tail).zipIdx pre.length).all (blockTest r k xs (pre++i::tail)) = true := by
  induction tail generalizing pre i with
  | nil => cases w with | stop h => simp [blockTest,h]
  | cons j js ih =>
    cases w with
    | step h ht =>
      simp only [List.zipIdx_cons,List.all_cons,Bool.and_eq_true_iff]
      refine ⟨by simpa [blockTest] using h, ?_⟩
      simpa using ih (pre++[i]) (by simpa using ht)

theorem blocks_of_walk {tail} (w : Walk r k xs [] 0 tail) :
    DeterministicBlocks r k xs (0::tail) = true := by
  exact Bool.and_eq_true_iff.mpr ⟨rfl,walk_checks r k xs [] w⟩

theorem min3_of_laws (h : InterfaceLaws r) {p i j sc} (hr : r.rank k xs p i j = some sc) :
    i+3 ≤ j := by
  have hw := h k xs xs (⟨id,fun _ _ => Iff.rfl⟩ : OrderEmb P P) p i j
  simp only [checkStageInterfaceLaws, Bool.and_eq_true_iff] at hw
  have hseed := hw.1.1.1.2
  simp [hr] at hseed
  exact hseed.1

theorem walk_size {p i tail} (w : Walk r k xs p i tail)
    (step3 : ∀ p i j sc, r.rank k xs p i j = some sc → i+3≤j) (hi : i≤xs.length) :
    i + 3*tail.length ≤ xs.length := by
  induction w with
  | stop => simpa using hi
  | step h _ ih =>
    obtain ⟨sc,hm⟩ := winner_mem r k xs h
    obtain ⟨_,hb,hr⟩ := mem_ends r k xs hm
    have := step3 _ _ _ _ hr
    have := ih hb
    simp only [List.length_cons]
    omega
variable (dir : CoarseDirPolicy)
theorem coarsen_exists {i j : Nat} (hij : i<j) (hj : j≤xs.length) :
    ∃ v, BlockRule.coarsen xs i j dir = some v := by
  have hn : xs.extract i j ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp [List.extract] at hl
    omega
  unfold BlockRule.coarsen
  simp only [hij, hj, true_and, ↓reduceIte]
  cases e : xs.extract i j with
  | nil => contradiction
  | cons a tail => exact ⟨_,rfl⟩

theorem walk_geometry {p i tail} (w : Walk r k xs p i tail) (hi : i≤xs.length) :
    (i::tail).IsChain (· < ·) ∧ (∀ a ∈ i::tail, a≤xs.length) ∧
    ∃ bs, (((i::tail).zip tail).mapM (fun edge => BlockRule.coarsen xs edge.1 edge.2 dir)) = some bs ∧ bs.length=tail.length := by
  induction w with
  | stop => exact ⟨.singleton _,by simpa,[],rfl,rfl⟩
  | @step p i j js h _ ih =>
    obtain ⟨v,hm⟩ := winner_mem r k xs h
    obtain ⟨lt,bound,_⟩ := mem_ends r k xs hm
    obtain ⟨chain,all,bs,eq,len⟩ := ih bound
    obtain ⟨b,hb⟩ := coarsen_exists xs dir lt bound
    exact ⟨.cons_cons lt chain,by simpa using And.intro hi all,b::bs,by simp [hb,eq],by simp [len]⟩

theorem rank_valid {cuts : List Nat} (hc : DeterministicBlocks r k xs cuts = true) :
    (cuts.zip cuts.tail).zipIdx.all (fun e => (r.rank k xs (cuts.take e.2).reverse e.1.1 e.1.2).isSome) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨⟨i,j⟩,n⟩ h
  have hz := List.mk_mem_zipIdx_iff_getElem?.mp h
  obtain ⟨hi,hj⟩ := List.getElem?_zip_eq_some.mp hz
  have hb := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 (i,n) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  have hj' : cuts[n+1]? = some j := by simpa using hj
  change (match cuts[n+1]? with | some l => decide (winners r k xs (cuts.take n).reverse i = [l]) | none => _) = true at hb
  simp only [hj',decide_eq_true_eq] at hb
  obtain ⟨sc,hs⟩ := winner_mem r k xs hb
  simp [(mem_ends r k xs hs).2.2]
structure Good (bound : Nat) (s : Stage P) : Prop where
  starts : s.raw[0]? = some 0
  len : s.raw.length = s.items.length+1
  sorted : s.raw.Pairwise (· < ·)
  bounded : ∀ a ∈ s.raw, a≤bound

theorem lift_row {s : Stage P} {n : Nat} (g : Good n s) {j js}
    (w : Walk r k s.items [] 0 (j::js)) :
    ∃ (row : CutChain n) (up : Stage P), row.anchoredZero ∧ (∀ x ∈ row.marks,x∈s.raw) ∧
    s.ascend dir row.marks = some (0::j::js,up) ∧ Good n up ∧ up.raw=row.marks ∧ up.items.length=(j::js).length := by
  let lc := 0::j::js
  let f := fun (i : Nat) => s.raw[i]?.getD 0
  obtain ⟨ch,bounds,bs,eq,hb⟩ := walk_geometry r k s.items dir w (Nat.zero_le _)
  have inside (i) (hi : i ∈ lc) : i<s.raw.length := by rw [g.len]; have := bounds i hi; omega
  have fe (i) (hi : i∈lc) : f i = s.raw[i]'(inside i hi) := by simp [f,List.getElem?_eq_getElem (inside i hi)]
  have nd : s.raw.Nodup := g.sorted.imp (fun h => Nat.ne_of_lt h)
  have fi (i) (hi : i∈lc) : s.raw.idxOf (f i) = i := by rw [fe i hi]; exact nd.idxOf_getElem _ _
  have sub (a) (ha : a∈lc.map f) : a∈s.raw := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [fe i hi]; exact List.getElem_mem _
  have f0 : f 0 = 0 := by simp [f,g.starts]
  have sr : (lc.map f).IsChain (· < ·) := by
    apply (List.isChain_map f).mpr
    exact ch.imp_of_mem_imp fun a b ha hb' lt => by
      rw [fe a ha,fe b hb']; exact g.sorted.rel_get_of_lt lt
  let row : CutChain n := ⟨lc.map f,by simp [lc],sr,fun a ha => g.bounded a (sub a ha)⟩
  let up : Stage P := ⟨bs,row.marks⟩
  have rd : row.marks = lc.map f := rfl
  have inv : row.marks.map (fun x => s.raw.idxOf x) = lc := by
    rw [rd,List.map_map]
    conv_rhs => rw [← List.map_id lc]
    exact List.map_congr_left fi
  have an : row.anchoredZero := by simp [CutChain.anchoredZero,rd,lc,f0]
  have len : row.marks.length=lc.length := by simp [rd]
  have ha : s.ascend dir row.marks = some (lc,up) := by
    have al : row.marks.all (fun x => s.raw.contains x) = true :=
      List.all_eq_true.mpr (by intro x hx; simpa using sub x hx)
    have gn : (row.marks.length < 2) = False := by simp [len,lc]
    unfold Stage.ascend
    simp only [gn,decide_false,al,Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte,inv]
    change ((List.mapM _ ((0::j::js).zip (j::js))) : Option (List (Seg P))).bind _ = _
    rw [eq]
    rfl
  exact ⟨row,up,an,sub,ha,⟨by simp [up,rd,lc,f0],by simp [up,len,lc,hb],
    List.isChain_iff_pairwise.mp sr, row.bounded⟩,rfl,hb⟩
inductive Fit {n : Nat} : List Nat → List (CutChain n) → Prop where
| nil {raw} : Fit raw []
| cons {raw row rest} : row.anchoredZero → (∀ i ∈ row.marks, i∈raw) → Fit row.marks rest → Fit raw (row::rest)

theorem Fit.anch {n} {raw} {rows : List (CutChain n)} (f : Fit raw rows) :
    ∀ row ∈ rows,row.anchoredZero := by
  induction f with
  | nil => simp
  | cons ha _ _ ih => simpa using And.intro ha ih

theorem Fit.nest {n} {raw} {rows : List (CutChain n)} (f : Fit raw rows) :
    ∀ p ∈ rows.zip rows.tail,∀ j∈p.2.marks,j∈p.1.marks := by
  induction f with
  | nil => simp
  | @cons raw row rest ha _ ht ih =>
    cases rest with
    | nil => simp
    | cons b rs =>
      cases ht with
      | cons _ sub _ => simpa using And.intro sub ih

abbrev okR (e : (Stage P × List Nat) × Nat) := DeterministicBlocks r e.2 e.1.1.items e.1.2
abbrev okV (e : (Stage P × List Nat) × Nat) :=
  (e.1.2.zip e.1.2.tail).zipIdx.all fun p => (r.rank e.2 e.1.1.items (e.1.2.take p.2).reverse p.1.1 p.1.2).isSome

def Reach (n : Nat) (s : Stage P) (k : Nat) : Prop := ∃ (rows : List (CutChain n)) (lv : List (Stage P × List Nat)) (top : Stage P),
    Fit s.raw rows ∧ realize dir s (rows.map CutChain.marks) = some (lv,top) ∧
    (lv.zipIdx k).all (okR r) = true ∧ (lv.zipIdx k).all (okV r) = true ∧
    (List.range top.items.length).all (fun i => (r.ends (k+lv.length) top.items [] i).isEmpty) = true

theorem construct {n : Nat} (s : Stage P) (k : Nat) (g : Good n s) (hd : DeterministicRule r)
    (ht : ∀ (k : Nat) (xs : List (Seg P)), r.ends k xs [] 0 = [] → ∀ i, r.ends k xs [] i = [])
    (hmin : ∀ (k : Nat) (xs : List (Seg P)) p i j sc, r.rank k xs p i j = some sc → i+3≤j) :
    Reach r dir n s k := by
  obtain ⟨tail,w⟩ := walk_exists r k s.items hd [] 0
  cases tail with
  | nil =>
    cases w with
    | stop he =>
      exact ⟨[],[],s,.nil,rfl,rfl,rfl,List.all_eq_true.mpr (by intro i _; simp [ht k s.items he i])⟩
  | cons j js =>
    obtain ⟨row,up,anch,sub,asc,good,raw,len⟩ := lift_row r k dir g w
    have sz := walk_size r k s.items w (hmin k s.items) (Nat.zero_le _)
    have smaller : up.items.length<s.items.length := by rw [len]; simp at sz ⊢; omega
    obtain ⟨rows,lv,top,fit,real,det,valid,done⟩ := construct up (k+1) good hd ht hmin
    have chk := blocks_of_walk r k s.items w
    refine ⟨row::rows,(s,0::j::js)::lv,top,.cons anch sub (raw ▸ fit),?_,?_,?_,?_⟩
    · simp [realize,asc,real]
    · exact Bool.and_eq_true_iff.mpr ⟨chk,det⟩
    · exact Bool.and_eq_true_iff.mpr ⟨rank_valid r k s.items chk,valid⟩
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using done
termination_by s.items.length

theorem g3 {base : AltSeq P} (hd : DeterministicRule r)
    (ht : ∀ (k : Nat) (xs : List (Seg P)), r.ends k xs [] 0 = [] → ∀ i,r.ends k xs [] i = [])
    (hmin : ∀ (k : Nat) (xs : List (Seg P)) p i j sc, r.rank k xs p i j = some sc → i+3≤j) :
    ∃ a : LocalCanonicalDecomp r dir base, ∀ b : LocalCanonicalDecomp r dir base, a.val.sameCuts b.val := by
  have gb : Good base.items.length (Stage.bottom base) := by
    constructor <;> simp [Stage.bottom,List.pairwise_lt_range]; omega
  obtain ⟨rows,lv,top,fit,he,det,valid,htop⟩ := construct r dir (Stage.bottom base) 0 gb hd ht hmin
  let t : LevelTower r dir base := ⟨⟨rows,fit.nest⟩,fit.anch,by simp [he]⟩
  have st : t.stages? = some (lv,top) := he
  have vt : ValidDecomp t = true := by simpa [ValidDecomp,st] using valid
  have ct : IsLocalCanonical t = true := by
    simp only [IsLocalCanonical,st,Bool.and_eq_true_iff]
    exact ⟨det,by simpa using htop⟩
  exact ⟨⟨t,vt,ct⟩,fun b => sameCuts_of_local r _ b⟩

#print axioms g3
inductive Trace (dir : CoarseDirPolicy) : Nat → Stage P → List (List Nat) → Prop where
| top {k s} : (∀ i < s.items.length, r.ends k s.items [] i=[]) → Trace dir k s []
| next {k s row rest j js up} : Walk r k s.items [] 0 (j::js) →
    s.ascend dir row = some (0::j::js,up) → Trace dir (k+1) up rest → Trace dir k s (row::rest)

theorem trace_of_realize {s top : Stage P} {rows lv} (hr : realize dir s rows = some (lv,top))
    (hrows : (lv.zipIdx k).all (okR r) = true)
    (htop : (List.range top.items.length).all (fun i => (r.ends (k+lv.length) top.items [] i).isEmpty) = true) :
    Trace r dir k s rows := by
  induction rows generalizing k s lv with
  | nil =>
    simp [realize] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact .top (by intro i hi; simpa using List.all_eq_true.mp htop i (List.mem_range.mpr hi))
  | cons row rest ih =>
    cases h : s.ascend dir row with
    | none => simp [realize,h] at hr
    | some v =>
      obtain ⟨lc,up⟩ := v
      cases e : realize dir up rest with
      | none => simp [realize,h,e] at hr
      | some v =>
        obtain ⟨lv',top'⟩ := v
        simp [realize,h,e] at hr
        obtain ⟨rfl,rfl⟩ := hr
        obtain ⟨hc,hr'⟩ := Bool.and_eq_true_iff.mp hrows
        obtain ⟨t,rfl,w⟩ := blocks_walk r k s.items hc
        have len := (ascend_info _ _ _ _ h).1
        cases t with
        | nil => simp at len
        | cons j js =>
          exact .next w h (ih (k+1) e hr' (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using htop))

theorem pack_trace {n k} {s : Stage P} {cuts} (tr : Trace r dir k s cuts) (g : Good n s) :
    ∃ (rows : List (CutChain n)) (lv : List (Stage P × List Nat)) (top : Stage P),
      rows.map CutChain.marks = cuts ∧ Fit s.raw rows ∧ realize dir s cuts = some (lv,top) ∧
      (lv.zipIdx k).all (okR r) = true ∧ (lv.zipIdx k).all (okV r) = true ∧
      (List.range top.items.length).all (fun i => (r.ends (k+lv.length) top.items [] i).isEmpty) = true := by
  induction tr with
  | top h =>
    exact ⟨[],[],_,rfl,.nil,rfl,rfl,rfl,List.all_eq_true.mpr (by intro i hi; simp [h i (List.mem_range.mp hi)])⟩
  | next w asc _ ih =>
    obtain ⟨row,u,anch,sub,ha,gu,raw,_⟩ := lift_row r _ dir g w
    have er := (ascend_info _ _ _ _ asc).2.trans (ascend_info _ _ _ _ ha).2.symm
    subst_vars
    rw [ha] at asc
    simp at asc
    subst_vars
    obtain ⟨rs,lv,t,eq,ft,real,det,valid,ht⟩ := ih gu
    have chk := blocks_of_walk r _ _ w
    exact ⟨row::rs,(_,_)::lv,t,by simp [eq],.cons anch sub (raw ▸ ft),by simp [realize,ha,real],
      Bool.and_eq_true_iff.mpr ⟨chk,det⟩,Bool.and_eq_true_iff.mpr ⟨rank_valid r _ _ chk,valid⟩,
      by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht⟩

theorem g2 {base : AltSeq P} (cuts : List (List Nat)) :
    (∃ t : LocalCanonicalDecomp r dir base,t.val.cuts = cuts) ↔ Trace r dir 0 (Stage.bottom base) cuts := by
  constructor
  · rintro ⟨⟨t,_,h⟩,rfl⟩
    change IsLocalCanonical t = true at h
    unfold IsLocalCanonical LevelTower.stages? at h
    split at h
    · contradiction
    · rename_i lv top he
      exact trace_of_realize r 0 dir he (Bool.and_eq_true_iff.mp h).1 (by simpa using (Bool.and_eq_true_iff.mp h).2)
  · intro tr
    have gb : Good base.items.length (Stage.bottom base) := by
      constructor <;> simp [Stage.bottom,List.pairwise_lt_range]; omega
    obtain ⟨rows,lv,top,eq,fit,he,det,valid,ht⟩ := pack_trace r dir tr gb
    subst cuts
    let t : LevelTower r dir base := ⟨⟨rows,fit.nest⟩,fit.anch,by simp [he]⟩
    have st : t.stages? = some (lv,top) := he
    exact ⟨⟨t,by simpa [ValidDecomp,st] using valid,by
      change IsLocalCanonical t = true
      simp only [IsLocalCanonical,st,Bool.and_eq_true_iff]
      exact ⟨det,by simpa using ht⟩⟩,rfl⟩

theorem localSpec (extract : History P → AltSeq P) (hd : DeterministicRule r)
    (ht : ∀ (k : Nat) (xs : List (Seg P)), r.ends k xs [] 0 = [] → ∀ i,r.ends k xs [] i = []) :
    Chan.Defs.Limits.CanonicalUniqueSpec r dir extract (fun _ t => IsLocalCanonical t = true) := by
  intro laws h
  exact g3 r dir hd ht (fun k xs _ _ _ _ eq => min3_of_laws r k xs laws eq)

#print axioms g2
#print axioms localSpec
end PreTower

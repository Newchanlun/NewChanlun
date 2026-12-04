import ChanExplore.Absorb

namespace FM33.Absorb
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

theorem pen_sep (p : Pen P) :
    p.start.pivot.kind ≠ p.stop.pivot.kind ∧ p.start.pivot.first+3 ≤ p.stop.pivot.first :=
  p.stop.separated p.start.pivot (by simp [p.linked])
#print axioms pen_sep

theorem dir_next {a b : Pen P} (h : links a b) : a.dir ≠ b.dir := by
  obtain ⟨hn,_⟩ := pen_sep a
  change a.stop.pivot = b.start.pivot at h
  rw [h] at hn
  cases ha : a.start.pivot.kind <;> cases hb : b.start.pivot.kind <;> simp_all [Pen.dir]
#print axioms dir_next

theorem other_dir {a b d : Dir} (h : a ≠ b) (hd : a ≠ d) : b = d := by
  cases a <;> cases b <;> cases d <;> simp_all
#print axioms other_dir

theorem lift_stop (d : Dir) (a b : P) (h : advances d.flip a b ≠ true) :
    (if advances d a b then b else a) = b := by
  cases d <;> simp_all [advances,Dir.flip] <;> grind
#print axioms lift_stop

/-- 以当前反向笔 a 为锚。最后一次并入是 b，紧随它的是 s 和确认笔 t。 -/
theorem locate (d : Dir) (tip : P) (a : Pen P) (xs : List (Pen P)) (i k : Nat)
    (ch : (a::xs).IsChain links) (ha : a.dir ≠ d) (nt : noTie d tip xs)
    (hit : fracIdx d tip a.stop.pivot.extreme (i+1) xs = some k) :
    ∃ (pre : List (Pen P)) (b s t : Pen P) (tail : List (Pen P)),
      a::xs = pre ++ b::s::t::tail ∧ k = i+pre.length+2 ∧
      mark d tip a.stop.pivot.extreme (i+1) i (xs.take (k-i)) = i+pre.length ∧
      a.start.pivot.first ≤ b.start.pivot.first ∧ b.dir = a.dir ∧
      (b = a ∨ advances d tip b.stop.pivot.extreme = false) ∧
      mainIdx d tip b.stop.pivot.extreme 1 (s::t::tail) = some 2 := by
  induction xs using List.twoStepInduction generalizing a i with
  | nil => simp [fracIdx] at hit
  | singleton s =>
    have hs := other_dir (dir_next (List.isChain_cons_cons.mp ch).1) ha
    simp [fracIdx,hs] at hit
  | cons_cons s t tail ih _ =>
    obtain ⟨has,hst⟩ := List.isChain_cons_cons.mp ch
    obtain ⟨hst,htail⟩ := List.isChain_cons_cons.mp hst
    have hs := other_dir (dir_next has) ha
    have ht : t.dir ≠ d := by simpa [hs,ne_comm] using dir_next hst
    have teq : t.dir = a.dir := by cases ea : a.dir <;> cases et : t.dir <;> cases d <;> simp_all
    have nt' := nt t (by simp) ht
    by_cases c : advances d tip s.stop.pivot.extreme = true
    · simp [fracIdx,c] at hit
    by_cases e : advances d tip t.stop.pivot.extreme = true
    · simp [fracIdx,c,e,hs] at hit
    by_cases br : advances d.flip a.stop.pivot.extreme t.stop.pivot.extreme = true
    · have hk : i+2 = k := by simpa [fracIdx,c,e,hs,ht,nt',br] using hit
      subst k
      exact ⟨[],a,s,t,tail,rfl,by simp,by simp [mark,hs,ht,nt',br],le_rfl,rfl,Or.inl rfl,
        by simp [mainIdx,c,e,hs,ht,br]⟩
    · have hrec : fracIdx d tip t.stop.pivot.extreme (i+2+1) tail = some k := by
        simpa [fracIdx,c,e,hs,ht,nt',br,lift_stop d _ _ br] using hit
      obtain ⟨pre,b,u,v,z,eq,hk,hm,hle,hd,hcap,hmn⟩ :=
        ih t (i+2) htail ht (fun p hp => nt p (by simp [hp])) hrec
      have le : a.start.pivot.first ≤ t.start.pivot.first := by
        have e1 := (pen_sep a).2; have e2 := (pen_sep s).2
        change a.stop.pivot = s.start.pivot at has
        change s.stop.pivot = t.start.pivot at hst
        rw [has] at e1; rw [hst] at e2; omega
      refine ⟨a::s::pre,b,u,v,z,by simp [eq],by simp; omega,?_,le.trans hle,hd.trans teq,Or.inr (hcap.elim (fun h => h ▸ Bool.eq_false_iff.mpr e) id),hmn⟩
      rw [show k-i = (k-(i+2))+2 by omega]
      simp only [List.take_succ_cons]; simp [mark,hs,ht,nt',br]; rw [hm]; omega
#print axioms locate


theorem splice_ready (f b : Pen P) (hd : b.dir = f.dir)
    (le : f.start.pivot.first ≤ b.start.pivot.first) :
    ∃ g, splice? f b = some g ∧ g.start = f.start ∧ g.stop.pivot = b.stop.pivot := by
  have hk : f.start.pivot.kind = b.start.pivot.kind := by
    cases e : f.start.pivot.kind <;> cases j : b.start.pivot.kind <;> simp_all [Pen.dir]
  obtain ⟨hne,hsep⟩ := pen_sep b
  have h : f.start.pivot.kind ≠ b.stop.pivot.kind ∧ f.start.pivot.first+3 ≤ b.stop.pivot.first :=
    ⟨hk ▸ hne,by omega⟩
  simp [splice?,h]
#print axioms splice_ready

/-- cutAt 的实际首笔与 locate 的最后反向笔共用止分型。 -/
theorem cut_located (d : Dir) (f b s t : Pen P) (xs pre tail : List (Pen P)) (k : Nat)
    (eq : f::xs = pre ++ b::s::t::tail)
    (hm : mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = pre.length)
    (le : f.start.pivot.first ≤ b.start.pivot.first) (hd : b.dir = f.dir) :
    ∃ c, cutAt d f xs k = some c ∧ c.extra = pre.length ∧
      c.head.start = f.start ∧ c.head.stop.pivot = b.stop.pivot := by
  cases pre with
  | nil =>
    simp at eq
    cases eq.1
    exact ⟨⟨f,0⟩,by simp [cutAt,hm],rfl,rfl,rfl⟩
  | cons a ps =>
    obtain ⟨g,hg,ha,hb⟩ := splice_ready f b hd le
    have idx : (f::xs)[(a::ps).length]? = some b := by rw [eq]; simp
    change xs[ps.length]? = some b at idx
    exact ⟨⟨g,(a::ps).length⟩,by simp [cutAt,hm,idx,hg],rfl,ha,hb⟩
#print axioms cut_located

theorem A1_forward (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d) (nt : noTie d f.start.pivot.extreme xs)
    (hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ c, reduce d f xs = some c ∧ k = c.extra+2 ∧
      mainIdx d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra) = some 2 ∧
      ∃ t, (c.apply xs)[2]? = some t ∧ (f::xs)[k]? = some t := by
  obtain ⟨pre,b,s,t,z,eq,hk,hm,hle,hd,_,hmain⟩ := locate d _ f xs 0 k ch hr nt hit
  simp at hk hm
  obtain ⟨c,cut,ex,ha,hb⟩ := cut_located d f b s t xs pre z k eq hm hle hd
  have drop : xs.drop pre.length = s::t::z := by
    have h := congrArg (List.drop (pre.length+1)) eq
    simpa [List.drop_append,List.drop_eq_nil_of_le (show pre.length ≤ pre.length+1 by omega)] using h
  refine ⟨c,by simp [reduce,hit,cut],by omega,by simpa [ex,ha,hb,drop] using hmain,t,?_,?_⟩
  · simp [Cut.apply,ex,drop]
  · rw [eq,hk,List.getElem?_append_right (by omega)]; simp
#print axioms A1_forward

theorem idx_shift (d : Dir) (t b : P) (xs : List (Pen P)) (i : Nat) :
    mainIdx d t b (i+1) xs = (mainIdx d t b i xs).map Nat.succ ∧
    fracIdx d t b (i+1) xs = (fracIdx d t b i xs).map Nat.succ := by
  induction xs generalizing i b with
  | nil => simp [mainIdx,fracIdx]
  | cons a as ih =>
    constructor
    · simp only [mainIdx]; split_ifs <;> simp [ih]
    · simp only [fracIdx]; split_ifs <;> simp [ih]
#print axioms idx_shift

/-- 无命中时 reduce 是恒等；逆向不是“先给一个分型命中”的条件命题。 -/
theorem A1_reverse (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P) (j : Nat)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d) (nt : noTie d f.start.pivot.extreme xs)
    (rc : reduce d f xs = some c)
    (main : mainIdx d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra) = some j) :
    j = 2 ∧ fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some (c.extra+j) := by
  cases h : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs with
  | some k =>
    obtain ⟨c',r,hk,m,_⟩ := A1_forward d f xs k ch hr nt h
    rw [rc] at r; cases r; rw [main] at m; cases m; simp [hk]
  | none =>
    simp [reduce,h] at rc
    subst c
    simp at main
    obtain ⟨m,hm,_⟩ := Option.map_eq_some_iff.mp ((idx_shift d _ _ xs 0).1.symm.trans main)
    obtain ⟨u,_,hu⟩ := T3 d _ _ xs m nt hm
    rw [(idx_shift d _ _ xs 0).2,hu] at h
    contradiction
#print axioms A1_reverse

theorem cap_fits (d : Dir) (p : Pen P) :
    fits d p ↔ advances d p.start.pivot.extreme p.stop.pivot.extreme = false := by
  cases d <;> simp [fits,near,far,Pen.range,advances]
#print axioms cap_fits

theorem A2 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P)
    (ch : (f::xs).IsChain links) (hg : geometry d (f::xs)) (hr : f.dir ≠ d)
    (nt : noTie d f.start.pivot.extreme xs) (rc : reduce d f xs = some c) :
    (c.apply xs).IsChain links ∧ geometry d (c.apply xs) ∧ c.head.dir = f.dir := by
  cases hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs with
  | none =>
    simp [reduce,hit] at rc
    subst c; exact ⟨by simpa [Cut.apply] using ch,by simpa [Cut.apply] using hg,rfl⟩
  | some k =>
    obtain ⟨pre,b,s,t,z,eq,_,hm,hle,hd,cap,_⟩ := locate d _ f xs 0 k ch hr nt hit
    simp at hm
    obtain ⟨c',cut,ex,hs,he⟩ := cut_located d f b s t xs pre z k eq hm hle hd
    simp [reduce,hit,cut] at rc
    subst c'
    have drop : xs.drop c.extra = s::t::z := by
      have h := congrArg (List.drop (pre.length+1)) eq
      simpa [ex,List.drop_append,List.drop_eq_nil_of_le (show pre.length ≤ pre.length+1 by omega)] using h
    have ch' := (List.isChain_append.mp (eq ▸ ch)).2.1
    have bs : links b s := (List.isChain_cons_cons.mp ch').1
    have cap' := (cap_fits d f).mp (hg f (by simp) hr)
    have hfit : fits d c.head := by
      apply (cap_fits ..).mpr
      rw [hs,he]
      exact cap.elim (fun e => e ▸ cap') id
    refine ⟨?_,?_,by simp only [Pen.dir,hs]⟩
    · rw [Cut.apply,drop,List.isChain_cons_cons]
      exact ⟨by simpa only [links,he] using bs,ch'.tail⟩
    · intro p hp rev
      rcases List.mem_cons.mp hp with rfl | h
      · exact hfit
      · exact hg p (by rw [eq]; simp [drop] at h; simp [h]) rev
#print axioms A2

/-- 按原下标依次把反向笔送入受检 pushFeature。 -/
def pushPens (d : Dir) (i : Nat) (acc : List (FeatureElem P)) : List (Pen P) → List (FeatureElem P)
  | [] => acc
  | p::xs => pushPens d (i+1) (if p.dir ≠ d then pushFeature d (elem p i) acc else acc) xs

theorem fold_before (d : Dir) (tip : P) (a : Pen P) (xs : List (Pen P)) (i k : Nat)
    (m : FeatureElem P) (hn : near d m.range = tip) (hf : far d m.range = a.stop.pivot.extreme)
    (ch : (a::xs).IsChain links) (ha : a.dir ≠ d) (nt : noTie d tip xs)
    (hg : geometry d xs) (hit : fracIdx d tip a.stop.pivot.extreme (i+1) xs = some k) :
    ∃ n, pushPens d (i+1) [m] (xs.take (k-(i+2))) = [n] ∧ near d n.range = tip ∧
      ((a::xs)[k-(i+2)]?).map (fun b => b.stop.pivot.extreme) = some (far d n.range) := by
  induction xs using List.twoStepInduction generalizing a i m with
  | nil => simp [fracIdx] at hit
  | singleton s =>
    have hs := other_dir (dir_next (List.isChain_cons_cons.mp ch).1) ha
    simp [fracIdx,hs] at hit
  | cons_cons s t tail ih _ =>
    obtain ⟨has,hst⟩ := List.isChain_cons_cons.mp ch
    obtain ⟨hst,htail⟩ := List.isChain_cons_cons.mp hst
    have hs := other_dir (dir_next has) ha
    have ht : t.dir ≠ d := by simpa [hs,ne_comm] using dir_next hst
    have nt' := nt t (by simp) ht
    by_cases c : advances d tip s.stop.pivot.extreme = true
    · simp [fracIdx,c] at hit
    by_cases e : advances d tip t.stop.pivot.extreme = true
    · simp [fracIdx,c,e,hs] at hit
    by_cases br : advances d.flip a.stop.pivot.extreme t.stop.pivot.extreme = true
    · have hk : i+2 = k := by simpa [fracIdx,c,e,hs,ht,nt',br] using hit
      subst k; exact ⟨m,by simp [pushPens],hn,by simp [hf]⟩
    · have hrec : fracIdx d tip t.stop.pivot.extreme (i+2+1) tail = some k := by
        simpa [fracIdx,c,e,hs,ht,nt',br,lift_stop d _ _ br] using hit
      obtain ⟨tn,tf⟩ := hg t (by simp) ht
      change s.stop.pivot = t.start.pivot at hst
      have cap : advances d (near d m.range) (near d (elem t (i+2)).range) = false := by
        simpa only [hn,elem,tn,← hst] using Bool.eq_false_iff.mpr c
      obtain ⟨on,off⟩ := single_step d m (elem t (i+2)) cap
      have no : rightTurn d (pushFeature d (elem t (i+2)) [m]) = false := by
        apply Bool.eq_false_iff.mpr
        intro h; exact br (by simpa only [elem,hf,tf] using (on.mp h).2)
      obtain ⟨v,hv,vn,vf⟩ := off no
      rw [hn] at vn
      simp only [liftL,hf,elem,tf,lift_stop d _ _ br] at vf
      obtain ⟨n,hp,nn,nf⟩ := ih t (i+2) v vn vf htail ht
        (fun p h => nt p (by simp [h])) (fun p h => hg p (by simp [h])) hrec
      obtain ⟨pre,_,_,_,_,_,hk,_⟩ := locate d tip t tail (i+2) k htail ht
        (fun p h => nt p (by simp [h])) hrec
      rw [show k-(i+2) = (k-(i+2+2))+2 by omega]
      exact ⟨n,by simpa [pushPens,hs,ht,hv] using hp,nn,by simpa using nf⟩
#print axioms fold_before

theorem A3 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P)
    (ch : (f::xs).IsChain links) (hg : geometry d (f::xs)) (hr : f.dir ≠ d)
    (nt : noTie d f.start.pivot.extreme xs) (rc : reduce d f xs = some c) :
    ∃ n, pushPens d 1 [elem f 0] (xs.take c.extra) = [n] ∧ n.range = c.head.range := by
  cases hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs with
  | none =>
    simp [reduce,hit] at rc; subst c; exact ⟨elem f 0,rfl,rfl⟩
  | some k =>
    obtain ⟨pre,b,s,t,z,eq,hk,hm,hle,hd,_,_⟩ := locate d _ f xs 0 k ch hr nt hit
    simp at hk hm
    obtain ⟨c',cut,ex,hs,he⟩ := cut_located d f b s t xs pre z k eq hm hle hd
    simp [reduce,hit,cut] at rc; subst c'
    obtain ⟨fn',ff⟩ := hg f (by simp) hr
    obtain ⟨n,hp,nn,nf⟩ := fold_before d _ f xs 0 k (elem f 0) fn' ff ch hr nt
      (fun p h => hg p (by simp [h])) hit
    have idx : (f::xs)[pre.length]? = some b := by rw [eq]; simp
    simp [hk,idx] at hp nf
    obtain ⟨_,geo,dir⟩ := A2 d f xs c ch hg hr nt (by simp [reduce,hit,cut])
    obtain ⟨cn,cf⟩ := geo c.head (by simp [Cut.apply]) (dir ▸ hr)
    rw [hs] at cn; rw [he] at cf
    refine ⟨n,ex ▸ hp,?_⟩
    have nEq := nn.trans cn.symm
    have fEq := nf.symm.trans cf.symm
    have ext (a b : Bar P) (hl : a.lo = b.lo) (hh : a.hi = b.hi) : a = b := by
      cases a; cases b; dsimp only at hl hh; cases hl; cases hh; rfl
    cases d <;> simp [near,far] at nEq fEq <;> apply ext <;> assumption
#print axioms A3

theorem third_fixed (d : Dir) (f s t : Pen P) (z : List (Pen P))
    (hs : s.dir = d) (ht : t.dir ≠ d) (nt : t.start.pivot.extreme ≠ f.start.pivot.extreme)
    (h : mainIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 (s::t::z) = some 2) :
    reduce d f (s::t::z) = some ⟨f,0⟩ := by
  by_cases a : advances d f.start.pivot.extreme s.stop.pivot.extreme = true
  · simp [mainIdx,a] at h
  by_cases b : advances d f.start.pivot.extreme t.stop.pivot.extreme = true
  · simp [mainIdx,a,b,hs] at h
  by_cases e : advances d.flip f.stop.pivot.extreme t.stop.pivot.extreme = true
  · simp [reduce,fracIdx,a,b,e,hs,ht,nt,cutAt,mark]
  · have late : mainIdx d f.start.pivot.extreme f.stop.pivot.extreme 3 z = some 2 := by
      simpa [mainIdx,a,b,e,hs] using h
    have := mainIdx_lower _ _ _ _ _ _ late; omega
#print axioms third_fixed

theorem A4 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d) (nt : noTie d f.start.pivot.extreme xs)
    (rc : reduce d f xs = some c) :
    reduce d c.head (xs.drop c.extra) = some ⟨c.head,0⟩ := by
  cases hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs with
  | none =>
    simp [reduce,hit] at rc; subst c; simp [reduce,hit]
  | some k =>
    obtain ⟨pre,b,s,t,z,eq,_,hm,hle,hd,_,hmn⟩ := locate d _ f xs 0 k ch hr nt hit
    simp at hm
    obtain ⟨c',cut,ex,hs,he⟩ := cut_located d f b s t xs pre z k eq hm hle hd
    simp [reduce,hit,cut] at rc; subst c'
    have drop : xs.drop c.extra = s::t::z := by
      have h := congrArg (List.drop (pre.length+1)) eq
      simpa [ex,List.drop_append,List.drop_eq_nil_of_le (show pre.length ≤ pre.length+1 by omega)] using h
    have chain := (List.isChain_append.mp (eq ▸ ch)).2.1
    have sd := other_dir (dir_next (List.isChain_cons_cons.mp chain).1) (hd ▸ hr)
    have td : t.dir ≠ d := by simpa [sd,ne_comm] using dir_next (List.isChain_cons_cons.mp chain.tail).1
    have mem : t ∈ xs.drop c.extra := by simp [drop]
    rw [drop]
    apply third_fixed _ _ _ _ _ sd td
    · rw [hs]; exact nt t (List.mem_of_mem_drop mem) td
    · simpa [hs,he] using hmn
#print axioms A4

/-- row 的确认时钟为 some 当且仅当该行来自闭段分支；保留整行，包括原坐标和段证据。 -/
def confirmedRows (rows : List (Row P)) := rows.filter (fun r => r.confirmIdx.isSome)

theorem open_empty (i carry : Nat) (ps : List (Pen P)) :
    confirmedRows (openRow i carry ps).toList = [] := by
  cases h : openRow i carry ps with
  | none => rfl
  | some r =>
    obtain ⟨n,_,hr⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨s,_,e⟩ := Option.map_eq_some_iff.mp hr
    subst r; rfl
#print axioms open_empty

theorem walk_stable (i carry f g : Nat) {xs ys : List (Pen P)}
    (hp : xs <+: ys) (fg : f ≤ g) :
    confirmedRows (walk i carry xs f) <+: confirmedRows (walk i carry ys g) := by
  induction f generalizing i carry g xs ys with
  | zero => simp [walk,confirmedRows]
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases h : winner i carry xs with
      | none => simp [walk,h,open_empty]
      | some w =>
        have pref : xs.inits <+: ys.inits := by obtain ⟨z,rfl⟩ := hp; simp
        have hy : winner i carry ys = some w := pref.findSome?_eq_some h
        have p' := (hp.drop (w.size+1)).drop w.cut.extra
        have p'' : w.cut.apply (xs.drop (w.size+1)) <+: w.cut.apply (ys.drop (w.size+1)) := by
          obtain ⟨z,hz⟩ := p'; exact ⟨z,congrArg (w.cut.head :: ·) hz⟩
        have recu := ih w.row.endVertex w.cut.extra g p'' (by omega)
        simp only [walk,h,hy]
        obtain ⟨z,hz⟩ := recu
        unfold confirmedRows at *
        simp only [List.filter_cons]
        split <;> exact ⟨z,by simp [hz]⟩
#print axioms walk_stable

theorem A5 (pens : List (Pen P)) (k start : Nat) :
    confirmedRows (trace (pens.take k) start) <+: confirmedRows (trace pens start) := by
  have hp := (List.take_prefix k pens).drop start
  exact walk_stable _ _ _ _ hp hp.length_le
#print axioms A5
end FM33.Absorb

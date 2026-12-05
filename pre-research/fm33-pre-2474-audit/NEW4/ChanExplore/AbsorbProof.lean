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

theorem not_adv_flip_iff (d : Dir) (a b : P) :
    (advances d a b = true ∨ b = a) ↔ advances d.flip a b ≠ true := by
  cases d <;> simp [advances,Dir.flip] <;> grind
#print axioms not_adv_flip_iff

theorem adv_flip_not_adv (d : Dir) (a b : P) (h : advances d.flip a b = true) :
    advances d a b = false := by
  cases d <;> simp_all [advances,Dir.flip] <;> grind
#print axioms adv_flip_not_adv

theorem fracIdx_lower (d : Dir) (t L : P) (i k : Nat) (xs : List (Pen P))
    (h : fracIdx d t L i xs = some k) : i ≤ k := by
  induction xs generalizing i L with
  | nil => contradiction
  | cons p ps ih =>
    simp only [fracIdx] at h
    split at h <;> try contradiction
    split at h
    · split at h
      · cases h; exact le_rfl
      · exact (Nat.le_succ _).trans (ih _ _ h)
    · exact (Nat.le_succ _).trans (ih _ _ h)
#print axioms fracIdx_lower

theorem fracIdx_append (d : Dir) (t L : P) (i k : Nat) (xs ys : List (Pen P))
    (h : fracIdx d t L i xs = some k) : fracIdx d t L i (xs ++ ys) = some k := by
  induction xs generalizing i L with
  | nil => contradiction
  | cons p ps ih =>
    simp only [List.cons_append,fracIdx] at h ⊢
    split at h <;> try contradiction
    rename_i c1; rw [ite_eq_right c1]
    split at h
    · rename_i c2; rw [ite_eq_left c2]
      split at h
      · rename_i c3; rw [ite_eq_left c3]; exact h
      · rename_i c3; rw [ite_eq_right c3]; exact ih _ _ h
    · rename_i c2; rw [ite_eq_right c2]; exact ih _ _ h
#print axioms fracIdx_append

theorem chain_first_le {a : Pen P} {xs : List (Pen P)} (ch : (a::xs).IsChain links) :
    ∀ p ∈ xs, a.start.pivot.first ≤ p.start.pivot.first := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨ab,tail⟩ := List.isChain_cons_cons.mp ch
    have le : a.start.pivot.first ≤ b.start.pivot.first := by
      have e := (pen_sep a).2
      change a.stop.pivot = b.start.pivot at ab
      rw [ab] at e; omega
    intro p hp
    rcases List.mem_cons.mp hp with rfl | mem
    · exact le
    · exact le.trans (ih tail p mem)
#print axioms chain_first_le

/-- 位于最后一次并入笔与命中笔之间的未并入段：反向笔均起于 tip 且止价越过当前基准 L。 -/
def skips (d : Dir) (tip L : P) (ms : List (Pen P)) : Prop :=
  ∀ p ∈ ms, advances d tip p.stop.pivot.extreme = false ∧
    (p.dir ≠ d → p.start.pivot.extreme = tip ∧ advances d.flip L p.stop.pivot.extreme = true)

theorem fracIdx_skips (d : Dir) (tip L : P) (i : Nat) (ms ys : List (Pen P))
    (hs : skips d tip L ms) :
    fracIdx d tip L i (ms ++ ys) = fracIdx d tip L (i + ms.length) ys := by
  induction ms generalizing i with
  | nil => simp
  | cons p ps ih =>
    have ⟨hp1,hp2⟩ := hs p (by simp)
    have hps : skips d tip L ps := fun q hq => hs q (by simp [hq])
    simp only [List.cons_append,fracIdx,hp1,Bool.false_eq_true,ite_false,List.length_cons]
    by_cases rev : p.dir ≠ d
    · obtain ⟨tie,br⟩ := hp2 rev
      have na := adv_flip_not_adv d L p.stop.pivot.extreme br
      rw [ite_eq_left rev,ite_eq_right (by simp [tie]),ite_eq_right (by simp [na])]
      rw [ih (i+1) hps]; congr 1; omega
    · rw [ite_eq_right rev]
      rw [ih (i+1) hps]; congr 1; omega
#print axioms fracIdx_skips

theorem mark_skips (d : Dir) (tip L : P) (i last : Nat) (ms ys : List (Pen P))
    (hs : skips d tip L ms) :
    mark d tip L i last (ms ++ ys) = mark d tip L (i + ms.length) last ys := by
  induction ms generalizing i with
  | nil => simp
  | cons p ps ih =>
    have ⟨_,hp2⟩ := hs p (by simp)
    have hps : skips d tip L ps := fun q hq => hs q (by simp [hq])
    simp only [List.cons_append,mark,List.length_cons]
    by_cases rev : p.dir ≠ d
    · obtain ⟨tie,br⟩ := hp2 rev
      have hnot : ¬(advances d L p.stop.pivot.extreme = true ∨ p.stop.pivot.extreme = L) := by
        rw [not_adv_flip_iff]; exact not_not.mpr br
      rw [ite_eq_left rev,ite_eq_right (by simp [tie]),ite_eq_right hnot]
      rw [ih (i+1) hps]; congr 1; omega
    · rw [ite_eq_right rev]
      rw [ih (i+1) hps]; congr 1; omega
#print axioms mark_skips

private theorem chain_last_link {b : Pen P} {mid xs : List (Pen P)} {s : Pen P}
    (ch : (b :: (mid ++ s :: xs)).IsChain links) :
    links ((b :: mid).getLast (by simp)) s ∧ (s :: xs).IsChain links := by
  induction mid generalizing b with
  | nil => exact List.isChain_cons_cons.mp ch
  | cons u us ih =>
    have ch' := (List.isChain_cons_cons.mp ch).2
    simpa [List.getLast_cons (List.cons_ne_nil u us)] using ih ch'

/-- 无并列前提的一般定位引理：记录最后并入笔 b'、未并入并列段 mid' 以及命中笔 t。 -/
theorem locate_aux (d : Dir) (tip : P) (b a : Pen P) (mid xs : List (Pen P)) (last k : Nat)
    (ch : (b :: (mid ++ xs)).IsChain links)
    (ha : a = (b :: mid).getLast (by simp))
    (hb : b.dir ≠ d) (ha_dir : a.dir ≠ d)
    (hsk : skips d tip b.stop.pivot.extreme mid)
    (hit : fracIdx d tip b.stop.pivot.extreme (last + mid.length + 1) xs = some k) :
    ∃ (pre : List (Pen P)) (b' : Pen P) (mid' : List (Pen P)) (s t : Pen P) (tail : List (Pen P)),
      b :: (mid ++ xs) = pre ++ b' :: (mid' ++ s :: t :: tail) ∧
      k = last + pre.length + mid'.length + 2 ∧
      mark d tip b.stop.pivot.extreme (last + mid.length + 1) last
        (xs.take (k - (last + mid.length))) = last + pre.length ∧
      b.start.pivot.first ≤ b'.start.pivot.first ∧
      b'.dir = b.dir ∧
      (b' = b ∨ advances d tip b'.stop.pivot.extreme = false) ∧
      skips d tip b'.stop.pivot.extreme mid' ∧
      advances d tip s.stop.pivot.extreme = false ∧
      advances d tip t.stop.pivot.extreme = false ∧
      s.dir = d ∧ t.dir ≠ d ∧
      t.start.pivot.extreme ≠ tip ∧
      advances d.flip b'.stop.pivot.extreme t.stop.pivot.extreme = true := by
  induction xs using List.twoStepInduction generalizing b a mid last with
  | nil => simp [fracIdx] at hit
  | singleton s =>
    have ⟨has,_⟩ := chain_last_link ch
    rw [← ha] at has
    have hs := other_dir (dir_next has) ha_dir
    simp [fracIdx,hs] at hit
  | cons_cons s t tail ih _ =>
    have ⟨has,hst_all⟩ := chain_last_link ch
    rw [← ha] at has
    obtain ⟨hst,htail⟩ := List.isChain_cons_cons.mp hst_all
    have hs := other_dir (dir_next has) ha_dir
    have ht : t.dir ≠ d := by simpa [hs,ne_comm] using dir_next hst
    have teq : t.dir = b.dir := by cases eb : b.dir <;> cases et : t.dir <;> cases d <;> simp_all
    by_cases cs : advances d tip s.stop.pivot.extreme = true
    · simp [fracIdx,cs] at hit
    have cs' : advances d tip s.stop.pivot.extreme = false := Bool.eq_false_iff.mpr cs
    by_cases ct : advances d tip t.stop.pivot.extreme = true
    · simp [fracIdx,cs,ct,hs] at hit
    have ct' : advances d tip t.stop.pivot.extreme = false := Bool.eq_false_iff.mpr ct
    by_cases hhit : t.start.pivot.extreme ≠ tip ∧
        advances d.flip b.stop.pivot.extreme t.stop.pivot.extreme = true
    · have hk : last + mid.length + 2 = k := by
        simpa [fracIdx,cs,ct,hs,ht,hhit.1,hhit.2] using hit
      subst k
      refine ⟨[],b,mid,s,t,tail,by simp,by simp,?_ ,le_rfl,rfl,Or.inl rfl,hsk,cs',ct',hs,ht,hhit.1,hhit.2⟩
      have hsub : last + mid.length + 2 - (last + mid.length) = 2 := by omega
      rw [hsub]
      simp [mark,hs,ht,hhit.1,hhit.2]
    · by_cases br : advances d.flip b.stop.pivot.extreme t.stop.pivot.extreme = true
      · have tie : t.start.pivot.extreme = tip := by
          by_contra hne; exact hhit ⟨hne,br⟩
        have na := adv_flip_not_adv d b.stop.pivot.extreme t.stop.pivot.extreme br
        have hrec : fracIdx d tip b.stop.pivot.extreme (last + (mid ++ [s,t]).length + 1) tail = some k := by
          have h1 : fracIdx d tip b.stop.pivot.extreme (last + mid.length + 1 + 1 + 1) tail = some k := by
            simpa [fracIdx,cs,ct,hs,ht,tie,na] using hit
          simpa [List.length_append,Nat.add_assoc] using h1
        have hlow := fracIdx_lower _ _ _ _ _ _ hrec
        have ch' : (b :: ((mid ++ [s,t]) ++ tail)).IsChain links := by simpa [List.append_assoc] using ch
        have ha' : t = (b :: (mid ++ [s,t])).getLast (by simp) := by
          simp [List.getLast_append_of_ne_nil]
        have hsk' : skips d tip b.stop.pivot.extreme (mid ++ [s,t]) := by
          intro p hp
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with h | rfl | rfl
          · exact hsk p h
          · exact ⟨cs',fun h => absurd hs h⟩
          · exact ⟨ct',fun _ => ⟨tie,br⟩⟩
        obtain ⟨pre,b',mid',u,v,z,eq,hk,hm,hle,hd,hcap,hsk2,hu,hv,hud,hvd,hvnt,hvbr⟩ :=
          ih b t (mid ++ [s,t]) last ch' ha' hb ht hsk' hrec
        refine ⟨pre,b',mid',u,v,z,by simpa [List.append_assoc] using eq,hk,?_ ,hle,hd,hcap,hsk2,hu,hv,hud,hvd,hvnt,hvbr⟩
        have htake : k - (last + mid.length) = (k - (last + (mid ++ [s,t]).length)) + 2 := by
          simp only [List.length_append,List.length_cons,List.length_nil] at hlow ⊢; omega
        have hnot : ¬(advances d b.stop.pivot.extreme t.stop.pivot.extreme = true ∨
            t.stop.pivot.extreme = b.stop.pivot.extreme) := by
          rw [not_adv_flip_iff]; exact not_not.mpr br
        rw [htake]; simp only [List.take_succ_cons,mark]
        rw [ite_eq_right (not_not.mpr hs),ite_eq_left ht,ite_eq_right (by simp [tie]),ite_eq_right hnot]
        simpa [List.length_append,Nat.add_assoc] using hm
      · have hrec : fracIdx d tip t.stop.pivot.extreme ((last + mid.length + 2) + ([] : List (Pen P)).length + 1) tail = some k := by
          have h1 : fracIdx d tip t.stop.pivot.extreme (last + mid.length + 1 + 1 + 1) tail = some k := by
            simpa [fracIdx,cs,ct,hs,ht,br,lift_stop d _ _ br] using hit
          simpa [Nat.add_assoc] using h1
        have hlow := fracIdx_lower _ _ _ _ _ _ hrec
        obtain ⟨pre1,b',mid',u,v,z,eq,hk,hm,hle,hd,hcap,hsk2,hu,hv,hud,hvd,hvnt,hvbr⟩ :=
          ih t t [] (last + mid.length + 2) (by simpa using htail) rfl ht ht (by intro p hp; simp at hp) hrec
        have hbt : b.start.pivot.first ≤ t.start.pivot.first :=
          chain_first_le ch t (by simp)
        have hpre_eq : b :: (mid ++ s :: t :: tail) = (b :: mid ++ [s] ++ pre1) ++ b' :: (mid' ++ u :: v :: z) := by
          have : t :: tail = pre1 ++ b' :: (mid' ++ u :: v :: z) := by simpa using eq
          simp [List.append_assoc,this]
        have hlen : (b :: mid ++ [s] ++ pre1).length = mid.length + 2 + pre1.length := by simp; omega
        have hle_b' : b.start.pivot.first ≤ b'.start.pivot.first := hbt.trans hle
        have htake : k - (last + mid.length) = (k - (last + mid.length + 2 + ([] : List (Pen P)).length)) + 2 := by
          simp at hlow ⊢; omega
        have habs : advances d b.stop.pivot.extreme t.stop.pivot.extreme = true ∨
            t.stop.pivot.extreme = b.stop.pivot.extreme := (not_adv_flip_iff d _ _).mpr br
        refine ⟨b :: mid ++ [s] ++ pre1,b',mid',u,v,z,hpre_eq,by rw [hlen]; omega,?_ ,hle_b',
          hd.trans teq,Or.inr (hcap.elim (fun h => h ▸ ct') id),hsk2,hu,hv,hud,hvd,hvnt,hvbr⟩
        rw [htake]; simp only [List.take_succ_cons,mark]
        rw [ite_eq_right (not_not.mpr hs),ite_eq_left ht,ite_eq_right (by simp [br]),ite_eq_left habs]
        have hm' : mark d tip t.stop.pivot.extreme (last + mid.length + 1 + 1 + 1) (last + mid.length + 1 + 1)
            (tail.take (k - (last + mid.length + 2 + ([] : List (Pen P)).length))) = last + mid.length + 2 + pre1.length := by
          simpa [Nat.add_assoc] using hm
        rw [hm',hlen]; omega
#print axioms locate_aux

theorem locate_all (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d)
    (hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ (pre : List (Pen P)) (b' : Pen P) (mid' : List (Pen P)) (s t : Pen P) (tail : List (Pen P)),
      f :: xs = pre ++ b' :: (mid' ++ s :: t :: tail) ∧
      k = pre.length + mid'.length + 2 ∧
      mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = pre.length ∧
      f.start.pivot.first ≤ b'.start.pivot.first ∧
      b'.dir = f.dir ∧
      (b' = f ∨ advances d f.start.pivot.extreme b'.stop.pivot.extreme = false) ∧
      skips d f.start.pivot.extreme b'.stop.pivot.extreme mid' ∧
      advances d f.start.pivot.extreme s.stop.pivot.extreme = false ∧
      advances d f.start.pivot.extreme t.stop.pivot.extreme = false ∧
      s.dir = d ∧ t.dir ≠ d ∧
      t.start.pivot.extreme ≠ f.start.pivot.extreme ∧
      advances d.flip b'.stop.pivot.extreme t.stop.pivot.extreme = true := by
  simpa using locate_aux d f.start.pivot.extreme f f [] xs 0 k (by simpa using ch) rfl hr hr
    (by intro p hp; simp at hp) (by simpa using hit)
#print axioms locate_all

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
theorem cut_located (d : Dir) (f b : Pen P) (xs pre rest : List (Pen P)) (k : Nat)
    (eq : f::xs = pre ++ b::rest)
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

private theorem mark_valid (d : Dir) (tip L : P) (i last : Nat) (qs : List (Pen P))
    (all : List (Pen P)) (f : Pen P) (hr : f.dir ≠ d)
    (hlen : ∀ j (hj : j < qs.length), all[i + j]? = qs[j]? ∧ f.start.pivot.first ≤ qs[j].start.pivot.first)
    (hlast : last = 0 ∨ ∃ p, all[last]? = some p ∧ p.dir = f.dir ∧ f.start.pivot.first ≤ p.start.pivot.first) :
    let m := mark d tip L i last qs
    m = 0 ∨ ∃ p, all[m]? = some p ∧ p.dir = f.dir ∧ f.start.pivot.first ≤ p.start.pivot.first := by
  induction qs generalizing L i last with
  | nil => exact hlast
  | cons q qs ih =>
    have hq0 := hlen 0 (by simp)
    have hq_idx : all[i]? = some q := by simpa using hq0.1
    have hq_le : f.start.pivot.first ≤ q.start.pivot.first := hq0.2
    have hlen' : ∀ j (hj : j < qs.length), all[i + 1 + j]? = qs[j]? ∧ f.start.pivot.first ≤ qs[j].start.pivot.first := by
      intro j hj
      have h := hlen (j + 1) (by simp; omega)
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using h
    simp only [mark]
    split
    · rename_i rev
      have qdir : q.dir = f.dir := by cases eq1 : q.dir <;> cases eq2 : f.dir <;> cases d <;> simp_all
      split
      · exact hlast
      · split
        · exact ih q.stop.pivot.extreme (i+1) i hlen' (Or.inr ⟨q,hq_idx,qdir,hq_le⟩)
        · exact ih L (i+1) last hlen' hlast
    · exact ih L (i+1) last hlen' hlast

theorem cutAt_exists (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d) :
    ∃ c, cutAt d f xs k = some c := by
  have hv := mark_valid d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) (f::xs) f hr
    (by
      intro j hj
      have hjk : j < xs.length := lt_of_lt_of_le hj (by simp)
      have htake : (xs.take k)[j] = xs[j] := by simp [List.getElem_take]
      constructor
      · simp [Nat.add_comm 1 j,show j < k by simp at hj; omega]
      · rw [htake]; exact chain_first_le ch xs[j] (List.getElem_mem hjk))
    (Or.inl rfl)
  dsimp only at hv
  unfold cutAt
  rcases hv with h0 | ⟨p,hp,hd,hle⟩
  · exact ⟨⟨f,0⟩,by simp [h0]⟩
  · by_cases hz : mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = 0
    · exact ⟨⟨f,0⟩,by simp [hz]⟩
    · obtain ⟨g,hg,_⟩ := splice_ready f p hd hle
      exact ⟨⟨g,mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k)⟩,by simp [hz,hp,hg]⟩
#print axioms cutAt_exists

theorem reduce_exists (d : Dir) (f : Pen P) (xs : List (Pen P))
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d) :
    ∃ c, reduce d f xs = some c := by
  unfold reduce
  cases fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs with
  | none => exact ⟨⟨f,0⟩,rfl⟩
  | some k => exact cutAt_exists d f xs k ch hr
#print axioms reduce_exists

/-- C1（无并列前提）：只要 links 链、首笔反向且 fracIdx 命中 k，确认笔永不被并入且仍在约化笔列下标 k - c.extra 处。 -/
theorem C1 (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d)
    (hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ c, reduce d f xs = some c ∧ c.extra + 2 ≤ k ∧
      ∃ t, (c.apply xs)[k - c.extra]? = some t ∧ (f::xs)[k]? = some t := by
  obtain ⟨pre,b',mid',s,t,z,eq,hk,hm,hle,hd,_,_,_,_,_,_,_,_⟩ := locate_all d f xs k ch hr hit
  obtain ⟨c,cut,ex,_,_⟩ := cut_located d f b' xs pre (mid' ++ s :: t :: z) k eq hm hle hd
  have drop : xs.drop c.extra = mid' ++ s :: t :: z := by
    have h := congrArg (List.drop (pre.length+1)) eq
    simpa [ex,List.drop_append,List.drop_eq_nil_of_le (show pre.length ≤ pre.length+1 by omega)] using h
  refine ⟨c,by simp [reduce,hit,cut],by omega,t,?_,?_⟩
  · have hsub : k - c.extra = mid'.length + 2 := by omega
    rw [hsub,Cut.apply,drop]
    change (mid' ++ s :: t :: z)[mid'.length + 1]? = some t
    rw [List.getElem?_append_right (by omega)]
    simp
  · rw [eq,hk,List.getElem?_append_right (by omega)]
    have : pre.length + mid'.length + 2 - pre.length = (mid'.length + 1) + 1 := by omega
    rw [this]
    change (mid' ++ s :: t :: z)[mid'.length + 1]? = some t
    rw [List.getElem?_append_right (by omega)]
    simp
#print axioms C1

private theorem mid_nil_of_noTie {d : Dir} {tip L : P} {b' s : Pen P} {mid' rest : List (Pen P)}
    (ch : (b' :: (mid' ++ s :: rest)).IsChain links) (hb : b'.dir ≠ d) (hs : s.dir = d)
    (hsk : skips d tip L mid') (nt : noTie d tip mid') : mid' = [] := by
  cases mid' with
  | nil => rfl
  | cons u us =>
    obtain ⟨bu,hu⟩ := List.isChain_cons_cons.mp ch
    have ud := other_dir (dir_next bu) hb
    cases us with
    | nil =>
      obtain ⟨us',_⟩ := List.isChain_cons_cons.mp hu
      have sd : s.dir ≠ d := by simpa [ud,ne_comm] using dir_next us'
      exact absurd hs sd
    | cons v vs =>
      obtain ⟨uv,_⟩ := List.isChain_cons_cons.mp hu
      have vd : v.dir ≠ d := by simpa [ud,ne_comm] using dir_next uv
      have htie := ((hsk v (by simp)).2 vd).1
      exact absurd htie (nt v (by simp) vd)

theorem A1_forward (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d)
    (nt : noTie d f.start.pivot.extreme (xs.take k))
    (hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ c, reduce d f xs = some c ∧ k = c.extra+2 ∧
      mainIdx d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra) = some 2 ∧
      ∃ t, (c.apply xs)[2]? = some t ∧ (f::xs)[k]? = some t := by
  obtain ⟨pre,b',mid',s,t,z,eq,hk,hm,hle,hd,_,hsk,hcs,hct,hsd,htd,_,hbr⟩ := locate_all d f xs k ch hr hit
  have ch_b' := (List.isChain_append.mp (eq ▸ ch)).2.1
  have drop_pre : xs.drop pre.length = mid' ++ s :: t :: z := by
    have h := congrArg (List.drop (pre.length+1)) eq
    simpa [List.drop_append,List.drop_eq_nil_of_le (show pre.length ≤ pre.length+1 by omega)] using h
  have nt_mid : noTie d f.start.pivot.extreme mid' := by
    intro p hp rev
    apply nt p _ rev
    have hmem : p ∈ (xs.take k).drop pre.length := by
      rw [List.drop_take,drop_pre,List.take_append,List.take_of_length_le (by omega)]
      exact List.mem_append_left _ hp
    exact List.mem_of_mem_drop hmem
  have hmid : mid' = [] := mid_nil_of_noTie ch_b' (hd ▸ hr) hsd hsk nt_mid
  subst hmid
  simp at hk
  obtain ⟨c,cut,ex,ha,hb⟩ := cut_located d f b' xs pre (s::t::z) k eq hm hle hd
  have drop : xs.drop c.extra = s::t::z := by simpa [ex] using drop_pre
  have hmain : mainIdx d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra) = some 2 := by
    rw [drop,ha,hb]
    simp [mainIdx,hcs,hct,hsd,htd,hbr]
  refine ⟨c,by simp [reduce,hit,cut],by omega,hmain,t,?_,?_⟩
  · simp [Cut.apply,drop]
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

private theorem earlier_take (d : Dir) (t b L : P) (i k : Nat) (xs : List (Pen P))
    (hL : advances d.flip b L = false)
    (nt : noTie d t (xs.take (k - i + 1)))
    (h : mainIdx d t b i xs = some k) :
    ∃ j ≤ k, fracIdx d t L i xs = some j := by
  induction xs generalizing L i with
  | nil => contradiction
  | cons p ps ih =>
    have lower := mainIdx_lower _ _ _ _ _ _ h
    simp only [mainIdx] at h
    simp only [fracIdx]
    split at h <;> rename_i abort
    · contradiction
    rw [ite_eq_right abort]
    by_cases rev : p.dir ≠ d
    · simp only [ite_eq_left rev]
      have hp_mem : p ∈ (p :: ps).take (k - i + 1) := by
        rw [List.take_succ_cons]; simp
      have ne := nt p hp_mem rev
      split
      · exact ⟨i,lower,rfl⟩
      · rename_i missed
        have no : ¬(p.dir ≠ d ∧ advances d.flip b p.stop.pivot.extreme = true) := by
          intro hh
          apply missed
          refine ⟨ne,?_⟩
          cases d <;> simp_all [Dir.flip,advances] <;> grind
        rw [ite_eq_right no] at h
        have lower' := mainIdx_lower _ _ _ _ _ _ h
        have nt' : noTie d t (ps.take (k - (i + 1) + 1)) := by
          intro q hq r
          apply nt q _ r
          have : k - i + 1 = (k - (i + 1) + 1) + 1 := by omega
          rw [this,List.take_succ_cons]; exact List.mem_cons_of_mem _ hq
        apply ih _ _ _ nt' h
        cases d <;> simp_all [Dir.flip,advances] <;> grind
    · simp only [ite_eq_right rev]
      simp [rev] at h
      have lower' := mainIdx_lower _ _ _ _ _ _ h
      have nt' : noTie d t (ps.take (k - (i + 1) + 1)) := by
        intro q hq r
        apply nt q _ r
        have : k - i + 1 = (k - (i + 1) + 1) + 1 := by omega
        rw [this,List.take_succ_cons]; exact List.mem_cons_of_mem _ hq
      exact ih L _ hL nt' h

/-- 无命中时 reduce 是恒等；逆向仅要求到约化命中笔为止无并列。存在性见 reduce_exists。 -/
theorem A1_reverse (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P) (j : Nat)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d)
    (rc : reduce d f xs = some c)
    (nt : noTie d f.start.pivot.extreme (xs.take (c.extra + j)))
    (main : mainIdx d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra) = some j) :
    j = 2 ∧ fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some (c.extra+j) ∧
      ∃ t, (c.apply xs)[2]? = some t ∧ (f::xs)[c.extra+j]? = some t := by
  cases h : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs with
  | some k =>
    obtain ⟨pre,b',mid',s,t,z,eq,hk,hm,hle,hd,_,hsk,hcs,hct,hsd,htd,_,hbr⟩ := locate_all d f xs k ch hr h
    obtain ⟨c',cut,ex,ha,hb⟩ := cut_located d f b' xs pre (mid' ++ s :: t :: z) k eq hm hle hd
    simp [reduce,h,cut] at rc; subst c'
    have drop : xs.drop c.extra = mid' ++ s :: t :: z := by
      have h1 := congrArg (List.drop (pre.length+1)) eq
      simpa [ex,List.drop_append,List.drop_eq_nil_of_le (show pre.length ≤ pre.length+1 by omega)] using h1
    have ch_b' := (List.isChain_append.mp (eq ▸ ch)).2.1
    cases mid' with
    | nil =>
      have hm2 : mainIdx d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra) = some 2 := by
        rw [drop,ha,hb]; simp [mainIdx,hcs,hct,hsd,htd,hbr]
      rw [main] at hm2; cases hm2
      simp only [List.length_nil,Nat.add_zero] at hk
      refine ⟨rfl,by rw [hk,ex],t,?_,?_⟩
      · simp [Cut.apply,drop]
      · rw [eq,ex,List.getElem?_append_right (by omega)]; simp
    | cons u us =>
      obtain ⟨bu,hu⟩ := List.isChain_cons_cons.mp ch_b'
      have ud := other_dir (dir_next bu) (hd ▸ hr)
      cases us with
      | nil =>
        obtain ⟨us',_⟩ := List.isChain_cons_cons.mp hu
        have sd : s.dir ≠ d := by simpa [ud,ne_comm] using dir_next us'
        exact absurd hsd sd
      | cons v vs =>
        obtain ⟨uv,_⟩ := List.isChain_cons_cons.mp hu
        have vd : v.dir ≠ d := by simpa [ud,ne_comm] using dir_next uv
        have hu1 := (hsk u (by simp)).1
        have hv1 := (hsk v (by simp)).1
        obtain ⟨hvtie,hvbr⟩ := (hsk v (by simp)).2 vd
        have hm2 : mainIdx d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra) = some 2 := by
          rw [drop,ha,hb]
          simp [mainIdx,hu1,hv1,ud,vd,hvbr]
        rw [main] at hm2; cases hm2
        have hv_mem : v ∈ xs.take (c.extra + 2) := by
          have : v ∈ (xs.take (c.extra + 2)).drop c.extra := by
            rw [List.drop_take,drop]; simp
          exact List.mem_of_mem_drop this
        exact absurd hvtie (nt v hv_mem vd)
  | none =>
    simp [reduce,h] at rc
    subst c
    simp only [Nat.zero_add,List.drop_zero] at nt main
    have hlow := mainIdx_lower _ _ _ _ _ _ main
    have htake : j - 1 + 1 = j := by omega
    obtain ⟨u,_,hu⟩ := earlier_take d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 j xs
      (by cases d <;> simp [advances,Dir.flip]) (htake.symm ▸ nt) main
    rw [h] at hu; contradiction
#print axioms A1_reverse

theorem cap_fits (d : Dir) (p : Pen P) :
    fits d p ↔ advances d p.start.pivot.extreme p.stop.pivot.extreme = false := by
  cases d <;> simp [fits,near,far,Pen.range,advances]
#print axioms cap_fits

theorem reduce_start (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d) (rc : reduce d f xs = some c) :
    c.head.start = f.start := by
  cases hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs with
  | none => simp [reduce,hit] at rc; subst c; rfl
  | some k =>
    obtain ⟨pre,b',mid',s,t,z,eq,_,hm,hle,hd,_⟩ := locate_all d f xs k ch hr hit
    obtain ⟨c',cut,_,hs,_⟩ := cut_located d f b' xs pre (mid' ++ s :: t :: z) k eq hm hle hd
    simp [reduce,hit,cut] at rc; subst c'; exact hs
#print axioms reduce_start

/-- A2（无并列前提）：约化保持共端链、单向几何与首笔方向。 -/
theorem A2 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P)
    (ch : (f::xs).IsChain links) (hg : geometry d (f::xs)) (hr : f.dir ≠ d)
    (rc : reduce d f xs = some c) :
    (c.apply xs).IsChain links ∧ geometry d (c.apply xs) ∧ c.head.dir = f.dir := by
  cases hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs with
  | none =>
    simp [reduce,hit] at rc
    subst c; exact ⟨by simpa [Cut.apply] using ch,by simpa [Cut.apply] using hg,rfl⟩
  | some k =>
    obtain ⟨pre,b',mid',s,t,z,eq,_,hm,hle,hd,cap,_⟩ := locate_all d f xs k ch hr hit
    obtain ⟨c',cut,ex,hs,he⟩ := cut_located d f b' xs pre (mid' ++ s :: t :: z) k eq hm hle hd
    simp [reduce,hit,cut] at rc
    subst c'
    have drop : xs.drop c.extra = mid' ++ s :: t :: z := by
      have h := congrArg (List.drop (pre.length+1)) eq
      simpa [ex,List.drop_append,List.drop_eq_nil_of_le (show pre.length ≤ pre.length+1 by omega)] using h
    have ch' := (List.isChain_append.mp (eq ▸ ch)).2.1
    have cap' := (cap_fits d f).mp (hg f (by simp) hr)
    have hfit : fits d c.head := by
      apply (cap_fits ..).mpr
      rw [hs,he]
      exact cap.elim (fun e => e ▸ cap') id
    refine ⟨?_,?_,by simp only [Pen.dir,hs]⟩
    · rw [Cut.apply,drop]
      cases hr' : mid' ++ s :: t :: z with
      | nil => simp
      | cons w ws =>
        rw [hr'] at ch'
        obtain ⟨bw,hw⟩ := List.isChain_cons_cons.mp ch'
        exact List.isChain_cons_cons.mpr ⟨by simpa only [links,he] using bw,hw⟩
    · intro p hp rev
      rcases List.mem_cons.mp hp with rfl | h
      · exact hfit
      · exact hg p (by rw [eq]; simp [drop] at h; simp [h]) rev
#print axioms A2

/-- 按原下标依次把反向笔送入受检 pushFeature。 -/
def pushPens (d : Dir) (i : Nat) (acc : List (FeatureElem P)) : List (Pen P) → List (FeatureElem P)
  | [] => acc
  | p::xs => pushPens d (i+1) (if p.dir ≠ d then pushFeature d (elem p i) acc else acc) xs

private theorem pushPens_append (d : Dir) (i : Nat) (acc : List (FeatureElem P)) (xs ys : List (Pen P)) :
    pushPens d i acc (xs ++ ys) = pushPens d (i + xs.length) (pushPens d i acc xs) ys := by
  induction xs generalizing i acc with
  | nil => simp [pushPens]
  | cons p ps ih =>
    simp only [List.cons_append,pushPens,List.length_cons]
    rw [ih]; congr 1; omega

private theorem pushPens_skips (d : Dir) (tip L : P) (a : Pen P) (ms : List (Pen P)) (i : Nat)
    (m : FeatureElem P) (hn : near d m.range = tip) (hf : far d m.range = L)
    (capA : advances d tip a.stop.pivot.extreme = false)
    (ch : (a :: ms).IsChain links) (hg : geometry d ms) (hsk : skips d tip L ms) :
    ∃ v, pushPens d i [m] ms = [v] ∧ near d v.range = tip ∧ far d v.range = L := by
  induction ms generalizing a i m with
  | nil => exact ⟨m,rfl,hn,hf⟩
  | cons p ps ih =>
    obtain ⟨ap,ch'⟩ := List.isChain_cons_cons.mp ch
    have ⟨hp1,hp2⟩ := hsk p (by simp)
    have hg' : geometry d ps := fun q hq => hg q (by simp [hq])
    have hsk' : skips d tip L ps := fun q hq => hsk q (by simp [hq])
    simp only [pushPens]
    by_cases rev : p.dir ≠ d
    · rw [ite_eq_left rev]
      obtain ⟨tie,br⟩ := hp2 rev
      obtain ⟨pn,pf⟩ := hg p (by simp) rev
      have capP : advances d (near d m.range) (near d (elem p i).range) = false := by
        change a.stop.pivot = p.start.pivot at ap
        simpa only [hn,elem,pn,← ap] using capA
      obtain ⟨on,off⟩ := single_step d m (elem p i) capP
      have no : rightTurn d (pushFeature d (elem p i) [m]) = false := by
        apply Bool.eq_false_iff.mpr
        intro h; exact (on.mp h).1 (by simpa only [elem,pn,hn] using tie)
      obtain ⟨v,hv,vn,vf⟩ := off no
      rw [hn] at vn
      have na := adv_flip_not_adv d L p.stop.pivot.extreme br
      simp only [liftL,hf,elem,pf,na,Bool.false_eq_true,ite_false] at vf
      rw [hv]
      exact ih p (i+1) v vn vf hp1 ch' hg' hsk'
    · rw [ite_eq_right rev]
      exact ih p (i+1) m hn hf hp1 ch' hg' hsk'

theorem fold_aux (d : Dir) (tip : P) (b a : Pen P) (mid xs : List (Pen P)) (last k : Nat)
    (m : FeatureElem P) (hn : near d m.range = tip) (hf : far d m.range = b.stop.pivot.extreme)
    (capB : advances d tip b.stop.pivot.extreme = false)
    (ch : (b :: (mid ++ xs)).IsChain links)
    (ha : a = (b :: mid).getLast (by simp))
    (hb : b.dir ≠ d) (ha_dir : a.dir ≠ d)
    (hg : geometry d (mid ++ xs))
    (hsk : skips d tip b.stop.pivot.extreme mid)
    (hit : fracIdx d tip b.stop.pivot.extreme (last + mid.length + 1) xs = some k) :
    let mIdx := mark d tip b.stop.pivot.extreme (last + mid.length + 1) last (xs.take (k - (last + mid.length)))
    ∃ n, pushPens d (last + 1) [m] ((mid ++ xs).take (mIdx - last)) = [n] ∧
      near d n.range = tip ∧
      ((b :: (mid ++ xs))[mIdx - last]?).map (fun p => p.stop.pivot.extreme) = some (far d n.range) := by
  induction xs using List.twoStepInduction generalizing b a mid last m with
  | nil => simp [fracIdx] at hit
  | singleton s =>
    have ⟨has,_⟩ := chain_last_link ch
    rw [← ha] at has
    have hs := other_dir (dir_next has) ha_dir
    simp [fracIdx,hs] at hit
  | cons_cons s t tail ih _ =>
    have ⟨has,hst_all⟩ := chain_last_link ch
    rw [← ha] at has
    obtain ⟨hst,htail⟩ := List.isChain_cons_cons.mp hst_all
    have hs := other_dir (dir_next has) ha_dir
    have ht : t.dir ≠ d := by simpa [hs,ne_comm] using dir_next hst
    by_cases cs : advances d tip s.stop.pivot.extreme = true
    · simp [fracIdx,cs] at hit
    have cs' : advances d tip s.stop.pivot.extreme = false := Bool.eq_false_iff.mpr cs
    by_cases ct : advances d tip t.stop.pivot.extreme = true
    · simp [fracIdx,cs,ct,hs] at hit
    have ct' : advances d tip t.stop.pivot.extreme = false := Bool.eq_false_iff.mpr ct
    by_cases hhit : t.start.pivot.extreme ≠ tip ∧
        advances d.flip b.stop.pivot.extreme t.stop.pivot.extreme = true
    · have hk : last + mid.length + 2 = k := by
        simpa [fracIdx,cs,ct,hs,ht,hhit.1,hhit.2] using hit
      subst k
      have hm : mark d tip b.stop.pivot.extreme (last + mid.length + 1) last
          ((s :: t :: tail).take (last + mid.length + 2 - (last + mid.length))) = last := by
        have hsub : last + mid.length + 2 - (last + mid.length) = 2 := by omega
        rw [hsub]; simp [mark,hs,ht,hhit.1,hhit.2]
      refine ⟨m,?_,hn,?_⟩
      · rw [hm]; simp [pushPens]
      · rw [hm]; simp [hf]
    · by_cases br : advances d.flip b.stop.pivot.extreme t.stop.pivot.extreme = true
      · have tie : t.start.pivot.extreme = tip := by by_contra hne; exact hhit ⟨hne,br⟩
        have na := adv_flip_not_adv d b.stop.pivot.extreme t.stop.pivot.extreme br
        have hrec : fracIdx d tip b.stop.pivot.extreme (last + (mid ++ [s,t]).length + 1) tail = some k := by
          have h1 : fracIdx d tip b.stop.pivot.extreme (last + mid.length + 1 + 1 + 1) tail = some k := by
            simpa [fracIdx,cs,ct,hs,ht,tie,na] using hit
          simpa [List.length_append,Nat.add_assoc] using h1
        have hlow := fracIdx_lower _ _ _ _ _ _ hrec
        have ch' : (b :: ((mid ++ [s,t]) ++ tail)).IsChain links := by simpa [List.append_assoc] using ch
        have ha' : t = (b :: (mid ++ [s,t])).getLast (by simp) := by
          simp [List.getLast_append_of_ne_nil]
        have hg' : geometry d ((mid ++ [s,t]) ++ tail) := by simpa [List.append_assoc] using hg
        have hsk' : skips d tip b.stop.pivot.extreme (mid ++ [s,t]) := by
          intro p hp
          simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with h | rfl | rfl
          · exact hsk p h
          · exact ⟨cs',fun h => absurd hs h⟩
          · exact ⟨ct',fun _ => ⟨tie,br⟩⟩
        have htake : k - (last + mid.length) = (k - (last + (mid ++ [s,t]).length)) + 2 := by
          simp only [List.length_append,List.length_cons,List.length_nil] at hlow ⊢; omega
        have hnot : ¬(advances d b.stop.pivot.extreme t.stop.pivot.extreme = true ∨
            t.stop.pivot.extreme = b.stop.pivot.extreme) := by
          rw [not_adv_flip_iff]; exact not_not.mpr br
        have hmeq : mark d tip b.stop.pivot.extreme (last + mid.length + 1) last
            ((s :: t :: tail).take (k - (last + mid.length))) =
          mark d tip b.stop.pivot.extreme (last + (mid ++ [s,t]).length + 1) last
            (tail.take (k - (last + (mid ++ [s,t]).length))) := by
          rw [htake]; simp only [List.take_succ_cons,mark]
          rw [ite_eq_right (not_not.mpr hs),ite_eq_left ht,ite_eq_right (by simp [tie]),ite_eq_right hnot]
          simp [List.length_append,Nat.add_assoc]
        have res := ih b t (mid ++ [s,t]) last m hn hf capB ch' ha' hb ht hg' hsk' hrec
        simpa [hmeq,List.append_assoc] using res
      · have hrec : fracIdx d tip t.stop.pivot.extreme ((last + mid.length + 2) + ([] : List (Pen P)).length + 1) tail = some k := by
          have h1 : fracIdx d tip t.stop.pivot.extreme (last + mid.length + 1 + 1 + 1) tail = some k := by
            simpa [fracIdx,cs,ct,hs,ht,br,lift_stop d _ _ br] using hit
          simpa [Nat.add_assoc] using h1
        have hlow := fracIdx_lower _ _ _ _ _ _ hrec
        have ch_mid : (b :: mid).IsChain links := by
          have : (b :: mid) ++ (s :: t :: tail) = b :: (mid ++ s :: t :: tail) := rfl
          exact (List.isChain_append.mp (this ▸ ch)).1
        have hg_mid : geometry d mid := fun q hq => hg q (by simp [hq])
        obtain ⟨v1,hv1,vn1,vf1⟩ := pushPens_skips d tip b.stop.pivot.extreme b mid (last + 1) m hn hf capB ch_mid hg_mid hsk
        obtain ⟨tn,tf⟩ := hg t (by simp) ht
        change s.stop.pivot = t.start.pivot at hst
        have capT : advances d (near d v1.range) (near d (elem t (last + mid.length + 2)).range) = false := by
          simpa only [vn1,elem,tn,← hst] using cs'
        obtain ⟨on,off⟩ := single_step d v1 (elem t (last + mid.length + 2)) capT
        have no : rightTurn d (pushFeature d (elem t (last + mid.length + 2)) [v1]) = false := by
          apply Bool.eq_false_iff.mpr
          intro h; exact br (by simpa only [elem,vf1,tf] using (on.mp h).2)
        obtain ⟨v2,hv2,vn2,vf2⟩ := off no
        rw [vn1] at vn2
        simp only [liftL,vf1,elem,tf,lift_stop d _ _ br] at vf2
        have hg_tail : geometry d ([] ++ tail) := fun q hq => hg q (by simp at hq; simp [hq])
        obtain ⟨n,hp,nn,nf⟩ := ih t t [] (last + mid.length + 2) v2 vn2 vf2 ct' (by simpa using htail) rfl ht ht hg_tail
          (by intro p hp; simp at hp) hrec
        obtain ⟨pre1,_,_,_,_,_,_,_,hm1,_⟩ := locate_aux d tip t t [] tail (last + mid.length + 2) k
          (by simpa using htail) rfl ht ht (by intro p hp; simp at hp) hrec
        have htake : k - (last + mid.length) = (k - (last + mid.length + 2 + ([] : List (Pen P)).length)) + 2 := by
          simp at hlow ⊢; omega
        have habs : advances d b.stop.pivot.extreme t.stop.pivot.extreme = true ∨
            t.stop.pivot.extreme = b.stop.pivot.extreme := (not_adv_flip_iff d _ _).mpr br
        have hmeq : mark d tip b.stop.pivot.extreme (last + mid.length + 1) last
            ((s :: t :: tail).take (k - (last + mid.length))) =
          mark d tip t.stop.pivot.extreme (last + mid.length + 2 + ([] : List (Pen P)).length + 1)
            (last + mid.length + 2) (tail.take (k - (last + mid.length + 2 + ([] : List (Pen P)).length))) := by
          rw [htake]; simp only [List.take_succ_cons,mark]
          rw [ite_eq_right (not_not.mpr hs),ite_eq_left ht,ite_eq_right (by simp [br]),ite_eq_left habs]
          simp [Nat.add_assoc]
        set m2 := mark d tip t.stop.pivot.extreme (last + mid.length + 2 + ([] : List (Pen P)).length + 1)
          (last + mid.length + 2) (tail.take (k - (last + mid.length + 2 + ([] : List (Pen P)).length)))
        have hm2_ge : last + mid.length + 2 ≤ m2 := by
          rw [hm1]; omega
        have hsplit : (mid ++ s :: t :: tail).take (m2 - last) = mid ++ [s, t] ++ tail.take (m2 - (last + mid.length + 2)) := by
          rw [List.take_append]
          have hmin : min (m2 - last) mid.length = mid.length := by omega
          rw [List.take_of_length_le (by omega)]
          have hsub : m2 - last - mid.length = (m2 - (last + mid.length + 2)) + 2 := by omega
          rw [hsub,List.take_succ_cons,List.take_succ_cons]
          simp [List.append_assoc]
        refine ⟨n,?_ ,nn,?_⟩
        · rw [hmeq,hsplit,pushPens_append,pushPens_append,hv1]
          simp only [pushPens]
          rw [ite_eq_right (not_not.mpr hs),ite_eq_left ht]
          have hidx1 : last + 1 + mid.length + 1 = last + mid.length + 2 := by omega
          have hidx2 : last + 1 + (mid ++ [s, t]).length = last + mid.length + 2 + 1 := by simp; omega
          rw [hidx1,hv2,hidx2]
          simpa using hp
        · rw [hmeq]
          have : (b :: (mid ++ s :: t :: tail))[m2 - last]? = (t :: tail)[m2 - (last + mid.length + 2)]? := by
            have hidx : m2 - last = (mid.length + 1) + 1 + (m2 - (last + mid.length + 2)) := by omega
            have heq : b :: (mid ++ s :: t :: tail) = (b :: mid ++ [s]) ++ (t :: tail) := by simp [List.append_assoc]
            rw [heq,List.getElem?_append_right (by simp; omega)]
            congr 1; simp; omega
          simpa [this] using nf
#print axioms fold_aux

/-- A3（无并列前提）：被首笔吸收的前缀送入受检 pushFeature，区间与合成首笔完全一致。 -/
theorem A3 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P)
    (ch : (f::xs).IsChain links) (hg : geometry d (f::xs)) (hr : f.dir ≠ d)
    (rc : reduce d f xs = some c) :
    ∃ n, pushPens d 1 [elem f 0] (xs.take c.extra) = [n] ∧ n.range = c.head.range := by
  cases hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs with
  | none =>
    simp [reduce,hit] at rc; subst c; exact ⟨elem f 0,rfl,rfl⟩
  | some k =>
    obtain ⟨pre,b',mid',s,t,z,eq,_,hm,hle,hd,_,_⟩ := locate_all d f xs k ch hr hit
    obtain ⟨c',cut,ex,hs,he⟩ := cut_located d f b' xs pre (mid' ++ s :: t :: z) k eq hm hle hd
    simp [reduce,hit,cut] at rc; subst c'
    obtain ⟨fn',ff⟩ := hg f (by simp) hr
    have capF := (cap_fits d f).mp (hg f (by simp) hr)
    obtain ⟨n,hp,nn,nf⟩ := fold_aux d f.start.pivot.extreme f f [] xs 0 k (elem f 0) fn' ff capF
      (by simpa using ch) rfl hr hr (fun p h => hg p (by simp at h; simp [h]))
      (by intro p hp; simp at hp) (by simpa using hit)
    have idx : (f::xs)[pre.length]? = some b' := by rw [eq]; simp
    simp [hm,idx] at hp nf
    obtain ⟨_,geo,dir⟩ := A2 d f xs c ch hg hr (by simp [reduce,hit,cut])
    obtain ⟨cn,cf⟩ := geo c.head (by simp [Cut.apply]) (dir ▸ hr)
    rw [hs] at cn; rw [he] at cf
    refine ⟨n,ex ▸ hp,?_⟩
    have nEq := nn.trans cn.symm
    have fEq := nf.symm.trans cf.symm
    have ext (a b : Bar P) (hl : a.lo = b.lo) (hh : a.hi = b.hi) : a = b := by
      cases a; cases b; dsimp only at hl hh; cases hl; cases hh; rfl
    cases d <;> simp [near,far] at nEq fEq <;> apply ext <;> assumption
#print axioms A3

/-- A4（幂等，无并列前提）：新并入规则下对任意 links 链与反向首笔都幂等。 -/
theorem A4 (d : Dir) (f : Pen P) (xs : List (Pen P)) (c : Cut P)
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d)
    (rc : reduce d f xs = some c) :
    reduce d c.head (xs.drop c.extra) = some ⟨c.head,0⟩ := by
  cases hit : fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs with
  | none =>
    simp [reduce,hit] at rc; subst c; simp [reduce,hit]
  | some k =>
    obtain ⟨pre,b',mid',s,t,z,eq,_,hm,hle,hd,_,hsk,hcs,hct,hsd,htd,htnt,hbr⟩ := locate_all d f xs k ch hr hit
    obtain ⟨c',cut,ex,hs,he⟩ := cut_located d f b' xs pre (mid' ++ s :: t :: z) k eq hm hle hd
    simp [reduce,hit,cut] at rc; subst c'
    have drop : xs.drop c.extra = mid' ++ s :: t :: z := by
      have h := congrArg (List.drop (pre.length+1)) eq
      simpa [ex,List.drop_append,List.drop_eq_nil_of_le (show pre.length ≤ pre.length+1 by omega)] using h
    have hfrac : fracIdx d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 (xs.drop c.extra) =
        some (mid'.length + 2) := by
      rw [drop,hs,he,fracIdx_skips d f.start.pivot.extreme b'.stop.pivot.extreme 1 mid' (s::t::z) hsk]
      simp [fracIdx,hcs,hct,hsd,htd,htnt,hbr]
      omega
    have hmark : mark d c.head.start.pivot.extreme c.head.stop.pivot.extreme 1 0
        ((xs.drop c.extra).take (mid'.length + 2)) = 0 := by
      rw [drop,hs,he,List.take_append]
      have hmin : (mid'.take (mid'.length + 2)) = mid' := List.take_of_length_le (by omega)
      have hsub : mid'.length + 2 - mid'.length = 2 := by omega
      rw [hmin,hsub]
      simp only [List.take_succ_cons,List.take_zero]
      rw [mark_skips d f.start.pivot.extreme b'.stop.pivot.extreme 1 0 mid' [s,t] hsk]
      simp [mark,hsd,htd,htnt,hbr]
    simp [reduce,hfrac,cutAt,hmark]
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

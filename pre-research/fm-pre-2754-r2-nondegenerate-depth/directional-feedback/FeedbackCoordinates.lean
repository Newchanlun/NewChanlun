import FeedbackStable
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.Signal
open R2.Directional
namespace R2.Feedback
variable {P : Type _} [LinearOrder P]

def boundedPart (n : Nat) (q : Part) : Prop :=
    q.first≤n ∧ q.stop≤n ∧ ∀ c ∈ q.centers, c.1≤n ∧ c.2≤n
def supported (n : Nat) (m : Marked) : Prop :=
    m.oldFirst≤n ∧ m.oldStop≤n ∧ ∀ q ∈ m.parts, boundedPart n q

private theorem within {xs : List (Seg P)} (f : Finished xs) (n : Nat) (le : xs.length≤n) :
    boundedPart n (view f) := by
  have stop := f.bounded.2.trans le;have first := f.bounded.1.le.trans stop
  refine ⟨first,stop,?_⟩
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  obtain ⟨_,hi,_⟩ := f.inside z hz
  have s : z.start+3≤z.stop := by simp [Center.stop,Center.cover]
  exact ⟨by dsimp;omega,hi.trans stop⟩

theorem supported_row (p : CenterPolicy) (s : Stage P) (k : Nat) {m : Marked}
    (listed : some m ∈ rowRead p s.items k) : supported s.items.length m := by
  have recBound (cs : List Nat) (a : Nat) (lo : a≤s.items.length) (bd : ∀ j ∈ cs, j≤s.items.length)
      (mem : some m ∈ readPairs p s.items a cs) : supported s.items.length m := by
    induction cs generalizing a with
    | nil => simp [readPairs] at mem
    | cons j js ih =>
      rcases List.mem_cons.mp mem with atHead|later
      · have fit := bd j List.mem_cons_self
        cases eq : readBlock p s.items a j with
        | none => simp [mark,eq] at atHead
        | some q =>
          simp only [mark,eq,Option.map_some,Option.some.injEq] at atHead
          rw [atHead];refine ⟨lo,fit,?_⟩
          intro z hz;obtain ⟨g,_,rfl⟩ := List.mem_map.mp hz
          exact within g _ (by simp)
      · exact ih j (bd j List.mem_cons_self) (fun t ht => bd t (List.mem_cons_of_mem _ ht)) later
  have geo := confirmedWalk_geometry (carryNineRule CarryNineParams.default) k s.items [] 0 (Nat.zero_le _)
  exact recBound _ 0 (Nat.zero_le _) (fun j hj => geo.2 j (List.mem_cons_of_mem _ hj)) listed

def transportPart (i : Nat → Nat) (q : Part) : Part :=
  ⟨i q.first,i q.stop,q.centers.map (fun (a,b)=>(i a,i b)),q.tag⟩
def transport (i : Nat → Nat) (m : Marked) : Marked :=
  ⟨i m.oldFirst,i m.oldStop,m.mode,m.parts.map (transportPart i)⟩
def indexAt (s : Stage P) (i : Nat) := s.raw[i]?.getD 0
def absolute (p : CenterPolicy) (k : Nat) (s : Stage P) :=
  (rowRead p s.items k).map (Option.map (transport (indexAt s)))

theorem transport_agrees (n : Nat) (m : Marked) (v : supported n m) {f g : Nat → Nat}
    (agree : ∀ i≤n, f i = g i) : transport f m = transport g m := by
  unfold transport
  rw [agree _ v.1,agree _ v.2.1]
  congr 1
  apply List.map_congr_left
  intro z hz
  obtain ⟨l,r,cs⟩ := v.2.2 z hz
  unfold transportPart
  rw [agree _ l,agree _ r]
  congr 1;apply List.map_congr_left
  rintro ⟨a,b⟩ h
  obtain ⟨lx,rx⟩ := cs _ h
  simp only [agree a lx,agree b rx]

/-- 原始边界坐标中的整行身份稳定，包括每个实际中枢两端；可再统一换成外部时间坐标。 -/
theorem absolute_mono (p : CenterPolicy) (k : Nat) {s t : Stage P} {n : Nat}
    (gs : Good n s) (hi : s.items <+: t.items) (hr : s.raw <+: t.raw) :
    absolute p k s <+: absolute p k t := by
  apply map_prefix (stableRow p hi k)
  intro o mem
  cases o with
  | none => rfl
  | some m =>
    apply congrArg some
    apply transport_agrees s.items.length m (supported_row p s k mem)
    intro i le
    exact congrArg (fun x : Option Nat=>x.getD 0) (getElem?_of_prefix hr (by rw [gs.len];omega : i<s.raw.length))

theorem retained (p : CenterPolicy) (d : Nat) {a b : AltSeq P} {u : Stage P} (pre : a.items <+: b.items)
    (ran : travel p 0 (Stage.bottom a) d = some u) :
    ∃ v, travel p 0 (Stage.bottom b) d = some v ∧ u.items <+: v.items ∧ u.raw <+: v.raw ∧
      absolute p d u <+: absolute p d v := by
  obtain ⟨v,e,g,_,it,raw⟩ := base_mono p d pre ran
  exact ⟨v,e,it,raw,absolute_mono p d g it raw⟩

#print axioms retained
end R2.Feedback

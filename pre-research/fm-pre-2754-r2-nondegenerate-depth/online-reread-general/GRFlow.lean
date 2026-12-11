import GRGeometry

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Delayed R2.Whole R2.WholeDeep R2.LivePair R2.AllDepth
namespace R2.GeneralRead

/-- 在同一份现时输入上，分别对每个非空档案前缀调用原升层器。 -/
def replay (u : S) (a : Table) : List Frame :=
  (List.range a.length).map fun i=>liftPrefix u (a.take (i+1))

private theorem replaySplit (u : S) {a b : Table} (p : a <+: b) :
    replay u b = replay u a ++ (List.range (b.length-a.length)).map
      (fun i=>liftPrefix u (b.take (a.length+i+1))) := by
  obtain ⟨t,rfl⟩ := p
  unfold replay
  rw [List.length_append,List.range_add,List.map_append,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have bd := List.mem_range.mp hi
    rw [List.take_append_of_le_length (by omega)]
  · simp [Function.comp_def]

/-- 在下层当前对象 u 上重建每一个已送出的载荷，而非只求最后一项。 -/
theorem runReplay {u : S} {n : Nat} (gu : Good n u) (k : Nat) (xs : List Frame)
    (ok : ∀ s : S, some s∈xs → (∃ m, Good m s) ∧ Compatible s u) :
    Fits u (run k xs).saved ∧ (run k xs).next = replay u (run k xs).saved := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨fitsNil _,rfl⟩
  | append_singleton xs f ih =>
    obtain ⟨old,ev⟩ := ih (fun s hs=>ok s (List.mem_append_left _ hs))
    rw [runSnoc]
    cases f with
    | none => exact ⟨old,ev⟩
    | some s =>
      obtain ⟨⟨m,gs⟩,c⟩ := ok s (by simp)
      let a := (run k xs).saved
      let b := offer k s
      by_cases h : a <+: b
      · have step : advanceTable a b=b := by simp [advanceTable,h]
        have v := offerFits s k
        change Fits u (advanceTable a b) ∧
          (run k xs).next ++ (List.range ((advanceTable a b).length-a.length)).map _ =
            replay u (advanceTable a b)
        rw [step,ev,replaySplit u h]
        refine ⟨fitsLater v c,congrArg (List.append _) ?_⟩
        apply List.map_congr_left
        intro i _
        exact liftSame gs gu (fitsSub (List.take_prefix _ _) v) c
      · have hold : push k (run k xs) (some s)=run k xs := by
          simp [push,advanceTable,show ¬ (run k xs).saved <+: offer k s from h]
        rw [hold]; exact ⟨old,ev⟩

/-- 非空时记录最新实收，以及每个实际事件对它的段表与原段轴兼容性。 -/
def Sound (xs : List Frame) : Prop := xs=[] ∨
  ∃ u : S, xs.getLast?=some (some u) ∧
    (∃ n, Good n u) ∧ ∀ f ∈ xs, ∃ s : S, f=some s ∧ (∃ n, Good n s) ∧ Compatible s u

private theorem replayLast (s : S) (a : Table) (ne : a≠[]) :
    (replay s a).getLast?=some (liftPrefix s a) := by
  have pos : a.length≠0 := by simpa using ne
  simp [replay,List.getLast?_map,List.getLast?_range,pos,
    show a.length-1+1=a.length by omega]

theorem soundNext (k : Nat) {xs : List Frame} (ok : Sound xs) :
    Sound (run k xs).next := by
  rcases ok with rfl|⟨s,_,⟨n,gs⟩,all⟩
  · exact Or.inl rfl
  have ready (s' : S) (mem : some s' ∈ xs) : (∃ m,Good m s') ∧ Compatible s' s := by
    obtain ⟨_,eq,g,c⟩ := all _ mem
    cases Option.some.inj eq; exact ⟨g,c⟩
  obtain ⟨v,ev⟩ := runReplay gs k xs ready
  let a := (run k xs).saved
  rw [ev]
  change Sound (replay s a)
  by_cases e : a=[]
  · rw [e]; exact Or.inl rfl
  obtain ⟨u,hu,gu,_,_,_⟩ := liftCert gs v e
  refine Or.inr ⟨u,(replayLast s a e).trans (congrArg some hu),⟨_,gu⟩,?_⟩
  intro f hf
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
  have p := List.take_prefix (i+1) a
  have fit := fitsSub p v
  have ne : a.take (i+1) ≠ [] := by
    intro no
    have l := congrArg List.length no
    have fitI := List.mem_range.mp hi
    simp only [List.length_take,List.length_nil] at l; omega
  obtain ⟨w,hw,gw,_,_,_⟩ := liftCert gs fit ne
  exact ⟨w,hw,⟨_,gw⟩,liftMono gs gs fit v ⟨List.prefix_refl _,List.prefix_refl _⟩ p hw hu⟩

/-- 读事件末项再展平；空队列与收到失败载荷在类型上本来可以同值。 -/
def lastFrame (xs : List Frame) : Frame := xs.getLast?.join

theorem replayCurrent (k : Nat) {xs : List Frame} (ok : Sound xs) :
    (lastFrame xs).bind (fun s=>liftPrefix s (run k xs).saved) =
      lastFrame (run k xs).next := by
  rcases ok with rfl|⟨s,atEnd,⟨n,gs⟩,all⟩
  · rfl
  obtain ⟨_,ev⟩ := runReplay gs k xs (fun u mem=>by
    obtain ⟨_,eq,g,c⟩ := all _ mem; cases Option.some.inj eq; exact ⟨g,c⟩)
  unfold lastFrame; rw [atEnd,ev]
  change liftPrefix s (run k xs).saved = (replay s _).getLast?.join
  by_cases e : (run k xs).saved=[]
  · rw [e,liftEmpty]; rfl
  · rw [replayLast s _ e]; rfl

end R2.GeneralRead

import GRFlow

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Delayed R2.Whole R2.WholeDeep R2.LivePair R2.AllDepth
namespace R2.GeneralRead

def here (h : List ℚ) (k : Nat) : Frame := lastFrame (finiteInputs h k)

private theorem finiteStep (h : List ℚ) (k : Nat) :
    finiteInputs h (k+1)=(run k (finiteInputs h k)).next := by
  simp [finiteInputs,List.range_succ,List.foldl_append]

theorem finiteSound (h : List ℚ) (k : Nat) : Sound (finiteInputs h k) := by
  induction k with
  | zero =>
    let s := Stage.bottom (closedTicks h)
    refine Or.inr ⟨s,?_,⟨_,good_bottom _⟩,?_⟩
    · change ((List.range (h.length+1)).map _).getLast?=_
      simp [List.getLast?_map,List.getLast?_range,s]
    · intro f hf
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
      have c := closedMono (List.take_prefix j h)
      exact ⟨_,rfl,⟨_,good_bottom _⟩,c,bottom_raw_prefix c⟩
  | succ k ih => rw [finiteStep]; exact soundNext k ih

theorem finiteInputsPrefix {h g : List ℚ} (p : h <+: g) (k : Nat) :
    finiteInputs h k <+: finiteInputs g k := by
  induction k with
  | zero =>
    obtain ⟨t,rfl⟩ := p
    apply map_prefix
    · rw [List.length_append,show h.length+t.length+1=(h.length+1)+t.length by omega,List.range_add (n:=h.length+1) (m:=t.length)]
      exact List.prefix_append _ _
    · intro i hi
      have bd := List.mem_range.mp hi
      rw [List.take_append_of_le_length (by omega)]
  | succ k ih => rw [finiteStep,finiteStep]; exact (runExt _ ih).2

private theorem unpackLast {xs : List Frame} {s : S} (h : lastFrame xs=some s) :
    xs.getLast?=some (some s) := by
  cases e : xs.getLast? with
  | none => simp [lastFrame,e] at h
  | some o => simpa [lastFrame,e] using congrArg some h

theorem finiteLegal {h g : List ℚ} (p : h <+: g) (k : Nat) {u : S} (now : here g k=some u) :
    LegalAt (finiteInputs h k) u := by
  rcases finiteSound g k with no|⟨s,fin,_,all⟩
  · have bad := unpackLast now; rw [no] at bad; contradiction
  have eq := Option.some.inj (Option.some.inj (fin.symm.trans (unpackLast now)))
  subst u
  intro v hv
  obtain ⟨_,he,_,c⟩ := all _ ((finiteInputsPrefix p k).subset hv)
  cases Option.some.inj he; exact c

/-- 两个报价前缀各自最后实际收到的 stage。有前项，就有后项；两轴都只追加。 -/
theorem persists {h g : List ℚ} (p : h <+: g) (k : Nat) {s : S} (old : here h k=some s) :
    ∃ u, here g k=some u ∧ Compatible s u := by
  have mem := List.mem_of_getLast? (unpackLast old)
  have stayed := (finiteInputsPrefix p k).subset mem
  rcases finiteSound g k with e|⟨u,last,_,_⟩
  · rw [e] at stayed; contradiction
  have hu : here g k=some u := by simp [here,lastFrame,last]
  exact ⟨u,hu,finiteLegal p k hu s mem⟩

/-- 消费接口：给报价前缀和后来成功的实际行；不需再交历史兼容证。 -/
theorem finiteReread {h g : List ℚ} (p : h <+: g) (k : Nat) {u : S} (atG : here g k=some u)
    {path : List Nat} {ps : List (Finished u.items)} (sol : result k u=some (path,ps)) :
    readHistory h k <+: ps.map fun f=>(f.first,f.stop) :=
  reread _ (finiteLegal p k atG) sol

/-- 已发第 i 项直接取自后来返回的父对象，而非重新造一个同界对象。 -/
theorem readParent {h g : List ℚ} (p : h <+: g) (k : Nat) {u : S} (atG : here g k=some u)
    {path : List Nat} {ps : List (Finished u.items)} (sol : result k u=some (path,ps))
    {i : Nat} {id : Nat×Nat} (saved : (readHistory h k)[i]?=some id) :
    ∃ f : Finished u.items, ps[i]?=some f ∧ (f.first,f.stop)=id := by
  have pre := finiteReread p k atG sol
  have eq := getElem?_of_prefix pre (List.getElem_of_getElem? saved).choose
  rw [saved,List.getElem?_map] at eq
  exact Option.map_eq_some_iff.mp eq.symm

/-- 一般行情不会把失败升层的 none 投递给上层。空收件箱是尚未发块。 -/
theorem noFailedDelivery (h : List ℚ) (k : Nat) : none ∉ finiteInputs h k := by
  intro mem
  rcases finiteSound h k with e|⟨_,_,_,all⟩
  · rw [e] at mem; contradiction
  obtain ⟨_,eq,_⟩ := all _ mem; contradiction

/-- 在后来当拍的下层上，逐前缀重升旧档案，恰好重建旧的整个上层收件箱。 -/
theorem oldReplay {h g : List ℚ} (p : h <+: g) (k : Nat) {s : S} (atG : here g k=some s) :
    finiteInputs h (k+1)=replay s (readHistory h k) := by
  rw [finiteStep]
  rcases finiteSound g k with e|⟨u,last,gU,all⟩
  · have bad := unpackLast atG; rw [e] at bad; contradiction
  obtain rfl := Option.some.inj (Option.some.inj ((unpackLast atG).symm.trans last))
  obtain ⟨n,gs⟩ := gU
  exact (runReplay gs k _ (fun v mem=>by
    obtain ⟨_,eq,gv,c⟩ := all _ ((finiteInputsPrefix p k).subset mem)
    cases Option.some.inj eq; exact ⟨gv,c⟩)).2

theorem finiteReplay {h : List ℚ} {k : Nat} {s : S} (atH : here h k=some s) :
    finiteInputs h (k+1)=replay s (readHistory h k) := oldReplay (List.prefix_refl _) k atH

/-- 当前上层等于按下层整个已发档重升；无需下层 result 成功。 -/
theorem finiteLiveLift (h : List ℚ) (k : Nat) :
    (here h k).bind (fun s=>liftPrefix s (readHistory h k))=here h (k+1) := by
  simpa only [here,finiteStep,readHistory] using replayCurrent k (finiteSound h k)

/-- 两个方向均精确：上层出现当且仅当下层档案不空；每个新父对应一个事件。 -/
theorem deliveryCount (h : List ℚ) (k : Nat) :
    (finiteInputs h (k+1)).length=(readHistory h k).length := by
  rcases finiteSound h k with e|⟨s,last,_,_⟩
  · rw [finiteStep,readHistory,e]; rfl
  · have atH : here h k=some s := by simp [here,lastFrame,last]
    rw [finiteReplay atH]; simp [replay]

theorem absentIff (h : List ℚ) (k : Nat) :
    here h (k+1)=none ↔ readHistory h k=[] := by
  have length := deliveryCount h k
  rcases finiteSound h (k+1) with e|⟨s,last,_,_⟩
  · rw [e] at length
    simp [here,lastFrame,e,List.length_eq_zero_iff.mp length.symm]
  · have mem := List.mem_of_getLast? last
    have size := List.length_pos_of_mem mem
    have ne : readHistory h k≠[] := by
      intro no; rw [length,no] at size; contradiction
    simp [here,lastFrame,last,ne]

end R2.GeneralRead

import Threshold
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics R2.Future R2.TernObs R2.TernObs.Market
open R2.Head.Checked T3Local
namespace T3Belt
set_option maxRecDepth 22000
theorem getCert (s:st F) (ok:TopTwo (fun w=>cert w=true) s):cert (R2.Wipe.anchor s).reverse=true:=by
  obtain ⟨t,eq,m⟩:=anchorCert _ ok
  exact (certSpec _).mpr ⟨_,by simpa using eq,m⟩
theorem phaseWalk (h:List B) (post:List (K F)) (eq:norm pol h=old++post) (pre extra:Path)
    (split:scanLocalFractals (norm pol h)=pre++extra) (late:∀x∈extra,20≤x.center)
    (start:stage (walkPre pol h pre)):
    let s:=stack oldPenRule (norm pol h)
    Locked s ∨ cert (R2.Wipe.anchor s).reverse=true := by
  induction extra generalizing pre with
  | nil=>
    rw [List.append_nil] at split
    have z:stack oldPenRule (norm pol h)=walkPre pol h pre:=by simp only [stack,walkPre,split]
    rw [z];obtain ⟨alt,se,p⟩:=start;right;rw [se]
    simpa only [R2.Wipe.anchor,List.head?_cons,Option.map_some,Option.getD_some,List.reverse_reverse] using p leader (by simp [members])
  | cons x rest ih=>
    have ⟨mx,_,_,_⟩:=reach pol h pre rest x split
    have ps:=phaseStep h post eq x mx (late _ (by simp)) _ start
    dsimp only at ps
    rw [scanExact pol h pre rest x split] at ps
    have ne:walkPre pol h (pre++[x])=penPivots.stepPivots (T3Local.E pol h) (walkPre pol h pre) x:=by simp [walkPre]
    rw [←ne] at ps
    have more:scanLocalFractals (norm pol h)=(pre++[x])++rest:=by simpa using split
    rcases ps with ph|large
    · exact ih _ more (fun y hy=>late _ (by simp [hy])) ph
    · exact (carry (fun w=>cert w=true) grows pol h (pre++[x]) rest more large).imp id (getCert _)

theorem eleven (u:List B):bit pol .preferEarlier (low 11++u)=false:=by
  let full:=norm pol (low 11++u)
  obtain ⟨post,rev⟩:=klineNormalize_dropLast_prefix pol (low 11) u
  have eq:full=old++post:=rev.symm
  obtain ⟨extra,sc,late⟩:=suffixScan old post
  have split:scanLocalFractals full=pool++extra:=eq ▸ sc
  have bind:walkPre pol (low 11++u) pool=s₄:=by
    change pool.foldl (penPivots.stepPivots (rawEdge oldPenRule full)) []=_
    rw [eq];exact sameFold _ _ _
  rcases phaseWalk (low 11++u) post eq pool extra split (by simpa [entry.2.2.2.2.2.2.2.2.2] using late)
    (by rw [bind];exact entryStage) with lk|good
  · exact lockedRead _ _ _ lk
  · obtain ⟨t,hd,hit⟩:=(certSpec _).mp good
    simp only [List.reverse_reverse] at hd
    change R2.Wipe.anchor (stack oldPenRule full)=first::second::t at hd
    have lv:live ((R2.Wipe.anchor (stack oldPenRule full)).map mark):=by
      rw [hd];exact ⟨bottom,hit,by rw [fixed.2.2.2.2.1];exact ⟨by decide,rfl⟩⟩
    apply (show bit pol .preferEarlier (low 11++u)=false ↔ live ((penPivots oldPenRule full .preferEarlier).map mark) by
      simpa only [bit,segView,List.isEmpty_map] using trueGate oldPenRule full .preferEarlier).mpr
    change live ((penPivots.saturatePivots .preferEarlier (rawEdge oldPenRule full)
      (scanLocalFractals full) _ (R2.Wipe.anchor (stack oldPenRule full))).map mark)
    rw [eq] at hd lv ⊢;exact stableLive post _ _ ⟨_,hd⟩ lv

def answer := bit pol .preferEarlier
theorem frozen (n:Nat) (large:11≤n) (u:List B):answer (low n++u)=false:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le large
  rw [lowAdd,List.append_assoc];exact eleven _
theorem smallRead : ∀i:Fin 11,answer (low i.val)=decide (i.val<9) := by decide +kernel
theorem boundary :
    answer (low 9++[R2.TernObs.Market.E,A])=true ∧
    answer (low 10++[R2.TernObs.Market.E,A])=false ∧
    answer (low 10++[D,A])=true:=by decide +kernel
theorem sep (i j:Nat) (lt:i<j) (hj:j≤11) : ∃u:List B,answer (low i++u)≠answer (low j++u):=by
  by_cases a:i<9
  · by_cases b:j≤9
    · refine ⟨low (9-j),?_⟩
      rw [←lowAdd,←lowAdd]
      have x:=smallRead ⟨i+(9-j),by omega⟩
      have y:=smallRead ⟨j+(9-j),by omega⟩
      change answer (low (i+(9-j)))=decide (i+(9-j)<9) at x
      change answer (low (j+(9-j)))=decide (j+(9-j)<9) at y
      rw [x,y,decide_eq_true (by omega),decide_eq_false (by omega)];decide
    · refine ⟨[],?_⟩;simp only [List.append_nil]
      have x:=smallRead ⟨i,by omega⟩
      change answer (low i)=decide (i<9) at x;rw [x,decide_eq_true a]
      rcases (by omega : j=10 ∨ j=11) with rfl|rfl
      · decide +kernel
      · simpa only [List.append_nil] using (show true≠answer (low 11++[]) by rw [frozen 11 (by decide)];decide)
  · rcases (by omega : i=9 ∧ j=10 ∨ i=9 ∧ j=11 ∨ i=10 ∧ j=11) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,by rw [boundary.1,boundary.2.1];decide⟩
    · exact ⟨_,by rw [boundary.1,frozen 11 (by decide)];decide⟩
    · exact ⟨_,by rw [boundary.2.2,frozen 11 (by decide)];decide⟩
theorem clipped (n:Nat) (u:List B):answer (low n++u)=answer (low (min n 11)++u):=by
  by_cases small:n≤11
  · rw [Nat.min_eq_left small]
  · rw [Nat.min_eq_right (by omega),frozen n (by omega),frozen 11 (by decide)]

/-- 在真实三档右商中，(01)* 的像恰含 12 类；后缀可用全部六种原始闭区间。 -/
theorem exactRight (m n:Nat) :
    (∀u:List B,answer (low m++u)=answer (low n++u)) ↔ min m 11=min n 11:=by
  constructor
  · intro he
    by_contra bad
    have every (u:List B):answer (low (min m 11)++u)=answer (low (min n 11)++u):=
      ((clipped m u).symm.trans (he u)).trans (clipped n u)
    rcases lt_or_gt_of_ne bad with l|r
    · obtain ⟨u,neq⟩:=sep _ _ l (Nat.min_le_right ..);exact neq (every u)
    · obtain ⟨u,neq⟩:=sep _ _ r (Nat.min_le_right ..);exact neq (every u).symm
  · intro eq u;rw [clipped m u,clipped n u,eq]
theorem nearMiss :
    [low 9, low 10].map (fun h=>answer (h++[R2.TernObs.Market.E,A]))=[true,false] ∧
    [low 10,low 11].map (fun h=>answer (h++[D,A]))=[true,false] ∧
    penRows (low 10++[D,A])=[(1,1),(6,0),(19,2)] ∧
    penRows (low 11++[D,A])=[(1,1),(6,0),(11,1),(16,0),(21,2)] := by decide +kernel
#print axioms eleven
#print axioms exactRight
#print axioms nearMiss
end T3Belt

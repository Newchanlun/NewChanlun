module
public import Geometry
import Mathlib.Tactic
namespace ConfirmedTick
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open ChanLab.Signal ChanLab.Tower
open FinClockFrame (rule)
@[expose] public section
theorem greedyHead {xs : List (Seg ℚ)} {pos : Nat} {q : Center ℚ}
    (h : (greedyCenters .maxExt xs pos xs.length).head?=some q) :
    firstSeedIn xs pos xs.length=some q.start ∧ xs.extract q.start q.stop=q.cover := by
  rw [greedyCenters] at h; split at h
  · contradiction
  · rename_i s seed; dsimp only at h; split at h
    · contradiction
    · rename_i z wz; split at h
      · cases Option.some.inj h
        obtain ⟨st,sp,cov,_⟩ := win_fields_exact wz
        rw [st,sp]; exact ⟨seed,cov⟩
      · contradiction

theorem greedyChain (zz : Zigzag ℚ) (ali : Aligned zz.val.items) (pos : Nat) :
    (greedyCenters .maxExt zz.val.items pos zz.val.items.length).IsChain (BlocksPair zz.val.items) := by
  generalize fuel : zz.val.items.length-pos=n
  induction n using Nat.strong_induction_on generalizing pos with
  | ind n rec =>
    rw [greedyCenters]
    split
    · simp
    · rename_i s seed; dsimp only; split
      · simp
      · rename_i p wp; split
        · rename_i inc
          let stop := centerStop .maxExt zz.val.items s zz.val.items.length
          have size := firstSeedIn_some_info seed
          have less : zz.val.items.length-stop < zz.val.items.length-pos := by
            have bounds := (win_fields_exact wp).2.2.2.2; dsimp [stop]; omega
          have ih := rec (zz.val.items.length-stop) (by omega) stop rfl
          have sp := (win_fields_exact wp).2.1
          have pc : zz.val.items.extract p.start p.stop=p.cover := by
            obtain ⟨st,en,c,_⟩ := win_fields_exact wp; simpa [st,en] using c
          cases eq : greedyCenters .maxExt zz.val.items stop zz.val.items.length with
          | nil => simp
          | cons q rest =>
            have ⟨fs,qc⟩ := greedyHead (show (greedyCenters .maxExt zz.val.items stop zz.val.items.length).head?=some q by rw [eq]; rfl)
            rw [eq] at ih
            exact List.isChain_cons_cons.mpr ⟨pairFromGreed ali pc qc (by simpa only [sp] using fs),ih⟩
        · simp

theorem suffixChain {α : Type} (p : α → Bool) {xs : List α}
    (mon : xs.Pairwise (fun a b => p a=true → p b=true)) {r : α → α → Prop}
    (all : xs.IsChain r) : (xs.filter p).IsChain r := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp mon
    by_cases ok : p a=true
    · have eq : t.filter p=t := List.filter_eq_self.mpr (fun b hb => first b hb ok)
      simpa [ok,eq] using all
    · simpa [ok] using ih rest all.tail

/-- 可见切点令同域表为空或为最后尾账的后缀。对真实确认行使用，不以规范行替代。 -/
theorem scopeChain {h : List ℚ} {f : DivFrame rule 0 h} (ok : frame? h=some f) (since : Nat) :
    (DivGeometry.sameScope f.stage since h.length).IsChain (BlocksPair f.stage.steps) := by
  obtain ⟨j,de,lag,_,st⟩ := tickSources ok
  let ps := h.take (j+1)
  let xs := segsOfPts ps
  let ms := 0::confirmedRow rule 0 xs
  obtain ⟨zz,ze⟩ := rawZig h j de (by omega)
  have al : Aligned zz.val.items := by rw [ze]; exact rawAligned _
  have chain (pos : Nat) : (greedyCenters .maxExt xs pos xs.length).IsChain (BlocksPair xs) := by
    simpa only [ze] using greedyChain zz al pos
  cases hl : certifyStage .maxExt rule 0 0 xs ms with
  | none => unfold stage? at st; dsimp only at st; dsimp only [ms,xs,ps] at hl; rw [hl] at st; contradiction
  | some l =>
    have eq : f.stage=⟨0,rule,xs,ms,l,fun i => xs[i]?.map Seg.dir,fun _ _ => rfl⟩ := by
      unfold stage? at st; dsimp only at st; dsimp only [ms,xs,ps] at hl; rw [hl] at st; exact (Option.some.inj st).symm
    rw [eq]
    unfold DivGeometry.sameScope; dsimp only; split
    · simp
    · rename_i clear
      let last := ms.getLast l.validMarks.1
      have lastOK : last≤since := by
        by_contra! after
        have mem := List.getLast_mem l.validMarks.1
        have bound := l.validMarks.2.2 last mem
        have idx : last-1<xs.length := by omega
        have seen := FrozenReach.polylineVisible (ps:=ps) (n:=h.length) (by simp only [ps,List.length_take]; omega) xs[last-1] (List.getElem_mem idx)
        apply clear; exact List.any_eq_true.mpr ⟨last,mem,by simp [after,List.getElem?_eq_getElem idx,seen]⟩
      rw [FrozenReach.decomposition hl,List.filter_append,FrozenReach.postCut l since lastOK,List.nil_append]
      apply suffixChain _ _ (chain last)
      apply (greedyCenters_spec .maxExt xs last xs.length le_rfl).2.1.imp
      intro a b ab m
      simp only [decide_eq_true_eq] at m ⊢
      exact m.trans ((show a.start≤a.stop by simp [Center.stop]).trans ab)
end
end ConfirmedTick

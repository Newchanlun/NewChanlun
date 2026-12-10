import CanonicalDepth
import Chan.Defs.Base.Instance
import Scratch.WF1M9RevLive
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Order
open R2.CanonDeep
namespace R2.StreamDepth
set_option linter.unusedSimpArgs false
abbrev Obs := Bar ℚ × Span
def point (v:ℚ) (i:Nat) : Obs := (⟨v,v,le_rfl⟩,⟨i,i,le_rfl⟩)
def mergeO (a b:Obs):Obs := (hullInterval a.1 [b.1],a.2.join b.2)
structure State where
  prev : Obs
  cur : Obs
  first : Option Dir
  dir : Option Dir
  rev : List Obs
def initial (a:Obs):State := ⟨a,a,none,none,[]⟩
def advance (s:State) (x:Obs) : State :=
  match rangeStep s.prev.1 x.1 with
  | none => ⟨x,mergeO s.cur x,s.first,s.dir,s.rev⟩
  | some d =>
    if s.dir.isSome && s.dir ≠ some d then ⟨x,mergeO s.prev x,s.first,some d,s.cur::s.rev⟩
    else ⟨x,mergeO s.cur x,s.first.orElse fun _=>some d,some d,s.rev⟩
theorem walkFold (s:State) (xs:List Obs) :
  priceRuns.walk s.prev s.cur s.first s.dir s.rev xs =
    let t:=xs.foldl advance s;(t.first,t.cur::t.rev) := by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>
    rw [priceRuns.walk,List.foldl_cons,←ih]
    cases h:rangeStep s.prev.1 x.1 with
    | none=>simp [advance,h,mergeO]
    | some d=>by_cases e:s.dir.isSome=true ∧ s.dir ≠ some d <;> simp [advance,h,e,mergeO]
def obsFrom (i:Nat) : List ℚ→List Obs
  | []=>[]
  | v::vs => point v i :: obsFrom (i+1) vs
def closedObs : List Obs→AltSeq ℚ
  | []=>⟨[],.nil⟩
  | a::xs =>
    let t:=xs.foldl advance (initial a)
    match t.first with | none=>⟨[],.nil⟩ | some d=>(alternateRanges d t.rev.reverse).val
def closedTicks (h:List ℚ) := closedObs (obsFrom 0 h)
theorem altSnoc (d:Dir) (l:List Obs) (x:Obs) :
    (alternateRanges d (l++[x])).val.items.dropLast=(alternateRanges d l).val.items := by
  induction l generalizing d with
  | nil=>rfl
  | cons a l ih=>
    rcases a with ⟨r,s⟩
    simp only [List.cons_append,alternateRanges]
    have ne : (alternateRanges d.flip (l++[x])).val.items ≠ [] := by
      cases l with | nil=>simp [alternateRanges] | cons b l=>rcases b with ⟨_,_⟩;simp [alternateRanges]
    rw [List.dropLast_cons_of_ne_nil ne,ih]
theorem closed_actual (l:List Obs) : (closedObs l).items=(priceRuns l).items.dropLast := by
  cases l with
  | nil=>rfl
  | cons a xs=>
    simp only [closedObs,priceRuns]
    have he:=walkFold (initial a) xs
    change priceRuns.walk a a none none [] xs=_ at he
    rw [he]; dsimp only
    cases (xs.foldl advance (initial a)).first with
    | none=>rfl
    | some d=>simp only [List.reverse_cons];exact (altSnoc _ _ _).symm

theorem obs_append (i:Nat) (a b:List ℚ) :
 obsFrom i (a++b) = obsFrom i a ++ obsFrom (i+a.length) b := by
 induction a generalizing i with
 | nil=>simp [obsFrom]
 | cons x xs ih=>simp [obsFrom,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem altMono (d:Dir) {l m:List Obs} (hp:l<+:m) :
    (alternateRanges d l).val.items <+: (alternateRanges d m).val.items := by
 obtain ⟨t,rfl⟩:=hp
 induction l generalizing d with
 | nil=>exact List.nil_prefix
 | cons a l ih=>rcases a with ⟨r,s⟩;exact (List.prefix_cons_inj _).mpr (ih d.flip)
theorem advFacts (s:State) (x:Obs) :
 (∀ d,s.first=some d → (advance s x).first=some d) ∧
 s.rev.reverse <+: (advance s x).rev.reverse := by
 cases h:rangeStep s.prev.1 x.1 with
 | none=>simp [advance,h]
 | some d=>
   by_cases e:s.dir.isSome=true ∧ s.dir ≠ some d
   · simp [advance,h,e]
   · simp [advance,h,e]; intro z hz; simp [hz]
theorem foldFacts (s:State) (xs:List Obs) :
 (∀ d,s.first=some d → (xs.foldl advance s).first=some d) ∧
 s.rev.reverse <+: (xs.foldl advance s).rev.reverse := by
 induction xs generalizing s with
 | nil=>simp
 | cons x xs ih=>
   exact ⟨fun d hd=>(ih _).1 _ ((advFacts s x).1 d hd),(advFacts s x).2.trans (ih _).2⟩
theorem closedMono {l m:List ℚ} (hp:l<+:m) :
 (closedTicks l).items <+: (closedTicks m).items := by
 obtain ⟨t,rfl⟩:=hp
 unfold closedTicks
 rw [obs_append]
 cases obsFrom 0 l with
 | nil=>exact List.nil_prefix
 | cons a xs=>
   simp only [List.cons_append,closedObs,List.foldl_append]
   let s:=xs.foldl advance (initial a)
   have hf:=foldFacts s (obsFrom (0+l.length) t)
   generalize hs : xs.foldl advance (initial a) = u at *
   have hf := foldFacts u (obsFrom (0+l.length) t)
   cases h:u.first with
   | none=>exact List.nil_prefix
   | some d=>rw [hf.1 _ h]; exact altMono d hf.2
end R2.StreamDepth

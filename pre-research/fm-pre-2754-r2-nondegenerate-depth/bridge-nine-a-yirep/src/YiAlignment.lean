module
public import YiWalk
@[expose] public section
namespace Yi
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CleanSplit Chan.Proofs.CenterBasics
open Scratch.W5M9
universe u
variable {P : Type u} [LinearOrder P]

abbrev Unit (P : Type u) [LinearOrder P] := Nat × Nat × Center P
abbrev stops (l : List (Unit P)) := l.map (fun x => x.2.1)

theorem chainFromStop (rc : Bool) (d : TrendKind) (z : Center P) (a : Nat) (l : List (Unit P)) :
    (chainFrom rc d z a l).1 ∈ a :: stops l := by
  induction l generalizing z a with
  | nil => exact .head _
  | cons x l ih =>
    rw [chainFrom]
    split
    · exact .tail _ (ih _ _)
    · exact .head _

theorem chainHeadStop (rc : Bool) (l : List (Unit P)) {d : TrendKind} {j : Nat} {b : Bool}
    (h : chainHead? rc l = some (d,j,b)) : j ∈ stops l := by
  cases l with
  | nil => simp [chainHead?] at h
  | cons x l =>
    cases l with
    | nil =>
      simp [chainHead?] at h
      exact List.mem_singleton.mpr h.2.1.symm
    | cons y l =>
      rw [chainHead?] at h
      split at h
      · obtain ⟨_,rfl,_⟩ := Option.some.inj h
        exact .head _
      · rename_i d' hd
        have eq := congrArg (fun o : Option (TrendKind × Nat × Bool) => o.map (fun v => v.2.1)) h
        simp only [Option.map_some,Option.some.injEq] at eq
        rw [← eq]
        exact .tail _ (chainFromStop rc d' y.2.2 y.2.1 l)

theorem repStops {xs : List (Seg P)} (ls : List (Nat × Nat × List Nat)) {j : Nat}
    (h : j ∈ stops (unitsOfBlocks .rep xs ls)) : j ∈ ls.map (fun x => x.2.1) := by
  induction ls with
  | nil => simp [unitsOfBlocks,stops] at h
  | cons x l ih =>
    obtain ⟨a,e,q⟩ := x
    cases hw : (blockCenters xs a e).getLast? with
    | none => simp [unitsOfBlocks,blockUnits,hw,stops] at h
    | some z =>
      simp [unitsOfBlocks,blockUnits,hw,stops] at h
      rcases h with rfl|h
      · exact .head _
      · exact .tail _ (ih (by simpa [stops] using h))

theorem yiNextInSub (p : TrendTypeParams) (hp : p.units = .rep) (sub : BlockRule.{u})
    (k : Nat) (xs : List (Seg P)) (q : List Nat) {a j : Nat}
    (h : subNext? (trendTypeRuleWith p sub) k xs q a = some j) : j ∈ subRow sub k xs := by
  rw [Nine.next_eq] at h
  have hm := List.mem_of_mem_head? (show j ∈ (winners (trendTypeRuleWith p sub) k xs q a).head? by simp [h])
  unfold winners at hm
  obtain ⟨⟨t,sc⟩, ht,rfl⟩ := List.mem_map.mp hm
  have hr := (mem_ends _ _ _ (List.mem_filter.mp ht).1).2.2
  change (match trendTypeEnd? p sub k xs a with
    | some e => if t == e then some 0 else none | none => none) = some sc at hr
  cases he : trendTypeAt? p sub k xs a with
  | none => simp [trendTypeEnd?,he] at hr
  | some v =>
    obtain ⟨d,e,b⟩ := v
    by_cases eq : t=e
    · subst t
      have hmem := chainHeadStop _ _ he
      obtain ⟨v,hv,hve⟩ := List.mem_map.mp hmem
      apply List.mem_cons_of_mem
      apply repStops (xs:=xs)
      have hfull := List.dropWhile_subset _ hv
      refine List.mem_map.mpr ⟨v,?_,hve⟩
      simpa only [unitStream,hp] using hfull
    · cases b <;> cases tail : p.openTail <;> simp [trendTypeEnd?,he,tail,eq] at hr

theorem rowSubset (p : TrendTypeParams) (hp : p.units = .rep) (sub : BlockRule.{u})
    (k : Nat) (xs : List (Seg P)) {i : Nat}
    (hi : i ∈ subRow (trendTypeRuleWith p sub) k xs) : i ∈ subRow sub k xs := by
  let r := trendTypeRuleWith p sub
  have aux (f : Nat) (q : List Nat) (a : Nat) (mem : a ∈ subRow sub k xs)
      (h : i ∈ Nine.rowFrom r k xs f q a) : i ∈ subRow sub k xs := by
    induction f generalizing a q with
    | zero =>
      have eq : i=a := by simpa [Nine.rowFrom,subBlocksAux] using h
      exact eq ▸ mem
    | succ f ih =>
      cases nx : subNext? r k xs q a with
      | none =>
        rw [Nine.rowSingle f nx] at h
        rwa [List.mem_singleton.mp h]
      | some e =>
        rw [Nine.rowCons f nx] at h
        rcases List.mem_cons.mp h with rfl|hm
        · exact mem
        · exact ih _ _ (yiNextInSub p hp sub k xs q nx) hm
  exact aux _ [] 0 (.head _) hi

/-- 从全局单元流定位真实切点；此前的子块连同其前导逐块消费，不在 i 处另起行走。 -/
theorem localPair (zz : Zigzag P) (sub : BlockRule.{u}) {i s t : Nat} {z v : Center P}
    (h1 : firstSeedFrom zz.val.items i = some s) (w : Center.window? zz.val.items s (s+3) = some z)
    (h2 : firstSeedFrom zz.val.items (s+3) = some t) (w' : Center.window? zz.val.items t (t+3) = some v)
    (f : Nat) (q : List Nat) (a : Nat) (rem : zz.val.items.length-a ≤ f)
    (hi : i ∈ Nine.rowFrom (ruleBing sub) 0 zz.val.items f q a) :
    ∃ rest, (reps zz sub f q a).dropWhile (fun x => x.1 != i) =
      (i,s+3,z)::(s+3,t+3,v)::rest := by
  have is := (firstSeedFrom_info h1).1
  have st := (firstSeedFrom_info h2).1
  have hl := (window?_le_len w').2
  have ai := Nine.rowFrom_ge _ _ _ _ _ _ _ hi
  induction f generalizing q a with
  | zero => omega
  | succ f ih =>
    by_cases eq : a=i
    · subst a
      cases f with
      | zero => omega
      | succ f =>
        rw [repsStep zz sub h1 w, repsStep zz sub h2 w']
        exact ⟨reps zz sub f ((s+3)::i::q) (t+3), by simp⟩
    · cases hf : firstSeedFrom zz.val.items a with
      | none =>
        rw [Nine.rowSingle _ (leadNextNone sub hf q)] at hi
        exact False.elim (eq (List.mem_singleton.mp hi).symm)
      | some b =>
        obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (firstSeedFrom_info hf).2.1
        rw [Nine.rowCons _ (leadNext sub hf q)] at hi
        have hi' := (List.mem_cons.mp hi).resolve_left (Ne.symm eq)
        have ab := (firstSeedFrom_info hf).1
        obtain ⟨l,hh⟩ := ih (a::q) (b+3) (by omega) hi' (Nine.rowFrom_ge _ _ _ _ _ _ _ hi')
        refine ⟨l,?_⟩
        rw [repsStep zz sub hf hu]
        simpa [eq] using hh
end Yi

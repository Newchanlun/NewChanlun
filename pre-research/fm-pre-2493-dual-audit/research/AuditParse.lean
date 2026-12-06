import Chan.Defs.Base.Segment
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base
namespace AuditParse
variable {P : Type _} [LinearOrder P]
private theorem ofPens {i : Nat} {r : Option SegTermKind} {l : List (Pen P)} {s : Segment P}
    (h : segmentOfPens i r l = some s) :
    l = s.a :: s.b :: s.c :: s.more ∧ s.endedBy = r := by
  unfold segmentOfPens at h
  split at h
  · split at h <;> simp_all
    subst s
    simp
  · contradiction

private theorem ofBreak {cfg : SegRuleConfig} {d : Dir} {b a : List (Pen P)} {k : SegTermKind}
    (h : segmentBreak cfg d b a = some k) : ∃ f rest, a = f :: rest ∧ f.dir ≠ d := by
  unfold segmentBreak at h
  split at h
  · rename_i l f g t rest
    refine ⟨l,_,rfl,?_⟩
    intro he
    simp [he] at h
  · contradiction

private theorem found {α β : Type _} {l : List α} {f : α → Option β} {b : β}
    (h : l.findSome? f = some b) : ∃ a, f a = some b := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    change (match f a with | some v => some v | none => _) = some b at h
    cases e : f a with
    | some v => exact ⟨a,by simpa [e] using h⟩
    | none => exact ih (by simpa [e] using h)

private theorem next_spec {cfg : SegRuleConfig} {i : Nat} {l : List (Pen P)} {s : Segment P}
    (h : nextSegment cfg i l = some s) :
    l.head? = some s.a ∧ (s.endedBy.isSome = true →
      ∃ f rest, l.drop (3+s.more.length) = f :: rest ∧ f.dir ≠ s.a.dir) := by
  cases l with
  | nil => simp [nextSegment] at h
  | cons p ps =>
    unfold nextSegment at h
    dsimp only at h
    generalize e : List.findSome? _ _ = ans at h
    cases ans with
    | none =>
      simp only [Option.orElse_none] at h
      obtain ⟨n,hn⟩ := found h
      obtain ⟨hc,hr⟩ := ofPens hn
      have hp : p = s.a := by
        cases n with
        | zero => simp at hc
        | succ n => simpa using (congrArg List.head? hc)
      exact ⟨by simp [hp],by simp [hr]⟩
    | some y =>
      change some y = some s at h
      cases h
      obtain ⟨n,hn⟩ := found e
      split at hn
      · contradiction
      · split at hn
        · contradiction
        · rename_i k hk
          obtain ⟨hc,_⟩ := ofPens hn
          obtain ⟨f,rest,hd,hne⟩ := ofBreak hk
          have hpos : p = s.a := by
            cases n with
            | zero => simp at hc
            | succ n => simpa using congrArg List.head? hc
          refine ⟨by simp [hpos],fun _ => ⟨f,rest,?_,hpos ▸ hne⟩⟩
          have hlen := congrArg List.length hc
          simp at hlen
          have hlt : n < (p::ps).length := by
            by_contra! hn
            rw [List.drop_eq_nil_iff.mpr hn] at hd
            contradiction
          have : n = 3 + s.more.length := by
            simp at hlt
            omega
          simpa [this] using hd

private theorem walk_ok (cfg : SegRuleConfig) (i : Nat) (l : List (Pen P)) (n : Nat) :
    (segmentTrace.walk cfg i l n).IsChain (fun s t => s.a.dir ≠ t.a.dir) ∧
    ∀ s ∈ (segmentTrace.walk cfg i l n).head?, l.head? = some s.a := by
  induction n generalizing i l with
  | zero => simp [segmentTrace.walk]
  | succ n ih =>
    cases hn : nextSegment cfg i l with
    | none => simp [segmentTrace.walk,hn]
    | some s =>
      obtain ⟨hs,hd⟩ := next_spec hn
      by_cases h : s.endedBy.isSome = true
      · simp only [segmentTrace.walk, hn, h, ↓reduceIte]
        refine ⟨?_,by simpa using hs⟩
        obtain ⟨f,rest,hl,hne⟩ := hd h
        let u := segmentTrace.walk cfg (i + (3+s.more.length)) (l.drop (3+s.more.length)) n
        have ht := ih (i + (3+s.more.length)) (l.drop (3+s.more.length))
        change u.IsChain _ ∧ (∀ t ∈ u.head?, _) at ht
        change (s :: u).IsChain _
        cases he : u with
        | nil => simp
        | cons t ts =>
          rw [List.isChain_cons_cons]; rw [he] at ht
          have hh := ht.2 t (by simp)
          rw [hl] at hh
          have hft : f = t.a := by simpa using hh
          exact ⟨fun h' => hne (hft ▸ h'.symm), ht.1⟩
      · simp [segmentTrace.walk,hn,h,hs]

private theorem go_ok (xs : List (Seg P)) (d : Dir)
    (ha : xs.IsChain (fun a b => a.dir ≠ b.dir))
    (hh : ∀ a ∈ xs.head?, a.dir = d) :
    (parseSegments.go d xs).val.items = xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons a rest ih =>
    have had := hh a (by simp)
    have hn : ∀ b ∈ rest.head?, b.dir = d.flip := by
      cases rest with
      | nil => simp
      | cons b bs =>
        simp only [List.head?_cons, Option.mem_some_iff]
        have hne := (List.isChain_cons_cons.mp ha).1
        rw [had] at hne
        cases hd : d <;> cases hb : b.dir <;> simp_all [Dir.flip]
    have tail := ih d.flip ha.tail hn
    change (if _ : a.dir = d then a else _) :: (parseSegments.go d.flip rest).val.items = a :: rest
    simp [had,tail]

theorem parse_records_exact (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) :
    (parseSegments cfg pens start).items = (segmentTrace cfg pens start).map Segment.toSeg := by
  have ht := (walk_ok cfg start (pens.drop start) (pens.drop start).length).1
  change (segmentTrace cfg pens start).IsChain _ at ht
  have ha : ((segmentTrace cfg pens start).map Segment.toSeg).IsChain (fun a b => a.dir ≠ b.dir) :=
    List.isChain_map_of_isChain Segment.toSeg (fun _ _ h => h) ht
  unfold parseSegments
  cases he : (segmentTrace cfg pens start).map Segment.toSeg with
  | nil => rfl
  | cons s ss =>
    rw [he] at ha
    exact go_ok _ _ ha (by simp)
#print axioms parse_records_exact
end AuditParse

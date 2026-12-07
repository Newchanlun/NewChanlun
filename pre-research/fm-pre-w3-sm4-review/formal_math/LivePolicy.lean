module
public import MorePolicy
@[expose] public section
namespace AuditPolicy
open Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics
variable {P : Type _} [LinearOrder P]
abbrev liveList (d : Decomposition P) (v : StrengthJudge P) (c : Nat) :=
  (events d v c).filter (active d v c)
theorem liveSide (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :
    ((liveList d j c).any fun x => x.2 == s) = constructionActive d j s c := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,liveList,List.mem_filter,beq_iff_eq,Seal.memberAct]
  constructor
  · rintro ⟨⟨o,t⟩,⟨hm,ha⟩,rfl⟩
    obtain ⟨hb,hf⟩ := (memEvents _ _ _ _ _).mp hm
    exact ⟨o,hb,hf,by simpa [active,Option.any_eq_true] using ha⟩
  · rintro ⟨o,hb,hf,e,he,hi⟩
    exact ⟨(o,s),⟨(memEvents _ _ _ _ _).mpr ⟨hb,hf⟩,by simp [active,he,hi]⟩,rfl⟩
theorem fixedLive (d : Decomposition P) (j : StrengthJudge P) (c : Nat) {q : Nat × Dir}
    (h : q ∈ liveList d j c) :
    fixed d j c q = some (if q.2 = .up then .bottom else .top) := by
  have ha := (List.mem_filter.mp h).2
  cases he : d.reorigin? q.1 with
  | none => simp [active,he] at ha
  | some e =>
    simp [active,he] at ha
    simp only [fixed,he,Option.bind_some]
    cases hs : q.2 <;> rw [hs] at ha
    · exact (rhythmAt?_eq_bottom_iff _ _ _).mpr ha
    · exact (rhythmAt?_eq_top_iff _ _ _).mpr ha
def prefSide (p : Pol) (d : Decomposition P) (c : Nat) (live : List (Nat × Dir)) (last : Nat × Dir) : Dir :=
  let u := live.any (fun x => x.2 == .up)
  let t := live.any (fun x => x.2 == .down)
  let pref := if u && t then
      if p == .unionOldCenter && last.1 != c then
        (live.reverse.find? (fun x => (d.recent x.1 c).isSome)).getD last else last
    else last
  if u && !t then .up else if t && !u then .down else pref.2
theorem unionRead (p : Pol) (d : Decomposition P) (j : StrengthJudge P) (c : Nat)
    (hp : p ≠ .earliest) (hc : c ≤ d.steps.length) {last : Nat × Dir}
    (hl : (events d j c).getLast? = some last)
    (s : Dir) (hs : prefSide p d c (liveList d j c) last = s) (ha : constructionActive d j s c = true) :
    readP p d j c = some (if s = .up then .bottom else .top) := by
  have hu := (liveSide d j s c).trans ha
  obtain ⟨q,hq,hqs⟩ := List.any_eq_true.mp hu
  let pred := fun (x : Nat × Dir) => x.2 == s
  have hx : ∃ a, (liveList d j c).reverse.find? pred = some a := by
    rw [← Option.isSome_iff_exists,List.find?_isSome]
    exact ⟨q,List.mem_reverse.mpr hq,hqs⟩
  obtain ⟨a,hh⟩ := hx
  have hmem := List.mem_reverse.mp (List.mem_of_find?_eq_some hh)
  have hside : a.2 = s := by simpa [pred] using (List.find?_some hh : pred a = true)
  have hchoice : choose p d j c = some a := by
    unfold choose
    simp only [Nat.not_lt.mpr hc,ite_false,hl]
    cases p
    · contradiction
    all_goals
      change some (((liveList d j c).reverse.find? (fun x => x.2 == prefSide _ d c (liveList d j c) last)).getD last) = some a
      rw [hs]
      exact congrArg some (by change (Option.getD ((liveList d j c).reverse.find? pred) last) = a; rw [hh]; rfl)
  simpa [readP,hchoice,hside] using (fixedLive d j c hmem)
theorem anyLiveLast (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat)
    (h : constructionActive d j s c = true) : c ≤ d.steps.length ∧ ∃ last, (events d j c).getLast? = some last := by
  obtain ⟨o,hoc,hf,e,he,hi⟩ := (Seal.memberAct _ _ _ _).mp h
  have hc := (Seal.sideOfIn _ _ _ _ hi).2
  rw [(Seal.fields _ _ he).2.1] at hc
  have hm := (memEvents d j c o s).mpr ⟨hoc,hf⟩
  refine ⟨hc,?_⟩
  cases hl : (events d j c).getLast? with
  | none => simp_all
  | some x => exact ⟨x,rfl⟩
theorem unionOnly (p : Pol) (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat)
    (hp : p ≠ .earliest) (ha : constructionActive d j s c = true)
    (hb : constructionActive d j s.flip c = false) :
    readP p d j c = some (if s = .up then .bottom else .top) := by
  obtain ⟨hc,last,hl⟩ := anyLiveLast _ _ _ _ ha
  apply unionRead p d j c hp hc hl s _ ha
  simp only [prefSide,liveSide d j .up c,liveSide d j .down c]
  cases s <;> simp_all [Dir.flip]
theorem unionStart (p : Pol) (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat)
    (hp : p ≠ .earliest) (hit : firstPointAt d j s c = true) :
    readP p d j c = some (if s = .up then .bottom else .top) := by
  have ha := Seal.globalEnd _ _ s _ (Seal.atHit _ _ s _ hit)
  obtain ⟨hc,last,hl⟩ := anyLiveLast _ _ _ _ ha
  have hmax := lastAnchor d j c hc
  rw [hl,Seal.selfAnchor _ _ s _ hit] at hmax
  have ho : last.1 = c := Option.some.inj hmax
  have side := (memEvents _ _ _ last.1 last.2).mp (List.mem_of_getLast? hl)
  rw [ho] at side
  have hs : last.2 = s := by
    have hex := Seal.exclusive d j c
    cases s <;> cases h2 : last.2 <;> simp_all
  apply unionRead p d j c hp hc hl s _ ha
  simp only [prefSide,liveSide d j .up c,liveSide d j .down c,ho,hs]
  cases s <;> cases hu : constructionActive d j .up c <;> cases ht : constructionActive d j .down c <;> simp_all
theorem unionMiddle (p : Pol) (d : Decomposition P) (j : StrengthJudge P) (c : Nat)
    (hp : p ≠ .earliest) (hr : readP p d j c = some .middle) :
    constructionActive d j .up c = false ∧ constructionActive d j .down c = false := by
  cases hu : constructionActive d j .up c <;> cases ht : constructionActive d j .down c
  · simp
  · have := unionOnly p d j .down c hp ht hu
    simp_all
  · have := unionOnly p d j .up c hp hu ht
    simp_all
  · obtain ⟨hc,last,hl⟩ := anyLiveLast _ _ _ _ hu
    let s := prefSide p d c (liveList d j c) last
    have hb : constructionActive d j s c = true := by cases hs : s <;> assumption
    have h := unionRead p d j c hp hc hl s rfl hb
    rw [hr] at h
    split at h <;> contradiction
end AuditPolicy

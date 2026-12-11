module
public import Poly
import Mathlib.Tactic
namespace ConfirmedTick
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CenterBasics Chan.Proofs.SameLevelSearchLead ChanLab.Signal
@[expose] public section
abbrev Separated (d : Dir) (p q : Center ℚ) :=
  match d with | .up => gapUp p.zZone.hull q.zZone.hull | .down => gapDown p.zZone.hull q.zZone.hull
def Aligned (xs : List (Seg ℚ)) := ∀ s ∈ xs, s.zigStart=s.entry ∧ s.zigEnd=s.exit
theorem rawAligned (ps : List ℚ) : Aligned (ChanLab.Tower.segsOfPts ps) := by
  intro s hs
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
  rw [atLine]; exact endsLine .. 

/-- 若单根连接段真向分离方向推进，后枢核中有价同时落在连接段及后枢的头两段。
因此连接段本身就是更早可成核的起点。 -/
theorem earlierSeed {p q : Center ℚ} {x b : Seg ℚ} (d : Dir)
    (touch : overlaps p.core x.range)
    (diff : x.dir ≠ b.dir) (back : b.dir ≠ q.a.dir)
    (joined : x.zigEnd=b.zigStart) (joined' : b.zigEnd=q.a.zigStart)
    (sep : Separated d p q) (prog : ahead d b.zigEnd b.zigStart=true) :
    (seedBounds b q.a q.b).1 ≤ (seedBounds b q.a q.b).2 := by
  obtain ⟨ha,hb,_⟩ := seed_contains_core q
  have pc := zZone_hull_contains_core p
  have qc := zZone_hull_contains_core q
  have common (v : ℚ) (lo : b.range.lo≤v) (hi : v≤b.range.hi)
      (lo' : q.core.lo≤v) (hi' : v≤q.core.hi) :
      (seedBounds b q.a q.b).1 ≤ (seedBounds b q.a q.b).2 := by
    change max (max _ _) _ ≤ min (min _ _) _
    exact (max_le (max_le lo (ha.1.trans lo')) (hb.1.trans lo')).trans
      (le_min (le_min hi (hi'.trans ha.2)) (hi'.trans hb.2))
  have ol : p.core.lo≤x.range.hi := (le_max_left ..).trans (touch.trans (min_le_right ..))
  have oh : x.range.lo≤p.core.hi := (le_max_right ..).trans (touch.trans (min_le_left ..))
  cases d with
  | down =>
    change q.zZone.hull.hi<p.zZone.hull.lo at sep
    have below := qc.2.trans (sep.le.trans pc.1)
    cases hd : b.dir with
    | up => simp [ahead,Seg.zigStart,Seg.zigEnd,hd,not_lt.mpr b.range.ordered] at prog
    | down =>
      have xd : x.dir=.up := by cases e : x.dir <;> simp_all
      have ad : q.a.dir=.up := by cases e : q.a.dir <;> simp_all
      simp only [Seg.zigStart,Seg.zigEnd,xd,hd,ad] at joined joined'
      exact common q.core.lo (joined' ▸ ha.1) (q.core.ordered.trans (below.trans (ol.trans_eq joined))) le_rfl q.core.ordered
  | up =>
    change p.zZone.hull.hi<q.zZone.hull.lo at sep
    have above := pc.2.trans (sep.le.trans qc.1)
    cases hd : b.dir with
    | down => simp [ahead,Seg.zigStart,Seg.zigEnd,hd,not_lt.mpr b.range.ordered] at prog
    | up =>
      have xd : x.dir=.down := by cases e : x.dir <;> simp_all
      have ad : q.a.dir=.down := by cases e : q.a.dir <;> simp_all
      simp only [Seg.zigStart,Seg.zigEnd,xd,hd,ad] at joined joined'
      exact common q.core.hi ((joined ▸ oh).trans (above.trans q.core.ordered)) (joined' ▸ ha.2) q.core.ordered le_rfl

def BlocksPair (xs : List (Seg ℚ)) (p q : Center ℚ) : Prop :=
  ∀ d b l, xs[p.stop]?=some b → xs[q.start-1]?=some l → p.stop<q.start →
    Separated d p q → ahead d l.exit b.entry ≠ true

theorem pairFromGreed {zz : Zigzag ℚ} (ali : Aligned zz.val.items)
    {p q : Center ℚ} (pCover : zz.val.items.extract p.start p.stop=p.cover)
    (qCover : zz.val.items.extract q.start q.stop=q.cover)
    (start : firstSeedIn zz.val.items p.stop zz.val.items.length=some q.start) :
    BlocksPair zz.val.items p q := by
  let xs := zz.val.items
  intro d b l eb el gap sep prog
  have fr := FrozenReach.sameSeed start
  change firstSeedFrom xs p.stop=some q.start at fr
  have one : q.start=p.stop+1 := (zigzag_firstSeedFrom_le_succ zz fr).resolve_left (by omega)
  have same : l=b := by rw [show q.start-1=p.stop by omega,eb] at el; exact (Option.some.inj el).symm
  subst l
  have falseSeed := (firstSeedIn_some_info start).2.2.2 p.stop le_rfl gap
  have i0 : p.stop<xs.length := (List.getElem?_eq_some_iff.mp eb).1
  have room : q.start+3 ≤ xs.length := (firstSeedIn_some_info start).2.1
  have pos : p.start<p.stop := by simp [Center.stop,Center.cover]
  let ix := p.stop-1
  have ixp : ix+1=p.stop := by dsimp [ix]; omega
  let x := xs[ix]'(by omega)
  have xm : x ∈ p.cover := by
    rw [←pCover]
    have hit : (xs.extract p.start p.stop)[ix-p.start]?=some x := by
      rw [List.getElem?_eq_getElem (by simp [List.extract]; omega)]
      simp only [List.extract,List.getElem_take,List.getElem_drop]
      simp [x,show p.start+(ix-p.start)=ix by omega]
    exact List.mem_of_getElem? hit
  have ab : xs[q.start]?=some q.a ∧ xs[q.start+1]?=some q.b := by
    have vals (k : Nat) (hk : k<q.stop-q.start) : xs[q.start+k]?=q.cover[k]? := by
      rw [←qCover,List.extract,List.getElem?_take,ite_eq_left hk,List.getElem?_drop]
    exact ⟨by simpa [Center.cover] using vals 0 (by simp [Center.stop,Center.cover]),
           by simpa [Center.cover] using vals 1 (by simp [Center.stop,Center.cover])⟩
  have left (i : Nat) {s t : Seg ℚ} (hs : xs[i]?=some s) (ht : xs[i+1]?=some t) :
      s.dir≠t.dir ∧ s.zigEnd=t.zigStart := by
    obtain ⟨hsi,rfl⟩ := List.getElem?_eq_some_iff.mp hs
    obtain ⟨hti,rfl⟩ := List.getElem?_eq_some_iff.mp ht
    exact ⟨List.isChain_iff_getElem.mp zz.val.alternating i hti,
      List.isChain_iff_getElem.mp ((zipChain xs (fun a b => a.zigEnd=b.zigStart)).mpr zz.property) i hti⟩
  have prev := left ix (s:=x) (List.getElem?_eq_getElem (by omega)) (ixp ▸ eb)
  have next := left p.stop eb (one ▸ ab.1)
  have al := ali b (List.mem_of_getElem? eb)
  have triple := earlierSeed d (cover_overlaps_core p x xm) prev.1 next.1 prev.2 next.2 sep (by simpa [al.1,al.2] using prog)
  have m1 : xs[p.stop+1]?=some q.a := one ▸ ab.1
  have m2 : xs[p.stop+2]?=some q.b := by convert ab.2 using 2; omega
  change CanSeedCenter xs p.stop=false at falseSeed
  change xs[p.stop]?=some b at eb
  simp [CanSeedCenter,eb,m1,m2,triple] at falseSeed
end
end ConfirmedTick

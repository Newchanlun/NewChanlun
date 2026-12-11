module
public import NineTower
@[expose] public section
namespace Nine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Path Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CleanSplit Chan.Proofs.CenterBasics
open Scratch.WF1M9Rev
open ChanLab.Tower
universe u
variable {P : Type u} [LinearOrder P]

theorem evaluatorOfRun {r : BlockRule.{u}} {d : CoarseDirPolicy} {k : Nat} {s : Stage P} {rows}
    (run : Run r d k s rows) (fuel : Nat) (bound : rows.length < fuel) :
    canonicalCutsGo r d k s fuel = rows := by
  induction run generalizing fuel with
  | top he =>
    cases fuel with
    | zero => rfl
    | succ f => simp [canonicalCutsGo,walkRow_eq_of_walk _ _ _ (.stop he)]
  | @next k s row tail lc up asc chk run ih =>
    obtain ⟨js, hh, walk⟩ := blocks_walk r _ _ chk
    obtain ⟨lcLen,raw⟩ := ascend_info s _ _ _ asc
    cases js with
    | nil => simp [hh] at lcLen
    | cons j js =>
      rw [hh] at raw
      cases fuel with
      | zero => simp at bound
      | succ f =>
        have ih' := ih f (by simpa using bound)
        rw [canonicalCutsGo,walkRow_eq_of_walk _ _ _ walk]
        simp only [← raw,asc,ih']

theorem carryRun (zz : Zigzag P) (dir : CoarseDirPolicy)
    (hl : zz.val.items.length=9) (h9 : nineAt zz.val.items 0=true) :
    Run C dir 0 (Stage.bottom zz.val) [[0,9]] ∧
    confirmedCuts C dir zz.val = [[0,9]] := by
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp ((Bool.and_eq_true_iff.mp h9).1)
  have h := carryWins (firstOfSeed (seedOfLong hz)) h9 [] 0
  obtain ⟨g,hg⟩ := coarsen_exists zz.val.items dir (by decide : 0<9) hl.ge
  let top : Stage P := ⟨[g],[0,9]⟩
  have asc : (Stage.bottom zz.val).ascend dir [0,9] = some ([0,9],top) := by
    simp only [Stage.ascend,Stage.bottom,hl]
    change (List.mapM (fun (q : Nat × Nat) => BlockRule.coarsen zz.val.items q.1 q.2 dir) [(0,9)]).bind
      (fun bs => some ([0,9],(⟨bs,[0,9]⟩ : Stage P))) = _
    simp [List.mapM_cons,hg,top]
  have end9 := endsLast C zz.val.items 0 9 [0] hl.le
  have endTop : C.ends 1 top.items [] 0 = [] := carryShort (xs:=top.items) (by decide : 1<3) 1
  have bot := blocks_of_walk C 0 zz.val.items (.step h.1 (.stop end9))
  refine ⟨.next asc bot (.top endTop),?_⟩
  have cb : confirmedRow C 0 zz.val.items = [9] := by rw [confirmedRow,confYes h.1 h.2,confNil end9]
  have ct : confirmedRow C 1 top.items = [] := confNil endTop
  unfold confirmedCuts
  rw [hl,confirmedCutsGo]
  have cb' : confirmedRow C 0 (Stage.bottom zz.val).items = [9] := cb
  rw [cb']
  have raw : [0,9].map (fun idx => (Stage.bottom zz.val).raw[idx]?.getD 0) = [0,9] := by simp [Stage.bottom,hl]
  simp only [raw,asc]; rw [confirmedCutsGo,ct]

theorem bridgeRun (zz : Zigzag P) (p : PastPolicy) (dir : CoarseDirPolicy)
    (hl : zz.val.items.length = 9)
    (w : (Center.window? zz.val.items 0 9).isSome=true) (w6 : CanSeedCenter zz.val.items 6=true) :
    Run (B p) dir 0 (Stage.bottom zz.val) [[0,3,6,9],[0,9]] ∧
    confirmedCuts (B p) dir zz.val = [[0,3,6]] := by
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp w
  have w0 := seedOfLong hz
  have w3 := zigzag_window9_imp_mid_seed zz w
  have hn := zigzag_window9_imp_nineAt zz w
  have hc : cleanNineAt zz.val.items 0 = true := by simp [cleanNineAt,hn,w0,w3,w6]
  obtain ⟨a,b,c,h1,h2,h3,ws,_⟩ := cleanNine_coarsen_upper_seeds zz.val.items (i:=0) (s:=0) (by decide) hc dir
  let up : Stage P := ⟨[a,b,c],[0,3,6,9]⟩
  let up' : Stage P := ⟨[a,b],[0,3,6]⟩
  obtain ⟨g,hg⟩ := coarsen_exists up.items dir (by decide : 0<3) (by rfl)
  let top : Stage P := ⟨[g],[0,9]⟩
  have asc := ascend3 zz.val dir hl h1 h2 h3
  have asc' := ascend2 zz.val dir hl h1 h2
  have ascTop : up.ascend dir [0,9] = some ([0,3],top) := by
    change (List.mapM (fun (q : Nat × Nat) => BlockRule.coarsen up.items q.1 q.2 dir) [(0,3)]).bind
      (fun bs => some ([0,3],(⟨bs,[0,9]⟩ : Stage P))) = _
    simp [List.mapM_cons,hg,top]
  have gw := groupsBottom zz ⟨.openEnd,p⟩ hl w0 w3 w6
  have g0 := groupWins (gw []).1 (by decide) (by omega)
  have g3 := groupWins (gw [0]).2.1 (by decide) (by omega)
  have g6 := groupWins (gw [3,0]).2.2 (by decide) (by omega)
  have gU := groupWins (groupUpper (xs:=up.items) ⟨.openEnd,p⟩ rfl ws []) (by decide) (by rfl)
  have end9 := endsLast (B p) zz.val.items 0 9 [6,3,0] hl.le
  have end3 := endsLast (B p) up.items 1 3 [0] le_rfl
  have endT := groupShort (xs:=top.items) (k:=2) (by decide : 1<3) ⟨.openEnd,p⟩
  have endU' := groupShort (xs:=up'.items) (k:=1) (by decide : 2<3) ⟨.openEnd,p⟩
  have bot := blocks_of_walk (B p) 0 zz.val.items (.step g0.1 (.step g3.1 (.step g6.1 (.stop end9))))
  have mid := blocks_of_walk (B p) 1 up.items (.step gU.1 (.stop end3))
  refine ⟨.next asc bot (.next ascTop mid (.top endT)),?_⟩
  have cb : confirmedRow (B p) 0 zz.val.items = [3,6] := by
    rw [confirmedRow,confYes g0.1 g0.2,confYes g3.1 g3.2,confNo g6.1 g6.2]
  have cu : confirmedRow (B p) 1 up'.items = [] := confNil endU'
  unfold confirmedCuts; rw [hl,confirmedCutsGo]
  have cb' : confirmedRow (B p) 0 (Stage.bottom zz.val).items = [3,6] := cb
  rw [cb']
  have raw : [0,3,6].map (fun idx => (Stage.bottom zz.val).raw[idx]?.getD 0) = [0,3,6] := by simp [Stage.bottom,hl]
  have hu' : confirmedCutsGo (B p) dir 1 up' 8 = [] := by rw [confirmedCutsGo,cu]
  simp only [raw,asc']; exact congrArg ([0,3,6] :: ·) hu'


/-- B 原塔内陈述：少一个冗余前提，另逐项给出两份正式读数。 -/
theorem originalTower (zz : Zigzag P) (p : PastPolicy) (dir : CoarseDirPolicy)
    (hl : zz.val.items.length=9) (w : (Center.window? zz.val.items 0 9).isSome=true)
    (h6 : CanSeedCenter zz.val.items 6=true) :
    (∀ t : LocalCanonicalDecomp (B p) dir zz.val, t.val.cuts = [[0,3,6,9],[0,9]]) ∧
    (∀ t : LocalCanonicalDecomp C dir zz.val, t.val.cuts = [[0,9]]) ∧
    canonicalCuts (B p) dir zz.val = [[0,3,6,9],[0,9]] ∧ confirmedCuts (B p) dir zz.val = [[0,3,6]] ∧
    canonicalCuts C dir zz.val = [[0,9]] ∧ confirmedCuts C dir zz.val = [[0,9]] := by
  have hb := bridgeRun zz p dir hl w h6
  have hc := carryRun zz dir hl (zigzag_window9_imp_nineAt zz w)
  exact ⟨fun t => run_unique _ (run_of_localCanonical t.val t.property.2) hb.1,
    fun t => run_unique _ (run_of_localCanonical t.val t.property.2) hc.1,
    evaluatorOfRun hb.1 _ (by simp [hl]),hb.2,evaluatorOfRun hc.1 _ (by simp [hl]),hc.2⟩
end Nine

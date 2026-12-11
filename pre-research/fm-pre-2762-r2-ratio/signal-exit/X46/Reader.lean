import LockedRead
import LedgerChoice
import Chan.Defs.Signal.Points
namespace X46
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Signal Chan.Defs.Level
open Chan.Exec R2.TopCase
abbrev H := List (Bar Int)
abbrev Z := Center Int
abbrev S := List (Seg Int)

def book (xs : S) (zs : List Z) (order : zs.Pairwise (fun a b => a.stop ≤ b.start))
    (present : ∀ z ∈ zs, z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover) :
    StageLedger rS 1 xs [0] where
  validMarks := by simp
  price i := DirectedEndpoints.fromSeg xs[i.val]
  legal := by simp
  completed := []
  aligned := rfl
  centers := zs
  chronological := order
  actual := present
  respectsCuts := by intro z _ j hj; simp only [List.mem_singleton] at hj; subst j; exact .inl (Nat.zero_le _)
  accounts := by simp
  origin := 0
  originBounded := Nat.zero_le _

private theorem actual {xs : S} {i j : ℕ} {z : Z} (w : Center.window? xs i j = some z) :
    z.start = i ∧ z.stop = j ∧ z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover := by
  obtain ⟨a,b,c,e⟩ := windowFields w
  exact ⟨a,b,by simpa only [b] using c,by simpa only [a,b] using e⟩

/-- 固定两本可运行规则。均只认第一层顶账；在旧窗 [0,7) 后，
分别尝试紧邻种子 [7,10) 或间隔一段的 [8,11)。只收已形成且与旧核严格上离的新核。 -/
def cert (offset : ℕ) (xs : S) (marks : List ℕ) : Option (StageLedger rS 1 xs marks) := do
  if mark : marks = [0] then
    let out : StageLedger rS 1 xs [0] :=
      match wo : Center.window? xs 0 7 with
      | none => book xs [] (by simp) (by simp)
      | some z =>
        let only := book xs [z] (by simp) (by simpa using (actual wo).2.2)
        match wn : Center.window? xs (7+offset) (10+offset) with
        | none => only
        | some u =>
          if z.zZone.core.hi < u.zZone.core.lo then
            book xs [z,u] (by
              have zl := (actual wo).2.1
              have ur := (actual wn).1
              simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,false_implies,
                implies_true,List.Pairwise.nil,and_self,and_true,forall_eq]
              omega) (by
              intro y hy
              rcases List.mem_cons.mp hy with h|h
              · subst y; exact (actual wo).2.2
              · have eq : y = u := by simpa using h
                subst y; exact (actual wn).2.2)
          else only
    return mark ▸ out
  else none

def fromRaw (offset : ℕ) (h : H) : Option (Decomposition Int) :=
  execDecomposition? (cfg rS) h 1 (cert offset)

structure Geom where
  lo : Int
  hi : Int
  entry : Int
  exit : Int
  first : Nat
  last : Nat
  up : Bool
  deriving DecidableEq, Repr

structure Key where
  a : ℕ
  b : ℕ
  lo : Int
  hi : Int
  data : List Geom
  deriving DecidableEq, Repr

def key (z : Z) : Key :=
 ⟨z.start,z.stop,z.zZone.core.lo,z.zZone.core.hi,z.cover.map (fun s =>
   ⟨s.range.lo,s.range.hi,s.entry,s.exit,s.source.first,s.source.last,s.dir == .up⟩)⟩

structure Reading where
  third : Bool := false
  old : Option Key := none
  newCenter : Option Key := none
  following : Option (Int × Int) := none
  deriving Repr

/-- 使用主线第三类买点：不仅检查几何，还检查同一本账的两次阶段读数。 -/
def readBook (d : Decomposition Int) : Reading :=
  ⟨thirdPoint d .up 9,d.ledger.centers[0]?.map key,d.ledger.centers[1]?.map key,d.steps[9]?.map (fun s => (s.entry,s.exit))⟩
def readAt (offset : ℕ) (h : H) : Reading :=
  ((fromRaw offset h).map readBook).getD {}

/-- 新枢确实出自当前所认证分解中的真实窗口；不是盘面布尔开关。 -/
theorem listed_window (d : Decomposition Int) (k : ℕ) (z : Z) (hit : d.ledger.centers[k]? = some z) :
    Center.window? d.steps z.start z.stop = some z :=
  ledgerWindow d z (List.mem_of_getElem? hit)

theorem buy_source (h : H) (offset : ℕ) (positive : (readAt offset h).third = true) :
    ∃ d, fromRaw offset h = some d ∧ thirdPoint d .up 9 = true := by
  unfold readAt at positive
  cases hd : fromRaw offset h with
  | none => simp [hd] at positive
  | some d => exact ⟨d,rfl,by simpa [hd,readBook] using positive⟩

theorem new_source (h : H) (offset : ℕ) (k : Key) (positive : (readAt offset h).newCenter = some k) :
    ∃ d z, fromRaw offset h = some d ∧ d.ledger.centers[1]? = some z ∧ key z = k ∧
      Center.window? d.steps z.start z.stop = some z := by
  unfold readAt at positive
  cases hd : fromRaw offset h with
  | none => simp [hd] at positive
  | some d =>
    simp only [hd,Option.map_some,Option.getD_some,readBook] at positive
    cases hz : d.ledger.centers[1]? with
    | none => simp [hz] at positive
    | some z => exact ⟨d,z,rfl,hz,by simpa [hz] using positive,listed_window d _ _ hz⟩

/-- 一个原 K 前缀只解码一次规范塔，在同一对象上运行两个预先指定的选账规则。 -/
def render {base : AltSeq Int} (t : Option (LevelTower (cfg rS).rule (cfg rS).dir base)) : Reading × Reading :=
  match t with
  | none => ({},{})
  | some t =>
    let v := fun n => ((Decomposition.ofTowerStage? t 1 (cert n)).map readBook).getD {}
    (v 0,v 1)

def views (h : H) := render (execLevelTower? (cfg rS) h)

theorem same_views (h : H) : views h = (readAt 0 h,readAt 1 h) := by
  unfold views readAt fromRaw execDecomposition?
  cases execLevelTower? (cfg rS) h <;> rfl

end X46

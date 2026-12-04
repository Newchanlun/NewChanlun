import Chan.Defs.Center.Center
import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.NoCap
import Chan.Defs.Alt.Zigzag

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level

namespace ExpandBranchProof

section Defs

variable {P : Type _} [LinearOrder P]

/-- 方案甲：扩展分支合取 `k ≤ z.stop`，仅在两个候选位置判定。 -/
def firstBreakOrExpandA? (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (Nat × Bool) := do
  let z ← Center.window? xs seed (seed + extRun xs seed)
  let next ← xs[z.stop]?
  if decide (z.extendsWith next) then none else
    let start := z.stop - 1
    ((List.range (xs.length - start)).map (start + ·)).findSome? fun k => do
      let leave ← xs[k]?
      let back ← xs[k+1]?
      let (crosses, gap) := match back.dir.flip with
        | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
        | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
      let third := z.thirdAt back.dir.flip xs k
      let cutEnd := if gap then k else k + 1
      if third then some (cutEnd, hasExpansionAfter xs z k)
      else if !requireThird && decide (k ≤ z.stop) && crosses && hasExpansionAfter xs z k then
        some (cutEnd, true)
      else none

/-- 方案乙：在甲的基础上再合取时序门 `z.start + 3 ≤ k`。 -/
def firstBreakOrExpandB? (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (Nat × Bool) := do
  let z ← Center.window? xs seed (seed + extRun xs seed)
  let next ← xs[z.stop]?
  if decide (z.extendsWith next) then none else
    let start := z.stop - 1
    ((List.range (xs.length - start)).map (start + ·)).findSome? fun k => do
      let leave ← xs[k]?
      let back ← xs[k+1]?
      let (crosses, gap) := match back.dir.flip with
        | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
        | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
      let third := z.thirdAt back.dir.flip xs k
      let cutEnd := if gap then k else k + 1
      if third then some (cutEnd, hasExpansionAfter xs z k)
      else if !requireThird && decide (k ≤ z.stop) && decide (z.start + 3 ≤ k) &&
          crosses && hasExpansionAfter xs z k then
        some (cutEnd, true)
      else none

/-- 方案甲的在线版本。 -/
def firstOnlineBreakOrExpandA? (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (Nat × Bool) :=
  (List.range (xs.length + 1)).findSome? fun t =>
    firstBreakOrExpandA? (xs.take t) seed requireThird

/-- 方案乙的在线版本。 -/
def firstOnlineBreakOrExpandB? (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (Nat × Bool) :=
  (List.range (xs.length + 1)).findSome? fun t =>
    firstBreakOrExpandB? (xs.take t) seed requireThird

inductive CloseBranch where
  | viaThird | viaExpand
  deriving DecidableEq

structure ScanHit (P : Type _) [LinearOrder P] where
  z : Center P
  k : Nat
  side : Dir
  cutEnd : Nat
  hasExp : Bool
  branch : CloseBranch
  deriving DecidableEq

def scanStep (gate : Center P → Nat → Bool) (xs : List (Seg P)) (z : Center P)
    (requireThird : Bool) (k : Nat) : Option (ScanHit P) := do
  let leave ← xs[k]?
  let back ← xs[k+1]?
  let side := back.dir.flip
  let (crosses, gap) := match side with
    | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
    | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
  let third := z.thirdAt side xs k
  let cutEnd := if gap then k else k + 1
  if third then some ⟨z, k, side, cutEnd, hasExpansionAfter xs z k, .viaThird⟩
  else if !requireThird && gate z k && crosses && hasExpansionAfter xs z k then
    some ⟨z, k, side, cutEnd, true, .viaExpand⟩
  else none

def scanHitWith? (gate : Center P → Nat → Bool) (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (ScanHit P) := do
  let z ← Center.window? xs seed (seed + extRun xs seed)
  let next ← xs[z.stop]?
  if decide (z.extendsWith next) then none else
    let start := z.stop - 1
    ((List.range (xs.length - start)).map (start + ·)).findSome? (scanStep gate xs z requireThird)

def gateS0 (_ : Center P) (_ : Nat) : Bool := true
def gateA (z : Center P) (k : Nat) : Bool := decide (k ≤ z.stop)
def gateB (z : Center P) (k : Nat) : Bool := decide (k ≤ z.stop) && decide (z.start + 3 ≤ k)

def scanHitS0? (xs : List (Seg P)) (seed : Nat) (req : Bool) := scanHitWith? gateS0 xs seed req
def scanHitA? (xs : List (Seg P)) (seed : Nat) (req : Bool) := scanHitWith? gateA xs seed req
def scanHitB? (xs : List (Seg P)) (seed : Nat) (req : Bool) := scanHitWith? gateB xs seed req

def Alternating (xs : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, xs[n]? = some a → xs[n+1]? = some b → a.dir ≠ b.dir

def Joined (xs : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, xs[n]? = some a → xs[n+1]? = some b → a.zigEnd = b.zigStart

def sameSideExpands (side : Dir) (z next : Center P) : Bool :=
  match side, relPos z.zZone next.zZone with
  | .up, .expansionUp => true
  | .down, .expansionDown => true
  | _, _ => false

def hasSameSideExpansionAfter (xs : List (Seg P)) (z : Center P) (side : Dir) (k : Nat) : Bool :=
  match firstSeedFrom xs (k + 1) with
  | none => false
  | some n => (List.range (extRun xs n - 2)).any fun extra =>
    (Center.window? xs n (n + 3 + extra)).any (sameSideExpands side z)

/-- 命题 1（严版，[020:44]）：靠扩展闭块时，前枢 `z` 与扩展所依后枢起点 `n` 之间（`z.stop ≤ m ∧ m + 3 ≤ n`）没有另一个同级别中枢。 -/
def Prop1_ConsecutiveCenters (scan : {P : Type} → [LinearOrder P] → List (Seg P) → Nat → Bool → Option (ScanHit P)) : Prop :=
  ∀ {P : Type} [LinearOrder P] (xs : List (Seg P)) (seed : Nat) (hit : ScanHit P),
    scan xs seed false = some hit → hit.branch = .viaExpand →
    ∀ n, firstSeedFrom xs (hit.k + 1) = some n →
    ∀ m, hit.z.stop ≤ m → m + 3 ≤ n → (Center.window? xs m (m + 3)).isNone = true

/-- 命题 1 变体（离段后版，[020:44]）：严格在 `z.stop` 之后到 `n` 之间（`z.stop < m ∧ m + 3 ≤ n`）没有另一个同级别中枢。 -/
def Prop1b_NoMidStrictlyAfterStop (scan : {P : Type} → [LinearOrder P] → List (Seg P) → Nat → Bool → Option (ScanHit P)) : Prop :=
  ∀ {P : Type} [LinearOrder P] (xs : List (Seg P)) (seed : Nat) (hit : ScanHit P),
    scan xs seed false = some hit → hit.branch = .viaExpand →
    ∀ n, firstSeedFrom xs (hit.k + 1) = some n →
    ∀ m, hit.z.stop < m → m + 3 ≤ n → (Center.window? xs m (m + 3)).isNone = true

/-- 命题 2（第一次离开，[020:62]）：靠扩展闭块时，离开位置不晚于 `z.stop`，且 `z.stop` 到离开段之间没有回到核内再出来的段。 -/
def Prop2_FirstDeparture (scan : {P : Type} → [LinearOrder P] → List (Seg P) → Nat → Bool → Option (ScanHit P)) : Prop :=
  ∀ {P : Type} [LinearOrder P] (xs : List (Seg P)) (seed : Nat) (hit : ScanHit P),
    scan xs seed false = some hit → hit.branch = .viaExpand →
    hit.k ≤ hit.z.stop ∧
      ∀ j s, hit.z.stop ≤ j → j < hit.k → xs[j]? = some s → ¬ hit.z.extendsWith s

/-- 命题 3（两条规则同锚）：靠扩展闭块时，离开位置与 `earlyTimingPullback` 使用的 `z.departureIndex?` 一致。 -/
def Prop3_SameAnchor (scan : {P : Type} → [LinearOrder P] → List (Seg P) → Nat → Bool → Option (ScanHit P)) : Prop :=
  ∀ {P : Type} [LinearOrder P] (xs : List (Seg P)) (seed : Nat) (hit : ScanHit P),
    scan xs seed false = some hit → hit.branch = .viaExpand →
    (hit.z.departureIndex? .up xs <|> hit.z.departureIndex? .down xs) = some hit.k

/-- 命题 3（塔底共端交替折线限定）。 -/
def Prop3_SameAnchor_Zigzag (scan : {P : Type} → [LinearOrder P] → List (Seg P) → Nat → Bool → Option (ScanHit P)) : Prop :=
  ∀ {P : Type} [LinearOrder P] (xs : List (Seg P)) (seed : Nat) (hit : ScanHit P),
    Alternating xs → Joined xs →
    scan xs seed false = some hit → hit.branch = .viaExpand →
    (hit.z.departureIndex? .up xs <|> hit.z.departureIndex? .down xs) = some hit.k

/-- 命题 4（在线不反悔）：在线扫描器一旦给出切点，输入向后延拓不改变结果。 -/
def Prop4_OnlineMonotone (online : {P : Type} → [LinearOrder P] → List (Seg P) → Nat → Bool → Option (Nat × Bool)) : Prop :=
  ∀ {P : Type} [LinearOrder P] (xs tail : List (Seg P)) (seed : Nat) (req : Bool) (res : Nat × Bool),
    online xs seed req = some res → online (xs ++ tail) seed req = some res

/-- 命题 5（两档关系）：`requireThird = true` 给出切点时，`requireThird = false` 必给出切点且不晚于它。 -/
def Prop5_TwoTierOrder (scan : {P : Type} → [LinearOrder P] → List (Seg P) → Nat → Bool → Option (Nat × Bool)) : Prop :=
  ∀ {P : Type} [LinearOrder P] (xs : List (Seg P)) (seed : Nat) (rT : Nat × Bool),
    scan xs seed true = some rT → ∃ rF, scan xs seed false = some rF ∧ rF.1 ≤ rT.1

/-- 命题 6（附加，[061:44]）：靠扩展闭块时，离开段至少是成核后的第四段（`z.start + 3 ≤ k`）。 -/
def Prop6_FiveSegBound (scan : {P : Type} → [LinearOrder P] → List (Seg P) → Nat → Bool → Option (ScanHit P)) : Prop :=
  ∀ {P : Type} [LinearOrder P] (xs : List (Seg P)) (seed : Nat) (hit : ScanHit P),
    scan xs seed false = some hit → hit.branch = .viaExpand → hit.z.start + 3 ≤ hit.k

/-- 命题 7（附加，[020:56, 58]）：靠扩展闭块时，扩展后枢方向与离开越核方向一致。 -/
def Prop7_SameSideExpansion (scan : {P : Type} → [LinearOrder P] → List (Seg P) → Nat → Bool → Option (ScanHit P)) : Prop :=
  ∀ {P : Type} [LinearOrder P] (xs : List (Seg P)) (seed : Nat) (hit : ScanHit P),
    scan xs seed false = some hit → hit.branch = .viaExpand →
    hasSameSideExpansionAfter xs hit.z hit.side hit.k = true

end Defs

section Helpers

variable {P : Type _} [LinearOrder P]

private lemma findSome?_map_opt {α β γ : Type*} (l : List α) (g : α → Option β) (f : β → γ) :
    l.findSome? (fun x => (g x).map f) = (l.findSome? g).map f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.findSome?_cons]
    cases g a with
    | none => exact ih
    | some b => rfl

private lemma findSome?_eq_some_exists {α β : Type*} {l : List α} {g : α → Option β} {b : β}
    (h : l.findSome? g = some b) : ∃ x ∈ l, g x = some b := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.findSome?_cons] at h
    cases ha : g a with
    | none =>
      rw [ha] at h
      obtain ⟨x, hx, hgx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hgx⟩
    | some v =>
      rw [ha] at h
      cases h
      exact ⟨a, List.mem_cons_self, ha⟩

private lemma find?_minimal {α : Type*} (l : List α) (p : α → Bool) {x : α}
    (h : l.find? p = some x) :
    ∃ l₁ l₂, l = l₁ ++ x :: l₂ ∧ (∀ y ∈ l₁, p y = false) ∧ p x = true := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.find?_cons] at h
    cases hp : p a with
    | true =>
      rw [hp] at h
      cases h
      exact ⟨[], rest, rfl, by simp, hp⟩
    | false =>
      rw [hp] at h
      obtain ⟨l₁, l₂, heq, hfalse, hpx⟩ := ih h
      refine ⟨a :: l₁, l₂, by simp [heq], ?_, hpx⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hp
      · exact hfalse y hy

private lemma map_add_range_mem_left {start len m n : Nat}
    {l₁ l₂ : List Nat}
    (heq : (List.range len).map (start + ·) = l₁ ++ n :: l₂)
    (hm1 : start ≤ m) (hm2 : m < n) : m ∈ l₁ := by
  have hnodup : ((List.range len).map (start + ·)).Pairwise (· < ·) := by
    refine List.pairwise_map.mpr ?_
    exact List.pairwise_lt_range.imp fun {a b} hab => by omega
  have hmem_n : n ∈ (List.range len).map (start + ·) := by rw [heq]; simp
  obtain ⟨kn, hkn_mem, hkn_eq⟩ := List.mem_map.mp hmem_n
  have hkn_lt : kn < len := List.mem_range.mp hkn_mem
  have hm_mem : m ∈ (List.range len).map (start + ·) := by
    refine List.mem_map.mpr ⟨m - start, List.mem_range.mpr (by omega), by omega⟩
  rw [heq] at hm_mem hnodup
  simp only [List.mem_append, List.mem_cons] at hm_mem
  rcases hm_mem with h1 | rfl | h2
  · exact h1
  · omega
  · have hcons := (List.pairwise_append.mp hnodup).2.1
    have hlt : n < m := (List.pairwise_cons.mp hcons).1 m h2
    omega

private lemma firstSeedFrom_minimal {xs : List (Seg P)} {start n : Nat}
    (h : firstSeedFrom xs start = some n) :
    ∀ m, start ≤ m → m < n → (Center.window? xs m (m + 3)).isNone = true := by
  unfold firstSeedFrom at h
  obtain ⟨l₁, l₂, heq, hfalse, _⟩ := find?_minimal _ _ h
  intro m hm1 hm2
  have hm_in := map_add_range_mem_left heq hm1 hm2
  have hf := hfalse m hm_in
  cases hw : Center.window? xs m (m + 3) <;> simp_all

lemma firstBreakOrExpand_eq_scanHit (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstBreakOrExpand? xs seed req = (scanHitS0? xs seed req).map (fun h => (h.cutEnd, h.hasExp)) := by
  unfold firstBreakOrExpand? scanHitS0? scanHitWith?
  simp only [Bind.bind, Option.bind]
  cases Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    dsimp only
    cases xs[z.stop]? with
    | none => rfl
    | some next =>
      dsimp only
      by_cases hext : decide (z.extendsWith next) = true
      · simp only [hext, ↓reduceIte]; rfl
      · simp only [hext, Bool.false_eq_true, ↓reduceIte]
        rw [← findSome?_map_opt]
        congr 1
        funext k
        unfold scanStep gateS0
        simp only [Bind.bind, Option.bind]
        cases xs[k]? with
        | none => rfl
        | some leave =>
          dsimp only
          cases xs[k+1]? with
          | none => rfl
          | some back =>
            dsimp only
            cases back.dir.flip <;> dsimp only <;> simp only [Bool.and_true] <;> split <;> split <;> rfl

lemma firstBreakOrExpandA_eq_scanHitA (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstBreakOrExpandA? xs seed req = (scanHitA? xs seed req).map (fun h => (h.cutEnd, h.hasExp)) := by
  unfold firstBreakOrExpandA? scanHitA? scanHitWith?
  simp only [Bind.bind, Option.bind]
  cases Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    dsimp only
    cases xs[z.stop]? with
    | none => rfl
    | some next =>
      dsimp only
      by_cases hext : decide (z.extendsWith next) = true
      · simp only [hext, ↓reduceIte]; rfl
      · simp only [hext, Bool.false_eq_true, ↓reduceIte]
        rw [← findSome?_map_opt]
        congr 1
        funext k
        unfold scanStep gateA
        simp only [Bind.bind, Option.bind]
        cases xs[k]? with
        | none => rfl
        | some leave =>
          dsimp only
          cases xs[k+1]? with
          | none => rfl
          | some back =>
            dsimp only
            cases back.dir.flip <;> dsimp only <;> split <;> split <;> rfl

lemma firstBreakOrExpandB_eq_scanHitB (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstBreakOrExpandB? xs seed req = (scanHitB? xs seed req).map (fun h => (h.cutEnd, h.hasExp)) := by
  unfold firstBreakOrExpandB? scanHitB? scanHitWith?
  simp only [Bind.bind, Option.bind]
  cases Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    dsimp only
    cases xs[z.stop]? with
    | none => rfl
    | some next =>
      dsimp only
      by_cases hext : decide (z.extendsWith next) = true
      · simp only [hext, ↓reduceIte]; rfl
      · simp only [hext, Bool.false_eq_true, ↓reduceIte]
        rw [← findSome?_map_opt]
        congr 1
        funext k
        unfold scanStep gateB
        simp only [Bind.bind, Option.bind]
        cases xs[k]? with
        | none => rfl
        | some leave =>
          dsimp only
          cases xs[k+1]? with
          | none => rfl
          | some back =>
            dsimp only
            cases back.dir.flip <;> dsimp only <;> simp only [Bool.and_assoc] <;> split <;> split <;> rfl

private lemma scanHitWith?_some_props {gate : Center P → Nat → Bool}
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitWith? gate xs seed req = some hit) :
    Center.window? xs seed (seed + extRun xs seed) = some hit.z ∧
    (∃ next, xs[hit.z.stop]? = some next ∧ ¬ hit.z.extendsWith next) ∧
    hit.z.stop - 1 ≤ hit.k ∧
    scanStep gate xs hit.z req hit.k = some hit := by
  unfold scanHitWith? at h
  simp only [Bind.bind, Option.bind] at h
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at h
  | some z =>
    rw [hw] at h; dsimp only at h
    cases hn : xs[z.stop]? with
    | none => simp [hn] at h
    | some next =>
      rw [hn] at h; dsimp only at h
      by_cases hext : decide (z.extendsWith next) = true
      · simp only [hext, ↓reduceIte] at h; cases h
      · simp only [hext, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨k, hk_mem, hstep⟩ := findSome?_eq_some_exists h
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk_mem
        have hz_eq : hit.z = z ∧ hit.k = z.stop - 1 + i := by
          unfold scanStep at hstep
          simp only [Bind.bind, Option.bind] at hstep
          cases hl : xs[z.stop - 1 + i]? with
          | none => simp [hl] at hstep
          | some leave =>
            rw [hl] at hstep; dsimp only at hstep
            cases hb : xs[z.stop - 1 + i + 1]? with
            | none => simp [hb] at hstep
            | some back =>
              rw [hb] at hstep; dsimp only at hstep
              cases hside : back.dir.flip <;> rw [hside] at hstep <;> dsimp only at hstep
              · split at hstep
                · cases hstep; exact ⟨rfl, rfl⟩
                · split at hstep
                  · cases hstep; exact ⟨rfl, rfl⟩
                  · cases hstep
              · split at hstep
                · cases hstep; exact ⟨rfl, rfl⟩
                · split at hstep
                  · cases hstep; exact ⟨rfl, rfl⟩
                  · cases hstep
        obtain ⟨hz1, hk1⟩ := hz_eq
        rw [hz1, hk1]
        exact ⟨rfl, ⟨next, hn, by simpa using hext⟩, by omega, hstep⟩

private lemma scanStep_viaExpand_props {gate : Center P → Nat → Bool}
    {xs : List (Seg P)} {z : Center P} {k : Nat} {hit : ScanHit P}
    (hstep : scanStep gate xs z false k = some hit)
    (hbr : hit.branch = .viaExpand) :
    gate z k = true ∧
    ∃ leave back, xs[k]? = some leave ∧ xs[k+1]? = some back ∧
      hit.side = back.dir.flip ∧
      z.thirdAt back.dir.flip xs k = false ∧
      (match back.dir.flip with
        | .up => z.core.hi < leave.range.hi
        | .down => leave.range.lo < z.core.lo) ∧
      hasExpansionAfter xs z k = true := by
  unfold scanStep at hstep
  simp only [Bind.bind, Option.bind] at hstep
  cases hl : xs[k]? with
  | none => simp [hl] at hstep
  | some leave =>
    rw [hl] at hstep; dsimp only at hstep
    cases hb : xs[k+1]? with
    | none => simp [hb] at hstep
    | some back =>
      rw [hb] at hstep; dsimp only at hstep
      cases hside : back.dir.flip
      · rw [hside] at hstep; dsimp only at hstep
        split at hstep
        · cases hstep; simp at hbr
        · rename_i hnot3
          split at hstep
          · rename_i hcond
            cases hstep
            simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hcond
            exact ⟨hcond.1.1, leave, back, rfl, rfl, hside.symm, by rw [hside]; exact Bool.eq_false_iff.mpr hnot3, by rw [hside]; exact hcond.1.2, hcond.2⟩
          · cases hstep
      · rw [hside] at hstep; dsimp only at hstep
        split at hstep
        · cases hstep; simp at hbr
        · rename_i hnot3
          split at hstep
          · rename_i hcond
            cases hstep
            simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hcond
            exact ⟨hcond.1.1, leave, back, rfl, rfl, hside.symm, by rw [hside]; exact Bool.eq_false_iff.mpr hnot3, by rw [hside]; exact hcond.1.2, hcond.2⟩
          · cases hstep

private lemma window_start_stop {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (hw : Center.window? xs i j = some z) :
    z.start = i ∧ z.stop = j ∧ j ≤ xs.length ∧ xs.extract z.start z.stop = z.cover := by
  unfold Center.window? at hw
  split at hw
  · simp at hw
  · rename_i hle
    have hj : j ≤ xs.length := Nat.not_lt.mp hle
    cases he : xs.extract i j with
    | nil => simp [he] at hw
    | cons a r1 =>
      cases r1 with
      | nil => simp [he] at hw
      | cons b r2 =>
        cases r2 with
        | nil => simp [he] at hw
        | cons c tail =>
          rw [he] at hw; dsimp only at hw
          split at hw
          · rename_i hseed
            split at hw
            · rename_i hext
              cases hw
              have hlen : (a :: b :: c :: tail).length = j - i := by
                have hex : (xs.extract i j).length = min j xs.length - i := by
                  simp [List.extract]; omega
                rw [← he, hex, Nat.min_eq_left hj]
              have hst : (Center.mk i a b c tail hseed hext).stop = j := by
                simp only [Center.stop, Center.cover, List.length_cons] at hlen ⊢
                omega
              exact ⟨rfl, hst, hj, by simpa [hst, Center.cover] using he⟩
            · simp at hw
          · simp at hw

private lemma center_cover_last_overlaps {z : Center P} {xs : List (Seg P)} {s : Seg P}
    (hcov : xs.extract z.start z.stop = z.cover) (hs : xs[z.stop - 1]? = some s) :
    overlaps z.core s.range := by
  have hlen : z.cover.length = 3 + z.more.length := by simp [Center.cover]; omega
  have hmem : s ∈ z.cover := by
    rw [← hcov]
    have hstop : z.stop = z.start + z.cover.length := rfl
    have hidx : z.stop - 1 = z.start + (z.cover.length - 1) := by omega
    have hex : (xs.extract z.start z.stop)[z.cover.length - 1]? = xs[z.start + (z.cover.length - 1)]? := by
      simp only [List.extract, List.getElem?_take, List.getElem?_drop]
      have : z.cover.length - 1 < z.stop - z.start := by omega
      simp [this]
    rw [← hidx, hs] at hex
    exact List.mem_of_getElem? hex
  simp only [Center.cover, List.mem_cons] at hmem
  rcases hmem with rfl | rfl | rfl | hm
  · unfold overlaps Center.core Center.seedBounds
    have hlo : z.a.range.lo ≤ max (max z.a.range.lo z.b.range.lo) z.c.range.lo :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hhi : min (min z.a.range.hi z.b.range.hi) z.c.range.hi ≤ z.a.range.hi :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    exact max_le (le_min z.seed (le_trans z.seed hhi)) (le_min (le_trans hlo z.seed) z.a.range.ordered)
  · unfold overlaps Center.core Center.seedBounds
    have hlo : z.b.range.lo ≤ max (max z.a.range.lo z.b.range.lo) z.c.range.lo :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hhi : min (min z.a.range.hi z.b.range.hi) z.c.range.hi ≤ z.b.range.hi :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    exact max_le (le_min z.seed (le_trans z.seed hhi)) (le_min (le_trans hlo z.seed) z.b.range.ordered)
  · unfold overlaps Center.core Center.seedBounds
    have hlo : z.c.range.lo ≤ max (max z.a.range.lo z.b.range.lo) z.c.range.lo := le_max_right _ _
    have hhi : min (min z.a.range.hi z.b.range.hi) z.c.range.hi ≤ z.c.range.hi := min_le_right _ _
    exact max_le (le_min z.seed (le_trans z.seed hhi)) (le_min (le_trans hlo z.seed) z.c.range.ordered)
  · exact z.extension s hm

private lemma not_leavesUp_of_overlaps {z : Center P} {s : Seg P} (ho : overlaps z.core s.range) :
    ¬ z.leavesUp s := by
  intro hl
  unfold overlaps at ho
  unfold Center.leavesUp strictAbove at hl
  have h1 : s.range.lo ≤ z.core.hi := le_trans (le_max_right _ _) (le_trans ho (min_le_left _ _))
  exact not_lt.mpr h1 hl

private lemma not_leavesDown_of_overlaps {z : Center P} {s : Seg P} (ho : overlaps z.core s.range) :
    ¬ z.leavesDown s := by
  intro hl
  unfold overlaps at ho
  unfold Center.leavesDown strictBelow at hl
  have h1 : z.core.lo ≤ s.range.hi := le_trans (le_max_left _ _) (le_trans ho (min_le_right _ _))
  exact not_lt.mpr h1 hl

private lemma thirdAt_bounds {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) :
    z.start + 3 ≤ k ∧ (k = z.stop - 1 ∨ k = z.stop) ∧ z.thirdShapeAt d xs k = true := by
  unfold Center.thirdAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hge, hfirst⟩ := h
  unfold Center.firstShapeIndex? at hfirst
  obtain ⟨l₁, l₂, heq, _, hshape⟩ := find?_minimal _ _ hfirst
  have hmem : k ∈ [z.stop - 1, z.stop] := by rw [heq]; simp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  exact ⟨hge, hmem, hshape⟩

end Helpers

section GeneralTheorems

variable {P : Type _} [LinearOrder P]

/-- T 档完全不受影响：甲、乙在 `requireThird = true` 时与现状恒等。 -/
theorem T_tier_unchanged_A (xs : List (Seg P)) (seed : Nat) :
    firstBreakOrExpandA? xs seed true = firstBreakOrExpand? xs seed true := by
  unfold firstBreakOrExpandA? firstBreakOrExpand?
  simp only [Bind.bind, Option.bind]
  cases Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    dsimp only
    cases xs[z.stop]? with
    | none => rfl
    | some next =>
      dsimp only
      split
      · rfl
      · rfl

theorem T_tier_unchanged_B (xs : List (Seg P)) (seed : Nat) :
    firstBreakOrExpandB? xs seed true = firstBreakOrExpand? xs seed true := by
  unfold firstBreakOrExpandB? firstBreakOrExpand?
  simp only [Bind.bind, Option.bind]
  cases Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    dsimp only
    cases xs[z.stop]? with
    | none => rfl
    | some next =>
      dsimp only
      split
      · rfl
      · rfl

theorem T_tier_online_unchanged_A (xs : List (Seg P)) (seed : Nat) :
    firstOnlineBreakOrExpandA? xs seed true = firstOnlineBreakOrExpand? xs seed true := by
  unfold firstOnlineBreakOrExpandA? firstOnlineBreakOrExpand?
  rfl

theorem T_tier_online_unchanged_B (xs : List (Seg P)) (seed : Nat) :
    firstOnlineBreakOrExpandB? xs seed true = firstOnlineBreakOrExpand? xs seed true := by
  unfold firstOnlineBreakOrExpandB? firstOnlineBreakOrExpand?
  rfl

/-- 命题 1 变体（严格在 `z.stop` 之后无中间枢）：甲、乙均为一般定理。 -/
theorem prop1b_A : Prop1b_NoMidStrictlyAfterStop scanHitA? := by
  intro P _ xs seed hit hhit hbr n hseed m hm1 hm2
  obtain ⟨_, _, _, hstep⟩ := scanHitWith?_some_props hhit
  obtain ⟨hgate, _⟩ := scanStep_viaExpand_props hstep hbr
  have hk : hit.k ≤ hit.z.stop := of_decide_eq_true hgate
  exact firstSeedFrom_minimal hseed m (by omega) (by omega)

theorem prop1b_B : Prop1b_NoMidStrictlyAfterStop scanHitB? := by
  intro P _ xs seed hit hhit hbr n hseed m hm1 hm2
  obtain ⟨_, _, _, hstep⟩ := scanHitWith?_some_props hhit
  obtain ⟨hgate, _⟩ := scanStep_viaExpand_props hstep hbr
  have hk : hit.k ≤ hit.z.stop := of_decide_eq_true (Bool.and_eq_true_iff.mp hgate).1
  exact firstSeedFrom_minimal hseed m (by omega) (by omega)

/-- 命题 2（第一次离开）：甲、乙均为一般定理。 -/
theorem prop2_A : Prop2_FirstDeparture scanHitA? := by
  intro P _ xs seed hit hhit hbr
  obtain ⟨_, _, _, hstep⟩ := scanHitWith?_some_props hhit
  obtain ⟨hgate, _⟩ := scanStep_viaExpand_props hstep hbr
  have hk : hit.k ≤ hit.z.stop := of_decide_eq_true hgate
  exact ⟨hk, fun j _ hj1 hj2 _ => by omega⟩

theorem prop2_B : Prop2_FirstDeparture scanHitB? := by
  intro P _ xs seed hit hhit hbr
  obtain ⟨_, _, _, hstep⟩ := scanHitWith?_some_props hhit
  obtain ⟨hgate, _⟩ := scanStep_viaExpand_props hstep hbr
  have hk : hit.k ≤ hit.z.stop := of_decide_eq_true (Bool.and_eq_true_iff.mp hgate).1
  exact ⟨hk, fun j _ hj1 hj2 _ => by omega⟩

/-- 命题 6（五段离开下界，[061:44]）：乙为一般定理。 -/
theorem prop6_B : Prop6_FiveSegBound scanHitB? := by
  intro P _ xs seed hit hhit hbr
  obtain ⟨_, _, _, hstep⟩ := scanHitWith?_some_props hhit
  obtain ⟨hgate, _⟩ := scanStep_viaExpand_props hstep hbr
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hgate).2

/-- 关键引理：在严格交替且端点相接的折线（Zigzag）上，乙的 `.viaExpand` 分支不可达。 -/
theorem expandB_unreachable_on_zigzag {xs : List (Seg P)} {seed : Nat} {hit : ScanHit P}
    (halt : Alternating xs) (hjoin : Joined xs)
    (hhit : scanHitB? xs seed false = some hit) :
    hit.branch ≠ .viaExpand := by
  intro hbr
  obtain ⟨hw, ⟨next, hnext, hnoext⟩, hge_start, hstep⟩ := scanHitWith?_some_props hhit
  obtain ⟨hgate, leave, back, hleave, hback, _, hnot3, hcross, _⟩ := scanStep_viaExpand_props hstep hbr
  have hkle : hit.k ≤ hit.z.stop := of_decide_eq_true (Bool.and_eq_true_iff.mp hgate).1
  have hge3 : hit.z.start + 3 ≤ hit.k := of_decide_eq_true (Bool.and_eq_true_iff.mp hgate).2
  obtain ⟨hzs, hze, hlelen, hcov⟩ := window_start_stop hw
  have hstop_ge : 3 ≤ hit.z.stop := by
    have : hit.z.cover.length ≥ 3 := by simp [Center.cover]
    have : hit.z.stop = hit.z.start + hit.z.cover.length := rfl
    omega
  have hprev_lt : hit.z.stop - 1 < xs.length := by omega
  obtain ⟨prev, hprev⟩ : ∃ prev, xs[hit.z.stop - 1]? = some prev :=
    ⟨xs[hit.z.stop - 1], List.getElem?_eq_getElem hprev_lt⟩
  have hprev_ov : overlaps hit.z.core prev.range :=
    center_cover_last_overlaps hcov hprev
  have hidx_eq : hit.z.stop - 1 + 1 = hit.z.stop := by omega
  have hseam : prev.zigEnd = next.zigStart := hjoin hprev (by rwa [hidx_eq])
  have halt_seam : prev.dir ≠ next.dir := halt hprev (by rwa [hidx_eq])
  have hdisj : hit.z.core.hi < next.range.lo ∨ next.range.hi < hit.z.core.lo := by
    unfold Center.extendsWith overlaps at hnoext
    have hlt : min hit.z.core.hi next.range.hi < max hit.z.core.lo next.range.lo := lt_of_not_ge hnoext
    rcases min_lt_iff.mp hlt with hhi | hnhi
    · rcases lt_max_iff.mp hhi with h1 | h2
      · exact False.elim (not_lt.mpr hit.z.core.ordered h1)
      · exact Or.inl h2
    · rcases lt_max_iff.mp hnhi with h1 | h2
      · exact Or.inr h1
      · exact False.elim (not_lt.mpr next.range.ordered h2)
  have hprev_lo_le : prev.range.lo ≤ hit.z.core.hi :=
    le_trans (le_max_right _ _) (le_trans hprev_ov (min_le_left _ _))
  have hcore_lo_le : hit.z.core.lo ≤ prev.range.hi :=
    le_trans (le_max_left _ _) (le_trans hprev_ov (min_le_right _ _))
  have hcases : hit.k = hit.z.stop - 1 ∨ hit.k = hit.z.stop := by omega
  rcases hdisj with hup | hdn
  · have hprev_up : prev.dir = .up := by
      cases hd : prev.dir
      · rfl
      · have he : prev.zigEnd = prev.range.lo := by simp [Seg.zigEnd, hd]
        have hs : next.range.lo ≤ next.zigStart := by
          cases hnd : next.dir <;> simp [Seg.zigStart, hnd, next.range.ordered]
        have : hit.z.core.hi < prev.range.lo := lt_of_lt_of_le hup (by rw [← hseam, he] at hs; exact hs)
        exact False.elim (not_lt.mpr hprev_lo_le this)
    have hnext_dn : next.dir = .down := by
      cases hd : next.dir
      · exact False.elim (halt_seam (hprev_up.trans hd.symm))
      · rfl
    rcases hcases with hk1 | hk2
    · rw [hk1] at hleave hback hnot3 hge3
      have hlp : leave = prev := Option.some.inj (hleave.symm.trans hprev)
      have hbn : back = next := Option.some.inj (hback.symm.trans (by rwa [hidx_eq]))
      rw [hlp, hbn] at hcross
      rw [hbn] at hnot3
      have hflip : next.dir.flip = .up := by simp [hnext_dn, Dir.flip]
      rw [hflip] at hcross hnot3
      have hshape : hit.z.thirdShapeAt .up xs (hit.z.stop - 1) = true := by
        unfold Center.thirdShapeAt Center.thirdBuyEvent Center.leavesUp strictAbove
        simp [hcov, hprev, hidx_eq, hnext, hcross, hnext_dn, hup]
      have hfirst : hit.z.firstShapeIndex? .up xs = some (hit.z.stop - 1) := by
        unfold Center.firstShapeIndex?
        simp [hshape]
      have hthird : hit.z.thirdAt .up xs (hit.z.stop - 1) = true := by
        unfold Center.thirdAt
        simp [hge3, hfirst]
      exact Bool.noConfusion (hnot3.symm.trans hthird)
    · rw [hk2] at hleave hback hnot3
      have hln : leave = next := Option.some.inj (hleave.symm.trans hnext)
      rw [hln] at hcross
      have hback_up : back.dir = .up := by
        have hne : next.dir ≠ back.dir := halt hnext hback
        cases hd : back.dir
        · rfl
        · exact False.elim (hne (hnext_dn.trans hd.symm))
      have hflip : back.dir.flip = .down := by simp [hback_up, Dir.flip]
      rw [hflip] at hcross
      have : hit.z.core.lo < next.range.lo := lt_of_le_of_lt hit.z.core.ordered hup
      exact not_lt.mpr (le_of_lt this) hcross
  · have hprev_dn : prev.dir = .down := by
      cases hd : prev.dir
      · have he : prev.zigEnd = prev.range.hi := by simp [Seg.zigEnd, hd]
        have hs : next.zigStart ≤ next.range.hi := by
          cases hnd : next.dir <;> simp [Seg.zigStart, hnd, next.range.ordered]
        have : prev.range.hi < hit.z.core.lo := lt_of_le_of_lt (by rw [← hseam, he] at hs; exact hs) hdn
        exact False.elim (not_lt.mpr hcore_lo_le this)
      · rfl
    have hnext_up : next.dir = .up := by
      cases hd : next.dir
      · rfl
      · exact False.elim (halt_seam (hprev_dn.trans hd.symm))
    rcases hcases with hk1 | hk2
    · rw [hk1] at hleave hback hnot3 hge3
      have hlp : leave = prev := Option.some.inj (hleave.symm.trans hprev)
      have hbn : back = next := Option.some.inj (hback.symm.trans (by rwa [hidx_eq]))
      rw [hlp, hbn] at hcross
      rw [hbn] at hnot3
      have hflip : next.dir.flip = .down := by simp [hnext_up, Dir.flip]
      rw [hflip] at hcross hnot3
      have hshape : hit.z.thirdShapeAt .down xs (hit.z.stop - 1) = true := by
        unfold Center.thirdShapeAt Center.thirdSellEvent Center.leavesDown strictBelow
        simp [hcov, hprev, hidx_eq, hnext, hcross, hnext_up, hdn]
      have hfirst : hit.z.firstShapeIndex? .down xs = some (hit.z.stop - 1) := by
        unfold Center.firstShapeIndex?
        simp [hshape]
      have hthird : hit.z.thirdAt .down xs (hit.z.stop - 1) = true := by
        unfold Center.thirdAt
        simp [hge3, hfirst]
      exact Bool.noConfusion (hnot3.symm.trans hthird)
    · rw [hk2] at hleave hback hnot3
      have hln : leave = next := Option.some.inj (hleave.symm.trans hnext)
      rw [hln] at hcross
      have hback_dn : back.dir = .down := by
        have hne : next.dir ≠ back.dir := halt hnext hback
        cases hd : back.dir
        · exact False.elim (hne (hnext_up.trans hd.symm))
        · rfl
      have hflip : back.dir.flip = .up := by simp [hback_dn, Dir.flip]
      rw [hflip] at hcross
      have : next.range.hi < hit.z.core.hi := lt_of_lt_of_le hdn hit.z.core.ordered
      exact not_lt.mpr (le_of_lt this) hcross

theorem prop3_zigzag_B : Prop3_SameAnchor_Zigzag scanHitB? := by
  intro P _ xs seed hit halt hjoin hhit hbr
  exact absurd hbr (expandB_unreachable_on_zigzag halt hjoin hhit)

theorem prop1_zigzag_B {P : Type} [LinearOrder P] {xs : List (Seg P)} {seed : Nat} {hit : ScanHit P}
    (halt : Alternating xs) (hjoin : Joined xs)
    (hhit : scanHitB? xs seed false = some hit) (hbr : hit.branch = .viaExpand) :
    ∀ n, firstSeedFrom xs (hit.k + 1) = some n →
    ∀ m, hit.z.stop ≤ m → m + 3 ≤ n → (Center.window? xs m (m + 3)).isNone = true :=
  absurd hbr (expandB_unreachable_on_zigzag halt hjoin hhit)

theorem prop7_zigzag_B {P : Type} [LinearOrder P] {xs : List (Seg P)} {seed : Nat} {hit : ScanHit P}
    (halt : Alternating xs) (hjoin : Joined xs)
    (hhit : scanHitB? xs seed false = some hit) (hbr : hit.branch = .viaExpand) :
    hasSameSideExpansionAfter xs hit.z hit.side hit.k = true :=
  absurd hbr (expandB_unreachable_on_zigzag halt hjoin hhit)

/-- 命题 4（在线不反悔）：通用引理，现状、甲、乙三者均为一般定理。 -/
private lemma online_monotone_gen {α β : Type*} (f : List α → Option β)
    (xs tail : List α) (res : β)
    (h : (List.range (xs.length + 1)).findSome? (fun t => f (xs.take t)) = some res) :
    (List.range ((xs ++ tail).length + 1)).findSome? (fun t => f ((xs ++ tail).take t)) = some res := by
  have hlen : (xs ++ tail).length + 1 = (xs.length + 1) + tail.length := by simp; omega
  rw [hlen, List.range_add]
  have htake : ∀ t ∈ List.range (xs.length + 1), f ((xs ++ tail).take t) = f (xs.take t) := by
    intro t ht
    have htle : t ≤ xs.length := Nat.lt_succ_iff.mp (List.mem_range.mp ht)
    rw [List.take_append_of_le_length htle]
  have hprefix : ∀ (l₁ l₂ : List Nat) (g₁ g₂ : Nat → Option β),
      (∀ t ∈ l₁, g₂ t = g₁ t) → l₁.findSome? g₁ = some res →
      (l₁ ++ l₂).findSome? g₂ = some res := by
    intro l₁ l₂ g₁ g₂ heq hf
    induction l₁ with
    | nil => simp at hf
    | cons a rest ih =>
      simp only [List.cons_append, List.findSome?_cons] at hf ⊢
      rw [heq a List.mem_cons_self]
      cases hg : g₁ a with
      | none =>
        rw [hg] at hf
        exact ih (fun t ht => heq t (List.mem_cons_of_mem _ ht)) hf
      | some v =>
        rw [hg] at hf; exact hf
  exact hprefix _ _ _ _ htake h

theorem prop4_S0 : Prop4_OnlineMonotone firstOnlineBreakOrExpand? := by
  intro P _ xs tail seed req res h
  exact online_monotone_gen (fun ys => firstBreakOrExpand? ys seed req) xs tail res h

theorem prop4_A : Prop4_OnlineMonotone firstOnlineBreakOrExpandA? := by
  intro P _ xs tail seed req res h
  exact online_monotone_gen (fun ys => firstBreakOrExpandA? ys seed req) xs tail res h

theorem prop4_B : Prop4_OnlineMonotone firstOnlineBreakOrExpandB? := by
  intro P _ xs tail seed req res h
  exact online_monotone_gen (fun ys => firstBreakOrExpandB? ys seed req) xs tail res h

/-- 命题 5（两档关系）：通用引理，现状、甲、乙三者均为一般定理。 -/
private lemma prop5_with_gate (gate : {P : Type} → [LinearOrder P] → Center P → Nat → Bool) :
    ∀ {P : Type} [LinearOrder P] (xs : List (Seg P)) (seed : Nat) (hT : ScanHit P),
      scanHitWith? gate xs seed true = some hT →
      ∃ hF, scanHitWith? gate xs seed false = some hF ∧ hF.cutEnd ≤ hT.cutEnd := by
  intro P _ xs seed hT hhT
  unfold scanHitWith? at hhT ⊢
  simp only [Bind.bind, Option.bind] at hhT ⊢
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at hhT
  | some z =>
    rw [hw] at hhT; dsimp only at hhT ⊢
    cases hn : xs[z.stop]? with
    | none => simp [hn] at hhT
    | some next =>
      rw [hn] at hhT; dsimp only at hhT ⊢
      by_cases hext : decide (z.extendsWith next) = true
      · simp only [hext, ↓reduceIte] at hhT; cases hhT
      · simp only [hext, Bool.false_eq_true, ↓reduceIte] at hhT ⊢
        obtain ⟨hzs, hze, _, hcov⟩ := window_start_stop hw
        have hstop_ge : 3 ≤ z.stop := by
          have : z.cover.length ≥ 3 := by simp [Center.cover]
          have : z.stop = z.start + z.cover.length := rfl
          omega
        have hT_props : ∀ k r, scanStep gate xs z true k = some r →
            k ≤ z.stop ∧ r.cutEnd = z.stop ∧ scanStep gate xs z false k = some r := by
          intro k r hr
          unfold scanStep at hr ⊢
          simp only [Bind.bind, Option.bind] at hr ⊢
          cases hl : xs[k]? with
          | none => simp [hl] at hr
          | some leave =>
            rw [hl] at hr; dsimp only at hr ⊢
            cases hb : xs[k+1]? with
            | none => simp [hb] at hr
            | some back =>
              rw [hb] at hr; dsimp only at hr ⊢
              split at hr
              · rename_i h3
                cases hr
                simp only [h3, ↓reduceIte]
                obtain ⟨_, hcases, hshape⟩ := thirdAt_bounds h3
                refine ⟨by omega, ?_, trivial⟩
                rcases hcases with rfl | rfl
                · have hov := center_cover_last_overlaps hcov hl
                  cases hside : back.dir.flip
                  · have hnl := not_leavesUp_of_overlaps hov
                    simp [hnl]; omega
                  · have hnl := not_leavesDown_of_overlaps hov
                    simp [hnl]; omega
                · unfold Center.thirdShapeAt at hshape
                  simp only [Bool.and_eq_true, hl, hb] at hshape
                  have hne : ¬ (z.stop + 1 == z.stop) = true := by simp
                  cases hside : back.dir.flip
                  · rw [hside] at hshape
                    simp only [hne, Bool.false_or, beq_self_eq_true, Bool.true_and,
                      Bool.and_eq_true, decide_eq_true_eq] at hshape
                    simp [hshape.2.1]
                  · rw [hside] at hshape
                    simp only [hne, Bool.false_or, beq_self_eq_true, Bool.true_and,
                      Bool.and_eq_true, decide_eq_true_eq] at hshape
                    simp [hshape.2.1]
              · simp at hr
        have hF_le : ∀ k r, k < z.stop → scanStep gate xs z false k = some r → r.cutEnd ≤ z.stop := by
          intro k r hk hr
          unfold scanStep at hr
          simp only [Bind.bind, Option.bind] at hr
          cases hl : xs[k]? with
          | none => simp [hl] at hr
          | some leave =>
            rw [hl] at hr; dsimp only at hr
            cases hb : xs[k+1]? with
            | none => simp [hb] at hr
            | some back =>
              rw [hb] at hr; dsimp only at hr
              cases hside : back.dir.flip <;> rw [hside] at hr <;> dsimp only at hr
              · split at hr
                · cases hr; dsimp only; split <;> omega
                · split at hr
                  · cases hr; dsimp only; split <;> omega
                  · cases hr
              · split at hr
                · cases hr; dsimp only; split <;> omega
                · split at hr
                  · cases hr; dsimp only; split <;> omega
                  · cases hr
        have hpw : ((List.range (xs.length - (z.stop - 1))).map ((z.stop - 1) + ·)).Pairwise (· < ·) := by
          refine List.pairwise_map.mpr ?_
          exact List.pairwise_lt_range.imp fun {a b} hab => by omega
        have hgen : ∀ (l : List Nat), l.Pairwise (· < ·) →
            l.findSome? (scanStep gate xs z true) = some hT →
            ∃ hF, l.findSome? (scanStep gate xs z false) = some hF ∧ hF.cutEnd ≤ hT.cutEnd := by
          intro l hlpw hlT
          induction l with
          | nil => simp at hlT
          | cons a rest ih =>
            simp only [List.findSome?_cons] at hlT ⊢
            cases haT : scanStep gate xs z true a with
            | some r =>
              rw [haT] at hlT; cases hlT
              have ⟨_, _, haF⟩ := hT_props a hT haT
              rw [haF]
              exact ⟨hT, rfl, le_refl _⟩
            | none =>
              rw [haT] at hlT
              cases haF : scanStep gate xs z false a with
              | some rF =>
                obtain ⟨y, hy_mem, hyT⟩ := findSome?_eq_some_exists hlT
                have ⟨hy_le, hT_eq, _⟩ := hT_props y hT hyT
                have ha_lt_y : a < y := (List.pairwise_cons.mp hlpw).1 y hy_mem
                have hrF_le : rF.cutEnd ≤ z.stop := hF_le a rF (by omega) haF
                exact ⟨rF, rfl, by omega⟩
              | none =>
                exact ih (List.pairwise_cons.mp hlpw).2 hlT
        exact hgen _ hpw hhT

theorem prop5_S0 : Prop5_TwoTierOrder firstBreakOrExpand? := by
  intro P _ xs seed rT h
  dsimp only at h ⊢
  rw [firstBreakOrExpand_eq_scanHit] at h ⊢
  cases hsh : scanHitS0? xs seed true with
  | none => simp [hsh] at h
  | some hT =>
    rw [hsh] at h; cases h
    obtain ⟨hF, hhF, hle⟩ := prop5_with_gate gateS0 xs seed hT hsh
    exact ⟨(hF.cutEnd, hF.hasExp), by simp [scanHitS0?, hhF], hle⟩

theorem prop5_A : Prop5_TwoTierOrder firstBreakOrExpandA? := by
  intro P _ xs seed rT h
  dsimp only at h ⊢
  rw [firstBreakOrExpandA_eq_scanHitA] at h ⊢
  cases hsh : scanHitA? xs seed true with
  | none => simp [hsh] at h
  | some hT =>
    rw [hsh] at h; cases h
    obtain ⟨hF, hhF, hle⟩ := prop5_with_gate gateA xs seed hT hsh
    exact ⟨(hF.cutEnd, hF.hasExp), by simp [scanHitA?, hhF], hle⟩

theorem prop5_B : Prop5_TwoTierOrder firstBreakOrExpandB? := by
  intro P _ xs seed rT h
  dsimp only at h ⊢
  rw [firstBreakOrExpandB_eq_scanHitB] at h ⊢
  cases hsh : scanHitB? xs seed true with
  | none => simp [hsh] at h
  | some hT =>
    rw [hsh] at h; cases h
    obtain ⟨hF, hhF, hle⟩ := prop5_with_gate gateB xs seed hT hsh
    exact ⟨(hF.cutEnd, hF.hasExp), by simp [scanHitB?, hhF], hle⟩

end GeneralTheorems

section Counterexamples

def mkSegI (d : Dir) (lo hi : Int) (i : Nat) : Seg Int :=
  ⟨d, ⟨min lo hi, max lo hi, (min_le_left lo hi).trans (le_max_left lo hi)⟩, ⟨i, i + 1, by omega⟩⟩

def polyI (ps : List Int) : List (Seg Int) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    mkSegI (if a < b then .up else .down) a b i

/-- 反例 1（10 段端点相接折线）：现状违反命题 1（两版）与命题 2。 -/
def ceS0_P1P2 : List (Seg Int) := polyI [0, 1, 0, 3, 2, 0, 1, 3, 2, 3, 2]

/-- 反例 2（10 段端点相接折线）：甲、乙在 `k = z.stop = 4` 违反命题 1 严版（中间枢 `[4,7)`）。 -/
def ceAB_P1_joined : List (Seg Int) := polyI [0, 6, 0, 1, 3, 4, 1, 5, 6, 7, 6]

/-- 反例 3（10 段非共端严格交替 AltSeq）：甲、乙在 `k = z.stop = 4` 违反命题 1 严版。 -/
def ceAB_P1_alt : List (Seg Int) :=
  [mkSegI .up 0 2 0, mkSegI .down 0 1 1, mkSegI .up 0 1 2, mkSegI .down 0 1 3,
   mkSegI .up 3 4 4, mkSegI .down 1 4 5, mkSegI .up 3 4 6,
   mkSegI .down 2 2 7, mkSegI .up 2 2 8, mkSegI .down 2 2 9]

/-- 反例 4（8 段严格交替共端折线 V3-9）：现状与甲违反命题 3（含 Zigzag）与命题 6。 -/
def ceV39 : List (Seg Int) := polyI [0, 1, 0, 3, 2, 3, 0, 3, 2]

/-- 反例 5（7 段端点相接折线，价位 0..4）：现状、甲、乙均违反命题 3（一般段列）与命题 7。 -/
def ceAll_P3P7 : List (Seg Int) := polyI [2, 3, 2, 4, 1, 0, 3, 1]

private theorem ceS0_hit :
    ∃ hit, scanHitS0? ceS0_P1P2 0 false = some hit ∧
      hit.branch = .viaExpand ∧ hit.z.stop = 3 ∧ hit.k = 6 ∧
      firstSeedFrom ceS0_P1P2 7 = some 7 ∧
      (Center.window? ceS0_P1P2 4 7).isSome = true ∧
      ∃ s, ceS0_P1P2[4]? = some s ∧ hit.z.extendsWith s := by
  refine ⟨(scanHitS0? ceS0_P1P2 0 false).get (by decide), ?_, by decide, by decide, by decide,
    by decide, by decide, ⟨ceS0_P1P2[4], rfl, by decide⟩⟩
  simp

theorem not_prop1_S0 : ¬ Prop1_ConsecutiveCenters scanHitS0? := by
  intro h
  obtain ⟨hit, hhit, hbr, hstop, hk, hseed, hmid, _⟩ := ceS0_hit
  have hnone := h ceS0_P1P2 0 hit hhit hbr 7 (by simpa [hk] using hseed) 4 (by omega) (by omega)
  cases hw : Center.window? ceS0_P1P2 4 7 <;> simp_all

theorem not_prop1b_S0 : ¬ Prop1b_NoMidStrictlyAfterStop scanHitS0? := by
  intro h
  obtain ⟨hit, hhit, hbr, hstop, hk, hseed, hmid, _⟩ := ceS0_hit
  have hnone := h ceS0_P1P2 0 hit hhit hbr 7 (by simpa [hk] using hseed) 4 (by omega) (by omega)
  cases hw : Center.window? ceS0_P1P2 4 7 <;> simp_all

theorem not_prop2_S0 : ¬ Prop2_FirstDeparture scanHitS0? := by
  intro h
  obtain ⟨hit, hhit, hbr, hstop, hk, _, _, _⟩ := ceS0_hit
  have ⟨hle, _⟩ := h ceS0_P1P2 0 hit hhit hbr
  omega

theorem not_prop1_A : ¬ Prop1_ConsecutiveCenters scanHitA? := by
  intro h
  let hit := (scanHitA? ceAB_P1_joined 0 false).get (by decide)
  have hhit : scanHitA? ceAB_P1_joined 0 false = some hit := by simp [hit]
  have hbr : hit.branch = .viaExpand := by decide
  have hstop : hit.z.stop = 4 := by decide
  have hk : hit.k = 4 := by decide
  have hseed : firstSeedFrom ceAB_P1_joined (hit.k + 1) = some 7 := by decide
  have hmid : (Center.window? ceAB_P1_joined 4 7).isSome = true := by decide
  have hnone := h ceAB_P1_joined 0 hit hhit hbr 7 hseed 4 (by omega) (by omega)
  cases hw : Center.window? ceAB_P1_joined 4 7 <;> simp_all

theorem not_prop1_B : ¬ Prop1_ConsecutiveCenters scanHitB? := by
  intro h
  let hit := (scanHitB? ceAB_P1_joined 0 false).get (by decide)
  have hhit : scanHitB? ceAB_P1_joined 0 false = some hit := by simp [hit]
  have hbr : hit.branch = .viaExpand := by decide
  have hstop : hit.z.stop = 4 := by decide
  have hk : hit.k = 4 := by decide
  have hseed : firstSeedFrom ceAB_P1_joined (hit.k + 1) = some 7 := by decide
  have hmid : (Center.window? ceAB_P1_joined 4 7).isSome = true := by decide
  have hnone := h ceAB_P1_joined 0 hit hhit hbr 7 hseed 4 (by omega) (by omega)
  cases hw : Center.window? ceAB_P1_joined 4 7 <;> simp_all

private lemma alt_of_list_check {xs : List (Seg Int)}
    (h : (xs.zip xs.tail).all (fun p => decide (p.1.dir ≠ p.2.dir)) = true) :
    Alternating xs := by
  intro n a b ha hb
  have h1 : n + 1 < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hb; cases hb
  have ha' : xs[n] = a := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
  have hb' : xs[n + 1] = b := Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans hb)
  have hmem : (xs[n], xs[n + 1]) ∈ xs.zip xs.tail := by
    have hlt : n < (xs.zip xs.tail).length := by simp; omega
    have heq : (xs.zip xs.tail)[n] = (xs[n], xs[n + 1]) := by
      simp [List.getElem_zip, List.getElem_tail]
    rw [← heq]
    exact List.getElem_mem hlt
  have hall := List.all_eq_true.mp h (xs[n], xs[n + 1]) hmem
  rw [ha', hb'] at hall
  exact of_decide_eq_true hall

private lemma joined_of_list_check {xs : List (Seg Int)}
    (h : (xs.zip xs.tail).all (fun p => decide (p.1.zigEnd = p.2.zigStart)) = true) :
    Joined xs := by
  intro n a b ha hb
  have h1 : n + 1 < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hb; cases hb
  have ha' : xs[n] = a := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
  have hb' : xs[n + 1] = b := Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans hb)
  have hmem : (xs[n], xs[n + 1]) ∈ xs.zip xs.tail := by
    have hlt : n < (xs.zip xs.tail).length := by simp; omega
    have heq : (xs.zip xs.tail)[n] = (xs[n], xs[n + 1]) := by
      simp [List.getElem_zip, List.getElem_tail]
    rw [← heq]
    exact List.getElem_mem hlt
  have hall := List.all_eq_true.mp h (xs[n], xs[n + 1]) hmem
  rw [ha', hb'] at hall
  exact of_decide_eq_true hall

theorem not_prop1_B_on_alt :
    Alternating ceAB_P1_alt ∧
    ∃ hit, scanHitB? ceAB_P1_alt 0 false = some hit ∧
      hit.branch = .viaExpand ∧ hit.z.stop = 4 ∧ hit.k = 4 ∧
      firstSeedFrom ceAB_P1_alt 5 = some 7 ∧
      (Center.window? ceAB_P1_alt 4 7).isSome = true :=
  ⟨alt_of_list_check (by decide), (scanHitB? ceAB_P1_alt 0 false).get (by decide),
    by simp, by decide, by decide, by decide, by decide, by decide⟩

private lemma ceV39_alt_joined : Alternating ceV39 ∧ Joined ceV39 :=
  ⟨alt_of_list_check (by decide), joined_of_list_check (by decide)⟩

theorem not_prop3_zigzag_S0 : ¬ Prop3_SameAnchor_Zigzag scanHitS0? := by
  intro h
  let hit := (scanHitS0? ceV39 0 false).get (by decide)
  have hhit : scanHitS0? ceV39 0 false = some hit := by simp [hit]
  have hbr : hit.branch = .viaExpand := by decide
  have hdep : (hit.z.departureIndex? .up ceV39 <|> hit.z.departureIndex? .down ceV39) = none := by decide
  have heq := h ceV39 0 hit ceV39_alt_joined.1 ceV39_alt_joined.2 hhit hbr
  rw [hdep] at heq; cases heq

theorem not_prop3_S0 : ¬ Prop3_SameAnchor scanHitS0? :=
  fun h => not_prop3_zigzag_S0 (fun xs seed hit _ _ hh hb => h xs seed hit hh hb)

theorem not_prop3_zigzag_A : ¬ Prop3_SameAnchor_Zigzag scanHitA? := by
  intro h
  let hit := (scanHitA? ceV39 0 false).get (by decide)
  have hhit : scanHitA? ceV39 0 false = some hit := by simp [hit]
  have hbr : hit.branch = .viaExpand := by decide
  have hdep : (hit.z.departureIndex? .up ceV39 <|> hit.z.departureIndex? .down ceV39) = none := by decide
  have heq := h ceV39 0 hit ceV39_alt_joined.1 ceV39_alt_joined.2 hhit hbr
  rw [hdep] at heq; cases heq

theorem not_prop3_A : ¬ Prop3_SameAnchor scanHitA? :=
  fun h => not_prop3_zigzag_A (fun xs seed hit _ _ hh hb => h xs seed hit hh hb)

theorem not_prop3_B : ¬ Prop3_SameAnchor scanHitB? := by
  intro h
  let hit := (scanHitB? ceAll_P3P7 0 false).get (by decide)
  have hhit : scanHitB? ceAll_P3P7 0 false = some hit := by simp [hit]
  have hbr : hit.branch = .viaExpand := by decide
  have hdep : (hit.z.departureIndex? .up ceAll_P3P7 <|> hit.z.departureIndex? .down ceAll_P3P7) = none := by decide
  have heq := h ceAll_P3P7 0 hit hhit hbr
  rw [hdep] at heq; cases heq

theorem not_prop6_S0 : ¬ Prop6_FiveSegBound scanHitS0? := by
  intro h
  let hit := (scanHitS0? ceV39 0 false).get (by decide)
  have hhit : scanHitS0? ceV39 0 false = some hit := by simp [hit]
  have hbr : hit.branch = .viaExpand := by decide
  have hge := h ceV39 0 hit hhit hbr
  have hlt : hit.k < hit.z.start + 3 := by decide
  omega

theorem not_prop6_A : ¬ Prop6_FiveSegBound scanHitA? := by
  intro h
  let hit := (scanHitA? ceV39 0 false).get (by decide)
  have hhit : scanHitA? ceV39 0 false = some hit := by simp [hit]
  have hbr : hit.branch = .viaExpand := by decide
  have hge := h ceV39 0 hit hhit hbr
  have hlt : hit.k < hit.z.start + 3 := by decide
  omega

theorem not_prop7_S0 : ¬ Prop7_SameSideExpansion scanHitS0? := by
  intro h
  let hit := (scanHitS0? ceAll_P3P7 0 false).get (by decide)
  have hhit : scanHitS0? ceAll_P3P7 0 false = some hit := by simp [hit]
  have hbr : hit.branch = .viaExpand := by decide
  have hss := h ceAll_P3P7 0 hit hhit hbr
  have hnf : hasSameSideExpansionAfter ceAll_P3P7 hit.z hit.side hit.k = false := by decide
  rw [hnf] at hss; cases hss

theorem not_prop7_A : ¬ Prop7_SameSideExpansion scanHitA? := by
  intro h
  let hit := (scanHitA? ceAll_P3P7 0 false).get (by decide)
  have hhit : scanHitA? ceAll_P3P7 0 false = some hit := by simp [hit]
  have hbr : hit.branch = .viaExpand := by decide
  have hss := h ceAll_P3P7 0 hit hhit hbr
  have hnf : hasSameSideExpansionAfter ceAll_P3P7 hit.z hit.side hit.k = false := by decide
  rw [hnf] at hss; cases hss

theorem not_prop7_B : ¬ Prop7_SameSideExpansion scanHitB? := by
  intro h
  let hit := (scanHitB? ceAll_P3P7 0 false).get (by decide)
  have hhit : scanHitB? ceAll_P3P7 0 false = some hit := by simp [hit]
  have hbr : hit.branch = .viaExpand := by decide
  have hss := h ceAll_P3P7 0 hit hhit hbr
  have hnf : hasSameSideExpansionAfter ceAll_P3P7 hit.z hit.side hit.k = false := by decide
  rw [hnf] at hss; cases hss

end Counterexamples

#print axioms firstBreakOrExpand_eq_scanHit
#print axioms firstBreakOrExpandA_eq_scanHitA
#print axioms firstBreakOrExpandB_eq_scanHitB
#print axioms T_tier_unchanged_A
#print axioms T_tier_unchanged_B
#print axioms T_tier_online_unchanged_A
#print axioms T_tier_online_unchanged_B
#print axioms prop1b_A
#print axioms prop1b_B
#print axioms prop2_A
#print axioms prop2_B
#print axioms prop6_B
#print axioms expandB_unreachable_on_zigzag
#print axioms prop1_zigzag_B
#print axioms prop3_zigzag_B
#print axioms prop7_zigzag_B
#print axioms prop4_S0
#print axioms prop4_A
#print axioms prop4_B
#print axioms prop5_S0
#print axioms prop5_A
#print axioms prop5_B
#print axioms not_prop1_S0
#print axioms not_prop1b_S0
#print axioms not_prop2_S0
#print axioms not_prop1_A
#print axioms not_prop1_B
#print axioms not_prop1_B_on_alt
#print axioms not_prop3_S0
#print axioms not_prop3_zigzag_S0
#print axioms not_prop3_A
#print axioms not_prop3_zigzag_A
#print axioms not_prop3_B
#print axioms not_prop6_S0
#print axioms not_prop6_A
#print axioms not_prop7_S0
#print axioms not_prop7_A
#print axioms not_prop7_B

end ExpandBranchProof

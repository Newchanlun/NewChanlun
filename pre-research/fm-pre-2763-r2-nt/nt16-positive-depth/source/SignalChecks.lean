import Consumer
import ChanLab.Proved.Signal.Certifier
namespace T2763
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Defs.Dynamics ChanLab.Signal WF3RFm42Recipe

abbrev Judge := StrengthJudge ℚ
def LEj (a b : Judge) : Prop := ∀ d z i j, a d z i j = true → b d z i j = true
def Local (J : Judge) (d : Decomposition ℚ) (s : Dir) (k : Nat) : Prop :=
  firstPoint d J s k = true ∨ (secondStrength? d J s k).isSome = true ∨ thirdPoint d s k = true

/-- 与 t.md:44–46 同绑定的逐层析取；两个函数是该桩的分解读取器和坐标读取器。 -/
def SignalAt (dec : Nat → Nat → Option (Decomposition ℚ)) (coord : Nat → Nat → Option Nat)
    (J : Judge) (m p : Nat) (s : Dir) : Prop :=
  ∃ o d k, dec m o = some d ∧ coord m k = some p ∧ Local J d s k

variable (dec : Nat → Nat → Option (Decomposition ℚ)) (coord : Nat → Nat → Option Nat)
abbrev Bot (k : ReadingKind) (e : EndpointConv) (h : List ℚ) :=
  divJudge ⟨zeroPot,k,e⟩ .strict h

theorem signal_mono {a b : Judge} (le : LEj a b) {m p : Nat} {s : Dir}
    (ha : SignalAt dec coord a m p s) : SignalAt dec coord b m p s := by
  obtain ⟨o,d,k,hd,hc,h1|h2|h3⟩ := ha
  · exact ⟨o,d,k,hd,hc,Or.inl (firstPoint_mono d a b le s k h1)⟩
  · cases hs : secondStrength? d a s k with
    | none => simp [hs] at h2
    | some st =>
      exact ⟨o,d,k,hd,hc,Or.inr (Or.inl (by simp [secondStrength_mono d a b le s k st hs]))⟩
  · exact ⟨o,d,k,hd,hc,Or.inr (Or.inr h3)⟩

theorem bot_iff_third (k : ReadingKind) (e : EndpointConv) (h : List ℚ) (m p : Nat) (s : Dir) :
    SignalAt dec coord (Bot k e h) m p s ↔
    ∃ o d i, dec m o = some d ∧ coord m i = some p ∧ thirdPoint d s i = true := by
  simp [SignalAt,Local,Bot,firstPoint_zero_strict,secondStrength_zero_strict]

/-- A 是同一实例的完整前提；S 取单买侧或全部方向。此式不提供 A 的见证。 -/
theorem fails_at_bottom_iff (k : ReadingKind) (e : EndpointConv) (h : List ℚ)
    (A : Prop) (S : Dir → Prop) (p : Nat) :
    ¬ (A → ∃ m s, S s ∧ SignalAt dec coord (Bot k e h) m p s) ↔
    A ∧ ∀ m s, S s → ∀ o d i, dec m o = some d → coord m i = some p →
      thirdPoint d s i ≠ true := by
  classical
  simp only [bot_iff_third]
  constructor
  · intro no
    refine ⟨by by_contra ha; exact no (fun a => False.elim (ha a)), ?_⟩
    intro m s hs o d i ho hc ht
    exact no (fun _ => ⟨m,s,hs,o,d,i,ho,hc,ht⟩)
  · rintro ⟨a,all⟩ f
    obtain ⟨m,s,hs,o,d,i,ho,hc,ht⟩ := f a
    exact all m s hs o d i ho hc ht

/-- 单调条目的全称归约是等价，不是伪命题。 -/
theorem all_iff_bottom (F : Judge → Prop) (mono : ∀ a b, LEj a b → F a → F b)
    (k : ReadingKind) (e : EndpointConv) (h : List ℚ) :
    (∀ r m, F (divJudge r m h)) ↔ F (Bot k e h) := by
  constructor
  · exact fun all => all ⟨zeroPot,k,e⟩ .strict
  · intro hb r m
    apply mono _ _ _ hb
    intro d z i j hj
    simp [Bot,divJudge_zero_strict] at hj

/-- 反单调条目的全称归约，右端仍保留读法与端点。 -/
theorem all_iff_tops (F : Judge → Prop) (anti : ∀ a b, LEj a b → F b → F a) (h : List ℚ) :
    (∀ r m, F (divJudge r m h)) ↔
      ∀ k e, F (divJudge ⟨zeroPot,k,e⟩ .nonStrict h) := by
  constructor
  · exact fun all k e => all ⟨zeroPot,k,e⟩ .nonStrict
  · intro upper r m
    exact anti _ _ (divJudge_le_zero_nonStrict r m h) (upper r.reading r.endpoint)

/-- t.md:37 的 stage.raw 读取；最高实际层也有 raw，缺层返回 none。 -/
def rawAt {r : BlockRule.{0}} {dir : CoarseDirPolicy} {base : AltSeq ℚ}
    (t : LevelTower r dir base) (m k : Nat) : Option Nat := do
  let (ls,top) ← t.stages?
  let (st,_) ← if m == ls.length then some (top,[0]) else ls[m]?
  st.raw[k]?

/-- 同 CertifierCases 的五段形状，但用度量接口真正需要的 ℚ；另有买侧镜像。 -/
def baseOf (xs : List ℚ) (alt : (xs.zip xs.tail).zipIdx.map (fun ((a,b),i) =>
    Seg.ofBounds (if a < b then .up else .down)
      ⟨min a b,max a b,(min_le_left _ _).trans (le_max_left _ _)⟩ ⟨i,i+1,by omega⟩ a b
      ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩) |>.IsChain (fun a b => a.dir ≠ b.dir)) : AltSeq ℚ :=
  ⟨_,alt⟩

abbrev r := carryNineRule CarryNineParams.default
def sample : AltSeq ℚ := baseOf [0,3,2,3,0,1] (by decide +kernel)
def buySample : AltSeq ℚ := baseOf [3,0,1,0,3,2] (by decide +kernel)
def getD (base : AltSeq ℚ) (pol : CenterPolicy) (m o : Nat) := decompAtDepth? pol r .firstSegment m o base
def getC (base : AltSeq ℚ) (m k : Nat) := (canonicalTower? r .firstSegment base).bind fun t => rawAt t m k
theorem two_books :
    getC sample 0 5 = some 5 ∧
    ((getD sample .maxExt 0 0).map fun d => thirdPoint d .down 5) = some true ∧
    ((getD sample .minSeed 0 0).map fun d => thirdPoint d .down 5) = some false ∧
    getC buySample 0 5 = some 5 ∧
    ((getD buySample .maxExt 0 0).map fun d => thirdPoint d .up 5) = some true := by
  decide +kernel

theorem actual_buy (j : Judge) : SignalAt (getD buySample .maxExt) (getC buySample) j 0 5 .up := by
  have ht := two_books.2.2.2.2
  cases hd : getD buySample .maxExt 0 0 with
  | none => simp [hd] at ht
  | some d =>
    exact ⟨0,d,5,hd,two_books.2.2.2.1,Or.inr (Or.inr (by simpa [hd] using ht))⟩

#print axioms signal_mono
#print axioms bot_iff_third
#print axioms fails_at_bottom_iff
#print axioms all_iff_bottom
#print axioms all_iff_tops
#print axioms two_books
#print axioms actual_buy
end T2763

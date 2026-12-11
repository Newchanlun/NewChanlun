import LiveLedger
import SealedPrefix
import ObservationClock
import Chan.Defs.Limits.Liveness
namespace Forward
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Limits
open ChanLab.Signal ChanLab.Tower Reversal
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def stamps (ps : List ℚ) : List (Tick ℚ) := ps.zipIdx.map fun (v,i) => ⟨i,v⟩
theorem timeOrder (ps : List ℚ) : RawCover.Increasing (stamps ps) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  simp [stamps,List.getElem_zipIdx]
def extract (ps : List ℚ) := RawCover.closedBase (stamps ps) (timeOrder ps)
theorem extractPre {ps qs : List ℚ} (hp : ps <+: qs) : (extract ps).items <+: (extract qs).items := by
  refine closedPre ?_ (timeOrder _) (timeOrder _)
  obtain ⟨rest,rfl⟩ := hp
  simp [stamps,List.zipIdx_append]
theorem grow (x : InfPath ℚ) {n k : Nat} (hn : n ≤ k) : prefixOf x n <+: prefixOf x k := by
  rw [← List.take_append_drop n (prefixOf x k)]
  apply List.IsPrefix.trans _ (List.prefix_append _ _)
  suffices eq : prefixOf x n = (prefixOf x k).take n by rw [eq]
  apply List.ext_getElem
  · simp [prefixOf,hn]
  · intro i hi hi'; simp [prefixOf]

def TurnAt (base' : AltSeq ℚ) (m p : Nat) : Prop :=
  ∃ (w : LevelTower R dir base') (o : Nat) (d : Decomposition ℚ),
    canonicalTower? R dir base' = some w ∧ decompAtDepth? pol R dir m o base' = some d ∧
    ∃ q ∈ d.ledger.completed.zip d.ledger.completed.tail,
      classifyTrend q.1 = some .downtrend ∧ classifyTrend q.2 = some .uptrend ∧
      q.1.stop = q.2.first ∧ q.1.stop ∈ confirmedRow R m d.steps ∧ q.2.stop ∈ confirmedRow R m d.steps ∧
      rawAt w m q.1.stop = some p ∧ rawAt w m q.2.first = some p ∧
      ∃ e, rawAt w m q.2.stop = some e ∧ 0 < p ∧ p < e

theorem turnOfRetained {b' : AltSeq ℚ} {o : Nat} (h : retains b' 71 o) : TurnAt b' 1 71 := by
  obtain ⟨w,d,hw,hd,_,ra,rb,hpre,l,r,rest,hlist,hidx,_,_,hl,hr⟩ := h
  have hi : l.first = 0 ∧ l.stop = 8 ∧ r.first = 8 ∧ r.stop = 16 := by simpa using hidx
  refine ⟨w,o,d,hw,hd,(l,r),?_,hl,hr,hi.2.1.trans hi.2.2.1.symm,?_,?_,?_,?_,141,?_,by decide,by decide⟩
  · rw [hlist]; simp
  · rw [hi.2.1]; exact hpre.mem (by simp)
  · rw [hi.2.2.2]; exact hpre.mem (by simp)
  · rwa [hi.2.1]
  · rwa [hi.2.2.1]
  · rwa [hi.2.2.2]

def BuyAt (base' : AltSeq ℚ) (J : StrengthJudge ℚ) (p : Nat) : Prop :=
  ∃ (w : LevelTower R dir base') (m o k : Nat) (d : Decomposition ℚ),
    canonicalTower? R dir base' = some w ∧ decompAtDepth? pol R dir m o base' = some d ∧
    rawAt w m k = some p ∧ (firstPoint d J .up k = true ∨ (secondStrength? d J .up k).isSome = true ∨
        thirdPoint d .up k = true)

theorem blind (J : StrengthJudge ℚ) : ¬ BuyAt (extract history) J 71 := by
  change ¬ BuyAt base J 71
  rintro ⟨w,m,o,k,d,hw,hd,hk,hits⟩
  rw [actual] at hw; cases hw
  exact invisible J ⟨m,o,k,d,.up,hd,hk,hits⟩

def Compatible (x : InfPath ℚ) (ps : List ℚ) := prefixOf x ps.length = ps
theorem seenValue {x : InfPath ℚ} {ps : List ℚ} (h : Compatible x ps) (i : Nat) (hi : i < ps.length) :
    x i = ps[i] := by
  have e := congrArg (fun qs : List ℚ => qs[i]?) h
  simpa [prefixOf,hi] using e

theorem historyLen : history.length = 143 := by decide +kernel
theorem rise {x : InfPath ℚ} (h : Compatible x history) : x 71 = 2 ∧ x 72 = 16 :=
  ⟨(seenValue h 71 (by decide +kernel)).trans (by decide +kernel),
   (seenValue h 72 (by decide +kernel)).trans (by decide +kernel)⟩

/-- 统一时钟：深度、位置与最早可用的本件截止不依赖后市。 -/
theorem uniform {x : InfPath ℚ} (h : Compatible x history) (n : Nat) (hn : 143 ≤ n) :
    TurnAt (extract (prefixOf x n)) 1 71 ∧
    ∀ o d, decompAtDepth? pol R dir 1 o (extract (prefixOf x n)) = some d →
      retains (extract (prefixOf x n)) 71 o := by
  have hp := grow x (n:=history.length) (k:=n) (historyLen ▸ hn)
  rw [show prefixOf x history.length = history from h] at hp
  have st := actualLater (extractPre hp)
  exact ⟨turnOfRetained st.1,st.2⟩

/-- T 原稿的模态结构、严格高价与买侧三类；各结构时钟用不同谓词，H 单独传入。 -/
def Safe (turn : InfPath ℚ → Nat → Nat → Prop) (H : InfPath ℚ → Prop) (ps : List ℚ) (p : Nat) :=
  ∀ x, Compatible x ps → H x → ∃ m, turn x m p ∧ ∃ e, p < e ∧ x p < x e
def Since (n : Nat) (x : InfPath ℚ) (m p : Nat) :=
  ∀ k ≥ n, TurnAt (extract (prefixOf x k)) m p
def EverBy (n : Nat) (x : InfPath ℚ) (m p : Nat) :=
  ∃ k ≤ n, TurnAt (extract (prefixOf x k)) m p
def LaterRead (n : Nat) (x : InfPath ℚ) (m p : Nat) :=
  ∃ k > n, TurnAt (extract (prefixOf x k)) m p

theorem completions (H : InfPath ℚ → Prop) :
    Safe (Since 143) H history 71 ∧ Safe (EverBy 143) H history 71 ∧ Safe (LaterRead 143) H history 71 := by
  have above {x : InfPath ℚ} (h : Compatible x history) : ∃ e, 71 < e ∧ x 71 < x e := by
    refine ⟨72,by decide,?_⟩; rw [(rise h).1,(rise h).2]; decide
  exact ⟨fun _ h _ => ⟨1,fun k hk => (uniform h k hk).1,above h⟩,
    fun _ h _ => ⟨1,⟨143,le_rfl,(uniform h 143 le_rfl).1⟩,above h⟩,
    fun _ h _ => ⟨1,⟨144,by decide,(uniform h 144 (by decide)).1⟩,above h⟩⟩

def extendWith (ps : List ℚ) (tail : InfPath ℚ) : InfPath ℚ := fun i => ps[i]?.getD (tail i)
theorem fullCylinder (ps : List ℚ) (tail : InfPath ℚ) : Compatible (extendWith ps tail) ps := by
  apply List.ext_getElem
  · simp [prefixOf]
  · intro i hi hi'; simp [prefixOf,extendWith]

theorem forwardCounterexample (J : StrengthJudge ℚ) :
    (∀ tail, Compatible (extendWith history tail) history) ∧
    Safe (Since 143) (fun _ => True) history 71 ∧
    Safe (EverBy 143) (fun _ => True) history 71 ∧
    Safe (LaterRead 143) (fun _ => True) history 71 ∧ ¬ BuyAt (extract history) J 71 :=
  ⟨fullCylinder history,(completions _).1,(completions _).2.1,(completions _).2.2,blind J⟩
#print axioms closedPre
#print axioms greedyPre
#print axioms actualLater
#print axioms uniform
#print axioms forwardCounterexample
end Forward

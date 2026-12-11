import Controls
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market T3Belt
namespace NativeConsumer

def rawBit (w:List B):Bool :=
  (segmentTrace .main (parsePens oldPenRule (klineNormalize ⟨.up⟩ w) .preferEarlier) 0).isEmpty
theorem reads (w:List B):rawBit w=answer w:=by
  simp only [answer,bit,segView,List.isEmpty_map,rawBit];rfl
theorem classes (i j:Nat) :
    (∀u:List B,rawBit (low i++u)=rawBit (low j++u)) ↔ min i 11=min j 11 := by
  simpa only [reads] using exactRight i j
theorem lasting (u:List B):rawBit (low 11++u)=false:=by rw [reads];exact eleven _
theorem shortest (u:List B) (diff:rawBit (low 10++u)≠rawBit (low 11++u)):2≤u.length:=
  T3Controls.minProbe u (by simpa only [reads] using diff)

def rows (w:List B):=segView 3 ⟨.up⟩ ⟨oldPenRule,.preferEarlier⟩ .main w
theorem control :
    [low 10,low 11,low 10++[D,A],low 11++[D,A]].map rows=
    [[(.down,1,0)],[(.down,1,0)],[],[(.down,1,0)]]:=by decide +kernel
#print axioms classes
#print axioms lasting
#print axioms shortest
#print axioms control
end NativeConsumer

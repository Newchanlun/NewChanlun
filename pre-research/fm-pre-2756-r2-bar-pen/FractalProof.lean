import Windows
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path
namespace Chan.Exec
universe u
variable {P:Type u} [LinearOrder P]
def closed (s:KlineState P):=s.doneRev.reverse
def GoodK (s:KlineState P):Prop:=s.pending=none→s.doneRev=[]
def GoodF (s:FractalState P):Prop:=s.settledRev.reverse=scanLocalFractals (closed s.kline) ∧ GoodK s.kline
theorem kChange (k:KlineState P) (b:Bar P):
 (k.step b).doneRev=k.doneRev ∨ ∃a,(k.step b).doneRev=a::k.doneRev := by
 cases p:k.pending with
 | none=>left;simp [KlineState.step,p]
 | some a=>by_cases incl:hasInclusion a.range b
           · left;simp [KlineState.step,p,incl]
           · right;exact ⟨a,by simp [KlineState.step,p,incl]⟩
theorem kFilled (k:KlineState P) (b:Bar P):GoodK (k.step b):=by
 unfold GoodK;cases p:k.pending with
 | none=>simp [KlineState.step,p]
 | some a=>by_cases incl:hasInclusion a.range b <;> simp [KlineState.step,p,incl]
theorem kClosedPrefix (k:KlineState P) (b:Bar P):closed k <+: closed (k.step b):=by
 rcases kChange k b with h|⟨a,h⟩
 · unfold closed;rw [h];exact List.prefix_refl _
 · unfold closed;rw [h,List.reverse_cons];exact List.prefix_append _ _
theorem kVisible {k:KlineState P} (g:GoodK k):closed k <+: k.read:=by
 cases p:k.pending with
 | none=>simp [KlineState.read,closed,p,g p]
 | some a=>simp [KlineState.read,closed,p]
def newWindows (s:FractalState P) (b:Bar P) :=
 if (s.kline.step b).doneRev.length=s.kline.doneRev.length+1 then endWindow (s.kline.step b).doneRev else []
theorem fChange (s:FractalState P) (b:Bar P):
 s.step b=⟨s.kline.step b,(newWindows s b).reverse++s.settledRev⟩ := by
 simp only [FractalState.step,newWindows]
 split
 · generalize h:(KlineState.step s.kline b).doneRev=l
   cases l with
   | nil=>rfl
   | cons c t=>cases t with
     | nil=>rfl
     | cons y t=>cases t <;> rfl
 · rfl
theorem fGoodStep (s:FractalState P) (b:Bar P) (h:GoodF s):GoodF (s.step b):=by
 rw [fChange];refine ⟨?_,kFilled _ _⟩
 change ((newWindows s b).reverse++s.settledRev).reverse=scanLocalFractals _
 rw [List.reverse_append,List.reverse_reverse,h.1]
 rcases kChange s.kline b with e|⟨a,e⟩
 · simp [newWindows,closed,e]
 · simpa [newWindows,closed,e] using (scanSnoc s.kline.doneRev a).symm
theorem fGoodInit (p:InitIncludePolicy):GoodF (FractalState.init (P:=P) p):=⟨rfl,fun _=>rfl⟩
theorem readTail (s:FractalState P):
 s.read=s.settledRev.reverse++endWindow s.kline.read.reverse := by
 simp only [FractalState.read,endWindow]
 generalize e:s.kline.read=l
 generalize hr:l.reverse=t
 have len:=congrArg List.length hr;simp only [List.length_reverse] at len
 cases t with
 | nil=>rfl
 | cons c t=>cases t with
   | nil=>rfl
   | cons b t=>cases t with
     | nil=>rfl
     | cons a t=>rw [len]
theorem fRead {s:FractalState P} (h:GoodF s):s.read=scanLocalFractals s.kline.read := by
 rw [readTail,h.1]
 cases hk:s.kline.pending with
 | none=>simp [closed,h.2 hk,KlineState.read,hk,endWindow,scanLocalFractals,scanFractalsFrom]
 | some a=>simp only [KlineState.read,hk,List.reverse_reverse,closed];exact (scanSnoc _ _).symm
theorem fRun (p:InitIncludePolicy) (h:List (Bar P)):
 let s:=(fractalMachine p).run h
 s.kline=(klineMachine p).run h ∧ GoodF s := by
 induction h using List.reverseRecOn with
 | nil=>exact ⟨rfl,fGoodInit p⟩
 | append_singleton h b ih=>
   obtain ⟨old,g⟩:=ih
   change _ ∧ _;simp only [Machine.run,List.foldl_append,List.foldl_cons,List.foldl_nil] at old g ⊢
   change ((FractalState.step _ b).kline=KlineState.step _ b) ∧ GoodF (FractalState.step _ b)
   constructor
   · change ((FractalState.step ((fractalMachine p).run h) b).kline)=_
     exact (congrArg FractalState.kline (fChange ((fractalMachine p).run h) b)).trans (congrArg (fun x=>KlineState.step x b) old)
   · exact fGoodStep _ b g
theorem fractalMachine_refines (policy : InitIncludePolicy) :
    Refines (fractalMachine (P := P) policy) (fun h => scanLocalFractals (klineNormalize policy h)) := by
 intro h
 obtain ⟨eq,g⟩:=fRun policy h
 change FractalState.read _=_
 rw [fRead g,eq]
 exact congrArg scanLocalFractals (klineMachine_refines policy h)
#print axioms fractalMachine_refines
end Chan.Exec

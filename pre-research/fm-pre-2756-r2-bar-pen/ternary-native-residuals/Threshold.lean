import Readout
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics R2.Future R2.TernObs R2.TernObs.Market
open T3Local R2.Head.Checked
namespace T3Belt
set_option maxRecDepth 22000
def s₄:=stack oldPenRule old
def leader:=(s₄[0]'(by decide +kernel)).first
def below:=s₄[1]'(by decide +kernel)
def deeper:=s₄.drop 2
abbrev frame (alt:List (Fr F × Path)):C F:=⟨leader,alt⟩
def stage (s:st F):Prop:=∃alt,s=frame alt::below::deeper ∧ Records (fun w=>cert w=true) (frame alt)
def short (w:Path):Bool:= match w.reverse with
  | a::b::_::_=>decide (a=first ∧ b=second)
  | _=>false
theorem entry:
    s₄=(frame (s₄[0]'(by decide +kernel)).laterRev)::below::deeper ∧
    (members (s₄[0]'(by decide +kernel))).all (fun m=>cert (m.1::m.2))=true ∧
    (members below).all (fun m=>short (m.1::m.2))=true ∧
    leader.1∈pool ∧ leader.1.center=16 ∧ leader.1.middle.range=A ∧ mark leader.1=bottom ∧
    mark below.first.1=(.top,1) ∧ deeper.length=2 ∧ old.length=21:=by
  refine ⟨rfl,?_⟩;decide +kernel

theorem entryStage:stage s₄:=by
  refine ⟨_,entry.1,?_⟩
  exact List.all_eq_true.mp entry.2.1
theorem fourth (x:Fr F) (w:Path) (sm:penPivots.equalExtreme x leader.1=true) (sh:short w=true):
    cert (x::w)=true:=by
  have m:mark x=bottom:=by rw [←entry.2.2.2.2.2.2.1];simpa [mark,penPivots.equalExtreme] using sm
  cases e:w.reverse with
  | nil=>simp [short,e] at sh
  | cons a t=>cases t with
    | nil=>simp [short,e] at sh
    | cons b rest=>cases rest with
      | nil=>simp [short,e] at sh
      | cons c r=>simp [short,e] at sh;obtain ⟨rfl,rfl⟩:=sh
                  apply (certSpec _).mpr;exact ⟨(c::r)++[x],by simp [e],by simp [m]⟩

theorem toHigh (h:List B) (post:List (K F)) (eq:norm pol h=old++post) (x:Fr F)
    (mx:x∈scanLocalFractals (norm pol h)) (late:20≤x.center) (hi:mark x=top):E pol h leader.1 x=true:=by
  obtain ⟨k,v⟩:=Prod.mk.inj hi
  obtain ⟨kd,vd⟩:=Prod.mk.inj entry.2.2.2.2.2.2.1
  have mid:=entry.2.2.2.2.2.1
  have center:=entry.2.2.2.2.1
  have sub:pool<+:scanLocalFractals (norm pol h):=by
    obtain ⟨more,z,_⟩:=suffixScan old post;exact ⟨more,by rw [eq,z];rfl⟩
  have my:=sub.subset entry.2.2.2.1
  have order:leader.1.first+3≤x.first:=by unfold LocalFractal.center at center late;omega
  have dt:=rawTime pol h _ _ my mx (by omega)
  have roomX:=shapeRoom x
  change x.kind=.top at k
  change leader.1.kind=.bottom at kd
  have hh: x.middle.range.hi=2:=by simpa [LocalFractal.extreme,k] using v
  change (if x.kind=.top then 0<x.middle.range.lo else x.middle.range.hi<2) at roomX
  simp only [k,ite_true] at roomX
  apply decide_eq_true
  refine ⟨by simp [kd,k],order,by change leader.1.center+4≤x.center;omega,by change leader.1.extremeAt+1+0≤x.extremeAt;omega,?_,by simp [oldPenRule],?_⟩
  · simp only [kd,ite_true,mid,Bar.strictUp,hh];exact ⟨roomX,by decide⟩
  · apply List.all_eq_true.mpr;intro q _
    change leader.1.extreme=0 at vd;change x.extreme=2 at v
    simp [vd,v,Fin.le_def]; have:=q.range.hi.isLt;omega

theorem phaseStep (h:List B) (post:List (K F)) (eq:norm pol h=old++post) (x:Fr F) (mx:x∈scanLocalFractals (norm pol h))
    (late:20≤x.center) (s:st F) (ph:stage s):
    let new:=applied (localPlan (E pol h) x s) x s
    stage new ∨ (5≤new.length ∧ TopTwo (fun w=>cert w=true) new) := by
  obtain ⟨alt,rfl,g⟩:=ph
  let c:=frame alt
  have size:=entry.2.2.2.2.2.2.2.2.1
  have same:stage (c::below::deeper):=⟨alt,rfl,g⟩
  have sr:Records (fun w=>short w=true) below:=List.all_eq_true.mp entry.2.2.1
  change (stage _ ∨ _)
  simp only [localPlan,List.head?_cons]
  split
  · rename_i matchx
    cases l:link (E pol h · x) (some below) with
    | none=>exact .inl same
    | some w=>exact .inl ⟨_,rfl,aug _ x w c g (fourth x w matchx (linkProps _ _ _ _ _ sr l))⟩
  · split
    · have nb:penPivots.betterExtreme x (frame alt).first.1=false:=cannotBeat _ _ (.inl entry.2.2.2.2.2.2.1)
      simp only [undo₁,nb,Bool.false_eq_true,ite_false];exact .inl same
    · cases l:link (E pol h · x) (some (frame alt)) with
      | some w=>exact .inr ⟨by simp [applied,size],oneRecord _ x w (grows _ _ (linkProps _ _ _ _ _ g l)),g⟩
      | none=>
        have nb:penPivots.betterExtreme x below.first.1=false:=by
          apply Bool.eq_false_iff.mpr;intro better
          obtain ⟨kb,vb⟩:=Prod.mk.inj entry.2.2.2.2.2.2.2.1
          change below.first.1.kind=.top at kb;change below.first.1.extreme=1 at vb
          simp only [penPivots.betterExtreme,kb,vb,ite_true,Bool.and_eq_true,decide_eq_true_eq] at better
          have hi:mark x=top:=Prod.ext better.1 (by apply Fin.ext;have lt:=better.2;have := x.extreme.isLt;change 1<x.extreme.val at lt;change x.extreme.val=2;omega)
          obtain ⟨w,ok⟩:=(found (T3Local.E pol h · x) (frame alt)).mpr ⟨leader,by simp [members],toHigh h post eq x mx late hi⟩
          rw [l] at ok;contradiction
        simp only [undo₁,nb,Bool.false_eq_true,ite_false];exact .inl same
end T3Belt

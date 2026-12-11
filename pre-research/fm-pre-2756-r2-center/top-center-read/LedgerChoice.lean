import LedgerBoundary
import CenterPort
namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Signal Chan.Defs.Level Chan.Defs.Center
universe u
variable {P:Type u} [LinearOrder P]
/-- 指定窗口真的成枢且等于枢账上的对象；不把“任意几何窗”强制列入账。 -/
theorem actualWindow (xs:List (Seg P)) (z:Center P) (bound:z.stop≤xs.length) (exactCover:xs.extract z.start z.stop=z.cover):
 Center.window? xs z.start z.stop=some z:=by
 unfold Center.window?;rw [ite_eq_right (not_lt_of_ge bound),exactCover]
 rcases z with ⟨i,a,b,c,tail,seed,ext⟩
 simp only [Center.cover,seed,↓reduceDIte];rw [dite_eq_left ext]
theorem ledgerWindow (l:Decomposition P) (z:Center P) (hz:z∈l.ledger.centers):
 Center.window? l.steps z.start z.stop=some z:=by
 obtain ⟨bd,ok⟩:=l.ledger.actual _ hz;exact actualWindow l.steps z bd ok
/-- 合法账比较只在真实顶层标志 [0] 上使用；无完成块时可不列枢，也可列一个有实际窗口见证的枢。 -/
def topLedger (r:BlockRule.{u}) (depth:Nat) (xs:List (Seg P)) (cz:Option (Center P))
 (spec:∀z∈cz.toList,z.stop≤xs.length ∧ xs.extract z.start z.stop=z.cover):StageLedger r depth xs [0] where
 validMarks:=by simp
 price i:=DirectedEndpoints.fromSeg xs[i.val]
 legal:=by simp
 completed:=[]
 aligned:=rfl
 centers:=cz.toList
 chronological:=by cases cz <;> simp
 actual:=spec
 respectsCuts:=by intro z _ j hj; simp only [List.mem_singleton] at hj;subst j;exact Or.inl (Nat.zero_le _)
 accounts:=by simp
 origin:=0
 originBounded:=Nat.zero_le _
def certifyWindow (ledgerOn:Bool) (r:BlockRule.{u}) (depth i j:Nat) (xs:List (Seg P)) (marks:List Nat):Option (StageLedger r depth xs marks):=
 let cz:=if ledgerOn then window? xs i j else none
 if eq:marks=[0] then some (eq ▸ topLedger r depth xs cz (by
   intro v hv
   have w:window? xs i j=some v:=by
     cases ledgerOn with
     | false=>simp [cz] at hv
     | true=>simpa [cz] using hv
   obtain ⟨a,b,c,e⟩:=windowFields w;rw [a,b];exact ⟨c,e⟩))
 else none
theorem twoAdmissible (r:BlockRule.{u}) (depth i j:Nat) {xs:List (Seg P)} {z:Center P} (win:window? xs i j=some z):
 (certifyWindow false r depth i j xs [0]).map StageLedger.centers = some [] ∧
 (certifyWindow true r depth i j xs [0]).map StageLedger.centers = some [z]:=by
 simp [certifyWindow,win,topLedger]
def bookThird? (c:ExecConfig.{u}) (h:List (Bar P)) (depth:Nat)
 (cert:(xs:List (Seg P))→(marks:List Nat)→Option (StageLedger c.rule depth xs marks)) (idx:Nat) (d:Dir) (k:Nat):Option (Option Bool):=
 (execDecomposition? c h depth cert).map (fun l=>l.ledger.centers[idx]?.map (fun z=>execThirdAt z d l.steps k))
#print axioms ledgerWindow
#print axioms twoAdmissible
end Chan.Exec

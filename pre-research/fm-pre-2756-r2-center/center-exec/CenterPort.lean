import CenterAppend
namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center
universe u
variable {P:Type u} [LinearOrder P]
/-- 没有合法窗口返 none；成枢但未触发返 some false。k 是离开段的零基下标。 -/
def windowThird? (xs:List (Seg P)) (i j:Nat) (d:Dir) (k:Nat):Option Bool:=
 (CenterAcc.ofWindow? xs i j).map (fun a=>a.thirdAt d xs k)
theorem windowThird_spec (xs:List (Seg P)) (i j:Nat) (d:Dir) (k:Nat):
 windowThird? xs i j d k=(Center.window? xs i j).map (fun z=>z.thirdAt d xs k):=by
 unfold windowThird?;rw [fullWindow]
 cases hz:window? xs i j with
 | none=>rfl
 | some z=>
   have h:CenterAcc.ofWindow? xs i j=some (CenterAcc.ofCenter z):=by rw [fullWindow,hz];rfl
   simpa only [Option.map_some,List.append_nil] using congrArg some (ofWindow_thirdAt_append xs [] i j z _ hz h d k)
#print axioms windowThird_spec
end Chan.Exec

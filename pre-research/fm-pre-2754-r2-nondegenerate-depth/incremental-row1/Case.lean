import Lift
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower R2.CanonDeep R2.RowZero R2.StreamDepth
namespace R2.RowOne
def sameDir : List ℚ:=[19,20,4,18,4,18,4,18,4,18,4,8,5,9,6,11,10,13,12,14,13]
def geom (c:Seg ℚ):= (c.dir==Dir.up,c.range.lo,c.range.hi,c.entry,c.exit,c.source.first,c.source.last)
def readUpper (h:List ℚ):Option (List (Seg ℚ)):=do
 let b:=closedTicks h
 let raw←(confirmedCuts rule .firstSegment b)[0]?
 let (_,u)←(Stage.bottom b).ascend .firstSegment raw
 pure u.items
#eval ((confirmedCuts rule .firstSegment (closedTicks sameDir))[0]?,(readUpper sameDir).map (List.map geom))
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4000 in
theorem trueGeometry :
 (confirmedCuts rule .firstSegment (closedTicks sameDir))[0]?=some [0,10,19] ∧
 (readUpper sameDir).map (List.map geom)=some [(true,4,20,19,4,0,10),(true,4,14,4,14,10,19)] := by constructor <;> decide +kernel
#print axioms trueGeometry
end R2.RowOne

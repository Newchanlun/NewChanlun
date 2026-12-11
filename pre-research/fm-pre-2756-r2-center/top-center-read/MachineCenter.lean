import TopStage
import CenterPort
namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Defs.Path Chan.Defs.Center Chan.Defs.Level Chan.Proofs.CanonicalTower
universe u v
variable {P:Type u} [LinearOrder P]
structure OriginPart where
 /-- 本层窗口/事件对应的底层段边界（右开）；不是原 K 线下标。 -/
 baseEdges:List Nat
 /-- 原始 K 线下标，对每段均使用主线的闭跨度。 -/
 bars:List Span
 deriving DecidableEq
def originPart (s:Stage P) (i j:Nat):OriginPart:=
 ⟨s.raw.extract i (j+1),(s.items.extract i j).map Seg.source⟩
structure Observed (P:Type u) [LinearOrder P] where
 zone:CoreHull P
 third:Bool
 covered:OriginPart
 leave:Option Span
 back:Option Span
inductive Status (A:Type v)
 | invalidTower | noLayer | noWindow | observed (out:A)
def mapStatus {A:Type u} {B:Type v} (f:A→B):Status A→Status B
 | .observed x=>.observed (f x)|.invalidTower=>.invalidTower|.noLayer=>.noLayer|.noWindow=>.noWindow
def classifyRead {A:Type v} (s:Option (Option (LevelView P))) (f:LevelView P→Option A):Status A:=
 match s with
 | none=>.invalidTower | some none=>.noLayer
 | some (some st)=>match f st with |none=>.noWindow|some x=>.observed x
def readAcc (i j:Nat) (d:Dir) (k:Nat) (s:LevelView P):Option (Observed P):=
 (CenterAcc.ofWindow? s.1.items i j).map (fun a=>⟨a.zZone,a.thirdAt d s.1.items k,originPart s.1 i j,s.1.items[k]?.map Seg.source,s.1.items[k+1]?.map Seg.source⟩)
def readFormal (i j:Nat) (d:Dir) (k:Nat) (s:LevelView P):Option (Observed P):=
 (window? s.1.items i j).map (fun z=>⟨z.zZone,z.thirdAt d s.1.items k,originPart s.1 i j,s.1.items[k]?.map Seg.source,s.1.items[k+1]?.map Seg.source⟩)
theorem readEq (i j:Nat) (d:Dir) (k:Nat) (s:LevelView P):readAcc i j d k s=readFormal i j d k s:=by
 unfold readAcc readFormal;rw [fullWindow]
 cases w:window? s.1.items i j with
 | none=>rfl
 | some z=>
   have ac:CenterAcc.ofWindow? s.1.items i j=some (CenterAcc.ofCenter z):=by rw [fullWindow,w];rfl
   have e:=ofWindow_thirdAt_append _ [] _ _ _ _ w ac d k;rw [List.append_nil] at e
   have f:(CenterAcc.ofCenter z).zZone=z.zZone:=execZZone_eq z
   simp only [Option.map_some,f,e]
def machineRead (c:ExecConfig.{u}) (h:List (Bar P)) (depth i j:Nat) (d:Dir) (k:Nat):Status (Observed P):=
 classifyRead (execStage c h depth) (readAcc i j d k)
def towerRead {r:BlockRule.{u}} {dir:CoarseDirPolicy} {base:AltSeq P} (t:LevelTower r dir base)
 (depth i j:Nat) (d:Dir) (k:Nat):Status (Observed P):=classifyRead (some (selected t depth)) (readFormal i j d k)
theorem sourceAndReading (c:ExecConfig.{u}) (h:List (Bar P)) (depth i j:Nat) (d:Dir) (k:Nat)
 (hd:DeterministicRule c.rule) (hm:MinThree c.rule) (t:LevelTower c.rule c.dir (batchSnapshot c h).base) (can:IsLocalCanonical t=true):
 machineRead c h depth i j d k=towerRead t depth i j d k:=by
 rw [machineRead,execStage_eq c h depth hd hm t can,towerRead]
 rw [show readAcc (P:=P) i j d k=readFormal i j d k from funext (readEq i j d k)]
theorem execMachine_zZone_eq (c:ExecConfig.{u}) (h:List (Bar P)) (depth i j:Nat) (d:Dir) (k:Nat)
 (hd:DeterministicRule c.rule) (hm:MinThree c.rule) (t:LevelTower c.rule c.dir (batchSnapshot c h).base) (can:IsLocalCanonical t=true):
 mapStatus Observed.zone (machineRead c h depth i j d k)=mapStatus Observed.zone (towerRead t depth i j d k):=by rw [sourceAndReading c h depth i j d k hd hm t can]
theorem execMachine_thirdAt_eq (c:ExecConfig.{u}) (h:List (Bar P)) (depth i j:Nat) (d:Dir) (k:Nat)
 (hd:DeterministicRule c.rule) (hm:MinThree c.rule) (t:LevelTower c.rule c.dir (batchSnapshot c h).base) (can:IsLocalCanonical t=true):
 mapStatus Observed.third (machineRead c h depth i j d k)=mapStatus Observed.third (towerRead t depth i j d k):=by rw [sourceAndReading c h depth i j d k hd hm t can]
#print axioms sourceAndReading
#print axioms execMachine_zZone_eq
#print axioms execMachine_thirdAt_eq
end Chan.Exec

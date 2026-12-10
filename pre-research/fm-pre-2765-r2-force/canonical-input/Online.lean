import Retro
import Chan.Proofs.CanonicalTowerExistence
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Order
open Chan.Audit.Separation.Fm82ThirdPoints ChanLab.Tower
open Chan.Proofs.ForceSpecBasics Chan.Proofs.DivergenceBasics
namespace Q1Canonical
/-- 对已给的快照当场算规范（或确认）塔的第一粗层。无合法交替基底或无粗层时无段。 -/
def snapshot (pub:Bool)(h:List ℚ) : List (Seg ℚ) :=
 if alt:(legs h).IsChain (fun a b=>a.dir ≠ b.dir) then
  let b:AltSeq ℚ:=⟨legs h,alt⟩
  (firstSegments b ((if pub then confirmedCuts else canonicalCuts) r .firstSegment b)).getD []
 else []
def now (pub:Bool) : CausalPotential := ⟨fun past x=>
 (scheduledSpeedPotential (clock (snapshot pub (past++[x])))).sample past x⟩
def online (pub:Bool)(k:ReadingKind):ForceRecipe:=⟨now pub,k,.fromRest⟩
/-- 有实际合法基底的每个前缀都使用正式求值器，无需整段行情或额外的分解输入。 -/
theorem onlineAt (pub:Bool)(past:List ℚ)(x:ℚ)(b:AltSeq ℚ)(hb:b.items=legs (past++[x])):
 (now pub).sample past x =
 (scheduledSpeedPotential (clock
 ((firstSegments b ((if pub then confirmedCuts else canonicalCuts) r .firstSegment b)).getD []))).sample past x := by
 cases b with
 | mk ss valid =>
   change ss=legs (past++[x]) at hb
   subst ss
   simp [now,snapshot,valid]
/-- 同一势，在观察窗后追加任何行情都不会改写已经产出的窗口值。 -/
theorem onlineStable (pub:Bool)(k:ReadingKind)(v:ForceWindow)(side:Dir)(l:ForceLeg)
 (h₁ h₂:List ℚ)(e:h₁.take (v.later.last+1)=h₂.take (v.later.last+1)):
 evalForce ((online pub k).atWindow v) h₁ side l=evalForce ((online pub k).atWindow v) h₂ side l :=
 evalForce_causal _ _ _ _ _ e
/-- 在合法底层段表前缀上，已发布切点行是未来普通规范行和未来确认行的共同前缀。 -/
theorem publishedPersists {b c:AltSeq ℚ}(ext:b.items <+: c.items)(m:Nat){u:List Nat}
 (hu:(confirmedCuts r .firstSegment b)[m]?=some u):
 (∃v,(canonicalCuts r .firstSegment c)[m]?=some v ∧ u <+: v) ∧
 (∃v,(confirmedCuts r .firstSegment c)[m]?=some v ∧ u <+: v) :=
 confirmedCuts_stable Chan.Proofs.InterfaceLaws.carryNine_default_interfaceLaws
  Chan.Proofs.CanonicalTower.carry_det ext m hu
def asOf (pub:Bool)(t:Nat) :=clock (snapshot pub (common.take (t+1))) t
theorem sourceAtCutoff : [8,9,22,23].map (asOf false)=
 [some (0,8),some (0,8),some (17,21),some (17,21)] ∧
 [8,9,22,23].map (asOf true)=
 [some (0,8),some (0,8),some (8,17),some (8,17)] := by decide +kernel
theorem delayed (a:Bool): confirmedCuts r .firstSegment (base a)=
 (if a then [[0,8,17]] else [[0,8,17,31]]) := by cases a <;> decide +kernel
theorem atTheTime (a:Bool)(k:ReadingKind):
 values (online false k) (family a)=(some (2/5),some (1/2)) ∧
 values (online true k) (family a)=(some (2/5),some (1/3)) := by
 cases a <;> cases k <;> decide +kernel
end Q1Canonical

from pathlib import Path
import json
i=Path('scripts/axioms.lean').read_text().split('#print')[0]
for m in 'Research2555.Defs Research2555.Cases Research2555.Structure Research2555.Reachability Research2555.Consistency Agreement Bounds BridgeFrames Delegate Domain Extra Joined JoinedFrame Mirror9 More Next Probe Seeded build.BaselineReachability build.BaselineReachableTrend ChanTest.Closeout2320Witnesses'.split():i+=f'import {m}\n'
i+='''import Lean
open Lean Meta Elab Command
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
def relocate (e : Expr) := e.replace fun
  | .const n ls => if n == ``Research2555.Structure.ReaderMirrorEquiv then some (.const ``Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv ls)
    else if n == ``Research2555.Structure.IsDualDecomp then some (.const ``Chan.Proofs.DirectionReadersStructure.IsDualDecomp ls)
    else none
  | _ => none
elab "#pair " a:ident b:ident : command => liftTermElabM do
  let ai ← getConstInfo a.getId
  let bi ← getConstInfo b.getId
  unless ai.levelParams.length == bi.levelParams.length do throwError "宇宙参数数目不同"
  let ls := ai.levelParams.map Level.param
  let x := mkConst a.getId ls
  let y := mkConst b.getId ls
  let tx ← inferType x
  let ty ← inferType y
  let ok ← withTransparency .all <| isDefEq (relocate tx) ty
  unless ok do throwError "不同：{a}，{b}"
  if a.getId.getString! == "frame_t" || a.getId.getString! == "frame_f" then
    unless ← withTransparency .all (isDefEq x y) do throwError "帧值不同：{a}，{b}"
  logInfo m!"相同：{a}，{b}"
'''
for s,t in json.loads(Path('logs/pairs.json').read_text()):
 if s.startswith('Audit2320') and not t.startswith('ChanTest'):continue
 i+=f'#pair {s} {t}\n'
i+='''
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
example (d : Decomposition Int) (dd : Decomposition (OrderDual Int)) :
  Research2555.Structure.IsDualDecomp d dd ↔ Chan.Proofs.DirectionReadersStructure.IsDualDecomp d dd :=
  ⟨fun h => ⟨h.1,h.2,h.3,h.4,h.5,h.6,h.7⟩, fun h => ⟨h.1,h.2,h.3,h.4,h.5,h.6,h.7⟩⟩
example {P : Type u} [LinearOrder P] (d : Decomposition P) (dd : Decomposition (OrderDual P)) :
  Research2555.Structure.IsDualDecomp d dd ↔ Chan.Proofs.DirectionReadersStructure.IsDualDecomp d dd :=
  ⟨fun h => ⟨h.1,h.2,h.3,h.4,h.5,h.6,h.7⟩, fun h => ⟨h.1,h.2,h.3,h.4,h.5,h.6,h.7⟩⟩
example {P : Type u} [LinearOrder P] (r : Research2555.DirReader P) (rd : Research2555.DirReader (OrderDual P)) :
  Research2555.Structure.ReaderMirrorEquiv r rd ↔ Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv r rd :=
  ⟨fun h d dd hh => h d dd ⟨hh.1,hh.2,hh.3,hh.4,hh.5,hh.6,hh.7⟩,
   fun h d dd hh => h d dd ⟨hh.1,hh.2,hh.3,hh.4,hh.5,hh.6,hh.7⟩⟩
example : IsCanonical Audit2320.tower = true ∧ ValidDecomp Audit2320.tower = true := ChanTest.Closeout2320Witnesses.oscillationTower_canonical_valid
'''
Path('scripts/pairs.lean').write_text(i)

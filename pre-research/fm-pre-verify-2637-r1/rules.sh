#!/bin/bash
set -eu
cd /var/tmp/fm-pre-verify-2637-r1/repo/formal_math
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
cat > ../../Rules.lean <<'EOF'
import Chan.Audit.Math.Fm83Return
import Chan.Audit.Math.Fm83NestLiteral
import Chan.Audit.Separation.Fm83Nest
import Chan.Audit.Separation.Fm83Windows
import Chan.Audit.Separation.Fm84TiedCuts
import Chan.Audit.Math.Fm84EmptyTower
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Defs.Level
open Chan.Audit.Separation Chan.Audit.Math Chan.Proofs.CleanSplit
def emb : OrderEmb Nat Nat := ⟨id,fun _ _ => Iff.rfl⟩
#eval [Fm83Consol.witnessRule,Fm83Nest.rule].map (fun r => (r.rank 0 ([] : List (Seg Nat)) [] 0 0,checkStageInterfaceLaws r 0 [] [] emb [] 0 0))
#eval (CanSeedCenter Fm83Turn.steps0_hW1 1,Fm83Turn.anySeededRule.rank 0 Fm83Turn.steps0_hW1 [] 0 5)
#eval Fm83Turn.anySeededRule.rank 0 Fm83Turn.steps0_hW1 [] 0 4
example : InterfaceLaws Fm83Turn.anySeededRule := by
  intro A B _ _ k xs ys f past i j
  unfold checkStageInterfaceLaws
  simp only [Fm83Turn.anySeededRule, List.length_map, canSeedCenter_mapEmb, canSeedCenter_dual]
  split <;> rename_i h
  · rcases h with ⟨h₁,h₂,h₃⟩
    simp [h₁,h₂,h₃,show i < j by omega]
  · simp
example : InterfaceLaws Fm83Return.baseRule := Chan.Proofs.InterfaceLaws.sameLevel_zero_interfaceLaws _
#eval [Fm83Turn.frame1_hW1.stage,Fm83Turn.frame1_fullW1.stage].map (fun d => d.ledger.completed.map (fun b => (b.first,b.stop)))
#eval Fm83NestLiteral.chain.map (fun r => (r.startT,r.endT,r.hasSameLevelDiv,r.turnedBySmallToLarge))
EOF
lake env lean ../../Rules.lean


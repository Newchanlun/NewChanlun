from pathlib import Path
import re
base=Path("formal_math")
stmts=Path("Fm2596RhythmStmts.lean").read_text()
aux=stmts.split("/-! ## 构造的结局")[0]
(base/"StmtHelpers.lean").write_text(aux+"end Chan.Proofs.RhythmBasics\n")
names=re.findall(r"^theorem (\S+)",stmts,re.M)
assert len(names)==17
for tactic in ("rfl","decide","simp","omega","grind","aesop"):
    probes=re.sub(r"(?m)^theorem \S+","example",stmts)
    probes=re.sub(r":= by\s+sorry",":= by "+tactic,probes)
    (base/("Probe_"+tactic+".lean")).write_text(probes)

hands=Path("Hands.source").read_text().replace("import Collide","import Chan.Defs.Signal.Rhythm").replace("F.","").replace("N.","")
hands=hands.replace("rhythmAt? fromZero j 8 = none ∧ rhythmAt? fromZero j 8 = none ∧","rhythmAt? fromZero j 8 = none ∧")
hands=hands.replace("rhythmAt? buyDone j 8 = some .bottom ∧ rhythmAt? buyDone j 8 = some .bottom","rhythmAt? buyDone j 8 = some .bottom")
end="end HandCases"
hands=hands[:hands.index(end)]+"""
theorem guards :
    constructionOutcome? buyDone j .up 7 = none ∧
    constructionOutcome? buyDone j .up 15 = none ∧
    constructionOutcome? buyDone j .down 8 = none ∧
    rhythmAt? buyDone j 7 = none ∧ rhythmAt? buyDone j 15 = none ∧
    inConstruction buyDone j .down 8 = false ∧
    firstPoint fromZero j .up 0 = false ∧ inConstruction fromZero j .up 0 = false ∧
    buyDone.recent 8 11 = none ∧ constructionOutcome? buyDone j .up 11 = some .forming ∧
    (buyDone.recent 8 12).isSome ∧ inConstruction buyDone j .up 14 = false := by decide +kernel
def touchPrices := [12,14,12,14,6,8,6,8,1,3,2,4,2,5,3]
def touchDec := (hand? touchPrices 9 0).get (by decide)
theorem strictTouch :
    phaseAt touchDec 14 = some .oscillation ∧ isPseudoThirdBuy touchDec 14 = false ∧
    constructionOutcome? touchDec j .up 14 = some .forming := by decide +kernel
end HandCases
"""
(base/"Hands.lean").write_text(hands)
sweep=(Path("../fm-pre-w3-sm-collide/formal_math/Search.lean")).read_text().replace("import Collide","import Chan.Defs.Signal.Rhythm")
(base/"Towers.lean").write_text(sweep[:sweep.index("structure Stats")] + sweep[sweep.index("def paths :"):sweep.index("def mainSearch")] + "end Sweep\n")
gen=hands[hands.index("def hand?"):hands.index("def failPrices")]
gen=gen.replace("def hand?","def certified?").replace("(zstart depth : Nat)","(zstart depth : Nat) (keep : Bool)").replace(":= [a,b,c]",":= if keep then [a,b,c] else [a,b]")
(base/"HandFamily.lean").write_text("import Hands\nnamespace HandCases\nopen Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Path Chan.Defs.Level Chan.Defs.Center Chan.Defs.Signal\n"+gen+"end HandCases\n")

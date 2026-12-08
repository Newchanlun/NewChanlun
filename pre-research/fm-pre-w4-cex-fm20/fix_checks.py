from pathlib import Path
p=Path('replay.py'); s=p.read_text().replace("out+=['abbrev Pr := '+P]","out+=['abbrev Pr := '+P]\n if rev:out.append('local instance (n : Nat) : OfNat Pr n := ⟨OrderDual.toDual (OfNat.ofNat n : Fin 4)⟩')")
p.write_text(s)
p=Path('private_checks.py');s=p.read_text().replace("'#check _private.'+pre+'.0.'+ns2+'.'+n","'#check '+ns2+'.'+n")
p.write_text(s)

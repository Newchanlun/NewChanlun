from pathlib import Path
D=Path(__file__).resolve().parent
src=(D/'Fm12Stmts.lean').read_text()
start=src.index('@[expose] def relPosSwap')
end=src.index('\ntheorem',start)
text='module\nimport FiniteBase\nopen Chan.Defs.Order\nnamespace Chan.Proofs.OrderIntervals\n'+src[start:end]+'\nexample : FM12.swap = relPosSwap := by rfl\nend Chan.Proofs.OrderIntervals\n'
(D/'SwapLink.lean').write_text(text)


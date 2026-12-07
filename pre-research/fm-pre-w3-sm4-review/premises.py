from pathlib import Path
p=Path('../fm-pre-w3-sm3-review/formal_math/Nonvacuous.lean')
s=p.read_text().replace('public import ExactReview\npublic import Short','public import Extra\npublic import Sample')
s=s[:s.index('theorem q6')] + 'end Premises\n'
s=s.replace('theorem change','theorem differentJudgesAtHit')
Path('formal_math/Premises.lean').write_text(s)


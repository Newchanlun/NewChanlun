from pathlib import Path
import re,subprocess
r=Path(__file__).parent
src=subprocess.check_output(['git','show','e956ca00:formal_math/formalization.yaml']).decode()
names=re.findall(r'^\* `((?:Chan(?:Test)?\.)[A-Za-z0-9_.]+)`：',(r/'draft.log').read_text(),re.M)
print(len(set(names)),[name for name in names if name not in src])

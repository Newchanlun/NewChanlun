import json
from pathlib import Path
d=Path(__file__).parent
e=Path('/var/tmp/fm-pre-2634-verify-2640')/'evidence'
mini=json.loads((d/'minimum.json').read_text())
mini['nine']=[0,2,0,2,0,3,2,3,0,1]
for tag,key in mini.items():
    obj=json.loads((e/(tag+'.json')).read_text())
    assert obj['witness']['key']==key and obj['evidence']=='启发式'
    print(tag, key, obj['lengths'], obj['evidence'])

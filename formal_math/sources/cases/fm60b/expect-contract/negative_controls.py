"""复制候选再故意改坏，逐项验证旧读数与输入的门真的生效。不运行 Lean。"""
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

bundle = Path(__file__).resolve().parent
with TemporaryDirectory() as tmp:
    case = Path(tmp) / 'contract'
    shutil.copytree(bundle, case)

    def check(failure=None):
        run = subprocess.run([sys.executable, '-I', str(case/'verify.py')],
                             capture_output=True, text=True)
        if failure is None:
            if run.returncode:
                raise RuntimeError(run.stderr)
        elif not run.returncode or failure not in run.stderr:
            raise RuntimeError(f'未按预期拒绝：{failure}\n{run.stdout}{run.stderr}')

    check()
    target = case/'expect.jsonl'
    original = target.read_bytes()
    entries = [json.loads(line) for line in original.splitlines()]
    hits = [r for e in entries for r in e.get('readings', [])
            if r['reading_id'] == 'E02.g3ThirdSell_N.4']
    assert len(hits) == 1 and hits[0]['expected_lean'] == 'some true'
    hits[0]['expected_lean'] = 'some false'
    target.write_text(''.join(json.dumps(x, ensure_ascii=False)+'\n' for x in entries))
    check('E02.g3ThirdSell_N.4: expected_lean')
    target.write_bytes(original)
    refs = json.loads((case/'previous-inputs.json').read_text())['historical_v2']['required_files']
    for ref in refs.values():
        src = case/ref['path']
        raw = src.read_bytes()
        src.unlink()
        check(src.name)
        src.write_bytes(bytes([raw[0] ^ 1]) + raw[1:])
        check('来源内容与绑定不符')
        src.write_bytes(raw)
    print('通过：独立副本可验；改读数、缺少三项来源或同长改字节均被拒绝。')

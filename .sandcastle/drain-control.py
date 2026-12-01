from __future__ import annotations

import argparse
import fcntl
import json
import os
from pathlib import Path
import sys
import tempfile
import threading

DEFAULT_ROOT = Path('/Volumes/AgentStorage/newchanlun-legacy-drain')


def read_state(root: Path) -> dict:
    try:
        state = json.loads((root / 'state.json').read_text())
    except FileNotFoundError:
        return {'v': 1, 'mode': 'open', 'generation': 0}
    if (not isinstance(state, dict) or state.get('v') != 1
            or state.get('mode') not in ('open', 'draining')
            or type(state.get('generation')) is not int or state['generation'] < 0):
        raise ValueError('unknown drain state; admission denied')
    return state


def write_state(root: Path, state: dict) -> None:
    fd, name = tempfile.mkstemp(dir=root, prefix='.state-')
    try:
        with os.fdopen(fd, 'w') as stream:
            json.dump(state, stream)
            stream.write('\n')
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(name, root / 'state.json')
    finally:
        if os.path.exists(name):
            os.unlink(name)


def open_lock(path: Path):
    if path is None:
        raise ValueError('--path is required')
    fd = os.open(path, os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW, 0o600)
    return os.fdopen(fd, 'r+')


def hold_file(path: Path, nonblock: bool) -> int:
    with open_lock(path) as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | (fcntl.LOCK_NB if nonblock else 0))
        except BlockingIOError:
            print('busy', flush=True)
            return 75
        print('admitted', flush=True)
        sys.stdin.buffer.read()
    return 0



def _close_all(handles: list) -> None:
    for h in handles:
        try:
            h.close()
        except OSError:
            pass


def _hold_blocking(req: dict) -> tuple[str, list, str | None]:
    handles: list = []
    try:
        root = Path(req['root'])
        root.mkdir(parents=True, exist_ok=True)
        control_path = req.get('control')
        if control_path is not None:
            ctrl = open_lock(Path(control_path))
            handles.append(ctrl)
            mode = fcntl.LOCK_EX if req.get('control_mode', 'sh') == 'ex' else fcntl.LOCK_SH
            fcntl.flock(ctrl, mode)
        adm = (root / 'admission.lock').open('a')
        handles.append(adm)
        fcntl.flock(adm, fcntl.LOCK_SH)
        state = read_state(root)
        frozen_gen = req.get('frozen_generation')
        if frozen_gen is None:
            admitted = state['mode'] == 'open'
        else:
            admitted = state['mode'] == 'draining' and state['generation'] == frozen_gen
        if not admitted:
            _close_all(handles)
            return ('frozen', [], f"旧入口已冻结或代次不符（drain {state['mode']}/gen{state['generation']}），未新增动作")
        return ('admitted', handles, None)
    except (OSError, ValueError, json.JSONDecodeError) as error:
        _close_all(handles)
        return ('error', [], f'drain control: {error}')


def serve() -> int:
    held: dict[int, list] = {}
    state_lock = threading.Lock()
    out_lock = threading.Lock()

    def send(msg: dict) -> None:
        with out_lock:
            sys.stdout.write(json.dumps(msg) + '\n')
            sys.stdout.flush()

    def finish(req_id: int, status: str, handles: list, err: str | None) -> None:
        if status == 'admitted':
            with state_lock:
                held[req_id] = handles
            send({'id': req_id, 'status': 'admitted'})
        else:
            _close_all(handles)
            msg: dict = {'id': req_id, 'status': status}
            if err:
                msg['error'] = err
            send(msg)

    def spawn_block_lock(req_id: int, lock_file) -> None:
        def run() -> None:
            try:
                fcntl.flock(lock_file, fcntl.LOCK_EX)
                finish(req_id, 'admitted', [lock_file], None)
            except OSError as error:
                finish(req_id, 'error', [lock_file], f'drain control: {error}')
        threading.Thread(target=run, daemon=True).start()

    def spawn_block_hold(req_id: int, req: dict) -> None:
        def run() -> None:
            status, handles, err = _hold_blocking(req)
            finish(req_id, status, handles, err)
        threading.Thread(target=run, daemon=True).start()

    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        req = json.loads(line)
        op = req.get('op')
        req_id = req['id']
        if op == 'release':
            with state_lock:
                handles = held.pop(req_id, [])
            _close_all(handles)
            send({'id': req_id, 'status': 'released'})
            continue
        cmd = req.get('cmd')
        if cmd == 'lock':
            try:
                lock_file = open_lock(Path(req['path']))
            except (OSError, ValueError) as error:
                finish(req_id, 'error', [], f'drain control: {error}')
                continue
            try:
                fcntl.flock(lock_file, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                if req.get('nonblock'):
                    finish(req_id, 'busy', [lock_file], None)
                else:
                    spawn_block_lock(req_id, lock_file)
                continue
            except OSError as error:
                finish(req_id, 'error', [lock_file], f'drain control: {error}')
                continue
            finish(req_id, 'admitted', [lock_file], None)
        elif cmd == 'hold':
            handles: list = []
            try:
                root = Path(req['root'])
                root.mkdir(parents=True, exist_ok=True)
                control_path = req.get('control')
                if control_path is not None:
                    ctrl = open_lock(Path(control_path))
                    handles.append(ctrl)
                    mode = fcntl.LOCK_EX if req.get('control_mode', 'sh') == 'ex' else fcntl.LOCK_SH
                    fcntl.flock(ctrl, mode | fcntl.LOCK_NB)
                adm = (root / 'admission.lock').open('a')
                handles.append(adm)
                fcntl.flock(adm, fcntl.LOCK_SH | fcntl.LOCK_NB)
                state = read_state(root)
                frozen_gen = req.get('frozen_generation')
                if frozen_gen is None:
                    admitted = state['mode'] == 'open'
                else:
                    admitted = state['mode'] == 'draining' and state['generation'] == frozen_gen
                if not admitted:
                    finish(req_id, 'frozen', handles, f"旧入口已冻结或代次不符（drain {state['mode']}/gen{state['generation']}），未新增动作")
                else:
                    finish(req_id, 'admitted', handles, None)
            except BlockingIOError:
                _close_all(handles)
                spawn_block_hold(req_id, req)
            except (OSError, ValueError, json.JSONDecodeError) as error:
                finish(req_id, 'error', handles, f'drain control: {error}')
        else:
            finish(req_id, 'error', [], f'drain control: unknown cmd {cmd}')
    os._exit(0)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument('command', choices=['hold', 'freeze', 'resume', 'status', 'lock', 'serve'])
    parser.add_argument('--root', type=Path, default=DEFAULT_ROOT)
    parser.add_argument('--generation', type=int)
    parser.add_argument('--frozen-generation', type=int)
    parser.add_argument('--control', type=Path)
    parser.add_argument('--control-mode', choices=['sh', 'ex'], default='sh')
    parser.add_argument('--path', type=Path)
    parser.add_argument('--nonblock', action='store_true')
    args = parser.parse_args()
    if args.command == 'serve':
        return serve()
    if args.command == 'lock':
        return hold_file(args.path, args.nonblock)
    root = args.root
    root.mkdir(parents=True, exist_ok=True)
    control = None
    if args.control is not None:
        if args.command != 'hold':
            raise ValueError('--control only applies to hold')
        control = open_lock(args.control)
        fcntl.flock(control, fcntl.LOCK_EX if args.control_mode == 'ex' else fcntl.LOCK_SH)
    with (root / 'admission.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_SH if args.command == 'hold' else fcntl.LOCK_EX)
        state = read_state(root)
        if args.command == 'freeze':
            if state['mode'] == 'open':
                state = {'v': 1, 'mode': 'draining', 'generation': state['generation'] + 1}
                write_state(root, state)
        elif args.command == 'resume':
            if args.generation != state['generation']:
                raise ValueError('generation mismatch; not reopening')
            if state['mode'] == 'draining':
                state = {**state, 'mode': 'open'}
                write_state(root, state)
        elif args.command == 'hold':
            if args.frozen_generation is None:
                admitted = state['mode'] == 'open'
            else:
                admitted = state['mode'] == 'draining' and state['generation'] == args.frozen_generation
            if not admitted:
                print('frozen', flush=True)
                print(f"旧入口已冻结或代次不符（drain {state['mode']}/gen{state['generation']}），未新增动作", file=sys.stderr, flush=True)
                return 75
            print('admitted', flush=True)
            sys.stdin.buffer.read()
            return 0
        print(json.dumps(state), flush=True)
    return 0


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except (OSError, ValueError, json.JSONDecodeError) as error:
        print(f'drain control: {error}', file=sys.stderr)
        raise SystemExit(78)

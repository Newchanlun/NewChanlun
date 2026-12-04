"""#1742/#1911：角色来源、冻结与无 run unit 的恢复，全部离线。"""
from pathlib import Path
from types import SimpleNamespace

import pytest
from conftest import MODELS
from v2env import V2_TASK, V2Env

from pilot1742 import executor, queue
from pilot1742 import run as run_module
from pilot1742.domain import (
    DEEPAGENTS_OUTPUT_PROTOCOL,
    WorkerSelfReport,
    parse_model,
    parse_verdict,
)
from pilot1742.run import PilotRun, RolePlan, plan_roles, read_model_rules


def test_comments_preserve_single_strict_parser():
    commented = '\n'.join(line + ' # 中文注释：说明, 不属于模型' for line in MODELS.splitlines())
    assert plan_roles(commented) == plan_roles(MODELS)
    with pytest.raises(ValueError, match='白名单'):
        plan_roles(commented.replace('gpt-6.1-sol', 'unknown-model'))
    with pytest.raises(ValueError, match='同一家族'):
        plan_roles(MODELS.replace('gpt-6.1-sol', 'claude-opus-5-5'))


@pytest.mark.parametrize('slug', ['gpt-6.2-sol', 'gpt-6.2-astra', 'claude-fable-5-2', 'claude-sonnet-5-5'])
def test_parse_current_model(slug):
    assert parse_model(slug) == slug


def _current_rules(author, reviewer):
    return f"""feature, refactoring: {author} # 作者
judgment and prose: {reviewer} # 独审
hardest tasks: gpt-6.2-astra # 主控
architect runners: gpt-6.2-sol, claude-sonnet-5-5 # 设计
arena cross-judge pool: gpt-6.2-sol, claude-fable-5-2 # 裁判
"""


@pytest.mark.parametrize('reviewer', ['claude-fable-5-2', 'claude-sonnet-5-5'])
def test_current_model_rules_accept_commented_cross_family_roles(reviewer):
    assert plan_roles(_current_rules('gpt-6.2-sol', reviewer)) == RolePlan(
        'gpt-6.2-sol', reviewer, 'gpt-6.2-astra', ('gpt-6.2-sol', 'claude-sonnet-5-5'), 'claude-fable-5-2',
    )


@pytest.mark.parametrize('author', ['gpt-6.2-sol', 'claude-opus-5-5', 'kimi-k3.1-pro'])
def test_grok_cross_family_roles_and_six_key_receipt(env, author):
    grok = 'grok-4.7'
    rules = f"""feature, refactoring: {author}
judgment and prose: {grok}
hardest tasks: {author}
architect runners: {author}, {grok}
arena cross-judge pool: {author}, {grok}
"""
    assert plan_roles(rules) == RolePlan(author, grok, author, (author, grok), grok)
    run = env.create(models=rules)
    try:
        env.control({'author': {'write': {'demo/a.py': 'x = 1\n'}}, 'review': {'summary': 'VERDICT: PASS'}})
        run.run_worker('author', '实现')
        run.commit_candidate()
        review = run.run_worker('review', '独审')
        assert review.model == grok and review.output_protocol == DEEPAGENTS_OUTPUT_PROTOCOL
        assert review.self_report == WorkerSelfReport('medium', ('仅夹具验证',))
        assert parse_verdict(review, author).kind == 'PASS'
        assert parse_verdict(review, grok).kind == 'VERIFIER_BLOCKED'
    finally:
        run.release()


@pytest.mark.parametrize(('author', 'reviewer'), [
    ('gpt-6.2-sol', 'gpt-6.2-astra'),
    ('claude-fable-5-2', 'claude-opus-5-5'),
])
def test_current_model_rules_reject_same_family_review(author, reviewer):
    with pytest.raises(ValueError, match='作者与独审是同一家族'):
        plan_roles(_current_rules(author, reviewer))


def test_default_and_explicit_source(tmp_path, monkeypatch):
    default = tmp_path / 'global.md'
    default.write_text(MODELS)
    monkeypatch.setattr(run_module, 'PSTACK_MODELS', default)
    assert read_model_rules() == MODELS
    project = tmp_path / 'project.md'
    project.write_text(MODELS + '# project\n')
    assert read_model_rules(project) == project.read_text()
    with pytest.raises(FileNotFoundError):
        read_model_rules(tmp_path / 'missing.md')
    with pytest.raises(IsADirectoryError):
        read_model_rules(tmp_path)
    project.write_bytes(b'\xff')
    with pytest.raises(UnicodeDecodeError):
        read_model_rules(project)


@pytest.mark.parametrize('models', [MODELS, (Path(__file__).resolve().parents[1] / 'pstack-models.md').read_text()])
def test_missing_or_invalid_source_leaves_same_unit_recoverable(tmp_path, models):
    v2 = V2Env(tmp_path)
    unit = v2.register()
    source = tmp_path / 'project.md'
    before = (v2.home / 'units' / f'{unit.run_id}.json').read_bytes()

    def start():
        return executor.open_v2_run(v2.home, unit, V2_TASK, v2.executor(unit),
                                    model_rules=source, source_repo=v2.source)

    with pytest.raises(FileNotFoundError):
        start()
    source.write_text('feature, refactoring: unknown\n')
    with pytest.raises(ValueError):
        start()
    assert not (PilotRun.run_dir(v2.home, unit.run_id) / 'run.json').exists()
    assert not (v2.claims_root / f'{unit.ticket}.json').exists()
    source.write_text(models)
    pilot = start()
    frozen = (pilot.dir / 'run.json').read_bytes()
    assert pilot.spec.model_rules_text == models
    pilot.release()
    source.unlink()
    resumed = start()
    assert (resumed.dir / 'run.json').read_bytes() == frozen
    assert (v2.home / 'units' / f'{unit.run_id}.json').read_bytes() == before
    resumed.release()


@pytest.mark.parametrize('explicit', [False, True])
def test_serve_forwards_source_without_changing_environment(tmp_path, monkeypatch, explicit):
    source = tmp_path / 'project.md'
    args = SimpleNamespace(state_root=tmp_path, drain_root=tmp_path, workers_log=tmp_path / 'workers',
                           private_key=tmp_path / 'unused', model_rules=source if explicit else None,
                           review_sweep=False, once=True)
    commands = []
    class Intake:
        def __init__(self, *args):
            pass

        def once(self, child):
            return child(SimpleNamespace(run_id='t1911-1'))

    monkeypatch.setattr(queue, 'QueueIntake', Intake)
    monkeypatch.setattr(executor, 'RepoGateway', lambda client: client)
    monkeypatch.setattr(executor, '_client', lambda _: SimpleNamespace(close=lambda: None))
    monkeypatch.setattr(executor.subprocess, 'run',
                        lambda command, **kw: commands.append((command, kw)) or SimpleNamespace(returncode=0))
    monkeypatch.setenv('DOCKER_CONTEXT', 'fixture-context')
    assert executor._serve(args, None, SimpleNamespace(load=lambda: None), tmp_path) == 0
    command, kwargs = commands[0]
    assert ('--model-rules' in command) == explicit
    if explicit:
        assert command[-2:] == ['--model-rules', str(source.resolve())]
    assert kwargs == {'check': False}  # 子进程继承环境，包括 DOCKER_CONTEXT


@pytest.mark.parametrize('slug', ['kimi-k3.1-pro-extra', 'kimi-*', 'fable', 'claude-sonnet-4-6'])
def test_narrow_admission_rejects_other_new_models(slug):
    with pytest.raises(ValueError, match='白名单'):
        parse_model(slug)


def test_plan_roles_rejects_external_review_only_model_and_skips_it_in_judge_pool():
    with pytest.raises(ValueError, match='仅限正式独审入口使用'):
        plan_roles(MODELS.replace('gpt-6.1-sol', 'gemini-4-neon-xhigh', 1))
    plan = plan_roles(MODELS.replace('arena cross-judge pool: ', 'arena cross-judge pool: gemini-4-neon-xhigh, '))
    assert plan.judge != 'gemini-4-neon-xhigh'


def test_boat_build_rejects_tampered_intent_with_external_review_only_or_mismatched_model(tmp_path):
    import json
    from dataclasses import replace
    from types import SimpleNamespace

    from conftest import git

    from pilot1742.boat_execution import (
        BoatConfig,
        BoatExecution,
        BoatRun,
        ExecutionUnknown,
    )
    from pilot1742.domain import WorkerKey

    v2 = V2Env(tmp_path)
    # 写一份最小化 runtime 所需文件进 repo 并提交
    for rel in (
        'package.json', 'package-lock.json', '.sandcastle/boat-worker.mts', '.sandcastle/codex-child.ts',
        '.sandcastle/docker-isolation.mts', '.sandcastle/acceptance-dir.mts', '.sandcastle/git-environment.ts',
        '.sandcastle/main-model.mts', '.sandcastle/deepagents-pilot/pilot1742/boat_remote.py',
    ):
        p = v2.source / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text('{}')
    git(v2.source, 'add', '.')
    git(v2.source, 'commit', '-qm', 'boat runtime fixture')
    runtime_head = git(v2.source, 'rev-parse', 'HEAD')
    v2.base = runtime_head
    git(v2.source, 'push', '-q', str(v2.bare), 'main')

    unit = v2.register()
    run = v2.run(unit)
    key = WorkerKey(run.spec.run_id, 'review', runtime_head)
    (run.dir / 'intents').mkdir(parents=True, exist_ok=True)
    prompt_file = run.dir / 'p.md'
    prompt_file.write_text('review')
    config = BoatConfig(
        endpoint='https://fixture.invalid/v1', image='sha256:' + 'a' * 64,
        base_sandbox='bx_base1', key_source_sandbox='bx_key1', key_source_path='/k',
        pstack_source=str(tmp_path / 'pstack'), model_rules='rules.md', ttl=1200, max_standard_seconds=100,
    )
    (tmp_path / 'pstack').mkdir()
    run.spec = replace(run.spec, execution=BoatRun(config, runtime_head))
    exec_obj = BoatExecution(run, cli=SimpleNamespace())
    binding = SimpleNamespace(
        package_id='pkg-1', remote_root='/workspace/pkg-1',
        identity={'run_id': run.spec.run_id, 'target_head': runtime_head},
    )
    for bad_model, match in [('gemini-4-neon-xhigh', '仅限正式独审入口使用'), ('gpt-6.1-sol', '冻结角色模型')]:
        (run.dir / 'intents' / f'{key.name}.json').write_text(json.dumps({
            'model': bad_model, 'mode': 'review', 'prompt_file': str(prompt_file),
        }))
        with pytest.raises(ExecutionUnknown, match=match):
            exec_obj._build(key, binding)

    cached_pkg = run.dir / 'boat/packages' / binding.package_id
    cached_pkg.mkdir(parents=True, exist_ok=True)
    (cached_pkg / '.complete.json').write_text(json.dumps(binding.identity))
    with pytest.raises(ExecutionUnknown, match='缺少 request.json'):
        exec_obj._build(key, binding)
    (cached_pkg / 'request.json').write_text('null')
    with pytest.raises(ExecutionUnknown, match='格式无效'):
        exec_obj._build(key, binding)
    (cached_pkg / 'request.json').write_text(json.dumps({
        'identity': binding.identity, 'package_id': binding.package_id, 'model': 'gemini-4-neon-xhigh',
    }))
    with pytest.raises(ExecutionUnknown, match='仅限正式独审入口使用'):
        exec_obj._build(key, binding)
    (cached_pkg / 'request.json').write_text(json.dumps({
        'identity': binding.identity, 'package_id': binding.package_id, 'model': 'gpt-6.1-sol',
    }))
    with pytest.raises(ExecutionUnknown, match='冻结角色模型'):
        exec_obj._build(key, binding)


def test_boat_prepared_resume_and_submitting_relaunch_enforce_frozen_role_model(env, monkeypatch):
    """prepared 恢复派工与 submitting 未认领重提都不得绕过冻结角色模型校验，并在发放模型凭据前拦下。"""
    import json
    from dataclasses import replace

    from test_boat import FakeBoat, history_engine, prepared_engine, stamp

    from pilot1742.boat_execution import ExecutionUnknown

    cli = FakeBoat(info={'state': 'running', 'archiveAfter': stamp(1700)})
    run, engine, key, provisioned = prepared_engine(env, monkeypatch, cli, 'prepared', 'bx_abc')
    try:
        binding = engine.load(key)
        req_path = run.dir / 'boat/packages' / binding.package_id / 'request.json'
        req = json.loads(req_path.read_text())
        req['model'] = 'claude-opus-5-5'  # 白名单内但与冻结 author 模型不符
        req_path.write_text(json.dumps(req))
        with pytest.raises(ExecutionUnknown, match='冻结角色模型'):
            engine.submit(key)
        assert provisioned == [] and cli.calls == []
    finally:
        run.release()

    run2, engine2, key2, binding2, launches = history_engine(env, 'submitting', [])
    try:
        req_path2 = run2.dir / 'boat/packages' / binding2.package_id / 'request.json'
        req2 = json.loads(req_path2.read_text())
        req2['model'] = 'claude-opus-5-5'
        req_path2.write_text(json.dumps(req2))
        engine2._store(key2, replace(binding2, submission='submitting'))
        fact = engine2.observe(key2)
        assert launches == []
        assert getattr(fact, 'reason', '') and '冻结角色模型' in fact.reason
    finally:
        run2.release()


def test_boat_remote_request_digest_mismatch_blocks_key_provision_and_remote_launch(env, monkeypatch, tmp_path):
    """远端 request.json 摘要与本地已核验封包不符时，控制端在发放凭据前拒绝；boat_remote.run 也拒绝启动并擦除凭据。"""
    import json
    import time

    from test_boat import FakeBoat, prepared_engine, stamp

    from pilot1742 import boat_remote
    from pilot1742.boat_execution import ExecutionUnknown

    cli = FakeBoat(info={'state': 'running', 'archiveAfter': stamp(1700)})
    run, engine, key, provisioned = prepared_engine(env, monkeypatch, cli, 'prepared', 'bx_abc')
    try:
        cli.handlers['exec'] = lambda command: {'request_sha256': '0' * 64}
        with pytest.raises(ExecutionUnknown, match='远端 request.json 摘要'):
            engine.submit(key)
        assert provisioned == []
    finally:
        run.release()

    root = tmp_path / 'pkg'
    root.mkdir()
    (tmp_path / 'private').mkdir()
    key_file = tmp_path / 'private/model-key'
    key_file.write_text('fixture-only')
    req_data = {'root': str(root), 'identity': {'run_id': 'r1'}, 'package_id': 'p1', 'image': 'sha256:' + 'a' * 64}
    req_path = root / 'request.json'
    req_path.write_text(json.dumps(req_data))
    monkeypatch.setattr(boat_remote, 'process_start', lambda pid: '1')
    monkeypatch.setattr(boat_remote, 'stage', lambda *a, **k: pytest.fail('摘要不符时不得进入远端准备或启动工蜂'))
    res = boat_remote.run(req_data, req_path, time.time() + 60, expected_request_sha='f' * 64)
    assert res['state'] == 'receipt'
    assert not key_file.exists()
    receipt = json.loads((root / 'claim/receipt.json').read_text())
    assert '摘要与派工绑定不符' in receipt['reason']


def test_v1_cli_source_and_existing_run_ignore_new_source(env, tmp_path, monkeypatch):
    from pilot1742 import cli

    task = tmp_path / 'task.md'
    task.write_text('---\ntitle: fixture\nallowed_prefixes: [demo/]\n---\nfixture\n')
    source = tmp_path / 'project.md'
    source.write_text(MODELS + '# 显式项目来源\n')
    monkeypatch.setattr(cli, 'SOURCE_REPO', env.source)
    monkeypatch.setattr(PilotRun, 'ensure_checkouts', lambda self: None)
    seen = []

    def drive(run, **kwargs):
        seen.append(run.spec)
        run.release()
        return 0

    monkeypatch.setattr(cli, 'drive', drive)
    args = ['run', '--run-id', 'project', '--home', str(env.home), '--model-rules', str(source)]
    assert cli.main(args + ['--task', str(task)]) == 0
    assert seen[0].model_rules_text == source.read_text()
    source.unlink()
    assert cli.main(args) == 0
    assert seen[0] == seen[1]


def test_local_rules_view_is_frozen_and_does_not_write_run(env, monkeypatch, tmp_path):
    from pilot1742 import agent

    run = env.create()
    source = tmp_path / 'global.md'
    source.write_text('不得使用的新全局表\n')
    monkeypatch.setattr(agent, 'PSTACK_MODELS', source)
    monkeypatch.setattr(agent, 'create_deep_agent', lambda **kwargs: kwargs)
    before = {str(p): p.read_bytes() for p in run.dir.rglob('*') if p.is_file()}
    built = agent.build_agent(run, None, model=object())
    source.unlink()
    result = built['backend'].read(str(source.parent / 'pstack-models.md'))
    assert result.error is None
    assert result.file_data['content'] == run.spec.model_rules_text
    assert {str(p): p.read_bytes() for p in run.dir.rglob('*') if p.is_file()} == before

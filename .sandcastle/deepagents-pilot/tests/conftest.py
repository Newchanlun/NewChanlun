import atexit
import json
import os
import shutil
import subprocess
import sys
import tempfile
import threading
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from pilot1742.domain import parse_run_id, parse_sha  # noqa: E402
from pilot1742.run import PilotRun, TaskSpec  # noqa: E402

FAKE = [sys.executable, str(Path(__file__).with_name("fake_codex_child.py"))]
MODELS = ("feature, refactoring: gpt-6.1-sol\njudgment and prose: claude-opus-5-5\nhardest tasks: claude-opus-5-5\n"
          "architect runners: claude-opus-5-5, gpt-6.1-sol\narena cross-judge pool: claude-opus-5-5, gpt-6.1-sol\n")
TASK = TaskSpec("测试任务", "在 demo/ 下实现函数。", ("demo/",), False)
DESIGN_TASK = TaskSpec("测试任务", "在 demo/ 下实现函数。", ("demo/",), True)


def git(root, *args):
    return subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True, text=True).stdout.strip()


_SOURCE_TEMPLATE_LOCK = threading.Lock()
_SOURCE_TEMPLATE: tuple[Path, str] | None = None


def _source_template() -> tuple[Path, str]:
    global _SOURCE_TEMPLATE
    with _SOURCE_TEMPLATE_LOCK:
        if _SOURCE_TEMPLATE is None:
            root = Path(tempfile.mkdtemp(prefix="pilot1742-env-template-"))
            atexit.register(shutil.rmtree, root, True)
            source = root / "source"
            source.mkdir()
            git(source, "init", "-q", "-b", "main")
            git(source, "config", "user.name", "Fixture")
            git(source, "config", "user.email", "fixture@example.invalid")
            (source / "README").write_text("x\n")
            (source / ".gitignore").write_text("__pycache__/\n")
            git(source, "add", ".")
            git(source, "commit", "-qm", "base")
            _SOURCE_TEMPLATE = (source, parse_sha(git(source, "rev-parse", "HEAD")))
        return _SOURCE_TEMPLATE


class Env:
    def __init__(self, tmp: Path):
        self.home = tmp / "home"
        self.source = tmp / "source"
        template, self.base = _source_template()
        shutil.copytree(template, self.source)
        self.home.mkdir()
        self.control({})

    def control(self, data: dict) -> None:
        (self.home / "fake-control.json").write_text(json.dumps(data))

    def claims(self) -> list[str]:
        path = self.home / "fake-claims.log"
        return path.read_text().split() if path.exists() else []

    def create(self, run_id="r1", models=MODELS, task=TASK, **kw) -> PilotRun:
        return PilotRun.create(self.home, parse_run_id(run_id), task, self.base, models, launcher=FAKE,
                               source_repo=self.source, **kw)

    def reopen(self, run_id="r1") -> PilotRun:
        run = PilotRun.open(self.home, parse_run_id(run_id), launcher=FAKE, source_repo=self.source)
        run.acquire()
        return run

    def driver(self, action: str, crash: str = "", run_id="r1") -> subprocess.Popen:
        return subprocess.Popen([sys.executable, str(Path(__file__).with_name("driver.py")), str(self.home), run_id,
                                 action, crash, str(self.source)])


@pytest.fixture
def env(tmp_path):
    return Env(tmp_path)

@pytest.fixture
def legacy_boat_runtime(env):
    """给不执行 TS 的 Boat fake 一个已提交的旧四键 runtime。"""
    runtime = env.source / ".sandcastle/codex-child.ts"
    runtime.parent.mkdir(parents=True, exist_ok=True)
    runtime.write_text('export const OUTPUT_SCHEMA = {required: ["status", "summary", "findings", "validation"]};\n')
    git(env.source, "add", ".sandcastle/codex-child.ts")
    git(env.source, "commit", "-qm", "legacy Boat runtime fixture")
    env.base = parse_sha(git(env.source, "rev-parse", "HEAD"))
    return env


@pytest.fixture(autouse=True)
def no_real_docker(monkeypatch):
    """#1986：外部独审的孤儿卷 reaper 会调 docker；测试一律走空替身，不碰本机真实的卷和容器。"""
    from pilot1742 import external_review
    monkeypatch.setattr(external_review, "docker_cli",
                        lambda args: subprocess.CompletedProcess(["docker", *args], 0, "", ""))


@pytest.fixture(autouse=True)
def no_operator_credential(monkeypatch):
    """测试从不读取操作员的 CLIProxy 凭据（本机 launchctl 里是真值，CI 上没有 launchctl）。
    需要构造生产模型时拿到占位值；真去调用模型会失败。"""
    from pydantic import SecretStr

    from pilot1742 import agent

    monkeypatch.setattr(agent, "managed_cliproxy_key", lambda: SecretStr("pytest"))


@pytest.fixture(autouse=True)
def isolated_skill_source(tmp_path, monkeypatch):
    """这里只验证技能文件加载机制，真实上游内容由 real4 集成记录验收。"""
    from pilot1742 import agent

    root = tmp_path / "skills"
    skill = root / "poteto-mode" / "SKILL.md"
    skill.parent.mkdir(parents=True)
    skill.write_text("---\nname: pstack-upstream-poteto-mode\ndescription: CI fixture\n---\n# Poteto mode\n")
    monkeypatch.setattr(agent, "SKILLS_ROOT", str(root) + "/")
    monkeypatch.setattr(agent, "POTETO_MODE", str(skill))


@pytest.fixture(autouse=True)
def dispatch_space_not_under_test(monkeypatch):
    """派工磁盘门的阈值是生产卷的事实，测试临时目录所在卷与它无关；门本身由专门用例压低剩余空间来测。"""
    from pilot1742 import run

    monkeypatch.setattr(run, "DISPATCH_FREE_BYTES", 0)


@pytest.fixture(autouse=True)
def local_execution_fixture(monkeypatch):
    from pilot1742 import run
    from pilot1742.boat_execution import HistoricalLocal

    monkeypatch.setattr(run, "new_execution", lambda **kwargs: HistoricalLocal())


@pytest.fixture
def wayfinder_engine_path():
    return Path(os.environ.get("WAYFINDER_ENGINE_PATH", str(
        Path(__file__).resolve().parents[3] / "scripts/wayfinder_engine.mts"))).resolve()


@pytest.fixture(autouse=True)
def isolated_review_identity(tmp_path, monkeypatch):
    """HOST 上可能已有真实的审查 App 身份文件；测试一律从不存在的路径起步（即缺省执行器身份）。"""
    from pilot1742 import external_review

    monkeypatch.setattr(external_review, "IDENTITY_CONFIG", tmp_path / "absent-app-identity.json")

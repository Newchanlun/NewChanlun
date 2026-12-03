#!/usr/bin/env python3
"""下载固定公开源、应用补丁，在指定 Docker context 离线验证并导出 Linux 产物。"""
import argparse
import csv
import hashlib
import io
import shutil
import subprocess
import tarfile
import tempfile
import urllib.request
from pathlib import Path

SOURCE_URL = "https://codeload.github.com/router-for-me/CLIProxyAPI/tar.gz/6db7d4b839d86c5b24e17bbe73bcd4db18ef1b1a"
ASSETS = Path(__file__).resolve().parent


def _docker_output_spec(output: Path) -> str:
    raw = str(output)
    if any(ch in raw for ch in ("\n", "\r", "\x00")):
        raise ValueError("output 路径不能包含换行或空字符")
    buf = io.StringIO()
    csv.writer(buf, lineterminator="").writerow(["type=local", f"dest={raw}"])
    return buf.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--docker-context", required=True)
    parser.add_argument("--output", required=True, type=Path, help="新的产物目录；不得覆盖已有目录")
    args = parser.parse_args()
    output = args.output.resolve()
    if output.exists():
        parser.error("output 必须是新目录")
    try:
        output_spec = _docker_output_spec(output)
    except ValueError as error:
        parser.error(str(error))
    with tempfile.TemporaryDirectory(prefix="cliproxy-preflight-build-") as temp:
        root = Path(temp)
        source = root / "source"
        archive = root / "source.tar.gz"
        with urllib.request.urlopen(SOURCE_URL, timeout=60) as response:
            with archive.open("wb") as destination:
                shutil.copyfileobj(response, destination)
        with tarfile.open(archive) as bundle:
            bundle.extractall(root, filter="data")
        (root / f"CLIProxyAPI-{SOURCE_URL.rsplit('/', 1)[1]}").rename(source)
        patch_bytes = (ASSETS / "preflight-v1.patch").read_bytes()
        patch_sha = hashlib.sha256(patch_bytes).hexdigest()[:12]
        subprocess.run(["patch", "--batch", "--forward", "-p1"], cwd=source, input=patch_bytes, check=True)
        subprocess.run(["docker", "--context", args.docker_context, "build", "--target", "artifacts",
                        "--build-arg", f"PATCH_REV=preflight-v2-{patch_sha}",
                        "-f", str(ASSETS / "Dockerfile"), "--output", output_spec, str(source)], check=True)


if __name__ == "__main__":
    main()

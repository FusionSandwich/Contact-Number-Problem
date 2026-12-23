"""Show detailed output from the authenticated baseline checks in a scratch copy.

Run from the repository root with Python 3.11+ and enabled assertions.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Enable assertions")
source = Path("certificates/certificate")
manifest = (source / "manifest.json").read_bytes()
if hashlib.sha256(manifest).hexdigest() != "aeab41d35594e378223bc77fa4304ff2e78285e4273b38ab66faf816e8623e61":
    raise RuntimeError("Unexpected manifest")
data = json.loads(manifest)


def check_sources(root):
    for name, expected in data["sha256"].items():
        if hashlib.sha256((root/name).read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"Source mismatch in {name}")


with TemporaryDirectory() as tmp:
    root = shutil.copytree(source, Path(tmp) / "certificate")
    check_sources(root)
    for label, spec in data["checks"].items():
        print("##", label, spec["source"], flush=True)
        p = subprocess.run(
            [sys.executable, *spec["argv"]], cwd=root / spec["cwd"],
            capture_output=True, text=True, encoding="utf-8",
            env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1",
                     PYTHONOPTIMIZE="0"))
        if p.returncode != spec["code"] or spec["required_output"] not in p.stdout+p.stderr:
            raise RuntimeError(f"Unexpected status or output for {label}, exit {p.returncode}")
        for stream in [p.stdout, p.stderr]:
            print(stream.replace(str(root.resolve()), 'certificates/certificate'), end="")
        print("expected exit", p.returncode, flush=True)
    check_sources(root)

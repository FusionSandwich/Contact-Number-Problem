"""Validate the frozen supplementary sources and replay the finite checks."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent


def main():
    if not __debug__:
        raise RuntimeError("The replay requires enabled assertions")
    manifest = ROOT / "manifest.json"
    manifest_bytes = manifest.read_bytes()
    receipt = json.loads(manifest_bytes)
    for name, expected in receipt["sha256"].items():
        source = ROOT / name
        if hashlib.sha256(source.read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"Source hash mismatch: {name}")

    for name, check in receipt["checks"].items():
        command = [sys.executable, *check["argv"]]
        process = subprocess.run(command, cwd=ROOT / check["cwd"], text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if process.returncode != check["code"] or check["required_output"] not in (
            process.stdout + process.stderr
        ):
            raise RuntimeError(
                f"Check failed: {name} (exit {process.returncode})\n"
                f"{process.stdout}{process.stderr}"
            )
        print(f"PASS: {name}", flush=True)

    subprocess.run([sys.executable, "-B", str(ROOT / "verify_manuscript_gates.py"), str(ROOT)],
                   check=True)
    for name, expected in receipt["sha256"].items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"Replay changed frozen source: {name}")
    if manifest.read_bytes() != manifest_bytes:
        raise RuntimeError("Replay manifest changed")
    print(f"PASS: {len(receipt['sha256'])} source hashes match before and after replay")
    print(f"PASS: manifest SHA-256 {hashlib.sha256(manifest_bytes).hexdigest()}")


if __name__ == "__main__":
    main()

"""Validate the frozen file set before replay."""
import hashlib
from pathlib import Path

root = Path(__file__).resolve().parent
lines = (root/"SHA256SUMS").read_text(encoding="ascii").splitlines()
expected = {}
for line in lines:
    digest, path = line.split("  ",1)
    if path in expected:
        raise ValueError("duplicate entry")
    expected[path] = digest
actual = {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
          for p in root.rglob("*") if p.is_file() and p != root/"SHA256SUMS"
          and not {".lake","__pycache__"}.intersection(p.relative_to(root).parts)}
if actual != expected:
    raise ValueError("file set or SHA-256 mismatch")
print("PASS",len(actual),"files")

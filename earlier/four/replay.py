"""Recompute LC I–V in fresh interpreters. No dependence on Python assertions."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent / "verifier"
for flags in ([], ["-O"]):
    for source, log in zip(("check", "refine", "profile3", "linked4", "linked5"),
                           ("replay", "refined", "profile3", "linked4", "linked5")):
        chunks = []
        for args in ([[]] if source == "check" else [["D"], ["C"]]):
            result = subprocess.run([sys.executable, "-B", *flags, source+".py", *args],
                                    cwd=root, capture_output=True, text=True, check=True)
            if result.stderr:
                raise RuntimeError(result.stderr)
            chunks.append(result.stdout.rstrip("\n"))
        expected = (root/(log+".txt")).read_text(encoding="utf8")
        def lines(s):
            return [x for x in s.splitlines() if x]
        if lines("\n".join(chunks)) != lines(expected):
            raise RuntimeError("transcript mismatch: "+source)
        print("PASS", flags or "normal", source, " ".join(a[0] for a in [["D"], ["C"]]) if source != "check" else "base", flush=True)

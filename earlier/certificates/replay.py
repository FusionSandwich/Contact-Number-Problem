"""Run the baseline and every included exact Paper B certificate."""

from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
certificate = root / "certificate"
subprocess.run([sys.executable, "-B", str(certificate / "replay.py")],
               cwd=certificate, check=True)
for revision, script in (
    ("paper_b_cross_dimensional_improvement_20261202", "verify_improvement.py"),
    ("paper_b_pr_transfer_20261202", "verify_transfer.py"),
    ("paper_b_405_unrestricted_20261202", "verify_405.py"),
    ("paper_b_406_uniform_20261202", "verify_406.py"),
    ("paper_b_flux_smoothing_20261202", "verify_flux.py"),
):
    print(f"Replaying {revision}", flush=True)
    subprocess.run([sys.executable, "-B", str(root / "supplement" / revision / script),
                    str(certificate)], cwd=root, check=True)

#!/usr/bin/env python3
"""Run all 4 independent zero-dependency verifiers for Barry-Rueppel 11/11."""
import pathlib, subprocess, sys
root = pathlib.Path(__file__).resolve().parent
parts = [
    "barry-rueppel-hankel",
    "barry-rueppel-exact-hankel",
    "barry-rueppel-runs-hankel",
    "barry-rueppel-final-trio",
]
for p in parts:
    res = subprocess.run([sys.executable, str(root / p / "verify.py")], cwd=str(root / p), capture_output=True, text=True)
    print(f"[{p}] rc={res.returncode}")
    if res.returncode != 0:
        print(res.stdout[-500:], res.stderr[-500:])
        sys.exit(res.returncode)
print("ALL 4/4 BARRY-RUEPPEL VERIFIERS PASSED (11/11 CONJECTURES).")

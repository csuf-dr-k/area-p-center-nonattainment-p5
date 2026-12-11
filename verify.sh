#!/usr/bin/env bash

set -euo pipefail

cd "$(dirname "$0")"

export LC_ALL=C

mkdir -p verification-run

echo "=== SOURCE INTEGRITY ==="
sha256sum -c SHA256SUMS

echo
echo "=== LEAN VERSION ==="
lean --version

echo
echo "=== PINNED DEPENDENCIES ==="
lake exe cache get

echo
echo "=== CHECK DEPENDENCY INTEGRITY ==="
sha256sum -c SHA256SUMS

python3 - <<'PY'
import json
import subprocess
from pathlib import Path

manifest = json.loads(
    Path("lake-manifest.json").read_text()
)

for package in manifest["packages"]:
    name = package["name"]
    expected = package["rev"]
    directory = Path(".lake/packages") / name

    actual = subprocess.check_output(
        ["git", "-C", str(directory), "rev-parse", "HEAD"],
        text=True,
    ).strip()

    if actual != expected:
        raise SystemExit(
            f"FAIL: {name}: {actual} != {expected}"
        )

    print(f"PASS: {name} {actual}")
PY

echo
echo "=== ROOT CERTIFICATE ==="

lake env lean P5RootCertificate.lean \
    2>&1 | tee verification-run/root-certificate.log

echo
echo "=== BUILD ROOT MODULE ==="

lake build P5RootCertificate \
    2>&1 | tee verification-run/root-build.log

echo
echo "=== MAIN NONATTAINMENT PROOF ==="

lake env lean PcenterP5.lean \
    2>&1 | tee verification-run/final-proof.log

echo
echo "=== STRICT AXIOM AUDIT ==="

python3 audit_axioms.py \
    verification-run/root-certificate.log \
    verification-run/final-proof.log \
    | tee verification-run/axiom-audit.txt

echo
echo "=== FINAL SOURCE INTEGRITY ==="

sha256sum -c SHA256SUMS

echo
echo "PASS: COMPLETE P5 VERIFICATION"

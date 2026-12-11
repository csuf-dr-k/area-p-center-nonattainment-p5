#!/usr/bin/env python3

from pathlib import Path
import re
import sys

STANDARD = {
    "propext",
    "Classical.choice",
    "Quot.sound",
}

EXTERNAL = (
    "PcenterP5."
    "heppes_melissen_1997_five_circle_lower_bound"
)

ALIASES = {
    "heppes_melissen_1997_five_circle_lower_bound":
        EXTERNAL
}

EXPECTED = {
    "P5RootCertificate.derivative_expression_negative": False,
    "P5RootCertificate.polynomial_strict_decrease": False,
    "P5RootCertificate.smallest_positive_root": False,
    "PcenterP5.p5_certified_root_is_smallest": False,
    "PcenterP5.p5_exact_smallest_root_parameters_exist": False,
    "PcenterP5.p5_finite_cover_below_certified_radius": False,
    "PcenterP5.p5_nonattainment_of_published_lower_bound": False,
    "PcenterP5.p5_nonattainment_exact_radius_with_published_optimality": True,
    "PcenterP5.p5_no_finite_set_attains_area_radius_with_published_result": True,
}

def require(condition, message):
    if not condition:
        raise SystemExit(f"FAIL: {message}")

require(len(sys.argv) == 3,
        "Usage: audit_axioms.py ROOT_LOG MAIN_LOG")

logs = [Path(name).read_text() for name in sys.argv[1:]]
text = "\n".join(logs)

require("sorryAx" not in text,
        "Proof admission detected")

require(not re.search(r"(?m)^.*error:", text),
        "Lean compilation error detected")

for name, needs_external in EXPECTED.items():

    matches = re.findall(
        rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]",
        text,
    )

    require(bool(matches), f"Missing axiom audit: {name}")

    required = STANDARD | (
        {EXTERNAL} if needs_external else set()
    )

    for match in matches:
        raw = {
            item.strip()
            for item in match.split(",")
            if item.strip()
        }

        actual = {ALIASES.get(a, a) for a in raw}

        require(
            actual == required,
            f"{name}: unexpected={actual-required}; "
            f"missing={required-actual}",
        )

    print(f"PASS: {name}")

print("PASS: All nine authoritative theorem audits.")
print("PASS: No unexpected axiom dependencies.")
print("PASS: Published lower bound is the sole external input.")

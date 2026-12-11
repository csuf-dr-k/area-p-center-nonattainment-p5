# Exact finite nonattainment of the planar five-center problem

## Authors

Pawel Kalczynski, Zvi Drezner, and Jack Brimberg.

## Mathematical result

Let Q = [0,1]^2, and let R_5(V) denote the optimal
Euclidean five-center covering radius of a demand set V.

For every finite subset V of Q,

    R_5(V) < R_5(Q).

Thus no finite demand set attains the continuous-area
five-center optimum.

The exact area optimum is the smallest positive root of

    P(r) = 65536*r^6 + 8192*r^5 + 256*r^4
           - 10240*r^3 + 352*r^2 - 672*r + 425.

The root lies in the exact rational interval

    [0.326160584003987, 0.326160584003988].

## Historical global optimality result

The global area optimum was established by:

A. Heppes and H. Melissen (1997).
Covering a Rectangle With Equal Circles.
Periodica Mathematica Hungarica, 34, 65-81.

Theorem 5, Section 8, page 72.

DOI: [10.1023/A:1004224507766](https://doi.org/10.1023/A:1004224507766)

[Official Springer publication](https://link.springer.com/article/10.1023/A:1004224507766)

The present development formally verifies the exact algebraic
root identification, reference configuration, continuous-area
coverage, contact-point certificate, and strict improvement
for every finite demand set.

## Scope of formal verification

The sole external mathematical input is the published
global lower bound of Heppes and Melissen (1997).

It is represented by the explicitly declared Lean axiom

    PcenterP5.heppes_melissen_1997_five_circle_lower_bound

The identification of the certified algebraic radius as the
smallest positive root is independently proved in Lean.

The conditional nonattainment theorem is

    PcenterP5.p5_nonattainment_of_published_lower_bound

The authoritative literature-dependent final theorem is

    PcenterP5.p5_nonattainment_exact_radius_with_published_optimality

The equivalent certificate-exclusion theorem is

    PcenterP5.p5_no_finite_set_attains_area_radius_with_published_result

The conditional theorem depends exclusively on the standard
Lean foundational axioms:

- propext
- Classical.choice
- Quot.sound

The final literature-dependent theorems additionally depend
on the explicitly named Heppes-Melissen external axiom.

No proof admissions or compiler-trust dependencies occur
in the audited authoritative theorems.

The repository does not claim an independent formal proof
of the classical global geometric lower bound.

See [EXTERNAL_THEOREM.md](proof/EXTERNAL_THEOREM.md)
for the exact scope and bibliographic identification
of the external theorem.

## Repository contents

- `PcenterP5.lean`: exact geometry and nonattainment proof.
- `P5RootCertificate.lean`: exact smallest-positive-root proof.
- `proof/p5_nonattainment.tex`: supplementary mathematical proof.
- `proof/EXTERNAL_THEOREM.md`: external theorem documentation.
- `lean-toolchain`: pinned Lean version.
- `lakefile.toml`: Lean project configuration.
- `lake-manifest.json`: pinned dependency revisions.
- `verify.sh`: complete verification procedure.
- `audit_axioms.py`: strict theorem dependency audit.
- `SHA256SUMS`: publication source integrity manifest.
- `verification/`: original verification evidence.

## Reproducibility

Required software:

- Git
- Elan
- Python 3
- Bash
- GNU coreutils

Lean version:

    leanprover/lean4:v4.37.0-rc1

Mathlib revision:

    31ce06eaadf4a200c0e1407c5f10953cf606b8f8

All transitive dependency revisions are recorded in
`lake-manifest.json`.

From the repository root, run:

    bash verify.sh

The script checks source integrity, obtains the pinned
Mathlib dependencies, builds the root certificate,
checks the complete nonattainment proof, and audits
the authoritative theorem dependencies.

No proprietary solver, numerical optimization package,
AI service, or private research infrastructure is required.

The original verification on x86-64 Ubuntu required
approximately 13 seconds for the root certificate and
36 seconds for the main proof, excluding dependency setup.

Peak resident memory was approximately 6.3 GiB.
Dependency installation and initial cache preparation
require additional time and disk space.

A successful run ends with

    PASS: COMPLETE P5 VERIFICATION

Fresh verification logs are written to `verification-run/`.

The published Heppes-Melissen theorem is a literature
dependency and is not independently reproved by this script.

## Publication authors, citation and licensing

Pawel Kalczynski and Zvi Drezner — College of Business and Economics,
California State University-Fullerton, Fullerton, CA 92834, USA;
Jack Brimberg — Dept. of Mathematics & Computer Science,
Royal Military College of Canada, Kingston, ON, Canada.

Please use [CITATION.cff](CITATION.cff) to cite this repository.
Original software and formal proof sources are licensed under
[Apache-2.0](LICENSE); original mathematical documentation under
[CC BY 4.0](LICENSE-DOCS), subject to the scope and third-party exclusions
in [NOTICE](NOTICE).

The reported clean-room verification of the baseline commit passed; see [PROVENANCE.md](PROVENANCE.md). This is proof reverification, not a claim of complete historical certificate regeneration or independent referee review.

# External mathematical theorem

## Authoritative reference

Aladar Heppes and Hans Melissen (1997).
Covering a Rectangle With Equal Circles.
Periodica Mathematica Hungarica, 34, 65-81.

Theorem 5, Section 8, page 72.

DOI: 10.1023/A:1004224507766

Persistent DOI link:
https://doi.org/10.1023/A:1004224507766

Official publisher:
https://link.springer.com/article/10.1023/A:1004224507766

## Mathematical specialization

Specializing Theorem 5 to a rectangle of aspect ratio 1
identifies the optimal five-circle covering radius of the
unit square as the smallest positive root of

    P(r) = 65536*r^6 + 8192*r^5 + 256*r^4
           - 10240*r^3 + 352*r^2 - 672*r + 425.

## Formal representation

The published lower bound is represented by the explicit
Lean axiom

    PcenterP5.heppes_melissen_1997_five_circle_lower_bound

whose proposition is

    PcenterP5.p5PublishedLowerBound

The axiom states that if r is the smallest positive root
of the sextic, every feasible five-disk covering of the
unit square has radius at least r.

The axiom does not assume:

- Existence of the certified algebraic root.
- Identification of the certified root as the smallest
  positive root.
- Reconstruction of the facility coordinates.
- Continuous-area coverage by the reference configuration.
- Completeness of the contact-point certificate.
- Finite-demand strict improvement.
- Feasibility of the perturbed facilities.
- Finite nonattainment.

All these components are established in Lean.

## Algebraic linkage

The following declarations establish the exact root
identification without the external axiom:

    P5RootCertificate.polynomial_strict_decrease
    P5RootCertificate.smallest_positive_root
    PcenterP5.p5_certified_root_is_smallest
    PcenterP5.p5_exact_smallest_root_parameters_exist

Thus the correspondence with the published radius is
established algebraically, not through numerical agreement.

## Scope of formal verification

The conditional theorem

    PcenterP5.p5_nonattainment_of_published_lower_bound

depends only on Lean's standard foundational axioms.

The final theorem

    PcenterP5.p5_nonattainment_exact_radius_with_published_optimality

additionally depends on the explicitly identified
Heppes-Melissen external axiom.

This repository does not independently formalize the
published global geometric lower-bound proof.

The new nonattainment result is formally verified relative
to that published theorem.

The original publication is cited rather than redistributed
in this repository.

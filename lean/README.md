# Lean proofs: finite identities in the proofs on icosahedral and wreath twists of elliptic symmetric squares

This folder proves in Lean 4, with Lean's mathematical library, the finite group-theoretic and character identities on which the proofs of Sections 8 and 9 of the paper rest (among them (8.1), (8.5), (8.10), (9.4), (9.7) and (8.6) for the finite data), two moment statements of Section 8.9 from the vanishing of prime means, and the Landau step of Section 8.3(c) from right convergence and an analytic germ at one. Every theorem is proved from Lean's standard axioms, with its hypotheses stated in full. Theorem E and the analytic conclusions of Sections 8 and 9 are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 21 distinct declarations across 21 mapped rows (9 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).

# Elliptic Curves Break the Icosahedral Barrier, No Extra Assumptions Needed

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/AJBWN.NDIRD  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25568493  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25349376  
**Hexagon:** https://hexagonmath.org/2612.04534  

## Summary

This is Part III of a series on Chebotarev–Sato–Tate laws for abelian surfaces in towers of number fields. Let K/F be an S₅-extension of a totally real field in which every complex conjugation is a double transposition. For any non-CM elliptic curve over F, the symmetric square twisted by either irreducible five-dimensional representation of S₅ has meromorphic continuation to the whole plane, the completed functional equation with the prescribed local factors, and no zeros or poles on the two closed exterior half-planes in unitary normalization, also after any unitary Hecke twist. No modularity hypothesis on an icosahedral binary and no zero-free hypothesis on a zeta function is needed. For the wreath products A₅ ≀ C₂ and S₅ ≀ C₂ whose complex conjugations are pairs of double transpositions, the corresponding L-products of a tempered non-CM elliptic binary on the ordering field have degrees 36 and 144 and are entire. With additional totally real or CM Galois factors and no binary modularity assumption we obtain meromorphic continuation, the completed equation and units on the exterior half-planes. Part III of a series of four papers.

## Repository Contents

- `paper/icosahedral_wreath_twists_elliptic_symmetric_squares_v3.pdf` — Frozen `v3` manuscript PDF (32 pages).
- `paper/icosahedral_wreath_twists_elliptic_symmetric_squares_v3.tex` — Public LaTeX source for `v3`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v2`](https://github.com/david44hello/paper_icosahedral-wreath-twists-elliptic-symmetric-squares/tree/v2/lean), Apache License 2.0).
- Earlier releases: tags [`v1`](https://github.com/david44hello/paper_icosahedral-wreath-twists-elliptic-symmetric-squares/tree/v1), [`v2`](https://github.com/david44hello/paper_icosahedral-wreath-twists-elliptic-symmetric-squares/tree/v2).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_icosahedral-wreath-twists-elliptic-symmetric-squares/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 18 of 21 checked statements are proved unconditionally (character norm and value tables in Section 8.1, trace and tensor-induction identities 8.1, 8.2, 8.5, 8.6, and 8.10, sextic permutation and Asai-restriction steps in Section 8.1, binary-icosahedral averages and spectrum-gap bounds in Section 8.3, alternating-group generation in Section 8.6, five-cycle and odd-class spans in Section 8.9 and display 8.13, degree-9 and degree-36 character norms and traces in Sections 9.1 and 9.2, exchanging-class conjugacy in Section 9.4, and off-coset identity 9.7), and 3 (the sparse-exception Landau bound of Section 8.3, and the split-class and five-cycle moment deductions of Section 8.9) are proved from unformalized Rankin, Brauer, and Rankin–Selberg prime-mean vanishing and analytic-continuation inputs established in Sections 8.3 and 8.9 of this paper together with trace alternatives, finite norm fibers, and eventually nonempty samples, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Full Theorem E, automorphic L-functions, Langlands–Shahidi theory, class field theory, representation realizations, completed functional equations, and the analytic theorems of Sections 8.1–9.5 are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:35:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

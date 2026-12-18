# Elliptic Curves Break the Icosahedral Barrier, No Extra Assumptions Needed

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 18, 2026; first version `v1`, December 17, 2026)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25388324](https://doi.org/10.5281/zenodo.25388324) · [Zenodo (`v1`): 10.5281/zenodo.25349377](https://doi.org/10.5281/zenodo.25349377) · [latest version: 10.5281/zenodo.25349376](https://doi.org/10.5281/zenodo.25349376)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_icosahedral-wreath-twists-elliptic-symmetric-squares/tree/v2/lean

This repository contains the frozen manuscript ([`paper/icosahedral_wreath_twists_elliptic_symmetric_squares_v2.pdf`](paper/icosahedral_wreath_twists_elliptic_symmetric_squares_v2.pdf), `v2`; `v1` preserved alongside), public LaTeX source ([`paper/icosahedral_wreath_twists_elliptic_symmetric_squares.tex`](paper/icosahedral_wreath_twists_elliptic_symmetric_squares.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Elliptic Curves Break the Icosahedral Barrier, No Extra Assumptions Needed* (Part III of a four-paper series on Chebotarev–Sato–Tate laws for abelian surfaces in number field towers).

## Summary

For an `S₅`-extension `K/F` of a totally real field in which every complex conjugation is a double transposition, and any non-CM elliptic curve over `F`, the symmetric square twisted by either irreducible five-dimensional representation of `S₅` is proved to admit meromorphic continuation to the whole plane, the completed functional equation with the prescribed local factors, and no zeros or poles on the two closed exterior half-planes in unitary normalization (also after any unitary Hecke twist), with no icosahedral binary modularity or zeta zero-free hypothesis needed. For the wreath products `A₅ ≀ C₂` and `S₅ ≀ C₂` whose complex conjugations are pairs of double transpositions, the corresponding `L`-products of a tempered non-CM elliptic binary on the ordering field have degrees `36` and `144` and are proved entire; with additional totally real or CM Galois factors and no binary modularity assumption, meromorphic continuation, the completed functional equation, and units on the exterior half-planes are obtained.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/icosahedral_wreath_twists_elliptic_symmetric_squares_v2.pdf` | Frozen `v2` manuscript PDF (Part III, 32 pages) |
| `paper/icosahedral_wreath_twists_elliptic_symmetric_squares_v1.pdf` | Frozen `v1` manuscript PDF (Part III, 32 pages, preserved) |
| `paper/icosahedral_wreath_twists_elliptic_symmetric_squares.tex` | Public LaTeX source for Part III `v2` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`21` mapped declarations across `18` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`21` mapped declarations across `21` mapped rows of `30` total rows: `18` unconditional + `3` conditional on stated prime-mean limits and analytic inputs, `0` custom axioms, `0` cited axioms; Theorem E and all analytic `L`-function conclusions of Sections 8–9 remain in paper):** Theorem E and the other results on meromorphic continuation, functional equations, and nonvanishing remain outside Lean. Parts of the results are verified in Lean. The finite group-theoretic and character identities used in their proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and checked with `lake comparator` using `nanoda 0.4.32`, including `(8.1)`, `(8.5)`, `(8.10)`, `(9.4)`, `(9.7)`, and `(8.6)` for the finite data without the line twist, together with the degrees and character norms of the wreath traces of degrees `9` and `36`; so are, given the stated limits of prime means and analytic input, the moments of Section 8.9 and the Landau step of Section 8.3(c). See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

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

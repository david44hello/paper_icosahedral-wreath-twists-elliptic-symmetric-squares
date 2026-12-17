# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), the finite group-theoretic and character identities used in the proofs of Sections 8 and 9 of the paper, the moments of Section 8.9 and the Landau step of Section 8.3(c) from their analytic input, and the norm identity (9.7). Theorem E and the analytic conclusions of Sections 8 and 9 (meromorphic continuation, completed functional equations, holomorphy and nonvanishing on half-planes, entire products) are not formalized.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized claim, or what is outside the formalization. The definitions are in [IcoWreath/Defs.lean](IcoWreath/Defs.lean) and the statements in [IcoWreath/Paper/Statements.lean](IcoWreath/Paper/Statements.lean).

## The setting in Lean

- Identities between representations are formalized as identities of trace functions (characters). Characters determine finite-dimensional complex representations of finite groups up to isomorphism; the realization of the tabulated functions as characters of representations is outside this formalization.
- `S5` is the symmetric group on five letters and `A5` its alternating subgroup. The conjugacy class of a permutation g is determined by the pair `sig g` = (number of fixed letters of g, number of fixed letters of g²); this is proved (`sec8_table_values`).
- `chiV` (fixed letters minus one) is the standard four V; `chiW = Sym²V − 1 − V` is the five W. `chiU`, `chiU'` are the two threes of A₅, with values 3, −1, 0, φ, 1 − φ and 3, −1, 0, 1 − φ, φ on the identity, the double transpositions, the three-cycles and the two A₅-classes of five-cycles (φ the golden ratio); they are set to zero off A₅.
- For a subgroup H of index two and s ∉ H, `asaiChar H s χ` is the trace of the positive tensor induction As⁺: χ(g)χ(s⁻¹gs) on H and χ(g²) off H. `ind2Char H s φ` is the induced trace φ(g) + φ(s⁻¹gs) on H and 0 off H; `indChar` is the induced trace from any subgroup of a finite group. `innerG` is the pairing |G|⁻¹ Σ χ(g)ψ(g⁻¹), the scalar product on real-valued characters; `innerOn H` is the same pairing over a subgroup H, normalized by |H|.
- The wreath product `S5 ≀ C₂` is Mathlib's regular wreath product; `exchEl a b` is the exchanging element (a, b)s and `diagEl a b` the element (a, b). `altWr` is A₅ ≀ C₂ = (A₅ × A₅) ⋊ C₂ and `baseP` is P = A₅ × A₅. `chiW9` is the trace of W₉ = As⁺(U) on A₅ ≀ C₂ and `chiW36` the induced trace W₃₆ on S₅ ≀ C₂.
- A statement about primes is made for an arbitrary sequence of finite samples `S n` (in the paper: the good primes of norm at most X_n in a fixed class, X_n → ∞); `sampleMean` is the prime mean and `MeanTendsto` says that the prime means tend to a limit.

## Proved

From Lean's three standard axioms, with no further assumption:

- The class signatures and the values of V, W, U, U′ at the class representatives; the norms of V and W and the scalar products of Sym²V with 1 and with V on S₅, and the orthonormality of 1, U, U′, V, W on A₅ (Section 8.1(a)).
- (8.1): As⁺(U) = As⁺(U′) = V + W; odd permutations exchange U and U′, and x fixes the trace U under conjugation exactly when x is even; U U′ = V + W on A₅ ((8.11), (8.14)).
- Section 8.1(c): S₅ has six Sylow five-subgroups, each with normalizer of order twenty, and its permutation character on them is 1 + εW, with fixed counts 6, 0, 2, 0, 0, 2, 1.
- For any group and subgroup H of index two: As⁺(αβ) = As⁺(α)As⁺(β) (Section 8.1(b)); As⁺(A + B) = As⁺(A) + As⁺(B) + Ind(A ⊗ Bᶜ) (8.5); As⁺ of the restriction of a binary ρ is Sym²ρ + ε det ρ (Section 8.1(c)); Λ² Ind λ = Ind(det λ) + ε As⁺(λ) (8.10).
- (8.6) for the finite data: As⁺((ρ restricted) ⊗ U) = (Sym²ρ + ε det ρ)(V + W) for any binary ρ of a group mapping to S₅ by a homomorphism, with s mapped to an odd permutation.
- Section 8.3(a): the class sizes 1, 15, 20, 12, 12 of A₅; the averages over A₅ of (1 + U)(U − 1)² and (U² − U − 1)² are one; U² − U − 1 = W on A₅.
- Section 8.3(c): for the listed sign and pair-sum patterns, the gaps (a² − a) − (r² − r) lie in {0, 12, 20}, {0, 4}, {0, 2, 6} at the three odd classes, the spurious root a = 1 − r does not occur, and a zero gap forces a = r.
- Section 8.6(a): products of two double transpositions generate A₅.
- Section 8.9: W vanishes on five-cycles, and the indicator of either A₅-class of five-cycles is a linear combination of 1, U, U′, V.
- (8.13) and Section 8.9(d): the odd classes have sizes 10, 30, 20; the class functions orthogonal for these weights to 1 and V are the multiples of (1, −1, 1), the values of W; and 1, V, W span all functions on the odd classes.
- Section 9.1: W₉ has degree nine and character norm one on P and on A₅ ≀ C₂; on A₅, U ⊗ U = 1 + U + W, Sym²U = 1 + W and Λ²U = U.
- Section 9.2(b) and (9.4): A₅ ≀ C₂ has index four in S₅ ≀ C₂; W₃₆ has degree 36 and character norm one; its trace at (a, b)s is U(h) + U′(h) for h = ab even and 0 for h odd.
- Section 9.4(a): in any wreath product J ≀ C₂, ((a, b)s)² = (ab, ba), (a, b)s is conjugate to (ab, 1)s, and (h, 1)s, (h′, 1)s are conjugate exactly when h, h′ are conjugate in J.
- (9.7): for an irreducible complex representation σ of a finite group whose character is nonzero somewhere off a subgroup G₀ of index two, (2/|G|) Σ_{g ∉ G₀} |σ(g)|² = 1 − ⟨σ, εσ⟩ = 1.

From the hypotheses listed under "Taken as given":

- Section 8.9(a): in every split class E p = 0, E p² = 2 and E q = 2 for p = x + y, q = 2 + xy; in either five-cycle class also E(pq) = 0 and E q² = 5.
- Section 8.3(c): the places with a first-power trace discrepancy satisfy Σ q_v^(−β) < ∞ for some 1/2 < β < 1 (Landau's theorem on Dirichlet series with nonnegative coefficients).

## Taken as given

- Section 8.9: the vanishing of the prime means of x, y, x² − 1, y² − 1 and xy in the class, and in a five-cycle class also of (x² − 1)y, x(y² − 1) and (x² − 1)(y² − 1); and that the samples are eventually nonempty. The paper proves these limits from Rankin–Selberg theory of automorphic L-functions, which is outside this formalization.
- Section 8.3(c): the trace alternatives at every good prime power (the candidate trace equals the trace of W, or lies in the listed odd-class lists); norms at least two with finitely many prime powers of each norm; convergence of the logarithmic Dirichlet series for Re z > 1; and its agreement near 1 with a function analytic at 1. The paper obtains the last two from Rankin and Brauer theory, which is outside this formalization.

Each of these is a named hypothesis of the theorems that use it; there are no axioms beyond Lean's standard ones.

## Not formalized

Theorem E and the theorems of Sections 8.1–8.8 and 9.1–9.3 conclude meromorphic continuation, completed functional equations and the absence of zeros and poles on half-planes for automorphic L-functions, from automorphic transfers and the Langlands–Shahidi method; they are not formalized here. Neither are the comparison by auxiliary ramification of Section 8.2, the prime tests of Section 8.9 and of Section 9.4, the ratio criterion of Section 9.5, the identities on the binary icosahedral group in (8.11) and (8.14), or the identification of the polynomials of Section 8.3(a) as squared traces. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists each with its reason.

## Where Lean takes another route

- Section 8.1(c): the Sylow five-subgroups and their fixed points are counted through their generators (the elements of order five), rather than through the affine normalizer and double counting.
- Section 8.6(a): instead of normality and the simplicity of A₅, Lean uses Mathlib's theorem that the double transpositions generate A₅, and writes each double transposition as the product of the other two in its Klein four-group.
- Section 8.3(c): Landau's theorem is proved directly, from the nonnegativity of the coefficients on the tails of finite partial sums.
- (9.7): the inequality ⟨σ, εσ⟩ ≠ 1 is obtained from the integral dimension of the endomorphisms of the restriction to G₀, with no construction of the twist by ε.

## Comparing the statements

[comparator/Challenge.lean](../comparator/Challenge.lean) repeats every statement with its proof replaced by `sorry`; `lake comparator` checks that the proofs in this folder prove exactly these statements using only the permitted axioms.

## How this release was checked

All checks below used the same Lean proof files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md), and no untracked or changed files afterwards.
- `#print axioms` for each of the 21 theorems: only `propext`, `Classical.choice` and `Quot.sound`, as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) prints all 21.
- The Lean kernel replayed the sixteen modules containing declarations. The root module contains imports only.
- The export of the whole library (55,138 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`, the NanoDa bundled with the comparator, and NanoDa 0.4.32. The last two are runs of the same implementation. All seven runs passed.
- `lake comparator` on the 21 theorems, standard and `--paranoid`, each with the NanoDa bundled with the comparator and with NanoDa 0.4.32: all four runs accepted all 21 theorems. The `--paranoid` runs also used the further kernels above.

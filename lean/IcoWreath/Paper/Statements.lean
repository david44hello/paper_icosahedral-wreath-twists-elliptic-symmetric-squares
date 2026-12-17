-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IcoWreath.Defs
public import Mathlib.GroupTheory.Sylow
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Complex.Basic
public import IcoWreath.Proofs.Coordinates
public import IcoWreath.Proofs.IndexTwo
public import IcoWreath.Proofs.Moments
public import IcoWreath.Proofs.OffCoset
public import IcoWreath.Proofs.Sextic
public import IcoWreath.Proofs.Sparse
public import IcoWreath.Proofs.Values
public import IcoWreath.Proofs.Averages
public import IcoWreath.Proofs.Spans
public import IcoWreath.Proofs.Tensor
public import IcoWreath.Proofs.Induction
public import IcoWreath.Proofs.WreathNorm

/-!
# Statements

One theorem per formalized claim of the paper *Elliptic Curves Break the Icosahedral Barrier,
No Extra Assumptions Needed* (Part III of the series; Sections 8 and 9). Each docstring names
the claim of the paper.

Scope. Theorem E and the theorems of Sections 8.1–9.3 conclude analytic properties of automorphic
`L`-functions (meromorphic continuation, completed functional equations, holomorphy and
nonvanishing on half-planes) from automorphic transfers and the Langlands–Shahidi method. That
theory is outside this formalization. The statements below are the finite group-theoretic and
character-theoretic identities on which those proofs rest, the deductions of Section 8.9 from the
vanishing of prime means (which enter as explicit hypotheses), and the norm identity (9.7).
-/

@[expose] public section

open scoped BigOperators
open Real Filter

namespace IcoWreath

/-- Class signatures and character values at class representatives, as used in the proofs of
(8.1), §8.3(c), §8.9(c) and (8.13). The signature `sig g = (fixCount g, fixCount g²)` determines
the conjugacy class of `S5`, with values `(5, 5), (3, 5), (1, 5), (2, 2), (0, 2), (1, 1), (0, 0)`
at the representatives below. `V` has values `4, 2, 0, 1, -1, 0, -1` and `W` has values
`5, 1, 1, -1, 1, -1, 0` at the identity, a transposition, a double transposition, a three-cycle,
a three-cycle with a disjoint transposition, a four-cycle and a five-cycle; the threes `U`, `U'`
have values `3, -1, 0, φ, 1 - φ` and `3, -1, 0, 1 - φ, φ` at the identity, a double
transposition, a three-cycle and the five-cycles `cyc5`, `cyc5²`. -/
theorem sec8_table_values :
    (∀ g h : S5, IsConj g h ↔ sig g = sig h) ∧
    (sig 1, sig tr2, sig dbl, sig cyc3, sig cyc32, sig cyc4, sig cyc5) =
        ((5, 5), (3, 5), (1, 5), (2, 2), (0, 2), (1, 1), (0, 0)) ∧
    (chiV 1, chiV tr2, chiV dbl, chiV cyc3, chiV cyc32, chiV cyc4, chiV cyc5) =
        (4, 2, 0, 1, -1, 0, -1) ∧
    (chiW 1, chiW tr2, chiW dbl, chiW cyc3, chiW cyc32, chiW cyc4, chiW cyc5) =
        (5, 1, 1, -1, 1, -1, 0) ∧
    (chiU 1, chiU dbl, chiU cyc3, chiU cyc5, chiU (cyc5 ^ 2)) =
        (3, -1, 0, goldenRatio, 1 - goldenRatio) ∧
    (chiU' 1, chiU' dbl, chiU' cyc3, chiU' cyc5, chiU' (cyc5 ^ 2)) =
        (3, -1, 0, 1 - goldenRatio, goldenRatio) :=
  sec8_table_values_proof

/-- §8.1(a), character norm calculations used for irreducibility: the trace functions `V` and
`W = Sym² V - 1 - V` of `S5` have norm one, the trivial character and `V` each occur once in `Sym² V`, and `W(1) = 5`
(the irreducibility criterion for `V` and for the five `W` in `Sym² V = 1 + V + W`); and
`1, U, U', V, W` are orthonormal on `A5` (the character table of `A5`, with `U`, `U'` the two
threes). -/
theorem sec8_1_characters :
    innerG S5 chiV chiV = 1 ∧ innerG S5 (sym2Char chiV) (fun _ => 1) = 1 ∧
    innerG S5 (sym2Char chiV) chiV = 1 ∧ innerG S5 chiW chiW = 1 ∧ chiW 1 = 5 ∧
    ∀ i j : Fin 5,
      innerOn A5 (![fun _ => 1, chiU, chiU', chiV, chiW] i)
          (![fun _ => 1, chiU, chiU', chiV, chiW] j) = if i = j then 1 else 0 :=
  sec8_1_characters_proof

/-- (8.1), (8.11), (8.14): with the positive swap convention, the tensor induction of either
three of `A5` to `S5` is `V + W`. On `A5` its trace is the product `U U' = V + W` of the two
different threes, since odd permutations exchange `U` and `U'`; an element of `S5` fixes the
character `U` under conjugation exactly when it is even (§8.4(b), §9.2(b)). Off `A5` the trace
is `U(g²)`. -/
theorem eq8_1_asai_three (s : S5) (hs : s ∉ A5) :
    (∀ g ∈ A5, chiU (s⁻¹ * g * s) = chiU' g) ∧
    (∀ x : S5, (∀ g ∈ A5, chiU (x⁻¹ * g * x) = chiU g) ↔ x ∈ A5) ∧
    (∀ g ∈ A5, chiU g * chiU' g = chiV g + chiW g) ∧
    (∀ g : S5, asaiChar A5 s chiU g = chiV g + chiW g) ∧
    (∀ g : S5, asaiChar A5 s chiU' g = chiV g + chiW g) :=
  eq8_1_asai_three_proof s hs

/-- §8.1(c): `S5` has six Sylow five-subgroups, the normalizer of each has order twenty, and the
permutation character of `S5` on its Sylow five-subgroups is `1 + ε W`; its fixed-point counts
at the identity, a transposition, a double transposition, a three-cycle, a three-cycle with a
disjoint transposition, a four-cycle and a five-cycle are `6, 0, 2, 0, 0, 2, 1`. -/
theorem sec8_1_sextic :
    Nat.card (Sylow 5 S5) = 6 ∧
    (∀ P : Sylow 5 S5, Nat.card (Subgroup.normalizer ((P : Subgroup S5) : Set S5)) = 20) ∧
    (∀ g : S5, (Nat.card (MulAction.fixedBy (Sylow 5 S5) g) : ℝ) = 1 + sgn g * chiW g) ∧
    (Nat.card (MulAction.fixedBy (Sylow 5 S5) (1 : S5)),
      Nat.card (MulAction.fixedBy (Sylow 5 S5) tr2),
      Nat.card (MulAction.fixedBy (Sylow 5 S5) dbl),
      Nat.card (MulAction.fixedBy (Sylow 5 S5) cyc3),
      Nat.card (MulAction.fixedBy (Sylow 5 S5) cyc32),
      Nat.card (MulAction.fixedBy (Sylow 5 S5) cyc4),
      Nat.card (MulAction.fixedBy (Sylow 5 S5) cyc5)) = (6, 0, 2, 0, 0, 2, 1) :=
  sec8_1_sextic_proof

/-- §8.1(b), the regrouping step behind (8.2) and (8.6): tensor induction from an index-two
subgroup commutes with tensor products. -/
theorem eq8_2_asai_mul {G : Type*} [Group G] (H : Subgroup G) [DecidablePred (· ∈ H)] (s : G)
    (α β : G → ℂ) : asaiChar H s (α * β) = asaiChar H s α * asaiChar H s β :=
  eq8_2_asai_mul_proof H s α β

/-- (8.5): for characters `A`, `B` of an index-two subgroup `H` (class functions on `H`) and the
conjugate `Bᶜ(g) = B(s⁻¹ g s)`, `As⁺(A ⊕ B) = As⁺(A) + As⁺(B) + Ind(A ⊗ Bᶜ)`. -/
theorem eq8_5_asai_sum {G : Type*} [Group G] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (hH : H.index = 2) (s : G) (hs : s ∉ H) (α β : G → ℂ)
    (hα : ∀ x ∈ H, ∀ h ∈ H, α (x⁻¹ * h * x) = α h)
    (hβ : ∀ x ∈ H, ∀ h ∈ H, β (x⁻¹ * h * x) = β h) :
    asaiChar H s (α + β) =
      asaiChar H s α + asaiChar H s β + ind2Char H s (fun g => α g * β (s⁻¹ * g * s)) :=
  eq8_5_asai_sum_proof H hH s hs α β hα hβ

/-- §8.1(c): with the positive swap, the tensor induction of the restriction of a binary `π` of
`G` to an index-two subgroup `H` is `T = Sym² π + ε det π`. -/
theorem sec8_1c_asai_restriction {G : Type*} [Group G] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (s : G) (ρ : G →* GL (Fin 2) ℂ) :
    asaiChar H s (trChar ρ) = fun g => sym2Char (trChar ρ) g + epsH H g * detChar ρ g :=
  sec8_1c_asai_restriction_proof H s ρ

/-- (8.6), at the level of characters of the finite data: let `f : G → S5` be the permutation
action (the sign field is the fixed field of `f⁻¹(A5)`), `s` an element with odd image and `ρ` a
binary of `G`. Then `As⁺((ρ|_H) ⊗ U) = (Sym² ρ + ε det ρ)(V + W)` (the unitary line twist `ν ↦ χ`
of (8.6) is omitted). -/
theorem eq8_6_parameter_identity {G : Type*} [Group G] (f : G →* S5)
    [DecidablePred (· ∈ A5.comap f)] (s : G) (hs : f s ∉ A5) (ρ : G →* GL (Fin 2) ℂ) :
    asaiChar (A5.comap f) s (fun g => trChar ρ g * (chiU (f g) : ℂ)) =
      fun g => (sym2Char (trChar ρ) g + epsH (A5.comap f) g * detChar ρ g) *
        ((chiV (f g) + chiW (f g) : ℝ) : ℂ) :=
  eq8_6_parameter_identity_proof f s hs ρ

/-- (8.10): for a binary `λ` of an index-two subgroup `H`,
`Λ² Ind λ = Ind (det λ) + ε As⁺(λ)`. -/
theorem eq8_10_ext_square {G : Type*} [Group G] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (hH : H.index = 2) (s : G) (hs : s ∉ H) (ρ : H →* GL (Fin 2) ℂ) :
    extSqChar (ind2Char H s (trOn H ρ)) =
      ind2Char H s (detOn H ρ) + epsH H * asaiChar H s (trOn H ρ) :=
  eq8_10_ext_square_proof H hH s hs ρ

/-- §8.3(a): `A5` has class sizes `1, 15, 20, 12, 12`; with `a = U` the adjoint trace, the
squared absolute traces `(1 + a)(a - 1)²` of the symmetric cube and `(a² - a - 1)²` of the
projective fourth power both have average one over `A5`; and `a² - a - 1` is the five `W`
on `A5`. -/
theorem sec8_3a_averages :
    ((Finset.univ.filter fun g : S5 => sig g = (1, 5)).card,
      (Finset.univ.filter fun g : S5 => sig g = (2, 2)).card,
      (Finset.univ.filter fun g : S5 => InClass5A g).card,
      (Finset.univ.filter fun g : S5 => InClass5B g).card) = (15, 20, 12, 12) ∧
    (60 : ℝ)⁻¹ * ∑ g : A5, (1 + chiU g) * (chiU g - 1) ^ 2 = 1 ∧
    (60 : ℝ)⁻¹ * ∑ g : A5, (chiU g ^ 2 - chiU g - 1) ^ 2 = 1 ∧
    ∀ g ∈ A5, chiU g ^ 2 - chiU g - 1 = chiW g :=
  sec8_3a_averages_proof

/-- §8.3(c): for the candidate trace `a` and the trace `r` of `W` (`r = 1, -1, 1`, see
`sec8_table_values`), the gaps `(a² - a) - (r² - r)` lie in `{0, 12, 20}` at a transposition
(`a` a sum of five signs of product one), in `{0, 4}` at a four-cycle (`a` a sum of three signs of
product one, the pair `i, -i` contributing zero) and in `{0, 2, 6}` at order six (`a` one plus two
pair sums `±1`). The spurious root `a = 1 - r` never occurs, so a zero gap forces `a = r`. -/
theorem sec8_3c_spectra :
    (∀ e : Fin 5 → ℤ, (∀ i, e i = 1 ∨ e i = -1) → ∏ i, e i = 1 →
      ((∑ i, e i) ^ 2 - ∑ i, e i) - (1 ^ 2 - 1) ∈ ({0, 12, 20} : Finset ℤ) ∧
      ∑ i, e i ≠ 1 - 1 ∧
      (((∑ i, e i) ^ 2 - ∑ i, e i) - (1 ^ 2 - 1) = 0 → ∑ i, e i = 1)) ∧
    (∀ e : Fin 3 → ℤ, (∀ i, e i = 1 ∨ e i = -1) → ∏ i, e i = 1 →
      ((∑ i, e i) ^ 2 - ∑ i, e i) - ((-1) ^ 2 - (-1)) ∈ ({0, 4} : Finset ℤ) ∧
      ∑ i, e i ≠ 1 - (-1) ∧
      (((∑ i, e i) ^ 2 - ∑ i, e i) - ((-1) ^ 2 - (-1)) = 0 → ∑ i, e i = -1)) ∧
    (∀ t : Fin 2 → ℤ, (∀ i, t i = 1 ∨ t i = -1) →
      ((1 + ∑ i, t i) ^ 2 - (1 + ∑ i, t i)) - (1 ^ 2 - 1) ∈ ({0, 2, 6} : Finset ℤ) ∧
      1 + ∑ i, t i ≠ 1 - 1 ∧
      (((1 + ∑ i, t i) ^ 2 - (1 + ∑ i, t i)) - (1 ^ 2 - 1) = 0 → 1 + ∑ i, t i = 1)) :=
  sec8_3c_spectra_proof

/-- §8.3(c), Landau step: with the trace alternatives `TracePair` at every good prime power
(see `sec8_3c_spectra`), each place `v` of norm `q v ≥ 2`, `fib n` the prime powers of norm `n`,
the Dirichlet series of the logarithmic comparison (coefficients `logCoeff`, nonnegative by the
spectra) converging for `Re z > 1` and agreeing there near `1` with a function analytic at `1`,
the places with a first-power trace discrepancy `a_v(1) ≠ r_v(1)` satisfy
`∑ q_v^{-β} < ∞` for some `1/2 < β < 1`. PROVED GIVEN these inputs (the convergence and the
analytic germ at one come from the Rankin and Brauer theory of §8.3(c), not formalized). -/
theorem sec8_3c_sparse_exceptions {ι : Type*} (q : ι → ℕ) (hq : ∀ v, 2 ≤ q v)
    (fib : ℕ → Finset (ι × ℕ)) (hfib : ∀ n v k, (v, k) ∈ fib n ↔ 0 < k ∧ q v ^ k = n)
    (a r : ι → ℕ → ℝ) (h : ∀ v k, 0 < k → TracePair (a v k) (r v k))
    (hs : ∀ z : ℂ, 1 < z.re → LSeriesSummable (fun n => (logCoeff fib a r n : ℂ)) z)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 1)
    (he : ∀ᶠ z in nhds (1 : ℂ), 1 < z.re → f z = LSeries (fun n => (logCoeff fib a r n : ℂ)) z) :
    ∃ β : ℝ, 1 / 2 < β ∧ β < 1 ∧
      Summable (fun v => if a v 1 = r v 1 then (0 : ℝ) else (q v : ℝ) ^ (-β)) :=
  sec8_3c_sparse_exceptions_proof q hq fib hfib a r h hs f hf he

/-- §8.6(a) (and §8.9(b)): the products of two double transpositions (signature `(1, 5)`)
generate `A5`. -/
theorem sec8_6a_generation :
    Subgroup.closure {g : S5 | ∃ x y : S5, sig x = (1, 5) ∧ sig y = (1, 5) ∧ g = x * y} = A5 :=
  sec8_6a_generation_proof

/-- §8.9(a),(c): the five `W` vanishes on five-cycles, so the indicator of either class of
five-cycles in `A5` is a linear combination of the characters `1, U, U', V`. -/
theorem sec8_9_fivecycle_span :
    (∀ g : S5, sig g = (0, 0) → chiW g = 0) ∧
    (∃ c : Fin 4 → ℝ, ∀ g ∈ A5, (if InClass5A g then (1 : ℝ) else 0) =
      c 0 + c 1 * chiU g + c 2 * chiU' g + c 3 * chiV g) ∧
    (∃ c : Fin 4 → ℝ, ∀ g ∈ A5, (if InClass5B g then (1 : ℝ) else 0) =
      c 0 + c 1 * chiU g + c 2 * chiU' g + c 3 * chiV g) :=
  sec8_9_fivecycle_span_proof

/-- §8.9(a), split classes: with `p = x + y` and `q = 2 + x y`, `𝔼 p = 0`, `𝔼 p² = 2` and
`𝔼 q = 2`. PROVED GIVEN that the prime means of `C₁(x) = x`, `C₁(y) = y`, `C₂(x) = x² - 1`,
`C₂(y) = y² - 1` and `x y` tend to zero in the class (the rows `(a, 0)` and `(1, 1)` of the
table of §8.9(a)), and that the samples are eventually nonempty. -/
theorem sec8_9_split_moments {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hne : ∀ᶠ n in atTop, (S n).Nonempty)
    (h10 : MeanTendsto S x 0) (h01 : MeanTendsto S y 0)
    (h20 : MeanTendsto S (fun v => x v ^ 2 - 1) 0) (h02 : MeanTendsto S (fun v => y v ^ 2 - 1) 0)
    (h11 : MeanTendsto S (fun v => x v * y v) 0) :
    MeanTendsto S (fun v => x v + y v) 0 ∧ MeanTendsto S (fun v => (x v + y v) ^ 2) 2 ∧
    MeanTendsto S (fun v => 2 + x v * y v) 2 :=
  sec8_9_split_moments_proof S x y hne h10 h01 h20 h02 h11

/-- §8.9(a), five-cycle classes: `𝔼 (p q) = 0` and `𝔼 q² = 5`. PROVED GIVEN, in addition to the
hypotheses of `sec8_9_split_moments`, that the prime means of `C₂(x) C₁(y)`, `C₁(x) C₂(y)` and
`C₂(x) C₂(y)` tend to zero in the class (the rows `(2, 1)`, `(2, 2)` of the table of §8.9(a),
whose finite weights span the class indicator by `sec8_9_fivecycle_span`). -/
theorem sec8_9_fivecycle_moments {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hne : ∀ᶠ n in atTop, (S n).Nonempty)
    (h10 : MeanTendsto S x 0) (h01 : MeanTendsto S y 0)
    (h20 : MeanTendsto S (fun v => x v ^ 2 - 1) 0) (h02 : MeanTendsto S (fun v => y v ^ 2 - 1) 0)
    (h11 : MeanTendsto S (fun v => x v * y v) 0)
    (h21 : MeanTendsto S (fun v => (x v ^ 2 - 1) * y v) 0)
    (h12 : MeanTendsto S (fun v => x v * (y v ^ 2 - 1)) 0)
    (h22 : MeanTendsto S (fun v => (x v ^ 2 - 1) * (y v ^ 2 - 1)) 0) :
    MeanTendsto S (fun v => (x v + y v) * (2 + x v * y v)) 0 ∧
    MeanTendsto S (fun v => (2 + x v * y v) ^ 2) 5 :=
  sec8_9_fivecycle_moments_proof S x y hne h10 h01 h20 h02 h11 h21 h12 h22

/-- (8.13) and §8.9(d): the odd classes of `S5` (transpositions, four-cycles, three-cycles with a
disjoint transposition) have sizes `10, 30, 20`, on which `V` has values `2, 0, -1` and `W` has
values `1, -1, 1`. The functions on these classes orthogonal for the class weights to `1` and `V`
are the multiples of `(1, -1, 1)`; and `1, V, W` span all functions on the three classes. -/
theorem eq8_13_odd_classes :
    ((Finset.univ.filter fun g : S5 => sig g = (3, 5)).card,
      (Finset.univ.filter fun g : S5 => sig g = (1, 1)).card,
      (Finset.univ.filter fun g : S5 => sig g = (0, 2)).card) = (10, 30, 20) ∧
    (chiV tr2, chiV cyc4, chiV cyc32) = (2, 0, -1) ∧
    (chiW tr2, chiW cyc4, chiW cyc32) = (1, -1, 1) ∧
    (∀ f : Fin 3 → ℝ,
      (10 * f 0 + 30 * f 1 + 20 * f 2 = 0 ∧ 10 * f 0 * 2 + 30 * f 1 * 0 + 20 * f 2 * (-1) = 0) ↔
        ∃ c : ℝ, f = ![c, -c, c]) ∧
    (∀ f : Fin 3 → ℝ, ∃ a b c : ℝ, f = a • ![1, 1, 1] + b • ![2, 0, -1] + c • ![1, -1, 1]) :=
  eq8_13_odd_classes_proof

/-- §9.1, character norm calculations used for irreducibility: the trace function of `W₉`, the
positive tensor induction of `U` from `P = A5 × A5` to `A5 ≀ C₂`, has degree nine and norm one on
`P` (the external tensor `U ⊠ U`) and on `A5 ≀ C₂`;
on `A5`, `U ⊗ U = 1 + U + W` with `Sym² U = 1 + W` and `Λ² U = U`, so the trace-free
endomorphisms `Ad U` are the three plus the five. -/
theorem sec9_1_W9 :
    chiW9 1 = 9 ∧ innerOn baseP chiW9 chiW9 = 1 ∧ innerOn altWr chiW9 chiW9 = 1 ∧
    (∀ g ∈ A5, chiU g * chiU g = 1 + chiU g + chiW g) ∧
    (∀ g ∈ A5, sym2Char chiU g = 1 + chiW g) ∧
    (∀ g ∈ A5, extSqChar chiU g = chiU g) :=
  sec9_1_W9_proof

/-- §9.2(b) and (9.4), with a character norm calculation used for irreducibility: `A5 ≀ C₂` has
index four in `S5 ≀ C₂`; the induced trace function `W₃₆ = Ind W₉` has degree 36 and norm one; on an exchanging element `(a, b) s` its character is `U(h) + U'(h)` if `h = a b` is
even and `0` if `h` is odd. -/
theorem sec9_2_W36 :
    altWr.index = 4 ∧ chiW36 1 = 36 ∧ innerG Wr chiW36 chiW36 = 1 ∧
    ∀ a b : S5, chiW36 (exchEl a b) =
      if a * b ∈ A5 then chiU (a * b) + chiU' (a * b) else 0 :=
  sec9_2_W36_proof

/-- §9.4(a): in a wreath product `J ≀ C₂` an exchanging element `(a, b) s` has square
`(a b, b a)` and is conjugate to `(a b, 1) s`, and `(h, 1) s`, `(h', 1) s` are conjugate exactly
when `h`, `h'` are conjugate in `J`: the class of an exchanging element is determined by the class
of `h = a b`. -/
theorem sec9_4a_exchanging_classes {J : Type*} [Group J] :
    (∀ a b : J, exchEl a b ^ 2 = diagEl (a * b) (b * a)) ∧
    (∀ a b : J, IsConj (exchEl a b) (exchEl (a * b) 1)) ∧
    (∀ h h' : J, IsConj (exchEl h 1) (exchEl h' 1) ↔ IsConj h h') :=
  sec9_4a_exchanging_classes_proof

/-- (9.7): for an irreducible character `σ` of a finite group `G` that is nonzero somewhere off
an index-two subgroup `G₀`, with sign `ε`, `(2/|G|) ∑_{g ∉ G₀} |σ(g)|² = 1 - ⟨σ, ε σ⟩ = 1`. -/
theorem eq9_7_off_coset {G : Type} [Group G] [Fintype G] (G0 : Subgroup G)
    [DecidablePred (· ∈ G0)] (h2 : G0.index = 2) (V : FDRep ℂ G) [CategoryTheory.Simple V]
    (hoff : ∃ g, g ∉ G0 ∧ V.character g ≠ 0) :
    (((2 / Fintype.card G : ℝ) *
        ∑ g ∈ Finset.univ.filter (fun g => g ∉ G0), Complex.normSq (V.character g) : ℝ) : ℂ) =
      1 - (Fintype.card G : ℂ)⁻¹ * ∑ g, V.character g * (epsH G0 g * V.character g⁻¹) ∧
    (2 / Fintype.card G : ℝ) *
        ∑ g ∈ Finset.univ.filter (fun g => g ∉ G0), Complex.normSq (V.character g) = 1 :=
  eq9_7_off_coset_proof G0 h2 V hoff

end IcoWreath

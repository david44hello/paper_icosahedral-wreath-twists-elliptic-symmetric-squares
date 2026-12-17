-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.Analysis.Analytic.Basic

/-!
# Definitions

The finite groups, characters and operations of Sections 8 and 9 of the paper.

We compare explicit trace functions for selected identities. Characters determine
finite-dimensional complex representations of finite groups up to isomorphism. Realization of the
tabulated functions as characters is outside this formalization.

* `S5`, `A5`: the symmetric group on five letters and its alternating subgroup.
* `chiV`: the standard four `V` (the permutation character on five letters minus the trivial one).
* `sym2Char χ`, `extSqChar χ`: the characters of the symmetric and exterior squares of a
  representation with character `χ`.
* `chiW`: the five `W`, defined by `Sym² V = 1 + V + W`.
* `chiU`, `chiU'`: the two irreducible threes of `A5` (the standard character table of `A5`, with
  values `3, -1, 0, φ, 1 - φ` on the identity, the double transpositions, the three-cycles and the
  two classes of five-cycles, `φ` the golden ratio); set to zero off `A5`.
* `asaiChar H s χ`: the character of the positive tensor induction `As⁺` from an index-two
  subgroup `H` (the swap `s ∉ H`): `χ(g) χ(s⁻¹ g s)` on `H` and `χ(g²)` off `H`.
* `ind2Char H s φ`: the induced character from an index-two subgroup: `φ(g) + φ(s⁻¹ g s)` on `H`
  and `0` off `H`.
* `indChar H φ`: the induced character from any subgroup of a finite group.
* `wreath`: the wreath product `S5 ≀ C₂` (Mathlib's regular wreath product), its swap, its
  elements `(a, b)` and `(a, b) s`, and the subgroup `A5 ≀ C₂ = (A5 × A5) ⋊ C₂`.
* `sampleMean`, `MeanTendsto`: prime means along finite samples (Section 8.9).
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Real

namespace IcoWreath

/-! ## The symmetric and alternating groups on five letters -/

/-- The symmetric group on five letters. -/
abbrev S5 : Type := Equiv.Perm (Fin 5)

/-- The alternating group on five letters, as a subgroup of `S5`. -/
abbrev A5 : Subgroup S5 := alternatingGroup (Fin 5)

instance : DecidablePred (· ∈ A5) := fun g =>
  decidable_of_iff (Equiv.Perm.sign g = 1) Equiv.Perm.mem_alternatingGroup.symm

/-- The sign of a permutation, as the real number `±1`. -/
def sgn (g : S5) : ℝ := ((Equiv.Perm.sign g : ℤˣ) : ℤ)

/-- Class representatives: a transposition, a double transposition, a three-cycle, a disjoint
three-cycle and transposition, a four-cycle and a five-cycle. -/
def tr2 : S5 := c[0, 1]
/-- A double transposition. -/
def dbl : S5 := c[0, 1] * c[2, 3]
/-- A three-cycle. -/
def cyc3 : S5 := c[0, 1, 2]
/-- A three-cycle times a disjoint transposition (order six). -/
def cyc32 : S5 := c[0, 1, 2] * c[3, 4]
/-- A four-cycle. -/
def cyc4 : S5 := c[0, 1, 2, 3]
/-- The five-cycle `0 ↦ 1 ↦ 2 ↦ 3 ↦ 4 ↦ 0`. -/
def cyc5 : S5 := c[0, 1, 2, 3, 4]

/-- The number of fixed letters of a permutation. -/
def fixCount (g : S5) : ℕ := (Finset.univ.filter fun i => g i = i).card

/-- The class signature `(fixCount g, fixCount g²)`. It determines the conjugacy class in `S5`
(see `sec8_table_values`): `(5, 5)` the identity, `(3, 5)` transpositions, `(1, 5)` double
transpositions, `(2, 2)` three-cycles, `(0, 2)` three-cycles times a disjoint transposition,
`(1, 1)` four-cycles, `(0, 0)` five-cycles. -/
def sig (g : S5) : ℕ × ℕ := (fixCount g, fixCount (g * g))

/-- The character of the standard four `V` of `S5`: fixed letters minus one. -/
def chiV (g : S5) : ℝ := (fixCount g : ℝ) - 1

/-- The character of the symmetric square of a representation with character `χ` (`2` invertible
in `K`). -/
def sym2Char {G K : Type*} [Monoid G] [Field K] (χ : G → K) (g : G) : K :=
  (χ g ^ 2 + χ (g ^ 2)) / 2

/-- The character of the exterior square of a representation with character `χ` (`2` invertible
in `K`). -/
def extSqChar {G K : Type*} [Monoid G] [Field K] (χ : G → K) (g : G) : K :=
  (χ g ^ 2 - χ (g ^ 2)) / 2

/-- The character of the five `W` of `S5`, defined by `Sym² V = 1 + V + W`. -/
def chiW (g : S5) : ℝ := sym2Char chiV g - 1 - chiV g

/-- `g` lies in the `A5`-conjugacy class of the five-cycle `cyc5`. -/
def InClass5A (g : S5) : Prop := ∃ x : S5, x ∈ A5 ∧ x * cyc5 * x⁻¹ = g

/-- `g` lies in the `A5`-conjugacy class of `cyc5 ^ 2`. -/
def InClass5B (g : S5) : Prop := ∃ x : S5, x ∈ A5 ∧ x * cyc5 ^ 2 * x⁻¹ = g

instance : DecidablePred InClass5A := fun g => by unfold InClass5A; infer_instance
instance : DecidablePred InClass5B := fun g => by unfold InClass5B; infer_instance

/-- The character of one irreducible three `U` of `A5` (zero off `A5`). -/
noncomputable def chiU (g : S5) : ℝ :=
  if g = 1 then 3
  else if sig g = (1, 5) then -1
  else if sig g = (2, 2) then 0
  else if InClass5A g then goldenRatio
  else if InClass5B g then 1 - goldenRatio
  else 0

/-- The character of the other irreducible three `U'` of `A5` (zero off `A5`). -/
noncomputable def chiU' (g : S5) : ℝ :=
  if g = 1 then 3
  else if sig g = (1, 5) then -1
  else if sig g = (2, 2) then 0
  else if InClass5A g then 1 - goldenRatio
  else if InClass5B g then goldenRatio
  else 0

/-- The inverse-argument pairing `|G|⁻¹ ∑ χ(g) ψ(g⁻¹)` of two real functions on a finite group;
on real-valued characters it is the scalar product of characters. -/
noncomputable def innerG (G : Type*) [Group G] [Fintype G] (χ ψ : G → ℝ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ g : G, χ g * ψ g⁻¹

/-- The inverse-argument pairing over a finite subgroup `H` of functions given on the ambient
group. -/
noncomputable def innerOn {G : Type*} [Group G] (H : Subgroup G) [Fintype H] (χ ψ : G → ℝ) : ℝ :=
  (Fintype.card H : ℝ)⁻¹ * ∑ h : H, χ h * ψ ((h : G)⁻¹)

/-! ## Index-two tensor induction and induction -/

/-- The sign character `ε` of an index-two subgroup `H`: `1` on `H`, `-1` off `H`. -/
def epsH {G K : Type*} [Group G] [Ring K] (H : Subgroup G) [DecidablePred (· ∈ H)] (g : G) : K :=
  if g ∈ H then 1 else -1

/-- The character of the positive tensor induction `As⁺` from an index-two subgroup `H`, with
swap `s ∉ H`: `χ(g) χ(s⁻¹ g s)` on `H` and `χ(g²)` off `H` (positive swap convention). -/
def asaiChar {G K : Type*} [Group G] [CommRing K] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (s : G) (χ : G → K) (g : G) : K :=
  if g ∈ H then χ g * χ (s⁻¹ * g * s) else χ (g ^ 2)

/-- The character induced from an index-two subgroup `H`, with `s ∉ H`: `φ(g) + φ(s⁻¹ g s)` on
`H` and `0` off `H`. -/
def ind2Char {G K : Type*} [Group G] [AddCommMonoid K] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (s : G) (φ : G → K) (g : G) : K :=
  if g ∈ H then φ g + φ (s⁻¹ * g * s) else 0

/-- The character induced from a subgroup `H` of a finite group:
`|H|⁻¹ ∑_{x ∈ G, x⁻¹ g x ∈ H} φ(x⁻¹ g x)`. -/
noncomputable def indChar {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [Fintype H]
    [DecidablePred (· ∈ H)] (φ : G → ℝ) (g : G) : ℝ :=
  (Fintype.card H : ℝ)⁻¹ * ∑ x : G, if x⁻¹ * g * x ∈ H then φ (x⁻¹ * g * x) else 0

/-- The trace of a two-dimensional representation. -/
def trChar {G : Type*} [Group G] (ρ : G →* GL (Fin 2) ℂ) (g : G) : ℂ :=
  Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) ℂ)

/-- The determinant of a two-dimensional representation. -/
def detChar {G : Type*} [Group G] (ρ : G →* GL (Fin 2) ℂ) (g : G) : ℂ :=
  Matrix.det (ρ g : Matrix (Fin 2) (Fin 2) ℂ)

/-- The trace of a two-dimensional representation of a subgroup `H`, extended by zero. -/
noncomputable def trOn {G : Type*} [Group G] (H : Subgroup G) (ρ : H →* GL (Fin 2) ℂ)
    (g : G) : ℂ :=
  by classical exact if h : g ∈ H then Matrix.trace (ρ ⟨g, h⟩ : Matrix (Fin 2) (Fin 2) ℂ) else 0

/-- The determinant of a two-dimensional representation of a subgroup `H`, extended by zero. -/
noncomputable def detOn {G : Type*} [Group G] (H : Subgroup G) (ρ : H →* GL (Fin 2) ℂ)
    (g : G) : ℂ :=
  by classical exact if h : g ∈ H then Matrix.det (ρ ⟨g, h⟩ : Matrix (Fin 2) (Fin 2) ℂ) else 0

/-! ## The wreath products `A5 ≀ C₂ ≤ S5 ≀ C₂` -/

/-- The group of order two, written multiplicatively. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

instance : Fintype C2 := inferInstanceAs (Fintype (ZMod 2))
instance : DecidableEq C2 := inferInstanceAs (DecidableEq (ZMod 2))

/-- The nontrivial element of `C2`. -/
def swapC2 : C2 := Multiplicative.ofAdd 1

/-- The two coordinates: the function on `C2` with values `a` at `1` and `b` at `swapC2`. -/
def pairFn {J : Type*} (a b : J) : C2 → J := fun x => if x = 1 then a else b

/-- The element `(a, b)` of the wreath product `J ≀ C₂`. -/
def diagEl {J : Type*} [Group J] (a b : J) : J ≀ᵣ C2 := ⟨pairFn a b, 1⟩

/-- The exchanging element `(a, b) s` of the wreath product `J ≀ C₂`, `s` the pure swap. -/
def exchEl {J : Type*} [Group J] (a b : J) : J ≀ᵣ C2 := ⟨pairFn a b, swapC2⟩

/-- The symmetric wreath product `S5 ≀ C₂`. -/
abbrev Wr : Type := S5 ≀ᵣ C2

instance : Fintype Wr :=
  Fintype.ofEquiv ((C2 → S5) × C2) (RegularWreathProduct.equivProd S5 C2).symm

instance : DecidableEq Wr := fun x y =>
  decidable_of_iff (x.left = y.left ∧ x.right = y.right)
    ⟨fun h => RegularWreathProduct.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- The subgroup `(A5 × A5) ⋊ C₂ = A5 ≀ C₂` of `S5 ≀ C₂`: both coordinates even. -/
def altWr : Subgroup Wr where
  carrier := {g | ∀ x, g.left x ∈ A5}
  mul_mem' := by
    intro g h hg hh x
    change (g * h).left x ∈ A5
    simp only [RegularWreathProduct.mul_left, Pi.mul_apply]
    exact Subgroup.mul_mem _ (hg x) (hh _)
  one_mem' := by
    intro x
    change (1 : Wr).left x ∈ A5
    simp
  inv_mem' := by
    intro g hg x
    change g⁻¹.left x ∈ A5
    simp only [RegularWreathProduct.inv_left, Pi.inv_apply]
    exact Subgroup.inv_mem _ (hg _)

instance : DecidablePred (· ∈ altWr) := fun g =>
  decidable_of_iff (∀ x, g.left x ∈ A5) Iff.rfl

/-- The base `P = A5 × A5` of `A5 ≀ C₂`, as a subgroup of `S5 ≀ C₂`. -/
def baseP : Subgroup Wr where
  carrier := {g | (∀ x, g.left x ∈ A5) ∧ g.right = 1}
  mul_mem' := by
    intro g h hg hh
    refine ⟨fun x => ?_, ?_⟩
    · simp only [RegularWreathProduct.mul_left, Pi.mul_apply]
      exact Subgroup.mul_mem _ (hg.1 x) (hh.1 _)
    · simp [hg.2, hh.2]
  one_mem' := ⟨fun x => by simp, rfl⟩
  inv_mem' := by
    intro g hg
    refine ⟨fun x => ?_, ?_⟩
    · simp only [RegularWreathProduct.inv_left, Pi.inv_apply]
      exact Subgroup.inv_mem _ (hg.1 _)
    · simp [hg.2]

instance : DecidablePred (· ∈ baseP) := fun g =>
  decidable_of_iff ((∀ x, g.left x ∈ A5) ∧ g.right = 1) Iff.rfl

/-- The swap `s = (1, 1) s` of `S5 ≀ C₂`. -/
def swapWr : Wr := exchEl 1 1

/-- The character of `W₉ = As⁺(U)` on `A5 ≀ C₂`, the positive tensor induction from `P = A5 × A5`
of the three `U` of the first factor: `U(a) U(b)` at `(a, b)` and `U(a b)` at `(a, b) s`. -/
noncomputable def chiW9 : Wr → ℝ :=
  asaiChar baseP swapWr (fun g => chiU (g.left 1))

/-- The character of `W₃₆ = Ind_{A5 ≀ C₂}^{S5 ≀ C₂} W₉`. -/
noncomputable def chiW36 : Wr → ℝ := indChar altWr chiW9

/-! ## The positive comparison of §8.3(c) -/

/-- The possible pairs `(a, r)` of the candidate trace `a` and the trace `r` of `W` at a good
prime power (§8.3(c)): equal traces, or one of the three odd cases: at a transposition (`r = 1`)
five signs with an even number of minuses, `a ∈ {5, 1, -3}`; at a four-cycle (`r = -1`) three
signs of product one and the pair `i, -i`, `a ∈ {3, -1}`; at order six (`r = 1`) a one and two
reciprocal pairs each summing to `±1`, `a ∈ {3, 1, -1}`. -/
def TracePair (a r : ℝ) : Prop :=
  a = r ∨
  (r = 1 ∧ (a = 5 ∨ a = 1 ∨ a = -3)) ∨
  (r = -1 ∧ (a = 3 ∨ a = -1)) ∨
  (r = 1 ∧ (a = 3 ∨ a = 1 ∨ a = -1))

/-- The gap `(a² - a) - (r² - r)` of the logarithmic comparison of §8.3(c). -/
def traceGap (a r : ℝ) : ℝ := (a ^ 2 - a) - (r ^ 2 - r)

/-- The `n`-th Dirichlet coefficient of the logarithm of the comparison quotient of §8.3(c):
the sum over the prime powers `(v, k)` of norm `n` (the finite set `fib n`) of
`traceGap(a_v(k), r_v(k)) / k`, where `a_v(k)`, `r_v(k)` are the traces at the `k`-th power of
Frobenius. -/
def logCoeff {ι : Type*} (fib : ℕ → Finset (ι × ℕ)) (a r : ι → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ vk ∈ fib n, traceGap (a vk.1 vk.2) (r vk.1 vk.2) / vk.2

/-! ## Prime means (Section 8.9) -/

/-- The mean `(∑_{v ∈ S} f v) / #S` of `f` over a finite sample `S` of primes. -/
noncomputable def sampleMean {ι : Type*} (S : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ v ∈ S, f v) / S.card

/-- The means of `f` over the samples `S n` (primes of norm at most `X_n` in a fixed class,
`X_n → ∞`) tend to `c`. -/
def MeanTendsto {ι : Type*} (S : ℕ → Finset ι) (f : ι → ℝ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun n => sampleMean (S n) f) Filter.atTop (nhds c)

end IcoWreath

end

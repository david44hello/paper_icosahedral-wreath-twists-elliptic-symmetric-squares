-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IcoWreath.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Tactic.Linarith

/-!
# Character norms outside a subgroup of index two

The squared norm of a restricted character is the dimension of its endomorphism
space. For a simple representation with a nonzero character value outside the
subgroup, this dimension is strictly between zero and two.
-/

public section

open CategoryTheory
open scoped ComplexConjugate Matrix

namespace IcoWreath

section

variable {G : Type} [Group G] [Fintype G]

open scoped ComplexOrder in
private theorem trace_inv_eq_conj {n : Type} [Fintype n] [DecidableEq n]
    (M : G →* Matrix n n ℂ) (g : G) :
    (M g⁻¹).trace = conj (M g).trace := by
  -- Sum the translates of the standard Hermitian form to obtain an invariant form.
  let A := ∑ x : G, (M x)ᴴ * M x
  have hA : A.PosDef := by
    refine Matrix.posDef_sum Finset.univ_nonempty fun x _ => ?_
    have hx := (Group.isUnit x).map M
    exact (Matrix.posSemidef_conjTranspose_mul_self _).posDef_iff_isUnit.mpr
      (((Matrix.isUnit_conjTranspose _).mpr hx).mul hx)
  have hmul : (M g)ᴴ * A = A * M g⁻¹ := by
    unfold A
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun x => ?_
    change (M g)ᴴ * ((M x)ᴴ * M x) = ((M (x * g))ᴴ * M (x * g)) * M g⁻¹
    have hcancel : M g * M g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    simp only [map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, hcancel, Matrix.mul_one]
  obtain ⟨U, hU⟩ := hA.isUnit
  rw [← hU] at hmul
  rw [← Matrix.trace_units_conj U (M g⁻¹), ← hmul, Matrix.mul_assoc, Units.mul_inv,
    Matrix.mul_one, Matrix.trace_conjTranspose]
  rfl

private theorem character_mul_inv (V : FDRep ℂ G) (g : G) :
    V.character g * V.character g⁻¹ = (Complex.normSq (V.character g) : ℂ) := by
  rw [← Complex.mul_conj]
  congr 1
  let b := Module.finBasis ℂ V
  simp only [FDRep.character, LinearMap.trace_eq_matrix_trace ℂ b]
  exact trace_inv_eq_conj ((LinearMap.toMatrixAlgEquiv b).toAlgHom.toMonoidHom.comp V.ρ) g

private theorem sum_normSq_character (V : FDRep ℂ G) :
    ∑ g, Complex.normSq (V.character g) =
      (Fintype.card G : ℝ) * Module.finrank ℂ (V ⟶ V) := by
  have h := FDRep.scalar_product_char_eq_finrank_equivariant V V
  rw [inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    Nat.card_eq_fintype_card] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    character_mul_inv] using h

private theorem equal_sums_of_nat_multiple {a b c : ℝ} {d : ℕ}
    (hd : a = c * d) (htotal : a + b = 2 * c) (ha : 0 < a) (hb : 0 < b) :
    a = b := by
  have hc : 0 < c := by linarith
  have hpos : (0 : ℝ) < d := (mul_lt_mul_iff_right₀ hc).mp (by linarith)
  have hlt : (d : ℝ) < 2 := (mul_lt_mul_iff_right₀ hc).mp (by linarith)
  norm_cast at hpos hlt
  have hone : d = 1 := by omega
  rw [hone, Nat.cast_one, mul_one] at hd
  linarith

private theorem signed_character_sum (H : Subgroup G) [DecidablePred (· ∈ H)]
    (V : FDRep ℂ G) :
    ∑ g, V.character g * (epsH H g * V.character g⁻¹) =
      ((∑ g ∈ Finset.univ.filter (fun g => g ∈ H), Complex.normSq (V.character g) : ℝ) : ℂ) -
      ((∑ g ∈ Finset.univ.filter (fun g => g ∉ H), Complex.normSq (V.character g) : ℝ) : ℂ) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H), sub_eq_add_neg,
    Complex.ofReal_sum, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun g hg => ?_
    rw [epsH, ite_eq_left (Finset.mem_filter.mp hg).2, one_mul, character_mul_inv]
  · refine Finset.sum_congr rfl fun g hg => ?_
    rw [epsH, ite_eq_right (Finset.mem_filter.mp hg).2, neg_one_mul, mul_neg, character_mul_inv]

end

/-- An irreducible character that is nonzero somewhere outside an index-two subgroup
has mean square one on the complement and is orthogonal to its sign twist. -/
theorem eq9_7_off_coset_proof {G : Type} [Group G] [Fintype G] (G0 : Subgroup G)
    [DecidablePred (· ∈ G0)] (h2 : G0.index = 2) (V : FDRep ℂ G) [CategoryTheory.Simple V]
    (hoff : ∃ g, g ∉ G0 ∧ V.character g ≠ 0) :
    (((2 / Fintype.card G : ℝ) *
        ∑ g ∈ Finset.univ.filter (fun g => g ∉ G0), Complex.normSq (V.character g) : ℝ) : ℂ) =
      1 - (Fintype.card G : ℂ)⁻¹ * ∑ g, V.character g * (epsH G0 g * V.character g⁻¹) ∧
    (2 / Fintype.card G : ℝ) *
        ∑ g ∈ Finset.univ.filter (fun g => g ∉ G0), Complex.normSq (V.character g) = 1 := by
  let f (g : G) := Complex.normSq (V.character g)
  let inside := Finset.univ.filter (fun g => g ∈ G0)
  let outside := Finset.univ.filter (fun g => g ∉ G0)
  have htotal : (∑ g ∈ inside, f g) + ∑ g ∈ outside, f g = (Fintype.card G : ℝ) := by
    rw [Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ G0) f]
    unfold f
    rw [sum_normSq_character, finrank_endomorphism_simple_eq_one, Nat.cast_one, mul_one]
  have hcard : (Fintype.card G : ℝ) = 2 * Fintype.card G0 := by
    have hc := G0.index_mul_card
    rw [h2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
    exact_mod_cast hc.symm
  -- Restriction makes the sum over the subgroup a multiple of its order.
  let W := FDRep.of (V.ρ.comp G0.subtype)
  have hres : ∑ g ∈ inside, f g = (Fintype.card G0 : ℝ) * Module.finrank ℂ (W ⟶ W) := by
    rw [Finset.sum_subtype (p := (· ∈ G0)) inside (by simp [inside]) f]
    exact sum_normSq_character W
  obtain ⟨x, hx, hχ⟩ := hoff
  have heq : ∑ g ∈ inside, f g = ∑ g ∈ outside, f g := by
    refine equal_sums_of_nat_multiple hres (htotal.trans hcard) ?_ ?_
    · have : Nontrivial V := by
        by_contra h
        have := not_nontrivial_iff_subsingleton.mp h
        apply hχ
        rw [FDRep.character, Subsingleton.elim (V.ρ x) 0, map_zero]
      refine Finset.sum_pos' (fun g _ => Complex.normSq_nonneg _)
        ⟨1, by simp [inside], Complex.normSq_pos.mpr ?_⟩
      rw [FDRep.char_one]
      exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    · exact Finset.sum_pos' (fun g _ => Complex.normSq_nonneg _)
        ⟨x, by simp [outside, hx], Complex.normSq_pos.mpr hχ⟩
  have havg : (2 / Fintype.card G : ℝ) * ∑ g ∈ outside, f g = 1 := by
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      two_mul]
    rwa [heq] at htotal
  refine ⟨?_, havg⟩
  rw [havg, Complex.ofReal_one, signed_character_sum, heq, sub_self, mul_zero, sub_zero]

end IcoWreath

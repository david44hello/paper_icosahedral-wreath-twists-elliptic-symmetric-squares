-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IcoWreath.Proofs.Averages
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The two contributions to the wreath character norm -/

public section
namespace IcoWreath
namespace Wreath

variable {H : Type*} [Group H] [Fintype H]

theorem tensor_sum (χ : H → ℝ)
    (hχ : ∑ h, χ h * χ h⁻¹ = (Fintype.card H : ℝ)) :
    ∑ a, ∑ b, (χ a * χ b) * (χ a⁻¹ * χ b⁻¹) = (Fintype.card H : ℝ) ^ 2 := by
  have one_row (a : H) :
      ∑ b, (χ a * χ b) * (χ a⁻¹ * χ b⁻¹) = (χ a * χ a⁻¹) * Fintype.card H := by
    conv_rhs => rw [← hχ, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  simp_rw [one_row]
  rw [← Finset.sum_mul, hχ, pow_two]

theorem norm_sum (χ : H → ℝ)
    (hχ : ∑ h, χ h * χ h⁻¹ = (Fintype.card H : ℝ)) :
    ∑ a, ∑ b, ((χ a * χ b) * (χ a⁻¹ * χ b⁻¹) + χ (a*b) * χ (b⁻¹*a⁻¹)) =
      2 * (Fintype.card H : ℝ) ^ 2 := by
  have shift (a : H) : ∑ b, χ (a*b) * χ (b⁻¹*a⁻¹) = (Fintype.card H : ℝ) := by
    simpa only [Equiv.coe_mulLeft, mul_inv_rev] using
      (Equiv.sum_comp (Equiv.mulLeft a) (fun c ↦ χ c * χ c⁻¹)).trans hχ
  simp_rw [Finset.sum_add_distrib, shift, tensor_sum χ hχ]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem norm_u : ∑ a : A5, chiU a * chiU (a⁻¹ : A5) = (Fintype.card A5 : ℝ) := by
  have h : innerOn A5 chiU chiU = 1 :=
    sec8_1_characters_proof.2.2.2.2.2 1 1
  rw [innerOn, inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one] at h
  exact h

theorem base_norm : innerOn baseP chiW9 chiW9 = 1 := by
  unfold innerOn
  rw [← baseCoords.sum_comp (fun x ↦ chiW9 x.val * chiW9 x.val⁻¹),
    ← Fintype.card_congr baseCoords, Fintype.card_prod, Fintype.sum_prod_type]
  have term (a b : A5) : chiW9 (baseCoords (a,b)).val * chiW9 (baseCoords (a,b)).val⁻¹ =
      (chiU a * chiU b) * (chiU (a⁻¹ : A5) * chiU (b⁻¹ : A5)) := by
    change chiW9 (diagEl a.val b.val) * chiW9 (diagEl a.val b.val)⁻¹ = _
    rw [diag_inv, nine_diag a.2 b.2, nine_diag (A5.inv_mem a.2) (A5.inv_mem b.2)]
    rfl
  simp_rw [term]
  rw [tensor_sum (fun a : A5 ↦ chiU a) norm_u, card_A5]
  norm_num

theorem alt_norm : innerOn altWr chiW9 chiW9 = 1 := by
  unfold innerOn
  rw [sum_altWr (fun x ↦ chiW9 x * chiW9 x⁻¹), card_altWr]
  have term (a b : A5) :
      chiW9 (diagEl a.val b.val) * chiW9 (diagEl a.val b.val)⁻¹ +
      chiW9 (exchEl a.val b.val) * chiW9 (exchEl a.val b.val)⁻¹ =
      (chiU a * chiU b) * (chiU (a⁻¹ : A5) * chiU (b⁻¹ : A5)) +
      chiU ((a*b) : A5) * chiU ((b⁻¹*a⁻¹) : A5) := by
    rw [diag_inv, exch_inv, nine_diag a.2 b.2, nine_diag (A5.inv_mem a.2) (A5.inv_mem b.2),
      nine_exch, nine_exch]
    rfl
  simp_rw [term]
  rw [norm_sum (fun a : A5 ↦ chiU a) norm_u, card_A5]
  norm_num

theorem one_diag : (1 : Wr) = diagEl (1 : S5) 1 := by
  apply RegularWreathProduct.ext
  · funext i
    simp [diagEl, pairFn]
  · rfl

end Wreath

open Wreath Classes

theorem sec9_1_W9_proof :
    chiW9 1 = 9 ∧ innerOn baseP chiW9 chiW9 = 1 ∧ innerOn altWr chiW9 chiW9 = 1 ∧
    (∀ g ∈ A5, chiU g * chiU g = 1 + chiU g + chiW g) ∧
    (∀ g ∈ A5, sym2Char chiU g = 1 + chiW g) ∧
    (∀ g ∈ A5, extSqChar chiU g = chiU g) := by
  refine ⟨?_, base_norm, alt_norm, ?_, fun _ hg ↦ (u_square_identities hg).2.1,
    fun _ hg ↦ (u_square_identities hg).2.2⟩
  · rw [one_diag, nine_diag A5.one_mem A5.one_mem, valU, reps.1]
    norm_num [u]
  · intro g hg
    nlinarith only [(u_square_identities hg).1]

end IcoWreath

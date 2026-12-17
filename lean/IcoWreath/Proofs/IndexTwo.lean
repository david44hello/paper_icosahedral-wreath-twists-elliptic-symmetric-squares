-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IcoWreath.Defs
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.Tactic.Ring

/-!
# Tensor induction from an index-two subgroup

We compute the characters separately on the subgroup and on its other coset.
The two square identities for binary representations use the same trace formula.
-/

public section

namespace IcoWreath

/-- Tensor induction respects pointwise products. -/
theorem eq8_2_asai_mul_proof {G : Type*} [Group G] (H : Subgroup G) [DecidablePred (· ∈ H)] (s : G)
    (α β : G → ℂ) : asaiChar H s (α * β) = asaiChar H s α * asaiChar H s β := by
  funext g
  by_cases hg : g ∈ H
  · simp only [asaiChar, Pi.mul_apply, ite_eq_left hg]
    exact mul_mul_mul_comm _ _ _ _
  · simp only [asaiChar, Pi.mul_apply, ite_eq_right hg]

/-- The two cross terms in tensor induction of a sum form an induced character. -/
theorem eq8_5_asai_sum_proof {G : Type*} [Group G] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (hH : H.index = 2) (s : G) (hs : s ∉ H) (α β : G → ℂ)
    (hα : ∀ x ∈ H, ∀ h ∈ H, α (x⁻¹ * h * x) = α h)
    (hβ : ∀ x ∈ H, ∀ h ∈ H, β (x⁻¹ * h * x) = β h) :
    asaiChar H s (α + β) =
      asaiChar H s α + asaiChar H s β + ind2Char H s (fun g => α g * β (s⁻¹ * g * s)) := by
  -- Only β is conjugated twice, and s² lies in H for every s.
  have _ := hs
  have _ := hα
  funext g
  by_cases hg : g ∈ H
  · have htwice : β (s⁻¹ * (s⁻¹ * g * s) * s) = β g := by
      rw [show s⁻¹ * (s⁻¹ * g * s) * s = (s ^ 2)⁻¹ * g * s ^ 2 by simp [pow_two, mul_assoc]]
      exact hβ _ (Subgroup.sq_mem_of_index_two hH s) g hg
    simp only [asaiChar, ind2Char, Pi.add_apply, ite_eq_left hg, htwice]
    ring
  · simp only [asaiChar, ind2Char, Pi.add_apply, ite_eq_right hg, add_zero]

private theorem trChar_conj {G : Type*} [Group G] (ρ : G →* GL (Fin 2) ℂ) (x g : G) :
    trChar ρ (x⁻¹ * g * x) = trChar ρ g := by
  unfold trChar
  rw [map_mul, map_mul, map_inv]
  exact Matrix.trace_units_conj' (ρ x) (ρ g)

private theorem trChar_sq {G : Type*} [Group G] (ρ : G →* GL (Fin 2) ℂ) (g : G) :
    trChar ρ (g ^ 2) = trChar ρ g ^ 2 - 2 * detChar ρ g := by
  simp only [trChar, detChar, pow_two, map_mul, Units.val_mul, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- Tensor induction of a restricted binary representation splits into the symmetric
square and the determinant twisted by the sign character. -/
theorem sec8_1c_asai_restriction_proof {G : Type*} [Group G] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (s : G) (ρ : G →* GL (Fin 2) ℂ) :
    asaiChar H s (trChar ρ) = fun g => sym2Char (trChar ρ) g + epsH H g * detChar ρ g := by
  funext g
  simp only [asaiChar, sym2Char, epsH, trChar_conj, trChar_sq]
  split <;> ring

private theorem trOn_sq {G : Type*} [Group G] {H : Subgroup G} (ρ : H →* GL (Fin 2) ℂ)
    {g : G} (hg : g ∈ H) :
    trOn H ρ (g ^ 2) = trOn H ρ g ^ 2 - 2 * detOn H ρ g := by
  unfold trOn detOn
  rw [dite_eq_left (H.pow_mem hg 2), dite_eq_left hg, dite_eq_left hg]
  exact trChar_sq ρ ⟨g, hg⟩

private theorem trOn_conj {G : Type*} [Group G] {H : Subgroup G} (ρ : H →* GL (Fin 2) ℂ)
    {x g : G} (hx : x ∈ H) (hg : g ∈ H) :
    trOn H ρ (x⁻¹ * g * x) = trOn H ρ g := by
  unfold trOn
  rw [dite_eq_left (H.mul_mem (H.mul_mem (H.inv_mem hx) hg) hx), dite_eq_left hg]
  exact trChar_conj ρ ⟨x, hx⟩ ⟨g, hg⟩

/-- The exterior square of an induced binary representation is the sum of its induced
determinant and its tensor induction twisted by the sign character. -/
theorem eq8_10_ext_square_proof {G : Type*} [Group G] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (hH : H.index = 2) (s : G) (hs : s ∉ H) (ρ : H →* GL (Fin 2) ℂ) :
    extSqChar (ind2Char H s (trOn H ρ)) =
      ind2Char H s (detOn H ρ) + epsH H * asaiChar H s (trOn H ρ) := by
  funext g
  have hg₂ := Subgroup.sq_mem_of_index_two hH g
  simp only [extSqChar, ind2Char, epsH, asaiChar, Pi.add_apply, Pi.mul_apply, ite_eq_left hg₂]
  by_cases hg : g ∈ H
  · have hc := (Subgroup.normal_of_index_eq_two hH).conj_mem' g hg s
    simp only [ite_eq_left hg]
    rw [show s⁻¹ * g ^ 2 * s = (s⁻¹ * g * s) ^ 2 by simp [pow_two, mul_assoc],
      trOn_sq ρ hg, trOn_sq ρ hc]
    ring
  · -- Conjugation by s on g² agrees with conjugation by the subgroup element g⁻¹s.
    have hx : g⁻¹ * s ∈ H := (Subgroup.mul_mem_iff_of_index_two hH).2 (by simp [hg, hs])
    simp only [ite_eq_right hg]
    rw [show s⁻¹ * g ^ 2 * s = (g⁻¹ * s)⁻¹ * g ^ 2 * (g⁻¹ * s) by simp [pow_two, mul_assoc],
      trOn_conj ρ hx hg₂]
    ring

end IcoWreath

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IcoWreath.Proofs.Values
public import IcoWreath.Proofs.IndexTwo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The two threes and the sign-corrected binary tensor identity -/

public section
namespace IcoWreath
open Classes Real

theorem u_product {g : S5} (hg : g ∈ A5) :
    chiU g * chiU' g = chiV g + chiW g := by
  rw [valU, valU', valV, valW]
  rw [isEven] at hg
  generalize label g = i at *
  fin_cases i <;> norm_num [u, u', v, w, Real.one_sub_goldenConj] at *

theorem u_odd_square {g : S5} (hg : g ∉ A5) :
    chiU (g ^ 2) = chiV g + chiW g ∧ chiU' (g ^ 2) = chiV g + chiW g := by
  rw [valU, valU', valV, valW, label_sq]
  rw [isEven] at hg
  generalize label g = i at *
  fin_cases i <;> norm_num [squared, u, u', v, w] at *

theorem eq8_1_asai_three_proof (s : S5) (hs : s ∉ A5) :
    (∀ g ∈ A5, chiU (s⁻¹ * g * s) = chiU' g) ∧
    (∀ x : S5, (∀ g ∈ A5, chiU (x⁻¹ * g * x) = chiU g) ↔ x ∈ A5) ∧
    (∀ g ∈ A5, chiU g * chiU' g = chiV g + chiW g) ∧
    (∀ g : S5, asaiChar A5 s chiU g = chiV g + chiW g) ∧
    (∀ g : S5, asaiChar A5 s chiU' g = chiV g + chiW g) := by
  refine ⟨fun g _ ↦ (u_conj s g).trans (ite_eq_right hs), ?_, fun _ hg ↦ u_product hg, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      by_contra h
      have he := hx cyc5 (by rw [isEven, reps.2.2.2.2.2.2.1]; decide)
      rw [u_conj, ite_eq_right h, valU', valU, reps.2.2.2.2.2.2.1] at he
      change 1 - goldenRatio = goldenRatio at he
      linarith [one_lt_goldenRatio]
    · exact fun hx g _ ↦ (u_conj x g).trans (ite_eq_left hx)
  · intro g
    by_cases hg : g ∈ A5
    · rw [asaiChar, ite_eq_left hg, u_conj, ite_eq_right hs, u_product hg]
    · rw [asaiChar, ite_eq_right hg, (u_odd_square hg).1]
  · intro g
    by_cases hg : g ∈ A5
    · rw [asaiChar, ite_eq_left hg, u'_conj, ite_eq_right hs, mul_comm, u_product hg]
    · rw [asaiChar, ite_eq_right hg, (u_odd_square hg).2]

theorem eq8_6_parameter_identity_proof {G : Type*} [Group G] (f : G →* S5)
    [DecidablePred (· ∈ A5.comap f)] (s : G) (hs : f s ∉ A5) (ρ : G →* GL (Fin 2) ℂ) :
    asaiChar (A5.comap f) s (fun g => trChar ρ g * (chiU (f g) : ℂ)) =
      fun g => (sym2Char (trChar ρ) g + epsH (A5.comap f) g * detChar ρ g) *
        ((chiV (f g) + chiW (f g) : ℝ) : ℂ) := by
  let U : G → ℂ := fun g ↦ chiU (f g)
  have hU (g : G) : asaiChar (A5.comap f) s U g =
      ((chiV (f g) + chiW (f g) : ℝ) : ℂ) := by
    rw [← (eq8_1_asai_three_proof (f s) hs).2.2.2.1]
    simp only [asaiChar, U, Subgroup.mem_comap, map_mul, map_inv, map_pow,
      apply_ite Complex.ofReal, Complex.ofReal_mul]
  change asaiChar (A5.comap f) s (trChar ρ * U) = _
  rw [eq8_2_asai_mul_proof, sec8_1c_asai_restriction_proof]
  exact funext fun g ↦ congrArg (_ * ·) (hU g)

theorem u_square_identities {g : S5} (hg : g ∈ A5) :
    chiU g ^ 2 - chiU g - 1 = chiW g ∧
    sym2Char chiU g = 1 + chiW g ∧ extSqChar chiU g = chiU g := by
  simp only [sym2Char, extSqChar, valU, valW, label_sq]
  rw [isEven] at hg
  generalize label g = i at *
  fin_cases i <;> norm_num [squared, u, w] at * <;>
    constructor <;> try constructor
  all_goals
    have hφ := Real.goldenRatio_sq
    unfold Real.goldenRatio at *
    nlinarith only [hφ]

end IcoWreath

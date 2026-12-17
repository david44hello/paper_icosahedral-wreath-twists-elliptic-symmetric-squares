-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IcoWreath.Proofs.Tensor
public import IcoWreath.Proofs.Coordinates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Character inner products and the two power averages -/

public section
noncomputable section
namespace IcoWreath
open Classes Real

private def row (i : Fin 5) : Fin 8 → ℝ := ![fun _ ↦ 1,u,u',v,w] i

private theorem eval_row (i : Fin 5) (g : S5) :
    ![fun _ ↦ 1,chiU,chiU',chiV,chiW] i g = row i (label g) := by
  fin_cases i
  · rfl
  · exact valU g
  · exact valU' g
  · exact valV g
  · exact valW g

set_option maxHeartbeats 1800000 in
private theorem table_orthogonal (i j : Fin 5) :
    innerOn A5 (![fun _ => 1, chiU, chiU', chiV, chiW] i)
      (![fun _ => 1, chiU, chiU', chiV, chiW] j) = if i = j then 1 else 0 := by
  simp only [innerOn, eval_row, label_inv, card_A5]
  rw [sum_A5 (fun t ↦ row i t * row j t)]
  have hφ := Real.goldenRatio_sq
  fin_cases i <;> fin_cases j <;> norm_num [row,u,u',v,w] <;>
    unfold Real.goldenRatio at * <;> nlinarith only [hφ]

theorem sec8_1_characters_proof :
    innerG S5 chiV chiV = 1 ∧ innerG S5 (sym2Char chiV) (fun _ => 1) = 1 ∧
    innerG S5 (sym2Char chiV) chiV = 1 ∧ innerG S5 chiW chiW = 1 ∧ chiW 1 = 5 ∧
    ∀ i j : Fin 5,
      innerOn A5 (![fun _ => 1, chiU, chiU', chiV, chiW] i)
          (![fun _ => 1, chiU, chiU', chiV, chiW] j) = if i = j then 1 else 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, table_orthogonal⟩
  · simp only [innerG, valV, label_inv, card_S5]
    rw [sum_S5 (fun i ↦ v i * v i)]
    norm_num [v]
  · simp only [innerG, sym2Char, valV, label_sq, card_S5, mul_one]
    rw [sum_S5 (fun i ↦ (v i ^ 2 + v (squared i)) / 2)]
    norm_num [v,squared]
  · simp only [innerG, sym2Char, valV, label_inv, label_sq, card_S5]
    rw [sum_S5 (fun i ↦ (v i ^ 2 + v (squared i)) / 2 * v i)]
    norm_num [v,squared]
  · simp only [innerG, valW, label_inv, card_S5]
    rw [sum_S5 (fun i ↦ w i * w i)]
    norm_num [w]
  · rw [valW, reps.1]
    rfl

private theorem cubic_at_root (x : ℝ) (hx : x^2 = x+1) : (1+x) * (x-1)^2 = 1 := by
  rw [add_comm, ← hx, ← mul_pow, show x*(x-1) = 1 by nlinarith, one_pow]

theorem sec8_3a_averages_proof :
    ((Finset.univ.filter fun g : S5 => sig g = (1, 5)).card,
      (Finset.univ.filter fun g : S5 => sig g = (2, 2)).card,
      (Finset.univ.filter fun g : S5 => InClass5A g).card,
      (Finset.univ.filter fun g : S5 => InClass5B g).card) = (15, 20, 12, 12) ∧
    (60 : ℝ)⁻¹ * ∑ g : A5, (1 + chiU g) * (chiU g - 1) ^ 2 = 1 ∧
    (60 : ℝ)⁻¹ * ∑ g : A5, (chiU g ^ 2 - chiU g - 1) ^ 2 = 1 ∧
    ∀ g ∈ A5, chiU g ^ 2 - chiU g - 1 = chiW g := by
  refine ⟨?_, ?_, ?_, fun _ hg ↦ (u_square_identities hg).1⟩
  · simp only [sig_label, type_dbl, type_three, fiveA, fiveB, count]
    rfl
  · simp only [valU]
    rw [sum_A5 (fun i ↦ (1 + u i) * (u i - 1) ^ 2)]
    have ha : (1 + u 3) * (u 3 - 1)^2 = 1 := cubic_at_root _ goldenRatio_sq
    have hb : (1 + u 4) * (u 4 - 1)^2 = 1 := by
      change (1 + (1-goldenRatio)) * (1-goldenRatio-1)^2 = 1
      rw [one_sub_goldenConj]
      exact cubic_at_root _ goldenConj_sq
    rw [ha, hb]
    norm_num [u]
  · have he (g : A5) : chiU g ^ 2 - chiU g - 1 = chiW g :=
      (u_square_identities g.2).1
    simp_rw [he, valW]
    rw [sum_A5 (fun i ↦ w i ^ 2)]
    norm_num [w]

end IcoWreath

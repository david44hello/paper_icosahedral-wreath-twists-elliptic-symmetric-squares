-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IcoWreath.Proofs.Values
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Indicator functions and the remaining direction on the odd classes -/

public section
namespace IcoWreath
open Classes Real

theorem sec8_9_fivecycle_span_proof :
    (∀ g : S5, sig g = (0, 0) → chiW g = 0) ∧
    (∃ c : Fin 4 → ℝ, ∀ g ∈ A5, (if InClass5A g then (1 : ℝ) else 0) =
      c 0 + c 1 * chiU g + c 2 * chiU' g + c 3 * chiV g) ∧
    (∃ c : Fin 4 → ℝ, ∀ g ∈ A5, (if InClass5B g then (1 : ℝ) else 0) =
      c 0 + c 1 * chiU g + c 2 * chiU' g + c 3 * chiV g) := by
  refine ⟨?_, ⟨![1/5,goldenRatio/5,(1-goldenRatio)/5,-1/5], ?_⟩,
    ⟨![1/5,(1-goldenRatio)/5,goldenRatio/5,-1/5], ?_⟩⟩
  · intro g hg
    rw [sig_label, type_five] at hg
    rw [valW]
    rcases hg with h | h <;> rw [h] <;> rfl
  all_goals
    intro g hg
    rw [isEven] at hg
    simp only [fiveA, fiveB, valU, valU', valV]
    generalize label g = i at *
    fin_cases i <;> norm_num [u, u', v] at * <;> nlinarith only [Real.goldenRatio_sq]

theorem eq8_13_odd_classes_proof :
    ((Finset.univ.filter fun g : S5 => sig g = (3, 5)).card,
      (Finset.univ.filter fun g : S5 => sig g = (1, 1)).card,
      (Finset.univ.filter fun g : S5 => sig g = (0, 2)).card) = (10, 30, 20) ∧
    (chiV tr2, chiV cyc4, chiV cyc32) = (2, 0, -1) ∧
    (chiW tr2, chiW cyc4, chiW cyc32) = (1, -1, 1) ∧
    (∀ f : Fin 3 → ℝ,
      (10 * f 0 + 30 * f 1 + 20 * f 2 = 0 ∧ 10 * f 0 * 2 + 30 * f 1 * 0 + 20 * f 2 * (-1) = 0) ↔
        ∃ c : ℝ, f = ![c, -c, c]) ∧
    (∀ f : Fin 3 → ℝ, ∃ a b c : ℝ, f = a • ![1, 1, 1] + b • ![2, 0, -1] + c • ![1, -1, 1]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [sig_label, type_two, type_four, type_six, count]
    rfl
  · simp only [valV, reps]
    rfl
  · simp only [valW, reps]
    rfl
  · intro f
    constructor
    · rintro ⟨h,k⟩
      refine ⟨f 0, ?_⟩
      funext i
      fin_cases i <;> norm_num <;> linarith
    · rintro ⟨c,rfl⟩
      norm_num
      constructor <;> ring
  · intro f
    refine ⟨(f 0 + 3*f 1 + 2*f 2)/6, (f 0 - f 2)/3, (f 0 - 3*f 1 + 2*f 2)/6, ?_⟩
    funext i
    fin_cases i <;> norm_num <;> ring

end IcoWreath

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IcoWreath.Proofs.Classes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

/-! # Evaluation and summation by class -/

@[expose] public section
noncomputable section
namespace IcoWreath
namespace Classes
open Real

def v : Fin 8 → ℝ := ![4,0,1,-1,-1,2,0,-1]
def w : Fin 8 → ℝ := ![5,1,-1,0,0,1,-1,1]
def u : Fin 8 → ℝ := ![3,-1,0,goldenRatio,1-goldenRatio,0,0,0]
def u' : Fin 8 → ℝ := ![3,-1,0,1-goldenRatio,goldenRatio,0,0,0]

theorem type_dbl : ∀ i, signature i = (1,5) ↔ i = 1 := by decide +kernel
theorem type_three : ∀ i, signature i = (2,2) ↔ i = 2 := by decide +kernel
theorem type_two : ∀ i, signature i = (3,5) ↔ i = 5 := by decide +kernel
theorem type_four : ∀ i, signature i = (1,1) ↔ i = 6 := by decide +kernel
theorem type_six : ∀ i, signature i = (0,2) ↔ i = 7 := by decide +kernel
theorem type_five : ∀ i, signature i = (0,0) ↔ i = 3 ∨ i = 4 := by decide +kernel
theorem type_one : ∀ g : S5, g = 1 ↔ label g = 0 := by decide +kernel

theorem valV (g : S5) : chiV g = v (label g) := by
  rw [chiV, fix_label]
  generalize label g = i
  fin_cases i <;> norm_num [fixed, v]

theorem valW (g : S5) : chiW g = w (label g) := by
  rw [chiW, sym2Char, valV, valV, label_sq]
  generalize label g = i
  fin_cases i <;> norm_num [v,w,squared]

theorem valU (g : S5) : chiU g = u (label g) := by
  simp only [chiU, type_one g, sig_label, type_dbl, type_three, fiveA, fiveB]
  generalize label g = i
  fin_cases i <;> norm_num [u]

theorem valU' (g : S5) : chiU' g = u' (label g) := by
  simp only [chiU', type_one g, sig_label, type_dbl, type_three, fiveA, fiveB]
  generalize label g = i
  fin_cases i <;> norm_num [u']

theorem u_conj (x g : S5) :
    chiU (x⁻¹ * g * x) = if x ∈ A5 then chiU g else chiU' g := by
  rw [valU, valU, valU', label_conj]
  split
  · rfl
  · generalize label g = i
    fin_cases i <;> rfl

theorem u'_conj (x g : S5) :
    chiU' (x⁻¹ * g * x) = if x ∈ A5 then chiU' g else chiU g := by
  rw [valU', valU', valU, label_conj]
  split
  · rfl
  · generalize label g = i
    fin_cases i <;> rfl

theorem zero_odd {g : S5} (h : g ∉ A5) : chiU g = 0 ∧ chiU' g = 0 := by
  rw [valU, valU']
  rw [isEven] at h
  generalize label g = i at *
  fin_cases i <;> norm_num [u, u'] at *

theorem sum_S5 (p : Fin 8 → ℝ) :
    ∑ g : S5, p (label g) =
    p 0 + 15*p 1 + 20*p 2 + 12*p 3 + 12*p 4 + 10*p 5 + 30*p 6 + 20*p 7 := by
  rw [← Finset.sum_fiberwise Finset.univ label]
  have he (i : Fin 8) :
      (∑ g : S5 with label g = i, p (label g)) = (weight i : ℝ) * p i := by
    calc
      _ = ∑ g : S5 with label g = i, p i :=
        Finset.sum_congr rfl fun _ hg ↦ congrArg p (Finset.mem_filter.mp hg).2
      _ = _ := by rw [Finset.sum_const, count, nsmul_eq_mul]
  simp_rw [he]
  norm_num [Fin.sum_univ_succ, weight, add_assoc]

theorem sum_A5 (p : Fin 8 → ℝ) :
    ∑ g : A5, p (label g) = p 0 + 15*p 1 + 20*p 2 + 12*p 3 + 12*p 4 := by
  have he := Finset.sum_subtype (p := fun g ↦ g ∈ A5) (F := inferInstanceAs (Fintype A5))
    (Finset.univ.filter fun g ↦ g ∈ A5) (by simp) (fun g ↦ p (label g))
  rw [← he, Finset.sum_filter]
  simp_rw [isEven]
  simpa only [show (0:Fin 8) < 5 by decide, show (1:Fin 8) < 5 by decide,
    show (2:Fin 8) < 5 by decide, show (3:Fin 8) < 5 by decide, show (4:Fin 8) < 5 by decide,
    show ¬(5:Fin 8) < 5 by decide, show ¬(6:Fin 8) < 5 by decide, show ¬(7:Fin 8) < 5 by decide,
    ↓reduceIte, mul_zero, add_zero] using sum_S5 (fun i ↦ if i < 5 then p i else 0)

theorem reps :
    label 1 = 0 ∧ label tr2 = 5 ∧ label dbl = 1 ∧ label cyc3 = 2 ∧
    label cyc32 = 7 ∧ label cyc4 = 6 ∧ label cyc5 = 3 ∧ label (cyc5 ^ 2) = 4 :=
  ⟨label_rep 0, label_rep 5, label_rep 1, label_rep 2, label_rep 7, label_rep 6,
    label_rep 3, label_rep 4⟩

end Classes
open Classes Real

theorem sec8_table_values_proof :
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
        (3, -1, 0, 1 - goldenRatio, goldenRatio) := by
  refine ⟨isConj_sig, ?_, ?_⟩
  · simp only [sig_label, reps]
    rfl
  simp only [valV, valW, valU, valU', reps]
  exact ⟨rfl,rfl,rfl,rfl⟩

end IcoWreath

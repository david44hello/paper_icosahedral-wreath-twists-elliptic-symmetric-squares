-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IcoWreath.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-!
# Sign spectra, double transpositions and sample moments
-/

public section

open scoped BigOperators
open Filter

namespace IcoWreath

private theorem fixCount_add_cycleType_sum (g : S5) : fixCount g + g.cycleType.sum = 5 := by
  rw [Equiv.Perm.sum_cycleType, fixCount, Equiv.Perm.support,
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

open Equiv.Perm in
private theorem sig_double_iff (g : S5) : sig g = (1, 5) ↔ g.cycleType = {2, 2} := by
  rw [sig, Prod.mk.injEq, ← sq]
  have hsize := fixCount_add_cycleType_sum g
  constructor
  · rintro ⟨hfix, hfix₂⟩
    have hsq : g ^ 2 = 1 := by
      have hsize₂ := fixCount_add_cycleType_sum (g ^ 2)
      rw [← support_eq_empty_iff, ← Finset.card_eq_zero, ← sum_cycleType]
      omega
    have hrep := cycleType_of_pow_prime_eq_one hsq
    rw [hrep, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hsize
    have hcard : g.cycleType.card = 2 := by omega
    rw [hrep, hcard]
    rfl
  · intro hg
    have hsq : g ^ 2 = 1 := by
      rw [pow_prime_eq_one_iff, hg]
      simp
    rw [hsq]
    simp [hg] at hsize
    exact ⟨by omega, by simp [fixCount]⟩

open Equiv Equiv.Perm in
/-- Products of two double transpositions generate the alternating group on five letters. -/
theorem sec8_6a_generation_proof :
    Subgroup.closure {g : S5 | ∃ x y : S5, sig x = (1, 5) ∧ sig y = (1, 5) ∧ g = x * y} = A5 := by
  simp only [sig_double_iff]
  have hgen : Subgroup.closure {g : S5 | g.cycleType = {2, 2}} = A5 :=
    closure_cycleType_eq_two_two_eq_alternatingGroup (by simp [Nat.card_eq_fintype_card])
  rw [← hgen]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨x, y, hx, hy, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.subset_closure hx) (Subgroup.subset_closure hy)
  · apply Subgroup.closure_mono
    intro g hg
    change g.cycleType = {2, 2} at hg
    -- The three nonidentity elements of the Klein four fixing the last letter.
    let a : S5 := swap 0 1 * swap 2 3
    let b : S5 := swap 0 2 * swap 1 3
    let c : S5 := swap 0 3 * swap 1 2
    have ha : a.cycleType = {2, 2} := cycleType_swap_mul_swap_of_nodup (by decide)
    have hb : b.cycleType = {2, 2} := cycleType_swap_mul_swap_of_nodup (by decide)
    have hc : c.cycleType = {2, 2} := cycleType_swap_mul_swap_of_nodup (by decide)
    have hbc : b * c = a := by
      apply Equiv.ext
      unfold a b c
      decide
    obtain ⟨s, hs⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr (ha.trans hg.symm))
    refine ⟨s * b * s⁻¹, s * c * s⁻¹, cycleType_conj.trans hb, cycleType_conj.trans hc, ?_⟩
    rw [conj_mul, hbc, hs]

/-- The three sign patterns give the stated trace differences. In each case a zero
difference uniquely determines the trace. -/
theorem sec8_3c_spectra_proof :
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
      (((1 + ∑ i, t i) ^ 2 - (1 + ∑ i, t i)) - (1 ^ 2 - 1) = 0 → 1 + ∑ i, t i = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rw [Fin.prod_univ_five, Fin.sum_univ_five]
    rcases he 0, he 1, he 2, he 3, he 4 with
      ⟨h₀ | h₀, h₁ | h₁, h₂ | h₂, h₃ | h₃, h₄ | h₄⟩ <;>
      rw [h₀, h₁, h₂, h₃, h₄] <;> decide
  · intro e he
    rw [Fin.prod_univ_three, Fin.sum_univ_three]
    rcases he 0, he 1, he 2 with ⟨h₀ | h₀, h₁ | h₁, h₂ | h₂⟩ <;>
      rw [h₀, h₁, h₂] <;> decide
  · intro t ht
    rw [Fin.sum_univ_two]
    rcases ht 0, ht 1 with ⟨h₀ | h₀, h₁ | h₁⟩ <;> rw [h₀, h₁] <;> decide

section

variable {ι : Type*} {S : ℕ → Finset ι} {f g : ι → ℝ} {a : ℝ}

private theorem mean_const (hne : ∀ᶠ n in atTop, (S n).Nonempty) (c : ℝ) :
    MeanTendsto S (fun _ => c) c := by
  refine tendsto_const_nhds.congr' (hne.mono ?_)
  intro n hn
  have hcard : ((S n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.card_pos.ne'
  simp only [sampleMean, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]

private theorem MeanTendsto.add_vanishing (hf : MeanTendsto S f a) (hg : MeanTendsto S g 0) :
    MeanTendsto S (fun v => f v + g v) a := by
  unfold MeanTendsto at *
  simpa only [sampleMean, Finset.sum_add_distrib, add_div, add_zero] using hf.add hg

private theorem MeanTendsto.scale_zero (hf : MeanTendsto S f 0) (c : ℝ) :
    MeanTendsto S (fun v => c * f v) 0 := by
  unfold MeanTendsto at *
  simpa only [sampleMean, ← Finset.mul_sum, mul_div_assoc, mul_zero] using hf.const_mul c

private theorem MeanTendsto.congr (hf : MeanTendsto S f a) (h : ∀ v, f v = g v) :
    MeanTendsto S g a := by
  rwa [← funext h]

end

/-- Vanishing means of the linear and centered quadratic terms give the limiting
means of `x + y`, its square and `2 + x y`. -/
theorem sec8_9_split_moments_proof {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hne : ∀ᶠ n in atTop, (S n).Nonempty)
    (h10 : MeanTendsto S x 0) (h01 : MeanTendsto S y 0)
    (h20 : MeanTendsto S (fun v => x v ^ 2 - 1) 0) (h02 : MeanTendsto S (fun v => y v ^ 2 - 1) 0)
    (h11 : MeanTendsto S (fun v => x v * y v) 0) :
    MeanTendsto S (fun v => x v + y v) 0 ∧ MeanTendsto S (fun v => (x v + y v) ^ 2) 2 ∧
    MeanTendsto S (fun v => 2 + x v * y v) 2 := by
  have h₂ := mean_const hne 2
  refine ⟨h10.add_vanishing h01, ?_, h₂.add_vanishing h11⟩
  have h := (h₂.add_vanishing h20).add_vanishing h02
  apply (h.add_vanishing (h11.scale_zero 2)).congr
  intro v
  ring

/-- The additional mixed moments determine the limiting means of
`(x + y)(2 + x y)` and `(2 + x y)²` on five-cycle classes. -/
theorem sec8_9_fivecycle_moments_proof {ι : Type*} (S : ℕ → Finset ι) (x y : ι → ℝ)
    (hne : ∀ᶠ n in atTop, (S n).Nonempty)
    (h10 : MeanTendsto S x 0) (h01 : MeanTendsto S y 0)
    (h20 : MeanTendsto S (fun v => x v ^ 2 - 1) 0) (h02 : MeanTendsto S (fun v => y v ^ 2 - 1) 0)
    (h11 : MeanTendsto S (fun v => x v * y v) 0)
    (h21 : MeanTendsto S (fun v => (x v ^ 2 - 1) * y v) 0)
    (h12 : MeanTendsto S (fun v => x v * (y v ^ 2 - 1)) 0)
    (h22 : MeanTendsto S (fun v => (x v ^ 2 - 1) * (y v ^ 2 - 1)) 0) :
    MeanTendsto S (fun v => (x v + y v) * (2 + x v * y v)) 0 ∧
    MeanTendsto S (fun v => (2 + x v * y v) ^ 2) 5 := by
  constructor
  · have h := (h10.add_vanishing h01).scale_zero 3
    apply (h.add_vanishing (h21.add_vanishing h12)).congr
    intro v
    ring
  · have h₅ := mean_const hne 5
    have h := (h₅.add_vanishing h20).add_vanishing h02
    apply (h.add_vanishing ((h11.scale_zero 4).add_vanishing h22)).congr
    intro v
    ring

end IcoWreath

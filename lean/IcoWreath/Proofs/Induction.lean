-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IcoWreath.Proofs.WreathNorm
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Induction from the alternating to the symmetric wreath product

We sum the induction formula over both coordinates and the two choices
of the swap. On the exchanging coset the first coordinate condition
selects half of the second-coordinate summation. The remaining parity
condition is already encoded by the vanishing of the three on odd permutations.
-/

public section
noncomputable section
namespace IcoWreath
namespace Wreath
open Classes

def both (g : S5) := chiU g + chiU' g

private theorem both_comm (a b : S5) : both (b*a) = both (a*b) := by
  have hc : b*a = a⁻¹ * (a*b) * a := by group
  rw [hc, both, both, u_conj, u'_conj]
  split <;> first | rfl | exact add_comm _ _

private theorem conjugate_sum (g : S5) :
    ∑ r : S5, chiU (r⁻¹*g*r) = 60 * both g := by
  have he : (Finset.univ.filter fun x : S5 ↦ x ∈ A5).card = 60 := by
    rw [← Fintype.card_subtype]
    exact card_A5
  have ho : (Finset.univ.filter fun x : S5 ↦ x ∉ A5).card = 60 := by
    have ha := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : S5 ↦ x ∈ A5)
    rw [Finset.card_univ, card_S5, he] at ha
    omega
  simp_rw [u_conj]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, he, ho, both, mul_add]
  norm_num [nsmul_eq_mul]

private theorem even_sum (a : S5) (z : ℝ) :
    ∑ t : S5, (if a * t ∈ A5 then z else 0) = 60 * z := by
  have he : (Finset.univ.filter fun x : S5 ↦ x ∈ A5).card = 60 := by
    rw [← Fintype.card_subtype]
    exact card_A5
  refine (Equiv.sum_comp (Equiv.mulLeft a) (fun t ↦ if t ∈ A5 then z else 0)).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, he]
  norm_num [nsmul_eq_mul]

private def restricted (g : Wr) := if g ∈ altWr then chiW9 g else 0

private theorem restricted_diag (a b : S5) :
    restricted (diagEl a b) = chiU a * chiU b := by
  unfold restricted
  by_cases ha : a ∈ A5
  · by_cases hb : b ∈ A5
    · rw [ite_eq_left ((alt_diag_iff _ _).mpr ⟨ha,hb⟩), nine_diag ha hb]
    · simp only [alt_diag_iff, hb, and_false, ↓reduceIte, (zero_odd hb).1, mul_zero]
  · simp only [alt_diag_iff, ha, false_and, ↓reduceIte, (zero_odd ha).1, zero_mul]

private theorem restricted_exch (a b : S5) :
    restricted (exchEl a b) = if a ∈ A5 then chiU (a*b) else 0 := by
  simp only [restricted, alt_exch_iff, nine_exch]
  by_cases ha : a ∈ A5
  · by_cases hb : b ∈ A5
    · simp only [ha, hb, and_self, ↓reduceIte]
    · have h : a*b ∉ A5 := fun he ↦ hb ((A5.mul_mem_cancel_left ha).mp he)
      simp only [ha, hb, (zero_odd h).1, and_false, ↓reduceIte]
  · simp only [ha, false_and, ↓reduceIte]

private theorem induction_sum (g : Wr) :
    chiW36 g = (7200:ℝ)⁻¹ *
      ∑ r : S5, ∑ t : S5,
        (restricted ((diagEl r t)⁻¹ * g * diagEl r t) +
         restricted ((exchEl r t)⁻¹ * g * exchEl r t)) := by
  unfold chiW36 indChar
  rw [card_altWr, Nat.cast_ofNat]
  unfold restricted
  rw [sum_wr]

theorem induced_diag (a b : S5) : chiW36 (diagEl a b) = both a * both b := by
  have term (r t : S5) :
      restricted ((diagEl r t)⁻¹ * diagEl a b * diagEl r t) +
      restricted ((exchEl r t)⁻¹ * diagEl a b * exchEl r t) =
      chiU (r⁻¹*a*r) * (2 * chiU (t⁻¹*b*t)) := by
    rw [diag_inv, diag_diag, diag_diag, exch_inv, exch_diag, exch_exch,
      restricted_diag, restricted_diag]
    ring
  rw [induction_sum]
  simp_rw [term, ← Finset.mul_sum, conjugate_sum]
  rw [← Finset.sum_mul, conjugate_sum]
  ring

private def part (a b r t : S5) : ℝ :=
  if r⁻¹*a*t ∈ A5 then chiU (r⁻¹*(a*b)*r) else 0

private theorem part_sum (a b : S5) :
    ∑ r : S5, ∑ t : S5, part a b r t = 60 * (60 * both (a*b)) := by
  unfold part
  simp_rw [even_sum]
  rw [← Finset.mul_sum, conjugate_sum]

theorem induced_exch (a b : S5) : chiW36 (exchEl a b) = both (a*b) := by
  have term (r t : S5) :
      restricted ((diagEl r t)⁻¹ * exchEl a b * diagEl r t) +
      restricted ((exchEl r t)⁻¹ * exchEl a b * exchEl r t) =
      part a b r t + part b a t r := by
    rw [diag_inv, diag_exch, exch_diag, exch_inv, exch_exch, diag_exch,
      restricted_exch, restricted_exch, part, part,
      show r⁻¹*a*t*(t⁻¹*b*r) = r⁻¹*(a*b)*r by group,
      show t⁻¹*b*r*(r⁻¹*a*t) = t⁻¹*(b*a)*t by group]
  rw [induction_sum]
  simp_rw [term, Finset.sum_add_distrib]
  rw [part_sum, Finset.sum_comm, part_sum, both_comm a b]
  ring

private theorem norm_both : ∑ a : S5, both a * both a⁻¹ = (Fintype.card S5 : ℝ) := by
  simp only [both, valU, valU', label_inv, card_S5]
  rw [sum_S5 (fun i ↦ (u i + u' i) * (u i + u' i))]
  norm_num [u,u']

theorem full_norm : innerG Wr chiW36 chiW36 = 1 := by
  unfold innerG
  rw [sum_wr, card_wr]
  simp_rw [diag_inv, exch_inv, induced_diag, induced_exch]
  rw [norm_sum both norm_both, card_S5]
  norm_num

end Wreath

open Wreath Classes

theorem sec9_2_W36_proof :
    altWr.index = 4 ∧ chiW36 1 = 36 ∧ innerG Wr chiW36 chiW36 = 1 ∧
    ∀ a b : S5, chiW36 (exchEl a b) =
      if a * b ∈ A5 then chiU (a * b) + chiU' (a * b) else 0 := by
  refine ⟨?_, ?_, full_norm, ?_⟩
  · have h := altWr.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_altWr, card_wr] at h
    exact Nat.eq_of_mul_eq_mul_right (show 0 < 7200 by decide) h
  · rw [one_diag, induced_diag, both, valU, valU', reps.1]
    norm_num [u,u']
  · intro a b
    rw [induced_exch, both]
    split
    · rfl
    · rename_i h
      rw [(zero_odd h).1, (zero_odd h).2, zero_add]

end IcoWreath

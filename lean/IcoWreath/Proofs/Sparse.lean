-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IcoWreath.Proofs.Landau
public import IcoWreath.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Exceptional places in the symmetric five -/

open Filter Topology PositiveComparison
open scoped ComplexOrder

namespace IcoWreath

/- In particular the second algebraic root of the comparison cannot
contribute an undetected discrepancy. -/
private theorem trace_dichotomy {a r : ℝ} (h : TracePair a r) :
    (a = r ∧ traceGap a r = 0) ∨ (a ≠ r ∧ 2 ≤ traceGap a r) := by
  rcases h with rfl | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl | rfl | rfl⟩ <;> norm_num [traceGap]


private theorem subsum_bound {ι : Type*} (q : ι → ℕ) (hq : ∀ v, 2 ≤ q v)
    (fib : ℕ → Finset (ι × ℕ)) (hfib : ∀ n v k, (v, k) ∈ fib n ↔ 0 < k ∧ q v ^ k = n)
    (a r : ι → ℕ → ℝ) (h : ∀ v k, 0 < k → TracePair (a v k) (r v k))
    (β : ℝ) (t : Finset ι) (n : ℕ) :
    (∑ v ∈ t with q v = n, if a v 1 = r v 1 then (0 : ℝ) else (q v : ℝ) ^ (-β)) ≤
      ‖LSeries.term (fun m ↦ (logCoeff fib a r m : ℂ)) β n‖ := by
  classical
  have hnn (m : ℕ) (vk : ι × ℕ) (hvk : vk ∈ fib m) :
      0 ≤ traceGap (a vk.1 vk.2) (r vk.1 vk.2) / vk.2 := by
    have ht := trace_dichotomy (h vk.1 vk.2 ((hfib m _ _).mp hvk).1)
    apply div_nonneg _ (Nat.cast_nonneg _)
    rcases ht with ⟨_, he⟩ | ⟨_, he⟩ <;> linarith
  rw [LSeries.norm_term_eq]
  split_ifs with hz
  · have hempty : (t.filter fun v ↦ q v = n) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      have := (Finset.mem_filter.mp hv).2
      have hqv := hq v
      omega
    rw [hempty, Finset.sum_empty]
  have hpos : 0 ≤ logCoeff fib a r n := Finset.sum_nonneg (hnn n)
  rw [Complex.norm_of_nonneg hpos, Complex.ofReal_re, logCoeff, Finset.sum_div]
  let emb : ι ↪ ι × ℕ := ⟨fun v ↦ (v, 1), fun _ _ he ↦ congrArg Prod.fst he⟩
  have hsub : (t.filter fun v ↦ q v = n).map emb ⊆ fib n := by
    intro vk hvk
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hvk
    exact (hfib n v 1).mpr ⟨by decide, by simpa using (Finset.mem_filter.mp hv).2⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun vk hvk _ ↦ div_nonneg (hnn n vk hvk) (by positivity)))
  rw [Finset.sum_map]
  apply Finset.sum_le_sum
  intro v hv
  change (if a v 1 = r v 1 then 0 else (q v : ℝ) ^ (-β)) ≤
    traceGap (a v 1) (r v 1) / ((1 : ℕ) : ℝ) / (n : ℝ) ^ β
  rw [Nat.cast_one, div_one, (Finset.mem_filter.mp hv).2]
  rcases trace_dichotomy (h v 1 (by decide)) with ⟨he, ht⟩ | ⟨he, ht⟩
  · simp [he, traceGap]
  · rw [ite_eq_right he, Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

public section

/-- Assuming the prime-power trace alternatives and the right-hand
logarithm with analytic continuation through one, the exceptional
first powers have a convergent inverse-norm sum below one. -/
theorem sec8_3c_sparse_exceptions_proof {ι : Type*} (q : ι → ℕ) (hq : ∀ v, 2 ≤ q v)
    (fib : ℕ → Finset (ι × ℕ)) (hfib : ∀ n v k, (v, k) ∈ fib n ↔ 0 < k ∧ q v ^ k = n)
    (a r : ι → ℕ → ℝ) (h : ∀ v k, 0 < k → TracePair (a v k) (r v k))
    (hs : ∀ z : ℂ, 1 < z.re → LSeriesSummable (fun n => (logCoeff fib a r n : ℂ)) z)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 1)
    (he : ∀ᶠ z in nhds (1 : ℂ), 1 < z.re → f z = LSeries (fun n => (logCoeff fib a r n : ℂ)) z) :
    ∃ β : ℝ, 1 / 2 < β ∧ β < 1 ∧
      Summable (fun v => if a v 1 = r v 1 then (0 : ℝ) else (q v : ℝ) ^ (-β)) := by
  have hpos (n : ℕ) : 0 ≤ logCoeff fib a r n := by
    apply Finset.sum_nonneg
    intro vk hvk
    have ht := trace_dichotomy (h vk.1 vk.2 ((hfib n _ _).mp hvk).1)
    apply div_nonneg _ (Nat.cast_nonneg _)
    rcases ht with ⟨_, hh⟩ | ⟨_, hh⟩ <;> linarith
  have hc : 0 ≤ fun n ↦ (logCoeff fib a r n : ℂ) := by
    intro n
    exact Complex.nonneg_iff.mpr ⟨hpos n, rfl⟩
  obtain ⟨β, hb, hb', hs'⟩ := positive_series_extension _ hc hs f hf he
  refine ⟨β, hb, hb', ?_⟩
  let g := fun n ↦ ‖LSeries.term (fun m ↦ (logCoeff fib a r m : ℂ)) β n‖
  have hg : Summable g := Summable.norm hs'
  apply summable_of_sum_le (c := ∑' n, g n)
  · intro v
    change 0 ≤ if a v 1 = r v 1 then (0 : ℝ) else (q v : ℝ) ^ (-β)
    split <;> positivity
  intro t
  rw [← Finset.sum_fiberwise_of_maps_to (g := q) (t := t.image q)
    (fun v hv ↦ Finset.mem_image_of_mem q hv)]
  exact (Finset.sum_le_sum (fun n _ ↦ subsum_bound q hq fib hfib a r h β t n)).trans
    (hg.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _))


end
end IcoWreath

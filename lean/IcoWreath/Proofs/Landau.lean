-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Analysis.Complex.Positivity
import Mathlib.Tactic.Linarith

/-!
# A local positive-series argument for the comparison near one

Subtract an arbitrary finite subsum before applying Taylor positivity to the
reflected tail. The resulting bound on the subsum is uniform in the cutoff.
-/

open Complex Filter Topology
open scoped ComplexOrder

namespace PositiveComparison

private theorem reflected_nonneg {g : ℂ → ℂ} {x y r : ℝ}
    (hd : DifferentiableOn ℂ g (Metric.ball (x : ℂ) r))
    (hder : ∀ n : ℕ, 0 ≤ (-1) ^ n * iteratedDeriv n g (x : ℂ))
    (hyx : y ≤ x) (hy : (y : ℂ) ∈ Metric.ball (x : ℂ) r) :
    0 ≤ g y := by
  have hneg : DifferentiableOn ℂ (fun z ↦ g (-z)) (Metric.ball (-(x : ℂ)) r) := by
    apply hd.comp differentiable_neg.differentiableOn
    intro z hz
    simpa only [neg_neg, Metric.mem_ball, dist_neg_neg] using
      (show dist (-z) (- -(x : ℂ)) < r by rw [dist_neg_neg]; exact hz)
  have hpos := hneg.nonneg_of_iteratedDeriv_nonneg
    (fun n ↦ by simpa only [iteratedDeriv_comp_neg, neg_neg, smul_eq_mul] using hder n)
    (neg_le_neg (show (y : ℂ) ≤ x by exact_mod_cast hyx))
    (by simpa only [Metric.mem_ball, dist_neg_neg] using hy)
  simpa only [neg_neg] using hpos

private theorem finite_bound {a : ℕ → ℂ} (ha : 0 ≤ a)
    {x y r : ℝ} (hx : 1 < x) (hyx : y ≤ x) (hy : (y : ℂ) ∈ Metric.ball (x : ℂ) r)
    (hs : ∀ z : ℂ, 1 < z.re → LSeriesSummable a z)
    {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (Metric.ball (x : ℂ) r))
    (he : f =ᶠ[𝓝 (x : ℂ)] LSeries a) (t : Finset ℕ) :
    ∑ n ∈ t, LSeries.term a y n ≤ f y := by
  let b : ℕ → ℂ := fun n ↦ if n ∈ t then a n else 0
  let p : ℂ → ℂ := fun z ↦ ∑ n ∈ t, LSeries.term a z n
  have hb (z : ℂ) : LSeriesHasSum b z (p z) := by
    have hh : HasSum (LSeries.term b z) (∑ n ∈ t, LSeries.term b z n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [b, hn, LSeries.term_def]
    have hp : ∑ n ∈ t, LSeries.term b z n = p z :=
      Finset.sum_congr rfl fun n hn ↦ by simp [b, hn, LSeries.term_def]
    rw [hp] at hh
    exact hh
  have htail : 0 ≤ a - b := by
    intro n
    change 0 ≤ a n - b n
    by_cases hn : n ∈ t
    · simp [b, hn]
    · simpa [b, hn] using ha n
  have hab : LSeries.abscissaOfAbsConv (a - b) ≤ ((1 : ℝ) : EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    exact fun v hv ↦ (hs v hv).sub (hb v).LSeriesSummable
  have heq : (f - p) =ᶠ[𝓝 (x : ℂ)] LSeries (a - b) := by
    filter_upwards [he, continuous_re.continuousAt.eventually (lt_mem_nhds
      (show 1 < (x : ℂ).re from hx))] with z hz hz'
    rw [Pi.sub_apply, hz, LSeries_sub (hs z hz') (hb z).LSeriesSummable, (hb z).LSeries_eq]
  have hp : Differentiable ℂ p :=
    Differentiable.fun_sum (A := fun n z ↦ LSeries.term a z n)
      fun n _ z ↦ (LSeries.hasDerivAt_term a n z).differentiableAt
  apply sub_nonneg.mp
  apply reflected_nonneg (g := f - p) (hd.sub hp.differentiableOn) _ hyx hy
  intro n
  rw [heq.iteratedDeriv_eq n]
  exact LSeries.iteratedDeriv_alternating htail (hab.trans_lt (by exact_mod_cast hx)) n

public section

/-- A Dirichlet series with nonnegative coefficients, convergent on the open
right exterior, which extends holomorphically through one, converges absolutely
at some real exponent strictly between one half and one. -/
theorem positive_series_extension (a : ℕ → ℂ) (ha : 0 ≤ a)
    (hs : ∀ z : ℂ, 1 < z.re → LSeriesSummable a z)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 1)
    (he : ∀ᶠ z in 𝓝 (1 : ℂ), 1 < z.re → f z = LSeries a z) :
    ∃ β : ℝ, 1 / 2 < β ∧ β < 1 ∧ LSeriesSummable a β := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and he)
  let δ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  let x := 1 + δ
  let y := 1 - δ
  have hx : 1 < x := by dsimp [x]; linarith
  have hx1 : dist (x : ℂ) 1 = δ := by
    rw [dist_eq]
    simp [x, hδ.le]
  have hy : (y : ℂ) ∈ Metric.ball (x : ℂ) (3 * δ) := by
    rw [Metric.mem_ball, dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    dsimp [x, y]
    constructor <;> linarith
  have hsub : Metric.ball (x : ℂ) (3 * δ) ⊆ Metric.ball (1 : ℂ) ε :=
    Metric.ball_subset_ball' (by rw [hx1]; linarith)
  have hd : DifferentiableOn ℂ f (Metric.ball (x : ℂ) (3 * δ)) := by
    intro z hz
    exact (hball (hsub hz)).1.differentiableAt.differentiableWithinAt
  have heq : f =ᶠ[𝓝 (x : ℂ)] LSeries a := by
    filter_upwards [Metric.ball_mem_nhds (x : ℂ) (show 0 < 3 * δ by linarith),
      continuous_re.continuousAt.eventually (lt_mem_nhds (show 1 < (x : ℂ).re from hx))]
      with z hz hz'
    exact (hball (hsub hz)).2 hz'
  refine ⟨y, by dsimp [y]; linarith, by dsimp [y]; linarith, ?_⟩
  apply Summable.of_norm
  apply summable_of_sum_le (c := (f y).re) (fun n ↦ norm_nonneg _)
  intro t
  have hle := (Complex.le_def.mp (finite_bound ha hx (by dsimp [x, y]; linarith)
    hy hs hd heq t)).1
  rw [Complex.re_sum] at hle
  refine le_trans (Finset.sum_le_sum fun n _ ↦ ?_) hle
  exact (congrArg Complex.re (Complex.eq_coe_norm_of_nonneg
    (LSeries.term_nonneg (ha n) y))).symm.le

end
end PositiveComparison

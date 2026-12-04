/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.StatementDefs
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.IsotropySplit
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

/-!
# Part I Lemma 3 / Part II Lemma A1.2: Infinitesimal-to-Global Newton Iteration & BCH Closure (`NewtonBCH`)

Pure-kernel proof of `p15_newton_bch` with `r₀ ≤ 1 / (16 * Λ₀²)`, parameterized by
`DynkinBCHClosure` (discharged internally in `Problem15/DynkinBCH.lean`).

Key ingredients proved from scratch:
- `norm_exp_sub_one_le`: `‖exp A - 1‖ ≤ Real.exp ‖A‖ - 1`
- `opLog`: principal Banach-algebra logarithm `∑' n, ((-1)^n / (n + 1)) • E^(n + 1)` for `‖E‖ < 1`
- `norm_opLog_le`: `‖opLog E‖ ≤ -Real.log (1 - ‖E‖)`
- `opLog_exp_sub_one`: `opLog (exp C - 1) = C` for `‖C‖ < Real.log 2` (via termwise `HasDerivAt`
  and Mean Value Theorem on `t ↦ opLog (exp (t • C) - 1) - t • C`)
- Exact Newton iteration `d_{k+1} ≤ (1 / 2) d_k`, `∑ s_j ≤ (9 / 4) Λ₀ d₀ ≤ 9 / 64`,
  `‖T_k - 1‖ ≤ exp(9/64) - 1 < 0.151`, `‖W_k‖ ≤ -log(1 - 0.151) < 0.1637`, and inductive
  BCH closure `W_{k+1} = C_k ∈ g`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology

universe u

section NewtonBCH

/-- First-order norm bound for `NormedSpace.exp`: `‖exp A - 1‖ ≤ Real.exp ‖A‖ - 1`. -/
theorem norm_exp_sub_one_le
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A : 𝔸) :
    ‖NormedSpace.exp A - 1‖ ≤ Real.exp ‖A‖ - 1 := by
  have hHas : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A
  have hShift : HasSum (fun n : ℕ => (((n + 1).factorial : ℝ)⁻¹) • A ^ (n + 1)) (NormedSpace.exp A - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hHas
    simpa [Finset.sum_range_succ] using h1
  have hReal : HasSum (fun n : ℕ => ‖A‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp ‖A‖ - 1) := by
    have h0 : HasSum (fun n : ℕ => ‖A‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖A‖) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ‖A‖
    have h1 := (hasSum_nat_add_iff' 1).mpr h0
    simpa [Finset.sum_range_succ] using h1
  have hTerm : ∀ n : ℕ, ‖(((n + 1).factorial : ℝ)⁻¹) • A ^ (n + 1)‖ ≤
      ‖A‖ ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' A (by omega)) (by positivity)
  have hSumm : Summable (fun n : ℕ => ‖(((n + 1).factorial : ℝ)⁻¹) • A ^ (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm hReal.summable
  calc ‖NormedSpace.exp A - 1‖
      = ‖∑' n : ℕ, (((n + 1).factorial : ℝ)⁻¹) • A ^ (n + 1)‖ := by rw [hShift.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖(((n + 1).factorial : ℝ)⁻¹) • A ^ (n + 1)‖ := norm_tsum_le_tsum_norm hSumm
    _ ≤ ∑' n : ℕ, (‖A‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
        hSumm.tsum_le_tsum hTerm hReal.summable
    _ = Real.exp ‖A‖ - 1 := hReal.tsum_eq

/-- Principal logarithm series `log (1 + E) = ∑' n, ((-1)^n / (n + 1)) • E^(n + 1)`. -/
noncomputable def opLog {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (E : 𝔸) : 𝔸 :=
  ∑' n : ℕ, ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) • E ^ (n + 1)

/-- Norm bound `‖opLog E‖ ≤ -Real.log (1 - ‖E‖)` whenever `‖E‖ < 1`. -/
theorem norm_opLog_le
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {E : 𝔸} (hE : ‖E‖ < 1) :
    ‖opLog E‖ ≤ -Real.log (1 - ‖E‖) := by
  have hReal : HasSum (fun n : ℕ => ‖E‖ ^ (n + 1) / ((n : ℝ) + 1)) (-Real.log (1 - ‖E‖)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg (norm_nonneg E)])
  have hTerm : ∀ n : ℕ, ‖((-1 : ℝ) ^ n / ((n : ℝ) + 1)) • E ^ (n + 1)‖ ≤
      ‖E‖ ^ (n + 1) / ((n : ℝ) + 1) := by
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), one_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' E (by omega)) (by positivity)
  have hSumm : Summable (fun n : ℕ => ‖((-1 : ℝ) ^ n / ((n : ℝ) + 1)) • E ^ (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm hReal.summable
  calc ‖opLog E‖
      ≤ ∑' n : ℕ, ‖((-1 : ℝ) ^ n / ((n : ℝ) + 1)) • E ^ (n + 1)‖ := norm_tsum_le_tsum_norm hSumm
    _ ≤ ∑' n : ℕ, (‖E‖ ^ (n + 1) / ((n : ℝ) + 1)) := hSumm.tsum_le_tsum hTerm hReal.summable
    _ = -Real.log (1 - ‖E‖) := hReal.tsum_eq

/-- Uniform-domination convergence of `tsum` in a complete normed additive group. -/
private theorem tendsto_tsum_of_dom
    {𝔸 : Type u} [NormedAddCommGroup 𝔸] [CompleteSpace 𝔸]
    {f : ℕ → ℕ → 𝔸} {g : ℕ → 𝔸} {u : ℕ → ℝ}
    (hu : Summable u)
    (hlim : ∀ n, Tendsto (fun k => f k n) atTop (nhds (g n)))
    (hdom : ∀ k n, ‖f k n‖ ≤ u n) :
    Tendsto (fun k => ∑' n, f k n) atTop (nhds (∑' n, g n)) := by
  have hg_dom : ∀ n, ‖g n‖ ≤ u n := fun n =>
    le_of_tendsto (hlim n).norm (Eventually.of_forall fun k => hdom k n)
  have hf_sum : ∀ k, Summable (fun n => ‖f k n‖) := fun k =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hdom k) hu
  have hg_sum : Summable (fun n => ‖g n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg_dom hu
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun N : ℕ => ∑' n : ℕ, u (n + N)) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, u n) atTop (nhds (∑' n, u n)) :=
      hu.hasSum.tendsto_sum_nat
    have h2 : ∀ N : ℕ, ∑' n : ℕ, u (n + N) = (∑' n, u n) - ∑ n ∈ Finset.range N, u n := by
      intro N
      have hsplit := hu.sum_add_tsum_nat_add N
      linarith
    simp_rw [h2]
    have h3 : Tendsto (fun N : ℕ => (∑' n, u n) - ∑ n ∈ Finset.range N, u n) atTop
        (nhds ((∑' n, u n) - ∑' n, u n)) := tendsto_const_nhds.sub h1
    rwa [sub_self] at h3
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 4) (by positivity)
  have htail_u : ∑' n : ℕ, u (n + N) < ε / 4 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h1
    · exact h1
    · exact tsum_nonneg fun n => le_trans (norm_nonneg (g (n + N))) (hg_dom (n + N))
  have hfin_lim : Tendsto (fun k => ∑ n ∈ Finset.range N, f k n) atTop
      (nhds (∑ n ∈ Finset.range N, g n)) :=
    tendsto_finsetSum _ fun n _ => hlim n
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hfin_lim) (ε / 2) (by positivity)
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have hf_split : ∑' n, f k n = (∑ n ∈ Finset.range N, f k n) + ∑' n, f k (n + N) :=
    ((hf_sum k).of_norm.sum_add_tsum_nat_add N).symm
  have hg_split : ∑' n, g n = (∑ n ∈ Finset.range N, g n) + ∑' n, g (n + N) :=
    (hg_sum.of_norm.sum_add_tsum_nat_add N).symm
  have hdiff : (∑' n, f k n) - (∑' n, g n) =
      ((∑ n ∈ Finset.range N, f k n) - (∑ n ∈ Finset.range N, g n)) +
      (∑' n, f k (n + N)) - (∑' n, g (n + N)) := by
    rw [hf_split, hg_split]; abel
  have hfk_tail : ‖∑' n, f k (n + N)‖ ≤ ∑' n, u (n + N) := by
    have hs1 : Summable (fun n => ‖f k (n + N)‖) := (hf_sum k).comp_injective (add_left_injective N)
    have hs2 : Summable (fun n => u (n + N)) := hu.comp_injective (add_left_injective N)
    calc ‖∑' n, f k (n + N)‖ ≤ ∑' n, ‖f k (n + N)‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' n, u (n + N) := hs1.tsum_le_tsum (fun n => hdom k (n + N)) hs2
  have hg_tail : ‖∑' n, g (n + N)‖ ≤ ∑' n, u (n + N) := by
    have hs1 : Summable (fun n => ‖g (n + N)‖) := hg_sum.comp_injective (add_left_injective N)
    have hs2 : Summable (fun n => u (n + N)) := hu.comp_injective (add_left_injective N)
    calc ‖∑' n, g (n + N)‖ ≤ ∑' n, ‖g (n + N)‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' n, u (n + N) := hs1.tsum_le_tsum (fun n => hg_dom (n + N)) hs2
  have hfin_lt : ‖(∑ n ∈ Finset.range N, f k n) - (∑ n ∈ Finset.range N, g n)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hK k hk
  have htri : ‖((∑ n ∈ Finset.range N, f k n) - (∑ n ∈ Finset.range N, g n)) +
      (∑' n, f k (n + N))‖ ≤
      ‖(∑ n ∈ Finset.range N, f k n) - (∑ n ∈ Finset.range N, g n)‖ +
      ‖∑' n, f k (n + N)‖ := norm_add_le _ _
  calc ‖(∑' n, f k n) - (∑' n, g n)‖
      = ‖((∑ n ∈ Finset.range N, f k n) - (∑ n ∈ Finset.range N, g n)) +
          (∑' n, f k (n + N)) - (∑' n, g (n + N))‖ := by rw [hdiff]
    _ ≤ ‖((∑ n ∈ Finset.range N, f k n) - (∑ n ∈ Finset.range N, g n)) +
          (∑' n, f k (n + N))‖ + ‖∑' n, g (n + N)‖ := norm_sub_le _ _
    _ ≤ ‖(∑ n ∈ Finset.range N, f k n) - (∑ n ∈ Finset.range N, g n)‖ +
          ‖∑' n, f k (n + N)‖ + ‖∑' n, g (n + N)‖ := by linarith
    _ < ε / 2 + ε / 4 + ε / 4 := by linarith
    _ = ε := by ring

/-- Continuity of `opLog` along a sequence inside the closed ball of radius `1 / 2`. -/
theorem tendsto_opLog
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {E : ℕ → 𝔸} {E₀ : 𝔸}
    (hLim : Tendsto E atTop (nhds E₀))
    (hBnd : ∀ k, ‖E k‖ ≤ 1 / 2) :
    Tendsto (fun k => opLog (E k)) atTop (nhds (opLog E₀)) := by
  refine tendsto_tsum_of_dom
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    (fun n => (hLim.pow (n + 1)).const_smul ((-1 : ℝ) ^ n / ((n : ℝ) + 1)))
    (fun k n => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hpow : ‖E k ^ (n + 1)‖ ≤ (1 / 2 : ℝ) ^ n := by
    calc ‖E k ^ (n + 1)‖ ≤ ‖E k‖ ^ (n + 1) := norm_pow_le' _ (by omega)
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) (hBnd k) _
      _ ≤ (1 / 2 : ℝ) ^ n := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  calc (1 : ℝ) / ((n : ℝ) + 1) * ‖E k ^ (n + 1)‖
      ≤ 1 * (1 / 2 : ℝ) ^ n := mul_le_mul hdiv hpow (norm_nonneg _) zero_le_one
    _ = (1 / 2 : ℝ) ^ n := one_mul _

/-- Helper: `exp (s • C)` commutes with `C`. -/
private theorem exp_smul_commute
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (C : 𝔸) (s : ℝ) :
    Commute (NormedSpace.exp (s • C)) C := by
  have hHas : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (s • C) ^ n) (NormedSpace.exp (s • C)) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (s • C)
  have hR := hHas.mul_right C
  have hL := hHas.mul_left C
  have hEq : (fun n : ℕ => (((n.factorial : ℝ)⁻¹) • (s • C) ^ n) * C) =
      (fun n : ℕ => C * (((n.factorial : ℝ)⁻¹) • (s • C) ^ n)) := by
    ext n
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    exact (((Commute.refl C).smul_left s).pow_left n).eq
  rw [hEq] at hR
  exact hR.unique hL

/-- Helper: derivative of `s ↦ exp (s • C)` at `t` is `exp (t • C) * C`. -/
private theorem hasDerivAt_exp_smul_self
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (C : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • C)) (NormedSpace.exp (t • C) * C) t := by
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hball : ∀ A : 𝔸, A ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℝ 𝔸).radius :=
    fun A => (NormedSpace.expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top A 0
  set K : ℝ := ‖NormedSpace.exp (t • C)‖ * ‖C‖ ^ 2 * Real.exp ‖C‖ + 1
  have hK_pos : 0 < K := by positivity
  set δ : ℝ := min 1 (c / K)
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hc hK_pos)
  filter_upwards [Metric.ball_mem_nhds t hδ_pos] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  set h : ℝ := s - t
  have hs_eq : s = t + h := by dsimp [h]; ring
  have hcomm : Commute (t • C) (h • C) := ((Commute.refl C).smul_left t).smul_right h
  have hexp_add : NormedSpace.exp (s • C) = NormedSpace.exp (t • C) * NormedSpace.exp (h • C) := by
    rw [hs_eq, add_smul]
    exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm (hball _) (hball _)
  have hdiff : NormedSpace.exp (s • C) - NormedSpace.exp (t • C) - h • (NormedSpace.exp (t • C) * C) =
      NormedSpace.exp (t • C) * (NormedSpace.exp (h • C) - 1 - h • C) := by
    rw [hexp_add, mul_sub, mul_sub, mul_one, mul_smul_comm]
  have hh_lt1 : |h| ≤ 1 := le_trans (le_of_lt hs) (min_le_left _ _)
  have hh_ltc : |h| ≤ c / K := le_trans (le_of_lt hs) (min_le_right _ _)
  have hrem := norm_exp_sub_one_sub_le (h • C)
  have hnorm_hC : ‖h • C‖ = |h| * ‖C‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hexp_hC : Real.exp ‖h • C‖ ≤ Real.exp ‖C‖ := by
    rw [hnorm_hC]
    exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg C])
  have hrem_le : ‖NormedSpace.exp (h • C) - 1 - h • C‖ ≤ |h| ^ 2 * ‖C‖ ^ 2 * Real.exp ‖C‖ := by
    calc ‖NormedSpace.exp (h • C) - 1 - h • C‖
        ≤ ‖h • C‖ ^ 2 * Real.exp ‖h • C‖ := hrem
      _ = |h| ^ 2 * ‖C‖ ^ 2 * Real.exp ‖h • C‖ := by rw [hnorm_hC, mul_pow]
      _ ≤ |h| ^ 2 * ‖C‖ ^ 2 * Real.exp ‖C‖ :=
          mul_le_mul_of_nonneg_left hexp_hC (by positivity)
  have hK_le : ‖NormedSpace.exp (t • C)‖ * ‖C‖ ^ 2 * Real.exp ‖C‖ ≤ K := by dsimp [K]; linarith
  have hKh : |h| * K ≤ c := (le_div_iff₀ hK_pos).mp hh_ltc
  calc ‖NormedSpace.exp (s • C) - NormedSpace.exp (t • C) - (s - t) • (NormedSpace.exp (t • C) * C)‖
      = ‖NormedSpace.exp (t • C) * (NormedSpace.exp (h • C) - 1 - h • C)‖ := by rw [hdiff]
    _ ≤ ‖NormedSpace.exp (t • C)‖ * ‖NormedSpace.exp (h • C) - 1 - h • C‖ := norm_mul_le _ _
    _ ≤ ‖NormedSpace.exp (t • C)‖ * (|h| ^ 2 * ‖C‖ ^ 2 * Real.exp ‖C‖) :=
        mul_le_mul_of_nonneg_left hrem_le (norm_nonneg _)
    _ = |h| * (‖NormedSpace.exp (t • C)‖ * ‖C‖ ^ 2 * Real.exp ‖C‖) * |h| := by ring
    _ ≤ |h| * K * |h| := by
        have h1 : |h| * (‖NormedSpace.exp (t • C)‖ * ‖C‖ ^ 2 * Real.exp ‖C‖) ≤ |h| * K :=
          mul_le_mul_of_nonneg_left hK_le (abs_nonneg h)
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg h)
    _ ≤ c * |h| := mul_le_mul_of_nonneg_right hKh (abs_nonneg h)
    _ = c * ‖s - t‖ := by rw [Real.norm_eq_abs]

/-- Helper: derivative of `t ↦ (exp (t • C) - 1) ^ m` is `m • ((exp (t • C) - 1) ^ (m - 1) * (exp (t • C) * C))`. -/
private theorem hasDerivAt_exp_sub_one_pow
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (C : 𝔸) (t : ℝ) :
    ∀ m : ℕ, HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • C) - 1) ^ (m + 1))
      (((m : ℝ) + 1) • ((NormedSpace.exp (t • C) - 1) ^ m * (NormedSpace.exp (t • C) * C))) t := by
  have hcomm_C : ∀ s : ℝ, Commute (NormedSpace.exp (s • C)) C := exp_smul_commute C
  have hcomm_sub : ∀ s : ℝ, Commute (NormedSpace.exp (s • C) - 1) (NormedSpace.exp (s • C) * C) := by
    intro s
    have h1 : Commute (NormedSpace.exp (s • C)) (NormedSpace.exp (s • C) * C) :=
      (Commute.refl _).mul_right (hcomm_C s)
    exact h1.sub_left (Commute.one_left _)
  have hbase : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • C) - 1)
      (NormedSpace.exp (t • C) * C) t := by
    simpa using (hasDerivAt_exp_smul_self C t).sub_const (1 : 𝔸)
  intro m
  induction m with
  | zero =>
    simpa using hbase
  | succ m ih =>
    have hmul := ih.mul hbase
    have hpow_eq : (fun s : ℝ => (NormedSpace.exp (s • C) - 1) ^ (m + 2)) =
        (fun s : ℝ => (NormedSpace.exp (s • C) - 1) ^ (m + 1) * (NormedSpace.exp (s • C) - 1)) := by
      ext s; rw [pow_succ]
    rw [hpow_eq]
    convert hmul using 1
    have hcom := (hcomm_sub t).symm
    have h1 : ((m : ℝ) + 1) • ((NormedSpace.exp (t • C) - 1) ^ m * (NormedSpace.exp (t • C) * C)) *
        (NormedSpace.exp (t • C) - 1) =
        ((m : ℝ) + 1) • ((NormedSpace.exp (t • C) - 1) ^ (m + 1) * (NormedSpace.exp (t • C) * C)) := by
      rw [smul_mul_assoc, mul_assoc, hcom.eq, ← mul_assoc, ← pow_succ]
    rw [h1]
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast, add_smul, one_smul]

/-- Key inversion identity: `opLog (exp C - 1) = C` whenever `‖C‖ < Real.log 2`. -/
theorem opLog_exp_sub_one
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {C : 𝔸} (hC : ‖C‖ < Real.log 2) :
    opLog (NormedSpace.exp C - 1) = C := by
  by_cases hC0 : C = 0
  · simp [hC0, opLog]
  have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC0
  set R : ℝ := (‖C‖ + Real.log 2) / 2
  have hC_lt_R : ‖C‖ < R := by dsimp [R]; linarith
  have hR_lt_log2 : R < Real.log 2 := by dsimp [R]; linarith
  have hR_pos : 0 < R := lt_trans hC_pos hC_lt_R
  set a : ℝ := R / ‖C‖
  have ha_gt1 : 1 < a := (one_lt_div hC_pos).mpr hC_lt_R
  set q : ℝ := Real.exp R - 1
  have hq_nn : 0 ≤ q := by
    have : (1 : ℝ) ≤ Real.exp R := Real.one_le_exp (le_of_lt hR_pos)
    linarith
  have hq_lt1 : q < 1 := by
    have : Real.exp R < 2 := by
      calc Real.exp R < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hR_lt_log2
        _ = 2 := Real.exp_log two_pos
    linarith
  -- Define g n s := ((-1)^n / (n+1)) • (exp (s • C) - 1)^(n+1)
  let g : ℕ → ℝ → 𝔸 := fun n s =>
    ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) • (NormedSpace.exp (s • C) - 1) ^ (n + 1)
  let g' : ℕ → ℝ → 𝔸 := fun n s =>
    (-1 : ℝ) ^ n • ((NormedSpace.exp (s • C) - 1) ^ n * (NormedSpace.exp (s • C) * C))
  set Mexp : ℝ := Real.exp R - 1 + ‖(1 : 𝔸)‖
  set C1 : ℝ := max 1 ‖(1 : 𝔸)‖
  let u : ℕ → ℝ := fun n => q ^ n * (C1 * (Mexp * ‖C‖))
  have hu : Summable u :=
    (summable_geometric_of_lt_one hq_nn hq_lt1).mul_right (C1 * (Mexp * ‖C‖))
  have hg_deriv : ∀ n s, s ∈ Set.Ioo (-a) a → HasDerivAt (g n) (g' n s) s := by
    intro n s _
    have h1 := (hasDerivAt_exp_sub_one_pow C s n).const_smul ((-1 : ℝ) ^ n / ((n : ℝ) + 1))
    convert h1 using 1
    dsimp [g']
    rw [smul_smul, div_mul_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)]
  have hg'_bound : ∀ n s, s ∈ Set.Ioo (-a) a → ‖g' n s‖ ≤ u n := by
    intro n s hs
    have hs_abs : |s| < a := abs_lt.mpr hs
    have hsC : ‖s • C‖ ≤ R := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |s| * ‖C‖ < a * ‖C‖ := mul_lt_mul_of_pos_right hs_abs hC_pos
      have h2 : a * ‖C‖ = R := div_mul_cancel₀ R (ne_of_gt hC_pos)
      linarith
    have hE_le : ‖NormedSpace.exp (s • C) - 1‖ ≤ q := by
      calc ‖NormedSpace.exp (s • C) - 1‖ ≤ Real.exp ‖s • C‖ - 1 := norm_exp_sub_one_le _
        _ ≤ Real.exp R - 1 := by linarith [Real.exp_le_exp.mpr hsC]
    have hexp_le : ‖NormedSpace.exp (s • C)‖ ≤ Mexp := by
      have h1 : NormedSpace.exp (s • C) = (NormedSpace.exp (s • C) - 1) + 1 := by abel
      calc ‖NormedSpace.exp (s • C)‖ ≤ ‖NormedSpace.exp (s • C) - 1‖ + ‖(1 : 𝔸)‖ := by
            conv_lhs => rw [h1]
            exact norm_add_le (NormedSpace.exp (s • C) - 1) 1
        _ ≤ q + ‖(1 : 𝔸)‖ := by linarith
        _ = Mexp := rfl
    have hpow_le : ‖(NormedSpace.exp (s • C) - 1) ^ n‖ ≤ C1 * q ^ n := by
      cases n with
      | zero =>
        simp only [pow_zero, mul_one]
        exact le_max_right 1 ‖(1 : 𝔸)‖
      | succ m =>
        have h1 : ‖(NormedSpace.exp (s • C) - 1) ^ (m + 1)‖ ≤ q ^ (m + 1) :=
          (norm_pow_le' _ (Nat.succ_pos m)).trans
            (pow_le_pow_left₀ (norm_nonneg (NormedSpace.exp (s • C) - 1)) hE_le _)
        calc ‖(NormedSpace.exp (s • C) - 1) ^ (m + 1)‖ ≤ 1 * q ^ (m + 1) := by linarith
          _ ≤ C1 * q ^ (m + 1) := mul_le_mul_of_nonneg_right (le_max_left 1 _) (pow_nonneg hq_nn _)
    dsimp [g', u]
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc ‖(NormedSpace.exp (s • C) - 1) ^ n * (NormedSpace.exp (s • C) * C)‖
        ≤ ‖(NormedSpace.exp (s • C) - 1) ^ n‖ * ‖NormedSpace.exp (s • C) * C‖ := norm_mul_le _ _
      _ ≤ (C1 * q ^ n) * (Mexp * ‖C‖) := by
          apply mul_le_mul hpow_le
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg C)))
            (norm_nonneg _)
          have : 0 ≤ C1 := le_trans zero_le_one (le_max_left 1 _)
          exact mul_nonneg this (pow_nonneg hq_nn n)
      _ = q ^ n * (C1 * (Mexp * ‖C‖)) := by ring
  have hg0 : Summable (fun n => g n 0) := by
    have : (fun n => g n 0) = fun _ => (0 : 𝔸) := by ext n; simp [g]
    rw [this]; exact summable_zero
  -- Compute ∑' n, g' n s = C for every s ∈ Ioo (-a) a
  have hsum_eq_C : ∀ s ∈ Set.Ioo (-a) a, ∑' n, g' n s = C := by
    intro s hs
    have hs_abs : |s| < a := abs_lt.mpr hs
    have hsC : ‖s • C‖ ≤ R := by
      rw [norm_smul, Real.norm_eq_abs]
      have : a * ‖C‖ = R := div_mul_cancel₀ R (ne_of_gt hC_pos)
      nlinarith
    set E : 𝔸 := NormedSpace.exp (s • C) - 1
    have hE_lt : ‖-E‖ < 1 := by
      rw [norm_neg]
      calc ‖E‖ ≤ Real.exp ‖s • C‖ - 1 := norm_exp_sub_one_le _
        _ ≤ Real.exp R - 1 := by linarith [Real.exp_le_exp.mpr hsC]
        _ < 1 := hq_lt1
    have hGeom : HasSum (fun n : ℕ => (-E) ^ n) ((Units.oneSub (-E) hE_lt).inv : 𝔸) := by
      have h := hasSum_geom_series_inverse (-E) hE_lt
      have h1 : (1 - (-E) : 𝔸) = ((Units.oneSub (-E) hE_lt : 𝔸ˣ) : 𝔸) := rfl
      rw [h1, Ring.inverse_unit] at h
      exact h
    have hUnit : ((Units.oneSub (-E) hE_lt : 𝔸ˣ) : 𝔸) = NormedSpace.exp (s • C) := by
      simp [E]
    have hInvMul : ((Units.oneSub (-E) hE_lt).inv : 𝔸) * NormedSpace.exp (s • C) = 1 := by
      rw [← hUnit]; exact (Units.oneSub (-E) hE_lt).inv_mul
    have hHas : HasSum (fun n : ℕ => g' n s) C := by
      have h1 := hGeom.mul_right (NormedSpace.exp (s • C) * C)
      have h2 : ((Units.oneSub (-E) hE_lt).inv : 𝔸) * (NormedSpace.exp (s • C) * C) = C := by
        rw [← mul_assoc, hInvMul, one_mul]
      rw [h2] at h1
      convert h1 using 1
      ext n
      dsimp [g', E]
      have hnegpow : (-(NormedSpace.exp (s • C) - 1)) ^ n =
          (-1 : ℝ) ^ n • (NormedSpace.exp (s • C) - 1) ^ n := by
        rw [← neg_one_smul ℝ (NormedSpace.exp (s • C) - 1), smul_pow]
      rw [hnegpow, smul_mul_assoc]
    exact hHas.tsum_eq
  -- Derivative of F s := opLog (exp (s • C) - 1) - s • C is 0 on Ioo (-a) a
  let F : ℝ → 𝔸 := fun s => opLog (NormedSpace.exp (s • C) - 1) - s • C
  have hF_deriv : ∀ s ∈ Set.Ioo (-a) a, HasDerivAt F 0 s := by
    intro s hs
    have h1 := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hg_deriv hg'_bound (show (0 : ℝ) ∈ Set.Ioo (-a) a by constructor <;> linarith) hg0 hs
    rw [hsum_eq_C s hs] at h1
    have h2 : HasDerivAt (fun s : ℝ => s • C) C s := by
      simpa using (hasDerivAt_id s).smul_const C
    have h3 : HasDerivAt (fun z : ℝ => (∑' n, g n z) - z • C) (C - C) s := h1.sub h2
    rw [sub_self] at h3
    exact h3
  have hF_const : F 1 = F 0 := by
    suffices h0 : ‖F 1 - F 0‖ = 0 from sub_eq_zero.mp (norm_eq_zero.mp h0)
    apply le_antisymm _ (norm_nonneg _)
    by_contra hpos
    push Not at hpos
    set ε : ℝ := ‖F 1 - F 0‖ / 2
    have hε_pos : 0 < ε := by positivity
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ ‖F t - F 0‖ ≤ ε * t}
    have h0S : (0 : ℝ) ∈ S := by simp [S]
    have hSbdd : BddAbove S := ⟨1, fun _ ht => ht.2.1⟩
    set t₀ : ℝ := sSup S
    have ht₀_nn : 0 ≤ t₀ := le_csSup hSbdd h0S
    have ht₀_le1 : t₀ ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ ht => ht.2.1
    have ht₀_mem : t₀ ∈ Set.Ioo (-a) a := ⟨by linarith, by linarith⟩
    have hderiv := hF_deriv t₀ ht₀_mem
    have hlo := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hderiv))
      (c := ε / 2) (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hlo
    have hnear : ∀ s : ℝ, |s - t₀| < δ → ‖F s - F t₀‖ ≤ (ε / 2) * |s - t₀| := by
      intro s hs
      have h1 := hδ (by rwa [Real.dist_eq])
      simpa [Real.norm_eq_abs] using h1
    have ht₀_S : ‖F t₀ - F 0‖ ≤ ε * t₀ := by
      by_contra hgt
      push Not at hgt
      set η : ℝ := ‖F t₀ - F 0‖ - ε * t₀
      have hη_pos : 0 < η := sub_pos.mpr hgt
      set r : ℝ := min δ (η / (ε + 1))
      have hr_pos : 0 < r := lt_min hδ_pos (div_pos hη_pos (by positivity))
      obtain ⟨t, htS, ht_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (show t₀ - r < t₀ by linarith)
      have ht_le : t ≤ t₀ := le_csSup hSbdd htS
      have hdiff_lt : |t - t₀| < δ := by
        rw [abs_of_nonpos (by linarith)]
        have : r ≤ δ := min_le_left _ _
        linarith
      have hFt := hnear t hdiff_lt
      rw [abs_of_nonpos (by linarith)] at hFt
      have htri : ‖F t₀ - F 0‖ ≤ ‖F t₀ - F t‖ + ‖F t - F 0‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (F t₀ - F t) (F t - F 0)
      have hsym : ‖F t₀ - F t‖ = ‖F t - F t₀‖ := norm_sub_rev (F t₀) (F t)
      have hr_le_eta : r ≤ η / (ε + 1) := min_le_right _ _
      have hr_mul : r * (ε + 1) ≤ η := (le_div_iff₀ (by positivity)).mp hr_le_eta
      have hε_t : ε * t ≤ ε * t₀ := mul_le_mul_of_nonneg_left ht_le (le_of_lt hε_pos)
      have hFt_bound : (ε / 2) * (t₀ - t) < η := by nlinarith
      linarith [htS.2.2]
    have ht₀_eq1 : t₀ = 1 := by
      by_contra hne
      have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_le1 hne
      set t₁ : ℝ := min 1 (t₀ + δ / 2)
      have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt1 (by linarith)
      have ht₁_le1 : t₁ ≤ 1 := min_le_left _ _
      have hdiff_lt : |t₁ - t₀| < δ := by
        rw [abs_of_pos (by linarith)]
        have : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
        linarith
      have hFt₁ := hnear t₁ hdiff_lt
      rw [abs_of_pos (by linarith)] at hFt₁
      have htri : ‖F t₁ - F 0‖ ≤ ‖F t₁ - F t₀‖ + ‖F t₀ - F 0‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (F t₁ - F t₀) (F t₀ - F 0)
      have ht₁_S : t₁ ∈ S := ⟨by linarith, ht₁_le1, by nlinarith⟩
      have := le_csSup hSbdd ht₁_S
      linarith
    rw [ht₀_eq1, mul_one] at ht₀_S
    dsimp [ε] at ht₀_S
    linarith
  have hF0 : F 0 = 0 := by simp [F, opLog]
  have hF1 : opLog (NormedSpace.exp C - 1) - C = 0 := by
    simpa [F] using hF_const.trans hF0
  exact sub_eq_zero.mp hF1

/-- Numerical helper bounds needed for `p15_newton_bch`. -/
private theorem newton_bch_numerics :
    Real.exp (9 / 128 : ℝ) ≤ 2 ∧
    Real.exp (9 / 64 : ℝ) - 1 ≤ (151 : ℝ) / 1000 ∧
    -Real.log (1 - (151 : ℝ) / 1000) ≤ (1637 : ℝ) / 10000 ∧
    (2 : ℝ) * ((9 : ℝ) / 128 + (1637 : ℝ) / 10000) < Real.log 2 ∧
    (1 / 2 : ℝ) * (-Real.log (2 - Real.exp ((2 : ℝ) * ((9 : ℝ) / 128 + (1637 : ℝ) / 10000)))) < Real.log 2 := by
  -- 1. exp(9/64) ≤ 1 + 151/1000 using Real.exp_bound with n = 4
  have hexp_964 : Real.exp (9 / 64 : ℝ) ≤ 1 + (151 : ℝ) / 1000 := by
    have hb := Real.exp_bound (x := (9 / 64 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    linarith [(abs_le.mp hb).2]
  have hexp_9128 : Real.exp (9 / 128 : ℝ) ≤ 2 := by
    have h1 : Real.exp (9 / 128 : ℝ) ≤ Real.exp (9 / 64 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  -- 2. -log(1 - 151/1000) ≤ 1637/10000 ↔ 1000/849 ≤ exp(1637/10000)
  have hlog_1637 : -Real.log (1 - (151 : ℝ) / 1000) ≤ (1637 : ℝ) / 10000 := by
    have hexp_lo : (1000 : ℝ) / 849 ≤ Real.exp ((1637 : ℝ) / 10000) := by
      have hs := Real.sum_le_exp_of_nonneg (x := (1637 : ℝ) / 10000) (by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
      norm_num at hs ⊢
      linarith
    have h1 : Real.log ((1000 : ℝ) / 849) ≤ (1637 : ℝ) / 10000 := by
      rw [← Real.log_exp ((1637 : ℝ) / 10000)]
      exact Real.log_le_log (by norm_num) hexp_lo
    have h2 : -Real.log (1 - (151 : ℝ) / 1000) = Real.log ((1000 : ℝ) / 849) := by
      rw [show (1 : ℝ) - 151 / 1000 = ((1000 : ℝ) / 849)⁻¹ by norm_num, Real.log_inv, neg_neg]
    linarith
  -- 3. a0 := 2 * (9/128 + 1637/10000) = 150009 / 320000 ≈ 0.468778 < log 2, and exp(a0) < 7/4
  set a0 : ℝ := (2 : ℝ) * ((9 : ℝ) / 128 + (1637 : ℝ) / 10000)
  have hexp_a0 : Real.exp a0 < 7 / 4 := by
    have hb := Real.exp_bound (x := a0) (by dsimp [a0]; norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    dsimp [a0] at hb ⊢
    norm_num at hb
    linarith [(abs_le.mp hb).2]
  have ha0_lt_log2 : a0 < Real.log 2 := by
    rw [← Real.log_exp a0]
    exact Real.log_lt_log (Real.exp_pos a0) (lt_trans hexp_a0 (by norm_num))
  have hbch_lt_log2 : (1 / 2 : ℝ) * (-Real.log (2 - Real.exp a0)) < Real.log 2 := by
    have h1 : (1 / 4 : ℝ) < 2 - Real.exp a0 := by linarith [hexp_a0]
    have hlog : Real.log (1 / 4 : ℝ) < Real.log (2 - Real.exp a0) :=
      Real.log_lt_log (by norm_num) h1
    have hlog4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [show (1 / 4 : ℝ) = (2 ^ 2 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      push_cast; ring
    linarith
  exact ⟨hexp_9128, by linarith, hlog_1637, ha0_lt_log2, hbch_lt_log2⟩

/-- **Part I Lemma 3 / Part II Lemma A1.2 (Newton–BCH Local Surjectivity).** -/
theorem p15_newton_bch
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Λ₀ r₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀) (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / (16 * Λ₀ ^ 2))
    (hSmoothMod : ∀ d : ℝ, 0 < d → d ≤ r₀ → 2 * modulusOfSmoothness X d ≤ (1 / 8 : ℝ) * d)
    (g : Set (X →L[ℝ] X))
    (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_uit : IsUniformInfTransitive g Λ₀)
    (hBCH : DynkinBCHClosure.{u}) :
    ∀ x y : X, ‖x‖ = 1 → ‖y‖ = 1 → ‖y - x‖ ≤ r₀ →
      ∃ W ∈ g,
        NormedSpace.exp W x = y ∧
        ‖W‖ ≤ (1637 : ℝ) / 10000 ∧
        ‖NormedSpace.exp W - 1‖ ≤ (9 / 2 : ℝ) * Λ₀ * ‖y - x‖ := by
  intro x y hx hy hdist0
  obtain ⟨hexp_9128, hexp_964, hlog_1637, ha0_lt_log2, hbch_lt_log2⟩ := newton_bch_numerics
  set d₀ : ℝ := ‖y - x‖
  have hΛ₀_pos : 0 < Λ₀ := by linarith
  -- One Newton step function (choosing S_k ∈ g given current x_k)
  have hStep : ∀ (xk : X), ‖xk‖ = 1 → ‖y - xk‖ ≤ r₀ →
      ∃ S ∈ g,
        ‖S‖ ≤ (9 / 8 : ℝ) * Λ₀ * ‖y - xk‖ ∧
        ‖y - NormedSpace.exp S xk‖ ≤ (1 / 2 : ℝ) * ‖y - xk‖ := by
    intro xk hxk hdk_le
    by_cases heq : y = xk
    · refine ⟨0, hg_lie.2.1, ?_, ?_⟩
      · simp [heq]
      · simp [heq]
    set dk : ℝ := ‖y - xk‖
    have hdk_pos : 0 < dk := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    obtain ⟨f, hf_norm, hfxk⟩ := exists_dual_vector ℝ xk (by rw [hxk]; exact one_ne_zero)
    rw [hxk, RCLike.ofReal_real_eq_id, id_eq] at hfxk
    -- Smoothness bound: 0 ≤ 1 - f y ≤ 2 * modulusOfSmoothness X dk ≤ (1/8) * dk
    have hfy_le1 : f y ≤ 1 := by
      calc f y ≤ ‖f y‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖y‖ := f.le_opNorm y
        _ = 1 := by rw [hf_norm, hy, mul_one]
    have h1_sub_fy : 1 - f y ≤ (1 / 8 : ℝ) * dk := by
      have hmem : (‖xk + (y - xk)‖ + ‖xk - (y - xk)‖) / 2 - 1 ≤ modulusOfSmoothness X dk := by
        apply le_csSup
        · refine ⟨dk, ?_⟩
          rintro _ ⟨a, b, ha, hb, rfl⟩
          have h1 : ‖a + b‖ ≤ 1 + dk := (norm_add_le a b).trans (by rw [ha, hb])
          have h2 : ‖a - b‖ ≤ 1 + dk := (norm_sub_le a b).trans (by rw [ha, hb])
          linarith
        · exact ⟨xk, y - xk, hxk, rfl, rfl⟩
      have hadd : xk + (y - xk) = y := by abel
      have hsub : xk - (y - xk) = (2 : ℝ) • xk - y := by rw [two_smul]; abel
      have hlb : 2 - f y ≤ ‖(2 : ℝ) • xk - y‖ := by
        calc 2 - f y = f ((2 : ℝ) • xk - y) := by rw [map_sub, map_smul, hfxk, smul_eq_mul]; ring
          _ ≤ ‖f ((2 : ℝ) • xk - y)‖ := le_abs_self _
          _ ≤ ‖f‖ * ‖(2 : ℝ) • xk - y‖ := f.le_opNorm _
          _ = ‖(2 : ℝ) • xk - y‖ := by rw [hf_norm, one_mul]
      rw [hadd, hy, hsub] at hmem
      have hsm := hSmoothMod dk hdk_pos hdk_le
      linarith
    -- Tangent vector vk := (y - xk) + (1 - f y) • xk ∈ ker f
    set vk : X := (y - xk) + (1 - f y) • xk
    have hfvk : f vk = 0 := by
      simp [vk, map_add, map_sub, map_smul, hfxk]
    have hvk_norm : ‖vk‖ ≤ (9 / 8 : ℝ) * dk := by
      calc ‖vk‖ ≤ ‖y - xk‖ + ‖(1 - f y) • xk‖ := norm_add_le _ _
        _ = dk + (1 - f y) := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), hxk, mul_one]
        _ ≤ dk + (1 / 8 : ℝ) * dk := by linarith
        _ = (9 / 8 : ℝ) * dk := by ring
    obtain ⟨S, hSg, hSxk, hS_norm⟩ := hg_uit xk f hxk (le_of_eq hf_norm) hfxk vk hfvk
    have hS_le : ‖S‖ ≤ (9 / 8 : ℝ) * Λ₀ * dk := by
      calc ‖S‖ ≤ Λ₀ * ‖vk‖ := hS_norm
        _ ≤ Λ₀ * ((9 / 8 : ℝ) * dk) := mul_le_mul_of_nonneg_left hvk_norm (le_of_lt hΛ₀_pos)
        _ = (9 / 8 : ℝ) * Λ₀ * dk := by ring
    have hS_small : ‖S‖ ≤ 9 / (128 * Λ₀) := by
      have hr : Λ₀ * dk ≤ Λ₀ * (1 / (16 * Λ₀ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hdk_le.trans hr₀_le) (le_of_lt hΛ₀_pos)
      have hsimp : Λ₀ * (1 / (16 * Λ₀ ^ 2)) = 1 / (16 * Λ₀) := by
        field_simp [ne_of_gt hΛ₀_pos]
      have h1 : (9 / 8 : ℝ) * Λ₀ * dk ≤ (9 / 8 : ℝ) * (1 / (16 * Λ₀)) := by nlinarith
      have h2 : (9 / 8 : ℝ) * (1 / (16 * Λ₀)) = 9 / (128 * Λ₀) := by ring
      linarith
    have hS_9128 : ‖S‖ ≤ 9 / 128 := by
      have : 9 / (128 * Λ₀) ≤ 9 / 128 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hrem : ‖NormedSpace.exp S - 1 - S‖ ≤ (1 / 4 : ℝ) * dk := by
      have h1 := norm_exp_sub_one_sub_le S
      have hexp : Real.exp ‖S‖ ≤ 2 := (Real.exp_le_exp.mpr hS_9128).trans hexp_9128
      have hsq : ‖S‖ ^ 2 ≤ ((9 / 8 : ℝ) * Λ₀ * dk) * (9 / (128 * Λ₀)) := by
        rw [sq]; exact mul_le_mul hS_le hS_small (norm_nonneg S) (by positivity)
      have hprod : ((9 / 8 : ℝ) * Λ₀ * dk) * (9 / (128 * Λ₀)) = (81 / 1024 : ℝ) * dk := by
        field_simp [ne_of_gt hΛ₀_pos]; ring
      rw [hprod] at hsq
      have h2 : ‖S‖ ^ 2 * Real.exp ‖S‖ ≤ ((81 / 1024 : ℝ) * dk) * 2 :=
        mul_le_mul hsq hexp (Real.exp_nonneg _) (by positivity)
      linarith
    refine ⟨S, hSg, hS_le, ?_⟩
    have hdecomp : y - NormedSpace.exp S xk =
        -(1 - f y) • xk - (NormedSpace.exp S - 1 - S) xk := by
      have h1 : (NormedSpace.exp S - 1 - S) xk = NormedSpace.exp S xk - xk - vk := by
        simp [hSxk]
      rw [h1]
      dsimp [vk]
      rw [neg_smul]
      abel
    calc ‖y - NormedSpace.exp S xk‖
        ≤ ‖-(1 - f y) • xk‖ + ‖(NormedSpace.exp S - 1 - S) xk‖ := by
          rw [hdecomp]; exact norm_sub_le _ _
      _ ≤ (1 - f y) + ‖NormedSpace.exp S - 1 - S‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith), hxk, mul_one]
          have hop := (NormedSpace.exp S - 1 - S).le_opNorm xk
          rw [hxk, mul_one] at hop
          linarith
      _ ≤ (1 / 8 : ℝ) * dk + (1 / 4 : ℝ) * dk := by linarith
      _ ≤ (1 / 2 : ℝ) * dk := by linarith
  -- Build the inductive sequence (T_k, S_k, x_k) by Nat.rec
  -- State bundled as a subtype for clean recursion
  let State := { p : (X →L[ℝ] X) × X //
    p.1 x = p.2 ∧
    ‖p.2‖ = 1 ∧
    (∀ z : X, ‖p.1 z‖ = ‖z‖) ∧
    ‖y - p.2‖ ≤ r₀ }
  let stepFn : State → State × (X →L[ℝ] X) := fun st =>
    let S := Classical.choose (hStep st.1.2 st.2.2.1 st.2.2.2.2)
    let hS := Classical.choose_spec (hStep st.1.2 st.2.2.1 st.2.2.2.2)
    let U := NormedSpace.exp S
    let T' := U * st.1.1
    let x' := U st.1.2
    have hU_iso : ∀ z : X, ‖U z‖ = ‖z‖ := fun z => by
      simpa [U] using hg_skew S hS.1 1 z
    (⟨(T', x'),
      by simp [T', x', st.2.1],
      by rw [show ‖x'‖ = ‖st.1.2‖ from hU_iso _, st.2.2.1],
      fun z => by simp [T', hU_iso, st.2.2.2.1],
      by
        have h1 := hS.2.2
        have h2 := st.2.2.2.2
        have hnn := norm_nonneg (y - st.1.2)
        linarith⟩, S)
  let initState : State :=
    ⟨(1, x), rfl, hx, fun _ => rfl, hdist0⟩
  let stSeq : ℕ → State := fun k => Nat.rec initState (fun _ st => (stepFn st).1) k
  let Tseq : ℕ → X →L[ℝ] X := fun k => (stSeq k).1.1
  let xseq : ℕ → X := fun k => (stSeq k).1.2
  let Sseq : ℕ → X →L[ℝ] X := fun k => (stepFn (stSeq k)).2
  -- Extract properties of Sseq, Tseq, xseq
  have hS_mem : ∀ k, Sseq k ∈ g := fun k =>
    (Classical.choose_spec (hStep (stSeq k).1.2 (stSeq k).2.2.1 (stSeq k).2.2.2.2)).1
  have hS_norm_dk : ∀ k, ‖Sseq k‖ ≤ (9 / 8 : ℝ) * Λ₀ * ‖y - xseq k‖ := fun k =>
    (Classical.choose_spec (hStep (stSeq k).1.2 (stSeq k).2.2.1 (stSeq k).2.2.2.2)).2.1
  have hdk_step : ∀ k, ‖y - xseq (k + 1)‖ ≤ (1 / 2 : ℝ) * ‖y - xseq k‖ := fun k =>
    (Classical.choose_spec (hStep (stSeq k).1.2 (stSeq k).2.2.1 (stSeq k).2.2.2.2)).2.2
  have hT_succ : ∀ k, Tseq (k + 1) = NormedSpace.exp (Sseq k) * Tseq k := fun _ => rfl
  have hT_zero : Tseq 0 = 1 := rfl
  have hT_iso : ∀ k z, ‖Tseq k z‖ = ‖z‖ := fun k => (stSeq k).2.2.2.1
  have hT_apply_x : ∀ k, Tseq k x = xseq k := fun k => (stSeq k).2.1
  -- Geometric decay of d_k
  have hdk_geom : ∀ k, ‖y - xseq k‖ ≤ (1 / 2 : ℝ) ^ k * d₀ := by
    intro k
    induction k with
    | zero => simp [xseq, stSeq, initState, d₀]
    | succ k ih =>
      calc ‖y - xseq (k + 1)‖ ≤ (1 / 2 : ℝ) * ‖y - xseq k‖ := hdk_step k
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * d₀) := by linarith
        _ = (1 / 2 : ℝ) ^ (k + 1) * d₀ := by rw [pow_succ]; ring
  have hS_geom : ∀ k, ‖Sseq k‖ ≤ (9 / 8 : ℝ) * Λ₀ * d₀ * (1 / 2 : ℝ) ^ k := by
    intro k
    calc ‖Sseq k‖ ≤ (9 / 8 : ℝ) * Λ₀ * ‖y - xseq k‖ := hS_norm_dk k
      _ ≤ (9 / 8 : ℝ) * Λ₀ * ((1 / 2 : ℝ) ^ k * d₀) :=
          mul_le_mul_of_nonneg_left (hdk_geom k) (by positivity)
      _ = (9 / 8 : ℝ) * Λ₀ * d₀ * (1 / 2 : ℝ) ^ k := by ring
  have hS_le_9128 : ∀ k, ‖Sseq k‖ ≤ 9 / 128 := by
    intro k
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hΛd : Λ₀ * d₀ ≤ 1 / 16 := by
      calc Λ₀ * d₀ ≤ Λ₀ * r₀ := mul_le_mul_of_nonneg_left hdist0 (le_of_lt hΛ₀_pos)
        _ ≤ Λ₀ * (1 / (16 * Λ₀ ^ 2)) := mul_le_mul_of_nonneg_left hr₀_le (le_of_lt hΛ₀_pos)
        _ = 1 / (16 * Λ₀) := by field_simp [ne_of_gt hΛ₀_pos]
        _ ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc ‖Sseq k‖ ≤ (9 / 8 : ℝ) * (Λ₀ * d₀) * (1 / 2 : ℝ) ^ k := by linarith [hS_geom k]
      _ ≤ (9 / 8 : ℝ) * (1 / 16) * 1 := by
          have : (9 / 8 : ℝ) * (Λ₀ * d₀) ≤ (9 / 8 : ℝ) * (1 / 16) := by linarith
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
      _ = 9 / 128 := by norm_num
  -- Partial sum bound ∑_{j < k} ‖Sseq j‖ ≤ (9/4) Λ₀ d₀ ≤ 9/64
  have hS_sum : ∀ k, ∑ j ∈ Finset.range k, ‖Sseq j‖ ≤ (9 / 4 : ℝ) * Λ₀ * d₀ := by
    intro k
    calc ∑ j ∈ Finset.range k, ‖Sseq j‖
        ≤ ∑ j ∈ Finset.range k, ((9 / 8 : ℝ) * Λ₀ * d₀ * (1 / 2 : ℝ) ^ j) :=
          Finset.sum_le_sum fun j _ => hS_geom j
      _ = (9 / 8 : ℝ) * Λ₀ * d₀ * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j := by
          rw [← Finset.mul_sum]
      _ ≤ (9 / 8 : ℝ) * Λ₀ * d₀ * 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
          have hrew : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ k) := by ring
          linarith
      _ = (9 / 4 : ℝ) * Λ₀ * d₀ := by ring
  have hS_sum_964 : ∀ k, ∑ j ∈ Finset.range k, ‖Sseq j‖ ≤ 9 / 64 := by
    intro k
    have hΛd : Λ₀ * d₀ ≤ 1 / 16 := by
      calc Λ₀ * d₀ ≤ Λ₀ * r₀ := mul_le_mul_of_nonneg_left hdist0 (le_of_lt hΛ₀_pos)
        _ ≤ Λ₀ * (1 / (16 * Λ₀ ^ 2)) := mul_le_mul_of_nonneg_left hr₀_le (le_of_lt hΛ₀_pos)
        _ = 1 / (16 * Λ₀) := by field_simp [ne_of_gt hΛ₀_pos]
        _ ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [hS_sum k]
  -- Bound ‖Tseq k - 1‖ ≤ ∑_{j < k} (exp ‖Sseq j‖ - 1) ≤ exp(∑ ‖Sseq j‖) - 1 ≤ 151/1000
  -- AND ‖Tseq (k+1) - Tseq k‖ ≤ 2 * ‖Sseq k‖
  have hExp_sub_2x : ∀ t : ℝ, 0 ≤ t → t ≤ 9 / 128 → Real.exp t - 1 ≤ 2 * t := by
    intro t ht0 ht1
    have hb := Real.exp_bound (x := t) (by rw [abs_of_nonneg ht0]; linarith) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    have h1 := (abs_le.mp hb).2
    nlinarith
  have hT_sub_one_sum : ∀ k, ‖Tseq k - 1‖ ≤ ∑ j ∈ Finset.range k, (Real.exp ‖Sseq j‖ - 1) := by
    intro k
    induction k with
    | zero => simp [hT_zero]
    | succ k ih =>
      rw [hT_succ k, Finset.sum_range_succ]
      have hdecomp : NormedSpace.exp (Sseq k) * Tseq k - 1 =
          NormedSpace.exp (Sseq k) * (Tseq k - 1) + (NormedSpace.exp (Sseq k) - 1) := by
        rw [mul_sub, mul_one]; abel
      have hU_iso : ∀ z : X, ‖NormedSpace.exp (Sseq k) z‖ = ‖z‖ := fun z => by
        simpa using hg_skew (Sseq k) (hS_mem k) 1 z
      have hU_mul : ‖NormedSpace.exp (Sseq k) * (Tseq k - 1)‖ ≤ ‖Tseq k - 1‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
        change ‖NormedSpace.exp (Sseq k) ((Tseq k - 1) z)‖ ≤ ‖Tseq k - 1‖ * ‖z‖
        rw [hU_iso]
        exact ContinuousLinearMap.le_opNorm (Tseq k - 1) z
      calc ‖NormedSpace.exp (Sseq k) * Tseq k - 1‖
          ≤ ‖NormedSpace.exp (Sseq k) * (Tseq k - 1)‖ + ‖NormedSpace.exp (Sseq k) - 1‖ := by
            rw [hdecomp]; exact norm_add_le _ _
        _ ≤ ‖Tseq k - 1‖ + (Real.exp ‖Sseq k‖ - 1) :=
            add_le_add hU_mul (norm_exp_sub_one_le _)
        _ ≤ (∑ j ∈ Finset.range k, (Real.exp ‖Sseq j‖ - 1)) + (Real.exp ‖Sseq k‖ - 1) := by linarith
  have hSum_exp_super : ∀ (n : ℕ) (a : ℕ → ℝ), (∀ j, 0 ≤ a j) →
      ∑ j ∈ Finset.range n, (Real.exp (a j) - 1) ≤ Real.exp (∑ j ∈ Finset.range n, a j) - 1 := by
    intro n a ha
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.exp_add]
      have h1 : 1 ≤ Real.exp (∑ j ∈ Finset.range n, a j) :=
        Real.one_le_exp (Finset.sum_nonneg fun j _ => ha j)
      have h2 : 1 ≤ Real.exp (a n) := Real.one_le_exp (ha n)
      nlinarith
  have hT_sub_one_151 : ∀ k, ‖Tseq k - 1‖ ≤ (151 : ℝ) / 1000 := by
    intro k
    calc ‖Tseq k - 1‖ ≤ ∑ j ∈ Finset.range k, (Real.exp ‖Sseq j‖ - 1) := hT_sub_one_sum k
      _ ≤ Real.exp (∑ j ∈ Finset.range k, ‖Sseq j‖) - 1 := hSum_exp_super k _ fun _ => norm_nonneg _
      _ ≤ Real.exp (9 / 64 : ℝ) - 1 := by linarith [Real.exp_le_exp.mpr (hS_sum_964 k)]
      _ ≤ (151 : ℝ) / 1000 := hexp_964
  have hT_sub_one_lin : ∀ k, ‖Tseq k - 1‖ ≤ (9 / 2 : ℝ) * Λ₀ * d₀ := by
    intro k
    calc ‖Tseq k - 1‖ ≤ ∑ j ∈ Finset.range k, (Real.exp ‖Sseq j‖ - 1) := hT_sub_one_sum k
      _ ≤ ∑ j ∈ Finset.range k, (2 * ‖Sseq j‖) :=
          Finset.sum_le_sum fun j _ => hExp_sub_2x ‖Sseq j‖ (norm_nonneg _) (hS_le_9128 j)
      _ = 2 * ∑ j ∈ Finset.range k, ‖Sseq j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((9 / 4 : ℝ) * Λ₀ * d₀) := by linarith [hS_sum k]
      _ = (9 / 2 : ℝ) * Λ₀ * d₀ := by ring
  -- Tseq is Cauchy in operator norm -> converges to T
  have hT_step_dist : ∀ k, ‖Tseq (k + 1) - Tseq k‖ ≤ (9 / 4 : ℝ) * Λ₀ * d₀ * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [hT_succ k, show NormedSpace.exp (Sseq k) * Tseq k - Tseq k =
        (NormedSpace.exp (Sseq k) - 1) * Tseq k by rw [sub_mul, one_mul]]
    have hmul : ‖(NormedSpace.exp (Sseq k) - 1) * Tseq k‖ ≤ ‖NormedSpace.exp (Sseq k) - 1‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      change ‖(NormedSpace.exp (Sseq k) - 1) (Tseq k z)‖ ≤ ‖NormedSpace.exp (Sseq k) - 1‖ * ‖z‖
      calc ‖(NormedSpace.exp (Sseq k) - 1) (Tseq k z)‖
          ≤ ‖NormedSpace.exp (Sseq k) - 1‖ * ‖Tseq k z‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖NormedSpace.exp (Sseq k) - 1‖ * ‖z‖ := by rw [hT_iso k z]
    calc ‖(NormedSpace.exp (Sseq k) - 1) * Tseq k‖
        ≤ ‖NormedSpace.exp (Sseq k) - 1‖ := hmul
      _ ≤ Real.exp ‖Sseq k‖ - 1 := norm_exp_sub_one_le _
      _ ≤ 2 * ‖Sseq k‖ := hExp_sub_2x ‖Sseq k‖ (norm_nonneg _) (hS_le_9128 k)
      _ ≤ 2 * ((9 / 8 : ℝ) * Λ₀ * d₀ * (1 / 2 : ℝ) ^ k) := by linarith [hS_geom k]
      _ = (9 / 4 : ℝ) * Λ₀ * d₀ * (1 / 2 : ℝ) ^ k := by ring
  have hT_cauchy : CauchySeq Tseq := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) ((9 / 4 : ℝ) * Λ₀ * d₀) (by norm_num) fun k => ?_
    rw [dist_eq_norm, norm_sub_rev]
    exact hT_step_dist k
  obtain ⟨T, hT_lim⟩ := cauchySeq_tendsto_of_complete hT_cauchy
  -- Inductive BCH closure: W_k := opLog (Tseq k - 1) satisfies W_k ∈ g, exp W_k = Tseq k, ‖W_k‖ ≤ 1637/10000
  let Wseq : ℕ → X →L[ℝ] X := fun k => opLog (Tseq k - 1)
  have hW_norm : ∀ k, ‖Wseq k‖ ≤ (1637 : ℝ) / 10000 := by
    intro k
    have h151 := hT_sub_one_151 k
    calc ‖Wseq k‖ ≤ -Real.log (1 - ‖Tseq k - 1‖) := norm_opLog_le (by linarith)
      _ ≤ -Real.log (1 - (151 : ℝ) / 1000) := by
          have : Real.log (1 - (151 : ℝ) / 1000) ≤ Real.log (1 - ‖Tseq k - 1‖) :=
            Real.log_le_log (by norm_num) (by linarith)
          linarith
      _ ≤ (1637 : ℝ) / 10000 := hlog_1637
  have hW_ind : ∀ k, Wseq k ∈ g ∧ NormedSpace.exp (Wseq k) = Tseq k := by
    intro k
    induction k with
    | zero =>
      have hW0 : Wseq 0 = 0 := by simp [Wseq, hT_zero, opLog]
      rw [hW0]
      exact ⟨hg_lie.2.1, by simp [hT_zero]⟩
    | succ k ih =>
      have hsum_lt : 2 * (‖Sseq k‖ + ‖Wseq k‖) < Real.log 2 := by
        have h1 : ‖Sseq k‖ + ‖Wseq k‖ ≤ (9 : ℝ) / 128 + (1637 : ℝ) / 10000 :=
          add_le_add (hS_le_9128 k) (hW_norm k)
        linarith
      obtain ⟨Ck, hCk_g, hCk_exp, hCk_norm⟩ :=
        hBCH X g hg_lie (Sseq k) (hS_mem k) (Wseq k) ih.1 hsum_lt
      have hCk_lt_log2 : ‖Ck‖ < Real.log 2 := by
        have h1 : 2 * (‖Sseq k‖ + ‖Wseq k‖) ≤ (2 : ℝ) * ((9 : ℝ) / 128 + (1637 : ℝ) / 10000) := by
          linarith [hS_le_9128 k, hW_norm k]
        have hexp_le : Real.exp (2 * (‖Sseq k‖ + ‖Wseq k‖)) ≤
            Real.exp ((2 : ℝ) * ((9 : ℝ) / 128 + (1637 : ℝ) / 10000)) :=
          Real.exp_le_exp.mpr h1
        have hpos_rhs : 0 < 2 - Real.exp ((2 : ℝ) * ((9 : ℝ) / 128 + (1637 : ℝ) / 10000)) := by
          have : Real.exp ((2 : ℝ) * ((9 : ℝ) / 128 + (1637 : ℝ) / 10000)) < 2 := by
            calc Real.exp ((2 : ℝ) * ((9 : ℝ) / 128 + (1637 : ℝ) / 10000))
                < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr ha0_lt_log2
              _ = 2 := Real.exp_log two_pos
          linarith
        have hlog_le : Real.log (2 - Real.exp ((2 : ℝ) * ((9 : ℝ) / 128 + (1637 : ℝ) / 10000))) ≤
            Real.log (2 - Real.exp (2 * (‖Sseq k‖ + ‖Wseq k‖))) :=
          Real.log_le_log hpos_rhs (by linarith)
        linarith
      have hCk_T : NormedSpace.exp Ck = Tseq (k + 1) := by
        rw [hCk_exp, ih.2, hT_succ k]
      have hW_eq : Wseq (k + 1) = Ck := by
        dsimp [Wseq]
        rw [← hCk_T]
        exact opLog_exp_sub_one hCk_lt_log2
      rw [hW_eq]
      exact ⟨hCk_g, hCk_T⟩
  -- Pass to limit k → ∞
  set W : X →L[ℝ] X := opLog (T - 1)
  have hW_lim : Tendsto Wseq atTop (nhds W) :=
    tendsto_opLog (hT_lim.sub tendsto_const_nhds) fun k => by linarith [hT_sub_one_151 k]
  have hW_mem : W ∈ g := hg_lie.1.mem_of_tendsto hW_lim (Eventually.of_forall fun k => (hW_ind k).1)
  have hexp_W : NormedSpace.exp W = T := by
    have h1 : Tendsto (fun k => NormedSpace.exp (Wseq k)) atTop (nhds (NormedSpace.exp W)) := by
      have hexp_eq : ∀ A : X →L[ℝ] X, NormedSpace.exp A = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • A ^ n := fun A =>
        (by simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A :
          HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A)).tsum_eq.symm
      simp_rw [hexp_eq]
      have hu_exp : Summable (fun n : ℕ => (max 1 ‖(1 : X →L[ℝ] X)‖) * ((1 : ℝ) ^ n / (n.factorial : ℝ))) :=
        ((by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (1 : ℝ) :
          HasSum (fun n : ℕ => (1 : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp 1)).summable).mul_left _
      refine tendsto_tsum_of_dom hu_exp
        (fun n => (hW_lim.pow n).const_smul ((n.factorial : ℝ)⁻¹))
        (fun k n => ?_)
      rw [norm_smul, Real.norm_of_nonneg (by positivity), one_pow, one_div]
      cases n with
      | zero =>
        simp only [Nat.factorial, Nat.cast_one, inv_one, pow_zero, one_mul, mul_one]
        exact le_max_right 1 _
      | succ m =>
        have hW1 : ‖Wseq k‖ ≤ 1 := le_trans (hW_norm k) (by norm_num)
        have hpow : ‖Wseq k ^ (m + 1)‖ ≤ 1 :=
          (norm_pow_le' _ (Nat.succ_pos m)).trans (pow_le_one₀ (norm_nonneg _) hW1)
        have h1le : (1 : ℝ) ≤ max 1 ‖(1 : X →L[ℝ] X)‖ := le_max_left 1 _
        calc (((m + 1).factorial : ℝ)⁻¹) * ‖Wseq k ^ (m + 1)‖
            ≤ (((m + 1).factorial : ℝ)⁻¹) * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ max 1 ‖(1 : X →L[ℝ] X)‖ * (((m + 1).factorial : ℝ)⁻¹) := by
              rw [mul_one]
              have hfac_nn : (0 : ℝ) ≤ (((m + 1).factorial : ℝ)⁻¹) := by positivity
              have := mul_le_mul_of_nonneg_right h1le hfac_nn
              linarith
    have h2 : (fun k => NormedSpace.exp (Wseq k)) = Tseq := funext fun k => (hW_ind k).2
    rw [h2] at h1
    exact tendsto_nhds_unique h1 hT_lim
  have hTx : T x = y := by
    have h1 : Tendsto (fun k => Tseq k x) atTop (nhds (T x)) :=
      ((ContinuousLinearMap.apply ℝ X x).continuous.tendsto T).comp hT_lim
    have h2 : Tendsto xseq atTop (nhds y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * d₀) atTop (nhds 0) := by
        simpa [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const d₀
      exact squeeze_zero (f := fun k => ‖xseq k - y‖) (g := fun k => (1 / 2 : ℝ) ^ k * d₀)
        (fun k => norm_nonneg _)
        (fun k => by rw [norm_sub_rev]; exact hdk_geom k)
        h0
    have heq : (fun k => Tseq k x) = xseq := funext hT_apply_x
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hW_norm_le : ‖W‖ ≤ (1637 : ℝ) / 10000 :=
    le_of_tendsto hW_lim.norm (Eventually.of_forall hW_norm)
  have hT_sub_one_final : ‖T - 1‖ ≤ (9 / 2 : ℝ) * Λ₀ * d₀ :=
    le_of_tendsto (hT_lim.sub tendsto_const_nhds).norm (Eventually.of_forall hT_sub_one_lin)
  exact ⟨W, hW_mem, by rw [hexp_W, hTx], hW_norm_le, by rwa [hexp_W]⟩

end NewtonBCH

end MicrotransitiveBanachSpacesAreHilbert.Problem15

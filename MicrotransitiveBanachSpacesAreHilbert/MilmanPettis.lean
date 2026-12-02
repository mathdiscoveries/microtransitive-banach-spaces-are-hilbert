/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
-- Self-contained proof of the Milman–Pettis reflexivity theorem.
module

public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Lp.PiLp

/-! The Milman–Pettis theorem: a uniformly convex real Banach space is reflexive. The proof is
self-contained: an element `F` of the bidual of norm at most one agrees, on any finite
family of functionals, with points of the unit ball up to any `δ > 0` (separation in
`ι → ℝ`), and the uniform estimate `exists_close_of_apply_near_one` (below) turns these
approximations into a Cauchy sequence whose limit represents `F`. No Goldstine theorem is
needed. -/

public section

namespace MicrotransitiveBanachSpacesAreHilbert

open Metric

/-! ### The uniform estimate

Two points of the unit ball on which one functional of norm at most one is nearly `1` are
close, uniformly in the points and the functional. -/

section UniformEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]

theorem exists_close_of_apply_near_one {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ f : StrongDual ℝ E, ‖f‖ ≤ 1 → ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      1 - η < f u → 1 - η < f v → ‖u - v‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε
  refine ⟨δ / 2, half_pos hδ, fun f hf u v hu hv hfu hfv => ?_⟩
  by_contra hlt
  have hsum := h hu hv (not_lt.1 hlt)
  have hle : f (u + v) ≤ ‖u + v‖ :=
    (le_abs_self _).trans <| (f.le_opNorm _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) hf)
  rw [map_add] at hle
  linarith

end UniformEstimate

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A functional on `ι → ℝ` is a weighted sum of the coordinates. -/
theorem apply_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : StrongDual ℝ (ι → ℝ))
    (v : ι → ℝ) : φ v = ∑ i, v i * φ (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- An element of the bidual of norm at most one agrees with a point of the unit ball on any
finite family of functionals, up to any `δ > 0`. -/
theorem exists_approx_of_norm_le_one {ι : Type*} [Fintype ι]
    {F : StrongDual ℝ (StrongDual ℝ Y)} (hF : ‖F‖ ≤ 1) (f : ι → StrongDual ℝ Y) {δ : ℝ}
    (hδ : 0 < δ) : ∃ y : Y, ‖y‖ ≤ 1 ∧ ∀ i, |f i y - F (f i)| < δ := by
  classical
  let L : Y →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => (f i : Y →ₗ[ℝ] ℝ)
  let C : Set (ι → ℝ) := closure (L '' closedBall 0 1)
  have hC : Convex ℝ C := ((convex_closedBall (0 : Y) 1).linear_image L).closure
  let p : ι → ℝ := fun i => F (f i)
  have hp : p ∈ C := by
    by_contra hp
    obtain ⟨φ, u, hφp, hφC⟩ := geometric_hahn_banach_point_closed hC isClosed_closure hp
    let g : StrongDual ℝ Y := ∑ i, φ (Pi.single i 1) • f i
    have hgL : ∀ y, g y = φ (L y) := by
      intro y
      rw [apply_eq_sum_single φ (L y)]
      simp [g, L, mul_comm]
    have hgF : F g = φ p := by
      rw [apply_eq_sum_single φ p]
      simp [g, p, map_sum, mul_comm]
    have hball : ∀ y : Y, ‖y‖ ≤ 1 → u < g y := fun y hy => by
      rw [hgL]
      exact hφC _ (subset_closure ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩)
    have hu : u < 0 := by simpa using hball 0 (by simp)
    have hg : ‖g‖ ≤ -u := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) fun y hy => ?_
      have h1 := hball y hy.le
      have h2 := hball (-y) (by rw [norm_neg, hy])
      rw [map_neg] at h2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hFg : -‖g‖ ≤ F g := by
      have := (F.le_opNorm g).trans (mul_le_of_le_one_left (norm_nonneg _) hF)
      have := neg_abs_le (F g)
      rw [Real.norm_eq_abs] at *
      linarith
    linarith
  obtain ⟨_, ⟨y, hy, rfl⟩, hdist⟩ := mem_closure_iff.1 hp δ hδ
  refine ⟨y, mem_closedBall_zero_iff.1 hy, fun i => ?_⟩
  have := (dist_le_pi_dist p (L y) i).trans_lt hdist
  rwa [Real.dist_eq, abs_sub_comm] at this

/-- An element of the bidual of norm one nearly attains its norm on a functional of norm at
most one. -/
theorem exists_apply_near_one {F : StrongDual ℝ (StrongDual ℝ Y)} (hF : ‖F‖ = 1) {r : ℝ}
    (hr : r < 1) : ∃ h : StrongDual ℝ Y, ‖h‖ ≤ 1 ∧ r < F h := by
  obtain ⟨h, hh, hFh⟩ := F.exists_lt_apply_of_lt_opNorm (hF.symm ▸ hr)
  rcases le_or_gt 0 (F h) with h0 | h0
  · exact ⟨h, hh.le, by rwa [Real.norm_eq_abs, abs_of_nonneg h0] at hFh⟩
  · refine ⟨-h, by rw [norm_neg]; exact hh.le, ?_⟩
    rwa [Real.norm_eq_abs, abs_of_neg h0, ← map_neg] at hFh

variable [CompleteSpace Y] [UniformConvexSpace Y]

/-- Elements of the bidual of norm one are evaluations. -/
theorem exists_eq_inclusionInDoubleDual_of_norm_eq_one {F : StrongDual ℝ (StrongDual ℝ Y)}
    (hF : ‖F‖ = 1) : ∃ y : Y, NormedSpace.inclusionInDoubleDual ℝ Y y = F := by
  -- `e n = 1 / (n + 1)`, and functionals `h n` with `F (h n) > 1 - e n`.
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  have helim : Filter.Tendsto e Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∀ n, ∃ h : StrongDual ℝ Y, ‖h‖ ≤ 1 ∧ 1 - e n < F h := fun n =>
    exists_apply_near_one hF (by linarith [he0 n])
  choose h hh hFh using hex
  -- Two points of the ball approximating `F` on `h n` to within `e n` are close.
  have hclose : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ u v : Y, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |h n u - F (h n)| < e n → |h n v - F (h n)| < e n → ‖u - v‖ < ε := by
    intro ε hε
    obtain ⟨η, hη, hη'⟩ := exists_close_of_apply_near_one (E := Y) hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 helim) (η / 2) (half_pos hη)
    refine ⟨N, fun n hn u v hu hv hhu hhv => hη' (h n) (hh n) u v hu hv ?_ ?_⟩
    all_goals
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (he0 n)] at this
      have := hFh n
      rw [abs_lt] at hhu hhv
      linarith
  -- `w n` approximates `F` on `h n`; it is Cauchy.
  have hw : ∀ n, ∃ w : Y, ‖w‖ ≤ 1 ∧ ∀ i : Fin 1, |![h n] i w - F (![h n] i)| < e n :=
    fun n => exists_approx_of_norm_le_one hF.le _ (he0 n)
  choose w hw1 hw2 using hw
  have hw2' : ∀ n, |h n (w n) - F (h n)| < e n := fun n => hw2 n 0
  have hcauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hclose (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    obtain ⟨z, hz, hz'⟩ := exists_approx_of_norm_le_one hF.le ![h m, h n]
      (lt_min (he0 m) (he0 n))
    have hzm : |h m z - F (h m)| < e m := (hz' 0).trans_le (min_le_left _ _)
    have hzn : |h n z - F (h n)| < e n := (hz' 1).trans_le (min_le_right _ _)
    have h1 := hN m hm _ _ (hw1 m) hz (hw2' m) hzm
    have h2 := hN n hn _ _ (hw1 n) hz (hw2' n) hzn
    rw [dist_eq_norm]
    calc ‖w m - w n‖ = ‖(w m - z) - (w n - z)‖ := by congr 1; abel
      _ ≤ ‖w m - z‖ + ‖w n - z‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y, ?_⟩
  ext g
  rw [NormedSpace.dual_def]
  -- `|g y - F g| ≤ ε` for every `ε > 0`.
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hε' : 0 < ε / (2 * (‖g‖ + 1) + 1) := by positivity
  set ε' := ε / (2 * (‖g‖ + 1) + 1) with hε'def
  obtain ⟨N₁, hN₁⟩ := hclose ε' hε'
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hy ε' hε'
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.1 helim) ε' hε'
  set n := max N₁ (max N₂ N₃)
  obtain ⟨z, hz, hz'⟩ := exists_approx_of_norm_le_one hF.le ![h n, g] (he0 n)
  have hzw := hN₁ n (le_max_left _ _) _ _ (hw1 n) hz (hw2' n) (hz' 0)
  have hyw := hN₂ n ((le_max_left _ _).trans (le_max_right _ _))
  have hen := hN₃ n ((le_max_right _ _).trans (le_max_right _ _))
  rw [Real.dist_eq, sub_zero, abs_of_pos (he0 n)] at hen
  rw [dist_eq_norm] at hyw
  have hgz : |g z - F g| < e n := hz' 1
  have hyz : ‖y - z‖ < 2 * ε' := by
    calc ‖y - z‖ = ‖(w n - z) - (w n - y)‖ := by congr 1; abel
      _ ≤ ‖w n - z‖ + ‖w n - y‖ := norm_sub_le _ _
      _ < ε' + ε' := add_lt_add hzw hyw
      _ = 2 * ε' := by ring
  have hgyz : |g y - g z| ≤ ‖g‖ * (2 * ε') := by
    rw [← map_sub, ← Real.norm_eq_abs]
    exact (g.le_opNorm _).trans (by gcongr)
  rw [Real.dist_eq]
  calc |g y - F g| = |(g y - g z) + (g z - F g)| := by ring_nf
    _ ≤ |g y - g z| + |g z - F g| := abs_add_le _ _
    _ ≤ ‖g‖ * (2 * ε') + ε' := add_le_add hgyz (hgz.trans hen).le
    _ ≤ (2 * (‖g‖ + 1) + 1) * ε' := by nlinarith [norm_nonneg g]
    _ = ε := by rw [hε'def]; field_simp

/-- Milman–Pettis: a uniformly convex real Banach space is reflexive. -/
theorem inclusionInDoubleDual_surjective :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y) := by
  intro F
  rcases eq_or_ne F 0 with rfl | hF
  · exact ⟨0, map_zero _⟩
  have hn : ‖F‖ ≠ 0 := fun h0 => hF ((ContinuousLinearMap.opNorm_zero_iff F).1 h0)
  have hpos : 0 < ‖F‖ := lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg F) (Ne.symm hn)
  have h1 : ‖‖F‖⁻¹ • F‖ ≤ 1 := (ContinuousLinearMap.opNorm_smul_le _ _).trans <| by
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hn]
  have h2 : ‖F‖ * 1 ≤ ‖F‖ * ‖‖F‖⁻¹ • F‖ := by
    rw [mul_one]
    conv_lhs => rw [← smul_inv_smul₀ hn F]
    exact (ContinuousLinearMap.opNorm_smul_le _ _).trans <| by rw [Real.norm_eq_abs, abs_of_pos hpos]
  obtain ⟨y, hy⟩ := exists_eq_inclusionInDoubleDual_of_norm_eq_one
    (F := ‖F‖⁻¹ • F) (le_antisymm h1 (le_of_mul_le_mul_left h2 hpos))
  refine ⟨‖F‖ • y, ?_⟩
  rw [map_smul, hy, smul_inv_smul₀ hn]

end MicrotransitiveBanachSpacesAreHilbert

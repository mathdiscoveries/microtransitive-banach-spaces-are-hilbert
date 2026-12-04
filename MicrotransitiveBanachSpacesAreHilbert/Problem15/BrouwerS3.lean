/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Problem 1.5 — Pure-Kernel Proof of Brouwer's Theorem on `S³` (`C10b`)

This module discharges **C10b** (`IdS3NotNullHomotopic`, Brouwer 1911) from
`Problem15.HeadlineDefs` in pure-kernel Lean 4 (`0 sorry`, `0 warnings`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

## Proof Overview (Milnor 1978, Analytic Proof on `ℝ⁴`)
1. Reparametrize a hypothetical null-homotopy `H : [0, 1] × S³ → S³` so it is constant in `t`
   near `t = 0` and `t = 1`, extend radially to continuous `r : ℝ⁴ → S³`, mollify via
   `Continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le`, blend with `x / ‖x‖` on
   `3/4 ≤ ‖x‖ ≤ 7/8` via a `ContDiffBump (0 : ℝ⁴)`, and normalize to obtain `f : ℝ⁴ → ℝ⁴`
   which is `C^∞`, satisfies `‖f x‖ = 1` everywhere, and agrees with `x / ‖x‖` for `‖x‖ ≥ 7/8`.
2. Extend `f - id` by `0` outside `closedBall 0 1` to obtain a globally Lipschitz `h : ℝ⁴ → ℝ⁴`.
   For small `t > 0`, `x ↦ y - t • h x` is a `1/2`-contraction (`ContractingWith.exists_fixedPoint`),
   so `F_t x := (1 - t) • x + t • f x` maps `ball 0 1` bijectively onto `ball 0 1`.
3. For small `t > 0`, `det (D F_t(x)) > 0` on `ball 0 1`, so `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`
   gives `V t := ∫ x in ball 0 1, det (D F_t(x)) = volume.real (ball 0 1) > 0`.
4. Expanding `det (D F_t(x))` via `Matrix.det_apply` and `Finset.prod_add` shows `V t` is a
   polynomial in `t`, hence constant for all `t ∈ ℝ`, so `V 1 = volume.real (ball 0 1) > 0`.
5. Yet `‖f x‖² = 1` implies `⟪fderiv ℝ f x v, f x⟫_ℝ = 0` for all `v`, forcing `det (D f(x)) = 0`
   everywhere and thus `V 1 = 0`, contradiction.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter MeasureTheory Topology
open scoped ContDiff InnerProductSpace NNReal Polynomial

private abbrev Euc4 := EuclideanSpace ℝ (Fin 4)
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-! ### Section 1: Smooth Unit-Sphere Retraction from a Null-Homotopy -/

section Smoothing

private lemma smooth_retraction_of_nullHomotopy
    (H : unitInterval × Metric.sphere (0 : Euc4) 1 → Metric.sphere (0 : Euc4) 1)
    (c : Metric.sphere (0 : Euc4) 1)
    (hH_cont : Continuous H) (hH0 : ∀ x, H (0, x) = x) (hH1 : ∀ x, H (1, x) = c) :
    ∃ f : Euc4 → Euc4,
      ContDiff ℝ ∞ f ∧
      (∀ x : Euc4, ‖f x‖ = 1) ∧
      (∀ x : Euc4, (7 / 8 : ℝ) ≤ ‖x‖ → f x = ‖x‖⁻¹ • x) := by
  let τ : ℝ → unitInterval := fun s =>
    ⟨max 0 (min 1 (2 * s - 1 / 2)),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hτ_cont : Continuous τ :=
    Continuous.subtype_mk
      (continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const))) _
  have hτ_zero : ∀ s : ℝ, s ≤ 1 / 4 → τ s = 0 := by
    intro s hs
    apply Subtype.ext
    change max (0 : ℝ) (min 1 (2 * s - 1 / 2)) = 0
    have h1 : 2 * s - 1 / 2 ≤ 0 := by linarith
    have h2 : min (1 : ℝ) (2 * s - 1 / 2) ≤ 0 := (min_le_right _ _).trans h1
    exact max_eq_left h2
  have hτ_one : ∀ s : ℝ, 3 / 4 ≤ s → τ s = 1 := by
    intro s hs
    apply Subtype.ext
    change max (0 : ℝ) (min 1 (2 * s - 1 / 2)) = 1
    have h1 : (1 : ℝ) ≤ 2 * s - 1 / 2 := by linarith
    rw [min_eq_left h1]
    norm_num
  let projS : Euc4 → Metric.sphere (0 : Euc4) 1 := fun x =>
    if hx : x = 0 then c
    else ⟨‖x‖⁻¹ • x, by
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩
  let r : Euc4 → Euc4 := fun x => (H (τ (1 - ‖x‖), projS x)).1
  have hr_norm : ∀ x : Euc4, ‖r x‖ = 1 := fun x => by
    have h := (H (τ (1 - ‖x‖), projS x)).2
    rw [Metric.mem_sphere, dist_zero_right] at h
    exact h
  have hr_small : ∀ x : Euc4, ‖x‖ ≤ 1 / 4 → r x = c.1 := by
    intro x hx
    dsimp only [r]
    rw [hτ_one (1 - ‖x‖) (by linarith), hH1]
  have hr_large : ∀ x : Euc4, 3 / 4 ≤ ‖x‖ → r x = ‖x‖⁻¹ • x := by
    intro x hx
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    dsimp only [r]
    rw [hτ_zero (1 - ‖x‖) (by linarith), hH0]
    simp [projS, hx_ne]
  have hr_cont : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hlt : ‖x₀‖ < 1 / 4
    · have hev : r =ᶠ[𝓝 x₀] fun _ => c.1 := by
        have hopen : IsOpen (Metric.ball (0 : Euc4) (1 / 4)) := Metric.isOpen_ball
        have hmem : x₀ ∈ Metric.ball (0 : Euc4) (1 / 4) := by
          simpa [Metric.mem_ball, dist_zero_right] using hlt
        filter_upwards [hopen.mem_nhds hmem] with x hx
        rw [Metric.mem_ball, dist_zero_right] at hx
        exact hr_small x hx.le
      exact continuousAt_const.congr hev.symm
    · have hne₀ : ‖x₀‖ ≠ 0 := by linarith
      have hx₀_ne : x₀ ≠ 0 := norm_ne_zero_iff.mp hne₀
      have hproj_cont : ContinuousAt projS x₀ := by
        rw [ContinuousAt, tendsto_subtype_rng]
        have hev : (fun x : Euc4 => (projS x).1) =ᶠ[𝓝 x₀] fun x => ‖x‖⁻¹ • x := by
          have hopen : IsOpen {x : Euc4 | x ≠ 0} := isOpen_ne
          filter_upwards [hopen.mem_nhds hx₀_ne] with x hx
          simp [projS, hx]
        have hcont_smul : ContinuousAt (fun x : Euc4 => ‖x‖⁻¹ • x) x₀ :=
          (continuous_norm.continuousAt.inv₀ hne₀).smul continuousAt_id
        exact hcont_smul.congr hev.symm
      have hτ_at : ContinuousAt (fun x : Euc4 => τ (1 - ‖x‖)) x₀ :=
        hτ_cont.continuousAt.comp (continuousAt_const.sub continuous_norm.continuousAt)
      exact continuous_subtype_val.continuousAt.comp
        (hH_cont.continuousAt.comp (hτ_at.prodMk hproj_cont))
  -- Mollify `r` so `‖g x - r x‖ ≤ 1/4` on `closedBall 0 1`
  have huc : UniformContinuousOn r (Metric.closedBall (0 : Euc4) 2) :=
    (isCompact_closedBall (0 : Euc4) 2).uniformContinuousOn_of_continuous hr_cont.continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (1 / 4) (by norm_num)
  let δ : ℝ := min δ₁ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by norm_num)
  obtain ⟨g, hg_smooth, hg_approx⟩ :=
    hr_cont.exists_contDiff_dist_le_of_forall_mem_ball_dist_le hδ_pos
  have hg_close : ∀ a : Euc4, ‖a‖ ≤ 1 → ‖g a - r a‖ ≤ 1 / 4 := by
    intro a ha
    have hdist : dist (g a) (r a) ≤ 1 / 4 := by
      refine hg_approx a (1 / 4) fun x hx => ?_
      have hx_dist : dist x a < min δ₁ (1 / 2) := Metric.mem_ball.mp hx
      have hx_le2 : x ∈ Metric.closedBall (0 : Euc4) 2 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hxa : ‖x - a‖ < 1 / 2 := by
          rw [← dist_eq_norm]
          exact (lt_min_iff.mp hx_dist).2
        have htri : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by simpa [sub_add_cancel] using norm_add_le (x - a) a
        linarith
      have ha_le2 : a ∈ Metric.closedBall (0 : Euc4) 2 := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      exact (hδ₁ x hx_le2 a ha_le2 (lt_min_iff.mp hx_dist).1).le
    simpa [dist_eq_norm] using hdist
  -- Blend `g` with `‖x‖⁻¹ • x` using a radial bump `φ` (`1` on `≤ 3/4`, `0` on `≥ 7/8`)
  let φ : ContDiffBump (0 : Euc4) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
  let fTilde : Euc4 → Euc4 := fun x => φ x • g x + (1 - φ x) • (‖x‖⁻¹ • x)
  have hfTilde_smooth : ContDiff ℝ ∞ fTilde := by
    have h1 : ContDiff ℝ ∞ (fun x : Euc4 => φ x • g x) := φ.contDiff.smul hg_smooth
    have h2 : ContDiff ℝ ∞ (fun x : Euc4 => (1 - φ x) • (‖x‖⁻¹ • x)) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hlt : ‖x‖ < 3 / 4
      · have hev : (fun y : Euc4 => (1 - φ y) • (‖y‖⁻¹ • y)) =ᶠ[𝓝 x] fun _ => (0 : Euc4) := by
          have hmem : x ∈ Metric.ball (0 : Euc4) (3 / 4) := by
            simpa [Metric.mem_ball, dist_zero_right] using hlt
          filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
          have hy_cb : y ∈ Metric.closedBall (0 : Euc4) φ.rIn := by
            rw [Metric.mem_ball] at hy
            rw [Metric.mem_closedBall]
            exact hy.le
          rw [φ.one_of_mem_closedBall hy_cb, sub_self, zero_smul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hx_ne : x ≠ 0 := by
          intro hx0; subst hx0; norm_num at hlt
        have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
        have htail : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖y‖⁻¹ • y) x :=
          ((contDiffAt_id.norm ℝ hx_ne).inv hnorm_ne).smul contDiffAt_id
        exact (contDiffAt_const.sub φ.contDiffAt).smul htail
    exact h1.add h2
  have hfTilde_ge : ∀ x : Euc4, (3 / 4 : ℝ) ≤ ‖fTilde x‖ := by
    intro x
    by_cases h1 : ‖x‖ ≤ 3 / 4
    · have hx_cb : x ∈ Metric.closedBall (0 : Euc4) φ.rIn := by
        simpa [φ, Metric.mem_closedBall, dist_zero_right] using h1
      have hfx : fTilde x = g x := by simp [fTilde, φ.one_of_mem_closedBall hx_cb]
      rw [hfx]
      have hclose := hg_close x (by linarith)
      have htri : ‖r x‖ ≤ ‖g x‖ + ‖g x - r x‖ := by
        calc ‖r x‖ = ‖g x + (r x - g x)‖ := by congr 1; abel
          _ ≤ ‖g x‖ + ‖r x - g x‖ := norm_add_le _ _
          _ = ‖g x‖ + ‖g x - r x‖ := by rw [norm_sub_rev]
      rw [hr_norm x] at htri
      linarith
    · by_cases h2 : ‖x‖ ≤ 7 / 8
      · have hrx : r x = ‖x‖⁻¹ • x := hr_large x (by linarith)
        have hdiff : fTilde x - r x = φ x • (g x - r x) := by
          dsimp only [fTilde]
          rw [← hrx, sub_smul, one_smul, smul_sub]
          abel
        have hφ_nn : 0 ≤ φ x := φ.nonneg
        have hφ_le : φ x ≤ 1 := φ.le_one
        have hclose := hg_close x (by linarith)
        have hdn : ‖fTilde x - r x‖ ≤ 1 / 4 := by
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hφ_nn]
          nlinarith [norm_nonneg (g x - r x)]
        have htri : ‖r x‖ ≤ ‖fTilde x‖ + ‖fTilde x - r x‖ := by
          calc ‖r x‖ = ‖fTilde x + (r x - fTilde x)‖ := by congr 1; abel
            _ ≤ ‖fTilde x‖ + ‖r x - fTilde x‖ := norm_add_le _ _
            _ = ‖fTilde x‖ + ‖fTilde x - r x‖ := by rw [norm_sub_rev]
        rw [hr_norm x] at htri
        linarith
      · have hdist : φ.rOut ≤ dist x 0 := by
          simpa [φ, dist_zero_right] using le_of_not_ge h2
        have hfx : fTilde x = ‖x‖⁻¹ • x := by simp [fTilde, φ.zero_of_le_dist hdist]
        have hpos : 0 < ‖x‖ := by linarith
        rw [hfx, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
        norm_num
  have hfTilde_ne : ∀ x : Euc4, fTilde x ≠ 0 := fun x =>
    norm_ne_zero_iff.mp (by linarith [hfTilde_ge x])
  let f : Euc4 → Euc4 := fun x => ‖fTilde x‖⁻¹ • fTilde x
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ((hfTilde_smooth.contDiffAt.norm ℝ (hfTilde_ne x)).inv
      (norm_ne_zero_iff.mpr (hfTilde_ne x))).smul hfTilde_smooth.contDiffAt
  · intro x
    have hpos : 0 < ‖fTilde x‖ := norm_pos_iff.mpr (hfTilde_ne x)
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  · intro x hx
    have hdist : φ.rOut ≤ dist x 0 := by simpa [φ, dist_zero_right] using hx
    have hfx : fTilde x = ‖x‖⁻¹ • x := by simp [fTilde, φ.zero_of_le_dist hdist]
    have hpos : 0 < ‖x‖ := by linarith
    have hnorm1 : ‖fTilde x‖ = 1 := by
      rw [hfx, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    dsimp only [f]
    rw [hnorm1, inv_one, one_smul, hfx]

end Smoothing

/-! ### Section 2: Global Lipschitz Perturbation and Bijectivity on the Open Unit Ball -/

section HomotopyBijection

private lemma exists_lipschitz_zero_outside
    {f : Euc4 → Euc4} (hf_smooth : ContDiff ℝ ∞ f)
    (hf_sphere : ∀ x : Euc4, ‖x‖ = 1 → f x = x) :
    ∃ C : ℝ≥0, LipschitzWith C (fun x : Euc4 => if ‖x‖ ≤ 1 then f x - x else 0) := by
  let h₀ : Euc4 → Euc4 := fun x => f x - x
  have hh₀_smooth : ContDiff ℝ ∞ h₀ := hf_smooth.sub contDiff_id
  have hh₀_diff : Differentiable ℝ h₀ := hh₀_smooth.differentiable (by simp)
  have hcont_norm : Continuous (fun x : Euc4 => ‖fderiv ℝ h₀ x‖) :=
    (hh₀_smooth.continuous_fderiv (by simp)).norm
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Euc4) 1).exists_bound_of_continuousOn
    hcont_norm.continuousOn
  let C : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hbound : ∀ x ∈ Metric.closedBall (0 : Euc4) 1, ‖fderiv ℝ h₀ x‖ ≤ (C : ℝ) := by
    intro x hx
    have h1 := hB x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left B 0)
  have hlip_cb : ∀ x ∈ Metric.closedBall (0 : Euc4) 1, ∀ y ∈ Metric.closedBall (0 : Euc4) 1,
      ‖h₀ x - h₀ y‖ ≤ (C : ℝ) * ‖x - y‖ := fun x hx y hy => by
    simpa [norm_sub_rev] using
      (convex_closedBall (0 : Euc4) 1).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hh₀_diff z) hbound hy hx
  let h : Euc4 → Euc4 := fun x => if ‖x‖ ≤ 1 then h₀ x else 0
  have hcb_out : ∀ x y : Euc4, ‖x‖ ≤ 1 → 1 < ‖y‖ → ‖h x - h y‖ ≤ (C : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    have hφ_cont : Continuous (fun s : ℝ => ‖(1 - s) • x + s • y‖) :=
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).norm
    have hmem : (1 : ℝ) ∈ Set.Icc (‖((1 : ℝ) - 0) • x + (0 : ℝ) • y‖)
        (‖((1 : ℝ) - 1) • x + (1 : ℝ) • y‖) := by
      simp [hx, hy.le]
    obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont.continuousOn hmem
    let z : Euc4 := (1 - s) • x + s • y
    have hz_norm : ‖z‖ = 1 := hsz
    have hhz : h₀ z = 0 := by
      dsimp only [h₀]
      rw [hf_sphere z hz_norm, sub_self]
    have hxz : x - z = s • (x - y) := by
      dsimp only [z]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hxz_le : ‖x - z‖ ≤ ‖x - y‖ := by
      rw [hxz, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      calc s * ‖x - y‖ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ = ‖x - y‖ := one_mul _
    have hxy : h x - h y = h₀ x - h₀ z := by
      simp [h, hx, not_le.mpr hy, hhz]
    rw [hxy]
    have hx_cb : x ∈ Metric.closedBall (0 : Euc4) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hz_cb : z ∈ Metric.closedBall (0 : Euc4) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz_norm.le
    exact (hlip_cb x hx_cb z hz_cb).trans (mul_le_mul_of_nonneg_left hxz_le C.2)
  refine ⟨C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hx : ‖x‖ ≤ 1
  · by_cases hy : ‖y‖ ≤ 1
    · simp only [hx, hy, ↓reduceIte]
      exact hlip_cb x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
        y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
    · exact hcb_out x y hx (not_le.mp hy)
  · by_cases hy : ‖y‖ ≤ 1
    · rw [norm_sub_rev (h x) (h y), norm_sub_rev x y]
      exact hcb_out y x hy (not_le.mp hx)
    · simp only [hx, hy, ↓reduceIte, sub_self, norm_zero]
      exact mul_nonneg C.2 (norm_nonneg _)

private lemma homotopy_ball_bijection
    {f : Euc4 → Euc4} (hf_smooth : ContDiff ℝ ∞ f)
    (hf_norm : ∀ x : Euc4, ‖f x‖ = 1)
    (hf_sphere : ∀ x : Euc4, ‖x‖ = 1 → f x = x) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t < δ →
        Set.InjOn (fun x : Euc4 => (1 - t) • x + t • f x) (Metric.ball 0 1) ∧
        (fun x : Euc4 => (1 - t) • x + t • f x) '' Metric.ball (0 : Euc4) 1 =
          Metric.ball (0 : Euc4) 1 := by
  obtain ⟨C, hC_lip⟩ := exists_lipschitz_zero_outside hf_smooth hf_sphere
  let h : Euc4 → Euc4 := fun x => if ‖x‖ ≤ 1 then f x - x else 0
  let δ : ℝ := min (1 / 2) (1 / (2 * ((C : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, hδ_pos, fun t ht0 htδ => ?_⟩
  have ht_half : t < 1 / 2 := (lt_min_iff.mp htδ).1
  have htC_lt : t * (C : ℝ) < 1 / 2 := by
    have h1 : t < 1 / (2 * ((C : ℝ) + 1)) := (lt_min_iff.mp htδ).2
    have hpos : 0 < 2 * ((C : ℝ) + 1) := by positivity
    have h2 : t * (2 * ((C : ℝ) + 1)) < 1 := (lt_div_iff₀ hpos).mp h1
    nlinarith [C.2]
  have hgt_eq : ∀ x : Euc4, ‖x‖ ≤ 1 → x + t • h x = (1 - t) • x + t • f x := by
    intro x hx
    simp only [h, hx, ↓reduceIte, smul_sub, sub_smul, one_smul]
    abel
  have hgt_out : ∀ x : Euc4, 1 ≤ ‖x‖ → x + t • h x = x := by
    intro x hx
    by_cases hle : ‖x‖ ≤ 1
    · have heq : ‖x‖ = 1 := le_antisymm hle hx
      simp [h, hle, hf_sphere x heq]
    · simp [h, hle]
  have hinj : Function.Injective (fun x : Euc4 => x + t • h x) := by
    intro x₁ x₂ heq
    dsimp only at heq
    have hsub : x₁ - x₂ = -(t • (h x₁ - h x₂)) := by
      rw [smul_sub]
      calc x₁ - x₂ = (x₁ + t • h x₁) - (x₂ + t • h x₂) - (t • h x₁ - t • h x₂) := by abel
        _ = 0 - (t • h x₁ - t • h x₂) := by rw [heq, sub_self]
        _ = -(t • h x₁ - t • h x₂) := zero_sub _
    have hnorm_le : ‖x₁ - x₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ := by
      have hlip := hC_lip.dist_le_mul x₁ x₂
      rw [dist_eq_norm, dist_eq_norm] at hlip
      calc ‖x₁ - x₂‖ = ‖-(t • (h x₁ - h x₂))‖ := by rw [hsub]
        _ = t * ‖h x₁ - h x₂‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        _ ≤ t * ((C : ℝ) * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left hlip ht0
        _ = (t * (C : ℝ)) * ‖x₁ - x₂‖ := (mul_assoc _ _ _).symm
        _ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right htC_lt.le (norm_nonneg _)
    have h0 : ‖x₁ - x₂‖ = 0 := by linarith [norm_nonneg (x₁ - x₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hsurj : Function.Surjective (fun x : Euc4 => x + t • h x) := by
    intro y
    let Φ : Euc4 → Euc4 := fun x => y - t • h x
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      have hlip := hC_lip.dist_le_mul x₁ x₂
      rw [dist_eq_norm, dist_eq_norm] at hlip
      have hdiff : Φ x₁ - Φ x₂ = -(t • (h x₁ - h x₂)) := by
        dsimp only [Φ]
        rw [smul_sub]
        abel
      calc ‖Φ x₁ - Φ x₂‖ = t * ‖h x₁ - h x₂‖ := by
            rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        _ ≤ t * ((C : ℝ) * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left hlip ht0
        _ = (t * (C : ℝ)) * ‖x₁ - x₂‖ := (mul_assoc _ _ _).symm
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖x₁ - x₂‖ := by
            exact mul_le_mul_of_nonneg_right (by simpa using htC_lt.le) (norm_nonneg _)
    obtain ⟨x, hx_fix, _, _⟩ := hcontr.exists_fixedPoint 0 (edist_ne_top _ _)
    refine ⟨x, ?_⟩
    have hfx : y - t • h x = x := hx_fix
    calc x + t • h x = (y - t • h x) + t • h x := by rw [hfx]
      _ = y := sub_add_cancel y _
  refine ⟨?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    have hx₁_le : ‖x₁‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hx₁; exact hx₁.le
    have hx₂_le : ‖x₂‖ ≤ 1 := by rw [Metric.mem_ball, dist_zero_right] at hx₂; exact hx₂.le
    exact hinj (by dsimp only; rw [hgt_eq x₁ hx₁_le, hgt_eq x₂ hx₂_le]; exact heq)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      calc ‖(1 - t) • x + t • f x‖
          ≤ ‖(1 - t) • x‖ + ‖t • f x‖ := norm_add_le _ _
        _ = (1 - t) * ‖x‖ + t * ‖f x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ < (1 - t) * 1 + t * 1 := by
            rw [hf_norm x]
            nlinarith
        _ = 1 := by ring
    · intro hy
      obtain ⟨x, hxy⟩ := hsurj y
      dsimp only at hxy
      have hy_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hx_lt : ‖x‖ < 1 := by
        by_contra hge
        have hx1 : 1 ≤ ‖x‖ := not_lt.mp hge
        rw [hgt_out x hx1] at hxy
        linarith [show ‖x‖ = ‖y‖ by rw [hxy]]
      refine ⟨x, by simpa [Metric.mem_ball, dist_zero_right] using hx_lt, ?_⟩
      dsimp only
      rwa [← hgt_eq x hx_lt.le]

end HomotopyBijection

/-! ### Section 3: Jacobian Matrix, Polynomial Volume Integral, and Vanishing at `t = 1` -/

section JacobianPolynomial

private noncomputable def jacMat (f : Euc4 → Euc4) (x : Euc4) : Mat4 :=
  Matrix.of fun i j => (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ j)).ofLp i

private lemma toMatrix_fderiv_eq_jacMat (f : Euc4 → Euc4) (x : Euc4) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (fderiv ℝ f x : Euc4 →ₗ[ℝ] Euc4) = jacMat f x := by
  ext i j
  rw [LinearMap.toMatrix_apply, jacMat, Matrix.of_apply]
  simp

private lemma det_affine_fderiv_eq (f : Euc4 → Euc4) (t : ℝ) (x : Euc4) :
    ((1 - t) • ContinuousLinearMap.id ℝ Euc4 + t • fderiv ℝ f x).det =
      ((1 - t) • (1 : Mat4) + t • jacMat f x).det := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  change LinearMap.det
    (((1 - t) • ContinuousLinearMap.id ℝ Euc4 + t • fderiv ℝ f x : Euc4 →L[ℝ] Euc4) :
      Euc4 →ₗ[ℝ] Euc4) = ((1 - t) • (1 : Mat4) + t • jacMat f x).det
  rw [← LinearMap.det_toMatrix b]
  congr 1
  rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, map_add, map_smul,
    map_smul, LinearMap.toMatrix_id, toMatrix_fderiv_eq_jacMat]

private lemma det_fderiv_eq_zero_of_norm_one
    {f : Euc4 → Euc4} (hf_diff : Differentiable ℝ f) (hf_norm : ∀ x : Euc4, ‖f x‖ = 1)
    (x : Euc4) : (jacMat f x).det = 0 := by
  have hinner : HasFDerivAt (fun y : Euc4 => ⟪f y, f y⟫_ℝ)
      ((fderivInnerCLM ℝ (f x, f x)).comp ((fderiv ℝ f x).prod (fderiv ℝ f x))) x :=
    HasFDerivAt.inner ℝ (hf_diff x).hasFDerivAt (hf_diff x).hasFDerivAt
  have hconst_fn : (fun y : Euc4 => ⟪f y, f y⟫_ℝ) = fun _ => (1 : ℝ) := funext fun y => by
    rw [real_inner_self_eq_norm_sq, hf_norm y, one_pow]
  rw [hconst_fn] at hinner
  have hzero := hinner.unique (hasFDerivAt_const (1 : ℝ) x)
  have horth : ∀ v : Euc4, ⟪fderiv ℝ f x v, f x⟫_ℝ = 0 := by
    intro v
    have hv := congr_arg (fun L : Euc4 →L[ℝ] ℝ => L v) hzero
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply] at hv
    rw [real_inner_comm (f x)] at hv
    rw [real_inner_comm]
    linarith
  have hmul : (jacMat f x).transpose.mulVec (f x).ofLp = 0 := by
    ext j
    change ∑ i : Fin 4, (jacMat f x) i j * (f x).ofLp i = 0
    have hsum : ∑ i : Fin 4, (fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ j)).ofLp i *
        (f x).ofLp i = ⟪fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ j), f x⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    simpa [jacMat] using hsum.trans (horth (EuclideanSpace.basisFun (Fin 4) ℝ j))
  by_contra hdet
  have hunit : IsUnit (jacMat f x).transpose.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hdet
  have hfx0 : (f x).ofLp = 0 := by
    calc (f x).ofLp = (1 : Mat4).mulVec (f x).ofLp := (Matrix.one_mulVec _).symm
      _ = ((jacMat f x).transpose⁻¹ * (jacMat f x).transpose).mulVec (f x).ofLp := by
          rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (jacMat f x).transpose⁻¹.mulVec ((jacMat f x).transpose.mulVec (f x).ofLp) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  have h0 : f x = 0 := by ext i; exact congr_fun hfx0 i
  have h1 := hf_norm x
  rw [h0, norm_zero] at h1
  norm_num at h1

private lemma exists_det_pos_small_t
    {f : Euc4 → Euc4} (hf_smooth : ContDiff ℝ ∞ f) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 ≤ t → t < δ →
        ∀ x ∈ Metric.closedBall (0 : Euc4) 1,
          0 < ((1 - t) • (1 : Mat4) + t • jacMat f x).det := by
  have hmat_cont : ∀ i j : Fin 4, Continuous (fun x : Euc4 => jacMat f x i j) := fun i j => by
    have hf' : Continuous (fun x : Euc4 => fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ j)) :=
      (hf_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (continuous_apply i).comp ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp hf')
  let D : ℝ × Euc4 → ℝ := fun p => ((1 - p.1) • (1 : Mat4) + p.1 • jacMat f p.2).det
  have hD_cont : Continuous D := by
    have hD_eq : D = fun p : ℝ × Euc4 =>
        ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) *
            ∏ i : Fin 4, ((1 - p.1) * (1 : Mat4) (σ i) i + p.1 * jacMat f p.2 (σ i) i) := by
      funext p
      dsimp only [D]
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
    rw [hD_eq]
    refine continuous_finsetSum Finset.univ fun σ _ => ?_
    refine continuous_const.mul (continuous_finsetProd Finset.univ fun i _ => ?_)
    exact (((continuous_const.sub continuous_fst).mul continuous_const).add
      (continuous_fst.mul ((hmat_cont (σ i) i).comp continuous_snd)))
  have hloc : ∀ x ∈ Metric.closedBall (0 : Euc4) 1,
      ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| < r → ∀ y : Euc4, ‖y - x‖ < r → 0 < D (t, y) := by
    intro x _
    have hD0 : D (0, x) = 1 := by simp [D]
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp (hD_cont.continuousAt (x := (0, x)))
      (1 / 2) (by norm_num)
    refine ⟨r, hr_pos, fun t ht y hy => ?_⟩
    have hdist : dist (t, y) (0, x) < r := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using ht, by simpa [dist_eq_norm] using hy⟩
    have hval := hr hdist
    rw [hD0, Real.dist_eq] at hval
    linarith [(abs_lt.mp hval).1]
  choose r hr_pos hr_prop using fun x : Metric.closedBall (0 : Euc4) 1 => hloc x.1 x.2
  let U : Metric.closedBall (0 : Euc4) 1 → Set Euc4 := fun x => Metric.ball x.1 (r x)
  have hU_open : ∀ x, IsOpen (U x) := fun _ => Metric.isOpen_ball
  have hcover : Metric.closedBall (0 : Euc4) 1 ⊆ ⋃ x : Metric.closedBall (0 : Euc4) 1, U x :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : Euc4) 1).elim_finite_subcover U hU_open hcover
  let δ : ℝ := s.fold min 1 r
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    clear hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih =>
      rw [Finset.fold_insert ha]
      exact lt_min (hr_pos a) ih
  have hδ_le : ∀ a ∈ s, δ ≤ r a := by
    dsimp only [δ]
    clear hs hδ_pos
    induction s using Finset.induction_on with
    | empty => intro a ha; exact absurd ha (Finset.notMem_empty a)
    | insert a s' ha ih =>
      intro b hb
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih b hb')
  refine ⟨δ, hδ_pos, fun t ht0 htδ y hy => ?_⟩
  obtain ⟨a, ha_mem, hy_a⟩ := Set.mem_iUnion₂.mp (hs hy)
  have hya_dist : ‖y - a.1‖ < r a := by simpa [U, Metric.mem_ball, dist_eq_norm] using hy_a
  have ht_abs : |t| < r a := by
    rw [abs_of_nonneg ht0]
    exact lt_of_lt_of_le htδ (hδ_le a ha_mem)
  exact hr_prop a t ht_abs y hya_dist

private lemma exists_poly_eq_volume_integral
    {f : Euc4 → Euc4} (hf_smooth : ContDiff ℝ ∞ f) :
    ∃ P : ℝ[X], ∀ t : ℝ,
      P.eval t = ∫ x in Metric.ball (0 : Euc4) 1,
        ((1 - t) • (1 : Mat4) + t • jacMat f x).det ∂volume := by
  have hmat_cont : ∀ i j : Fin 4, Continuous (fun x : Euc4 => jacMat f x i j) := fun i j => by
    have hf' : Continuous (fun x : Euc4 => fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ j)) :=
      (hf_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (continuous_apply i).comp ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp hf')
  let coeffFn : Equiv.Perm (Fin 4) → Finset (Fin 4) → Euc4 → ℝ := fun σ S x =>
    (Equiv.Perm.sign σ : ℝ) *
      ((∏ i ∈ S, (1 : Mat4) (σ i) i) * (∏ i ∈ Finset.univ \ S, jacMat f x (σ i) i))
  have hcoeff_int : ∀ σ : Equiv.Perm (Fin 4), ∀ S : Finset (Fin 4),
      IntegrableOn (coeffFn σ S) (Metric.ball (0 : Euc4) 1) volume := fun σ S => by
    have hcont : Continuous (coeffFn σ S) :=
      continuous_const.mul
        (continuous_const.mul (continuous_finsetProd _ fun i _ => hmat_cont (σ i) i))
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  let c : Equiv.Perm (Fin 4) → Finset (Fin 4) → ℝ := fun σ S =>
    ∫ x in Metric.ball (0 : Euc4) 1, coeffFn σ S x ∂volume
  let P : ℝ[X] :=
    ∑ σ : Equiv.Perm (Fin 4), ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
      Polynomial.C (c σ S) *
        ((1 - Polynomial.X) ^ S.card * Polynomial.X ^ (Finset.univ \ S).card)
  refine ⟨P, fun t => ?_⟩
  have hdet_exp : ∀ x : Euc4,
      ((1 - t) • (1 : Mat4) + t • jacMat f x).det =
        ∑ σ : Equiv.Perm (Fin 4), ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
          ((1 - t) ^ S.card * t ^ (Finset.univ \ S).card) * coeffFn σ S x := by
    intro x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    have hprod : ∏ i : Fin 4, (((1 - t) • (1 : Mat4) + t • jacMat f x) (σ i) i) =
        ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
          ((1 - t) ^ S.card * t ^ (Finset.univ \ S).card) *
            ((∏ i ∈ S, (1 : Mat4) (σ i) i) * (∏ i ∈ Finset.univ \ S, jacMat f x (σ i) i)) := by
      have harg : (∏ i : Fin 4, (((1 - t) • (1 : Mat4) + t • jacMat f x) (σ i) i)) =
          ∏ i : Fin 4, ((1 - t) * (1 : Mat4) (σ i) i + t * jacMat f x (σ i) i) :=
        Finset.prod_congr rfl fun i _ => by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [harg, Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
      ring
    rw [hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [coeffFn]
    ring
  have hint_inner : ∀ σ : Equiv.Perm (Fin 4),
      IntegrableOn
        (fun x => ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
          ((1 - t) ^ S.card * t ^ (Finset.univ \ S).card) * coeffFn σ S x)
        (Metric.ball (0 : Euc4) 1) volume := fun σ =>
    integrable_finsetSum _ fun S _ => (hcoeff_int σ S).const_mul _
  have hInt :
      (∫ x in Metric.ball (0 : Euc4) 1, ((1 - t) • (1 : Mat4) + t • jacMat f x).det ∂volume) =
        ∑ σ : Equiv.Perm (Fin 4), ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
          ((1 - t) ^ S.card * t ^ (Finset.univ \ S).card) * c σ S := by
    simp_rw [hdet_exp]
    rw [integral_finsetSum Finset.univ fun σ _ => hint_inner σ]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_finsetSum _ fun S _ => (hcoeff_int σ S).const_mul _]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [integral_const_mul]
  rw [hInt]
  have heval : P.eval t =
      ∑ σ : Equiv.Perm (Fin 4), ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
        c σ S * ((1 - t) ^ S.card * t ^ (Finset.univ \ S).card) := by
    change Polynomial.evalRingHom t P = _
    dsimp only [P]
    simp only [map_sum, map_mul, map_pow, map_sub, map_one, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
  rw [heval]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun S _ => mul_comm _ _

end JacobianPolynomial

/-! ### Section 4: Main Theorem — Pure-Kernel Discharge of `C10b` (`IdS3NotNullHomotopic`) -/

/-- Pure-kernel discharge of **C10b** (`IdS3NotNullHomotopic`, Brouwer 1911): the identity map
`S³ → S³` is not null-homotopic. -/
theorem idS3NotNullHomotopic_pure : IdS3NotNullHomotopic := by
  rintro ⟨H, c, hH_cont, hH0, hH1⟩
  obtain ⟨f, hf_smooth, hf_norm, hf_large⟩ :=
    smooth_retraction_of_nullHomotopy H c hH_cont hH0 hH1
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by simp)
  have hf_sphere : ∀ x : Euc4, ‖x‖ = 1 → f x = x := fun x hx => by
    have h := hf_large x (by linarith)
    rwa [hx, inv_one, one_smul] at h
  obtain ⟨δ_bij, hδ_bij_pos, hbij⟩ := homotopy_ball_bijection hf_smooth hf_norm hf_sphere
  obtain ⟨δ_det, hδ_det_pos, hdet_pos⟩ := exists_det_pos_small_t hf_smooth
  obtain ⟨P, hP_eval⟩ := exists_poly_eq_volume_integral hf_smooth
  let δ : ℝ := min δ_bij δ_det
  have hδ_pos : 0 < δ := lt_min hδ_bij_pos hδ_det_pos
  let volB : ℝ := volume.real (Metric.ball (0 : Euc4) 1)
  have hvolB_pos : 0 < volB := by
    dsimp only [volB, Measure.real]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      MeasureTheory.measure_ball_lt_top.ne
  have hP_const : ∀ t ∈ Set.Ioo (0 : ℝ) δ, P.eval t = volB := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht_bij : t < δ_bij := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have ht_det : t < δ_det := lt_of_lt_of_le ht.2 (min_le_right _ _)
    obtain ⟨hinj, himg⟩ := hbij t ht0 ht_bij
    let F_t : Euc4 → Euc4 := fun x => (1 - t) • x + t • f x
    let A_t : Euc4 → (Euc4 →L[ℝ] Euc4) :=
      fun x => (1 - t) • ContinuousLinearMap.id ℝ Euc4 + t • fderiv ℝ f x
    have hF_deriv : ∀ x ∈ Metric.ball (0 : Euc4) 1,
        HasFDerivWithinAt F_t (A_t x) (Metric.ball 0 1) x := fun x _ =>
      (((hasFDerivAt_id x).const_smul (1 - t)).add
        ((hf_diff x).hasFDerivAt.const_smul t)).hasFDerivWithinAt
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      Metric.isOpen_ball.measurableSet hF_deriv hinj (fun _ => (1 : ℝ))
    rw [himg, setIntegral_const, smul_eq_mul, mul_one] at hcov
    rw [hP_eval t]
    dsimp only [volB]
    rw [hcov]
    refine MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx => ?_
    have hx_cb : x ∈ Metric.closedBall (0 : Euc4) 1 := Metric.ball_subset_closedBall hx
    have hpos : 0 < ((1 - t) • (1 : Mat4) + t • jacMat f x).det := hdet_pos t ht0 ht_det x hx_cb
    rw [smul_eq_mul, mul_one, det_affine_fderiv_eq f t x, abs_of_pos hpos]
  have hQ_zero : P - Polynomial.C volB = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot (P - Polynomial.C volB) ?_
    refine (Set.Ioo_infinite hδ_pos).mono fun t ht => ?_
    change Polynomial.IsRoot (P - Polynomial.C volB) t
    simp [Polynomial.IsRoot, hP_const t ht]
  have hP1 : P.eval 1 = volB := by
    have h1 := congr_arg (Polynomial.eval (1 : ℝ)) hQ_zero
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, sub_eq_zero] at h1
    exact h1
  have hV1_zero : P.eval 1 = 0 := by
    rw [hP_eval 1]
    simp only [sub_self, zero_smul, zero_add, one_smul,
      det_fderiv_eq_zero_of_norm_one hf_diff hf_norm, integral_zero]
  linarith

end MicrotransitiveBanachSpacesAreHilbert.Problem15

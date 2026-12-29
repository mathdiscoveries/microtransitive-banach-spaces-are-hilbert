/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Smooth
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Corollary C (lemma form): an equivalent inner product from one second derivative

Single-point Hessian proof of an equivalent inner product on a `Λ`-LT space.
Hypotheses discharged by `HessianAtPoint` and `Modulus`:

* `hG : ∀ z, HasFDerivAt (fun w => ‖w‖ ^ 2 / 2) (G z) z` (`‖·‖²/2` is Fréchet
  differentiable; for MT spaces this is uniform smoothness, arXiv:1906.09279 Cor. 2.13);
* `hH : HasFDerivAt G H x₀` at one unit `x₀` (every LT norm is analytic off zero,
  arXiv:2109.01906 Thm. 2.4);
* the modulus-of-convexity function `δ` with `0 < δ (1 / (4Λ))` (uniform convexity).

Conclusion: a symmetric continuous bilinear form `B` with
`m ‖a‖² ≤ B a a ≤ M ‖a‖²`, `m > 0`, giving an equivalent inner product norm.

Steps: (G1) `G z z = ‖z‖²`; (G2) `‖G z‖ ≤ ‖z‖`; (G3) `G (s y) = s G y` for unit `y`,
`s > 0` (uses B2 smoothness); (H1) `H` symmetric; (H2) `H x₀ = G x₀`; (H3) `H v v ≥ 0`
(monotonicity of `G`); (C) `δ (1/(4Λ)) ‖v‖ ≤ ‖H v‖` on `ker (G x₀)` (Theorem A);
(CS) `‖H v‖² ≤ ‖H‖ H v v`; (B) `B a b = G x₀ a · G x₀ b + H (P a) (P b)`.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The gradient `G` of `‖·‖² / 2` -/

section Gradient

variable {G : E → StrongDual ℝ E}
  (hG : ∀ z, HasFDerivAt (fun w : E => ‖w‖ ^ 2 / 2) (G z) z)
include hG

/-- (G1) `G z z = ‖z‖²`. -/
theorem grad_apply_self (z : E) : G z z = ‖z‖ ^ 2 := by
  have hl : HasDerivAt (fun t : ℝ => (1 + t) • z) ((1 : ℝ) • z) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const z
  have hl' : HasDerivAt (fun t : ℝ => (1 + t) • z) z 0 := by simpa using hl
  have h1 : HasDerivAt (fun t : ℝ => ‖(1 + t) • z‖ ^ 2 / 2) (G z z) 0 :=
    (hG z).comp_hasDerivAt_of_eq (0 : ℝ) hl' (by simp)
  have hfun : (fun t : ℝ => ‖(1 + t) • z‖ ^ 2 / 2) = fun t => (1 + t) ^ 2 * (‖z‖ ^ 2 / 2) := by
    funext t
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * (‖z‖ ^ 2 / 2))
      ((2 : ℕ) * (1 + 0) ^ (2 - 1) * 1 * (‖z‖ ^ 2 / 2)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const _
  rw [hfun] at h1
  have := h1.unique h2
  rw [this]; norm_num; ring

/-- (G2) `‖G z‖ ≤ ‖z‖`. -/
theorem norm_grad_le (z : E) : ‖G z‖ ≤ ‖z‖ := by
  refine le_of_forall_pos_le_add fun r hr => ?_
  refine (hG z).le_of_lip' (by positivity) ?_
  filter_upwards [Metric.ball_mem_nhds z hr] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hxn : ‖x‖ ≤ ‖z‖ + r := by linarith [norm_sub_norm_le x z]
  have hd : |‖x‖ - ‖z‖| ≤ ‖x - z‖ := abs_norm_sub_norm_le x z
  rw [Real.norm_eq_abs]
  have hfac : ‖x‖ ^ 2 / 2 - ‖z‖ ^ 2 / 2 = (‖x‖ - ‖z‖) * ((‖x‖ + ‖z‖) / 2) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (‖x‖ + ‖z‖) / 2)]
  calc |‖x‖ - ‖z‖| * ((‖x‖ + ‖z‖) / 2) ≤ ‖x - z‖ * (‖z‖ + r) :=
        mul_le_mul hd (by linarith) (by positivity) (norm_nonneg _)
    _ = (‖z‖ + r) * ‖x - z‖ := mul_comm _ _

/-- (G3) `G (s • y) = s • G y` for unit `y` and `s > 0`, in a `Λ`-LT space. -/
theorem grad_smul {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) {y : E} (hy : ‖y‖ = 1)
    {s : ℝ} (hs : 0 < s) : G (s • y) = s • G y := by
  have hsy : ‖s • y‖ = s := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hy, mul_one]
  have h1 : ‖s⁻¹ • G (s • y)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
    calc s⁻¹ * ‖G (s • y)‖ ≤ s⁻¹ * ‖s • y‖ :=
          mul_le_mul_of_nonneg_left (norm_grad_le hG _) (by positivity)
      _ = 1 := by rw [hsy, inv_mul_cancel₀ hs.ne']
  have h2 : (s⁻¹ • G (s • y)) y = 1 := by
    have h := grad_apply_self hG (s • y)
    rw [map_smul, smul_eq_mul, hsy] at h
    rw [smul_apply, smul_eq_mul]
    field_simp
    nlinarith [h]
  have h3 : ‖G y‖ ≤ 1 := (norm_grad_le hG y).trans hy.le
  have h4 : G y y = 1 := by rw [grad_apply_self hG, hy]; norm_num
  have := lt_smooth hLT hy h1 h2 h3 h4
  rw [← this, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- Monotonicity of `G`: `0 ≤ (G a - G b) (a - b)`. -/
theorem grad_monotone (a b : E) : 0 ≤ (G a - G b) (a - b) := by
  have ha := grad_apply_self hG a
  have hb := grad_apply_self hG b
  have hab : G a b ≤ ‖a‖ * ‖b‖ := by
    calc G a b ≤ |G a b| := le_abs_self _
      _ = ‖G a b‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖G a‖ * ‖b‖ := (G a).le_opNorm b
      _ ≤ ‖a‖ * ‖b‖ := mul_le_mul_of_nonneg_right (norm_grad_le hG a) (norm_nonneg _)
  have hba : G b a ≤ ‖b‖ * ‖a‖ := by
    calc G b a ≤ |G b a| := le_abs_self _
      _ = ‖G b a‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖G b‖ * ‖a‖ := (G b).le_opNorm a
      _ ≤ ‖b‖ * ‖a‖ := mul_le_mul_of_nonneg_right (norm_grad_le hG b) (norm_nonneg _)
  rw [sub_apply, map_sub, map_sub, ha, hb]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

end Gradient

/-! ### The second derivative `H` at `x₀` -/

section Hessian

variable {G : E → StrongDual ℝ E}
  (hG : ∀ z, HasFDerivAt (fun w : E => ‖w‖ ^ 2 / 2) (G z) z)
  {H : E →L[ℝ] StrongDual ℝ E} {x₀ : E} (hH : HasFDerivAt G H x₀)
include hG hH

/-- (H1) `H` is symmetric. -/
theorem hess_symm (v w : E) : H v w = H w v :=
  second_derivative_symmetric hG hH v w

/-- (H3) `H` is positive semidefinite. -/
theorem hess_nonneg (v : E) : 0 ≤ H v v := by
  have hl : HasDerivAt (fun t : ℝ => x₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
  have hk : HasDerivAt (fun t : ℝ => G (x₀ + t • v) v) (H v v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => G (x₀ + t • v)) (H v) 0 :=
      hH.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h1
  have hlim := hk.tendsto_slope_zero_right
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hmono := grad_monotone hG (x₀ + t • v) x₀
  have hsub : x₀ + t • v - x₀ = t • v := by abel
  rw [hsub, map_smul, smul_eq_mul] at hmono
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  have : 0 ≤ (G (x₀ + t • v) - G x₀) v := nonneg_of_mul_nonneg_right
    (by linarith [hmono]) ht
  rw [sub_apply] at this
  exact mul_nonneg (inv_nonneg.2 ht.le) (by linarith)

/-- (H2) `H x₀ = G x₀` for unit `x₀` in a `Λ`-LT space (Euler identity). -/
theorem hess_apply_base {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) (hx₀ : ‖x₀‖ = 1) :
    H x₀ = G x₀ := by
  have hl : HasDerivAt (fun t : ℝ => x₀ + t • x₀) x₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x₀).const_add x₀
  have h1 : HasDerivAt (fun t : ℝ => G (x₀ + t • x₀)) (H x₀) 0 :=
    hH.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have h2 : HasDerivAt (fun t : ℝ => (1 + t) • G x₀) ((1 : ℝ) • G x₀) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const (G x₀)
  have heq : (fun t : ℝ => G (x₀ + t • x₀)) =ᶠ[𝓝 0] fun t => (1 + t) • G x₀ := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t (ht : -1 < t)
    have : x₀ + t • x₀ = (1 + t) • x₀ := by rw [add_smul, one_smul]
    rw [this, grad_smul hG hLT hx₀ (by linarith)]
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  rw [this, one_smul]

end Hessian

/-! ### Cauchy-Schwarz for a positive semidefinite symmetric form -/

/-- A quadratic `a + 2 s b + s² d ≥ 0` for all `s`, with `d ≥ 0`, has `b² ≤ a d`. -/
theorem sq_le_of_quadratic_nonneg {a b d : ℝ} (hd : 0 ≤ d)
    (h : ∀ s : ℝ, 0 ≤ a + 2 * s * b + s ^ 2 * d) : b ^ 2 ≤ a * d := by
  rcases hd.eq_or_lt with hd0 | hd0
  · subst hd0
    by_contra hcon
    have hb : b ≠ 0 := by rintro rfl; simp at hcon
    have := h (-(a + 1) / (2 * b))
    have e : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp
    rw [e] at this
    linarith
  · have := h (-b / d)
    have e : -b / d * d = -b := div_mul_cancel₀ _ hd0.ne'
    have e2 : (-b / d) ^ 2 * d = -b / d * (-b) := by rw [sq, mul_assoc, e]
    rw [e2] at this
    have h3 : 0 ≤ (a + 2 * (-b / d) * b + -b / d * -b) * d := mul_nonneg this hd0.le
    have h4 : (a + 2 * (-b / d) * b + -b / d * -b) * d = a * d - b ^ 2 := by
      field_simp; ring
    linarith

/-- (CS) For a positive semidefinite symmetric `H`: `‖H v‖² ≤ ‖H‖ · H v v`. -/
theorem norm_apply_sq_le {H : E →L[ℝ] StrongDual ℝ E} (hsymm : ∀ v w, H v w = H w v)
    (hpsd : ∀ v, 0 ≤ H v v) (v : E) : ‖H v‖ ^ 2 ≤ ‖H‖ * H v v := by
  have hww : ∀ w, H w w ≤ ‖H‖ * ‖w‖ ^ 2 := by
    intro w
    calc H w w ≤ ‖H w w‖ := (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
      _ ≤ ‖H w‖ * ‖w‖ := (H w).le_opNorm w
      _ ≤ ‖H‖ * ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_right (H.le_opNorm w) (norm_nonneg _)
      _ = ‖H‖ * ‖w‖ ^ 2 := by ring
  have hcs : ∀ w, (H v w) ^ 2 ≤ H v v * H w w := by
    intro w
    refine sq_le_of_quadratic_nonneg (hpsd w) fun s => ?_
    have := hpsd (v + s • w)
    simp only [map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul] at this
    rw [hsymm w v] at this
    nlinarith [this]
  have hHvv := hpsd v
  have hb : ∀ w, ‖H v w‖ ≤ Real.sqrt (‖H‖ * H v v) * ‖w‖ := by
    intro w
    rw [Real.norm_eq_abs, ← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul
      (mul_nonneg (norm_nonneg H) hHvv) (‖w‖ ^ 2)]
    apply Real.abs_le_sqrt
    calc (H v w) ^ 2 ≤ H v v * H w w := hcs w
      _ ≤ H v v * (‖H‖ * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left (hww w) hHvv
      _ = ‖H‖ * H v v * ‖w‖ ^ 2 := by ring
  have hle : ‖H v‖ ≤ Real.sqrt (‖H‖ * H v v) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hb
  calc ‖H v‖ ^ 2 ≤ Real.sqrt (‖H‖ * H v v) ^ 2 := pow_le_pow_left₀ (norm_nonneg (H v)) hle 2
    _ = ‖H‖ * H v v := Real.sq_sqrt (mul_nonneg (norm_nonneg H) hHvv)

/-! ### Coercivity on `ker (G x₀)` from Theorem A -/

section Coercive

variable {G : E → StrongDual ℝ E}
  (hG : ∀ z, HasFDerivAt (fun w : E => ‖w‖ ^ 2 / 2) (G z) z)
  {H : E →L[ℝ] StrongDual ℝ E} {x₀ : E} (hH : HasFDerivAt G H x₀)
include hG hH

/-- One step of the coercivity estimate, at tolerance `ε`. -/
theorem hess_coercive_approx {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) {δ : ℝ → ℝ}
    (hδm : MonotoneOn δ (Set.Icc 0 2))
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    (hc0 : 0 ≤ δ (1 / (4 * Λ))) (hx₀ : ‖x₀‖ = 1) {v : E} (hv : G x₀ v = 0)
    {ε : ℝ} (hε : 0 < ε) :
    δ (1 / (4 * Λ)) * ‖v‖ * (1 - ε) ≤ ‖H v‖ + 2 * ε * ‖v‖ := by
  set c := δ (1 / (4 * Λ)) with hcdef
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h1 := hH.isLittleO.def hε
  have h2 := (hG x₀).isLittleO.def hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  set t := r / (2 * (‖v‖ + 1)) with htdef
  have ht : 0 < t := by positivity
  have htv : t * ‖v‖ < r := by
    rw [htdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  set a := x₀ + t • v with hadef
  have hax : a - x₀ = t • v := by rw [hadef]; abel
  have hnorm_tv : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  obtain ⟨hA, hB⟩ := hball (show dist a x₀ < r by rw [dist_eq_norm, hax, hnorm_tv]; exact htv)
  rw [hax, hnorm_tv, map_smul] at hA
  rw [hax, hnorm_tv, map_smul, hv, smul_zero, sub_zero] at hB
  -- `N = ‖a‖ ≥ 1` and `N - 1 ≤ ε t ‖v‖`
  have hGx₀x₀ : G x₀ x₀ = 1 := by rw [grad_apply_self hG, hx₀]; norm_num
  have hGx₀ : ‖G x₀‖ ≤ 1 := (norm_grad_le hG x₀).trans hx₀.le
  set N := ‖a‖ with hN
  have hN1 : 1 ≤ N := by
    have : G x₀ a = 1 := by rw [hadef, map_add, map_smul, hv, smul_zero, add_zero, hGx₀x₀]
    rw [← this]; exact apply_le_norm_of_norm_le_one hGx₀ a
  have hN0 : 0 < N := by linarith
  have hNε : N - 1 ≤ ε * (t * ‖v‖) := by
    rw [Real.norm_eq_abs, hx₀] at hB
    have := (abs_le.1 hB).2
    nlinarith
  -- `y = a / N` and `G a = N • G y`
  set y := N⁻¹ • a with hydef
  have hy1 : ‖y‖ = 1 := by
    rw [hydef, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hN0, ← hN,
      inv_mul_cancel₀ hN0.ne']
  have hNy : N • y = a := by rw [hydef, smul_smul, mul_inv_cancel₀ hN0.ne', one_smul]
  have hGa : G a = N • G y := by rw [← hNy]; exact grad_smul hG hLT hy1 hN0
  have hGy : G y = N⁻¹ • G a := by rw [hGa, smul_smul, inv_mul_cancel₀ hN0.ne', one_smul]
  -- `‖y - x₀‖ ≥ t ‖v‖ - (N - 1)`
  have hay : ‖a - y‖ = N - 1 := by
    have : a - y = (1 - N⁻¹) • a := by rw [hydef, sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, ← hN]
    have h01 : 0 ≤ 1 - N⁻¹ := by
      rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hN1
    rw [abs_of_nonneg h01, sub_mul, inv_mul_cancel₀ hN0.ne', one_mul]
  have hyx : t * ‖v‖ - (N - 1) ≤ ‖y - x₀‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub a y x₀
    rw [hax, hnorm_tv, hay] at this
    linarith
  -- `‖G y - G x₀‖ ≤ t ‖H v‖ + 2 ε t ‖v‖`
  have hGdiff : ‖G a - G x₀‖ ≤ t * ‖H v‖ + ε * (t * ‖v‖) := by
    have e : G a - G x₀ = (G a - G x₀ - t • H v) + t • H v := by abel
    rw [e]
    calc ‖(G a - G x₀ - t • H v) + t • H v‖ ≤ ‖G a - G x₀ - t • H v‖ + ‖t • H v‖ :=
          norm_add_le _ _
      _ ≤ ε * (t * ‖v‖) + t * ‖H v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]; linarith
      _ = t * ‖H v‖ + ε * (t * ‖v‖) := by ring
  have hGyx : ‖G y - G x₀‖ ≤ ‖G a - G x₀‖ + (N - 1) := by
    have e : G y - G x₀ = N⁻¹ • (G a - G x₀) + (N⁻¹ - 1) • G x₀ := by
      rw [hGy]; module
    rw [e]
    have hinv : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
    have hinv0 : 0 < N⁻¹ := inv_pos.2 hN0
    have h1N : 1 - N⁻¹ ≤ N - 1 := by
      have : N⁻¹ * N = 1 := inv_mul_cancel₀ hN0.ne'
      nlinarith
    calc ‖N⁻¹ • (G a - G x₀) + (N⁻¹ - 1) • G x₀‖
        ≤ ‖N⁻¹ • (G a - G x₀)‖ + ‖(N⁻¹ - 1) • G x₀‖ := norm_add_le _ _
      _ = N⁻¹ * ‖G a - G x₀‖ + (1 - N⁻¹) * ‖G x₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hinv0,
            abs_of_nonpos (by linarith), neg_sub]
      _ ≤ 1 * ‖G a - G x₀‖ + (N - 1) * 1 := by
          gcongr
      _ = ‖G a - G x₀‖ + (N - 1) := by ring
  -- Theorem A at `y`, `x₀`
  have hThA := (theoremA_of_lt hδm hδ hLT hy1 hx₀ (f := G y) (g := G x₀)
    ((norm_grad_le hG y).trans hy1.le) (by rw [grad_apply_self hG, hy1]; norm_num)
    hGx₀ hGx₀x₀).1
  rw [← hcdef] at hThA
  have hmain : c * (t * ‖v‖ - ε * (t * ‖v‖)) ≤ t * ‖H v‖ + 2 * ε * (t * ‖v‖) := by
    have s1 : c * (t * ‖v‖ - ε * (t * ‖v‖)) ≤ c * (t * ‖v‖ - (N - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    have s2 : c * (t * ‖v‖ - (N - 1)) ≤ c * ‖y - x₀‖ := mul_le_mul_of_nonneg_left hyx hc0
    linarith
  have e : c * (t * ‖v‖ - ε * (t * ‖v‖)) = t * (c * ‖v‖ * (1 - ε)) := by ring
  have e2 : t * ‖H v‖ + 2 * ε * (t * ‖v‖) = t * (‖H v‖ + 2 * ε * ‖v‖) := by ring
  rw [e, e2] at hmain
  exact le_of_mul_le_mul_left hmain ht

/-- (C) **Coercivity.** `δ (1/(4Λ)) ‖v‖ ≤ ‖H v‖` for `v` in the kernel of `G x₀`. -/
theorem hess_coercive {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) {δ : ℝ → ℝ}
    (hδm : MonotoneOn δ (Set.Icc 0 2))
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    (hc0 : 0 ≤ δ (1 / (4 * Λ))) (hx₀ : ‖x₀‖ = 1) {v : E} (hv : G x₀ v = 0) :
    δ (1 / (4 * Λ)) * ‖v‖ ≤ ‖H v‖ := by
  set c := δ (1 / (4 * Λ)) with hcdef
  refine le_of_forall_pos_le_add fun η hη => ?_
  set K := (c + 2) * ‖v‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  set ε := η / K with hεdef
  have hε : 0 < ε := div_pos hη hK0
  have h := hess_coercive_approx hG hH hLT hδm hδ hc0 hx₀ hv hε
  rw [← hcdef] at h
  have hεK : ε * K = η := by rw [hεdef]; field_simp
  have : ε * ((c + 2) * ‖v‖) ≤ η := by
    rw [← hεK]; exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  nlinarith

end Coercive

/-! ### The equivalent inner product -/

/-- **Corollary C (lemma form).** In a `Λ`-LT space with a modulus-of-convexity function
`δ` (`0 < δ (1/(4Λ))`), if `‖·‖²/2` has Fréchet derivative `G z` at every `z` and `G` has
Fréchet derivative `H` at one unit `x₀`, then a symmetric continuous bilinear form `B`
satisfies `m ‖a‖² ≤ B a a ≤ M ‖a‖²` with `m > 0`. This gives an equivalent inner product
norm, complete if the original space is complete. -/
theorem corollaryC {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) {δ : ℝ → ℝ}
    (hδm : MonotoneOn δ (Set.Icc 0 2))
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    (hc : 0 < δ (1 / (4 * Λ))) {G : E → StrongDual ℝ E}
    (hG : ∀ z, HasFDerivAt (fun w : E => ‖w‖ ^ 2 / 2) (G z) z)
    {H : E →L[ℝ] StrongDual ℝ E} {x₀ : E} (hx₀ : ‖x₀‖ = 1) (hH : HasFDerivAt G H x₀) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ, (∀ a b, B a b = B b a) ∧
      ∃ m > (0 : ℝ), ∃ M : ℝ, ∀ a, m * ‖a‖ ^ 2 ≤ B a a ∧ B a a ≤ M * ‖a‖ ^ 2 := by
  set c := δ (1 / (4 * Λ)) with hcdef
  set f := G x₀ with hfdef
  have hf1 : ‖f‖ ≤ 1 := (norm_grad_le hG x₀).trans hx₀.le
  have hfx : f x₀ = 1 := by rw [hfdef, grad_apply_self hG, hx₀]; norm_num
  set P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - f.smulRight x₀ with hPdef
  have hPa : ∀ a, P a = a - f a • x₀ := fun a => rfl
  have hfP : ∀ a, f (P a) = 0 := by
    intro a; rw [hPa, map_sub, map_smul, hfx, smul_eq_mul, mul_one, sub_self]
  set B : E →L[ℝ] E →L[ℝ] ℝ := f.smulRight f + H.bilinearComp P P with hBdef
  have hBab : ∀ a b, B a b = f a * f b + H (P a) (P b) := fun a b => rfl
  have hsymm := hess_symm hG hH
  have hpsd := hess_nonneg hG hH
  -- `1 ≤ ‖H‖`
  have hH1 : 1 ≤ ‖H‖ := by
    have e : H x₀ = f := hess_apply_base hG hH hLT hx₀
    calc (1 : ℝ) = f x₀ := hfx.symm
      _ ≤ ‖f‖ := by
          have h := f.le_opNorm x₀
          rw [hx₀, mul_one] at h
          exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h)
      _ = ‖H x₀‖ := by rw [e]
      _ ≤ ‖H‖ * ‖x₀‖ := H.le_opNorm x₀
      _ = ‖H‖ := by rw [hx₀, mul_one]
  have hH0 : 0 < ‖H‖ := by linarith
  set k := c ^ 2 / ‖H‖ with hkdef
  have hk : 0 < k := by positivity
  -- `k ‖w‖² ≤ H w w` on the kernel
  have hker : ∀ w, f w = 0 → k * ‖w‖ ^ 2 ≤ H w w := by
    intro w hw
    have hco := hess_coercive hG hH hLT hδm hδ hc.le hx₀ hw
    have hcs := norm_apply_sq_le hsymm hpsd w
    have h2 : c ^ 2 * ‖w‖ ^ 2 ≤ ‖H‖ * H w w := by
      have := pow_le_pow_left₀ (by positivity) hco 2
      rw [mul_pow] at this
      linarith
    rw [hkdef, div_mul_eq_mul_div, div_le_iff₀ hH0]
    linarith
  have hww : ∀ w, H w w ≤ ‖H‖ * ‖w‖ ^ 2 := by
    intro w
    calc H w w ≤ ‖H w w‖ := (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
      _ ≤ ‖H w‖ * ‖w‖ := (H w).le_opNorm w
      _ ≤ ‖H‖ * ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_right (H.le_opNorm w) (norm_nonneg _)
      _ = ‖H‖ * ‖w‖ ^ 2 := by ring
  refine ⟨B, fun a b => by rw [hBab, hBab, mul_comm (f a), hsymm], min 1 k / 2,
    by positivity, 1 + 4 * ‖H‖, fun a => ?_⟩
  set s := f a with hs
  set w := P a with hw
  have hdecomp : a = s • x₀ + w := by rw [hw, hPa]; abel
  have hsx : ‖s • x₀‖ = |s| := by rw [norm_smul, Real.norm_eq_abs, hx₀, mul_one]
  have hsa : |s| ≤ ‖a‖ := by
    have := f.le_opNorm a
    rw [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg a, abs_nonneg s]
  have ha_le : ‖a‖ ≤ |s| + ‖w‖ := by
    calc ‖a‖ = ‖s • x₀ + w‖ := by rw [← hdecomp]
      _ ≤ ‖s • x₀‖ + ‖w‖ := norm_add_le _ _
      _ = |s| + ‖w‖ := by rw [hsx]
  have hw_le : ‖w‖ ≤ 2 * ‖a‖ := by
    have : w = a - s • x₀ := by rw [hw, hPa]
    calc ‖w‖ = ‖a - s • x₀‖ := by rw [this]
      _ ≤ ‖a‖ + ‖s • x₀‖ := norm_sub_le _ _
      _ ≤ 2 * ‖a‖ := by rw [hsx]; linarith
  have hBaa : B a a = s ^ 2 + H w w := by rw [hBab]; ring
  have hkw := hker w (hfP a)
  have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  constructor
  · rw [hBaa]
    have hmin1 : min 1 k ≤ 1 := min_le_left _ _
    have hmink : min 1 k ≤ k := min_le_right _ _
    have hmin0 : 0 < min 1 k := lt_min one_pos hk
    have hsq : ‖a‖ ^ 2 ≤ 2 * (|s| ^ 2 + ‖w‖ ^ 2) := by
      nlinarith [sq_nonneg (|s| - ‖w‖), norm_nonneg a, abs_nonneg s, norm_nonneg w]
    have h3 : min 1 k * (|s| ^ 2 + ‖w‖ ^ 2) ≤ s ^ 2 + k * ‖w‖ ^ 2 := by
      rw [hs2]; nlinarith [sq_nonneg (|s|), sq_nonneg ‖w‖]
    nlinarith
  · rw [hBaa]
    have h1 : s ^ 2 ≤ ‖a‖ ^ 2 := by rw [hs2]; exact pow_le_pow_left₀ (abs_nonneg s) hsa 2
    have h2 : ‖w‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h3 := hww w
    nlinarith

end MicrotransitiveBanachSpacesAreHilbert

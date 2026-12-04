/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.StatementDefs
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.NonHermitianLaw
public import Mathlib.Tactic

/-!
# Part II A5.1–A5.3: Fourth-Order Curvature, Maximizer Geometry & Euclidean-Slice Kill (`EuclideanSliceKill`)

Pure-kernel proofs (zero external citations):
1. `p15_fourth_order_eigenpair` (Proposition A5.1(3)): exact eigenpair formula
   `(1/4)([C_u, C_w] · C)(u, u, w) + (R(u, w) · C)(u, u, w) = (1/4)(2λ - M)(λ² - Mλ + 4)‖w‖²`.
2. `p15_maximizer_spectral_geometry` (Proposition A5.2(1)–(2)): maximizer spectral geometry,
   discriminant inequality, `B_u u ∈ E_{M/2}`, and fourth-order vanishing `W(y, u, u, B_u u) = 0`
   (pure PSD-bilinear proof without requiring operator square roots).
3. `p15_euclidean_slice_kill` (Theorem A5.3 algebraic core): complete kill of Euclidean-slice
   isometric involutions (`0 ≤ ⟪A_e q, q⟫` vs `20 ⟪A_e q, q⟫ = -μ(μ² + 4) < 0`).

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open scoped InnerProductSpace InnerProduct

universe u

section EuclideanSliceKill

/-- **Part II Proposition A5.1(3) (Exact Eigenpair Specialization).** -/
theorem p15_fourth_order_eigenpair
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : H → H →L[ℝ] H) (hC : IsSymmetricCubicFamily C)
    {u w : H} {M lam : ℝ}
    (hu : ‖u‖ = 1) (hCu : C u u = M • u) (huw : ⟪u, w⟫_ℝ = 0) (hCw : C u w = lam • w) :
    let T : H → H → H → ℝ := fun a b c => ⟪C a b, c⟫_ℝ
    (1 / 4 : ℝ) * derivAction3 (opBracket (C u) (C w)) T u u w +
      derivAction3 (curvatureR u w) T u u w =
      (1 / 4 : ℝ) * (2 * lam - M) * (lam ^ 2 - M * lam + 4) * ‖w‖ ^ 2 := by
  intro T
  have hC_sym : ∀ a b : H, C a b = C b a := fun a b =>
    ext_inner_right ℝ fun c => hC.2.2.1 a b c
  have hCwu : C w u = lam • w := by rw [hC_sym w u, hCw]
  have hCww_u : ⟪C w w, u⟫_ℝ = lam * ‖w‖ ^ 2 := by
    rw [hC.2.2.2 w w u, real_inner_comm, hCwu, real_inner_smul_left, real_inner_self_eq_norm_sq]
  -- Curvature action: R(u, w) u = w, R(u, w) w = -‖w‖² • u
  have hwu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huw
  have hRu : curvatureR u w u = w := by
    simp [curvatureR, hu, hwu]
  have hRw : curvatureR u w w = -(‖w‖ ^ 2) • u := by
    simp [curvatureR, huw]
  have hR_act : derivAction3 (curvatureR u w) T u u w = (2 * lam - M) * ‖w‖ ^ 2 := by
    simp only [derivAction3, T, hRu, hRw, hCwu, hCw, hCu, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  -- Commutator action: [C u, C w] u = (lam² - M * lam) • w, ⟪[C u, C w] w, u⟫ = -(lam² - M * lam) ‖w‖²
  have hKu : opBracket (C u) (C w) u = (lam ^ 2 - M * lam) • w := by
    change C u (C w u) - C w (C u u) = (lam ^ 2 - M * lam) • w
    rw [hCwu, hCu, map_smul, map_smul, hCw, hCwu, smul_smul, smul_smul, ← sub_smul]
    congr 1; ring
  have hKw_u : ⟪opBracket (C u) (C w) w, u⟫_ℝ = -(lam ^ 2 - M * lam) * ‖w‖ ^ 2 := by
    change ⟪C u (C w w) - C w (C u w), u⟫_ℝ = _
    rw [inner_sub_left, hC.2.2.2 u (C w w) u, hCu, real_inner_smul_right,
        hCww_u, hC.2.2.2 w (C u w) u, hCw, hCwu, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
    ring
  have hK_act : derivAction3 (opBracket (C u) (C w)) T u u w =
      (2 * lam - M) * (lam ^ 2 - M * lam) * ‖w‖ ^ 2 := by
    simp only [derivAction3, T, hKu, hCu]
    have h1 : ⟪C ((lam ^ 2 - M * lam) • w) u, w⟫_ℝ = (lam ^ 2 - M * lam) * lam * ‖w‖ ^ 2 := by
      rw [hC.2.1, smul_apply, hCwu, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
      ring
    have h2 : ⟪C u ((lam ^ 2 - M * lam) • w), w⟫_ℝ = (lam ^ 2 - M * lam) * lam * ‖w‖ ^ 2 := by
      rw [map_smul, hCw, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    have h3 : ⟪M • u, opBracket (C u) (C w) w⟫_ℝ = -M * (lam ^ 2 - M * lam) * ‖w‖ ^ 2 := by
      rw [real_inner_smul_left, real_inner_comm, hKw_u]
      ring
    rw [h1, h2, h3]
    ring
  rw [hK_act, hR_act]
  ring

/-- Helper: positive semidefinite Cauchy–Schwarz for a self-adjoint operator `P` nonnegative on `u^⊥`. -/
private theorem psd_orth_cauchy_schwarz
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (hP_sym : ∀ a b, ⟪P a, b⟫_ℝ = ⟪a, P b⟫_ℝ)
    {u : H} (hP_nn : ∀ v : H, ⟪u, v⟫_ℝ = 0 → 0 ≤ ⟪P v, v⟫_ℝ)
    {a b : H} (ha : ⟪u, a⟫_ℝ = 0) (hb : ⟪u, b⟫_ℝ = 0) :
    ⟪P a, b⟫_ℝ ^ 2 ≤ ⟪P a, a⟫_ℝ * ⟪P b, b⟫_ℝ := by
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * ⟪P b, b⟫_ℝ + 2 * t * ⟪P a, b⟫_ℝ + ⟪P a, a⟫_ℝ := by
    intro t
    have horth : ⟪u, a + t • b⟫_ℝ = 0 := by
      rw [inner_add_right, real_inner_smul_right, ha, hb, mul_zero, add_zero]
    have hnn := hP_nn (a + t • b) horth
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, hP_sym b a] at hnn
    have hba : ⟪b, P a⟫_ℝ = ⟪P a, b⟫_ℝ := real_inner_comm (P a) b
    rw [hba] at hnn
    linarith
  by_cases hbb : ⟪P b, b⟫_ℝ = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * ⟪P a, b⟫_ℝ + ⟪P a, a⟫_ℝ := by
      intro t; have := hq t; rw [hbb, mul_zero, zero_add] at this; exact this
    have hab0 : ⟪P a, b⟫_ℝ = 0 := by
      by_contra hne
      have h1 := hlin (-(⟪P a, a⟫_ℝ + 1) / (2 * ⟪P a, b⟫_ℝ))
      have hne2 : 2 * ⟪P a, b⟫_ℝ ≠ 0 := mul_ne_zero two_ne_zero hne
      have hsimp : 2 * (-(⟪P a, a⟫_ℝ + 1) / (2 * ⟪P a, b⟫_ℝ)) * ⟪P a, b⟫_ℝ = -(⟪P a, a⟫_ℝ + 1) := by
        field_simp [hne2]
      linarith
    rw [hab0, hbb]; norm_num
  · have hbb_pos : 0 < ⟪P b, b⟫_ℝ := lt_of_le_of_ne (hP_nn b hb) (Ne.symm hbb)
    have hmin := hq (-⟪P a, b⟫_ℝ / ⟪P b, b⟫_ℝ)
    have hmul := mul_nonneg (le_of_lt hbb_pos) hmin
    have hsimp : ⟪P b, b⟫_ℝ * ((-⟪P a, b⟫_ℝ / ⟪P b, b⟫_ℝ) ^ 2 * ⟪P b, b⟫_ℝ +
        2 * (-⟪P a, b⟫_ℝ / ⟪P b, b⟫_ℝ) * ⟪P a, b⟫_ℝ + ⟪P a, a⟫_ℝ) =
        ⟪P a, a⟫_ℝ * ⟪P b, b⟫_ℝ - ⟪P a, b⟫_ℝ ^ 2 := by
      field_simp [ne_of_gt hbb_pos]; ring
    linarith

/-- Helper: expands `⟪C v v, v⟫` for `v = u + s • w + (α * s ^ 2) • y` with `w ∈ E_{M/2}`,
`y ⊥ u`, `y ⊥ w`, `⟪C w w, w⟫ = 0`. -/
private theorem cubic_v_expansion
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : H → H →L[ℝ] H) (hC : IsSymmetricCubicFamily C)
    {u w y : H} {M : ℝ}
    (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0) (huy : ⟪u, y⟫_ℝ = 0) (hwy : ⟪w, y⟫_ℝ = 0)
    (hMax : ⟪C u u, u⟫_ℝ = M) (hCuu : C u u = M • u) (hCuw : C u w = (M / 2 : ℝ) • w)
    (hwww : ⟪C w w, w⟫_ℝ = 0) (α s : ℝ) :
    let v : H := u + s • w + (α * s ^ 2) • y
    ⟪C v v, v⟫_ℝ =
      M + (3 / 2 : ℝ) * M * s ^ 2 +
      (3 * α * ⟪C w w, y⟫_ℝ + 3 * α ^ 2 * ⟪C u y, y⟫_ℝ) * s ^ 4 +
      3 * α ^ 2 * ⟪C w y, y⟫_ℝ * s ^ 5 + α ^ 3 * ⟪C y y, y⟫_ℝ * s ^ 6 := by
  intro v
  have hC_sym : ∀ a b : H, C a b = C b a := fun a b =>
    ext_inner_right ℝ fun c => hC.2.2.1 a b c
  have hT_sym23 : ∀ a b c : H, ⟪C a b, c⟫_ℝ = ⟪C a c, b⟫_ℝ := fun a b c => by
    rw [hC.2.2.2 a b c, real_inner_comm]
  have hCadd : C v = C u + s • C w + (α * s ^ 2) • C y := by
    simp only [v, hC.1, hC.2.1]
  rw [hCadd]
  simp only [v, add_apply, smul_apply,
    map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  have h_uuw : ⟪C u u, w⟫_ℝ = 0 := by rw [hCuu, real_inner_smul_left, huw, mul_zero]
  have h_uuy : ⟪C u u, y⟫_ℝ = 0 := by rw [hCuu, real_inner_smul_left, huy, mul_zero]
  have h_uwu : ⟪C u w, u⟫_ℝ = 0 := by rw [hT_sym23, h_uuw]
  have h_uyu : ⟪C u y, u⟫_ℝ = 0 := by rw [hT_sym23, h_uuy]
  have h_wuu : ⟪C w u, u⟫_ℝ = 0 := by rw [hC_sym w u, h_uwu]
  have h_yuu : ⟪C y u, u⟫_ℝ = 0 := by rw [hC_sym y u, h_uyu]
  have h_uww : ⟪C u w, w⟫_ℝ = M / 2 := by
    rw [hCuw, real_inner_smul_left, real_inner_self_eq_norm_sq, hw]; ring
  have h_wuw : ⟪C w u, w⟫_ℝ = M / 2 := by rw [hC_sym w u, h_uww]
  have h_wwu : ⟪C w w, u⟫_ℝ = M / 2 := by rw [hT_sym23, h_wuw]
  have h_uwy : ⟪C u w, y⟫_ℝ = 0 := by rw [hCuw, real_inner_smul_left, hwy, mul_zero]
  have h_uyw : ⟪C u y, w⟫_ℝ = 0 := by rw [hT_sym23, h_uwy]
  have h_wuy : ⟪C w u, y⟫_ℝ = 0 := by rw [hC_sym w u, h_uwy]
  have h_wyu : ⟪C w y, u⟫_ℝ = 0 := by rw [hT_sym23, h_wuy]
  have h_yuw : ⟪C y u, w⟫_ℝ = 0 := by rw [hC_sym y u, h_uyw]
  have h_ywu : ⟪C y w, u⟫_ℝ = 0 := by rw [hT_sym23, h_yuw]
  have h_wyw : ⟪C w y, w⟫_ℝ = ⟪C w w, y⟫_ℝ := by rw [hT_sym23]
  have h_yww : ⟪C y w, w⟫_ℝ = ⟪C w w, y⟫_ℝ := by rw [hC_sym y w, h_wyw]
  have h_yuy : ⟪C y u, y⟫_ℝ = ⟪C u y, y⟫_ℝ := by rw [hC_sym y u]
  have h_yyu : ⟪C y y, u⟫_ℝ = ⟪C u y, y⟫_ℝ := by rw [hT_sym23, h_yuy]
  have h_ywy : ⟪C y w, y⟫_ℝ = ⟪C w y, y⟫_ℝ := by rw [hC_sym y w]
  have h_yyw : ⟪C y y, w⟫_ℝ = ⟪C w y, y⟫_ℝ := by rw [hT_sym23, h_ywy]
  rw [hMax, hwww, h_uuw, h_uuy, h_uwu, h_uyu, h_wuu, h_yuu,
      h_uww, h_wuw, h_wwu, h_uwy, h_uyw, h_wuy, h_wyu, h_yuw, h_ywu,
      h_wyw, h_yww, h_yuy, h_yyu, h_ywy, h_yyw]
  ring

/-- Pure scalar polynomial upper bound for `(1 + s^2 + A s^4)^(3/2)` on `s ∈ (0, 1]`, `A ≥ 0`. -/
private theorem sqrt_one_add_cube_bound {s A : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hA_nn : 0 ≤ A) :
    Real.sqrt (1 + (s ^ 2 + A * s ^ 4)) ^ 3 ≤
      1 + (3 / 2 : ℝ) * s ^ 2 + ((3 / 2 : ℝ) * A + 3 / 8) * s ^ 4 +
      (3 * A + A ^ 2 + 1) * (1 + A) ^ 2 * s ^ 6 := by
  set t : ℝ := s ^ 2 + A * s ^ 4
  have ht_nn : 0 ≤ t := by positivity
  set r : ℝ := Real.sqrt (1 + t)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 + t := Real.sq_sqrt (by positivity)
  have hr3_le : r ^ 3 ≤ 1 + (3 / 2 : ℝ) * t + (3 / 8 : ℝ) * t ^ 2 + (1 / 8 : ℝ) * t ^ 3 := by
    have hsq_le : (r ^ 3) ^ 2 ≤ (1 + (3 / 2 : ℝ) * t + (3 / 8 : ℝ) * t ^ 2 + (1 / 8 : ℝ) * t ^ 3) ^ 2 := by
      have hr6 : (r ^ 3) ^ 2 = (1 + t) ^ 3 := by
        calc (r ^ 3) ^ 2 = (r ^ 2) ^ 3 := by ring
          _ = (1 + t) ^ 3 := by rw [hr_sq]
      rw [hr6]
      have hdiff : (1 + (3 / 2 : ℝ) * t + (3 / 8 : ℝ) * t ^ 2 + (1 / 8 : ℝ) * t ^ 3) ^ 2 - (1 + t) ^ 3 =
          (3 / 8 : ℝ) * t ^ 3 + (33 / 64 : ℝ) * t ^ 4 + (3 / 32 : ℝ) * t ^ 5 + (1 / 64 : ℝ) * t ^ 6 := by
        ring
      have hnn : 0 ≤ (3 / 8 : ℝ) * t ^ 3 + (33 / 64 : ℝ) * t ^ 4 + (3 / 32 : ℝ) * t ^ 5 + (1 / 64 : ℝ) * t ^ 6 := by
        positivity
      linarith
    have hrhs_nn : 0 ≤ 1 + (3 / 2 : ℝ) * t + (3 / 8 : ℝ) * t ^ 2 + (1 / 8 : ℝ) * t ^ 3 := by positivity
    nlinarith [pow_nonneg (le_of_lt hr_pos) 3, hrhs_nn]
  have hs2_le1 : s ^ 2 ≤ 1 := by nlinarith
  have hs4_le_s2 : s ^ 4 ≤ s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hs2_le1 (sq_nonneg s); linarith
  have ht_le : t ≤ (1 + A) * s ^ 2 := by
    have := mul_le_mul_of_nonneg_left hs4_le_s2 hA_nn
    dsimp [t]; linarith
  have ht2_eq : t ^ 2 = s ^ 4 + (2 * A + A ^ 2 * s ^ 2) * s ^ 6 := by dsimp [t]; ring
  have ht2_le : (3 / 8 : ℝ) * t ^ 2 ≤ (3 / 8 : ℝ) * s ^ 4 + (A + A ^ 2) * s ^ 6 := by
    rw [ht2_eq]
    have h1 : (3 / 8 : ℝ) * (2 * A + A ^ 2 * s ^ 2) ≤ A + A ^ 2 := by
      have := mul_le_mul_of_nonneg_left hs2_le1 (sq_nonneg A)
      linarith [hA_nn, sq_nonneg A]
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hs0) 6)
    linarith
  have ht3_le : (1 / 8 : ℝ) * t ^ 3 ≤ (1 + A) ^ 3 * s ^ 6 := by
    have h1 : t ^ 3 ≤ ((1 + A) * s ^ 2) ^ 3 := pow_le_pow_left₀ ht_nn ht_le 3
    have h2 : ((1 + A) * s ^ 2) ^ 3 = (1 + A) ^ 3 * s ^ 6 := by ring
    have h3 : 0 ≤ (1 + A) ^ 3 * s ^ 6 := by positivity
    linarith
  have hcoeff : (A + A ^ 2) + (1 + A) ^ 3 ≤ (3 * A + A ^ 2 + 1) * (1 + A) ^ 2 := by
    have hdiff : (3 * A + A ^ 2 + 1) * (1 + A) ^ 2 - ((A + A ^ 2) + (1 + A) ^ 3) =
        A + 4 * A ^ 2 + 4 * A ^ 3 + A ^ 4 := by ring
    have hnn : 0 ≤ A + 4 * A ^ 2 + 4 * A ^ 3 + A ^ 4 := by positivity
    linarith
  have ht_lin : (3 / 2 : ℝ) * t = (3 / 2 : ℝ) * s ^ 2 + (3 / 2 : ℝ) * A * s ^ 4 := by
    dsimp [t]; ring
  have h1 : r ^ 3 ≤ 1 + (3 / 2 : ℝ) * s ^ 2 + ((3 / 2 : ℝ) * A + 3 / 8) * s ^ 4 +
      ((A + A ^ 2) + (1 + A) ^ 3) * s ^ 6 := by
    linarith only [hr3_le, ht_lin, ht2_le, ht3_le]
  have h2 := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (le_of_lt hs0) 6)
  linarith only [h1, h2]

/-- Helper: unit-direction discriminant inequality on `E_{M/2}` for a cubic maximizer `u`. -/
private theorem maximizer_discriminant_unit_orth
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : H → H →L[ℝ] H) (hC : IsSymmetricCubicFamily C)
    {u : H} {M : ℝ} (hu : ‖u‖ = 1) (hM : 0 < M)
    (hMax : ⟪C u u, u⟫_ℝ = M) (hSup : ∀ w : H, ‖w‖ = 1 → ⟪C w w, w⟫_ℝ ≤ M)
    (hCuu : C u u = M • u)
    (hP_nn : ∀ w : H, ⟪u, w⟫_ℝ = 0 → 0 ≤ ⟪((M / 2 : ℝ) • (1 : H →L[ℝ] H) - C u) w, w⟫_ℝ)
    {w y : H} (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0) (hCuw : C u w = (M / 2 : ℝ) • w)
    (huy : ⟪u, y⟫_ℝ = 0) (hwy : ⟪w, y⟫_ℝ = 0) (hwww : ⟪C w w, w⟫_ℝ = 0) :
    ⟪C w w, y⟫_ℝ ^ 2 ≤ (M / 2 : ℝ) * ⟪((M / 2 : ℝ) • (1 : H →L[ℝ] H) - C u) y, y⟫_ℝ := by
  let P : H →L[ℝ] H := (M / 2 : ℝ) • 1 - C u
  have hquad : ∀ α : ℝ, 0 ≤ α ^ 2 * ⟪P y, y⟫_ℝ - α * ⟪C w w, y⟫_ℝ + M / 8 := by
    intro α
    set c1 := ⟪C w w, y⟫_ℝ
    set c2 := ⟪C u y, y⟫_ℝ
    set c3 := ⟪C w y, y⟫_ℝ
    set c4 := ⟪C y y, y⟫_ℝ
    have hineq_s : ∀ s : ℝ, 0 < s → s ≤ 1 →
        3 * α * c1 + 3 * α ^ 2 * c2 + 3 * α ^ 2 * c3 * s + α ^ 3 * c4 * s ^ 2 ≤
          M * ((3 / 2 : ℝ) * α ^ 2 * ‖y‖ ^ 2 + 3 / 8 +
            (3 * α ^ 2 * ‖y‖ ^ 2 + α ^ 4 * ‖y‖ ^ 4 + 1) * (1 + α ^ 2 * ‖y‖ ^ 2) ^ 2 * s ^ 2) := by
      intro s hs0 hs1
      set v : H := u + s • w + (α * s ^ 2) • y
      set A := α ^ 2 * ‖y‖ ^ 2
      have hA_nn : 0 ≤ A := by positivity
      set t : ℝ := s ^ 2 + A * s ^ 4
      have ht_nn : 0 ≤ t := by positivity
      have hv_sq : ‖v‖ ^ 2 = 1 + t := by
        have huv : ⟪u + s • w, (α * s ^ 2) • y⟫_ℝ = 0 := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
              huy, hwy]; ring
        rw [show v = (u + s • w) + (α * s ^ 2) • y from rfl, norm_add_sq_real, huv,
            norm_add_sq_real, hu, real_inner_smul_right, huw, norm_smul, norm_smul, hw,
            Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : |s| ^ 2 = s ^ 2 := sq_abs s
        have h2 : |α * s ^ 2| ^ 2 = (α * s ^ 2) ^ 2 := sq_abs _
        dsimp [t, A]
        nlinarith [sq_nonneg ‖y‖]
      set r : ℝ := Real.sqrt (1 + t)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_sq : r ^ 2 = 1 + t := Real.sq_sqrt (by positivity)
      have hnorm_v : ‖v‖ = r := by nlinarith [norm_nonneg v]
      have hunit : ‖r⁻¹ • v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr_pos)), hnorm_v,
            inv_mul_cancel₀ (ne_of_gt hr_pos)]
      have hle := hSup (r⁻¹ • v) hunit
      have hscale : ⟪C (r⁻¹ • v) (r⁻¹ • v), r⁻¹ • v⟫_ℝ = (r⁻¹) ^ 3 * ⟪C v v, v⟫_ℝ := by
        rw [hC.2.1, smul_apply, map_smul, real_inner_smul_left,
            real_inner_smul_left, real_inner_smul_right]; ring
      rw [hscale] at hle
      have hCv_le : ⟪C v v, v⟫_ℝ ≤ M * r ^ 3 := by
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (pow_pos hr_pos 3))
        have hrne : r ≠ 0 := ne_of_gt hr_pos
        have hsimp : r ^ 3 * ((r⁻¹) ^ 3 * ⟪C v v, v⟫_ℝ) = ⟪C v v, v⟫_ℝ := by field_simp [hrne]
        linarith only [hmul, hsimp]
      have hCv_exp : ⟪C v v, v⟫_ℝ =
          M + (3 / 2 : ℝ) * M * s ^ 2 +
          (3 * α * c1 + 3 * α ^ 2 * c2) * s ^ 4 +
          3 * α ^ 2 * c3 * s ^ 5 + α ^ 3 * c4 * s ^ 6 :=
        cubic_v_expansion C hC hw huw huy hwy hMax hCuu hCuw hwww α s
      have hr3_s : r ^ 3 ≤ 1 + (3 / 2 : ℝ) * s ^ 2 +
          ((3 / 2 : ℝ) * A + 3 / 8) * s ^ 4 +
          (3 * A + A ^ 2 + 1) * (1 + A) ^ 2 * s ^ 6 :=
        sqrt_one_add_cube_bound hs0 hs1 hA_nn
      have hcomb : s ^ 4 * (3 * α * c1 + 3 * α ^ 2 * c2 + 3 * α ^ 2 * c3 * s + α ^ 3 * c4 * s ^ 2) ≤
          s ^ 4 * (M * ((3 / 2 : ℝ) * A + 3 / 8 + (3 * A + A ^ 2 + 1) * (1 + A) ^ 2 * s ^ 2)) := by
        have hMmul := mul_le_mul_of_nonneg_left hr3_s (le_of_lt hM)
        rw [hCv_exp] at hCv_le
        have hle_tot := le_trans hCv_le hMmul
        have hL : M + (3 / 2 : ℝ) * M * s ^ 2 + (3 * α * c1 + 3 * α ^ 2 * c2) * s ^ 4 +
            3 * α ^ 2 * c3 * s ^ 5 + α ^ 3 * c4 * s ^ 6 =
            M + (3 / 2 : ℝ) * M * s ^ 2 +
              s ^ 4 * (3 * α * c1 + 3 * α ^ 2 * c2 + 3 * α ^ 2 * c3 * s + α ^ 3 * c4 * s ^ 2) := by ring
        have hR : M * (1 + (3 / 2 : ℝ) * s ^ 2 + ((3 / 2 : ℝ) * A + 3 / 8) * s ^ 4 +
              (3 * A + A ^ 2 + 1) * (1 + A) ^ 2 * s ^ 6) =
            M + (3 / 2 : ℝ) * M * s ^ 2 +
              s ^ 4 * (M * ((3 / 2 : ℝ) * A + 3 / 8 + (3 * A + A ^ 2 + 1) * (1 + A) ^ 2 * s ^ 2)) := by ring
        linarith only [hle_tot, hL, hR]
      have hfinal := le_of_mul_le_mul_left hcomb (pow_pos hs0 4)
      have heq_rhs : M * ((3 / 2 : ℝ) * A + 3 / 8 + (3 * A + A ^ 2 + 1) * (1 + A) ^ 2 * s ^ 2) =
          M * ((3 / 2 : ℝ) * α ^ 2 * ‖y‖ ^ 2 + 3 / 8 +
            (3 * α ^ 2 * ‖y‖ ^ 2 + α ^ 4 * ‖y‖ ^ 4 + 1) * (1 + α ^ 2 * ‖y‖ ^ 2) ^ 2 * s ^ 2) := by
        dsimp [A]; ring
      rw [heq_rhs] at hfinal
      exact hfinal
    have hlim : 3 * α * c1 + 3 * α ^ 2 * c2 ≤ M * ((3 / 2 : ℝ) * α ^ 2 * ‖y‖ ^ 2 + 3 / 8) := by
      by_contra hgt
      push Not at hgt
      set d := (3 * α * c1 + 3 * α ^ 2 * c2) - M * ((3 / 2 : ℝ) * α ^ 2 * ‖y‖ ^ 2 + 3 / 8)
      have hd : 0 < d := sub_pos.mpr hgt
      set K := |3 * α ^ 2 * c3| + |α ^ 3 * c4| +
        M * (3 * α ^ 2 * ‖y‖ ^ 2 + α ^ 4 * ‖y‖ ^ 4 + 1) * (1 + α ^ 2 * ‖y‖ ^ 2) ^ 2 + 1
      have hK : 0 < K := by positivity
      set s := min (1 : ℝ) (d / (2 * K))
      have hs0 : 0 < s := lt_min one_pos (div_pos hd (by positivity))
      have hs1 : s ≤ 1 := min_le_left _ _
      have hs2 : s ≤ d / (2 * K) := min_le_right _ _
      have h := hineq_s s hs0 hs1
      have hdist : M * ((3 / 2 : ℝ) * α ^ 2 * ‖y‖ ^ 2 + 3 / 8 +
          (3 * α ^ 2 * ‖y‖ ^ 2 + α ^ 4 * ‖y‖ ^ 4 + 1) * (1 + α ^ 2 * ‖y‖ ^ 2) ^ 2 * s ^ 2) =
          M * ((3 / 2 : ℝ) * α ^ 2 * ‖y‖ ^ 2 + 3 / 8) +
          M * (3 * α ^ 2 * ‖y‖ ^ 2 + α ^ 4 * ‖y‖ ^ 4 + 1) * (1 + α ^ 2 * ‖y‖ ^ 2) ^ 2 * s ^ 2 := by ring
      rw [hdist] at h
      have hs_sq : s ^ 2 ≤ s := by nlinarith
      have hb1 : -(s * |3 * α ^ 2 * c3|) ≤ 3 * α ^ 2 * c3 * s := by
        have := mul_le_mul_of_nonneg_right (neg_abs_le (3 * α ^ 2 * c3)) (le_of_lt hs0)
        linarith
      have hb2 : -(s * |α ^ 3 * c4|) ≤ α ^ 3 * c4 * s ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right (neg_abs_le (α ^ 3 * c4)) (sq_nonneg s)
        have h2 := mul_le_mul_of_nonneg_right hs_sq (abs_nonneg (α ^ 3 * c4))
        linarith
      have hb3 : M * (3 * α ^ 2 * ‖y‖ ^ 2 + α ^ 4 * ‖y‖ ^ 4 + 1) * (1 + α ^ 2 * ‖y‖ ^ 2) ^ 2 * s ^ 2 ≤
          s * (M * (3 * α ^ 2 * ‖y‖ ^ 2 + α ^ 4 * ‖y‖ ^ 4 + 1) * (1 + α ^ 2 * ‖y‖ ^ 2) ^ 2) := by
        have hnn : 0 ≤ M * (3 * α ^ 2 * ‖y‖ ^ 2 + α ^ 4 * ‖y‖ ^ 4 + 1) * (1 + α ^ 2 * ‖y‖ ^ 2) ^ 2 := by
          positivity
        have := mul_le_mul_of_nonneg_left hs_sq hnn
        linarith
      have hd_le : d ≤ s * K := by
        have hKeq : s * K = s * |3 * α ^ 2 * c3| + s * |α ^ 3 * c4| +
            s * (M * (3 * α ^ 2 * ‖y‖ ^ 2 + α ^ 4 * ‖y‖ ^ 4 + 1) * (1 + α ^ 2 * ‖y‖ ^ 2) ^ 2) + s := by ring
        dsimp only [d]
        linarith only [h, hb1, hb2, hb3, hKeq, hs0]
      have hsK : s * (2 * K) ≤ d := (le_div_iff₀ (by positivity)).mp hs2
      linarith
    have hPy : ⟪P y, y⟫_ℝ = (M / 2 : ℝ) * ‖y‖ ^ 2 - c2 := by
      simp only [P, c2, sub_apply, smul_apply,
        one_apply_eq_self, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    rw [hPy]
    dsimp [c1]
    linarith
  by_cases hPy0 : ⟪P y, y⟫_ℝ = 0
  · have hlin : ∀ α : ℝ, 0 ≤ -α * ⟪C w w, y⟫_ℝ + M / 8 := by
      intro α; have := hquad α; rw [hPy0, mul_zero, zero_sub] at this; linarith
    have hcw0 : ⟪C w w, y⟫_ℝ = 0 := by
      by_contra hne
      have := hlin ((M / 8 + 1) / ⟪C w w, y⟫_ℝ)
      have hsimp : -((M / 8 + 1) / ⟪C w w, y⟫_ℝ) * ⟪C w w, y⟫_ℝ = -(M / 8 + 1) := by
        field_simp [hne]
      linarith
    rw [hcw0, hPy0]; norm_num
  · have hPy_pos : 0 < ⟪P y, y⟫_ℝ := lt_of_le_of_ne (hP_nn y huy) (Ne.symm hPy0)
    have hmin := hquad (⟪C w w, y⟫_ℝ / (2 * ⟪P y, y⟫_ℝ))
    have hmul := mul_nonneg (show 0 ≤ 4 * ⟪P y, y⟫_ℝ by linarith) hmin
    have hsimp : (4 * ⟪P y, y⟫_ℝ) * ((⟪C w w, y⟫_ℝ / (2 * ⟪P y, y⟫_ℝ)) ^ 2 * ⟪P y, y⟫_ℝ -
        (⟪C w w, y⟫_ℝ / (2 * ⟪P y, y⟫_ℝ)) * ⟪C w w, y⟫_ℝ + M / 8) =
        (M / 2 : ℝ) * ⟪P y, y⟫_ℝ - ⟪C w w, y⟫_ℝ ^ 2 := by
      field_simp [ne_of_gt hPy_pos]; ring
    linarith

/-- **Part II Proposition A5.2(1)–(2) (Maximizer Spectral Geometry & `W(y, u, u, B_u u) = 0`).** -/
theorem p15_maximizer_spectral_geometry
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : H → H →L[ℝ] H) (hC : IsSymmetricCubicFamily C)
    (B : H → H →L[ℝ] H)
    (hB_skew : ∀ v, (B v)† = -B v)
    (W : H → H → H → H → ℝ)
    (hW_def : ∀ v a b c, W v a b c = derivAction3 (B v) (fun p q r => ⟪C p q, r⟫_ℝ) a b c)
    (hW_sym12 : ∀ v a b c, W v a b c = W a v b c)
    (hCurv : ∀ v₁ v₂ v₃ a b,
      derivAction4 (B v₁) W v₂ v₃ a b - derivAction4 (B v₂) W v₁ v₃ a b =
        (1 / 4 : ℝ) * derivAction3 (opBracket (C v₁) (C v₂)) (fun p q r => ⟪C p q, r⟫_ℝ) v₃ a b +
        derivAction3 (curvatureR v₁ v₂) (fun p q r => ⟪C p q, r⟫_ℝ) v₃ a b)
    {u : H} {M : ℝ} (hu : ‖u‖ = 1) (hM : 0 < M)
    (hMax : ⟪C u u, u⟫_ℝ = M)
    (hSup : ∀ w : H, ‖w‖ = 1 → ⟪C w w, w⟫_ℝ ≤ M) :
    let P : H →L[ℝ] H := (M / 2 : ℝ) • 1 - C u
    C u u = M • u ∧
    (∀ w : H, ⟪u, w⟫_ℝ = 0 → 0 ≤ ⟪P w, w⟫_ℝ) ∧
    (∀ y : H, W y u u u = 0) ∧
    (∀ w : H, ⟪u, w⟫_ℝ = 0 → C u w = (M / 2 : ℝ) • w →
      ⟪C w w, w⟫_ℝ = 0 ∧
      ∀ y : H, ⟪u, y⟫_ℝ = 0 →
        ⟪C w w - ((M / 2 : ℝ) * ‖w‖ ^ 2) • u, y⟫_ℝ ^ 2 ≤
          (M / 2 : ℝ) * ‖w‖ ^ 4 * ⟪P y, y⟫_ℝ) ∧
    (⟪u, B u u⟫_ℝ = 0 ∧ C u (B u u) = (M / 2 : ℝ) • (B u u) ∧
      ∀ y : H, W y u u (B u u) = 0) := by
  intro P
  have hC_sym : ∀ a b : H, C a b = C b a := fun a b =>
    ext_inner_right ℝ fun c => hC.2.2.1 a b c
  have hT_sym12 : ∀ a b c : H, ⟪C a b, c⟫_ℝ = ⟪C b a, c⟫_ℝ := hC.2.2.1
  have hT_sym23 : ∀ a b c : H, ⟪C a b, c⟫_ℝ = ⟪C a c, b⟫_ℝ := fun a b c => by
    rw [hC.2.2.2 a b c, real_inner_comm]
  have hB_anti : ∀ v a b : H, ⟪a, B v b⟫_ℝ = -⟪B v a, b⟫_ℝ := by
    intro v a b
    rw [← ContinuousLinearMap.adjoint_inner_left (B v) b a, hB_skew v,
        neg_apply, inner_neg_left]
  have hB_self_zero : ∀ v a : H, ⟪a, B v a⟫_ℝ = 0 := by
    intro v a
    have h1 : ⟪a, B v a⟫_ℝ = -⟪B v a, a⟫_ℝ := hB_anti v a a
    have h2 : ⟪B v a, a⟫_ℝ = ⟪a, B v a⟫_ℝ := real_inner_comm a (B v a)
    linarith
  -- Full S_4 symmetries of W from hW_def and hW_sym12
  have hW_sym23 : ∀ v a b c, W v a b c = W v b a c := by
    intro v a b c
    simp only [hW_def, derivAction3]
    rw [hT_sym12 (B v a) b c, hT_sym12 a (B v b) c, hT_sym12 a b (B v c)]
    ring
  have hW_sym34 : ∀ v a b c, W v a b c = W v a c b := by
    intro v a b c
    simp only [hW_def, derivAction3]
    rw [hT_sym23 (B v a) b c, hT_sym23 a (B v b) c, hT_sym23 a b (B v c)]
    ring
  have hW_sym13 : ∀ v a b c, W v a b c = W b a v c := by
    intro v a b c
    rw [hW_sym23, hW_sym12, hW_sym23]
  have hW_sym14 : ∀ v a b c, W v a b c = W c a b v := by
    intro v a b c
    rw [hW_sym34, hW_sym13, hW_sym34]
  -- Linearity of W in its first slot (via hW_sym12)
  have hW_add1 : ∀ v₁ v₂ a b c, W (v₁ + v₂) a b c = W v₁ a b c + W v₂ a b c := by
    intro v₁ v₂ a b c
    rw [hW_sym12 (v₁ + v₂), hW_sym12 v₁, hW_sym12 v₂]
    simp only [hW_def, derivAction3, map_add, hC.1, add_apply, inner_add_left]
    ring
  have hW_smul1 : ∀ (r : ℝ) v a b c, W (r • v) a b c = r * W v a b c := by
    intro r v a b c
    rw [hW_sym12 (r • v), hW_sym12 v]
    simp only [hW_def, derivAction3, map_smul, hC.2.1, smul_apply, real_inner_smul_left]
    ring
  -- Part 1a: C u u = M • u and P ≥ 0 on u^⊥
  obtain ⟨hCuu, hSec⟩ := cubic_maximizer_first_second_order C hC hu hMax hSup
  have hP_nn : ∀ w : H, ⟪u, w⟫_ℝ = 0 → 0 ≤ ⟪P w, w⟫_ℝ := by
    intro w hw
    simp only [P, sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    linarith [hSec w hw]
  have hP_sym : ∀ a b : H, ⟪P a, b⟫_ℝ = ⟪a, P b⟫_ℝ := by
    intro a b
    simp only [P, sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hC.2.2.2 u a b]
  have hP_orth : ∀ w : H, ⟪u, w⟫_ℝ = 0 → ⟪u, P w⟫_ℝ = 0 := by
    intro w hw
    rw [← hP_sym, show P u = (-(M / 2 : ℝ)) • u by
      simp only [P, sub_apply, smul_apply,
        one_apply_eq_self, hCuu, ← sub_smul]; congr 1; ring]
    rw [real_inner_smul_left, hw, mul_zero]
  -- Part 1b: W y u u u = 0
  have hWuuu : ∀ y : H, W y u u u = 0 := by
    intro y
    rw [hW_def, derivAction3]
    have h1 : ⟪C (B y u) u, u⟫_ℝ = 0 := by
      rw [hT_sym12, hT_sym23, hCuu, real_inner_smul_left, hB_self_zero, mul_zero]
    have h2 : ⟪C u (B y u), u⟫_ℝ = 0 := by
      rw [hT_sym23, hCuu, real_inner_smul_left, hB_self_zero, mul_zero]
    have h3 : ⟪C u u, B y u⟫_ℝ = 0 := by
      rw [hCuu, real_inner_smul_left, hB_self_zero, mul_zero]
    linarith
  -- Part 1c: On E_{M/2}, ⟪C w w, w⟫ = 0 and discriminant inequality
  have hEM2 : ∀ w : H, ⟪u, w⟫_ℝ = 0 → C u w = (M / 2 : ℝ) • w →
      ⟪C w w, w⟫_ℝ = 0 ∧
      ∀ y : H, ⟪u, y⟫_ℝ = 0 →
        ⟪C w w - ((M / 2 : ℝ) * ‖w‖ ^ 2) • u, y⟫_ℝ ^ 2 ≤
          (M / 2 : ℝ) * ‖w‖ ^ 4 * ⟪P y, y⟫_ℝ := by
    -- Helper: unit case for ⟪C w w, w⟫ = 0
    have hcub_unit : ∀ w : H, ‖w‖ = 1 → ⟪u, w⟫_ℝ = 0 → C u w = (M / 2 : ℝ) • w →
        ⟪C w w, w⟫_ℝ = 0 := by
      intro w hw huw hCuw
      have hpoly : ∀ s : ℝ,
          s ^ 3 * ⟪C w w, w⟫_ℝ ≤ M * ((3 / 4 : ℝ) * s ^ 4 + (1 / 8 : ℝ) * s ^ 6) := by
        intro s
        set r := Real.sqrt (1 + s ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
        have hr_sq : r ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
        have hnorm_v : ‖r⁻¹ • (u + s • w)‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr_pos))]
          have hsq : ‖u + s • w‖ ^ 2 = r ^ 2 := by
            rw [norm_add_sq_real, hu, norm_smul, hw, Real.norm_eq_abs, mul_one,
                real_inner_smul_right, huw, mul_zero, mul_zero, add_zero, sq_abs, hr_sq]
            ring
          have hnu : ‖u + s • w‖ = r := by nlinarith [norm_nonneg (u + s • w)]
          rw [hnu, inv_mul_cancel₀ (ne_of_gt hr_pos)]
        have hle := hSup (r⁻¹ • (u + s • w)) hnorm_v
        have hcub_exp : ⟪C (u + s • w) (u + s • w), u + s • w⟫_ℝ =
            M + (3 / 2 : ℝ) * M * s ^ 2 + s ^ 3 * ⟪C w w, w⟫_ℝ := by
          have hCadd : C (u + s • w) = C u + s • C w := by rw [hC.1, hC.2.1]
          rw [hCadd]
          simp only [add_apply, smul_apply,
            map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
            real_inner_smul_right]
          have h1 : ⟪C u u, w⟫_ℝ = 0 := by rw [hCuu, real_inner_smul_left, huw, mul_zero]
          have h2 : ⟪C u w, u⟫_ℝ = 0 := by rw [hCuw, real_inner_smul_left, real_inner_comm, huw, mul_zero]
          have h3 : ⟪C w u, u⟫_ℝ = 0 := by rw [hC_sym w u, h2]
          have h4 : ⟪C u w, w⟫_ℝ = M / 2 := by
            rw [hCuw, real_inner_smul_left, real_inner_self_eq_norm_sq, hw]; ring
          have h5 : ⟪C w u, w⟫_ℝ = M / 2 := by rw [hC_sym w u, h4]
          have h6 : ⟪C w w, u⟫_ℝ = M / 2 := by rw [hT_sym23, h5]
          rw [hMax, h1, h2, h3, h4, h5, h6]
          ring
        have hscale : ⟪C (r⁻¹ • (u + s • w)) (r⁻¹ • (u + s • w)), r⁻¹ • (u + s • w)⟫_ℝ =
            (r⁻¹) ^ 3 * ⟪C (u + s • w) (u + s • w), u + s • w⟫_ℝ := by
          rw [hC.2.1, smul_apply, map_smul, real_inner_smul_left,
              real_inner_smul_left, real_inner_smul_right]
          ring
        rw [hscale, hcub_exp] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (pow_pos hr_pos 3))
        have hrne : r ≠ 0 := ne_of_gt hr_pos
        have hsimp : r ^ 3 * ((r⁻¹) ^ 3 * (M + (3 / 2 : ℝ) * M * s ^ 2 + s ^ 3 * ⟪C w w, w⟫_ℝ)) =
            M + (3 / 2 : ℝ) * M * s ^ 2 + s ^ 3 * ⟪C w w, w⟫_ℝ := by
          field_simp [hrne]
        have hsqrt_le : r ≤ 1 + (1 / 2 : ℝ) * s ^ 2 := by
          rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
        have hr3_le : r ^ 3 ≤ (1 + (1 / 2 : ℝ) * s ^ 2) ^ 3 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 3
        have hM3 : M * r ^ 3 ≤ M + (3 / 2 : ℝ) * M * s ^ 2 + M * ((3 / 4 : ℝ) * s ^ 4 + (1 / 8 : ℝ) * s ^ 6) := by
          have := mul_le_mul_of_nonneg_left hr3_le (le_of_lt hM)
          linarith [show M * (1 + (1 / 2 : ℝ) * s ^ 2) ^ 3 =
            M + (3 / 2 : ℝ) * M * s ^ 2 + M * ((3 / 4 : ℝ) * s ^ 4 + (1 / 8 : ℝ) * s ^ 6) by ring]
        linarith
      by_contra hne
      set c := ⟪C w w, w⟫_ℝ
      have hcpos : 0 < |c| := abs_pos.mpr hne
      set s := min (1 : ℝ) (|c| / (2 * M))
      have hs0 : 0 < s := lt_min one_pos (div_pos hcpos (by positivity))
      have hs1 : s ≤ 1 := min_le_left _ _
      have hs2 : s ≤ |c| / (2 * M) := min_le_right _ _
      have hs6 : s ^ 6 ≤ s ^ 4 := by
        have hs2_le1 : s ^ 2 ≤ 1 := by nlinarith
        have := mul_le_mul_of_nonneg_left hs2_le1 (pow_nonneg (le_of_lt hs0) 4)
        linarith
      have hpos := hpoly s
      have hneg := hpoly (-s)
      have habs : s ^ 3 * |c| ≤ M * s ^ 4 := by
        rcases le_or_gt 0 c with hc | hc
        · rw [abs_of_nonneg hc]; nlinarith
        · rw [abs_of_neg hc]
          have hneg' : -(s ^ 3 * c) ≤ M * ((3 / 4 : ℝ) * s ^ 4 + (1 / 8 : ℝ) * s ^ 6) := by
            have : (-s) ^ 3 = -(s ^ 3) := by ring
            have : (-s) ^ 4 = s ^ 4 := by ring
            have : (-s) ^ 6 = s ^ 6 := by ring
            nlinarith
          nlinarith
      have hdiv : |c| ≤ M * s := by
        have : s ^ 3 * |c| ≤ s ^ 3 * (M * s) := by nlinarith
        exact le_of_mul_le_mul_left this (pow_pos hs0 3)
      have hMs : M * s ≤ |c| / 2 := by
        have : s * (2 * M) ≤ |c| := (le_div_iff₀ (by positivity)).mp hs2
        linarith
      linarith
    -- Helper: unit w, y ⊥ u, y ⊥ w discriminant inequality
    have hdisc_unit_orth : ∀ w y : H, ‖w‖ = 1 → ⟪u, w⟫_ℝ = 0 → C u w = (M / 2 : ℝ) • w →
        ⟪u, y⟫_ℝ = 0 → ⟪w, y⟫_ℝ = 0 →
        ⟪C w w, y⟫_ℝ ^ 2 ≤ (M / 2 : ℝ) * ⟪P y, y⟫_ℝ := fun w y hw huw hCuw huy hwy =>
      maximizer_discriminant_unit_orth C hC hu hM hMax hSup hCuu hP_nn hw huw hCuw huy hwy
        (hcub_unit w hw huw hCuw)
    -- Now prove general w ∈ E_{M/2} and arbitrary y ⊥ u by scaling + projecting y ⊥ w
    intro w huw hCuw
    by_cases hw0 : w = 0
    · simp [hw0]
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set w₀ : H := ‖w‖⁻¹ • w
    have hw₀_norm : ‖w₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hwn)),
          inv_mul_cancel₀ (ne_of_gt hwn)]
    have hw₀_u : ⟪u, w₀⟫_ℝ = 0 := by rw [real_inner_smul_right, huw, mul_zero]
    have hw₀_eig : C u w₀ = (M / 2 : ℝ) • w₀ := by
      show C u (‖w‖⁻¹ • w) = (M / 2 : ℝ) • (‖w‖⁻¹ • w)
      rw [map_smul, hCuw, smul_comm]
    have hcub0 : ⟪C w₀ w₀, w₀⟫_ℝ = 0 := hcub_unit w₀ hw₀_norm hw₀_u hw₀_eig
    have hcubw : ⟪C w w, w⟫_ℝ = 0 := by
      have hw_eq : w = ‖w‖ • w₀ := by
        show w = ‖w‖ • (‖w‖⁻¹ • w)
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hwn), one_smul]
      rw [hw_eq, hC.2.1, smul_apply, map_smul,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hcub0]
      ring
    refine ⟨hcubw, ?_⟩
    intro y huy
    have hsub_eq : ⟪C w w - ((M / 2 : ℝ) * ‖w‖ ^ 2) • u, y⟫_ℝ = ⟪C w w, y⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, huy, mul_zero, sub_zero]
    rw [hsub_eq]
    -- Decompose y = ⟪w₀, y⟫ • w₀ + y' with y' ⊥ u and y' ⊥ w₀
    set y' : H := y - ⟪w₀, y⟫_ℝ • w₀
    have hy'_u : ⟪u, y'⟫_ℝ = 0 := by
      simp [y', inner_sub_right, real_inner_smul_right, huy, hw₀_u]
    have hy'_w : ⟪w₀, y'⟫_ℝ = 0 := by
      simp [y', inner_sub_right, real_inner_smul_right, hw₀_norm]
    have hy_eq : y = ⟪w₀, y⟫_ℝ • w₀ + y' := by simp [y']
    have hPw0 : P w₀ = 0 := by
      simp only [P, sub_apply, smul_apply,
        one_apply_eq_self, hw₀_eig, sub_self]
    have hPy_eq : ⟪P y, y⟫_ℝ = ⟪P y', y'⟫_ℝ := by
      rw [hy_eq, map_add, map_smul, hPw0, smul_zero, zero_add, inner_add_right,
          real_inner_smul_right, hP_sym y' w₀, hPw0, inner_zero_right, mul_zero, zero_add]
    have hCw_eq : ⟪C w₀ w₀, y⟫_ℝ = ⟪C w₀ w₀, y'⟫_ℝ := by
      rw [hy_eq, inner_add_right, real_inner_smul_right, hcub0, mul_zero, zero_add]
    have hw_eq : w = ‖w‖ • w₀ := by
      show w = ‖w‖ • (‖w‖⁻¹ • w)
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hwn), one_smul]
    have hCww_y : ⟪C w w, y⟫_ℝ = ‖w‖ ^ 2 * ⟪C w₀ w₀, y'⟫_ℝ := by
      conv_lhs => rw [hw_eq]
      rw [hC.2.1, smul_apply, map_smul, real_inner_smul_left,
          real_inner_smul_left, hCw_eq]
      ring
    rw [hCww_y, hPy_eq, mul_pow]
    have hdisc := hdisc_unit_orth w₀ y' hw₀_norm hw₀_u hw₀_eig hy'_u hy'_w
    have h4 : (‖w‖ ^ 2) ^ 2 = ‖w‖ ^ 4 := by ring
    rw [h4]
    nlinarith [pow_nonneg (norm_nonneg w) 4]
  -- Part 2: z := B u u ∈ E_{M/2} and W y u u z = 0
  set z : H := B u u
  have huz : ⟪u, z⟫_ℝ = 0 := hB_self_zero u u
  have hCuz : C u z = (M / 2 : ℝ) • z := by
    apply ext_inner_right ℝ
    intro v
    set v_perp : H := v - ⟪u, v⟫_ℝ • u
    have hv_orth : ⟪u, v_perp⟫_ℝ = 0 := by
      simp [v_perp, inner_sub_right, real_inner_smul_right, hu]
    have hv_eq : v = ⟪u, v⟫_ℝ • u + v_perp := by simp [v_perp]
    have h_on_u : ⟪C u z, u⟫_ℝ = ⟪(M / 2 : ℝ) • z, u⟫_ℝ := by
      have hzu : ⟪z, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact huz
      rw [hC.2.2.2 u z u, hCuu, real_inner_smul_right, real_inner_smul_left, hzu]
      ring
    have h_on_perp : ⟪C u z, v_perp⟫_ℝ = ⟪(M / 2 : ℝ) • z, v_perp⟫_ℝ := by
      have h0 : W u v_perp u u = 0 := by rw [← hW_sym12]; exact hWuuu v_perp
      rw [hW_def, derivAction3] at h0
      have ht1 : ⟪C (B u v_perp) u, u⟫_ℝ = -M * ⟪z, v_perp⟫_ℝ := by
        rw [hT_sym12, hT_sym23, hCuu, real_inner_smul_left, hB_anti, real_inner_comm]
        ring
      have ht2 : ⟪C v_perp z, u⟫_ℝ = ⟪C u z, v_perp⟫_ℝ := by
        rw [hT_sym23, hT_sym12, hT_sym23, real_inner_comm]
      have ht3 : ⟪C v_perp u, z⟫_ℝ = ⟪C u z, v_perp⟫_ℝ := by
        rw [hT_sym12, hT_sym23]
      rw [ht1, ht2, ht3] at h0
      rw [real_inner_smul_left]
      linarith
    rw [hv_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        h_on_u, h_on_perp]
  -- Now prove W y u u z = 0 for all y : H via PSD bilinear form q(a, b) = ⟪P a, b⟫
  set rz : H := C z z - ((M / 2 : ℝ) * ‖z‖ ^ 2) • u
  set z2 : H := B u z + (‖z‖ ^ 2) • u
  set v2 : H := B z u
  have hrz_u : ⟪u, rz⟫_ℝ = 0 := by
    simp only [rz, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    rw [real_inner_comm (C z z) u, hT_sym23, hC_sym z u, hCuz, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    ring
  have hz2_u : ⟪u, z2⟫_ℝ = 0 := by
    simp only [z2, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      hB_anti u u z]
    rw [real_inner_self_eq_norm_sq]; ring
  have hv2_u : ⟪u, v2⟫_ℝ = 0 := hB_self_zero z u
  have hBuz_eq : B u z = z2 - (‖z‖ ^ 2) • u := by simp [z2]
  -- W y u u z = -2 ⟪P v2, y⟫ for all y ⊥ u (and also = ⟪rz - P z2, y⟫)
  have hW_way1 : ∀ y : H, ⟪u, y⟫_ℝ = 0 → W y u u z = -2 * ⟪P v2, y⟫_ℝ := by
    intro y huy
    rw [hW_sym14, hW_def, derivAction3]
    have h1 : ⟪C v2 u, y⟫_ℝ = ⟪C u v2, y⟫_ℝ := by rw [hC_sym v2 u]
    have h2 : ⟪C u u, B z y⟫_ℝ = -M * ⟪v2, y⟫_ℝ := by
      rw [hCuu, real_inner_smul_left, hB_anti]
      ring
    rw [show B z u = v2 from rfl, h1, h2]
    simp only [P, sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_left, real_inner_smul_left]
    ring
  have hW_way2 : ∀ y : H, ⟪u, y⟫_ℝ = 0 → W y u u z = ⟪rz - P z2, y⟫_ℝ := by
    intro y huy
    rw [hW_sym12, hW_sym23, hW_sym34, hW_def, derivAction3]
    have h1 : ⟪C z z, y⟫_ℝ = ⟪rz, y⟫_ℝ := by
      simp [rz, inner_sub_left, real_inner_smul_left, huy]
    have h2 : ⟪C u (B u z), y⟫_ℝ = ⟪C u z2, y⟫_ℝ := by
      rw [hBuz_eq, map_sub, map_smul, hCuu, inner_sub_left, real_inner_smul_left,
          real_inner_smul_left, huy, mul_zero, mul_zero, sub_zero]
    have h3 : ⟪C u z, B u y⟫_ℝ = -(M / 2 : ℝ) * ⟪z2, y⟫_ℝ := by
      rw [hCuz, real_inner_smul_left, hB_anti, hBuz_eq, inner_sub_left, real_inner_smul_left,
          huy, mul_zero, sub_zero]
      ring
    rw [show B u u = z from rfl, h1, h2, h3]
    simp only [P, sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_left, real_inner_smul_left]
    ring
  -- Therefore rz = P (z2 - 2 • v2)
  have hrz_eq : rz = P (z2 - (2 : ℝ) • v2) := by
    apply ext_inner_right ℝ
    intro y
    set y_perp := y - ⟪u, y⟫_ℝ • u
    have hy_orth : ⟪u, y_perp⟫_ℝ = 0 := by
      simp [y_perp, inner_sub_right, real_inner_smul_right, hu]
    have hy_eq : y = ⟪u, y⟫_ℝ • u + y_perp := by simp [y_perp]
    have hP_orth_diff : ⟪u, P (z2 - (2 : ℝ) • v2)⟫_ℝ = 0 :=
      hP_orth _ (by rw [inner_sub_right, real_inner_smul_right, hz2_u, hv2_u]; ring)
    have h_perp : ⟪rz, y_perp⟫_ℝ = ⟪P (z2 - (2 : ℝ) • v2), y_perp⟫_ℝ := by
      have h1 := hW_way1 y_perp hy_orth
      have h2 := hW_way2 y_perp hy_orth
      conv_rhs => rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left]
      rw [inner_sub_left] at h2
      linarith
    rw [hy_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm u rz, hrz_u, real_inner_comm u (P _), hP_orth_diff, h_perp]
  -- Compute W u z z z in two ways
  have hWuzzz_1 : W u z z z = 3 * ⟪rz, z2⟫_ℝ - (3 * M / 2 : ℝ) * ‖z‖ ^ 4 := by
    rw [hW_def, derivAction3]
    have h1 : ⟪C (B u z) z, z⟫_ℝ = ⟪C z z, B u z⟫_ℝ := by
      rw [hT_sym12, hT_sym23, hT_sym12]
    have h2 : ⟪C z (B u z), z⟫_ℝ = ⟪C z z, B u z⟫_ℝ := by rw [hT_sym23]
    have h3 : ⟪C z z, B u z⟫_ℝ = ⟪rz, z2⟫_ℝ - (M / 2 : ℝ) * ‖z‖ ^ 4 := by
      have hCzz : C z z = rz + ((M / 2 : ℝ) * ‖z‖ ^ 2) • u := by simp [rz]
      rw [hCzz, hBuz_eq, inner_add_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_right, real_inner_comm u rz, hrz_u, hz2_u,
          real_inner_self_eq_norm_sq, hu]
      ring
    linarith
  have hWuzzz_2 : W u z z z = ⟪v2, rz⟫_ℝ := by
    rw [hW_sym12, hW_def, derivAction3]
    have h1 : ⟪C v2 z, z⟫_ℝ = ⟪v2, rz⟫_ℝ := by
      have hCzz : C z z = rz + ((M / 2 : ℝ) * ‖z‖ ^ 2) • u := by simp [rz]
      rw [hT_sym12, hT_sym23, hCzz, inner_add_left, real_inner_smul_left,
          hv2_u, mul_zero, add_zero, real_inner_comm]
    have h2 : ⟪C u (B z z), z⟫_ℝ = 0 := by
      rw [hC.2.2.2 u (B z z) z, hCuz, real_inner_smul_right, real_inner_comm, hB_self_zero, mul_zero]
    have h3 : ⟪C u z, B z z⟫_ℝ = 0 := by
      rw [hCuz, real_inner_smul_left, hB_self_zero, mul_zero]
    rw [show B z u = v2 from rfl, h1, h2, h3]
    ring
  -- Evaluate hCurv u z u u z
  have hcurv_eq := hCurv u z u u z
  have hcurv_rhs : (1 / 4 : ℝ) * derivAction3 (opBracket (C u) (C z)) (fun p q r => ⟪C p q, r⟫_ℝ) u u z +
      derivAction3 (curvatureR u z) (fun p q r => ⟪C p q, r⟫_ℝ) u u z = 0 := by
    rw [p15_fourth_order_eigenpair C hC hu hCuu huz hCuz]
    ring
  have hcurv_lhs : derivAction4 (B u) W z u u z - derivAction4 (B z) W u u u z =
      -2 * ⟪P v2, z2⟫_ℝ + 2 * ⟪P v2, v2⟫_ℝ := by
    have hterm1 : derivAction4 (B u) W z u u z =
        2 * W z2 u u z + 2 * W u z z z := by
      simp only [derivAction4, show B u u = z from rfl]
      have hBuz_W : W (B u z) u u z = W z2 u u z := by
        have hWuuuz : W u u u z = 0 := by rw [hW_sym14]; exact hWuuu z
        rw [hBuz_eq, sub_eq_add_neg, hW_add1, ← neg_smul, hW_smul1, hWuuuz, mul_zero, add_zero]
      have hsym_a : W z z u z = W u z z z := by rw [hW_sym13]
      have hsym_b : W z u z z = W u z z z := by rw [hW_sym12]
      have hsym_c : W z u u (B u z) = W (B u z) u u z := by rw [hW_sym14]
      rw [hsym_a, hsym_b, hsym_c, hBuz_W]
      ring
    have hterm2 : derivAction4 (B z) W u u u z = 3 * W v2 u u z := by
      simp only [derivAction4, show B z u = v2 from rfl]
      have h1 : W u v2 u z = W v2 u u z := by rw [hW_sym12]
      have h2 : W u u v2 z = W v2 u u z := by rw [hW_sym13]
      have h3 : W u u u (B z z) = 0 := by rw [hW_sym14]; exact hWuuu _
      rw [h1, h2, h3]
      ring
    rw [hterm1, hterm2, hW_way1 z2 hz2_u, hW_way1 v2 hv2_u, hWuzzz_2, hrz_eq,
        map_sub, map_smul, inner_sub_right, real_inner_smul_right,
        ← hP_sym v2 z2, real_inner_comm (P v2) v2]
    ring
  have hp12_eq : ⟪P v2, z2⟫_ℝ = ⟪P v2, v2⟫_ℝ := by linarith
  -- Apply discriminant inequality at y = z2 - 2 • v2
  set y0 : H := z2 - (2 : ℝ) • v2
  have hy0_u : ⟪u, y0⟫_ℝ = 0 := by
    simp [y0, inner_sub_right, real_inner_smul_right, hz2_u, hv2_u]
  have hdisc := (hEM2 z huz hCuz).2 y0 hy0_u
  change ⟪rz, y0⟫_ℝ ^ 2 ≤ (M / 2 : ℝ) * ‖z‖ ^ 4 * ⟪P y0, y0⟫_ℝ at hdisc
  rw [hrz_eq] at hdisc
  have hPy0_le : ⟪P y0, y0⟫_ℝ ≤ (M / 2 : ℝ) * ‖z‖ ^ 4 := by
    by_cases h0 : ⟪P y0, y0⟫_ℝ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ⟪P y0, y0⟫_ℝ := lt_of_le_of_ne (hP_nn y0 hy0_u) (Ne.symm h0)
      nlinarith
  have hPy0_exp : ⟪P y0, y0⟫_ℝ = ⟪P z2, z2⟫_ℝ := by
    simp only [y0, map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    have hsym1 : ⟪P z2, v2⟫_ℝ = ⟪P v2, z2⟫_ℝ := by rw [hP_sym, real_inner_comm]
    rw [hsym1, hp12_eq]
    ring
  have hbal : (3 * M / 2 : ℝ) * ‖z‖ ^ 4 = 3 * ⟪P z2, z2⟫_ℝ - 5 * ⟪P v2, v2⟫_ℝ := by
    have h1 : 3 * ⟪rz, z2⟫_ℝ - ⟪v2, rz⟫_ℝ = (3 * M / 2 : ℝ) * ‖z‖ ^ 4 := by linarith
    rw [hrz_eq, map_sub, map_smul, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right] at h1
    have hsym1 : ⟪v2, P z2⟫_ℝ = ⟪P v2, z2⟫_ℝ := by rw [← hP_sym]
    have hsym2 : ⟪v2, P v2⟫_ℝ = ⟪P v2, v2⟫_ℝ := by rw [real_inner_comm]
    rw [hsym1, hsym2, hp12_eq] at h1
    linarith
  have hPv2_zero : ⟪P v2, v2⟫_ℝ = 0 := by
    have hnn := hP_nn v2 hv2_u
    linarith
  -- Conclude W y u u z = 0 for all y : H
  have hWy_zero : ∀ y : H, W y u u z = 0 := by
    intro y
    set y_perp := y - ⟪u, y⟫_ℝ • u
    have hy_orth : ⟪u, y_perp⟫_ℝ = 0 := by
      simp [y_perp, inner_sub_right, real_inner_smul_right, hu]
    have hy_eq : y = ⟪u, y⟫_ℝ • u + y_perp := by simp [y_perp]
    rw [hy_eq, hW_add1, hW_smul1, hW_sym14 u u u z, hWuuu z, mul_zero, zero_add,
        hW_way1 y_perp hy_orth]
    have hcs := psd_orth_cauchy_schwarz P hP_sym hP_nn hv2_u hy_orth
    rw [hPv2_zero, zero_mul] at hcs
    have h0 : ⟪P v2, y_perp⟫_ℝ = 0 := by nlinarith [sq_nonneg ⟪P v2, y_perp⟫_ℝ]
    rw [h0, mul_zero]
  exact ⟨hCuu, hP_nn, hWuuu, hEM2, huz, hCuz, hWy_zero⟩

private theorem withLp2_ext {Vpos Vneg : Type u} {u v : WithLp 2 (Vpos × Vneg)}
    (h1 : u.ofLp.1 = v.ofLp.1) (h2 : u.ofLp.2 = v.ofLp.2) : u = v :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Helper: polarization of `⟪C (a, w) (a, w), (a, w)⟫ = 3 ⟪A a w, w⟫` into block identities. -/
private theorem euclidean_slice_blocks
    {Vpos Vneg : Type u}
    [NormedAddCommGroup Vpos] [InnerProductSpace ℝ Vpos] [CompleteSpace Vpos]
    [NormedAddCommGroup Vneg] [InnerProductSpace ℝ Vneg] [CompleteSpace Vneg]
    (A : Vpos → Vneg →L[ℝ] Vneg)
    (hA_smul : ∀ (c : ℝ) (a : Vpos), A (c • a) = c • A a)
    (hA_sa : ∀ a : Vpos, (A a)† = A a)
    (C : WithLp 2 (Vpos × Vneg) → WithLp 2 (Vpos × Vneg) →L[ℝ] WithLp 2 (Vpos × Vneg))
    (hC : IsSymmetricCubicFamily C)
    (hC_form : ∀ (a : Vpos) (w : Vneg),
      ⟪C (WithLp.toLp 2 (a, w)) (WithLp.toLp 2 (a, w)), WithLp.toLp 2 (a, w)⟫_ℝ =
        3 * ⟪A a w, w⟫_ℝ) :
    let H := WithLp 2 (Vpos × Vneg)
    let inPos : Vpos → H := fun a => WithLp.toLp 2 (a, (0 : Vneg))
    let inNeg : Vneg → H := fun w => WithLp.toLp 2 ((0 : Vpos), w)
    (∀ a b c : Vpos, ⟪C (inPos a) (inPos b), inPos c⟫_ℝ = 0) ∧
    (∀ a b : Vpos, ∀ w : Vneg, ⟪C (inPos a) (inPos b), inNeg w⟫_ℝ = 0) ∧
    (∀ w₁ w₂ w₃ : Vneg, ⟪C (inNeg w₁) (inNeg w₂), inNeg w₃⟫_ℝ = 0) ∧
    (∀ (a : Vpos) (w₁ w₂ : Vneg), ⟪C (inPos a) (inNeg w₁), inNeg w₂⟫_ℝ = ⟪A a w₁, w₂⟫_ℝ) ∧
    (∀ a b : Vpos, C (inPos a) (inPos b) = 0) ∧
    (∀ (a : Vpos) (w : Vneg), C (inPos a) (inNeg w) = inNeg (A a w)) ∧
    (∀ w₁ w₂ : Vneg, (C (inNeg w₁) (inNeg w₂)).ofLp.2 = 0) := by
  intro H inPos inNeg
  have hPair : ∀ (a : Vpos) (w : Vneg), WithLp.toLp 2 (a, w) = inPos a + inNeg w := fun a w =>
    withLp2_ext (add_zero a).symm (zero_add w).symm
  have hDecomp : ∀ v : H, v = inPos v.ofLp.1 + inNeg v.ofLp.2 := fun v =>
    withLp2_ext (add_zero v.ofLp.1).symm (zero_add v.ofLp.2).symm
  have hinPos_add : ∀ a b, inPos (a + b) = inPos a + inPos b := fun _ _ =>
    withLp2_ext rfl (add_zero (0 : Vneg)).symm
  have hinPos_smul : ∀ (r : ℝ) a, inPos (r • a) = r • inPos a := fun r _ =>
    withLp2_ext rfl (smul_zero r).symm
  have hinNeg_add : ∀ w z, inNeg (w + z) = inNeg w + inNeg z := fun _ _ =>
    withLp2_ext (add_zero (0 : Vpos)).symm rfl
  have hinNeg_smul : ∀ (r : ℝ) w, inNeg (r • w) = r • inNeg w := fun r _ =>
    withLp2_ext (smul_zero r).symm rfl
  have hInner_gen : ∀ u v : H, ⟪u, v⟫_ℝ = ⟪u.ofLp.1, v.ofLp.1⟫_ℝ + ⟪u.ofLp.2, v.ofLp.2⟫_ℝ :=
    fun _ _ => rfl
  have hInner_nn : ∀ w z, ⟪inNeg w, inNeg z⟫_ℝ = ⟪w, z⟫_ℝ := fun w z => by
    rw [hInner_gen]; simp [inNeg]
  have hInner_np : ∀ w a, ⟪inNeg w, inPos a⟫_ℝ = 0 := fun w a => by
    rw [hInner_gen]; simp [inPos, inNeg]
  have hA_sym : ∀ a w z, ⟪A a w, z⟫_ℝ = ⟪w, A a z⟫_ℝ := fun a w z => by
    rw [← ContinuousLinearMap.adjoint_inner_right (A a) w z, hA_sa a]
  have hC_sym : ∀ u v : H, C u v = C v u := fun u v =>
    ext_inner_right ℝ fun z => hC.2.2.1 u v z
  have hT_sym23 : ∀ u v z : H, ⟪C u v, z⟫_ℝ = ⟪C u z, v⟫_ℝ := fun u v z => by
    rw [hC.2.2.2 u v z, real_inner_comm]
  have hC_blocks : ∀ (a : Vpos) (w : Vneg),
      ⟪C (inPos a) (inPos a), inPos a⟫_ℝ = 0 ∧
      ⟪C (inPos a) (inPos a), inNeg w⟫_ℝ = 0 ∧
      ⟪C (inPos a) (inNeg w), inNeg w⟫_ℝ = ⟪A a w, w⟫_ℝ ∧
      ⟪C (inNeg w) (inNeg w), inNeg w⟫_ℝ = 0 := by
    intro a w
    have hpoly : ∀ t : ℝ,
        t ^ 3 * ⟪C (inPos a) (inPos a), inPos a⟫_ℝ +
        3 * t ^ 2 * ⟪C (inPos a) (inPos a), inNeg w⟫_ℝ +
        3 * t * ⟪C (inPos a) (inNeg w), inNeg w⟫_ℝ +
        ⟪C (inNeg w) (inNeg w), inNeg w⟫_ℝ = 3 * t * ⟪A a w, w⟫_ℝ := by
      intro t
      have h1 := hC_form (t • a) w
      rw [hPair, hinPos_smul, hA_smul, smul_apply, real_inner_smul_left] at h1
      have hCadd : C (t • inPos a + inNeg w) = t • C (inPos a) + C (inNeg w) := by
        rw [hC.1, hC.2.1]
      rw [hCadd] at h1
      simp only [add_apply, smul_apply,
        map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right] at h1
      have e1 : ⟪C (inPos a) (inNeg w), inPos a⟫_ℝ = ⟪C (inPos a) (inPos a), inNeg w⟫_ℝ := by
        rw [hT_sym23]
      have e2 : ⟪C (inNeg w) (inPos a), inPos a⟫_ℝ = ⟪C (inPos a) (inPos a), inNeg w⟫_ℝ := by
        rw [hC_sym, e1]
      have e3 : ⟪C (inNeg w) (inPos a), inNeg w⟫_ℝ = ⟪C (inPos a) (inNeg w), inNeg w⟫_ℝ := by
        rw [hC_sym]
      have e4 : ⟪C (inNeg w) (inNeg w), inPos a⟫_ℝ = ⟪C (inPos a) (inNeg w), inNeg w⟫_ℝ := by
        rw [hT_sym23, e3]
      rw [e1, e2, e3, e4] at h1
      linarith
    have p0 := hpoly 0
    have p1 := hpoly 1
    have pm1 := hpoly (-1)
    have p2 := hpoly 2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hC_ppp : ∀ a b c : Vpos, ⟪C (inPos a) (inPos b), inPos c⟫_ℝ = 0 := by
    have hdiag : ∀ a : Vpos, ⟪C (inPos a) (inPos a), inPos a⟫_ℝ = 0 := fun a => (hC_blocks a 0).1
    intro a b c
    have h3 : ∀ x y : Vpos, ⟪C (inPos x) (inPos x), inPos y⟫_ℝ = 0 := by
      intro x y
      have hp1 := hdiag (x + y)
      have hm1 := hdiag (x - y)
      rw [hinPos_add] at hp1
      rw [show inPos (x - y) = inPos x + (-1 : ℝ) • inPos y by
        rw [← hinPos_smul, ← hinPos_add, neg_one_smul, sub_eq_add_neg]] at hm1
      have hexp : ∀ r : ℝ, ⟪C (inPos x + r • inPos y) (inPos x + r • inPos y), inPos x + r • inPos y⟫_ℝ =
          3 * r * ⟪C (inPos x) (inPos x), inPos y⟫_ℝ + 3 * r ^ 2 * ⟪C (inPos x) (inPos y), inPos y⟫_ℝ := by
        intro r
        rw [hC.1, hC.2.1]
        simp only [add_apply, smul_apply,
          map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, hdiag x, hdiag y]
        have e1 : ⟪C (inPos x) (inPos y), inPos x⟫_ℝ = ⟪C (inPos x) (inPos x), inPos y⟫_ℝ := by rw [hT_sym23]
        have e2 : ⟪C (inPos y) (inPos x), inPos x⟫_ℝ = ⟪C (inPos x) (inPos x), inPos y⟫_ℝ := by rw [hC_sym, e1]
        have e3 : ⟪C (inPos y) (inPos x), inPos y⟫_ℝ = ⟪C (inPos x) (inPos y), inPos y⟫_ℝ := by rw [hC_sym]
        have e4 : ⟪C (inPos y) (inPos y), inPos x⟫_ℝ = ⟪C (inPos x) (inPos y), inPos y⟫_ℝ := by rw [hT_sym23, e3]
        rw [e1, e2, e3, e4]; ring
      have h1 := hexp 1; simp only [one_smul] at h1
      have h2 := hexp (-1)
      have h3' := hexp 2
      have hd2 := hdiag (x + (2 : ℝ) • y)
      rw [hinPos_add, hinPos_smul] at hd2
      linarith
    have hsum := h3 (a + b) c
    rw [hinPos_add, hC.1, add_apply, map_add, map_add,
        inner_add_left, inner_add_left, inner_add_left, h3 a c, h3 b c,
        hC_sym (inPos b) (inPos a)] at hsum
    linarith
  have hC_ppn : ∀ a b : Vpos, ∀ w : Vneg, ⟪C (inPos a) (inPos b), inNeg w⟫_ℝ = 0 := by
    intro a b w
    have h1 := (hC_blocks (a + b) w).2.1
    rw [hinPos_add, hC.1, add_apply, map_add, map_add,
        inner_add_left, inner_add_left, inner_add_left,
        (hC_blocks a w).2.1, (hC_blocks b w).2.1, hC_sym (inPos b) (inPos a)] at h1
    linarith
  have hC_nnn : ∀ w₁ w₂ w₃ : Vneg, ⟪C (inNeg w₁) (inNeg w₂), inNeg w₃⟫_ℝ = 0 := by
    have hdiag : ∀ w : Vneg, ⟪C (inNeg w) (inNeg w), inNeg w⟫_ℝ = 0 := fun w => (hC_blocks 0 w).2.2.2
    intro w₁ w₂ w₃
    have h3 : ∀ x y : Vneg, ⟪C (inNeg x) (inNeg x), inNeg y⟫_ℝ = 0 := by
      intro x y
      have hexp : ∀ r : ℝ, ⟪C (inNeg x + r • inNeg y) (inNeg x + r • inNeg y), inNeg x + r • inNeg y⟫_ℝ =
          3 * r * ⟪C (inNeg x) (inNeg x), inNeg y⟫_ℝ + 3 * r ^ 2 * ⟪C (inNeg x) (inNeg y), inNeg y⟫_ℝ := by
        intro r
        rw [hC.1, hC.2.1]
        simp only [add_apply, smul_apply,
          map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, hdiag x, hdiag y]
        have e1 : ⟪C (inNeg x) (inNeg y), inNeg x⟫_ℝ = ⟪C (inNeg x) (inNeg x), inNeg y⟫_ℝ := by rw [hT_sym23]
        have e2 : ⟪C (inNeg y) (inNeg x), inNeg x⟫_ℝ = ⟪C (inNeg x) (inNeg x), inNeg y⟫_ℝ := by rw [hC_sym, e1]
        have e3 : ⟪C (inNeg y) (inNeg x), inNeg y⟫_ℝ = ⟪C (inNeg x) (inNeg y), inNeg y⟫_ℝ := by rw [hC_sym]
        have e4 : ⟪C (inNeg y) (inNeg y), inNeg x⟫_ℝ = ⟪C (inNeg x) (inNeg y), inNeg y⟫_ℝ := by rw [hT_sym23, e3]
        rw [e1, e2, e3, e4]; ring
      have hd1 := hdiag (x + y); rw [hinNeg_add] at hd1
      have hdm1 := hdiag (x + (-1 : ℝ) • y); rw [hinNeg_add, hinNeg_smul] at hdm1
      have hd2 := hdiag (x + (2 : ℝ) • y); rw [hinNeg_add, hinNeg_smul] at hd2
      have h1 := hexp 1; simp only [one_smul] at h1
      have h2 := hexp (-1)
      have h3' := hexp 2
      linarith
    have hsum := h3 (w₁ + w₂) w₃
    rw [hinNeg_add, hC.1, add_apply, map_add, map_add,
        inner_add_left, inner_add_left, inner_add_left, h3 w₁ w₃, h3 w₂ w₃,
        hC_sym (inNeg w₂) (inNeg w₁)] at hsum
    linarith
  have hC_pnn : ∀ (a : Vpos) (w₁ w₂ : Vneg), ⟪C (inPos a) (inNeg w₁), inNeg w₂⟫_ℝ = ⟪A a w₁, w₂⟫_ℝ := by
    intro a w₁ w₂
    have h1 := (hC_blocks a (w₁ + w₂)).2.2.1
    rw [hinNeg_add, map_add, inner_add_left, inner_add_right, inner_add_right,
        map_add, inner_add_left, inner_add_right, inner_add_right,
        (hC_blocks a w₁).2.2.1, (hC_blocks a w₂).2.2.1,
        hT_sym23 (inPos a) (inNeg w₂) (inNeg w₁), hA_sym a w₂ w₁] at h1
    have hcomm : ⟪w₂, A a w₁⟫_ℝ = ⟪A a w₁, w₂⟫_ℝ := real_inner_comm (A a w₁) w₂
    rw [hcomm] at h1
    linarith
  have hC_pp_zero : ∀ a b : Vpos, C (inPos a) (inPos b) = 0 := by
    intro a b
    apply ext_inner_right ℝ
    intro v
    rw [hDecomp v, inner_add_right, hC_ppp, hC_ppn, add_zero, inner_zero_left]
  have hC_pn_eq : ∀ (a : Vpos) (w : Vneg), C (inPos a) (inNeg w) = inNeg (A a w) := by
    intro a w
    apply ext_inner_right ℝ
    intro v
    rw [hDecomp v, inner_add_right, inner_add_right, hInner_np, hInner_nn,
        hT_sym23 (inPos a) (inNeg w) (inPos v.ofLp.1), hC_ppn, hC_pnn]
  have hC_nn_neg : ∀ w₁ w₂ : Vneg, (C (inNeg w₁) (inNeg w₂)).ofLp.2 = 0 := by
    intro w₁ w₂
    apply ext_inner_right ℝ
    intro z
    have h1 : ⟪(C (inNeg w₁) (inNeg w₂)).ofLp.2, z⟫_ℝ = ⟪C (inNeg w₁) (inNeg w₂), inNeg z⟫_ℝ := by
      symm; rw [hInner_gen]; simp [inNeg]
    rw [h1, hC_nnn, inner_zero_left]
  exact ⟨hC_ppp, hC_ppn, hC_nnn, hC_pnn, hC_pp_zero, hC_pn_eq, hC_nn_neg⟩

/-- Helper: evaluates `W y u u u_perp` and `W y u u_perp u_perp` in terms of `Xf y.ofLp.2`. -/
private theorem euclidean_slice_W_evals
    {Vpos Vneg : Type u}
    [NormedAddCommGroup Vpos] [InnerProductSpace ℝ Vpos]
    [NormedAddCommGroup Vneg] [InnerProductSpace ℝ Vneg]
    (W : WithLp 2 (Vpos × Vneg) → WithLp 2 (Vpos × Vneg) →
      WithLp 2 (Vpos × Vneg) → WithLp 2 (Vpos × Vneg) → ℝ)
    (hW_sym12 : ∀ v a b c, W v a b c = W a v b c)
    (hW_sym23 : ∀ v a b c, W v a b c = W v b a c)
    (hW_sym34 : ∀ v a b c, W v a b c = W v a c b)
    (hW_sym13 : ∀ v a b c, W v a b c = W b a v c)
    (hW_sym14 : ∀ v a b c, W v a b c = W c a b v)
    (hW_add1 : ∀ v₁ v₂ a b c, W (v₁ + v₂) a b c = W v₁ a b c + W v₂ a b c)
    (hW_smul1 : ∀ (r : ℝ) v a b c, W (r • v) a b c = r * W v a b c)
    (e : Vpos) (x : Vneg) (Xf : Vneg → ℝ)
    (hW_pppp : ∀ a b c d : Vpos,
      W (WithLp.toLp 2 (a, (0 : Vneg))) (WithLp.toLp 2 (b, 0))
        (WithLp.toLp 2 (c, 0)) (WithLp.toLp 2 (d, 0)) = 0)
    (hW_pppn : ∀ (a b c : Vpos) (w : Vneg),
      W (WithLp.toLp 2 (a, (0 : Vneg))) (WithLp.toLp 2 (b, 0))
        (WithLp.toLp 2 (c, 0)) (WithLp.toLp 2 ((0 : Vpos), w)) = 0)
    (hW_pnnn : ∀ (a : Vpos) (w₁ w₂ w₃ : Vneg),
      W (WithLp.toLp 2 (a, (0 : Vneg))) (WithLp.toLp 2 ((0 : Vpos), w₁))
        (WithLp.toLp 2 ((0 : Vpos), w₂)) (WithLp.toLp 2 ((0 : Vpos), w₃)) = 0)
    (hW_aexx : ∀ a : Vpos,
      W (WithLp.toLp 2 (a, (0 : Vneg))) (WithLp.toLp 2 (e, 0))
        (WithLp.toLp 2 ((0 : Vpos), x)) (WithLp.toLp 2 ((0 : Vpos), x)) = 0)
    (hW_eexy : ∀ y : Vneg,
      W (WithLp.toLp 2 (e, (0 : Vneg))) (WithLp.toLp 2 (e, 0))
        (WithLp.toLp 2 ((0 : Vpos), x)) (WithLp.toLp 2 ((0 : Vpos), y)) = Xf y)
    (hWuuu : ∀ y : WithLp 2 (Vpos × Vneg),
      W y ((1 / Real.sqrt 3 : ℝ) • WithLp.toLp 2 (e, (0 : Vneg)) +
           (Real.sqrt 2 / Real.sqrt 3 : ℝ) • WithLp.toLp 2 ((0 : Vpos), x))
          ((1 / Real.sqrt 3 : ℝ) • WithLp.toLp 2 (e, (0 : Vneg)) +
           (Real.sqrt 2 / Real.sqrt 3 : ℝ) • WithLp.toLp 2 ((0 : Vpos), x))
          ((1 / Real.sqrt 3 : ℝ) • WithLp.toLp 2 (e, (0 : Vneg)) +
           (Real.sqrt 2 / Real.sqrt 3 : ℝ) • WithLp.toLp 2 ((0 : Vpos), x)) = 0) :
    let H := WithLp 2 (Vpos × Vneg)
    let inPos : Vpos → H := fun a => WithLp.toLp 2 (a, (0 : Vneg))
    let inNeg : Vneg → H := fun w => WithLp.toLp 2 ((0 : Vpos), w)
    let s3 : ℝ := Real.sqrt 3
    let s2 : ℝ := Real.sqrt 2
    let c₁ : ℝ := 1 / s3
    let c₂ : ℝ := s2 / s3
    let u : H := c₁ • inPos e + c₂ • inNeg x
    let u_perp : H := c₂ • inPos e - c₁ • inNeg x
    (∀ y : H, W y u u u_perp = (2 / s3) * Xf y.ofLp.2) ∧
    (∀ y : H, W y u u_perp u_perp = -(1 / (s2 * s3)) * Xf y.ofLp.2) := by
  intro H inPos inNeg s3 s2 c₁ c₂ u u_perp
  have hDecomp : ∀ v : H, v = inPos v.ofLp.1 + inNeg v.ofLp.2 := fun v =>
    withLp2_ext (add_zero v.ofLp.1).symm (zero_add v.ofLp.2).symm
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc1_sq : c₁ ^ 2 = 1 / 3 := by dsimp [c₁]; rw [div_pow, one_pow, hs3_sq]
  have hc2_sq : c₂ ^ 2 = 2 / 3 := by dsimp [c₂]; rw [div_pow, hs2_sq, hs3_sq]
  have hW_add2 : ∀ v p₁ p₂ q' r, W v (p₁ + p₂) q' r = W v p₁ q' r + W v p₂ q' r := fun v p₁ p₂ q' r => by
    rw [hW_sym12, hW_add1, hW_sym12 p₁ v, hW_sym12 p₂ v]
  have hW_smul2 : ∀ (t : ℝ) v p q' r, W v (t • p) q' r = t * W v p q' r := fun t v p q' r => by
    rw [hW_sym12, hW_smul1, hW_sym12]
  have hW_add3 : ∀ v p q₁ q₂ r, W v p (q₁ + q₂) r = W v p q₁ r + W v p q₂ r := fun v p q₁ q₂ r => by
    rw [hW_sym13, hW_add1, hW_sym13 q₁ p v, hW_sym13 q₂ p v]
  have hW_smul3 : ∀ (t : ℝ) v p q' r, W v p (t • q') r = t * W v p q' r := fun t v p q' r => by
    rw [hW_sym13, hW_smul1, hW_sym13]
  have hW_add4 : ∀ v p q' r₁ r₂, W v p q' (r₁ + r₂) = W v p q' r₁ + W v p q' r₂ := fun v p q' r₁ r₂ => by
    rw [hW_sym14, hW_add1, hW_sym14 r₁ p q' v, hW_sym14 r₂ p q' v]
  have hW_smul4 : ∀ (t : ℝ) v p q' r, W v p q' (t • r) = t * W v p q' r := fun t v p q' r => by
    rw [hW_sym14, hW_smul1, hW_sym14]
  have hW_xxxy : ∀ y : Vneg, W (inNeg y) (inNeg x) (inNeg x) (inNeg x) = -(3 / 2 : ℝ) * Xf y := by
    intro y
    have h0 := hWuuu (inNeg y)
    change W (inNeg y) u u u = 0 at h0
    simp only [u, hW_add2, hW_smul2, hW_add3, hW_smul3, hW_add4, hW_smul4] at h0
    have h_eee : W (inNeg y) (inPos e) (inPos e) (inPos e) = 0 := by rw [hW_sym14]; exact hW_pppn e e e y
    have h_eex : W (inNeg y) (inPos e) (inPos e) (inNeg x) = Xf y := by rw [hW_sym14, hW_sym13]; exact hW_eexy y
    have h_exe : W (inNeg y) (inPos e) (inNeg x) (inPos e) = Xf y := by rw [hW_sym34, h_eex]
    have h_xee : W (inNeg y) (inNeg x) (inPos e) (inPos e) = Xf y := by rw [hW_sym23, h_exe]
    have h_exx : W (inNeg y) (inPos e) (inNeg x) (inNeg x) = 0 := by rw [hW_sym12]; exact hW_pnnn e y x x
    have h_xex : W (inNeg y) (inNeg x) (inPos e) (inNeg x) = 0 := by rw [hW_sym23, h_exx]
    have h_xxe : W (inNeg y) (inNeg x) (inNeg x) (inPos e) = 0 := by rw [hW_sym34, h_xex]
    rw [h_eee, h_eex, h_exe, h_xee, h_exx, h_xex, h_xxe] at h0
    have hc2_pos : 0 < c₂ := by positivity
    have hdiv : c₂ * (3 * c₁ ^ 2 * Xf y + c₂ ^ 2 * W (inNeg y) (inNeg x) (inNeg x) (inNeg x)) = 0 := by
      linarith
    have hlin := (mul_eq_zero.mp hdiv).resolve_left (ne_of_gt hc2_pos)
    rw [hc1_sq, hc2_sq] at hlin
    linarith
  have hW_yuup : ∀ y : H, W y u u u_perp = (2 / s3) * Xf y.ofLp.2 := by
    intro y
    conv_lhs => rw [hDecomp y]
    rw [hW_add1]
    have hpos_part : W (inPos y.ofLp.1) u u u_perp = 0 := by
      simp only [u, u_perp, sub_eq_add_neg, ← neg_smul, hW_add2, hW_smul2, hW_add3, hW_smul3,
        hW_add4, hW_smul4]
      have h1 : W (inPos y.ofLp.1) (inPos e) (inNeg x) (inPos e) = 0 := by rw [hW_sym34]; exact hW_pppn _ _ _ _
      have h2 : W (inPos y.ofLp.1) (inNeg x) (inPos e) (inPos e) = 0 := by rw [hW_sym23, h1]
      have h3 : W (inPos y.ofLp.1) (inNeg x) (inPos e) (inNeg x) = 0 := by rw [hW_sym23]; exact hW_aexx _
      have h4 : W (inPos y.ofLp.1) (inNeg x) (inNeg x) (inPos e) = 0 := by rw [hW_sym34, h3]
      rw [hW_pppp, hW_pppn, hW_pnnn, hW_aexx, h1, h2, h3, h4]; ring
    rw [hpos_part, zero_add]
    set yn := y.ofLp.2
    simp only [u, u_perp, sub_eq_add_neg, ← neg_smul, hW_add2, hW_smul2, hW_add3, hW_smul3,
      hW_add4, hW_smul4]
    have h_eee : W (inNeg yn) (inPos e) (inPos e) (inPos e) = 0 := by rw [hW_sym14]; exact hW_pppn e e e yn
    have h_eex : W (inNeg yn) (inPos e) (inPos e) (inNeg x) = Xf yn := by rw [hW_sym14, hW_sym13]; exact hW_eexy yn
    have h_exe : W (inNeg yn) (inPos e) (inNeg x) (inPos e) = Xf yn := by rw [hW_sym34, h_eex]
    have h_xee : W (inNeg yn) (inNeg x) (inPos e) (inPos e) = Xf yn := by rw [hW_sym23, h_exe]
    have h_exx : W (inNeg yn) (inPos e) (inNeg x) (inNeg x) = 0 := by rw [hW_sym12]; exact hW_pnnn e yn x x
    have h_xex : W (inNeg yn) (inNeg x) (inPos e) (inNeg x) = 0 := by rw [hW_sym23, h_exx]
    have h_xxe : W (inNeg yn) (inNeg x) (inNeg x) (inPos e) = 0 := by rw [hW_sym34, h_xex]
    rw [h_eee, h_eex, h_exe, h_xee, h_exx, h_xex, h_xxe, hW_xxxy]
    have hrhs_eq : c₁ * ((7 / 2 : ℝ) * c₂ ^ 2 - c₁ ^ 2) * Xf yn = (2 / s3) * Xf yn := by
      rw [hc2_sq, hc1_sq]; dsimp [c₁]; ring
    rw [← hrhs_eq]
    ring
  have hW_yupp : ∀ y : H, W y u u_perp u_perp = -(1 / (s2 * s3)) * Xf y.ofLp.2 := by
    intro y
    conv_lhs => rw [hDecomp y]
    rw [hW_add1]
    have hpos_part : W (inPos y.ofLp.1) u u_perp u_perp = 0 := by
      simp only [u, u_perp, sub_eq_add_neg, ← neg_smul, hW_add2, hW_smul2, hW_add3, hW_smul3,
        hW_add4, hW_smul4]
      have h1 : W (inPos y.ofLp.1) (inPos e) (inNeg x) (inPos e) = 0 := by rw [hW_sym34]; exact hW_pppn _ _ _ _
      have h2 : W (inPos y.ofLp.1) (inNeg x) (inPos e) (inPos e) = 0 := by rw [hW_sym23, h1]
      have h3 : W (inPos y.ofLp.1) (inNeg x) (inPos e) (inNeg x) = 0 := by rw [hW_sym23]; exact hW_aexx _
      have h4 : W (inPos y.ofLp.1) (inNeg x) (inNeg x) (inPos e) = 0 := by rw [hW_sym34, h3]
      rw [hW_pppp, hW_pppn, hW_pnnn, hW_aexx, h1, h2, h3, h4]; ring
    rw [hpos_part, zero_add]
    set yn := y.ofLp.2
    simp only [u, u_perp, sub_eq_add_neg, ← neg_smul, hW_add2, hW_smul2, hW_add3, hW_smul3,
      hW_add4, hW_smul4]
    have h_eee : W (inNeg yn) (inPos e) (inPos e) (inPos e) = 0 := by rw [hW_sym14]; exact hW_pppn e e e yn
    have h_eex : W (inNeg yn) (inPos e) (inPos e) (inNeg x) = Xf yn := by rw [hW_sym14, hW_sym13]; exact hW_eexy yn
    have h_exe : W (inNeg yn) (inPos e) (inNeg x) (inPos e) = Xf yn := by rw [hW_sym34, h_eex]
    have h_xee : W (inNeg yn) (inNeg x) (inPos e) (inPos e) = Xf yn := by rw [hW_sym23, h_exe]
    have h_exx : W (inNeg yn) (inPos e) (inNeg x) (inNeg x) = 0 := by rw [hW_sym12]; exact hW_pnnn e yn x x
    have h_xex : W (inNeg yn) (inNeg x) (inPos e) (inNeg x) = 0 := by rw [hW_sym23, h_exx]
    have h_xxe : W (inNeg yn) (inNeg x) (inNeg x) (inPos e) = 0 := by rw [hW_sym34, h_xex]
    rw [h_eee, h_eex, h_exe, h_xee, h_exx, h_xex, h_xxe, hW_xxxy]
    have hrhs_eq : c₂ * (c₂ ^ 2 - (7 / 2 : ℝ) * c₁ ^ 2) * Xf yn = -(1 / (s2 * s3)) * Xf yn := by
      rw [hc2_sq, hc1_sq]
      dsimp [c₂]
      have hcoef : s2 / s3 * (2 / 3 - 7 / 2 * (1 / 3)) = -(1 / (s2 * s3)) := by
        field_simp [ne_of_gt hs2_pos, ne_of_gt hs3_pos]
        nlinarith [hs2_sq]
      rw [hcoef]
    rw [← hrhs_eq]
    ring
  exact ⟨hW_yuup, hW_yupp⟩

/-- Helper: Steps 1–2 of `p15_euclidean_slice_kill` — maximizer geometry, eigenvector equations
`A e x = μ • x`, `Lstar x = μ • e`, `C u u_perp = -(M/2) • u_perp`, and the Schur bound. -/
private theorem euclidean_slice_maximizer_and_schur
    {Vpos Vneg : Type u}
    [NormedAddCommGroup Vpos] [InnerProductSpace ℝ Vpos] [CompleteSpace Vpos]
    [NormedAddCommGroup Vneg] [InnerProductSpace ℝ Vneg] [CompleteSpace Vneg]
    (A : Vpos → Vneg →L[ℝ] Vneg)
    (hA_smul : ∀ (c : ℝ) a, A (c • a) = c • A a)
    (hA_sa : ∀ a, (A a)† = A a)
    (C : WithLp 2 (Vpos × Vneg) → WithLp 2 (Vpos × Vneg) →L[ℝ] WithLp 2 (Vpos × Vneg))
    (hC : IsSymmetricCubicFamily C)
    (hC_form : ∀ (a : Vpos) (w : Vneg),
      ⟪C (WithLp.toLp 2 (a, w)) (WithLp.toLp 2 (a, w)), WithLp.toLp 2 (a, w)⟫_ℝ =
        3 * ⟪A a w, w⟫_ℝ)
    (B : WithLp 2 (Vpos × Vneg) → WithLp 2 (Vpos × Vneg) →L[ℝ] WithLp 2 (Vpos × Vneg))
    (hB_skew : ∀ v, (B v)† = -B v)
    (W : WithLp 2 (Vpos × Vneg) → WithLp 2 (Vpos × Vneg) →
         WithLp 2 (Vpos × Vneg) → WithLp 2 (Vpos × Vneg) → ℝ)
    (hW_def : ∀ v a b c, W v a b c = derivAction3 (B v) (fun p q r => ⟪C p q, r⟫_ℝ) a b c)
    (hW_sym12 : ∀ v a b c, W v a b c = W a v b c)
    (hCurv : ∀ v₁ v₂ v₃ a b,
      derivAction4 (B v₁) W v₂ v₃ a b - derivAction4 (B v₂) W v₁ v₃ a b =
        (1 / 4 : ℝ) * derivAction3 (opBracket (C v₁) (C v₂)) (fun p q r => ⟪C p q, r⟫_ℝ) v₃ a b +
        derivAction3 (curvatureR v₁ v₂) (fun p q r => ⟪C p q, r⟫_ℝ) v₃ a b)
    {e : Vpos} {x : Vneg} {μ : ℝ} (hμ : 0 < μ)
    (he : ‖e‖ = 1) (hx : ‖x‖ = 1)
    (hAtt : ⟪A e x, x⟫_ℝ = μ)
    (hBound : ∀ (a : Vpos) (w : Vneg), ‖a‖ = 1 → ‖w‖ = 1 → |⟪A a w, w⟫_ℝ| ≤ μ) :
    let H := WithLp 2 (Vpos × Vneg)
    let inPos : Vpos → H := fun a => WithLp.toLp 2 (a, (0 : Vneg))
    let inNeg : Vneg → H := fun w => WithLp.toLp 2 ((0 : Vpos), w)
    let s3 : ℝ := Real.sqrt 3
    let s2 : ℝ := Real.sqrt 2
    let c₁ : ℝ := 1 / s3
    let c₂ : ℝ := s2 / s3
    let M : ℝ := (2 / s3) * μ
    let u : H := c₁ • inPos e + c₂ • inNeg x
    let u_perp : H := c₂ • inPos e - c₁ • inNeg x
    let Lstar : Vneg → Vpos := fun w => (C (inNeg x) (inNeg w)).ofLp.1
    ‖u‖ = 1 ∧ ‖u_perp‖ = 1 ∧ ⟪u, u_perp⟫_ℝ = 0 ∧
    C u u = M • u ∧ C u u_perp = (-(M / 2 : ℝ)) • u_perp ∧
    (∀ y : H, W y u u u = 0) ∧
    (∀ y : H, W y u u (B u u) = 0) ∧
    A e x = μ • x ∧
    (∀ a : Vpos, ⟪A a x, x⟫_ℝ = μ * ⟪e, a⟫_ℝ) ∧
    (∀ w : Vneg, ⟪x, w⟫_ℝ = 0 → (2 / μ) * ‖Lstar w‖ ^ 2 ≤ μ * ‖w‖ ^ 2 - ⟪A e w, w⟫_ℝ) := by
  intro H inPos inNeg s3 s2 c₁ c₂ M u u_perp Lstar
  have hPair : ∀ (a : Vpos) (w : Vneg), WithLp.toLp 2 (a, w) = inPos a + inNeg w := fun a w =>
    withLp2_ext (add_zero a).symm (zero_add w).symm
  have hDecomp : ∀ v : H, v = inPos v.ofLp.1 + inNeg v.ofLp.2 := fun v =>
    withLp2_ext (add_zero v.ofLp.1).symm (zero_add v.ofLp.2).symm
  have hinPos_smul : ∀ (r : ℝ) a, inPos (r • a) = r • inPos a := fun r _ =>
    withLp2_ext rfl (smul_zero r).symm
  have hinNeg_smul : ∀ (r : ℝ) w, inNeg (r • w) = r • inNeg w := fun r _ =>
    withLp2_ext (smul_zero r).symm rfl
  have hInner_gen : ∀ u v : H, ⟪u, v⟫_ℝ = ⟪u.ofLp.1, v.ofLp.1⟫_ℝ + ⟪u.ofLp.2, v.ofLp.2⟫_ℝ :=
    fun _ _ => rfl
  have hInner_pp : ∀ a b, ⟪inPos a, inPos b⟫_ℝ = ⟪a, b⟫_ℝ := fun a b => by
    rw [hInner_gen]; simp [inPos]
  have hInner_nn : ∀ w z, ⟪inNeg w, inNeg z⟫_ℝ = ⟪w, z⟫_ℝ := fun w z => by
    rw [hInner_gen]; simp [inNeg]
  have hInner_pn : ∀ a w, ⟪inPos a, inNeg w⟫_ℝ = 0 := fun a w => by
    rw [hInner_gen]; simp [inPos, inNeg]
  have hInner_np : ∀ w a, ⟪inNeg w, inPos a⟫_ℝ = 0 := fun w a => by
    rw [hInner_gen]; simp [inPos, inNeg]
  have hC_sym : ∀ u v : H, C u v = C v u := fun u v =>
    ext_inner_right ℝ fun z => hC.2.2.1 u v z
  have hT_sym23 : ∀ u v z : H, ⟪C u v, z⟫_ℝ = ⟪C u z, v⟫_ℝ := fun u v z => by
    rw [hC.2.2.2 u v z, real_inner_comm]
  obtain ⟨_, _, _, hC_pnn, hC_pp_zero, hC_pn_eq, hC_nn_neg⟩ :=
    euclidean_slice_blocks A hA_smul hA_sa C hC hC_form
  change ∀ (a : Vpos) (w₁ w₂ : Vneg), ⟪C (inPos a) (inNeg w₁), inNeg w₂⟫_ℝ = ⟪A a w₁, w₂⟫_ℝ at hC_pnn
  change ∀ a b : Vpos, C (inPos a) (inPos b) = 0 at hC_pp_zero
  change ∀ (a : Vpos) (w : Vneg), C (inPos a) (inNeg w) = inNeg (A a w) at hC_pn_eq
  change ∀ w₁ w₂ : Vneg, (C (inNeg w₁) (inNeg w₂)).ofLp.2 = 0 at hC_nn_neg
  have hLstar_inner : ∀ (w : Vneg) (a : Vpos), ⟪Lstar w, a⟫_ℝ = ⟪A a x, w⟫_ℝ := by
    intro w a
    have h1 : ⟪Lstar w, a⟫_ℝ = ⟪C (inNeg x) (inNeg w), inPos a⟫_ℝ := by
      symm; rw [hInner_gen]; simp [inPos, Lstar]
    rw [h1, hT_sym23, hC_sym (inNeg x) (inPos a), hC_pnn]
  have hC_xw : ∀ w : Vneg, C (inNeg x) (inNeg w) = inPos (Lstar w) := by
    intro w
    rw [hDecomp (C (inNeg x) (inNeg w)), hC_nn_neg x w]
    simp [inNeg, Lstar]
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc1_sq : c₁ ^ 2 = 1 / 3 := by dsimp [c₁]; rw [div_pow, one_pow, hs3_sq]
  have hc2_sq : c₂ ^ 2 = 2 / 3 := by dsimp [c₂]; rw [div_pow, hs2_sq, hs3_sq]
  have hM_pos : 0 < M := by positivity
  have hne_pos : ‖inPos e‖ = 1 := by
    have : ‖inPos e‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hInner_pp, real_inner_self_eq_norm_sq, he]; ring
    nlinarith [norm_nonneg (inPos e)]
  have hnx_neg : ‖inNeg x‖ = 1 := by
    have : ‖inNeg x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hInner_nn, real_inner_self_eq_norm_sq, hx]; ring
    nlinarith [norm_nonneg (inNeg x)]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hInner_pn,
          mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
          hne_pos, hnx_neg, mul_one, mul_one, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity), hc1_sq, hc2_sq]
      ring
    nlinarith [norm_nonneg u]
  have hMax : ⟪C u u, u⟫_ℝ = M := by
    have hu_pair : u = WithLp.toLp 2 (c₁ • e, c₂ • x) := by
      rw [hPair, hinPos_smul, hinNeg_smul]
    rw [hu_pair, hC_form, hA_smul, smul_apply, map_smul,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hAtt]
    have : 3 * (c₁ * (c₂ * (c₂ * μ))) = (3 * c₂ ^ 2) * (c₁ * μ) := by ring
    rw [this, hc2_sq]
    dsimp [c₁, M]; ring
  have hSup : ∀ v : H, ‖v‖ = 1 → ⟪C v v, v⟫_ℝ ≤ M := by
    intro v hv
    set a := v.ofLp.1
    set w := v.ofLp.2
    have hv_eq : v = WithLp.toLp 2 (a, w) := withLp2_ext rfl rfl
    rw [hv_eq, hC_form]
    have hnorm_sq : ‖a‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = ‖a‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hInner_gen, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq]
      rw [hv] at h1; linarith
    have hAbnd : ⟪A a w, w⟫_ℝ ≤ μ * ‖a‖ * ‖w‖ ^ 2 := by
      by_cases ha0 : a = 0
      · have hA0 : A 0 = 0 := by have := hA_smul 0 0; simpa using this
        simp [ha0, hA0]
      by_cases hw0 : w = 0
      · simp [hw0]
      have han : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hau : ‖‖a‖⁻¹ • a‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt han)), inv_mul_cancel₀ (ne_of_gt han)]
      have hwu : ‖‖w‖⁻¹ • w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hwn)), inv_mul_cancel₀ (ne_of_gt hwn)]
      have hb := le_trans (le_abs_self _) (hBound _ _ hau hwu)
      rw [hA_smul, smul_apply, map_smul,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_right] at hb
      have hmul := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ ‖a‖ * ‖w‖ ^ 2)
      have hsimp : (‖a‖ * ‖w‖ ^ 2) * (‖a‖⁻¹ * (‖w‖⁻¹ * (‖w‖⁻¹ * ⟪A a w, w⟫_ℝ))) = ⟪A a w, w⟫_ℝ := by
        field_simp [ne_of_gt han, ne_of_gt hwn]
      linarith
    have hpoly_le : 3 * ‖a‖ * (1 - ‖a‖ ^ 2) ≤ 2 / s3 := by
      have hdiff : 2 / s3 - 3 * ‖a‖ * (1 - ‖a‖ ^ 2) =
          (1 / 3 : ℝ) * (3 * ‖a‖ - s3) ^ 2 * (‖a‖ + 2 / s3) := by
        have hs3ne : s3 ≠ 0 := ne_of_gt hs3_pos
        field_simp [hs3ne]
        nlinarith [hs3_sq]
      have hnn : 0 ≤ (1 / 3 : ℝ) * (3 * ‖a‖ - s3) ^ 2 * (‖a‖ + 2 / s3) := by
        have : 0 ≤ ‖a‖ + 2 / s3 := by positivity
        positivity
      linarith
    have hw_eq : ‖w‖ ^ 2 = 1 - ‖a‖ ^ 2 := by linarith
    rw [hw_eq] at hAbnd
    have h3 : 3 * ⟪A a w, w⟫_ℝ ≤ μ * (3 * ‖a‖ * (1 - ‖a‖ ^ 2)) := by linarith
    have h4 : μ * (3 * ‖a‖ * (1 - ‖a‖ ^ 2)) ≤ μ * (2 / s3) :=
      mul_le_mul_of_nonneg_left hpoly_le (le_of_lt hμ)
    dsimp [M]; linarith
  obtain ⟨hCuu, hP_nn, hWuuu, _, _, _, hW_Buu⟩ :=
    p15_maximizer_spectral_geometry C hC B hB_skew W hW_def hW_sym12 hCurv hu_norm hM_pos hMax hSup
  have hCu_pos : ∀ a : Vpos, C u (inPos a) = c₂ • inNeg (A a x) := by
    intro a
    simp only [u, hC.1, hC.2.1, add_apply, smul_apply,
      hC_pp_zero, smul_zero, zero_add, hC_sym (inNeg x) (inPos a), hC_pn_eq]
  have hCu_neg : ∀ w : Vneg, C u (inNeg w) = c₁ • inNeg (A e w) + c₂ • inPos (Lstar w) := by
    intro w
    simp only [u, hC.1, hC.2.1, add_apply, smul_apply, hC_pn_eq, hC_xw]
  have hCuu_exp : C u u = (2 * c₁ * c₂) • inNeg (A e x) + (c₂ ^ 2) • inPos (Lstar x) := by
    have : C u u = c₁ • C u (inPos e) + c₂ • C u (inNeg x) := by
      simp only [u, map_add, map_smul]
    rw [this, hCu_pos, hCu_neg, smul_add, smul_smul, smul_smul, smul_smul]
    rw [← add_assoc, ← add_smul, ← sq c₂]
    congr 2; ring
  have hAex : A e x = μ • x := by
    apply ext_inner_right ℝ
    intro w
    have h1 := congrArg (fun v : H => ⟪v, inNeg w⟫_ℝ) (hCuu_exp.symm.trans hCuu)
    simp only [u, inner_add_left, real_inner_smul_left, hInner_nn, hInner_pn, mul_zero,
      add_zero, zero_add] at h1
    have hcoeff : M * c₂ = (2 * c₁ * c₂) * μ := by dsimp [c₁, c₂, M]; ring
    have hc_pos : 0 < 2 * c₁ * c₂ := by positivity
    rw [real_inner_smul_left]
    rw [← mul_assoc, hcoeff] at h1
    exact mul_left_cancel₀ (ne_of_gt hc_pos) (by linarith)
  have hLstar_x : Lstar x = μ • e := by
    apply ext_inner_right ℝ
    intro a
    have h1 := congrArg (fun v : H => ⟪v, inPos a⟫_ℝ) (hCuu_exp.symm.trans hCuu)
    simp only [u, inner_add_left, real_inner_smul_left, hInner_pp, hInner_np, mul_zero,
      add_zero, zero_add] at h1
    have hcoeff : M * c₁ = c₂ ^ 2 * μ := by
      rw [hc2_sq]; dsimp [c₁, M]; field_simp [ne_of_gt hs3_pos]; nlinarith [hs3_sq]
    have hc_pos : 0 < c₂ ^ 2 := by positivity
    rw [real_inner_smul_left]
    rw [← mul_assoc, hcoeff] at h1
    exact mul_left_cancel₀ (ne_of_gt hc_pos) (by linarith)
  have hAaxx : ∀ a : Vpos, ⟪A a x, x⟫_ℝ = μ * ⟪e, a⟫_ℝ := by
    intro a
    rw [← hLstar_inner x a, hLstar_x, real_inner_smul_left]
  have hu_perp_norm : ‖u_perp‖ = 1 := by
    have hsq : ‖u_perp‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hInner_pn,
          mul_zero, mul_zero, mul_zero, sub_zero, norm_smul, norm_smul,
          hne_pos, hnx_neg, mul_one, mul_one, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity), hc1_sq, hc2_sq]
      ring
    nlinarith [norm_nonneg u_perp]
  have hu_perp_orth : ⟪u, u_perp⟫_ℝ = 0 := by
    simp only [u, u_perp, inner_add_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hInner_pp, hInner_nn, hInner_pn, hInner_np,
      real_inner_self_eq_norm_sq, he, hx]
    ring
  have hCu_uperp : C u u_perp = (-(M / 2 : ℝ)) • u_perp := by
    have hfst_add : ∀ a b : H, (a + b).ofLp.1 = a.ofLp.1 + b.ofLp.1 := fun _ _ => rfl
    have hfst_sub : ∀ a b : H, (a - b).ofLp.1 = a.ofLp.1 - b.ofLp.1 := fun _ _ => rfl
    have hfst_smul : ∀ (r : ℝ) (a : H), (r • a).ofLp.1 = r • a.ofLp.1 := fun _ _ => rfl
    have hsnd_add : ∀ a b : H, (a + b).ofLp.2 = a.ofLp.2 + b.ofLp.2 := fun _ _ => rfl
    have hsnd_sub : ∀ a b : H, (a - b).ofLp.2 = a.ofLp.2 - b.ofLp.2 := fun _ _ => rfl
    have hsnd_smul : ∀ (r : ℝ) (a : H), (r • a).ofLp.2 = r • a.ofLp.2 := fun _ _ => rfl
    have h1p : ∀ a : Vpos, (inPos a).ofLp.1 = a := fun _ => rfl
    have h2p : ∀ a : Vpos, (inPos a).ofLp.2 = 0 := fun _ => rfl
    have h1n : ∀ w : Vneg, (inNeg w).ofLp.1 = 0 := fun _ => rfl
    have h2n : ∀ w : Vneg, (inNeg w).ofLp.2 = w := fun _ => rfl
    simp only [u_perp, map_sub, map_smul, hCu_pos, hCu_neg, hAex, hLstar_x,
      smul_add, smul_smul, hinPos_smul, hinNeg_smul]
    apply withLp2_ext
    · simp only [hfst_sub, hfst_add, hfst_smul, h1p, h1n, smul_zero, zero_sub, zero_add, sub_zero]
      rw [smul_smul, ← neg_smul]
      congr 1
      dsimp [c₁, c₂, M]
      field_simp [ne_of_gt hs3_pos]
    · simp only [hsnd_sub, hsnd_add, hsnd_smul, h2p, h2n, smul_zero, add_zero, zero_sub]
      rw [← sub_smul, smul_neg, smul_smul, ← neg_smul]
      congr 1
      have : c₂ * (c₂ * μ) - c₁ * (c₁ * μ) = (c₂ ^ 2 - c₁ ^ 2) * μ := by ring
      rw [this, hc2_sq, hc1_sq]
      dsimp [c₁, M]
      field_simp [ne_of_gt hs3_pos]
      nlinarith only [hs3_sq]
  have hSchur : ∀ w : Vneg, ⟪x, w⟫_ℝ = 0 →
      (2 / μ) * ‖Lstar w‖ ^ 2 ≤ μ * ‖w‖ ^ 2 - ⟪A e w, w⟫_ℝ := by
    intro w hxw
    have hLstar_orth : ⟪e, Lstar w⟫_ℝ = 0 := by
      rw [real_inner_comm, hLstar_inner, hAex, real_inner_smul_left, hxw, mul_zero]
    set a : Vpos := (s2 / μ) • Lstar w
    set wt : H := inPos a + inNeg w
    have hwt_u : ⟪u, wt⟫_ℝ = 0 := by
      simp only [u, wt, a, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hInner_pp, hInner_nn, hInner_pn, hInner_np,
        hinPos_smul, hLstar_orth, hxw]
      ring
    have hPwt := hP_nn wt hwt_u
    simp only [sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_left, real_inner_smul_left] at hPwt
    have hwt_sq : ⟪wt, wt⟫_ℝ = (2 / μ ^ 2) * ‖Lstar w‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [hInner_gen]
      have h1 : wt.ofLp.1 = a := add_zero a
      have h2 : wt.ofLp.2 = w := zero_add w
      rw [h1, h2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      dsimp [a]
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ s2 / μ), mul_pow, div_pow, hs2_sq]
    have hCu_wt : ⟪C u wt, wt⟫_ℝ = (4 / (s3 * μ)) * ‖Lstar w‖ ^ 2 + (1 / s3) * ⟪A e w, w⟫_ℝ := by
      simp only [wt, map_add, hCu_pos, hCu_neg, inner_add_left, inner_add_right,
        real_inner_smul_left, hInner_pp, hInner_nn, hInner_pn, hInner_np]
      have h1 : ⟪A a x, w⟫_ℝ = (s2 / μ) * ‖Lstar w‖ ^ 2 := by
        rw [← hLstar_inner w a]
        simp only [a, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have h2 : ⟪Lstar w, a⟫_ℝ = (s2 / μ) * ‖Lstar w‖ ^ 2 := by
        simp only [a, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [h1, h2]
      have hcoef : c₂ * ((s2 / μ) * ‖Lstar w‖ ^ 2) + c₂ * ((s2 / μ) * ‖Lstar w‖ ^ 2) =
          (4 / (s3 * μ)) * ‖Lstar w‖ ^ 2 := by
        have hsc : 2 * c₂ * (s2 / μ) = 4 / (s3 * μ) := by
          dsimp [c₂]
          field_simp [ne_of_gt hs3_pos, ne_of_gt hμ]
          nlinarith only [hs2_sq]
        have hfac : c₂ * ((s2 / μ) * ‖Lstar w‖ ^ 2) + c₂ * ((s2 / μ) * ‖Lstar w‖ ^ 2) =
            (2 * c₂ * (s2 / μ)) * ‖Lstar w‖ ^ 2 := by ring
        rw [hfac, hsc]
      dsimp [c₁]
      linarith only [hcoef]
    rw [hwt_sq, hCu_wt] at hPwt
    have hmul := mul_nonneg (le_of_lt hs3_pos) hPwt
    have hsimp : s3 * ((M / 2 : ℝ) * ((2 / μ ^ 2) * ‖Lstar w‖ ^ 2 + ‖w‖ ^ 2) -
        ((4 / (s3 * μ)) * ‖Lstar w‖ ^ 2 + (1 / s3) * ⟪A e w, w⟫_ℝ)) =
        μ * ‖w‖ ^ 2 - ⟪A e w, w⟫_ℝ - (2 / μ) * ‖Lstar w‖ ^ 2 := by
      dsimp [M]
      field_simp [ne_of_gt hs3_pos, ne_of_gt hμ]
      ring
    linarith only [hmul, hsimp]
  exact ⟨hu_norm, hu_perp_norm, hu_perp_orth, hCuu, hCu_uperp, hWuuu, hW_Buu, hAex, hAaxx, hSchur⟩

/-- **Part II Theorem A5.3 (Euclidean-Slice Involution Kill — Algebraic Core).** -/
theorem p15_euclidean_slice_kill
    {Vpos Vneg : Type u}
    [NormedAddCommGroup Vpos] [InnerProductSpace ℝ Vpos] [CompleteSpace Vpos]
    [NormedAddCommGroup Vneg] [InnerProductSpace ℝ Vneg] [CompleteSpace Vneg]
    (A : Vpos → Vneg →L[ℝ] Vneg)
    (hA_add : ∀ a b, A (a + b) = A a + A b)
    (hA_smul : ∀ (c : ℝ) a, A (c • a) = c • A a)
    (hA_sa : ∀ a, (A a)† = A a)
    (C : WithLp 2 (Vpos × Vneg) → WithLp 2 (Vpos × Vneg) →L[ℝ] WithLp 2 (Vpos × Vneg))
    (hC : IsSymmetricCubicFamily C)
    (hC_form : ∀ (a : Vpos) (w : Vneg),
      ⟪C (WithLp.toLp 2 (a, w)) (WithLp.toLp 2 (a, w)), WithLp.toLp 2 (a, w)⟫_ℝ =
        3 * ⟪A a w, w⟫_ℝ)
    (B : WithLp 2 (Vpos × Vneg) → WithLp 2 (Vpos × Vneg) →L[ℝ] WithLp 2 (Vpos × Vneg))
    (hB_lin_add : ∀ v₁ v₂, B (v₁ + v₂) = B v₁ + B v₂)
    (hB_lin_smul : ∀ (c : ℝ) v, B (c • v) = c • B v)
    (hB_skew : ∀ v, (B v)† = -B v)
    (hB_even_pos : ∀ (a : Vpos) (b : Vpos) (w : Vneg),
      (B (WithLp.toLp 2 (a, 0)) (WithLp.toLp 2 (b, 0))).ofLp.2 = 0 ∧
      (B (WithLp.toLp 2 (a, 0)) (WithLp.toLp 2 (0, w))).ofLp.1 = 0)
    (hB_even_neg : ∀ (w : Vneg) (b : Vpos) (z : Vneg),
      (B (WithLp.toLp 2 (0, w)) (WithLp.toLp 2 (b, 0))).ofLp.1 = 0 ∧
      (B (WithLp.toLp 2 (0, w)) (WithLp.toLp 2 (0, z))).ofLp.2 = 0)
    (W : WithLp 2 (Vpos × Vneg) → WithLp 2 (Vpos × Vneg) →
         WithLp 2 (Vpos × Vneg) → WithLp 2 (Vpos × Vneg) → ℝ)
    (hW_def : ∀ v a b c, W v a b c = derivAction3 (B v) (fun p q r => ⟪C p q, r⟫_ℝ) a b c)
    (hW_sym12 : ∀ v a b c, W v a b c = W a v b c)
    (hCurv : ∀ v₁ v₂ v₃ a b,
      derivAction4 (B v₁) W v₂ v₃ a b - derivAction4 (B v₂) W v₁ v₃ a b =
        (1 / 4 : ℝ) * derivAction3 (opBracket (C v₁) (C v₂)) (fun p q r => ⟪C p q, r⟫_ℝ) v₃ a b +
        derivAction3 (curvatureR v₁ v₂) (fun p q r => ⟪C p q, r⟫_ℝ) v₃ a b)
    {e : Vpos} {x : Vneg} {μ : ℝ}
    (he : ‖e‖ = 1) (hx : ‖x‖ = 1)
    (hAtt : ⟪A e x, x⟫_ℝ = μ)
    (hBound : ∀ (a : Vpos) (w : Vneg), ‖a‖ = 1 → ‖w‖ = 1 → |⟪A a w, w⟫_ℝ| ≤ μ) :
    μ ≤ 0 := by
  by_contra hμ_not
  have hμ : 0 < μ := lt_of_not_ge hμ_not
  let H := WithLp 2 (Vpos × Vneg)
  let inPos : Vpos → H := fun a => WithLp.toLp 2 (a, (0 : Vneg))
  let inNeg : Vneg → H := fun w => WithLp.toLp 2 ((0 : Vpos), w)
  have hDecomp : ∀ v : H, v = inPos v.ofLp.1 + inNeg v.ofLp.2 := fun v =>
    withLp2_ext (add_zero v.ofLp.1).symm (zero_add v.ofLp.2).symm
  have hInner_gen : ∀ u v : H, ⟪u, v⟫_ℝ = ⟪u.ofLp.1, v.ofLp.1⟫_ℝ + ⟪u.ofLp.2, v.ofLp.2⟫_ℝ :=
    fun _ _ => rfl
  have hInner_pp : ∀ a b, ⟪inPos a, inPos b⟫_ℝ = ⟪a, b⟫_ℝ := fun a b => by
    rw [hInner_gen]; simp [inPos]
  have hInner_nn : ∀ w z, ⟪inNeg w, inNeg z⟫_ℝ = ⟪w, z⟫_ℝ := fun w z => by
    rw [hInner_gen]; simp [inNeg]
  have hA_sym : ∀ a w z, ⟪A a w, z⟫_ℝ = ⟪w, A a z⟫_ℝ := by
    intro a w z
    rw [← ContinuousLinearMap.adjoint_inner_right (A a) w z, hA_sa a]
  have hC_sym : ∀ u v : H, C u v = C v u := fun u v =>
    ext_inner_right ℝ fun z => hC.2.2.1 u v z
  have hT_sym23 : ∀ u v z : H, ⟪C u v, z⟫_ℝ = ⟪C u z, v⟫_ℝ := fun u v z => by
    rw [hC.2.2.2 u v z, real_inner_comm]
  have hB_anti : ∀ v a b : H, ⟪a, B v b⟫_ℝ = -⟪B v a, b⟫_ℝ := by
    intro v a b
    rw [← ContinuousLinearMap.adjoint_inner_left (B v) b a, hB_skew v,
        neg_apply, inner_neg_left]
  have hB_self_zero : ∀ v a : H, ⟪a, B v a⟫_ℝ = 0 := by
    intro v a
    have h1 := hB_anti v a a
    have h2 : ⟪B v a, a⟫_ℝ = ⟪a, B v a⟫_ℝ := real_inner_comm a (B v a)
    linarith
  have _ := hA_add
  obtain ⟨hC_ppp, hC_ppn, hC_nnn, hC_pnn, hC_pp_zero, _, _⟩ :=
    euclidean_slice_blocks A hA_smul hA_sa C hC hC_form
  change ∀ a b c : Vpos, ⟪C (inPos a) (inPos b), inPos c⟫_ℝ = 0 at hC_ppp
  change ∀ (a b : Vpos) (w : Vneg), ⟪C (inPos a) (inPos b), inNeg w⟫_ℝ = 0 at hC_ppn
  change ∀ w₁ w₂ w₃ : Vneg, ⟪C (inNeg w₁) (inNeg w₂), inNeg w₃⟫_ℝ = 0 at hC_nnn
  change ∀ (a : Vpos) (w₁ w₂ : Vneg), ⟪C (inPos a) (inNeg w₁), inNeg w₂⟫_ℝ = ⟪A a w₁, w₂⟫_ℝ at hC_pnn
  change ∀ a b : Vpos, C (inPos a) (inPos b) = 0 at hC_pp_zero
  let Lstar : Vneg → Vpos := fun w => (C (inNeg x) (inNeg w)).ofLp.1
  have hLstar_inner : ∀ (w : Vneg) (a : Vpos), ⟪Lstar w, a⟫_ℝ = ⟪A a x, w⟫_ℝ := by
    intro w a
    have h1 : ⟪Lstar w, a⟫_ℝ = ⟪C (inNeg x) (inNeg w), inPos a⟫_ℝ := by
      symm; rw [hInner_gen]; simp [inPos, Lstar]
    rw [h1, hT_sym23, hC_sym (inNeg x) (inPos a), hC_pnn]
  set s3 : ℝ := Real.sqrt 3
  set s2 : ℝ := Real.sqrt 2
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set c₁ : ℝ := 1 / s3
  set c₂ : ℝ := s2 / s3
  have hc1_sq : c₁ ^ 2 = 1 / 3 := by dsimp [c₁]; rw [div_pow, one_pow, hs3_sq]
  have hc2_sq : c₂ ^ 2 = 2 / 3 := by dsimp [c₂]; rw [div_pow, hs2_sq, hs3_sq]
  set M : ℝ := (2 / s3) * μ
  set u : H := c₁ • inPos e + c₂ • inNeg x
  set u_perp : H := c₂ • inPos e - c₁ • inNeg x
  obtain ⟨hu_norm, hu_perp_norm, hu_perp_orth, hCuu, hCu_uperp, hWuuu, hW_Buu,
      hAex, hAaxx, hSchur⟩ :=
    euclidean_slice_maximizer_and_schur A hA_smul hA_sa C hC hC_form B hB_skew W hW_def
      hW_sym12 hCurv hμ he hx hAtt hBound
  change ‖u‖ = 1 at hu_norm
  change ‖u_perp‖ = 1 at hu_perp_norm
  change ⟪u, u_perp⟫_ℝ = 0 at hu_perp_orth
  change C u u = M • u at hCuu
  change C u u_perp = (-(M / 2 : ℝ)) • u_perp at hCu_uperp
  change ∀ y : H, W y u u u = 0 at hWuuu
  change ∀ y : H, W y u u (B u u) = 0 at hW_Buu
  change ∀ w : Vneg, ⟪x, w⟫_ℝ = 0 → (2 / μ) * ‖Lstar w‖ ^ 2 ≤ μ * ‖w‖ ^ 2 - ⟪A e w, w⟫_ℝ at hSchur
  -- Step 3: S_4 symmetries and g-evenness of W, plus q := (B (inNeg x) (inPos e)).ofLp.2 ∈ x^⊥
  have hW_sym23 : ∀ v a b c, W v a b c = W v b a c := by
    intro v a b c
    simp only [hW_def, derivAction3]
    rw [hC.2.2.1 (B v a) b c, hC.2.2.1 a (B v b) c, hC.2.2.1 a b (B v c)]; ring
  have hW_sym34 : ∀ v a b c, W v a b c = W v a c b := by
    intro v a b c
    simp only [hW_def, derivAction3]
    rw [hT_sym23 (B v a) b c, hT_sym23 a (B v b) c, hT_sym23 a b (B v c)]; ring
  have hW_sym13 : ∀ v a b c, W v a b c = W b a v c := fun v a b c => by
    rw [hW_sym23, hW_sym12, hW_sym23]
  have hW_sym14 : ∀ v a b c, W v a b c = W c a b v := fun v a b c => by
    rw [hW_sym34, hW_sym13, hW_sym34]
  have hW_add1 : ∀ v₁ v₂ a b c, W (v₁ + v₂) a b c = W v₁ a b c + W v₂ a b c := by
    intro v₁ v₂ a b c
    rw [hW_sym12 (v₁ + v₂), hW_sym12 v₁, hW_sym12 v₂]
    simp only [hW_def, derivAction3, map_add, hC.1, add_apply, inner_add_left]; ring
  have hW_smul1 : ∀ (r : ℝ) v a b c, W (r • v) a b c = r * W v a b c := by
    intro r v a b c
    rw [hW_sym12 (r • v), hW_sym12 v]
    simp only [hW_def, derivAction3, map_smul, hC.2.1, smul_apply, real_inner_smul_left]; ring
  -- Helper: B(inPos a) preserves inPos and inNeg; B(inNeg w) swaps them
  have hB_pp : ∀ a b : Vpos, B (inPos a) (inPos b) = inPos (B (inPos a) (inPos b)).ofLp.1 := fun a b =>
    withLp2_ext rfl (hB_even_pos a b 0).1
  have hB_pn : ∀ (a : Vpos) (w : Vneg), B (inPos a) (inNeg w) = inNeg (B (inPos a) (inNeg w)).ofLp.2 := fun a w =>
    withLp2_ext (hB_even_pos a 0 w).2 rfl
  have hB_np : ∀ (w : Vneg) (b : Vpos), B (inNeg w) (inPos b) = inNeg (B (inNeg w) (inPos b)).ofLp.2 := fun w b =>
    withLp2_ext (hB_even_neg w b 0).1 rfl
  have hB_nn : ∀ (w z : Vneg), B (inNeg w) (inNeg z) = inPos (B (inNeg w) (inNeg z)).ofLp.1 := fun w z =>
    withLp2_ext rfl (hB_even_neg w 0 z).2
  -- g-evenness of W
  have hW_pppp : ∀ a b c d : Vpos, W (inPos a) (inPos b) (inPos c) (inPos d) = 0 := by
    intro a b c d
    rw [hW_def, derivAction3, hB_pp a b, hB_pp a c, hB_pp a d, hC_ppp, hC_ppp, hC_ppp]; ring
  have hW_pppn : ∀ (a b c : Vpos) (w : Vneg), W (inPos a) (inPos b) (inPos c) (inNeg w) = 0 := by
    intro a b c w
    rw [hW_def, derivAction3, hB_pp a b, hB_pp a c, hB_pn a w, hC_ppn, hC_ppn, hC_ppn]; ring
  have hW_pnnn : ∀ (a : Vpos) (w₁ w₂ w₃ : Vneg), W (inPos a) (inNeg w₁) (inNeg w₂) (inNeg w₃) = 0 := by
    intro a w₁ w₂ w₃
    rw [hW_def, derivAction3, hB_pn a w₁, hB_pn a w₂, hB_pn a w₃, hC_nnn, hC_nnn, hC_nnn]; ring
  -- Define q := (B (inNeg x) (inPos e)).ofLp.2
  set q : Vneg := (B (inNeg x) (inPos e)).ofLp.2
  have hBxe : B (inNeg x) (inPos e) = inNeg q := hB_np x e
  -- Exact formula W (inNeg x) (inPos e) (inPos e) (inNeg w) = 2 ⟪A e q, w⟫
  have hW_xeew : ∀ w : Vneg, W (inNeg x) (inPos e) (inPos e) (inNeg w) = 2 * ⟪A e q, w⟫_ℝ := by
    intro w
    rw [hW_def, derivAction3, hBxe, hC_pp_zero, inner_zero_left, add_zero,
        hC_sym (inNeg q) (inPos e), hC_pnn]
    ring
  -- Show W (inPos e) (inPos e) (inNeg x) (inNeg x) = 0 ⇒ ⟪x, q⟫ = 0
  have hW_eexx : W (inPos e) (inPos e) (inNeg x) (inNeg x) = 0 := by
    rw [hW_def, derivAction3, hB_pp e e, hB_pn e x, hC_pnn, hC_pnn, hC_pnn, hAaxx]
    have hPe : ⟪e, (B (inPos e) (inPos e)).ofLp.1⟫_ℝ = 0 := by
      have h1 : ⟪inPos e, B (inPos e) (inPos e)⟫_ℝ = 0 := hB_self_zero _ _
      rw [hB_pp e e, hInner_pp] at h1; exact h1
    have hRe : ⟪A e (B (inPos e) (inNeg x)).ofLp.2, x⟫_ℝ = 0 := by
      rw [hA_sym, hAex, real_inner_smul_right]
      have h1 : ⟪inNeg x, B (inPos e) (inNeg x)⟫_ℝ = 0 := hB_self_zero _ _
      rw [hB_pn e x, hInner_nn, real_inner_comm] at h1
      rw [h1, mul_zero]
    have hRe2 : ⟪A e x, (B (inPos e) (inNeg x)).ofLp.2⟫_ℝ = 0 := by
      rw [hA_sym, real_inner_comm]; exact hRe
    rw [hPe, hRe, hRe2]; ring
  have hxq : ⟪x, q⟫_ℝ = 0 := by
    have h2 : W (inNeg x) (inPos e) (inPos e) (inNeg x) = W (inPos e) (inPos e) (inNeg x) (inNeg x) := by
      rw [hW_sym12, hW_sym23]
    have h3 : 2 * ⟪A e q, x⟫_ℝ = 0 := by rw [← hW_xeew x, h2, hW_eexx]
    rw [hA_sym, hAex, real_inner_smul_right, real_inner_comm x q] at h3
    have : 2 * μ ≠ 0 := by positivity
    nlinarith only [h3, hμ]
  -- Step 4: W (inPos a) (inPos e) (inNeg x) (inNeg x) = 0 for all a : Vpos
  have hW_aexx : ∀ a : Vpos, W (inPos a) (inPos e) (inNeg x) (inNeg x) = 0 := by
    intro a
    have h0 := hWuuu (inPos a)
    -- Expand W (inPos a) u u u using multilinearity in slots 2, 3, 4 (via symmetries + hW_add1/hW_smul1)
    have hW_add2 : ∀ v p₁ p₂ q' r, W v (p₁ + p₂) q' r = W v p₁ q' r + W v p₂ q' r := fun v p₁ p₂ q' r => by
      rw [hW_sym12, hW_add1, hW_sym12 p₁ v, hW_sym12 p₂ v]
    have hW_smul2 : ∀ (t : ℝ) v p q' r, W v (t • p) q' r = t * W v p q' r := fun t v p q' r => by
      rw [hW_sym12, hW_smul1, hW_sym12]
    have hW_add3 : ∀ v p q₁ q₂ r, W v p (q₁ + q₂) r = W v p q₁ r + W v p q₂ r := fun v p q₁ q₂ r => by
      rw [hW_sym13, hW_add1, hW_sym13 q₁ p v, hW_sym13 q₂ p v]
    have hW_smul3 : ∀ (t : ℝ) v p q' r, W v p (t • q') r = t * W v p q' r := fun t v p q' r => by
      rw [hW_sym13, hW_smul1, hW_sym13]
    have hW_add4 : ∀ v p q' r₁ r₂, W v p q' (r₁ + r₂) = W v p q' r₁ + W v p q' r₂ := fun v p q' r₁ r₂ => by
      rw [hW_sym14, hW_add1, hW_sym14 r₁ p q' v, hW_sym14 r₂ p q' v]
    have hW_smul4 : ∀ (t : ℝ) v p q' r, W v p q' (t • r) = t * W v p q' r := fun t v p q' r => by
      rw [hW_sym14, hW_smul1, hW_sym14]
    simp only [u, hW_add2, hW_smul2, hW_add3, hW_smul3, hW_add4, hW_smul4] at h0
    -- Kill all odd terms and pppp
    have h1 : W (inPos a) (inPos e) (inNeg x) (inPos e) = 0 := by rw [hW_sym34]; exact hW_pppn a e e x
    have h2 : W (inPos a) (inNeg x) (inPos e) (inPos e) = 0 := by rw [hW_sym23, h1]
    have h3 : W (inPos a) (inNeg x) (inPos e) (inNeg x) = W (inPos a) (inPos e) (inNeg x) (inNeg x) := by
      rw [hW_sym23]
    have h4 : W (inPos a) (inNeg x) (inNeg x) (inPos e) = W (inPos a) (inPos e) (inNeg x) (inNeg x) := by
      rw [hW_sym34, h3]
    rw [hW_pppp, hW_pppn, hW_pnnn, h1, h2, h3, h4] at h0
    have hcoeff : 3 * c₁ * c₂ ^ 2 ≠ 0 := by positivity
    have hmul : (3 * c₁ * c₂ ^ 2) * W (inPos a) (inPos e) (inNeg x) (inNeg x) = 0 := by linarith only [h0]
    exact (mul_eq_zero.mp hmul).resolve_left hcoeff
  -- Deduce (B (inNeg x) (inNeg x)).ofLp.1 = (1 / μ) • Lstar q
  have hBxx : (B (inNeg x) (inNeg x)).ofLp.1 = (1 / μ) • Lstar q := by
    apply ext_inner_right ℝ
    intro a
    have h0 : W (inNeg x) (inPos a) (inPos e) (inNeg x) = 0 := by
      rw [hW_sym12, hW_sym23]; exact hW_aexx a
    rw [hW_def, derivAction3, hBxe, hC_pp_zero, inner_zero_left, add_zero, hC_pnn,
        hA_sym a q x, real_inner_comm (A a x) q, ← hLstar_inner q a] at h0
    have ht1 : ⟪C (B (inNeg x) (inPos a)) (inPos e), inNeg x⟫_ℝ =
        -μ * ⟪(B (inNeg x) (inNeg x)).ofLp.1, a⟫_ℝ := by
      rw [hB_np x a, hC_sym (inNeg _) (inPos e), hC_pnn, hA_sym, hAex, real_inner_smul_right]
      have hanti : ⟪(B (inNeg x) (inPos a)).ofLp.2, x⟫_ℝ =
          -⟪(B (inNeg x) (inNeg x)).ofLp.1, a⟫_ℝ := by
        have h1 : ⟪B (inNeg x) (inPos a), inNeg x⟫_ℝ = -⟪inPos a, B (inNeg x) (inNeg x)⟫_ℝ := by
          linarith only [hB_anti (inNeg x) (inPos a) (inNeg x)]
        rw [hB_np x a, hB_nn x x, hInner_nn, hInner_pp,
            real_inner_comm ((B (inNeg x) (inNeg x)).ofLp.1) a] at h1
        exact h1
      rw [hanti]; ring
    rw [ht1] at h0
    rw [real_inner_smul_left]
    have hμne : μ ≠ 0 := ne_of_gt hμ
    field_simp [hμne]
    linarith only [h0]
  -- Compute W (inNeg q) (inNeg x) (inNeg x) (inNeg x) in two ways to get 0 ≤ ⟪A e q, q⟫
  have hBqx_e : μ * ⟪(B (inNeg q) (inNeg x)).ofLp.1, e⟫_ℝ = -⟪A e q, q⟫_ℝ := by
    have h1 : W (inNeg q) (inPos e) (inPos e) (inNeg x) = W (inNeg x) (inPos e) (inPos e) (inNeg q) := by
      rw [hW_sym14]
    rw [hW_xeew q, hW_def, derivAction3, hC_pp_zero, inner_zero_left, add_zero,
        hB_np q e, hC_sym (inNeg _) (inPos e), hC_pnn, hA_sym, hAex, real_inner_smul_right] at h1
    have hanti : ⟪(B (inNeg q) (inPos e)).ofLp.2, x⟫_ℝ = -⟪(B (inNeg q) (inNeg x)).ofLp.1, e⟫_ℝ := by
      have ha : ⟪B (inNeg q) (inPos e), inNeg x⟫_ℝ = -⟪inPos e, B (inNeg q) (inNeg x)⟫_ℝ := by
        linarith only [hB_anti (inNeg q) (inPos e) (inNeg x)]
      rw [hB_np q e, hB_nn q x, hInner_nn, hInner_pp,
          real_inner_comm ((B (inNeg q) (inNeg x)).ofLp.1) e] at ha
      exact ha
    rw [hanti] at h1
    linarith only [h1]
  have hW_qxxx_1 : W (inNeg q) (inNeg x) (inNeg x) (inNeg x) = -3 * ⟪A e q, q⟫_ℝ := by
    rw [hW_def, derivAction3, hB_nn q x]
    have h1 : ⟪C (inPos (B (inNeg q) (inNeg x)).ofLp.1) (inNeg x), inNeg x⟫_ℝ = -⟪A e q, q⟫_ℝ := by
      rw [hC_pnn, hAaxx, real_inner_comm ((B (inNeg q) (inNeg x)).ofLp.1) e]; exact hBqx_e
    have h2 : ⟪C (inNeg x) (inPos (B (inNeg q) (inNeg x)).ofLp.1), inNeg x⟫_ℝ = -⟪A e q, q⟫_ℝ := by
      rw [hC_sym]; exact h1
    have h3 : ⟪C (inNeg x) (inNeg x), inPos (B (inNeg q) (inNeg x)).ofLp.1⟫_ℝ = -⟪A e q, q⟫_ℝ := by
      rw [hT_sym23]; exact h2
    linarith only [h1, h2, h3]
  have hW_qxxx_2 : W (inNeg q) (inNeg x) (inNeg x) (inNeg x) =
      -μ * ‖q‖ ^ 2 + (2 / μ) * ‖Lstar q‖ ^ 2 := by
    rw [hW_sym12, hW_def, derivAction3, hB_nn x q, hB_nn x x]
    have h1 : ⟪C (inPos (B (inNeg x) (inNeg q)).ofLp.1) (inNeg x), inNeg x⟫_ℝ = -μ * ‖q‖ ^ 2 := by
      rw [hC_pnn, hAaxx]
      have hanti : ⟪e, (B (inNeg x) (inNeg q)).ofLp.1⟫_ℝ = -‖q‖ ^ 2 := by
        have ha : ⟪inPos e, B (inNeg x) (inNeg q)⟫_ℝ = -⟪B (inNeg x) (inPos e), inNeg q⟫_ℝ :=
          hB_anti _ _ _
        rw [hB_nn x q, hBxe, hInner_pp, hInner_nn, real_inner_self_eq_norm_sq] at ha
        exact ha
      rw [hanti]; ring
    have h2 : ⟪C (inNeg q) (inPos (B (inNeg x) (inNeg x)).ofLp.1), inNeg x⟫_ℝ =
        (1 / μ) * ‖Lstar q‖ ^ 2 := by
      rw [hC_sym, hC_pnn, hBxx, hA_smul, smul_apply, real_inner_smul_left,
          hA_sym, real_inner_comm (A (Lstar q) x) q, ← hLstar_inner q (Lstar q),
          real_inner_self_eq_norm_sq]
    have h3 : ⟪C (inNeg q) (inNeg x), inPos (B (inNeg x) (inNeg x)).ofLp.1⟫_ℝ =
        (1 / μ) * ‖Lstar q‖ ^ 2 := by
      rw [hT_sym23]; exact h2
    rw [h1, h2, h3]; ring
  have hAeqq_nn : 0 ≤ ⟪A e q, q⟫_ℝ := by
    have hsch := hSchur q hxq
    linarith only [hW_qxxx_1, hW_qxxx_2, hsch]
  -- Step 5: Exact fourth-order contradiction via hCurv u u_perp u u u_perp
  let Xf : Vneg → ℝ := fun y => 2 * ⟪A e q, y⟫_ℝ
  have hXf_add : ∀ y₁ y₂, Xf (y₁ + y₂) = Xf y₁ + Xf y₂ := by
    intro y₁ y₂; simp only [Xf, inner_add_right]; ring
  have hXf_smul : ∀ (r : ℝ) y, Xf (r • y) = r * Xf y := by
    intro r y; simp only [Xf, real_inner_smul_right]; ring
  have hW_eexy : ∀ y : Vneg, W (inPos e) (inPos e) (inNeg x) (inNeg y) = Xf y := by
    intro y
    rw [show W (inPos e) (inPos e) (inNeg x) (inNeg y) = W (inNeg x) (inPos e) (inPos e) (inNeg y) by
      rw [hW_sym13, hW_sym23]]
    exact hW_xeew y
  obtain ⟨hW_yuup, hW_yupp⟩ :=
    euclidean_slice_W_evals W hW_sym12 hW_sym23 hW_sym34 hW_sym13 hW_sym14 hW_add1 hW_smul1
      e x Xf hW_pppp hW_pppn hW_pnnn hW_aexx hW_eexy hWuuu
  change ∀ y : H, W y u u u_perp = (2 / s3) * Xf y.ofLp.2 at hW_yuup
  change ∀ y : H, W y u u_perp u_perp = -(1 / (s2 * s3)) * Xf y.ofLp.2 at hW_yupp
  -- Compute Vneg components of B u u, B u u_perp, B u_perp u
  set Rex : Vneg := (B (inPos e) (inNeg x)).ofLp.2
  have hsnd_add' : ∀ a b : H, (a + b).ofLp.2 = a.ofLp.2 + b.ofLp.2 := fun _ _ => rfl
  have hsnd_sub' : ∀ a b : H, (a - b).ofLp.2 = a.ofLp.2 - b.ofLp.2 := fun _ _ => rfl
  have hsnd_smul' : ∀ (r : ℝ) (a : H), (r • a).ofLp.2 = r • a.ofLp.2 := fun _ _ => rfl
  have hBee_2 : (B (inPos e) (inPos e)).ofLp.2 = 0 := (hB_even_pos e e 0).1
  have hBxx_2 : (B (inNeg x) (inNeg x)).ofLp.2 = 0 := (hB_even_neg x 0 x).2
  have hBxe_2 : (B (inNeg x) (inPos e)).ofLp.2 = q := rfl
  have hBex_2 : (B (inPos e) (inNeg x)).ofLp.2 = Rex := rfl
  have hBuu_neg : (B u u).ofLp.2 = (c₁ * c₂) • (Rex + q) := by
    simp only [u, hB_lin_add, hB_lin_smul, add_apply, smul_apply, map_add, map_smul,
      hsnd_add', hsnd_smul', hBee_2, hBxx_2, hBxe_2, hBex_2, smul_zero, zero_add, add_zero,
      smul_add, smul_smul]
    rw [mul_comm c₂ c₁]
    abel
  have hBuup_neg : (B u u_perp).ofLp.2 = (-(c₁ ^ 2)) • Rex + (c₂ ^ 2) • q := by
    simp only [u, u_perp, hB_lin_add, hB_lin_smul, add_apply, smul_apply, map_sub, map_smul,
      hsnd_add', hsnd_sub', hsnd_smul', hBee_2, hBxx_2, hBxe_2, hBex_2, smul_zero, zero_add,
      add_zero, smul_smul, neg_smul, sq]
    abel
  have hBupu_neg : (B u_perp u).ofLp.2 = (c₂ ^ 2) • Rex - (c₁ ^ 2) • q := by
    have hB_sub : ∀ a b, B (a - b) = B a - B b := by
      intro a b
      rw [sub_eq_add_neg, hB_lin_add, ← neg_one_smul ℝ b, hB_lin_smul, neg_one_smul ℝ (B b),
          ← sub_eq_add_neg]
    simp only [u, u_perp, hB_sub, hB_lin_smul, sub_apply, smul_apply, map_add, map_smul,
      hsnd_add', hsnd_sub', hsnd_smul', hBee_2, hBxx_2, hBxe_2, hBex_2, smul_zero, zero_sub,
      sub_zero, smul_neg, smul_smul, sq]
    abel
  -- From W (B u u) u u u_perp = 0 (Prop A5.2(2)), deduce Xf Rex = -Xf q and W (B u u) u u_perp u_perp = 0
  have hBuu_W0 : W (B u u) u u u_perp = 0 := by
    rw [hW_sym14]; exact hW_Buu u_perp
  have hXf_Buu : Xf (B u u).ofLp.2 = 0 := by
    rw [hW_yuup] at hBuu_W0
    exact (mul_eq_zero.mp hBuu_W0).resolve_left (by positivity)
  have hXf_Rex : Xf Rex = -Xf q := by
    rw [hBuu_neg, hXf_smul, hXf_add] at hXf_Buu
    have h0 := (mul_eq_zero.mp hXf_Buu).resolve_left (by positivity)
    linarith only [h0]
  have hW_Buu_upp : W (B u u) u u_perp u_perp = 0 := by
    rw [hW_yupp, hXf_Buu, mul_zero]
  have hXf_Buup : Xf (B u u_perp).ofLp.2 = Xf q := by
    rw [hBuup_neg, hXf_add, hXf_smul, hXf_smul, hXf_Rex, hc1_sq, hc2_sq]; ring
  have hXf_Bupu : Xf (B u_perp u).ofLp.2 = -Xf q := by
    rw [hBupu_neg, sub_eq_add_neg, hXf_add, ← neg_smul, hXf_smul, hXf_smul, hXf_Rex, hc1_sq, hc2_sq]
    ring
  -- Evaluate hCurv u u_perp u u u_perp
  have hcurv := hCurv u u_perp u u u_perp
  have hlhs : derivAction4 (B u) W u_perp u u u_perp - derivAction4 (B u_perp) W u u u u_perp =
      (20 / s3) * ⟪A e q, q⟫_ℝ := by
    have ht1 : derivAction4 (B u) W u_perp u u u_perp =
        2 * W (B u u_perp) u u u_perp + 2 * W (B u u) u u_perp u_perp := by
      simp only [derivAction4]
      have a1 : W u_perp (B u u) u u_perp = W (B u u) u u_perp u_perp := by
        rw [hW_sym12, hW_sym23]
      have a2 : W u_perp u (B u u) u_perp = W (B u u) u u_perp u_perp := by
        rw [hW_sym23, a1]
      have a3 : W u_perp u u (B u u_perp) = W (B u u_perp) u u u_perp := by
        rw [hW_sym14]
      rw [a1, a2, a3]; ring
    have ht2 : derivAction4 (B u_perp) W u u u u_perp = 3 * W (B u_perp u) u u u_perp := by
      simp only [derivAction4]
      have a1 : W u (B u_perp u) u u_perp = W (B u_perp u) u u u_perp := by rw [hW_sym12]
      have a2 : W u u (B u_perp u) u_perp = W (B u_perp u) u u u_perp := by rw [hW_sym13]
      have a3 : W u u u (B u_perp u_perp) = 0 := by rw [hW_sym14]; exact hWuuu _
      rw [a1, a2, a3]; ring
    rw [ht1, ht2, hW_Buu_upp, hW_yuup (B u u_perp), hW_yuup (B u_perp u),
        hXf_Buup, hXf_Bupu]
    dsimp [Xf]; ring
  have hrhs : (1 / 4 : ℝ) * derivAction3 (opBracket (C u) (C u_perp)) (fun p q r => ⟪C p q, r⟫_ℝ) u u u_perp +
      derivAction3 (curvatureR u u_perp) (fun p q r => ⟪C p q, r⟫_ℝ) u u u_perp =
      -(μ / s3) * (μ ^ 2 + 4) := by
    rw [p15_fourth_order_eigenpair C hC hu_norm hCuu hu_perp_orth hCu_uperp, hu_perp_norm]
    dsimp [M]
    field_simp [ne_of_gt hs3_pos]
    nlinarith only [hs3_sq]
  rw [hlhs, hrhs] at hcurv
  have hmul := congrArg (fun t => s3 * t) hcurv
  have h20 : 20 * ⟪A e q, q⟫_ℝ = -μ * (μ ^ 2 + 4) := by
    have hs3ne : s3 ≠ 0 := ne_of_gt hs3_pos
    field_simp [hs3ne] at hmul
    linarith only [hmul]
  nlinarith only [h20, hAeqq_nn, hμ, sq_nonneg μ]

end EuclideanSliceKill

end MicrotransitiveBanachSpacesAreHilbert.Problem15

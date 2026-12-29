/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.StatementDefs
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic

/-!
# Part II Theorem B2 & Theorem B4 Part A: Non-Hermitian Osculating Law & Hermitian-Projection Kill (`NonHermitianLaw`)

Pure-kernel proofs (zero external citations):
1. `p15_non_hermitian_law` (Theorem B2, Parts 1–4):
   - Skew/symmetric decomposition of `J = B₁ - (1/2) C₁` on `H_⊥ = e₁^⊥`:
     `B₁ C₁ + C₁ B₁ = 0`, `B₁² + (1/4) C₁² = -I`, `J† J = I + (1/2) C₁² + B₁ C₁`.
   - Commuting lift identities `B_v e₁ = B₁ v`, `[B_v, B₁] + (1/4)[C_v, C₁] + R(v, e₁) = 0`,
     `[B_v, C₁] = [B₁, C_v]`.
   - `J` is isometric on `H_⊥` iff `C₁ = 0`.
   - At a unit maximizer `u` of the cubic with positive maximum `M`, rule out vanishing of
     `C₁` on `e₁^⊥` using a skew-adjoint `Bu` satisfying the bracket equation if `u ⟂ e₁`.
2. `p15_hermitian_projection_kill` (Theorem B4 Part A):
   - Algebraic factorization `B̃ C₁ = 2 I_- L̃ - 2 L̃ B₁` and `(B̃ - L̃)(C₁ z) = M_z(S x)`.
   - Boundary-spectrum non-surjectivity on any nontrivial complex Banach space via Open Mapping
     and dual lower bound vs resolvent blowup.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open scoped InnerProductSpace InnerProduct

universe u

section NonHermitianLaw

private theorem adjoint_mul
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P Q : H →L[ℝ] H) : (P * Q)† = Q† * P† :=
  ContinuousLinearMap.adjoint_comp P Q

/-- Each member of a symmetric cubic family on a real Hilbert space satisfies `(C v)† = C v`. -/
theorem cubic_isSelfAdjoint
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : H → H →L[ℝ] H) (hC : IsSymmetricCubicFamily C) (v : H) :
    (C v)† = C v := by
  ext x
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right, hC.2.2.2 v y x]

/-- Adjoint of `curvatureR v₁ v₂` is `-curvatureR v₁ v₂`. -/
theorem curvatureR_adjoint
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (v₁ v₂ : H) :
    (curvatureR v₁ v₂)† = -curvatureR v₁ v₂ := by
  ext x
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [curvatureR, neg_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_neg_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm y v₁, real_inner_comm y v₂]
  ring

/-- Helper: unit-direction first-order and second-order optimality at a cubic maximizer `u`. -/
private theorem cubic_maximizer_unit_opt
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : H → H →L[ℝ] H) (hC : IsSymmetricCubicFamily C)
    {u : H} {M : ℝ} (hu : ‖u‖ = 1) (hMax : ⟪C u u, u⟫_ℝ = M)
    (hSup : ∀ w : H, ‖w‖ = 1 → ⟪C w w, w⟫_ℝ ≤ M)
    (w : H) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0) :
    ⟪C u u, w⟫_ℝ = 0 ∧ ⟪C u w, w⟫_ℝ ≤ M / 2 := by
  have hC_apply_sym : ∀ a b : H, C a b = C b a := by
    intro a b
    apply ext_inner_right ℝ
    intro c
    exact hC.2.2.1 a b c
  have hexp : ∀ (a b : ℝ),
      ⟪C (a • u + b • w) (a • u + b • w), a • u + b • w⟫_ℝ =
        a ^ 3 * ⟪C u u, u⟫_ℝ + 3 * a ^ 2 * b * ⟪C u u, w⟫_ℝ +
        3 * a * b ^ 2 * ⟪C u w, w⟫_ℝ + b ^ 3 * ⟪C w w, w⟫_ℝ := by
    intro a b
    have hadd : C (a • u + b • w) = a • C u + b • C w := by
      rw [hC.1, hC.2.1, hC.2.1]
    rw [hadd]
    simp only [add_apply, smul_apply,
      map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    have h1 : ⟪C u w, u⟫_ℝ = ⟪C u u, w⟫_ℝ := by rw [hC.2.2.2 u w u, real_inner_comm]
    have h2 : ⟪C w u, u⟫_ℝ = ⟪C u u, w⟫_ℝ := by rw [hC_apply_sym w u, h1]
    have h3 : ⟪C w u, w⟫_ℝ = ⟪C u w, w⟫_ℝ := by rw [hC_apply_sym w u]
    have h4 : ⟪C w w, u⟫_ℝ = ⟪C u w, w⟫_ℝ := by
      rw [hC.2.2.2 w w u, real_inner_comm, hC_apply_sym w u]
    rw [h1, h2, h3, h4]
    ring
  have hpoly : ∀ t : ℝ,
      M + 3 * t * ⟪C u u, w⟫_ℝ + 3 * t ^ 2 * ⟪C u w, w⟫_ℝ + t ^ 3 * ⟪C w w, w⟫_ℝ ≤
        M * (Real.sqrt (1 + t ^ 2)) ^ 3 := by
    intro t
    set r : ℝ := Real.sqrt (1 + t ^ 2) with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hnorm_v : ‖r⁻¹ • (u + t • w)‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr_pos))]
      have hsq : ‖u + t • w‖ ^ 2 = r ^ 2 := by
        rw [norm_add_sq_real, hu, norm_smul, hw, Real.norm_eq_abs, mul_one,
            real_inner_smul_right, huw, mul_zero, mul_zero, add_zero, sq_abs, hr_sq]
        ring
      have hnorm_uw : ‖u + t • w‖ = r := by nlinarith [norm_nonneg (u + t • w)]
      rw [hnorm_uw, inv_mul_cancel₀ (ne_of_gt hr_pos)]
    have hle := hSup (r⁻¹ • (u + t • w)) hnorm_v
    have hrew : r⁻¹ • (u + t • w) = r⁻¹ • u + (r⁻¹ * t) • w := by
      rw [smul_add, smul_smul]
    rw [hrew, hexp, hMax] at hle
    have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hr3_pos)
    have hsimp : r ^ 3 * ((r⁻¹) ^ 3 * M + 3 * (r⁻¹) ^ 2 * (r⁻¹ * t) * ⟪C u u, w⟫_ℝ +
        3 * r⁻¹ * (r⁻¹ * t) ^ 2 * ⟪C u w, w⟫_ℝ + (r⁻¹ * t) ^ 3 * ⟪C w w, w⟫_ℝ) =
        M + 3 * t * ⟪C u u, w⟫_ℝ + 3 * t ^ 2 * ⟪C u w, w⟫_ℝ + t ^ 3 * ⟪C w w, w⟫_ℝ := by
      have hrne : r ≠ 0 := ne_of_gt hr_pos
      field_simp [hrne]
    linarith
  have hsqrt_le : ∀ t : ℝ, Real.sqrt (1 + t ^ 2) ≤ 1 + (1 / 2 : ℝ) * t ^ 2 := by
    intro t
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hM_nn : 0 ≤ M := by
    have hneg := hSup (-u) (by rw [norm_neg, hu])
    have hcub : ⟪C (-u) (-u), -u⟫_ℝ = -M := by
      have h1 : C (-u) = -C u := by
        have := hC.2.1 (-1 : ℝ) u
        simpa using this
      rw [h1, neg_apply, map_neg, neg_neg, inner_neg_right, hMax]
    linarith
  have hpoly2 : ∀ t : ℝ,
      3 * t * ⟪C u u, w⟫_ℝ + 3 * t ^ 2 * ⟪C u w, w⟫_ℝ + t ^ 3 * ⟪C w w, w⟫_ℝ ≤
        M * ((3 / 2 : ℝ) * t ^ 2 + (3 / 4 : ℝ) * t ^ 4 + (1 / 8 : ℝ) * t ^ 6) := by
    intro t
    have h1 := hpoly t
    have h2 : (Real.sqrt (1 + t ^ 2)) ^ 3 ≤ (1 + (1 / 2 : ℝ) * t ^ 2) ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsqrt_le t) 3
    have h3 : M * (Real.sqrt (1 + t ^ 2)) ^ 3 ≤ M * (1 + (1 / 2 : ℝ) * t ^ 2) ^ 3 :=
      mul_le_mul_of_nonneg_left h2 hM_nn
    linarith [show M * (1 + (1 / 2 : ℝ) * t ^ 2) ^ 3 =
      M + M * ((3 / 2 : ℝ) * t ^ 2 + (3 / 4 : ℝ) * t ^ 4 + (1 / 8 : ℝ) * t ^ 6) by ring]
  have hfirst : ⟪C u u, w⟫_ℝ = 0 := by
    set a := ⟪C u u, w⟫_ℝ
    set b := ⟪C u w, w⟫_ℝ
    set c := ⟪C w w, w⟫_ℝ
    have hboth : ∀ s : ℝ, 0 < s → s ≤ 1 →
        3 * |a| ≤ s * (3 * |b| + |c| + 3 * M) := by
      intro s hs0 hs1
      have hpos := hpoly2 s
      have hneg := hpoly2 (-s)
      have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
      have hs3_pos : 0 < s ^ 3 := pow_pos hs0 3
      have hs3_le : s ^ 3 ≤ s ^ 2 := by
        have := mul_le_mul_of_nonneg_left hs1 hs2_nn; linarith
      have ht4 : s ^ 4 ≤ s ^ 2 := by
        have hsq1 : s ^ 2 ≤ 1 := by nlinarith
        have := mul_le_mul_of_nonneg_left hsq1 hs2_nn; linarith
      have ht6 : s ^ 6 ≤ s ^ 2 := by
        have h41 : s ^ 4 ≤ 1 := by
          have hsq1 : s ^ 2 ≤ 1 := by nlinarith
          nlinarith
        have := mul_le_mul_of_nonneg_left h41 hs2_nn; linarith
      have hMpart : M * ((3 / 2 : ℝ) * s ^ 2 + (3 / 4 : ℝ) * s ^ 4 + (1 / 8 : ℝ) * s ^ 6) ≤
          3 * M * s ^ 2 := by
        have := mul_le_mul_of_nonneg_left (by linarith : (3 / 2 : ℝ) * s ^ 2 + (3 / 4 : ℝ) * s ^ 4 + (1 / 8 : ℝ) * s ^ 6 ≤ 3 * s ^ 2) hM_nn
        linarith
      have hb : -3 * s ^ 2 * |b| ≤ 3 * s ^ 2 * b := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le b) (by positivity : 0 ≤ 3 * s ^ 2)
        linarith
      have hc_pos : -s ^ 2 * |c| ≤ s ^ 3 * c := by
        have h1 := mul_le_mul_of_nonneg_left (neg_abs_le c) (le_of_lt hs3_pos)
        have h2 := mul_le_mul_of_nonneg_right hs3_le (abs_nonneg c)
        linarith
      have hc_neg : -s ^ 2 * |c| ≤ (-s) ^ 3 * c := by
        have h1 := mul_le_mul_of_nonneg_left (le_abs_self c) (le_of_lt hs3_pos)
        have h2 := mul_le_mul_of_nonneg_right hs3_le (abs_nonneg c)
        have hcube : (-s) ^ 3 * c = -(s ^ 3 * c) := by ring
        linarith
      have hbound_pos : 3 * s * a ≤ s ^ 2 * (3 * |b| + |c| + 3 * M) := by
        have hr : s ^ 2 * (3 * |b| + |c| + 3 * M) = 3 * s ^ 2 * |b| + s ^ 2 * |c| + 3 * M * s ^ 2 := by ring
        linarith
      have hbound_neg : -3 * s * a ≤ s ^ 2 * (3 * |b| + |c| + 3 * M) := by
        have hneg' : 3 * (-s) * a + 3 * s ^ 2 * b + (-s) ^ 3 * c ≤
            M * ((3 / 2 : ℝ) * s ^ 2 + (3 / 4 : ℝ) * s ^ 4 + (1 / 8 : ℝ) * s ^ 6) := by
          have he : (-s) ^ 2 = s ^ 2 ∧ (-s) ^ 4 = s ^ 4 ∧ (-s) ^ 6 = s ^ 6 := by refine ⟨by ring, by ring, by ring⟩
          rw [he.1, he.2.1, he.2.2] at hneg
          exact hneg
        have hr : s ^ 2 * (3 * |b| + |c| + 3 * M) = 3 * s ^ 2 * |b| + s ^ 2 * |c| + 3 * M * s ^ 2 := by ring
        linarith
      have habs_le : s * (3 * |a|) ≤ s * (s * (3 * |b| + |c| + 3 * M)) := by
        have h1 : 3 * s * |a| ≤ s ^ 2 * (3 * |b| + |c| + 3 * M) := by
          rcases le_or_gt 0 a with ha | ha
          · rw [abs_of_nonneg ha]; exact hbound_pos
          · rw [abs_of_neg ha]; linarith
        linarith [show s * (3 * |a|) = 3 * s * |a| by ring,
          show s * (s * (3 * |b| + |c| + 3 * M)) = s ^ 2 * (3 * |b| + |c| + 3 * M) by ring]
      exact le_of_mul_le_mul_left habs_le hs0
    by_contra hne
    have hapos : 0 < |a| := abs_pos.mpr hne
    set K := 3 * |b| + |c| + 3 * M + 1
    have hKpos : 0 < K := by positivity
    set s := min (1 : ℝ) (|a| / K)
    have hs0 : 0 < s := lt_min one_pos (div_pos hapos hKpos)
    have hs1 : s ≤ 1 := min_le_left _ _
    have hs2 : s ≤ |a| / K := min_le_right _ _
    have hb := hboth s hs0 hs1
    have hmul : s * (3 * |b| + |c| + 3 * M) ≤ s * K :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hs0)
    have hsK : s * K ≤ |a| := (le_div_iff₀ hKpos).mp hs2
    linarith
  have hsecond : ⟪C u w, w⟫_ℝ ≤ M / 2 := by
    have h2 : ∀ s : ℝ, 0 < s → s ≤ 1 →
        3 * (⟪C u w, w⟫_ℝ - M / 2) ≤ s * (|⟪C w w, w⟫_ℝ| + M) := by
      intro s hs0 hs1
      have hp := hpoly2 s
      rw [hfirst, mul_zero, zero_add] at hp
      have hs4 : s ^ 4 ≤ s ^ 3 := by
        have := mul_le_mul_of_nonneg_left hs1 (pow_nonneg (le_of_lt hs0) 3)
        linarith
      have hs6 : s ^ 6 ≤ s ^ 3 := by
        have h3 : s ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hs0) hs1
        have := mul_le_mul_of_nonneg_left h3 (pow_nonneg (le_of_lt hs0) 3)
        linarith
      have hMpart : M * ((3 / 4 : ℝ) * s ^ 4 + (1 / 8 : ℝ) * s ^ 6) ≤ M * s ^ 3 :=
        mul_le_mul_of_nonneg_left (by linarith [pow_pos hs0 3]) hM_nn
      have hc : -s ^ 3 * |⟪C w w, w⟫_ℝ| ≤ s ^ 3 * ⟪C w w, w⟫_ℝ := by
        have hna := neg_abs_le ⟪C w w, w⟫_ℝ
        have hs3 : 0 ≤ s ^ 3 := pow_nonneg (le_of_lt hs0) 3
        have := mul_le_mul_of_nonneg_left hna hs3
        linarith
      have hsq : s ^ 2 * (3 * (⟪C u w, w⟫_ℝ - M / 2)) ≤ s ^ 2 * (s * (|⟪C w w, w⟫_ℝ| + M)) := by
        have h1 : s ^ 2 * (3 * (⟪C u w, w⟫_ℝ - M / 2)) =
            3 * s ^ 2 * ⟪C u w, w⟫_ℝ - M * ((3 / 2 : ℝ) * s ^ 2) := by ring
        have h2 : s ^ 2 * (s * (|⟪C w w, w⟫_ℝ| + M)) =
            s ^ 3 * |⟪C w w, w⟫_ℝ| + M * s ^ 3 := by ring
        have h3 : M * ((3 / 2 : ℝ) * s ^ 2 + (3 / 4 : ℝ) * s ^ 4 + (1 / 8 : ℝ) * s ^ 6) =
            M * ((3 / 2 : ℝ) * s ^ 2) + M * ((3 / 4 : ℝ) * s ^ 4 + (1 / 8 : ℝ) * s ^ 6) := by ring
        linarith
      exact le_of_mul_le_mul_left hsq (sq_pos_of_pos hs0)
    by_contra hgt
    push Not at hgt
    set d := ⟪C u w, w⟫_ℝ - M / 2
    have hdpos : 0 < d := sub_pos.mpr hgt
    set K := |⟪C w w, w⟫_ℝ| + M + 1
    have hKpos : 0 < K := by positivity
    set s := min (1 : ℝ) (d / K)
    have hs0 : 0 < s := lt_min one_pos (div_pos hdpos hKpos)
    have hs1 : s ≤ 1 := min_le_left _ _
    have hs2 : s ≤ d / K := min_le_right _ _
    have hb := h2 s hs0 hs1
    have hmul : s * (|⟪C w w, w⟫_ℝ| + M) ≤ s * K :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hs0)
    have hsK : s * K ≤ d := (le_div_iff₀ hKpos).mp hs2
    linarith
  exact ⟨hfirst, hsecond⟩

/-- Maximizer first-order and second-order optimality conditions on a real Hilbert space:
if `u ∈ S_H` attains `⟪C u u, u⟫ = M = sup_{‖w‖=1} ⟪C w w, w⟫`, then `C u u = M • u` and
`⟪C u w, w⟫ ≤ (M / 2) * ‖w‖ ^ 2` for every `w ⊥ u`. -/
theorem cubic_maximizer_first_second_order
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : H → H →L[ℝ] H) (hC : IsSymmetricCubicFamily C)
    {u : H} {M : ℝ} (hu : ‖u‖ = 1) (hMax : ⟪C u u, u⟫_ℝ = M)
    (hSup : ∀ w : H, ‖w‖ = 1 → ⟪C w w, w⟫_ℝ ≤ M) :
    C u u = M • u ∧ ∀ w : H, ⟪u, w⟫_ℝ = 0 → ⟪C u w, w⟫_ℝ ≤ (M / 2 : ℝ) * ‖w‖ ^ 2 := by
  have hineq_unit : ∀ (w : H), ‖w‖ = 1 → ⟪u, w⟫_ℝ = 0 →
      ⟪C u u, w⟫_ℝ = 0 ∧ ⟪C u w, w⟫_ℝ ≤ M / 2 :=
    cubic_maximizer_unit_opt C hC hu hMax hSup
  -- Deduce C u u = M • u and scaling for arbitrary w ⊥ u
  have hCuu : C u u = M • u := by
    apply ext_inner_right ℝ
    intro v
    set v_perp : H := v - ⟪u, v⟫_ℝ • u
    have hv_orth : ⟪u, v_perp⟫_ℝ = 0 := by
      simp only [v_perp, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
      ring
    have hv_perp_zero : ⟪C u u, v_perp⟫_ℝ = 0 := by
      by_cases hvp : v_perp = 0
      · rw [hvp, inner_zero_right]
      have hnp : 0 < ‖v_perp‖ := norm_pos_iff.mpr hvp
      have hunit : ‖‖v_perp‖⁻¹ • v_perp‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hnp)),
            inv_mul_cancel₀ (ne_of_gt hnp)]
      have horth_u : ⟪u, ‖v_perp‖⁻¹ • v_perp⟫_ℝ = 0 := by
        rw [real_inner_smul_right, hv_orth, mul_zero]
      have h0 := (hineq_unit _ hunit horth_u).1
      rw [real_inner_smul_right] at h0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (ne_of_gt hnp))
    have hv_eq : v = ⟪u, v⟫_ℝ • u + v_perp := by simp [v_perp]
    rw [hv_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_left, hMax, hv_perp_zero,
        real_inner_self_eq_norm_sq, hu, hv_orth]
    ring
  refine ⟨hCuu, ?_⟩
  intro w huw
  by_cases hw0 : w = 0
  · simp [hw0]
  have hnp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hunit : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hnp)),
        inv_mul_cancel₀ (ne_of_gt hnp)]
  have horth_u : ⟪u, ‖w‖⁻¹ • w⟫_ℝ = 0 := by
    rw [real_inner_smul_right, huw, mul_zero]
  have hle := (hineq_unit _ hunit horth_u).2
  rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖w‖)
  have hne : ‖w‖ ≠ 0 := ne_of_gt hnp
  have hlhs : ‖w‖ ^ 2 * (‖w‖⁻¹ * (‖w‖⁻¹ * ⟪C u w, w⟫_ℝ)) = ⟪C u w, w⟫_ℝ := by
    field_simp [hne]
  linarith

/-- Helper: Part 1 of `p15_non_hermitian_law` (algebraic decomposition of `J = B₁ - (1/2) C₁`). -/
private theorem non_hermitian_part1
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : H → H →L[ℝ] H) (hC : IsSymmetricCubicFamily C)
    (e₁ : H) (he₁ : ‖e₁‖ = 1)
    (B₁ : H →L[ℝ] H) (hB₁_skew : B₁† = -B₁)
    (hB₁_e₁ : B₁ e₁ = 0) (hC₁_e₁ : C e₁ e₁ = 0)
    (hJ_sq : ∀ w : H, ⟪e₁, w⟫_ℝ = 0 →
      (B₁ - (1 / 2 : ℝ) • C e₁) ((B₁ - (1 / 2 : ℝ) • C e₁) w) = -w) :
    let J := B₁ - (1 / 2 : ℝ) • C e₁
    ∀ w : H, ⟪e₁, w⟫_ℝ = 0 →
      (B₁ * C e₁ + C e₁ * B₁) w = 0 ∧
      (B₁ * B₁ + (1 / 4 : ℝ) • (C e₁ * C e₁)) w = -w ∧
      (J† * J) w = w + (1 / 2 : ℝ) • (C e₁ * C e₁) w + (B₁ * C e₁) w := by
  intro J
  have hC_sa : ∀ v : H, (C v)† = C v := cubic_isSelfAdjoint C hC
  have hJ_adj : J† = -B₁ - (1 / 2 : ℝ) • C e₁ := by
    simp only [J, map_sub, map_smulₛₗ, starRingEnd_apply, star_trivial, hB₁_skew, hC_sa]
  set A := B₁ * B₁ + (1 / 4 : ℝ) • (C e₁ * C e₁)
  set K := B₁ * C e₁ + C e₁ * B₁
  have hJ2_eq : J * J = A - (1 / 2 : ℝ) • K := by
    simp only [J, A, K, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_add, smul_sub]
    norm_num
    abel
  have hA_sa : A† = A := by
    simp only [A, map_add, map_smulₛₗ, starRingEnd_apply, star_trivial,
      adjoint_mul, hB₁_skew, hC_sa]
    simp only [neg_mul, mul_neg, neg_neg]
  have hK_skew : K† = -K := by
    simp only [K, map_add, adjoint_mul, hB₁_skew, hC_sa]
    simp only [mul_neg, neg_mul]
    abel
  have hJ2_e1 : (J * J) e₁ = 0 := by
    change J (J e₁) = 0
    have hJe1 : J e₁ = 0 := by simp [J, hB₁_e₁, hC₁_e₁]
    rw [hJe1, map_zero]
  have hJ2_adj_w : ∀ w : H, ⟪e₁, w⟫_ℝ = 0 → ((J * J)†) w = -w := by
    intro w hw
    apply ext_inner_left ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    set u_perp := u - ⟪e₁, u⟫_ℝ • e₁
    have hu_orth : ⟪e₁, u_perp⟫_ℝ = 0 := by
      simp [u_perp, inner_sub_right, real_inner_smul_right, he₁]
    have hu_eq : u = ⟪e₁, u⟫_ℝ • e₁ + u_perp := by simp [u_perp]
    rw [hu_eq, map_add, map_smul, hJ2_e1, smul_zero, zero_add]
    change ⟪(J * J) u_perp, w⟫_ℝ = ⟪⟪e₁, u⟫_ℝ • e₁ + u_perp, -w⟫_ℝ
    have hjup : (J * J) u_perp = -u_perp := hJ_sq u_perp hu_orth
    rw [hjup, inner_neg_left, inner_neg_right, inner_add_left, real_inner_smul_left, hw,
        mul_zero, zero_add]
  intro w hw
  have h1 : A w - (1 / 2 : ℝ) • K w = -w := by
    have := hJ_sq w hw
    change (J * J) w = -w at this
    rw [hJ2_eq] at this
    simpa using this
  have h2 : A w + (1 / 2 : ℝ) • K w = -w := by
    have := hJ2_adj_w w hw
    rw [hJ2_eq, map_sub, map_smulₛₗ, starRingEnd_apply, star_trivial, hA_sa, hK_skew, smul_neg,
        sub_neg_eq_add] at this
    simpa using this
  have hKw : K w = 0 := by
    have hsub : ((A w + (1 / 2 : ℝ) • K w) - (A w - (1 / 2 : ℝ) • K w)) = 0 := by
      rw [h2, h1, sub_self]
    have hsimp : (A w + (1 / 2 : ℝ) • K w) - (A w - (1 / 2 : ℝ) • K w) = K w := by
      have hhalf : (1 / 2 : ℝ) • K w + (1 / 2 : ℝ) • K w = K w := by
        rw [← add_smul]; norm_num
      conv_rhs => rw [← hhalf]
      abel
    rw [hsimp] at hsub
    exact hsub
  have hAw : A w = -w := by
    rw [hKw, smul_zero, sub_zero] at h1
    exact h1
  have hJtJ : (J† * J) w = w + (1 / 2 : ℝ) • (C e₁ * C e₁) w + (B₁ * C e₁) w := by
    have hexp : J† * J = -(B₁ * B₁) + (1 / 4 : ℝ) • (C e₁ * C e₁) +
        (1 / 2 : ℝ) • (B₁ * C e₁ - C e₁ * B₁) := by
      rw [hJ_adj]
      simp only [J, sub_mul, mul_sub, neg_mul, smul_mul_assoc, mul_smul_comm,
        smul_smul, smul_sub]
      norm_num
      abel
    have hB2w : (B₁ * B₁) w = -w - (1 / 4 : ℝ) • (C e₁ * C e₁) w := by
      have : (B₁ * B₁) w + (1 / 4 : ℝ) • (C e₁ * C e₁) w = -w := hAw
      exact eq_sub_of_add_eq this
    have hCBw : (C e₁ * B₁) w = -(B₁ * C e₁) w := by
      have : (B₁ * C e₁) w + (C e₁ * B₁) w = 0 := hKw
      exact eq_neg_of_add_eq_zero_right this
    have hhalf : (1 / 4 : ℝ) • (C e₁ * C e₁) w + (1 / 4 : ℝ) • (C e₁ * C e₁) w =
        (1 / 2 : ℝ) • (C e₁ * C e₁) w := by
      rw [← add_smul]; norm_num
    have hone : (1 / 2 : ℝ) • ((B₁ * C e₁) w + (B₁ * C e₁) w) = (B₁ * C e₁) w := by
      rw [← two_smul ℝ, smul_smul]; norm_num
    rw [hexp]
    simp only [add_apply, neg_apply, smul_apply, sub_apply]
    rw [hB2w, hCBw, sub_neg_eq_add, hone]
    conv_rhs => rw [← hhalf]
    abel
  exact ⟨hKw, hAw, hJtJ⟩

/-- Helper: Part 2 of `p15_non_hermitian_law` (commuting lift identities). -/
private theorem non_hermitian_part2
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : H → H →L[ℝ] H) (hC : IsSymmetricCubicFamily C)
    (e₁ : H) (B₁ : H →L[ℝ] H) (hB₁_skew : B₁† = -B₁) :
    let J := B₁ - (1 / 2 : ℝ) • C e₁
    ∀ (v : H) (Bv : H →L[ℝ] H), ⟪e₁, v⟫_ℝ = 0 → Bv† = -Bv →
      Bv e₁ - (1 / 2 : ℝ) • C v e₁ = B₁ v - (1 / 2 : ℝ) • C e₁ v →
      opBracket (Bv - (1 / 2 : ℝ) • C v) J + curvatureR v e₁ = 0 →
      Bv e₁ = B₁ v ∧
      opBracket Bv B₁ + (1 / 4 : ℝ) • opBracket (C v) (C e₁) + curvatureR v e₁ = 0 ∧
      opBracket Bv (C e₁) = opBracket B₁ (C v) := by
  intro J v Bv _ hBv_skew hvec hbr
  have hC_sa : ∀ w : H, (C w)† = C w := cubic_isSelfAdjoint C hC
  have hC_sym : ∀ a b : H, C a b = C b a := fun a b =>
    ext_inner_right ℝ fun c => hC.2.2.1 a b c
  have hBe1 : Bv e₁ = B₁ v := by
    rw [hC_sym v e₁] at hvec
    exact sub_left_inj.mp hvec
  set SkewPart := opBracket Bv B₁ + (1 / 4 : ℝ) • opBracket (C v) (C e₁) + curvatureR v e₁
  set SymPart := opBracket Bv (C e₁) - opBracket B₁ (C v)
  have hDecomp : opBracket (Bv - (1 / 2 : ℝ) • C v) J + curvatureR v e₁ =
      SkewPart - (1 / 2 : ℝ) • SymPart := by
    simp only [J, SkewPart, SymPart, opBracket, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_sub]
    norm_num
    abel
  have hSkew_adj : SkewPart† = -SkewPart := by
    have hbr_skew : ∀ (P Q : H →L[ℝ] H), P† = -P → Q† = -Q → (opBracket P Q)† = -opBracket P Q := by
      intro P Q hP hQ
      simp only [opBracket, map_sub, adjoint_mul, hP, hQ, neg_mul, mul_neg, neg_neg]
      abel
    have hbr_sa : ∀ (P Q : H →L[ℝ] H), P† = P → Q† = Q → (opBracket P Q)† = -opBracket P Q := by
      intro P Q hP hQ
      simp only [opBracket, map_sub, adjoint_mul, hP, hQ]
      abel
    simp only [SkewPart, map_add, map_smulₛₗ, starRingEnd_apply, star_trivial,
      hbr_skew Bv B₁ hBv_skew hB₁_skew,
      hbr_sa (C v) (C e₁) (hC_sa v) (hC_sa e₁),
      curvatureR_adjoint v e₁, smul_neg]
    abel
  have hSym_adj : SymPart† = SymPart := by
    have hbr_mix : ∀ (P Q : H →L[ℝ] H), P† = -P → Q† = Q → (opBracket P Q)† = opBracket P Q := by
      intro P Q hP hQ
      simp only [opBracket, map_sub, adjoint_mul, hP, hQ, mul_neg, neg_mul, sub_neg_eq_add]
      abel
    simp only [SymPart, map_sub, hbr_mix Bv (C e₁) hBv_skew (hC_sa e₁),
      hbr_mix B₁ (C v) hB₁_skew (hC_sa v)]
  rw [hDecomp] at hbr
  have hbr_adj : -SkewPart - (1 / 2 : ℝ) • SymPart = 0 := by
    have := congrArg (fun T : H →L[ℝ] H => T†) hbr
    simp only [map_sub, map_smulₛₗ, starRingEnd_apply, star_trivial, map_zero, hSkew_adj,
      hSym_adj] at this
    exact this
  have hSkew0 : SkewPart = 0 := by
    have hsub : (SkewPart - (1 / 2 : ℝ) • SymPart) - (-SkewPart - (1 / 2 : ℝ) • SymPart) = 0 := by
      rw [hbr, hbr_adj, sub_self]
    have h2 : (2 : ℝ) • SkewPart = 0 := by
      rw [two_smul]
      simpa [sub_neg_eq_add] using hsub
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hSym0 : SymPart = 0 := by
    rw [hSkew0, zero_sub, neg_eq_zero] at hbr
    exact (smul_eq_zero.mp hbr).resolve_left (by norm_num)
  exact ⟨hBe1, hSkew0, sub_eq_zero.mp hSym0⟩

/-- **Part II Theorem B2 (Strict Non-Hermitianity of Osculating Inner Products).** -/
theorem p15_non_hermitian_law
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : H → H →L[ℝ] H) (hC : IsSymmetricCubicFamily C)
    (e₁ : H) (he₁ : ‖e₁‖ = 1)
    (B₁ : H →L[ℝ] H) (hB₁_skew : B₁† = -B₁)
    (hB₁_e₁ : B₁ e₁ = 0) (hC₁_e₁ : C e₁ e₁ = 0)
    (hJ_sq : ∀ w : H, ⟪e₁, w⟫_ℝ = 0 →
      (B₁ - (1 / 2 : ℝ) • C e₁) ((B₁ - (1 / 2 : ℝ) • C e₁) w) = -w) :
    let J := B₁ - (1 / 2 : ℝ) • C e₁
    (∀ w : H, ⟪e₁, w⟫_ℝ = 0 →
      (B₁ * C e₁ + C e₁ * B₁) w = 0 ∧
      (B₁ * B₁ + (1 / 4 : ℝ) • (C e₁ * C e₁)) w = -w ∧
      (J† * J) w = w + (1 / 2 : ℝ) • (C e₁ * C e₁) w + (B₁ * C e₁) w) ∧
    (∀ (v : H) (Bv : H →L[ℝ] H), ⟪e₁, v⟫_ℝ = 0 → Bv† = -Bv →
      Bv e₁ - (1 / 2 : ℝ) • C v e₁ = B₁ v - (1 / 2 : ℝ) • C e₁ v →
      opBracket (Bv - (1 / 2 : ℝ) • C v) J + curvatureR v e₁ = 0 →
      Bv e₁ = B₁ v ∧
      opBracket Bv B₁ + (1 / 4 : ℝ) • opBracket (C v) (C e₁) + curvatureR v e₁ = 0 ∧
      opBracket Bv (C e₁) = opBracket B₁ (C v)) ∧
    ((∀ w : H, ⟪e₁, w⟫_ℝ = 0 → ‖J w‖ = ‖w‖) ↔
      (∀ w : H, ⟪e₁, w⟫_ℝ = 0 → C e₁ w = 0)) ∧
    (∀ (u : H) (M : ℝ) (Bu : H →L[ℝ] H),
      ‖u‖ = 1 → 0 < M → ⟪C u u, u⟫_ℝ = M →
      (∀ w : H, ‖w‖ = 1 → ⟪C w w, w⟫_ℝ ≤ M) →
      Bu† = -Bu →
      (⟪e₁, u⟫_ℝ = 0 →
        opBracket (Bu - (1 / 2 : ℝ) • C u) J + curvatureR u e₁ = 0) →
      (∀ w : H, ⟪e₁, w⟫_ℝ = 0 → C e₁ w = 0) → False) := by
  intro J
  have hC_sa : ∀ v : H, (C v)† = C v := cubic_isSelfAdjoint C hC
  have hC_sym : ∀ a b : H, C a b = C b a := fun a b =>
    ext_inner_right ℝ fun c => hC.2.2.1 a b c
  have hJ_adj : J† = -B₁ - (1 / 2 : ℝ) • C e₁ := by
    simp only [J, map_sub, map_smulₛₗ, starRingEnd_apply, star_trivial, hB₁_skew, hC_sa]
  -- Both B₁ and C e₁ preserve e₁^⊥
  have hB₁_orth : ∀ w : H, ⟪e₁, w⟫_ℝ = 0 → ⟪e₁, B₁ w⟫_ℝ = 0 := by
    intro w hw
    have h1 : ⟪e₁, B₁ w⟫_ℝ = ⟪(B₁†) e₁, w⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left B₁ w e₁).symm
    rw [h1, hB₁_skew, neg_apply, hB₁_e₁, neg_zero, inner_zero_left]
  have hC₁_orth : ∀ w : H, ⟪e₁, w⟫_ℝ = 0 → ⟪e₁, C e₁ w⟫_ℝ = 0 := by
    intro w hw
    have h1 : ⟪e₁, C e₁ w⟫_ℝ = ⟪((C e₁)†) e₁, w⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_left (C e₁) w e₁).symm
    rw [h1, hC_sa, hC₁_e₁, inner_zero_left]
  -- Part 1: separate J^2 = -I into skew-adjoint and self-adjoint parts on e₁^⊥
  have hPart1 : ∀ w : H, ⟪e₁, w⟫_ℝ = 0 →
      (B₁ * C e₁ + C e₁ * B₁) w = 0 ∧
      (B₁ * B₁ + (1 / 4 : ℝ) • (C e₁ * C e₁)) w = -w ∧
      (J† * J) w = w + (1 / 2 : ℝ) • (C e₁ * C e₁) w + (B₁ * C e₁) w :=
    non_hermitian_part1 C hC e₁ he₁ B₁ hB₁_skew hB₁_e₁ hC₁_e₁ hJ_sq
  -- Part 2: commuting lift
  have hPart2 : ∀ (v : H) (Bv : H →L[ℝ] H), ⟪e₁, v⟫_ℝ = 0 → Bv† = -Bv →
      Bv e₁ - (1 / 2 : ℝ) • C v e₁ = B₁ v - (1 / 2 : ℝ) • C e₁ v →
      opBracket (Bv - (1 / 2 : ℝ) • C v) J + curvatureR v e₁ = 0 →
      Bv e₁ = B₁ v ∧
      opBracket Bv B₁ + (1 / 4 : ℝ) • opBracket (C v) (C e₁) + curvatureR v e₁ = 0 ∧
      opBracket Bv (C e₁) = opBracket B₁ (C v) :=
    non_hermitian_part2 C hC e₁ B₁ hB₁_skew
  -- Part 3: J isometric on e₁^⊥ ↔ C₁ = 0 on e₁^⊥
  have hPart3 : (∀ w : H, ⟪e₁, w⟫_ℝ = 0 → ‖J w‖ = ‖w‖) ↔
      (∀ w : H, ⟪e₁, w⟫_ℝ = 0 → C e₁ w = 0) := by
    constructor
    · intro hIso w hw
      -- Polarization on e₁^⊥: ⟪J a, J b⟫ = ⟪a, b⟫
      have hPol : ∀ a b : H, ⟪e₁, a⟫_ℝ = 0 → ⟪e₁, b⟫_ℝ = 0 → ⟪J a, J b⟫_ℝ = ⟪a, b⟫_ℝ := by
        intro a b ha hb
        have hab : ⟪e₁, a + b⟫_ℝ = 0 := by rw [inner_add_right, ha, hb, add_zero]
        have h1 : ‖J a + J b‖ ^ 2 = ‖a + b‖ ^ 2 := by
          rw [← map_add, hIso (a + b) hab]
        rw [norm_add_sq_real, norm_add_sq_real, hIso a ha, hIso b hb] at h1
        linarith
      have hJw_orth : ⟪e₁, J w⟫_ℝ = 0 := by
        simp only [J, sub_apply, smul_apply,
          inner_sub_right, real_inner_smul_right, hB₁_orth w hw, hC₁_orth w hw, mul_zero, sub_self]
      have hJe₁ : J e₁ = 0 := by simp [J, hB₁_e₁, hC₁_e₁]
      -- Show (J†) w = -J w by testing against every v : H
      have hJadj_eq : (J†) w = -J w := by
        apply ext_inner_right ℝ
        intro v
        set v_perp := v - ⟪e₁, v⟫_ℝ • e₁
        have hv_orth : ⟪e₁, v_perp⟫_ℝ = 0 := by
          simp [v_perp, inner_sub_right, real_inner_smul_right, he₁]
        have hv_eq : v = ⟪e₁, v⟫_ℝ • e₁ + v_perp := by simp [v_perp]
        rw [hv_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        have he1_lhs : ⟪(J†) w, e₁⟫_ℝ = 0 := by
          rw [ContinuousLinearMap.adjoint_inner_left, hJe₁, inner_zero_right]
        have he1_rhs : ⟪-J w, e₁⟫_ℝ = 0 := by
          rw [inner_neg_left, real_inner_comm, hJw_orth, neg_zero]
        have hperp : ⟪(J†) w, v_perp⟫_ℝ = ⟪-J w, v_perp⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_left, inner_neg_left]
          have hjj : J (J w) = -w := hJ_sq w hw
          have hpol := hPol (J w) v_perp hJw_orth hv_orth
          rw [hjj, inner_neg_left] at hpol
          linarith
        rw [he1_lhs, he1_rhs, hperp]
      -- Since (J†) w = -B₁ w - (1/2) C₁ w and -J w = -B₁ w + (1/2) C₁ w, their difference is C₁ w
      have hdiff : (-J w) - (J†) w = C e₁ w := by
        have hhalf : (1 / 2 : ℝ) • C e₁ w + (1 / 2 : ℝ) • C e₁ w = C e₁ w := by
          rw [← add_smul]; norm_num
        rw [hJ_adj]
        simp only [J, sub_apply, neg_apply, smul_apply]
        conv_rhs => rw [← hhalf]
        abel
      rw [← hdiff, hJadj_eq, sub_self]
    · intro hC1_zero w hw
      have hCw : C e₁ w = 0 := hC1_zero w hw
      have hJw : J w = B₁ w := by
        simp [J, hCw]
      have hB2w : B₁ (B₁ w) = -w := by
        have h1 := (hPart1 w hw).2.1
        change B₁ (B₁ w) + (1 / 4 : ℝ) • C e₁ (C e₁ w) = -w at h1
        rw [hCw, map_zero, smul_zero, add_zero] at h1
        exact h1
      have hsq : ‖J w‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [hJw, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        rw [← ContinuousLinearMap.adjoint_inner_left B₁ w (B₁ w), hB₁_skew,
            neg_apply, hB2w, neg_neg]
      nlinarith [norm_nonneg (J w), norm_nonneg w]
  -- Part 4: double kill at attained positive cubic maximizer u
  have hPart4 : ∀ (u : H) (M : ℝ) (Bu : H →L[ℝ] H),
      ‖u‖ = 1 → 0 < M → ⟪C u u, u⟫_ℝ = M →
      (∀ w : H, ‖w‖ = 1 → ⟪C w w, w⟫_ℝ ≤ M) →
      Bu† = -Bu →
      (⟪e₁, u⟫_ℝ = 0 →
        opBracket (Bu - (1 / 2 : ℝ) • C u) J + curvatureR u e₁ = 0) →
      (∀ w : H, ⟪e₁, w⟫_ℝ = 0 → C e₁ w = 0) → False := by
    intro u M Bu hu hM hMax hSup hBu_skew hBr hC1_orth0
    -- C e₁ = 0 everywhere on H
    have hC1_all : C e₁ = 0 := by
      ext v
      set v_perp := v - ⟪e₁, v⟫_ℝ • e₁
      have hv_orth : ⟪e₁, v_perp⟫_ℝ = 0 := by
        simp [v_perp, inner_sub_right, real_inner_smul_right, he₁]
      have hv_eq : v = ⟪e₁, v⟫_ℝ • e₁ + v_perp := by simp [v_perp]
      rw [hv_eq, map_add, map_smul, hC₁_e₁, smul_zero, zero_add, hC1_orth0 v_perp hv_orth]
      rfl
    have hJ_eq_B1 : J = B₁ := by simp [J, hC1_all]
    -- Maximizer optimality: C u u = M • u and ⟪C u w, w⟫ ≤ (M/2) ‖w‖² for w ⊥ u
    obtain ⟨hCuu, hSec⟩ := cubic_maximizer_first_second_order C hC hu hMax hSup
    -- u ⊥ e₁ since M ⟪u, e₁⟫ = ⟪C u u, e₁⟫ = ⟪C e₁ u, u⟫ = 0
    have he1u : ⟪e₁, u⟫_ℝ = 0 := by
      have h1 : M * ⟪u, e₁⟫_ℝ = 0 := by
        calc M * ⟪u, e₁⟫_ℝ = ⟪M • u, e₁⟫_ℝ := (real_inner_smul_left u e₁ M).symm
          _ = ⟪C u u, e₁⟫_ℝ := by rw [← hCuu]
          _ = ⟪C u e₁, u⟫_ℝ := by rw [hC.2.2.2 u u e₁, real_inner_comm]
          _ = ⟪C e₁ u, u⟫_ℝ := by rw [hC_sym u e₁]
          _ = 0 := by rw [hC1_all, zero_apply, inner_zero_left]
      have hu_e1 : ⟪u, e₁⟫_ℝ = 0 := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hM)
      rwa [real_inner_comm]
    -- Apply commuting bracket and take its self-adjoint part: [C u, B₁] = 0
    have hbr_eq := hBr he1u
    rw [hJ_eq_B1] at hbr_eq
    set SkewP := opBracket Bu B₁ + curvatureR u e₁
    set SymP := opBracket (C u) B₁
    have hDecomp : opBracket (Bu - (1 / 2 : ℝ) • C u) B₁ + curvatureR u e₁ =
        SkewP - (1 / 2 : ℝ) • SymP := by
      simp only [SkewP, SymP, opBracket, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
      abel
    have hSkew_adj : SkewP† = -SkewP := by
      have hbr_skew : (opBracket Bu B₁)† = -opBracket Bu B₁ := by
        simp only [opBracket, map_sub, adjoint_mul, hBu_skew, hB₁_skew, neg_mul, mul_neg, neg_neg]
        abel
      simp only [SkewP, map_add, hbr_skew, curvatureR_adjoint u e₁]
      abel
    have hSym_adj : SymP† = SymP := by
      simp only [SymP, opBracket, map_sub, adjoint_mul, hC_sa u, hB₁_skew,
        neg_mul, mul_neg, sub_neg_eq_add]
      abel
    rw [hDecomp] at hbr_eq
    have hbr_adj : -SkewP - (1 / 2 : ℝ) • SymP = 0 := by
      have := congrArg (fun T : H →L[ℝ] H => T†) hbr_eq
      simp only [map_sub, map_smulₛₗ, starRingEnd_apply, star_trivial, map_zero, hSkew_adj,
        hSym_adj] at this
      exact this
    have hSym0 : SymP = 0 := by
      have hadd : (SkewP - (1 / 2 : ℝ) • SymP) + (-SkewP - (1 / 2 : ℝ) • SymP) = 0 := by
        rw [hbr_eq, hbr_adj, add_zero]
      have hneg : -SymP = 0 := by
        have h1 : (SkewP - (1 / 2 : ℝ) • SymP) + (-SkewP - (1 / 2 : ℝ) • SymP) = -SymP := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_add_add_comm, add_neg_cancel, zero_add,
              ← neg_add, ← add_smul]
          norm_num
        rw [h1] at hadd
        exact hadd
      exact neg_eq_zero.mp hneg
    -- Let w := B₁ u; then ‖w‖ = 1, ⟪u, w⟫ = 0, and C u w = M • w
    set w : H := B₁ u
    have hw_norm : ‖w‖ = 1 := by
      have hIso := hPart3.mpr hC1_orth0 u he1u
      rw [hJ_eq_B1, hu] at hIso
      exact hIso
    have huw : ⟪u, w⟫_ℝ = 0 := by
      have h1 : ⟪u, B₁ u⟫_ℝ = -⟪B₁ u, u⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_left B₁ u u, hB₁_skew,
            neg_apply, inner_neg_left]
      have h2 : ⟪B₁ u, u⟫_ℝ = ⟪u, B₁ u⟫_ℝ := real_inner_comm u (B₁ u)
      show ⟪u, B₁ u⟫_ℝ = 0
      linarith
    have hCuw : C u w = M • w := by
      have hcomm : C u (B₁ u) = B₁ (C u u) := by
        have h0 : (C u * B₁ - B₁ * C u) u = 0 := by rw [← show SymP = C u * B₁ - B₁ * C u from rfl, hSym0]; rfl
        exact sub_eq_zero.mp h0
      rw [show w = B₁ u from rfl, hcomm, hCuu, map_smul]
    have hM_le : M ≤ M / 2 := by
      have hle := hSec w huw
      rw [hCuw, real_inner_smul_left, real_inner_self_eq_norm_sq, hw_norm] at hle
      linarith
    linarith
  exact ⟨hPart1, hPart2, hPart3, hPart4⟩

/-- **Part II Theorem B4 Part A (Hermitian-Projection Factorization & Boundary-Spectrum Kill).** -/
theorem p15_hermitian_projection_kill :
    (∀ {Hpos Uneg : Type u}
      [NormedAddCommGroup Hpos] [InnerProductSpace ℝ Hpos] [CompleteSpace Hpos]
      [NormedAddCommGroup Uneg] [InnerProductSpace ℝ Uneg] [CompleteSpace Uneg]
      (B₁ C₁ : Hpos →L[ℝ] Hpos) (Ineg : Uneg →L[ℝ] Uneg)
      (Btilde Ltilde : Hpos →L[ℝ] Uneg),
      Ineg.comp (Btilde - Ltilde) = (Btilde - Ltilde).comp (B₁ - (1 / 2 : ℝ) • C₁) →
      Ineg.comp (Btilde + Ltilde) = (Btilde + Ltilde).comp (B₁ + (1 / 2 : ℝ) • C₁) →
      Btilde.comp C₁ = (2 : ℝ) • (Ineg.comp Ltilde) - (2 : ℝ) • (Ltilde.comp B₁) ∧
      ∀ z : Hpos, (Btilde - Ltilde) (C₁ z) =
        (2 : ℝ) • Ineg (Ltilde z) - (2 : ℝ) • Ltilde ((B₁ + (1 / 2 : ℝ) • C₁) z)) ∧
    (∀ {U : Type u} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U] [Nontrivial U]
      (M : U →L[ℂ] U) (lam : ℂ),
      lam ∈ frontier (spectrum ℂ M) → ¬ Function.Surjective (M - lam • (1 : U →L[ℂ] U))) := by
  constructor
  · intro Hpos Uneg _ _ _ _ _ _ B₁ C₁ Ineg Btilde Ltilde hSub hAdd
    have hBC : Btilde.comp C₁ = (2 : ℝ) • (Ineg.comp Ltilde) - (2 : ℝ) • (Ltilde.comp B₁) := by
      ext z
      have h1 := congrArg (fun T : Hpos →L[ℝ] Uneg => T z) hAdd
      have h2 := congrArg (fun T : Hpos →L[ℝ] Uneg => T z) hSub
      simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
        map_add, map_sub, map_smul, smul_add, smul_sub] at h1 h2 ⊢
      have hdiff : (Ineg (Btilde z) + Ineg (Ltilde z)) - (Ineg (Btilde z) - Ineg (Ltilde z)) =
          (Btilde (B₁ z) + Ltilde (B₁ z) + ((1 / 2 : ℝ) • Btilde (C₁ z) + (1 / 2 : ℝ) • Ltilde (C₁ z))) -
          (Btilde (B₁ z) - Ltilde (B₁ z) - ((1 / 2 : ℝ) • Btilde (C₁ z) - (1 / 2 : ℝ) • Ltilde (C₁ z))) := by
        rw [h1, h2]
      have hlhs : (Ineg (Btilde z) + Ineg (Ltilde z)) - (Ineg (Btilde z) - Ineg (Ltilde z)) =
          (2 : ℝ) • Ineg (Ltilde z) := by
        rw [two_smul]; abel
      have hrhs :
          (Btilde (B₁ z) + Ltilde (B₁ z) + ((1 / 2 : ℝ) • Btilde (C₁ z) + (1 / 2 : ℝ) • Ltilde (C₁ z))) -
          (Btilde (B₁ z) - Ltilde (B₁ z) - ((1 / 2 : ℝ) • Btilde (C₁ z) - (1 / 2 : ℝ) • Ltilde (C₁ z))) =
          Btilde (C₁ z) + (2 : ℝ) • Ltilde (B₁ z) := by
        have hhalf : (1 / 2 : ℝ) • Btilde (C₁ z) + (1 / 2 : ℝ) • Btilde (C₁ z) = Btilde (C₁ z) := by
          rw [← add_smul]; norm_num
        conv_rhs => rw [two_smul, ← hhalf]
        abel
      rw [hlhs, hrhs] at hdiff
      exact eq_sub_of_add_eq hdiff.symm
    refine ⟨hBC, ?_⟩
    intro z
    have hz := congrArg (fun T : Hpos →L[ℝ] Uneg => T z) hBC
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      smul_apply, add_apply, map_add, map_smul] at hz ⊢
    rw [hz, smul_add, smul_smul]
    norm_num
    abel
  · -- Part 2: Boundary-spectrum non-surjectivity on any nontrivial complex Banach space
    intro U _ _ _ _ M lam hfront hSurj
    set T : U →L[ℂ] U := M - lam • 1
    -- Step 1: Open Mapping Theorem gives c > 0 with preimage norm bound ‖x‖ ≤ c * ‖y‖
    have hOpen : IsOpen (T '' Metric.ball (0 : U) 1) :=
      T.isOpenMap hSurj _ Metric.isOpen_ball
    have h0mem : (0 : U) ∈ T '' Metric.ball (0 : U) 1 :=
      ⟨0, Metric.mem_ball_self zero_lt_one, map_zero T⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hOpen 0 h0mem
    set c : ℝ := 2 / r
    have hc_pos : 0 < c := by positivity
    have hPreimage : ∀ y : U, ∃ x : U, T x = y ∧ ‖x‖ ≤ c * ‖y‖ := by
      intro y
      by_cases hy : y = 0
      · exact ⟨0, by simp [hy], by simp [hy]⟩
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      set α : ℝ := r / (2 * ‖y‖)
      have hα_pos : 0 < α := by positivity
      set y' : U := (α : ℂ) • y
      have hy'_ball : y' ∈ Metric.ball (0 : U) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt hα_pos)]
        have hcalc : α * ‖y‖ = r / 2 := by
          dsimp [α]; field_simp [ne_of_gt hyn]
        linarith
      obtain ⟨x', hx'_ball, hx'_eq⟩ := hr_sub hy'_ball
      have hx'_lt : ‖x'‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx'_ball
      set x : U := ((α⁻¹ : ℝ) : ℂ) • x'
      refine ⟨x, ?_, ?_⟩
      · simp only [x, map_smul, hx'_eq, y', smul_smul]
        have hmul : ((α⁻¹ : ℝ) : ℂ) * (α : ℂ) = 1 := by
          exact_mod_cast inv_mul_cancel₀ (ne_of_gt hα_pos)
        rw [hmul, one_smul]
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hα_pos))]
        have hα_inv : α⁻¹ = c * ‖y‖ := by
          dsimp [α, c]; field_simp [ne_of_gt hr_pos, ne_of_gt hyn]
        rw [hα_inv]
        nlinarith [mul_nonneg (le_of_lt hc_pos) (norm_nonneg y)]
    -- Step 2: Dual lower bound ‖φ‖ ≤ c * ‖φ.comp T‖ for all φ : StrongDual ℂ U
    have hDualLower : ∀ φ : StrongDual ℂ U, ‖φ‖ ≤ c * ‖φ.comp T‖ := by
      intro φ
      refine ContinuousLinearMap.opNorm_le_bound φ (mul_nonneg (le_of_lt hc_pos) (norm_nonneg _)) ?_
      intro y
      obtain ⟨x, hx_eq, hx_norm⟩ := hPreimage y
      calc ‖φ y‖ = ‖(φ.comp T) x‖ := by simp [hx_eq]
        _ ≤ ‖φ.comp T‖ * ‖x‖ := (φ.comp T).le_opNorm x
        _ ≤ ‖φ.comp T‖ * (c * ‖y‖) := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
        _ = c * ‖φ.comp T‖ * ‖y‖ := by ring
    -- Step 3: Pick μ ∉ spectrum ℂ M with ‖μ - lam‖ < 1 / (2 * c)
    have hlam_spec : lam ∈ spectrum ℂ M := (spectrum.isClosed M).frontier_subset hfront
    have hlam_cl : lam ∈ closure (spectrum ℂ M)ᶜ := by
      simpa [frontier, closure_compl] using hfront.2
    have hball_ne : (Metric.ball lam (1 / (2 * c)) ∩ (spectrum ℂ M)ᶜ).Nonempty :=
      Metric.mem_closure_iff.mp hlam_cl (1 / (2 * c)) (by positivity) |>.imp fun μ hμ =>
        ⟨Metric.mem_ball'.mpr hμ.2, hμ.1⟩
    obtain ⟨μ, hμ_ball, hμ_not_spec⟩ := hball_ne
    have hμ_dist : ‖μ - lam‖ < 1 / (2 * c) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hμ_ball
    -- S := M - μ • 1 is a unit
    have hS_unit : IsUnit (M - μ • (1 : U →L[ℂ] U)) := by
      have h1 : IsUnit (algebraMap ℂ (U →L[ℂ] U) μ - M) := by
        simpa [spectrum.mem_iff] using hμ_not_spec
      have h2 : M - μ • (1 : U →L[ℂ] U) = -(algebraMap ℂ (U →L[ℂ] U) μ - M) := by
        rw [Algebra.algebraMap_eq_smul_one, neg_sub]
      rw [h2]
      exact h1.neg
    obtain ⟨uS, huS⟩ := hS_unit
    set R : U →L[ℂ] U := ((uS⁻¹ : (U →L[ℂ] U)ˣ) : U →L[ℂ] U)
    have hRS : R * (M - μ • 1) = 1 := by
      rw [← huS]; exact uS.inv_mul
    -- Step 4: Bound ‖φ.comp R‖ ≤ 2 * c * ‖φ‖ for all φ, then ‖R‖ ≤ 2 * c via Hahn-Banach
    have hDualR : ∀ φ : StrongDual ℂ U, ‖φ.comp R‖ ≤ 2 * c * ‖φ‖ := by
      intro φ
      have hcomp : (φ.comp R).comp T = φ + (μ - lam) • (φ.comp R) := by
        ext x
        have hT_eq : T = (M - μ • 1) + (μ - lam) • 1 := by
          simp only [T, sub_smul]; abel
        have hRT : R * T = 1 + (μ - lam) • R := by
          rw [hT_eq, mul_add, hRS, mul_smul_comm, mul_one]
        have h1 : ((φ.comp R).comp T) x = φ ((R * T) x) := rfl
        rw [h1, hRT]
        simp [add_apply, smul_apply]
      have hle := hDualLower (φ.comp R)
      rw [hcomp] at hle
      have htri : ‖φ + (μ - lam) • (φ.comp R)‖ ≤ ‖φ‖ + ‖μ - lam‖ * ‖φ.comp R‖ := by
        calc ‖φ + (μ - lam) • (φ.comp R)‖
            ≤ ‖φ‖ + ‖(μ - lam) • (φ.comp R)‖ := norm_add_le _ _
          _ = ‖φ‖ + ‖μ - lam‖ * ‖φ.comp R‖ := by rw [norm_smul]
      have hc_mul : c * ‖μ - lam‖ ≤ 1 / 2 := by
        have hlt : c * ‖μ - lam‖ < c * (1 / (2 * c)) := mul_lt_mul_of_pos_left hμ_dist hc_pos
        have hsimp : c * (1 / (2 * c)) = 1 / 2 := by field_simp [ne_of_gt hc_pos]
        linarith
      have h1 : ‖φ.comp R‖ ≤ c * ‖φ‖ + (c * ‖μ - lam‖) * ‖φ.comp R‖ := by
        have := mul_le_mul_of_nonneg_left htri (le_of_lt hc_pos)
        linarith
      nlinarith [norm_nonneg (φ.comp R)]
    have hR_norm : ‖R‖ ≤ 2 * c := by
      refine ContinuousLinearMap.opNorm_le_bound R (by positivity) ?_
      intro y
      obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector' ℂ (R y)
      calc ‖R y‖ = ‖φ (R y)‖ := by rw [hφ_eq]; simp
        _ = ‖(φ.comp R) y‖ := rfl
        _ ≤ ‖φ.comp R‖ * ‖y‖ := (φ.comp R).le_opNorm y
        _ ≤ (2 * c * ‖φ‖) * ‖y‖ := mul_le_mul_of_nonneg_right (hDualR φ) (norm_nonneg y)
        _ = 2 * c * ‖y‖ := by rw [hφ_norm, mul_one]
    -- Step 5: ‖T - uS‖ = ‖(μ - lam) • 1‖ < ‖R‖⁻¹ ⇒ T is a unit, contradicting lam ∈ spectrum ℂ M
    have hR_pos : 0 < ‖R‖ := Units.norm_pos uS⁻¹
    have hdiff_lt : ‖T - (uS : U →L[ℂ] U)‖ < ‖R‖⁻¹ := by
      have hTsub : T - (uS : U →L[ℂ] U) = (μ - lam) • (1 : U →L[ℂ] U) := by
        rw [huS]; simp only [T, sub_smul]; abel
      rw [hTsub, norm_smul, norm_one, mul_one]
      have hinv : 1 / (2 * c) ≤ ‖R‖⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hR_pos hR_norm
      exact lt_of_lt_of_le hμ_dist hinv
    have hT_unit : IsUnit T := (uS.ofNearby T hdiff_lt).isUnit
    have hlam_not_spec : lam ∉ spectrum ℂ M := by
      rw [spectrum.mem_iff, not_not]
      have hEq : algebraMap ℂ (U →L[ℂ] U) lam - M = -T := by
        rw [Algebra.algebraMap_eq_smul_one]; simp only [T]; abel
      rw [hEq]
      exact hT_unit.neg
    exact hlam_not_spec hlam_spec

end NonHermitianLaw

end MicrotransitiveBanachSpacesAreHilbert.Problem15

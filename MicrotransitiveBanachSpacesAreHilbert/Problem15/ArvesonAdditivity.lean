/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.SpectralProjection
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

/-!
# Pure-Kernel Proof of `ArvesonSpectralSubspaceAdditivity` (`C11b`)

Proves `arvesonSpectralSubspaceAdditivity_pure : ArvesonSpectralSubspaceAdditivity.{u}` in
pure-kernel Lean 4 using zero external citations, zero Fourier inversion, and zero distribution
theory, combining our pure-kernel spectral projection theorem (`spectralProjectionSelfAdjoint_pure`,
`C12`) with compactness of the difference interval `[c - b, d - a]`:

1. For self-adjoint `A` and orthogonal projections `P₁, P₂` commuting with `A` localizing `A` to
   `[a, b]` and `[c, d]` with `[s, t]` disjoint from `[c - b, d - a]` (`t + b < c ∨ d < s + a`),
   handle degenerate empty ranges (`a > b` or `c > d`) directly (`P₁ = 0` or `P₂ = 0`).
2. Every `ω ∈ [c - b, d - a]` lies outside `arvesonSpec A B ⊆ [s, t]`, so there exists
   `f_ω ∈ L¹(ℝ)` with `bochnerAdConvC A f_ω B = 0` and `fourierComplex f_ω ω ≠ 0`. By dominated
   convergence, `fourierComplex f_ω` is continuous and the `L¹` tail outside `[-T_ω, T_ω]` tends
   to `0` as `T_ω → ∞`.
3. Cover the compact interval `[c - b, d - a]` by finitely many open neighborhoods where
   `‖fourierComplex f_ω ξ‖ > ‖fourierComplex f_ω ω‖ / 2`, and take the finite minimum `η > 0` of
   the corresponding localization tolerances.
4. Using `spectralProjectionSelfAdjoint_pure`, partition `P₁ = ∑ Q_j` and `P₂ = ∑ R_k` into
   commuting orthogonal spectral subprojections with centers `λ₁ j ∈ [a, b]`, `λ₂ k ∈ [c, d]`
   satisfying `‖(A - λ₁ j) Q_j‖ ≤ η` and `‖(A - λ₂ k) R_k‖ ≤ η` (via the polarization Rayleigh
   norm bound for self-adjoint operators).
5. For each pair `(k, j)`, pull `R_k * (_) * Q_j` inside `bochnerAdConvC A f_ω B = 0` for a cover
   member `ω` covering `λ₂ k - λ₁ j`, split the integral integrand by the pointwise bound on
   `|τ| ≤ T_ω` vs `|τ| > T_ω`, and conclude `‖R_k * B * Q_j‖ = 0`. Summing gives `P₂ * B * P₁ = 0`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology MeasureTheory
open scoped InnerProductSpace InnerProduct

universe u

/-! ## 1. Self-Adjoint Algebra and Rayleigh Norm Bound -/

section SelfAdjointAlgebra

private theorem adj_one_c {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    ContinuousLinearMap.adjoint (1 : H →L[ℂ] H) = 1 := by
  apply ContinuousLinearMap.ext; intro x
  apply ext_inner_right ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_left]; rfl

private theorem adj_mul_c {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S T : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (S * T) =
      ContinuousLinearMap.adjoint T * ContinuousLinearMap.adjoint S := by
  apply ContinuousLinearMap.ext; intro x
  apply ext_inner_right ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

private theorem adj_pow_c {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : ContinuousLinearMap.adjoint A = A) (n : ℕ) :
    ContinuousLinearMap.adjoint (A ^ n) = A ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact adj_one_c
  | succ m ih =>
    rw [pow_succ, adj_mul_c, hA, ih]
    exact (Commute.pow_right (Commute.refl A) m).eq

private theorem re_ofReal_mul_c (r : ℝ) (z : ℂ) :
    RCLike.re ((r : ℂ) * z) = r * RCLike.re z := by
  change ((r : ℂ) * z).re = r * z.re
  simp [Complex.mul_re]

private theorem adj_real_smul_c {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (r : ℝ) (S : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint ((r : ℂ) • S) = (r : ℂ) • ContinuousLinearMap.adjoint S := by
  apply ContinuousLinearMap.ext; intro x
  apply ext_inner_right ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, smul_apply,
    inner_smul_right, inner_smul_left, Complex.conj_ofReal,
    ← ContinuousLinearMap.adjoint_inner_left]

/-- An orthogonal projection (`Q * Q = Q`, `Q† = Q`) is contractive: `‖Q v‖ ≤ ‖v‖`. -/
private theorem norm_proj_le {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : H →L[ℂ] H} (hQ2 : Q * Q = Q) (hQsa : ContinuousLinearMap.adjoint Q = Q) (v : H) :
    ‖Q v‖ ≤ ‖v‖ := by
  have hQ2v : Q (Q v) = Q v := congrArg (fun L : H →L[ℂ] H => L v) hQ2
  have horth : ⟪Q v, v - Q v⟫_ℂ = 0 := by
    rw [inner_sub_right]
    have h1 : ⟪Q v, Q v⟫_ℂ = ⟪Q v, v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hQsa, hQ2v]
    rw [h1, sub_self]
  have hpyth : ‖v‖ ^ 2 = ‖Q v‖ ^ 2 + ‖v - Q v‖ ^ 2 := by
    have hv : v = Q v + (v - Q v) := by abel
    conv_lhs => rw [hv]
    rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
  have hsq : ‖Q v‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v - Q v‖]
  nlinarith [norm_nonneg (Q v), norm_nonneg v]

/-- Rayleigh quotient operator-norm bound for a self-adjoint operator on a complex Hilbert space:
if `D† = D` and `|Re ⟪D v, v⟫| ≤ η * ‖v‖ ^ 2` for all `v`, then `‖D‖ ≤ η`. -/
private theorem opNorm_le_of_re_inner_le {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : H →L[ℂ] H} {η : ℝ} (hη : 0 ≤ η)
    (hDsa : ContinuousLinearMap.adjoint D = D)
    (hray : ∀ v : H, |RCLike.re ⟪D v, v⟫_ℂ| ≤ η * ‖v‖ ^ 2) :
    ‖D‖ ≤ η := by
  refine ContinuousLinearMap.opNorm_le_bound D hη fun x => ?_
  by_cases hDx : D x = 0
  · rw [hDx, norm_zero]; exact mul_nonneg hη (norm_nonneg x)
  have hDx_pos : 0 < ‖D x‖ := norm_pos_iff.mpr hDx
  have hx_ne : x ≠ 0 := fun hx0 => hDx (by rw [hx0, map_zero])
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  set r : ℝ := ‖x‖ / ‖D x‖
  have hr_pos : 0 < r := div_pos hx_pos hDx_pos
  set y : H := (r : ℂ) • D x
  have hy_def : y = (r : ℂ) • D x := rfl
  have hy_norm : ‖y‖ = ‖x‖ := by
    rw [hy_def, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    dsimp [r]
    exact div_mul_cancel₀ ‖x‖ hDx_pos.ne'
  have hinner_xy : RCLike.re ⟪D x, y⟫_ℂ = ‖x‖ * ‖D x‖ := by
    rw [hy_def, inner_smul_right, re_ofReal_mul_c,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    dsimp [r]
    field_simp [hDx_pos.ne']
  have hsym : RCLike.re ⟪D y, x⟫_ℂ = RCLike.re ⟪D x, y⟫_ℂ := by
    have h1 : ⟪D y, x⟫_ℂ = starRingEnd ℂ ⟪D x, y⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hDsa, inner_conj_symm]
    rw [h1, RCLike.conj_re]
  have hpol : 4 * RCLike.re ⟪D x, y⟫_ℂ =
      RCLike.re ⟪D (x + y), x + y⟫_ℂ - RCLike.re ⟪D (x - y), x - y⟫_ℂ := by
    have hadd : RCLike.re ⟪D (x + y), x + y⟫_ℂ =
        RCLike.re ⟪D x, x⟫_ℂ + RCLike.re ⟪D x, y⟫_ℂ + RCLike.re ⟪D y, x⟫_ℂ +
          RCLike.re ⟪D y, y⟫_ℂ := by
      simp only [map_add, inner_add_left, inner_add_right]
      ring
    have hsub : RCLike.re ⟪D (x - y), x - y⟫_ℂ =
        RCLike.re ⟪D x, x⟫_ℂ - RCLike.re ⟪D x, y⟫_ℂ - RCLike.re ⟪D y, x⟫_ℂ +
          RCLike.re ⟪D y, y⟫_ℂ := by
      simp only [map_sub, inner_sub_left, inner_sub_right]
      ring
    linarith
  have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have h1 := norm_add_sq (𝕜 := ℂ) x y
    have h2 := norm_sub_sq (𝕜 := ℂ) x y
    rw [hy_norm] at h1 h2
    linarith
  have hle1 : RCLike.re ⟪D (x + y), x + y⟫_ℂ ≤ η * ‖x + y‖ ^ 2 :=
    (le_abs_self _).trans (hray (x + y))
  have hle2 : -RCLike.re ⟪D (x - y), x - y⟫_ℂ ≤ η * ‖x - y‖ ^ 2 :=
    (neg_le_abs _).trans (hray (x - y))
  have h4 : 4 * (‖x‖ * ‖D x‖) ≤ 4 * (η * ‖x‖ ^ 2) := by
    calc 4 * (‖x‖ * ‖D x‖) = 4 * RCLike.re ⟪D x, y⟫_ℂ := by rw [hinner_xy]
      _ = RCLike.re ⟪D (x + y), x + y⟫_ℂ + (-RCLike.re ⟪D (x - y), x - y⟫_ℂ) := by linarith
      _ ≤ η * ‖x + y‖ ^ 2 + η * ‖x - y‖ ^ 2 := add_le_add hle1 hle2
      _ = η * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by ring
      _ = 4 * (η * ‖x‖ ^ 2) := by rw [hpar]; ring
  nlinarith

end SelfAdjointAlgebra

/-! ## 2. Unitary Exponentials and Perturbation Bounds -/

section UnitaryExp

private theorem exp_add_comm_c {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {X Y : H →L[ℂ] H} (hXY : Commute X Y) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hXY
    ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top X 0)
    ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top Y 0)

private theorem exp_smul_one_c {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (z : ℂ) :
    NormedSpace.exp (z • (1 : H →L[ℂ] H)) = Complex.exp z • (1 : H →L[ℂ] H) := by
  have hL : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * z ^ n) • (1 : H →L[ℂ] H))
      (NormedSpace.exp (z • (1 : H →L[ℂ] H))) := by
    have h0 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (z • (1 : H →L[ℂ] H))
    refine h0.congr_fun fun n => ?_
    rw [NormedSpace.expSeries_apply_eq, smul_pow, one_pow, smul_smul]
  have hC : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * z ^ n) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    have h0 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) z
    refine h0.congr_fun fun n => ?_
    rw [NormedSpace.expSeries_apply_eq, smul_eq_mul]
  have hR : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * z ^ n) • (1 : H →L[ℂ] H))
      (Complex.exp z • (1 : H →L[ℂ] H)) :=
    hC.smul_const (1 : H →L[ℂ] H)
  exact hL.unique hR

private theorem adj_exp_i_real_smul {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : H →L[ℂ] H} (hEsa : ContinuousLinearMap.adjoint E = E) (τ : ℝ) :
    ContinuousLinearMap.adjoint (NormedSpace.exp (((τ : ℂ) * Complex.I) • E)) =
      NormedSpace.exp (((-τ : ℂ) * Complex.I) • E) := by
  have hHas1 : HasSum
      (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * ((τ : ℂ) * Complex.I) ^ n) • E ^ n)
      (NormedSpace.exp (((τ : ℂ) * Complex.I) • E)) := by
    have h0 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (((τ : ℂ) * Complex.I) • E)
    refine h0.congr_fun fun n => ?_
    rw [NormedSpace.expSeries_apply_eq, smul_pow, smul_smul]
  have hHas2 : HasSum
      (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * ((-τ : ℂ) * Complex.I) ^ n) • E ^ n)
      (NormedSpace.exp (((-τ : ℂ) * Complex.I) • E)) := by
    have h0 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (((-τ : ℂ) * Complex.I) • E)
    refine h0.congr_fun fun n => ?_
    rw [NormedSpace.expSeries_apply_eq, smul_pow, smul_smul]
  apply ContinuousLinearMap.ext; intro x
  apply ext_inner_right ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h1y : HasSum
      (fun n : ℕ => (((n.factorial : ℂ)⁻¹ * ((τ : ℂ) * Complex.I) ^ n) • E ^ n) y)
      (NormedSpace.exp (((τ : ℂ) * Complex.I) • E) y) :=
    hHas1.map (ContinuousLinearMap.apply ℂ H y) (ContinuousLinearMap.apply ℂ H y).continuous
  have hR : HasSum
      (fun n : ℕ => ⟪x, (((n.factorial : ℂ)⁻¹ * ((τ : ℂ) * Complex.I) ^ n) • E ^ n) y⟫_ℂ)
      ⟪x, NormedSpace.exp (((τ : ℂ) * Complex.I) • E) y⟫_ℂ :=
    h1y.map (innerSL ℂ x) (innerSL ℂ x).continuous
  have h2x : HasSum
      (fun n : ℕ => (((n.factorial : ℂ)⁻¹ * ((-τ : ℂ) * Complex.I) ^ n) • E ^ n) x)
      (NormedSpace.exp (((-τ : ℂ) * Complex.I) • E) x) :=
    hHas2.map (ContinuousLinearMap.apply ℂ H x) (ContinuousLinearMap.apply ℂ H x).continuous
  have hL : HasSum
      (fun n : ℕ => ⟪(((n.factorial : ℂ)⁻¹ * ((-τ : ℂ) * Complex.I) ^ n) • E ^ n) x, y⟫_ℂ)
      ⟪NormedSpace.exp (((-τ : ℂ) * Complex.I) • E) x, y⟫_ℂ := by
    have ha : HasSum
        (fun n : ℕ => ⟪y, (((n.factorial : ℂ)⁻¹ * ((-τ : ℂ) * Complex.I) ^ n) • E ^ n) x⟫_ℂ)
        ⟪y, NormedSpace.exp (((-τ : ℂ) * Complex.I) • E) x⟫_ℂ :=
      h2x.map (innerSL ℂ y) (innerSL ℂ y).continuous
    have hb : HasSum
        (fun n : ℕ => starRingEnd ℂ
          ⟪y, (((n.factorial : ℂ)⁻¹ * ((-τ : ℂ) * Complex.I) ^ n) • E ^ n) x⟫_ℂ)
        (starRingEnd ℂ ⟪y, NormedSpace.exp (((-τ : ℂ) * Complex.I) • E) x⟫_ℂ) :=
      ha.map (starRingEnd ℂ) continuous_star
    simpa only [inner_conj_symm] using hb
  have hterm :
      (fun n : ℕ => ⟪x, (((n.factorial : ℂ)⁻¹ * ((τ : ℂ) * Complex.I) ^ n) • E ^ n) y⟫_ℂ) =
      fun n : ℕ => ⟪(((n.factorial : ℂ)⁻¹ * ((-τ : ℂ) * Complex.I) ^ n) • E ^ n) x, y⟫_ℂ := by
    ext n
    simp only [smul_apply, inner_smul_right, inner_smul_left]
    have hconj : starRingEnd ℂ ((n.factorial : ℂ)⁻¹ * ((-τ : ℂ) * Complex.I) ^ n) =
        (n.factorial : ℂ)⁻¹ * ((τ : ℂ) * Complex.I) ^ n := by
      rw [map_mul, map_inv₀, map_natCast, map_pow, map_mul, map_neg, Complex.conj_ofReal,
        Complex.conj_I]
      ring
    rw [hconj, ← ContinuousLinearMap.adjoint_inner_left, adj_pow_c hEsa n]
  rw [hterm] at hR
  exact hR.unique hL

private theorem norm_exp_i_real_smul_le_one {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : H →L[ℂ] H} (hEsa : ContinuousLinearMap.adjoint E = E) (τ : ℝ) :
    ‖NormedSpace.exp (((τ : ℂ) * Complex.I) • E)‖ ≤ 1 := by
  have hcancel : NormedSpace.exp (((-τ : ℂ) * Complex.I) • E) *
      NormedSpace.exp (((τ : ℂ) * Complex.I) • E) = 1 := by
    have hcomm : Commute (((-τ : ℂ) * Complex.I) • E) (((τ : ℂ) * Complex.I) • E) :=
      (Commute.refl E).smul_left _ |>.smul_right _
    rw [← exp_add_comm_c hcomm, ← add_smul]
    have h0 : (-τ : ℂ) * Complex.I + (τ : ℂ) * Complex.I = 0 := by ring
    rw [h0, zero_smul, NormedSpace.exp_zero]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hsq : ‖NormedSpace.exp (((τ : ℂ) * Complex.I) • E) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right, adj_exp_i_real_smul hEsa τ]
    have hv : NormedSpace.exp (((-τ : ℂ) * Complex.I) • E)
        (NormedSpace.exp (((τ : ℂ) * Complex.I) • E) v) = v := by
      have h1 := congrArg (fun L : H →L[ℂ] H => L v) hcancel
      simpa [mul_apply_eq_comp, one_apply_eq_self] using h1
    rw [hv, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  nlinarith [norm_nonneg (NormedSpace.exp (((τ : ℂ) * Complex.I) • E) v), norm_nonneg v]

/-- First-order remainder bound `‖exp X - 1‖ ≤ ‖X‖ * Real.exp ‖X‖` in `H →L[ℂ] H`. -/
private theorem norm_exp_sub_one_le {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (X : H →L[ℂ] H) :
    ‖NormedSpace.exp X - 1‖ ≤ ‖X‖ * Real.exp ‖X‖ := by
  have hHas : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) (NormedSpace.exp X) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) X
  have hTail : HasSum (fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹) • X ^ (k + 1))
      (NormedSpace.exp X - 1) := by
    have hsplit := (hasSum_nat_add_iff' 1).mpr hHas
    simpa [Finset.sum_range_one, Nat.factorial_zero, pow_zero] using hsplit
  have hReal : HasSum (fun k : ℕ => ‖X‖ ^ (k + 1) / ((k + 1).factorial : ℝ))
      (Real.exp ‖X‖ - 1) := by
    have h0 : HasSum (fun n : ℕ => ‖X‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖X‖) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ‖X‖
    have hsplit := (hasSum_nat_add_iff' 1).mpr h0
    simpa [Finset.sum_range_one, Nat.factorial_zero, pow_zero] using hsplit
  have hterm : ∀ k : ℕ, ‖(((k + 1).factorial : ℂ)⁻¹) • X ^ (k + 1)‖ ≤
      ‖X‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.succ_pos k)) (by positivity)
  have hnorm_sum : Summable (fun k : ℕ => ‖(((k + 1).factorial : ℂ)⁻¹) • X ^ (k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hReal.summable
  have hle_exp : ‖NormedSpace.exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := by
    calc ‖NormedSpace.exp X - 1‖
        = ‖∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) • X ^ (k + 1)‖ := by rw [hTail.tsum_eq]
      _ ≤ ∑' k : ℕ, ‖(((k + 1).factorial : ℂ)⁻¹) • X ^ (k + 1)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, ‖X‖ ^ (k + 1) / ((k + 1).factorial : ℝ) :=
          hnorm_sum.tsum_le_tsum hterm hReal.summable
      _ = Real.exp ‖X‖ - 1 := hReal.tsum_eq
  have hexp_bound : Real.exp ‖X‖ - 1 ≤ ‖X‖ * Real.exp ‖X‖ := by
    have h1 : 1 - ‖X‖ ≤ Real.exp (-‖X‖) := by
      have := Real.add_one_le_exp (-‖X‖)
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ‖X‖).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  exact hle_exp.trans hexp_bound

/-- For `0 ≤ x ≤ 1 / 2`, `Real.exp x ≤ 2` (from `1 - x ≤ exp(-x)`). -/
private theorem real_exp_le_two_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hhalf : (1 / 2 : ℝ) * Real.exp x ≤ (1 - x) * Real.exp x :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos x).le
  linarith

private theorem continuous_exp_i_real_smul {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {E : H →L[ℂ] H} (hEsa : ContinuousLinearMap.adjoint E = E) :
    Continuous (fun τ : ℝ => NormedSpace.exp (((τ : ℂ) * Complex.I) • E)) := by
  rw [Metric.continuous_iff]
  intro τ₀ ε hε
  set M : ℝ := ‖E‖ * Real.exp ‖E‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun τ hτ => ?_⟩
  rw [Real.dist_eq] at hτ
  have hdiff_le1 : |τ - τ₀| ≤ 1 := le_of_lt (lt_of_lt_of_le hτ (min_le_left _ _))
  have hdiff_lt : |τ - τ₀| < ε / M := lt_of_lt_of_le hτ (min_le_right _ _)
  have hsplit : NormedSpace.exp (((τ : ℂ) * Complex.I) • E) =
      NormedSpace.exp (((τ₀ : ℂ) * Complex.I) • E) *
        NormedSpace.exp ((((τ - τ₀ : ℝ) : ℂ) * Complex.I) • E) := by
    have hcomm : Commute (((τ₀ : ℂ) * Complex.I) • E) ((((τ - τ₀ : ℝ) : ℂ) * Complex.I) • E) :=
      (Commute.refl E).smul_left _ |>.smul_right _
    rw [← exp_add_comm_c hcomm, ← add_smul]
    congr 2
    push_cast; ring
  rw [dist_eq_norm, hsplit]
  have hfac : NormedSpace.exp (((τ₀ : ℂ) * Complex.I) • E) *
      NormedSpace.exp ((((τ - τ₀ : ℝ) : ℂ) * Complex.I) • E) -
      NormedSpace.exp (((τ₀ : ℂ) * Complex.I) • E) =
      NormedSpace.exp (((τ₀ : ℂ) * Complex.I) • E) *
        (NormedSpace.exp ((((τ - τ₀ : ℝ) : ℂ) * Complex.I) • E) - 1) := by
    rw [mul_sub, mul_one]
  rw [hfac]
  have hXnorm : ‖((((τ - τ₀ : ℝ) : ℂ) * Complex.I) • E)‖ = |τ - τ₀| * ‖E‖ := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hexp_le : Real.exp (|τ - τ₀| * ‖E‖) ≤ Real.exp ‖E‖ :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg E) hdiff_le1)
  calc ‖NormedSpace.exp (((τ₀ : ℂ) * Complex.I) • E) *
          (NormedSpace.exp ((((τ - τ₀ : ℝ) : ℂ) * Complex.I) • E) - 1)‖
      ≤ ‖NormedSpace.exp (((τ₀ : ℂ) * Complex.I) • E)‖ *
          ‖NormedSpace.exp ((((τ - τ₀ : ℝ) : ℂ) * Complex.I) • E) - 1‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (|τ - τ₀| * ‖E‖ * Real.exp (|τ - τ₀| * ‖E‖)) := by
        refine mul_le_mul (norm_exp_i_real_smul_le_one hEsa τ₀) ?_ (norm_nonneg _) zero_le_one
        simpa only [hXnorm] using norm_exp_sub_one_le ((((τ - τ₀ : ℝ) : ℂ) * Complex.I) • E)
    _ ≤ |τ - τ₀| * (‖E‖ * Real.exp ‖E‖) := by
        rw [one_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg E)) (abs_nonneg _)
    _ ≤ |τ - τ₀| * M := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        dsimp [M]; linarith
    _ < ε := (lt_div_iff₀ hM_pos).mp hdiff_lt

/-- Projection localization of `exp(z • A)`: if `P^2 = P` and `P * A = A * P`, then
`P * exp(z • A) = exp(z • A) * P = Complex.exp (z * λ) • (exp(z • ((A - λ • 1) * P)) * P)`. -/
private theorem exp_proj_localize {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A P : H →L[ℂ] H} (hP2 : P * P = P) (hPA : P * A = A * P) (z : ℂ) (lam : ℝ) :
    P * NormedSpace.exp (z • A) =
      Complex.exp (z * (lam : ℂ)) •
        (NormedSpace.exp (z • ((A - (lam : ℂ) • 1) * P)) * P) ∧
    NormedSpace.exp (z • A) * P =
      Complex.exp (z * (lam : ℂ)) •
        (P * NormedSpace.exp (z • ((A - (lam : ℂ) • 1) * P))) := by
  set D : H →L[ℂ] H := A - (lam : ℂ) • 1
  have hPD : P * D = D * P := by
    simp only [D, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hPA]
  have hcomm_exp : P * NormedSpace.exp (z • A) = NormedSpace.exp (z • A) * P := by
    have hHas := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (z • A)
    have hL := hHas.mul_left P
    have hR := hHas.mul_right P
    have hPAz : Commute P (z • A) := by
      change P * (z • A) = (z • A) * P
      rw [mul_smul_comm, smul_mul_assoc, hPA]
    have hterm : (fun n : ℕ => P * (NormedSpace.expSeries ℂ (H →L[ℂ] H) n fun _ => z • A)) =
        fun n : ℕ => (NormedSpace.expSeries ℂ (H →L[ℂ] H) n fun _ => z • A) * P := by
      ext n
      rw [NormedSpace.expSeries_apply_eq, mul_smul_comm, smul_mul_assoc,
        (Commute.pow_right hPAz n).eq]
    rw [hterm] at hL
    exact hL.unique hR
  have hsplit : NormedSpace.exp (z • A) =
      Complex.exp (z * (lam : ℂ)) • NormedSpace.exp (z • D) := by
    have hsum : z • A = (z * (lam : ℂ)) • (1 : H →L[ℂ] H) + z • D := by
      simp only [D, smul_sub, smul_smul]; abel
    have hcomm : Commute ((z * (lam : ℂ)) • (1 : H →L[ℂ] H)) (z • D) := by
      change ((z * (lam : ℂ)) • (1 : H →L[ℂ] H)) * (z • D) =
        (z • D) * ((z * (lam : ℂ)) • (1 : H →L[ℂ] H))
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, mul_comm]
    rw [hsum, exp_add_comm_c hcomm, exp_smul_one_c, smul_mul_assoc, one_mul]
  have hpowP : ∀ n : ℕ, (z • D) ^ n * P = (z • (D * P)) ^ n * P := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, mul_assoc, mul_assoc]
      have h1 : (z • D) * P = (z • (D * P)) * P := by
        rw [smul_mul_assoc, smul_mul_assoc, mul_assoc, hP2]
      have h2 : P * (z • (D * P)) = (z • (D * P)) * P := by
        rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hPD, mul_assoc, hP2]
      calc (z • D) ^ m * ((z • D) * P)
          = (z • D) ^ m * ((z • (D * P)) * P) := by rw [h1]
        _ = (z • D) ^ m * (P * (z • (D * P))) := by rw [h2]
        _ = ((z • D) ^ m * P) * (z • (D * P)) := by rw [← mul_assoc]
        _ = ((z • (D * P)) ^ m * P) * (z • (D * P)) := by rw [ih]
        _ = (z • (D * P)) ^ m * (P * (z • (D * P))) := by rw [mul_assoc]
        _ = (z • (D * P)) ^ m * ((z • (D * P)) * P) := by rw [h2]
  have hexpD_right : NormedSpace.exp (z • D) * P = NormedSpace.exp (z • (D * P)) * P := by
    have hL := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (z • D)).mul_right P
    have hR := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (z • (D * P))).mul_right P
    have hterm :
        (fun n : ℕ => (NormedSpace.expSeries ℂ (H →L[ℂ] H) n fun _ => z • D) * P) =
        fun n : ℕ => (NormedSpace.expSeries ℂ (H →L[ℂ] H) n fun _ => z • (D * P)) * P := by
      ext n
      simp only [NormedSpace.expSeries_apply_eq, smul_mul_assoc, hpowP n]
    rw [hterm] at hL
    exact hL.unique hR
  have hP_comm_DP : P * NormedSpace.exp (z • (D * P)) = NormedSpace.exp (z • (D * P)) * P := by
    have hHas := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (z • (D * P))
    have hL := hHas.mul_left P
    have hR := hHas.mul_right P
    have hcomm : Commute P (z • (D * P)) := by
      change P * (z • (D * P)) = (z • (D * P)) * P
      rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hPD, mul_assoc, hP2]
    have hterm :
        (fun n : ℕ => P * (NormedSpace.expSeries ℂ (H →L[ℂ] H) n fun _ => z • (D * P))) =
        fun n : ℕ => (NormedSpace.expSeries ℂ (H →L[ℂ] H) n fun _ => z • (D * P)) * P := by
      ext n
      rw [NormedSpace.expSeries_apply_eq, mul_smul_comm, smul_mul_assoc,
        (Commute.pow_right hcomm n).eq]
    rw [hterm] at hL
    exact hL.unique hR
  constructor
  · rw [hcomm_exp, hsplit, smul_mul_assoc, hexpD_right]
  · rw [hsplit, smul_mul_assoc, hexpD_right, ← hP_comm_DP]

end UnitaryExp

/-! ## 3. Spectral Partition via Pure-Kernel `C12` -/

section SpectralPartition

/-- Given a self-adjoint operator `A` and an orthogonal spectral projection `P` localizing `A`
to `[a, b]` (`a ≤ b`), partition `P = ∑ Q_j` into commuting orthogonal spectral subprojections
localized within `η > 0` of centers `lam j ∈ [a, b]`. -/
private theorem spectral_partition {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A P : H →L[ℂ] H) (a b η : ℝ)
    (hAsa : ContinuousLinearMap.adjoint A = A)
    (hP2 : P * P = P) (hPsa : ContinuousLinearMap.adjoint P = P) (hPA : P * A = A * P)
    (hab : a ≤ b) (hη : 0 < η)
    (hloc : ∀ v : H, a * ‖P v‖ ^ 2 ≤ RCLike.re ⟪A (P v), P v⟫_ℂ ∧
      RCLike.re ⟪A (P v), P v⟫_ℂ ≤ b * ‖P v‖ ^ 2) :
    ∃ (N : ℕ) (Q : Fin N → H →L[ℂ] H) (lam : Fin N → ℝ),
      (∑ j : Fin N, Q j = P) ∧
      ∀ j : Fin N,
        Q j * Q j = Q j ∧
        ContinuousLinearMap.adjoint (Q j) = Q j ∧
        Q j * A = A * Q j ∧
        lam j ∈ Set.Icc a b ∧
        ‖(A - (lam j : ℂ) • 1) * Q j‖ ≤ η := by
  by_cases hab_eq : a = b
  · subst hab_eq
    refine ⟨1, fun _ => P, fun _ => a, by simp, fun _ => ⟨hP2, hPsa, hPA, ⟨le_rfl, le_rfl⟩, ?_⟩⟩
    set D : H →L[ℂ] H := (A - (a : ℂ) • 1) * P
    have hDsa : ContinuousLinearMap.adjoint D = D := by
      simp only [D, adj_mul_c, hPsa, map_sub, adj_real_smul_c, hAsa,
        sub_mul, smul_mul_assoc, one_mul, hPA]
    refine opNorm_le_of_re_inner_le hη.le hDsa fun v => ?_
    have hDvv : RCLike.re ⟪D v, v⟫_ℂ = 0 := by
      have h1 : ⟪D v, v⟫_ℂ = ⟪(A - (a : ℂ) • 1) (P v), P v⟫_ℂ := by
        have hPcomm : D = P * ((A - (a : ℂ) • 1) * P) := by
          calc (A - (a : ℂ) • 1) * P = (A - (a : ℂ) • 1) * (P * P) := by rw [hP2]
            _ = ((A - (a : ℂ) • 1) * P) * P := (mul_assoc _ _ _).symm
            _ = (P * (A - (a : ℂ) • 1)) * P := by
                rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hPA]
            _ = P * ((A - (a : ℂ) • 1) * P) := mul_assoc _ _ _
        rw [hPcomm]
        change ⟪P (((A - (a : ℂ) • 1) * P) v), v⟫_ℂ = ⟪(A - (a : ℂ) • 1) (P v), P v⟫_ℂ
        rw [← ContinuousLinearMap.adjoint_inner_right, hPsa]
        rfl
      rw [h1, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
        Complex.conj_ofReal, map_sub, re_ofReal_mul_c,
        ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hl := hloc v
      linarith
    rw [hDvv, abs_zero]
    exact mul_nonneg hη.le (sq_nonneg _)
  -- Strict interval `a < b`: divide `[a, b]` into `N` equal subintervals of width `h < 2 * η`.
  have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
  set N : ℕ := Nat.floor ((b - a) / (2 * η)) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set h : ℝ := (b - a) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab_lt) hN_pos
  have hh_le : h ≤ 2 * η := by
    dsimp [h]
    rw [div_le_iff₀ hN_pos]
    have hlt : (b - a) / (2 * η) < (N : ℝ) := by
      simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((b - a) / (2 * η))
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < 2 * η)
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * η ≠ 0)] at hmul
    linarith
  let x : ℕ → ℝ := fun k => a + (k : ℝ) * h
  have hx0 : x 0 = a := by simp [x]
  have hxN : x N = b := by
    dsimp [x, h]
    rw [mul_div_cancel₀ _ hN_pos.ne']
    ring
  -- Choose `C12` spectral projections `S k` of `A` at every cut `x k`.
  have hspec : ∀ k : ℕ, ∃ S : H →L[ℂ] H,
      S * S = S ∧ ContinuousLinearMap.adjoint S = S ∧
      (∀ T : H →L[ℂ] H, T * A = A * T → T * S = S * T) ∧
      (∀ v : H, RCLike.re ⟪A (S v), S v⟫_ℂ ≤ x k * ‖S v‖ ^ 2) ∧
      (∀ v : H, x k * ‖(1 - S) v‖ ^ 2 ≤ RCLike.re ⟪A ((1 - S) v), (1 - S) v⟫_ℂ) :=
    fun k => spectralProjectionSelfAdjoint_pure ℂ H A hAsa (x k)
  let S : ℕ → H →L[ℂ] H := fun k => Classical.choose (hspec k)
  have hS_spec : ∀ k : ℕ,
      S k * S k = S k ∧ ContinuousLinearMap.adjoint (S k) = S k ∧
      (∀ T : H →L[ℂ] H, T * A = A * T → T * S k = S k * T) ∧
      (∀ v : H, RCLike.re ⟪A (S k v), S k v⟫_ℂ ≤ x k * ‖S k v‖ ^ 2) ∧
      (∀ v : H, x k * ‖(1 - S k) v‖ ^ 2 ≤ RCLike.re ⟪A ((1 - S k) v), (1 - S k) v⟫_ℂ) :=
    fun k => Classical.choose_spec (hspec k)
  have hSA : ∀ k : ℕ, S k * A = A * S k := fun k => ((hS_spec k).2.2.1 A rfl).symm
  have hPS : ∀ k : ℕ, P * S k = S k * P := fun k => (hS_spec k).2.2.1 P hPA
  have hS_mono : ∀ k m : ℕ, k < m → S k * S m = S k ∧ S m * S k = S k := by
    intro k m hkm
    have hcomm : S k * S m = S m * S k := (hS_spec m).2.2.1 (S k) (hSA k)
    have hzero : (1 - S m) * S k = 0 := by
      apply ContinuousLinearMap.ext; intro v
      set w : H := (1 - S m) (S k v)
      have hw_Sm : (1 - S m) w = w := by
        have h1 : (1 - S m) * (1 - S m) = 1 - S m := by
          rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, (hS_spec m).1]; abel
        change ((1 - S m) * (1 - S m)) (S k v) = (1 - S m) (S k v)
        rw [h1]
      have hw_Sk : S k w = w := by
        have h1 : S k * ((1 - S m) * S k) = (1 - S m) * S k := by
          rw [sub_mul, one_mul, mul_sub, ← mul_assoc, hcomm, mul_assoc, (hS_spec k).1]
        change (S k * ((1 - S m) * S k)) v = ((1 - S m) * S k) v
        rw [h1]
      have hlo := (hS_spec m).2.2.2.2 w
      rw [hw_Sm] at hlo
      have hhi := (hS_spec k).2.2.2.1 w
      rw [hw_Sk] at hhi
      have hxk_lt : x k < x m := by
        dsimp [x]
        have hkm_r : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hkm
        nlinarith
      change w = 0
      by_contra hw0
      have hsq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
      nlinarith
    have hSmSk : S m * S k = S k := by
      have h1 : S k - S m * S k = 0 := by
        simpa only [sub_mul, one_mul] using hzero
      exact (sub_eq_zero.mp h1).symm
    exact ⟨hcomm.trans hSmSk, hSmSk⟩
  let E : ℕ → H →L[ℂ] H := fun k =>
    if k = 0 then 0 else if k < N then P * S k else P
  have hE2 : ∀ k : ℕ, E k * E k = E k := by
    intro k; dsimp [E]; split_ifs
    · simp
    · calc (P * S k) * (P * S k) = P * (S k * P) * S k := by simp only [mul_assoc]
        _ = P * (P * S k) * S k := by rw [← hPS k]
        _ = (P * P) * (S k * S k) := by simp only [mul_assoc]
        _ = P * S k := by rw [hP2, (hS_spec k).1]
    · exact hP2
  have hEsa : ∀ k : ℕ, ContinuousLinearMap.adjoint (E k) = E k := by
    intro k; dsimp [E]; split_ifs
    · exact map_zero _
    · rw [adj_mul_c, hPsa, (hS_spec k).2.1, hPS k]
    · exact hPsa
  have hEA : ∀ k : ℕ, E k * A = A * E k := by
    intro k; dsimp [E]; split_ifs
    · simp
    · rw [mul_assoc, hSA k, ← mul_assoc, hPA, mul_assoc]
    · exact hPA
  have hEP : ∀ k : ℕ, P * E k = E k ∧ E k * P = E k := by
    intro k; dsimp [E]; split_ifs
    · simp
    · constructor
      · rw [← mul_assoc, hP2]
      · rw [mul_assoc, ← hPS k, ← mul_assoc, hP2]
    · exact ⟨hP2, hP2⟩
  have hE_mono : ∀ k : ℕ, E k * E (k + 1) = E k ∧ E (k + 1) * E k = E k := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp [E]
    · by_cases hkN : k < N
      · have hEk : E k = P * S k := by dsimp [E]; simp [hk0, hkN]
        by_cases hk1N : k + 1 < N
        · have hEk1 : E (k + 1) = P * S (k + 1) := by dsimp [E]; simp [hk1N]
          have hSkSm := hS_mono k (k + 1) (Nat.lt_succ_self k)
          rw [hEk, hEk1]
          constructor
          · calc (P * S k) * (P * S (k + 1)) = P * (S k * P) * S (k + 1) := by simp only [mul_assoc]
              _ = (P * P) * (S k * S (k + 1)) := by rw [← hPS k]; simp only [mul_assoc]
              _ = P * S k := by rw [hP2, hSkSm.1]
          · calc (P * S (k + 1)) * (P * S k) = P * (S (k + 1) * P) * S k := by simp only [mul_assoc]
              _ = (P * P) * (S (k + 1) * S k) := by rw [← hPS (k + 1)]; simp only [mul_assoc]
              _ = P * S k := by rw [hP2, hSkSm.2]
        · have hEk1 : E (k + 1) = P := by dsimp [E]; simp [hk1N]
          rw [hEk, hEk1]
          constructor
          · rw [mul_assoc, ← hPS k, ← mul_assoc, hP2]
          · rw [← mul_assoc, hP2]
      · have hk1N : ¬(k + 1 < N) := by omega
        have hEk : E k = P := by dsimp [E]; simp [hk0, hkN]
        have hEk1 : E (k + 1) = P := by dsimp [E]; simp [hk1N]
        rw [hEk, hEk1]
        exact ⟨hP2, hP2⟩
  let Q : Fin N → H →L[ℂ] H := fun j => E (j.1 + 1) - E j.1
  let lam : Fin N → ℝ := fun j => (x j.1 + x (j.1 + 1)) / 2
  refine ⟨N, Q, lam, ?_, ?_⟩
  · -- Telescoping sum `∑ j : Fin N, Q j = E N - E 0 = P`.
    rw [Fin.sum_univ_eq_sum_range (fun k => E (k + 1) - E k) N, Finset.sum_range_sub E N]
    have hE0 : E 0 = 0 := by simp [E]
    have hEN : E N = P := by
      have hNne : N ≠ 0 := Nat.succ_ne_zero _
      simp [E, hNne]
    rw [hE0, hEN, sub_zero]
  · intro j
    have hQ2 : Q j * Q j = Q j := by
      dsimp [Q]
      rw [mul_sub, sub_mul, sub_mul, hE2 (j.1 + 1), hE2 j.1, (hE_mono j.1).1, (hE_mono j.1).2]
      abel
    have hQsa : ContinuousLinearMap.adjoint (Q j) = Q j := by
      dsimp [Q]; rw [map_sub, hEsa, hEsa]
    have hQA : Q j * A = A * Q j := by
      dsimp [Q]; rw [sub_mul, mul_sub, hEA, hEA]
    have hlam_mem : lam j ∈ Set.Icc a b := by
      have hj_le : (j.1 + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.2
      have hlo : a ≤ x j.1 := by dsimp [x]; nlinarith [Nat.cast_nonneg (α := ℝ) j.1]
      have hhi : x (j.1 + 1) ≤ b := by
        rw [← hxN]; dsimp [x]
        push_cast; nlinarith
      have hstep : x j.1 ≤ x (j.1 + 1) := by dsimp [x]; push_cast; nlinarith
      constructor <;> dsimp [lam] <;> linarith
    refine ⟨hQ2, hQsa, hQA, hlam_mem, ?_⟩
    -- Localization `x j.1 ≤ A ≤ x (j.1 + 1)` on `ran (Q j)`.
    have hQ_hi : ∀ v : H, RCLike.re ⟪A (Q j v), Q j v⟫_ℂ ≤ x (j.1 + 1) * ‖Q j v‖ ^ 2 := by
      intro v
      have hEQ : E (j.1 + 1) * Q j = Q j := by
        dsimp [Q]; rw [mul_sub, hE2 (j.1 + 1), (hE_mono j.1).2]
      by_cases hlt : j.1 + 1 < N
      · have hEeq : E (j.1 + 1) = P * S (j.1 + 1) := by
          dsimp [E]; simp [hlt]
        have hSQ : S (j.1 + 1) * Q j = Q j := by
          calc S (j.1 + 1) * Q j = S (j.1 + 1) * (E (j.1 + 1) * Q j) := by rw [hEQ]
            _ = (S (j.1 + 1) * (P * S (j.1 + 1))) * Q j := by rw [hEeq, ← mul_assoc]
            _ = (P * (S (j.1 + 1) * S (j.1 + 1))) * Q j := by
                rw [← mul_assoc, ← hPS (j.1 + 1)]; simp only [mul_assoc]
            _ = E (j.1 + 1) * Q j := by rw [(hS_spec (j.1 + 1)).1, hEeq]
            _ = Q j := hEQ
        have hSQv : S (j.1 + 1) (Q j v) = Q j v :=
          congrArg (fun L : H →L[ℂ] H => L v) hSQ
        simpa only [hSQv] using (hS_spec (j.1 + 1)).2.2.2.1 (Q j v)
      · have hEqN : j.1 + 1 = N := by omega
        have hPQ : P * Q j = Q j := by
          dsimp [Q]; rw [mul_sub, (hEP (j.1 + 1)).1, (hEP j.1).1]
        have hPQv : P (Q j v) = Q j v := congrArg (fun L : H →L[ℂ] H => L v) hPQ
        rw [hEqN, hxN]
        simpa only [hPQv] using (hloc (Q j v)).2
    have hQ_lo : ∀ v : H, x j.1 * ‖Q j v‖ ^ 2 ≤ RCLike.re ⟪A (Q j v), Q j v⟫_ℂ := by
      intro v
      by_cases hj0 : j.1 = 0
      · have hPQ : P * Q j = Q j := by
          dsimp [Q]; rw [mul_sub, (hEP (j.1 + 1)).1, (hEP j.1).1]
        have hPQv : P (Q j v) = Q j v := congrArg (fun L : H →L[ℂ] H => L v) hPQ
        rw [hj0, hx0]
        simpa only [hPQv] using (hloc (Q j v)).1
      · have hSQ0 : S j.1 * Q j = 0 := by
          have hj_lt : j.1 < N := j.2
          have hEj : E j.1 = P * S j.1 := by dsimp [E]; simp [hj0, hj_lt]
          have hS_Ej : S j.1 * E j.1 = E j.1 := by
            rw [hEj, ← mul_assoc, ← hPS j.1, mul_assoc, (hS_spec j.1).1]
          have hS_Ej1 : S j.1 * E (j.1 + 1) = E j.1 := by
            by_cases hj1N : j.1 + 1 < N
            · have hEj1 : E (j.1 + 1) = P * S (j.1 + 1) := by
                dsimp [E]; simp [hj1N]
              rw [hEj1, ← mul_assoc, ← hPS j.1, mul_assoc,
                (hS_mono j.1 (j.1 + 1) (Nat.lt_succ_self _)).1, hEj]
            · have hEj1 : E (j.1 + 1) = P := by
                dsimp [E]; simp [hj1N]
              rw [hEj1, ← hPS j.1, hEj]
          dsimp [Q]
          rw [mul_sub, hS_Ej1, hS_Ej, sub_self]
        have h1SQv : (1 - S j.1) (Q j v) = Q j v := by
          have h1 : (1 - S j.1) * Q j = Q j := by rw [sub_mul, one_mul, hSQ0, sub_zero]
          exact congrArg (fun L : H →L[ℂ] H => L v) h1
        simpa only [h1SQv] using (hS_spec j.1).2.2.2.2 (Q j v)
    -- Deduce `‖(A - lam j • 1) * Q j‖ ≤ η` from the Rayleigh bound.
    set D : H →L[ℂ] H := (A - (lam j : ℂ) • 1) * Q j
    have hDsa : ContinuousLinearMap.adjoint D = D := by
      simp only [D, adj_mul_c, hQsa, map_sub, adj_real_smul_c, hAsa,
        sub_mul, smul_mul_assoc, one_mul, hQA]
    refine opNorm_le_of_re_inner_le hη.le hDsa fun v => ?_
    have hDvv : RCLike.re ⟪D v, v⟫_ℂ = RCLike.re ⟪A (Q j v), Q j v⟫_ℂ - lam j * ‖Q j v‖ ^ 2 := by
      have h1 : ⟪D v, v⟫_ℂ = ⟪(A - (lam j : ℂ) • 1) (Q j v), Q j v⟫_ℂ := by
        have hQcomm : D = Q j * ((A - (lam j : ℂ) • 1) * Q j) := by
          have hcommD : (A - (lam j : ℂ) • 1) * Q j = Q j * (A - (lam j : ℂ) • 1) := by
            rw [sub_mul, smul_mul_assoc, one_mul, ← hQA]
            symm
            rw [mul_sub, mul_smul_comm, mul_one]
          calc (A - (lam j : ℂ) • 1) * Q j = (A - (lam j : ℂ) • 1) * (Q j * Q j) := by rw [hQ2]
            _ = ((A - (lam j : ℂ) • 1) * Q j) * Q j := (mul_assoc _ _ _).symm
            _ = (Q j * (A - (lam j : ℂ) • 1)) * Q j := by rw [hcommD]
            _ = Q j * ((A - (lam j : ℂ) • 1) * Q j) := mul_assoc _ _ _
        rw [hQcomm]
        change ⟪Q j (((A - (lam j : ℂ) • 1) * Q j) v), v⟫_ℂ =
          ⟪(A - (lam j : ℂ) • 1) (Q j v), Q j v⟫_ℂ
        rw [← ContinuousLinearMap.adjoint_inner_right, hQsa]
        rfl
      rw [h1, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
        Complex.conj_ofReal, map_sub, re_ofReal_mul_c,
        ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hdiff_half : x (j.1 + 1) - lam j = h / 2 ∧ lam j - x j.1 = h / 2 := by
      have hstep : x (j.1 + 1) - x j.1 = h := by dsimp [x]; push_cast; ring
      constructor <;> dsimp [lam] <;> linarith
    have hQv_sq : ‖Q j v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 := norm_proj_le hQ2 hQsa v
      nlinarith [norm_nonneg (Q j v), norm_nonneg v]
    rw [hDvv, abs_le]
    have hlo := hQ_lo v
    have hhi := hQ_hi v
    constructor <;> nlinarith [sq_nonneg ‖Q j v‖]

end SpectralPartition

/-! ## 4. Fourier Continuity, `L¹` Tail Bound, and Pair Vanishing -/

section FourierAndVanishing

private theorem norm_exp_I_mul_real (ω τ : ℝ) :
    ‖Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))‖ = 1 := by
  have heq : Complex.I * (ω : ℂ) * (τ : ℂ) = ((ω * τ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private theorem continuous_fourierComplex {f : ℝ → ℂ}
    (hf : Integrable f volume) : Continuous (fourierComplex f) := by
  refine MeasureTheory.continuous_of_dominated (bound := fun τ => ‖f τ‖) ?_ ?_ hf.norm ?_
  · intro ω
    have hc : Continuous (fun τ : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ))) := by
      fun_prop
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro ω
    exact Eventually.of_forall fun τ => by
      rw [norm_mul, norm_exp_I_mul_real, one_mul]
  · exact Eventually.of_forall fun τ => by fun_prop

/-- The `L¹` tail of an integrable function outside `[-T, T]` can be made arbitrarily small. -/
private theorem exists_tail_integral_lt {f : ℝ → ℂ} (hf : Integrable f volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧
      (∫ τ : ℝ, ({t : ℝ | T < |t|}.indicator (fun t => ‖f t‖) τ)) < ε := by
  let g : ℕ → ℝ → ℝ := fun n =>
    {t : ℝ | ((n : ℝ) + 1) < |t|}.indicator (fun t => ‖f t‖)
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) volume := fun n =>
    hf.norm.aestronglyMeasurable.indicator
      (measurableSet_lt measurable_const continuous_abs.measurable)
  have hg_bound : ∀ n : ℕ, ∀ᵐ τ ∂volume, ‖g n τ‖ ≤ ‖f τ‖ := fun n =>
    Eventually.of_forall fun τ => by
      dsimp [g, Set.indicator]
      split_ifs
      · rw [abs_of_nonneg (norm_nonneg _)]
      · rw [abs_zero]; exact norm_nonneg _
  have hg_lim : ∀ᵐ τ ∂volume, Tendsto (fun n : ℕ => g n τ) atTop (nhds 0) :=
    Eventually.of_forall fun τ => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |τ|)] with n hn
      have hle : |τ| ≤ (n : ℝ) + 1 := by
        have h1 : |τ| ≤ (Nat.ceil |τ| : ℝ) := Nat.le_ceil |τ|
        have h2 : (Nat.ceil |τ| : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      dsimp [g, Set.indicator]
      split_ifs with h
      · linarith
      · rfl
  have htend : Tendsto (fun n : ℕ => ∫ τ : ℝ, g n τ) atTop (nhds 0) := by
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence (fun τ => ‖f τ‖)
      hg_meas hf.norm hg_bound hg_lim
    simpa only [integral_zero] using h
  have hev : ∀ᶠ n : ℕ in atTop, ∫ τ : ℝ, g n τ < ε :=
    htend.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := hev.exists
  exact ⟨(N : ℝ) + 1, by positivity, hN⟩

/-- Core single-pair vanishing lemma: if `R, Q` localize `A` within `η` of `λ₂, λ₁`,
`bochnerAdConvC A f B = 0`, `‖fourierComplex f (λ₂ - λ₁)‖ ≥ c₀ > 0`, and `T, η` satisfy the
tail and perturbation budgets, then `R * B * Q = 0`. -/
private theorem pair_eq_zero_of_localized {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B Q R : H →L[ℂ] H} {lam₁ lam₂ η T c₀ : ℝ} {f : ℝ → ℂ}
    (hAsa : ContinuousLinearMap.adjoint A = A)
    (hQ2 : Q * Q = Q) (hQsa : ContinuousLinearMap.adjoint Q = Q) (hQA : Q * A = A * Q)
    (hR2 : R * R = R) (hRsa : ContinuousLinearMap.adjoint R = R) (hRA : R * A = A * R)
    (hQ_loc : ‖(A - (lam₁ : ℂ) • 1) * Q‖ ≤ η)
    (hR_loc : ‖(A - (lam₂ : ℂ) • 1) * R‖ ≤ η)
    (hf : Integrable f volume) (hconv : bochnerAdConvC A f B = 0)
    (hc₀ : 0 < c₀) (hT : 0 < T) (hη : 0 ≤ η)
    (hfhat : c₀ ≤ ‖fourierComplex f (lam₂ - lam₁)‖)
    (hTη_half : T * η ≤ 1 / 2)
    (hbody : 4 * T * η * (∫ τ : ℝ, ‖f τ‖) ≤ c₀ / 4)
    (htail : 2 * (∫ τ : ℝ, ({t : ℝ | T < |t|}.indicator (fun t => ‖f t‖) τ)) ≤ c₀ / 2) :
    R * B * Q = 0 := by
  set Y : H →L[ℂ] H := R * B * Q
  set EL : H →L[ℂ] H := (A - (lam₂ : ℂ) • 1) * R
  set ER : H →L[ℂ] H := (A - (lam₁ : ℂ) • 1) * Q
  have hEL_sa : ContinuousLinearMap.adjoint EL = EL := by
    simp only [EL, adj_mul_c, hRsa, map_sub, adj_real_smul_c, hAsa,
      sub_mul, smul_mul_assoc, one_mul, hRA]
  have hER_sa : ContinuousLinearMap.adjoint ER = ER := by
    simp only [ER, adj_mul_c, hQsa, map_sub, adj_real_smul_c, hAsa,
      sub_mul, smul_mul_assoc, one_mul, hQA]
  -- Integrability of the `bochnerAdConvC` integrand.
  have hcont_ad : Continuous (fun τ : ℝ =>
      NormedSpace.exp (((τ : ℂ) * Complex.I) • A) * B *
        NormedSpace.exp (((-τ : ℂ) * Complex.I) • A)) := by
    have h1 := continuous_exp_i_real_smul hAsa
    have h2 : Continuous (fun τ : ℝ => NormedSpace.exp (((-τ : ℂ) * Complex.I) • A)) := by
      have := h1.comp continuous_neg
      simpa only [Function.comp_def, Complex.ofReal_neg] using this
    exact (h1.mul continuous_const).mul h2
  have hint_ad : Integrable (fun τ : ℝ =>
      f τ • (NormedSpace.exp (((τ : ℂ) * Complex.I) • A) * B *
        NormedSpace.exp (((-τ : ℂ) * Complex.I) • A))) volume := by
    refine (hf.norm.mul_const ‖B‖).mono'
      (hf.aestronglyMeasurable.smul hcont_ad.aestronglyMeasurable) (Eventually.of_forall fun τ => ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 := norm_exp_i_real_smul_le_one hAsa τ
    have h2 : ‖NormedSpace.exp (((-τ : ℂ) * Complex.I) • A)‖ ≤ 1 := by
      simpa only [Complex.ofReal_neg] using norm_exp_i_real_smul_le_one hAsa (-τ)
    calc ‖NormedSpace.exp (((τ : ℂ) * Complex.I) • A) * B *
            NormedSpace.exp (((-τ : ℂ) * Complex.I) • A)‖
        ≤ ‖NormedSpace.exp (((τ : ℂ) * Complex.I) • A) * B‖ *
            ‖NormedSpace.exp (((-τ : ℂ) * Complex.I) • A)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖NormedSpace.exp (((τ : ℂ) * Complex.I) • A)‖ * ‖B‖) * 1 :=
          mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) h2 (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (1 * ‖B‖) * 1 := by nlinarith [norm_nonneg B]
      _ = ‖B‖ := by ring
  -- Pull `X ↦ R * X * Q` inside `bochnerAdConvC A f B = 0`.
  let Φ : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
    LinearMap.mkContinuous
      { toFun := fun X => R * X * Q
        map_add' := fun X₁ X₂ => by rw [mul_add, add_mul]
        map_smul' := fun z X => by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
      (‖R‖ * ‖Q‖) fun X => by
        calc ‖R * X * Q‖ ≤ ‖R * X‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖R‖ * ‖X‖) * ‖Q‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg Q)
          _ = (‖R‖ * ‖Q‖) * ‖X‖ := by ring
  have hΦ0 : ∫ τ : ℝ, Φ (f τ • (NormedSpace.exp (((τ : ℂ) * Complex.I) • A) * B *
      NormedSpace.exp (((-τ : ℂ) * Complex.I) • A))) = 0 := by
    rw [Φ.integral_comp_comm hint_ad]
    change Φ (bochnerAdConvC A f B) = 0
    rw [hconv, map_zero]
  -- Rewrite the localized integrand using `exp_proj_localize`.
  set ω₀ : ℝ := lam₂ - lam₁
  have hloc_eq : ∀ τ : ℝ,
      Φ (f τ • (NormedSpace.exp (((τ : ℂ) * Complex.I) • A) * B *
        NormedSpace.exp (((-τ : ℂ) * Complex.I) • A))) =
      (Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) •
        (NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
          NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER)) := by
    intro τ
    have hL := (exp_proj_localize hR2 hRA ((τ : ℂ) * Complex.I) lam₂).1
    have hR := (exp_proj_localize hQ2 hQA ((-τ : ℂ) * Complex.I) lam₁).2
    have hR_neg : NormedSpace.exp (((-τ : ℂ) * Complex.I) • A) * Q =
        Complex.exp (((-τ : ℂ) * Complex.I) * (lam₁ : ℂ)) •
          (Q * NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER)) := hR
    have hphase : Complex.exp (((τ : ℂ) * Complex.I) * (lam₂ : ℂ)) *
        Complex.exp (((-τ : ℂ) * Complex.I) * (lam₁ : ℂ)) =
        Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [ω₀]; push_cast; ring
    change R * (f τ • (NormedSpace.exp (((τ : ℂ) * Complex.I) • A) * B *
        NormedSpace.exp (((-τ : ℂ) * Complex.I) • A))) * Q = _
    calc R * (f τ • (NormedSpace.exp (((τ : ℂ) * Complex.I) • A) * B *
            NormedSpace.exp (((-τ : ℂ) * Complex.I) • A))) * Q
        = f τ • ((R * NormedSpace.exp (((τ : ℂ) * Complex.I) • A)) * B *
            (NormedSpace.exp (((-τ : ℂ) * Complex.I) • A) * Q)) := by
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = f τ • ((Complex.exp (((τ : ℂ) * Complex.I) * (lam₂ : ℂ)) •
            (NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * R)) * B *
            (Complex.exp (((-τ : ℂ) * Complex.I) * (lam₁ : ℂ)) •
              (Q * NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER)))) := by
          rw [hL, hR_neg]
      _ = (f τ * (Complex.exp (((τ : ℂ) * Complex.I) * (lam₂ : ℂ)) *
            Complex.exp (((-τ : ℂ) * Complex.I) * (lam₁ : ℂ)))) •
            (NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
              NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER)) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Y, mul_assoc]
          congr 1; ring
      _ = (Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) •
            (NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
              NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER)) := by
          rw [hphase, mul_comm]
  -- Integrability of the two split pieces.
  have hint_full : Integrable (fun τ : ℝ =>
      (Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) •
        (NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
          NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER))) volume := by
    have h1 := Φ.integrable_comp hint_ad
    exact h1.congr (Eventually.of_forall hloc_eq)
  have hint_fω : Integrable (fun τ : ℝ =>
      Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) volume := by
    refine hf.norm.mono' ?_ (Eventually.of_forall fun τ => by
      rw [norm_mul, norm_exp_I_mul_real, one_mul])
    have hc : Continuous (fun τ : ℝ => Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ))) := by
      fun_prop
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  let Ψ : ℂ →L[ℂ] (H →L[ℂ] H) :=
    LinearMap.mkContinuous
      { toFun := fun z => z • Y
        map_add' := fun z₁ z₂ => add_smul z₁ z₂ Y
        map_smul' := fun z₁ z₂ => by simp only [RingHom.id_apply, smul_eq_mul, smul_smul] }
      ‖Y‖ fun z => by
        change ‖z • Y‖ ≤ ‖Y‖ * ‖z‖
        rw [norm_smul, mul_comm]
  have hint_main : Integrable (fun τ : ℝ =>
      (Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) • Y) volume :=
    Ψ.integrable_comp hint_fω
  have hmain_val : ∫ τ : ℝ, (Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) • Y =
      fourierComplex f ω₀ • Y :=
    Ψ.integral_comp_comm hint_fω
  have hfull_zero : ∫ τ : ℝ, (Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) •
      (NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
        NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER)) = 0 := by
    simpa only [← hloc_eq] using hΦ0
  -- Subtract: `-fourierComplex f ω₀ • Y = ∫ τ, (e^{i ω₀ τ} f τ) • (e^{i τ EL} Y e^{-i τ ER} - Y)`.
  have hdiff_eq : -(fourierComplex f ω₀ • Y) =
      ∫ τ : ℝ, (Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) •
        (NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
          NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - Y) := by
    have hsub := MeasureTheory.integral_sub hint_full hint_main
    have hfun : (fun τ : ℝ =>
        (Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) •
          (NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
            NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER)) -
        (Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) • Y) =
        fun τ : ℝ => (Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) •
          (NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
            NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - Y) :=
      funext fun τ => (smul_sub _ _ _).symm
    rw [hfun, hfull_zero, hmain_val, zero_sub] at hsub
    exact hsub.symm
  -- Pointwise norm bound on the difference integrand across all `τ : ℝ`.
  let ind : ℝ → ℝ := {t : ℝ | T < |t|}.indicator (fun t => ‖f t‖)
  have hind_int : Integrable ind volume :=
    hf.norm.indicator (measurableSet_lt measurable_const continuous_abs.measurable)
  have hpt : ∀ τ : ℝ,
      ‖(Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) •
        (NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
          NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - Y)‖ ≤
      (4 * T * η * ‖Y‖) * ‖f τ‖ + (2 * ‖Y‖) * ind τ := by
    intro τ
    rw [norm_smul, norm_mul, norm_exp_I_mul_real, one_mul]
    have hEL_u := norm_exp_i_real_smul_le_one hEL_sa τ
    have hER_u : ‖NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER)‖ ≤ 1 := by
      simpa only [Complex.ofReal_neg] using norm_exp_i_real_smul_le_one hER_sa (-τ)
    have hind_nn : 0 ≤ ind τ := by
      dsimp [ind, Set.indicator]; split_ifs <;> positivity
    by_cases hτ : |τ| ≤ T
    · -- On `|τ| ≤ T`: `‖exp(i τ EL) Y exp(-i τ ER) - Y‖ ≤ 4 * T * η * ‖Y‖`.
      have hdecomp :
          NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
            NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - Y =
          (NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) - 1) * Y *
            NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) +
          Y * (NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - 1) := by
        rw [sub_mul, sub_mul, mul_sub, one_mul, mul_one]; abel
      have hEL_sub : ‖NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) - 1‖ ≤ 2 * T * η := by
        have hX : ‖((τ : ℂ) * Complex.I) • EL‖ = |τ| * ‖EL‖ := by
          rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        have hX_le : |τ| * ‖EL‖ ≤ T * η :=
          mul_le_mul hτ hR_loc (norm_nonneg _) hT.le
        have hexp2 : Real.exp (|τ| * ‖EL‖) ≤ 2 :=
          real_exp_le_two_of_le_half (hX_le.trans hTη_half)
        calc ‖NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) - 1‖
            ≤ (|τ| * ‖EL‖) * Real.exp (|τ| * ‖EL‖) := by
              simpa only [hX] using norm_exp_sub_one_le (((τ : ℂ) * Complex.I) • EL)
          _ ≤ (T * η) * 2 := mul_le_mul hX_le hexp2 (Real.exp_pos _).le (mul_nonneg hT.le hη)
          _ = 2 * T * η := by ring
      have hER_sub : ‖NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - 1‖ ≤ 2 * T * η := by
        have hX : ‖((-τ : ℂ) * Complex.I) • ER‖ = |τ| * ‖ER‖ := by
          rw [norm_smul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, mul_one]
        have hX_le : |τ| * ‖ER‖ ≤ T * η :=
          mul_le_mul hτ hQ_loc (norm_nonneg _) hT.le
        have hexp2 : Real.exp (|τ| * ‖ER‖) ≤ 2 :=
          real_exp_le_two_of_le_half (hX_le.trans hTη_half)
        calc ‖NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - 1‖
            ≤ (|τ| * ‖ER‖) * Real.exp (|τ| * ‖ER‖) := by
              simpa only [hX] using norm_exp_sub_one_le (((-τ : ℂ) * Complex.I) • ER)
          _ ≤ (T * η) * 2 := mul_le_mul hX_le hexp2 (Real.exp_pos _).le (mul_nonneg hT.le hη)
          _ = 2 * T * η := by ring
      have hdiff_le : ‖NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
          NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - Y‖ ≤ 4 * T * η * ‖Y‖ := by
        rw [hdecomp]
        have hA : ‖(NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) - 1) * Y *
            NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER)‖ ≤ 2 * T * η * ‖Y‖ := by
          calc _ ≤ ‖(NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) - 1) * Y‖ *
                ‖NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (‖NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) - 1‖ * ‖Y‖) * 1 :=
                mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) hER_u (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ ≤ (2 * T * η * ‖Y‖) * 1 := by
                have := mul_le_mul_of_nonneg_right hEL_sub (norm_nonneg Y)
                linarith
            _ = 2 * T * η * ‖Y‖ := mul_one _
        have hB : ‖Y * (NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - 1)‖ ≤
            2 * T * η * ‖Y‖ := by
          calc _ ≤ ‖Y‖ * ‖NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - 1‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖Y‖ * (2 * T * η) := mul_le_mul_of_nonneg_left hER_sub (norm_nonneg Y)
            _ = 2 * T * η * ‖Y‖ := by ring
        calc _ ≤ ‖(NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) - 1) * Y *
              NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER)‖ +
              ‖Y * (NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - 1)‖ := norm_add_le _ _
          _ ≤ 2 * T * η * ‖Y‖ + 2 * T * η * ‖Y‖ := add_le_add hA hB
          _ = 4 * T * η * ‖Y‖ := by ring
      have hmul := mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg (f τ))
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * ‖Y‖) hind_nn]
    · -- On `T < |τ|`: `‖exp(i τ EL) Y exp(-i τ ER) - Y‖ ≤ 2 * ‖Y‖` and `ind τ = ‖f τ‖`.
      push Not at hτ
      have hind_eq : ind τ = ‖f τ‖ := by
        dsimp [ind]
        exact Set.indicator_of_mem (show τ ∈ {t : ℝ | T < |t|} from hτ) _
      have hdiff_le : ‖NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
          NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - Y‖ ≤ 2 * ‖Y‖ := by
        have hprod : ‖NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
            NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER)‖ ≤ ‖Y‖ := by
          calc _ ≤ ‖NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y‖ *
                ‖NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (‖NormedSpace.exp (((τ : ℂ) * Complex.I) • EL)‖ * ‖Y‖) * 1 :=
                mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) hER_u (norm_nonneg _)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ ≤ (1 * ‖Y‖) * 1 := by nlinarith [norm_nonneg Y]
            _ = ‖Y‖ := by ring
        calc _ ≤ ‖NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
              NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER)‖ + ‖Y‖ := norm_sub_le _ _
          _ ≤ ‖Y‖ + ‖Y‖ := add_le_add hprod le_rfl
          _ = 2 * ‖Y‖ := by ring
      have hmul := mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg (f τ))
      rw [hind_eq]
      have hnn : 0 ≤ (4 * T * η * ‖Y‖) * ‖f τ‖ := by positivity
      linarith
  -- Integrate the pointwise bound and conclude `‖Y‖ = 0`.
  have hint_diff : Integrable (fun τ : ℝ =>
      (Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) •
        (NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
          NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - Y)) volume := by
    have h1 := hint_full.sub hint_main
    exact h1.congr (Eventually.of_forall fun τ => (smul_sub _ _ _).symm)
  have hint_rhs : Integrable (fun τ : ℝ =>
      (4 * T * η * ‖Y‖) * ‖f τ‖ + (2 * ‖Y‖) * ind τ) volume :=
    (hf.norm.const_mul _).add (hind_int.const_mul _)
  have hnorm_le : ‖fourierComplex f ω₀‖ * ‖Y‖ ≤ (3 / 4 * c₀) * ‖Y‖ := by
    calc ‖fourierComplex f ω₀‖ * ‖Y‖
        = ‖-(fourierComplex f ω₀ • Y)‖ := by rw [norm_neg, norm_smul]
      _ = ‖∫ τ : ℝ, (Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) •
            (NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
              NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - Y)‖ := by rw [hdiff_eq]
      _ ≤ ∫ τ : ℝ, ‖(Complex.exp (Complex.I * (ω₀ : ℂ) * (τ : ℂ)) * f τ) •
            (NormedSpace.exp (((τ : ℂ) * Complex.I) • EL) * Y *
              NormedSpace.exp (((-τ : ℂ) * Complex.I) • ER) - Y)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ τ : ℝ, ((4 * T * η * ‖Y‖) * ‖f τ‖ + (2 * ‖Y‖) * ind τ) :=
          MeasureTheory.integral_mono hint_diff.norm hint_rhs hpt
      _ = (4 * T * η * ‖Y‖) * (∫ τ : ℝ, ‖f τ‖) + (2 * ‖Y‖) * (∫ τ : ℝ, ind τ) := by
          rw [MeasureTheory.integral_add (hf.norm.const_mul _) (hind_int.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ = (4 * T * η * (∫ τ : ℝ, ‖f τ‖) + 2 * (∫ τ : ℝ, ind τ)) * ‖Y‖ := by ring
      _ ≤ (c₀ / 4 + c₀ / 2) * ‖Y‖ :=
          mul_le_mul_of_nonneg_right (add_le_add hbody htail) (norm_nonneg Y)
      _ = (3 / 4 * c₀) * ‖Y‖ := by ring
  have hY0 : ‖Y‖ = 0 := by
    have h1 : c₀ * ‖Y‖ ≤ ‖fourierComplex f ω₀‖ * ‖Y‖ :=
      mul_le_mul_of_nonneg_right hfhat (norm_nonneg Y)
    nlinarith [norm_nonneg Y]
  exact norm_eq_zero.mp hY0

end FourierAndVanishing

/-! ## 5. Pure-Kernel Proof of `ArvesonSpectralSubspaceAdditivity` (`C11b`) -/

section MainTheorem

/-- Pure-kernel proof of **C11b** (`ArvesonSpectralSubspaceAdditivity.{u}`): for a bounded
self-adjoint operator `A` on a complex Hilbert space `H`, orthogonal projections `P₁, P₂`
commuting with `A` localizing `A` to `[a, b]` and `[c, d]`, and `B ∈ B(H)` with
`arvesonSpec A B ⊆ [s, t]`, if `t + b < c ∨ d < s + a` then `P₂ * B * P₁ = 0`. -/
theorem arvesonSpectralSubspaceAdditivity_pure : ArvesonSpectralSubspaceAdditivity.{u} := by
  intro H _ _ _ A B P₁ P₂ a b c d s t hAsa hP1_2 hP1_sa hP1_A hP2_2 hP2_sa hP2_A
    hloc1 hloc2 hspec hdisj
  -- Degenerate cases `b < a` (so `P₁ = 0`) or `d < c` (so `P₂ = 0`).
  by_cases hab : a ≤ b
  · by_cases hcd : c ≤ d
    · -- Non-degenerate compact difference interval `I = [c - b, d - a]` disjoint from `[s, t]`.
      set I : Set ℝ := Set.Icc (c - b) (d - a)
      have hI_disj : ∀ ω ∈ I, ω ∉ arvesonSpec A B := by
        intro ω hω hmem
        have hst := hspec hmem
        rcases hdisj with h1 | h2
        · linarith [hω.1, hst.2]
        · linarith [hω.2, hst.1]
      -- At every `ω ∈ I`, choose an annihilating `L¹` kernel `f_ω`, truncation `T_ω`, and tolerance.
      have hpoint : ∀ ω : ℝ, ω ∈ I →
          ∃ (f : ℝ → ℂ) (c₀ T η : ℝ),
            Integrable f volume ∧ bochnerAdConvC A f B = 0 ∧
            0 < c₀ ∧ 0 < T ∧ 0 < η ∧
            c₀ < ‖fourierComplex f ω‖ ∧
            T * η ≤ 1 / 2 ∧
            4 * T * η * (∫ τ : ℝ, ‖f τ‖) ≤ c₀ / 4 ∧
            2 * (∫ τ : ℝ, ({r : ℝ | T < |r|}.indicator (fun r => ‖f r‖) τ)) ≤ c₀ / 2 := by
        intro ω hω
        have hnot := hI_disj ω hω
        simp only [arvesonSpec, Set.mem_ofPred_eq, not_forall] at hnot
        obtain ⟨f, hf, hconv, hfne⟩ := hnot
        set c₀ : ℝ := ‖fourierComplex f ω‖ / 2
        have hc₀ : 0 < c₀ := by
          have : 0 < ‖fourierComplex f ω‖ := norm_pos_iff.mpr hfne
          positivity
        obtain ⟨T, hT, htail_lt⟩ := exists_tail_integral_lt hf (by positivity : 0 < c₀ / 4)
        set L : ℝ := (∫ τ : ℝ, ‖f τ‖) + 1
        have hL_nn : 0 ≤ ∫ τ : ℝ, ‖f τ‖ := integral_nonneg fun _ => norm_nonneg _
        have hL_pos : 0 < L := by dsimp [L]; linarith
        set η : ℝ := min (1 / (2 * T)) (c₀ / (16 * T * L))
        have hη : 0 < η := lt_min (by positivity) (by positivity)
        have hTη : T * η ≤ 1 / 2 := by
          have h1 : η ≤ 1 / (2 * T) := min_le_left _ _
          have hmul := mul_le_mul_of_nonneg_left h1 hT.le
          have heq : T * (1 / (2 * T)) = 1 / 2 := by field_simp [hT.ne']
          linarith
        have hbody : 4 * T * η * (∫ τ : ℝ, ‖f τ‖) ≤ c₀ / 4 := by
          have h1 : η ≤ c₀ / (16 * T * L) := min_le_right _ _
          have h2 : 4 * T * η * (∫ τ : ℝ, ‖f τ‖) ≤ 4 * T * (c₀ / (16 * T * L)) * L := by
            have h3 : 4 * T * η ≤ 4 * T * (c₀ / (16 * T * L)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            exact mul_le_mul h3 (by dsimp [L]; linarith) hL_nn (by positivity)
          have heq : 4 * T * (c₀ / (16 * T * L)) * L = c₀ / 4 := by
            field_simp [hT.ne', hL_pos.ne']; ring
          linarith
        refine ⟨f, c₀, T, η, hf, hconv, hc₀, hT, hη, ?_, hTη, hbody, by linarith⟩
        dsimp [c₀]
        have : 0 < ‖fourierComplex f ω‖ := norm_pos_iff.mpr hfne
        linarith
      -- Package the per-point witness on the subtype `I` and extract a finite open subcover.
      let data : I → (ℝ → ℂ) × ℝ × ℝ × ℝ := fun ω =>
        let f := Classical.choose (hpoint ω.1 ω.2)
        let h1 := Classical.choose_spec (hpoint ω.1 ω.2)
        let c₀ := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let T := Classical.choose h2
        let h3 := Classical.choose_spec h2
        let η := Classical.choose h3
        (f, c₀, T, η)
      have hdata : ∀ ω : I,
          Integrable (data ω).1 volume ∧
          bochnerAdConvC A (data ω).1 B = 0 ∧
          0 < (data ω).2.1 ∧
          0 < (data ω).2.2.1 ∧
          0 < (data ω).2.2.2 ∧
          (data ω).2.1 < ‖fourierComplex (data ω).1 ω.1‖ ∧
          (data ω).2.2.1 * (data ω).2.2.2 ≤ 1 / 2 ∧
          4 * (data ω).2.2.1 * (data ω).2.2.2 * (∫ τ : ℝ, ‖(data ω).1 τ‖) ≤ (data ω).2.1 / 4 ∧
          2 * (∫ τ : ℝ, ({r : ℝ | (data ω).2.2.1 < |r|}.indicator
            (fun r => ‖(data ω).1 r‖) τ)) ≤ (data ω).2.1 / 2 := fun ω =>
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (hpoint ω.1 ω.2))))
      let U : I → Set ℝ := fun ω => {ξ : ℝ | (data ω).2.1 < ‖fourierComplex (data ω).1 ξ‖}
      have hU_open : ∀ ω : I, IsOpen (U ω) := fun ω =>
        isOpen_lt continuous_const (continuous_fourierComplex (hdata ω).1).norm
      have hI_cov : I ⊆ ⋃ ω : I, U ω := fun ξ hξ =>
        Set.mem_iUnion.mpr ⟨⟨ξ, hξ⟩, (hdata ⟨ξ, hξ⟩).2.2.2.2.2.1⟩
      obtain ⟨F, hF_cov⟩ := (isCompact_Icc (a := c - b) (b := d - a)).elim_finite_subcover U
        hU_open hI_cov
      -- Take a positive global tolerance `η ≤ η_ω` for all `ω ∈ F`.
      set η : ℝ := if hF : F.Nonempty then F.inf' hF (fun ω => (data ω).2.2.2) else 1
      have hη_pos : 0 < η := by
        dsimp [η]
        split_ifs with hF
        · exact (Finset.lt_inf'_iff hF).mpr fun ω _ => (hdata ω).2.2.2.2.1
        · exact zero_lt_one
      have hη_le : ∀ ω ∈ F, η ≤ (data ω).2.2.2 := by
        intro ω hω
        dsimp [η]
        split_ifs with hF
        · exact Finset.inf'_le (fun ω => (data ω).2.2.2) hω
        · exact absurd ⟨ω, hω⟩ hF
      -- Partition `P₁` on `[a, b]` and `P₂` on `[c, d]` at tolerance `η`.
      obtain ⟨N₁, Q, lam₁, hQ_sum, hQ_prop⟩ :=
        spectral_partition A P₁ a b η hAsa hP1_2 hP1_sa hP1_A hab hη_pos hloc1
      obtain ⟨N₂, R, lam₂, hR_sum, hR_prop⟩ :=
        spectral_partition A P₂ c d η hAsa hP2_2 hP2_sa hP2_A hcd hη_pos hloc2
      -- Prove `R k * B * Q j = 0` for every pair `(k, j)`.
      have hpair0 : ∀ (k : Fin N₂) (j : Fin N₁), R k * B * Q j = 0 := by
        intro k j
        have hQ := hQ_prop j
        have hR := hR_prop k
        have hdiff_mem : lam₂ k - lam₁ j ∈ I :=
          ⟨by linarith [hR.2.2.2.1.1, hQ.2.2.2.1.2], by linarith [hR.2.2.2.1.2, hQ.2.2.2.1.1]⟩
        have hcov_mem := hF_cov hdiff_mem
        rw [Set.mem_iUnion₂] at hcov_mem
        obtain ⟨ω, hωF, hξU⟩ := hcov_mem
        have hd := hdata ω
        have hηω : η ≤ (data ω).2.2.2 := hη_le ω hωF
        exact pair_eq_zero_of_localized hAsa
          hQ.1 hQ.2.1 hQ.2.2.1 hR.1 hR.2.1 hR.2.2.1
          (hQ.2.2.2.2.trans hηω) (hR.2.2.2.2.trans hηω)
          hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1.le
          (le_of_lt hξU)
          hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2
      -- Sum over all pairs `(k, j)` to get `P₂ * B * P₁ = 0`.
      calc P₂ * B * P₁
          = (∑ k : Fin N₂, R k) * B * (∑ j : Fin N₁, Q j) := by rw [hR_sum, hQ_sum]
        _ = ∑ k : Fin N₂, (R k * B) * (∑ j : Fin N₁, Q j) := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ k : Fin N₂, ∑ j : Fin N₁, R k * B * Q j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
        _ = 0 := by
            simp only [hpair0, Finset.sum_const_zero]
    · -- `d < c` implies `P₂ = 0`.
      have hP2_0 : P₂ = 0 := by
        apply ContinuousLinearMap.ext; intro v
        have hl := hloc2 v
        change P₂ v = 0
        by_contra hv0
        have hsq : 0 < ‖P₂ v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
        nlinarith
      rw [hP2_0, zero_mul, zero_mul]
  · -- `b < a` implies `P₁ = 0`.
    have hP1_0 : P₁ = 0 := by
      apply ContinuousLinearMap.ext; intro v
      have hl := hloc1 v
      change P₁ v = 0
      by_contra hv0
      have hsq : 0 < ‖P₁ v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      nlinarith
    rw [hP1_0, mul_zero]

end MainTheorem

end MicrotransitiveBanachSpacesAreHilbert.Problem15

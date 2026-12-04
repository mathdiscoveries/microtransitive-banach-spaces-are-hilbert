/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BComplexify
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BExpGroupAndProj
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BSpectralKit

/-!
# Bounded Skew-Adjoint `su(2)` Representations on Real Hilbert Spaces

Pure-kernel representation theory of a bounded skew-adjoint `su(2)` triple `(j₁, j₂, j₃)` on a
real Hilbert space `H` (`j_k† = -j_k`, `[j₁, j₂] = 2 j₃` cyclically), consuming
`SpectralProjectionSelfAdjoint` and `PeterWeylSU2CasimirDensity`:

* `su2Casimir j₁ j₂ j₃ = -(j₁² + j₂² + j₃²)`: positive self-adjoint and central.
* Weight-ladder analysis on each Casimir eigenspace `W_m = ker(Ω - m(m + 2) I)`:
  every approximate eigenvalue of `A₃ = i (j₃)_ℂ` on `(W_m)_ℂ` lies in `{m - 2r | 0 ≤ r ≤ m}`,
  giving exact orthogonal weight decomposition, parity `exp(π j₃) = (-1)^m I` on `W_m`, and
  global periodicity `exp(2π j₃) = I` on all of `H`.
* Pure spin-`1/2` quaternionic identities on `ker(Ω - 3 I)`:
  `j₁² = j₂² = j₃² = -1` and `j₁ j₂ = j₃` cyclically.
* Even-spin kernel theorem: every nonzero vector in `W_{2k}` yields a nonzero kernel vector of
  `j₃` inside `W_{2k}`, and if `⨆ k, ker(Ω - (2k)(2k+2) I)` has infinite-dimensional closure then
  `ker(j₃)` is infinite-dimensional.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace InnerProduct

universe u

section SU2Algebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Casimir operator `Ω = -(j₁² + j₂² + j₃²)` of a skew-adjoint `su(2)` triple. -/
def su2Casimir (j₁ j₂ j₃ : H →L[ℝ] H) : H →L[ℝ] H :=
  -(j₁ * j₁ + j₂ * j₂ + j₃ * j₃)

/-- A bounded skew-adjoint `su(2)` triple on a real Hilbert space `H`. -/
structure IsSU2Triple (j₁ j₂ j₃ : H →L[ℝ] H) : Prop where
  skew₁ : j₁† = -j₁
  skew₂ : j₂† = -j₂
  skew₃ : j₃† = -j₃
  br₁₂ : opBracket j₁ j₂ = (2 : ℝ) • j₃
  br₂₃ : opBracket j₂ j₃ = (2 : ℝ) • j₁
  br₃₁ : opBracket j₃ j₁ = (2 : ℝ) • j₂

theorem IsSU2Triple.cycle {j₁ j₂ j₃ : H →L[ℝ] H} (h : IsSU2Triple j₁ j₂ j₃) :
    IsSU2Triple j₂ j₃ j₁ :=
  ⟨h.skew₂, h.skew₃, h.skew₁, h.br₂₃, h.br₃₁, h.br₁₂⟩

omit [CompleteSpace H] in
theorem IsSU2Triple.casimir_cycle (j₁ j₂ j₃ : H →L[ℝ] H) :
    su2Casimir j₂ j₃ j₁ = su2Casimir j₁ j₂ j₃ := by
  simp only [su2Casimir]; abel

theorem IsSU2Triple.casimir_adjoint {j₁ j₂ j₃ : H →L[ℝ] H} (h : IsSU2Triple j₁ j₂ j₃) :
    (su2Casimir j₁ j₂ j₃)† = su2Casimir j₁ j₂ j₃ := by
  simp [su2Casimir, map_neg, map_add, adjoint_mul_eq,
    h.skew₁, h.skew₂, h.skew₃]

theorem IsSU2Triple.casimir_inner_self {j₁ j₂ j₃ : H →L[ℝ] H} (h : IsSU2Triple j₁ j₂ j₃) (v : H) :
    ⟪su2Casimir j₁ j₂ j₃ v, v⟫_ℝ = ‖j₁ v‖ ^ 2 + ‖j₂ v‖ ^ 2 + ‖j₃ v‖ ^ 2 := by
  have hsq : ∀ A : H →L[ℝ] H, A† = -A → ⟪(A * A) v, v⟫_ℝ = -(‖A v‖ ^ 2) := fun A hA => by
    change ⟪A (A v), v⟫_ℝ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, hA, neg_apply,
      inner_neg_right, real_inner_self_eq_norm_sq]
  simp only [su2Casimir, neg_apply, add_apply,
    inner_neg_left, inner_add_left, hsq j₁ h.skew₁, hsq j₂ h.skew₂, hsq j₃ h.skew₃]
  ring

theorem IsSU2Triple.casimir_comm₃ {j₁ j₂ j₃ : H →L[ℝ] H} (h : IsSU2Triple j₁ j₂ j₃) :
    su2Casimir j₁ j₂ j₃ * j₃ = j₃ * su2Casimir j₁ j₂ j₃ := by
  have h23 : j₂ * j₃ - j₃ * j₂ = (2 : ℝ) • j₁ := h.br₂₃
  have h31 : j₃ * j₁ - j₁ * j₃ = (2 : ℝ) • j₂ := h.br₃₁
  have h1 : j₁ * j₁ * j₃ - j₃ * (j₁ * j₁) = -(2 : ℝ) • (j₁ * j₂ + j₂ * j₁) := by
    have ha : j₁ * j₃ - j₃ * j₁ = -(2 : ℝ) • j₂ := by
      rw [← neg_sub, h31, neg_smul]
    calc j₁ * j₁ * j₃ - j₃ * (j₁ * j₁)
        = j₁ * (j₁ * j₃ - j₃ * j₁) + (j₁ * j₃ - j₃ * j₁) * j₁ := by noncomm_ring
      _ = j₁ * (-(2 : ℝ) • j₂) + (-(2 : ℝ) • j₂) * j₁ := by rw [ha]
      _ = -(2 : ℝ) • (j₁ * j₂ + j₂ * j₁) := by
          rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
  have h2 : j₂ * j₂ * j₃ - j₃ * (j₂ * j₂) = (2 : ℝ) • (j₂ * j₁ + j₁ * j₂) := by
    calc j₂ * j₂ * j₃ - j₃ * (j₂ * j₂)
        = j₂ * (j₂ * j₃ - j₃ * j₂) + (j₂ * j₃ - j₃ * j₂) * j₂ := by noncomm_ring
      _ = j₂ * ((2 : ℝ) • j₁) + ((2 : ℝ) • j₁) * j₂ := by rw [h23]
      _ = (2 : ℝ) • (j₂ * j₁ + j₁ * j₂) := by
          rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
  have hsum : (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) * j₃ - j₃ * (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) = 0 := by
    have : (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) * j₃ - j₃ * (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) =
        (j₁ * j₁ * j₃ - j₃ * (j₁ * j₁)) + (j₂ * j₂ * j₃ - j₃ * (j₂ * j₂)) := by noncomm_ring
    rw [this, h1, h2, neg_smul, add_comm (j₂ * j₁), neg_add_cancel]
  have hneg : su2Casimir j₁ j₂ j₃ * j₃ - j₃ * su2Casimir j₁ j₂ j₃ = 0 := by
    simp only [su2Casimir, neg_mul, mul_neg]
    have := congrArg Neg.neg hsum
    simpa [sub_eq_add_neg, add_comm] using this
  exact sub_eq_zero.1 hneg

theorem IsSU2Triple.casimir_comm₁ {j₁ j₂ j₃ : H →L[ℝ] H} (h : IsSU2Triple j₁ j₂ j₃) :
    su2Casimir j₁ j₂ j₃ * j₁ = j₁ * su2Casimir j₁ j₂ j₃ := by
  rw [← IsSU2Triple.casimir_cycle j₁ j₂ j₃]; exact h.cycle.casimir_comm₃

theorem IsSU2Triple.casimir_comm₂ {j₁ j₂ j₃ : H →L[ℝ] H} (h : IsSU2Triple j₁ j₂ j₃) :
    su2Casimir j₁ j₂ j₃ * j₂ = j₂ * su2Casimir j₁ j₂ j₃ := by
  rw [← IsSU2Triple.casimir_cycle j₁ j₂ j₃, ← IsSU2Triple.casimir_cycle j₂ j₃ j₁]
  exact h.cycle.cycle.casimir_comm₃

/-- Complexification of `exp(t • A)` on `Hc H` equals `exp((t : ℂ) • opC A)`. -/
theorem opC_exp (t : ℝ) (A : H →L[ℝ] H) :
    Hc.opC (NormedSpace.exp (t • A)) = NormedSpace.exp ((t : ℂ) • Hc.opC A) := by
  have hHasR : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • A) ^ k)
      (NormedSpace.exp (t • A)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • A)
  have hHasC : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • ((t : ℂ) • Hc.opC A) ^ k)
      (NormedSpace.exp ((t : ℂ) • Hc.opC A)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) ((t : ℂ) • Hc.opC A)
  have hpow : ∀ k : ℕ, ((t : ℂ) • Hc.opC A) ^ k = Hc.opC ((t • A) ^ k) := fun k => by
    induction k with
    | zero => ext z <;> rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, ← Hc.opC_smul, ← Hc.opC_mul]
  have hre_cont : Continuous fun q : Hc H => q.re :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      have h := Hc.norm_sq_eq (x - y)
      change ‖x - y‖ ^ 2 = ‖x.re - y.re‖ ^ 2 + ‖x.im - y.im‖ ^ 2 at h
      nlinarith [norm_nonneg (x - y), norm_nonneg (x.re - y.re), sq_nonneg ‖x.im - y.im‖]).continuous
  have him_cont : Continuous fun q : Hc H => q.im :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      have h := Hc.norm_sq_eq (x - y)
      change ‖x - y‖ ^ 2 = ‖x.re - y.re‖ ^ 2 + ‖x.im - y.im‖ ^ 2 at h
      nlinarith [norm_nonneg (x - y), norm_nonneg (x.im - y.im), sq_nonneg ‖x.re - y.re‖]).continuous
  ext w
  · have h1 := hHasR.map (AddMonoidHom.mk' (fun B : H →L[ℝ] H => B w.re) (fun _ _ => rfl))
      (ContinuousLinearMap.apply ℝ H w.re).continuous
    have h2 := hHasC.map (AddMonoidHom.mk' (fun B : Hc H →L[ℂ] Hc H => (B w).re) (fun _ _ => rfl))
      (hre_cont.comp (ContinuousLinearMap.apply ℂ (Hc H) w).continuous)
    refine h1.unique (h2.congr_fun fun k => ?_)
    change (((k.factorial : ℝ)⁻¹ • (t • A) ^ k) w.re) =
      ((((k.factorial : ℂ)⁻¹) • ((t : ℂ) • Hc.opC A) ^ k) w).re
    rw [hpow k]
    have hcf : ((k.factorial : ℂ)⁻¹) = (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    change ((k.factorial : ℝ)⁻¹ • ((t • A) ^ k) w.re) =
      ((k.factorial : ℂ)⁻¹).re • ((t • A) ^ k) w.re - ((k.factorial : ℂ)⁻¹).im • ((t • A) ^ k) w.im
    rw [hcf, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
  · have h1 := hHasR.map (AddMonoidHom.mk' (fun B : H →L[ℝ] H => B w.im) (fun _ _ => rfl))
      (ContinuousLinearMap.apply ℝ H w.im).continuous
    have h2 := hHasC.map (AddMonoidHom.mk' (fun B : Hc H →L[ℂ] Hc H => (B w).im) (fun _ _ => rfl))
      (him_cont.comp (ContinuousLinearMap.apply ℂ (Hc H) w).continuous)
    refine h1.unique (h2.congr_fun fun k => ?_)
    change (((k.factorial : ℝ)⁻¹ • (t • A) ^ k) w.im) =
      ((((k.factorial : ℂ)⁻¹) • ((t : ℂ) • Hc.opC A) ^ k) w).im
    rw [hpow k]
    have hcf : ((k.factorial : ℂ)⁻¹) = (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    change ((k.factorial : ℝ)⁻¹ • ((t • A) ^ k) w.im) =
      ((k.factorial : ℂ)⁻¹).im • ((t • A) ^ k) w.re + ((k.factorial : ℂ)⁻¹).re • ((t • A) ^ k) w.im
    rw [hcf, Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add]

/-- If `T v = c • v` for a bounded linear operator `T` on a complete `ℂ`-normed space, then
`exp(T) v = Complex.exp c • v`. -/
theorem exp_apply_of_eigvec {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {T : X →L[ℂ] X} {c : ℂ} {v : X} (hv : T v = c • v) :
    NormedSpace.exp T v = Complex.exp c • v := by
  have hpow : ∀ k : ℕ, (T ^ k) v = c ^ k • v := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, mul_comm, pow_succ']
  have hHasT : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • T ^ k) v) (NormedSpace.exp T v) := by
    have h := (by simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) T :
      HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • T ^ k) (NormedSpace.exp T))
    exact h.map (AddMonoidHom.mk' (fun B : X →L[ℂ] X => B v) (fun _ _ => rfl))
      (ContinuousLinearMap.apply ℂ X v).continuous
  have hHasC : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * c ^ k) • v) (Complex.exp c • v) := by
    have hc : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * c ^ k) (Complex.exp c) := by
      have h1 := NormedSpace.expSeries_div_hasSum_exp c
      rw [← Complex.exp_eq_exp_ℂ] at h1
      exact h1.congr_fun fun k => by rw [div_eq_inv_mul, mul_comm]
    exact hc.map (AddMonoidHom.mk' (fun a : ℂ => a • v) (fun a b => add_smul a b v))
      (continuous_id.smul continuous_const)
  refine hHasT.unique (hHasC.congr_fun fun k => ?_)
  change ((k.factorial : ℂ)⁻¹ • (T ^ k) v) = ((k.factorial : ℂ)⁻¹ * c ^ k) • v
  rw [hpow k, smul_smul]

end SU2Algebra

section CasimirWeightLadder

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The real Casimir eigenspace `W_m = ker(Ω - m(m + 2) I)` for `m : ℕ`. -/
def casimirSubspace (j₁ j₂ j₃ : H →L[ℝ] H) (m : ℕ) : Submodule ℝ H :=
  LinearMap.ker
    ((su2Casimir j₁ j₂ j₃ - ((m : ℝ) * ((m : ℝ) + 2)) • (1 : H →L[ℝ] H) : H →L[ℝ] H) : H →ₗ[ℝ] H)

omit [CompleteSpace H] in
theorem isClosed_casimirSubspace (j₁ j₂ j₃ : H →L[ℝ] H) (m : ℕ) :
    IsClosed (casimirSubspace j₁ j₂ j₃ m : Set H) :=
  ContinuousLinearMap.isClosed_ker _

/-- Every bounded `su(2)` triple on a complex Hilbert space `W` satisfying `Ω = m(m+2) I` has
exact spectrum of `A₃ = i J₃` contained in `{m - 2r | r ∈ Fin (m + 1)}`, yielding an exact
orthogonal weight decomposition `W = ⨁_{r=0}^m ker(A₃ - (m - 2r) I)`. -/
theorem su2_weight_decomp_of_casimir
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (A₁ A₂ A₃ : W →L[ℂ] W)
    (hA₁ : A₁† = A₁) (hA₂ : A₂† = A₂) (hA₃ : A₃† = A₃)
    (hbr₁₂ : A₁ * A₂ - A₂ * A₁ = ((2 : ℂ) * Complex.I) • A₃)
    (hbr₂₃ : A₂ * A₃ - A₃ * A₂ = ((2 : ℂ) * Complex.I) • A₁)
    (hbr₃₁ : A₃ * A₁ - A₁ * A₃ = ((2 : ℂ) * Complex.I) • A₂)
    (m : ℕ)
    (hCas : A₁ * A₁ + A₂ * A₂ + A₃ * A₃ = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : W →L[ℂ] W)) :
    ∃ Q : Fin (m + 1) → W →L[ℂ] W,
      (∀ r, IsOrthProj (Q r)) ∧
      (∑ r : Fin (m + 1), Q r = 1) ∧
      ∀ (r : Fin (m + 1)) (v : W),
        A₃ (Q r v) = ((((m : ℝ) - 2 * (r : ℝ)) : ℝ) : ℂ) • Q r v := by
  let Ep : W →L[ℂ] W := A₁ + Complex.I • A₂
  let Em : W →L[ℂ] W := A₁ - Complex.I • A₂
  have hEp_adj : Ep† = Em := by
    dsimp [Ep, Em]
    rw [map_add, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I, hA₁, hA₂,
      neg_smul, sub_eq_add_neg]
  have hEm_adj : Em† = Ep := by
    dsimp [Ep, Em]
    rw [map_sub, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I, hA₁, hA₂,
      neg_smul, sub_neg_eq_add]
  have hA3_Ep : A₃ * Ep - Ep * A₃ = (2 : ℂ) • Ep := by
    have h1 : A₃ * A₂ - A₂ * A₃ = -(((2 : ℂ) * Complex.I) • A₁) := by
      rw [← hbr₂₃]; abel
    calc A₃ * (A₁ + Complex.I • A₂) - (A₁ + Complex.I • A₂) * A₃
        = (A₃ * A₁ - A₁ * A₃) + Complex.I • (A₃ * A₂ - A₂ * A₃) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
      _ = ((2 : ℂ) * Complex.I) • A₂ + Complex.I • (-(((2 : ℂ) * Complex.I) • A₁)) := by
            rw [hbr₃₁, h1]
      _ = (2 : ℂ) • (A₁ + Complex.I • A₂) := by
            simp only [smul_neg, smul_smul, smul_add]
            have hc1 : -(Complex.I * (2 * Complex.I)) = (2 : ℂ) := by
              calc -(Complex.I * (2 * Complex.I)) = -(2 * (Complex.I * Complex.I)) := by ring
                _ = 2 := by rw [Complex.I_mul_I]; ring
            rw [← neg_smul, hc1]; abel
  have hEmEp : Em * Ep = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : W →L[ℂ] W) -
      A₃ * A₃ - (2 : ℂ) • A₃ := by
    have hcalc : Em * Ep = A₁ * A₁ + A₂ * A₂ + Complex.I • (A₁ * A₂ - A₂ * A₁) := by
      calc (A₁ - Complex.I • A₂) * (A₁ + Complex.I • A₂)
          = A₁ * A₁ + Complex.I • (A₁ * A₂) - Complex.I • (A₂ * A₁) -
              (Complex.I * Complex.I) • (A₂ * A₂) := by
              rw [sub_mul, mul_add, mul_add]
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; abel
        _ = A₁ * A₁ + A₂ * A₂ + Complex.I • (A₁ * A₂ - A₂ * A₁) := by
              rw [Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, smul_sub]; abel
    rw [hcalc, hbr₁₂, smul_smul]
    have hc : Complex.I * (2 * Complex.I) = -(2 : ℂ) := by
      calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    rw [hc, neg_smul]
    have h12 : A₁ * A₁ + A₂ * A₂ =
        (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : W →L[ℂ] W) - A₃ * A₃ :=
      eq_sub_of_add_eq hCas
    rw [h12]; abel
  have hEpEm : Ep * Em = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : W →L[ℂ] W) -
      A₃ * A₃ + (2 : ℂ) • A₃ := by
    have hcalc : Ep * Em = A₁ * A₁ + A₂ * A₂ - Complex.I • (A₁ * A₂ - A₂ * A₁) := by
      calc (A₁ + Complex.I • A₂) * (A₁ - Complex.I • A₂)
          = A₁ * A₁ - Complex.I • (A₁ * A₂) + Complex.I • (A₂ * A₁) -
              (Complex.I * Complex.I) • (A₂ * A₂) := by
              rw [add_mul, mul_sub, mul_sub]
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; abel
        _ = A₁ * A₁ + A₂ * A₂ - Complex.I • (A₁ * A₂ - A₂ * A₁) := by
              rw [Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, smul_sub]; abel
    rw [hcalc, hbr₁₂, smul_smul]
    have hc : Complex.I * (2 * Complex.I) = -(2 : ℂ) := by
      calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    rw [hc, neg_smul, sub_neg_eq_add]
    have h12 : A₁ * A₁ + A₂ * A₂ =
        (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : W →L[ℂ] W) - A₃ * A₃ :=
      eq_sub_of_add_eq hCas
    rw [h12]
  -- Key Step 1: Every approximate eigenvalue `μ : ℝ` of `A₃` lies in `{m - 2r | r ∈ Fin (m + 1)}`.
  have h_approx_quant : ∀ μ : ℝ,
      (∀ ε > (0 : ℝ), ∃ u : W, ‖u‖ = 1 ∧ ‖(A₃ - (μ : ℂ) • (1 : W →L[ℂ] W)) u‖ ≤ ε) →
      ∃ r : Fin (m + 1), μ = (m : ℝ) - 2 * (r : ℝ) := by
    intro μ hμ
    -- First, any approximate eigenvalue `λ` of `A₃` satisfies `-m ≤ λ ≤ m`.
    have hbounds : ∀ lam : ℝ,
        (∀ ε > (0 : ℝ), ∃ u : W, ‖u‖ = 1 ∧ ‖(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u‖ ≤ ε) →
        -(m : ℝ) ≤ lam ∧ lam ≤ (m : ℝ) := by
      intro lam hlam
      have hnonneg_p : 0 ≤ (m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 - 2 * lam := by
        by_contra hlt; push Not at hlt
        set gap := -((m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 - 2 * lam)
        have hgap : 0 < gap := by linarith
        set C := ‖A₃‖ + |lam| + 2 + 1
        have hC : 0 < C := by positivity
        obtain ⟨u, hu1, hu⟩ := hlam (min 1 (gap / (2 * C))) (lt_min one_pos (by positivity))
        have hu1' : ‖(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u‖ ≤ 1 := hu.trans (min_le_left _ _)
        have hu2' : ‖(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u‖ ≤ gap / (2 * C) :=
          hu.trans (min_le_right _ _)
        have hnorm_p : 0 ≤ RCLike.re ⟪(Em * Ep) u, u⟫_ℂ := by
          change 0 ≤ RCLike.re ⟪Em (Ep u), u⟫_ℂ
          rw [← ContinuousLinearMap.adjoint_inner_right, hEm_adj]
          simpa [sq] using sq_nonneg ‖Ep u‖
        have hdiff : RCLike.re ⟪(Em * Ep) u, u⟫_ℂ -
            ((m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 - 2 * lam) =
            -(RCLike.re ⟪(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u,
                (A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u⟫_ℂ) := by
          have hid : Em * Ep - (((m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 - 2 * lam : ℝ) : ℂ) •
                (1 : W →L[ℂ] W) =
              -((A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) *
                (A₃ - (lam : ℂ) • (1 : W →L[ℂ] W))) := by
            rw [hEmEp]
            ext v
            simp only [sub_apply, add_apply, neg_apply, mul_apply_eq_comp, smul_apply,
              one_apply_eq_self, map_sub, map_smul, smul_add, smul_smul]
            push_cast
            module
          have hinner_eq : ⟪(Em * Ep) u, u⟫_ℂ -
              (((m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 - 2 * lam : ℝ) : ℂ) =
              -⟪(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u,
                (A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u⟫_ℂ := by
            have h1 := congrArg (fun v => ⟪v, u⟫_ℂ) (DFunLike.congr_fun hid u)
            have hadj : (A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W))† =
                A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W) := by
              rw [map_add, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
                adjoint_one_eq, hA₃]
            have hlhs : ⟪(Em * Ep - (((m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 - 2 * lam : ℝ) : ℂ) •
                  (1 : W →L[ℂ] W)) u, u⟫_ℂ =
                ⟪(Em * Ep) u, u⟫_ℂ - (((m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 - 2 * lam : ℝ) : ℂ) := by
              simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
                Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u, hu1]
              push_cast; ring
            have hrhs : ⟪(-((A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) *
                  (A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)))) u, u⟫_ℂ =
                -⟪(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u,
                  (A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u⟫_ℂ := by
              change ⟪-((A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W))
                ((A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u)), u⟫_ℂ = _
              rw [inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right, hadj]
            rw [hlhs, hrhs] at h1
            exact h1
          have hre := congrArg RCLike.re hinner_eq
          simp only [map_sub, map_neg, RCLike.re_to_complex, Complex.ofReal_re] at hre
          exact hre
        have hnorm_fac : ‖(A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u‖ ≤ C := by
          calc ‖A₃ u + ((lam + 2 : ℝ) : ℂ) • u‖
              ≤ ‖A₃ u‖ + ‖((lam + 2 : ℝ) : ℂ) • u‖ := norm_add_le _ _
            _ ≤ ‖A₃‖ * 1 + |lam + 2| * 1 := by
                gcongr
                · rw [← hu1]; exact A₃.le_opNorm u
                · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hu1]
            _ ≤ ‖A₃‖ + (|lam| + 2) := by
                have := abs_add_le lam 2; norm_num at this; linarith
            _ ≤ C := by dsimp [C]; linarith
        have hsmall : |RCLike.re ⟪(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u,
            (A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u⟫_ℂ| ≤ gap / 2 := by
          calc |RCLike.re _| ≤ ‖⟪(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u,
                  (A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u⟫_ℂ‖ := RCLike.abs_re_le_norm _
            _ ≤ ‖(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u‖ *
                  ‖(A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u‖ := norm_inner_le_norm _ _
            _ ≤ (gap / (2 * C)) * C :=
                mul_le_mul hu2' hnorm_fac (norm_nonneg _) (by positivity)
            _ = gap / 2 := by field_simp [hC.ne']
        linarith [(abs_le.1 hsmall).1, (abs_le.1 hsmall).2]
      have hnonneg_m : 0 ≤ (m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 + 2 * lam := by
        by_contra hlt; push Not at hlt
        set gap := -((m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 + 2 * lam)
        have hgap : 0 < gap := by linarith
        set C := ‖A₃‖ + |lam| + 2 + 1
        have hC : 0 < C := by positivity
        obtain ⟨u, hu1, hu⟩ := hlam (gap / (2 * C)) (by positivity)
        have hnorm_m : 0 ≤ RCLike.re ⟪(Ep * Em) u, u⟫_ℂ := by
          change 0 ≤ RCLike.re ⟪Ep (Em u), u⟫_ℂ
          rw [← ContinuousLinearMap.adjoint_inner_right, hEp_adj]
          simpa [sq] using sq_nonneg ‖Em u‖
        have hdiff : RCLike.re ⟪(Ep * Em) u, u⟫_ℂ -
            ((m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 + 2 * lam) =
            -(RCLike.re ⟪(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u,
                (A₃ + ((lam - 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u⟫_ℂ) := by
          have hid : Ep * Em - (((m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 + 2 * lam : ℝ) : ℂ) •
                (1 : W →L[ℂ] W) =
              -((A₃ + ((lam - 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) *
                (A₃ - (lam : ℂ) • (1 : W →L[ℂ] W))) := by
            rw [hEpEm]
            ext v
            simp only [sub_apply, add_apply, neg_apply, mul_apply_eq_comp, smul_apply,
              one_apply_eq_self, map_sub, map_smul, smul_add, smul_smul]
            push_cast
            module
          have hinner_eq : ⟪(Ep * Em) u, u⟫_ℂ -
              (((m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 + 2 * lam : ℝ) : ℂ) =
              -⟪(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u,
                (A₃ + ((lam - 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u⟫_ℂ := by
            have h1 := congrArg (fun v => ⟪v, u⟫_ℂ) (DFunLike.congr_fun hid u)
            have hadj : (A₃ + ((lam - 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W))† =
                A₃ + ((lam - 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W) := by
              rw [map_add, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
                adjoint_one_eq, hA₃]
            have hlhs : ⟪(Ep * Em - (((m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 + 2 * lam : ℝ) : ℂ) •
                  (1 : W →L[ℂ] W)) u, u⟫_ℂ =
                ⟪(Ep * Em) u, u⟫_ℂ - (((m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 + 2 * lam : ℝ) : ℂ) := by
              simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
                Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u, hu1]
              push_cast; ring
            have hrhs : ⟪(-((A₃ + ((lam - 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) *
                  (A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)))) u, u⟫_ℂ =
                -⟪(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u,
                  (A₃ + ((lam - 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u⟫_ℂ := by
              change ⟪-((A₃ + ((lam - 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W))
                ((A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u)), u⟫_ℂ = _
              rw [inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right, hadj]
            rw [hlhs, hrhs] at h1
            exact h1
          have hre := congrArg RCLike.re hinner_eq
          simp only [map_sub, map_neg, RCLike.re_to_complex, Complex.ofReal_re] at hre
          exact hre
        have hnorm_fac : ‖(A₃ + ((lam - 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u‖ ≤ C := by
          calc ‖A₃ u + ((lam - 2 : ℝ) : ℂ) • u‖
              ≤ ‖A₃ u‖ + ‖((lam - 2 : ℝ) : ℂ) • u‖ := norm_add_le _ _
            _ ≤ ‖A₃‖ * 1 + |lam - 2| * 1 := by
                gcongr
                · rw [← hu1]; exact A₃.le_opNorm u
                · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hu1]
            _ ≤ ‖A₃‖ + (|lam| + 2) := by
                have := abs_sub lam 2; norm_num at this; linarith
            _ ≤ C := by dsimp [C]; linarith
        have hsmall : |RCLike.re ⟪(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u,
            (A₃ + ((lam - 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u⟫_ℂ| ≤ gap / 2 := by
          calc |RCLike.re _| ≤ ‖⟪(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u,
                  (A₃ + ((lam - 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u⟫_ℂ‖ := RCLike.abs_re_le_norm _
            _ ≤ ‖(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u‖ *
                  ‖(A₃ + ((lam - 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u‖ := norm_inner_le_norm _ _
            _ ≤ (gap / (2 * C)) * C :=
                mul_le_mul hu hnorm_fac (norm_nonneg _) (by positivity)
            _ = gap / 2 := by field_simp [hC.ne']
        linarith [(abs_le.1 hsmall).1, (abs_le.1 hsmall).2]
      constructor <;> nlinarith
    -- Raising step: if `lam` is an approximate eigenvalue and `lam ≠ m`, then `lam + 2` is too!
    have hraise : ∀ lam : ℝ,
        (∀ ε > (0 : ℝ), ∃ u : W, ‖u‖ = 1 ∧ ‖(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u‖ ≤ ε) →
        lam ≠ (m : ℝ) →
        ∀ ε > (0 : ℝ), ∃ u : W, ‖u‖ = 1 ∧ ‖(A₃ - ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u‖ ≤ ε := by
      intro lam hlam hne
      have ⟨hlo, hhi⟩ := hbounds lam hlam
      have hc_pos : 0 < (m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 - 2 * lam := by
        have hfac : (m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 - 2 * lam =
            ((m : ℝ) - lam) * ((m : ℝ) + lam + 2) := by ring
        rw [hfac]
        exact mul_pos (by linarith [lt_of_le_of_ne hhi hne]) (by linarith)
      set c := (m : ℝ) * ((m : ℝ) + 2) - lam ^ 2 - 2 * lam
      have hsc_pos : 0 < Real.sqrt (c / 2) := Real.sqrt_pos.2 (half_pos hc_pos)
      intro ε hε
      set C := ‖A₃‖ + |lam| + 2 + 1
      have hC : 0 < C := by positivity
      set δ := min (c / (2 * C)) (ε * Real.sqrt (c / 2) / (‖Ep‖ + 1))
      have hδ : 0 < δ := lt_min (by positivity) (by positivity)
      obtain ⟨u, hu1, hu⟩ := hlam δ hδ
      have hEp_lb : c / 2 ≤ ‖Ep u‖ ^ 2 := by
        have hnorm_sq : ‖Ep u‖ ^ 2 = RCLike.re ⟪(Em * Ep) u, u⟫_ℂ := by
          change _ = RCLike.re ⟪Em (Ep u), u⟫_ℂ
          rw [← ContinuousLinearMap.adjoint_inner_right, hEm_adj]
          simp [sq]
        have hid : Em * Ep - (c : ℂ) • (1 : W →L[ℂ] W) =
            -((A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) *
              (A₃ - (lam : ℂ) • (1 : W →L[ℂ] W))) := by
          rw [hEmEp]
          ext v
          simp only [c, sub_apply, add_apply, neg_apply, mul_apply_eq_comp, smul_apply,
            one_apply_eq_self, map_sub, map_smul, smul_add, smul_smul]
          push_cast; module
        have hinner_eq : ⟪(Em * Ep) u, u⟫_ℂ - (c : ℂ) =
            -⟪(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u,
              (A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u⟫_ℂ := by
          have h1 := congrArg (fun v => ⟪v, u⟫_ℂ) (DFunLike.congr_fun hid u)
          have hadj : (A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W))† =
              A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W) := by
            rw [map_add, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
              adjoint_one_eq, hA₃]
          have hlhs : ⟪(Em * Ep - (c : ℂ) • (1 : W →L[ℂ] W)) u, u⟫_ℂ =
              ⟪(Em * Ep) u, u⟫_ℂ - (c : ℂ) := by
            simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
              Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u, hu1]
            push_cast; ring
          have hrhs : ⟪(-((A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) *
                (A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)))) u, u⟫_ℂ =
              -⟪(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u,
                (A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u⟫_ℂ := by
            change ⟪-((A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W))
              ((A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u)), u⟫_ℂ = _
            rw [inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right, hadj]
          rw [hlhs, hrhs] at h1
          exact h1
        have hre := congrArg RCLike.re hinner_eq
        simp only [map_sub, map_neg, RCLike.re_to_complex, Complex.ofReal_re] at hre
        have hnorm_fac : ‖(A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u‖ ≤ C := by
          calc ‖A₃ u + ((lam + 2 : ℝ) : ℂ) • u‖
              ≤ ‖A₃ u‖ + ‖((lam + 2 : ℝ) : ℂ) • u‖ := norm_add_le _ _
            _ ≤ ‖A₃‖ * 1 + |lam + 2| * 1 := by
                gcongr
                · rw [← hu1]; exact A₃.le_opNorm u
                · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hu1]
            _ ≤ ‖A₃‖ + (|lam| + 2) := by
                have := abs_add_le lam 2; norm_num at this; linarith
            _ ≤ C := by dsimp [C]; linarith
        have hsmall : |RCLike.re ⟪(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u,
            (A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u⟫_ℂ| ≤ c / 2 := by
          calc |RCLike.re _| ≤ ‖⟪(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u,
                  (A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u⟫_ℂ‖ := RCLike.abs_re_le_norm _
            _ ≤ ‖(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u‖ *
                  ‖(A₃ + ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u‖ := norm_inner_le_norm _ _
            _ ≤ (c / (2 * C)) * C :=
                mul_le_mul (hu.trans (min_le_left _ _)) hnorm_fac (norm_nonneg _) (by positivity)
            _ = c / 2 := by field_simp [hC.ne']
        simp only [RCLike.re_to_complex] at hnorm_sq hsmall
        linarith [(abs_le.1 hsmall).1, (abs_le.1 hsmall).2, hnorm_sq]
      have hEp_norm : Real.sqrt (c / 2) ≤ ‖Ep u‖ := by
        have h := Real.sqrt_le_sqrt hEp_lb
        rwa [Real.sqrt_sq (norm_nonneg _)] at h
      have hEp_pos : 0 < ‖Ep u‖ := hsc_pos.trans_le hEp_norm
      let w : W := ((‖Ep u‖⁻¹ : ℝ) : ℂ) • Ep u
      have hw1 : ‖w‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hEp_pos,
          inv_mul_cancel₀ hEp_pos.ne']
      refine ⟨w, hw1, ?_⟩
      have hcomm_u : (A₃ - ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) (Ep u) =
          Ep ((A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u) := by
        have h1 := DFunLike.congr_fun hA3_Ep u
        change A₃ (Ep u) - Ep (A₃ u) = (2 : ℂ) • Ep u at h1
        simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]
        push_cast
        have : A₃ (Ep u) = Ep (A₃ u) + (2 : ℂ) • Ep u := eq_add_of_sub_eq' h1
        rw [this, add_smul]
        abel
      rw [show (A₃ - ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) w =
            ((‖Ep u‖⁻¹ : ℝ) : ℂ) • ((A₃ - ((lam + 2 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) (Ep u)) from
          map_smul _ _ _, hcomm_u, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_of_pos hEp_pos]
      have hinv : ‖Ep u‖⁻¹ ≤ (Real.sqrt (c / 2))⁻¹ := inv_anti₀ hsc_pos hEp_norm
      have hu2 : ‖(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u‖ ≤ ε * Real.sqrt (c / 2) / (‖Ep‖ + 1) :=
        hu.trans (min_le_right _ _)
      calc ‖Ep u‖⁻¹ * ‖Ep ((A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u)‖
          ≤ (Real.sqrt (c / 2))⁻¹ * (‖Ep‖ * ‖(A₃ - (lam : ℂ) • (1 : W →L[ℂ] W)) u‖) :=
            mul_le_mul hinv (Ep.le_opNorm _) (norm_nonneg _) (by positivity)
        _ ≤ (Real.sqrt (c / 2))⁻¹ * ((‖Ep‖ + 1) * (ε * Real.sqrt (c / 2) / (‖Ep‖ + 1))) := by
            gcongr; linarith
        _ = ε := by field_simp [hsc_pos.ne', (by positivity : ‖Ep‖ + 1 ≠ 0)]
    -- Induction: starting from `μ`, raising `m + 1` times would reach `μ + 2(m + 1) > m`, impossible!
    by_contra hnone
    push Not at hnone
    have hstep : ∀ k : ℕ, k ≤ m + 1 →
        ∀ ε > (0 : ℝ), ∃ u : W, ‖u‖ = 1 ∧ ‖(A₃ - ((μ + 2 * (k : ℝ) : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u‖ ≤ ε := by
      intro k hk
      induction k with
      | zero => simpa using hμ
      | succ k ih =>
        have hk' : k < m + 1 := Nat.lt_of_succ_le hk
        have hne : μ + 2 * (k : ℝ) ≠ (m : ℝ) := fun heq =>
          hnone ⟨k, hk'⟩ (by linarith)
        have hraised := hraise (μ + 2 * (k : ℝ)) (ih (Nat.le_of_succ_le hk)) hne
        simpa [Nat.cast_succ, mul_add, add_assoc] using hraised
    have hhi_last := (hbounds (μ + 2 * ((m + 1 : ℕ) : ℝ)) (hstep (m + 1) le_rfl)).2
    have hlo_first := (hbounds μ hμ).1
    push_cast at hhi_last
    linarith
  -- Key Step 2: Construct spectral cuts `P_k` at half-integer midpoints `m - 2r + 1` (none in weights!).
  -- Specifically, for each `r : Fin (m + 1)`, define `Q r = P_{m - 2r + 1} - P_{m - 2r - 1}`
  -- where `P_a` is the spectral projection of `A₃` for `(-∞, a]`.
  -- Actually even simpler: list the `m + 2` cuts `c(k) = (m : ℝ) - 2 * (m : ℝ) - 1 + 2 * (k : ℝ) = 2k - m - 1`
  -- for `k = 0, ..., m + 1`. Notice `c(0) = -m - 1 < -m` and `c(m + 1) = m + 1 > m`,
  -- and `(c(k), c(k + 1))` contains the unique weight `2k - m = m - 2(m - k)`!
  have hcut : ∀ a : ℝ, ∃ P : W →L[ℂ] W,
      IsOrthProj P ∧ (∀ S : W →L[ℂ] W, S * A₃ = A₃ * S → S * P = P * S) ∧
      (∀ v : W, RCLike.re ⟪A₃ (P v), P v⟫_ℂ ≤ a * ‖P v‖ ^ 2) ∧
      (∀ v : W, a * ‖((1 : W →L[ℂ] W) - P) v‖ ^ 2 ≤
        RCLike.re ⟪A₃ (((1 : W →L[ℂ] W) - P) v), ((1 : W →L[ℂ] W) - P) v⟫_ℂ) := fun a => by
    obtain ⟨P, h1, h2, h3, h4, h5⟩ := hSpec ℂ W A₃ hA₃ a
    exact ⟨P, ⟨h1, h2⟩, h3, h4, h5⟩
  choose P hP_proj hP_comm hP_le hP_ge using hcut
  -- Any spectral interval `[a, b]` disjoint from `{m - 2r | r ∈ Fin (m + 1)}` has zero projection!
  have hgap_zero : ∀ {a b : ℝ}, a < b →
      (∀ r : Fin (m + 1), ¬ (a ≤ (m : ℝ) - 2 * (r : ℝ) ∧ (m : ℝ) - 2 * (r : ℝ) ≤ b)) →
      P b - P a = 0 := by
    intro a b hab hdisj
    have hPaPb : P a * P b = P b * P a := hP_comm b (P a) (hP_comm a A₃ rfl).symm
    have hmul : P b * P a = P a :=
      spectralProj_mul_eq_of_lt hab (hP_proj a) (hP_proj b) hPaPb (hP_le a) (hP_ge b)
    let Q := P b - P a
    have hQ : IsOrthProj Q := isOrthProj_sub_of_mul_eq (hP_proj b) (hP_proj a) hmul
    have hQA3 : Q * A₃ = A₃ * Q := by
      simp [Q, sub_mul, mul_sub, hP_comm b A₃ rfl, hP_comm a A₃ rfl]
    by_contra hQ0
    have hsub : ∀ R₁ R₂ : W →L[ℂ] W, IsOrthProj R₁ → IsOrthProj R₂ → R₁ * R₂ = R₂ * R₁ →
        R₁ ≠ 0 → R₁ * R₂ ≠ 0 ∨ R₁ * ((1 : W →L[ℂ] W) - R₂) ≠ 0 := by
      intro R₁ R₂ _ _ _ hR0; by_contra h; push Not at h; apply hR0
      calc R₁ = R₁ * R₂ + R₁ * ((1 : W →L[ℂ] W) - R₂) := by noncomm_ring
        _ = 0 := by rw [h.1, h.2, add_zero]
    obtain ⟨μ, hμ⟩ := exists_joint_approx_spectrum_of_subadditive hSpec
      (d := 1) (fun _ => A₃) (fun _ => hA₃) (fun _ _ => rfl)
      hQ (fun _ => hQA3) (fun R => R ≠ 0) hsub hQ0
    -- `μ 0` is an approximate eigenvalue of `A₃` AND lies in `[a, b]`!
    have hμ_approx : ∀ ε > (0 : ℝ), ∃ u : W, ‖u‖ = 1 ∧
        ‖(A₃ - ((μ 0 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u‖ ≤ ε := by
      intro ε hε
      obtain ⟨R, hR, _, _, hR0, hloc⟩ := hμ ε hε
      have hex : ∃ v : W, R v ≠ 0 := by by_contra h; push Not at h; exact hR0 (by ext v; exact h v)
      obtain ⟨v, hv⟩ := hex
      let u : W := ((‖R v‖⁻¹ : ℝ) : ℂ) • R v
      have hRu : R u = u := by
        simp only [u, map_smul]; congr 1; exact DFunLike.congr_fun hR.1 v
      have hu1 : ‖u‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.2 hv), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      refine ⟨u, hu1, ?_⟩
      have h := hloc 0 u; rwa [hRu, hu1, mul_one] at h
    obtain ⟨r, hr⟩ := h_approx_quant (μ 0) hμ_approx
    -- Also `a ≤ μ 0 ≤ b` because every `R` from `hμ` satisfies `Q * R = R`!
    have hμ_in : a ≤ μ 0 ∧ μ 0 ≤ b := by
      constructor
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨R, hR, hQR, _, hR0, hloc⟩ := hμ ε hε
        have hex : ∃ v : W, R v ≠ 0 := by by_contra h; push Not at h; exact hR0 (by ext v; exact h v)
        obtain ⟨v, hv⟩ := hex
        let u : W := ((‖R v‖⁻¹ : ℝ) : ℂ) • R v
        have hRu : R u = u := by
          simp only [u, map_smul]; congr 1; exact DFunLike.congr_fun hR.1 v
        have hQu : Q u = u := by
          have : Q (R u) = R u := DFunLike.congr_fun hQR u
          rwa [hRu] at this
        have h1Pa : ((1 : W →L[ℂ] W) - P a) u = u := by
          have hPaQ : P a * Q = 0 := by
            calc P a * (P b - P a) = P a * P b - P a * P a := by noncomm_ring
              _ = P b * P a - P a := by rw [hPaPb, (hP_proj a).1]
              _ = 0 := by rw [hmul, sub_self]
          have : ((1 : W →L[ℂ] W) - P a) * Q = Q := by simp [sub_mul, hPaQ]
          have h2 := DFunLike.congr_fun this u
          change ((1 : W →L[ℂ] W) - P a) (Q u) = Q u at h2
          rwa [hQu] at h2
        have hu1 : ‖u‖ = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.2 hv), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
        have hge := hP_ge a u; rw [h1Pa, hu1, one_pow, mul_one] at hge
        have hclose : ‖(A₃ - ((μ 0 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u‖ ≤ ε := by
          have h := hloc 0 u; rwa [hRu, hu1, mul_one] at h
        have hdiff : |RCLike.re ⟪A₃ u, u⟫_ℂ - μ 0| ≤ ε := by
          have h1 : RCLike.re ⟪(A₃ - ((μ 0 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u, u⟫_ℂ =
              RCLike.re ⟪A₃ u, u⟫_ℂ - μ 0 := by
            rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
              Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u, hu1]
            rw [RCLike.ofReal_one, one_pow, mul_one, map_sub, RCLike.re_to_complex,
              RCLike.re_to_complex, Complex.ofReal_re]
          rw [← h1]
          calc |RCLike.re ⟪(A₃ - ((μ 0 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u, u⟫_ℂ|
              ≤ ‖⟪(A₃ - ((μ 0 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u, u⟫_ℂ‖ := RCLike.abs_re_le_norm _
            _ ≤ ‖(A₃ - ((μ 0 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u‖ * ‖u‖ := norm_inner_le_norm _ _
            _ ≤ ε * 1 := by rw [hu1]; gcongr
            _ = ε := mul_one ε
        linarith [(abs_le.1 hdiff).2]
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨R, hR, hQR, _, hR0, hloc⟩ := hμ ε hε
        have hex : ∃ v : W, R v ≠ 0 := by by_contra h; push Not at h; exact hR0 (by ext v; exact h v)
        obtain ⟨v, hv⟩ := hex
        let u : W := ((‖R v‖⁻¹ : ℝ) : ℂ) • R v
        have hRu : R u = u := by
          simp only [u, map_smul]; congr 1; exact DFunLike.congr_fun hR.1 v
        have hQu : Q u = u := by
          have : Q (R u) = R u := DFunLike.congr_fun hQR u
          rwa [hRu] at this
        have hPb : P b u = u := by
          have : P b * Q = Q := by simp [Q, mul_sub, (hP_proj b).1, hmul]
          have h2 := DFunLike.congr_fun this u
          change P b (Q u) = Q u at h2
          rwa [hQu] at h2
        have hu1 : ‖u‖ = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.2 hv), inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
        have hle := hP_le b u; rw [hPb, hu1, one_pow, mul_one] at hle
        have hclose : ‖(A₃ - ((μ 0 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u‖ ≤ ε := by
          have h := hloc 0 u; rwa [hRu, hu1, mul_one] at h
        have hdiff : |RCLike.re ⟪A₃ u, u⟫_ℂ - μ 0| ≤ ε := by
          have h1 : RCLike.re ⟪(A₃ - ((μ 0 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u, u⟫_ℂ =
              RCLike.re ⟪A₃ u, u⟫_ℂ - μ 0 := by
            rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
              Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u, hu1]
            rw [RCLike.ofReal_one, one_pow, mul_one, map_sub, RCLike.re_to_complex,
              RCLike.re_to_complex, Complex.ofReal_re]
          rw [← h1]
          calc |RCLike.re ⟪(A₃ - ((μ 0 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u, u⟫_ℂ|
              ≤ ‖⟪(A₃ - ((μ 0 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u, u⟫_ℂ‖ := RCLike.abs_re_le_norm _
            _ ≤ ‖(A₃ - ((μ 0 : ℝ) : ℂ) • (1 : W →L[ℂ] W)) u‖ * ‖u‖ := norm_inner_le_norm _ _
            _ ≤ ε * 1 := by rw [hu1]; gcongr
            _ = ε := mul_one ε
        linarith [(abs_le.1 hdiff).1]
    rw [hr] at hμ_in
    exact hdisj r hμ_in
  -- Key Step 3: `P (-m - 1) = 0` and `P (m + 1) = 1`.
  have hP_lo : P (-(m : ℝ) - 1) = 0 := by
    let M := -(‖A₃‖ + (m : ℝ) + 2)
    have hPM : P M = 0 := spectralProj_eq_zero_of_lt_neg_norm (by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) m]) (hP_le M)
    have hgap : P (-(m : ℝ) - 1) - P M = 0 := hgap_zero (by dsimp [M]; linarith [norm_nonneg A₃])
      fun r ⟨_, h2⟩ => by
        have hrm : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ r.2
        linarith
    rw [hPM, sub_zero] at hgap; exact hgap
  have hP_hi : P ((m : ℝ) + 1) = 1 := by
    let M := ‖A₃‖ + (m : ℝ) + 2
    have hPM : P M = 1 := spectralProj_eq_one_of_norm_lt (by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) m]) (hP_ge M)
    have hgap : P M - P ((m : ℝ) + 1) = 0 := hgap_zero (by dsimp [M]; linarith [norm_nonneg A₃])
      fun r ⟨h1, _⟩ => by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _; linarith
    rw [hPM] at hgap
    exact (sub_eq_zero.1 hgap).symm
  -- Define `Q r := P (m - 2r + 1) - P (m - 2r - 1)` for `r : Fin (m + 1)`.
  let Q : Fin (m + 1) → W →L[ℂ] W := fun r =>
    P ((m : ℝ) - 2 * (r : ℝ) + 1) - P ((m : ℝ) - 2 * (r : ℝ) - 1)
  refine ⟨Q, fun r => ?_, ?_, fun r v => ?_⟩
  · have hlt : (m : ℝ) - 2 * (r : ℝ) - 1 < (m : ℝ) - 2 * (r : ℝ) + 1 := by linarith
    have hcomm := hP_comm ((m : ℝ) - 2 * (r : ℝ) + 1) (P ((m : ℝ) - 2 * (r : ℝ) - 1))
      (hP_comm _ A₃ rfl).symm
    have hmul := spectralProj_mul_eq_of_lt hlt (hP_proj _) (hP_proj _) hcomm (hP_le _) (hP_ge _)
    exact isOrthProj_sub_of_mul_eq (hP_proj _) (hP_proj _) hmul
  · -- Telescoping sum `∑_{r=0}^m (P(m - 2r + 1) - P(m - 2r - 1)) = P(m + 1) - P(-m - 1) = 1`.
    have htel : ∀ k : ℕ,
        ∑ i ∈ Finset.range k, (P ((m : ℝ) - 2 * (i : ℝ) + 1) - P ((m : ℝ) - 2 * (i : ℝ) - 1)) =
          P ((m : ℝ) + 1) - P ((m : ℝ) - 2 * (k : ℝ) + 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep : (m : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) + 1 = (m : ℝ) - 2 * (k : ℝ) - 1 := by
          push_cast; ring
        rw [hstep]; abel
    have hsum_eq : ∑ r : Fin (m + 1), Q r =
        ∑ i ∈ Finset.range (m + 1),
          (P ((m : ℝ) - 2 * (i : ℝ) + 1) - P ((m : ℝ) - 2 * (i : ℝ) - 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        P ((m : ℝ) - 2 * (i : ℝ) + 1) - P ((m : ℝ) - 2 * (i : ℝ) - 1))]
    rw [hsum_eq, htel (m + 1)]
    have hlast : (m : ℝ) - 2 * ((m + 1 : ℕ) : ℝ) + 1 = -(m : ℝ) - 1 := by push_cast; ring
    rw [hlast, hP_hi, hP_lo, sub_zero]
  · -- For every `δ ∈ (0, 1)`, `Q r = P (w + δ) - P (w - δ)` where `w = m - 2r`, so
    -- `‖(A₃ - w • 1)(Q r v)‖ ≤ δ ‖Q r v‖`; letting `δ → 0` gives `A₃ (Q r v) = w • Q r v`!
    set w : ℝ := (m : ℝ) - 2 * (r : ℝ)
    suffices h0 : ‖(A₃ - ((w : ℝ) : ℂ) • (1 : W →L[ℂ] W)) (Q r v)‖ = 0 by
      exact sub_eq_zero.1 (norm_eq_zero.1 h0)
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
    rw [zero_add]
    set δ : ℝ := min (1 / 2) (ε / (‖Q r v‖ + 1))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hgap1 : P (w + 1) - P (w + δ) = 0 := hgap_zero (by linarith) fun r' ⟨h1, h2⟩ => by
      have hdiff : (r : ℝ) - (r' : ℝ) = ((r : ℤ) - (r' : ℤ) : ℝ) := by push_cast; rfl
      have hbd1 : δ ≤ 2 * ((r : ℝ) - (r' : ℝ)) := by dsimp [w] at h1; linarith
      have hbd2 : 2 * ((r : ℝ) - (r' : ℝ)) ≤ 1 := by dsimp [w] at h2; linarith
      have hint : (0 : ℤ) < (r : ℤ) - (r' : ℤ) := by
        have : (0 : ℝ) < ((r : ℤ) - (r' : ℤ) : ℝ) := by linarith
        exact_mod_cast this
      have hint2 : (1 : ℝ) ≤ ((r : ℤ) - (r' : ℤ) : ℝ) := by
        have : (1 : ℤ) ≤ (r : ℤ) - (r' : ℤ) := by omega
        exact_mod_cast this
      linarith
    have hgap2 : P (w - δ) - P (w - 1) = 0 := hgap_zero (by linarith) fun r' ⟨h1, h2⟩ => by
      have hdiff : (r : ℝ) - (r' : ℝ) = ((r : ℤ) - (r' : ℤ) : ℝ) := by push_cast; rfl
      have hbd1 : -1 ≤ 2 * ((r : ℝ) - (r' : ℝ)) := by dsimp [w] at h1; linarith
      have hbd2 : 2 * ((r : ℝ) - (r' : ℝ)) ≤ -δ := by dsimp [w] at h2; linarith
      have hint : (r : ℤ) - (r' : ℤ) < (0 : ℤ) := by
        have : ((r : ℤ) - (r' : ℤ) : ℝ) < 0 := by linarith
        exact_mod_cast this
      have hint2 : ((r : ℤ) - (r' : ℤ) : ℝ) ≤ -1 := by
        have : (r : ℤ) - (r' : ℤ) ≤ -1 := by omega
        exact_mod_cast this
      linarith
    have hQeq : Q r = P (w + δ) - P (w - δ) := by
      have h1 : P (w + 1) = P (w + δ) := sub_eq_zero.1 hgap1
      have h2 : P (w - δ) = P (w - 1) := sub_eq_zero.1 hgap2
      change P (w + 1) - P (w - 1) = _
      rw [h1, h2]
    have hcomm := hP_comm (w + δ) (P (w - δ)) (hP_comm _ A₃ rfl).symm
    have hmul := spectralProj_mul_eq_of_lt (by linarith : w - δ < w + δ)
      (hP_proj _) (hP_proj _) hcomm (hP_le _) (hP_ge _)
    have hQr_proj : IsOrthProj (Q r) := by
      rw [hQeq]; exact isOrthProj_sub_of_mul_eq (hP_proj _) (hP_proj _) hmul
    have hQr_comm : Q r * A₃ = A₃ * Q r := by
      rw [hQeq]; simp [sub_mul, mul_sub, hP_comm _ A₃ rfl]
    have hQr_loc : ∀ u : W, (w - δ) * ‖Q r u‖ ^ 2 ≤ RCLike.re ⟪A₃ (Q r u), Q r u⟫_ℂ ∧
        RCLike.re ⟪A₃ (Q r u), Q r u⟫_ℂ ≤ (w + δ) * ‖Q r u‖ ^ 2 := by
      intro u
      have hPbQ : P (w + δ) (Q r u) = Q r u := by
        have : P (w + δ) * Q r = Q r := by rw [hQeq]; simp [mul_sub, (hP_proj _).1, hmul]
        exact DFunLike.congr_fun this u
      have h1PaQ : ((1 : W →L[ℂ] W) - P (w - δ)) (Q r u) = Q r u := by
        have hPaQ : P (w - δ) * Q r = 0 := by
          rw [hQeq]
          calc P (w - δ) * (P (w + δ) - P (w - δ))
              = P (w - δ) * P (w + δ) - P (w - δ) * P (w - δ) := by noncomm_ring
            _ = P (w + δ) * P (w - δ) - P (w - δ) := by rw [hcomm, (hP_proj _).1]
            _ = 0 := by rw [hmul, sub_self]
        have : ((1 : W →L[ℂ] W) - P (w - δ)) * Q r = Q r := by simp [sub_mul, hPaQ]
        exact DFunLike.congr_fun this u
      exact ⟨by have := hP_ge (w - δ) (Q r u); rwa [h1PaQ] at this,
        by have := hP_le (w + δ) (Q r u); rwa [hPbQ] at this⟩
    have hmid := norm_sub_mid_orthProj_le hA₃ hQr_proj hQr_comm (by linarith : w - δ ≤ w + δ) hQr_loc v
    have hmid_eq : ((w - δ) + (w + δ)) / 2 = w := by ring
    have hrad_eq : ((w + δ) - (w - δ)) / 2 = δ := by ring
    rw [hmid_eq, hrad_eq] at hmid
    calc ‖(A₃ - ((w : ℝ) : ℂ) • (1 : W →L[ℂ] W)) (Q r v)‖
        ≤ δ * ‖Q r v‖ := hmid
      _ ≤ (ε / (‖Q r v‖ + 1)) * (‖Q r v‖ + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)

/-- **Parity theorem on Casimir eigenspaces:** on `ker(Ω - m(m + 2) I)`,
`exp(π j₃) v = (-1)^m v`. -/
theorem su2_exp_pi_on_casimir
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    {j₁ j₂ j₃ : H →L[ℝ] H} (h : IsSU2Triple j₁ j₂ j₃)
    (m : ℕ) {v : H} (hv : v ∈ casimirSubspace j₁ j₂ j₃ m) :
    NormedSpace.exp (Real.pi • j₃) v = ((-1 : ℝ) ^ m) • v := by
  let Wc : Submodule ℂ (Hc H) :=
    LinearMap.ker ((Hc.opC (su2Casimir j₁ j₂ j₃) -
      (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H) : Hc H →L[ℂ] Hc H) :
      Hc H →ₗ[ℂ] Hc H)
  have hWc_closed : IsClosed (Wc : Set (Hc H)) := ContinuousLinearMap.isClosed_ker _
  have : CompleteSpace Wc := hWc_closed.completeSpace_coe
  -- Restrict `i • opC j_k` to `Wc`.
  have hinv : ∀ k : H →L[ℝ] H, su2Casimir j₁ j₂ j₃ * k = k * su2Casimir j₁ j₂ j₃ →
      ∀ z : Wc, (Complex.I • Hc.opC k) z.1 ∈ Wc := by
    intro k hk z
    change (Hc.opC (su2Casimir j₁ j₂ j₃) -
      (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H)) ((Complex.I • Hc.opC k) z.1) = 0
    have hcommC : Hc.opC (su2Casimir j₁ j₂ j₃) * Hc.opC k = Hc.opC k * Hc.opC (su2Casimir j₁ j₂ j₃) := by
      rw [← Hc.opC_mul, ← Hc.opC_mul, hk]
    have hz : Hc.opC (su2Casimir j₁ j₂ j₃) z.1 = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • z.1 :=
      sub_eq_zero.1 z.2
    simp only [sub_apply, smul_apply, one_apply_eq_self, map_smul]
    change Complex.I • ((Hc.opC (su2Casimir j₁ j₂ j₃) * Hc.opC k) z.1 - _) = 0
    rw [hcommC, mul_apply_eq_comp, hz, map_smul, sub_self, smul_zero]
  let mkA (k : H →L[ℝ] H) (hk : su2Casimir j₁ j₂ j₃ * k = k * su2Casimir j₁ j₂ j₃) : Wc →L[ℂ] Wc :=
    ((Complex.I • Hc.opC k).comp Wc.subtypeL).codRestrict Wc (fun z => hinv k hk z)
  let A₁ := mkA j₁ h.casimir_comm₁
  let A₂ := mkA j₂ h.casimir_comm₂
  let A₃ := mkA j₃ h.casimir_comm₃
  have hA_adj : ∀ (k : H →L[ℝ] H) (hks : k† = -k) (hkc : su2Casimir j₁ j₂ j₃ * k = k * su2Casimir j₁ j₂ j₃),
      (mkA k hkc)† = mkA k hkc := by
    intro k hks hkc
    apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x.1, (Complex.I • Hc.opC k) y.1⟫_ℂ = ⟪(Complex.I • Hc.opC k) x.1, y.1⟫_ℂ
    have hadj : (Complex.I • Hc.opC k)† = Complex.I • Hc.opC k := by
      rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I, Hc.opC_adjoint, hks]
      apply ContinuousLinearMap.ext; intro z; apply Hc.ext <;> simp [Hc.opC, Hc.smul_def]
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
  have hbr : ∀ (a b c : H →L[ℝ] H)
      (ha : su2Casimir j₁ j₂ j₃ * a = a * su2Casimir j₁ j₂ j₃)
      (hb : su2Casimir j₁ j₂ j₃ * b = b * su2Casimir j₁ j₂ j₃)
      (hc : su2Casimir j₁ j₂ j₃ * c = c * su2Casimir j₁ j₂ j₃),
      opBracket a b = (2 : ℝ) • c →
      mkA a ha * mkA b hb - mkA b hb * mkA a ha = ((2 : ℂ) * Complex.I) • mkA c hc := by
    intro a b c ha hb hc hab
    have hfull : (Complex.I • Hc.opC a) * (Complex.I • Hc.opC b) -
        (Complex.I • Hc.opC b) * (Complex.I • Hc.opC a) =
        ((2 : ℂ) * Complex.I) • (Complex.I • Hc.opC c) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [← Hc.opC_mul, ← Hc.opC_mul]
      have : -Hc.opC (a * b) - -Hc.opC (b * a) = -Hc.opC (opBracket a b) := by
        apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [opBracket, Hc.opC] <;> abel
      rw [this, hab, Hc.opC_smul]
      have hc2 : (2 : ℂ) * Complex.I * Complex.I = -(2 : ℂ) := by
        calc (2 : ℂ) * Complex.I * Complex.I = 2 * (Complex.I * Complex.I) := by ring
          _ = -2 := by rw [Complex.I_mul_I]; ring
      rw [hc2, neg_smul]; rfl
    apply ContinuousLinearMap.ext; intro z; apply Subtype.ext
    exact DFunLike.congr_fun hfull z.1
  have hCasWc : A₁ * A₁ + A₂ * A₂ + A₃ * A₃ =
      (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : Wc →L[ℂ] Wc) := by
    have hfull : (Complex.I • Hc.opC j₁) * (Complex.I • Hc.opC j₁) +
        (Complex.I • Hc.opC j₂) * (Complex.I • Hc.opC j₂) +
        (Complex.I • Hc.opC j₃) * (Complex.I • Hc.opC j₃) = Hc.opC (su2Casimir j₁ j₂ j₃) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [← Hc.opC_mul, ← Hc.opC_mul, ← Hc.opC_mul]
      apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [su2Casimir, Hc.opC] <;> abel
    apply ContinuousLinearMap.ext; intro z; apply Subtype.ext
    have hz : Hc.opC (su2Casimir j₁ j₂ j₃) z.1 = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • z.1 :=
      sub_eq_zero.1 z.2
    exact (DFunLike.congr_fun hfull z.1).trans hz
  obtain ⟨Q, -, hQsum, hQeig⟩ := su2_weight_decomp_of_casimir hSpec A₁ A₂ A₃
    (hA_adj j₁ h.skew₁ h.casimir_comm₁) (hA_adj j₂ h.skew₂ h.casimir_comm₂)
    (hA_adj j₃ h.skew₃ h.casimir_comm₃)
    (hbr j₁ j₂ j₃ h.casimir_comm₁ h.casimir_comm₂ h.casimir_comm₃ h.br₁₂)
    (hbr j₂ j₃ j₁ h.casimir_comm₂ h.casimir_comm₃ h.casimir_comm₁ h.br₂₃)
    (hbr j₃ j₁ j₂ h.casimir_comm₃ h.casimir_comm₁ h.casimir_comm₂ h.br₃₁)
    m hCasWc
  -- Lift `v ∈ casimirSubspace` to `z0 = ⟨⟨v, 0⟩, ...⟩ ∈ Wc`.
  have hv_eq : su2Casimir j₁ j₂ j₃ v = ((m : ℝ) * ((m : ℝ) + 2)) • v := sub_eq_zero.1 hv
  let z0 : Wc := ⟨⟨v, 0⟩, by
    change (Hc.opC (su2Casimir j₁ j₂ j₃) -
      (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H)) ⟨v, 0⟩ = 0
    apply Hc.ext
    · change su2Casimir j₁ j₂ j₃ v -
        ((((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).re • v -
          (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).im • (0 : H)) = 0
      simp [hv_eq]
    · change su2Casimir j₁ j₂ j₃ 0 -
        ((((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).im • v +
          (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).re • (0 : H)) = 0
      simp⟩
  have hdecomp : z0.1 = ∑ r : Fin (m + 1), (Q r z0).1 := by
    have h1 := DFunLike.congr_fun hQsum z0
    simp only [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self] at h1
    have h2 := congrArg Subtype.val h1.symm
    simpa [AddSubmonoidClass.coe_finsetSum] using h2
  have heig_exp : ∀ r : Fin (m + 1),
      NormedSpace.exp ((Real.pi : ℂ) • Hc.opC j₃) (Q r z0).1 =
        (((-1 : ℝ) ^ m : ℝ) : ℂ) • (Q r z0).1 := by
    intro r
    have hAr : (Complex.I • Hc.opC j₃) (Q r z0).1 =
        ((((m : ℝ) - 2 * (r : ℝ)) : ℝ) : ℂ) • (Q r z0).1 :=
      congrArg Subtype.val (hQeig r z0)
    have hJ3 : ((Real.pi : ℂ) • Hc.opC j₃) (Q r z0).1 =
        (-Complex.I * (Real.pi : ℂ) * ((((m : ℝ) - 2 * (r : ℝ)) : ℝ) : ℂ)) • (Q r z0).1 := by
      have h1 := congrArg (fun q : Hc H => (-Complex.I * (Real.pi : ℂ)) • q) hAr
      simp only [smul_apply, smul_smul] at h1 ⊢
      have hc : (-Complex.I * (Real.pi : ℂ)) * Complex.I = (Real.pi : ℂ) := by
        calc (-Complex.I * (Real.pi : ℂ)) * Complex.I = -(Real.pi : ℂ) * (Complex.I * Complex.I) := by ring
          _ = (Real.pi : ℂ) := by rw [Complex.I_mul_I]; ring
      rw [hc] at h1
      exact h1
    rw [exp_apply_of_eigvec hJ3]
    congr 1
    -- `Complex.exp (-I * π * (m - 2r)) = (-1)^m`.
    have hexp_eq : -Complex.I * (Real.pi : ℂ) * ((((m : ℝ) - 2 * (r : ℝ)) : ℝ) : ℂ) =
        ((m : ℤ) - 2 * (r : ℤ) : ℤ) * (-(Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hexp_eq, Complex.exp_int_mul]
    have hpi : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [hpi]
    have heven : (-1 : ℂ) ^ ((m : ℤ) - 2 * (r : ℤ)) = (-1 : ℂ) ^ (m : ℤ) := by
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, div_one]
    rw [heven, zpow_natCast]
    push_cast; rfl
  have hexp_z0 : NormedSpace.exp ((Real.pi : ℂ) • Hc.opC j₃) z0.1 =
      (((-1 : ℝ) ^ m : ℝ) : ℂ) • z0.1 := by
    rw [hdecomp, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => heig_exp r
  rw [← opC_exp] at hexp_z0
  have hre := congrArg Hc.re hexp_z0
  change NormedSpace.exp (Real.pi • j₃) v =
    ((((-1 : ℝ) ^ m : ℝ) : ℂ).re • v - (((-1 : ℝ) ^ m : ℝ) : ℂ).im • (0 : H)) at hre
  rw [Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero] at hre
  exact hre

/-- **Global periodicity `exp(2π j₃) = I`** on all of `H` (consuming `PeterWeylSU2CasimirDensity`). -/
theorem su2_exp_two_pi_eq_one
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    (hPW : PeterWeylSU2CasimirDensity.{u})
    {j₁ j₂ j₃ : H →L[ℝ] H} (h : IsSU2Triple j₁ j₂ j₃) :
    NormedSpace.exp ((2 * Real.pi) • j₃) = 1 := by
  have hdense := hPW H j₁ j₂ j₃ h.skew₁ h.skew₂ h.skew₃ h.br₁₂ h.br₂₃ h.br₃₁
  let kerSub : Submodule ℝ H :=
    LinearMap.ker ((NormedSpace.exp ((2 * Real.pi) • j₃) - (1 : H →L[ℝ] H) : H →L[ℝ] H) : H →ₗ[ℝ] H)
  have hclosed : IsClosed (kerSub : Set H) := ContinuousLinearMap.isClosed_ker _
  have hle : (⨆ m : ℕ, casimirSubspace j₁ j₂ j₃ m) ≤ kerSub := by
    refine iSup_le fun m v hv => ?_
    change NormedSpace.exp ((2 * Real.pi) • j₃) v - v = 0
    have hcomm : Commute (Real.pi • j₃) (Real.pi • j₃) := Commute.refl _
    have h2pi : (2 * Real.pi) • j₃ = Real.pi • j₃ + Real.pi • j₃ := by
      rw [two_mul, add_smul]
    rw [h2pi, exp_add_of_commute_clm hcomm]
    change NormedSpace.exp (Real.pi • j₃) (NormedSpace.exp (Real.pi • j₃) v) - v = 0
    rw [su2_exp_pi_on_casimir hSpec h m hv, map_smul, su2_exp_pi_on_casimir hSpec h m hv,
      smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, sub_self]
  have htop : kerSub = ⊤ := by
    rw [eq_top_iff, ← hdense]
    exact Submodule.topologicalClosure_minimal _ hle hclosed
  ext v
  have hv : v ∈ kerSub := htop ▸ Submodule.mem_top
  exact sub_eq_zero.1 hv

/-- **Pure spin-`1/2` quaternionic identities:** on `ker(Ω - 3 I)`, `j₁² = j₂² = j₃² = -1` and
`j₁ j₂ = j₃` cyclically. -/
theorem su2_spin_half_quaternionic
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    {j₁ j₂ j₃ : H →L[ℝ] H} (h : IsSU2Triple j₁ j₂ j₃)
    (hCas3 : su2Casimir j₁ j₂ j₃ = (3 : ℝ) • (1 : H →L[ℝ] H)) :
    j₁ * j₁ = -1 ∧ j₂ * j₂ = -1 ∧ j₃ * j₃ = -1 ∧
    j₁ * j₂ = j₃ ∧ j₂ * j₃ = j₁ ∧ j₃ * j₁ = j₂ := by
  -- Prove `j₃ * j₃ = -1` for any `su(2)` triple with `Ω = 3 I`, then apply cyclically!
  have hsq : ∀ (a b c : H →L[ℝ] H), IsSU2Triple a b c →
      su2Casimir a b c = (3 : ℝ) • (1 : H →L[ℝ] H) → c * c = -1 := by
    intro a b c ht hC
    let A₁ : Hc H →L[ℂ] Hc H := Complex.I • Hc.opC a
    let A₂ : Hc H →L[ℂ] Hc H := Complex.I • Hc.opC b
    let A₃ : Hc H →L[ℂ] Hc H := Complex.I • Hc.opC c
    have hadj : ∀ k : H →L[ℝ] H, k† = -k → (Complex.I • Hc.opC k)† = Complex.I • Hc.opC k := by
      intro k hk
      rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I, Hc.opC_adjoint, hk]
      apply ContinuousLinearMap.ext; intro z; apply Hc.ext <;> simp [Hc.opC, Hc.smul_def]
    have hbr : ∀ x y z : H →L[ℝ] H, opBracket x y = (2 : ℝ) • z →
        (Complex.I • Hc.opC x) * (Complex.I • Hc.opC y) -
          (Complex.I • Hc.opC y) * (Complex.I • Hc.opC x) =
          ((2 : ℂ) * Complex.I) • (Complex.I • Hc.opC z) := by
      intro x y z hxy
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [← Hc.opC_mul, ← Hc.opC_mul]
      have : -Hc.opC (x * y) - -Hc.opC (y * x) = -Hc.opC (opBracket x y) := by
        apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [opBracket, Hc.opC] <;> abel
      rw [this, hxy, Hc.opC_smul]
      have hc2 : (2 : ℂ) * Complex.I * Complex.I = -(2 : ℂ) := by
        calc (2 : ℂ) * Complex.I * Complex.I = 2 * (Complex.I * Complex.I) := by ring
          _ = -2 := by rw [Complex.I_mul_I]; ring
      rw [hc2, neg_smul]; rfl
    have hCasC : A₁ * A₁ + A₂ * A₂ + A₃ * A₃ =
        ((((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H) := by
      have hfull : A₁ * A₁ + A₂ * A₂ + A₃ * A₃ = Hc.opC (su2Casimir a b c) := by
        simp only [A₁, A₂, A₃, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
          neg_one_smul]
        rw [← Hc.opC_mul, ← Hc.opC_mul, ← Hc.opC_mul]
        apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [su2Casimir, Hc.opC] <;> abel
      rw [hfull, hC, Hc.opC_smul]
      apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [Hc.opC, Hc.smul_def] <;> norm_num
    obtain ⟨Q, -, hQsum, hQeig⟩ := su2_weight_decomp_of_casimir hSpec A₁ A₂ A₃
      (hadj a ht.skew₁) (hadj b ht.skew₂) (hadj c ht.skew₃)
      (hbr a b c ht.br₁₂) (hbr b c a ht.br₂₃) (hbr c a b ht.br₃₁) 1 hCasC
    have hA3_sq : A₃ * A₃ = 1 := by
      apply ContinuousLinearMap.ext; intro z
      have hz : z = Q 0 z + Q 1 z := by
        have h1 := DFunLike.congr_fun hQsum z
        simp only [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self] at h1
        rw [Fin.sum_univ_two] at h1
        exact h1.symm
      have h0 : A₃ (Q 0 z) = Q 0 z := by simpa using hQeig 0 z
      have h1 : A₃ (Q 1 z) = -(Q 1 z) := by
        have hq := hQeig 1 z
        simp only [Fin.val_one, Nat.cast_one] at hq
        rw [show ((1 : ℝ) - 2 * 1 : ℝ) = -1 by norm_num] at hq
        simpa using hq
      change A₃ (A₃ z) = z
      conv_lhs => rw [hz]
      rw [map_add, h0, h1, map_add, map_neg, h0, h1, neg_neg, ← hz]
    have hcc : -(Hc.opC (c * c)) = 1 := by
      have hsq' := hA3_sq
      dsimp only [A₃] at hsq'
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul] at hsq'
      rwa [← Hc.opC_mul] at hsq'
    ext v
    have hv := congrArg Hc.re (DFunLike.congr_fun hcc ⟨v, 0⟩)
    change -(c (c v)) = v at hv
    exact neg_eq_iff_eq_neg.1 hv
  have h3 := hsq j₁ j₂ j₃ h hCas3
  have h1 := hsq j₂ j₃ j₁ h.cycle (by rw [IsSU2Triple.casimir_cycle j₁ j₂ j₃]; exact hCas3)
  have h2 := hsq j₃ j₁ j₂ h.cycle.cycle
    (by rw [IsSU2Triple.casimir_cycle j₂ j₃ j₁, IsSU2Triple.casimir_cycle j₁ j₂ j₃]; exact hCas3)
  -- Anti-commutativity `j₁ j₃ + j₃ j₁ = 0` from `j₁ (j₁ j₂ - j₂ j₁) + (j₁ j₂ - j₂ j₁) j₁ = 0`!
  have hanti : ∀ (a b c : H →L[ℝ] H), a * a = -1 → opBracket a b = (2 : ℝ) • c →
      a * c + c * a = 0 := by
    intro a b c ha2 hab
    have hcalc : (2 : ℝ) • (a * c + c * a) = 0 := by
      calc (2 : ℝ) • (a * c + c * a)
          = a * ((2 : ℝ) • c) + ((2 : ℝ) • c) * a := by
              simp [smul_add]
        _ = a * (a * b - b * a) + (a * b - b * a) * a := by rw [← hab]; rfl
        _ = (a * a) * b - a * b * a + a * b * a - b * (a * a) := by noncomm_ring
        _ = (-1) * b - a * b * a + a * b * a - b * (-1) := by rw [ha2]
        _ = 0 := by noncomm_ring
    exact (smul_eq_zero.1 hcalc).resolve_left (by norm_num)
  have h13_anti := hanti j₁ j₂ j₃ h1 h.br₁₂
  have h21_anti := hanti j₂ j₃ j₁ h2 h.br₂₃
  have h32_anti := hanti j₃ j₁ j₂ h3 h.br₃₁
  have hprod : ∀ (a b c : H →L[ℝ] H), a * b - b * a = (2 : ℝ) • c → a * b + b * a = 0 →
      a * b = c := by
    intro a b c hsub hadd
    have h2 : (2 : ℝ) • (a * b) = (2 : ℝ) • c := by
      rw [two_smul]; have := congrArg₂ (· + ·) hsub hadd; simpa [sub_add_add_cancel] using this
    exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h2
  exact ⟨h1, h2, h3,
    hprod j₁ j₂ j₃ h.br₁₂ (by rw [add_comm]; exact h21_anti),
    hprod j₂ j₃ j₁ h.br₂₃ (by rw [add_comm]; exact h32_anti),
    hprod j₃ j₁ j₂ h.br₃₁ (by rw [add_comm]; exact h13_anti)⟩

/-- **Pure spin-`1/2` criterion (for B3(4) and B5):** if `exp(π j₃) = -1` and `Ω ≤ 10 • 1`
(e.g., `‖j_k‖ ≤ 1`, giving `Ω ≤ 3 • 1`), then `Ω = 3 • 1` on all of `H`. -/
theorem su2_casimir_eq_three_of_exp_pi_neg_one
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    (hPW : PeterWeylSU2CasimirDensity.{u})
    {j₁ j₂ j₃ : H →L[ℝ] H} (h : IsSU2Triple j₁ j₂ j₃)
    (hneg : NormedSpace.exp (Real.pi • j₃) = -1)
    (hbound : ∀ v : H, ⟪su2Casimir j₁ j₂ j₃ v, v⟫_ℝ < 15 * ‖v‖ ^ 2 ∨ v = 0) :
    su2Casimir j₁ j₂ j₃ = (3 : ℝ) • (1 : H →L[ℝ] H) := by
  have hdense := hPW H j₁ j₂ j₃ h.skew₁ h.skew₂ h.skew₃ h.br₁₂ h.br₂₃ h.br₃₁
  let W1 := casimirSubspace j₁ j₂ j₃ 1
  have hclosed : IsClosed (W1 : Set H) := isClosed_casimirSubspace j₁ j₂ j₃ 1
  have hle : (⨆ m : ℕ, casimirSubspace j₁ j₂ j₃ m) ≤ W1 := by
    refine iSup_le fun m v hv => ?_
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem W1
    have hpar := su2_exp_pi_on_casimir hSpec h m hv
    have hnegv : NormedSpace.exp (Real.pi • j₃) v = -v := by
      simpa using DFunLike.congr_fun hneg v
    rw [hnegv] at hpar
    have hm_odd : m % 2 = 1 := by
      by_contra heven
      have hm0 : m % 2 = 0 := by omega
      have h1 : (-1 : ℝ) ^ m = 1 := Even.neg_one_pow (Nat.even_iff.2 hm0)
      rw [h1, one_smul] at hpar
      have : (2 : ℝ) • v = 0 := by
        rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 hpar.symm
      exact hv0 ((smul_eq_zero.1 this).resolve_left (by norm_num))
    have hlt15 : ⟪su2Casimir j₁ j₂ j₃ v, v⟫_ℝ < 15 * ‖v‖ ^ 2 :=
      (hbound v).resolve_right hv0
    have heig : su2Casimir j₁ j₂ j₃ v = ((m : ℝ) * ((m : ℝ) + 2)) • v := sub_eq_zero.1 hv
    rw [heig, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hlt15
    have hvnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hv0)
    have hmlt : (m : ℝ) * ((m : ℝ) + 2) < 15 := by nlinarith
    have hm1 : m = 1 := by
      have hm_lt3 : m < 3 := by
        by_contra hge; push Not at hge
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
        nlinarith
      omega
    subst hm1
    exact hv
  have htop : W1 = ⊤ := by
    rw [eq_top_iff, ← hdense]
    exact Submodule.topologicalClosure_minimal _ hle hclosed
  ext v
  have hv : v ∈ W1 := htop ▸ Submodule.mem_top
  have heq : su2Casimir j₁ j₂ j₃ v = (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 2)) • v := sub_eq_zero.1 hv
  change su2Casimir j₁ j₂ j₃ v = (3 : ℝ) • v
  rw [heq]; congr 1; norm_num

/-- Helper: on an even-spin complex Casimir eigenspace `Ω = (2k)(2k+2) I`, every weight
eigenspace `ker(A₃ - (2k - 2r) I)` injects linearly into `ker(A₃)`. -/
theorem su2_even_casimir_finite_of_ker_A3_finite
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (A₁ A₂ A₃ : W →L[ℂ] W)
    (hA₁ : A₁† = A₁) (hA₂ : A₂† = A₂) (hA₃ : A₃† = A₃)
    (hbr₁₂ : A₁ * A₂ - A₂ * A₁ = ((2 : ℂ) * Complex.I) • A₃)
    (hbr₂₃ : A₂ * A₃ - A₃ * A₂ = ((2 : ℂ) * Complex.I) • A₁)
    (hbr₃₁ : A₃ * A₁ - A₁ * A₃ = ((2 : ℂ) * Complex.I) • A₂)
    (k : ℕ)
    (hCas : A₁ * A₁ + A₂ * A₂ + A₃ * A₃ =
      ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ) • (1 : W →L[ℂ] W)) :
    (Module.Finite ℂ (LinearMap.ker (A₃ : W →ₗ[ℂ] W)) → Module.Finite ℂ W) ∧
    (LinearMap.ker (A₃ : W →ₗ[ℂ] W) = ⊥ → Subsingleton W) := by
  let Ep : W →L[ℂ] W := A₁ + Complex.I • A₂
  let Em : W →L[ℂ] W := A₁ - Complex.I • A₂
  have hEp_adj : Ep† = Em := by
    dsimp [Ep, Em]
    rw [map_add, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I, hA₁, hA₂,
      neg_smul, sub_eq_add_neg]
  have hEm_adj : Em† = Ep := by
    dsimp [Ep, Em]
    rw [map_sub, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I, hA₁, hA₂,
      neg_smul, sub_neg_eq_add]
  have hA3_Ep : A₃ * Ep - Ep * A₃ = (2 : ℂ) • Ep := by
    have h1 : A₃ * A₂ - A₂ * A₃ = -(((2 : ℂ) * Complex.I) • A₁) := by rw [← hbr₂₃]; abel
    calc A₃ * (A₁ + Complex.I • A₂) - (A₁ + Complex.I • A₂) * A₃
        = (A₃ * A₁ - A₁ * A₃) + Complex.I • (A₃ * A₂ - A₂ * A₃) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
      _ = ((2 : ℂ) * Complex.I) • A₂ + Complex.I • (-(((2 : ℂ) * Complex.I) • A₁)) := by
            rw [hbr₃₁, h1]
      _ = (2 : ℂ) • (A₁ + Complex.I • A₂) := by
            simp only [smul_neg, smul_add, smul_smul]
            have hc1 : -(Complex.I * (2 * Complex.I)) = (2 : ℂ) := by
              calc -(Complex.I * (2 * Complex.I)) = -(2 * (Complex.I * Complex.I)) := by ring
                _ = 2 := by rw [Complex.I_mul_I]; ring
            rw [← neg_smul, hc1]; abel
  have hA3_Em : A₃ * Em - Em * A₃ = -(2 : ℂ) • Em := by
    have h1 : A₃ * A₂ - A₂ * A₃ = -(((2 : ℂ) * Complex.I) • A₁) := by rw [← hbr₂₃]; abel
    calc A₃ * (A₁ - Complex.I • A₂) - (A₁ - Complex.I • A₂) * A₃
        = (A₃ * A₁ - A₁ * A₃) - Complex.I • (A₃ * A₂ - A₂ * A₃) := by
            simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
      _ = ((2 : ℂ) * Complex.I) • A₂ - Complex.I • (-(((2 : ℂ) * Complex.I) • A₁)) := by
            rw [hbr₃₁, h1]
      _ = -(2 : ℂ) • (A₁ - Complex.I • A₂) := by
            simp only [smul_neg, sub_neg_eq_add, smul_sub, neg_smul, smul_smul]
            have hc1 : Complex.I * (2 * Complex.I) = -(2 : ℂ) := by
              calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
                _ = -2 := by rw [Complex.I_mul_I]; ring
            rw [hc1, neg_smul]; module
  have hEmEp : Em * Ep = ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ) • (1 : W →L[ℂ] W) -
      A₃ * A₃ - (2 : ℂ) • A₃ := by
    have hcalc : Em * Ep = A₁ * A₁ + A₂ * A₂ + Complex.I • (A₁ * A₂ - A₂ * A₁) := by
      calc (A₁ - Complex.I • A₂) * (A₁ + Complex.I • A₂)
          = A₁ * A₁ + Complex.I • (A₁ * A₂) - Complex.I • (A₂ * A₁) -
              (Complex.I * Complex.I) • (A₂ * A₂) := by
              rw [sub_mul, mul_add, mul_add]
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; abel
        _ = A₁ * A₁ + A₂ * A₂ + Complex.I • (A₁ * A₂ - A₂ * A₁) := by
              rw [Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, smul_sub]; abel
    rw [hcalc, hbr₁₂, smul_smul]
    have hc : Complex.I * (2 * Complex.I) = -(2 : ℂ) := by
      calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    rw [hc, neg_smul, eq_sub_of_add_eq hCas]; abel
  have hEpEm : Ep * Em = ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ) • (1 : W →L[ℂ] W) -
      A₃ * A₃ + (2 : ℂ) • A₃ := by
    have hcalc : Ep * Em = A₁ * A₁ + A₂ * A₂ - Complex.I • (A₁ * A₂ - A₂ * A₁) := by
      calc (A₁ + Complex.I • A₂) * (A₁ - Complex.I • A₂)
          = A₁ * A₁ - Complex.I • (A₁ * A₂) + Complex.I • (A₂ * A₁) -
              (Complex.I * Complex.I) • (A₂ * A₂) := by
              rw [add_mul, mul_sub, mul_sub]
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; abel
        _ = A₁ * A₁ + A₂ * A₂ - Complex.I • (A₁ * A₂ - A₂ * A₁) := by
              rw [Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, smul_sub]; abel
    rw [hcalc, hbr₁₂, smul_smul]
    have hc : Complex.I * (2 * Complex.I) = -(2 : ℂ) := by
      calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    rw [hc, neg_smul, sub_neg_eq_add, eq_sub_of_add_eq hCas]
  obtain ⟨Q, -, hQsum, hQeig⟩ := su2_weight_decomp_of_casimir hSpec A₁ A₂ A₃
    hA₁ hA₂ hA₃ hbr₁₂ hbr₂₃ hbr₃₁ (2 * k) hCas
  -- For any `r : Fin (2 * k + 1)`, build an injective `ℂ`-linear map `ran(Q r) → ker(A₃)`.
  have hinj_r : ∀ r : Fin (2 * k + 1),
      ∃ f : LinearMap.range (Q r : W →ₗ[ℂ] W) →ₗ[ℂ] LinearMap.ker (A₃ : W →ₗ[ℂ] W),
        Function.Injective f := by
    intro r
    have hEm_step : ∀ (s : ℕ) (v : W), 0 < s → s ≤ k →
        A₃ v = (((2 * s : ℕ) : ℝ) : ℂ) • v →
        A₃ (Em v) = (((2 * (s - 1) : ℕ) : ℝ) : ℂ) • (Em v) ∧ (Em v = 0 → v = 0) := by
      intro s v hs hsk hv
      refine ⟨?_, fun h0 => ?_⟩
      · have h1 := DFunLike.congr_fun hA3_Em v
        change A₃ (Em v) - Em (A₃ v) = -(2 : ℂ) • Em v at h1
        have h2 : A₃ (Em v) = Em (A₃ v) - (2 : ℂ) • Em v := by
          have := eq_add_of_sub_eq' h1; simpa [sub_eq_add_neg, neg_smul] using this
        rw [h2, hv, map_smul, ← sub_smul]
        congr 1
        have hcast : ((2 * (s - 1) : ℕ) : ℝ) = ((2 * s : ℕ) : ℝ) - 2 := by
          have : 2 * (s - 1) + 2 = 2 * s := by omega
          have h1 : ((2 * (s - 1) + 2 : ℕ) : ℝ) = ((2 * s : ℕ) : ℝ) := by exact_mod_cast this
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1 ⊢; linarith
        rw [hcast]; push_cast; ring
      · have hsq : ‖Em v‖ ^ 2 =
            (((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) -
              ((2 * s : ℕ) : ℝ) ^ 2 + 2 * ((2 * s : ℕ) : ℝ)) * ‖v‖ ^ 2 := by
          have h1 : ‖Em v‖ ^ 2 = RCLike.re ⟪(Ep * Em) v, v⟫_ℂ := by
            change _ = RCLike.re ⟪Ep (Em v), v⟫_ℂ
            rw [← ContinuousLinearMap.adjoint_inner_right, hEp_adj]
            simp [sq]
          have hval : (Ep * Em) v =
              ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) -
                ((2 * s : ℕ) : ℝ) ^ 2 + 2 * ((2 * s : ℕ) : ℝ) : ℝ) : ℂ) • v := by
            rw [hEpEm]
            simp only [add_apply, sub_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self, hv,
              map_smul, smul_smul]
            rw [← sub_smul, ← add_smul]
            congr 1; push_cast; ring
          rw [h1, hval, inner_smul_left, Complex.conj_ofReal,
            inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v]
          rw [← RCLike.ofReal_pow, RCLike.re_mul_ofReal, RCLike.re_to_complex,
            Complex.ofReal_re]
        rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
        have hpos : 0 < ((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) -
            ((2 * s : ℕ) : ℝ) ^ 2 + 2 * ((2 * s : ℕ) : ℝ) := by
          have hsk' : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsk
          have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          push_cast; nlinarith
        have hv0 : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v‖]
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 hv0)
    have hEp_step : ∀ (s : ℕ) (v : W), 0 < s → s ≤ k →
        A₃ v = (-((2 * s : ℕ) : ℝ) : ℂ) • v →
        A₃ (Ep v) = (-((2 * (s - 1) : ℕ) : ℝ) : ℂ) • (Ep v) ∧ (Ep v = 0 → v = 0) := by
      intro s v hs hsk hv
      refine ⟨?_, fun h0 => ?_⟩
      · have h1 := DFunLike.congr_fun hA3_Ep v
        change A₃ (Ep v) - Ep (A₃ v) = (2 : ℂ) • Ep v at h1
        have h2 : A₃ (Ep v) = Ep (A₃ v) + (2 : ℂ) • Ep v := eq_add_of_sub_eq' h1
        rw [h2, hv, map_smul, ← add_smul]
        congr 1
        have hcast : ((2 * (s - 1) : ℕ) : ℝ) = ((2 * s : ℕ) : ℝ) - 2 := by
          have : 2 * (s - 1) + 2 = 2 * s := by omega
          have h1 : ((2 * (s - 1) + 2 : ℕ) : ℝ) = ((2 * s : ℕ) : ℝ) := by exact_mod_cast this
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1 ⊢; linarith
        rw [hcast]; push_cast; ring
      · have hsq : ‖Ep v‖ ^ 2 =
            (((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) -
              ((2 * s : ℕ) : ℝ) ^ 2 + 2 * ((2 * s : ℕ) : ℝ)) * ‖v‖ ^ 2 := by
          have h1 : ‖Ep v‖ ^ 2 = RCLike.re ⟪(Em * Ep) v, v⟫_ℂ := by
            change _ = RCLike.re ⟪Em (Ep v), v⟫_ℂ
            rw [← ContinuousLinearMap.adjoint_inner_right, hEm_adj]
            simp [sq]
          have hval : (Em * Ep) v =
              ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) -
                ((2 * s : ℕ) : ℝ) ^ 2 + 2 * ((2 * s : ℕ) : ℝ) : ℝ) : ℂ) • v := by
            rw [hEmEp]
            simp only [sub_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self, hv, map_smul,
              smul_smul]
            rw [← sub_smul, ← sub_smul]
            congr 1; push_cast; ring
          rw [h1, hval, inner_smul_left, Complex.conj_ofReal,
            inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v]
          rw [← RCLike.ofReal_pow, RCLike.re_mul_ofReal, RCLike.re_to_complex,
            Complex.ofReal_re]
        rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
        have hpos : 0 < ((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) -
            ((2 * s : ℕ) : ℝ) ^ 2 + 2 * ((2 * s : ℕ) : ℝ) := by
          have hsk' : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsk
          have hs' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          push_cast; nlinarith
        have hv0 : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v‖]
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 hv0)
    -- Iterate `Em` `s` times from weight `2s` to `0`, or `Ep` `s` times from weight `-2s` to `0`.
    have hEm_iter : ∀ (s : ℕ), s ≤ k → ∀ v : W,
        A₃ v = (((2 * s : ℕ) : ℝ) : ℂ) • v →
        A₃ ((Em ^ s) v) = 0 ∧ ((Em ^ s) v = 0 → v = 0) := by
      intro s
      induction s with
      | zero => intro _ v hv; exact ⟨by simpa using hv, fun h => by simpa using h⟩
      | succ s ih =>
        intro hsk v hv
        have ⟨h1, h2⟩ := hEm_step (s + 1) v (Nat.succ_pos s) hsk hv
        simp only [Nat.add_sub_cancel] at h1
        have ⟨h3, h4⟩ := ih (Nat.le_of_succ_le hsk) (Em v) h1
        rw [pow_succ, mul_apply_eq_comp]
        exact ⟨h3, fun h0 => h2 (h4 h0)⟩
    have hEp_iter : ∀ (s : ℕ), s ≤ k → ∀ v : W,
        A₃ v = (-((2 * s : ℕ) : ℝ) : ℂ) • v →
        A₃ ((Ep ^ s) v) = 0 ∧ ((Ep ^ s) v = 0 → v = 0) := by
      intro s
      induction s with
      | zero => intro _ v hv; exact ⟨by simpa using hv, fun h => by simpa using h⟩
      | succ s ih =>
        intro hsk v hv
        have ⟨h1, h2⟩ := hEp_step (s + 1) v (Nat.succ_pos s) hsk hv
        simp only [Nat.add_sub_cancel] at h1
        have ⟨h3, h4⟩ := ih (Nat.le_of_succ_le hsk) (Ep v) h1
        rw [pow_succ, mul_apply_eq_comp]
        exact ⟨h3, fun h0 => h2 (h4 h0)⟩
    have hQr_eig : ∀ x : LinearMap.range (Q r : W →ₗ[ℂ] W),
        A₃ x.1 = ((((2 * k : ℕ) : ℝ) - 2 * (r : ℝ) : ℝ) : ℂ) • x.1 := by
      rintro ⟨_, ⟨v, rfl⟩⟩; exact hQeig r v
    rcases le_or_gt (r : ℕ) k with hrk | hkr
    · set s : ℕ := k - r
      have hs : s ≤ k := Nat.sub_le k r
      have hw : (((2 * k : ℕ) : ℝ) - 2 * (r : ℝ) : ℝ) = ((2 * s : ℕ) : ℝ) := by
        have : 2 * s + 2 * (r : ℕ) = 2 * k := by omega
        have h1 : ((2 * s + 2 * (r : ℕ) : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by exact_mod_cast this
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1 ⊢; linarith
      refine ⟨{ toFun := fun x => ⟨(Em ^ s) x.1, (hEm_iter s hs x.1 (by rw [← hw]; exact hQr_eig x)).1⟩
                map_add' := fun a b => Subtype.ext (map_add _ _ _)
                map_smul' := fun c a => Subtype.ext (map_smul _ _ _) }, fun a b hab => ?_⟩
      apply Subtype.ext
      have h0 : (Em ^ s) (a.1 - b.1) = 0 := by
        rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val hab)
      have heig_sub : A₃ (a.1 - b.1) = (((2 * s : ℕ) : ℝ) : ℂ) • (a.1 - b.1) := by
        rw [map_sub, hQr_eig a, hQr_eig b, hw, smul_sub]
      exact sub_eq_zero.1 ((hEm_iter s hs (a.1 - b.1) heig_sub).2 h0)
    · set s : ℕ := (r : ℕ) - k
      have hs : s ≤ k := by omega
      have hw : (((2 * k : ℕ) : ℝ) - 2 * (r : ℝ) : ℝ) = -((2 * s : ℕ) : ℝ) := by
        have : 2 * k + 2 * s = 2 * (r : ℕ) := by omega
        have h1 : ((2 * k + 2 * s : ℕ) : ℝ) = ((2 * (r : ℕ) : ℕ) : ℝ) := by exact_mod_cast this
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1 ⊢; linarith
      refine ⟨{ toFun := fun x => ⟨(Ep ^ s) x.1, (hEp_iter s hs x.1 (by
                  have h := hQr_eig x; rw [hw] at h; simpa using h)).1⟩
                map_add' := fun a b => Subtype.ext (map_add _ _ _)
                map_smul' := fun c a => Subtype.ext (map_smul _ _ _) }, fun a b hab => ?_⟩
      apply Subtype.ext
      have h0 : (Ep ^ s) (a.1 - b.1) = 0 := by
        rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val hab)
      have heig_sub : A₃ (a.1 - b.1) = (-((2 * s : ℕ) : ℝ) : ℂ) • (a.1 - b.1) := by
        rw [map_sub, hQr_eig a, hQr_eig b, hw, smul_sub]; simp
      exact sub_eq_zero.1 ((hEp_iter s hs (a.1 - b.1) heig_sub).2 h0)
  constructor
  · intro hfin
    have : Module.Finite ℂ (LinearMap.ker (A₃ : W →ₗ[ℂ] W)) := hfin
    have hfin_r : ∀ r : Fin (2 * k + 1), Module.Finite ℂ (LinearMap.range (Q r : W →ₗ[ℂ] W)) := by
      intro r; obtain ⟨f, hf⟩ := hinj_r r; exact Module.Finite.of_injective f hf
    let sumMap : (∀ r : Fin (2 * k + 1), LinearMap.range (Q r : W →ₗ[ℂ] W)) →ₗ[ℂ] W :=
      { toFun := fun g => ∑ r : Fin (2 * k + 1), (g r).1
        map_add' := fun a b => by simp [Finset.sum_add_distrib]
        map_smul' := fun c a => by simp [Finset.smul_sum] }
    have hsurj : Function.Surjective sumMap := fun v =>
      ⟨fun r => ⟨Q r v, ⟨v, rfl⟩⟩, by
        have h1 := DFunLike.congr_fun hQsum v
        simpa [sumMap] using h1⟩
    exact Module.Finite.of_surjective sumMap hsurj
  · intro hbot
    refine ⟨fun a b => ?_⟩
    have hQ0 : ∀ r : Fin (2 * k + 1), ∀ v : W, Q r v = 0 := by
      intro r v
      obtain ⟨f, hf⟩ := hinj_r r
      have h1 : f ⟨Q r v, ⟨v, rfl⟩⟩ = f 0 := by
        apply Subtype.ext
        have hmem : (f ⟨Q r v, ⟨v, rfl⟩⟩).1 ∈ (⊥ : Submodule ℂ W) := hbot ▸ (f ⟨Q r v, ⟨v, rfl⟩⟩).2
        rw [(Submodule.mem_bot ℂ).1 hmem]
        exact (congrArg Subtype.val (map_zero f)).symm
      exact congrArg Subtype.val (hf h1)
    have hall : ∀ v : W, v = 0 := fun v => by
      have h1 := DFunLike.congr_fun hQsum v
      simp only [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self] at h1
      rw [← h1, Finset.sum_eq_zero fun r _ => hQ0 r v]
    rw [hall a, hall b]

/-- **Even-spin finite-dimensionality criterion (for A1.5(2)):** if `ker(j₃)` is finite-dimensional,
then the `+1` eigenspace `ker(exp(π j₃) - 1)` is also finite-dimensional. -/
theorem su2_exp_pi_fix_finite_of_ker_finite
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    (hPW : PeterWeylSU2CasimirDensity.{u})
    {j₁ j₂ j₃ : H →L[ℝ] H} (h : IsSU2Triple j₁ j₂ j₃)
    (hker_fin : Module.Finite ℝ (LinearMap.ker (j₃ : H →ₗ[ℝ] H))) :
    Module.Finite ℝ
      (LinearMap.ker ((NormedSpace.exp (Real.pi • j₃) - (1 : H →L[ℝ] H) : H →L[ℝ] H) :
        H →ₗ[ℝ] H)) := by
  have : Module.Finite ℝ (LinearMap.ker (j₃ : H →ₗ[ℝ] H)) := hker_fin
  -- Step 1: For every `k : ℕ`, `casimirSubspace (2k)` is finite-dimensional, and if
  -- `ker(j₃) ⊓ casimirSubspace (2k) = ⊥` then `casimirSubspace (2k) = ⊥`.
  have heven_k : ∀ k : ℕ,
      Module.Finite ℝ (casimirSubspace j₁ j₂ j₃ (2 * k)) ∧
      (LinearMap.ker (j₃ : H →ₗ[ℝ] H) ⊓ casimirSubspace j₁ j₂ j₃ (2 * k) = ⊥ →
        casimirSubspace j₁ j₂ j₃ (2 * k) = ⊥) := by
    intro k
    let Wc : Submodule ℂ (Hc H) :=
      LinearMap.ker ((Hc.opC (su2Casimir j₁ j₂ j₃) -
        ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H) :
        Hc H →L[ℂ] Hc H) : Hc H →ₗ[ℂ] Hc H)
    have hWc_closed : IsClosed (Wc : Set (Hc H)) := ContinuousLinearMap.isClosed_ker _
    have : CompleteSpace Wc := hWc_closed.completeSpace_coe
    have hinv : ∀ op : H →L[ℝ] H, su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃ →
        ∀ z : Wc, (Complex.I • Hc.opC op) z.1 ∈ Wc := by
      intro op hop z
      change (Hc.opC (su2Casimir j₁ j₂ j₃) -
        ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H))
        ((Complex.I • Hc.opC op) z.1) = 0
      have hcommC : Hc.opC (su2Casimir j₁ j₂ j₃) * Hc.opC op =
          Hc.opC op * Hc.opC (su2Casimir j₁ j₂ j₃) := by
        rw [← Hc.opC_mul, ← Hc.opC_mul, hop]
      have hz : Hc.opC (su2Casimir j₁ j₂ j₃) z.1 =
          ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ) • z.1 := sub_eq_zero.1 z.2
      simp only [sub_apply, smul_apply, one_apply_eq_self, map_smul]
      change Complex.I • ((Hc.opC (su2Casimir j₁ j₂ j₃) * Hc.opC op) z.1 - _) = 0
      rw [hcommC, mul_apply_eq_comp, hz, map_smul, sub_self, smul_zero]
    let mkA (op : H →L[ℝ] H) (hop : su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃) : Wc →L[ℂ] Wc :=
      ((Complex.I • Hc.opC op).comp Wc.subtypeL).codRestrict Wc (fun z => hinv op hop z)
    let A₁ := mkA j₁ h.casimir_comm₁
    let A₂ := mkA j₂ h.casimir_comm₂
    let A₃ := mkA j₃ h.casimir_comm₃
    have hA_adj : ∀ (op : H →L[ℝ] H) (hops : op† = -op)
        (hopc : su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃),
        (mkA op hopc)† = mkA op hopc := by
      intro op hops hopc
      apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪x.1, (Complex.I • Hc.opC op) y.1⟫_ℂ = ⟪(Complex.I • Hc.opC op) x.1, y.1⟫_ℂ
      have hadj : (Complex.I • Hc.opC op)† = Complex.I • Hc.opC op := by
        rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I, Hc.opC_adjoint, hops]
        apply ContinuousLinearMap.ext; intro z; apply Hc.ext <;> simp [Hc.opC, Hc.smul_def]
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
    have hbr : ∀ (a b c : H →L[ℝ] H)
        (ha : su2Casimir j₁ j₂ j₃ * a = a * su2Casimir j₁ j₂ j₃)
        (hb : su2Casimir j₁ j₂ j₃ * b = b * su2Casimir j₁ j₂ j₃)
        (hc : su2Casimir j₁ j₂ j₃ * c = c * su2Casimir j₁ j₂ j₃),
        opBracket a b = (2 : ℝ) • c →
        mkA a ha * mkA b hb - mkA b hb * mkA a ha = ((2 : ℂ) * Complex.I) • mkA c hc := by
      intro a b c ha hb hc hab
      have hfull : (Complex.I • Hc.opC a) * (Complex.I • Hc.opC b) -
          (Complex.I • Hc.opC b) * (Complex.I • Hc.opC a) =
          ((2 : ℂ) * Complex.I) • (Complex.I • Hc.opC c) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
        rw [← Hc.opC_mul, ← Hc.opC_mul]
        have : -Hc.opC (a * b) - -Hc.opC (b * a) = -Hc.opC (opBracket a b) := by
          apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [opBracket, Hc.opC] <;> abel
        rw [this, hab, Hc.opC_smul]
        have hc2 : (2 : ℂ) * Complex.I * Complex.I = -(2 : ℂ) := by
          calc (2 : ℂ) * Complex.I * Complex.I = 2 * (Complex.I * Complex.I) := by ring
            _ = -2 := by rw [Complex.I_mul_I]; ring
        rw [hc2, neg_smul]; rfl
      apply ContinuousLinearMap.ext; intro z; apply Subtype.ext
      exact DFunLike.congr_fun hfull z.1
    have hCasWc : A₁ * A₁ + A₂ * A₂ + A₃ * A₃ =
        ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ) • (1 : Wc →L[ℂ] Wc) := by
      have hfull : (Complex.I • Hc.opC j₁) * (Complex.I • Hc.opC j₁) +
          (Complex.I • Hc.opC j₂) * (Complex.I • Hc.opC j₂) +
          (Complex.I • Hc.opC j₃) * (Complex.I • Hc.opC j₃) = Hc.opC (su2Casimir j₁ j₂ j₃) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
        rw [← Hc.opC_mul, ← Hc.opC_mul, ← Hc.opC_mul]
        apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [su2Casimir, Hc.opC] <;> abel
      apply ContinuousLinearMap.ext; intro z; apply Subtype.ext
      exact (DFunLike.congr_fun hfull z.1).trans (sub_eq_zero.1 z.2)
    obtain ⟨hfin_C, hsub_C⟩ := su2_even_casimir_finite_of_ker_A3_finite hSpec A₁ A₂ A₃
      (hA_adj j₁ h.skew₁ h.casimir_comm₁) (hA_adj j₂ h.skew₂ h.casimir_comm₂)
      (hA_adj j₃ h.skew₃ h.casimir_comm₃)
      (hbr j₁ j₂ j₃ h.casimir_comm₁ h.casimir_comm₂ h.casimir_comm₃ h.br₁₂)
      (hbr j₂ j₃ j₁ h.casimir_comm₂ h.casimir_comm₃ h.casimir_comm₁ h.br₂₃)
      (hbr j₃ j₁ j₂ h.casimir_comm₃ h.casimir_comm₁ h.casimir_comm₂ h.br₃₁)
      k hCasWc
    -- Real-linear characterization of `ker A₃`: `z ∈ ker A₃ ↔ z.re ∈ ker j₃ ∧ z.im ∈ ker j₃`.
    have hkerA3_mem : ∀ z : Wc, z ∈ LinearMap.ker (A₃ : Wc →ₗ[ℂ] Wc) →
        j₃ z.1.re = 0 ∧ j₃ z.1.im = 0 := by
      intro z hz
      have h1 : (Complex.I • Hc.opC j₃) z.1 = 0 := congrArg Subtype.val hz
      have hre : -(j₃ z.1.im) = 0 := by
        have := congrArg Hc.re h1
        change (0 : ℝ) • j₃ z.1.re - (1 : ℝ) • j₃ z.1.im = 0 at this
        simpa using this
      have him : j₃ z.1.re = 0 := by
        have := congrArg Hc.im h1
        change (1 : ℝ) • j₃ z.1.re + (0 : ℝ) • j₃ z.1.im = 0 at this
        simpa using this
      exact ⟨him, neg_eq_zero.1 hre⟩
    have hWc_mem_re : ∀ z : Wc, z.1.re ∈ casimirSubspace j₁ j₂ j₃ (2 * k) ∧
        z.1.im ∈ casimirSubspace j₁ j₂ j₃ (2 * k) := by
      intro z
      have hz : Hc.opC (su2Casimir j₁ j₂ j₃) z.1 =
          ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ) • z.1 := sub_eq_zero.1 z.2
      constructor
      · apply sub_eq_zero.2
        have hre := congrArg Hc.re hz
        change su2Casimir j₁ j₂ j₃ z.1.re =
          ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ).re • z.1.re -
            ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ).im • z.1.im at hre
        simpa using hre
      · apply sub_eq_zero.2
        have him := congrArg Hc.im hz
        change su2Casimir j₁ j₂ j₃ z.1.im =
          ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ).im • z.1.re +
            ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ).re • z.1.im at him
        simpa using him
    -- Real embedding `casimirSubspace (2k) →ₗ[ℝ] Wc` via `v ↦ ⟨v, 0⟩`.
    let emb : casimirSubspace j₁ j₂ j₃ (2 * k) →ₗ[ℝ] Wc :=
      { toFun := fun v => ⟨⟨v.1, 0⟩, by
          have hv : su2Casimir j₁ j₂ j₃ v.1 = (((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2)) • v.1 :=
            sub_eq_zero.1 v.2
          apply sub_eq_zero.2; apply Hc.ext
          · change su2Casimir j₁ j₂ j₃ v.1 =
              ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ).re • v.1 -
                ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ).im • (0 : H)
            simpa using hv
          · change su2Casimir j₁ j₂ j₃ 0 =
              ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ).im • v.1 +
                ((((2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) + 2) : ℝ) : ℂ).re • (0 : H)
            simp⟩
        map_add' := fun a b => Subtype.ext (Hc.ext rfl (by change (0 : H) = 0 + 0; simp))
        map_smul' := fun c a => Subtype.ext (Hc.ext
          (by change c • a.1 = ((c : ℂ).re • a.1 - (c : ℂ).im • (0 : H)); simp)
          (by change (0 : H) = ((c : ℂ).im • a.1 + (c : ℂ).re • (0 : H)); simp)) }
    have hemb_inj : Function.Injective emb := fun a b hab =>
      Subtype.ext (congrArg (fun z : Wc => z.1.re) hab)
    constructor
    · -- `ker A₃` embeds `ℝ`-linearly into `ker j₃ × ker j₃`, so it is `ℝ`-finite, hence `ℂ`-finite!
      let projKer : LinearMap.ker (A₃ : Wc →ₗ[ℂ] Wc) →ₗ[ℝ]
          LinearMap.ker (j₃ : H →ₗ[ℝ] H) × LinearMap.ker (j₃ : H →ₗ[ℝ] H) :=
        { toFun := fun z => (⟨z.1.1.re, (hkerA3_mem z.1 z.2).1⟩, ⟨z.1.1.im, (hkerA3_mem z.1 z.2).2⟩)
          map_add' := fun _ _ => rfl
          map_smul' := fun c z => by
            ext
            · change ((c : ℂ).re • z.1.1.re - (c : ℂ).im • z.1.1.im) = c • z.1.1.re; simp
            · change ((c : ℂ).im • z.1.1.re + (c : ℂ).re • z.1.1.im) = c • z.1.1.im; simp }
      have hproj_inj : Function.Injective projKer := fun a b hab => by
        apply Subtype.ext; apply Subtype.ext; apply Hc.ext
        · exact congrArg (fun p => p.1.1) hab
        · exact congrArg (fun p => p.2.1) hab
      have hfinR : Module.Finite ℝ (LinearMap.ker (A₃ : Wc →ₗ[ℂ] Wc)) :=
        Module.Finite.of_injective projKer hproj_inj
      have hfinC : Module.Finite ℂ (LinearMap.ker (A₃ : Wc →ₗ[ℂ] Wc)) :=
        Module.Finite.of_restrictScalars_finite ℝ ℂ _
      have : Module.Finite ℂ Wc := hfin_C hfinC
      have : Module.Finite ℝ Wc := Module.Finite.trans ℂ Wc
      exact Module.Finite.of_injective emb hemb_inj
    · intro hbot
      have hkerC : LinearMap.ker (A₃ : Wc →ₗ[ℂ] Wc) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro z hz
        have ⟨hre0, him0⟩ := hkerA3_mem z hz
        have ⟨hreW, himW⟩ := hWc_mem_re z
        have hre_bot : z.1.re = 0 := (Submodule.mem_bot ℝ).1
          (hbot ▸ (⟨hre0, hreW⟩ : z.1.re ∈ LinearMap.ker (j₃ : H →ₗ[ℝ] H) ⊓ casimirSubspace j₁ j₂ j₃ (2 * k)))
        have him_bot : z.1.im = 0 := (Submodule.mem_bot ℝ).1
          (hbot ▸ (⟨him0, himW⟩ : z.1.im ∈ LinearMap.ker (j₃ : H →ₗ[ℝ] H) ⊓ casimirSubspace j₁ j₂ j₃ (2 * k)))
        exact Subtype.ext (Hc.ext hre_bot him_bot)
      have : Subsingleton Wc := hsub_C hkerC
      rw [Submodule.eq_bot_iff]; intro v hv
      have h0 : emb ⟨v, hv⟩ = emb 0 := Subsingleton.elim _ _
      exact congrArg Subtype.val (hemb_inj h0)
  -- Step 2: Only finitely many `k : ℕ` have `casimirSubspace (2k) ≠ ⊥`!
  have hfin_set : ({k : ℕ | casimirSubspace j₁ j₂ j₃ (2 * k) ≠ ⊥}).Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    let N : ℕ := Module.finrank ℝ (LinearMap.ker (j₃ : H →ₗ[ℝ] H))
    obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq (N + 1)
    have hpick : ∀ k ∈ S, ∃ u : LinearMap.ker (j₃ : H →ₗ[ℝ] H),
        u.1 ∈ casimirSubspace j₁ j₂ j₃ (2 * k) ∧ ‖u.1‖ = 1 := by
      intro k hk
      have hne : LinearMap.ker (j₃ : H →ₗ[ℝ] H) ⊓ casimirSubspace j₁ j₂ j₃ (2 * k) ≠ ⊥ :=
        fun hbot => (hS_sub hk) ((heven_k k).2 hbot)
      rw [Submodule.ne_bot_iff] at hne
      obtain ⟨v, ⟨hvj, hvW⟩, hv0⟩ := hne
      have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have hvj' : j₃ v = 0 := hvj
      refine ⟨⟨‖v‖⁻¹ • v, by change j₃ (‖v‖⁻¹ • v) = 0; rw [map_smul, hvj', smul_zero]⟩,
        Submodule.smul_mem _ _ hvW, ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvp, inv_mul_cancel₀ hvp.ne']
    choose u huW hu1 using fun k : S => hpick k.1 k.2
    have horth : Orthonormal ℝ u := by
      refine ⟨fun k => hu1 k, fun k₁ k₂ hne => ?_⟩
      change ⟪(u k₁).1, (u k₂).1⟫_ℝ = 0
      have h1 : su2Casimir j₁ j₂ j₃ (u k₁).1 =
          (((2 * k₁.1 : ℕ) : ℝ) * (((2 * k₁.1 : ℕ) : ℝ) + 2)) • (u k₁).1 :=
        sub_eq_zero.1 (huW k₁)
      have h2 : su2Casimir j₁ j₂ j₃ (u k₂).1 =
          (((2 * k₂.1 : ℕ) : ℝ) * (((2 * k₂.1 : ℕ) : ℝ) + 2)) • (u k₂).1 :=
        sub_eq_zero.1 (huW k₂)
      have hsym : ⟪su2Casimir j₁ j₂ j₃ (u k₁).1, (u k₂).1⟫_ℝ =
          ⟪(u k₁).1, su2Casimir j₁ j₂ j₃ (u k₂).1⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, h.casimir_adjoint]
      rw [h1, h2, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
      have hlam_ne : (((2 * k₁.1 : ℕ) : ℝ) * (((2 * k₁.1 : ℕ) : ℝ) + 2)) ≠
          (((2 * k₂.1 : ℕ) : ℝ) * (((2 * k₂.1 : ℕ) : ℝ) + 2)) := by
        intro heq
        have hkne : (k₁.1 : ℝ) ≠ (k₂.1 : ℝ) := by
          exact_mod_cast (fun h => hne (Subtype.ext h))
        push_cast at heq
        have hsum_pos : 0 < (k₁.1 : ℝ) + (k₂.1 : ℝ) + 1 := by positivity
        have hfact : 4 * ((k₁.1 : ℝ) - (k₂.1 : ℝ)) * ((k₁.1 : ℝ) + (k₂.1 : ℝ) + 1) = 0 := by linarith
        exact hkne (sub_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 hfact).resolve_right hsum_pos.ne')).resolve_left (by norm_num)))
      have hsub : ((((2 * k₁.1 : ℕ) : ℝ) * (((2 * k₁.1 : ℕ) : ℝ) + 2)) -
          (((2 * k₂.1 : ℕ) : ℝ) * (((2 * k₂.1 : ℕ) : ℝ) + 2))) * ⟪(u k₁).1, (u k₂).1⟫_ℝ = 0 := by
        linarith
      exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hlam_ne)
    have hcard_le := horth.linearIndependent.fintype_card_le_finrank
    rw [Fintype.card_coe, hS_card] at hcard_le
    omega
  -- Step 3: `E_even = ⨆ k, casimirSubspace (2k)` is a finite supremum of finite-dim subspaces,
  -- hence finite-dimensional and closed!
  let Eeven : Submodule ℝ H := ⨆ k : ℕ, casimirSubspace j₁ j₂ j₃ (2 * k)
  have hEeven_eq : Eeven = ⨆ k ∈ hfin_set.toFinset, casimirSubspace j₁ j₂ j₃ (2 * k) := by
    apply le_antisymm
    · refine iSup_le fun k => ?_
      by_cases hbot : casimirSubspace j₁ j₂ j₃ (2 * k) = ⊥
      · rw [hbot]; exact bot_le
      · exact le_iSup₂_of_le k (hfin_set.mem_toFinset.2 hbot) le_rfl
    · exact iSup₂_le fun k _ => le_iSup (fun n => casimirSubspace j₁ j₂ j₃ (2 * n)) k
  have hEeven_fin : Module.Finite ℝ Eeven := by
    rw [hEeven_eq]
    have : ∀ k : ℕ, Module.Finite ℝ (casimirSubspace j₁ j₂ j₃ (2 * k)) := fun k => (heven_k k).1
    have hfin_finset : ∀ t : Finset ℕ,
        Module.Finite ℝ (↥(⨆ k ∈ t, casimirSubspace j₁ j₂ j₃ (2 * k))) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        have hbot : (⨆ k ∈ (∅ : Finset ℕ), casimirSubspace j₁ j₂ j₃ (2 * k)) = ⊥ := by simp
        rw [hbot]; infer_instance
      | @insert a s _ ih =>
        have hsup : (⨆ k ∈ insert a s, casimirSubspace j₁ j₂ j₃ (2 * k)) =
            casimirSubspace j₁ j₂ j₃ (2 * a) ⊔ ⨆ k ∈ s, casimirSubspace j₁ j₂ j₃ (2 * k) := by
          simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
        rw [hsup]
        have : Module.Finite ℝ (↥(⨆ k ∈ s, casimirSubspace j₁ j₂ j₃ (2 * k))) := ih
        let addM : (casimirSubspace j₁ j₂ j₃ (2 * a) ×
            ↥(⨆ k ∈ s, casimirSubspace j₁ j₂ j₃ (2 * k))) →ₗ[ℝ]
            ↥(casimirSubspace j₁ j₂ j₃ (2 * a) ⊔ ⨆ k ∈ s, casimirSubspace j₁ j₂ j₃ (2 * k)) :=
          { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
            map_add' := fun x y => Subtype.ext (by simp; abel)
            map_smul' := fun c x => Subtype.ext (by simp [smul_add]) }
        exact Module.Finite.of_surjective addM fun ⟨v, hv⟩ => by
          rw [Submodule.mem_sup] at hv; obtain ⟨y, hy, z, hz, rfl⟩ := hv
          exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
    exact hfin_finset hfin_set.toFinset
  -- Step 4: `V_+ = ker(exp(π j₃) - 1) ≤ Eeven`, hence finite-dimensional!
  let Vpos : Submodule ℝ H :=
    LinearMap.ker ((NormedSpace.exp (Real.pi • j₃) - (1 : H →L[ℝ] H) : H →L[ℝ] H) : H →ₗ[ℝ] H)
  have hEeven_le : Eeven ≤ Vpos := by
    refine iSup_le fun k v hv => ?_
    change NormedSpace.exp (Real.pi • j₃) v - v = 0
    rw [su2_exp_pi_on_casimir hSpec h (2 * k) hv, pow_mul, neg_one_sq, one_pow, one_smul, sub_self]
  have : Module.Finite ℝ Eeven := hEeven_fin
  have : CompleteSpace Eeven := (Submodule.closed_of_finiteDimensional Eeven).completeSpace_coe
  have hexp_orth : ∀ u w : H,
      ⟪NormedSpace.exp (Real.pi • j₃) u, NormedSpace.exp (Real.pi • j₃) w⟫_ℝ = ⟪u, w⟫_ℝ := by
    have hadj : (NormedSpace.exp (Real.pi • j₃))† = NormedSpace.exp (-(Real.pi • j₃)) := by
      have hHas := (by simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (Real.pi • j₃) :
        HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (Real.pi • j₃) ^ n)
          (NormedSpace.exp (Real.pi • j₃)))
      have hHasNeg := (by simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (-(Real.pi • j₃)) :
        HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (-(Real.pi • j₃)) ^ n)
          (NormedSpace.exp (-(Real.pi • j₃))))
      have hadj_pow : ∀ n : ℕ, ((Real.pi • j₃) ^ n)† = (-(Real.pi • j₃)) ^ n := fun n => by
        induction n with
        | zero =>
          apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℝ; intro y
          rw [pow_zero, pow_zero, ContinuousLinearMap.adjoint_inner_left]; rfl
        | succ n ih =>
          rw [pow_succ, pow_succ', adjoint_mul_eq, ih, map_smul, h.skew₃,
            smul_neg]
      have h1 := hHas.map (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H) (F := H)).toAddMonoidHom
        ContinuousLinearMap.adjoint.continuous
      refine h1.unique (hHasNeg.congr_fun fun n => ?_)
      change (((n.factorial : ℝ)⁻¹ • (Real.pi • j₃) ^ n)†) = _
      rw [map_smul, hadj_pow n]
    intro u w
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, ← mul_apply_eq_comp,
      ← exp_add_of_commute_clm (Commute.neg_left (Commute.refl (Real.pi • j₃))),
      neg_add_cancel, NormedSpace.exp_zero, one_apply_eq_self]
  have hVpos_le : Vpos ≤ Eeven := by
    intro u hu
    let u₁ : H := Eeven.starProjection u
    let u₂ : H := u - u₁
    have hu₁_mem : u₁ ∈ Eeven := Submodule.starProjection_apply_mem Eeven u
    have hu₂_pos : u₂ ∈ Vpos := Submodule.sub_mem Vpos hu (hEeven_le hu₁_mem)
    have hu₂_orth_even : ∀ k : ℕ, ∀ w ∈ casimirSubspace j₁ j₂ j₃ (2 * k), ⟪u₂, w⟫_ℝ = 0 := by
      intro k w hw
      have hmem : w ∈ Eeven := Submodule.mem_iSup_of_mem k hw
      have hsub : u₂ ∈ Eevenᗮ := Submodule.sub_starProjection_mem_orthogonal u
      have h1 := (Submodule.mem_orthogonal Eeven u₂).mp hsub w hmem
      rwa [real_inner_comm] at h1
    have hu₂_orth_odd : ∀ k : ℕ, ∀ w ∈ casimirSubspace j₁ j₂ j₃ (2 * k + 1), ⟪u₂, w⟫_ℝ = 0 := by
      intro k w hw
      have h1 : NormedSpace.exp (Real.pi • j₃) u₂ = u₂ := sub_eq_zero.1 hu₂_pos
      have h2 : NormedSpace.exp (Real.pi • j₃) w = -w := by
        rw [su2_exp_pi_on_casimir hSpec h (2 * k + 1) hw, pow_succ, pow_mul, neg_one_sq,
          one_pow, one_mul, neg_one_smul]
      have h3 := hexp_orth u₂ w
      rw [h1, h2, inner_neg_right] at h3
      linarith
    have hu₂_orth_all : ∀ m : ℕ, ∀ w ∈ casimirSubspace j₁ j₂ j₃ m, ⟪u₂, w⟫_ℝ = 0 := by
      intro m w hw
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul] at hw; exact hu₂_orth_even k w hw
      · exact hu₂_orth_odd k w hw
    have hdense := hPW H j₁ j₂ j₃ h.skew₁ h.skew₂ h.skew₃ h.br₁₂ h.br₂₃ h.br₃₁
    let orthSub : Submodule ℝ H :=
      LinearMap.ker ((InnerProductSpace.toDual ℝ H u₂ : H →L[ℝ] ℝ) : H →ₗ[ℝ] ℝ)
    have hle_orth : (⨆ m : ℕ, casimirSubspace j₁ j₂ j₃ m) ≤ orthSub :=
      iSup_le fun m w hw => hu₂_orth_all m w hw
    have htop_orth : orthSub = ⊤ := by
      rw [eq_top_iff, ← hdense]
      exact Submodule.topologicalClosure_minimal _ hle_orth (ContinuousLinearMap.isClosed_ker _)
    have hu₂0 : u₂ = 0 := by
      have hmem : u₂ ∈ orthSub := htop_orth ▸ Submodule.mem_top
      exact inner_self_eq_zero.1 hmem
    have hu_eq : u = u₁ := sub_eq_zero.1 hu₂0
    rw [hu_eq]; exact hu₁_mem
  exact Module.Finite.of_injective (Submodule.inclusion hVpos_le)
    (Submodule.inclusion_injective hVpos_le)

end CasimirWeightLadder

end MicrotransitiveBanachSpacesAreHilbert.Problem15

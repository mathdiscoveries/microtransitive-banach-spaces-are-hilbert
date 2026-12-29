/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Spectral Projection, Joint Approximate Spectrum, and Monotone SOT Kit

Reusable Hilbert-space spectral tools built purely from `SpectralProjectionSelfAdjoint` and
elementary Hilbert-space geometry (over both `ℝ` and `ℂ` via `[RCLike 𝕜]`):

* Orthogonal projection calculus (`IsOrthProj`, complement, commuting product, difference, norm
  bounds, orthogonality of ranges).
* Spectral interval projections `exists_spectralProj_Icc` in the double commutant `{T}''`,
  monotonicity `P_b * P_a = P_a` for `a < b`, and norm localization
  `‖(T - c • 1) (Q v)‖ ≤ r * ‖Q v‖`.
* Abstract subadditive bisection yielding both the finite-existence and infinite-dimensional
  essential joint approximate spectrum of `d` commuting bounded self-adjoint operators
  (`exists_joint_approx_eigvec`, `exists_joint_ess_approx_eigvec`).
* Vigier's theorem (`exists_sot_limit_monotone_selfAdjoint`, `exists_sot_limit_antitone_selfAdjoint`):
  a sequence of self-adjoint operators with monotone quadratic forms bounded between zero
  and a common `M I` converges strongly to a bounded self-adjoint operator.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace InnerProduct

universe u

section OrthProj

variable {𝕜 : Type} [RCLike 𝕜]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- An orthogonal projection on a Hilbert space `H`: idempotent and self-adjoint. -/
def IsOrthProj (P : H →L[𝕜] H) : Prop :=
  P * P = P ∧ ContinuousLinearMap.adjoint P = P

theorem adjoint_one_eq : ContinuousLinearMap.adjoint (1 : H →L[𝕜] H) = 1 :=
  ContinuousLinearMap.adjoint_id

theorem adjoint_mul_eq (A B : H →L[𝕜] H) :
    ContinuousLinearMap.adjoint (A * B) =
      ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A :=
  ContinuousLinearMap.adjoint_comp A B

theorem isOrthProj_zero : IsOrthProj (0 : H →L[𝕜] H) :=
  ⟨by simp, by simp⟩

theorem isOrthProj_one : IsOrthProj (1 : H →L[𝕜] H) :=
  ⟨by simp, adjoint_one_eq⟩

theorem isOrthProj_one_sub {P : H →L[𝕜] H} (hP : IsOrthProj P) :
    IsOrthProj ((1 : H →L[𝕜] H) - P) := by
  refine ⟨?_, ?_⟩
  · calc ((1 : H →L[𝕜] H) - P) * ((1 : H →L[𝕜] H) - P)
        = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP.1]; abel
  · rw [map_sub, adjoint_one_eq, hP.2]

theorem isOrthProj_mul_of_commute {P Q : H →L[𝕜] H} (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (hcomm : P * Q = Q * P) : IsOrthProj (P * Q) := by
  refine ⟨?_, ?_⟩
  · calc (P * Q) * (P * Q) = P * (Q * P) * Q := by simp only [mul_assoc]
      _ = P * (P * Q) * Q := by rw [← hcomm]
      _ = (P * P) * (Q * Q) := by simp only [mul_assoc]
      _ = P * Q := by rw [hP.1, hQ.1]
  · rw [adjoint_mul_eq, hQ.2, hP.2, ← hcomm]

theorem isOrthProj_sub_of_mul_eq {P Q : H →L[𝕜] H} (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (hPQ : P * Q = Q) : IsOrthProj (P - Q) := by
  have hQP : Q * P = Q := by
    have h := congrArg (ContinuousLinearMap.adjoint (𝕜 := 𝕜) (E := H) (F := H)) hPQ
    rw [adjoint_mul_eq, hP.2, hQ.2] at h
    exact h
  refine ⟨?_, ?_⟩
  · calc (P - Q) * (P - Q) = P * P - P * Q - Q * P + Q * Q := by noncomm_ring
      _ = P - Q := by rw [hP.1, hQ.1, hPQ, hQP]; abel
  · rw [map_sub, hP.2, hQ.2]

theorem inner_orthProj_self {P : H →L[𝕜] H} (hP : IsOrthProj P) (v : H) :
    ⟪P v, v⟫_𝕜 = (‖P v‖ ^ 2 : 𝕜) := by
  have h1 : ⟪P v, v⟫_𝕜 = ⟪P (P v), v⟫_𝕜 := by
    have : P (P v) = P v := DFunLike.congr_fun hP.1 v
    rw [this]
  rw [h1, ← ContinuousLinearMap.adjoint_inner_right, hP.2]
  simp [sq]

theorem norm_orthProj_apply_le {P : H →L[𝕜] H} (hP : IsOrthProj P) (v : H) :
    ‖P v‖ ≤ ‖v‖ := by
  have h1 : ‖P v‖ ^ 2 = RCLike.re ⟪P v, v⟫_𝕜 := by
    rw [inner_orthProj_self hP v]; simp
  have h2 : RCLike.re ⟪P v, v⟫_𝕜 ≤ ‖P v‖ * ‖v‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm (P v) v)
  by_cases hv : ‖P v‖ = 0
  · rw [hv]; exact norm_nonneg v
  · have hpos : 0 < ‖P v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    nlinarith

theorem isOrthProj_norm_le_one {P : H →L[𝕜] H} (hP : IsOrthProj P) : ‖P‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact norm_orthProj_apply_le hP v

theorem norm_add_sq_of_orthProj_mul_zero {P Q : H →L[𝕜] H} (hP : IsOrthProj P)
    (hPQ : P * Q = 0) (u v : H) :
    ‖P u + Q v‖ ^ 2 = ‖P u‖ ^ 2 + ‖Q v‖ ^ 2 := by
  have horth : ⟪P u, Q v⟫_𝕜 = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hP.2]
    have h0 : P (Q v) = 0 := by
      simpa using DFunLike.congr_fun hPQ v
    rw [h0, inner_zero_right]
  have h1 := norm_add_sq (𝕜 := 𝕜) (P u) (Q v)
  rw [horth, map_zero, mul_zero, add_zero] at h1
  exact h1

end OrthProj

section SelfAdjointBounds

variable {𝕜 : Type} [RCLike 𝕜]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Polarization bound: if `S` is self-adjoint and `|re ⟪S x, x⟫| ≤ M ‖x‖²` for all `x`,
then `‖S‖ ≤ M`. -/
theorem norm_le_of_selfAdjoint_quad_bound {S : H →L[𝕜] H}
    (hS : ContinuousLinearMap.adjoint S = S) {M : ℝ} (hM : 0 ≤ M)
    (hquad : ∀ x : H, |RCLike.re ⟪S x, x⟫_𝕜| ≤ M * ‖x‖ ^ 2) :
    ‖S‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  by_cases hSx : S x = 0
  · rw [hSx, norm_zero]; exact mul_nonneg hM (norm_nonneg x)
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero, mul_zero]
  have hnorm_pos : 0 < ‖S x‖ := norm_pos_iff.2 hSx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  set t : ℝ := Real.sqrt (‖S x‖ / ‖x‖)
  have ht_pos : 0 < t := Real.sqrt_pos.2 (div_pos hnorm_pos hx_pos)
  have ht_sq : t ^ 2 = ‖S x‖ / ‖x‖ := Real.sq_sqrt (div_pos hnorm_pos hx_pos).le
  let y : H := (t⁻¹ : 𝕜) • S x
  let u : H := (t : 𝕜) • x
  have hre_sym : ∀ a b : H, RCLike.re ⟪S a, b⟫_𝕜 = RCLike.re ⟪S b, a⟫_𝕜 := fun a b => by
    rw [← ContinuousLinearMap.adjoint_inner_right, hS, inner_re_symm]
  have hpol : 4 * RCLike.re ⟪S u, y⟫_𝕜 =
      RCLike.re ⟪S (u + y), u + y⟫_𝕜 - RCLike.re ⟪S (u - y), u - y⟫_𝕜 := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      map_add, map_sub, hre_sym u y]
    ring
  have hlhs : RCLike.re ⟪S u, y⟫_𝕜 = ‖S x‖ ^ 2 := by
    have hSu : S u = (t : 𝕜) • S x := map_smul S (t : 𝕜) x
    rw [hSu, inner_smul_left, inner_smul_right]
    have hconj : starRingEnd 𝕜 (t : 𝕜) = (t : 𝕜) := RCLike.conj_ofReal t
    rw [hconj, ← mul_assoc]
    have hmul : (t : 𝕜) * (t⁻¹ : 𝕜) = 1 := by
      have ht0 : (t : 𝕜) ≠ 0 := by exact_mod_cast ht_pos.ne'
      exact mul_inv_cancel₀ ht0
    rw [hmul, one_mul]
    simp [sq]
  have hbound : 4 * ‖S x‖ ^ 2 ≤ M * (‖u + y‖ ^ 2 + ‖u - y‖ ^ 2) := by
    have h1 := (abs_le.1 (hquad (u + y))).2
    have h2 := (abs_le.1 (hquad (u - y))).1
    linarith [hpol, hlhs]
  have hpara : ‖u + y‖ ^ 2 + ‖u - y‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖y‖ ^ 2) := by
    have hp := parallelogram_law_with_norm 𝕜 u y
    nlinarith
  have hu_norm : ‖u‖ ^ 2 = ‖S x‖ * ‖x‖ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos ht_pos, mul_pow, ht_sq]
    field_simp [hx_pos.ne']
  have hy_norm : ‖y‖ ^ 2 = ‖S x‖ * ‖x‖ := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos ht_pos, mul_pow, inv_pow, ht_sq]
    field_simp [hnorm_pos.ne', hx_pos.ne']
  rw [hpara, hu_norm, hy_norm] at hbound
  nlinarith

/-- If `T` is self-adjoint, `Q` is an orthogonal projection commuting with `T`, and
`a ‖Q v‖² ≤ re ⟪T (Q v), Q v⟫ ≤ b ‖Q v‖²` for all `v`, then
`‖(T - ((a + b) / 2) • 1) (Q v)‖ ≤ ((b - a) / 2) * ‖Q v‖` for all `v`. -/
theorem norm_sub_mid_orthProj_le {T Q : H →L[𝕜] H}
    (hT : ContinuousLinearMap.adjoint T = T) (hQ : IsOrthProj Q) (hcomm : Q * T = T * Q)
    {a b : ℝ} (hab : a ≤ b)
    (hloc : ∀ v : H, a * ‖Q v‖ ^ 2 ≤ RCLike.re ⟪T (Q v), Q v⟫_𝕜 ∧
      RCLike.re ⟪T (Q v), Q v⟫_𝕜 ≤ b * ‖Q v‖ ^ 2) :
    ∀ v : H, ‖(T - (((a + b) / 2 : ℝ) : 𝕜) • (1 : H →L[𝕜] H)) (Q v)‖ ≤
      ((b - a) / 2) * ‖Q v‖ := by
  let c : ℝ := (a + b) / 2
  let S : H →L[𝕜] H := (T - ((c : 𝕜) • (1 : H →L[𝕜] H))) * Q
  have hS_adj : ContinuousLinearMap.adjoint S = S := by
    have hcomm_c : Q * (T - (c : 𝕜) • (1 : H →L[𝕜] H)) = (T - (c : 𝕜) • (1 : H →L[𝕜] H)) * Q := by
      simp [mul_sub, sub_mul, hcomm]
    rw [adjoint_mul_eq, hQ.2, map_sub, hT,
      map_smulₛₗ, adjoint_one_eq, RCLike.conj_ofReal]
    exact hcomm_c
  have hS_norm : ‖S‖ ≤ (b - a) / 2 := by
    refine norm_le_of_selfAdjoint_quad_bound hS_adj (by linarith) fun v => ?_
    have hQv : Q (Q v) = Q v := DFunLike.congr_fun hQ.1 v
    have hinner : RCLike.re ⟪S v, v⟫_𝕜 =
        RCLike.re ⟪T (Q v), Q v⟫_𝕜 - c * ‖Q v‖ ^ 2 := by
      have h1 : S v = Q ((T - (c : 𝕜) • (1 : H →L[𝕜] H)) (Q v)) := by
        have hcomm_c : Q * (T - (c : 𝕜) • (1 : H →L[𝕜] H)) =
            (T - (c : 𝕜) • (1 : H →L[𝕜] H)) * Q := by
          simp [mul_sub, sub_mul, hcomm]
        change ((T - (c : 𝕜) • (1 : H →L[𝕜] H)) * Q) v = _
        have : ((T - (c : 𝕜) • (1 : H →L[𝕜] H)) * Q) =
            Q * ((T - (c : 𝕜) • (1 : H →L[𝕜] H)) * Q) := by
          calc (T - (c : 𝕜) • (1 : H →L[𝕜] H)) * Q
              = (T - (c : 𝕜) • (1 : H →L[𝕜] H)) * (Q * Q) := by rw [hQ.1]
            _ = ((T - (c : 𝕜) • (1 : H →L[𝕜] H)) * Q) * Q := by simp only [mul_assoc]
            _ = (Q * (T - (c : 𝕜) • (1 : H →L[𝕜] H))) * Q := by rw [← hcomm_c]
            _ = Q * ((T - (c : 𝕜) • (1 : H →L[𝕜] H)) * Q) := by simp only [mul_assoc]
        exact DFunLike.congr_fun this v
      rw [h1, ← ContinuousLinearMap.adjoint_inner_right, hQ.2]
      simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
        map_sub, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq (𝕜 := 𝕜) (Q v), sq]
    rw [hinner, abs_le]
    have hQv_le : ‖Q v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h := norm_orthProj_apply_le hQ v
      nlinarith [norm_nonneg (Q v), norm_nonneg v]
    have ⟨hlo, hhi⟩ := hloc v
    dsimp only [c]
    constructor <;> nlinarith
  intro v
  have hQv : Q (Q v) = Q v := DFunLike.congr_fun hQ.1 v
  have hEq : (T - ((c : 𝕜) • (1 : H →L[𝕜] H))) (Q v) = S (Q v) := by
    change (T - ((c : 𝕜) • (1 : H →L[𝕜] H))) (Q v) =
      (T - ((c : 𝕜) • (1 : H →L[𝕜] H))) (Q (Q v))
    rw [hQv]
  rw [hEq]
  exact (S.le_opNorm (Q v)).trans (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _))

/-- Positive semidefinite Cauchy–Schwarz: if `D` is self-adjoint with `re ⟪D x, x⟫ ≥ 0` for all `x`,
then `(re ⟪D x, y⟫)² ≤ re ⟪D x, x⟫ * re ⟪D y, y⟫`. -/
theorem sq_re_inner_le_of_pos_selfAdjoint {D : H →L[𝕜] H}
    (hD : ContinuousLinearMap.adjoint D = D)
    (hpos : ∀ x : H, 0 ≤ RCLike.re ⟪D x, x⟫_𝕜) (x y : H) :
    (RCLike.re ⟪D x, y⟫_𝕜) ^ 2 ≤ RCLike.re ⟪D x, x⟫_𝕜 * RCLike.re ⟪D y, y⟫_𝕜 := by
  have hre_sym : RCLike.re ⟪D y, x⟫_𝕜 = RCLike.re ⟪D x, y⟫_𝕜 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hD, inner_re_symm]
  have hq : ∀ t : ℝ, 0 ≤ RCLike.re ⟪D x, x⟫_𝕜 + 2 * t * RCLike.re ⟪D x, y⟫_𝕜 +
      t ^ 2 * RCLike.re ⟪D y, y⟫_𝕜 := fun t => by
    have h := hpos (x + (t : 𝕜) • y)
    have hexp : RCLike.re ⟪D (x + (t : 𝕜) • y), x + (t : 𝕜) • y⟫_𝕜 =
        RCLike.re ⟪D x, x⟫_𝕜 + 2 * t * RCLike.re ⟪D x, y⟫_𝕜 +
          t ^ 2 * RCLike.re ⟪D y, y⟫_𝕜 := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_ofReal, RCLike.re_ofReal_mul, hre_sym]
      ring
    linarith
  set a := RCLike.re ⟪D y, y⟫_𝕜
  set b := RCLike.re ⟪D x, y⟫_𝕜
  set c := RCLike.re ⟪D x, x⟫_𝕜
  by_cases ha : a = 0
  · rw [ha, mul_zero]
    by_contra hb
    push Not at hb
    have hb0 : b ≠ 0 := fun h => by rw [h] at hb; norm_num at hb
    have h := hq (-(c + 1) / (2 * b))
    rw [ha, mul_zero, add_zero] at h
    have hcalc : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by field_simp [hb0]
    linarith
  · have hapos : 0 < a := lt_of_le_of_ne (hpos y) (Ne.symm ha)
    have h := hq (-b / a)
    have hmul : a * (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) = a * c - b ^ 2 := by
      field_simp [hapos.ne']; ring
    have hnn : 0 ≤ a * (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) := mul_nonneg hapos.le h
    linarith

/-- Vigier's theorem (increasing form): every increasing sequence of bounded positive self-adjoint
operators bounded above by `M • 1` converges in SOT to a bounded self-adjoint operator. -/
theorem exists_sot_limit_monotone_selfAdjoint {A : ℕ → H →L[𝕜] H}
    (hA_adj : ∀ n, ContinuousLinearMap.adjoint (A n) = A n)
    (hA_nonneg : ∀ n v, 0 ≤ RCLike.re ⟪A n v, v⟫_𝕜)
    (hA_mono : ∀ n v, RCLike.re ⟪A n v, v⟫_𝕜 ≤ RCLike.re ⟪A (n + 1) v, v⟫_𝕜)
    {M : ℝ} (hM : 0 ≤ M) (hA_le : ∀ n v, RCLike.re ⟪A n v, v⟫_𝕜 ≤ M * ‖v‖ ^ 2) :
    ∃ Ainf : H →L[𝕜] H,
      ContinuousLinearMap.adjoint Ainf = Ainf ∧
      (∀ v : H, 0 ≤ RCLike.re ⟪Ainf v, v⟫_𝕜 ∧ RCLike.re ⟪Ainf v, v⟫_𝕜 ≤ M * ‖v‖ ^ 2) ∧
      ∀ v : H, Tendsto (fun n => A n v) atTop (𝓝 (Ainf v)) := by
  have hmono_le : ∀ {m n : ℕ}, m ≤ n → ∀ v : H,
      RCLike.re ⟪A m v, v⟫_𝕜 ≤ RCLike.re ⟪A n v, v⟫_𝕜 := by
    intro m n hmn v
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hA_mono _ v)
  have hdiff_sq : ∀ {m n : ℕ}, m ≤ n → ∀ v : H,
      ‖(A n - A m) v‖ ^ 2 ≤ M * (RCLike.re ⟪A n v, v⟫_𝕜 - RCLike.re ⟪A m v, v⟫_𝕜) := by
    intro m n hmn v
    let D : H →L[𝕜] H := A n - A m
    have hD_adj : ContinuousLinearMap.adjoint D = D := by
      simp [D, map_sub, hA_adj n, hA_adj m]
    have hD_pos : ∀ x : H, 0 ≤ RCLike.re ⟪D x, x⟫_𝕜 := fun x => by
      simp only [D, sub_apply, inner_sub_left, map_sub]
      linarith [hmono_le hmn x]
    have hD_le : ∀ x : H, RCLike.re ⟪D x, x⟫_𝕜 ≤ M * ‖x‖ ^ 2 := fun x => by
      simp only [D, sub_apply, inner_sub_left, map_sub]
      linarith [hA_le n x, hA_nonneg m x]
    have hcs := sq_re_inner_le_of_pos_selfAdjoint hD_adj hD_pos v (D v)
    have hlhs : RCLike.re ⟪D v, D v⟫_𝕜 = ‖D v‖ ^ 2 := by
      simp [sq]
    rw [hlhs] at hcs
    have hrhs : RCLike.re ⟪D (D v), D v⟫_𝕜 ≤ M * ‖D v‖ ^ 2 := hD_le (D v)
    have hD_re : RCLike.re ⟪D v, v⟫_𝕜 = RCLike.re ⟪A n v, v⟫_𝕜 - RCLike.re ⟪A m v, v⟫_𝕜 := by
      simp [D, inner_sub_left, map_sub]
    have h4 : (‖D v‖ ^ 2) ^ 2 ≤ (M * RCLike.re ⟪D v, v⟫_𝕜) * ‖D v‖ ^ 2 := by
      calc (‖D v‖ ^ 2) ^ 2 ≤ RCLike.re ⟪D v, v⟫_𝕜 * RCLike.re ⟪D (D v), D v⟫_𝕜 := hcs
        _ ≤ RCLike.re ⟪D v, v⟫_𝕜 * (M * ‖D v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hrhs (hD_pos v)
        _ = (M * RCLike.re ⟪D v, v⟫_𝕜) * ‖D v‖ ^ 2 := by ring
    rw [← hD_re]
    by_cases h0 : ‖D v‖ = 0
    · rw [h0, zero_pow two_ne_zero]; exact mul_nonneg hM (hD_pos v)
    · have hpos2 : 0 < ‖D v‖ ^ 2 := sq_pos_of_ne_zero h0
      nlinarith
  have hconv : ∀ v : H, ∃ y : H, Tendsto (fun n => A n v) atTop (𝓝 y) := by
    intro v
    have hmon_seq : Monotone (fun n => RCLike.re ⟪A n v, v⟫_𝕜) :=
      monotone_nat_of_le_succ fun n => hA_mono n v
    have hbdd : BddAbove (Set.range fun n => RCLike.re ⟪A n v, v⟫_𝕜) :=
      ⟨M * ‖v‖ ^ 2, by rintro _ ⟨n, rfl⟩; exact hA_le n v⟩
    have hlim_re : CauchySeq (fun n => RCLike.re ⟪A n v, v⟫_𝕜) :=
      (tendsto_atTop_ciSup hmon_seq hbdd).cauchySeq
    have hcauchy : CauchySeq (fun n => A n v) := by
      rw [Metric.cauchySeq_iff] at hlim_re ⊢
      intro ε hε
      have hM1 : 0 < M + 1 := by linarith
      obtain ⟨N, hN⟩ := hlim_re (ε ^ 2 / (M + 1)) (div_pos (sq_pos_of_pos hε) hM1)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      wlog hle : m ≤ n generalizing m n
      · rw [norm_sub_rev]; exact this n hn m hm (le_of_not_ge hle)
      have h1 := hdiff_sq hle v
      have h2 := hN n hn m hm
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmono_le hle v))] at h2
      have h3 : ‖A n v - A m v‖ ^ 2 < ε ^ 2 := by
        have hM_le : M * (RCLike.re ⟪A n v, v⟫_𝕜 - RCLike.re ⟪A m v, v⟫_𝕜) ≤
            (M + 1) * (RCLike.re ⟪A n v, v⟫_𝕜 - RCLike.re ⟪A m v, v⟫_𝕜) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 (hmono_le hle v))
        have hmul : (M + 1) * (RCLike.re ⟪A n v, v⟫_𝕜 - RCLike.re ⟪A m v, v⟫_𝕜) < ε ^ 2 := by
          have := mul_lt_mul_of_pos_left h2 hM1
          rwa [mul_div_cancel₀ _ hM1.ne'] at this
        have hsub : (A n - A m) v = A n v - A m v := rfl
        rw [hsub] at h1
        linarith
      rw [norm_sub_rev]
      nlinarith [norm_nonneg (A n v - A m v)]
    exact cauchySeq_tendsto_of_complete hcauchy
  choose f hf using hconv
  have hnorm_An : ∀ n, ‖A n‖ ≤ M := fun n =>
    norm_le_of_selfAdjoint_quad_bound (hA_adj n) hM fun v => by
      rw [abs_of_nonneg (hA_nonneg n v)]; exact hA_le n v
  let L : H →ₗ[𝕜] H :=
    { toFun := f
      map_add' := fun u v =>
        tendsto_nhds_unique (hf (u + v)) (by
          simpa only [map_add] using (hf u).add (hf v))
      map_smul' := fun c v =>
        tendsto_nhds_unique (hf (c • v)) (by
          change Tendsto (fun n => A n (c • v)) atTop (𝓝 (c • f v))
          simpa only [map_smul] using (hf v).const_smul c) }
  let Ainf : H →L[𝕜] H :=
    L.mkContinuous M fun v =>
      le_of_tendsto (hf v).norm (Eventually.of_forall fun n =>
        ((A n).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hnorm_An n) (norm_nonneg v)))
  have hAinf_lim : ∀ v : H, Tendsto (fun n => A n v) atTop (𝓝 (Ainf v)) := hf
  have hAinf_adj : ContinuousLinearMap.adjoint Ainf = Ainf := by
    ext u; apply ext_inner_right 𝕜; intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 : Tendsto (fun n => ⟪A n u, v⟫_𝕜) atTop (𝓝 ⟪Ainf u, v⟫_𝕜) :=
      (hAinf_lim u).inner tendsto_const_nhds
    have h2 : Tendsto (fun n => ⟪u, A n v⟫_𝕜) atTop (𝓝 ⟪u, Ainf v⟫_𝕜) :=
      tendsto_const_nhds.inner (hAinf_lim v)
    have heq : (fun n => ⟪A n u, v⟫_𝕜) = (fun n => ⟪u, A n v⟫_𝕜) := funext fun n => by
      rw [← ContinuousLinearMap.adjoint_inner_right, hA_adj n]
    rw [heq] at h1
    exact (tendsto_nhds_unique h1 h2).symm
  refine ⟨Ainf, hAinf_adj, fun v => ?_, hAinf_lim⟩
  have hre : Tendsto (fun n => RCLike.re ⟪A n v, v⟫_𝕜) atTop (𝓝 (RCLike.re ⟪Ainf v, v⟫_𝕜)) :=
    (RCLike.continuous_re.tendsto _).comp ((hAinf_lim v).inner tendsto_const_nhds)
  exact ⟨ge_of_tendsto hre (Eventually.of_forall fun n => hA_nonneg n v),
    le_of_tendsto hre (Eventually.of_forall fun n => hA_le n v)⟩

/-- Vigier's theorem (decreasing form): every decreasing sequence of bounded positive self-adjoint
operators bounded above by `M • 1` converges in SOT to a bounded self-adjoint operator. -/
theorem exists_sot_limit_antitone_selfAdjoint {A : ℕ → H →L[𝕜] H}
    (hA_adj : ∀ n, ContinuousLinearMap.adjoint (A n) = A n)
    (hA_nonneg : ∀ n v, 0 ≤ RCLike.re ⟪A n v, v⟫_𝕜)
    (hA_anti : ∀ n v, RCLike.re ⟪A (n + 1) v, v⟫_𝕜 ≤ RCLike.re ⟪A n v, v⟫_𝕜)
    {M : ℝ} (hM : 0 ≤ M) (hA_le : ∀ n v, RCLike.re ⟪A n v, v⟫_𝕜 ≤ M * ‖v‖ ^ 2) :
    ∃ Ainf : H →L[𝕜] H,
      ContinuousLinearMap.adjoint Ainf = Ainf ∧
      (∀ v : H, 0 ≤ RCLike.re ⟪Ainf v, v⟫_𝕜 ∧ RCLike.re ⟪Ainf v, v⟫_𝕜 ≤ M * ‖v‖ ^ 2) ∧
      ∀ v : H, Tendsto (fun n => A n v) atTop (𝓝 (Ainf v)) := by
  let B : ℕ → H →L[𝕜] H := fun n => ((M : 𝕜) • (1 : H →L[𝕜] H)) - A n
  have hB_re : ∀ n v, RCLike.re ⟪B n v, v⟫_𝕜 = M * ‖v‖ ^ 2 - RCLike.re ⟪A n v, v⟫_𝕜 := by
    intro n v
    simp only [B, sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_left, inner_smul_left, RCLike.conj_ofReal,
      map_sub, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v]
    simp
  obtain ⟨Binf, hBinf_adj, hBinf_b, hBinf_lim⟩ :=
    exists_sot_limit_monotone_selfAdjoint (A := B)
      (fun n => by
        simp [B, map_sub, map_smulₛₗ, adjoint_one_eq, hA_adj n,
          RCLike.conj_ofReal])
      (fun n v => by rw [hB_re]; linarith [hA_le n v])
      (fun n v => by rw [hB_re, hB_re]; linarith [hA_anti n v])
      hM
      (fun n v => by rw [hB_re]; linarith [hA_nonneg n v])
  let Ainf : H →L[𝕜] H := ((M : 𝕜) • (1 : H →L[𝕜] H)) - Binf
  refine ⟨Ainf, ?_, ?_, ?_⟩
  · simp [Ainf, map_sub, map_smulₛₗ, adjoint_one_eq, hBinf_adj,
      RCLike.conj_ofReal]
  · intro v
    have hre : RCLike.re ⟪Ainf v, v⟫_𝕜 = M * ‖v‖ ^ 2 - RCLike.re ⟪Binf v, v⟫_𝕜 := by
      simp only [Ainf, sub_apply, smul_apply,
        one_apply_eq_self, inner_sub_left, inner_smul_left, RCLike.conj_ofReal,
        map_sub, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v]
      simp
    rw [hre]
    exact ⟨by linarith [(hBinf_b v).2], by linarith [(hBinf_b v).1]⟩
  · intro v
    have heq : (fun n => A n v) = fun n => ((M : 𝕜) • v) - B n v :=
      funext fun n => by simp [B]
    rw [heq]
    have : Ainf v = (M : 𝕜) • v - Binf v := rfl
    rw [this]
    exact tendsto_const_nhds.sub (hBinf_lim v)

end SelfAdjointBounds

section SpectralCuts

variable {𝕜 : Type} [RCLike 𝕜]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Monotonicity of spectral cuts: if `P_a` localizes `T ≤ a` and `P_b` localizes `T ≥ b` on
`1 - P_b`, with `a < b` and `P_a, P_b ∈ {T}''`, then `P_b * P_a = P_a`. -/
theorem spectralProj_mul_eq_of_lt {T Pa Pb : H →L[𝕜] H} {a b : ℝ} (hab : a < b)
    (hPa : IsOrthProj Pa) (hPb : IsOrthProj Pb) (hcomm : Pa * Pb = Pb * Pa)
    (hPa_le : ∀ v : H, RCLike.re ⟪T (Pa v), Pa v⟫_𝕜 ≤ a * ‖Pa v‖ ^ 2)
    (hPb_ge : ∀ v : H, b * ‖((1 : H →L[𝕜] H) - Pb) v‖ ^ 2 ≤
      RCLike.re ⟪T (((1 : H →L[𝕜] H) - Pb) v), ((1 : H →L[𝕜] H) - Pb) v⟫_𝕜) :
    Pb * Pa = Pa := by
  let R : H →L[𝕜] H := ((1 : H →L[𝕜] H) - Pb) * Pa
  have hR0 : R = 0 := by
    ext v
    have hPaR : Pa (R v) = R v := by
      have : Pa * R = R := by
        calc Pa * (((1 : H →L[𝕜] H) - Pb) * Pa)
            = (Pa - Pa * Pb) * Pa := by noncomm_ring
          _ = (Pa - Pb * Pa) * Pa := by rw [hcomm]
          _ = Pa * Pa - Pb * (Pa * Pa) := by noncomm_ring
          _ = ((1 : H →L[𝕜] H) - Pb) * Pa := by rw [hPa.1]; noncomm_ring
      exact DFunLike.congr_fun this v
    have h1PbR : ((1 : H →L[𝕜] H) - Pb) (R v) = R v := by
      have : ((1 : H →L[𝕜] H) - Pb) * R = R := by
        have h1 : IsOrthProj ((1 : H →L[𝕜] H) - Pb) := isOrthProj_one_sub hPb
        calc ((1 : H →L[𝕜] H) - Pb) * (((1 : H →L[𝕜] H) - Pb) * Pa)
            = (((1 : H →L[𝕜] H) - Pb) * ((1 : H →L[𝕜] H) - Pb)) * Pa := by simp only [mul_assoc]
          _ = ((1 : H →L[𝕜] H) - Pb) * Pa := by rw [h1.1]
      exact DFunLike.congr_fun this v
    have hhi := hPa_le (R v)
    rw [hPaR] at hhi
    have hlo := hPb_ge (R v)
    rw [h1PbR] at hlo
    have hsq0 : ‖R v‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm0 : ‖R v‖ = 0 := by nlinarith [norm_nonneg (R v)]
    exact norm_eq_zero.1 hnorm0
  have hsub : Pa - Pb * Pa = 0 := by simpa [R, sub_mul] using hR0
  exact (sub_eq_zero.1 hsub).symm

omit [CompleteSpace H] in
/-- Spectral cut below `-‖T‖ - 1` vanishes, and above `‖T‖ + 1` equals `1`. -/
theorem spectralProj_eq_zero_of_lt_neg_norm {T P : H →L[𝕜] H} {a : ℝ} (ha : a < -‖T‖)
    (hP_le : ∀ v : H, RCLike.re ⟪T (P v), P v⟫_𝕜 ≤ a * ‖P v‖ ^ 2) : P = 0 := by
  ext v
  have hhi := hP_le v
  have hlo : -‖T‖ * ‖P v‖ ^ 2 ≤ RCLike.re ⟪T (P v), P v⟫_𝕜 := by
    have h1 : |RCLike.re ⟪T (P v), P v⟫_𝕜| ≤ ‖T‖ * ‖P v‖ ^ 2 := by
      calc |RCLike.re ⟪T (P v), P v⟫_𝕜| ≤ ‖⟪T (P v), P v⟫_𝕜‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖T (P v)‖ * ‖P v‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖P v‖) * ‖P v‖ := mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
        _ = ‖T‖ * ‖P v‖ ^ 2 := by ring
    linarith [(abs_le.1 h1).1]
  have hsq0 : ‖P v‖ ^ 2 ≤ 0 := by nlinarith
  have h0 : ‖P v‖ = 0 := by nlinarith [norm_nonneg (P v)]
  exact norm_eq_zero.1 h0

omit [CompleteSpace H] in
theorem spectralProj_eq_one_of_norm_lt {T P : H →L[𝕜] H} {b : ℝ} (hb : ‖T‖ < b)
    (hP_ge : ∀ v : H, b * ‖((1 : H →L[𝕜] H) - P) v‖ ^ 2 ≤
      RCLike.re ⟪T (((1 : H →L[𝕜] H) - P) v), ((1 : H →L[𝕜] H) - P) v⟫_𝕜) : P = 1 := by
  have h0 : (1 : H →L[𝕜] H) - P = 0 := by
    ext v
    have hlo := hP_ge v
    have hhi : RCLike.re ⟪T (((1 : H →L[𝕜] H) - P) v), ((1 : H →L[𝕜] H) - P) v⟫_𝕜 ≤
        ‖T‖ * ‖((1 : H →L[𝕜] H) - P) v‖ ^ 2 := by
      calc RCLike.re ⟪T (((1 : H →L[𝕜] H) - P) v), ((1 : H →L[𝕜] H) - P) v⟫_𝕜
          ≤ ‖⟪T (((1 : H →L[𝕜] H) - P) v), ((1 : H →L[𝕜] H) - P) v⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖T (((1 : H →L[𝕜] H) - P) v)‖ * ‖((1 : H →L[𝕜] H) - P) v‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖((1 : H →L[𝕜] H) - P) v‖) * ‖((1 : H →L[𝕜] H) - P) v‖ :=
            mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
        _ = ‖T‖ * ‖((1 : H →L[𝕜] H) - P) v‖ ^ 2 := by ring
    have hsq0 : ‖((1 : H →L[𝕜] H) - P) v‖ ^ 2 ≤ 0 := by nlinarith
    have hn : ‖((1 : H →L[𝕜] H) - P) v‖ = 0 := by nlinarith [norm_nonneg (((1 : H →L[𝕜] H) - P) v)]
    exact norm_eq_zero.1 hn
  exact (sub_eq_zero.1 h0).symm

/-- Spectral interval projection `Q ∈ {T}''` localizing `T` to `[a, b]` (`a < b`). -/
theorem exists_spectralProj_Icc
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    {T : H →L[𝕜] H} (hT : ContinuousLinearMap.adjoint T = T)
    {a b : ℝ} (hab : a < b) :
    ∃ Q : H →L[𝕜] H,
      IsOrthProj Q ∧
      (∀ S : H →L[𝕜] H, S * T = T * S → S * Q = Q * S) ∧
      (∀ v : H, a * ‖Q v‖ ^ 2 ≤ RCLike.re ⟪T (Q v), Q v⟫_𝕜 ∧
        RCLike.re ⟪T (Q v), Q v⟫_𝕜 ≤ b * ‖Q v‖ ^ 2) := by
  obtain ⟨Pa, hPa_id, hPa_adj, hPa_comm, hPa_le, hPa_ge⟩ := hSpec 𝕜 H T hT a
  obtain ⟨Pb, hPb_id, hPb_adj, hPb_comm, hPb_le, hPb_ge⟩ := hSpec 𝕜 H T hT b
  have hPa : IsOrthProj Pa := ⟨hPa_id, hPa_adj⟩
  have hPb : IsOrthProj Pb := ⟨hPb_id, hPb_adj⟩
  have hPaPb : Pa * Pb = Pb * Pa := hPb_comm Pa (hPa_comm T rfl).symm
  have hmul : Pb * Pa = Pa :=
    spectralProj_mul_eq_of_lt hab hPa hPb hPaPb hPa_le hPb_ge
  let Q : H →L[𝕜] H := Pb - Pa
  refine ⟨Q, isOrthProj_sub_of_mul_eq hPb hPa hmul, ?_, ?_⟩
  · intro S hST
    simp only [Q, mul_sub, sub_mul, hPb_comm S hST, hPa_comm S hST]
  · intro v
    have hPbQ : Pb (Q v) = Q v := by
      have : Pb * Q = Q := by simp [Q, mul_sub, hPb.1, hmul]
      exact DFunLike.congr_fun this v
    have h1PaQ : ((1 : H →L[𝕜] H) - Pa) (Q v) = Q v := by
      have hPaQ : Pa * Q = 0 := by
        calc Pa * (Pb - Pa) = Pa * Pb - Pa * Pa := by noncomm_ring
          _ = Pb * Pa - Pa := by rw [hPaPb, hPa.1]
          _ = 0 := by rw [hmul, sub_self]
      have : ((1 : H →L[𝕜] H) - Pa) * Q = Q := by simp [sub_mul, hPaQ]
      exact DFunLike.congr_fun this v
    constructor
    · have h := hPa_ge (Q v); rwa [h1PaQ] at h
    · have h := hPb_le (Q v); rwa [hPbQ] at h

/-- **Abstract joint approximate spectrum by dyadic bisection.**
For any `d` commuting bounded self-adjoint operators `A : Fin d → (H →L[𝕜] H)`, any orthogonal
projection `Q₀` commuting with all `A i`, and any subadditive predicate `Pred` on orthogonal
projections (such as `Q ≠ 0` or `¬ Module.Finite 𝕜 (LinearMap.range Q)`), if `Pred Q₀` holds,
then there exists `μ : Fin d → ℝ` such that for every `ε > 0`, there is an orthogonal projection
`Q ≤ Q₀` commuting with `Q₀` and every `A i` satisfying `Pred Q` and
`‖(A i - μ i • 1) (Q v)‖ ≤ ε ‖Q v‖` for all `i` and `v`. -/
theorem exists_joint_approx_spectrum_of_subadditive
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    {d : ℕ} (A : Fin d → H →L[𝕜] H)
    (hA_adj : ∀ i, ContinuousLinearMap.adjoint (A i) = A i)
    (hA_comm : ∀ i j, A i * A j = A j * A i)
    {Q₀ : H →L[𝕜] H} (hQ₀ : IsOrthProj Q₀)
    (hQ₀_comm : ∀ i, Q₀ * A i = A i * Q₀)
    (Pred : (H →L[𝕜] H) → Prop)
    (hPred_subadd : ∀ Q P : H →L[𝕜] H, IsOrthProj Q → IsOrthProj P → Q * P = P * Q →
      Pred Q → Pred (Q * P) ∨ Pred (Q * ((1 : H →L[𝕜] H) - P)))
    (hPred₀ : Pred Q₀) :
    ∃ μ : Fin d → ℝ, ∀ ε > (0 : ℝ),
      ∃ Q : H →L[𝕜] H,
        IsOrthProj Q ∧ Q₀ * Q = Q ∧ (∀ i, Q * A i = A i * Q) ∧ Pred Q ∧
        ∀ (i : Fin d) (v : H), ‖(A i - ((μ i : 𝕜) • (1 : H →L[𝕜] H))) (Q v)‖ ≤ ε * ‖Q v‖ := by
  let M : ℝ := (∑ i : Fin d, ‖A i‖) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin d, ‖A i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  have hnorm_lt : ∀ i : Fin d, ‖A i‖ < M := fun i => by
    have hle : ‖A i‖ ≤ ∑ j : Fin d, ‖A j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (A j)) (Finset.mem_univ i)
    linarith
  -- Structure tracking a nested box `∏ [lo i, hi i]` and an orthogonal projection localized to it.
  let Good (lo hi : Fin d → ℝ) (Q : H →L[𝕜] H) : Prop :=
    (∀ i, lo i ≤ hi i) ∧
    IsOrthProj Q ∧ Q₀ * Q = Q ∧ (∀ i, Q * A i = A i * Q) ∧ Pred Q ∧
    ∀ (i : Fin d) (v : H),
      lo i * ‖Q v‖ ^ 2 ≤ RCLike.re ⟪A i (Q v), Q v⟫_𝕜 ∧
      RCLike.re ⟪A i (Q v), Q v⟫_𝕜 ≤ hi i * ‖Q v‖ ^ 2
  have hGood0 : Good (fun _ => -M) (fun _ => M) Q₀ := by
    refine ⟨fun _ => by linarith, hQ₀, hQ₀.1, hQ₀_comm, hPred₀, fun i v => ?_⟩
    have h1 : |RCLike.re ⟪A i (Q₀ v), Q₀ v⟫_𝕜| ≤ ‖A i‖ * ‖Q₀ v‖ ^ 2 := by
      calc |RCLike.re ⟪A i (Q₀ v), Q₀ v⟫_𝕜| ≤ ‖⟪A i (Q₀ v), Q₀ v⟫_𝕜‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖A i (Q₀ v)‖ * ‖Q₀ v‖ := norm_inner_le_norm _ _
        _ ≤ (‖A i‖ * ‖Q₀ v‖) * ‖Q₀ v‖ :=
            mul_le_mul_of_nonneg_right ((A i).le_opNorm _) (norm_nonneg _)
        _ = ‖A i‖ * ‖Q₀ v‖ ^ 2 := by ring
    have hle := hnorm_lt i
    constructor <;> nlinarith [(abs_le.1 h1).1, (abs_le.1 h1).2, sq_nonneg ‖Q₀ v‖]
  -- One coordinate bisection step.
  have hstep_coord : ∀ (lo hi : Fin d → ℝ) (Q : H →L[𝕜] H) (i₀ : Fin d),
      Good lo hi Q →
      ∃ lo' hi' : Fin d → ℝ, ∃ Q' : H →L[𝕜] H,
        Good lo' hi' Q' ∧
        (∀ j, lo j ≤ lo' j ∧ hi' j ≤ hi j) ∧
        (∀ j ≠ i₀, lo' j = lo j ∧ hi' j = hi j) ∧
        hi' i₀ - lo' i₀ = (hi i₀ - lo i₀) / 2 := by
    intro lo hi Q i₀ ⟨hle_box, hQ, hQ0Q, hQcomm, hPredQ, hloc⟩
    let m : ℝ := (lo i₀ + hi i₀) / 2
    obtain ⟨P, hP_id, hP_adj, hP_comm, hP_le, hP_ge⟩ := hSpec 𝕜 H (A i₀) (hA_adj i₀) m
    have hP : IsOrthProj P := ⟨hP_id, hP_adj⟩
    have hQP : Q * P = P * Q := hP_comm Q (hQcomm i₀)
    have hPA : ∀ j, P * A j = A j * P := fun j => (hP_comm (A j) (hA_comm j i₀)).symm
    rcases hPred_subadd Q P hQ hP hQP hPredQ with hL | hR
    · -- Left half `[lo i₀, m]`, projection `Q * P`.
      refine ⟨lo, Function.update hi i₀ m, Q * P, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun j => ?_, isOrthProj_mul_of_commute hQ hP hQP, ?_, ?_, hL, ?_⟩
        · by_cases hji : j = i₀
          · subst hji; simp only [Function.update_self]; dsimp only [m]; linarith [hle_box j]
          · simp only [Function.update_of_ne hji]; exact hle_box j
        · calc Q₀ * (Q * P) = (Q₀ * Q) * P := by simp only [mul_assoc]
            _ = Q * P := by rw [hQ0Q]
        · intro j
          calc (Q * P) * A j = Q * (P * A j) := by simp only [mul_assoc]
            _ = Q * (A j * P) := by rw [hPA j]
            _ = (Q * A j) * P := by simp only [mul_assoc]
            _ = (A j * Q) * P := by rw [hQcomm j]
            _ = A j * (Q * P) := by simp only [mul_assoc]
        · intro j v
          have hQv : Q ((Q * P) v) = (Q * P) v := by
            have : Q * (Q * P) = Q * P := by rw [← mul_assoc, hQ.1]
            exact DFunLike.congr_fun this v
          have hPv : P ((Q * P) v) = (Q * P) v := by
            have : P * (Q * P) = Q * P := by
              calc P * (Q * P) = (P * Q) * P := by simp only [mul_assoc]
                _ = (Q * P) * P := by rw [← hQP]
                _ = Q * (P * P) := by simp only [mul_assoc]
                _ = Q * P := by rw [hP.1]
            exact DFunLike.congr_fun this v
          have hj := hloc j ((Q * P) v)
          rw [hQv] at hj
          by_cases hji : j = i₀
          · subst hji
            refine ⟨hj.1, ?_⟩
            simp only [Function.update_self]
            have h := hP_le ((Q * P) v); rwa [hPv] at h
          · simp only [Function.update_of_ne hji]
            exact hj
      · intro j
        by_cases hji : j = i₀
        · subst hji; simp only [Function.update_self, le_refl, true_and]; dsimp only [m]; linarith [hle_box j]
        · simp [Function.update_of_ne hji]
      · intro j hji; simp [Function.update_of_ne hji]
      · simp [m]; ring
    · -- Right half `[m, hi i₀]`, projection `Q * (1 - P)`.
      let P' : H →L[𝕜] H := (1 : H →L[𝕜] H) - P
      have hP' : IsOrthProj P' := isOrthProj_one_sub hP
      have hQP' : Q * P' = P' * Q := by simp [P', mul_sub, sub_mul, hQP]
      have hP'A : ∀ j, P' * A j = A j * P' := fun j => by simp [P', mul_sub, sub_mul, hPA j]
      refine ⟨Function.update lo i₀ m, hi, Q * P', ?_, ?_, ?_, ?_⟩
      · refine ⟨fun j => ?_, isOrthProj_mul_of_commute hQ hP' hQP', ?_, ?_, hR, ?_⟩
        · by_cases hji : j = i₀
          · subst hji; simp only [Function.update_self]; dsimp only [m]; linarith [hle_box j]
          · simp only [Function.update_of_ne hji]; exact hle_box j
        · calc Q₀ * (Q * P') = (Q₀ * Q) * P' := by simp only [mul_assoc]
            _ = Q * P' := by rw [hQ0Q]
        · intro j
          calc (Q * P') * A j = Q * (P' * A j) := by simp only [mul_assoc]
            _ = Q * (A j * P') := by rw [hP'A j]
            _ = (Q * A j) * P' := by simp only [mul_assoc]
            _ = (A j * Q) * P' := by rw [hQcomm j]
            _ = A j * (Q * P') := by simp only [mul_assoc]
        · intro j v
          have hQv : Q ((Q * P') v) = (Q * P') v := by
            have : Q * (Q * P') = Q * P' := by rw [← mul_assoc, hQ.1]
            exact DFunLike.congr_fun this v
          have hP'v : P' ((Q * P') v) = (Q * P') v := by
            have : P' * (Q * P') = Q * P' := by
              calc P' * (Q * P') = (P' * Q) * P' := by simp only [mul_assoc]
                _ = (Q * P') * P' := by rw [← hQP']
                _ = Q * (P' * P') := by simp only [mul_assoc]
                _ = Q * P' := by rw [hP'.1]
            exact DFunLike.congr_fun this v
          have hj := hloc j ((Q * P') v)
          rw [hQv] at hj
          by_cases hji : j = i₀
          · subst hji
            refine ⟨?_, hj.2⟩
            simp only [Function.update_self]
            have h := hP_ge ((Q * P') v)
            change m * ‖P' ((Q * P') v)‖ ^ 2 ≤ RCLike.re ⟪A j (P' ((Q * P') v)), P' ((Q * P') v)⟫_𝕜 at h
            rwa [hP'v] at h
          · simp only [Function.update_of_ne hji]
            exact hj
      · intro j
        by_cases hji : j = i₀
        · subst hji; simp only [Function.update_self, le_refl, and_true]; dsimp only [m]; linarith [hle_box j]
        · simp [Function.update_of_ne hji]
      · intro j hji; simp [Function.update_of_ne hji]
      · simp [m]; ring
  -- Halve all `d` coordinates in one full round (by induction on `k ≤ d`).
  have hstep_all : ∀ (lo hi : Fin d → ℝ) (Q : H →L[𝕜] H),
      Good lo hi Q →
      ∃ lo' hi' : Fin d → ℝ, ∃ Q' : H →L[𝕜] H,
        Good lo' hi' Q' ∧
        (∀ j, lo j ≤ lo' j ∧ hi' j ≤ hi j) ∧
        (∀ j, hi' j - lo' j = (hi j - lo j) / 2) := by
    intro lo hi Q hG
    suffices haux : ∀ k : ℕ, k ≤ d →
        ∃ lo' hi' : Fin d → ℝ, ∃ Q' : H →L[𝕜] H,
          Good lo' hi' Q' ∧
          (∀ j, lo j ≤ lo' j ∧ hi' j ≤ hi j) ∧
          (∀ j : Fin d, j.1 < k → hi' j - lo' j = (hi j - lo j) / 2) ∧
          (∀ j : Fin d, k ≤ j.1 → lo' j = lo j ∧ hi' j = hi j) by
      obtain ⟨lo', hi', Q', hG', hnest, hhalf, _⟩ := haux d le_rfl
      exact ⟨lo', hi', Q', hG', hnest, fun j => hhalf j j.2⟩
    intro k hk
    induction k with
    | zero =>
      exact ⟨lo, hi, Q, hG, fun _ => ⟨le_rfl, le_rfl⟩, fun j hj => absurd hj (Nat.not_lt_zero _),
        fun _ _ => ⟨rfl, rfl⟩⟩
    | succ k ih =>
      obtain ⟨lo1, hi1, Q1, hG1, hnest1, hhalf1, hfix1⟩ := ih (Nat.le_of_succ_le hk)
      let i₀ : Fin d := ⟨k, hk⟩
      obtain ⟨lo2, hi2, Q2, hG2, hnest2, hother2, hhalf_i0⟩ := hstep_coord lo1 hi1 Q1 i₀ hG1
      refine ⟨lo2, hi2, Q2, hG2, fun j => ⟨(hnest1 j).1.trans (hnest2 j).1,
        (hnest2 j).2.trans (hnest1 j).2⟩, ?_, ?_⟩
      · intro j hj
        by_cases hjk : j.1 = k
        · have hjeq : j = i₀ := Fin.ext hjk
          rw [hjeq, hhalf_i0, (hfix1 i₀ le_rfl).1, (hfix1 i₀ le_rfl).2]
        · have hlt : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) hjk
          have hne : j ≠ i₀ := fun h => hjk (congrArg Fin.val h)
          rw [(hother2 j hne).1, (hother2 j hne).2, hhalf1 j hlt]
      · intro j hj
        have hne : j ≠ i₀ := fun h => by
          have : j.1 = k := congrArg Fin.val h
          omega
        rw [(hother2 j hne).1, (hother2 j hne).2]
        exact hfix1 j (Nat.le_of_succ_le hj)
  -- Iterate `hstep_all` over `ℕ` via `Nat.rec`.
  let State := { s : (Fin d → ℝ) × (Fin d → ℝ) × (H →L[𝕜] H) // Good s.1 s.2.1 s.2.2 }
  let stepState : State → State := fun s =>
    let ex := hstep_all s.1.1 s.1.2.1 s.1.2.2 s.2
    let lo' := Classical.choose ex
    let ex1 := Classical.choose_spec ex
    let hi' := Classical.choose ex1
    let ex2 := Classical.choose_spec ex1
    let Q' := Classical.choose ex2
    let hspec := Classical.choose_spec ex2
    ⟨(lo', hi', Q'), hspec.1⟩
  have hstep_prop : ∀ s : State,
      (∀ j, s.1.1 j ≤ (stepState s).1.1 j ∧ (stepState s).1.2.1 j ≤ s.1.2.1 j) ∧
      (∀ j, (stepState s).1.2.1 j - (stepState s).1.1 j = (s.1.2.1 j - s.1.1 j) / 2) := by
    intro s
    dsimp only [stepState]
    set ex := hstep_all s.1.1 s.1.2.1 s.1.2.2 s.2
    set ex1 := Classical.choose_spec ex
    set ex2 := Classical.choose_spec ex1
    exact ⟨(Classical.choose_spec ex2).2.1, (Classical.choose_spec ex2).2.2⟩
  let seq : ℕ → State := fun n => Nat.rec ⟨(fun _ => -M, fun _ => M, Q₀), hGood0⟩
    (fun _ s => stepState s) n
  let lo : ℕ → Fin d → ℝ := fun n => (seq n).1.1
  let hi : ℕ → Fin d → ℝ := fun n => (seq n).1.2.1
  let Qs : ℕ → H →L[𝕜] H := fun n => (seq n).1.2.2
  have hlo_mono : ∀ i, Monotone (fun n => lo n i) := fun i =>
    monotone_nat_of_le_succ fun n => ((hstep_prop (seq n)).1 i).1
  have hhi_anti : ∀ i, Antitone (fun n => hi n i) := fun i =>
    antitone_nat_of_succ_le fun n => ((hstep_prop (seq n)).1 i).2
  have hdiam : ∀ n i, hi n i - lo n i = (2 * M) / (2 : ℝ) ^ n := by
    intro n i
    induction n with
    | zero => simp [lo, hi, seq]; ring
    | succ n ih =>
      have h1 := (hstep_prop (seq n)).2 i
      change hi (n + 1) i - lo (n + 1) i = (hi n i - lo n i) / 2 at h1
      rw [h1, ih, pow_succ]; ring
  have hlo_le_M : ∀ n i, lo n i ≤ M := fun n i =>
    ((seq n).2.1 i).trans (hhi_anti i (Nat.zero_le n))
  let μ : Fin d → ℝ := fun i => ⨆ n : ℕ, lo n i
  have hμ_mem : ∀ n i, lo n i ≤ μ i ∧ μ i ≤ hi n i := by
    intro n i
    have hbdd : BddAbove (Set.range fun k => lo k i) := ⟨M, by rintro _ ⟨k, rfl⟩; exact hlo_le_M k i⟩
    refine ⟨le_ciSup hbdd n, ciSup_le fun k => ?_⟩
    rcases le_total k n with hkn | hnk
    · exact (hlo_mono i hkn).trans ((seq n).2.1 i)
    · exact ((seq k).2.1 i).trans (hhi_anti i hnk)
  refine ⟨μ, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0 : ℝ) < 2 * M))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hdiam_lt : (2 * M) / (2 : ℝ) ^ N < ε := by
    rw [one_div, inv_pow] at hN
    have h1 := mul_lt_mul_of_pos_left hN (by linarith : (0 : ℝ) < 2 * M)
    rw [mul_div_cancel₀ _ (by linarith : (2 * M) ≠ 0)] at h1
    simpa [div_eq_mul_inv] using h1
  obtain ⟨hle_box, hQ, hQ0Q, hQcomm, hPredQ, hloc⟩ := (seq N).2
  refine ⟨Qs N, hQ, hQ0Q, hQcomm, hPredQ, fun i v => ?_⟩
  have hmid := norm_sub_mid_orthProj_le (hA_adj i) hQ (hQcomm i) (hle_box i) (hloc i) v
  set c : ℝ := (lo N i + hi N i) / 2
  have hdist : |c - μ i| ≤ (hi N i - lo N i) / 2 := by
    rw [abs_le]
    have ⟨hlo_μ, hμ_hi⟩ := hμ_mem N i
    dsimp only [c]
    constructor <;> linarith
  have htri : (A i - ((μ i : 𝕜) • (1 : H →L[𝕜] H))) (Qs N v) =
      (A i - ((c : 𝕜) • (1 : H →L[𝕜] H))) (Qs N v) + (((c - μ i : ℝ) : 𝕜) • Qs N v) := by
    simp only [sub_apply, smul_apply,
      one_apply_eq_self, map_sub, sub_smul]
    abel
  rw [htri]
  calc ‖(A i - ((c : 𝕜) • (1 : H →L[𝕜] H))) (Qs N v) + (((c - μ i : ℝ) : 𝕜) • Qs N v)‖
      ≤ ‖(A i - ((c : 𝕜) • (1 : H →L[𝕜] H))) (Qs N v)‖ + ‖((c - μ i : ℝ) : 𝕜) • Qs N v‖ :=
        norm_add_le _ _
    _ ≤ ((hi N i - lo N i) / 2) * ‖Qs N v‖ + |c - μ i| * ‖Qs N v‖ := by
        gcongr
        rw [norm_smul, RCLike.norm_ofReal]
    _ ≤ ((hi N i - lo N i) / 2) * ‖Qs N v‖ + ((hi N i - lo N i) / 2) * ‖Qs N v‖ := by
        gcongr
    _ = (hi N i - lo N i) * ‖Qs N v‖ := by ring
    _ ≤ ε * ‖Qs N v‖ := by
        gcongr
        rw [hdiam N i]
        exact hdiam_lt.le

/-- **Joint approximate spectrum (existence form):** `d` commuting bounded self-adjoint operators
on a nontrivial Hilbert space admit a joint approximate eigenvalue `μ : Fin d → ℝ` with unit
approximate eigenvectors. -/
theorem exists_joint_approx_eigvec
    (hSpec : SpectralProjectionSelfAdjoint.{u}) [Nontrivial H]
    {d : ℕ} (A : Fin d → H →L[𝕜] H)
    (hA_adj : ∀ i, ContinuousLinearMap.adjoint (A i) = A i)
    (hA_comm : ∀ i j, A i * A j = A j * A i) :
    ∃ μ : Fin d → ℝ, ∀ ε > (0 : ℝ), ∃ u : H, ‖u‖ = 1 ∧
      ∀ i : Fin d, ‖(A i - ((μ i : 𝕜) • (1 : H →L[𝕜] H))) u‖ ≤ ε := by
  have hsub : ∀ Q P : H →L[𝕜] H, IsOrthProj Q → IsOrthProj P → Q * P = P * Q →
      Q ≠ 0 → Q * P ≠ 0 ∨ Q * ((1 : H →L[𝕜] H) - P) ≠ 0 := by
    intro Q P _ _ _ hQ0
    by_contra h
    push Not at h
    apply hQ0
    calc Q = Q * P + Q * ((1 : H →L[𝕜] H) - P) := by noncomm_ring
      _ = 0 := by rw [h.1, h.2, add_zero]
  have h1ne : (1 : H →L[𝕜] H) ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    exact hv (by simpa using DFunLike.congr_fun h0 v)
  obtain ⟨μ, hμ⟩ := exists_joint_approx_spectrum_of_subadditive hSpec A hA_adj hA_comm
    isOrthProj_one (fun i => by simp) (fun Q => Q ≠ 0) hsub h1ne
  refine ⟨μ, fun ε hε => ?_⟩
  obtain ⟨Q, hQ, _, _, hQ0, hloc⟩ := hμ ε hε
  have hex : ∃ v : H, Q v ≠ 0 := by
    by_contra h; push Not at h; exact hQ0 (by ext v; exact h v)
  obtain ⟨v, hv⟩ := hex
  let u : H := ((‖Q v‖⁻¹ : ℝ) : 𝕜) • Q v
  have hQu : Q u = u := by
    simp only [u, map_smul]
    congr 1
    exact DFunLike.congr_fun hQ.1 v
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hv)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  refine ⟨u, hu1, fun i => ?_⟩
  have h := hloc i u
  rw [hQu, hu1, mul_one] at h
  exact h

/-- **Essential joint approximate spectrum (infinite-dimensional form):** `d` commuting bounded
self-adjoint operators on an infinite-dimensional Hilbert space admit a joint essential
approximate eigenvalue `μ : Fin d → ℝ` whose spectral boxes all have infinite-dimensional range. -/
theorem exists_joint_ess_approx_eigvec
    (hSpec : SpectralProjectionSelfAdjoint.{u}) (hInf : ¬ Module.Finite 𝕜 H)
    {d : ℕ} (A : Fin d → H →L[𝕜] H)
    (hA_adj : ∀ i, ContinuousLinearMap.adjoint (A i) = A i)
    (hA_comm : ∀ i j, A i * A j = A j * A i) :
    ∃ μ : Fin d → ℝ, ∀ ε > (0 : ℝ),
      ∃ Q : H →L[𝕜] H,
        IsOrthProj Q ∧ (∀ i, Q * A i = A i * Q) ∧
        ¬ Module.Finite 𝕜 (LinearMap.range (Q : H →ₗ[𝕜] H)) ∧
        ∀ (i : Fin d) (v : H), ‖(A i - ((μ i : 𝕜) • (1 : H →L[𝕜] H))) (Q v)‖ ≤ ε * ‖Q v‖ := by
  have hsub : ∀ Q P : H →L[𝕜] H, IsOrthProj Q → IsOrthProj P → Q * P = P * Q →
      ¬ Module.Finite 𝕜 (LinearMap.range (Q : H →ₗ[𝕜] H)) →
      ¬ Module.Finite 𝕜 (LinearMap.range ((Q * P : H →L[𝕜] H) : H →ₗ[𝕜] H)) ∨
      ¬ Module.Finite 𝕜 (LinearMap.range ((Q * ((1 : H →L[𝕜] H) - P) : H →L[𝕜] H) : H →ₗ[𝕜] H)) := by
    intro Q P _ _ _ hQinf
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    apply hQinf
    have hle : LinearMap.range (Q : H →ₗ[𝕜] H) ≤
        LinearMap.range ((Q * P : H →L[𝕜] H) : H →ₗ[𝕜] H) ⊔
        LinearMap.range ((Q * ((1 : H →L[𝕜] H) - P) : H →L[𝕜] H) : H →ₗ[𝕜] H) := by
      rintro _ ⟨v, rfl⟩
      have hdecomp : Q v = (Q * P) v + (Q * ((1 : H →L[𝕜] H) - P)) v := by
        have : Q = Q * P + Q * ((1 : H →L[𝕜] H) - P) := by noncomm_ring
        exact DFunLike.congr_fun this v
      change Q v ∈ _
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
    have : Module.Finite 𝕜 (LinearMap.range ((Q * P : H →L[𝕜] H) : H →ₗ[𝕜] H)) := h1
    have : Module.Finite 𝕜 (LinearMap.range ((Q * ((1 : H →L[𝕜] H) - P) : H →L[𝕜] H) : H →ₗ[𝕜] H)) := h2
    let addMap :
        (LinearMap.range ((Q * P : H →L[𝕜] H) : H →ₗ[𝕜] H) ×
          LinearMap.range ((Q * ((1 : H →L[𝕜] H) - P) : H →L[𝕜] H) : H →ₗ[𝕜] H)) →ₗ[𝕜]
        ↥(LinearMap.range ((Q * P : H →L[𝕜] H) : H →ₗ[𝕜] H) ⊔
          LinearMap.range ((Q * ((1 : H →L[𝕜] H) - P) : H →L[𝕜] H) : H →ₗ[𝕜] H)) :=
      { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
        map_add' := fun a b => Subtype.ext (by
          change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) = (a.1.1 + a.2.1) + (b.1.1 + b.2.1); abel)
        map_smul' := fun c a => Subtype.ext (by
          change c • a.1.1 + c • a.2.1 = c • (a.1.1 + a.2.1); rw [smul_add]) }
    have hsurj_add : Function.Surjective addMap := by
      rintro ⟨x, hx⟩
      rw [Submodule.mem_sup] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
    have : Module.Finite 𝕜
        (↥(LinearMap.range ((Q * P : H →L[𝕜] H) : H →ₗ[𝕜] H) ⊔
          LinearMap.range ((Q * ((1 : H →L[𝕜] H) - P) : H →L[𝕜] H) : H →ₗ[𝕜] H))) :=
      Module.Finite.of_surjective addMap hsurj_add
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have h1inf : ¬ Module.Finite 𝕜 (LinearMap.range ((1 : H →L[𝕜] H) : H →ₗ[𝕜] H)) := by
    intro hfin
    apply hInf
    have hsurj : Function.Surjective (LinearMap.range ((1 : H →L[𝕜] H) : H →ₗ[𝕜] H)).subtype := by
      intro v; exact ⟨⟨v, ⟨v, rfl⟩⟩, rfl⟩
    exact Module.Finite.of_surjective _ hsurj
  obtain ⟨μ, hμ⟩ := exists_joint_approx_spectrum_of_subadditive hSpec A hA_adj hA_comm
    isOrthProj_one (fun i => by simp)
    (fun Q => ¬ Module.Finite 𝕜 (LinearMap.range (Q : H →ₗ[𝕜] H))) hsub h1inf
  refine ⟨μ, fun ε hε => ?_⟩
  obtain ⟨Q, hQ, _, hQcomm, hQinf, hloc⟩ := hμ ε hε
  exact ⟨Q, hQ, hQcomm, hQinf, hloc⟩

end SpectralCuts

end MicrotransitiveBanachSpacesAreHilbert.Problem15

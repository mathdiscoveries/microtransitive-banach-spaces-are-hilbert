/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import MicrotransitiveBanachSpacesAreHilbert.WOTCompact
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BB3FlowAndLadder
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BInvolutionIdeals

/-!
# Section B3(3)–(4): Universal `su(2)` Extraction and Conditional Pure-Spin-1/2 Splitting

Provides:
* `exists_spectralProjLt` uses the spectral projection premise and a Vigier strong limit
  to construct the left cut for self-adjoint `H`. With the Arveson premise and `[H, Z] = Z`,
  `spectralProjLt_intertwine_of_bracket_eq` relates cuts one unit apart. The grading
  construction in `exists_orthoGrading_of_bracket_eq` also takes upper and lower cut bounds.
* `wot_mean_ergodic_projection` uses WOT-ultrafilter Cesàro averaging in the complexified
  algebra. Both real components stay in `k`, the resulting operator lies in
  `ker (ad_{H'} - 1)`, and multiplication by the specified `P` on either side gives the
  same result as for the original operator.
* `universal_su2_extraction` (**Theorem B3(3)**): assuming the Sinclair, Arveson and
  spectral projection results, strong induction on `m ≥ 1` extracts an
  exact nonzero `su(2)`-triple `(J₁, J₂, J₃)` in some member of a family closed under the
  prescribed ultrapower extensions of WOT-closed `k ⊆ so(H)`, assuming some initial `A, B` satisfy
  `‖[A, B]‖ > 2 ‖A‖ ‖B‖ / (m + 1)`. The exported bound is `‖J₃‖ ≤ m / 2`.
* In `BandFilterAndUniversalSU2.lean`, `su2_in_isotropy_of_ultra_wot_family` and
  `pure_spin_half_of_no_int_spin` (**Theorem B3(4)**):
  the first uses twelve auxiliary results to extract a triple in the isotropy of an iterated
  ultrapower under the stated family hypotheses. The second uses nine auxiliary results and
  the geometric and isotropy hypotheses of B3(4) for pure spin-`1/2`
  quaternionic splitting when no integer spin `j ≥ 1` occurs.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 2048

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology MeasureTheory
open scoped InnerProductSpace InnerProduct

universe u

attribute [local instance 2000] w2bBfEndNormedAddCommGroup w2bBfEndSeminormedAddCommGroup
  w2bBfEndNormedSpace w2bBfEndTopologicalSpace w2bBfEndAddCommMonoid w2bBfEndAddCommGroup
  w2bBfEndModule
attribute [local instance 2000] w2bBfSubEndNormedAddCommGroup w2bBfSubEndSeminormedAddCommGroup
  w2bBfSubEndNormedSpace w2bBfSubEndTopologicalSpace w2bBfSubEndAddCommMonoid
  w2bBfSubEndAddCommGroup w2bBfSubEndModule
attribute [local instance 2000] w2bBfEndCNormedAddCommGroup w2bBfEndCSeminormedAddCommGroup
  w2bBfEndCNormedSpace w2bBfEndCTopologicalSpace w2bBfEndCAddCommMonoid w2bBfEndCAddCommGroup
  w2bBfEndCModule
attribute [local instance 2000] w2bBfSubEndCNormedAddCommGroup w2bBfSubEndCSeminormedAddCommGroup
  w2bBfSubEndCNormedSpace w2bBfSubEndCTopologicalSpace w2bBfSubEndCAddCommMonoid
  w2bBfSubEndCAddCommGroup w2bBfSubEndCModule

private theorem w2bEndCIsTopologicalRing (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] : IsTopologicalRing (E →L[ℂ] E) :=
  NonUnitalSeminormedRing.toIsTopologicalRing

attribute [local instance 2000] w2bEndCIsTopologicalRing

private noncomputable def rebindIso {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) : H₁ ≃ₗᵢ[ℝ] H₂ := e

private theorem opBracketC_add_of_ortho {ℋ : Type u} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] {A B C D : ℋ →L[ℂ] ℋ}
    (hAD : A * D = 0) (hBC : B * C = 0) (hCB : C * B = 0) (hDA : D * A = 0) :
    opBracketC (A + B) (C + D) = opBracketC A C + opBracketC B D := by
  dsimp [opBracketC]
  simp only [add_mul, mul_add, hAD, hBC, hCB, hDA, add_zero, zero_add]
  abel

private theorem opBracketC_proj_mul {ℋ : Type u} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {P Z : ℋ →L[ℂ] ℋ}
    (hPid : P * P = P) (hPsa : P† = P) (hPZ : P * Z = Z * P) (hPZa : P * Z† = Z† * P) :
    opBracketC (P * Z) ((P * Z)†) = P * opBracketC Z (Z†) := by
  dsimp [opBracketC]; rw [adjoint_mul_eq, hPsa]
  conv_rhs => rw [mul_sub]
  have ha : P * Z * (Z† * P) = P * (Z * Z†) := by
    rw [mul_assoc P Z, ← hPZa, ← mul_assoc Z P, ← hPZ, mul_assoc P Z, ← mul_assoc P P, hPid]
  have hb : Z† * P * (P * Z) = P * (Z† * Z) := by
    rw [mul_assoc (Z†) P, ← mul_assoc P P, hPid, ← mul_assoc (Z†) P, ← hPZa, mul_assoc]
  rw [ha, hb]

private theorem norm_adjoint_mul_self_clm {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] (A : E →L[𝕜] E) :
    ‖A† * A‖ = ‖A‖ * ‖A‖ :=
  ContinuousLinearMap.norm_adjoint_comp_self A

private theorem norm_self_mul_adjoint_clm {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] (A : E →L[𝕜] E) :
    ‖A * A†‖ = ‖A‖ * ‖A‖ := by
  have h := ContinuousLinearMap.norm_adjoint_comp_self (A†)
  rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint.norm_map] at h
  exact h

private theorem inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x]; push_cast; rfl

private theorem hasDerivAt_exp_smul_zeroC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
  simpa [zero_smul, NormedSpace.exp_zero, mul_one] using
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (0 : ℝ)

private theorem hasDerivAt_exp_mul_clmC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (c : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (((r : ℂ) * c) • A))
      ((c • A) * NormedSpace.exp (((s : ℂ) * c) • A)) s := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (c • A) s
  have hEq : (fun r : ℝ => NormedSpace.exp (r • (c • A))) =
      fun r : ℝ => NormedSpace.exp (((r : ℂ) * c) • A) := by
    funext r; congr 1; rw [← Complex.coe_smul, smul_smul]
  rw [hEq] at h
  simpa [← Complex.coe_smul, smul_smul] using h

section LeftContinuousSpectralProj

variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Left-continuous spectral projection `E_H((-∞, a))` built as the Vigier SOT limit of the
monotone increasing family `E_H(≤ a - 1/(n+1))`. -/
theorem exists_spectralProjLt
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    {A : ℋ →L[ℂ] ℋ} (hA : A† = A) (a : ℝ) :
    ∃ P : ℋ →L[ℂ] ℋ,
      P * P = P ∧ P† = P ∧
      (∀ S : ℋ →L[ℂ] ℋ, S * A = A * S → S * P = P * S) ∧
      (∀ v : ℋ, RCLike.re ⟪A (P v), P v⟫_ℂ ≤ a * ‖P v‖ ^ 2) ∧
      (∀ v : ℋ, a * ‖(1 - P) v‖ ^ 2 ≤ RCLike.re ⟪A ((1 - P) v), (1 - P) v⟫_ℂ) ∧
      (∀ (c : ℝ) (Q : ℋ →L[ℂ] ℋ), c < a →
        Q * Q = Q → Q† = Q → (∀ S, S * A = A * S → S * Q = Q * S) →
        (∀ u, RCLike.re ⟪A (Q u), Q u⟫_ℂ ≤ c * ‖Q u‖ ^ 2) →
        (∀ u, c * ‖(1 - Q) u‖ ^ 2 ≤ RCLike.re ⟪A ((1 - Q) u), (1 - Q) u⟫_ℂ) →
        Q = P * Q) ∧
      (∀ v : ℋ, (∀ (c : ℝ) (Q : ℋ →L[ℂ] ℋ), c < a →
        Q * Q = Q → Q† = Q → (∀ S, S * A = A * S → S * Q = Q * S) →
        (∀ u, RCLike.re ⟪A (Q u), Q u⟫_ℂ ≤ c * ‖Q u‖ ^ 2) →
        (∀ u, c * ‖(1 - Q) u‖ ^ 2 ≤ RCLike.re ⟪A ((1 - Q) u), (1 - Q) u⟫_ℂ) →
        Q v = 0) → P v = 0) := by
  choose Pn hPn_id hPn_sa hPn_comm hPn_le hPn_ge using fun n : ℕ =>
    hSpecProj ℂ ℋ A hA (a - 1 / ((n : ℝ) + 1))
  have hPn_mono_proj : ∀ n : ℕ, Pn n = Pn (n + 1) * Pn n := fun n => by
    have hlt : a - 1 / ((n : ℝ) + 1) < a - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      have h1 : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) < 1 / ((n : ℝ) + 1) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        push_cast; linarith
      linarith
    exact (spectralProj_mul_eq_of_lt hlt ⟨hPn_id n, hPn_sa n⟩ ⟨hPn_id (n + 1), hPn_sa (n + 1)⟩
      (hPn_comm (n + 1) (Pn n) (hPn_comm n A rfl).symm) (hPn_le n) (hPn_ge (n + 1))).symm
  have hPn_quad_mono : ∀ n : ℕ, ∀ v : ℋ, RCLike.re ⟪Pn n v, v⟫_ℂ ≤ RCLike.re ⟪Pn (n + 1) v, v⟫_ℂ := by
    intro n v
    have h1 : RCLike.re ⟪Pn n v, v⟫_ℂ = ‖Pn n v‖ ^ 2 := by
      have hid := DFunLike.congr_fun (hPn_id n) v
      change Pn n (Pn n v) = Pn n v at hid
      conv_lhs => rw [← hid]
      rw [← ContinuousLinearMap.adjoint_inner_right, hPn_sa n, inner_self_eq_norm_sq (𝕜 := ℂ)]
    have h2 : RCLike.re ⟪Pn (n + 1) v, v⟫_ℂ = ‖Pn (n + 1) v‖ ^ 2 := by
      have hid := DFunLike.congr_fun (hPn_id (n + 1)) v
      change Pn (n + 1) (Pn (n + 1) v) = Pn (n + 1) v at hid
      conv_lhs => rw [← hid]
      rw [← ContinuousLinearMap.adjoint_inner_right, hPn_sa (n + 1), inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [h1, h2]
    have hproj : Pn n v = Pn (n + 1) (Pn n v) := DFunLike.congr_fun (hPn_mono_proj n) v
    have hcomm : Pn (n + 1) * Pn n = Pn n * Pn (n + 1) := by
      have h := congrArg ContinuousLinearMap.adjoint (hPn_mono_proj n)
      rw [adjoint_mul_eq, hPn_sa n, hPn_sa (n + 1)] at h
      exact (hPn_mono_proj n).symm.trans h
    have hnorm_le : ‖Pn n (Pn (n + 1) v)‖ ≤ ‖Pn (n + 1) v‖ := by
      have hid := hPn_id n; have hsa := hPn_sa n
      have horth : ⟪Pn n (Pn (n + 1) v), (1 - Pn n) (Pn (n + 1) v)⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hsa]
        change ⟪Pn (n + 1) v, (Pn n * (1 - Pn n)) (Pn (n + 1) v)⟫_ℂ = 0
        rw [mul_sub, mul_one, hid, sub_self, zero_apply, inner_zero_right]
      have hsum : Pn (n + 1) v = Pn n (Pn (n + 1) v) + (1 - Pn n) (Pn (n + 1) v) := by
        change _ = Pn n (Pn (n + 1) v) + (Pn (n + 1) v - Pn n (Pn (n + 1) v)); abel
      have hpyth : ‖Pn (n + 1) v‖ ^ 2 = ‖Pn n (Pn (n + 1) v)‖ ^ 2 + ‖(1 - Pn n) (Pn (n + 1) v)‖ ^ 2 := by
        conv_lhs => rw [hsum]
        rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
      have hsq : ‖Pn n (Pn (n + 1) v)‖ ^ 2 ≤ ‖Pn (n + 1) v‖ ^ 2 := by nlinarith [sq_nonneg ‖(1 - Pn n) (Pn (n + 1) v)‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    have hEq : Pn n v = Pn n (Pn (n + 1) v) := by
      rw [hproj]; exact DFunLike.congr_fun hcomm v
    rw [hEq]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hPn_nonneg : ∀ n : ℕ, ∀ v : ℋ, 0 ≤ RCLike.re ⟪Pn n v, v⟫_ℂ := fun n v => by
    have hid := DFunLike.congr_fun (hPn_id n) v
    change Pn n (Pn n v) = Pn n v at hid
    conv_rhs => rw [← hid]
    rw [← ContinuousLinearMap.adjoint_inner_right, hPn_sa n, inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact sq_nonneg _
  have hPn_bdd : ∀ n : ℕ, ∀ v : ℋ, RCLike.re ⟪Pn n v, v⟫_ℂ ≤ 1 * ‖v‖ ^ 2 := fun n v => by
    have h1 : RCLike.re ⟪Pn n v, v⟫_ℂ = ‖Pn n v‖ ^ 2 := by
      have hid := DFunLike.congr_fun (hPn_id n) v
      change Pn n (Pn n v) = Pn n v at hid
      conv_lhs => rw [← hid]
      rw [← ContinuousLinearMap.adjoint_inner_right, hPn_sa n, inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [h1, one_mul]
    have horth : ⟪Pn n v, (1 - Pn n) v⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hPn_sa n]
      change ⟪v, (Pn n * (1 - Pn n)) v⟫_ℂ = 0
      rw [mul_sub, mul_one, hPn_id n, sub_self, zero_apply, inner_zero_right]
    have hsum : v = Pn n v + (1 - Pn n) v := by change v = Pn n v + (v - Pn n v); abel
    have hpyth : ‖v‖ ^ 2 = ‖Pn n v‖ ^ 2 + ‖(1 - Pn n) v‖ ^ 2 := by
      conv_lhs => rw [hsum]
      rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
    nlinarith [sq_nonneg ‖(1 - Pn n) v‖]
  obtain ⟨P, hP_sa, -, hP_sot⟩ :=
    exists_sot_limit_monotone_selfAdjoint hPn_sa hPn_nonneg hPn_quad_mono zero_le_one hPn_bdd
  have hP_id : P * P = P := by
    ext v
    have h1 : Tendsto (fun n => Pn n (Pn n v)) atTop (𝓝 (P (P v))) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      have hlim1 := Metric.tendsto_nhds.1 (hP_sot (P v)) (ε / 2) (by positivity)
      have hlim2 := Metric.tendsto_nhds.1 (hP_sot v) (ε / 2) (by positivity)
      filter_upwards [hlim1, hlim2] with n hn1 hn2
      rw [dist_eq_norm] at hn1 hn2 ⊢
      have hnorm_Pn : ‖Pn n‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
        rw [one_mul]
        have hsq := hPn_bdd n u
        have h1' : RCLike.re ⟪Pn n u, u⟫_ℂ = ‖Pn n u‖ ^ 2 := by
          have hid := DFunLike.congr_fun (hPn_id n) u; change Pn n (Pn n u) = Pn n u at hid
          conv_lhs => rw [← hid]
          rw [← ContinuousLinearMap.adjoint_inner_right, hPn_sa n, inner_self_eq_norm_sq (𝕜 := ℂ)]
        rw [h1', one_mul] at hsq
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
      have hsplit : Pn n (Pn n v) - P (P v) = Pn n (Pn n v - P v) + (Pn n (P v) - P (P v)) := by
        rw [map_sub]; abel
      rw [hsplit]
      calc ‖Pn n (Pn n v - P v) + (Pn n (P v) - P (P v))‖
          ≤ ‖Pn n (Pn n v - P v)‖ + ‖Pn n (P v) - P (P v)‖ := norm_add_le _ _
        _ ≤ ‖Pn n‖ * ‖Pn n v - P v‖ + ‖Pn n (P v) - P (P v)‖ :=
            add_le_add ((Pn n).le_opNorm _) le_rfl
        _ ≤ 1 * ‖Pn n v - P v‖ + ‖Pn n (P v) - P (P v)‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hnorm_Pn (norm_nonneg _)) le_rfl
        _ < ε := by linarith
    have h2 : (fun n => Pn n (Pn n v)) = fun n => Pn n v :=
      funext fun n => DFunLike.congr_fun (hPn_id n) v
    rw [h2] at h1
    exact tendsto_nhds_unique (hP_sot v) h1 |>.symm
  have hP_comm : ∀ S : ℋ →L[ℂ] ℋ, S * A = A * S → S * P = P * S := fun S hSA => by
    ext v
    have h1 : Tendsto (fun n => S (Pn n v)) atTop (𝓝 (S (P v))) :=
      (S.continuous.tendsto (P v)).comp (hP_sot v)
    have h2 : Tendsto (fun n => Pn n (S v)) atTop (𝓝 (P (S v))) := hP_sot (S v)
    have hEq : (fun n => S (Pn n v)) = fun n => Pn n (S v) :=
      funext fun n => DFunLike.congr_fun (hPn_comm n S hSA) v
    rw [hEq] at h1
    exact tendsto_nhds_unique h1 h2
  have hP_le : ∀ v : ℋ, RCLike.re ⟪A (P v), P v⟫_ℂ ≤ a * ‖P v‖ ^ 2 := fun v => by
    have hlhs : Tendsto (fun n => RCLike.re ⟪A (Pn n v), Pn n v⟫_ℂ) atTop
        (𝓝 (RCLike.re ⟪A (P v), P v⟫_ℂ)) :=
      (Complex.continuous_re.tendsto _).comp
        (((A.continuous.tendsto (P v)).comp (hP_sot v)).inner (hP_sot v))
    have hrhs : Tendsto (fun n : ℕ => (a - 1 / ((n : ℝ) + 1)) * ‖Pn n v‖ ^ 2) atTop
        (𝓝 (a * ‖P v‖ ^ 2)) := by
      have ha_lim : Tendsto (fun n : ℕ => a - 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
        simpa using (tendsto_const_nhds (x := a)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact ha_lim.mul ((hP_sot v).norm.pow 2)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n => hPn_le n v)
  have hP_ge : ∀ v : ℋ, a * ‖(1 - P) v‖ ^ 2 ≤ RCLike.re ⟪A ((1 - P) v), (1 - P) v⟫_ℂ := fun v => by
    have h1sot : Tendsto (fun n => (1 - Pn n) v) atTop (𝓝 ((1 - P) v)) := by
      change Tendsto (fun n => v - Pn n v) atTop (𝓝 (v - P v))
      exact tendsto_const_nhds.sub (hP_sot v)
    have hlhs : Tendsto (fun n : ℕ => (a - 1 / ((n : ℝ) + 1)) * ‖(1 - Pn n) v‖ ^ 2) atTop
        (𝓝 (a * ‖(1 - P) v‖ ^ 2)) := by
      have ha_lim : Tendsto (fun n : ℕ => a - 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
        simpa using (tendsto_const_nhds (x := a)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact ha_lim.mul (h1sot.norm.pow 2)
    have hrhs : Tendsto (fun n => RCLike.re ⟪A ((1 - Pn n) v), (1 - Pn n) v⟫_ℂ) atTop
        (𝓝 (RCLike.re ⟪A ((1 - P) v), (1 - P) v⟫_ℂ)) :=
      (Complex.continuous_re.tendsto _).comp
        (((A.continuous.tendsto ((1 - P) v)).comp h1sot).inner h1sot)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n => hPn_ge n v)
  refine ⟨P, hP_id, hP_sa, hP_comm, hP_le, hP_ge, ?_, ?_⟩
  · intro c Q hc hQ_id hQ_sa hQ_comm hQ_le hQ_ge
    ext v
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
    have hlt : c < a - 1 / ((N : ℝ) + 1) := by linarith
    have hQPn : ∀ n ≥ N, Q = Pn n * Q := fun n hn => by
      have hlt_n : c < a - 1 / ((n : ℝ) + 1) := by
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        linarith
      exact (spectralProj_mul_eq_of_lt hlt_n ⟨hQ_id, hQ_sa⟩ ⟨hPn_id n, hPn_sa n⟩
        (hPn_comm n Q (hQ_comm A rfl).symm) hQ_le (hPn_ge n)).symm
    have hlim : Tendsto (fun n => Pn n (Q v)) atTop (𝓝 (P (Q v))) := hP_sot (Q v)
    have hev : ∀ᶠ n in atTop, Pn n (Q v) = Q v :=
      Filter.eventually_ge_atTop N |>.mono fun n hn => (DFunLike.congr_fun (hQPn n hn) v).symm
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)) hlim
  · intro v hv
    have h0 : ∀ n, Pn n v = 0 := fun n =>
      hv (a - 1 / ((n : ℝ) + 1)) (Pn n) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
        (hPn_id n) (hPn_sa n) (hPn_comm n) (hPn_le n) (hPn_ge n)
    have hlim := hP_sot v
    simp_rw [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Exact intertwiner for `[H, Z] = Z`: `E_H((-∞, a)) * Z = Z * E_H((-∞, a - 1))`! -/
theorem spectralProjLt_intertwine_of_bracket_eq
    (hArv : ArvesonSpectralSubspaceAdditivity.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    {H Z : ℋ →L[ℂ] ℋ} (hH : H† = H) (hHZ : opBracketC H Z = Z)
    {a : ℝ} {Pa Pa1 : ℋ →L[ℂ] ℋ}
    (hPa_id : Pa * Pa = Pa) (hPa_sa : Pa† = Pa)
    (hPa_comm : ∀ S, S * H = H * S → S * Pa = Pa * S)
    (hPa_le : ∀ v, RCLike.re ⟪H (Pa v), Pa v⟫_ℂ ≤ a * ‖Pa v‖ ^ 2)
    (hPa_ge : ∀ v, a * ‖(1 - Pa) v‖ ^ 2 ≤ RCLike.re ⟪H ((1 - Pa) v), (1 - Pa) v⟫_ℂ)
    (hPa_zero : ∀ v, (∀ (c : ℝ) (Q : ℋ →L[ℂ] ℋ), c < a →
      Q * Q = Q → Q† = Q → (∀ S, S * H = H * S → S * Q = Q * S) →
      (∀ u, RCLike.re ⟪H (Q u), Q u⟫_ℂ ≤ c * ‖Q u‖ ^ 2) →
      (∀ u, c * ‖(1 - Q) u‖ ^ 2 ≤ RCLike.re ⟪H ((1 - Q) u), (1 - Q) u⟫_ℂ) → Q v = 0) → Pa v = 0)
    (hPa1_id : Pa1 * Pa1 = Pa1) (hPa1_sa : Pa1† = Pa1)
    (hPa1_comm : ∀ S, S * H = H * S → S * Pa1 = Pa1 * S)
    (hPa1_le : ∀ v, RCLike.re ⟪H (Pa1 v), Pa1 v⟫_ℂ ≤ (a - 1) * ‖Pa1 v‖ ^ 2)
    (hPa1_ge : ∀ v, (a - 1) * ‖(1 - Pa1) v‖ ^ 2 ≤ RCLike.re ⟪H ((1 - Pa1) v), (1 - Pa1) v⟫_ℂ)
    (hPa1_zero : ∀ v, (∀ (c : ℝ) (Q : ℋ →L[ℂ] ℋ), c < a - 1 →
      Q * Q = Q → Q† = Q → (∀ S, S * H = H * S → S * Q = Q * S) →
      (∀ u, RCLike.re ⟪H (Q u), Q u⟫_ℂ ≤ c * ‖Q u‖ ^ 2) →
      (∀ u, c * ‖(1 - Q) u‖ ^ 2 ≤ RCLike.re ⟪H ((1 - Q) u), (1 - Q) u⟫_ℂ) → Q v = 0) → Pa1 v = 0) :
    Pa * Z = Z * Pa1 := by
  have _ := And.intro hSpecProj (And.intro hPa_le hPa1_le)
  -- First show `arvesonSpec H Z ⊆ {1}` (from `e^{i t H} Z e^{-i t H} = e^{i t} Z`).
  have hArvZ : arvesonSpec H Z ⊆ Set.Icc 1 1 := by
    have hflow : ∀ t : ℝ, NormedSpace.exp (((t : ℂ) * Complex.I) • H) * Z *
        NormedSpace.exp (((-t : ℂ) * Complex.I) • H) = Complex.exp (Complex.I * (t : ℂ)) • Z := by
      intro t
      let F : ℝ → ℋ →L[ℂ] ℋ := fun s =>
        Complex.exp (-Complex.I * (s : ℂ)) •
          (NormedSpace.exp (((s : ℂ) * Complex.I) • H) * Z *
            NormedSpace.exp (((-s : ℂ) * Complex.I) • H))
      have hF_d : ∀ s : ℝ, HasDerivAt F 0 s := fun s => by
        have hexp : ∀ (c : ℂ), HasDerivAt (fun r : ℝ => NormedSpace.exp (((r : ℂ) * c) • H))
            ((c • H) * NormedSpace.exp (((s : ℂ) * c) • H)) s := fun c =>
          hasDerivAt_exp_mul_clmC H c s
        have hd1 := hexp Complex.I
        have hd2 : HasDerivAt (fun r : ℝ => NormedSpace.exp (((-r : ℂ) * Complex.I) • H))
            ((-Complex.I • H) * NormedSpace.exp (((-s : ℂ) * Complex.I) • H)) s := by
          have h := hexp (-Complex.I)
          have hEq : (fun r : ℝ => NormedSpace.exp (((r : ℂ) * -Complex.I) • H)) =
              fun r : ℝ => NormedSpace.exp (((-r : ℂ) * Complex.I) • H) := by
            funext r; congr 2; ring
          rw [hEq] at h; convert h using 2; ring
        have hd_conj : HasDerivAt (fun r : ℝ => NormedSpace.exp (((r : ℂ) * Complex.I) • H) * Z *
              NormedSpace.exp (((-r : ℂ) * Complex.I) • H))
            (Complex.I • (NormedSpace.exp (((s : ℂ) * Complex.I) • H) * Z *
              NormedSpace.exp (((-s : ℂ) * Complex.I) • H))) s := by
          have hm := (hd1.mul_const Z).mul hd2
          have hc1 : H * NormedSpace.exp (((s : ℂ) * Complex.I) • H) =
              NormedSpace.exp (((s : ℂ) * Complex.I) • H) * H :=
            ((Commute.refl H).smul_right _).exp_right
          convert hm using 1
          set e₁ := NormedSpace.exp (((s : ℂ) * Complex.I) • H)
          set e₂ := NormedSpace.exp (((-s : ℂ) * Complex.I) • H)
          calc Complex.I • (e₁ * Z * e₂)
              = Complex.I • (e₁ * (H * Z - Z * H) * e₂) := by rw [← opBracketC, hHZ]
            _ = Complex.I • (e₁ * H * Z * e₂ - e₁ * Z * H * e₂) := by
                simp only [mul_sub, sub_mul, mul_assoc]
            _ = Complex.I • (H * e₁ * Z * e₂) - Complex.I • (e₁ * Z * H * e₂) := by
                rw [smul_sub, ← hc1]
            _ = (Complex.I • H) * e₁ * Z * e₂ + (e₁ * Z) * ((-Complex.I • H) * e₂) := by
                simp only [smul_mul_assoc, mul_smul_comm, neg_smul, neg_mul, mul_neg, sub_eq_add_neg, mul_assoc]
        have hd_sc : HasDerivAt (fun r : ℝ => Complex.exp (-Complex.I * (r : ℂ)))
            ((-Complex.I) * Complex.exp (-Complex.I * (s : ℂ))) s := by
          have hlin : HasDerivAt (fun r : ℝ => -Complex.I * (r : ℂ)) (-Complex.I) s := by
            simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (-Complex.I)
          have hce := ((Complex.hasDerivAt_exp (-Complex.I * (s : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hlin
          simpa [Function.comp_def, smul_eq_mul] using hce
        have htot := hd_sc.smul hd_conj
        convert htot using 1
        simp only [smul_smul, neg_mul, neg_smul, mul_comm (Complex.exp _), add_neg_cancel]
      have hconst := is_const_of_deriv_eq_zero (fun s => (hF_d s).differentiableAt)
        (fun s => (hF_d s).deriv) t 0
      have hF0 : F 0 = Z := by simp [F]
      rw [hF0] at hconst
      have hmul := congrArg (fun W : ℋ →L[ℂ] ℋ => Complex.exp (Complex.I * (t : ℂ)) • W) hconst
      dsimp [F] at hmul
      rw [smul_smul, ← Complex.exp_add] at hmul
      have h0 : Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_smul] at hmul
      exact hmul
    intro ω hω
    by_contra hne
    have hω1 : ω ≠ 1 := fun h => hne ⟨h.ge, h.le⟩
    set ε : ℝ := |ω - 1| / 2
    have hε : 0 < ε := by dsimp [ε]; exact div_pos (abs_pos.2 (sub_ne_zero.2 hω1)) two_pos
    set f : ℝ → ℂ := shiftedTrap ω (ε / 2) ε
    have hf_int : Integrable f volume := integrable_shiftedTrap ω (by positivity) (by linarith)
    have hconv : bochnerAdConvC H f Z = fourierComplex f 1 • Z := by
      unfold bochnerAdConvC fourierComplex
      have hEq : (fun t : ℝ => f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • H) * Z *
          NormedSpace.exp (((-t : ℂ) * Complex.I) • H))) =
          fun t : ℝ => (Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (t : ℂ)) * f t) • Z := by
        ext t; rw [hflow t, smul_smul]; congr 1; push_cast; ring
      rw [hEq, integral_smul_const]
    have hf1 : fourierComplex f 1 = 0 :=
      fourierComplex_shiftedTrap_eq_zero ω (by positivity) (by linarith)
        (by rw [abs_sub_comm]; dsimp [ε]; linarith [abs_nonneg (ω - 1)])
    rw [hf1, zero_smul] at hconv
    have h0 := hω f hf_int hconv
    have hfω : fourierComplex f ω = 1 :=
      fourierComplex_shiftedTrap_eq_one ω (by positivity) (by linarith) (by simp; positivity)
    rw [hfω] at h0; exact one_ne_zero h0
  have hH_bnd : ∀ u : ℋ, (-‖H‖) * ‖u‖ ^ 2 ≤ RCLike.re ⟪H u, u⟫_ℂ ∧
      RCLike.re ⟪H u, u⟫_ℂ ≤ ‖H‖ * ‖u‖ ^ 2 := fun u => by
    have h : |RCLike.re ⟪H u, u⟫_ℂ| ≤ ‖H‖ * ‖u‖ ^ 2 := by
      calc |RCLike.re ⟪H u, u⟫_ℂ| ≤ ‖⟪H u, u⟫_ℂ‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖H u‖ * ‖u‖ := norm_inner_le_norm _ _
        _ ≤ (‖H‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (H.le_opNorm u) (norm_nonneg u)
        _ = ‖H‖ * ‖u‖ ^ 2 := by ring
    exact ⟨by linarith [(abs_le.1 h).1], (abs_le.1 h).2⟩
  -- Part 1: `Pa * Z * (1 - Pa1) = 0`.
  have h1 : Pa * Z * (1 - Pa1) = 0 := by
    ext v
    refine hPa_zero (Z ((1 - Pa1) v)) fun c Q hc hQ_id hQ_sa hQ_comm hQ_le _ => ?_
    have h1_id : (1 - Pa1) * (1 - Pa1) = 1 - Pa1 := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hPa1_id]; abel
    have h1_sa : (1 - Pa1)† = 1 - Pa1 := by rw [map_sub, adjoint_one_eq, hPa1_sa]
    have h1_comm : (1 - Pa1) * H = H * (1 - Pa1) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, hPa1_comm H rfl]
    have hzero := hArv ℋ H Z (1 - Pa1) Q (a - 1) ‖H‖ (-‖H‖) c 1 1
      hH h1_id h1_sa h1_comm hQ_id hQ_sa (hQ_comm H rfl).symm
      (fun u => ⟨hPa1_ge u, (hH_bnd ((1 - Pa1) u)).2⟩)
      (fun u => ⟨(hH_bnd (Q u)).1, hQ_le u⟩)
      hArvZ (Or.inr (by linarith))
    exact DFunLike.congr_fun hzero v
  -- Part 2: `(1 - Pa) * Z * Pa1 = 0` (take adjoint and use `Pa1 * Z† * (1 - Pa) = 0`!).
  have h2 : (1 - Pa) * Z * Pa1 = 0 := by
    have h2_adj : Pa1 * Z† * (1 - Pa) = 0 := by
      ext v
      have hArvZa : arvesonSpec H (Z†) ⊆ Set.Icc (-1) (-1) := by
        intro ω hω
        have hneg : -ω ∈ arvesonSpec H Z := by
          intro f hf h0
          have hconv0 : bochnerAdConvC H (fun t => star (f t)) (Z†) = 0 := by
            rw [← bochnerAdConvC_adjoint hH hf Z, h0, map_zero]
          have hfourier0 : fourierComplex (fun t => star (f t)) ω = 0 :=
            hω _ (Complex.conjCLE.toContinuousLinearMap.integrable_comp hf) hconv0
          have hconj : star (fourierComplex f (-ω)) = fourierComplex (fun t => star (f t)) ω := by
            unfold fourierComplex
            let conjR : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
            have hint : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (t : ℂ)) * f t) volume := by
              refine hf.norm.mono'
                ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
                (Eventually.of_forall fun t => ?_)
              rw [norm_mul, show Complex.I * ((-ω : ℝ) : ℂ) * (t : ℂ) = (((-ω) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, one_mul]
            change conjR (∫ t : ℝ, _) = _
            rw [← conjR.integral_comp_comm hint]
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            change starRingEnd ℂ (Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (t : ℂ)) * f t) = _
            rw [map_mul, ← Complex.exp_conj]; congr 2; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
          rw [← hconj] at hfourier0; exact star_eq_zero.1 hfourier0
        have hm := hArvZ hneg
        exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
      refine hPa1_zero ((Z†) ((1 - Pa) v)) fun c Q hc hQ_id hQ_sa hQ_comm hQ_le _ => ?_
      have h1_id : (1 - Pa) * (1 - Pa) = 1 - Pa := by
        rw [sub_mul, one_mul, mul_sub, mul_one, hPa_id]; abel
      have h1_sa : (1 - Pa)† = 1 - Pa := by rw [map_sub, adjoint_one_eq, hPa_sa]
      have h1_comm : (1 - Pa) * H = H * (1 - Pa) := by
        rw [sub_mul, mul_sub, one_mul, mul_one, hPa_comm H rfl]
      have hzero := hArv ℋ H (Z†) (1 - Pa) Q a ‖H‖ (-‖H‖) c (-1) (-1)
        hH h1_id h1_sa h1_comm hQ_id hQ_sa (hQ_comm H rfl).symm
        (fun u => ⟨hPa_ge u, (hH_bnd ((1 - Pa) u)).2⟩)
        (fun u => ⟨(hH_bnd (Q u)).1, hQ_le u⟩)
        hArvZa (Or.inr (by linarith))
      exact DFunLike.congr_fun hzero v
    have h := congrArg ContinuousLinearMap.adjoint h2_adj
    rw [adjoint_mul_eq, adjoint_mul_eq, map_sub, adjoint_one_eq, hPa_sa, hPa1_sa,
      ContinuousLinearMap.adjoint_adjoint, map_zero, ← mul_assoc] at h
    exact h
  have h1' : Pa * Z = Pa * Z * Pa1 := by
    rw [mul_sub, mul_one, sub_eq_zero] at h1; exact h1
  have h2' : Z * Pa1 = Pa * Z * Pa1 := by
    rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at h2; exact h2
  rw [h1', h2']

/-- **Exact `+1`-superdiagonal grading from `[H, Z] = Z`:**
Given self-adjoint `H` with `[H, Z] = Z` and a top cut `a₀` such that `E_H((-∞, a₀)) = 1` and
`E_H((-∞, a₀ - (r + 1))) = 0`, the `r + 1` projections `P_k := E_H((-∞, a₀ - k)) - E_H((-∞, a₀ - k - 1))`
form an `OrthoGrading ℋ r` for which `Z` is `+1`-superdiagonal! -/
theorem exists_orthoGrading_of_bracket_eq
    (hArv : ArvesonSpectralSubspaceAdditivity.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    {H Z : ℋ →L[ℂ] ℋ} (hH : H† = H) (hHZ : opBracketC H Z = Z)
    {r : ℕ} {a₀ : ℝ}
    (htop : ∀ v : ℋ, (∀ (c : ℝ) (Q : ℋ →L[ℂ] ℋ), c < a₀ →
      Q * Q = Q → Q† = Q → (∀ S, S * H = H * S → S * Q = Q * S) →
      (∀ u, RCLike.re ⟪H (Q u), Q u⟫_ℂ ≤ c * ‖Q u‖ ^ 2) →
      (∀ u, c * ‖(1 - Q) u‖ ^ 2 ≤ RCLike.re ⟪H ((1 - Q) u), (1 - Q) u⟫_ℂ) →
      Q v = 0) → v = 0)
    (hbot : ∀ v : ℋ, RCLike.re ⟪H v, v⟫_ℂ ≥ (a₀ - ((r + 1 : ℕ) : ℝ)) * ‖v‖ ^ 2) :
    ∃ G : OrthoGrading ℋ r, G.IsSuperdiag Z := by
  choose E hE_id hE_sa hE_comm hE_le hE_ge hE_mono hE_zero using fun k : ℕ =>
    exists_spectralProjLt hSpecProj hH (a₀ - (k : ℝ))
  have hE0 : E 0 = 1 := by
    ext v
    have h0 : (1 - E 0) v = 0 := by
      refine htop ((1 - E 0) v) fun c Q hc hQ_id hQ_sa hQ_comm hQ_le hQ_ge => ?_
      have hle := hE_mono 0 c Q (by simpa using hc) hQ_id hQ_sa hQ_comm hQ_le hQ_ge
      have hcomm : Q * E 0 = E 0 * Q := (hQ_comm (E 0) (hE_comm 0 H rfl).symm).symm
      have hzero : Q * (1 - E 0) = 0 := by
        rw [mul_sub, mul_one, hcomm, ← hle, sub_self]
      exact DFunLike.congr_fun hzero v
    change v - E 0 v = 0 at h0
    exact (sub_eq_zero.1 h0).symm
  have hEtop : E (r + 1) = 0 := by
    ext v
    refine hE_zero (r + 1) v fun c Q hc hQ_id hQ_sa hQ_comm hQ_le _ => ?_
    have h1 := hQ_le v
    have h2 := hbot (Q v)
    have hsq0 : ‖Q v‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg (Q v)])
  have hE_ord : ∀ j k : ℕ, k ≤ j → E j = E k * E j := fun j k hkj => by
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · exact (hE_id k).symm
    · ext v
      have h0 : (1 - E k) (E j v) = 0 := by
        -- Actually show `E j = E k * E j` via `hE_zero j`? Better: for every `c < a₀ - j`,
        -- `c < a₀ - k`, so `Q = E k * Q` => `(1 - E k) * Q = 0`!
        have hcomp : E j ((1 - E k) v) = 0 := by
          refine hE_zero j ((1 - E k) v) fun c Q hc hQ_id hQ_sa hQ_comm hQ_le hQ_ge => ?_
          have hck : c < a₀ - (k : ℝ) := by
            have : (k : ℝ) < (j : ℝ) := Nat.cast_lt.2 hlt; linarith
          have hle := hE_mono k c Q hck hQ_id hQ_sa hQ_comm hQ_le hQ_ge
          have hcomm : Q * E k = E k * Q := (hQ_comm (E k) (hE_comm k H rfl).symm).symm
          have hzero : Q * (1 - E k) = 0 := by rw [mul_sub, mul_one, hcomm, ← hle, sub_self]
          exact DFunLike.congr_fun hzero v
        have hcomm : E j * (1 - E k) = (1 - E k) * E j := by
          have hc := hE_comm j (1 - E k) (by rw [sub_mul, mul_sub, one_mul, mul_one, hE_comm k H rfl])
          exact hc.symm
        have hcomm' := DFunLike.congr_fun hcomm v
        change E j ((1 - E k) v) = (1 - E k) (E j v) at hcomm'
        rw [← hcomm']; exact hcomp
      change E j v - E k (E j v) = 0 at h0
      exact sub_eq_zero.1 h0
  have hE_comm_pair : ∀ j k : ℕ, E j * E k = E k * E j := fun j k =>
    hE_comm k (E j) (hE_comm j H rfl).symm
  let P : Fin (r + 1) → (ℋ →L[ℂ] ℋ) := fun i => E i.1 - E (i.1 + 1)
  have hP_id : ∀ i, P i * P i = P i := fun i => by
    dsimp [P]
    have hord := hE_ord (i.1 + 1) i.1 (Nat.le_succ _)
    have hcomm := hE_comm_pair i.1 (i.1 + 1)
    rw [mul_sub, sub_mul, sub_mul, hE_id i.1, hE_id (i.1 + 1), ← hcomm, ← hord]; abel
  have hP_sa : ∀ i, (P i)† = P i := fun i => by dsimp [P]; rw [map_sub, hE_sa, hE_sa]
  have hP_orth : ∀ i j : Fin (r + 1), i ≠ j → P i * P j = 0 := fun i j hij => by
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `i + 1 ≤ j`: `E j = E i * E j = E (i+1) * E j`, `E (j+1) = E i * E (j+1) = E (i+1) * E (j+1)`!
      dsimp [P]
      have h1 : E i.1 * E j.1 = E j.1 := (hE_ord j.1 i.1 hlt.le).symm
      have h2 : E (i.1 + 1) * E j.1 = E j.1 := (hE_ord j.1 (i.1 + 1) hlt).symm
      have h3 : E i.1 * E (j.1 + 1) = E (j.1 + 1) := (hE_ord (j.1 + 1) i.1 (by omega)).symm
      have h4 : E (i.1 + 1) * E (j.1 + 1) = E (j.1 + 1) := (hE_ord (j.1 + 1) (i.1 + 1) (by omega)).symm
      rw [sub_mul, mul_sub, mul_sub, h1, h2, h3, h4]; abel
    · -- Symmetric via `hE_comm_pair`!
      dsimp [P]
      have h1 : E i.1 * E j.1 = E i.1 := by rw [hE_comm_pair]; exact (hE_ord i.1 j.1 hgt.le).symm
      have h2 : E i.1 * E (j.1 + 1) = E i.1 := by rw [hE_comm_pair]; exact (hE_ord i.1 (j.1 + 1) hgt).symm
      have h3 : E (i.1 + 1) * E j.1 = E (i.1 + 1) := by rw [hE_comm_pair]; exact (hE_ord (i.1 + 1) j.1 (by omega)).symm
      have h4 : E (i.1 + 1) * E (j.1 + 1) = E (i.1 + 1) := by rw [hE_comm_pair]; exact (hE_ord (i.1 + 1) (j.1 + 1) (by omega)).symm
      rw [sub_mul, mul_sub, mul_sub, h1, h2, h3, h4]; abel
  have hP_sum : ∑ i : Fin (r + 1), P i = 1 := by
    have hteles : ∀ n : ℕ, ∑ i : Fin n, (E i.1 - E (i.1 + 1)) = E 0 - E n := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; abel
    simpa [P, hE0, hEtop] using hteles (r + 1)
  let G : OrthoGrading ℋ r := ⟨P, hP_id, hP_sa, hP_orth, hP_sum⟩
  refine ⟨G, fun i j hij => ?_⟩
  have hinter : ∀ k : ℕ, E k * Z = Z * E (k + 1) := fun k => by
    have hEq : a₀ - ((k + 1 : ℕ) : ℝ) = (a₀ - (k : ℝ)) - 1 := by push_cast; ring
    refine spectralProjLt_intertwine_of_bracket_eq hArv hSpecProj hH hHZ
      (hE_id k) (hE_sa k) (hE_comm k) (hE_le k) (hE_ge k) (hE_zero k)
      (hE_id (k + 1)) (hE_sa (k + 1)) (hE_comm (k + 1))
      (by rw [← hEq]; exact hE_le (k + 1)) (by rw [← hEq]; exact hE_ge (k + 1))
      (by rw [← hEq]; exact hE_zero (k + 1))
  change (E i.1 - E (i.1 + 1)) * Z * P j = 0
  rw [sub_mul, hinter i.1, hinter (i.1 + 1), ← mul_sub, mul_assoc]
  by_cases hi_last : i.1 = r
  · have hE1 : E (i.1 + 1) = 0 := by rw [hi_last]; exact hEtop
    have hE2 : E (i.1 + 1 + 1) = 0 := by
      have hord := hE_ord (i.1 + 1 + 1) (i.1 + 1) (Nat.le_succ _)
      rw [hE1, zero_mul] at hord; exact hord
    rw [hE1, hE2, sub_zero, zero_mul, mul_zero]
  · have hstep : E (i.1 + 1) - E (i.1 + 1 + 1) = P ⟨i.1 + 1, by omega⟩ := rfl
    rw [hstep, hP_orth ⟨i.1 + 1, by omega⟩ j (fun h => hij (congrArg Fin.val h).symm), mul_zero]

end LeftContinuousSpectralProj

section WOTMeanErgodic

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every complete real Hilbert space is reflexive (`inclusionInDoubleDual` is surjective). -/
theorem hilbert_inclusionInDoubleDual_surjective :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let toDual := InnerProductSpace.toDual ℝ H
  -- `Φ : StrongDual ℝ (StrongDual ℝ H)`, so `Φ ∘ toDual : StrongDual ℝ H`, hence
  -- `x := toDual.symm (Φ ∘ toDual) : H` satisfies `∀ φ, φ x = Φ φ`!
  let x : H := toDual.symm (Φ.comp toDual.toLinearIsometry.toContinuousLinearMap)
  refine ⟨x, ?_⟩
  ext φ
  change φ x = Φ φ
  have hx : ∀ y : H, ⟪x, y⟫_ℝ = Φ (toDual y) := fun y => by
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H)
      (y := Φ.comp toDual.toLinearIsometry.toContinuousLinearMap) (x := y)
    exact this
  have h1 := hx (toDual.symm φ)
  rw [toDual.apply_symm_apply] at h1
  rw [← h1, real_inner_comm]
  have h2 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := φ) (x := x)
  exact h2.symm

/-- **WOT mean-ergodic projection preserving the complexified algebra (B3(3) step `r → r - 1`):**
Given an ultrafilter-WOT-closed real Lie subalgebra `k ⊆ so(H)`, `X', Y', H_real ∈ k` with
`Z' := (1/2) (opC X' - i • opC Y')`, `H' := -i • opC H_real`, and an orthogonal projection `P`
commuting with `H'` and `Z'` such that `[H', P * Z'] = P * Z'`, there exist `X_erg, Y_erg ∈ k`
whose complex combination `Z_erg := (1/2) (opC X_erg - i • opC Y_erg)` satisfies:
1. `opBracketC H' Z_erg = Z_erg` globally,
2. `P * Z_erg = P * Z'` and `Z_erg * P = Z' * P` (fixing every already-peeled `su(2)` summand
   and preserving `ran (1 - P)`). -/
theorem wot_mean_ergodic_projection
    {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_wot : ∀ (U : Ultrafilter ℕ) (S : ℕ → H →L[ℝ] H) (T : H →L[ℝ] H), (∀ n, S n ∈ k) →
      (∀ u v : H, Tendsto (fun n => ⟪S n u, v⟫_ℝ) (U : Filter ℕ) (𝓝 ⟪T u, v⟫_ℝ)) → T ∈ k)
    (hk_skew : ∀ B ∈ k, B† = -B)
    (hk_lie : ∀ B ∈ k, ∀ C ∈ k, opBracket B C ∈ k)
    {X' Y' H_real : H →L[ℝ] H} (hX' : X' ∈ k) (hY' : Y' ∈ k) (hHr : H_real ∈ k)
    {P : Hc H →L[ℂ] Hc H} (hP_sa : P† = P)
    (hPH : P * ((-Complex.I) • Hc.opC H_real) = ((-Complex.I) • Hc.opC H_real) * P)
    (hPZ : P * ((1 / 2 : ℂ) • (Hc.opC X' - Complex.I • Hc.opC Y')) =
           ((1 / 2 : ℂ) • (Hc.opC X' - Complex.I • Hc.opC Y')) * P)
    (hP_eig : opBracketC ((-Complex.I) • Hc.opC H_real)
        (P * ((1 / 2 : ℂ) • (Hc.opC X' - Complex.I • Hc.opC Y'))) =
        P * ((1 / 2 : ℂ) • (Hc.opC X' - Complex.I • Hc.opC Y'))) :
    ∃ (X_erg Y_erg : H →L[ℝ] H),
      X_erg ∈ k ∧ Y_erg ∈ k ∧
      let Z_erg : Hc H →L[ℂ] Hc H := (1 / 2 : ℂ) • (Hc.opC X_erg - Complex.I • Hc.opC Y_erg)
      let Z' : Hc H →L[ℂ] Hc H := (1 / 2 : ℂ) • (Hc.opC X' - Complex.I • Hc.opC Y')
      let H' : Hc H →L[ℂ] Hc H := (-Complex.I) • Hc.opC H_real
      opBracketC H' Z_erg = Z_erg ∧
      P * Z_erg = P * Z' ∧ Z_erg * P = Z' * P := by
  have hk_closed : IsClosed (k : Set (H →L[ℝ] H)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro S T hSk hlim
    refine hk_wot (Filter.hyperfilter ℕ) S T hSk fun u v => ?_
    have hSu : Tendsto (fun n => S n u) atTop (𝓝 (T u)) :=
      ((ContinuousLinearMap.apply ℝ H u).continuous.tendsto T).comp hlim
    exact (hSu.inner tendsto_const_nhds).mono_left hyperfilter_le_atTop
  have : CompleteSpace k := hk_closed.completeSpace_coe
  obtain ⟨adH, -, hskewH, hconjH⟩ := exp_ad_subalgebra_eq_conj hk_closed hk_skew hk_lie hHr
  set Z' : Hc H →L[ℂ] Hc H := (1 / 2 : ℂ) • (Hc.opC X' - Complex.I • Hc.opC Y')
  set H' : Hc H →L[ℂ] Hc H := (-Complex.I) • Hc.opC H_real
  have hH'_sa : H'† = H' := Hc.selfAdjoint_neg_I_smul_opC (hk_skew H_real hHr)
  -- Real curves inside `k`: `α_t(X')` and `α_t(Y')`.
  let αk : ℝ → k → k := fun t B => NormedSpace.exp (t • adH) B
  have hαk_cont : ∀ B : k, Continuous (fun t : ℝ => αk t B) := fun B =>
    (ContinuousLinearMap.apply ℝ k B).continuous.comp
      (BanachUltrapower.continuous_exp_clm.comp (continuous_id.smul continuous_const))
  let Xk : ℕ → k := fun n =>
    (((n : ℝ) + 1)⁻¹ : ℝ) • ∫ t in (0 : ℝ)..((n : ℝ) + 1),
      (Real.cos t • αk t ⟨X', hX'⟩ - Real.sin t • αk t ⟨Y', hY'⟩)
  let Yk : ℕ → k := fun n =>
    (((n : ℝ) + 1)⁻¹ : ℝ) • ∫ t in (0 : ℝ)..((n : ℝ) + 1),
      (Real.sin t • αk t ⟨X', hX'⟩ + Real.cos t • αk t ⟨Y', hY'⟩)
  let Xn : ℕ → H →L[ℝ] H := fun n => (Xk n).1
  let Yn : ℕ → H →L[ℝ] H := fun n => (Yk n).1
  -- Uniform norm bound `‖Xn n‖ ≤ ‖X'‖ + ‖Y'‖` and `‖Yn n‖ ≤ ‖X'‖ + ‖Y'‖`.
  have hXn_bnd : ∀ n, ‖Xn n‖ ≤ ‖X'‖ + ‖Y'‖ := fun n => by
    change ‖Xk n‖ ≤ ‖X'‖ + ‖Y'‖
    dsimp [Xk]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (n : ℝ) + 1)
      (C := ‖X'‖ + ‖Y'‖)
      (f := fun t => Real.cos t • αk t ⟨X', hX'⟩ - Real.sin t • αk t ⟨Y', hY'⟩) (fun t _ => by
        calc ‖Real.cos t • αk t ⟨X', hX'⟩ - Real.sin t • αk t ⟨Y', hY'⟩‖
            ≤ ‖Real.cos t • αk t ⟨X', hX'⟩‖ + ‖Real.sin t • αk t ⟨Y', hY'⟩‖ := norm_sub_le _ _
          _ = |Real.cos t| * ‖X'‖ + |Real.sin t| * ‖Y'‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hskewH t ⟨X', hX'⟩,
                  hskewH t ⟨Y', hY'⟩]; rfl
          _ ≤ 1 * ‖X'‖ + 1 * ‖Y'‖ := add_le_add
                (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (norm_nonneg _))
          _ = ‖X'‖ + ‖Y'‖ := by ring)
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hle
    calc ((n : ℝ) + 1)⁻¹ * ‖∫ t in (0 : ℝ)..((n : ℝ) + 1), _‖
        ≤ ((n : ℝ) + 1)⁻¹ * ((‖X'‖ + ‖Y'‖) * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ‖X'‖ + ‖Y'‖ := by field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  have hYn_bnd : ∀ n, ‖Yn n‖ ≤ ‖X'‖ + ‖Y'‖ := fun n => by
    change ‖Yk n‖ ≤ ‖X'‖ + ‖Y'‖
    dsimp [Yk]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (n : ℝ) + 1)
      (C := ‖X'‖ + ‖Y'‖)
      (f := fun t => Real.sin t • αk t ⟨X', hX'⟩ + Real.cos t • αk t ⟨Y', hY'⟩) (fun t _ => by
        calc ‖Real.sin t • αk t ⟨X', hX'⟩ + Real.cos t • αk t ⟨Y', hY'⟩‖
            ≤ ‖Real.sin t • αk t ⟨X', hX'⟩‖ + ‖Real.cos t • αk t ⟨Y', hY'⟩‖ := norm_add_le _ _
          _ = |Real.sin t| * ‖X'‖ + |Real.cos t| * ‖Y'‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hskewH t ⟨X', hX'⟩,
                  hskewH t ⟨Y', hY'⟩]; rfl
          _ ≤ 1 * ‖X'‖ + 1 * ‖Y'‖ := add_le_add
                (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (norm_nonneg _))
          _ = ‖X'‖ + ‖Y'‖ := by ring)
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hle
    calc ((n : ℝ) + 1)⁻¹ * ‖∫ t in (0 : ℝ)..((n : ℝ) + 1), _‖
        ≤ ((n : ℝ) + 1)⁻¹ * ((‖X'‖ + ‖Y'‖) * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ‖X'‖ + ‖Y'‖ := by field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  -- Extract joint WOT limit `(X_erg, Y_erg)` along `U := Filter.hyperfilter ℕ`!
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  obtain ⟨X_erg, -, hX_lim⟩ := exists_tendsto_ultrafilter_apply hilbert_inclusionInDoubleDual_surjective
    U (Eventually.of_forall hXn_bnd)
  obtain ⟨Y_erg, -, hY_lim⟩ := exists_tendsto_ultrafilter_apply hilbert_inclusionInDoubleDual_surjective
    U (Eventually.of_forall hYn_bnd)
  have hX_inner : ∀ u v : H, Tendsto (fun n => ⟪Xn n u, v⟫_ℝ) (U : Filter ℕ) (𝓝 ⟪X_erg u, v⟫_ℝ) := fun u v => by
    have h := hX_lim u (InnerProductSpace.toDual ℝ H v)
    simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h
  have hY_inner : ∀ u v : H, Tendsto (fun n => ⟪Yn n u, v⟫_ℝ) (U : Filter ℕ) (𝓝 ⟪Y_erg u, v⟫_ℝ) := fun u v => by
    have h := hY_lim u (InnerProductSpace.toDual ℝ H v)
    simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h
  have hX_erg_k : X_erg ∈ k := hk_wot U Xn X_erg (fun n => (Xk n).2) hX_inner
  have hY_erg_k : Y_erg ∈ k := hk_wot U Yn Y_erg (fun n => (Yk n).2) hY_inner
  -- Complexify: `Zn n = (1 / (n+1)) ∫_0^{n+1} e^{-i t} e^{i t H'} Z' e^{-i t H'} dt` converges WOT to `Z_erg`.
  let Zn : ℕ → Hc H →L[ℂ] Hc H := fun n => (1 / 2 : ℂ) • (Hc.opC (Xn n) - Complex.I • Hc.opC (Yn n))
  set Z_erg : Hc H →L[ℂ] Hc H := (1 / 2 : ℂ) • (Hc.opC X_erg - Complex.I • Hc.opC Y_erg)
  have hZ_wot : ∀ z w : Hc H, Tendsto (fun n => ⟪Zn n z, w⟫_ℂ) (U : Filter ℕ) (𝓝 ⟪Z_erg z, w⟫_ℂ) := by
    intro z w
    have hopC_wot : ∀ (S : ℕ → H →L[ℝ] H) (T : H →L[ℝ] H),
        (∀ u v : H, Tendsto (fun n => ⟪S n u, v⟫_ℝ) (U : Filter ℕ) (𝓝 ⟪T u, v⟫_ℝ)) →
        Tendsto (fun n => ⟪Hc.opC (S n) z, w⟫_ℂ) (U : Filter ℕ) (𝓝 ⟪Hc.opC T z, w⟫_ℂ) := by
      intro S T hST
      have hre : Tendsto (fun n => (⟪Hc.opC (S n) z, w⟫_ℂ).re) (U : Filter ℕ) (𝓝 (⟪Hc.opC T z, w⟫_ℂ).re) := by
        change Tendsto (fun n => ⟪S n z.re, w.re⟫_ℝ + ⟪S n z.im, w.im⟫_ℝ) (U : Filter ℕ)
          (𝓝 (⟪T z.re, w.re⟫_ℝ + ⟪T z.im, w.im⟫_ℝ))
        exact (hST z.re w.re).add (hST z.im w.im)
      have him : Tendsto (fun n => (⟪Hc.opC (S n) z, w⟫_ℂ).im) (U : Filter ℕ) (𝓝 (⟪Hc.opC T z, w⟫_ℂ).im) := by
        change Tendsto (fun n => ⟪S n z.re, w.im⟫_ℝ - ⟪S n z.im, w.re⟫_ℝ) (U : Filter ℕ)
          (𝓝 (⟪T z.re, w.im⟫_ℝ - ⟪T z.im, w.re⟫_ℝ))
        exact (hST z.re w.im).sub (hST z.im w.re)
      have hz := ((Complex.continuous_ofReal.tendsto _).comp hre).add
        (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
      simpa only [Function.comp_def, Complex.re_add_im] using hz
    have h1 := hopC_wot Xn X_erg hX_inner
    have h2 := hopC_wot Yn Y_erg hY_inner
    have hcomb : Tendsto (fun n => (1 / 2 : ℂ) * (⟪Hc.opC (Xn n) z, w⟫_ℂ + Complex.I * ⟪Hc.opC (Yn n) z, w⟫_ℂ))
        (U : Filter ℕ) (𝓝 ((1 / 2 : ℂ) * (⟪Hc.opC X_erg z, w⟫_ℂ + Complex.I * ⟪Hc.opC Y_erg z, w⟫_ℂ))) :=
      (tendsto_const_nhds (x := (1 / 2 : ℂ))).mul (h1.add ((tendsto_const_nhds (x := Complex.I)).mul h2))
    have hrew : ∀ (A B : H →L[ℝ] H),
        (1 / 2 : ℂ) * (⟪Hc.opC A z, w⟫_ℂ + Complex.I * ⟪Hc.opC B z, w⟫_ℂ) =
          ⟪((1 / 2 : ℂ) • (Hc.opC A - Complex.I • Hc.opC B)) z, w⟫_ℂ := fun A B => by
      rw [smul_apply, sub_apply,
        smul_apply, inner_smul_left, inner_sub_left, inner_smul_left,
        show (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp [map_ofNat],
        Complex.conj_I]
      ring
    simpa only [Zn, Z_erg, hrew] using hcomb
  -- Integral identity for `Zn n`.
  let φ : ℝ → Hc H →L[ℂ] Hc H := fun t =>
    Complex.exp (-Complex.I * (t : ℂ)) •
      (NormedSpace.exp (((t : ℂ) * Complex.I) • H') * Z' * NormedSpace.exp (((-t : ℂ) * Complex.I) • H'))
  have hφ_cont : Continuous φ :=
    (Complex.continuous_exp.comp (by fun_prop)).smul (continuous_adGroupC H' Z')
  have hZn_int : ∀ n : ℕ, Zn n = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • ∫ t in (0 : ℝ)..((n : ℝ) + 1), φ t := by
    intro n
    let opCL : (H →L[ℝ] H) →L[ℝ] (Hc H →L[ℂ] Hc H) :=
      LinearMap.mkContinuous
        { toFun := Hc.opC
          map_add' := Hc.opC_add
          map_smul' := fun r T => by simpa [RingHom.id_apply] using Hc.opC_smul r T }
        1 fun T => by simp [Hc.opC_norm_eq]
    let compOp : k →L[ℝ] (Hc H →L[ℂ] Hc H) := opCL.comp k.subtypeL
    have hcX : Continuous (fun t : ℝ => Real.cos t • αk t ⟨X', hX'⟩ - Real.sin t • αk t ⟨Y', hY'⟩) :=
      (Real.continuous_cos.smul (hαk_cont _)).sub (Real.continuous_sin.smul (hαk_cont _))
    have hcY : Continuous (fun t : ℝ => Real.sin t • αk t ⟨X', hX'⟩ + Real.cos t • αk t ⟨Y', hY'⟩) :=
      (Real.continuous_sin.smul (hαk_cont _)).add (Real.continuous_cos.smul (hαk_cont _))
    have hX_opC : Hc.opC (Xn n) = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
        ∫ t in (0 : ℝ)..((n : ℝ) + 1), compOp (Real.cos t • αk t ⟨X', hX'⟩ - Real.sin t • αk t ⟨Y', hY'⟩) := by
      change compOp (Xk n) = _
      dsimp [Xk]; rw [map_smul, ← compOp.intervalIntegral_comp_comm (hcX.intervalIntegrable _ _)]
    have hY_opC : Hc.opC (Yn n) = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
        ∫ t in (0 : ℝ)..((n : ℝ) + 1), compOp (Real.sin t • αk t ⟨X', hX'⟩ + Real.cos t • αk t ⟨Y', hY'⟩) := by
      change compOp (Yk n) = _
      dsimp [Yk]; rw [map_smul, ← compOp.intervalIntegral_comp_comm (hcY.intervalIntegrable _ _)]
    dsimp [Zn]
    rw [hX_opC, hY_opC, smul_comm Complex.I, ← smul_sub, smul_comm (1 / 2 : ℂ)]
    congr 1
    have hintX : IntervalIntegrable
        (fun t => compOp (Real.cos t • αk t ⟨X', hX'⟩ - Real.sin t • αk t ⟨Y', hY'⟩)) volume 0 ((n : ℝ) + 1) :=
      (compOp.continuous.comp hcX).intervalIntegrable _ _
    have hintY : IntervalIntegrable
        (fun t => Complex.I • compOp (Real.sin t • αk t ⟨X', hX'⟩ + Real.cos t • αk t ⟨Y', hY'⟩)) volume 0 ((n : ℝ) + 1) :=
      ((compOp.continuous.comp hcY).const_smul Complex.I).intervalIntegrable _ _
    rw [← intervalIntegral.integral_smul Complex.I,
      ← intervalIntegral.integral_sub hintX hintY,
      ← intervalIntegral.integral_smul (1 / 2 : ℂ)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    -- Pointwise check: `(1/2) (opC (cos t α_t X' - sin t α_t Y') - i opC (sin t α_t X' + cos t α_t Y')) = φ t`!
    have hα_opC : ∀ (B : H →L[ℝ] H) (hB : B ∈ k),
        compOp (αk t ⟨B, hB⟩) = NormedSpace.exp (((t : ℂ) * Complex.I) • H') * Hc.opC B *
          NormedSpace.exp (((-t : ℂ) * Complex.I) • H') := fun B hB => by
      change Hc.opC (αk t ⟨B, hB⟩).1 = _
      rw [hconjH t ⟨B, hB⟩, Hc.opC_mul, Hc.opC_mul, opC_exp_smul H_real t]
      have hneg := opC_exp_smul H_real (-t); rw [Complex.ofReal_neg] at hneg; rw [hneg]
    simp only [map_sub, map_add, map_smul, hα_opC X' hX', hα_opC Y' hY']
    dsimp [φ, Z']
    have hexp : Complex.exp (-Complex.I * (t : ℂ)) = (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) := by
      have h1 : -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]; push_cast; ring
    rw [hexp]
    conv_rhs => simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
    -- Both sides expand to linear combinations of `U X' U⁻¹` and `U Y' U⁻¹`!
    set UX := NormedSpace.exp (((t : ℂ) * Complex.I) • H') * Hc.opC X' *
      NormedSpace.exp (((-t : ℂ) * Complex.I) • H')
    set UY := NormedSpace.exp (((t : ℂ) * Complex.I) • H') * Hc.opC Y' *
      NormedSpace.exp (((-t : ℂ) * Complex.I) • H')
    rw [← Complex.coe_smul (Real.cos t) UX, ← Complex.coe_smul (Real.sin t) UY,
      ← Complex.coe_smul (Real.sin t) UX, ← Complex.coe_smul (Real.cos t) UY]
    change (1 / 2 : ℂ) • (((Real.cos t : ℂ) • UX - (Real.sin t : ℂ) • UY) -
        Complex.I • ((Real.sin t : ℂ) • UX + (Real.cos t : ℂ) • UY)) =
      ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) • ((1 / 2 : ℂ) • (UX - Complex.I • UY))
    simp only [smul_sub, smul_add, smul_smul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h1 : (1 / 2 : ℂ) * (Real.cos t : ℂ) - (1 / 2 : ℂ) * (Complex.I * (Real.sin t : ℂ)) =
        ((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) * (1 / 2 : ℂ) := by ring
    have h2 : -((1 / 2 : ℂ) * (Real.sin t : ℂ)) - (1 / 2 : ℂ) * (Complex.I * (Real.cos t : ℂ)) =
        -(((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) * (1 / 2 : ℂ) * Complex.I) := by
      linear_combination -(1 / 2 : ℂ) * (Real.sin t : ℂ) * hI2
    calc ((1 / 2 : ℂ) * (Real.cos t : ℂ)) • UX - ((1 / 2 : ℂ) * (Real.sin t : ℂ)) • UY -
          (((1 / 2 : ℂ) * (Complex.I * (Real.sin t : ℂ))) • UX +
           ((1 / 2 : ℂ) * (Complex.I * (Real.cos t : ℂ))) • UY)
        = ((1 / 2 : ℂ) * (Real.cos t : ℂ) - (1 / 2 : ℂ) * (Complex.I * (Real.sin t : ℂ))) • UX +
          (-((1 / 2 : ℂ) * (Real.sin t : ℂ)) - (1 / 2 : ℂ) * (Complex.I * (Real.cos t : ℂ))) • UY := by
            rw [sub_smul, sub_smul, neg_smul]; abel
      _ = (((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) * (1 / 2 : ℂ)) • UX -
          (((Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) * (1 / 2 : ℂ) * Complex.I) • UY := by
            rw [h1, h2, neg_smul, ← sub_eq_add_neg]
      _ = _ := by simp only [mul_assoc]
  -- Flow invariance of `Z_erg`: `e^{-i s} e^{i s H'} Z_erg e^{-i s H'} = Z_erg` for all `s : ℝ`!
  have hflow_inv : ∀ s : ℝ,
      Complex.exp (-Complex.I * (s : ℂ)) •
        (NormedSpace.exp (((s : ℂ) * Complex.I) • H') * Z_erg *
          NormedSpace.exp (((-s : ℂ) * Complex.I) • H')) = Z_erg := by
    intro s
    apply ContinuousLinearMap.ext; intro z; apply ext_inner_right ℂ; intro w
    set Us := NormedSpace.exp (((s : ℂ) * Complex.I) • H')
    set Usm := NormedSpace.exp (((-s : ℂ) * Complex.I) • H')
    have hUs_adj : Us† = Usm := exp_I_smul_adjoint hH'_sa s
    -- Along `U`, `⟪e^{-is} Us (Zn n) Usm z, w⟫ → ⟪e^{-is} Us Z_erg Usm z, w⟫` AND `→ ⟪Z_erg z, w⟫`!
    have hlim1 : Tendsto (fun n => ⟪(Complex.exp (-Complex.I * (s : ℂ)) • (Us * Zn n * Usm)) z, w⟫_ℂ)
        (U : Filter ℕ) (𝓝 ⟪(Complex.exp (-Complex.I * (s : ℂ)) • (Us * Z_erg * Usm)) z, w⟫_ℂ) := by
      have h := (hZ_wot (Usm z) (Usm w)).const_mul (starRingEnd ℂ (Complex.exp (-Complex.I * (s : ℂ))))
      have hrew : ∀ T : Hc H →L[ℂ] Hc H,
          starRingEnd ℂ (Complex.exp (-Complex.I * (s : ℂ))) * ⟪T (Usm z), Usm w⟫_ℂ =
            ⟪(Complex.exp (-Complex.I * (s : ℂ)) • (Us * T * Usm)) z, w⟫_ℂ := fun T => by
        simp only [smul_apply, mul_apply_eq_comp, inner_smul_left]
        congr 1; conv_rhs => rw [← ContinuousLinearMap.adjoint_inner_right, hUs_adj]
      simpa only [hrew] using h
    -- Show `‖e^{-is} Us (Zn n) Usm - Zn n‖ ≤ (2 * |s| / (n + 1)) * ‖Z'‖ → 0`!
    have hdiff0 : Tendsto (fun n : ℕ =>
        ‖Complex.exp (-Complex.I * (s : ℂ)) • (Us * Zn n * Usm) - Zn n‖) atTop (𝓝 0) := by
      have hbnd : ∀ n : ℕ,
          ‖Complex.exp (-Complex.I * (s : ℂ)) • (Us * Zn n * Usm) - Zn n‖ ≤
            (2 * |s| * ‖Z'‖) * (1 / ((n : ℝ) + 1)) := fun n => by
        let shL : (Hc H →L[ℂ] Hc H) →L[ℂ] (Hc H →L[ℂ] Hc H) :=
          Complex.exp (-Complex.I * (s : ℂ)) •
            ((ContinuousLinearMap.mul ℂ (Hc H →L[ℂ] Hc H) Us).comp
              ((ContinuousLinearMap.mul ℂ (Hc H →L[ℂ] Hc H)).flip Usm))
        have hsh_apply : ∀ T, shL T = Complex.exp (-Complex.I * (s : ℂ)) • (Us * T * Usm) := fun T => by
          simp [shL, mul_assoc]
        have hsh_φ : ∀ t : ℝ, shL (φ t) = φ (s + t) := fun t => by
          rw [hsh_apply]; dsimp [φ, Us, Usm]
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← Complex.exp_add]
          have he1 : -Complex.I * (s : ℂ) + -Complex.I * (t : ℂ) = -Complex.I * ((s + t : ℝ) : ℂ) := by
            push_cast; ring
          have hm1 : NormedSpace.exp (((s : ℂ) * Complex.I) • H') *
              NormedSpace.exp (((t : ℂ) * Complex.I) • H') =
              NormedSpace.exp ((((s + t : ℝ) : ℂ) * Complex.I) • H') := by
            rw [← exp_add_of_commute_clmC (((Commute.refl H').smul_left _).smul_right _), ← add_smul]
            congr 2; push_cast; ring
          have hm2 : NormedSpace.exp (((-t : ℂ) * Complex.I) • H') *
              NormedSpace.exp (((-s : ℂ) * Complex.I) • H') =
              NormedSpace.exp (((-(s + t) : ℝ) * Complex.I) • H') := by
            rw [← exp_add_of_commute_clmC (((Commute.refl H').smul_left _).smul_right _), ← add_smul]
            congr 2; push_cast; ring
          rw [he1]; congr 1
          calc _ = (NormedSpace.exp (((s : ℂ) * Complex.I) • H') *
                  NormedSpace.exp (((t : ℂ) * Complex.I) • H')) * Z' *
                  (NormedSpace.exp (((-t : ℂ) * Complex.I) • H') *
                  NormedSpace.exp (((-s : ℂ) * Complex.I) • H')) := by simp only [mul_assoc]
            _ = _ := by rw [hm1, hm2, Complex.ofReal_neg]
        have hsh_Zn : shL (Zn n) = ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
            ∫ u in s..(s + ((n : ℝ) + 1)), φ u := by
          rw [hZn_int n, map_smul, ← shL.intervalIntegral_comp_comm (hφ_cont.intervalIntegrable _ _)]
          congr 1
          have h1 : (∫ t in (0 : ℝ)..((n : ℝ) + 1), shL (φ t)) =
              ∫ t in (0 : ℝ)..((n : ℝ) + 1), φ (s + t) :=
            intervalIntegral.integral_congr fun t _ => hsh_φ t
          rw [h1]
          simp [add_zero]
        rw [← hsh_apply, hsh_Zn, hZn_int n, ← smul_sub, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        -- `∫_s^{s+T} φ - ∫_0^T φ = ∫_T^{s+T} φ - ∫_0^s φ`!
        set Tn : ℝ := (n : ℝ) + 1
        have hsplit_int : (∫ u in s..(s + Tn), φ u) - (∫ u in (0 : ℝ)..Tn, φ u) =
            (∫ u in Tn..(s + Tn), φ u) - (∫ u in (0 : ℝ)..s, φ u) := by
          have hA := intervalIntegral.integral_add_adjacent_intervals
            (hφ_cont.intervalIntegrable (μ := volume) 0 s) (hφ_cont.intervalIntegrable (μ := volume) s (s + Tn))
          have hB := intervalIntegral.integral_add_adjacent_intervals
            (hφ_cont.intervalIntegrable (μ := volume) 0 Tn) (hφ_cont.intervalIntegrable (μ := volume) Tn (s + Tn))
          have hEq : (∫ u in (0 : ℝ)..s, φ u) + (∫ u in s..(s + Tn), φ u) =
              (∫ u in (0 : ℝ)..Tn, φ u) + (∫ u in Tn..(s + Tn), φ u) := hA.trans hB.symm
          calc (∫ u in s..(s + Tn), φ u) - (∫ u in (0 : ℝ)..Tn, φ u)
              = ((∫ u in (0 : ℝ)..s, φ u) + (∫ u in s..(s + Tn), φ u)) -
                (∫ u in (0 : ℝ)..Tn, φ u) - (∫ u in (0 : ℝ)..s, φ u) := by abel
            _ = ((∫ u in (0 : ℝ)..Tn, φ u) + (∫ u in Tn..(s + Tn), φ u)) -
                (∫ u in (0 : ℝ)..Tn, φ u) - (∫ u in (0 : ℝ)..s, φ u) := by rw [hEq]
            _ = (∫ u in Tn..(s + Tn), φ u) - (∫ u in (0 : ℝ)..s, φ u) := by abel
        rw [hsplit_int]
        have hφ_norm : ∀ u : ℝ, ‖φ u‖ ≤ ‖Z'‖ := fun u => by
          dsimp [φ]; rw [norm_smul,
            show -Complex.I * (u : ℂ) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, norm_adGroupC_eq hH'_sa u Z']
        have hI1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := Tn) (b := s + Tn)
          (C := ‖Z'‖) (f := φ) (fun u _ => hφ_norm u)
        have hI2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
          (C := ‖Z'‖) (f := φ) (fun u _ => hφ_norm u)
        rw [add_sub_cancel_right] at hI1
        rw [sub_zero] at hI2
        have hsub : ‖(∫ u in Tn..(s + Tn), φ u) - (∫ u in (0 : ℝ)..s, φ u)‖ ≤ 2 * |s| * ‖Z'‖ := by
          calc _ ≤ ‖∫ u in Tn..(s + Tn), φ u‖ + ‖∫ u in (0 : ℝ)..s, φ u‖ := norm_sub_le _ _
            _ ≤ ‖Z'‖ * |s| + ‖Z'‖ * |s| := add_le_add hI1 hI2
            _ = 2 * |s| * ‖Z'‖ := by ring
        calc Tn⁻¹ * ‖_‖ ≤ Tn⁻¹ * (2 * |s| * ‖Z'‖) := mul_le_mul_of_nonneg_left hsub (by positivity)
          _ = (2 * |s| * ‖Z'‖) * (1 / Tn) := by ring
      refine squeeze_zero (fun n => norm_nonneg _) hbnd ?_
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * |s| * ‖Z'‖)
    have hlim2 : Tendsto (fun n => ⟪(Complex.exp (-Complex.I * (s : ℂ)) • (Us * Zn n * Usm)) z, w⟫_ℂ)
        (U : Filter ℕ) (𝓝 ⟪Z_erg z, w⟫_ℂ) := by
      have hdiff_inner : Tendsto (fun n =>
          ⟪(Complex.exp (-Complex.I * (s : ℂ)) • (Us * Zn n * Usm) - Zn n) z, w⟫_ℂ)
          (U : Filter ℕ) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
          (((hdiff0.mul_const (‖z‖ * ‖w‖)).mono_left hyperfilter_le_atTop).trans_eq (by simp))
        calc ‖⟪(Complex.exp (-Complex.I * (s : ℂ)) • (Us * Zn n * Usm) - Zn n) z, w⟫_ℂ‖
            ≤ ‖(Complex.exp (-Complex.I * (s : ℂ)) • (Us * Zn n * Usm) - Zn n) z‖ * ‖w‖ := norm_inner_le_norm _ _
          _ ≤ (‖Complex.exp (-Complex.I * (s : ℂ)) • (Us * Zn n * Usm) - Zn n‖ * ‖z‖) * ‖w‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ z) (norm_nonneg w)
          _ = ‖Complex.exp (-Complex.I * (s : ℂ)) • (Us * Zn n * Usm) - Zn n‖ * (‖z‖ * ‖w‖) := by ring
      have hsum := hdiff_inner.add (hZ_wot z w)
      rw [zero_add] at hsum
      refine hsum.congr fun n => ?_
      rw [sub_apply, inner_sub_left, sub_add_cancel]
    exact tendsto_nhds_unique hlim1 hlim2
  -- Differentiate `hflow_inv` at `s = 0` to get `[H', Z_erg] = Z_erg`!
  have hbr_erg : opBracketC H' Z_erg = Z_erg := by
    have hd_flow : HasDerivAt (fun s : ℝ =>
        Complex.exp (-Complex.I * (s : ℂ)) •
          (NormedSpace.exp (((s : ℂ) * Complex.I) • H') * Z_erg *
            NormedSpace.exp (((-s : ℂ) * Complex.I) • H')))
        (Complex.I • (opBracketC H' Z_erg - Z_erg)) 0 := by
      have hexp0 : ∀ c : ℂ, HasDerivAt (fun r : ℝ => NormedSpace.exp (((r : ℂ) * c) • H')) (c • H') 0 := fun c => by
        simpa [Complex.ofReal_zero, zero_mul, zero_smul, NormedSpace.exp_zero, mul_one] using
          hasDerivAt_exp_mul_clmC H' c 0
      have hd1 := hexp0 Complex.I
      have hd2 : HasDerivAt (fun r : ℝ => NormedSpace.exp (((-r : ℂ) * Complex.I) • H')) (-Complex.I • H') 0 := by
        have h := hexp0 (-Complex.I)
        have hEq : (fun r : ℝ => NormedSpace.exp (((r : ℂ) * -Complex.I) • H')) =
            fun r : ℝ => NormedSpace.exp (((-r : ℂ) * Complex.I) • H') := by
          funext r; congr 2; ring
        rw [hEq] at h; exact h
      have hd_conj : HasDerivAt (fun r : ℝ => NormedSpace.exp (((r : ℂ) * Complex.I) • H') * Z_erg *
            NormedSpace.exp (((-r : ℂ) * Complex.I) • H')) (Complex.I • opBracketC H' Z_erg) 0 := by
        have hm := (hd1.mul_const Z_erg).mul hd2
        convert hm using 1
        simp only [neg_zero, Complex.ofReal_zero, zero_mul, zero_smul, NormedSpace.exp_zero, one_mul, mul_one,
          opBracketC, smul_mul_assoc, mul_smul_comm, neg_smul, mul_neg, smul_sub]
        abel
      have hd_sc : HasDerivAt (fun r : ℝ => Complex.exp (-Complex.I * (r : ℂ))) (-Complex.I) 0 := by
        have hlin : HasDerivAt (fun r : ℝ => -Complex.I * (r : ℂ)) (-Complex.I) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (-Complex.I)
        have hce := ((Complex.hasDerivAt_exp (-Complex.I * ((0 : ℝ) : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hlin
        simpa [Function.comp_def, smul_eq_mul] using hce
      have htot := hd_sc.smul hd_conj
      convert htot using 1
      simp only [neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_mul, zero_smul,
        NormedSpace.exp_zero, one_mul, mul_one, one_smul, neg_smul, smul_sub]
      abel
    have hd_const : HasDerivAt (fun _ : ℝ => Z_erg) 0 0 := hasDerivAt_const 0 Z_erg
    have hEq_fn : (fun s : ℝ => Complex.exp (-Complex.I * (s : ℂ)) •
        (NormedSpace.exp (((s : ℂ) * Complex.I) • H') * Z_erg *
          NormedSpace.exp (((-s : ℂ) * Complex.I) • H'))) = fun _ => Z_erg := funext hflow_inv
    rw [hEq_fn] at hd_flow
    have h0 := hd_flow.unique hd_const
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left Complex.I_ne_zero)
  -- `P * Z_erg = P * Z'` and `Z_erg * P = Z' * P`: `P * φ t = P * Z'` and `φ t * P = Z' * P` are constant in `t`!
  have hP_exp : ∀ s : ℝ, P * NormedSpace.exp (((s : ℂ) * Complex.I) • H') =
      NormedSpace.exp (((s : ℂ) * Complex.I) • H') * P := fun s =>
    ((show Commute P H' from hPH).smul_right _).exp_right
  have hP_φ : ∀ t : ℝ, P * φ t = P * Z' ∧ φ t * P = Z' * P := by
    intro t
    have hPφ_eq : P * φ t = Complex.exp (-Complex.I * (t : ℂ)) •
        (NormedSpace.exp (((t : ℂ) * Complex.I) • H') * (P * Z') *
          NormedSpace.exp (((-t : ℂ) * Complex.I) • H')) := by
      dsimp [φ]; rw [mul_smul_comm]; congr 1
      calc P * (NormedSpace.exp (((t : ℂ) * Complex.I) • H') * Z' *
            NormedSpace.exp (((-t : ℂ) * Complex.I) • H'))
          = (P * NormedSpace.exp (((t : ℂ) * Complex.I) • H')) * Z' *
            NormedSpace.exp (((-t : ℂ) * Complex.I) • H') := by simp only [mul_assoc]
        _ = (NormedSpace.exp (((t : ℂ) * Complex.I) • H') * P) * Z' *
            NormedSpace.exp (((-t : ℂ) * Complex.I) • H') := by rw [hP_exp t]
        _ = _ := by simp only [mul_assoc]
    have hconst : Complex.exp (-Complex.I * (t : ℂ)) •
        (NormedSpace.exp (((t : ℂ) * Complex.I) • H') * (P * Z') *
          NormedSpace.exp (((-t : ℂ) * Complex.I) • H')) = P * Z' := by
      let F : ℝ → Hc H →L[ℂ] Hc H := fun s =>
        Complex.exp (-Complex.I * (s : ℂ)) •
          (NormedSpace.exp (((s : ℂ) * Complex.I) • H') * (P * Z') *
            NormedSpace.exp (((-s : ℂ) * Complex.I) • H'))
      have hFd : ∀ s : ℝ, HasDerivAt F 0 s := fun s => by
        have hexp : ∀ c : ℂ, HasDerivAt (fun r : ℝ => NormedSpace.exp (((r : ℂ) * c) • H'))
            ((c • H') * NormedSpace.exp (((s : ℂ) * c) • H')) s := fun c =>
          hasDerivAt_exp_mul_clmC H' c s
        have hd1 := hexp Complex.I
        have hd2 : HasDerivAt (fun r : ℝ => NormedSpace.exp (((-r : ℂ) * Complex.I) • H'))
            ((-Complex.I • H') * NormedSpace.exp (((-s : ℂ) * Complex.I) • H')) s := by
          have h := hexp (-Complex.I)
          have hEq : (fun r : ℝ => NormedSpace.exp (((r : ℂ) * -Complex.I) • H')) =
              fun r : ℝ => NormedSpace.exp (((-r : ℂ) * Complex.I) • H') := by
            funext r; congr 2; ring
          rw [hEq] at h; convert h using 2; ring
        have hd_conj : HasDerivAt (fun r : ℝ => NormedSpace.exp (((r : ℂ) * Complex.I) • H') * (P * Z') *
              NormedSpace.exp (((-r : ℂ) * Complex.I) • H'))
            (Complex.I • (NormedSpace.exp (((s : ℂ) * Complex.I) • H') * (P * Z') *
              NormedSpace.exp (((-s : ℂ) * Complex.I) • H'))) s := by
          have hm := (hd1.mul_const (P * Z')).mul hd2
          have hc1 : H' * NormedSpace.exp (((s : ℂ) * Complex.I) • H') =
              NormedSpace.exp (((s : ℂ) * Complex.I) • H') * H' :=
            ((Commute.refl H').smul_right _).exp_right
          convert hm using 1
          set e₁ := NormedSpace.exp (((s : ℂ) * Complex.I) • H')
          set e₂ := NormedSpace.exp (((-s : ℂ) * Complex.I) • H')
          calc Complex.I • (e₁ * (P * Z') * e₂)
              = Complex.I • (e₁ * (H' * (P * Z') - (P * Z') * H') * e₂) := by rw [← opBracketC, hP_eig]
            _ = Complex.I • (e₁ * H' * (P * Z') * e₂ - e₁ * (P * Z') * H' * e₂) := by
                simp only [mul_sub, sub_mul, mul_assoc]
            _ = Complex.I • (H' * e₁ * (P * Z') * e₂) - Complex.I • (e₁ * (P * Z') * H' * e₂) := by
                rw [smul_sub, ← hc1]
            _ = (Complex.I • H') * e₁ * (P * Z') * e₂ + (e₁ * (P * Z')) * ((-Complex.I • H') * e₂) := by
                simp only [smul_mul_assoc, mul_smul_comm, neg_smul, neg_mul, mul_neg, sub_eq_add_neg, mul_assoc]
        have hd_sc : HasDerivAt (fun r : ℝ => Complex.exp (-Complex.I * (r : ℂ)))
            ((-Complex.I) * Complex.exp (-Complex.I * (s : ℂ))) s := by
          have hlin : HasDerivAt (fun r : ℝ => -Complex.I * (r : ℂ)) (-Complex.I) s := by
            simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (-Complex.I)
          have hce := ((Complex.hasDerivAt_exp (-Complex.I * (s : ℂ))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hlin
          simpa [Function.comp_def, smul_eq_mul] using hce
        have htot := hd_sc.smul hd_conj
        convert htot using 1
        simp only [smul_smul, neg_mul, neg_smul, mul_comm (Complex.exp _), add_neg_cancel]
      have hEq := is_const_of_deriv_eq_zero (fun s => (hFd s).differentiableAt) (fun s => (hFd s).deriv) t 0
      simpa [F] using hEq
    have hleft : P * φ t = P * Z' := hPφ_eq.trans hconst
    have hright : φ t * P = Z' * P := by
      have hcomm : P * φ t = φ t * P := by
        dsimp [φ]; rw [mul_smul_comm, smul_mul_assoc]; congr 1
        have hPn := hP_exp (-t); rw [Complex.ofReal_neg] at hPn
        calc P * (NormedSpace.exp (((t : ℂ) * Complex.I) • H') * Z' *
              NormedSpace.exp (((-t : ℂ) * Complex.I) • H'))
            = NormedSpace.exp (((t : ℂ) * Complex.I) • H') * (P * Z') *
              NormedSpace.exp (((-t : ℂ) * Complex.I) • H') := by
                rw [← mul_assoc, ← mul_assoc, hP_exp t]; simp only [mul_assoc]
          _ = NormedSpace.exp (((t : ℂ) * Complex.I) • H') * (Z' * P) *
              NormedSpace.exp (((-t : ℂ) * Complex.I) • H') := by rw [hPZ]
          _ = _ := by rw [mul_assoc, mul_assoc, hPn]; simp only [mul_assoc]
      rw [← hcomm, hleft, hPZ]
    exact ⟨hleft, hright⟩
  have hP_Zn : ∀ n, P * Zn n = P * Z' ∧ Zn n * P = Z' * P := fun n => by
    let mulL : (Hc H →L[ℂ] Hc H) →L[ℂ] (Hc H →L[ℂ] Hc H) := ContinuousLinearMap.mul ℂ (Hc H →L[ℂ] Hc H) P
    let mulR : (Hc H →L[ℂ] Hc H) →L[ℂ] (Hc H →L[ℂ] Hc H) := (ContinuousLinearMap.mul ℂ (Hc H →L[ℂ] Hc H)).flip P
    refine ⟨?_, ?_⟩
    · change mulL (Zn n) = P * Z'
      rw [hZn_int n, map_smul, ← mulL.intervalIntegral_comp_comm (hφ_cont.intervalIntegrable _ _)]
      have hEq : (∫ t in (0 : ℝ)..((n : ℝ) + 1), mulL (φ t)) =
          ∫ _t in (0 : ℝ)..((n : ℝ) + 1), P * Z' :=
        intervalIntegral.integral_congr fun t _ => (hP_φ t).1
      rw [hEq, intervalIntegral.integral_const, sub_zero, show ((n : ℝ) + 1) • (P * Z') =
          (((n : ℝ) + 1 : ℝ) : ℂ) • (P * Z') from rfl, smul_smul]
      have hinv : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), Complex.ofReal_one]
      rw [hinv, one_smul]
    · change mulR (Zn n) = Z' * P
      rw [hZn_int n, map_smul, ← mulR.intervalIntegral_comp_comm (hφ_cont.intervalIntegrable _ _)]
      have hEq : (∫ t in (0 : ℝ)..((n : ℝ) + 1), mulR (φ t)) =
          ∫ _t in (0 : ℝ)..((n : ℝ) + 1), Z' * P :=
        intervalIntegral.integral_congr fun t _ => (hP_φ t).2
      rw [hEq, intervalIntegral.integral_const, sub_zero, show ((n : ℝ) + 1) • (Z' * P) =
          (((n : ℝ) + 1 : ℝ) : ℂ) • (Z' * P) from rfl, smul_smul]
      have hinv : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (((n : ℝ) + 1 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), Complex.ofReal_one]
      rw [hinv, one_smul]
  have hP_Zerg : P * Z_erg = P * Z' ∧ Z_erg * P = Z' * P := by
    refine ⟨?_, ?_⟩
    · apply ContinuousLinearMap.ext; intro z; apply ext_inner_right ℂ; intro w
      have h1 : Tendsto (fun n => ⟪(P * Zn n) z, w⟫_ℂ) (U : Filter ℕ) (𝓝 ⟪(P * Z_erg) z, w⟫_ℂ) := by
        have hrew : ∀ T : Hc H →L[ℂ] Hc H, ⟪T z, P w⟫_ℂ = ⟪(P * T) z, w⟫_ℂ := fun T => by
          change ⟪T z, P w⟫_ℂ = ⟪P (T z), w⟫_ℂ
          conv_rhs => rw [← ContinuousLinearMap.adjoint_inner_right, hP_sa]
        simpa only [hrew] using hZ_wot z (P w)
      have h2 : (fun n => ⟪(P * Zn n) z, w⟫_ℂ) = fun _ => ⟪(P * Z') z, w⟫_ℂ :=
        funext fun n => by rw [(hP_Zn n).1]
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    · apply ContinuousLinearMap.ext; intro z; apply ext_inner_right ℂ; intro w
      have h1 : Tendsto (fun n => ⟪(Zn n * P) z, w⟫_ℂ) (U : Filter ℕ) (𝓝 ⟪(Z_erg * P) z, w⟫_ℂ) :=
        hZ_wot (P z) w
      have h2 : (fun n => ⟪(Zn n * P) z, w⟫_ℂ) = fun _ => ⟪(Z' * P) z, w⟫_ℂ :=
        funext fun n => by rw [(hP_Zn n).2]
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
  exact ⟨X_erg, Y_erg, hX_erg_k, hY_erg_k, hbr_erg, hP_Zerg.1, hP_Zerg.2⟩

end WOTMeanErgodic

section HilbertUltrapowerComplex

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Real Hilbert ultrapowers satisfy the parallelogram law. -/
theorem ultrapower_parallelogram (𝒰 : Ultrafilter ℕ) (a b : BanachUltrapower H 𝒰) :
    ‖a + b‖ * ‖a + b‖ + ‖a - b‖ * ‖a - b‖ = 2 * (‖a‖ * ‖a‖ + ‖b‖ * ‖b‖) := by
  induction a using BanachUltrapower.ind with | _ x =>
  induction b using BanachUltrapower.ind with | _ y =>
  have h1 := ((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (x + y)).mul
    (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (x + y))).add
    ((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (x - y)).mul
      (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (x - y)))
  have h2 := tendsto_const_nhds (x := (2 : ℝ)) |>.mul
    (((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) x).mul
      (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) x)).add
      ((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) y).mul
        (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) y)))
  have hEq : (fun n => ‖(x + y).seq n‖ * ‖(x + y).seq n‖ + ‖(x - y).seq n‖ * ‖(x - y).seq n‖) =
      fun n => 2 * (‖x.seq n‖ * ‖x.seq n‖ + ‖y.seq n‖ * ‖y.seq n‖) :=
    funext fun n => by
      change ‖x.seq n + y.seq n‖ * ‖x.seq n + y.seq n‖ + ‖x.seq n - y.seq n‖ * ‖x.seq n - y.seq n‖ =
        2 * (‖x.seq n‖ * ‖x.seq n‖ + ‖y.seq n‖ * ‖y.seq n‖)
      simpa [sq] using parallelogram_law_with_norm ℝ (x.seq n) (y.seq n)
  rw [hEq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Real `InnerProductSpace` structure on `BanachUltrapower H 𝒰` compatible with its existing norm. -/
@[instance_reducible] noncomputable def ultrapowerInnerProductSpace (𝒰 : Ultrafilter ℕ) :
    InnerProductSpace ℝ (BanachUltrapower H 𝒰) :=
  InnerProductSpace.ofNorm ℝ (ultrapower_parallelogram 𝒰)

attribute [local instance] ultrapowerInnerProductSpace

/-- Inner product on `BanachUltrapower H 𝒰` is the ultralimit of pointwise inner products. -/
theorem tendsto_inner_ultrapower (𝒰 : Ultrafilter ℕ) (x y : BoundedSeq H) :
    letI := ultrapowerInnerProductSpace (H := H) 𝒰
    Tendsto (fun n => ⟪x.seq n, y.seq n⟫_ℝ) (𝒰 : Filter ℕ)
      (𝓝 ⟪(BanachUltrapower.mk x : BanachUltrapower H 𝒰), BanachUltrapower.mk y⟫_ℝ) := by
  have hpol : ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E),
      ⟪u, v⟫_ℝ = (‖u + v‖ * ‖u + v‖ - ‖u - v‖ * ‖u - v‖) / 4 := by
    intro E _ _ u v
    have h1 := norm_add_sq_real u v
    have h2 := norm_sub_sq_real u v
    nlinarith [sq ‖u + v‖, sq ‖u - v‖]
  have hlim := (((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (x + y)).mul
    (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (x + y))).sub
    ((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (x - y)).mul
      (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (x - y)))).div_const 4
  have hfn : (fun n => (‖(x + y).seq n‖ * ‖(x + y).seq n‖ -
      ‖(x - y).seq n‖ * ‖(x - y).seq n‖) / 4) = fun n => ⟪x.seq n, y.seq n⟫_ℝ :=
    funext fun n => (hpol (x.seq n) (y.seq n)).symm
  rw [hfn, BanachUltrapower.mk_add, BanachUltrapower.mk_sub,
    ← hpol (BanachUltrapower.mk x : BanachUltrapower H 𝒰) (BanachUltrapower.mk y)] at hlim
  exact hlim

/-- `ultraCLM` commutes with taking Hilbert adjoints. -/
theorem ultraCLM_adjoint [CompleteSpace H] (𝒰 : Ultrafilter ℕ) (T : ℕ → H →L[ℝ] H)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) :
    letI := ultrapowerInnerProductSpace (H := H) 𝒰
    (BanachUltrapower.ultraCLM (𝒰 := 𝒰) T hT)† =
      BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => (T n)†)
        (by obtain ⟨C, hC, hb⟩ := hT
            exact ⟨C, hC, fun n => by rw [ContinuousLinearMap.adjoint.norm_map]; exact hb n⟩) := by
  apply ContinuousLinearMap.ext; intro a; apply ext_inner_right ℝ; intro b
  induction a using BanachUltrapower.ind with | _ x =>
  induction b using BanachUltrapower.ind with | _ y =>
  have hadj : ⟪((BanachUltrapower.ultraCLM (𝒰 := 𝒰) T hT)†) (BanachUltrapower.mk x),
      BanachUltrapower.mk y⟫_ℝ =
      ⟪BanachUltrapower.mk x, BanachUltrapower.ultraCLM (𝒰 := 𝒰) T hT (BanachUltrapower.mk y)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (BanachUltrapower.ultraCLM (𝒰 := 𝒰) T hT)
      (BanachUltrapower.mk y) (BanachUltrapower.mk x)
  rw [hadj, BanachUltrapower.ultraCLM_mk]
  erw [BanachUltrapower.ultraCLM_mk]
  have h1 := tendsto_inner_ultrapower 𝒰 x ⟨fun n => T n (y.seq n), by
    obtain ⟨C, hC, hb⟩ := hT; obtain ⟨Cy, hCy, hby⟩ := y.bdd
    exact ⟨C * Cy, mul_nonneg hC hCy, fun n =>
      ((T n).le_opNorm _).trans (mul_le_mul (hb n) (hby n) (norm_nonneg _) hC)⟩⟩
  have h2 := tendsto_inner_ultrapower 𝒰 ⟨fun n => ((T n)†) (x.seq n), by
    obtain ⟨C, hC, hb⟩ := hT; obtain ⟨Cx, hCx, hbx⟩ := x.bdd
    exact ⟨C * Cx, mul_nonneg hC hCx, fun n =>
      (((T n)†).le_opNorm _).trans (mul_le_mul (by rw [ContinuousLinearMap.adjoint.norm_map]; exact hb n)
        (hbx n) (norm_nonneg _) hC)⟩⟩ y
  have hfn : (fun n => ⟪x.seq n, T n (y.seq n)⟫_ℝ) = fun n => ⟪((T n)†) (x.seq n), y.seq n⟫_ℝ :=
    funext fun n => (ContinuousLinearMap.adjoint_inner_left (T n) (y.seq n) (x.seq n)).symm
  rw [hfn] at h1
  exact tendsto_nhds_unique h1 h2

/-- Real part `H →L[ℝ] H` of a complex-linear operator `Z : Hc H →L[ℂ] Hc H`. -/
noncomputable def opCRe (Z : Hc H →L[ℂ] Hc H) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u => (Z ⟨u, 0⟩).re
      map_add' := fun u v => by
        have h : (⟨u + v, 0⟩ : Hc H) = ⟨u, 0⟩ + ⟨v, 0⟩ := by apply Hc.ext <;> simp
        rw [h, map_add]; rfl
      map_smul' := fun r u => by
        have h : (⟨r • u, 0⟩ : Hc H) = (r : ℂ) • (⟨u, 0⟩ : Hc H) := by
          rw [Hc.smul_def]; apply Hc.ext <;> simp
        rw [h, map_smul]; change ((r : ℂ) • Z ⟨u, 0⟩).re = _; rw [Hc.smul_def]; simp }
    ‖Z‖ fun u => by
      have h1 : ‖(Z ⟨u, 0⟩).re‖ ≤ ‖Z ⟨u, 0⟩‖ := by
        have hsq := Hc.norm_sq_eq (Z ⟨u, 0⟩)
        have : ‖(Z ⟨u, 0⟩).re‖ ^ 2 ≤ ‖Z ⟨u, 0⟩‖ ^ 2 := by nlinarith [sq_nonneg ‖(Z ⟨u, 0⟩).im‖]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
      have h2 : ‖(⟨u, 0⟩ : Hc H)‖ = ‖u‖ := by
        have hsq := Hc.norm_sq_eq (⟨u, 0⟩ : Hc H); simp at hsq
        nlinarith [norm_nonneg (⟨u, 0⟩ : Hc H), norm_nonneg u]
      exact h1.trans ((Z.le_opNorm _).trans (by rw [h2]))

/-- Imaginary part `H →L[ℝ] H` of a complex-linear operator `Z : Hc H →L[ℂ] Hc H`. -/
noncomputable def opCIm (Z : Hc H →L[ℂ] Hc H) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u => (Z ⟨u, 0⟩).im
      map_add' := fun u v => by
        have h : (⟨u + v, 0⟩ : Hc H) = ⟨u, 0⟩ + ⟨v, 0⟩ := by apply Hc.ext <;> simp
        rw [h, map_add]; rfl
      map_smul' := fun r u => by
        have h : (⟨r • u, 0⟩ : Hc H) = (r : ℂ) • (⟨u, 0⟩ : Hc H) := by
          rw [Hc.smul_def]; apply Hc.ext <;> simp
        rw [h, map_smul]; change ((r : ℂ) • Z ⟨u, 0⟩).im = _; rw [Hc.smul_def]; simp }
    ‖Z‖ fun u => by
      have h1 : ‖(Z ⟨u, 0⟩).im‖ ≤ ‖Z ⟨u, 0⟩‖ := by
        have hsq := Hc.norm_sq_eq (Z ⟨u, 0⟩)
        have : ‖(Z ⟨u, 0⟩).im‖ ^ 2 ≤ ‖Z ⟨u, 0⟩‖ ^ 2 := by nlinarith [sq_nonneg ‖(Z ⟨u, 0⟩).re‖]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
      have h2 : ‖(⟨u, 0⟩ : Hc H)‖ = ‖u‖ := by
        have hsq := Hc.norm_sq_eq (⟨u, 0⟩ : Hc H); simp at hsq
        nlinarith [norm_nonneg (⟨u, 0⟩ : Hc H), norm_nonneg u]
      exact h1.trans ((Z.le_opNorm _).trans (by rw [h2]))

theorem norm_opCRe_le (Z : Hc H →L[ℂ] Hc H) : ‖opCRe Z‖ ≤ ‖Z‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg Z) _

theorem norm_opCIm_le (Z : Hc H →L[ℂ] Hc H) : ‖opCIm Z‖ ≤ ‖Z‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg Z) _

theorem eq_opC_re_add_I_im (Z : Hc H →L[ℂ] Hc H) :
    Z = Hc.opC (opCRe Z) + Complex.I • Hc.opC (opCIm Z) := by
  apply ContinuousLinearMap.ext; intro z
  have hz : z = ⟨z.re, 0⟩ + Complex.I • ⟨z.im, 0⟩ := by
    apply Hc.ext <;> simp [Hc.smul_def]
  conv_lhs => rw [hz]
  rw [map_add, map_smul]
  apply Hc.ext
  · change (Z ⟨z.re, 0⟩).re + ((0 : ℝ) • (Z ⟨z.im, 0⟩).re - (1 : ℝ) • (Z ⟨z.im, 0⟩).im) =
      (Z ⟨z.re, 0⟩).re + ((0 : ℝ) • (Z ⟨z.re, 0⟩).im - (1 : ℝ) • (Z ⟨z.im, 0⟩).im)
    simp
  · change (Z ⟨z.re, 0⟩).im + ((1 : ℝ) • (Z ⟨z.im, 0⟩).re + (0 : ℝ) • (Z ⟨z.im, 0⟩).im) =
      (Z ⟨z.im, 0⟩).re + ((1 : ℝ) • (Z ⟨z.re, 0⟩).im + (0 : ℝ) • (Z ⟨z.im, 0⟩).im)
    simp [add_comm]

theorem opCRe_opC_add_I (B₁ B₂ : H →L[ℝ] H) :
    opCRe (Hc.opC B₁ + Complex.I • Hc.opC B₂) = B₁ := by
  ext u; change B₁ u + ((0 : ℝ) • B₂ u - (1 : ℝ) • B₂ 0) = B₁ u; simp

theorem opCIm_opC_add_I (B₁ B₂ : H →L[ℝ] H) :
    opCIm (Hc.opC B₁ + Complex.I • Hc.opC B₂) = B₂ := by
  ext u; change B₁ 0 + ((1 : ℝ) • B₂ u + (0 : ℝ) • B₂ 0) = B₂ u; simp

/-- Ultraproduct of a bounded sequence of complex-linear operators on `Hc H`, acting on
`Hc (BanachUltrapower H 𝒰)`. -/
noncomputable def ultraCLMC (𝒰 : Ultrafilter ℕ)
    (Z : ℕ → Hc H →L[ℂ] Hc H) (hZ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Z n‖ ≤ C) :
    Hc (BanachUltrapower H 𝒰) →L[ℂ] Hc (BanachUltrapower H 𝒰) :=
  letI := ultrapowerInnerProductSpace (H := H) 𝒰
  Hc.opC (BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opCRe (Z n))
      (by obtain ⟨C, hC, hb⟩ := hZ; exact ⟨C, hC, fun n => (norm_opCRe_le _).trans (hb n)⟩)) +
    Complex.I • Hc.opC (BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opCIm (Z n))
      (by obtain ⟨C, hC, hb⟩ := hZ; exact ⟨C, hC, fun n => (norm_opCIm_le _).trans (hb n)⟩))

theorem ultraCLMC_apply (𝒰 : Ultrafilter ℕ)
    (Z : ℕ → Hc H →L[ℂ] Hc H) (hZ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Z n‖ ≤ C)
    (x y : BoundedSeq H) :
    ultraCLMC 𝒰 Z hZ ⟨BanachUltrapower.mk x, BanachUltrapower.mk y⟩ =
      ⟨BanachUltrapower.mk ⟨fun n => (Z n ⟨x.seq n, y.seq n⟩).re, by
        obtain ⟨C, hC, hb⟩ := hZ; obtain ⟨Cx, hCx, hbx⟩ := x.bdd; obtain ⟨Cy, hCy, hby⟩ := y.bdd
        refine ⟨C * (Cx + Cy), mul_nonneg hC (add_nonneg hCx hCy), fun n => ?_⟩
        have h1 : ‖(Z n ⟨x.seq n, y.seq n⟩).re‖ ≤ ‖Z n ⟨x.seq n, y.seq n⟩‖ := by
          have hsq := Hc.norm_sq_eq (Z n ⟨x.seq n, y.seq n⟩)
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖(Z n ⟨x.seq n, y.seq n⟩).im‖])
        have h2 : ‖(⟨x.seq n, y.seq n⟩ : Hc H)‖ ≤ Cx + Cy := by
          have hsq := Hc.norm_sq_eq (⟨x.seq n, y.seq n⟩ : Hc H)
          have hle : ‖(⟨x.seq n, y.seq n⟩ : Hc H)‖ ^ 2 ≤ (Cx + Cy) ^ 2 := by
            have := hbx n; have := hby n; nlinarith [norm_nonneg (x.seq n), norm_nonneg (y.seq n)]
          exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg hCx hCy)).1 hle
        exact h1.trans (((Z n).le_opNorm _).trans (mul_le_mul (hb n) h2 (norm_nonneg _) hC))⟩,
       BanachUltrapower.mk ⟨fun n => (Z n ⟨x.seq n, y.seq n⟩).im, by
        obtain ⟨C, hC, hb⟩ := hZ; obtain ⟨Cx, hCx, hbx⟩ := x.bdd; obtain ⟨Cy, hCy, hby⟩ := y.bdd
        refine ⟨C * (Cx + Cy), mul_nonneg hC (add_nonneg hCx hCy), fun n => ?_⟩
        have h1 : ‖(Z n ⟨x.seq n, y.seq n⟩).im‖ ≤ ‖Z n ⟨x.seq n, y.seq n⟩‖ := by
          have hsq := Hc.norm_sq_eq (Z n ⟨x.seq n, y.seq n⟩)
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖(Z n ⟨x.seq n, y.seq n⟩).re‖])
        have h2 : ‖(⟨x.seq n, y.seq n⟩ : Hc H)‖ ≤ Cx + Cy := by
          have hsq := Hc.norm_sq_eq (⟨x.seq n, y.seq n⟩ : Hc H)
          have hle : ‖(⟨x.seq n, y.seq n⟩ : Hc H)‖ ^ 2 ≤ (Cx + Cy) ^ 2 := by
            have := hbx n; have := hby n; nlinarith [norm_nonneg (x.seq n), norm_nonneg (y.seq n)]
          exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg hCx hCy)).1 hle
        exact h1.trans (((Z n).le_opNorm _).trans (mul_le_mul (hb n) h2 (norm_nonneg _) hC))⟩⟩ := by
  have hdec : ∀ n, (Z n ⟨x.seq n, y.seq n⟩).re = opCRe (Z n) (x.seq n) - opCIm (Z n) (y.seq n) ∧
      (Z n ⟨x.seq n, y.seq n⟩).im = opCIm (Z n) (x.seq n) + opCRe (Z n) (y.seq n) := fun n => by
    have hEq := DFunLike.congr_fun (eq_opC_re_add_I_im (Z n)) ⟨x.seq n, y.seq n⟩
    constructor
    · have hre := congrArg Hc.re hEq
      change _ = opCRe (Z n) (x.seq n) + ((0 : ℝ) • opCIm (Z n) (x.seq n) - (1 : ℝ) • opCIm (Z n) (y.seq n)) at hre
      simpa [sub_eq_add_neg] using hre
    · have him := congrArg Hc.im hEq
      change _ = opCRe (Z n) (y.seq n) + ((1 : ℝ) • opCIm (Z n) (x.seq n) + (0 : ℝ) • opCIm (Z n) (y.seq n)) at him
      simpa [add_comm] using him
  apply Hc.ext
  · change BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opCRe (Z n)) _ (BanachUltrapower.mk x) +
      ((0 : ℝ) • BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opCIm (Z n)) _ (BanachUltrapower.mk x) -
       (1 : ℝ) • BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opCIm (Z n)) _ (BanachUltrapower.mk y)) = _
    simp only [zero_smul, one_smul, zero_sub, ← sub_eq_add_neg, BanachUltrapower.ultraCLM_mk,
      ← BanachUltrapower.mk_sub]
    congr 1; ext n; exact (hdec n).1.symm
  · change BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opCRe (Z n)) _ (BanachUltrapower.mk y) +
      ((1 : ℝ) • BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opCIm (Z n)) _ (BanachUltrapower.mk x) +
       (0 : ℝ) • BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opCIm (Z n)) _ (BanachUltrapower.mk y)) = _
    simp only [zero_smul, one_smul, add_zero, BanachUltrapower.ultraCLM_mk, ← BanachUltrapower.mk_add]
    congr 1; ext n; change opCRe (Z n) (y.seq n) + opCIm (Z n) (x.seq n) = _; rw [add_comm]; exact (hdec n).2.symm

theorem ultraCLMC_opC (𝒰 : Ultrafilter ℕ) (B₁ B₂ : ℕ → H →L[ℝ] H)
    (hB₁ : ∃ C, 0 ≤ C ∧ ∀ n, ‖B₁ n‖ ≤ C) (hB₂ : ∃ C, 0 ≤ C ∧ ∀ n, ‖B₂ n‖ ≤ C)
    (hZ : ∃ C, 0 ≤ C ∧ ∀ n, ‖Hc.opC (B₁ n) + Complex.I • Hc.opC (B₂ n)‖ ≤ C) :
    ultraCLMC 𝒰 (fun n => Hc.opC (B₁ n) + Complex.I • Hc.opC (B₂ n)) hZ =
      Hc.opC (BanachUltrapower.ultraCLM (𝒰 := 𝒰) B₁ hB₁) +
        Complex.I • Hc.opC (BanachUltrapower.ultraCLM (𝒰 := 𝒰) B₂ hB₂) := by
  unfold ultraCLMC
  have h1 : (fun n => opCRe (Hc.opC (B₁ n) + Complex.I • Hc.opC (B₂ n))) = B₁ :=
    funext fun n => opCRe_opC_add_I (B₁ n) (B₂ n)
  have h2 : (fun n => opCIm (Hc.opC (B₁ n) + Complex.I • Hc.opC (B₂ n))) = B₂ :=
    funext fun n => opCIm_opC_add_I (B₁ n) (B₂ n)
  congr 1
  · congr 1; apply ContinuousLinearMap.ext; intro a
    induction a using BanachUltrapower.ind with | _ x =>
    simp only [BanachUltrapower.ultraCLM_mk]; congr 1; ext n; exact congrFun h1 n |> fun h => congrArg (· (x.seq n)) h
  · congr 2; apply ContinuousLinearMap.ext; intro a
    induction a using BanachUltrapower.ind with | _ x =>
    simp only [BanachUltrapower.ultraCLM_mk]; congr 1; ext n; exact congrFun h2 n |> fun h => congrArg (· (x.seq n)) h

theorem ultraCLMC_add (𝒰 : Ultrafilter ℕ) (S T : ℕ → Hc H →L[ℂ] Hc H)
    (hS : ∃ C, 0 ≤ C ∧ ∀ n, ‖S n‖ ≤ C) (hT : ∃ C, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C)
    (hST : ∃ C, 0 ≤ C ∧ ∀ n, ‖S n + T n‖ ≤ C) :
    ultraCLMC 𝒰 (fun n => S n + T n) hST = ultraCLMC 𝒰 S hS + ultraCLMC 𝒰 T hT := by
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  induction a using BanachUltrapower.ind with | _ x =>
  induction b using BanachUltrapower.ind with | _ y =>
  rw [add_apply, ultraCLMC_apply, ultraCLMC_apply, ultraCLMC_apply]
  apply Hc.ext <;> congr 1

theorem ultraCLMC_sub (𝒰 : Ultrafilter ℕ) (S T : ℕ → Hc H →L[ℂ] Hc H)
    (hS : ∃ C, 0 ≤ C ∧ ∀ n, ‖S n‖ ≤ C) (hT : ∃ C, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C)
    (hST : ∃ C, 0 ≤ C ∧ ∀ n, ‖S n - T n‖ ≤ C) :
    ultraCLMC 𝒰 (fun n => S n - T n) hST = ultraCLMC 𝒰 S hS - ultraCLMC 𝒰 T hT := by
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  induction a using BanachUltrapower.ind with | _ x =>
  induction b using BanachUltrapower.ind with | _ y =>
  rw [sub_apply, ultraCLMC_apply, ultraCLMC_apply, ultraCLMC_apply]
  apply Hc.ext <;> congr 1

theorem ultraCLMC_smul (𝒰 : Ultrafilter ℕ) (c : ℂ) (T : ℕ → Hc H →L[ℂ] Hc H)
    (hT : ∃ C, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) (hcT : ∃ C, 0 ≤ C ∧ ∀ n, ‖c • T n‖ ≤ C) :
    ultraCLMC 𝒰 (fun n => c • T n) hcT = c • ultraCLMC 𝒰 T hT := by
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  induction a using BanachUltrapower.ind with | _ x =>
  induction b using BanachUltrapower.ind with | _ y =>
  rw [smul_apply, ultraCLMC_apply, ultraCLMC_apply]
  apply Hc.ext
  · change BanachUltrapower.mk _ = c.re • BanachUltrapower.mk _ - c.im • BanachUltrapower.mk _
    rw [← BanachUltrapower.mk_smul, ← BanachUltrapower.mk_smul, ← BanachUltrapower.mk_sub]
    congr 1
  · change BanachUltrapower.mk _ = c.im • BanachUltrapower.mk _ + c.re • BanachUltrapower.mk _
    rw [← BanachUltrapower.mk_smul, ← BanachUltrapower.mk_smul, ← BanachUltrapower.mk_add]
    congr 1

theorem ultraCLMC_mul (𝒰 : Ultrafilter ℕ) (S T : ℕ → Hc H →L[ℂ] Hc H)
    (hS : ∃ C, 0 ≤ C ∧ ∀ n, ‖S n‖ ≤ C) (hT : ∃ C, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C)
    (hST : ∃ C, 0 ≤ C ∧ ∀ n, ‖S n * T n‖ ≤ C) :
    ultraCLMC 𝒰 (fun n => S n * T n) hST = ultraCLMC 𝒰 S hS * ultraCLMC 𝒰 T hT := by
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  induction a using BanachUltrapower.ind with | _ x =>
  induction b using BanachUltrapower.ind with | _ y =>
  rw [mul_apply_eq_comp, ultraCLMC_apply, ultraCLMC_apply, ultraCLMC_apply]
  rfl

theorem ultraCLMC_one (𝒰 : Ultrafilter ℕ) :
    ultraCLMC 𝒰 (fun _ => (1 : Hc H →L[ℂ] Hc H))
      ⟨1, zero_le_one, fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp⟩ = 1 := by
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  induction a using BanachUltrapower.ind with | _ x =>
  induction b using BanachUltrapower.ind with | _ y =>
  rw [ultraCLMC_apply]; rfl

theorem ultraCLMC_zero (𝒰 : Ultrafilter ℕ) :
    ultraCLMC 𝒰 (fun _ => (0 : Hc H →L[ℂ] Hc H)) ⟨0, le_rfl, fun _ => by simp⟩ = 0 := by
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  induction a using BanachUltrapower.ind with | _ x =>
  induction b using BanachUltrapower.ind with | _ y =>
  rw [ultraCLMC_apply]; apply Hc.ext <;> exact BanachUltrapower.mk_zero

theorem ultraCLMC_adjoint [CompleteSpace H] (𝒰 : Ultrafilter ℕ) (T : ℕ → Hc H →L[ℂ] Hc H)
    (hT : ∃ C, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) :
    letI := ultrapowerInnerProductSpace (H := H) 𝒰
    (ultraCLMC 𝒰 T hT)† =
      ultraCLMC 𝒰 (fun n => (T n)†)
        (by obtain ⟨C, hC, hb⟩ := hT
            exact ⟨C, hC, fun n => by rw [ContinuousLinearMap.adjoint.norm_map]; exact hb n⟩) := by
  unfold ultraCLMC
  rw [map_add, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I]
  erw [Hc.opC_adjoint, Hc.opC_adjoint, ultraCLM_adjoint, ultraCLM_adjoint]
  have hdec : ∀ n, opCRe ((T n)†) = (opCRe (T n))† ∧ opCIm ((T n)†) = -((opCIm (T n))†) := fun n => by
    have hEq : (T n)† = Hc.opC ((opCRe (T n))†) + Complex.I • Hc.opC (-((opCIm (T n))†)) := by
      conv_lhs => rw [eq_opC_re_add_I_im (T n)]
      rw [map_add, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I,
        Hc.opC_adjoint, Hc.opC_adjoint, show Hc.opC (-((opCIm (T n))†)) = -Hc.opC ((opCIm (T n))†) by
          rw [show -((opCIm (T n))†) = (-1 : ℝ) • ((opCIm (T n))†) by simp, Hc.opC_smul]; simp]
      simp [neg_smul, smul_neg]
    exact ⟨by rw [hEq, opCRe_opC_add_I], by rw [hEq, opCIm_opC_add_I]⟩
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  induction a using BanachUltrapower.ind with | _ x =>
  induction b using BanachUltrapower.ind with | _ y =>
  apply Hc.ext
  · change BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => (opCRe (T n))†) _ (BanachUltrapower.mk x) +
      ((-Complex.I).re • _ - (-Complex.I).im • BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => (opCIm (T n))†) _ (BanachUltrapower.mk y)) =
      BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opCRe ((T n)†)) _ (BanachUltrapower.mk x) +
      (Complex.I.re • _ - Complex.I.im • BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opCIm ((T n)†)) _ (BanachUltrapower.mk y))
    simp only [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero,
      zero_smul, one_smul, neg_smul, zero_sub, neg_neg]
    erw [BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk,
      BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk]
    rw [← BanachUltrapower.mk_neg, ← BanachUltrapower.mk_add, ← BanachUltrapower.mk_add]
    congr 1; ext n
    change ((opCRe (T n))†) (x.seq n) + ((opCIm (T n))†) (y.seq n) =
      opCRe ((T n)†) (x.seq n) + -(opCIm ((T n)†) (y.seq n))
    simp [(hdec n).1, (hdec n).2]
  · change BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => (opCRe (T n))†) _ (BanachUltrapower.mk y) +
      ((-Complex.I).im • BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => (opCIm (T n))†) _ (BanachUltrapower.mk x) +
       (-Complex.I).re • _) =
      BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opCRe ((T n)†)) _ (BanachUltrapower.mk y) +
      (Complex.I.im • BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opCIm ((T n)†)) _ (BanachUltrapower.mk x) +
       Complex.I.re • _)
    simp only [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero,
      zero_smul, one_smul, neg_smul, add_zero]
    erw [BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk,
      BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk]
    rw [← BanachUltrapower.mk_neg, ← BanachUltrapower.mk_add, ← BanachUltrapower.mk_add]
    congr 1; ext n
    change ((opCRe (T n))†) (y.seq n) + -(((opCIm (T n))†) (x.seq n)) =
      opCRe ((T n)†) (y.seq n) + opCIm ((T n)†) (x.seq n)
    simp [(hdec n).1, (hdec n).2]

private theorem ultraCLMC_mul_eq (𝒰 : Ultrafilter ℕ) (S T : ℕ → Hc H →L[ℂ] Hc H)
    (hS : ∃ C, 0 ≤ C ∧ ∀ n, ‖S n‖ ≤ C) (hT : ∃ C, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) :
    ultraCLMC 𝒰 S hS * ultraCLMC 𝒰 T hT =
      ultraCLMC 𝒰 (fun n => S n * T n)
        (by obtain ⟨Cs, hCs, hbs⟩ := hS; obtain ⟨Ct, hCt, hbt⟩ := hT
            exact ⟨Cs * Ct, mul_nonneg hCs hCt, fun n =>
              (norm_mul_le _ _).trans (mul_le_mul (hbs n) (hbt n) (norm_nonneg _) hCs)⟩) :=
  (ultraCLMC_mul 𝒰 S T hS hT _).symm

private theorem ultraCLMC_add_eq (𝒰 : Ultrafilter ℕ) (S T : ℕ → Hc H →L[ℂ] Hc H)
    (hS : ∃ C, 0 ≤ C ∧ ∀ n, ‖S n‖ ≤ C) (hT : ∃ C, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) :
    ultraCLMC 𝒰 S hS + ultraCLMC 𝒰 T hT =
      ultraCLMC 𝒰 (fun n => S n + T n)
        (by obtain ⟨Cs, hCs, hbs⟩ := hS; obtain ⟨Ct, hCt, hbt⟩ := hT
            exact ⟨Cs + Ct, add_nonneg hCs hCt, fun n =>
              (norm_add_le _ _).trans (add_le_add (hbs n) (hbt n))⟩) :=
  (ultraCLMC_add 𝒰 S T hS hT _).symm

private theorem ultraCLMC_sub_eq (𝒰 : Ultrafilter ℕ) (S T : ℕ → Hc H →L[ℂ] Hc H)
    (hS : ∃ C, 0 ≤ C ∧ ∀ n, ‖S n‖ ≤ C) (hT : ∃ C, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) :
    ultraCLMC 𝒰 S hS - ultraCLMC 𝒰 T hT =
      ultraCLMC 𝒰 (fun n => S n - T n)
        (by obtain ⟨Cs, hCs, hbs⟩ := hS; obtain ⟨Ct, hCt, hbt⟩ := hT
            exact ⟨Cs + Ct, add_nonneg hCs hCt, fun n =>
              (norm_sub_le _ _).trans (add_le_add (hbs n) (hbt n))⟩) :=
  (ultraCLMC_sub 𝒰 S T hS hT _).symm

private theorem ultraCLMC_congr (𝒰 : Ultrafilter ℕ) {S T : ℕ → Hc H →L[ℂ] Hc H}
    (hS : ∃ C, 0 ≤ C ∧ ∀ n, ‖S n‖ ≤ C) (hT : ∃ C, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C)
    (h : ∀ n, S n = T n) :
    ultraCLMC 𝒰 S hS = ultraCLMC 𝒰 T hT := by
  have hfn : S = T := funext h
  subst hfn; rfl

private theorem tendsto_norm_sq_ultraCLMC_apply (𝒰 : Ultrafilter ℕ) (Z : ℕ → Hc H →L[ℂ] Hc H)
    (hZ : ∃ C, 0 ≤ C ∧ ∀ n, ‖Z n‖ ≤ C) (x y : BoundedSeq H) :
    Tendsto (fun n => ‖Z n ⟨x.seq n, y.seq n⟩‖ ^ 2) (𝒰 : Filter ℕ)
      (𝓝 (‖ultraCLMC 𝒰 Z hZ ⟨BanachUltrapower.mk x, BanachUltrapower.mk y⟩‖ ^ 2)) := by
  obtain ⟨C, hC, hZb⟩ := hZ
  obtain ⟨Cx, hCx, hbx⟩ := x.bdd
  obtain ⟨Cy, hCy, hby⟩ := y.bdd
  have harg_le : ∀ n, ‖(⟨x.seq n, y.seq n⟩ : Hc H)‖ ≤ Cx + Cy := fun n => by
    have hsq := Hc.norm_sq_eq (⟨x.seq n, y.seq n⟩ : Hc H)
    have h1 : ‖x.seq n‖ ^ 2 ≤ Cx ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbx n) 2
    have h2 : ‖y.seq n‖ ^ 2 ≤ Cy ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hby n) 2
    nlinarith [norm_nonneg (⟨x.seq n, y.seq n⟩ : Hc H)]
  let reS : BoundedSeq H := ⟨fun n => (Z n ⟨x.seq n, y.seq n⟩).re,
    ⟨C * (Cx + Cy), mul_nonneg hC (add_nonneg hCx hCy), fun n => by
      have hre : ‖(Z n ⟨x.seq n, y.seq n⟩).re‖ ≤ ‖Z n ⟨x.seq n, y.seq n⟩‖ := by
        have := Hc.norm_sq_eq (Z n ⟨x.seq n, y.seq n⟩)
        nlinarith [norm_nonneg (Z n ⟨x.seq n, y.seq n⟩).re,
          norm_nonneg (Z n ⟨x.seq n, y.seq n⟩).im, norm_nonneg (Z n ⟨x.seq n, y.seq n⟩)]
      exact hre.trans (((Z n).le_opNorm _).trans
        (mul_le_mul (hZb n) (harg_le n) (norm_nonneg _) hC))⟩⟩
  let imS : BoundedSeq H := ⟨fun n => (Z n ⟨x.seq n, y.seq n⟩).im,
    ⟨C * (Cx + Cy), mul_nonneg hC (add_nonneg hCx hCy), fun n => by
      have him : ‖(Z n ⟨x.seq n, y.seq n⟩).im‖ ≤ ‖Z n ⟨x.seq n, y.seq n⟩‖ := by
        have := Hc.norm_sq_eq (Z n ⟨x.seq n, y.seq n⟩)
        nlinarith [norm_nonneg (Z n ⟨x.seq n, y.seq n⟩).re,
          norm_nonneg (Z n ⟨x.seq n, y.seq n⟩).im, norm_nonneg (Z n ⟨x.seq n, y.seq n⟩)]
      exact him.trans (((Z n).le_opNorm _).trans
        (mul_le_mul (hZb n) (harg_le n) (norm_nonneg _) hC))⟩⟩
  rw [ultraCLMC_apply]
  have h1 := ((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) reS).pow 2).add
    ((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) imS).pow 2)
  rw [← Hc.norm_sq_eq ⟨BanachUltrapower.mk reS, BanachUltrapower.mk imS⟩] at h1
  exact h1.congr fun n => (Hc.norm_sq_eq _).symm

theorem tendsto_norm_ultraCLMC (𝒰 : Ultrafilter ℕ) (Z : ℕ → Hc H →L[ℂ] Hc H)
    (hZ : ∃ C, 0 ≤ C ∧ ∀ n, ‖Z n‖ ≤ C) :
    letI := ultrapowerInnerProductSpace (H := H) 𝒰
    Tendsto (fun n => ‖Z n‖) (𝒰 : Filter ℕ) (𝓝 ‖ultraCLMC 𝒰 Z hZ‖) := by
  obtain ⟨C, hC, hZb⟩ := hZ
  have hcomp : (𝒰.map (fun n => ‖Z n‖) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 C) := by
    rw [Filter.le_principal_iff]
    exact Filter.eventually_map.2 (Eventually.of_forall fun n => ⟨norm_nonneg _, hZb n⟩)
  obtain ⟨L, hLmem, hL⟩ := isCompact_Icc.ultrafilter_le_nhds _ hcomp
  have hL_tend : Tendsto (fun n => ‖Z n‖) (𝒰 : Filter ℕ) (𝓝 L) := hL
  have hle : ‖ultraCLMC 𝒰 Z ⟨C, hC, hZb⟩‖ ≤ L := by
    refine ContinuousLinearMap.opNorm_le_bound _ hLmem.1 fun z => ?_
    rcases z with ⟨a, b⟩
    induction a using BanachUltrapower.ind with | _ x =>
    induction b using BanachUltrapower.ind with | _ y =>
    have hlhs := tendsto_norm_sq_ultraCLMC_apply 𝒰 Z ⟨C, hC, hZb⟩ x y
    have hrhs : Tendsto (fun n => (‖Z n‖ * ‖(⟨x.seq n, y.seq n⟩ : Hc H)‖) ^ 2) (𝒰 : Filter ℕ)
        (𝓝 ((L * ‖(⟨BanachUltrapower.mk x, BanachUltrapower.mk y⟩ : Hc (BanachUltrapower H 𝒰))‖) ^ 2)) := by
      have harg : Tendsto (fun n => ‖(⟨x.seq n, y.seq n⟩ : Hc H)‖ ^ 2) (𝒰 : Filter ℕ)
          (𝓝 (‖(⟨BanachUltrapower.mk x, BanachUltrapower.mk y⟩ : Hc (BanachUltrapower H 𝒰))‖ ^ 2)) := by
        have h1 := ((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) x).pow 2).add
          ((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) y).pow 2)
        rw [← Hc.norm_sq_eq (⟨BanachUltrapower.mk x, BanachUltrapower.mk y⟩ : Hc (BanachUltrapower H 𝒰))] at h1
        exact h1.congr fun n => (Hc.norm_sq_eq _).symm
      have hmul := (hL_tend.pow 2).mul harg
      simpa [mul_pow] using hmul
    have hsq := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n =>
      pow_le_pow_left₀ (norm_nonneg _) ((Z n).le_opNorm _) 2)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hLmem.1 (norm_nonneg _))).1 hsq
  have hge : L ≤ ‖ultraCLMC 𝒰 Z ⟨C, hC, hZb⟩‖ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpick : ∀ n : ℕ, ∃ z : Hc H, ‖z‖ ≤ 1 ∧ ‖Z n‖ - ε ≤ ‖Z n z‖ := fun n => by
      by_contra h; push Not at h
      have hle' : ‖Z n‖ ≤ max 0 (‖Z n‖ - ε) :=
        ContinuousLinearMap.opNorm_le_bound _ (le_max_left _ _) fun v => by
          by_cases hv : v = 0
          · subst hv; simp
          have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
          have hu : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ ≤ 1 := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hvpos,
              inv_mul_cancel₀ hvpos.ne']
          have hlt := (h _ hu).le.trans (le_max_right 0 _)
          rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
            abs_of_pos hvpos] at hlt
          have hmul := mul_le_mul_of_nonneg_right hlt hvpos.le
          rw [mul_comm (‖v‖⁻¹) _, mul_assoc, inv_mul_cancel₀ hvpos.ne', mul_one] at hmul
          exact hmul
      rcases le_max_iff.1 hle' with h0 | h2
      · have hZn0 : Z n = 0 := norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _))
        have := h 0 (by simp); simp [hZn0] at this; linarith
      · linarith
    choose zn hzn1 hzn_ge using hpick
    let xb : BoundedSeq H := ⟨fun n => (zn n).re, 1, zero_le_one, fun n => by
      have hsq := Hc.norm_sq_eq (zn n)
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by nlinarith [hzn1 n, norm_nonneg (zn n), sq_nonneg ‖(zn n).im‖])⟩
    let yb : BoundedSeq H := ⟨fun n => (zn n).im, 1, zero_le_one, fun n => by
      have hsq := Hc.norm_sq_eq (zn n)
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by nlinarith [hzn1 n, norm_nonneg (zn n), sq_nonneg ‖(zn n).re‖])⟩
    let w : Hc (BanachUltrapower H 𝒰) := ⟨BanachUltrapower.mk xb, BanachUltrapower.mk yb⟩
    have hw1 : ‖w‖ ≤ 1 := by
      have h1 := ((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) xb).pow 2).add
        ((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) yb).pow 2)
      rw [← Hc.norm_sq_eq w] at h1
      have hle1 : ‖w‖ ^ 2 ≤ 1 ^ 2 := le_of_tendsto h1 (Eventually.of_forall fun n => by
        rw [← Hc.norm_sq_eq (zn n)]; exact pow_le_pow_left₀ (norm_nonneg _) (hzn1 n) 2)
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 hle1
    have hlim_img : Tendsto (fun n => ‖Z n (zn n)‖) (𝒰 : Filter ℕ)
        (𝓝 ‖ultraCLMC 𝒰 Z ⟨C, hC, hZb⟩ w‖) := by
      have hsq := (tendsto_norm_sq_ultraCLMC_apply 𝒰 Z ⟨C, hC, hZb⟩ xb yb).sqrt
      rw [Real.sqrt_sq (norm_nonneg _)] at hsq
      exact hsq.congr fun n => Real.sqrt_sq (norm_nonneg _)
    have hL_ge : L - ε ≤ ‖ultraCLMC 𝒰 Z ⟨C, hC, hZb⟩ w‖ :=
      le_of_tendsto_of_tendsto (hL_tend.sub (tendsto_const_nhds (x := ε))) hlim_img (Eventually.of_forall hzn_ge)
    have hbound := ((ultraCLMC 𝒰 Z ⟨C, hC, hZb⟩).le_opNorm w).trans
      (mul_le_of_le_one_right (norm_nonneg _) hw1)
    linarith
  rw [le_antisymm hle hge]
  exact hL_tend

/-- **Self-adjoint ultrapower norm attainment:** along any nonprincipal ultrafilter `𝒰 ≤ atTop`,
the complexified ultraproduct `H_U = ultraCLMC 𝒰 Hn hHn` of a bounded sequence of self-adjoint
operators attains `+‖H_U‖` or `-‖H_U‖` as an exact eigenvalue whenever `H_U ≠ 0`. -/
theorem exists_exact_eigvec_norm_ultraCLMC [CompleteSpace H] (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (Hn : ℕ → Hc H →L[ℂ] Hc H) (hHn : ∃ C, 0 ≤ C ∧ ∀ n, ‖Hn n‖ ≤ C)
    (hsa : ∀ n, (Hn n)† = Hn n) :
    letI := ultrapowerInnerProductSpace (H := H) 𝒰
    ultraCLMC 𝒰 Hn hHn ≠ 0 →
    ∃ w : Hc (BanachUltrapower H 𝒰), w ≠ 0 ∧
      (ultraCLMC 𝒰 Hn hHn w = ((‖ultraCLMC 𝒰 Hn hHn‖ : ℝ) : ℂ) • w ∨
       ultraCLMC 𝒰 Hn hHn w = ((-(‖ultraCLMC 𝒰 Hn hHn‖ : ℝ)) : ℂ) • w) := by
  let := ultrapowerInnerProductSpace (H := H) 𝒰
  intro hne
  set L : ℝ := ‖ultraCLMC 𝒰 Hn hHn‖
  have hLpos : 0 < L := norm_pos_iff.2 hne
  have hL_tend : Tendsto (fun n => ‖Hn n‖) (𝒰 : Filter ℕ) (𝓝 L) :=
    tendsto_norm_ultraCLMC 𝒰 Hn hHn
  -- For every self-adjoint `T`, `∀ ε > 0`, `∃ z`, `‖z‖ = 1` and `|Re⟪T z, z⟫| ≥ ‖T‖ - ε` (when `T ≠ 0`).
  have hray : ∀ (T : Hc H →L[ℂ] Hc H), T† = T → T ≠ 0 → ∀ ε > (0 : ℝ),
      ∃ z : Hc H, ‖z‖ = 1 ∧ ‖T‖ - ε ≤ |RCLike.re ⟪T z, z⟫_ℂ| := by
    intro T hTsa hTne ε hε
    by_contra h; push Not at h
    set M : ℝ := max 0 (‖T‖ - ε)
    have hMnn : 0 ≤ M := le_max_left _ _
    have hquad : ∀ v : Hc H, |RCLike.re ⟪T v, v⟫_ℂ| ≤ M * ‖v‖ ^ 2 := fun v => by
      by_cases hv : v = 0
      · subst hv; simp
      have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
      let u : Hc H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hu1 : ‖u‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hvpos,
          inv_mul_cancel₀ hvpos.ne']
      have hlt : |RCLike.re ⟪T u, u⟫_ℂ| ≤ M := (h u hu1).le.trans (le_max_right 0 _)
      have hsc : RCLike.re ⟪T u, u⟫_ℂ = ‖v‖⁻¹ ^ 2 * RCLike.re ⟪T v, v⟫_ℂ := by
        change RCLike.re ⟪T (((‖v‖⁻¹ : ℝ) : ℂ) • v), ((‖v‖⁻¹ : ℝ) : ℂ) • v⟫_ℂ = _
        rw [map_smul, inner_smul_left, inner_smul_right]
        simp only [Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, RCLike.re_to_complex,
          Complex.re_ofReal_mul, sq]
      rw [hsc, abs_mul, abs_of_nonneg (sq_nonneg _)] at hlt
      have hmul := mul_le_mul_of_nonneg_left hlt (sq_nonneg ‖v‖)
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hvpos.ne', one_pow, one_mul, mul_comm (‖v‖ ^ 2) M] at hmul
      exact hmul
    have hT_le : ‖T‖ ≤ M := ContinuousLinearMap.opNorm_le_bound T hMnn fun v => by
      by_cases hTv : T v = 0
      · rw [hTv, norm_zero]; positivity
      have hTvpos : 0 < ‖T v‖ := norm_pos_iff.2 hTv
      have hvpos : 0 < ‖v‖ := by
        by_contra h0; have : v = 0 := norm_eq_zero.1 (le_antisymm (not_lt.1 h0) (norm_nonneg _))
        subst this; exact hTv (map_zero T)
      let a : Hc H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      let b : Hc H := ((‖T v‖⁻¹ : ℝ) : ℂ) • T v
      have ha1 : ‖a‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hvpos,
          inv_mul_cancel₀ hvpos.ne']
      have hb1 : ‖b‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hTvpos,
          inv_mul_cancel₀ hTvpos.ne']
      -- Polarization: `4 Re⟪T a, b⟫ = Re⟪T(a+b), a+b⟫ - Re⟪T(a-b), a-b⟫`.
      have hpol : 4 * RCLike.re ⟪T a, b⟫_ℂ =
          RCLike.re ⟪T (a + b), a + b⟫_ℂ - RCLike.re ⟪T (a - b), a - b⟫_ℂ := by
        have hsym : RCLike.re ⟪T b, a⟫_ℂ = RCLike.re ⟪T a, b⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, hTsa,
            ← inner_conj_symm (T a) b]
          simp only [RCLike.re_to_complex, Complex.conj_re]
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right, map_add, map_sub, hsym]
        ring
      have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 4 := by
        have h := parallelogram_law_with_norm ℂ a b
        rw [ha1, hb1] at h; nlinarith [sq ‖a + b‖, sq ‖a - b‖]
      have hre_le : RCLike.re ⟪T a, b⟫_ℂ ≤ M := by
        have h1 := (abs_le.1 (hquad (a + b))).2
        have h2 := (abs_le.1 (hquad (a - b))).1
        nlinarith
      have hval : RCLike.re ⟪T a, b⟫_ℂ = ‖T v‖ / ‖v‖ := by
        change RCLike.re ⟪T (((‖v‖⁻¹ : ℝ) : ℂ) • v), ((‖T v‖⁻¹ : ℝ) : ℂ) • T v⟫_ℂ = ‖T v‖ / ‖v‖
        rw [map_smul, inner_smul_left, inner_smul_right, inner_self_eq_ofReal_norm_sq (T v)]
        simp only [Complex.conj_ofReal, RCLike.re_to_complex, ← Complex.ofReal_mul, Complex.ofReal_re]
        field_simp [hvpos.ne', hTvpos.ne']
      rw [hval, div_le_iff₀ hvpos] at hre_le
      exact hre_le
    rcases le_max_iff.1 hT_le with h0 | h2
    · exact hTne (norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _)))
    · linarith
  -- Choose `zn` with `‖zn‖ = 1` (for `Hn n ≠ 0`) and `|Re⟪Hn n zn, zn⟫| ≥ ‖Hn n‖ - 1/(n+1)^2`.
  have hnonz_ev : ∀ᶠ n in (𝒰 : Filter ℕ), Hn n ≠ 0 := by
    filter_upwards [hL_tend.eventually (lt_mem_nhds hLpos)] with n hn
    exact norm_pos_iff.1 hn
  have hpick : ∀ n : ℕ, ∃ z : Hc H, (Hn n ≠ 0 → ‖z‖ = 1 ∧
      ‖Hn n‖ - 1 / ((n : ℝ) + 1) ^ 2 ≤ |RCLike.re ⟪Hn n z, z⟫_ℂ|) ∧ ‖z‖ ≤ 1 := fun n => by
    by_cases h0 : Hn n = 0
    · exact ⟨0, fun h => (h h0).elim, by simp⟩
    · obtain ⟨z, hz1, hzge⟩ := hray (Hn n) (hsa n) h0 (1 / ((n : ℝ) + 1) ^ 2) (by positivity)
      exact ⟨z, fun _ => ⟨hz1, hzge⟩, hz1.le⟩
  choose zn hzn_prop hzn_le using hpick
  let sgn : ℕ → ℝ := fun n => if 0 ≤ RCLike.re ⟪Hn n (zn n), zn n⟫_ℂ then 1 else -1
  have hdiff_sq : ∀ᶠ n in (𝒰 : Filter ℕ),
      ‖Hn n (zn n) - (((sgn n * ‖Hn n‖ : ℝ) : ℂ)) • zn n‖ ^ 2 ≤
        2 * ‖Hn n‖ / ((n : ℝ) + 1) ^ 2 := by
    filter_upwards [hnonz_ev] with n hn
    obtain ⟨hz1, hzge⟩ := (hzn_prop n) hn
    have hsn_sq : (sgn n) ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsn_re : sgn n * RCLike.re ⟪Hn n (zn n), zn n⟫_ℂ = |RCLike.re ⟪Hn n (zn n), zn n⟫_ℂ| := by
      dsimp [sgn]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.1 h)]
    have hexp : ‖Hn n (zn n) - (((sgn n * ‖Hn n‖ : ℝ) : ℂ)) • zn n‖ ^ 2 =
        ‖Hn n (zn n)‖ ^ 2 - 2 * (sgn n * ‖Hn n‖) * RCLike.re ⟪Hn n (zn n), zn n⟫_ℂ +
          (sgn n * ‖Hn n‖) ^ 2 * ‖zn n‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
      ring
    have hnorm_le : ‖Hn n (zn n)‖ ^ 2 ≤ ‖Hn n‖ ^ 2 := by
      have := (Hn n).le_opNorm (zn n); rw [hz1, mul_one] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    rw [hexp, hz1, one_pow, mul_one, mul_pow, hsn_sq, one_mul]
    have hprod : (sgn n * ‖Hn n‖) * RCLike.re ⟪Hn n (zn n), zn n⟫_ℂ =
        ‖Hn n‖ * |RCLike.re ⟪Hn n (zn n), zn n⟫_ℂ| := by
      rw [mul_comm (sgn n) ‖Hn n‖, mul_assoc, hsn_re]
    rw [mul_assoc 2, hprod]
    have hmul : ‖Hn n‖ * (‖Hn n‖ - 1 / ((n : ℝ) + 1) ^ 2) ≤ ‖Hn n‖ * |RCLike.re ⟪Hn n (zn n), zn n⟫_ℂ| :=
      mul_le_mul_of_nonneg_left hzge (norm_nonneg _)
    have : 2 * ‖Hn n‖ / ((n : ℝ) + 1) ^ 2 = 2 * (‖Hn n‖ * (1 / ((n : ℝ) + 1) ^ 2)) := by ring
    linarith
  let xb : BoundedSeq H := ⟨fun n => (zn n).re, 1, zero_le_one, fun n => by
    have hsq := Hc.norm_sq_eq (zn n)
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by nlinarith [hzn_le n, norm_nonneg (zn n), sq_nonneg ‖(zn n).im‖])⟩
  let yb : BoundedSeq H := ⟨fun n => (zn n).im, 1, zero_le_one, fun n => by
    have hsq := Hc.norm_sq_eq (zn n)
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by nlinarith [hzn_le n, norm_nonneg (zn n), sq_nonneg ‖(zn n).re‖])⟩
  let w : Hc (BanachUltrapower H 𝒰) := ⟨BanachUltrapower.mk xb, BanachUltrapower.mk yb⟩
  have hw1 : ‖w‖ = 1 := by
    have h1 := ((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) xb).pow 2).add
      ((BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) yb).pow 2)
    rw [← Hc.norm_sq_eq w] at h1
    have h1' : Tendsto (fun n => ‖zn n‖ ^ 2) (𝒰 : Filter ℕ) (𝓝 (‖w‖ ^ 2)) :=
      h1.congr fun n => (Hc.norm_sq_eq _).symm
    have hconst : Tendsto (fun n => ‖zn n‖ ^ 2) (𝒰 : Filter ℕ) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hnonz_ev] with n hn; rw [((hzn_prop n) hn).1, one_pow]
    have hsq1 : ‖w‖ ^ 2 = 1 := tendsto_nhds_unique h1' hconst
    nlinarith [norm_nonneg w]
  have hw_ne : w ≠ 0 := by intro h; rw [h, norm_zero] at hw1; norm_num at hw1
  -- By ultrafilter 2-coloring, either `sgn n = 1` eventually or `sgn n = -1` eventually.
  have hdich : (∀ᶠ n in (𝒰 : Filter ℕ), sgn n = 1) ∨ (∀ᶠ n in (𝒰 : Filter ℕ), sgn n = -1) := by
    have huniv : {n : ℕ | sgn n = 1} ∪ {n : ℕ | sgn n = -1} = Set.univ := by
      ext n; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, sgn]
      split_ifs <;> simp
    have hmem : ({n : ℕ | sgn n = 1} ∪ {n : ℕ | sgn n = -1}) ∈ 𝒰 := by rw [huniv]; exact Filter.univ_mem
    exact Ultrafilter.union_mem_iff.1 hmem
  have hzero_rhs : Tendsto (fun n : ℕ => 2 * ‖Hn n‖ / ((n : ℝ) + 1) ^ 2) (𝒰 : Filter ℕ) (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) (𝒰 : Filter ℕ) (𝓝 0) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left h𝒰).pow 2
    have h2 := (tendsto_const_nhds (x := (2 : ℝ)) |>.mul hL_tend).mul h1
    simpa [div_eq_mul_inv, one_div, inv_pow, mul_zero] using h2
  refine ⟨w, hw_ne, ?_⟩
  rcases hdich with hpos | hneg
  · left
    suffices h0 : ‖ultraCLMC 𝒰 Hn hHn w - ((L : ℝ) : ℂ) • w‖ ^ 2 = 0 by
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h0))
    have hlim_sub : Tendsto (fun n => ‖Hn n (zn n) - ((L : ℝ) : ℂ) • zn n‖ ^ 2) (𝒰 : Filter ℕ)
        (𝓝 (‖ultraCLMC 𝒰 Hn hHn w - ((L : ℝ) : ℂ) • w‖ ^ 2)) := by
      have hEq : ultraCLMC 𝒰 Hn hHn w - ((L : ℝ) : ℂ) • w =
          ultraCLMC 𝒰 (fun n => Hn n - ((L : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H))
            (by obtain ⟨C, hC, hb⟩ := hHn
                exact ⟨C + |L|, add_nonneg hC (abs_nonneg _), fun n =>
                  (norm_sub_le _ _).trans (add_le_add (hb n) (by
                    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
                    exact mul_le_of_le_one_right (abs_nonneg _)
                      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp)))⟩) w := by
        have hLb : ∃ C, 0 ≤ C ∧ ∀ _n : ℕ, ‖((L : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H)‖ ≤ C :=
          ⟨|L|, abs_nonneg _, fun _ => by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp)⟩
        rw [ultraCLMC_sub _ _ _ hHn hLb,
          ultraCLMC_smul _ _ _ ⟨1, zero_le_one, fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp⟩,
          ultraCLMC_one]
        rfl
      rw [hEq]; dsimp [w]
      exact (tendsto_norm_sq_ultraCLMC_apply 𝒰
        (fun n => Hn n - ((L : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H)) _ xb yb).congr fun _ => rfl
    have hlim0 : Tendsto (fun n => ‖Hn n (zn n) - ((L : ℝ) : ℂ) • zn n‖ ^ 2) (𝒰 : Filter ℕ) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _) ?_
        (by
          have hsq : Tendsto (fun n => 2 * (2 * ‖Hn n‖ / ((n : ℝ) + 1) ^ 2) + 2 * (‖Hn n‖ - L) ^ 2)
              (𝒰 : Filter ℕ) (𝓝 0) := by
            have hsub := ((hL_tend.sub (tendsto_const_nhds (x := L))).pow 2).const_mul (2 : ℝ)
            simpa using (hzero_rhs.const_mul (2 : ℝ)).add hsub
          exact hsq)
      filter_upwards [hpos, hdiff_sq] with n hsn hd
      rw [hsn, one_mul] at hd
      have htri : ‖Hn n (zn n) - ((L : ℝ) : ℂ) • zn n‖ ≤
          ‖Hn n (zn n) - ((‖Hn n‖ : ℝ) : ℂ) • zn n‖ + |‖Hn n‖ - L| := by
        have hEq : Hn n (zn n) - ((L : ℝ) : ℂ) • zn n =
            (Hn n (zn n) - ((‖Hn n‖ : ℝ) : ℂ) • zn n) + (((‖Hn n‖ - L : ℝ) : ℂ)) • zn n := by
          push_cast; rw [sub_smul]; abel
        rw [hEq]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hzn_le n)
      have hsq_le : ‖Hn n (zn n) - ((L : ℝ) : ℂ) • zn n‖ ^ 2 ≤
          2 * ‖Hn n (zn n) - ((‖Hn n‖ : ℝ) : ℂ) • zn n‖ ^ 2 + 2 * (‖Hn n‖ - L) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖Hn n (zn n) - ((‖Hn n‖ : ℝ) : ℂ) • zn n‖ - |‖Hn n‖ - L|), sq_abs (‖Hn n‖ - L)]
      linarith
    exact tendsto_nhds_unique hlim_sub hlim0
  · right
    suffices h0 : ‖ultraCLMC 𝒰 Hn hHn w - ((-L : ℝ) : ℂ) • w‖ ^ 2 = 0 by
      simpa [Complex.ofReal_neg] using sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h0))
    have hlim_sub : Tendsto (fun n => ‖Hn n (zn n) - ((-L : ℝ) : ℂ) • zn n‖ ^ 2) (𝒰 : Filter ℕ)
        (𝓝 (‖ultraCLMC 𝒰 Hn hHn w - ((-L : ℝ) : ℂ) • w‖ ^ 2)) := by
      have hEq : ultraCLMC 𝒰 Hn hHn w - ((-L : ℝ) : ℂ) • w =
          ultraCLMC 𝒰 (fun n => Hn n - ((-L : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H))
            (by obtain ⟨C, hC, hb⟩ := hHn
                exact ⟨C + |(-L)|, add_nonneg hC (abs_nonneg _), fun n =>
                  (norm_sub_le _ _).trans (add_le_add (hb n) (by
                    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
                    exact mul_le_of_le_one_right (abs_nonneg _)
                      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp)))⟩) w := by
        have hLb : ∃ C, 0 ≤ C ∧ ∀ _n : ℕ, ‖((-L : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H)‖ ≤ C :=
          ⟨|(-L)|, abs_nonneg _, fun _ => by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp)⟩
        rw [ultraCLMC_sub _ _ _ hHn hLb,
          ultraCLMC_smul _ _ _ ⟨1, zero_le_one, fun _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp⟩,
          ultraCLMC_one]
        rfl
      rw [hEq]; dsimp [w]
      exact (tendsto_norm_sq_ultraCLMC_apply 𝒰
        (fun n => Hn n - ((-L : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H)) _ xb yb).congr fun _ => rfl
    have hlim0 : Tendsto (fun n => ‖Hn n (zn n) - ((-L : ℝ) : ℂ) • zn n‖ ^ 2) (𝒰 : Filter ℕ) (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _) ?_
        (by
          have hsq : Tendsto (fun n => 2 * (2 * ‖Hn n‖ / ((n : ℝ) + 1) ^ 2) + 2 * (‖Hn n‖ - L) ^ 2)
              (𝒰 : Filter ℕ) (𝓝 0) := by
            have hsub := ((hL_tend.sub (tendsto_const_nhds (x := L))).pow 2).const_mul (2 : ℝ)
            simpa using (hzero_rhs.const_mul (2 : ℝ)).add hsub
          exact hsq)
      filter_upwards [hneg, hdiff_sq] with n hsn hd
      rw [hsn, neg_one_mul] at hd
      have htri : ‖Hn n (zn n) - ((-L : ℝ) : ℂ) • zn n‖ ≤
          ‖Hn n (zn n) - ((-‖Hn n‖ : ℝ) : ℂ) • zn n‖ + |‖Hn n‖ - L| := by
        have hEq : Hn n (zn n) - ((-L : ℝ) : ℂ) • zn n =
            (Hn n (zn n) - ((-‖Hn n‖ : ℝ) : ℂ) • zn n) + (((L - ‖Hn n‖ : ℝ) : ℂ)) • zn n := by
          push_cast; rw [sub_smul, neg_smul, neg_smul]; abel
        rw [hEq]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_of_le_one_right (abs_nonneg _) (hzn_le n)
      have hsq_le : ‖Hn n (zn n) - ((-L : ℝ) : ℂ) • zn n‖ ^ 2 ≤
          2 * ‖Hn n (zn n) - ((-‖Hn n‖ : ℝ) : ℂ) • zn n‖ ^ 2 + 2 * (‖Hn n‖ - L) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖Hn n (zn n) - ((-‖Hn n‖ : ℝ) : ℂ) • zn n‖ - |‖Hn n‖ - L|), sq_abs (‖Hn n‖ - L)]
      linarith
    exact tendsto_nhds_unique hlim_sub hlim0

end HilbertUltrapowerComplex

section AdNormComplex

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem opC_neg (A : H →L[ℝ] H) : Hc.opC (-A) = -Hc.opC A := by
  rw [show -A = (-1 : ℝ) • A by simp, Hc.opC_smul]; simp

private theorem opC_sub (A B : H →L[ℝ] H) : Hc.opC (A - B) = Hc.opC A - Hc.opC B := by
  rw [sub_eq_add_neg, Hc.opC_add, opC_neg, ← sub_eq_add_neg]

/-- Complexified Lie subalgebra `k_ℂ := {opC B₁ + i • opC B₂ | B₁, B₂ ∈ k}` inside `B(Hc H)`. -/
def complexifyLieSubmodule (k : Submodule ℝ (H →L[ℝ] H)) : Submodule ℂ (Hc H →L[ℂ] Hc H) where
  carrier := {Z | ∃ B₁ ∈ k, ∃ B₂ ∈ k, Z = Hc.opC B₁ + Complex.I • Hc.opC B₂}
  zero_mem' := ⟨0, k.zero_mem, 0, k.zero_mem, by
    apply ContinuousLinearMap.ext; intro z; apply Hc.ext <;> simp [Hc.opC, Hc.smul_def]⟩
  add_mem' := by
    rintro _ _ ⟨B₁, hB₁, B₂, hB₂, rfl⟩ ⟨C₁, hC₁, C₂, hC₂, rfl⟩
    refine ⟨B₁ + C₁, k.add_mem hB₁ hC₁, B₂ + C₂, k.add_mem hB₂ hC₂, ?_⟩
    rw [Hc.opC_add, Hc.opC_add, smul_add]; abel
  smul_mem' := by
    rintro c _ ⟨B₁, hB₁, B₂, hB₂, rfl⟩
    refine ⟨c.re • B₁ - c.im • B₂, k.sub_mem (k.smul_mem c.re hB₁) (k.smul_mem c.im hB₂),
      c.im • B₁ + c.re • B₂, k.add_mem (k.smul_mem c.im hB₁) (k.smul_mem c.re hB₂), ?_⟩
    have hc : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by apply Complex.ext <;> simp
    rw [opC_sub, Hc.opC_add, Hc.opC_smul, Hc.opC_smul, Hc.opC_smul, Hc.opC_smul]
    conv_lhs => rw [hc]
    simp only [add_smul, smul_add, smul_smul, add_mul]
    rw [show Complex.I * (c.im : ℂ) * Complex.I = -(c.im : ℂ) by
      linear_combination (c.im : ℂ) * Complex.I_mul_I,
      show (c.re : ℂ) * Complex.I = Complex.I * (c.re : ℂ) by ring,
      neg_smul, sub_eq_add_neg]
    abel

theorem isClosed_complexifyLieSubmodule {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_closed : IsClosed (k : Set (H →L[ℝ] H))) :
    IsClosed (complexifyLieSubmodule k : Set (Hc H →L[ℂ] Hc H)) := by
  let reL : (Hc H →L[ℂ] Hc H) →L[ℝ] (H →L[ℝ] H) :=
    LinearMap.mkContinuous
      { toFun := opCRe
        map_add' := fun Z₁ Z₂ => by ext u; rfl
        map_smul' := fun r Z => by
          ext u; change ((r : ℂ) • Z ⟨u, 0⟩).re = r • (Z ⟨u, 0⟩).re; rw [Hc.smul_def]; simp }
      1 fun Z => by rw [one_mul]; exact norm_opCRe_le Z
  let imL : (Hc H →L[ℂ] Hc H) →L[ℝ] (H →L[ℝ] H) :=
    LinearMap.mkContinuous
      { toFun := opCIm
        map_add' := fun Z₁ Z₂ => by ext u; rfl
        map_smul' := fun r Z => by
          ext u; change ((r : ℂ) • Z ⟨u, 0⟩).im = r • (Z ⟨u, 0⟩).im; rw [Hc.smul_def]; simp }
      1 fun Z => by rw [one_mul]; exact norm_opCIm_le Z
  have hEq : (complexifyLieSubmodule k : Set (Hc H →L[ℂ] Hc H)) =
      (reL ⁻¹' (k : Set (H →L[ℝ] H))) ∩ (imL ⁻¹' (k : Set (H →L[ℝ] H))) := by
    ext Z; constructor
    · rintro ⟨B₁, hB₁, B₂, hB₂, rfl⟩
      exact ⟨by change opCRe _ ∈ k; rw [opCRe_opC_add_I]; exact hB₁,
             by change opCIm _ ∈ k; rw [opCIm_opC_add_I]; exact hB₂⟩
    · rintro ⟨h1, h2⟩
      exact ⟨opCRe Z, h1, opCIm Z, h2, eq_opC_re_add_I_im Z⟩
  rw [hEq]
  exact (hk_closed.preimage reL.continuous).inter (hk_closed.preimage imL.continuous)

theorem complexifyLieSubmodule_adjoint_mem [CompleteSpace H] {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_skew : ∀ B ∈ k, B† = -B) {Z : Hc H →L[ℂ] Hc H} (hZ : Z ∈ complexifyLieSubmodule k) :
    Z† ∈ complexifyLieSubmodule k := by
  obtain ⟨B₁, hB₁, B₂, hB₂, rfl⟩ := hZ
  refine ⟨-B₁, k.neg_mem hB₁, B₂, hB₂, ?_⟩
  rw [map_add, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I,
    Hc.opC_adjoint, Hc.opC_adjoint, hk_skew B₁ hB₁, hk_skew B₂ hB₂, opC_neg, opC_neg]
  simp [neg_smul, smul_neg]

theorem complexifyLieSubmodule_bracket_mem {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_lie : ∀ B ∈ k, ∀ C ∈ k, opBracket B C ∈ k)
    {Z₁ Z₂ : Hc H →L[ℂ] Hc H}
    (hZ₁ : Z₁ ∈ complexifyLieSubmodule k) (hZ₂ : Z₂ ∈ complexifyLieSubmodule k) :
    opBracketC Z₁ Z₂ ∈ complexifyLieSubmodule k := by
  obtain ⟨A₁, hA₁, A₂, hA₂, rfl⟩ := hZ₁
  obtain ⟨B₁, hB₁, B₂, hB₂, rfl⟩ := hZ₂
  have hbr_opC : ∀ U V : H →L[ℝ] H, opBracketC (Hc.opC U) (Hc.opC V) = Hc.opC (opBracket U V) := fun U V => by
    unfold opBracketC opBracket; rw [← Hc.opC_mul, ← Hc.opC_mul, ← opC_sub]
  refine ⟨opBracket A₁ B₁ - opBracket A₂ B₂, k.sub_mem (hk_lie _ hA₁ _ hB₁) (hk_lie _ hA₂ _ hB₂),
    opBracket A₁ B₂ + opBracket A₂ B₁, k.add_mem (hk_lie _ hA₁ _ hB₂) (hk_lie _ hA₂ _ hB₁), ?_⟩
  have hexp : opBracketC (Hc.opC A₁ + Complex.I • Hc.opC A₂) (Hc.opC B₁ + Complex.I • Hc.opC B₂) =
      (opBracketC (Hc.opC A₁) (Hc.opC B₁) - opBracketC (Hc.opC A₂) (Hc.opC B₂)) +
        Complex.I • (opBracketC (Hc.opC A₁) (Hc.opC B₂) + opBracketC (Hc.opC A₂) (Hc.opC B₁)) := by
    unfold opBracketC
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      neg_one_smul, smul_add, smul_sub]
    abel
  rw [hexp, hbr_opC, hbr_opC, hbr_opC, hbr_opC, opC_sub, Hc.opC_add]

theorem complexifyLieSubmodule_real_form {k : Submodule ℝ (H →L[ℝ] H)}
    {Z : Hc H →L[ℂ] Hc H} (hZ : Z ∈ complexifyLieSubmodule k) :
    ∃ X ∈ k, ∃ Y ∈ k, Z = (1 / 2 : ℂ) • (Hc.opC X - Complex.I • Hc.opC Y) := by
  obtain ⟨B₁, hB₁, B₂, hB₂, rfl⟩ := hZ
  refine ⟨(2 : ℝ) • B₁, k.smul_mem 2 hB₁, (-2 : ℝ) • B₂, k.smul_mem (-2) hB₂, ?_⟩
  rw [Hc.opC_smul, Hc.opC_smul]
  simp only [Complex.ofReal_ofNat, Complex.ofReal_neg, neg_smul, smul_neg, sub_neg_eq_add,
    smul_add, smul_smul]
  have h1 : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  have h2 : (1 / 2 : ℂ) * (Complex.I * 2) = Complex.I := by ring
  rw [h1, one_smul, h2]

theorem real_form_mem_complexifyLieSubmodule {k : Submodule ℝ (H →L[ℝ] H)}
    {X Y : H →L[ℝ] H} (hX : X ∈ k) (hY : Y ∈ k) :
    (1 / 2 : ℂ) • (Hc.opC X - Complex.I • Hc.opC Y) ∈ complexifyLieSubmodule k := by
  refine ⟨(1 / 2 : ℝ) • X, k.smul_mem _ hX, (-(1 / 2) : ℝ) • Y, k.smul_mem _ hY, ?_⟩
  rw [Hc.opC_smul, Hc.opC_smul]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_neg,
    neg_smul, smul_neg, smul_smul, sub_eq_add_neg, smul_add]
  congr 2; rw [mul_comm]

theorem commutator_real_part_mem [CompleteSpace H] {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_skew : ∀ B ∈ k, B† = -B) (hk_lie : ∀ B ∈ k, ∀ C ∈ k, opBracket B C ∈ k)
    {Z : Hc H →L[ℂ] Hc H} (hZ : Z ∈ complexifyLieSubmodule k) :
    ∃ H_real ∈ k, opBracketC Z (Z†) = (-Complex.I) • Hc.opC H_real := by
  obtain ⟨X, hX, Y, hY, rfl⟩ := complexifyLieSubmodule_real_form hZ
  refine ⟨(1 / 2 : ℝ) • opBracket X Y, k.smul_mem _ (hk_lie _ hX _ hY), ?_⟩
  have hZ_adj : ((1 / 2 : ℂ) • (Hc.opC X - Complex.I • Hc.opC Y))† =
      (-1 / 2 : ℂ) • (Hc.opC X + Complex.I • Hc.opC Y) := by
    rw [map_smulₛₗ, starRingEnd_apply, show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp,
      map_sub, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I,
      Hc.opC_adjoint, Hc.opC_adjoint, hk_skew X hX, hk_skew Y hY, opC_neg, opC_neg]
    simp only [neg_smul, smul_neg, neg_neg, sub_eq_add_neg, neg_div, smul_add]
  rw [hZ_adj, opBracketC]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hc : (1 / 2 : ℂ) * (-1 / 2 : ℂ) = -(1 / 4 : ℂ) := by norm_num
  have hc2 : (-1 / 2 : ℂ) * (1 / 2 : ℂ) = -(1 / 4 : ℂ) := by norm_num
  rw [hc, hc2, ← smul_sub]
  have hexp : (Hc.opC X - Complex.I • Hc.opC Y) * (Hc.opC X + Complex.I • Hc.opC Y) -
      (Hc.opC X + Complex.I • Hc.opC Y) * (Hc.opC X - Complex.I • Hc.opC Y) =
      ((2 : ℂ) * Complex.I) • Hc.opC (opBracket X Y) := by
    have hbr : Hc.opC X * Hc.opC Y - Hc.opC Y * Hc.opC X = Hc.opC (opBracket X Y) := by
      unfold opBracket; rw [← Hc.opC_mul, ← Hc.opC_mul, ← opC_sub]
    rw [← hbr]
    simp only [sub_mul, add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
      Complex.I_mul_I, neg_one_smul, smul_add, smul_sub, two_mul, add_smul]
    abel
  rw [hexp, smul_smul, Hc.opC_smul, smul_smul]
  congr 1; push_cast; ring

set_option maxHeartbeats 800000 in
/-- **Complexified adjoint norm identity + approximate eigenvector extraction:**
For a norm-closed real Lie subalgebra `k ⊆ so(H)` and `A ∈ k`, let `D = ad_{-i opC A}|_{k_ℂ}`:
1. `∀ B ∈ k, ‖opBracket A B‖ ≤ ‖D‖ * ‖B‖`.
2. If `∀ B ∈ k, ‖opBracket A B‖ ≤ R * ‖B‖` (`R ≥ 0`), then `‖D‖ ≤ R` (in particular
   `‖opBracketC ((-i) • opC A) Z‖ ≤ R * ‖Z‖` for every `Z ∈ k_ℂ`).
3. If `0 < ‖D‖`, then for every `ε > 0` there exists `Z ∈ k_ℂ` with `‖Z‖ = 1` and
   `‖opBracketC ((-i) • opC A) Z - (‖D‖ : ℂ) • Z‖ < ε`. -/
theorem adOpC_norm_eq_and_approx_eig [CompleteSpace H]
    (hSinclair : SinclairSpectralRadius.{u})
    {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_closed : IsClosed (k : Set (H →L[ℝ] H)))
    (hk_skew : ∀ B ∈ k, B† = -B)
    (hk_lie : ∀ B ∈ k, ∀ C ∈ k, opBracket B C ∈ k)
    {A : H →L[ℝ] H} (hA : A ∈ k) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ B ∈ k, ‖opBracket A B‖ ≤ L * ‖B‖) ∧
      (∀ Z ∈ complexifyLieSubmodule k, ‖opBracketC ((-Complex.I) • Hc.opC A) Z‖ ≤ L * ‖Z‖) ∧
      (∀ R : ℝ, 0 ≤ R → (∀ B ∈ k, ‖opBracket A B‖ ≤ R * ‖B‖) → L ≤ R) ∧
      (0 < L → ∀ ε > (0 : ℝ), ∃ Z ∈ complexifyLieSubmodule k, ‖Z‖ = 1 ∧
        ‖opBracketC ((-Complex.I) • Hc.opC A) Z - (L : ℂ) • Z‖ < ε) := by
  let kC := complexifyLieSubmodule k
  have hkC_closed : IsClosed (kC : Set (Hc H →L[ℂ] Hc H)) := isClosed_complexifyLieSubmodule hk_closed
  have : CompleteSpace kC := hkC_closed.completeSpace_coe
  set HA : Hc H →L[ℂ] Hc H := (-Complex.I) • Hc.opC A
  have hHA_sa : HA† = HA := Hc.selfAdjoint_neg_I_smul_opC (hk_skew A hA)
  have hHA_kC : HA ∈ kC := ⟨0, k.zero_mem, -A, k.neg_mem hA, by
    rw [show Hc.opC (0 : H →L[ℝ] H) = 0 by apply ContinuousLinearMap.ext; intro z; apply Hc.ext <;> simp [Hc.opC],
      zero_add, opC_neg, smul_neg]
    dsimp [HA]; rw [neg_smul]⟩
  let D : kC →L[ℂ] kC :=
    LinearMap.mkContinuous
      { toFun := fun Z => ⟨opBracketC HA Z.1, complexifyLieSubmodule_bracket_mem hk_lie hHA_kC Z.2⟩
        map_add' := fun Z₁ Z₂ => Subtype.ext (by simp [opBracketC, mul_add, add_mul]; abel)
        map_smul' := fun c Z => Subtype.ext (by simp [opBracketC, smul_sub]) }
      (2 * ‖HA‖) fun Z => by
        change ‖opBracketC HA Z.1‖ ≤ 2 * ‖HA‖ * ‖Z.1‖
        unfold opBracketC
        calc ‖HA * Z.1 - Z.1 * HA‖ ≤ ‖HA * Z.1‖ + ‖Z.1 * HA‖ := norm_sub_le _ _
          _ ≤ ‖HA‖ * ‖Z.1‖ + ‖Z.1‖ * ‖HA‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = 2 * ‖HA‖ * ‖Z.1‖ := by ring
  have h1 : ∀ B ∈ k, ‖opBracket A B‖ ≤ ‖D‖ * ‖B‖ := by
    intro B hB
    let ZB : kC := ⟨Hc.opC B, B, hB, 0, k.zero_mem, by
      apply ContinuousLinearMap.ext; intro z; apply Hc.ext <;> simp [Hc.opC, Hc.smul_def]⟩
    have hDZ : ‖D ZB‖ = ‖opBracket A B‖ := by
      change ‖opBracketC HA (Hc.opC B)‖ = ‖opBracket A B‖
      have hEq : opBracketC HA (Hc.opC B) = (-Complex.I) • Hc.opC (opBracket A B) := by
        dsimp [HA, opBracketC, opBracket]
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← Hc.opC_mul, ← Hc.opC_mul, ← opC_sub]
      rw [hEq, norm_smul, norm_neg, Complex.norm_I, one_mul, Hc.opC_norm_eq]
    have hle := D.le_opNorm ZB
    rw [hDZ] at hle
    change ‖opBracket A B‖ ≤ ‖D‖ * ‖Hc.opC B‖ at hle
    rwa [Hc.opC_norm_eq] at hle
  have h2 : ∀ Z ∈ kC, ‖opBracketC HA Z‖ ≤ ‖D‖ * ‖Z‖ := fun Z hZ => D.le_opNorm ⟨Z, hZ⟩
  -- `D` is Hermitian on `kC`, so if `0 < ‖D‖` then `+‖D‖` is an approximate eigenvalue of `D`.
  have happrox_pos : 0 < ‖D‖ → ∀ ε > (0 : ℝ), ∃ Z ∈ kC, ‖Z‖ = 1 ∧
      ‖opBracketC HA Z - (‖D‖ : ℂ) • Z‖ < ε := by
    intro hDpos
    have : Nontrivial kC := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      have : D = 0 := Subsingleton.elim _ _
      rw [this, norm_zero] at hDpos; exact lt_irrefl 0 hDpos
    have hD_herm : ∀ (t : ℝ) (Z : kC), ‖NormedSpace.exp (((t : ℂ) * Complex.I) • D) Z‖ = ‖Z‖ := by
      intro t Z
      have hconj : (NormedSpace.exp (((t : ℂ) * Complex.I) • D) Z).1 =
          NormedSpace.exp (((t : ℂ) * Complex.I) • HA) * Z.1 *
            NormedSpace.exp (((-t : ℂ) * Complex.I) • HA) := by
        let F : ℝ → Hc H →L[ℂ] Hc H := fun s =>
          NormedSpace.exp (((-s : ℂ) * Complex.I) • HA) *
            (NormedSpace.exp (((s : ℂ) * Complex.I) • D) Z).1 *
            NormedSpace.exp (((s : ℂ) * Complex.I) • HA)
        have hexpD : ∀ (s : ℝ),
            HasDerivAt (fun r : ℝ => NormedSpace.exp (((r : ℂ) * Complex.I) • D))
              ((Complex.I • D) * NormedSpace.exp (((s : ℂ) * Complex.I) • D)) s := fun s =>
          hasDerivAt_exp_mul_clmC D Complex.I s
        have hexpHA : ∀ (c : ℂ) (s : ℝ),
            HasDerivAt (fun r : ℝ => NormedSpace.exp (((r : ℂ) * c) • HA))
              ((c • HA) * NormedSpace.exp (((s : ℂ) * c) • HA)) s := fun c s =>
          hasDerivAt_exp_mul_clmC HA c s
        have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := fun s => by
          let incR : kC →L[ℝ] (Hc H →L[ℂ] Hc H) := kC.subtypeL.restrictScalars ℝ
          have hd_mid : HasDerivAt (fun r : ℝ => (NormedSpace.exp (((r : ℂ) * Complex.I) • D) Z).1)
              (Complex.I • opBracketC HA (NormedSpace.exp (((s : ℂ) * Complex.I) • D) Z).1) s :=
            incR.hasFDerivAt.comp_hasDerivAt s
              (((ContinuousLinearMap.apply ℂ kC Z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hexpD s))
          have hd_pos := hexpHA Complex.I s
          have hd_neg : HasDerivAt (fun r : ℝ => NormedSpace.exp (((-r : ℂ) * Complex.I) • HA))
              ((-Complex.I • HA) * NormedSpace.exp (((-s : ℂ) * Complex.I) • HA)) s := by
            have h := hexpHA (-Complex.I) s
            have hEq : (fun r : ℝ => NormedSpace.exp (((r : ℂ) * -Complex.I) • HA)) =
                fun r : ℝ => NormedSpace.exp (((-r : ℂ) * Complex.I) • HA) := by
              funext r; congr 2; ring
            rw [hEq] at h; convert h using 2; ring
          have hmul := (hd_neg.mul hd_mid).mul hd_pos
          have hc1 : HA * NormedSpace.exp (((-s : ℂ) * Complex.I) • HA) =
              NormedSpace.exp (((-s : ℂ) * Complex.I) • HA) * HA := ((Commute.refl HA).smul_right _).exp_right
          set em := NormedSpace.exp (((-s : ℂ) * Complex.I) • HA)
          set ep := NormedSpace.exp (((s : ℂ) * Complex.I) • HA)
          set M := (NormedSpace.exp (((s : ℂ) * Complex.I) • D) Z).1
          convert hmul using 1
          change 0 = (((-Complex.I • HA) * em) * M + em * (Complex.I • (HA * M - M * HA))) * ep +
            (em * M) * ((Complex.I • HA) * ep)
          have h1 : (-Complex.I • HA) * em * M * ep = -(Complex.I • (HA * em * M * ep)) := by
            simp only [neg_smul, neg_mul, smul_mul_assoc, mul_assoc]
          have h2 : em * (Complex.I • (HA * M - M * HA)) * ep =
              Complex.I • (HA * em * M * ep) - Complex.I • (em * M * HA * ep) := by
            simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub, mul_assoc]
            rw [← mul_assoc em HA, ← hc1, mul_assoc]
          have h3 : (em * M) * ((Complex.I • HA) * ep) = Complex.I • (em * M * HA * ep) := by
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
          rw [add_mul, h1, h2, h3]
          abel
        have hconst := is_const_of_deriv_eq_zero (fun s => (hF_deriv s).differentiableAt)
          (fun s => (hF_deriv s).deriv) t 0
        have hF0 : F 0 = Z.1 := by
          dsimp [F]
          simp only [neg_zero, zero_mul, zero_smul, NormedSpace.exp_zero,
            one_mul, mul_one]
          have h0 : (0 : ℂ) • D = 0 := zero_smul ℂ D
          rw [h0, NormedSpace.exp_zero]; rfl
        rw [hF0] at hconst
        have h1' : NormedSpace.exp (((t : ℂ) * Complex.I) • HA) *
            NormedSpace.exp (((-t : ℂ) * Complex.I) • HA) = 1 := by
          rw [← exp_add_of_commute_clmC (((Commute.refl HA).smul_left _).smul_right _), ← add_smul]; simp
        have h2' : NormedSpace.exp (((-t : ℂ) * Complex.I) • HA) *
            NormedSpace.exp (((t : ℂ) * Complex.I) • HA) = 1 := by
          rw [← exp_add_of_commute_clmC (((Commute.refl HA).smul_left _).smul_right _), ← add_smul]; simp
        calc (NormedSpace.exp (((t : ℂ) * Complex.I) • D) Z).1
            = (NormedSpace.exp (((t : ℂ) * Complex.I) • HA) * NormedSpace.exp (((-t : ℂ) * Complex.I) • HA)) *
                (NormedSpace.exp (((t : ℂ) * Complex.I) • D) Z).1 *
                (NormedSpace.exp (((t : ℂ) * Complex.I) • HA) * NormedSpace.exp (((-t : ℂ) * Complex.I) • HA)) := by
                rw [h1', one_mul, mul_one]
          _ = NormedSpace.exp (((t : ℂ) * Complex.I) • HA) * F t *
                NormedSpace.exp (((-t : ℂ) * Complex.I) • HA) := by dsimp [F]; simp only [mul_assoc]
          _ = NormedSpace.exp (((t : ℂ) * Complex.I) • HA) * Z.1 *
                NormedSpace.exp (((-t : ℂ) * Complex.I) • HA) := by rw [hconst]
      change ‖(NormedSpace.exp (((t : ℂ) * Complex.I) • D) Z).1‖ = ‖Z.1‖
      rw [hconj, norm_adGroupC_eq hHA_sa t Z.1]
    obtain ⟨s, hs, happrox_s⟩ := exists_approx_eigvec_hermitian_norm hSinclair D hD_herm
    intro ε hε
    obtain ⟨Z, hZ1, hZε⟩ := happrox_s ε hε
    rcases hs with rfl | rfl
    · refine ⟨Z.1, Z.2, hZ1, ?_⟩
      rw [one_mul] at hZε
      exact hZε
    · refine ⟨Z.1†, complexifyLieSubmodule_adjoint_mem hk_skew Z.2,
        by rw [ContinuousLinearMap.adjoint.norm_map]; exact hZ1, ?_⟩
      have hbr_adj : opBracketC HA (Z.1†) - (‖D‖ : ℂ) • (Z.1†) =
          -((opBracketC HA Z.1 - (-‖D‖ : ℂ) • Z.1)†) := by
        rw [map_sub, map_smulₛₗ, starRingEnd_apply, show star (-‖D‖ : ℂ) = (-‖D‖ : ℂ) by simp]
        unfold opBracketC
        rw [map_sub, adjoint_mul_eq, adjoint_mul_eq, hHA_sa]
        simp only [neg_smul, sub_neg_eq_add, neg_add, neg_sub]
        abel
      rw [hbr_adj, norm_neg, ContinuousLinearMap.adjoint.norm_map]
      rw [neg_one_mul, Complex.ofReal_neg] at hZε
      exact hZε
  -- Step 3: `∀ R ≥ 0, (∀ B ∈ k, ‖[A, B]‖ ≤ R ‖B‖) → ‖D‖ ≤ R` via `hPW` + `trapezoidKernel`.
  have h3 : ∀ R : ℝ, 0 ≤ R → (∀ B ∈ k, ‖opBracket A B‖ ≤ R * ‖B‖) → ‖D‖ ≤ R := by
    intro R hR had_le
    by_contra hgt; push Not at hgt
    have hDpos : 0 < ‖D‖ := lt_of_le_of_lt hR hgt
    set a : ℝ := R + (‖D‖ - R) / 4
    set b : ℝ := R + (‖D‖ - R) / 2
    have ha : 0 < a := by dsimp [a]; linarith
    have hab : a < b := by dsimp [a, b]; linarith
    have hb_lt : b < ‖D‖ := by dsimp [b]; linarith
    set f : ℝ → ℝ := trapezoidKernel a b
    have hf_int : Integrable f volume := integrable_trapezoidKernel ha hab
    have hfC_int : Integrable (fun t : ℝ => (f t : ℂ)) volume := hf_int.ofReal
    have hf_fourier0 : fourierComplex (fun t => (f t : ℂ)) ‖D‖ = 0 := by
      have hreal : fourierReal f ‖D‖ = 0 :=
        fourierReal_trapezoidKernel_eq_zero ha hab (by rw [abs_of_pos hDpos]; exact hb_lt.le)
      have hEq : fourierComplex (fun t => (f t : ℂ)) ‖D‖ = fourierReal f ‖D‖ := rfl
      rw [hEq, hreal]
    -- `bochnerAdConvC HA f Z = Z` for every `Z ∈ kC` by pure-kernel `trapezoid_bochnerGroupConv_eq_self`!
    have : CompleteSpace k := hk_closed.completeSpace_coe
    obtain ⟨adA, hadA_val, hskew, hconj⟩ := exp_ad_subalgebra_eq_conj hk_closed hk_skew hk_lie hA
    have hadA_le : ‖adA‖ ≤ R := ContinuousLinearMap.opNorm_le_bound adA hR fun B => by
      change ‖(adA B).1‖ ≤ R * ‖B.1‖; rw [hadA_val B]; exact had_le B.1 B.2
    have hfix : ∀ Z ∈ kC, bochnerAdConvC HA (fun t => (f t : ℂ)) Z = Z := by
      rintro _ ⟨B₁, hB₁, B₂, hB₂, rfl⟩
      have hB : ∀ B ∈ k, bochnerAdConvC HA (fun t => (f t : ℂ)) (Hc.opC B) = Hc.opC B := fun B hB => by
        have hpw := trapezoid_bochnerGroupConv_eq_self hskew ha hab
          (lt_of_le_of_lt hadA_le (by dsimp [a]; linarith)) ⟨B, hB⟩
        have hint : Integrable (fun t : ℝ => f t • NormedSpace.exp (t • adA) ⟨B, hB⟩) volume := by
          have hcont : Continuous (fun t : ℝ => NormedSpace.exp (t • adA) ⟨B, hB⟩) :=
            (ContinuousLinearMap.apply ℝ k ⟨B, hB⟩).continuous.comp
              (BanachUltrapower.continuous_exp_clm.comp (continuous_id.smul continuous_const))
          refine (hf_int.norm.mul_const ‖(⟨B, hB⟩ : k)‖).mono'
            (hf_int.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
            (Eventually.of_forall fun t => by rw [norm_smul, hskew t ⟨B, hB⟩])
        have h1' := congrArg (fun x : k => x.1) hpw
        change k.subtypeL (bochnerGroupConv adA f ⟨B, hB⟩) = B at h1'
        unfold bochnerGroupConv at h1'
        rw [← k.subtypeL.integral_comp_comm hint] at h1'
        have hval : bochnerAdConvReal A f B = B := by
          conv_rhs => rw [← h1']
          unfold bochnerAdConvReal
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          simp only [Submodule.coe_subtypeL, Submodule.coe_subtype, Submodule.coe_smul_of_tower, hconj t ⟨B, hB⟩]
        rw [← opC_bochnerAdConvReal (hk_skew A hA) hf_int B, hval]
      rw [bochnerAdConvC_add_B hHA_sa hfC_int, bochnerAdConvC_smul_B, hB B₁ hB₁, hB B₂ hB₂]
    -- Apply `norm_bochnerAdConvC_sub_fourier_smul_le` with `δ = 1 / 4`:
    -- since `‖Z‖ = 1`, `bochnerAdConvC HA f Z = Z`, and `fourierComplex f ‖D‖ = 0`, we get `1 < 1 / 2`.
    obtain ⟨ε, hε, hclose⟩ := norm_bochnerAdConvC_sub_fourier_smul_le hHA_sa hfC_int ‖D‖
      (1 / 4) (by norm_num)
    obtain ⟨Z, hZ_kC, hZ1, hZε⟩ := happrox_pos hDpos ε hε
    have hbd := hclose Z hZε
    rw [hfix Z hZ_kC, hf_fourier0, zero_smul, sub_zero, hZ1] at hbd
    linarith
  exact ⟨‖D‖, norm_nonneg D, h1, h2, h3, happrox_pos⟩

/-- **Terminal-stage (`r = 1`) bound via Arveson spectrum:** if `G : OrthoGrading ℋ 1` has
`Z` `+1`-superdiagonal, `arvesonSpec [Z, Z†] Z ⊆ [-δ, δ]`, and `δ ≤ (2 / m) * max (m / 2) ‖Z‖^2`
with `2 ≤ m`, then `‖Z‖ ^ 2 ≤ 1 / 2`. -/
theorem norm_sq_le_half_of_sq_zero_arveson
    (hArv : ArvesonSpectralSubspaceAdditivity.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (G : OrthoGrading ℋ 1) {Z : ℋ →L[ℂ] ℋ} (hZ_sd : G.IsSuperdiag Z)
    {m : ℕ} (hm : 2 ≤ m) {δ : ℝ}
    (hArvZ : arvesonSpec (opBracketC Z (Z†)) Z ⊆ Set.Icc (-δ) δ)
    (hδ_le : δ ≤ (2 / (m : ℝ)) * max ((m : ℝ) / 2) (‖Z‖ ^ 2)) :
    ‖Z‖ ^ 2 ≤ 1 / 2 := by
  set H : ℋ →L[ℂ] ℋ := opBracketC Z (Z†)
  have hH_sa : H† = H := by
    dsimp [H, opBracketC]; rw [map_sub, adjoint_mul_eq, adjoint_mul_eq,
      ContinuousLinearMap.adjoint_adjoint]
  set P₀ := G.proj ⟨0, by omega⟩
  set P₁ := G.proj ⟨1, by omega⟩
  have hZ_eq : Z = P₀ * Z * P₁ := by
    have h := G.superdiag_eq_sum_blocks hZ_sd
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add] at h
    rw [G.block_eq_of_mem Z le_rfl le_rfl] at h
    exact h
  have hZ_P0 : P₀ * Z = Z := by rw [hZ_eq, ← mul_assoc, ← mul_assoc, G.idem]
  have hZ_P1 : Z * P₁ = Z := by rw [hZ_eq, mul_assoc, G.idem]
  have hP01 : P₀ * P₁ = 0 := G.orth ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  have hP10 : P₁ * P₀ = 0 := G.orth ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp)
  have hZsq : Z * Z = 0 := by
    calc Z * Z = (Z * P₁) * (P₀ * Z) := by rw [hZ_P1, hZ_P0]
      _ = Z * (P₁ * P₀) * Z := by simp only [mul_assoc]
      _ = 0 := by rw [hP10, mul_zero, zero_mul]
  have hH_P1 : ∀ v : ℋ, P₁ v = v → H v = -(Z† * Z) v := fun v hv => by
    have hP0v : P₀ v = 0 := by rw [← hv, ← mul_apply_eq_comp, hP01]; simp
    have hZa_v : (Z†) v = 0 := by
      have hZaP0 : Z† * P₀ = Z† := by
        have := congrArg ContinuousLinearMap.adjoint hZ_P0
        rwa [adjoint_mul_eq, G.sa] at this
      rw [← hZaP0, mul_apply_eq_comp, hP0v, map_zero]
    change Z ((Z†) v) - (Z†) (Z v) = -((Z†) (Z v))
    rw [hZa_v, map_zero, zero_sub]
  have hH_P0 : ∀ v : ℋ, P₀ v = v → H v = (Z * Z†) v := fun v hv => by
    have hP1v : P₁ v = 0 := by rw [← hv, ← mul_apply_eq_comp, hP10]; simp
    have hZv : Z v = 0 := by rw [← hZ_P1, mul_apply_eq_comp, hP1v, map_zero]
    change Z ((Z†) v) - (Z†) (Z v) = Z ((Z†) v)
    rw [hZv, map_zero, sub_zero]
  -- First prove `2 * ‖Z‖^2 ≤ δ` via `hArv` + Cauchy–Schwarz (handling `Z = 0` directly first)!
  by_cases hZ0 : Z = 0
  · rw [hZ0, norm_zero, zero_pow two_ne_zero]; norm_num
  have hZpos : 0 < ‖Z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hZ0)
  have h2_le_δ : 2 * ‖Z‖ ^ 2 ≤ δ := by
    by_contra hlt; push Not at hlt
    set ε : ℝ := min ((2 * ‖Z‖ ^ 2 - δ) / 4) (‖Z‖ ^ 2 / 2)
    have hε : 0 < ε := lt_min (by linarith) (by positivity)
    set a : ℝ := ‖Z‖ ^ 2 - ε
    set b : ℝ := ‖Z‖ ^ 2 - ε / 2
    have hab : a < b := by dsimp [a, b]; linarith
    have hb_pos : 0 < b := by dsimp [b]; linarith [min_le_right ((2 * ‖Z‖ ^ 2 - δ) / 4) (‖Z‖ ^ 2 / 2)]
    have hb_lt : b < ‖Z‖ ^ 2 := by dsimp [b]; linarith
    have hgap : δ < a + b := by
      dsimp [a, b]; linarith [min_le_left ((2 * ‖Z‖ ^ 2 - δ) / 4) (‖Z‖ ^ 2 / 2)]
    -- Spectral projections `Qm = E_H((-∞, -b])` and `Qp = 1 - E_H((-∞, a])`.
    obtain ⟨Qm, hQm_id, hQm_sa, hQm_comm, hQm_le, hQm_ge⟩ := hSpecProj ℂ ℋ H hH_sa (-b)
    obtain ⟨Qp0, hQp0_id, hQp0_sa, hQp0_comm, hQp0_le, hQp0_ge⟩ := hSpecProj ℂ ℋ H hH_sa a
    set Qp : ℋ →L[ℂ] ℋ := 1 - Qp0
    have hQp_id : Qp * Qp = Qp := by dsimp [Qp]; rw [sub_mul, one_mul, mul_sub, mul_one, hQp0_id]; abel
    have hQp_sa : Qp† = Qp := by dsimp [Qp]; rw [map_sub, adjoint_one_eq, hQp0_sa]
    have hQp_comm : Qp * H = H * Qp := by dsimp [Qp]; rw [sub_mul, mul_sub, one_mul, mul_one, hQp0_comm H rfl]
    have hH_bnd : ∀ u : ℋ, (-‖H‖) * ‖u‖ ^ 2 ≤ RCLike.re ⟪H u, u⟫_ℂ ∧
        RCLike.re ⟪H u, u⟫_ℂ ≤ ‖H‖ * ‖u‖ ^ 2 := fun u => by
      have h1 : |RCLike.re ⟪H u, u⟫_ℂ| ≤ ‖H‖ * ‖u‖ ^ 2 := by
        calc |RCLike.re ⟪H u, u⟫_ℂ| ≤ ‖⟪H u, u⟫_ℂ‖ := RCLike.abs_re_le_norm _
          _ ≤ ‖H u‖ * ‖u‖ := norm_inner_le_norm _ _
          _ ≤ (‖H‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (H.le_opNorm u) (norm_nonneg u)
          _ = ‖H‖ * ‖u‖ ^ 2 := by ring
      exact ⟨by linarith [(abs_le.1 h1).1], (abs_le.1 h1).2⟩
    -- By `hArv`, `Qp * Z * Qm = 0` since `(-b) + δ < a`!
    have hQpZQm : Qp * Z * Qm = 0 :=
      hArv ℋ H Z Qm Qp (-‖H‖) (-b) a ‖H‖ (-δ) δ hH_sa
        hQm_id hQm_sa (hQm_comm H rfl).symm hQp_id hQp_sa hQp_comm
        (fun u => ⟨(hH_bnd (Qm u)).1, hQm_le u⟩)
        (fun u => ⟨hQp0_ge u, (hH_bnd (Qp u)).2⟩)
        hArvZ (Or.inl (by linarith))
    -- Pick `u ∈ ran P₁` with `‖Z u‖^2 > b * ‖u‖^2`!
    have hex_u : ∃ u : ℋ, P₁ u = u ∧ b * ‖u‖ ^ 2 < ‖Z u‖ ^ 2 := by
      by_contra hno; push Not at hno
      have hZ_le : ‖Z‖ ≤ Real.sqrt (max 0 b) :=
        ContinuousLinearMap.opNorm_le_bound Z (Real.sqrt_nonneg _) fun x => by
          have hP1x : P₁ (P₁ x) = P₁ x := DFunLike.congr_fun (G.idem ⟨1, by omega⟩) x
          have h1 := hno (P₁ x) hP1x
          rw [← mul_apply_eq_comp, hZ_P1] at h1
          have hP1_le : ‖P₁ x‖ ≤ ‖x‖ := by
            have horth : ⟪P₁ x, (1 - P₁) x⟫_ℂ = 0 := by
              rw [← ContinuousLinearMap.adjoint_inner_right, G.sa]
              change ⟪x, (P₁ * (1 - P₁)) x⟫_ℂ = 0
              rw [mul_sub, mul_one, G.idem, sub_self, zero_apply, inner_zero_right]
            have hsum : x = P₁ x + (1 - P₁) x := by change x = P₁ x + (x - P₁ x); abel
            have hpyth : ‖x‖ ^ 2 = ‖P₁ x‖ ^ 2 + ‖(1 - P₁) x‖ ^ 2 := by
              conv_lhs => rw [hsum]
              rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
            exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖(1 - P₁) x‖])
          have hsq : ‖Z x‖ ^ 2 ≤ max 0 b * ‖x‖ ^ 2 :=
            h1.trans (mul_le_mul (le_max_right 0 b) (pow_le_pow_left₀ (norm_nonneg _) hP1_le 2)
              (sq_nonneg _) (le_max_left 0 b))
          rw [← Real.sq_sqrt (le_max_left 0 b), ← mul_pow] at hsq
          exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hsq
      have hsq := pow_le_pow_left₀ (norm_nonneg Z) hZ_le 2
      rw [Real.sq_sqrt (le_max_left 0 b)] at hsq
      rcases le_max_iff.1 hsq with h0 | h1
      · linarith
      · linarith
    obtain ⟨u, huP1, hu_gt⟩ := hex_u
    -- Since `H` commutes with `P₁` (`G.commutator_comm_proj`), `Qm` commutes with `P₁`!
    have hQmP1 : P₁ * Qm = Qm * P₁ := hQm_comm P₁ (G.commutator_comm_proj hZ_sd ⟨1, by omega⟩)
    let v : ℋ := Qm u
    have hvP1 : P₁ v = v := by
      change P₁ (Qm u) = Qm u
      rw [← mul_apply_eq_comp, hQmP1, mul_apply_eq_comp, huP1]
    have hv_ne : v ≠ 0 := by
      intro hv0
      change Qm u = 0 at hv0
      have h1v : (1 - Qm) u = u := by change u - Qm u = u; rw [hv0, sub_zero]
      have hge := hQm_ge u; rw [h1v] at hge
      have hval : RCLike.re ⟪H u, u⟫_ℂ = -(‖Z u‖ ^ 2) := by
        rw [hH_P1 u huP1, mul_apply_eq_comp,
          inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_adjoint, map_neg, inner_self_eq_norm_sq (𝕜 := ℂ) (Z u)]
      linarith
    have hv_Z : b * ‖v‖ ^ 2 ≤ ‖Z v‖ ^ 2 := by
      have hle := hQm_le u
      have hQmv : Qm v = v := by change (Qm * Qm) u = Qm u; rw [hQm_id]
      rw [show Qm u = v from rfl] at hle
      have hval : RCLike.re ⟪H v, v⟫_ℂ = -(‖Z v‖ ^ 2) := by
        rw [hH_P1 v hvP1, mul_apply_eq_comp,
          inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_adjoint, map_neg, inner_self_eq_norm_sq (𝕜 := ℂ) (Z v)]
      linarith
    set w : ℋ := Z v
    have hw_ne : w ≠ 0 := by
      intro hw0; rw [hw0, norm_zero, zero_pow two_ne_zero] at hv_Z
      have : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hv_ne)
      nlinarith
    have hwP0 : P₀ w = w := by
      change P₀ (Z v) = Z v; rw [← mul_apply_eq_comp, hZ_P0]
    have hwQp0 : Qp0 w = w := by
      have h0 : Qp w = 0 := by
        change (Qp * Z * Qm) u = 0; rw [hQpZQm]; simp
      change w - Qp0 w = 0 at h0
      exact (sub_eq_zero.1 h0).symm
    have hw_Za : ‖(Z†) w‖ ^ 2 ≤ a * ‖w‖ ^ 2 := by
      have hle := hQp0_le w; rw [hwQp0] at hle
      have hval : RCLike.re ⟪H w, w⟫_ℂ = ‖(Z†) w‖ ^ 2 := by
        rw [hH_P0 w hwP0, mul_apply_eq_comp,
          ← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq (𝕜 := ℂ) ((Z†) w)]
      linarith
    -- Cauchy–Schwarz: `‖w‖^4 = ⟪v, (Z†) w⟫^2 ≤ ‖v‖^2 * ‖(Z†) w‖^2 ≤ (‖w‖^2 / b) * (a * ‖w‖^2)`!
    have hcs : ‖w‖ ^ 4 ≤ ‖v‖ ^ 2 * ‖(Z†) w‖ ^ 2 := by
      have h1 : ‖w‖ ^ 2 = ‖⟪v, (Z†) w⟫_ℂ‖ := by
        rw [ContinuousLinearMap.adjoint_inner_right]
        change ‖w‖ ^ 2 = ‖⟪w, w⟫_ℂ‖
        rw [inner_self_eq_ofReal_norm_sq w, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _)]
      have h2 : ‖⟪v, (Z†) w⟫_ℂ‖ ≤ ‖v‖ * ‖(Z†) w‖ := norm_inner_le_norm v ((Z†) w)
      have h3 := pow_le_pow_left₀ (sq_nonneg ‖w‖) (h1.le.trans h2) 2
      simpa [mul_pow, ← pow_mul] using h3
    have hmul := mul_le_mul_of_nonneg_left hcs hb_pos.le
    have hstep1 : b * (‖v‖ ^ 2 * ‖(Z†) w‖ ^ 2) ≤ ‖w‖ ^ 2 * (a * ‖w‖ ^ 2) := by
      calc b * (‖v‖ ^ 2 * ‖(Z†) w‖ ^ 2) = (b * ‖v‖ ^ 2) * ‖(Z†) w‖ ^ 2 := by ring
        _ ≤ ‖w‖ ^ 2 * (a * ‖w‖ ^ 2) :=
            mul_le_mul hv_Z hw_Za (sq_nonneg _) (sq_nonneg _)
    have hw4_pos : 0 < ‖w‖ ^ 4 := pow_pos (norm_pos_iff.2 hw_ne) 4
    have : b * ‖w‖ ^ 4 ≤ a * ‖w‖ ^ 4 := by linarith [hstep1, show ‖w‖ ^ 2 * (a * ‖w‖ ^ 2) = a * ‖w‖ ^ 4 by ring]
    nlinarith
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hcomb : 2 * ‖Z‖ ^ 2 ≤ (2 / (m : ℝ)) * max ((m : ℝ) / 2) (‖Z‖ ^ 2) := h2_le_δ.trans hδ_le
  by_cases hle : ‖Z‖ ^ 2 ≤ (m : ℝ) / 2
  · rw [max_eq_left hle] at hcomb
    have : (2 / (m : ℝ)) * ((m : ℝ) / 2) = 1 := by field_simp [hm_pos.ne']
    linarith
  · push Not at hle
    rw [max_eq_right hle.le] at hcomb
    have hmul := mul_le_mul_of_nonneg_left hcomb hm_pos.le
    have hsimp : (m : ℝ) * ((2 / (m : ℝ)) * ‖Z‖ ^ 2) = 2 * ‖Z‖ ^ 2 := by field_simp [hm_pos.ne']
    rw [hsimp] at hmul
    nlinarith

set_option maxHeartbeats 800000 in
/-- **Direct-sum ODE invariance in `k_ℂ`:** If `Z : [0, ∞) → B(Hc H)` is continuous on `[0, ∞)`,
starts at `Z 0 ∈ k_ℂ`, and satisfies `Ż(t) = Z(t) - [[Z(t), Z(t)†], Z(t)]` for all `t ≥ 0`, then
`Z(t) ∈ k_ℂ` for all `t ≥ 0`. -/
theorem ode_solution_mem_complexifyLieSubmodule [CompleteSpace H]
    {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_closed : IsClosed (k : Set (H →L[ℝ] H)))
    (hk_skew : ∀ B ∈ k, B† = -B)
    (hk_lie : ∀ B ∈ k, ∀ C ∈ k, opBracket B C ∈ k)
    {Z : ℝ → Hc H →L[ℂ] Hc H}
    (hZ0 : Z 0 ∈ complexifyLieSubmodule k)
    (hZ_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt Z (Z t - opBracketC (opBracketC (Z t) ((Z t)†)) (Z t)) (Set.Ici 0) t) :
    ∀ t ≥ (0 : ℝ), Z t ∈ complexifyLieSubmodule k := by
  let kC := complexifyLieSubmodule k
  have hkC_closed : IsClosed (kC : Set (Hc H →L[ℂ] Hc H)) := isClosed_complexifyLieSubmodule hk_closed
  have : CompleteSpace kC := hkC_closed.completeSpace_coe
  have hZ_cont : ContinuousOn Z (Set.Ici 0) := fun t ht => (hZ_deriv t ht).continuousWithinAt
  have hkC_br : ∀ W ∈ kC, W - opBracketC (opBracketC W (W†)) W ∈ kC := fun W hW =>
    kC.sub_mem hW (complexifyLieSubmodule_bracket_mem hk_lie
      (complexifyLieSubmodule_bracket_mem hk_lie hW (complexifyLieSubmodule_adjoint_mem hk_skew hW)) hW)
  -- Helper: Lipschitz constant for `F(W) = W - [[W, W†], W]` on any ball of radius `R`.
  let F : (Hc H →L[ℂ] Hc H) → (Hc H →L[ℂ] Hc H) := fun W => W - opBracketC (opBracketC W (W†)) W
  have hF_lip : ∀ R ≥ (0 : ℝ), ∀ U V : Hc H →L[ℂ] Hc H, ‖U‖ ≤ R → ‖V‖ ≤ R →
      ‖F U - F V‖ ≤ (1 + 12 * R ^ 2) * ‖U - V‖ := by
    intro R hR U V hU hV
    have htri : ∀ A B C : Hc H →L[ℂ] Hc H, ‖opBracketC (opBracketC A B) C‖ ≤ 4 * ‖A‖ * ‖B‖ * ‖C‖ := by
      intro A B C
      have h1 : ‖opBracketC A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
        unfold opBracketC; calc ‖A * B - B * A‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
          _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = 2 * ‖A‖ * ‖B‖ := by ring
      have h2 : ‖opBracketC (opBracketC A B) C‖ ≤ 2 * ‖opBracketC A B‖ * ‖C‖ := by
        unfold opBracketC; calc _ ≤ ‖opBracketC A B * C‖ + ‖C * opBracketC A B‖ := norm_sub_le _ _
          _ ≤ ‖opBracketC A B‖ * ‖C‖ + ‖C‖ * ‖opBracketC A B‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = 2 * ‖opBracketC A B‖ * ‖C‖ := by ring
      nlinarith [norm_nonneg C]
    have hdiff : opBracketC (opBracketC U (U†)) U - opBracketC (opBracketC V (V†)) V =
        opBracketC (opBracketC (U - V) (U†)) U + opBracketC (opBracketC V ((U - V)†)) U +
          opBracketC (opBracketC V (V†)) (U - V) := by
      simp only [opBracketC, map_sub, mul_sub, sub_mul]; abel
    have hdb : ‖opBracketC (opBracketC U (U†)) U - opBracketC (opBracketC V (V†)) V‖ ≤
        12 * R ^ 2 * ‖U - V‖ := by
      rw [hdiff]
      have h1 := htri (U - V) (U†) U
      have h2 := htri V ((U - V)†) U
      have h3 := htri V (V†) (U - V)
      rw [ContinuousLinearMap.adjoint.norm_map] at h1 h2 h3
      have h1' : 4 * ‖U - V‖ * ‖U‖ * ‖U‖ ≤ 4 * R ^ 2 * ‖U - V‖ := by
        have hUU : ‖U‖ * ‖U‖ ≤ R ^ 2 := by nlinarith [hU, hR, norm_nonneg U]
        nlinarith [hUU, norm_nonneg (U - V)]
      have h2' : 4 * ‖V‖ * ‖U - V‖ * ‖U‖ ≤ 4 * R ^ 2 * ‖U - V‖ := by
        have hVU : ‖V‖ * ‖U‖ ≤ R ^ 2 := by nlinarith [hU, hV, hR, norm_nonneg U, norm_nonneg V]
        nlinarith [hVU, norm_nonneg (U - V)]
      have h3' : 4 * ‖V‖ * ‖V‖ * ‖U - V‖ ≤ 4 * R ^ 2 * ‖U - V‖ := by
        have hVV : ‖V‖ * ‖V‖ ≤ R ^ 2 := by nlinarith [hV, hR, norm_nonneg V]
        nlinarith [hVV, norm_nonneg (U - V)]
      calc ‖opBracketC (opBracketC (U - V) (U†)) U + opBracketC (opBracketC V ((U - V)†)) U +
              opBracketC (opBracketC V (V†)) (U - V)‖
          ≤ ‖opBracketC (opBracketC (U - V) (U†)) U‖ + ‖opBracketC (opBracketC V ((U - V)†)) U‖ +
              ‖opBracketC (opBracketC V (V†)) (U - V)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ 4 * R ^ 2 * ‖U - V‖ + 4 * R ^ 2 * ‖U - V‖ + 4 * R ^ 2 * ‖U - V‖ := by linarith
        _ = 12 * R ^ 2 * ‖U - V‖ := by ring
    have hEq : F U - F V = (U - V) - (opBracketC (opBracketC U (U†)) U - opBracketC (opBracketC V (V†)) V) := by
      dsimp [F]; abel
    rw [hEq]
    calc ‖(U - V) - (opBracketC (opBracketC U (U†)) U - opBracketC (opBracketC V (V†)) V)‖
        ≤ ‖U - V‖ + ‖opBracketC (opBracketC U (U†)) U - opBracketC (opBracketC V (V†)) V‖ := norm_sub_le _ _
      _ ≤ ‖U - V‖ + 12 * R ^ 2 * ‖U - V‖ := add_le_add le_rfl hdb
      _ = (1 + 12 * R ^ 2) * ‖U - V‖ := by ring
  -- Fix any target `T ≥ 0` and show `∀ t ∈ [0, T], Z t ∈ kC` via `sSup`.
  intro T hT
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T) := isCompact_Icc
  obtain ⟨M0, hM0_bd⟩ := hcomp.exists_bound_of_continuousOn
    (hZ_cont.mono (fun t ht => ht.1))
  set R : ℝ := max M0 0 + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right M0 0]
  have hZ_bnd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖Z t‖ ≤ R := fun t ht =>
    (hM0_bd t ht).trans (by dsimp [R]; linarith [le_max_left M0 0])
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) T | Z t ∈ kC}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hT⟩, hZ0⟩
  have hS_closed : IsClosed S := by
    have hEq : S = Set.Icc (0 : ℝ) T ∩ Z ⁻¹' (kC : Set (Hc H →L[ℂ] Hc H)) := rfl
    -- `hZ_cont` is continuous on `Set.Ici 0 ⊇ Set.Icc 0 T`.
    rw [isClosed_iff_forall_filter]
    intro x ℱ hne hle hlim
    have hS_mem : S ∈ ℱ := Filter.le_principal_iff.1 hle
    have hx_Icc : x ∈ Set.Icc (0 : ℝ) T :=
      isClosed_Icc.mem_of_tendsto hlim (Filter.mem_of_superset hS_mem fun _ h => h.1)
    refine ⟨hx_Icc, ?_⟩
    have hZlim : Tendsto Z ℱ (𝓝 (Z x)) :=
      (hZ_cont x hx_Icc.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Filter.mem_of_superset hS_mem fun _ h => h.1.1))
    exact hkC_closed.mem_of_tendsto hZlim
      (Filter.mem_of_superset hS_mem fun _ h => h.2)
  set s : ℝ := sSup S
  have hs_mem : s ∈ S :=
    hS_closed.csSup_mem ⟨0, h0S⟩ ⟨T, fun _ h => h.1.2⟩
  have hs_eq : s = T := by
    by_contra hne
    have hs_lt : s < T := lt_of_le_of_ne hs_mem.1.2 hne
    -- Build a local ODE solution `Y` inside `kC` starting from `Z s ∈ kC`!
    let Fk : kC → kC := fun W => ⟨F W.1, hkC_br W.1 W.2⟩
    set R' : ℝ := R + 1
    set L : ℝ := 1 + 12 * R' ^ 2
    set M_F : ℝ := R' + 4 * R' ^ 3
    have hF_bd : ∀ W : kC, ‖W‖ ≤ R' → ‖Fk W‖ ≤ M_F := fun W hW => by
      change ‖W.1‖ ≤ R' at hW
      change ‖W.1 - opBracketC (opBracketC W.1 (W.1†)) W.1‖ ≤ R' + 4 * R' ^ 3
      have h1 : ‖opBracketC W.1 (W.1†)‖ ≤ 2 * R' ^ 2 := by
        unfold opBracketC
        calc ‖W.1 * W.1† - W.1† * W.1‖ ≤ ‖W.1 * W.1†‖ + ‖W.1† * W.1‖ := norm_sub_le _ _
          _ ≤ ‖W.1‖ * ‖W.1†‖ + ‖W.1†‖ * ‖W.1‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ R' * R' + R' * R' := by
              rw [ContinuousLinearMap.adjoint.norm_map]; nlinarith [norm_nonneg W.1]
          _ = 2 * R' ^ 2 := by ring
      have h2 : ‖opBracketC (opBracketC W.1 (W.1†)) W.1‖ ≤ 4 * R' ^ 3 := by
        unfold opBracketC
        calc _ ≤ ‖opBracketC W.1 (W.1†) * W.1‖ + ‖W.1 * opBracketC W.1 (W.1†)‖ := norm_sub_le _ _
          _ ≤ ‖opBracketC W.1 (W.1†)‖ * ‖W.1‖ + ‖W.1‖ * ‖opBracketC W.1 (W.1†)‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ 2 * R' ^ 2 * R' + R' * (2 * R' ^ 2) := by nlinarith [norm_nonneg W.1, norm_nonneg (opBracketC W.1 (W.1†))]
          _ = 4 * R' ^ 3 := by ring
      calc ‖W.1 - opBracketC (opBracketC W.1 (W.1†)) W.1‖ ≤ ‖W.1‖ + ‖opBracketC (opBracketC W.1 (W.1†)) W.1‖ := norm_sub_le _ _
        _ ≤ R' + 4 * R' ^ 3 := add_le_add hW h2
    set δ : ℝ := min (T - s) (min (1 / (2 * M_F + 1)) (1 / (2 * L)))
    have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by positivity) (by positivity))
    have hδ_M : δ * M_F ≤ 1 := by
      have h1 : δ ≤ 1 / (2 * M_F + 1) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ M_F)
      calc δ * M_F ≤ (1 / (2 * M_F + 1)) * M_F := h2
        _ = M_F / (2 * M_F + 1) := by ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ M_F by positivity]
    have hδ_L : δ * L < 1 := by
      have h1 : δ ≤ 1 / (2 * L) := (min_le_right _ _).trans (min_le_right _ _)
      have hLpos : 0 < L := by positivity
      calc δ * L ≤ (1 / (2 * L)) * L := mul_le_mul_of_nonneg_right h1 hLpos.le
        _ = 1 / 2 := by field_simp [hLpos.ne']
        _ < 1 := by norm_num
    obtain ⟨Y, hY_cont, hY0, hY_bnd, -, hY_deriv⟩ := exists_local_ode_of_lipschitz
      (f := Fk) (x₀ := (⟨Z s, hs_mem.2⟩ : kC)) (R := 1) (M := M_F) (L := L) (τ := δ)
      zero_le_one (by positivity) (by positivity) hδ_pos hδ_M hδ_L
      (fun U hU => hF_bd U (by
        have hU1 : ‖U - ⟨Z s, hs_mem.2⟩‖ ≤ 1 := by
          have := Metric.mem_closedBall.1 hU; rwa [dist_eq_norm] at this
        have htri := norm_le_norm_sub_add U ⟨Z s, hs_mem.2⟩
        change ‖U.1‖ ≤ ‖U - ⟨Z s, hs_mem.2⟩‖ + ‖Z s‖ at htri
        have hZs := hZ_bnd s hs_mem.1
        change ‖U.1‖ ≤ R + 1; linarith))
      (fun U hU V hV => by
        have hU1 : ‖U - ⟨Z s, hs_mem.2⟩‖ ≤ 1 := by
          have := Metric.mem_closedBall.1 hU; rwa [dist_eq_norm] at this
        have hV1 : ‖V - ⟨Z s, hs_mem.2⟩‖ ≤ 1 := by
          have := Metric.mem_closedBall.1 hV; rwa [dist_eq_norm] at this
        have hU' : ‖U.1‖ ≤ R' := by
          have htri := norm_le_norm_sub_add U ⟨Z s, hs_mem.2⟩
          change ‖U.1‖ ≤ ‖U - ⟨Z s, hs_mem.2⟩‖ + ‖Z s‖ at htri
          have hZs := hZ_bnd s hs_mem.1
          change ‖U.1‖ ≤ R + 1; linarith
        have hV' : ‖V.1‖ ≤ R' := by
          have htri := norm_le_norm_sub_add V ⟨Z s, hs_mem.2⟩
          change ‖V.1‖ ≤ ‖V - ⟨Z s, hs_mem.2⟩‖ + ‖Z s‖ at htri
          have hZs := hZ_bnd s hs_mem.1
          change ‖V.1‖ ≤ R + 1; linarith
        exact hF_lip R' (by positivity) U.1 V.1 hU' hV')
    -- Show `Z (s + δ) = (Y δ).1` via supremum norm on `[0, δ]` (contraction `δ * L < 1`)!
    let diff : ℝ → Hc H →L[ℂ] Hc H := fun u => Z (s + u) - (Y u).1
    have hdiff_cont : ContinuousOn diff (Set.Icc 0 δ) := by
      refine (hZ_cont.comp (continuous_const.add continuous_id).continuousOn
        (fun u hu => by change 0 ≤ s + u; linarith [hs_mem.1.1, hu.1])).sub ?_
      exact (kC.subtypeL.continuous.comp_continuousOn hY_cont)
    obtain ⟨u_max, hu_max_mem, hu_max_ge⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, hδ_pos.le⟩
        (continuous_norm.comp_continuousOn hdiff_cont)
    have hdiff_int : ∀ u ∈ Set.Icc (0 : ℝ) δ,
        diff u = ∫ τ in (0 : ℝ)..u, (F (Z (s + τ)) - F (Y τ).1) := fun u hu => by
      have hderiv : ∀ τ ∈ Set.Icc (0 : ℝ) u,
          HasDerivWithinAt diff (F (Z (s + τ)) - F (Y τ).1) (Set.Icc 0 u) τ := fun τ hτ => by
        have h1 : HasDerivWithinAt (fun r => Z (s + r)) (F (Z (s + τ))) (Set.Icc 0 u) τ := by
          have hd := (hZ_deriv (s + τ) (by linarith [hs_mem.1.1, hτ.1])).mono
            (fun y hy => hy : Set.Ici (0 : ℝ) ⊆ Set.Ici 0)
          have hcomp := hd.scomp τ ((hasDerivWithinAt_id τ (Set.Icc 0 u)).const_add s)
            (fun r hr => by change 0 ≤ s + r; linarith [hs_mem.1.1, hr.1])
          rw [one_smul] at hcomp
          exact hcomp
        have h2 : HasDerivWithinAt (fun r => (Y r).1) (F (Y τ).1) (Set.Icc 0 u) τ := by
          let incR : kC →L[ℝ] (Hc H →L[ℂ] Hc H) := kC.subtypeL.restrictScalars ℝ
          exact incR.hasFDerivAt.comp_hasDerivWithinAt τ
            ((hY_deriv τ ⟨hτ.1, hτ.2.trans hu.2⟩).mono (fun r hr => ⟨hr.1, hr.2.trans hu.2⟩))
        exact h1.sub h2
      have hcont_f : ContinuousOn (fun τ => F (Z (s + τ)) - F (Y τ).1) (Set.Icc 0 u) := by
        have hF_cont : Continuous F := by
          dsimp [F, opBracketC]
          exact continuous_id.sub
            (((continuous_id.mul ContinuousLinearMap.adjoint.continuous).sub
              (ContinuousLinearMap.adjoint.continuous.mul continuous_id)).mul continuous_id |>.sub
              (continuous_id.mul ((continuous_id.mul ContinuousLinearMap.adjoint.continuous).sub
                (ContinuousLinearMap.adjoint.continuous.mul continuous_id))))
        exact (hF_cont.comp_continuousOn (hZ_cont.comp (continuous_const.add continuous_id).continuousOn
          (fun r hr => by change 0 ≤ s + r; linarith [hs_mem.1.1, hr.1]))).sub
          (hF_cont.comp_continuousOn (kC.subtypeL.continuous.comp_continuousOn
            (hY_cont.mono (fun r hr => ⟨hr.1, hr.2.trans hu.2⟩))))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1
        (hdiff_cont.mono (fun r hr => ⟨hr.1, hr.2.trans hu.2⟩))
        (fun τ hτ => (hderiv τ ⟨hτ.1.le, hτ.2.le⟩).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
        (hcont_f.intervalIntegrable_of_Icc hu.1)
      have hd0 : diff 0 = 0 := by dsimp [diff]; rw [add_zero, hY0, sub_self]
      rw [hd0, sub_zero] at hftc
      exact hftc.symm
    have hmax_le : ‖diff u_max‖ ≤ (δ * L) * ‖diff u_max‖ := by
      conv_lhs => rw [hdiff_int u_max hu_max_mem]
      calc ‖∫ τ in (0 : ℝ)..u_max, (F (Z (s + τ)) - F (Y τ).1)‖
          ≤ (L * ‖diff u_max‖) * |u_max - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => ?_
            rw [Set.uIoc_of_le hu_max_mem.1] at hτ
            have hτ_mem : τ ∈ Set.Icc (0 : ℝ) δ := ⟨hτ.1.le, hτ.2.trans hu_max_mem.2⟩
            have hZsτ : ‖Z (s + τ)‖ ≤ R' :=
              (hZ_bnd (s + τ) ⟨by linarith [hs_mem.1.1, hτ_mem.1],
                by have : δ ≤ T - s := min_le_left _ _; linarith [hτ_mem.2]⟩).trans (by dsimp [R']; linarith)
            have hYτ : ‖(Y τ).1‖ ≤ R' := by
              have htri := norm_le_norm_sub_add (Y τ) ⟨Z s, hs_mem.2⟩
              change ‖(Y τ).1‖ ≤ ‖Y τ - ⟨Z s, hs_mem.2⟩‖ + ‖Z s‖ at htri
              have hZs := hZ_bnd s hs_mem.1
              have hb : ‖Y τ - ⟨Z s, hs_mem.2⟩‖ ≤ 1 := by
                have h := Metric.mem_closedBall.1 (hY_bnd τ hτ_mem); rwa [dist_eq_norm] at h
              change ‖(Y τ).1‖ ≤ R + 1; linarith
            calc ‖F (Z (s + τ)) - F (Y τ).1‖ ≤ L * ‖diff τ‖ := hF_lip R' (by positivity) _ _ hZsτ hYτ
              _ ≤ L * ‖diff u_max‖ := mul_le_mul_of_nonneg_left (hu_max_ge hτ_mem) (by positivity)
        _ = L * ‖diff u_max‖ * u_max := by rw [sub_zero, abs_of_nonneg hu_max_mem.1]
        _ ≤ L * ‖diff u_max‖ * δ := mul_le_mul_of_nonneg_left hu_max_mem.2 (by positivity)
        _ = (δ * L) * ‖diff u_max‖ := by ring
    have hmax0 : ‖diff u_max‖ = 0 := by nlinarith [norm_nonneg (diff u_max)]
    have hZδ : Z (s + δ) = (Y δ).1 := by
      have hle : ‖diff δ‖ ≤ 0 := hmax0 ▸ hu_max_ge ⟨hδ_pos.le, le_rfl⟩
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hle (norm_nonneg _)))
    have hmem_δ : s + δ ∈ S :=
      ⟨⟨by linarith [hs_mem.1.1], by have : δ ≤ T - s := min_le_left _ _; linarith⟩,
        hZδ ▸ (Y δ).2⟩
    have hle_s : s + δ ≤ s := le_csSup ⟨T, fun _ h => h.1.2⟩ hmem_δ
    linarith
  rw [← hs_eq]
  exact hs_mem.2

/-- **Stage `r = m` divergence bound:** if `Z(t) ∈ k_ℂ` solves `Ż = Z - [[Z, Z†], Z]` on `[0, ∞)`
with `Z(t) ≠ 0`, `‖Z(t)‖ ≤ M_bnd`, and `∀ A B ∈ k, ‖[A, B]‖ ≤ (2 / m) ‖A‖ ‖B‖` (`m ≥ 1`), then
`∀ T ≥ 0, ∀ ε > 0, ∃ t ≥ T, (m : ℝ) / 2 - ε ≤ ‖opBracketC (Z t) ((Z t)†)‖`. -/
theorem exists_large_commutator_of_ode_bounded [CompleteSpace H]
    (hSinclair : SinclairSpectralRadius.{u})
    {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_closed : IsClosed (k : Set (H →L[ℝ] H)))
    (hk_skew : ∀ B ∈ k, B† = -B)
    (hk_lie : ∀ B ∈ k, ∀ C ∈ k, opBracket B C ∈ k)
    {m : ℕ} (hm : 1 ≤ m)
    (hα_le : ∀ A ∈ k, ∀ B ∈ k, ‖opBracket A B‖ ≤ (2 / (m : ℝ)) * ‖A‖ * ‖B‖)
    {Z : ℝ → Hc H →L[ℂ] Hc H} {M_bnd : ℝ}
    (hZ_kC : ∀ t ≥ (0 : ℝ), Z t ∈ complexifyLieSubmodule k)
    (hZ_ne : ∀ t ≥ (0 : ℝ), Z t ≠ 0)
    (hZ_bnd : ∀ t ≥ (0 : ℝ), ‖Z t‖ ≤ M_bnd)
    (hZ_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt Z (Z t - opBracketC (opBracketC (Z t) ((Z t)†)) (Z t)) (Set.Ici 0) t) :
    ∀ T ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ t ≥ T, (m : ℝ) / 2 - ε ≤ ‖opBracketC (Z t) ((Z t)†)‖ := by
  intro T hT ε hε
  by_contra hno; push Not at hno
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set η : ℝ := min (1 / 2) (2 * ε / (m : ℝ))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  -- For every `t ≥ T`, `‖[H(t), Z(t)]‖ ≤ (1 - η) ‖Z(t)‖`!
  have hbr_le : ∀ t ≥ T, ‖opBracketC (opBracketC (Z t) ((Z t)†)) (Z t)‖ ≤ (1 - η) * ‖Z t‖ := by
    intro t ht
    have ht0 : 0 ≤ t := hT.trans ht
    obtain ⟨Hr, hHr_k, hHr_eq⟩ := commutator_real_part_mem hk_skew hk_lie (hZ_kC t ht0)
    obtain ⟨L, _, _, hL_kC, hL_le, _⟩ := adOpC_norm_eq_and_approx_eig hSinclair hk_closed hk_skew hk_lie hHr_k
    have hL_bd : L ≤ (2 / (m : ℝ)) * ‖Hr‖ := hL_le ((2 / (m : ℝ)) * ‖Hr‖) (by positivity)
      (fun B hB => hα_le Hr hHr_k B hB)
    have hHr_norm : ‖Hr‖ = ‖opBracketC (Z t) ((Z t)†)‖ := by
      rw [hHr_eq, norm_smul, norm_neg, Complex.norm_I, one_mul, Hc.opC_norm_eq]
    have hlt := hno t ht
    have hL_lt : L ≤ 1 - η := by
      have h1 : (2 / (m : ℝ)) * ‖Hr‖ ≤ (2 / (m : ℝ)) * ((m : ℝ) / 2 - ε) := by
        rw [hHr_norm]; exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
      have h2 : (2 / (m : ℝ)) * ((m : ℝ) / 2 - ε) = 1 - 2 * ε / (m : ℝ) := by field_simp [hm_pos.ne']
      have h3 : η ≤ 2 * ε / (m : ℝ) := min_le_right _ _
      linarith
    rw [hHr_eq]
    exact (hL_kC (Z t) (hZ_kC t ht0)).trans (mul_le_mul_of_nonneg_right hL_lt (norm_nonneg _))
  -- Show `g(t) := exp(- (η/2) * (t - T)) * ‖Z t‖ ≥ ‖Z T‖` for all `t ≥ T`!
  let g : ℝ → ℝ := fun t => Real.exp (-(η / 2) * (t - T)) * ‖Z t‖
  have hg_cont : ContinuousOn g (Set.Ici T) :=
    (Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
      (continuous_norm.comp_continuousOn (fun t ht => (hZ_deriv t (hT.trans ht)).continuousWithinAt.mono
        (fun s hs => hT.trans hs)))
  have hg_loc : ∀ t ≥ T, ∃ δ > (0 : ℝ), ∀ h ∈ Set.Ioc (0 : ℝ) δ, g t ≤ g (t + h) := by
    intro t ht
    have ht0 : 0 ≤ t := hT.trans ht
    have hZt_pos : 0 < ‖Z t‖ := norm_pos_iff.2 (hZ_ne t ht0)
    -- `hasDerivWithinAt` at `t` on `[0, ∞)` gives `Z(t + h) = Z(t) + h • (Z(t) - [H, Z]) + o(h)`.
    have hlim : Tendsto (fun h : ℝ => h⁻¹ • (Z (t + h) - Z t) - (Z t - opBracketC (opBracketC (Z t) ((Z t)†)) (Z t)))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.1
        ((hZ_deriv t ht0).mono (fun s hs => lt_of_le_of_lt ht0 (Set.mem_Ioi.1 hs) |>.le : Set.Ioi t ⊆ Set.Ici 0))
      have hadd : Tendsto (fun h : ℝ => t + h) (𝓝[>] 0) (𝓝 t) := by
        have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa using (tendsto_const_nhds (x := t)).add h0
      have h2 := h1.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun h => t + h)
        hadd
        (eventually_nhdsWithin_of_forall fun h hh =>
          ⟨by change t < t + h; linarith [Set.mem_Ioi.1 hh],
           fun h0 => by rw [Set.mem_singleton_iff] at h0; linarith [Set.mem_Ioi.1 hh]⟩))
      have hsub := h2.sub (tendsto_const_nhds (x := Z t - opBracketC (opBracketC (Z t) ((Z t)†)) (Z t)))
      rw [sub_self] at hsub
      refine hsub.congr' (eventually_nhdsWithin_of_forall fun h hh => ?_)
      simp only [Function.comp_def, slope_def_module, add_sub_cancel_left]
    have hrem : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ‖Z (t + h) - (Z t + h • (Z t - opBracketC (opBracketC (Z t) ((Z t)†)) (Z t)))‖ ≤
          (η / 4 * ‖Z t‖) * h := by
      filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < η / 4 * ‖Z t‖)),
        self_mem_nhdsWithin] with h hh hpos
      rw [dist_zero_right] at hh
      have hpos' : 0 < h := hpos
      have hmul := mul_le_mul_of_nonneg_right hh.le hpos'.le
      have hEq : h • (h⁻¹ • (Z (t + h) - Z t) - (Z t - opBracketC (opBracketC (Z t) ((Z t)†)) (Z t))) =
          Z (t + h) - (Z t + h • (Z t - opBracketC (opBracketC (Z t) ((Z t)†)) (Z t))) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hpos'.ne', one_smul, sub_add_eq_sub_sub]
      rw [← hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hpos', mul_comm]
      exact hmul
    -- Also `exp(-(η/2) h) * (1 + (3/4) η h) ≥ 1` for small `h > 0`!
    have hexp_ge : ∀ᶠ h in 𝓝[>] (0 : ℝ), 1 ≤ Real.exp (-(η / 2) * h) * (1 + (3 * η / 4) * h) := by
      have hd : HasDerivAt (fun h : ℝ => Real.exp (-(η / 2) * h) * (1 + (3 * η / 4) * h)) (η / 4) 0 := by
        have h1 : HasDerivAt (fun h : ℝ => Real.exp (-(η / 2) * h)) (-(η / 2) * 1) 0 := by
          have hc := (Real.hasDerivAt_exp (-(η / 2) * 0)).comp 0 ((hasDerivAt_id 0).const_mul (-(η / 2)))
          simpa [Function.comp_def, mul_comm] using hc
        have h2 : HasDerivAt (fun h : ℝ => 1 + (3 * η / 4) * h) (3 * η / 4) 0 := by
          simpa using ((hasDerivAt_id 0).const_mul (3 * η / 4)).const_add 1
        convert h1.mul h2 using 1; simp; ring
      have hsl := hasDerivAt_iff_tendsto_slope.1 hd
      filter_upwards [(hsl.mono_left (nhdsWithin_mono 0 (fun x (hx : (0 : ℝ) < x) => ne_of_gt hx))).eventually
        (Ioi_mem_nhds (by positivity : (0 : ℝ) < η / 4)), self_mem_nhdsWithin] with h hh hpos
      have hpos' : 0 < h := hpos
      simp only [slope_def_field, sub_zero, Real.exp_zero, mul_zero, add_zero, mul_one] at hh
      have hmul := mul_pos hh hpos'
      rw [div_mul_cancel₀ _ hpos'.ne'] at hmul
      linarith
    obtain ⟨δ, hδ, hboth⟩ := Metric.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hrem.and hexp_ge))
    refine ⟨δ / 2, by positivity, fun h hh => ?_⟩
    have hmem : h ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh.1]; linarith [hh.2]
    obtain ⟨hr, he⟩ := hboth hmem hh.1
    have hnorm_ge : (1 + (3 * η / 4) * h) * ‖Z t‖ ≤ ‖Z (t + h)‖ := by
      have htri1 := norm_sub_norm_le (Z t + h • (Z t - opBracketC (opBracketC (Z t) ((Z t)†)) (Z t))) (Z (t + h))
      rw [norm_sub_rev] at htri1
      have htri2 : ‖(1 + h) • Z t‖ - ‖h • opBracketC (opBracketC (Z t) ((Z t)†)) (Z t)‖ ≤
          ‖Z t + h • (Z t - opBracketC (opBracketC (Z t) ((Z t)†)) (Z t))‖ := by
        have hEq : Z t + h • (Z t - opBracketC (opBracketC (Z t) ((Z t)†)) (Z t)) =
            (1 + h) • Z t - h • opBracketC (opBracketC (Z t) ((Z t)†)) (Z t) := by
          rw [smul_sub, add_smul, one_smul]; abel
        rw [hEq]
        linarith [norm_sub_norm_le ((1 + h) • Z t) (h • opBracketC (opBracketC (Z t) ((Z t)†)) (Z t))]
      have hsc1 : ‖(1 + h) • Z t‖ = (1 + h) * ‖Z t‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hh.1])]
      have hsc2 : ‖h • opBracketC (opBracketC (Z t) ((Z t)†)) (Z t)‖ ≤ h * ((1 - η) * ‖Z t‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh.1]
        exact mul_le_mul_of_nonneg_left (hbr_le t ht) hh.1.le
      rw [hsc1] at htri2
      nlinarith
    have hexp_eq : Real.exp (-(η / 2) * (t + h - T)) =
        Real.exp (-(η / 2) * (t - T)) * Real.exp (-(η / 2) * h) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [g]
    rw [hexp_eq, mul_assoc]
    have hmul1 : Real.exp (-(η / 2) * h) * ((1 + (3 * η / 4) * h) * ‖Z t‖) ≤
        Real.exp (-(η / 2) * h) * ‖Z (t + h)‖ :=
      mul_le_mul_of_nonneg_left hnorm_ge (Real.exp_pos _).le
    have hmul2 : ‖Z t‖ ≤ Real.exp (-(η / 2) * h) * ((1 + (3 * η / 4) * h) * ‖Z t‖) := by
      rw [← mul_assoc]
      calc ‖Z t‖ = 1 * ‖Z t‖ := (one_mul _).symm
        _ ≤ (Real.exp (-(η / 2) * h) * (1 + (3 * η / 4) * h)) * ‖Z t‖ :=
            mul_le_mul_of_nonneg_right he (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (hmul2.trans hmul1) (Real.exp_pos _).le
  -- By `sSup` connectedness on `[T, T₁]`, `g T ≤ g T₁` for every `T₁ ≥ T`!
  have hg_ge : ∀ T₁ ≥ T, g T ≤ g T₁ := by
    intro T₁ hT₁
    set S : Set ℝ := {t ∈ Set.Icc T T₁ | g T ≤ g t}
    have hTS : T ∈ S := ⟨⟨le_rfl, hT₁⟩, le_rfl⟩
    have hS_closed : IsClosed S := by
      rw [isClosed_iff_forall_filter]
      intro x ℱ _ hle hlim
      have hS_mem : S ∈ ℱ := Filter.le_principal_iff.1 hle
      have hx_Icc : x ∈ Set.Icc T T₁ :=
        isClosed_Icc.mem_of_tendsto hlim (Filter.mem_of_superset hS_mem fun _ h => h.1)
      refine ⟨hx_Icc, ?_⟩
      have hglim : Tendsto g ℱ (𝓝 (g x)) :=
        (hg_cont x hx_Icc.1).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id hlim
            (Filter.mem_of_superset hS_mem fun _ h => h.1.1))
      exact ge_of_tendsto hglim (Filter.mem_of_superset hS_mem fun _ h => h.2)
    set s : ℝ := sSup S
    have hs_mem : s ∈ S := hS_closed.csSup_mem ⟨T, hTS⟩ ⟨T₁, fun _ h => h.1.2⟩
    have hs_eq : s = T₁ := by
      by_contra hne
      have hs_lt : s < T₁ := lt_of_le_of_ne hs_mem.1.2 hne
      obtain ⟨δ, hδ, hstep⟩ := hg_loc s hs_mem.1.1
      set h : ℝ := min δ (T₁ - s)
      have hh_pos : 0 < h := lt_min hδ (by linarith)
      have hmem : s + h ∈ S :=
        ⟨⟨by linarith [hs_mem.1.1], by linarith [min_le_right δ (T₁ - s)]⟩,
          hs_mem.2.trans (hstep h ⟨hh_pos, min_le_left _ _⟩)⟩
      have hle := le_csSup ⟨T₁, fun _ h => h.1.2⟩ hmem
      linarith
    rw [← hs_eq]; exact hs_mem.2
  -- Contradiction: `‖Z T‖ * exp((η/2) * (T₁ - T)) ≤ ‖Z T₁‖ ≤ M_bnd` for arbitrarily large `T₁`!
  have hZT_pos : 0 < ‖Z T‖ := norm_pos_iff.2 (hZ_ne T hT)
  have hM_nn : 0 ≤ M_bnd := (norm_nonneg (Z T)).trans (hZ_bnd T hT)
  set Δ : ℝ := (2 / η) * (Real.log ((M_bnd + 1) / ‖Z T‖) + 1)
  have hΔ_pos : 0 < Δ := by
    have hlog : 0 ≤ Real.log ((M_bnd + 1) / ‖Z T‖) :=
      Real.log_nonneg (by rw [one_le_div hZT_pos]; linarith [hZ_bnd T hT])
    positivity
  have h1 := hg_ge (T + Δ) (by linarith)
  dsimp [g] at h1
  rw [sub_self, mul_zero, Real.exp_zero, one_mul, add_sub_cancel_left] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((η / 2) * Δ)).le
  conv_rhs at hmul =>
    rw [← mul_assoc, ← Real.exp_add, show (η / 2) * Δ + -(η / 2) * Δ = 0 by ring,
      Real.exp_zero, one_mul]
  have hexp_gt : (M_bnd + 1) / ‖Z T‖ < Real.exp ((η / 2) * Δ) := by
    have harg : (η / 2) * Δ = Real.log ((M_bnd + 1) / ‖Z T‖) + 1 := by
      dsimp [Δ]; field_simp [hη_pos.ne']
    rw [harg, Real.exp_add, Real.exp_log (by positivity)]
    have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 zero_lt_one
    nlinarith [show (0 : ℝ) < (M_bnd + 1) / ‖Z T‖ by positivity]
  have hlt : M_bnd + 1 < Real.exp ((η / 2) * Δ) * ‖Z T‖ := by
    have := mul_lt_mul_of_pos_right hexp_gt hZT_pos
    rwa [div_mul_cancel₀ _ hZT_pos.ne'] at this
  linarith [hZ_bnd (T + Δ) (by linarith)]

end AdNormComplex

section HilbertIsoAndProjTransport

/-- Complexification of a real Hilbert linear isometry equivalence `e : H₁ ≃ₗᵢ[ℝ] H₂`. -/
noncomputable def complexifyLinearIsometryEquiv
    {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) : Hc H₁ ≃ₗᵢ[ℂ] Hc H₂ where
  toFun z := ⟨e z.re, e z.im⟩
  invFun w := ⟨e.symm w.re, e.symm w.im⟩
  left_inv z := by apply Hc.ext <;> simp
  right_inv w := by apply Hc.ext <;> simp
  map_add' z₁ z₂ := by apply Hc.ext <;> simp
  map_smul' c z := by apply Hc.ext <;> simp [Hc.smul_def, map_sub, map_add, map_smul]
  norm_map' z := by
    have h1 := Hc.norm_sq_eq (⟨e z.re, e z.im⟩ : Hc H₂)
    have h2 := Hc.norm_sq_eq z
    dsimp only at h1
    rw [e.norm_map, e.norm_map] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h1.trans h2.symm)

/-- Conjugation of `H₁ →L[ℝ] H₁` by `e : H₁ ≃ₗᵢ[ℝ] H₂`. -/
noncomputable def conjRealIso
    {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) (T : H₁ →L[ℝ] H₁) : H₂ →L[ℝ] H₂ :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Conjugation of `Hc H₁ →L[ℂ] Hc H₁` by `e : H₁ ≃ₗᵢ[ℝ] H₂`. -/
noncomputable def conjComplexIso
    {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) (Z : Hc H₁ →L[ℂ] Hc H₁) : Hc H₂ →L[ℂ] Hc H₂ :=
  (complexifyLinearIsometryEquiv e).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Z.comp (complexifyLinearIsometryEquiv e).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem conjComplexIso_add
    {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) (S T : Hc H₁ →L[ℂ] Hc H₁) :
    conjComplexIso e (S + T) = conjComplexIso e S + conjComplexIso e T := by
  apply ContinuousLinearMap.ext; intro w; simp [conjComplexIso]

theorem conjComplexIso_sub
    {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) (S T : Hc H₁ →L[ℂ] Hc H₁) :
    conjComplexIso e (S - T) = conjComplexIso e S - conjComplexIso e T := by
  apply ContinuousLinearMap.ext; intro w; simp [conjComplexIso]

theorem conjComplexIso_smul
    {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) (c : ℂ) (T : Hc H₁ →L[ℂ] Hc H₁) :
    conjComplexIso e (c • T) = c • conjComplexIso e T := by
  apply ContinuousLinearMap.ext; intro w; simp [conjComplexIso]

theorem conjComplexIso_mul
    {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) (S T : Hc H₁ →L[ℂ] Hc H₁) :
    conjComplexIso e (S * T) = conjComplexIso e S * conjComplexIso e T := by
  apply ContinuousLinearMap.ext; intro w; simp [conjComplexIso]

theorem conjComplexIso_one
    {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) :
    conjComplexIso e 1 = 1 := by
  apply ContinuousLinearMap.ext; intro w; simp [conjComplexIso]

theorem conjComplexIso_zero
    {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) :
    conjComplexIso e 0 = 0 := by
  apply ContinuousLinearMap.ext; intro w; simp [conjComplexIso]

theorem conjComplexIso_opC
    {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) (T : H₁ →L[ℝ] H₁) :
    conjComplexIso e (Hc.opC T) = Hc.opC (conjRealIso e T) := by
  apply ContinuousLinearMap.ext; intro w; apply Hc.ext <;> rfl

theorem conjComplexIso_adjoint
    {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) (T : Hc H₁ →L[ℂ] Hc H₁) :
    (conjComplexIso e T)† = conjComplexIso e (T†) := by
  apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  let eC := complexifyLinearIsometryEquiv e
  change ⟪x, eC (T (eC.symm y))⟫_ℂ = ⟪eC ((T†) (eC.symm x)), y⟫_ℂ
  calc ⟪x, eC (T (eC.symm y))⟫_ℂ
      = ⟪eC (eC.symm x), eC (T (eC.symm y))⟫_ℂ := by rw [eC.apply_symm_apply]
    _ = ⟪eC.symm x, T (eC.symm y)⟫_ℂ := eC.inner_map_map _ _
    _ = ⟪(T†) (eC.symm x), eC.symm y⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left T (eC.symm y) (eC.symm x)).symm
    _ = ⟪eC ((T†) (eC.symm x)), eC (eC.symm y)⟫_ℂ := (eC.inner_map_map _ _).symm
    _ = ⟪eC ((T†) (eC.symm x)), y⟫_ℂ := by rw [eC.apply_symm_apply]

theorem conjComplexIso_norm
    {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) (T : Hc H₁ →L[ℂ] Hc H₁) :
    ‖conjComplexIso e T‖ = ‖T‖ := by
  let eC := complexifyLinearIsometryEquiv e
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun w => ?_
    change ‖eC (T (eC.symm w))‖ ≤ ‖T‖ * ‖w‖
    rw [eC.norm_map]; exact (T.le_opNorm _).trans (by rw [eC.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    have h := (conjComplexIso e T).le_opNorm (eC z)
    change ‖eC (T (eC.symm (eC z)))‖ ≤ ‖conjComplexIso e T‖ * ‖eC z‖ at h
    rwa [eC.symm_apply_apply, eC.norm_map, eC.norm_map] at h

/-- Closed range of an orthogonal projection `P : ℋ →L[ℂ] ℋ` (`P * P = P`, `P† = P`). -/
def projRange {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (P : ℋ →L[ℂ] ℋ) : Submodule ℂ ℋ :=
  LinearMap.range (P : ℋ →ₗ[ℂ] ℋ)

theorem isClosed_projRange {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {P : ℋ →L[ℂ] ℋ} (hPid : P * P = P) : IsClosed (projRange P : Set ℋ) := by
  have hEq : (projRange P : Set ℋ) = (fun v : ℋ => P v - v) ⁻¹' {0} := by
    ext v; constructor
    · rintro ⟨w, rfl⟩; simp [sub_eq_zero]; exact DFunLike.congr_fun hPid w
    · intro h; exact ⟨v, sub_eq_zero.1 h⟩
  rw [hEq]
  exact isClosed_singleton.preimage (P.continuous.sub continuous_id)

/-- Restriction of a `P`-commuting operator `T` to `projRange P`. -/
noncomputable def restrictToProjRange {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {P : ℋ →L[ℂ] ℋ} (T : ℋ →L[ℂ] ℋ) (hPT : P * T = T * P) :
    projRange P →L[ℂ] projRange P :=
  (T.comp (projRange P).subtypeL).codRestrict (projRange P) fun ⟨_, ⟨w, rfl⟩⟩ =>
    ⟨T w, DFunLike.congr_fun hPT w⟩

/-- Lifting an operator `S` on `projRange P` back to `ℋ` by `v ↦ (S ⟨P v, ...⟩).1`. -/
noncomputable def liftFromProjRange {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {P : ℋ →L[ℂ] ℋ} (S : projRange P →L[ℂ] projRange P) : ℋ →L[ℂ] ℋ :=
  (projRange P).subtypeL.comp (S.comp (P.codRestrict (projRange P) fun v => ⟨v, rfl⟩))

theorem liftFromProjRange_mul_left {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {P : ℋ →L[ℂ] ℋ} (hPid : P * P = P) (S : projRange P →L[ℂ] projRange P) :
    P * liftFromProjRange S = liftFromProjRange S := by
  apply ContinuousLinearMap.ext; intro v
  obtain ⟨w, hw⟩ := (S ⟨P v, ⟨v, rfl⟩⟩).2
  change P (S ⟨P v, ⟨v, rfl⟩⟩).1 = (S ⟨P v, ⟨v, rfl⟩⟩).1
  rw [← hw]; exact DFunLike.congr_fun hPid w

theorem liftFromProjRange_mul_right {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {P : ℋ →L[ℂ] ℋ} (hPid : P * P = P) (S : projRange P →L[ℂ] projRange P) :
    liftFromProjRange S * P = liftFromProjRange S := by
  apply ContinuousLinearMap.ext; intro v
  change (S ⟨P (P v), _⟩).1 = (S ⟨P v, _⟩).1
  congr 2; apply Subtype.ext; exact DFunLike.congr_fun hPid v

theorem liftFromProjRange_restrict {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {P : ℋ →L[ℂ] ℋ} (T : ℋ →L[ℂ] ℋ) (hPT : P * T = T * P) :
    liftFromProjRange (restrictToProjRange T hPT) = P * T := by
  apply ContinuousLinearMap.ext; intro v
  change T (P v) = P (T v)
  exact (DFunLike.congr_fun hPT v).symm

theorem liftFromProjRange_mul {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {P : ℋ →L[ℂ] ℋ} (hPid : P * P = P) (S₁ S₂ : projRange P →L[ℂ] projRange P) :
    liftFromProjRange (S₁ * S₂) = liftFromProjRange S₁ * liftFromProjRange S₂ := by
  apply ContinuousLinearMap.ext; intro v
  change (S₁ (S₂ ⟨P v, _⟩)).1 = (S₁ ⟨P (S₂ ⟨P v, _⟩).1, _⟩).1
  congr 2; apply Subtype.ext
  obtain ⟨w, hw⟩ := (S₂ ⟨P v, ⟨v, rfl⟩⟩).2
  change (S₂ ⟨P v, _⟩).1 = P (S₂ ⟨P v, _⟩).1
  rw [← hw]; exact (DFunLike.congr_fun hPid w).symm

theorem liftFromProjRange_adjoint {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {P : ℋ →L[ℂ] ℋ} (hPid : P * P = P) (hPsa : P† = P)
    (S : projRange P →L[ℂ] projRange P) :
    haveI : CompleteSpace (projRange P) := (isClosed_projRange hPid).completeSpace_coe
    (liftFromProjRange S)† = liftFromProjRange (S†) := by
  have : CompleteSpace (projRange P) := (isClosed_projRange hPid).completeSpace_coe
  apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪x, (S ⟨P y, ⟨y, rfl⟩⟩).1⟫_ℂ = ⟪((S†) ⟨P x, ⟨x, rfl⟩⟩).1, y⟫_ℂ
  have h1 : ⟪x, (S ⟨P y, ⟨y, rfl⟩⟩).1⟫_ℂ = ⟪P x, (S ⟨P y, ⟨y, rfl⟩⟩).1⟫_ℂ := by
    obtain ⟨w, hw⟩ := (S ⟨P y, ⟨y, rfl⟩⟩).2
    have hPw : P (S ⟨P y, ⟨y, rfl⟩⟩).1 = (S ⟨P y, ⟨y, rfl⟩⟩).1 := by
      rw [← hw]; exact DFunLike.congr_fun hPid w
    conv_lhs => rw [← hPw]
    rw [← ContinuousLinearMap.adjoint_inner_left, hPsa]
  have h2 : ⟪((S†) ⟨P x, ⟨x, rfl⟩⟩).1, y⟫_ℂ = ⟪((S†) ⟨P x, ⟨x, rfl⟩⟩).1, P y⟫_ℂ := by
    obtain ⟨w, hw⟩ := ((S†) ⟨P x, ⟨x, rfl⟩⟩).2
    have hPw : P ((S†) ⟨P x, ⟨x, rfl⟩⟩).1 = ((S†) ⟨P x, ⟨x, rfl⟩⟩).1 := by
      rw [← hw]; exact DFunLike.congr_fun hPid w
    conv_lhs => rw [← hPw]
    rw [← ContinuousLinearMap.adjoint_inner_right, hPsa]
  rw [h1, h2]
  exact (ContinuousLinearMap.adjoint_inner_left S ⟨P y, ⟨y, rfl⟩⟩ ⟨P x, ⟨x, rfl⟩⟩).symm

theorem restrictToProjRange_mul {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {P S T : ℋ →L[ℂ] ℋ} (hPS : P * S = S * P) (hPT : P * T = T * P) :
    restrictToProjRange (S * T) (by rw [← mul_assoc, hPS, mul_assoc, hPT, ← mul_assoc]) =
      restrictToProjRange S hPS * restrictToProjRange T hPT := by
  apply ContinuousLinearMap.ext; intro v; rfl

theorem restrictToProjRange_sub {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {P S T : ℋ →L[ℂ] ℋ} (hPS : P * S = S * P) (hPT : P * T = T * P) :
    restrictToProjRange (S - T) (by rw [mul_sub, sub_mul, hPS, hPT]) =
      restrictToProjRange S hPS - restrictToProjRange T hPT := by
  apply ContinuousLinearMap.ext; intro v; rfl

theorem restrictToProjRange_adjoint {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {P T : ℋ →L[ℂ] ℋ} (hPid : P * P = P) (hPsa : P† = P)
    (hPT : P * T = T * P) (hPTa : P * T† = T† * P) :
    haveI : CompleteSpace (projRange P) := (isClosed_projRange hPid).completeSpace_coe
    (restrictToProjRange T hPT)† = restrictToProjRange (T†) hPTa := by
  have _ := hPsa
  have : CompleteSpace (projRange P) := (isClosed_projRange hPid).completeSpace_coe
  apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (ContinuousLinearMap.adjoint_inner_left T y.1 x.1).symm

theorem restrictToProjRange_norm_eq {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] {P T : ℋ →L[ℂ] ℋ} (hPid : P * P = P) (hPsa : P† = P) (hPT : P * T = T * P) :
    ‖restrictToProjRange T hPT‖ = ‖P * T‖ := by
  have hPnorm : ‖P‖ ≤ 1 := by
    have hsq : ‖P‖ ^ 2 ≤ ‖P‖ := by
      have := norm_mul_le P P; rw [hPid] at this
      have h1 : ‖P‖ * ‖P‖ = ‖P‖ ^ 2 := (sq ‖P‖).symm
      -- Wait: `‖P‖ ≤ ‖P‖^2` goes the OTHER way! Use `‖P v‖^2 = Re⟪P v, v⟫ ≤ ‖P v‖ ‖v‖`!
      exact by
        have hle1 : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound P zero_le_one fun v => by
          rw [one_mul]
          have h1 : ‖P v‖ ^ 2 = RCLike.re ⟪P v, v⟫_ℂ := by
            have := DFunLike.congr_fun hPid v
            calc ‖P v‖ ^ 2 = RCLike.re ⟪P v, P v⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) (P v)).symm
              _ = RCLike.re ⟪P (P v), v⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hPsa]
              _ = RCLike.re ⟪P v, v⟫_ℂ := by rw [show P (P v) = P v from this]
          have h2 : RCLike.re ⟪P v, v⟫_ℂ ≤ ‖P v‖ * ‖v‖ :=
            (RCLike.re_le_norm _).trans (norm_inner_le_norm (P v) v)
          nlinarith [norm_nonneg (P v), norm_nonneg v]
        nlinarith [norm_nonneg P]
    nlinarith [norm_nonneg P]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    obtain ⟨w, hw⟩ := x.2
    change ‖T x.1‖ ≤ ‖P * T‖ * ‖x.1‖
    have hPx : P x.1 = x.1 := by rw [← hw]; exact DFunLike.congr_fun hPid w
    have h1 : (P * T) x.1 = T x.1 := by
      change P (T x.1) = T x.1; rw [← mul_apply_eq_comp, hPT, mul_apply_eq_comp, hPx]
    rw [← h1]; exact (P * T).le_opNorm x.1
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (restrictToProjRange T hPT)) fun v => ?_
    have h1 : (P * T) v = (restrictToProjRange T hPT ⟨P v, ⟨v, rfl⟩⟩).1 := by
      change P (T v) = T (P v); exact DFunLike.congr_fun hPT v
    rw [h1]
    exact ((restrictToProjRange T hPT).le_opNorm ⟨P v, ⟨v, rfl⟩⟩).trans
      (mul_le_mul_of_nonneg_left ((P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hPnorm))
        (norm_nonneg _))

theorem arvesonSpec_restrictToProjRange_subset
    {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {P H Z : ℋ →L[ℂ] ℋ} (hPid : P * P = P) (hPsa : P† = P) (hHsa : H† = H)
    (hPH : P * H = H * P) (hPZ : P * Z = Z * P) :
    haveI : CompleteSpace (projRange P) := (isClosed_projRange hPid).completeSpace_coe
    arvesonSpec (restrictToProjRange H hPH) (restrictToProjRange Z hPZ) ⊆ arvesonSpec H Z := by
  have : CompleteSpace (projRange P) := (isClosed_projRange hPid).completeSpace_coe
  have hsub := arvesonSpec_compress_subset hHsa hPH Z
  intro ω hω f hf hconv0
  -- Show `bochnerAdConvC (restrict H) f (restrict Z) = 0` from `bochnerAdConvC H f (P * Z * P) = 0`!
  have hPconv0 : bochnerAdConvC H f (P * Z * P) = 0 := by
    rw [bochnerAdConvC_compress hHsa hPH hf Z, hconv0, mul_zero, zero_mul]
  refine hω f hf ?_
  have hH_res : (restrictToProjRange H hPH)† = restrictToProjRange H hPH := by
    rw [restrictToProjRange_adjoint hPid hPsa hPH (by rwa [hHsa])]; simp [hHsa]
  -- Lift `bochnerAdConvC (restrict H) f (restrict Z)` via `liftFromProjRange` equals `bochnerAdConvC H f (P * Z * P)`!
  have hlift : liftFromProjRange (bochnerAdConvC (restrictToProjRange H hPH) f (restrictToProjRange Z hPZ)) =
      bochnerAdConvC H f (P * Z * P) := by
    let liftL : (projRange P →L[ℂ] projRange P) →L[ℝ] (ℋ →L[ℂ] ℋ) :=
      LinearMap.mkContinuous
        { toFun := liftFromProjRange (P := P)
          map_add' := fun S₁ S₂ => by apply ContinuousLinearMap.ext; intro v; simp [liftFromProjRange]
          map_smul' := fun r S => by
            apply ContinuousLinearMap.ext; intro v
            change (r • S ⟨P v, _⟩).1 = r • (S ⟨P v, _⟩).1; rfl }
        ‖P‖ fun S => ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg P) (norm_nonneg S)) fun v => by
          change ‖(S ⟨P v, ⟨v, rfl⟩⟩).1‖ ≤ ‖P‖ * ‖S‖ * ‖v‖
          calc ‖(S ⟨P v, ⟨v, rfl⟩⟩).1‖ ≤ ‖S‖ * ‖P v‖ := S.le_opNorm ⟨P v, ⟨v, rfl⟩⟩
            _ ≤ ‖S‖ * (‖P‖ * ‖v‖) := mul_le_mul_of_nonneg_left (P.le_opNorm v) (norm_nonneg S)
            _ = ‖P‖ * ‖S‖ * ‖v‖ := by ring
    have hint := integrable_adGroupC hH_res hf (restrictToProjRange Z hPZ)
    unfold bochnerAdConvC
    change liftL (∫ t : ℝ, _) = _
    rw [← liftL.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    -- `liftFromProjRange (f t • exp(it H_res) * Z_res * exp(-it H_res)) = f t • exp(it H) * (P * Z * P) * exp(-it H)`!
    have hexp_res : ∀ s : ℝ,
        NormedSpace.exp (((s : ℂ) * Complex.I) • restrictToProjRange H hPH) =
          restrictToProjRange (NormedSpace.exp (((s : ℂ) * Complex.I) • H))
            (((show Commute P H from hPH).smul_right _).exp_right) := fun s => by
      have hcomm : ∀ n : ℕ, P * ((((s : ℂ) * Complex.I) • H) ^ n) =
          ((((s : ℂ) * Complex.I) • H) ^ n) * P := fun n =>
        (((show Commute P H from hPH).smul_right _).pow_right n)
      have hpow : ∀ n : ℕ, ((((s : ℂ) * Complex.I) • restrictToProjRange H hPH) ^ n) =
          restrictToProjRange ((((s : ℂ) * Complex.I) • H) ^ n) (hcomm n) := fun n => by
        induction n with
        | zero => apply ContinuousLinearMap.ext; intro v; rfl
        | succ n ih =>
          apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
          change (((((s : ℂ) * Complex.I) • restrictToProjRange H hPH) ^ (n + 1)) v).1 =
            ((((s : ℂ) * Complex.I) • H) ^ (n + 1)) v.1
          rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl
      have hHas1 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (((s : ℂ) * Complex.I) • restrictToProjRange H hPH)
      have hHas2 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (((s : ℂ) * Complex.I) • H)
      apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
      have hev1 := hHas1.map ((ContinuousLinearMap.apply ℂ (projRange P) v).comp
        (ContinuousLinearMap.id ℂ _)).toAddMonoidHom (ContinuousLinearMap.apply ℂ (projRange P) v).continuous
      have hinc := hev1.map (projRange P).subtypeL.toAddMonoidHom (projRange P).subtypeL.continuous
      have hev2 := hHas2.map (ContinuousLinearMap.apply ℂ ℋ v.1).toAddMonoidHom
        (ContinuousLinearMap.apply ℂ ℋ v.1).continuous
      refine hinc.unique (hev2.congr_fun fun n => ?_)
      simp only [Function.comp_apply, NormedSpace.expSeries_apply_eq, hpow n]
      rfl
    change liftFromProjRange (f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • restrictToProjRange H hPH) *
        restrictToProjRange Z hPZ * NormedSpace.exp (((-t : ℂ) * Complex.I) • restrictToProjRange H hPH))) = _
    have hexp_neg := hexp_res (-t)
    rw [Complex.ofReal_neg] at hexp_neg
    rw [hexp_res t, hexp_neg]
    apply ContinuousLinearMap.ext; intro v
    have hPexp : P * NormedSpace.exp (((t : ℂ) * Complex.I) • H) =
        NormedSpace.exp (((t : ℂ) * Complex.I) • H) * P :=
      ((show Commute P H from hPH).smul_right _).exp_right
    have hPexp_neg : P * NormedSpace.exp (((-t : ℂ) * Complex.I) • H) =
        NormedSpace.exp (((-t : ℂ) * Complex.I) • H) * P :=
      ((show Commute P H from hPH).smul_right _).exp_right
    change f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • H) (Z (NormedSpace.exp (((-t : ℂ) * Complex.I) • H) (P v)))) =
      f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • H) (P (Z (P (NormedSpace.exp (((-t : ℂ) * Complex.I) • H) v)))))
    congr 1
    have h1 : NormedSpace.exp (((-t : ℂ) * Complex.I) • H) (P v) =
        P (NormedSpace.exp (((-t : ℂ) * Complex.I) • H) v) :=
      (DFunLike.congr_fun hPexp_neg v).symm
    have h2 : P (Z (P (NormedSpace.exp (((-t : ℂ) * Complex.I) • H) v))) =
        Z (P (NormedSpace.exp (((-t : ℂ) * Complex.I) • H) v)) := by
      rw [← mul_apply_eq_comp, hPZ, mul_apply_eq_comp,
        ← mul_apply_eq_comp P P, hPid]
    rw [h1, h2]
  rw [hPconv0] at hlift
  apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
  have hv := DFunLike.congr_fun hlift v.1
  obtain ⟨w, hw⟩ := v.2
  have hPv : P v.1 = v.1 := by rw [← hw]; exact DFunLike.congr_fun hPid w
  change (bochnerAdConvC (restrictToProjRange H hPH) f (restrictToProjRange Z hPZ) ⟨P v.1, _⟩).1 = 0 at hv
  simpa [hPv] using hv

end HilbertIsoAndProjTransport

section UniversalSU2Extraction

/-- Orthogonal sum of commuting operators on complementary ranges has norm `max ‖A‖ ‖B‖`. -/
theorem norm_add_orthProj_eq_max
    {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {P A B : ℋ →L[ℂ] ℋ} (hPid : P * P = P) (hPsa : P† = P)
    (hPA : P * A = A) (hAP : A * P = A)
    (h1B : (1 - P) * B = B) (hB1 : B * (1 - P) = B) :
    ‖A + B‖ = max ‖A‖ ‖B‖ := by
  have hPnorm : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound P zero_le_one fun v => by
    rw [one_mul]
    have h1 : ‖P v‖ ^ 2 = RCLike.re ⟪P v, v⟫_ℂ := by
      calc ‖P v‖ ^ 2 = RCLike.re ⟪P v, P v⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) (P v)).symm
        _ = RCLike.re ⟪P (P v), v⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hPsa]
        _ = RCLike.re ⟪P v, v⟫_ℂ := by rw [show P (P v) = P v from DFunLike.congr_fun hPid v]
    have h2 : RCLike.re ⟪P v, v⟫_ℂ ≤ ‖P v‖ * ‖v‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm (P v) v)
    nlinarith [norm_nonneg (P v), norm_nonneg v]
  have h1Pnorm : ‖(1 : ℋ →L[ℂ] ℋ) - P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    have h1Pid : (1 - P) * (1 - P) = 1 - P := by rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hPid]; abel
    have h1Psa : (1 - P)† = 1 - P := by rw [map_sub, adjoint_one_eq, hPsa]
    have h1 : ‖(1 - P) v‖ ^ 2 = RCLike.re ⟪(1 - P) v, v⟫_ℂ := by
      calc ‖(1 - P) v‖ ^ 2 = RCLike.re ⟪(1 - P) v, (1 - P) v⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
        _ = RCLike.re ⟪(1 - P) ((1 - P) v), v⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, h1Psa]
        _ = RCLike.re ⟪(1 - P) v, v⟫_ℂ := by rw [show (1 - P) ((1 - P) v) = (1 - P) v from DFunLike.congr_fun h1Pid v]
    have h2 : RCLike.re ⟪(1 - P) v, v⟫_ℂ ≤ ‖(1 - P) v‖ * ‖v‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ v)
    nlinarith [norm_nonneg ((1 - P) v), norm_nonneg v]
  have horth : ∀ u w : ℋ, ⟪P u, (1 - P) w⟫_ℂ = 0 := fun u w => by
    rw [← ContinuousLinearMap.adjoint_inner_right, hPsa]
    change ⟪u, (P * (1 - P)) w⟫_ℂ = 0
    have h0 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hPid, sub_self]
    rw [h0]; simp
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg A) (le_max_left _ _)) fun v => ?_
    have hAB : ‖(A + B) v‖ ^ 2 = ‖A (P v)‖ ^ 2 + ‖B ((1 - P) v)‖ ^ 2 := by
      have h1 : A v = A (P v) := by rw [← mul_apply_eq_comp, hAP]
      have h2 : B v = B ((1 - P) v) := by rw [← mul_apply_eq_comp, hB1]
      have h3 : ⟪A (P v), B ((1 - P) v)⟫_ℂ = 0 := by
        have hPAv : A (P v) = P (A (P v)) := by conv_rhs => rw [← mul_apply_eq_comp, hPA]
        have h1Bv : B ((1 - P) v) = (1 - P) (B ((1 - P) v)) := by conv_rhs => rw [← mul_apply_eq_comp, h1B]
        rw [hPAv, h1Bv]; exact horth _ _
      rw [add_apply, h1, h2, norm_add_sq (𝕜 := ℂ), h3]; simp
    have hv : ‖P v‖ ^ 2 + ‖(1 - P) v‖ ^ 2 = ‖v‖ ^ 2 := by
      have hsum : P v + (1 - P) v = v := by change P v + (v - P v) = v; abel
      have := norm_add_sq (𝕜 := ℂ) (P v) ((1 - P) v)
      rw [hsum, horth v v] at this
      simp only [map_zero, mul_zero, add_zero] at this
      linarith
    have hsq : ‖(A + B) v‖ ^ 2 ≤ (max ‖A‖ ‖B‖ * ‖v‖) ^ 2 := by
      rw [hAB, mul_pow, ← hv, mul_add]
      refine add_le_add ?_ ?_
      · calc ‖A (P v)‖ ^ 2 ≤ (‖A‖ * ‖P v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
          _ = ‖A‖ ^ 2 * ‖P v‖ ^ 2 := mul_pow _ _ 2
          _ ≤ max ‖A‖ ‖B‖ ^ 2 * ‖P v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2) (sq_nonneg _)
      · calc ‖B ((1 - P) v)‖ ^ 2 ≤ (‖B‖ * ‖(1 - P) v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2
          _ = ‖B‖ ^ 2 * ‖(1 - P) v‖ ^ 2 := mul_pow _ _ 2
          _ ≤ max ‖A‖ ‖B‖ ^ 2 * ‖(1 - P) v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_trans (norm_nonneg A) (le_max_left _ _)) (norm_nonneg v))).1 hsq
  · refine max_le ?_ ?_
    · have hAeq : A = P * (A + B) := by
        rw [mul_add, hPA, show P * B = 0 by
          rw [← h1B, ← mul_assoc, mul_sub, mul_one, hPid, sub_self, zero_mul], add_zero]
      conv_lhs => rw [hAeq]
      have h1 : ‖P * (A + B)‖ ≤ ‖P‖ * ‖A + B‖ := ContinuousLinearMap.opNorm_comp_le P (A + B)
      exact h1.trans (mul_le_of_le_one_left (norm_nonneg (A + B)) hPnorm)
    · have hBeq : B = (1 - P) * (A + B) := by
        rw [mul_add, h1B, show (1 - P) * A = 0 by
          rw [← hPA, ← mul_assoc, sub_mul, one_mul, hPid, sub_self, zero_mul], zero_add]
      conv_lhs => rw [hBeq]
      have h1 : ‖(1 - P) * (A + B)‖ ≤ ‖1 - P‖ * ‖A + B‖ := ContinuousLinearMap.opNorm_comp_le (1 - P) (A + B)
      exact h1.trans (mul_le_of_le_one_left (norm_nonneg (A + B)) h1Pnorm)

/-- A `+1`-superdiagonal operator with `[Z, Z†] = 0` must be identically zero. -/
theorem eq_zero_of_superdiag_commutator_zero
    {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {r : ℕ} (G : OrthoGrading ℋ r) {Z : ℋ →L[ℂ] ℋ} (hZ_sd : G.IsSuperdiag Z)
    (hH0 : opBracketC Z (Z†) = 0) : Z = 0 := by
  have hblk0 : ∀ k : ℕ, k ≤ r → G.block Z k = 0 := by
    intro k
    induction k with
    | zero => intro _; exact G.block_zero Z
    | succ k ih =>
      intro hk
      have hk_prev : G.block Z k = 0 := ih (by omega)
      have hcomm := G.commutator_mul_proj hZ_sd ⟨k, by omega⟩
      rw [hH0, zero_mul, hk_prev, map_zero, zero_mul, sub_zero] at hcomm
      have hnorm0 : ‖G.block Z (k + 1)‖ ^ 2 = 0 := by
        have h1 : ‖(G.block Z (k + 1)) * (G.block Z (k + 1))†‖ = ‖G.block Z (k + 1)‖ ^ 2 := by
          rw [norm_self_mul_adjoint_clm, sq]
        rw [← h1, ← hcomm.1, norm_zero]
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0)
  rw [G.superdiag_eq_sum_blocks hZ_sd]
  exact Finset.sum_eq_zero fun k _ => hblk0 (k.1 + 1) (by omega)

/-- Converting an exact nonzero raising operator `Z_star ∈ k_ℂ` (`[[Z_star, Z_star†], Z_star] = Z_star`)
into a real `su(2)` triple `(J₁, J₂, J₃) ∈ k` with `[J₁, J₂] = J₃` cyclically and `‖J₃‖ = ‖[Z_star, Z_star†]‖`. -/
theorem su2_triple_of_exact_raising
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_skew : ∀ B ∈ k, B† = -B) (hk_lie : ∀ B ∈ k, ∀ C ∈ k, opBracket B C ∈ k)
    {Z_star : Hc H →L[ℂ] Hc H} (hZ_kC : Z_star ∈ complexifyLieSubmodule k)
    (hZ_ne : Z_star ≠ 0)
    (hZ_eq : opBracketC (opBracketC Z_star (Z_star†)) Z_star = Z_star) :
    ∃ J₁ J₂ J₃ : H →L[ℝ] H,
      J₁ ∈ k ∧ J₂ ∈ k ∧ J₃ ∈ k ∧ J₃ ≠ 0 ∧
      opBracket J₁ J₂ = J₃ ∧ opBracket J₂ J₃ = J₁ ∧ opBracket J₃ J₁ = J₂ ∧
      ‖J₃‖ = ‖opBracketC Z_star (Z_star†)‖ := by
  obtain ⟨X, hX, Y, hY, hZ_form⟩ := complexifyLieSubmodule_real_form hZ_kC
  obtain ⟨Hr, hHr_k, hHr_eq⟩ := commutator_real_part_mem hk_skew hk_lie hZ_kC
  set H_star : Hc H →L[ℂ] Hc H := opBracketC Z_star (Z_star†)
  have hZ_adj : Z_star† = (-1 / 2 : ℂ) • (Hc.opC X + Complex.I • Hc.opC Y) := by
    rw [hZ_form, map_smulₛₗ, starRingEnd_apply, show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp,
      map_sub, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I,
      Hc.opC_adjoint, Hc.opC_adjoint, hk_skew X hX, hk_skew Y hY,
      show Hc.opC (-X) = -Hc.opC X by rw [show -X = (-1 : ℝ) • X by simp, Hc.opC_smul]; simp,
      show Hc.opC (-Y) = -Hc.opC Y by rw [show -Y = (-1 : ℝ) • Y by simp, Hc.opC_smul]; simp]
    simp only [neg_smul, smul_neg, neg_neg, sub_eq_add_neg, neg_div, smul_add]
  have hX_eq : Hc.opC X = Z_star - Z_star† := by
    rw [hZ_adj, hZ_form]
    simp only [neg_div, neg_smul, smul_sub, smul_add]
    have hhalf : (1 / 2 : ℂ) • Hc.opC X + (1 / 2 : ℂ) • Hc.opC X = Hc.opC X := by
      rw [← add_smul]; norm_num
    calc Hc.opC X = (1 / 2 : ℂ) • Hc.opC X + (1 / 2 : ℂ) • Hc.opC X := hhalf.symm
      _ = _ := by abel
  have hY_eq : Hc.opC Y = Complex.I • (Z_star + Z_star†) := by
    have hsum : Z_star + Z_star† = (-Complex.I) • Hc.opC Y := by
      rw [hZ_adj, hZ_form]
      simp only [neg_div, neg_smul, smul_sub, smul_add]
      have hhalf : (1 / 2 : ℂ) • (Complex.I • Hc.opC Y) + (1 / 2 : ℂ) • (Complex.I • Hc.opC Y) =
          Complex.I • Hc.opC Y := by rw [← add_smul]; norm_num
      have hsub : (1 / 2 : ℂ) • Hc.opC X - (1 / 2 : ℂ) • (Complex.I • Hc.opC Y) +
          (-((1 / 2 : ℂ) • Hc.opC X) + -((1 / 2 : ℂ) • (Complex.I • Hc.opC Y))) =
          -((1 / 2 : ℂ) • (Complex.I • Hc.opC Y) + (1 / 2 : ℂ) • (Complex.I • Hc.opC Y)) := by abel
      rw [hsub, hhalf]
    rw [hsum, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hHr_C : Hc.opC Hr = Complex.I • H_star := by
    rw [hHr_eq, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hH_sa : H_star† = H_star := by
    dsimp [H_star, opBracketC]; rw [map_sub, adjoint_mul_eq, adjoint_mul_eq,
      ContinuousLinearMap.adjoint_adjoint]
  have hH_Za : opBracketC H_star (Z_star†) = -Z_star† := by
    have h1 := congrArg ContinuousLinearMap.adjoint hZ_eq
    change (opBracketC H_star Z_star)† = Z_star† at h1
    unfold opBracketC at h1 ⊢
    rw [map_sub, adjoint_mul_eq, adjoint_mul_eq, hH_sa] at h1
    conv_rhs => rw [← h1]
    abel
  have hopC_inj : ∀ A B : H →L[ℝ] H, Hc.opC A = Hc.opC B → A = B := fun A B h => by
    ext u; exact congrArg Hc.re (DFunLike.congr_fun h ⟨u, 0⟩)
  have hbr_opC : ∀ A B : H →L[ℝ] H, opBracketC (Hc.opC A) (Hc.opC B) = Hc.opC (opBracket A B) := fun A B => by
    unfold opBracketC opBracket; rw [← Hc.opC_mul, ← Hc.opC_mul, ← opC_sub]
  have hXY : opBracket X Y = (2 : ℝ) • Hr := by
    apply hopC_inj
    rw [← hbr_opC, hX_eq, hY_eq, Hc.opC_smul, hHr_C]
    dsimp only [H_star, opBracketC]
    simp only [mul_smul_comm, smul_mul_assoc, sub_mul, mul_add, add_mul, mul_sub, smul_sub, smul_add,
      smul_smul, Complex.ofReal_ofNat]
    have h2 : (2 : ℂ) * Complex.I = Complex.I + Complex.I := by ring
    rw [h2, add_smul, add_smul]; abel
  have hHrX : opBracket Hr X = Y := by
    apply hopC_inj
    rw [← hbr_opC, hHr_C, hX_eq, hY_eq]
    have h1 : opBracketC (Complex.I • H_star) (Z_star - Z_star†) =
        Complex.I • (opBracketC H_star Z_star - opBracketC H_star (Z_star†)) := by
      unfold opBracketC; simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, smul_sub]; abel
    rw [h1, show opBracketC H_star Z_star = Z_star from hZ_eq, hH_Za, sub_neg_eq_add]
  have hYHr : opBracket Y Hr = X := by
    apply hopC_inj
    rw [← hbr_opC, hY_eq, hHr_C, hX_eq]
    have h1 : opBracketC (Complex.I • (Z_star + Z_star†)) (Complex.I • H_star) =
        opBracketC H_star Z_star + opBracketC H_star (Z_star†) := by
      unfold opBracketC
      simp only [smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, Complex.I_mul_I,
        neg_one_smul, add_mul, mul_add]; abel
    rw [h1, show opBracketC H_star Z_star = Z_star from hZ_eq, hH_Za, ← sub_eq_add_neg]
  set s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s * s = 1 / 2 := by
    dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  refine ⟨s • X, s • Y, Hr, k.smul_mem s hX, k.smul_mem s hY, hHr_k, ?_, ?_, ?_, ?_, ?_⟩
  · intro hHr0
    rw [hHr0, show Hc.opC (0 : H →L[ℝ] H) = 0 by apply ContinuousLinearMap.ext; intro z; apply Hc.ext <;> simp [Hc.opC],
      smul_zero] at hHr_eq
    rw [hHr_eq] at hZ_eq; simp [opBracketC] at hZ_eq
    exact hZ_ne hZ_eq.symm
  · unfold opBracket; rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← smul_sub,
      ← smul_sub, smul_smul, hs2]
    change (1 / 2 : ℝ) • opBracket X Y = Hr
    rw [hXY, smul_smul]; norm_num
  · unfold opBracket; rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    change s • opBracket Y Hr = s • X; rw [hYHr]
  · unfold opBracket; rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    change s • opBracket Hr X = s • Y; rw [hHrX]
  · rw [hHr_eq, norm_smul, norm_neg, Complex.norm_I, one_mul, Hc.opC_norm_eq]

set_option maxHeartbeats 1600000 in
private theorem universal_su2_terminal_r1
    (hArv : ArvesonSpectralSubspaceAdditivity.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_closed : IsClosed (k : Set (H →L[ℝ] H)))
    (hk_seqWot : ∀ (B : ℕ → H →L[ℝ] H) (T : H →L[ℝ] H),
      (∀ n, B n ∈ k) →
      (∀ u v : H, Tendsto (fun n => ⟪B n u, v⟫_ℝ) atTop (𝓝 ⟪T u, v⟫_ℝ)) → T ∈ k)
    (hk_skew : ∀ B ∈ k, B† = -B)
    (hk_lie : ∀ B ∈ k, ∀ C ∈ k, opBracket B C ∈ k)
    {m : ℕ} (hm2 : 2 ≤ m)
    (hα_le : ∀ A ∈ k, ∀ B ∈ k, ‖opBracket A B‖ ≤ (2 / (m : ℝ)) * ‖A‖ * ‖B‖)
    {Z Pp : Hc H →L[ℂ] Hc H} (hZ_kC : Z ∈ complexifyLieSubmodule k)
    (hPp_id : Pp * Pp = Pp) (hPp_sa : Pp† = Pp)
    (hPp_Z : Pp * Z = Z * Pp) (hPp_Za : Pp * Z† = Z† * Pp)
    (hPp_su2 : opBracketC (opBracketC (Pp * Z) ((Pp * Z)†)) (Pp * Z) = Pp * Z)
    (hPpZ_ne : Pp * Z ≠ 0) (hHp_norm : ‖opBracketC (Pp * Z) ((Pp * Z)†)‖ = (m : ℝ) / 2)
    (hG : letI : CompleteSpace (projRange ((1 : Hc H →L[ℂ] Hc H) - Pp)) :=
            (isClosed_projRange (by rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hPp_id]; abel)).completeSpace_coe
          ∃ G : OrthoGrading (projRange ((1 : Hc H →L[ℂ] Hc H) - Pp)) 1,
            G.IsSuperdiag (restrictToProjRange Z (by rw [sub_mul, mul_sub, one_mul, mul_one, hPp_Z]))) :
    ∃ (J₁ J₂ J₃ : H →L[ℝ] H),
      J₁ ∈ k ∧ J₂ ∈ k ∧ J₃ ∈ k ∧ J₃ ≠ 0 ∧
      opBracket J₁ J₂ = J₃ ∧ opBracket J₂ J₃ = J₁ ∧ opBracket J₃ J₁ = J₂ ∧
      ‖J₃‖ ≤ (m : ℝ) / 2 := by
  set Prem : Hc H →L[ℂ] Hc H := 1 - Pp
  have hPrem_id : Prem * Prem = Prem := by dsimp [Prem]; rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hPp_id]; abel
  have hPrem_sa : Prem† = Prem := by dsimp [Prem]; rw [map_sub, adjoint_one_eq, hPp_sa]
  have hPrem_Z : Prem * Z = Z * Prem := by dsimp [Prem]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp_Z]
  have hPrem_Za : Prem * Z† = Z† * Prem := by dsimp [Prem]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp_Za]
  have : CompleteSpace (projRange Prem) := (isClosed_projRange hPrem_id).completeSpace_coe
  obtain ⟨G, hG_sd⟩ := hG
  set Zr : projRange Prem →L[ℂ] projRange Prem := restrictToProjRange Z hPrem_Z
  have hZr_adj : Zr† = restrictToProjRange (Z†) hPrem_Za :=
    restrictToProjRange_adjoint hPrem_id hPrem_sa hPrem_Z hPrem_Za
  set Hr : projRange Prem →L[ℂ] projRange Prem := opBracketC Zr (Zr†)
  set Htot : Hc H →L[ℂ] Hc H := opBracketC Z (Z†)
  have hHtot_sa : Htot† = Htot := by
    dsimp [Htot, opBracketC]; rw [map_sub, adjoint_mul_eq, adjoint_mul_eq,
      ContinuousLinearMap.adjoint_adjoint]
  have hPp_Htot : Pp * Htot = Htot * Pp := by
    dsimp [Htot, opBracketC]; rw [mul_sub, sub_mul]; congr 1
    · rw [← mul_assoc, hPp_Z, mul_assoc, hPp_Za, ← mul_assoc]
    · rw [← mul_assoc, hPp_Za, mul_assoc, hPp_Z, ← mul_assoc]
  have hPrem_Htot : Prem * Htot = Htot * Prem := by
    dsimp [Prem]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp_Htot]
  have hHr_eq : Hr = restrictToProjRange Htot hPrem_Htot := by
    dsimp [Hr, Htot, opBracketC]
    rw [hZr_adj, ← restrictToProjRange_mul hPrem_Z hPrem_Za,
      ← restrictToProjRange_mul hPrem_Za hPrem_Z, ← restrictToProjRange_sub]
  -- Helper: `Htot = Hp + Hrem_lift` with `‖Htot‖ = max ‖Hp‖ ‖Hr‖`.
  have hHtot_norm : ‖Htot‖ = max ‖opBracketC (Pp * Z) ((Pp * Z)†)‖ ‖Hr‖ := by
    have hHp_eq : opBracketC (Pp * Z) ((Pp * Z)†) = Pp * Htot := by
      dsimp [Htot, opBracketC]
      rw [adjoint_mul_eq, hPp_sa]
      conv_rhs => rw [mul_sub]
      have h1 : (Pp * Z) * (Z† * Pp) = Pp * (Z * Z†) := by
        rw [mul_assoc Pp Z, ← hPp_Za, ← mul_assoc Z Pp, ← hPp_Z, mul_assoc Pp Z,
          ← mul_assoc Pp Pp, hPp_id]
      have h2 : (Z† * Pp) * (Pp * Z) = Pp * (Z† * Z) := by
        rw [mul_assoc (Z†) Pp (Pp * Z), ← mul_assoc Pp Pp Z, hPp_id, ← mul_assoc (Z†) Pp Z,
          ← hPp_Za, mul_assoc]
      rw [h1, h2]
    have hHr_lift : liftFromProjRange Hr = Prem * Htot := by
      rw [hHr_eq, liftFromProjRange_restrict]
    have hsum : Pp * Htot + Prem * Htot = Htot := by
      dsimp [Prem]; rw [← add_mul, add_sub_cancel, one_mul]
    rw [← hsum, norm_add_orthProj_eq_max hPp_id hPp_sa
      (by rw [← mul_assoc, hPp_id]) (by rw [hPp_Htot, mul_assoc, hPp_id, ← hPp_Htot])
      (by change Prem * (Prem * Htot) = Prem * Htot; rw [← mul_assoc, hPrem_id])
      (by change (Prem * Htot) * Prem = Prem * Htot; rw [hPrem_Htot, mul_assoc, hPrem_id, ← hPrem_Htot]),
      ← hHp_eq, ← restrictToProjRange_norm_eq hPrem_id hPrem_sa hPrem_Htot, ← hHr_eq]
  -- Show `‖Zr‖^2 ≤ 1 / 2` via `norm_sq_le_half_of_sq_zero_arveson`!
  have hArv_tot : arvesonSpec Htot Z ⊆ Set.Icc (-((2 / (m : ℝ)) * ‖Htot‖)) ((2 / (m : ℝ)) * ‖Htot‖) := by
    obtain ⟨Hreal, hHreal_k, hHreal_eq⟩ := commutator_real_part_mem (hk_skew) (hk_lie) hZ_kC
    obtain ⟨B₁, hB₁, B₂, hB₂, hZ_dec⟩ := hZ_kC
    have hHreal_norm : ‖Hreal‖ = ‖Htot‖ := by
      change ‖Hreal‖ = ‖opBracketC Z (Z†)‖
      rw [hHreal_eq, norm_smul, norm_neg, Complex.norm_I, one_mul, Hc.opC_norm_eq]
    have hsub := arvesonSpec_subset_of_adNorm_le (hk_closed) (hk_skew) (hk_lie)
      hHreal_k (by positivity : 0 ≤ (2 / (m : ℝ)) * ‖Hreal‖)
      (fun B hB => hα_le Hreal hHreal_k B hB) hB₁ hB₂
    rw [← hZ_dec, ← hHreal_eq, hHreal_norm] at hsub
    exact hsub
  have hArv_r : arvesonSpec Hr Zr ⊆ Set.Icc (-((2 / (m : ℝ)) * ‖Htot‖)) ((2 / (m : ℝ)) * ‖Htot‖) := by
    rw [hHr_eq]
    exact (arvesonSpec_restrictToProjRange_subset hPrem_id hPrem_sa hHtot_sa hPrem_Htot hPrem_Z).trans hArv_tot
  have hHr_le_Zr2 : ‖Hr‖ ≤ ‖Zr‖ ^ 2 := by
    -- `G : OrthoGrading (projRange Prem) 1`: `Hr = Zr * Zr† - Zr† * Zr` on orthogonal ranges `P₀, P₁`, so `‖Hr‖ = ‖Zr‖^2`!
    set Q₀ := G.proj ⟨0, by omega⟩
    set Q₁ := G.proj ⟨1, by omega⟩
    have hZr_eq : Zr = Q₀ * Zr * Q₁ := by
      have h := G.superdiag_eq_sum_blocks hG_sd
      change Zr = ∑ k : Fin 1, G.block Zr (k.1 + 1) at h
      simp only [Fin.sum_univ_one, Fin.val_zero, zero_add] at h
      conv_lhs => rw [h, G.block_eq_of_mem Zr le_rfl le_rfl]
    have hQ0Zr : Q₀ * Zr = Zr := by rw [hZr_eq, ← mul_assoc, ← mul_assoc, G.idem]
    have hZrQ1 : Zr * Q₁ = Zr := by rw [hZr_eq, mul_assoc, G.idem]
    have hQ01 : Q₀ + Q₁ = 1 := by
      have hs := G.sum_one
      rw [Fin.sum_univ_two] at hs
      exact hs
    have h1Q0 : (1 : projRange Prem →L[ℂ] projRange Prem) - Q₀ = Q₁ := by
      rw [← hQ01]; abel
    have hA : Q₀ * (Zr * Zr†) = Zr * Zr† ∧ (Zr * Zr†) * Q₀ = Zr * Zr† := by
      constructor
      · rw [← mul_assoc, hQ0Zr]
      · have := congrArg ContinuousLinearMap.adjoint hQ0Zr
        rw [adjoint_mul_eq, G.sa] at this; rw [mul_assoc, this]
    have hB : Q₁ * (-(Zr† * Zr)) = -(Zr† * Zr) ∧ (-(Zr† * Zr)) * Q₁ = -(Zr† * Zr) := by
      have h1 : Q₁ * Zr† = Zr† := by
        have := congrArg ContinuousLinearMap.adjoint hZrQ1
        rwa [adjoint_mul_eq, G.sa] at this
      constructor
      · have hmn : Q₁ * -(Zr† * Zr) = -(Q₁ * (Zr† * Zr)) := mul_neg Q₁ (Zr† * Zr)
        rw [hmn, ← mul_assoc, h1]
      · have hnm : -(Zr† * Zr) * Q₁ = -((Zr† * Zr) * Q₁) := neg_mul (Zr† * Zr) Q₁
        rw [hnm, mul_assoc, hZrQ1]
    have hHr_sum : Hr = Zr * Zr† + (-(Zr† * Zr)) := by dsimp [Hr, opBracketC]; abel
    rw [hHr_sum, norm_add_orthProj_eq_max (G.idem _) (G.sa _) hA.1 hA.2
      (by rw [h1Q0]; exact hB.1) (by rw [h1Q0]; exact hB.2), norm_neg,
      norm_self_mul_adjoint_clm, norm_adjoint_mul_self_clm, max_self, sq]
  have hZr_sq_le : ‖Zr‖ ^ 2 ≤ 1 / 2 :=
    norm_sq_le_half_of_sq_zero_arveson hArv hSpecProj G hG_sd hm2 hArv_r (by
      rw [hHtot_norm, hHp_norm]
      exact mul_le_mul_of_nonneg_left (max_le_max_left _ hHr_le_Zr2) (by positivity))
  -- Apply `lieNewtonSchulz_sot_limit_directSum` on `Hc H`!
  have hPremZ_sq : (Prem * Z) * (Prem * Z) = 0 := by
    have hZr_sq : Zr * Zr = 0 := by
      set Q₀ := G.proj ⟨0, by omega⟩
      set Q₁ := G.proj ⟨1, by omega⟩
      have hZr_eq : Zr = Q₀ * Zr * Q₁ := by
        have h := G.superdiag_eq_sum_blocks hG_sd
        change Zr = ∑ k : Fin 1, G.block Zr (k.1 + 1) at h
        simp only [Fin.sum_univ_one, Fin.val_zero, zero_add] at h
        conv_lhs => rw [h, G.block_eq_of_mem Zr le_rfl le_rfl]
      rw [hZr_eq, mul_assoc (Q₀ * Zr) Q₁ (Q₀ * Zr * Q₁), ← mul_assoc Q₁ (Q₀ * Zr) Q₁,
        ← mul_assoc Q₁ Q₀ Zr, G.orth ⟨1, by omega⟩ ⟨0, by omega⟩ (by simp),
        zero_mul, zero_mul, mul_zero]
    have hlift := congrArg (liftFromProjRange (P := Prem)) hZr_sq
    rw [liftFromProjRange_mul hPrem_id, liftFromProjRange_restrict] at hlift
    simpa [liftFromProjRange] using hlift
  have hPremZ_norm : ‖Prem * Z‖ ^ 2 ≤ 1 / 2 := by
    rwa [← restrictToProjRange_norm_eq hPrem_id hPrem_sa hPrem_Z]
  obtain ⟨Z_star, hZs_lim, hZs_adj_lim, hZs_eq, hZs_Pp, _⟩ :=
    lieNewtonSchulz_sot_limit_directSum hSpecProj hPp_id hPp_sa hPp_Z hPp_su2 hPremZ_sq hPremZ_norm
  -- Every iterate `lieNSIter 1 Z n` lies in `complexifyLieSubmodule k` and commutes with `Pp`!
  have hiter_kC : ∀ n, lieNSIter (1 : ℝ) Z n ∈ complexifyLieSubmodule k := fun n => by
    induction n with
    | zero => exact hZ_kC
    | succ n ih =>
      change (3 / 2 : ℂ) • lieNSIter (1 : ℝ) Z n -
        (((1 : ℝ) / 2 : ℝ) : ℂ) • opBracketC (opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†))
          (lieNSIter (1 : ℝ) Z n) ∈ complexifyLieSubmodule k
      exact (complexifyLieSubmodule k).sub_mem
        ((complexifyLieSubmodule k).smul_mem _ ih)
        ((complexifyLieSubmodule k).smul_mem _
          (complexifyLieSubmodule_bracket_mem (hk_lie)
            (complexifyLieSubmodule_bracket_mem (hk_lie) ih
              (complexifyLieSubmodule_adjoint_mem (hk_skew) ih)) ih))
  have hiter_Pp : ∀ n, Pp * lieNSIter (1 : ℝ) Z n = lieNSIter (1 : ℝ) Z n * Pp := fun n => by
    induction n with
    | zero => exact hPp_Z
    | succ n ih =>
      have iha : Pp * (lieNSIter (1 : ℝ) Z n)† = (lieNSIter (1 : ℝ) Z n)† * Pp := by
        have := congrArg ContinuousLinearMap.adjoint ih
        rw [adjoint_mul_eq, adjoint_mul_eq, hPp_sa] at this; exact this.symm
      have ihH : Pp * opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†) =
          opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†) * Pp := by
        dsimp [opBracketC]; rw [mul_sub, sub_mul]; congr 1
        · rw [← mul_assoc, ih, mul_assoc, iha, ← mul_assoc]
        · rw [← mul_assoc, iha, mul_assoc, ih, ← mul_assoc]
      have ihdb : Pp * opBracketC (opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†))
          (lieNSIter (1 : ℝ) Z n) =
          opBracketC (opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†))
          (lieNSIter (1 : ℝ) Z n) * Pp := by
        change Pp * (opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†) * lieNSIter (1 : ℝ) Z n -
          lieNSIter (1 : ℝ) Z n * opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†)) =
          (opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†) * lieNSIter (1 : ℝ) Z n -
          lieNSIter (1 : ℝ) Z n * opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†)) * Pp
        rw [mul_sub, sub_mul]; congr 1
        · rw [← mul_assoc, ihH, mul_assoc, ih, ← mul_assoc]
        · rw [← mul_assoc, ih, mul_assoc, ihH, ← mul_assoc]
      change Pp * ((3 / 2 : ℂ) • lieNSIter (1 : ℝ) Z n - (((1 : ℝ) / 2 : ℝ) : ℂ) • _) =
        ((3 / 2 : ℂ) • lieNSIter (1 : ℝ) Z n - (((1 : ℝ) / 2 : ℝ) : ℂ) • _) * Pp
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, ih, ihdb]
  have hiter_sq0 : ∀ n, (Prem * lieNSIter (1 : ℝ) Z n) * (Prem * lieNSIter (1 : ℝ) Z n) = 0 := fun n => by
    induction n with
    | zero => exact hPremZ_sq
    | succ n ih =>
      have hPrem_it : Prem * lieNSIter (1 : ℝ) Z n = lieNSIter (1 : ℝ) Z n * Prem := by
        dsimp [Prem]; rw [sub_mul, mul_sub, one_mul, mul_one, hiter_Pp n]
      have hPrem_ita : Prem * (lieNSIter (1 : ℝ) Z n)† = (lieNSIter (1 : ℝ) Z n)† * Prem := by
        have := congrArg ContinuousLinearMap.adjoint hPrem_it
        rw [adjoint_mul_eq, adjoint_mul_eq, hPrem_sa] at this; exact this.symm
      set W := Prem * lieNSIter (1 : ℝ) Z n
      have hstep : Prem * lieNSIter (1 : ℝ) Z (n + 1) =
          (3 / 2 : ℂ) • W - (1 / 2 : ℂ) • ((2 : ℂ) • (W * W† * W)) := by
        have hW_db : Prem * opBracketC (opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†))
            (lieNSIter (1 : ℝ) Z n) = (2 : ℂ) • (W * W† * W) := by
          have hPbr : Prem * opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†) = opBracketC W (W†) := by
            dsimp [W, opBracketC]; rw [adjoint_mul_eq, hPrem_sa]
            conv_lhs => rw [mul_sub]
            have ha : Prem * lieNSIter (1 : ℝ) Z n * ((lieNSIter (1 : ℝ) Z n)† * Prem) =
                Prem * (lieNSIter (1 : ℝ) Z n * (lieNSIter (1 : ℝ) Z n)†) := by
              rw [mul_assoc Prem (lieNSIter _ _ _), ← hPrem_ita, ← mul_assoc (lieNSIter _ _ _) Prem,
                ← hPrem_it, mul_assoc Prem (lieNSIter _ _ _), ← mul_assoc Prem Prem, hPrem_id]
            have hb : (lieNSIter (1 : ℝ) Z n)† * Prem * (Prem * lieNSIter (1 : ℝ) Z n) =
                Prem * ((lieNSIter (1 : ℝ) Z n)† * lieNSIter (1 : ℝ) Z n) := by
              rw [mul_assoc (_†) Prem, ← mul_assoc Prem Prem, hPrem_id, ← mul_assoc (_†) Prem, ← hPrem_ita, mul_assoc]
            rw [ha, hb]
          have hW_eq : Prem * opBracketC (opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†))
              (lieNSIter (1 : ℝ) Z n) = opBracketC (opBracketC W (W†)) W := by
            change Prem * (opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†) * lieNSIter (1 : ℝ) Z n -
              lieNSIter (1 : ℝ) Z n * opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†)) =
              opBracketC W (W†) * W - W * opBracketC W (W†)
            rw [mul_sub]
            have h1 : Prem * (opBracketC (lieNSIter (1 : ℝ) Z n) ((lieNSIter (1 : ℝ) Z n)†) *
                lieNSIter (1 : ℝ) Z n) = opBracketC W (W†) * W := by
              rw [← mul_assoc, hPbr]
              have hWP : W * Prem = W := by dsimp [W]; rw [mul_assoc, ← hPrem_it, ← mul_assoc, hPrem_id]
              have hWaP : W† * Prem = W† := by dsimp [W]; rw [adjoint_mul_eq, hPrem_sa, mul_assoc, hPrem_id]
              have hBrP : opBracketC W (W†) * Prem = opBracketC W (W†) := by
                dsimp [opBracketC]; rw [sub_mul, mul_assoc W (W†) Prem, hWaP, mul_assoc (W†) W Prem, hWP]
              calc opBracketC W (W†) * lieNSIter (1 : ℝ) Z n
                  = (opBracketC W (W†) * Prem) * lieNSIter (1 : ℝ) Z n := by rw [hBrP]
                _ = opBracketC W (W†) * W := by dsimp [W]; rw [mul_assoc]
            have h2 : Prem * (lieNSIter (1 : ℝ) Z n * opBracketC (lieNSIter (1 : ℝ) Z n)
                ((lieNSIter (1 : ℝ) Z n)†)) = W * opBracketC W (W†) := by
              rw [← hPbr, ← mul_assoc, ← mul_assoc, show Prem * lieNSIter (1 : ℝ) Z n * Prem = Prem * lieNSIter (1 : ℝ) Z n by
                rw [mul_assoc Prem, ← hPrem_it, ← mul_assoc Prem Prem, hPrem_id]]
            rw [h1, h2]
          rw [hW_eq]; dsimp [opBracketC]
          rw [sub_mul, mul_sub, mul_assoc W (W†) W, mul_assoc (W†) W W, ih, mul_zero, sub_zero,
            ← mul_assoc W W (W†), ih, zero_mul, zero_sub, sub_neg_eq_add, two_smul]
        change Prem * ((3 / 2 : ℂ) • lieNSIter (1 : ℝ) Z n - (((1 : ℝ) / 2 : ℝ) : ℂ) • _) = _
        rw [mul_sub, mul_smul_comm, mul_smul_comm, hW_db]; simp [W]
      rw [hstep]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
      have h1 : W * (W† * (W * W)) = 0 := by rw [ih, mul_zero, mul_zero]
      have h2 : W * (W * (W† * W)) = 0 := by rw [← mul_assoc W W, ih, zero_mul]
      rw [h1, h2, ih]; simp
  have hZs_kC : Z_star ∈ complexifyLieSubmodule k := by
    have hre : opCRe Z_star ∈ k := by
      refine hk_seqWot (fun n => opCRe (lieNSIter (1 : ℝ) Z n)) (opCRe Z_star) (fun n => by
        obtain ⟨B₁, hB₁, B₂, _, hEq⟩ := hiter_kC n; rw [hEq, opCRe_opC_add_I]; exact hB₁) fun u v => ?_
      have hlim := Filter.Tendsto.inner (𝕜 := ℂ) (hZs_lim ⟨u, 0⟩) (tendsto_const_nhds (x := (⟨v, 0⟩ : Hc H)))
      have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hlim
      have hre_val : ∀ T : Hc H →L[ℂ] Hc H,
          (⟪T ⟨u, 0⟩, (⟨v, 0⟩ : Hc H)⟫_ℂ).re = ⟪opCRe T u, v⟫_ℝ := fun T => by
        change ⟪(T ⟨u, 0⟩).re, v⟫_ℝ + ⟪(T ⟨u, 0⟩).im, 0⟫_ℝ = _
        simp [opCRe]
      rw [hre_val Z_star] at hre_lim
      exact hre_lim.congr fun n => hre_val _
    have him : opCIm Z_star ∈ k := by
      refine hk_seqWot (fun n => opCIm (lieNSIter (1 : ℝ) Z n)) (opCIm Z_star) (fun n => by
        obtain ⟨B₁, _, B₂, hB₂, hEq⟩ := hiter_kC n; rw [hEq, opCIm_opC_add_I]; exact hB₂) fun u v => ?_
      have hlim := Filter.Tendsto.inner (𝕜 := ℂ) (hZs_lim ⟨u, 0⟩) (tendsto_const_nhds (x := (⟨0, v⟩ : Hc H)))
      have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hlim
      have him_val : ∀ T : Hc H →L[ℂ] Hc H,
          (⟪T ⟨u, 0⟩, (⟨0, v⟩ : Hc H)⟫_ℂ).re = ⟪opCIm T u, v⟫_ℝ := fun T => by
        change ⟪(T ⟨u, 0⟩).re, 0⟫_ℝ + ⟪(T ⟨u, 0⟩).im, v⟫_ℝ = _
        simp [opCIm]
      rw [him_val Z_star] at hre_lim
      exact hre_lim.congr fun n => him_val _
    exact ⟨opCRe Z_star, hre, opCIm Z_star, him, eq_opC_re_add_I_im Z_star⟩
  have hZs_ne : Z_star ≠ 0 := by
    intro h0; apply hPpZ_ne; rw [← hZs_Pp, h0, mul_zero]
  have hPp_Zs : Pp * Z_star = Z_star * Pp := by
    apply ContinuousLinearMap.ext; intro z
    have h1 := (Pp.continuous.tendsto (Z_star z)).comp (hZs_lim z)
    have h2 := hZs_lim (Pp z)
    exact tendsto_nhds_unique (h1.congr fun n => DFunLike.congr_fun (hiter_Pp n) z) h2
  have hPp_Zsa : Pp * Z_star† = Z_star† * Pp := by
    have := congrArg ContinuousLinearMap.adjoint hPp_Zs
    rw [adjoint_mul_eq, adjoint_mul_eq, hPp_sa] at this; exact this.symm
  have hPrem_Zs : Prem * Z_star = Z_star * Prem := by
    dsimp [Prem]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp_Zs]
  have hPrem_Zsa : Prem * Z_star† = Z_star† * Prem := by
    dsimp [Prem]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp_Zsa]
  -- `(Prem * Z_star)^2 = 0` from `hiter_sq0` + `hZs_lim` + `hZs_adj_lim`!
  have hPremZs_sq : (Prem * Z_star) * (Prem * Z_star) = 0 := by
    apply ContinuousLinearMap.ext; intro z; apply ext_inner_right ℂ; intro w
    have h1 : Tendsto (fun n => ⟪(Prem * lieNSIter (1 : ℝ) Z n) z, ((Prem * lieNSIter (1 : ℝ) Z n)†) w⟫_ℂ)
        atTop (𝓝 ⟪(Prem * Z_star) z, ((Prem * Z_star)†) w⟫_ℂ) := by
      have hl : Tendsto (fun n => (Prem * lieNSIter (1 : ℝ) Z n) z) atTop (𝓝 ((Prem * Z_star) z)) :=
        (Prem.continuous.tendsto (Z_star z)).comp (hZs_lim z)
      have hr : Tendsto (fun n => ((Prem * lieNSIter (1 : ℝ) Z n)†) w) atTop (𝓝 (((Prem * Z_star)†) w)) := by
        have hlim := hZs_adj_lim (Prem w)
        rw [adjoint_mul_eq, hPrem_sa]
        exact hlim.congr fun n => by rw [adjoint_mul_eq, hPrem_sa]; rfl
      exact hl.inner hr
    have hfn : (fun n => ⟪(Prem * lieNSIter (1 : ℝ) Z n) z, ((Prem * lieNSIter (1 : ℝ) Z n)†) w⟫_ℂ) =
        fun _ => (0 : ℂ) := funext fun n => by
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪((Prem * lieNSIter (1 : ℝ) Z n) * (Prem * lieNSIter (1 : ℝ) Z n)) z, w⟫_ℂ = 0
      rw [hiter_sq0 n]; simp
    rw [hfn] at h1
    have h0 : ⟪(Prem * Z_star) z, ((Prem * Z_star)†) w⟫_ℂ = 0 :=
      tendsto_nhds_unique h1 tendsto_const_nhds
    rw [ContinuousLinearMap.adjoint_inner_right] at h0
    simpa using h0
  -- `‖Prem * Z_star‖^2 ≤ 1 / 2` from `2 * (Prem * Z_star) * (Prem * Z_star)† * (Prem * Z_star) = Prem * Z_star`!
  have hPremZs_norm : ‖opBracketC (Prem * Z_star) ((Prem * Z_star)†)‖ ≤ (m : ℝ) / 2 := by
    set W := Prem * Z_star
    have hW_eq : opBracketC (opBracketC W (W†)) W = W := by
      have hP := congrArg (fun T => Prem * T) hZs_eq
      have hPbr : Prem * opBracketC Z_star (Z_star†) = opBracketC W (W†) := by
        dsimp [W, opBracketC]; rw [adjoint_mul_eq, hPrem_sa]
        conv_lhs => rw [mul_sub]
        have ha : Prem * Z_star * (Z_star† * Prem) = Prem * (Z_star * Z_star†) := by
          rw [mul_assoc Prem Z_star, ← hPrem_Zsa, ← mul_assoc Z_star Prem, ← hPrem_Zs,
            mul_assoc Prem Z_star, ← mul_assoc Prem Prem, hPrem_id]
        have hb : Z_star† * Prem * (Prem * Z_star) = Prem * (Z_star† * Z_star) := by
          rw [mul_assoc (Z_star†) Prem, ← mul_assoc Prem Prem, hPrem_id, ← mul_assoc (Z_star†) Prem,
            ← hPrem_Zsa, mul_assoc]
        rw [ha, hb]
      have hPdb : Prem * opBracketC (opBracketC Z_star (Z_star†)) Z_star = opBracketC (opBracketC W (W†)) W := by
        change Prem * (opBracketC Z_star (Z_star†) * Z_star - Z_star * opBracketC Z_star (Z_star†)) =
          opBracketC W (W†) * W - W * opBracketC W (W†)
        rw [mul_sub]
        have h1 : Prem * (opBracketC Z_star (Z_star†) * Z_star) = opBracketC W (W†) * W := by
          rw [← mul_assoc, hPbr]
          have hWP : W * Prem = W := by dsimp [W]; rw [mul_assoc, ← hPrem_Zs, ← mul_assoc, hPrem_id]
          have hWaP : W† * Prem = W† := by dsimp [W]; rw [adjoint_mul_eq, hPrem_sa, mul_assoc, hPrem_id]
          have hBrP : opBracketC W (W†) * Prem = opBracketC W (W†) := by
            dsimp [opBracketC]; rw [sub_mul, mul_assoc W (W†) Prem, hWaP, mul_assoc (W†) W Prem, hWP]
          calc opBracketC W (W†) * Z_star
              = (opBracketC W (W†) * Prem) * Z_star := by rw [hBrP]
            _ = opBracketC W (W†) * W := by dsimp [W]; rw [mul_assoc]
        have h2 : Prem * (Z_star * opBracketC Z_star (Z_star†)) = W * opBracketC W (W†) := by
          rw [← hPbr, ← mul_assoc, ← mul_assoc, show Prem * Z_star * Prem = Prem * Z_star by
            rw [mul_assoc Prem, ← hPrem_Zs, ← mul_assoc Prem Prem, hPrem_id]]
        rw [h1, h2]
      rw [hPdb] at hP; exact hP
    have h2W : (2 : ℂ) • (W * W† * W) = W := by
      conv_rhs => rw [← hW_eq]
      dsimp [opBracketC]
      rw [sub_mul, mul_sub, mul_assoc W (W†) W, mul_assoc (W†) W W, hPremZs_sq, mul_zero, sub_zero,
        ← mul_assoc W W (W†), hPremZs_sq, zero_mul, zero_sub, sub_neg_eq_add, two_smul]
    have hW_norm_sq : ‖W‖ ^ 2 ≤ 1 / 2 := by
      have h1 : ‖(2 : ℂ) • (W * W† * W)‖ = 2 * ‖W‖ ^ 3 := by
        rw [norm_smul, Complex.norm_ofNat]
        have hc : ‖W * W† * W‖ = ‖W‖ ^ 3 := by
          have hsq1 : ‖(W * W† * W)† * (W * W† * W)‖ = ‖W * W† * W‖ ^ 2 := by
            rw [norm_adjoint_mul_self_clm, sq]
          have hsq2 : ‖W† * W‖ = ‖W‖ ^ 2 := by
            rw [norm_adjoint_mul_self_clm, sq]
          have h3 : (W * W† * W)† * (W * W† * W) = (W† * W) * (W† * W) * (W† * W) := by
            rw [adjoint_mul_eq (W * W†) W, adjoint_mul_eq W (W†), ContinuousLinearMap.adjoint_adjoint]
            simp only [mul_assoc]
          have h4 : ‖(W† * W) * (W† * W)‖ = ‖W† * W‖ ^ 2 := by
            have hsa : (W† * W)† = W† * W := by rw [adjoint_mul_eq, ContinuousLinearMap.adjoint_adjoint]
            have := norm_adjoint_mul_self_clm (W† * W)
            rw [hsa] at this; rwa [sq]
          -- Even simpler: `‖W‖^3 = ‖W * W†‖ * ‖W‖` and `‖W‖^2 * ‖W‖^2 = ‖W† W‖^2 = ‖W† (W W† W)‖ ≤ ‖W‖ * ‖W W† W‖`!
          have hle : ‖W * W† * W‖ ≤ ‖W‖ ^ 3 := by
            calc ‖W * W† * W‖ ≤ ‖W * W†‖ * ‖W‖ := norm_mul_le _ _
              _ = (‖W‖ * ‖W‖) * ‖W‖ := by rw [norm_self_mul_adjoint_clm]
              _ = ‖W‖ ^ 3 := by ring
          have hge : ‖W‖ ^ 4 ≤ ‖W‖ * ‖W * W† * W‖ := by
            have : ‖W‖ ^ 4 = ‖(W† * W) * (W† * W)‖ := by rw [h4, hsq2]; ring
            rw [this, show (W† * W) * (W† * W) = W† * (W * W† * W) by simp only [mul_assoc]]
            calc ‖W† * (W * W† * W)‖ ≤ ‖W†‖ * ‖W * W† * W‖ := norm_mul_le _ _
              _ = ‖W‖ * ‖W * W† * W‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
          by_cases hW0 : W = 0
          · simp [hW0]
          · have hWp : 0 < ‖W‖ := norm_pos_iff.2 hW0
            nlinarith [sq_nonneg ‖W‖]
        rw [hc]
      rw [h2W] at h1
      by_cases hW0 : W = 0
      · rw [hW0, norm_zero, zero_pow two_ne_zero]; norm_num
      · have hWp : 0 < ‖W‖ := norm_pos_iff.2 hW0
        nlinarith
    have hbr_le : ‖opBracketC W (W†)‖ ≤ 2 * ‖W‖ ^ 2 := by
      dsimp [opBracketC]
      calc ‖W * W† - W† * W‖ ≤ ‖W * W†‖ + ‖W† * W‖ := norm_sub_le _ _
        _ = ‖W‖ ^ 2 + ‖W‖ ^ 2 := by
          rw [norm_self_mul_adjoint_clm, norm_adjoint_mul_self_clm, sq]
        _ = 2 * ‖W‖ ^ 2 := by ring
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  obtain ⟨J₁, J₂, J₃, hJ₁, hJ₂, hJ₃, hJ₃_ne, hb1, hb2, hb3, hJ₃_norm⟩ :=
    su2_triple_of_exact_raising (hk_skew) (hk_lie) hZs_kC hZs_ne hZs_eq
  refine ⟨J₁, J₂, J₃, hJ₁, hJ₂, hJ₃, hJ₃_ne, hb1, hb2, hb3, ?_⟩
  rw [hJ₃_norm]
  -- `‖[Z_star, Z_star†]‖ = max ‖[Pp * Z_star, ...]‖ ‖[Prem * Z_star, ...]‖ ≤ m / 2`!
  have hZs_H_split : opBracketC Z_star (Z_star†) =
      opBracketC (Pp * Z_star) ((Pp * Z_star)†) + opBracketC (Prem * Z_star) ((Prem * Z_star)†) := by
    have h1 : opBracketC (Pp * Z_star) ((Pp * Z_star)†) = Pp * opBracketC Z_star (Z_star†) := by
      dsimp [opBracketC]; rw [adjoint_mul_eq, hPp_sa]
      conv_rhs => rw [mul_sub]
      have ha : Pp * Z_star * (Z_star† * Pp) = Pp * (Z_star * Z_star†) := by
        rw [mul_assoc Pp Z_star, ← hPp_Zsa, ← mul_assoc Z_star Pp, ← hPp_Zs,
          mul_assoc Pp Z_star, ← mul_assoc Pp Pp, hPp_id]
      have hb : Z_star† * Pp * (Pp * Z_star) = Pp * (Z_star† * Z_star) := by
        rw [mul_assoc (Z_star†) Pp, ← mul_assoc Pp Pp, hPp_id, ← mul_assoc (Z_star†) Pp, ← hPp_Zsa, mul_assoc]
      rw [ha, hb]
    have h2 : opBracketC (Prem * Z_star) ((Prem * Z_star)†) = Prem * opBracketC Z_star (Z_star†) := by
      dsimp [opBracketC]; rw [adjoint_mul_eq, hPrem_sa]
      conv_rhs => rw [mul_sub]
      have ha : Prem * Z_star * (Z_star† * Prem) = Prem * (Z_star * Z_star†) := by
        rw [mul_assoc Prem Z_star, ← hPrem_Zsa, ← mul_assoc Z_star Prem, ← hPrem_Zs,
          mul_assoc Prem Z_star, ← mul_assoc Prem Prem, hPrem_id]
      have hb : Z_star† * Prem * (Prem * Z_star) = Prem * (Z_star† * Z_star) := by
        rw [mul_assoc (Z_star†) Prem, ← mul_assoc Prem Prem, hPrem_id, ← mul_assoc (Z_star†) Prem,
          ← hPrem_Zsa, mul_assoc]
      rw [ha, hb]
    rw [h1, h2, ← add_mul]; dsimp [Prem]; rw [add_sub_cancel, one_mul]
  rw [hZs_H_split, norm_add_orthProj_eq_max hPp_id hPp_sa
    (by dsimp [opBracketC]; rw [mul_sub, ← mul_assoc, ← mul_assoc, hPp_id, adjoint_mul_eq, hPp_sa,
      ← mul_assoc Pp (Z_star† * Pp), ← mul_assoc Pp (Z_star†), hPp_Zsa, mul_assoc (Z_star†) Pp, hPp_id])
    (by dsimp [opBracketC]; rw [sub_mul, adjoint_mul_eq, hPp_sa, mul_assoc (Pp * Z_star),
      mul_assoc (Z_star†) Pp Pp, hPp_id, mul_assoc (Z_star† * Pp), mul_assoc Pp Z_star Pp,
      ← hPp_Zs, ← mul_assoc Pp Pp, hPp_id])
    (by
      change Prem * opBracketC (Prem * Z_star) ((Prem * Z_star)†) = _
      dsimp [opBracketC]; rw [mul_sub, ← mul_assoc, ← mul_assoc, hPrem_id, adjoint_mul_eq, hPrem_sa,
        ← mul_assoc Prem (Z_star† * Prem), ← mul_assoc Prem (Z_star†), hPrem_Zsa, mul_assoc (Z_star†) Prem, hPrem_id])
    (by
      change opBracketC (Prem * Z_star) ((Prem * Z_star)†) * Prem = _
      dsimp [opBracketC]; rw [sub_mul, adjoint_mul_eq, hPrem_sa, mul_assoc (Prem * Z_star),
        mul_assoc (Z_star†) Prem Prem, hPrem_id, mul_assoc (Z_star† * Prem), mul_assoc Prem Z_star Prem,
        ← hPrem_Zs, ← mul_assoc Prem Prem, hPrem_id]),
    hZs_Pp, hHp_norm]
  exact max_le le_rfl hPremZs_norm


set_option maxHeartbeats 1600000 in
private theorem universal_su2_peel_ergodic
    (hArv : ArvesonSpectralSubspaceAdditivity.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_wot : ∀ (U : Ultrafilter ℕ) (B : ℕ → H →L[ℝ] H) (T : H →L[ℝ] H),
      (∀ n, B n ∈ k) →
      (∀ u v : H, Tendsto (fun n => ⟪B n u, v⟫_ℝ) (U : Filter ℕ) (𝓝 ⟪T u, v⟫_ℝ)) → T ∈ k)
    (hk_closed : IsClosed (k : Set (H →L[ℝ] H)))
    (hk_skew : ∀ B ∈ k, B† = -B)
    (hk_lie : ∀ B ∈ k, ∀ C ∈ k, opBracket B C ∈ k)
    {m r' : ℕ} (hm2 : 2 ≤ m) (hrm : r' + 1 ≤ m)
    (hα_le : ∀ A ∈ k, ∀ B ∈ k, ‖opBracket A B‖ ≤ (2 / (m : ℝ)) * ‖A‖ * ‖B‖)
    {Z₁ Pp₁ : Hc H →L[ℂ] Hc H}
    (hZ₁_kC : Z₁ ∈ complexifyLieSubmodule k)
    (hPp₁_id : Pp₁ * Pp₁ = Pp₁) (hPp₁_sa : Pp₁† = Pp₁)
    (hPp₁_Z : Pp₁ * Z₁ = Z₁ * Pp₁) (hPp₁_Za : Pp₁ * Z₁† = Z₁† * Pp₁)
    (hPp₁_su2 : opBracketC (opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†)) (Pp₁ * Z₁) = Pp₁ * Z₁)
    (hcond : (r' + 1 < m → ‖opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†)‖ = (m : ℝ) / 2) ∧
             (r' + 1 = m → Pp₁ = 0 ∧ (m : ℝ) / 2 ≤ ‖opBracketC Z₁ (Z₁†)‖))
    [CompleteSpace (projRange ((1 : Hc H →L[ℂ] Hc H) - Pp₁))]
    (G₁ : OrthoGrading (projRange ((1 : Hc H →L[ℂ] Hc H) - Pp₁)) (r' + 1))
    (Zr₁ Hr₁ : projRange ((1 : Hc H →L[ℂ] Hc H) - Pp₁) →L[ℂ] projRange ((1 : Hc H →L[ℂ] Hc H) - Pp₁))
    (hZr₁_def : Zr₁ = restrictToProjRange Z₁ (by rw [sub_mul, mul_sub, one_mul, mul_one, hPp₁_Z]))
    (hHr₁_def : Hr₁ = opBracketC Zr₁ (Zr₁†))
    (hZr₁_sd : G₁.IsSuperdiag Zr₁)
    (hZr₁_box : ∀ j : ℕ, 1 ≤ j → j ≤ r' + 1 → ‖G₁.block Zr₁ j‖ ^ 2 ≤ parabolaWeight j (r' + 1))
    (hHr₁_eig : ∃ w : projRange ((1 : Hc H →L[ℂ] Hc H) - Pp₁), w ≠ 0 ∧
      (Hr₁ w = ((‖Hr₁‖ : ℝ) : ℂ) • w ∨ Hr₁ w = ((-(‖Hr₁‖ : ℝ)) : ℂ) • w)) :
    ∃ (Z_erg Pp_new : Hc H →L[ℂ] Hc H),
      Z_erg ∈ complexifyLieSubmodule k ∧
      ∃ (hPp_new_id : Pp_new * Pp_new = Pp_new) (_ : Pp_new† = Pp_new)
        (hPp_new_Zerg : Pp_new * Z_erg = Z_erg * Pp_new) (_ : Pp_new * Z_erg† = Z_erg† * Pp_new),
        opBracketC (opBracketC (Pp_new * Z_erg) ((Pp_new * Z_erg)†)) (Pp_new * Z_erg) = Pp_new * Z_erg ∧
        Pp_new * Z_erg ≠ 0 ∧ ‖opBracketC (Pp_new * Z_erg) ((Pp_new * Z_erg)†)‖ = (m : ℝ) / 2 ∧
        (letI : CompleteSpace (projRange ((1 : Hc H →L[ℂ] Hc H) - Pp_new)) :=
          (isClosed_projRange (by rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hPp_new_id]; abel)).completeSpace_coe
        ∃ G_next : OrthoGrading (projRange ((1 : Hc H →L[ℂ] Hc H) - Pp_new)) r',
          G_next.IsSuperdiag (restrictToProjRange Z_erg (by rw [sub_mul, mul_sub, one_mul, mul_one, hPp_new_Zerg]))) := by
  subst hHr₁_def; subst hZr₁_def
  have hr1 : 1 ≤ r' + 1 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set Prem₁ : Hc H →L[ℂ] Hc H := 1 - Pp₁
  have hPrem₁_id : Prem₁ * Prem₁ = Prem₁ := by dsimp [Prem₁]; rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hPp₁_id]; abel
  have hPrem₁_sa : Prem₁† = Prem₁ := by dsimp [Prem₁]; rw [map_sub, adjoint_one_eq, hPp₁_sa]
  have hPrem₁_Z : Prem₁ * Z₁ = Z₁ * Prem₁ := by dsimp [Prem₁]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp₁_Z]
  have hPrem₁_Za : Prem₁ * Z₁† = Z₁† * Prem₁ := by dsimp [Prem₁]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp₁_Za]
  set Zr₁ : projRange Prem₁ →L[ℂ] projRange Prem₁ := restrictToProjRange Z₁ hPrem₁_Z
  have hZr₁_adj : Zr₁† = restrictToProjRange (Z₁†) hPrem₁_Za :=
    restrictToProjRange_adjoint hPrem₁_id hPrem₁_sa hPrem₁_Z hPrem₁_Za
  set Hr₁ : projRange Prem₁ →L[ℂ] projRange Prem₁ := opBracketC Zr₁ (Zr₁†)
  set H₁ : Hc H →L[ℂ] Hc H := opBracketC Z₁ (Z₁†)
  have hH₁_sa : H₁† = H₁ := by
    dsimp [H₁, opBracketC]; rw [map_sub, adjoint_mul_eq, adjoint_mul_eq,
      ContinuousLinearMap.adjoint_adjoint]
  have hPp₁_H₁ : Pp₁ * H₁ = H₁ * Pp₁ := by
    dsimp [H₁, opBracketC]; rw [mul_sub, sub_mul]; congr 1
    · rw [← mul_assoc, hPp₁_Z, mul_assoc, hPp₁_Za, ← mul_assoc]
    · rw [← mul_assoc, hPp₁_Za, mul_assoc, hPp₁_Z, ← mul_assoc]
  have hPrem₁_H₁ : Prem₁ * H₁ = H₁ * Prem₁ := by
    dsimp [Prem₁]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp₁_H₁]
  have hHr₁_eq : Hr₁ = restrictToProjRange H₁ hPrem₁_H₁ := by
    dsimp [Hr₁, H₁, opBracketC]
    rw [hZr₁_adj, ← restrictToProjRange_mul hPrem₁_Z hPrem₁_Za,
      ← restrictToProjRange_mul hPrem₁_Za hPrem₁_Z, ← restrictToProjRange_sub]
  have hH₁_norm : ‖H₁‖ = max ‖opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†)‖ ‖Hr₁‖ := by
    have hHp_eq : opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†) = Pp₁ * H₁ :=
      opBracketC_proj_mul hPp₁_id hPp₁_sa hPp₁_Z hPp₁_Za
    have hsum : Pp₁ * H₁ + Prem₁ * H₁ = H₁ := by
      dsimp [Prem₁]; rw [← add_mul, add_sub_cancel, one_mul]
    rw [← hsum, norm_add_orthProj_eq_max hPp₁_id hPp₁_sa
      (by rw [← mul_assoc, hPp₁_id]) (by rw [hPp₁_H₁, mul_assoc, hPp₁_id, ← hPp₁_H₁])
      (by change Prem₁ * (Prem₁ * H₁) = Prem₁ * H₁; rw [← mul_assoc, hPrem₁_id])
      (by change (Prem₁ * H₁) * Prem₁ = Prem₁ * H₁; rw [hPrem₁_H₁, mul_assoc, hPrem₁_id, ← hPrem₁_H₁]),
      ← hHp_eq, ← restrictToProjRange_norm_eq hPrem₁_id hPrem₁_sa hPrem₁_H₁, ← hHr₁_eq]
  -- Arveson spectrum bound `arvesonSpec Hr₁ Zr₁ ⊆ [-δ, δ]` with `δ = (2 / m) * ‖H₁‖ ≤ max 1 ((2 / m) * ‖Hr₁‖)`!
  set δ : ℝ := (2 / (m : ℝ)) * ‖H₁‖
  have hArv_tot₁ : arvesonSpec H₁ Z₁ ⊆ Set.Icc (-δ) δ := by
    obtain ⟨Hreal, hHreal_k, hHreal_eq⟩ := commutator_real_part_mem (hk_skew) (hk_lie) hZ₁_kC
    obtain ⟨B₁, hB₁, B₂, hB₂, hZ_dec⟩ := hZ₁_kC
    have hHreal_norm : ‖Hreal‖ = ‖H₁‖ := by
      change ‖Hreal‖ = ‖opBracketC Z₁ (Z₁†)‖
      rw [hHreal_eq, norm_smul, norm_neg, Complex.norm_I, one_mul, Hc.opC_norm_eq]
    have hsub := arvesonSpec_subset_of_adNorm_le (hk_closed) (hk_skew) (hk_lie)
      hHreal_k (by positivity : 0 ≤ (2 / (m : ℝ)) * ‖Hreal‖)
      (fun B hB => hα_le Hreal hHreal_k B hB) hB₁ hB₂
    rw [← hZ_dec, ← hHreal_eq, hHreal_norm] at hsub
    exact hsub
  have hArv_r₁ : arvesonSpec Hr₁ Zr₁ ⊆ Set.Icc (-δ) δ := by
    rw [hHr₁_eq]
    exact (arvesonSpec_restrictToProjRange_subset hPrem₁_id hPrem₁_sa hH₁_sa hPrem₁_H₁ hPrem₁_Z).trans hArv_tot₁
  have hHp₁_le : ‖opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†)‖ ≤ (m : ℝ) / 2 := by
    rcases eq_or_lt_of_le hrm with heq | hlt
    · rw [(hcond.2 heq).1, zero_mul, show opBracketC (0 : Hc H →L[ℂ] Hc H) (0†) = 0 by simp [opBracketC],
        norm_zero]; positivity
    · rw [hcond.1 hlt]
  have hδ_le : δ ≤ max 1 ((2 / (m : ℝ)) * ‖Hr₁‖) := by
    dsimp [δ]; rw [hH₁_norm]
    rcases le_total ‖opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†)‖ ‖Hr₁‖ with hle | hge
    · rw [max_eq_right hle]; exact le_max_right _ _
    · rw [max_eq_left hge]
      refine le_trans ?_ (le_max_left _ _)
      calc (2 / (m : ℝ)) * ‖opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†)‖
          ≤ (2 / (m : ℝ)) * ((m : ℝ) / 2) := mul_le_mul_of_nonneg_left hHp₁_le (by positivity)
        _ = 1 := by field_simp [hm_pos.ne']
  -- **Theorem B3(2)(a):** `‖Hr₁‖ ≤ (r' + 1) / 2`!
  have hHr₁_le : ‖Hr₁‖ ≤ ((r' + 1 : ℕ) : ℝ) / 2 := by
    by_contra hgt
    push Not at hgt
    set lam : ℝ := ‖Hr₁‖
    have hlam_pos : 0 < lam := lt_trans (by positivity) hgt
    have hr_pos : (0 : ℝ) < ((r' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r' + 1)
    have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
    have hδ_r : δ ≤ (2 / ((r' + 1 : ℕ) : ℝ)) * lam := by
      refine hδ_le.trans (max_le ?_ ?_)
      · rw [div_mul_eq_mul_div, one_le_div hr_pos]; linarith
      · have hrm_r : ((r' + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hrm
        have hdiv : 2 / (m : ℝ) ≤ 2 / ((r' + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hr_pos hrm_r
        exact mul_le_mul_of_nonneg_right hdiv hlam_pos.le
    obtain ⟨w, hw_ne, hw_eig⟩ := hHr₁_eig
    have hex_i : ∃ i : Fin (r' + 2), G₁.proj i w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw_ne
      have h1 := DFunLike.congr_fun G₁.sum_one w
      simp only [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self] at h1
      rw [← h1]
      exact Finset.sum_eq_zero fun i _ => hall i
    obtain ⟨i, hi_ne⟩ := hex_i
    set v := G₁.proj i w
    have hv_mem : G₁.proj i v = v := DFunLike.congr_fun (G₁.idem i) w
    have hv_eig : Hr₁ v = (lam : ℂ) • v ∨ Hr₁ v = ((-lam : ℝ) : ℂ) • v := by
      have hcomm := G₁.commutator_comm_proj hZr₁_sd i
      rcases hw_eig with hpos | hneg
      · left; change (Hr₁ * G₁.proj i) w = _; rw [← hcomm]; change G₁.proj i (Hr₁ w) = _; rw [hpos, map_smul]
      · right; change (Hr₁ * G₁.proj i) w = _; rw [← hcomm]; change G₁.proj i (Hr₁ w) = _; rw [hneg, map_smul, Complex.ofReal_neg]
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.2 hi_ne
    have hHr_v_norm : ‖Hr₁ v‖ = lam * ‖v‖ := by
      rcases hv_eig with hpos | hneg
      · rw [hpos, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
      · rw [hneg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hlam_pos]
    by_cases hi0 : i.1 = 0
    · have hmul := (G₁.commutator_mul_proj hZr₁_sd i).1
      rw [hi0, G₁.block_zero, map_zero, zero_mul, sub_zero, zero_add] at hmul
      have hval : Hr₁ v = (G₁.block Zr₁ 1 * (G₁.block Zr₁ 1)†) v := by
        conv_lhs => rw [← hv_mem]
        exact DFunLike.congr_fun hmul v
      have hle : ‖Hr₁ v‖ ≤ ‖G₁.block Zr₁ 1‖ ^ 2 * ‖v‖ := by
        rw [hval]
        calc ‖(G₁.block Zr₁ 1 * (G₁.block Zr₁ 1)†) v‖
            ≤ ‖G₁.block Zr₁ 1 * (G₁.block Zr₁ 1)†‖ * ‖v‖ := (G₁.block Zr₁ 1 * (G₁.block Zr₁ 1)†).le_opNorm v
          _ = ‖G₁.block Zr₁ 1‖ ^ 2 * ‖v‖ := by rw [norm_self_mul_adjoint_clm, sq]
      have hbox1 : ‖G₁.block Zr₁ 1‖ ^ 2 ≤ ((r' + 1 : ℕ) : ℝ) / 2 := by
        have hb := hZr₁_box 1 le_rfl (by omega)
        unfold parabolaWeight at hb
        push_cast at hb ⊢
        linarith
      rw [hHr_v_norm] at hle
      nlinarith
    · by_cases hir : i.1 = r' + 1
      · have hmul := (G₁.commutator_mul_proj hZr₁_sd i).1
        rw [hir, G₁.block_gt Zr₁ (by omega : r' + 1 < r' + 1 + 1), zero_mul, zero_sub] at hmul
        have hval : Hr₁ v = (-((G₁.block Zr₁ (r' + 1))† * G₁.block Zr₁ (r' + 1))) v := by
          conv_lhs => rw [← hv_mem]
          exact DFunLike.congr_fun hmul v
        have hle : ‖Hr₁ v‖ ≤ ‖G₁.block Zr₁ (r' + 1)‖ ^ 2 * ‖v‖ := by
          rw [hval, neg_apply, norm_neg]
          calc ‖((G₁.block Zr₁ (r' + 1))† * G₁.block Zr₁ (r' + 1)) v‖
              ≤ ‖(G₁.block Zr₁ (r' + 1))† * G₁.block Zr₁ (r' + 1)‖ * ‖v‖ :=
                ((G₁.block Zr₁ (r' + 1))† * G₁.block Zr₁ (r' + 1)).le_opNorm v
            _ = ‖G₁.block Zr₁ (r' + 1)‖ ^ 2 * ‖v‖ := by rw [norm_adjoint_mul_self_clm, sq]
        have hboxr : ‖G₁.block Zr₁ (r' + 1)‖ ^ 2 ≤ ((r' + 1 : ℕ) : ℝ) / 2 := by
          have hb := hZr₁_box (r' + 1) (by omega) le_rfl
          unfold parabolaWeight at hb
          have hpar : (1 / 2 : ℝ) * ((r' + 1 : ℕ) : ℝ) * (((r' + 1 : ℕ) : ℝ) + 1 - ((r' + 1 : ℕ) : ℝ)) =
              ((r' + 1 : ℕ) : ℝ) / 2 := by ring
          linarith
        rw [hHr_v_norm] at hle
        nlinarith
      · have hno := ladder_rigidity_no_interior_eig hArv hSpecProj hr1 G₁ hZr₁_sd
          hgt.le hδ_nn hδ_r hArv_r₁ (k := i.1) (by omega) (by omega) hi_ne
          (by convert hv_mem)
        rcases hv_eig with hpos | hneg
        · exact hno.1 hpos
        · exact hno.2 hneg
  -- Hence `δ ≤ 1`, so `arvesonSpec Hr₁ Zr₁ ⊆ [-1, 1]`!
  have hδ_le_one : δ ≤ 1 := by
    have h1 : (2 / (m : ℝ)) * ‖Hr₁‖ ≤ 1 := by
      have h2 : ‖Hr₁‖ ≤ (m : ℝ) / 2 := hHr₁_le.trans (by
        have : ((r' + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hrm; linarith)
      calc (2 / (m : ℝ)) * ‖Hr₁‖ ≤ (2 / (m : ℝ)) * ((m : ℝ) / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 := by field_simp [hm_pos.ne']
    exact hδ_le.trans (max_le le_rfl h1)
  have hArv_one : arvesonSpec Hr₁ Zr₁ ⊆ Set.Icc (-1) 1 :=
    hArv_r₁.trans fun ω hω => ⟨by linarith [hω.1], by linarith [hω.2]⟩
  -- **Theorem B3(2)(b):** Peel the exact spin-`(r'+1)/2` summand `P_S` from `projRange Prem₁`!
  obtain ⟨P_S, hPS_id, hPS_sa, hPS_Zr, hPS_Hr, hPS_su2, hPS_ker, hPS_ne⟩ :=
    ladder_rigidity_peel hArv hSpecProj hr1 G₁ hZr₁_sd hZr₁_box hHr₁_le hArv_one
  -- Combine `Pp_new := Pp₁ + liftFromProjRange P_S`!
  set PsL : Hc H →L[ℂ] Hc H := liftFromProjRange P_S
  set Pp_new : Hc H →L[ℂ] Hc H := Pp₁ + PsL
  have hPsL_id : PsL * PsL = PsL := by dsimp [PsL]; rw [← liftFromProjRange_mul hPrem₁_id, hPS_id]
  have hPsL_sa : PsL† = PsL := by dsimp [PsL]; rw [liftFromProjRange_adjoint hPrem₁_id hPrem₁_sa, hPS_sa]
  have hPpPs : Pp₁ * PsL = 0 := by
    dsimp [PsL]; rw [← liftFromProjRange_mul_left hPrem₁_id, ← mul_assoc]
    change (Pp₁ * (1 - Pp₁)) * liftFromProjRange P_S = 0
    rw [mul_sub, mul_one, hPp₁_id, sub_self, zero_mul]
  have hPsPp : PsL * Pp₁ = 0 := by
    dsimp [PsL]; rw [← liftFromProjRange_mul_right hPrem₁_id, mul_assoc]
    change liftFromProjRange P_S * ((1 - Pp₁) * Pp₁) = 0
    rw [sub_mul, one_mul, hPp₁_id, sub_self, mul_zero]
  have hPp_new_id : Pp_new * Pp_new = Pp_new := by
    dsimp [Pp_new]; rw [add_mul, mul_add, mul_add, hPp₁_id, hPsL_id, hPpPs, hPsPp]; abel
  have hPp_new_sa : Pp_new† = Pp_new := by dsimp [Pp_new]; rw [map_add, hPp₁_sa, hPsL_sa]
  have hPsL_Z : PsL * Z₁ = Z₁ * PsL := by
    have h1 : PsL * Z₁ = liftFromProjRange (P_S * Zr₁) := by
      rw [liftFromProjRange_mul hPrem₁_id, liftFromProjRange_restrict, ← mul_assoc,
        liftFromProjRange_mul_right hPrem₁_id]
    have h2 : Z₁ * PsL = liftFromProjRange (Zr₁ * P_S) := by
      rw [liftFromProjRange_mul hPrem₁_id, liftFromProjRange_restrict, hPrem₁_Z,
        mul_assoc, liftFromProjRange_mul_left hPrem₁_id]
    rw [h1, h2, hPS_Zr]
  have hPp_new_Z : Pp_new * Z₁ = Z₁ * Pp_new := by
    dsimp [Pp_new]; rw [add_mul, mul_add, hPp₁_Z, hPsL_Z]
  have hPp_new_Za : Pp_new * Z₁† = Z₁† * Pp_new := by
    have := congrArg ContinuousLinearMap.adjoint hPp_new_Z
    rw [adjoint_mul_eq, adjoint_mul_eq, hPp_new_sa] at this; exact this.symm
  have hPp_new_H₁ : Pp_new * H₁ = H₁ * Pp_new := by
    dsimp [H₁, opBracketC]; rw [mul_sub, sub_mul]; congr 1
    · rw [← mul_assoc, hPp_new_Z, mul_assoc, hPp_new_Za, ← mul_assoc]
    · rw [← mul_assoc, hPp_new_Za, mul_assoc, hPp_new_Z, ← mul_assoc]
  -- `Pp_new * Z₁` is exact `su(2)` and has `‖[Pp_new * Z₁, (Pp_new * Z₁)†]‖ = m / 2`!
  have hPp_new_su2 : opBracketC (opBracketC (Pp_new * Z₁) ((Pp_new * Z₁)†)) (Pp_new * Z₁) = Pp_new * Z₁ := by
    have hPsL_su2 : opBracketC (opBracketC (PsL * Z₁) ((PsL * Z₁)†)) (PsL * Z₁) = PsL * Z₁ := by
      have h1 : PsL * Z₁ = liftFromProjRange (P_S * Zr₁) := by
        rw [liftFromProjRange_mul hPrem₁_id, liftFromProjRange_restrict, ← mul_assoc,
          liftFromProjRange_mul_right hPrem₁_id]
      rw [h1]; dsimp [opBracketC]
      rw [liftFromProjRange_adjoint hPrem₁_id hPrem₁_sa, ← liftFromProjRange_mul hPrem₁_id,
        ← liftFromProjRange_mul hPrem₁_id]
      have hsub1 : liftFromProjRange (P_S * Zr₁ * (P_S * Zr₁)†) - liftFromProjRange ((P_S * Zr₁)† * (P_S * Zr₁)) =
          liftFromProjRange (P_S * Zr₁ * (P_S * Zr₁)† - (P_S * Zr₁)† * (P_S * Zr₁)) := by
        apply ContinuousLinearMap.ext; intro v; simp [liftFromProjRange]
      rw [hsub1, ← liftFromProjRange_mul hPrem₁_id, ← liftFromProjRange_mul hPrem₁_id]
      have hsub2 : liftFromProjRange ((P_S * Zr₁ * (P_S * Zr₁)† - (P_S * Zr₁)† * (P_S * Zr₁)) * (P_S * Zr₁)) -
          liftFromProjRange ((P_S * Zr₁) * (P_S * Zr₁ * (P_S * Zr₁)† - (P_S * Zr₁)† * (P_S * Zr₁))) =
          liftFromProjRange (opBracketC (opBracketC (P_S * Zr₁) ((P_S * Zr₁)†)) (P_S * Zr₁)) := by
        apply ContinuousLinearMap.ext; intro v; simp [liftFromProjRange, opBracketC]
      rw [hsub2, hPS_su2]
    -- Orthogonal decomposition `Pp_new * Z₁ = Pp₁ * Z₁ + PsL * Z₁`!
    have hPsL_Za : PsL * Z₁† = Z₁† * PsL := by
      have := congrArg ContinuousLinearMap.adjoint hPsL_Z
      rw [adjoint_mul_eq, adjoint_mul_eq, hPsL_sa] at this; exact this.symm
    have hc0 : (Pp₁ * Z₁) * (PsL * Z₁) = 0 := by
      rw [hPp₁_Z, mul_assoc Z₁ Pp₁, ← mul_assoc Pp₁ PsL, hPpPs, zero_mul, mul_zero]
    have hc5 : (PsL * Z₁) * (Pp₁ * Z₁) = 0 := by
      rw [hPsL_Z, mul_assoc Z₁ PsL, ← mul_assoc PsL Pp₁, hPsPp, zero_mul, mul_zero]
    have hc1 : (Pp₁ * Z₁) * (PsL * Z₁)† = 0 := by
      rw [adjoint_mul_eq, hPsL_sa, show Pp₁ * Z₁ * (Z₁† * PsL) = Z₁ * Z₁† * (Pp₁ * PsL) by
        rw [hPp₁_Z, mul_assoc Z₁ Pp₁ (Z₁† * PsL), ← mul_assoc Pp₁ (Z₁†) PsL, hPp₁_Za,
          mul_assoc (Z₁†) Pp₁ PsL, ← mul_assoc Z₁ (Z₁†) (Pp₁ * PsL)],
        hPpPs, mul_zero]
    have hc2 : (PsL * Z₁) * (Pp₁ * Z₁)† = 0 := by
      rw [adjoint_mul_eq, hPp₁_sa, show PsL * Z₁ * (Z₁† * Pp₁) = Z₁ * Z₁† * (PsL * Pp₁) by
        rw [hPsL_Z, mul_assoc Z₁ PsL (Z₁† * Pp₁), ← mul_assoc PsL (Z₁†) Pp₁, hPsL_Za,
          mul_assoc (Z₁†) PsL Pp₁, ← mul_assoc Z₁ (Z₁†) (PsL * Pp₁)],
        hPsPp, mul_zero]
    have hc3 : (Pp₁ * Z₁)† * (PsL * Z₁) = 0 := by
      rw [adjoint_mul_eq, hPp₁_sa, mul_assoc (Z₁†) Pp₁, ← mul_assoc Pp₁ PsL, hPpPs, zero_mul, mul_zero]
    have hc4 : (PsL * Z₁)† * (Pp₁ * Z₁) = 0 := by
      rw [adjoint_mul_eq, hPsL_sa, mul_assoc (Z₁†) PsL, ← mul_assoc PsL Pp₁, hPsPp, zero_mul, mul_zero]
    have hH_add : opBracketC (Pp_new * Z₁) ((Pp_new * Z₁)†) =
        opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†) + opBracketC (PsL * Z₁) ((PsL * Z₁)†) := by
      dsimp [Pp_new]; rw [add_mul, map_add]
      exact opBracketC_add_of_ortho hc1 hc2 hc3 hc4
    rw [hH_add]
    have hd1 : opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†) * (PsL * Z₁) = 0 := by
      dsimp [opBracketC]; rw [sub_mul, mul_assoc, hc3, mul_zero, mul_assoc, hc0, mul_zero, sub_self]
    have hd2 : (PsL * Z₁) * opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†) = 0 := by
      dsimp [opBracketC]; rw [mul_sub, ← mul_assoc, hc5, zero_mul, ← mul_assoc, hc2, zero_mul, sub_self]
    have hd3 : opBracketC (PsL * Z₁) ((PsL * Z₁)†) * (Pp₁ * Z₁) = 0 := by
      dsimp [opBracketC]; rw [sub_mul, mul_assoc, hc4, mul_zero, mul_assoc, hc5, mul_zero, sub_self]
    have hd4 : (Pp₁ * Z₁) * opBracketC (PsL * Z₁) ((PsL * Z₁)†) = 0 := by
      dsimp [opBracketC]; rw [mul_sub, ← mul_assoc, hc0, zero_mul, ← mul_assoc, hc1, zero_mul, sub_self]
    have htot := opBracketC_add_of_ortho hd1 hd3 hd4 hd2
    change opBracketC _ (Pp₁ * Z₁ + PsL * Z₁) = Pp₁ * Z₁ + PsL * Z₁
    rw [htot, hPp₁_su2, hPsL_su2]
  have hPp_new_norm : ‖opBracketC (Pp_new * Z₁) ((Pp_new * Z₁)†)‖ = (m : ℝ) / 2 := by
    have hPsL_Za : PsL * Z₁† = Z₁† * PsL := by
      have := congrArg ContinuousLinearMap.adjoint hPsL_Z
      rw [adjoint_mul_eq, adjoint_mul_eq, hPsL_sa] at this; exact this.symm
    have hPsL_H₁_eq : opBracketC (PsL * Z₁) ((PsL * Z₁)†) = PsL * H₁ :=
      opBracketC_proj_mul hPsL_id hPsL_sa hPsL_Z hPsL_Za
    have hPsL_H_norm : ‖opBracketC (PsL * Z₁) ((PsL * Z₁)†)‖ ≤ (m : ℝ) / 2 := by
      have h2 : PsL * H₁ = liftFromProjRange (P_S * Hr₁) := by
        rw [hHr₁_eq, liftFromProjRange_mul hPrem₁_id, liftFromProjRange_restrict,
          ← mul_assoc, liftFromProjRange_mul_right hPrem₁_id]
      rw [hPsL_H₁_eq, h2]
      have hPS_le1 : ‖P_S‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound P_S zero_le_one fun v => by
        rw [one_mul]
        have hsq : ‖P_S v‖ ^ 2 = RCLike.re ⟪P_S v, v⟫_ℂ := by
          calc ‖P_S v‖ ^ 2 = RCLike.re ⟪P_S v, P_S v⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
            _ = RCLike.re ⟪P_S (P_S v), v⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hPS_sa]
            _ = RCLike.re ⟪P_S v, v⟫_ℂ := by rw [show P_S (P_S v) = P_S v from DFunLike.congr_fun hPS_id v]
        have hre : RCLike.re ⟪P_S v, v⟫_ℂ ≤ ‖P_S v‖ * ‖v‖ :=
          (RCLike.re_le_norm _).trans (norm_inner_le_norm _ v)
        nlinarith [norm_nonneg (P_S v), norm_nonneg v]
      have hPrem₁_le1 : ‖Prem₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound Prem₁ zero_le_one fun v => by
        rw [one_mul]
        have hsq : ‖Prem₁ v‖ ^ 2 = RCLike.re ⟪Prem₁ v, v⟫_ℂ := by
          calc ‖Prem₁ v‖ ^ 2 = RCLike.re ⟪Prem₁ v, Prem₁ v⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
            _ = RCLike.re ⟪Prem₁ (Prem₁ v), v⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hPrem₁_sa]
            _ = RCLike.re ⟪Prem₁ v, v⟫_ℂ := by rw [show Prem₁ (Prem₁ v) = Prem₁ v from DFunLike.congr_fun hPrem₁_id v]
        have hre : RCLike.re ⟪Prem₁ v, v⟫_ℂ ≤ ‖Prem₁ v‖ * ‖v‖ :=
          (RCLike.re_le_norm _).trans (norm_inner_le_norm _ v)
        nlinarith [norm_nonneg (Prem₁ v), norm_nonneg v]
      have hlift_le : ‖liftFromProjRange (P_S * Hr₁)‖ ≤ ‖P_S * Hr₁‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
          ((P_S * Hr₁).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((Prem₁.le_opNorm v).trans
              (mul_le_of_le_one_left (norm_nonneg v) hPrem₁_le1)) (norm_nonneg _))
      have hHr_m : ‖Hr₁‖ ≤ (m : ℝ) / 2 := hHr₁_le.trans (by
        have : ((r' + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hrm; linarith)
      have hm1 : ‖P_S * Hr₁‖ ≤ ‖P_S‖ * ‖Hr₁‖ := ContinuousLinearMap.opNorm_comp_le P_S Hr₁
      have hm2' : ‖P_S‖ * ‖Hr₁‖ ≤ 1 * ‖Hr₁‖ :=
        mul_le_mul_of_nonneg_right hPS_le1 (ContinuousLinearMap.opNorm_nonneg Hr₁)
      linarith
    -- Split `r' + 1 < m` vs `r' + 1 = m`!
    have hPp₁_H₁_eq : opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†) = Pp₁ * H₁ :=
      opBracketC_proj_mul hPp₁_id hPp₁_sa hPp₁_Z hPp₁_Za
    have hH_add : opBracketC (Pp_new * Z₁) ((Pp_new * Z₁)†) =
        opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†) + opBracketC (PsL * Z₁) ((PsL * Z₁)†) := by
      rw [opBracketC_proj_mul hPp_new_id hPp_new_sa hPp_new_Z hPp_new_Za, hPp₁_H₁_eq, hPsL_H₁_eq]
      dsimp [Pp_new]; rw [add_mul]
    rcases eq_or_lt_of_le hrm with heq | hlt
    · -- At `r' + 1 = m`: `Pp₁ = 0`, `‖Hr₁‖ = m / 2`, and `P_S` contains the `±m/2` eigenvector!
      obtain ⟨hPp₁0, hH₁_ge⟩ := hcond.2 heq
      have hHr₁_eq_m : ‖Hr₁‖ = (m : ℝ) / 2 := by
        have hH₁_eq_Hr : ‖H₁‖ = ‖Hr₁‖ := by
          rw [hH₁_norm, hPp₁0, zero_mul, show opBracketC (0 : Hc H →L[ℂ] Hc H) (0†) = 0 by simp [opBracketC],
            norm_zero, max_eq_right (ContinuousLinearMap.opNorm_nonneg Hr₁)]
        rw [hH₁_eq_Hr] at hH₁_ge
        have hle' : ‖Hr₁‖ ≤ (m : ℝ) / 2 := by rw [← heq]; exact hHr₁_le
        linarith
      obtain ⟨w, hw_ne, hw_eig⟩ := hHr₁_eig
      rw [hHr₁_eq_m] at hw_eig
      -- `(1 - P_S) w` is a `±m/2` eigenvector in `ker P_S`, hence `0`, so `P_S w = w`!
      have hPSw : P_S w = w := by
        have h1w : (1 - P_S) w = 0 := by
          refine hPS_ker ((1 - P_S) w) (by
            change (P_S * (1 - P_S)) w = 0; rw [mul_sub, mul_one, hPS_id, sub_self]; simp) ?_
          have hcomm1 : (1 - P_S) * Hr₁ = Hr₁ * (1 - P_S) := by
            rw [sub_mul, mul_sub, one_mul, mul_one, hPS_Hr]
          have hcast : ((r' + 1 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 := by rw [heq]
          rw [hcast]
          rcases hw_eig with hpos | hneg
          · left; change Hr₁ ((1 - P_S) w) = _; rw [← mul_apply_eq_comp, ← hcomm1,
              mul_apply_eq_comp, hpos, map_smul]
          · right; change Hr₁ ((1 - P_S) w) = _; rw [← mul_apply_eq_comp, ← hcomm1,
              mul_apply_eq_comp, hneg, map_smul]
        change w - P_S w = 0 at h1w
        exact (sub_eq_zero.1 h1w).symm
      have hPp_new_eq : Pp_new = PsL := by dsimp [Pp_new]; rw [hPp₁0, zero_add]
      rw [hPp_new_eq]
      apply le_antisymm hPsL_H_norm
      have hPs_ge : (m : ℝ) / 2 ≤ ‖opBracketC (PsL * Z₁) ((PsL * Z₁)†)‖ := by
        have hPsH : opBracketC (PsL * Z₁) ((PsL * Z₁)†) = liftFromProjRange (P_S * Hr₁) := by
          rw [hPsL_H₁_eq, hHr₁_eq, liftFromProjRange_mul hPrem₁_id, liftFromProjRange_restrict,
            ← mul_assoc, liftFromProjRange_mul_right hPrem₁_id]
        rw [hPsH]
        have hw_norm_pos : 0 < ‖w.1‖ := norm_pos_iff.2 (fun h => hw_ne (Subtype.ext h))
        have hPremw : Prem₁ w.1 = w.1 := by obtain ⟨x, hx⟩ := w.2; rw [← hx]; exact DFunLike.congr_fun hPrem₁_id x
        have hval : liftFromProjRange (P_S * Hr₁) w.1 = ((Hr₁ w).1) := by
          change (P_S (Hr₁ ⟨Prem₁ w.1, _⟩)).1 = (Hr₁ w).1
          have hEqw : (⟨Prem₁ w.1, ⟨w.1, rfl⟩⟩ : projRange Prem₁) = w := Subtype.ext hPremw
          rw [hEqw, ← mul_apply_eq_comp, hPS_Hr, mul_apply_eq_comp, hPSw]
        have hnorm_img : ‖liftFromProjRange (P_S * Hr₁) w.1‖ = ((m : ℝ) / 2) * ‖w.1‖ := by
          rw [hval]
          rcases hw_eig with hpos | hneg
          · rw [hpos]; change ‖(((m : ℝ) / 2 : ℝ) : ℂ) • w.1‖ = _
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          · rw [hneg]; change ‖(-(((m : ℝ) / 2 : ℝ) : ℂ)) • w.1‖ = _
            rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hle := (liftFromProjRange (P_S * Hr₁)).le_opNorm w.1
        rw [hnorm_img] at hle
        exact le_of_mul_le_mul_right hle hw_norm_pos
      exact hPs_ge
    · -- At `r' + 1 < m`: `‖[Pp₁ * Z₁, ...]‖ = m / 2` and `‖[PsL * Z₁, ...]‖ ≤ m / 2`!
      rw [hH_add, norm_add_orthProj_eq_max hPp₁_id hPp₁_sa
        (by rw [hPp₁_H₁_eq, ← mul_assoc, hPp₁_id])
        (by rw [hPp₁_H₁_eq, hPp₁_H₁, mul_assoc, hPp₁_id, ← hPp₁_H₁])
        (by rw [hPsL_H₁_eq]; change Prem₁ * (PsL * H₁) = PsL * H₁; rw [← mul_assoc, liftFromProjRange_mul_left hPrem₁_id])
        (by rw [hPsL_H₁_eq]; change (PsL * H₁) * Prem₁ = PsL * H₁; rw [mul_assoc, ← hPrem₁_H₁, ← mul_assoc, liftFromProjRange_mul_right hPrem₁_id]),
        hcond.1 hlt, max_eq_left hPsL_H_norm]
  have hPp_new_ne : Pp_new * Z₁ ≠ 0 := by
    intro h0; rw [h0, show opBracketC (0 : Hc H →L[ℂ] Hc H) (0†) = 0 by simp [opBracketC],
      norm_zero] at hPp_new_norm; linarith
  -- **WOT mean-ergodic projection preserving the complexified algebra (`r' + 1 → r'`):**
  obtain ⟨X₁, hX₁, Y₁, hY₁, hZ₁_form⟩ := complexifyLieSubmodule_real_form hZ₁_kC
  obtain ⟨H₁_real, hH₁_real_k, hH₁_real_eq⟩ := commutator_real_part_mem (hk_skew) (hk_lie) hZ₁_kC
  have hPp_new_eig : opBracketC H₁ (Pp_new * Z₁) = Pp_new * Z₁ := by
    have h1 : opBracketC (Pp_new * Z₁) ((Pp_new * Z₁)†) = Pp_new * H₁ :=
      opBracketC_proj_mul hPp_new_id hPp_new_sa hPp_new_Z hPp_new_Za
    conv_rhs => rw [← hPp_new_su2, h1]
    dsimp [opBracketC]; congr 1
    · rw [mul_assoc Pp_new H₁, ← mul_assoc H₁ Pp_new, ← hPp_new_H₁, mul_assoc Pp_new H₁,
        ← mul_assoc Pp_new Pp_new, hPp_new_id, ← mul_assoc, hPp_new_H₁, mul_assoc]
    · rw [← mul_assoc (Pp_new * Z₁) Pp_new H₁, mul_assoc Pp_new Z₁ Pp_new, ← hPp_new_Z,
        ← mul_assoc Pp_new Pp_new Z₁, hPp_new_id]
  obtain ⟨X_erg, Y_erg, hX_erg, hY_erg, hbr_erg, hPp_erg_l, hPp_erg_r⟩ :=
    wot_mean_ergodic_projection (hk_wot) (hk_skew) (hk_lie)
      hX₁ hY₁ hH₁_real_k hPp_new_sa
      (by rw [← hH₁_real_eq]; exact hPp_new_H₁)
      (by rw [← hZ₁_form]; exact hPp_new_Z)
      (by rw [← hH₁_real_eq, ← hZ₁_form]; exact hPp_new_eig)
  set Z_erg : Hc H →L[ℂ] Hc H :=
    (1 / 2 : ℂ) • (Hc.opC X_erg - Complex.I • Hc.opC Y_erg)
  have hZ_erg_kC : Z_erg ∈ complexifyLieSubmodule k :=
    real_form_mem_complexifyLieSubmodule hX_erg hY_erg
  rw [← hH₁_real_eq] at hbr_erg
  rw [← hZ₁_form] at hPp_erg_l hPp_erg_r
  have hPp_new_Zerg : Pp_new * Z_erg = Z_erg * Pp_new := by
    rw [hPp_erg_l, hPp_erg_r, hPp_new_Z]
  have hPp_new_Zerg_a : Pp_new * Z_erg† = Z_erg† * Pp_new := by
    have := congrArg ContinuousLinearMap.adjoint hPp_new_Zerg
    rw [adjoint_mul_eq, adjoint_mul_eq, hPp_new_sa] at this; exact this.symm
  -- Build the `r'`-step `OrthoGrading` on `projRange (1 - Pp_new)` using `exists_orthoGrading_of_bracket_eq`!
  set Prem_new : Hc H →L[ℂ] Hc H := 1 - Pp_new
  have hPrem_new_id : Prem_new * Prem_new = Prem_new := by
    dsimp [Prem_new]; rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hPp_new_id]; abel
  have hPrem_new_sa : Prem_new† = Prem_new := by dsimp [Prem_new]; rw [map_sub, adjoint_one_eq, hPp_new_sa]
  have hPrem_new_H₁ : Prem_new * H₁ = H₁ * Prem_new := by
    dsimp [Prem_new]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp_new_H₁]
  have hPrem_new_Zerg : Prem_new * Z_erg = Z_erg * Prem_new := by
    dsimp [Prem_new]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp_new_Zerg]
  have : CompleteSpace (projRange Prem_new) := (isClosed_projRange hPrem_new_id).completeSpace_coe
  set H_rem_new : projRange Prem_new →L[ℂ] projRange Prem_new := restrictToProjRange H₁ hPrem_new_H₁
  set Z_rem_new : projRange Prem_new →L[ℂ] projRange Prem_new := restrictToProjRange Z_erg hPrem_new_Zerg
  have hH_rem_new_sa : H_rem_new† = H_rem_new := by
    rw [restrictToProjRange_adjoint hPrem_new_id hPrem_new_sa hPrem_new_H₁ (by rwa [hH₁_sa])]
    apply ContinuousLinearMap.ext; intro v; apply Subtype.ext; exact DFunLike.congr_fun hH₁_sa v.1
  have hH_rem_new_br : opBracketC H_rem_new Z_rem_new = Z_rem_new := by
    apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
    exact DFunLike.congr_fun hbr_erg v.1
  -- Every `v ∈ projRange Prem_new` also lies in `projRange Prem₁` and in `ker P_S`!
  have hP1Pn : Prem₁ * Prem_new = Prem_new := by
    dsimp [Prem₁, Prem_new, Pp_new]
    rw [mul_sub, mul_one, sub_mul, one_mul, mul_add, hPp₁_id, hPpPs]; abel
  have hPrem_new_sub : ∀ v : projRange Prem_new, v.1 ∈ projRange Prem₁ := fun v => by
    obtain ⟨w, hw⟩ := v.2
    have hPnv : Prem_new v.1 = v.1 := by rw [← hw]; exact DFunLike.congr_fun hPrem_new_id w
    refine ⟨v.1, ?_⟩
    calc Prem₁ v.1 = Prem₁ (Prem_new v.1) := by rw [hPnv]
      _ = (Prem₁ * Prem_new) v.1 := rfl
      _ = Prem_new v.1 := DFunLike.congr_fun hP1Pn v.1
      _ = v.1 := hPnv
  have hPrem_new_le : ∀ v : projRange Prem_new, v.1 ∈ projRange Prem₁ ∧
      P_S ⟨v.1, hPrem_new_sub v⟩ = 0 := by
    intro v
    obtain ⟨w, hw⟩ := v.2
    have hPnv : Prem_new v.1 = v.1 := by rw [← hw]; exact DFunLike.congr_fun hPrem_new_id w
    have hv_in₁ : v.1 ∈ projRange Prem₁ := hPrem_new_sub v
    refine ⟨hv_in₁, ?_⟩
    apply Subtype.ext
    have hPsPn : PsL * Prem_new = 0 := by
      dsimp [Prem_new, Pp_new]; rw [mul_sub, mul_one, mul_add, hPsPp, hPsL_id, zero_add, sub_self]
    have h0 : PsL v.1 = 0 := by
      calc PsL v.1 = PsL (Prem_new v.1) := by rw [hPnv]
        _ = (PsL * Prem_new) v.1 := rfl
        _ = 0 := by rw [hPsPn]; rfl
    have hP1v : Prem₁ v.1 = v.1 := by
      calc Prem₁ v.1 = Prem₁ (Prem_new v.1) := by rw [hPnv]
        _ = (Prem₁ * Prem_new) v.1 := rfl
        _ = Prem_new v.1 := DFunLike.congr_fun hP1Pn v.1
        _ = v.1 := hPnv
    change (P_S ⟨v.1, hv_in₁⟩).1 = 0
    have hEq : (⟨Prem₁ v.1, ⟨v.1, rfl⟩⟩ : projRange Prem₁) = ⟨v.1, hv_in₁⟩ := Subtype.ext hP1v
    rw [← hEq]; exact h0
  have hH_rem_new_norm : ‖H_rem_new‖ ≤ ((r' + 1 : ℕ) : ℝ) / 2 := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_)
    have hv1 := (hPrem_new_le v).1
    have hval : (H_rem_new v).1 = (Hr₁ ⟨v.1, hv1⟩).1 := by
      rw [hHr₁_eq]; rfl
    change ‖(H_rem_new v).1‖ ≤ _
    rw [hval]
    exact ((Hr₁.le_opNorm ⟨v.1, hv1⟩).trans (mul_le_mul_of_nonneg_right hHr₁_le (norm_nonneg _)))
  have hG_next : ∃ G_next : OrthoGrading (projRange Prem_new) r', G_next.IsSuperdiag Z_rem_new :=
    exists_orthoGrading_of_bracket_eq hArv hSpecProj hH_rem_new_sa hH_rem_new_br
      (r := r') (a₀ := ((r' + 1 : ℕ) : ℝ) / 2)
      (fun v hv => by
        -- Every `c < (r' + 1) / 2` has `Q v = 0`, so `Re⟪H_rem_new v, v⟫ ≥ ((r' + 1) / 2) ‖v‖^2`,
        -- forcing `H_rem_new v = ((r' + 1) / 2) • v`, hence `v = 0` by `hPS_ker`!
        have hge : (((r' + 1 : ℕ) : ℝ) / 2) * ‖v‖ ^ 2 ≤ RCLike.re ⟪H_rem_new v, v⟫_ℂ := by
          refine le_of_forall_pos_le_add fun ε hε => ?_
          set c : ℝ := ((r' + 1 : ℕ) : ℝ) / 2 - ε / (‖v‖ ^ 2 + 1)
          have hc_lt : c < ((r' + 1 : ℕ) : ℝ) / 2 := sub_lt_self _ (by positivity)
          obtain ⟨Q, hQ_id, hQ_sa, hQ_comm, hQ_le, hQ_ge⟩ :=
            hSpecProj ℂ (projRange Prem_new) H_rem_new hH_rem_new_sa c
          have hQv0 : Q v = 0 := hv c Q hc_lt hQ_id hQ_sa hQ_comm hQ_le hQ_ge
          have h1Qv : (1 - Q) v = v := by change v - Q v = v; rw [hQv0, sub_zero]
          have h1 := hQ_ge v; rw [h1Qv] at h1
          have h2 : (ε / (‖v‖ ^ 2 + 1)) * ‖v‖ ^ 2 ≤ ε := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < ‖v‖ ^ 2 + 1)]
            nlinarith [sq_nonneg ‖v‖]
          calc (((r' + 1 : ℕ) : ℝ) / 2) * ‖v‖ ^ 2
              = c * ‖v‖ ^ 2 + (ε / (‖v‖ ^ 2 + 1)) * ‖v‖ ^ 2 := by dsimp [c]; ring
            _ ≤ RCLike.re ⟪H_rem_new v, v⟫_ℂ + ε := add_le_add h1 h2
        have heig : H_rem_new v = ((((r' + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) • v := by
          apply sub_eq_zero.1; apply norm_eq_zero.1; apply sq_eq_zero_iff.1
          apply le_antisymm _ (sq_nonneg _)
          have hnorm_sq : ‖H_rem_new v - ((((r' + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) • v‖ ^ 2 =
              ‖H_rem_new v‖ ^ 2 - 2 * (((r' + 1 : ℕ) : ℝ) / 2) * RCLike.re ⟪H_rem_new v, v⟫_ℂ +
                (((r' + 1 : ℕ) : ℝ) / 2) ^ 2 * ‖v‖ ^ 2 := by
            rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by positivity : (0 : ℝ) < ((r' + 1 : ℕ) : ℝ) / 2), mul_pow,
              inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul, RCLike.re_to_complex]; ring
          have hHv : ‖H_rem_new v‖ ^ 2 ≤ (((r' + 1 : ℕ) : ℝ) / 2) ^ 2 * ‖v‖ ^ 2 := by
            have h1 := (H_rem_new.le_opNorm v).trans (mul_le_mul_of_nonneg_right hH_rem_new_norm (norm_nonneg v))
            simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
          rw [hnorm_sq]; nlinarith [show (0 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) / 2 by positivity]
        have hv_in₁ := (hPrem_new_le v).1
        have hker := hPS_ker ⟨v.1, hv_in₁⟩ (hPrem_new_le v).2 (Or.inl (by
          apply Subtype.ext; change (Hr₁ ⟨v.1, hv_in₁⟩).1 = _
          rw [hHr₁_eq]; exact congrArg (Subtype.val : projRange Prem_new → Hc H) heig))
        exact Subtype.ext (congrArg (Subtype.val : projRange Prem₁ → Hc H) hker))
      (fun v => by
        have hEq : ((r' + 1 : ℕ) : ℝ) / 2 - ((r' + 1 : ℕ) : ℝ) = -(((r' + 1 : ℕ) : ℝ) / 2) := by ring
        rw [hEq]
        have h1 : |RCLike.re ⟪H_rem_new v, v⟫_ℂ| ≤ (((r' + 1 : ℕ) : ℝ) / 2) * ‖v‖ ^ 2 := by
          calc |RCLike.re ⟪H_rem_new v, v⟫_ℂ| ≤ ‖⟪H_rem_new v, v⟫_ℂ‖ := RCLike.abs_re_le_norm _
            _ ≤ ‖H_rem_new v‖ * ‖v‖ := norm_inner_le_norm _ _
            _ ≤ (‖H_rem_new‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (H_rem_new.le_opNorm v) (norm_nonneg v)
            _ ≤ ((((r' + 1 : ℕ) : ℝ) / 2) * ‖v‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH_rem_new_norm (norm_nonneg v)) (norm_nonneg v)
            _ = (((r' + 1 : ℕ) : ℝ) / 2) * ‖v‖ ^ 2 := by ring
        linarith [(abs_le.1 h1).1])
  exact ⟨Z_erg, Pp_new, hZ_erg_kC, hPp_new_id, hPp_new_sa, hPp_new_Zerg, hPp_new_Zerg_a,
    by rw [hPp_erg_l]; exact hPp_new_su2,
    by rw [hPp_erg_l]; exact hPp_new_ne,
    by rw [hPp_erg_l]; exact hPp_new_norm,
    hG_next⟩

set_option maxHeartbeats 3200000 in
private theorem universal_su2_peel_lift
    (hSinclair : SinclairSpectralRadius.{u})
    (hArv : ArvesonSpectralSubspaceAdditivity.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    {S : Type*}
    (H : S → Type u)
    [∀ s, NormedAddCommGroup (H s)]
    [∀ s, InnerProductSpace ℝ (H s)]
    [∀ s, CompleteSpace (H s)]
    (k : ∀ s, Submodule ℝ (H s →L[ℝ] H s))
    (hk_wot : ∀ s (U : Ultrafilter ℕ) (B : ℕ → H s →L[ℝ] H s) (T : H s →L[ℝ] H s),
      (∀ n, B n ∈ k s) →
      (∀ u v : H s, Tendsto (fun n => ⟪B n u, v⟫_ℝ) (U : Filter ℕ) (𝓝 ⟪T u, v⟫_ℝ)) → T ∈ k s)
    (hk_closed : ∀ s, IsClosed (k s : Set (H s →L[ℝ] H s)))
    (hk_skew : ∀ s, ∀ B ∈ k s, B† = -B)
    (hk_lie : ∀ s, ∀ B ∈ k s, ∀ C ∈ k s, opBracket B C ∈ k s)
    (hExt : ∀ (s : S) (𝒰 : Ultrafilter ℕ), (𝒰 : Filter ℕ) ≤ atTop →
      ∃ (s' : S) (e : BanachUltrapower (H s) 𝒰 ≃ₗᵢ[ℝ] H s'),
        ∀ (B : ℕ → H s →L[ℝ] H s) (hB : ∃ C, 0 ≤ C ∧ ∀ n, ‖B n‖ ≤ C),
          (∀ n, B n ∈ k s) → conjRealIso e (BanachUltrapower.ultraCLM (𝒰 := 𝒰) B hB) ∈ k s')
    (hlift_kC : ∀ (s s' : S) (𝒰 : Ultrafilter ℕ) (e : BanachUltrapower (H s) 𝒰 ≃ₗᵢ[ℝ] H s')
      (_he : ∀ (B : ℕ → H s →L[ℝ] H s) (hB : ∃ C, 0 ≤ C ∧ ∀ n, ‖B n‖ ≤ C),
        (∀ n, B n ∈ k s) → conjRealIso e (BanachUltrapower.ultraCLM (𝒰 := 𝒰) B hB) ∈ k s')
      (Zn : ℕ → Hc (H s) →L[ℂ] Hc (H s)) (hZn : ∃ C, 0 ≤ C ∧ ∀ n, ‖Zn n‖ ≤ C),
      (∀ n, Zn n ∈ complexifyLieSubmodule (k s)) →
      letI := ultrapowerInnerProductSpace (H := H s) 𝒰
      conjComplexIso e (ultraCLMC 𝒰 Zn hZn) ∈ complexifyLieSubmodule (k s'))
    {m r' : ℕ} (hm2 : 2 ≤ m) (hr'0 : r' ≠ 0) (hrm : r' + 1 ≤ m)
    (hfinish_prev : ∀ s : S,
      (∃ A ∈ k s, ∃ B ∈ k s, (2 / (m : ℝ)) * ‖A‖ * ‖B‖ < ‖opBracket A B‖) →
      ∃ (sN : S) (J₁ J₂ J₃ : H sN →L[ℝ] H sN),
        J₁ ∈ k sN ∧ J₂ ∈ k sN ∧ J₃ ∈ k sN ∧ J₃ ≠ 0 ∧
        opBracket J₁ J₂ = J₃ ∧ opBracket J₂ J₃ = J₁ ∧ opBracket J₃ J₁ = J₂ ∧
        ‖J₃‖ ≤ (m : ℝ) / 2)
    (s : S)
    (hα_le : ∀ A ∈ k s, ∀ B ∈ k s, ‖opBracket A B‖ ≤ (2 / (m : ℝ)) * ‖A‖ * ‖B‖)
    {Z Pp : Hc (H s) →L[ℂ] Hc (H s)} (hZ_kC : Z ∈ complexifyLieSubmodule (k s))
    (hPp_id : Pp * Pp = Pp) (hPp_sa : Pp† = Pp)
    (hPp_Z : Pp * Z = Z * Pp) (hPp_Za : Pp * Z† = Z† * Pp)
    (hPp_su2 : opBracketC (opBracketC (Pp * Z) ((Pp * Z)†)) (Pp * Z) = Pp * Z)
    (hrm_cond : (r' + 1 < m → Pp * Z ≠ 0 ∧ ‖opBracketC (Pp * Z) ((Pp * Z)†)‖ = (m : ℝ) / 2) ∧
                (r' + 1 = m → Pp = 0 ∧ Z ≠ 0))
    (hG : letI : CompleteSpace (projRange ((1 : Hc (H s) →L[ℂ] Hc (H s)) - Pp)) :=
            (isClosed_projRange (by rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hPp_id]; abel)).completeSpace_coe
          ∃ G : OrthoGrading (projRange ((1 : Hc (H s) →L[ℂ] Hc (H s)) - Pp)) (r' + 1),
            G.IsSuperdiag (restrictToProjRange Z (by rw [sub_mul, mul_sub, one_mul, mul_one, hPp_Z]))) :
    (∃ (sN : S) (J₁ J₂ J₃ : H sN →L[ℝ] H sN),
      J₁ ∈ k sN ∧ J₂ ∈ k sN ∧ J₃ ∈ k sN ∧ J₃ ≠ 0 ∧
      opBracket J₁ J₂ = J₃ ∧ opBracket J₂ J₃ = J₁ ∧ opBracket J₃ J₁ = J₂ ∧
      ‖J₃‖ ≤ (m : ℝ) / 2) ∨
    (∃ (s_next : S)
       (_ : ∀ A ∈ k s_next, ∀ B ∈ k s_next, ‖opBracket A B‖ ≤ (2 / (m : ℝ)) * ‖A‖ * ‖B‖)
       (Z_erg Pp_new : Hc (H s_next) →L[ℂ] Hc (H s_next))
       (_ : Z_erg ∈ complexifyLieSubmodule (k s_next))
       (hPp_new_id : Pp_new * Pp_new = Pp_new) (_ : Pp_new† = Pp_new)
       (hPp_new_Zerg : Pp_new * Z_erg = Z_erg * Pp_new) (_ : Pp_new * Z_erg† = Z_erg† * Pp_new),
       opBracketC (opBracketC (Pp_new * Z_erg) ((Pp_new * Z_erg)†)) (Pp_new * Z_erg) = Pp_new * Z_erg ∧
       Pp_new * Z_erg ≠ 0 ∧ ‖opBracketC (Pp_new * Z_erg) ((Pp_new * Z_erg)†)‖ = (m : ℝ) / 2 ∧
       (letI : CompleteSpace (projRange ((1 : Hc (H s_next) →L[ℂ] Hc (H s_next)) - Pp_new)) :=
         (isClosed_projRange (by rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hPp_new_id]; abel)).completeSpace_coe
       ∃ G_next : OrthoGrading (projRange ((1 : Hc (H s_next) →L[ℂ] Hc (H s_next)) - Pp_new)) r',
         G_next.IsSuperdiag (restrictToProjRange Z_erg (by rw [sub_mul, mul_sub, one_mul, mul_one, hPp_new_Zerg])))) := by
  have hr1 : 1 ≤ r' + 1 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set Prem : Hc (H s) →L[ℂ] Hc (H s) := 1 - Pp
  have hPrem_id : Prem * Prem = Prem := by dsimp [Prem]; rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hPp_id]; abel
  have hPrem_sa : Prem† = Prem := by dsimp [Prem]; rw [map_sub, adjoint_one_eq, hPp_sa]
  have hPrem_Z : Prem * Z = Z * Prem := by dsimp [Prem]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp_Z]
  have hPrem_Za : Prem * Z† = Z† * Prem := by dsimp [Prem]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp_Za]
  have : CompleteSpace (projRange Prem) := (isClosed_projRange hPrem_id).completeSpace_coe
  obtain ⟨G, hG_sd⟩ := hG
  set Zr : projRange Prem →L[ℂ] projRange Prem := restrictToProjRange Z hPrem_Z
  have hZr_adj : Zr† = restrictToProjRange (Z†) hPrem_Za :=
    restrictToProjRange_adjoint hPrem_id hPrem_sa hPrem_Z hPrem_Za
  set Hr : projRange Prem →L[ℂ] projRange Prem := opBracketC Zr (Zr†)
  -- **Inductive peeling step `r = r' + 1 ≥ 2`:**
  have hr2 : 2 ≤ r' + 1 := by omega
  -- If `Zr = 0`, then `r' + 1 < m` and `Z = Pp * Z` is ALREADY exact `su(2)`!
  by_cases hZr0 : Zr = 0
  · have hlt_m : r' + 1 < m := by
      by_contra heq; have hEq : r' + 1 = m := by omega
      obtain ⟨hPp0, hZne⟩ := hrm_cond.2 hEq
      have hPrem1 : Prem = 1 := by dsimp [Prem]; rw [hPp0, sub_zero]
      have hPZ0 : Prem * Z = 0 := by
        have h := congrArg (liftFromProjRange (P := Prem)) hZr0
        rw [liftFromProjRange_restrict] at h; simpa [liftFromProjRange] using h
      rw [hPrem1, one_mul] at hPZ0; exact hZne hPZ0
    obtain ⟨hPpZ_ne, hHp_norm⟩ := hrm_cond.1 hlt_m
    have hZeq : Z = Pp * Z := by
      have hPZ0 : Prem * Z = 0 := by
        have h := congrArg (liftFromProjRange (P := Prem)) hZr0
        rw [liftFromProjRange_restrict] at h; simpa [liftFromProjRange] using h
      dsimp [Prem] at hPZ0; rw [sub_mul, one_mul, sub_eq_zero] at hPZ0; exact hPZ0
    obtain ⟨J₁, J₂, J₃, hJ₁, hJ₂, hJ₃, hJ₃_ne, hb1, hb2, hb3, hJ₃_norm⟩ :=
      su2_triple_of_exact_raising (hk_skew s) (hk_lie s) hZ_kC (hZeq ▸ hPpZ_ne) (by rwa [← hZeq] at hPp_su2)
    exact Or.inl ⟨s, J₁, J₂, J₃, hJ₁, hJ₂, hJ₃, hJ₃_ne, hb1, hb2, hb3, by rw [hJ₃_norm, hZeq, hHp_norm]⟩
  -- Otherwise `Zr ≠ 0`: run `graded_lie_flow_global` on `projRange Prem` with `W := ⊤`!
  obtain ⟨Zr_t, C₀, hC₀_gt1, hZr_0, -, hZr_sd, hZr_ne, hZr_deriv, hZr_box⟩ :=
    graded_lie_flow_global hr1 G (W := ⊤) isClosed_univ (fun _ _ => trivial) trivial hG_sd hZr0
  -- Lift to `Zt t := Pp * Z + liftFromProjRange (Zr_t t)` on `Hc (H s)`!
  let Zt : ℝ → Hc (H s) →L[ℂ] Hc (H s) := fun t => Pp * Z + liftFromProjRange (Zr_t t)
  have hZt_0 : Zt 0 = Z := by
    dsimp [Zt]; rw [hZr_0, liftFromProjRange_restrict]
    rw [sub_mul, one_mul]; abel
  have hZt_Pp : ∀ t, Pp * Zt t = Pp * Z ∧ Zt t * Pp = Pp * Z := fun t => by
    have hP_lift_l : Pp * liftFromProjRange (Zr_t t) = 0 := by
      rw [← liftFromProjRange_mul_left hPrem_id, ← mul_assoc]
      change (Pp * (1 - Pp)) * liftFromProjRange (Zr_t t) = 0
      rw [mul_sub, mul_one, hPp_id, sub_self, zero_mul]
    have hP_lift_r : liftFromProjRange (Zr_t t) * Pp = 0 := by
      rw [← liftFromProjRange_mul_right hPrem_id, mul_assoc]
      change liftFromProjRange (Zr_t t) * ((1 - Pp) * Pp) = 0
      rw [sub_mul, one_mul, hPp_id, sub_self, mul_zero]
    dsimp [Zt]
    exact ⟨by rw [mul_add, ← mul_assoc, hPp_id, hP_lift_l, add_zero],
           by rw [add_mul, mul_assoc, ← hPp_Z, ← mul_assoc, hPp_id, hP_lift_r, add_zero]⟩
  have hZt_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt Zt (Zt t - opBracketC (opBracketC (Zt t) ((Zt t)†)) (Zt t)) (Set.Ici 0) t := by
    intro t ht
    let liftL : (projRange Prem →L[ℂ] projRange Prem) →L[ℝ] (Hc (H s) →L[ℂ] Hc (H s)) :=
      LinearMap.mkContinuous
        { toFun := liftFromProjRange (P := Prem)
          map_add' := fun S₁ S₂ => by apply ContinuousLinearMap.ext; intro v; simp [liftFromProjRange]
          map_smul' := fun r S => by apply ContinuousLinearMap.ext; intro v; rfl }
        ‖Prem‖ fun S => ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg Prem) (norm_nonneg S)) fun v => by
          change ‖(S ⟨Prem v, ⟨v, rfl⟩⟩).1‖ ≤ ‖Prem‖ * ‖S‖ * ‖v‖
          calc ‖(S ⟨Prem v, ⟨v, rfl⟩⟩).1‖ ≤ ‖S‖ * ‖Prem v‖ := S.le_opNorm _
            _ ≤ ‖S‖ * (‖Prem‖ * ‖v‖) := mul_le_mul_of_nonneg_left (Prem.le_opNorm v) (norm_nonneg S)
            _ = ‖Prem‖ * ‖S‖ * ‖v‖ := by ring
    have hd := (hasDerivWithinAt_const t (Set.Ici 0) (Pp * Z)).add
      (liftL.hasFDerivAt.comp_hasDerivWithinAt t (hZr_deriv t ht))
    change HasDerivWithinAt ((fun _ => Pp * Z) + liftL ∘ Zr_t) _ _ _
    refine hd.congr_deriv ?_
    symm
    rw [zero_add]
    -- Show `Zt t - [[Zt t, (Zt t)†], Zt t] = liftFromProjRange (Zr_t t - [[Zr_t t, (Zr_t t)†], Zr_t t])`!
    have hcross1 : (Pp * Z) * (liftFromProjRange (Zr_t t))† = 0 := by
      rw [liftFromProjRange_adjoint hPrem_id hPrem_sa, ← liftFromProjRange_mul_left hPrem_id,
        ← mul_assoc (Pp * Z) Prem, hPp_Z, mul_assoc Z Pp Prem]
      change Z * (Pp * (1 - Pp)) * liftFromProjRange ((Zr_t t)†) = 0
      rw [mul_sub, mul_one, hPp_id, sub_self, mul_zero, zero_mul]
    have hcross2 : (liftFromProjRange (Zr_t t)) * (Pp * Z)† = 0 := by
      rw [adjoint_mul_eq, hPp_sa, ← liftFromProjRange_mul_right hPrem_id, mul_assoc _ Prem,
        ← mul_assoc Prem (Z†) Pp, hPrem_Za, mul_assoc (Z†) Prem Pp]
      change liftFromProjRange (Zr_t t) * (Z† * ((1 - Pp) * Pp)) = 0
      rw [sub_mul, one_mul, hPp_id, sub_self, mul_zero, mul_zero]
    have hcross3 : (Pp * Z)† * liftFromProjRange (Zr_t t) = 0 := by
      rw [adjoint_mul_eq, hPp_sa, ← liftFromProjRange_mul_left hPrem_id, ← mul_assoc (Z† * Pp),
        mul_assoc (Z†) Pp Prem]
      change Z† * (Pp * (1 - Pp)) * liftFromProjRange (Zr_t t) = 0
      rw [mul_sub, mul_one, hPp_id, sub_self, mul_zero, zero_mul]
    have hcross4 : (liftFromProjRange (Zr_t t))† * (Pp * Z) = 0 := by
      rw [liftFromProjRange_adjoint hPrem_id hPrem_sa, ← liftFromProjRange_mul_right hPrem_id,
        mul_assoc _ Prem, ← mul_assoc Prem Pp Z]
      change liftFromProjRange ((Zr_t t)†) * (((1 - Pp) * Pp) * Z) = 0
      rw [sub_mul, one_mul, hPp_id, sub_self, zero_mul, mul_zero]
    have hcross0 : (Pp * Z) * liftFromProjRange (Zr_t t) = 0 := by
      rw [← liftFromProjRange_mul_left hPrem_id, ← mul_assoc (Pp * Z) Prem, hPp_Z, mul_assoc Z Pp Prem]
      change Z * (Pp * (1 - Pp)) * liftFromProjRange (Zr_t t) = 0
      rw [mul_sub, mul_one, hPp_id, sub_self, mul_zero, zero_mul]
    have hcross5 : liftFromProjRange (Zr_t t) * (Pp * Z) = 0 := by
      rw [← liftFromProjRange_mul_right hPrem_id, mul_assoc _ Prem, ← mul_assoc Prem Pp]
      change liftFromProjRange (Zr_t t) * (((1 - Pp) * Pp) * Z) = 0
      rw [sub_mul, one_mul, hPp_id, sub_self, zero_mul, mul_zero]
    have hH_split : opBracketC (Zt t) ((Zt t)†) =
        opBracketC (Pp * Z) ((Pp * Z)†) + liftFromProjRange (opBracketC (Zr_t t) ((Zr_t t)†)) := by
      dsimp [Zt]
      rw [map_add, opBracketC_add_of_ortho hcross1 hcross2 hcross3 hcross4]
      congr 1
      dsimp [opBracketC]
      rw [liftFromProjRange_adjoint hPrem_id hPrem_sa, ← liftFromProjRange_mul hPrem_id,
        ← liftFromProjRange_mul hPrem_id]
      apply ContinuousLinearMap.ext; intro v; simp [liftFromProjRange]; rfl
    have hdb_split : opBracketC (opBracketC (Zt t) ((Zt t)†)) (Zt t) =
        Pp * Z + liftFromProjRange (opBracketC (opBracketC (Zr_t t) ((Zr_t t)†)) (Zr_t t)) := by
      rw [hH_split]
      have hHp_Prem : opBracketC (Pp * Z) ((Pp * Z)†) * liftFromProjRange (Zr_t t) = 0 := by
        dsimp [opBracketC]; rw [sub_mul, mul_assoc, hcross3, mul_zero, mul_assoc, hcross0, mul_zero, sub_self]
      have hPrem_Hp : liftFromProjRange (Zr_t t) * opBracketC (Pp * Z) ((Pp * Z)†) = 0 := by
        dsimp [opBracketC]; rw [mul_sub, ← mul_assoc, hcross5, zero_mul, ← mul_assoc, hcross2, zero_mul, sub_self]
      have hHr_Pp : liftFromProjRange (opBracketC (Zr_t t) ((Zr_t t)†)) * (Pp * Z) = 0 := by
        rw [← liftFromProjRange_mul_right hPrem_id, mul_assoc _ Prem, ← mul_assoc Prem Pp]
        change liftFromProjRange _ * (((1 - Pp) * Pp) * Z) = 0
        rw [sub_mul, one_mul, hPp_id, sub_self, zero_mul, mul_zero]
      have hPp_Hr : (Pp * Z) * liftFromProjRange (opBracketC (Zr_t t) ((Zr_t t)†)) = 0 := by
        rw [← liftFromProjRange_mul_left hPrem_id, ← mul_assoc (Pp * Z) Prem, hPp_Z, mul_assoc Z Pp Prem]
        change Z * (Pp * (1 - Pp)) * liftFromProjRange _ = 0
        rw [mul_sub, mul_one, hPp_id, sub_self, mul_zero, zero_mul]
      have h1 := opBracketC_add_of_ortho hHp_Prem hHr_Pp hPp_Hr hPrem_Hp
      have h2 : opBracketC (liftFromProjRange (opBracketC (Zr_t t) ((Zr_t t)†))) (liftFromProjRange (Zr_t t)) =
          liftFromProjRange (opBracketC (opBracketC (Zr_t t) ((Zr_t t)†)) (Zr_t t)) := by
        dsimp [opBracketC]
        rw [← liftFromProjRange_mul hPrem_id, ← liftFromProjRange_mul hPrem_id]
        apply ContinuousLinearMap.ext; intro v; simp [liftFromProjRange]; rfl
      change opBracketC (opBracketC (Pp * Z) ((Pp * Z)†) + liftFromProjRange (opBracketC (Zr_t t) ((Zr_t t)†)))
        (Pp * Z + liftFromProjRange (Zr_t t)) = _
      rw [h1, hPp_su2, h2]
    rw [hdb_split]
    change (Pp * Z + liftFromProjRange (Zr_t t)) -
        (Pp * Z + liftFromProjRange (opBracketC (opBracketC (Zr_t t) ((Zr_t t)†)) (Zr_t t))) =
      liftFromProjRange (Zr_t t - opBracketC (opBracketC (Zr_t t) ((Zr_t t)†)) (Zr_t t))
    have hsub : liftFromProjRange (Zr_t t - opBracketC (opBracketC (Zr_t t) ((Zr_t t)†)) (Zr_t t)) =
        liftFromProjRange (Zr_t t) - liftFromProjRange (opBracketC (opBracketC (Zr_t t) ((Zr_t t)†)) (Zr_t t)) := by
      apply ContinuousLinearMap.ext; intro v; simp [liftFromProjRange]
    rw [hsub]; abel
  -- Hence `Zt t ∈ complexifyLieSubmodule (k s)` for ALL `t ≥ 0`!
  have hZt_kC : ∀ t ≥ (0 : ℝ), Zt t ∈ complexifyLieSubmodule (k s) :=
    ode_solution_mem_complexifyLieSubmodule (hk_closed s) (hk_skew s) (hk_lie s)
      (hZt_0.symm ▸ hZ_kC) hZt_deriv
  -- Uniform norm bound on `Zt t` for `t ≥ 0` from `hZr_box`!
  set R_t : ℝ := ‖Pp * Z‖ + ((r' + 1 : ℕ) : ℝ) * Real.sqrt (C₀ * (((r' + 1 : ℕ) : ℝ) + 1) ^ 2) + 1
  have hZr_t_bnd : ∀ t ≥ (0 : ℝ), ‖Zr_t t‖ ≤ ((r' + 1 : ℕ) : ℝ) * Real.sqrt (C₀ * (((r' + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    intro t ht
    refine (G.norm_le_sum_blocks (hZr_sd t ht)).trans ?_
    have hterm : ∀ j : Fin (r' + 1),
        ‖G.block (Zr_t t) (j.1 + 1)‖ ≤ Real.sqrt (C₀ * (((r' + 1 : ℕ) : ℝ) + 1) ^ 2) := fun j => by
      have hb := hZr_box t ht (j.1 + 1) (by omega) (by omega)
      have hbar : odeBarrier C₀ t ≤ C₀ := (odeBarrier_properties hC₀_gt1 ht).2.2
      have hp_le : parabolaWeight (j.1 + 1) (r' + 1) ≤ (((r' + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        unfold parabolaWeight
        have h1 : ((j.1 + 1 : ℕ) : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : j.1 + 1 ≤ r' + 1 + 1)
        have h2 : ((r' + 1 : ℕ) : ℝ) + 1 - ((j.1 + 1 : ℕ) : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) (j.1 + 1)]
        have h1nn : (0 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have h2nn : (0 : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) + 1 - ((j.1 + 1 : ℕ) : ℝ) := by
          have : (j.1 + 1 : ℝ) ≤ (r' + 1 : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ r' + 1)
          linarith
        nlinarith
      have hsq : ‖G.block (Zr_t t) (j.1 + 1)‖ ^ 2 ≤ C₀ * (((r' + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        have hbar_nn : 0 ≤ odeBarrier C₀ t := by linarith [(odeBarrier_properties hC₀_gt1 ht).2.1]
        have hp_nn : 0 ≤ parabolaWeight (j.1 + 1) (r' + 1) := by
          unfold parabolaWeight
          have : ((j.1 + 1 : ℕ) : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : j.1 + 1 ≤ r' + 1 + 1)
          nlinarith [Nat.cast_nonneg (α := ℝ) (j.1 + 1)]
        exact hb.trans (mul_le_mul hbar hp_le hp_nn (by linarith))
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    calc ∑ j : Fin (r' + 1), ‖G.block (Zr_t t) (j.1 + 1)‖
        ≤ ∑ _j : Fin (r' + 1), Real.sqrt (C₀ * (((r' + 1 : ℕ) : ℝ) + 1) ^ 2) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ((r' + 1 : ℕ) : ℝ) * Real.sqrt (C₀ * (((r' + 1 : ℕ) : ℝ) + 1) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hPrem_norm_le : ‖Prem‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound Prem zero_le_one fun v => by
    rw [one_mul]
    have h1 : ‖Prem v‖ ^ 2 = RCLike.re ⟪Prem v, v⟫_ℂ := by
      calc ‖Prem v‖ ^ 2 = RCLike.re ⟪Prem v, Prem v⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
        _ = RCLike.re ⟪Prem (Prem v), v⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hPrem_sa]
        _ = RCLike.re ⟪Prem v, v⟫_ℂ := by rw [show Prem (Prem v) = Prem v from DFunLike.congr_fun hPrem_id v]
    have h2 : RCLike.re ⟪Prem v, v⟫_ℂ ≤ ‖Prem v‖ * ‖v‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ v)
    nlinarith [norm_nonneg (Prem v), norm_nonneg v]
  have hZt_bnd : ∀ t ≥ (0 : ℝ), ‖Zt t‖ ≤ R_t := fun t ht => by
    dsimp [Zt, R_t]
    have hlift_le : ‖liftFromProjRange (Zr_t t)‖ ≤ ‖Zr_t t‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
        change ‖(Zr_t t ⟨Prem v, ⟨v, rfl⟩⟩).1‖ ≤ ‖Zr_t t‖ * ‖v‖
        exact ((Zr_t t).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((Prem.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hPrem_norm_le))
            (norm_nonneg _))
    calc ‖Pp * Z + liftFromProjRange (Zr_t t)‖ ≤ ‖Pp * Z‖ + ‖liftFromProjRange (Zr_t t)‖ := norm_add_le _ _
      _ ≤ ‖Pp * Z‖ + ‖Zr_t t‖ := add_le_add le_rfl hlift_le
      _ ≤ _ := by linarith [hZr_t_bnd t ht]
  -- Choose `tn : ℕ → ℝ` with `n ≤ tn n` (and when `r' + 1 = m`, `‖[Zt (tn n), (Zt (tn n))†]‖ ≥ m/2 - 1/(n+1)`).
  have hpick_tn : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧
      (r' + 1 = m → (m : ℝ) / 2 - 1 / ((n : ℝ) + 1) ≤ ‖opBracketC (Zt t) ((Zt t)†)‖) := fun n => by
    by_cases heq : r' + 1 = m
    · obtain ⟨hPp0, _⟩ := hrm_cond.2 heq
      have hZt_ne : ∀ t ≥ (0 : ℝ), Zt t ≠ 0 := fun t ht h0 => by
        have hlift0 : liftFromProjRange (Zr_t t) = 0 := by
          have h0' : Pp * Z + liftFromProjRange (Zr_t t) = 0 := h0
          rw [show Pp * Z = 0 by rw [hPp0, zero_mul], zero_add] at h0'; exact h0'
        apply hZr_ne t ht
        apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
        obtain ⟨w, hw⟩ := v.2
        have hPv : Prem v.1 = v.1 := by rw [← hw]; exact DFunLike.congr_fun hPrem_id w
        have hv := DFunLike.congr_fun hlift0 v.1
        change (Zr_t t ⟨Prem v.1, _⟩).1 = 0 at hv; simpa [hPv] using hv
      obtain ⟨t, ht_ge, ht_big⟩ := exists_large_commutator_of_ode_bounded hSinclair
        (hk_closed s) (hk_skew s) (hk_lie s) (by omega : 1 ≤ m) hα_le
        hZt_kC hZt_ne hZt_bnd hZt_deriv (n : ℝ) (Nat.cast_nonneg n) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨t, ht_ge, fun _ => ht_big⟩
    · exact ⟨(n : ℝ), le_rfl, fun h => (heq h).elim⟩
  choose tn htn_ge htn_big using hpick_tn
  -- Pass to the prescribed extension `s_next` along `𝒰 = hyperfilter ℕ`!
  obtain ⟨s_next, e_n_raw, he_n⟩ := hExt s (Filter.hyperfilter ℕ) hyperfilter_le_atTop
  by_cases hs_next_gt : ∃ A ∈ k s_next, ∃ B ∈ k s_next, (2 / (m : ℝ)) * ‖A‖ * ‖B‖ < ‖opBracket A B‖
  · exact Or.inl (hfinish_prev s_next hs_next_gt)
  push Not at hs_next_gt
  let := ultrapowerInnerProductSpace (H := H s) (Filter.hyperfilter ℕ)
  let e_n := rebindIso e_n_raw
  have hR_nn : 0 ≤ R_t := (norm_nonneg (Zt 0)).trans (hZt_bnd 0 le_rfl)
  have hZt_n_bd : ∃ C, 0 ≤ C ∧ ∀ n, ‖Zt (tn n)‖ ≤ C :=
    ⟨R_t, hR_nn, fun n => hZt_bnd (tn n) (le_trans (Nat.cast_nonneg n) (htn_ge n))⟩
  set Z₁ : Hc (H s_next) →L[ℂ] Hc (H s_next) :=
    conjComplexIso e_n (ultraCLMC (Filter.hyperfilter ℕ) (fun n => Zt (tn n)) hZt_n_bd)
  set Pp₁ : Hc (H s_next) →L[ℂ] Hc (H s_next) :=
    conjComplexIso e_n (ultraCLMC (Filter.hyperfilter ℕ) (fun _ => Pp) ⟨‖Pp‖, norm_nonneg _, fun _ => le_rfl⟩)
  have hZ₁_kC : Z₁ ∈ complexifyLieSubmodule (k s_next) :=
    hlift_kC s s_next (Filter.hyperfilter ℕ) e_n_raw he_n (fun n => Zt (tn n)) hZt_n_bd
      (fun n => hZt_kC (tn n) (le_trans (Nat.cast_nonneg n) (htn_ge n)))
  -- `Pp₁` is an orthogonal projection commuting with `Z₁` and `Z₁†`, with `Pp₁ * Z₁` exact `su(2)`!
  have hPp₁_id : Pp₁ * Pp₁ = Pp₁ := by
    dsimp [Pp₁]; rw [← conjComplexIso_mul, ultraCLMC_mul_eq]
    exact congrArg (conjComplexIso e_n) (ultraCLMC_congr _ _ _ fun _ => hPp_id)
  have hPp₁_sa : Pp₁† = Pp₁ := by
    dsimp [Pp₁]; rw [conjComplexIso_adjoint, ultraCLMC_adjoint]
    exact congrArg (conjComplexIso e_n) (ultraCLMC_congr _ _ _ fun _ => hPp_sa)
  have hPp₁_Z : Pp₁ * Z₁ = Z₁ * Pp₁ := by
    dsimp [Pp₁, Z₁]; rw [← conjComplexIso_mul, ← conjComplexIso_mul, ultraCLMC_mul_eq, ultraCLMC_mul_eq]
    exact congrArg (conjComplexIso e_n) (ultraCLMC_congr _ _ _ fun n =>
      (hZt_Pp (tn n)).1.trans (hZt_Pp (tn n)).2.symm)
  have hPp₁_Za : Pp₁ * Z₁† = Z₁† * Pp₁ := by
    have := congrArg ContinuousLinearMap.adjoint hPp₁_Z
    rw [adjoint_mul_eq, adjoint_mul_eq, hPp₁_sa] at this; exact this.symm
  have hPp₁Z₁_eq : Pp₁ * Z₁ = conjComplexIso e_n
      (ultraCLMC (Filter.hyperfilter ℕ) (fun _ => Pp * Z) ⟨‖Pp * Z‖, norm_nonneg _, fun _ => le_rfl⟩) := by
    dsimp [Pp₁, Z₁]; rw [← conjComplexIso_mul, ultraCLMC_mul_eq]
    exact congrArg (conjComplexIso e_n) (ultraCLMC_congr _ _ _ fun n => (hZt_Pp (tn n)).1)
  have hPp₁_su2 : opBracketC (opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†)) (Pp₁ * Z₁) = Pp₁ * Z₁ := by
    rw [hPp₁Z₁_eq]
    dsimp [opBracketC]
    rw [conjComplexIso_adjoint, ultraCLMC_adjoint, ← conjComplexIso_mul, ← conjComplexIso_mul,
      ← conjComplexIso_sub, ← conjComplexIso_mul, ← conjComplexIso_mul, ← conjComplexIso_sub,
      ultraCLMC_mul_eq, ultraCLMC_mul_eq, ultraCLMC_sub_eq, ultraCLMC_mul_eq, ultraCLMC_mul_eq, ultraCLMC_sub_eq]
    exact congrArg (conjComplexIso e_n) (ultraCLMC_congr _ _ _ fun _ => hPp_su2)
  set Prem₁ : Hc (H s_next) →L[ℂ] Hc (H s_next) := 1 - Pp₁
  have hPrem₁_id : Prem₁ * Prem₁ = Prem₁ := by dsimp [Prem₁]; rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hPp₁_id]; abel
  have hPrem₁_sa : Prem₁† = Prem₁ := by dsimp [Prem₁]; rw [map_sub, adjoint_one_eq, hPp₁_sa]
  have hPrem₁_Z : Prem₁ * Z₁ = Z₁ * Prem₁ := by dsimp [Prem₁]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp₁_Z]
  have hPrem₁_Za : Prem₁ * Z₁† = Z₁† * Prem₁ := by dsimp [Prem₁]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp₁_Za]
  have : CompleteSpace (projRange Prem₁) := (isClosed_projRange hPrem₁_id).completeSpace_coe
  -- Lift the `r' + 1`-step grading `G` from `projRange Prem` to `G₁ : OrthoGrading (projRange Prem₁) (r' + 1)`!
  let P_lift : Fin (r' + 2) → Hc (H s_next) →L[ℂ] Hc (H s_next) := fun i =>
    conjComplexIso e_n (ultraCLMC (Filter.hyperfilter ℕ)
      (fun _ => liftFromProjRange (G.proj i)) ⟨‖liftFromProjRange (G.proj i)‖, norm_nonneg _, fun _ => le_rfl⟩)
  have hPrem₁_eq : Prem₁ = conjComplexIso e_n
      (ultraCLMC (Filter.hyperfilter ℕ) (fun _ => Prem) ⟨‖Prem‖, norm_nonneg _, fun _ => le_rfl⟩) := by
    dsimp [Prem₁, Pp₁, Prem]
    rw [← conjComplexIso_one e_n, ← conjComplexIso_sub, ← ultraCLMC_one (Filter.hyperfilter ℕ), ultraCLMC_sub_eq]
  have hPlift_comm : ∀ i, Prem₁ * P_lift i = P_lift i * Prem₁ := fun i => by
    rw [hPrem₁_eq]; dsimp [P_lift]
    rw [← conjComplexIso_mul, ← conjComplexIso_mul, ultraCLMC_mul_eq, ultraCLMC_mul_eq]
    exact congrArg (conjComplexIso e_n) (ultraCLMC_congr _ _ _ fun _ =>
      (liftFromProjRange_mul_left hPrem_id _).trans (liftFromProjRange_mul_right hPrem_id _).symm)
  let G₁ : OrthoGrading (projRange Prem₁) (r' + 1) :=
    { proj := fun i => restrictToProjRange (P_lift i) (hPlift_comm i)
      idem := fun i => by
        rw [← restrictToProjRange_mul]
        apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
        have hid : P_lift i * P_lift i = P_lift i := by
          dsimp [P_lift]; rw [← conjComplexIso_mul, ultraCLMC_mul_eq]
          exact congrArg (conjComplexIso e_n) (ultraCLMC_congr _ _ _ fun _ => by
            rw [← liftFromProjRange_mul hPrem_id, G.idem i])
        exact DFunLike.congr_fun hid v.1
      sa := fun i => by
        have hsa : (P_lift i)† = P_lift i := by
          dsimp [P_lift]; rw [conjComplexIso_adjoint, ultraCLMC_adjoint]
          exact congrArg (conjComplexIso e_n) (ultraCLMC_congr _ _ _ fun _ => by
            rw [liftFromProjRange_adjoint hPrem_id hPrem_sa, G.sa i])
        rw [restrictToProjRange_adjoint hPrem₁_id hPrem₁_sa (hPlift_comm i) (by rw [hsa]; exact hPlift_comm i)]
        apply ContinuousLinearMap.ext; intro v; apply Subtype.ext; exact DFunLike.congr_fun hsa v.1
      orth := fun i j hij => by
        rw [← restrictToProjRange_mul]
        apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
        have horth : P_lift i * P_lift j = 0 := by
          dsimp [P_lift]; rw [← conjComplexIso_mul, ultraCLMC_mul_eq]
          have h0 : liftFromProjRange (G.proj i) * liftFromProjRange (G.proj j) = 0 := by
            rw [← liftFromProjRange_mul hPrem_id, G.orth i j hij]
            apply ContinuousLinearMap.ext; intro x; simp [liftFromProjRange]
          rw [ultraCLMC_congr _ _ ⟨0, le_rfl, fun _ => by simp⟩ (fun _ => h0), ultraCLMC_zero, conjComplexIso_zero]
        exact DFunLike.congr_fun horth v.1
      sum_one := by
        apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
        have hsum_lift : ∑ i : Fin (r' + 2), liftFromProjRange (G.proj i) = Prem := by
          apply ContinuousLinearMap.ext; intro x
          simp only [FunLike.coe_sum, Finset.sum_apply, liftFromProjRange,
            ContinuousLinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtypeL,
            Submodule.coe_subtype]
          have h1 := congrArg Subtype.val (DFunLike.congr_fun G.sum_one ⟨(1 - Pp) x, ⟨x, rfl⟩⟩)
          simp only [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self,
            AddSubmonoidClass.coe_finsetSum] at h1
          exact h1
        have hsum_P : ∑ i : Fin (r' + 2), P_lift i = Prem₁ := by
          have hgen : ∀ (sF : Finset (Fin (r' + 2))),
              ∑ i ∈ sF, P_lift i = conjComplexIso e_n (ultraCLMC (Filter.hyperfilter ℕ)
                (fun _ => ∑ i ∈ sF, liftFromProjRange (G.proj i))
                ⟨‖∑ i ∈ sF, liftFromProjRange (G.proj i)‖, norm_nonneg _, fun _ => le_rfl⟩) := by
            intro sF; classical
            induction sF using Finset.induction_on with
            | empty =>
              rw [Finset.sum_empty,
                ultraCLMC_congr _ _ ⟨0, le_rfl, fun _ => by simp⟩ (fun _ => Finset.sum_empty),
                ultraCLMC_zero, conjComplexIso_zero]
            | insert a sF ha ihF =>
              rw [Finset.sum_insert ha, ihF]
              dsimp [P_lift]
              rw [← conjComplexIso_add, ultraCLMC_add_eq]
              exact congrArg (conjComplexIso e_n) (ultraCLMC_congr _ _ _ fun _ => by
                rw [Finset.sum_insert ha])
          rw [hgen Finset.univ, hPrem₁_eq]
          exact congrArg (conjComplexIso e_n) (ultraCLMC_congr _ _ _ fun _ => hsum_lift)
        have hPv : Prem₁ v.1 = v.1 := by
          obtain ⟨w, hw⟩ := v.2; rw [← hw]; exact DFunLike.congr_fun hPrem₁_id w
        have h1 := DFunLike.congr_fun hsum_P v.1
        simp only [FunLike.coe_sum, Finset.sum_apply] at h1
        rw [hPv] at h1
        simp only [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self,
          AddSubmonoidClass.coe_finsetSum]
        exact h1 }
  set Zr₁ : projRange Prem₁ →L[ℂ] projRange Prem₁ := restrictToProjRange Z₁ hPrem₁_Z
  have hZr₁_adj : Zr₁† = restrictToProjRange (Z₁†) hPrem₁_Za :=
    restrictToProjRange_adjoint hPrem₁_id hPrem₁_sa hPrem₁_Z hPrem₁_Za
  set Hr₁ : projRange Prem₁ →L[ℂ] projRange Prem₁ := opBracketC Zr₁ (Zr₁†)
  have hPremPp : Prem * Pp = 0 := by
    dsimp [Prem]; rw [sub_mul, one_mul, hPp_id, sub_self]
  -- `Zr₁` is `G₁`-superdiagonal and lies in the exact box `‖G₁.block Zr₁ j‖^2 ≤ parabolaWeight j (r' + 1)`!
  have hZr₁_sd : G₁.IsSuperdiag Zr₁ := by
    intro i j hij
    apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
    have h0 : P_lift i * Z₁ * P_lift j = 0 := by
      dsimp [P_lift, Z₁]
      rw [← conjComplexIso_mul, ← conjComplexIso_mul, ultraCLMC_mul_eq, ultraCLMC_mul_eq]
      have hfn : ∀ n, liftFromProjRange (G.proj i) * Zt (tn n) * liftFromProjRange (G.proj j) = 0 := fun n => by
        dsimp [Zt]
        have h1 : liftFromProjRange (G.proj i) * (Pp * Z) = 0 := by
          apply ContinuousLinearMap.ext; intro x
          change (G.proj i ⟨Prem (Pp (Z x)), ⟨Pp (Z x), rfl⟩⟩).1 = 0
          have h0 : Prem (Pp (Z x)) = 0 := by
            rw [← mul_apply_eq_comp, hPremPp]; rfl
          have hsub : (⟨Prem (Pp (Z x)), ⟨Pp (Z x), rfl⟩⟩ : projRange Prem) = 0 := Subtype.ext h0
          rw [hsub, map_zero]; rfl
        rw [mul_add, h1, zero_add, ← liftFromProjRange_mul hPrem_id, ← liftFromProjRange_mul hPrem_id,
          hZr_sd (tn n) (le_trans (Nat.cast_nonneg n) (htn_ge n)) i j hij]
        apply ContinuousLinearMap.ext; intro x; simp [liftFromProjRange]
      rw [ultraCLMC_congr _ _ ⟨0, le_rfl, fun _ => by simp⟩ hfn, ultraCLMC_zero, conjComplexIso_zero]
    exact DFunLike.congr_fun h0 v.1
  have hZr₁_box : ∀ j : ℕ, 1 ≤ j → j ≤ r' + 1 →
      ‖G₁.block Zr₁ j‖ ^ 2 ≤ parabolaWeight j (r' + 1) := by
    intro j hj1 hjr
    rw [G₁.block_eq_of_mem Zr₁ hj1 hjr]
    have hblk_eq : G₁.proj ⟨j - 1, by omega⟩ * Zr₁ * G₁.proj ⟨j, by omega⟩ =
        restrictToProjRange (P_lift ⟨j - 1, by omega⟩ * Z₁ * P_lift ⟨j, by omega⟩)
          (by rw [← mul_assoc, ← mul_assoc, hPlift_comm, mul_assoc (P_lift _), hPrem₁_Z,
            ← mul_assoc (P_lift _) Z₁ Prem₁, mul_assoc (P_lift _ * Z₁), hPlift_comm, ← mul_assoc]) := by
      apply ContinuousLinearMap.ext; intro v; apply Subtype.ext; rfl
    rw [hblk_eq, restrictToProjRange_norm_eq hPrem₁_id hPrem₁_sa]
    have hP_rem : Prem₁ * (P_lift ⟨j - 1, by omega⟩ * Z₁ * P_lift ⟨j, by omega⟩) =
        P_lift ⟨j - 1, by omega⟩ * Z₁ * P_lift ⟨j, by omega⟩ := by
      rw [← mul_assoc, ← mul_assoc]; congr 2
      rw [hPrem₁_eq]; dsimp [P_lift]; rw [← conjComplexIso_mul, ultraCLMC_mul_eq]
      exact congrArg (conjComplexIso e_n) (ultraCLMC_congr _ _ _ fun _ =>
        liftFromProjRange_mul_left hPrem_id _)
    rw [hP_rem]
    have hblk_bd : ∃ C, 0 ≤ C ∧ ∀ n, ‖liftFromProjRange (G.block (Zr_t (tn n)) j)‖ ≤ C :=
      ⟨R_t, hR_nn, fun n => by
        have h1 : ‖liftFromProjRange (G.block (Zr_t (tn n)) j)‖ ≤ ‖G.block (Zr_t (tn n)) j‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
            ((G.block _ j).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((Prem.le_opNorm x).trans
                (mul_le_of_le_one_left (norm_nonneg x) hPrem_norm_le)) (norm_nonneg _))
        have h2 : ‖G.block (Zr_t (tn n)) j‖ ≤ ‖Zr_t (tn n)‖ := G.block_norm_le _ j
        have h3 := hZr_t_bnd (tn n) (le_trans (Nat.cast_nonneg n) (htn_ge n))
        dsimp [R_t]; linarith [norm_nonneg (Pp * Z)]⟩
    have hseq_eq : P_lift ⟨j - 1, by omega⟩ * Z₁ * P_lift ⟨j, by omega⟩ =
        conjComplexIso e_n (ultraCLMC (Filter.hyperfilter ℕ)
          (fun n => liftFromProjRange (G.block (Zr_t (tn n)) j)) hblk_bd) := by
      dsimp [P_lift, Z₁]
      rw [← conjComplexIso_mul, ← conjComplexIso_mul, ultraCLMC_mul_eq, ultraCLMC_mul_eq]
      refine congrArg (conjComplexIso e_n) (ultraCLMC_congr _ _ _ fun n => ?_)
      dsimp [Zt]
      have h1 : liftFromProjRange (G.proj ⟨j - 1, by omega⟩) * (Pp * Z) = 0 := by
        apply ContinuousLinearMap.ext; intro x
        change (G.proj ⟨j - 1, by omega⟩ ⟨Prem (Pp (Z x)), ⟨Pp (Z x), rfl⟩⟩).1 = 0
        have h0 : Prem (Pp (Z x)) = 0 := by
          rw [← mul_apply_eq_comp, hPremPp]; rfl
        have hsub : (⟨Prem (Pp (Z x)), ⟨Pp (Z x), rfl⟩⟩ : projRange Prem) = 0 := Subtype.ext h0
        rw [hsub, map_zero]; rfl
      rw [mul_add, h1, zero_add, ← liftFromProjRange_mul hPrem_id, ← liftFromProjRange_mul hPrem_id,
        G.block_eq_of_mem _ hj1 hjr]
    rw [hseq_eq, conjComplexIso_norm]
    have hlim_n := (tendsto_norm_ultraCLMC (Filter.hyperfilter ℕ)
      (fun n => liftFromProjRange (G.block (Zr_t (tn n)) j)) hblk_bd).pow 2
    have hlim_bar : Tendsto (fun n => odeBarrier C₀ (tn n) * parabolaWeight j (r' + 1))
        (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 (1 * parabolaWeight j (r' + 1))) := by
      have htn_atTop : Tendsto tn atTop atTop :=
        tendsto_atTop_mono htn_ge tendsto_natCast_atTop_atTop
      exact (((odeBarrier_tendsto hC₀_gt1).comp htn_atTop).mono_left hyperfilter_le_atTop).mul_const _
    rw [one_mul] at hlim_bar
    refine le_of_tendsto_of_tendsto hlim_n hlim_bar (Eventually.of_forall fun n => ?_)
    have h1 : ‖liftFromProjRange (G.block (Zr_t (tn n)) j)‖ ≤ ‖G.block (Zr_t (tn n)) j‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
        ((G.block _ j).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ((Prem.le_opNorm x).trans
            (mul_le_of_le_one_left (norm_nonneg x) hPrem_norm_le)) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (hZr_box (tn n) (le_trans (Nat.cast_nonneg n) (htn_ge n)) j hj1 hjr)
  -- Commutator decomposition `H₁ = opBracketC Z₁ (Z₁†)`.
  set H₁ : Hc (H s_next) →L[ℂ] Hc (H s_next) := opBracketC Z₁ (Z₁†)
  have hH₁_sa : H₁† = H₁ := by
    dsimp [H₁, opBracketC]; rw [map_sub, adjoint_mul_eq, adjoint_mul_eq,
      ContinuousLinearMap.adjoint_adjoint]
  have hPp₁_H₁ : Pp₁ * H₁ = H₁ * Pp₁ := by
    dsimp [H₁, opBracketC]; rw [mul_sub, sub_mul]; congr 1
    · rw [← mul_assoc, hPp₁_Z, mul_assoc, hPp₁_Za, ← mul_assoc]
    · rw [← mul_assoc, hPp₁_Za, mul_assoc, hPp₁_Z, ← mul_assoc]
  have hPrem₁_H₁ : Prem₁ * H₁ = H₁ * Prem₁ := by
    dsimp [Prem₁]; rw [sub_mul, mul_sub, one_mul, mul_one, hPp₁_H₁]
  have hHr₁_eq : Hr₁ = restrictToProjRange H₁ hPrem₁_H₁ := by
    dsimp [Hr₁, H₁, opBracketC]
    rw [hZr₁_adj, ← restrictToProjRange_mul hPrem₁_Z hPrem₁_Za,
      ← restrictToProjRange_mul hPrem₁_Za hPrem₁_Z, ← restrictToProjRange_sub]
  have hHp₁_norm_eq : ‖opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†)‖ = ‖opBracketC (Pp * Z) ((Pp * Z)†)‖ := by
    rw [hPp₁Z₁_eq]; dsimp [opBracketC]
    rw [conjComplexIso_adjoint, ultraCLMC_adjoint, ← conjComplexIso_mul, ← conjComplexIso_mul,
      ← conjComplexIso_sub, ultraCLMC_mul_eq, ultraCLMC_mul_eq, ultraCLMC_sub_eq, conjComplexIso_norm]
    have hbd_hp : ∃ C, 0 ≤ C ∧ ∀ _ : ℕ, ‖(Pp * Z) * (Pp * Z)† - (Pp * Z)† * (Pp * Z)‖ ≤ C :=
      ⟨‖(Pp * Z) * (Pp * Z)† - (Pp * Z)† * (Pp * Z)‖, norm_nonneg _, fun _ => le_rfl⟩
    have hlim := tendsto_norm_ultraCLMC (Filter.hyperfilter ℕ)
      (fun _ => (Pp * Z) * (Pp * Z)† - (Pp * Z)† * (Pp * Z)) hbd_hp
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hH₁_norm : ‖H₁‖ = max ‖opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†)‖ ‖Hr₁‖ := by
    have hHp_eq : opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†) = Pp₁ * H₁ :=
      opBracketC_proj_mul hPp₁_id hPp₁_sa hPp₁_Z hPp₁_Za
    have hsum : Pp₁ * H₁ + Prem₁ * H₁ = H₁ := by
      dsimp [Prem₁]; rw [← add_mul, add_sub_cancel, one_mul]
    rw [← hsum, norm_add_orthProj_eq_max hPp₁_id hPp₁_sa
      (by rw [← mul_assoc, hPp₁_id]) (by rw [hPp₁_H₁, mul_assoc, hPp₁_id, ← hPp₁_H₁])
      (by change Prem₁ * (Prem₁ * H₁) = Prem₁ * H₁; rw [← mul_assoc, hPrem₁_id])
      (by change (Prem₁ * H₁) * Prem₁ = Prem₁ * H₁; rw [hPrem₁_H₁, mul_assoc, hPrem₁_id, ← hPrem₁_H₁]),
      ← hHp_eq, ← restrictToProjRange_norm_eq hPrem₁_id hPrem₁_sa hPrem₁_H₁, ← hHr₁_eq]
  have hH₁_ge_if_m : r' + 1 = m → (m : ℝ) / 2 ≤ ‖H₁‖ := fun hEq => by
    have hbd_H : ∃ C, 0 ≤ C ∧ ∀ n, ‖opBracketC (Zt (tn n)) ((Zt (tn n))†)‖ ≤ C :=
      ⟨2 * R_t ^ 2, by positivity, fun n => by
        unfold opBracketC
        have hzn := hZt_bnd (tn n) (le_trans (Nat.cast_nonneg n) (htn_ge n))
        calc ‖Zt (tn n) * (Zt (tn n))† - (Zt (tn n))† * Zt (tn n)‖
            ≤ ‖Zt (tn n) * (Zt (tn n))†‖ + ‖(Zt (tn n))† * Zt (tn n)‖ := norm_sub_le _ _
          _ ≤ ‖Zt (tn n)‖ * ‖(Zt (tn n))†‖ + ‖(Zt (tn n))†‖ * ‖Zt (tn n)‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ R_t * R_t + R_t * R_t := by rw [ContinuousLinearMap.adjoint.norm_map]; nlinarith [norm_nonneg (Zt (tn n))]
          _ = 2 * R_t ^ 2 := by ring⟩
    have hEqH : H₁ = conjComplexIso e_n (ultraCLMC (Filter.hyperfilter ℕ)
        (fun n => opBracketC (Zt (tn n)) ((Zt (tn n))†)) hbd_H) := by
      dsimp [H₁, Z₁, opBracketC]
      rw [conjComplexIso_adjoint, ultraCLMC_adjoint, ← conjComplexIso_mul, ← conjComplexIso_mul,
        ← conjComplexIso_sub, ultraCLMC_mul_eq, ultraCLMC_mul_eq, ultraCLMC_sub_eq]
    rw [hEqH, conjComplexIso_norm]
    have hlim := tendsto_norm_ultraCLMC (Filter.hyperfilter ℕ)
      (fun n => opBracketC (Zt (tn n)) ((Zt (tn n))†)) hbd_H
    have hlow : Tendsto (fun n : ℕ => (m : ℝ) / 2 - 1 / ((n : ℝ) + 1))
        (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 ((m : ℝ) / 2)) := by
      simpa using (tendsto_const_nhds (x := (m : ℝ) / 2)).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hyperfilter_le_atTop)
    exact le_of_tendsto_of_tendsto hlow hlim (Eventually.of_forall fun n => htn_big n hEq)
  -- If `Hr₁ = 0`, then `Zr₁ = 0` and `r' + 1 < m`, so `Z₁ = Pp₁ * Z₁` is ALREADY exact `su(2)`!
  by_cases hHr₁0 : Hr₁ = 0
  · have hZr₁0 : Zr₁ = 0 := eq_zero_of_superdiag_commutator_zero G₁ hZr₁_sd hHr₁0
    have hlt_m : r' + 1 < m := by
      by_contra heq; have hEq : r' + 1 = m := by omega
      obtain ⟨hPp0, _⟩ := hrm_cond.2 hEq
      have hPp₁0 : Pp₁ = 0 := by
        dsimp [Pp₁]
        rw [ultraCLMC_congr _ _ ⟨0, le_rfl, fun _ => by simp⟩ (fun _ => hPp0), ultraCLMC_zero, conjComplexIso_zero]
      have hH₁0 : H₁ = 0 := by
        have h0 : ‖H₁‖ = 0 := by
          rw [hH₁_norm, hPp₁0, zero_mul, show opBracketC (0 : Hc (H s_next) →L[ℂ] Hc (H s_next)) (0†) = 0 by simp [opBracketC],
            hHr₁0, norm_zero, ContinuousLinearMap.opNorm_zero, max_self]
        exact norm_eq_zero.1 h0
      -- Yet `‖H₁‖ ≥ m / 2 > 0`!
      have hH₁_ge : (m : ℝ) / 2 ≤ ‖H₁‖ := hH₁_ge_if_m hEq
      rw [hH₁0, norm_zero] at hH₁_ge; linarith
    obtain ⟨hPpZ_ne, hHp_norm⟩ := hrm_cond.1 hlt_m
    have hZ₁eq : Z₁ = Pp₁ * Z₁ := by
      have h0 : Prem₁ * Z₁ = 0 := by
        have h := congrArg (liftFromProjRange (P := Prem₁)) hZr₁0
        rw [liftFromProjRange_restrict] at h; simpa [liftFromProjRange] using h
      dsimp [Prem₁] at h0; rw [sub_mul, one_mul, sub_eq_zero] at h0; exact h0
    have hPp₁Z₁_ne : Pp₁ * Z₁ ≠ 0 := by
      intro h0; have := hHp₁_norm_eq; rw [h0, show opBracketC (0 : Hc (H s_next) →L[ℂ] Hc (H s_next)) (0†) = 0 by simp [opBracketC],
        norm_zero, hHp_norm] at this; linarith
    obtain ⟨J₁, J₂, J₃, hJ₁, hJ₂, hJ₃, hJ₃_ne, hb1, hb2, hb3, hJ₃_norm⟩ :=
      su2_triple_of_exact_raising (hk_skew s_next) (hk_lie s_next) hZ₁_kC
        (hZ₁eq ▸ hPp₁Z₁_ne) (by rwa [← hZ₁eq] at hPp₁_su2)
    exact Or.inl ⟨s_next, J₁, J₂, J₃, hJ₁, hJ₂, hJ₃, hJ₃_ne, hb1, hb2, hb3,
      by rw [hJ₃_norm, hZ₁eq, hHp₁_norm_eq, hHp_norm]⟩
  -- Otherwise `Hr₁ ≠ 0`: `Hr₁` attains `±‖Hr₁‖` as an exact eigenvalue!
  have hHr₁_eig : ∃ w : projRange Prem₁, w ≠ 0 ∧
      (Hr₁ w = ((‖Hr₁‖ : ℝ) : ℂ) • w ∨ Hr₁ w = ((-(‖Hr₁‖ : ℝ)) : ℂ) • w) := by
    have hPremH₁_ne : Prem₁ * H₁ ≠ 0 := by
      intro h0; apply hHr₁0; apply ContinuousLinearMap.ext; intro x
      apply norm_eq_zero.1; apply le_antisymm _ (norm_nonneg _)
      calc ‖Hr₁ x‖ ≤ ‖Hr₁‖ * ‖x‖ := Hr₁.le_opNorm x
        _ = 0 := by rw [hHr₁_eq, restrictToProjRange_norm_eq hPrem₁_id hPrem₁_sa, h0, norm_zero, zero_mul]
    have hPremH₁_bd : ∃ C, 0 ≤ C ∧ ∀ n, ‖Prem * opBracketC (Zt (tn n)) ((Zt (tn n))†)‖ ≤ C :=
      ⟨2 * R_t ^ 2, by positivity, fun n => by
        have hzn := hZt_bnd (tn n) (le_trans (Nat.cast_nonneg n) (htn_ge n))
        have hm1 : ‖Prem * opBracketC (Zt (tn n)) ((Zt (tn n))†)‖ ≤
            ‖Prem‖ * ‖opBracketC (Zt (tn n)) ((Zt (tn n))†)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        refine hm1.trans ((mul_le_of_le_one_left (norm_nonneg _) hPrem_norm_le).trans ?_)
        unfold opBracketC
        calc ‖Zt (tn n) * (Zt (tn n))† - (Zt (tn n))† * Zt (tn n)‖
            ≤ ‖Zt (tn n) * (Zt (tn n))†‖ + ‖(Zt (tn n))† * Zt (tn n)‖ := norm_sub_le _ _
          _ ≤ ‖Zt (tn n)‖ * ‖(Zt (tn n))†‖ + ‖(Zt (tn n))†‖ * ‖Zt (tn n)‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ R_t * R_t + R_t * R_t := by rw [ContinuousLinearMap.adjoint.norm_map]; nlinarith [norm_nonneg (Zt (tn n))]
          _ = 2 * R_t ^ 2 := by ring⟩
    have hPremH₁_seq : Prem₁ * H₁ = conjComplexIso e_n (ultraCLMC (Filter.hyperfilter ℕ)
        (fun n => Prem * opBracketC (Zt (tn n)) ((Zt (tn n))†)) hPremH₁_bd) := by
      rw [hPrem₁_eq]; dsimp [H₁, Z₁, opBracketC]
      rw [conjComplexIso_adjoint, ultraCLMC_adjoint, ← conjComplexIso_mul, ← conjComplexIso_mul,
        ← conjComplexIso_sub, ← conjComplexIso_mul, ultraCLMC_mul_eq, ultraCLMC_mul_eq,
        ultraCLMC_sub_eq, ultraCLMC_mul_eq]
    have hsa_seq : ∀ n, (Prem * opBracketC (Zt (tn n)) ((Zt (tn n))†))† =
        Prem * opBracketC (Zt (tn n)) ((Zt (tn n))†) := fun n => by
      have hHt_sa : (opBracketC (Zt (tn n)) ((Zt (tn n))†))† = opBracketC (Zt (tn n)) ((Zt (tn n))†) := by
        dsimp [opBracketC]; rw [map_sub, adjoint_mul_eq, adjoint_mul_eq, ContinuousLinearMap.adjoint_adjoint]
      have hPrem_Zt : Prem * Zt (tn n) = Zt (tn n) * Prem := by
        dsimp [Prem]; rw [sub_mul, mul_sub, one_mul, mul_one, (hZt_Pp (tn n)).1, (hZt_Pp (tn n)).2]
      have hPrem_Zta : Prem * (Zt (tn n))† = (Zt (tn n))† * Prem := by
        have := congrArg ContinuousLinearMap.adjoint hPrem_Zt
        rw [adjoint_mul_eq, adjoint_mul_eq, hPrem_sa] at this; exact this.symm
      have hcomm : Prem * opBracketC (Zt (tn n)) ((Zt (tn n))†) = opBracketC (Zt (tn n)) ((Zt (tn n))†) * Prem := by
        dsimp [opBracketC]; rw [mul_sub Prem, sub_mul _ _ Prem]; congr 1
        · rw [← mul_assoc, hPrem_Zt, mul_assoc, hPrem_Zta, ← mul_assoc]
        · rw [← mul_assoc, hPrem_Zta, mul_assoc, hPrem_Zt, ← mul_assoc]
      rw [adjoint_mul_eq, hPrem_sa, hHt_sa, ← hcomm]
    have hul_ne : ultraCLMC (Filter.hyperfilter ℕ) (fun n => Prem * opBracketC (Zt (tn n)) ((Zt (tn n))†)) hPremH₁_bd ≠ 0 := by
      intro h0; apply hPremH₁_ne; rw [hPremH₁_seq, h0, conjComplexIso_zero]
    obtain ⟨u, hu_ne, hu_eig⟩ := exists_exact_eigvec_norm_ultraCLMC (Filter.hyperfilter ℕ) hyperfilter_le_atTop
      (fun n => Prem * opBracketC (Zt (tn n)) ((Zt (tn n))†)) hPremH₁_bd hsa_seq hul_ne
    set eC := complexifyLinearIsometryEquiv e_n
    set v : Hc (H s_next) := eC u
    have hv_ne : v ≠ 0 := fun h => hu_ne (eC.injective (by simpa [v] using h))
    have hnorm_eq : ‖ultraCLMC (Filter.hyperfilter ℕ) (fun n => Prem * opBracketC (Zt (tn n)) ((Zt (tn n))†)) hPremH₁_bd‖ = ‖Hr₁‖ := by
      rw [hHr₁_eq, restrictToProjRange_norm_eq hPrem₁_id hPrem₁_sa, hPremH₁_seq, conjComplexIso_norm]
    have hv_eig : (Prem₁ * H₁) v = ((‖Hr₁‖ : ℝ) : ℂ) • v ∨ (Prem₁ * H₁) v = ((-(‖Hr₁‖ : ℝ)) : ℂ) • v := by
      rw [hPremH₁_seq, ← hnorm_eq]
      rcases hu_eig with hpos | hneg
      · left; change eC (ultraCLMC _ _ hPremH₁_bd (eC.symm (eC u))) = _; rw [eC.symm_apply_apply, hpos, map_smul]
      · right; change eC (ultraCLMC _ _ hPremH₁_bd (eC.symm (eC u))) = _; rw [eC.symm_apply_apply, hneg, map_smul]
    have hv_in : v ∈ projRange Prem₁ := by
      have hHr_pos : 0 < ‖Hr₁‖ := lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg Hr₁) (fun h0 => by
        apply hHr₁0; apply ContinuousLinearMap.ext; intro x
        apply norm_eq_zero.1; apply le_antisymm _ (norm_nonneg _)
        calc ‖Hr₁ x‖ ≤ ‖Hr₁‖ * ‖x‖ := Hr₁.le_opNorm x
          _ = 0 := by rw [← h0, zero_mul])
      rcases hv_eig with hpos | hneg
      · refine ⟨(((‖Hr₁‖⁻¹ : ℝ) : ℂ) • H₁ v), ?_⟩
        change Prem₁ (((‖Hr₁‖⁻¹ : ℝ) : ℂ) • H₁ v) = v
        rw [map_smul, show Prem₁ (H₁ v) = (Prem₁ * H₁) v from rfl, hpos, smul_smul,
          ← Complex.ofReal_mul, inv_mul_cancel₀ hHr_pos.ne', Complex.ofReal_one, one_smul]
      · refine ⟨(((-(‖Hr₁‖⁻¹) : ℝ) : ℂ) • H₁ v), ?_⟩
        change Prem₁ (((-(‖Hr₁‖⁻¹) : ℝ) : ℂ) • H₁ v) = v
        rw [map_smul, show Prem₁ (H₁ v) = (Prem₁ * H₁) v from rfl, hneg, smul_smul,
          Complex.ofReal_neg, neg_mul_neg, ← Complex.ofReal_mul, inv_mul_cancel₀ hHr_pos.ne', Complex.ofReal_one, one_smul]
    refine ⟨⟨v, hv_in⟩, fun h => hv_ne (congrArg Subtype.val h), ?_⟩
    have hPv : Prem₁ v = v := by obtain ⟨x, hx⟩ := hv_in; rw [← hx]; exact DFunLike.congr_fun hPrem₁_id x
    have hval : (Hr₁ ⟨v, hv_in⟩).1 = (Prem₁ * H₁) v := by
      rw [hHr₁_eq]; change H₁ v = Prem₁ (H₁ v)
      rw [← mul_apply_eq_comp, hPrem₁_H₁, mul_apply_eq_comp, hPv]
    rcases hv_eig with hpos | hneg
    · left; apply Subtype.ext; rw [hval, hpos]; rfl
    · right; apply Subtype.ext; rw [hval, hneg]; rfl
  have hcond : (r' + 1 < m → ‖opBracketC (Pp₁ * Z₁) ((Pp₁ * Z₁)†)‖ = (m : ℝ) / 2) ∧
      (r' + 1 = m → Pp₁ = 0 ∧ (m : ℝ) / 2 ≤ ‖opBracketC Z₁ (Z₁†)‖) :=
    ⟨fun hlt => by rw [hHp₁_norm_eq, (hrm_cond.1 hlt).2],
     fun heq => ⟨by
       obtain ⟨hPp0, _⟩ := hrm_cond.2 heq
       dsimp [Pp₁]
       rw [ultraCLMC_congr _ _ ⟨0, le_rfl, fun _ => by simp⟩ (fun _ => hPp0), ultraCLMC_zero, conjComplexIso_zero],
       hH₁_ge_if_m heq⟩⟩
  obtain ⟨Z_erg, Pp_new, hZ_erg_kC, hPp_new_id, hPp_new_sa, hPp_new_Zerg, hPp_new_Zerg_a,
      hPp_new_su2, hPp_new_ne, hPp_new_norm, hG_next⟩ :=
    universal_su2_peel_ergodic hArv hSpecProj (hk_wot s_next) (hk_closed s_next) (hk_skew s_next) (hk_lie s_next)
      hm2 hrm hs_next_gt hZ₁_kC hPp₁_id hPp₁_sa hPp₁_Z hPp₁_Za hPp₁_su2 hcond G₁ Zr₁ Hr₁ rfl rfl hZr₁_sd hZr₁_box hHr₁_eig
  exact Or.inr ⟨s_next, hs_next_gt, Z_erg, Pp_new, hZ_erg_kC, hPp_new_id, hPp_new_sa,
    hPp_new_Zerg, hPp_new_Zerg_a, hPp_new_su2, hPp_new_ne, hPp_new_norm, hG_next⟩

set_option maxHeartbeats 1600000 in
/-- **Theorem B3(3) (Universal `su(2)` extraction for non-abelian WOT-closed `k ⊆ so(H)`):**
Given any family of real Hilbert spaces `H s` with ultrafilter-WOT-closed real Lie subalgebras
`k s ⊆ so(H s)` closed under prescribed nonprincipal ultrapower extensions `hExt`, if `s₀`
satisfies `∃ A B ∈ k s₀, (2 / (m + 1)) * ‖A‖ * ‖B‖ < ‖[A, B]‖` (`m ≥ 1`), then some member `sN`
of the family contains an exact nonzero `su(2)`-triple
`(J₁, J₂, J₃) ∈ k sN` with `[J₁, J₂] = J₃` cyclically and `‖J₃‖ ≤ m / 2`. -/
theorem universal_su2_extraction
    (hSinclair : SinclairSpectralRadius.{u})
    (hArv : ArvesonSpectralSubspaceAdditivity.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    {S : Type*}
    (H : S → Type u)
    [∀ s, NormedAddCommGroup (H s)]
    [∀ s, InnerProductSpace ℝ (H s)]
    [∀ s, CompleteSpace (H s)]
    (k : ∀ s, Submodule ℝ (H s →L[ℝ] H s))
    (hk_wot : ∀ s (U : Ultrafilter ℕ) (B : ℕ → H s →L[ℝ] H s) (T : H s →L[ℝ] H s),
      (∀ n, B n ∈ k s) →
      (∀ u v : H s, Tendsto (fun n => ⟪B n u, v⟫_ℝ) (U : Filter ℕ) (𝓝 ⟪T u, v⟫_ℝ)) → T ∈ k s)
    (hk_skew : ∀ s, ∀ B ∈ k s, B† = -B)
    (hk_lie : ∀ s, ∀ B ∈ k s, ∀ C ∈ k s, opBracket B C ∈ k s)
    (hExt : ∀ (s : S) (𝒰 : Ultrafilter ℕ), (𝒰 : Filter ℕ) ≤ atTop →
      ∃ (s' : S) (e : BanachUltrapower (H s) 𝒰 ≃ₗᵢ[ℝ] H s'),
        ∀ (B : ℕ → H s →L[ℝ] H s) (hB : ∃ C, 0 ≤ C ∧ ∀ n, ‖B n‖ ≤ C),
          (∀ n, B n ∈ k s) → conjRealIso e (BanachUltrapower.ultraCLM (𝒰 := 𝒰) B hB) ∈ k s') :
    ∀ (m : ℕ), 1 ≤ m → ∀ (s₀ : S),
      (∃ A ∈ k s₀, ∃ B ∈ k s₀, (2 / ((m : ℝ) + 1)) * ‖A‖ * ‖B‖ < ‖opBracket A B‖) →
      ∃ (sN : S) (J₁ J₂ J₃ : H sN →L[ℝ] H sN),
        J₁ ∈ k sN ∧ J₂ ∈ k sN ∧ J₃ ∈ k sN ∧ J₃ ≠ 0 ∧
        opBracket J₁ J₂ = J₃ ∧ opBracket J₂ J₃ = J₁ ∧ opBracket J₃ J₁ = J₂ ∧
        ‖J₃‖ ≤ (m : ℝ) / 2 := by
  -- Helper: ultrafilter-WOT-closed implies norm-closed and sequential-WOT-closed.
  have hk_closed : ∀ s, IsClosed (k s : Set (H s →L[ℝ] H s)) := fun s => by
    rw [← isSeqClosed_iff_isClosed]
    intro B T hBk hlim
    refine hk_wot s (Filter.hyperfilter ℕ) B T hBk fun u v => ?_
    have hBu : Tendsto (fun n => B n u) atTop (𝓝 (T u)) :=
      ((ContinuousLinearMap.apply ℝ (H s) u).continuous.tendsto T).comp hlim
    exact (hBu.inner tendsto_const_nhds).mono_left hyperfilter_le_atTop
  have hk_seqWot : ∀ s (B : ℕ → H s →L[ℝ] H s) (T : H s →L[ℝ] H s),
      (∀ n, B n ∈ k s) →
      (∀ u v : H s, Tendsto (fun n => ⟪B n u, v⟫_ℝ) atTop (𝓝 ⟪T u, v⟫_ℝ)) → T ∈ k s :=
    fun s B T hBk hlim => hk_wot s (Filter.hyperfilter ℕ) B T hBk fun u v =>
      (hlim u v).mono_left hyperfilter_le_atTop
  -- Helper: `conjComplexIso e (ultraCLMC 𝒰 Zn hZn) ∈ complexifyLieSubmodule (k s')` whenever `Zn n ∈ complexifyLieSubmodule (k s)`!
  have hlift_kC : ∀ (s s' : S) (𝒰 : Ultrafilter ℕ) (e : BanachUltrapower (H s) 𝒰 ≃ₗᵢ[ℝ] H s')
      (_he : ∀ (B : ℕ → H s →L[ℝ] H s) (hB : ∃ C, 0 ≤ C ∧ ∀ n, ‖B n‖ ≤ C),
        (∀ n, B n ∈ k s) → conjRealIso e (BanachUltrapower.ultraCLM (𝒰 := 𝒰) B hB) ∈ k s')
      (Zn : ℕ → Hc (H s) →L[ℂ] Hc (H s)) (hZn : ∃ C, 0 ≤ C ∧ ∀ n, ‖Zn n‖ ≤ C),
      (∀ n, Zn n ∈ complexifyLieSubmodule (k s)) →
      letI := ultrapowerInnerProductSpace (H := H s) 𝒰
      conjComplexIso e (ultraCLMC 𝒰 Zn hZn) ∈ complexifyLieSubmodule (k s') := by
    intro s s' 𝒰 e he Zn hZn hZ_mem
    let := ultrapowerInnerProductSpace (H := H s) 𝒰
    obtain ⟨C, hC, hZbd⟩ := hZn
    have hre_k : ∀ n, opCRe (Zn n) ∈ k s := fun n => by
      obtain ⟨B₁, hB₁, B₂, _, hEq⟩ := hZ_mem n; rw [hEq, opCRe_opC_add_I]; exact hB₁
    have him_k : ∀ n, opCIm (Zn n) ∈ k s := fun n => by
      obtain ⟨B₁, _, B₂, hB₂, hEq⟩ := hZ_mem n; rw [hEq, opCIm_opC_add_I]; exact hB₂
    have hre_bd : ∃ C', 0 ≤ C' ∧ ∀ n, ‖opCRe (Zn n)‖ ≤ C' := ⟨C, hC, fun n => (norm_opCRe_le _).trans (hZbd n)⟩
    have him_bd : ∃ C', 0 ≤ C' ∧ ∀ n, ‖opCIm (Zn n)‖ ≤ C' := ⟨C, hC, fun n => (norm_opCIm_le _).trans (hZbd n)⟩
    refine ⟨conjRealIso e (BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opCRe (Zn n)) hre_bd),
      he _ hre_bd hre_k,
      conjRealIso e (BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opCIm (Zn n)) him_bd),
      he _ him_bd him_k, ?_⟩
    unfold ultraCLMC
    erw [conjComplexIso_add, conjComplexIso_smul, conjComplexIso_opC, conjComplexIso_opC]
  -- Strong induction on `m`!
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm s₀ hα_gt
    -- Base case `m = 1` (`‖A‖ * ‖B‖ < ‖[A, B]‖`): Theorem A6.1(2) with `N = 0` extensions!
    by_cases hm1 : m = 1
    · subst hm1
      obtain ⟨A, hA, B, hB, hgt⟩ := hα_gt
      have hgt' : ‖A‖ * ‖B‖ < ‖opBracket A B‖ := by
        rw [show (2 : ℝ) / ((1 : ℕ) + 1) = 1 by norm_num, one_mul] at hgt; exact hgt
      obtain ⟨X_inf, Y_inf, H_inf, hX, hY, hH, hHne, hXY, hHX, hHY, hH3⟩ :=
        su2_triple_of_adNorm_gt hSinclair hArv hSpecProj (hk_seqWot s₀) (hk_skew s₀) (hk_lie s₀)
          hA hB hgt'
      have hHnorm_le : ‖H_inf‖ ≤ 1 := by
        have hHsa : H_inf† = -H_inf := hk_skew s₀ H_inf hH
        have hsq : ‖H_inf * H_inf‖ = ‖H_inf‖ ^ 2 := by
          have h1 : ‖H_inf† * H_inf‖ = ‖H_inf‖ * ‖H_inf‖ := norm_adjoint_mul_self_clm H_inf
          rw [hHsa, neg_mul, norm_neg] at h1; rwa [sq]
        have h4 : ‖H_inf * H_inf‖ ^ 2 = ‖H_inf * H_inf‖ := by
          have hadj2 : (H_inf * H_inf)† = H_inf * H_inf := by
            rw [adjoint_mul_eq, hHsa, neg_mul, mul_neg, neg_neg]
          have h1 : ‖(H_inf * H_inf)† * (H_inf * H_inf)‖ = ‖H_inf * H_inf‖ * ‖H_inf * H_inf‖ :=
            norm_adjoint_mul_self_clm (H_inf * H_inf)
          rw [hadj2, ← mul_assoc, hH3, neg_mul, norm_neg] at h1
          rw [sq]; exact h1.symm
        have hsq_le : ‖H_inf‖ ^ 2 ≤ 1 := by rw [← hsq]; nlinarith [norm_nonneg (H_inf * H_inf)]
        nlinarith [norm_nonneg H_inf]
      refine ⟨s₀, (1 / 2 : ℝ) • X_inf, (1 / 2 : ℝ) • Y_inf, (1 / 2 : ℝ) • H_inf,
        k s₀ |>.smul_mem _ hX, k s₀ |>.smul_mem _ hY, k s₀ |>.smul_mem _ hH,
        by intro h0; exact hHne ((smul_eq_zero.1 h0).resolve_left (by norm_num)),
        ?_, ?_, ?_, ?_⟩
      · unfold opBracket; rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_sub, smul_smul,
          show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
        change (1 / 4 : ℝ) • opBracket X_inf Y_inf = (1 / 2 : ℝ) • H_inf
        rw [hXY, smul_smul]; norm_num
      · unfold opBracket; rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_sub, smul_smul,
          show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
        have hYH : opBracket Y_inf H_inf = (2 : ℝ) • X_inf := by
          have h := congrArg Neg.neg hHY
          have hneg : -opBracket H_inf Y_inf = opBracket Y_inf H_inf := by unfold opBracket; abel
          rw [hneg] at h; simpa using h
        change (1 / 4 : ℝ) • opBracket Y_inf H_inf = (1 / 2 : ℝ) • X_inf
        rw [hYH, smul_smul]; norm_num
      · unfold opBracket; rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_sub, smul_smul,
          show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
        change (1 / 4 : ℝ) • opBracket H_inf X_inf = (1 / 2 : ℝ) • Y_inf
        rw [hHX, smul_smul]; norm_num
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        norm_num; linarith
    -- Inductive step: `2 ≤ m`.
    have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    -- Helper: if any state `s` has `α(k s) > 2 / m`, finish immediately via `ih (m - 1)`!
    have hfinish_prev : ∀ (s : S),
        (∃ A ∈ k s, ∃ B ∈ k s, (2 / (m : ℝ)) * ‖A‖ * ‖B‖ < ‖opBracket A B‖) →
        ∃ (sN : S) (J₁ J₂ J₃ : H sN →L[ℝ] H sN),
          J₁ ∈ k sN ∧ J₂ ∈ k sN ∧ J₃ ∈ k sN ∧ J₃ ≠ 0 ∧
          opBracket J₁ J₂ = J₃ ∧ opBracket J₂ J₃ = J₁ ∧ opBracket J₃ J₁ = J₂ ∧
          ‖J₃‖ ≤ (m : ℝ) / 2 := by
      intro s hs_gt
      have hcast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 = m)
      obtain ⟨sN, J₁, J₂, J₃, h1, h2, h3, hne, hb1, hb2, hb3, hnorm⟩ :=
        ih (m - 1) (by omega) (by omega) s (by rwa [hcast])
      refine ⟨sN, J₁, J₂, J₃, h1, h2, h3, hne, hb1, hb2, hb3, hnorm.trans ?_⟩
      have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 (Nat.sub_le m 1)
      linarith
    -- Check `s₀` first.
    by_cases hs₀_gt : ∃ A ∈ k s₀, ∃ B ∈ k s₀, (2 / (m : ℝ)) * ‖A‖ * ‖B‖ < ‖opBracket A B‖
    · exact hfinish_prev s₀ hs₀_gt
    push Not at hs₀_gt
    -- **Stage 0:** Pick `A_raw, B_raw ∈ k s₀` with `(2/(m+1)) ‖A_raw‖ ‖B_raw‖ < ‖[A_raw, B_raw]‖`.
    obtain ⟨A_raw, hA_raw, B_raw, hB_raw, hgt_raw⟩ := hα_gt
    obtain ⟨L₀, hL₀_nn, hL₀_real, _, hL₀_le, hL₀_approx⟩ :=
      adOpC_norm_eq_and_approx_eig hSinclair (hk_closed s₀) (hk_skew s₀) (hk_lie s₀) hA_raw
    have hA_ne : A_raw ≠ 0 := by intro h; subst h; simp [opBracket] at hgt_raw
    have hB_ne : B_raw ≠ 0 := by intro h; subst h; simp [opBracket] at hgt_raw
    have hA_pos : 0 < ‖A_raw‖ := norm_pos_iff.2 hA_ne
    have hB_pos : 0 < ‖B_raw‖ := norm_pos_iff.2 hB_ne
    have hL₀_gt : (2 / ((m : ℝ) + 1)) * ‖A_raw‖ < L₀ := by
      have h1 := hL₀_real B_raw hB_raw
      nlinarith
    have hL₀_pos : 0 < L₀ := lt_of_le_of_lt (by positivity) hL₀_gt
    -- Rescale `A₀ := L₀⁻¹ • A_raw ∈ k s₀`: `M := ‖A₀‖ < (m + 1) / 2`!
    set A₀ : H s₀ →L[ℝ] H s₀ := L₀⁻¹ • A_raw
    have hA₀_k : A₀ ∈ k s₀ := (k s₀).smul_mem _ hA_raw
    set M : ℝ := ‖A₀‖
    have hM_lt : M < ((m : ℝ) + 1) / 2 := by
      dsimp [M, A₀]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL₀_pos, inv_mul_lt_iff₀ hL₀_pos]
      have h1 := mul_lt_mul_of_pos_left hL₀_gt (show (0 : ℝ) < ((m : ℝ) + 1) / 2 by positivity)
      have h2 : (((m : ℝ) + 1) / 2) * ((2 / ((m : ℝ) + 1)) * ‖A_raw‖) = ‖A_raw‖ := by
        field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
      linarith
    set H₀ : Hc (H s₀) →L[ℂ] Hc (H s₀) := (-Complex.I) • Hc.opC A₀
    have hH₀_norm : ‖H₀‖ = M := by
      dsimp [H₀, M]; rw [norm_smul, norm_neg, Complex.norm_I, one_mul, Hc.opC_norm_eq]
    have hH₀_sa : H₀† = H₀ := Hc.selfAdjoint_neg_I_smul_opC (hk_skew s₀ A₀ hA₀_k)
    -- Choose `Zn ∈ kC s₀` with `‖Zn‖ = 1` and `‖[H₀, Zn] - Zn‖ < 1 / (n + 1)`!
    have hpick_Zn : ∀ n : ℕ, ∃ Z ∈ complexifyLieSubmodule (k s₀), ‖Z‖ = 1 ∧
        ‖opBracketC H₀ Z - Z‖ < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨Z, hZk, hZ1, hZε⟩ := hL₀_approx hL₀_pos (L₀ / ((n : ℝ) + 1)) (by positivity)
      refine ⟨Z, hZk, hZ1, ?_⟩
      have hH₀_eq : H₀ = ((L₀ : ℂ)⁻¹) • ((-Complex.I) • Hc.opC A_raw) := by
        dsimp [H₀, A₀]; rw [Hc.opC_smul, smul_comm, Complex.ofReal_inv]
      have hEq : opBracketC H₀ Z - Z = ((L₀ : ℂ)⁻¹) • (opBracketC ((-Complex.I) • Hc.opC A_raw) Z - (L₀ : ℂ) • Z) := by
        conv_rhs =>
          rw [smul_sub, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hL₀_pos.ne'), one_smul]
        rw [hH₀_eq]; unfold opBracketC; simp only [smul_mul_assoc, mul_smul_comm, smul_sub]
      rw [hEq, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL₀_pos]
      have hmul := mul_lt_mul_of_pos_left hZε (inv_pos.2 hL₀_pos)
      rwa [← mul_div_assoc, inv_mul_cancel₀ hL₀_pos.ne'] at hmul
    choose Zn hZn_kC hZn1 hZn_approx using hpick_Zn
    -- Pass to prescribed extension `s₁` along `𝒰₀ = hyperfilter ℕ`!
    obtain ⟨s₁, e₁_raw, he₁⟩ := hExt s₀ (Filter.hyperfilter ℕ) hyperfilter_le_atTop
    by_cases hs₁_gt : ∃ A ∈ k s₁, ∃ B ∈ k s₁, (2 / (m : ℝ)) * ‖A‖ * ‖B‖ < ‖opBracket A B‖
    · exact hfinish_prev s₁ hs₁_gt
    push Not at hs₁_gt
    let := ultrapowerInnerProductSpace (H := H s₀) (Filter.hyperfilter ℕ)
    let e₁ := rebindIso e₁_raw
    set Z₀ : Hc (H s₁) →L[ℂ] Hc (H s₁) :=
      conjComplexIso e₁ (ultraCLMC (Filter.hyperfilter ℕ) Zn ⟨1, zero_le_one, fun n => (hZn1 n).le⟩)
    set H₀' : Hc (H s₁) →L[ℂ] Hc (H s₁) :=
      conjComplexIso e₁ (ultraCLMC (Filter.hyperfilter ℕ) (fun _ => H₀) ⟨M, norm_nonneg _, fun _ => hH₀_norm.le⟩)
    have hZ₀_kC : Z₀ ∈ complexifyLieSubmodule (k s₁) :=
      hlift_kC s₀ s₁ (Filter.hyperfilter ℕ) e₁_raw he₁ Zn ⟨1, zero_le_one, fun n => (hZn1 n).le⟩ hZn_kC
    have hZ₀_norm : ‖Z₀‖ = 1 := by
      dsimp [Z₀]; rw [conjComplexIso_norm]
      have hlim := tendsto_norm_ultraCLMC (Filter.hyperfilter ℕ) Zn ⟨1, zero_le_one, fun n => (hZn1 n).le⟩
      have hfn : (fun n => ‖Zn n‖) = fun _ => (1 : ℝ) := funext hZn1
      rw [hfn] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hZ₀_ne : Z₀ ≠ 0 := by intro h; rw [h, norm_zero] at hZ₀_norm; norm_num at hZ₀_norm
    have hH₀'_sa : H₀'† = H₀' := by
      dsimp [H₀']; rw [conjComplexIso_adjoint, ultraCLMC_adjoint]
      congr 1; unfold ultraCLMC; simp only [hH₀_sa]
    have hH₀'_norm : ‖H₀'‖ = M := by
      dsimp [H₀']; rw [conjComplexIso_norm]
      have hlim := tendsto_norm_ultraCLMC (Filter.hyperfilter ℕ) (fun _ => H₀) ⟨M, norm_nonneg _, fun _ => hH₀_norm.le⟩
      have hfn : (fun _ : ℕ => ‖H₀‖) = fun _ => M := funext fun _ => hH₀_norm
      rw [hfn] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hH₀'_br : opBracketC H₀' Z₀ = Z₀ := by
      apply sub_eq_zero.1; apply norm_eq_zero.1
      have hdiff_bd : ∃ C, 0 ≤ C ∧ ∀ n, ‖opBracketC H₀ (Zn n) - Zn n‖ ≤ C :=
        ⟨1, zero_le_one, fun n => (hZn_approx n).le.trans (by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])⟩
      have hEq : opBracketC H₀' Z₀ - Z₀ = conjComplexIso e₁
          (ultraCLMC (Filter.hyperfilter ℕ) (fun n => opBracketC H₀ (Zn n) - Zn n) hdiff_bd) := by
        dsimp [H₀', Z₀, opBracketC]
        rw [← conjComplexIso_mul, ← conjComplexIso_mul, ← conjComplexIso_sub, ← conjComplexIso_sub,
          ultraCLMC_mul_eq, ultraCLMC_mul_eq, ultraCLMC_sub_eq, ultraCLMC_sub_eq]
      rw [hEq, conjComplexIso_norm]
      have hlim := tendsto_norm_ultraCLMC (Filter.hyperfilter ℕ) (fun n => opBracketC H₀ (Zn n) - Zn n) hdiff_bd
      have hlim0 : Tendsto (fun n => ‖opBracketC H₀ (Zn n) - Zn n‖) (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 0) :=
        squeeze_zero (fun _ => norm_nonneg _) (fun n => (hZn_approx n).le)
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hyperfilter_le_atTop)
      exact tendsto_nhds_unique hlim hlim0
    -- Build the initial `m`-step `OrthoGrading` on `Hc (H s₁)` with `a₀ = -M + m + 1 > M`!
    obtain ⟨G₀, hG₀_sd⟩ := exists_orthoGrading_of_bracket_eq hArv hSpecProj hH₀'_sa hH₀'_br
      (r := m) (a₀ := -M + (m : ℝ) + 1)
      (fun v hv => by
        set c : ℝ := (M + (-M + (m : ℝ) + 1)) / 2
        have hc_gt : ‖H₀'‖ < c := by rw [hH₀'_norm]; dsimp [c]; linarith
        have hc_lt : c < -M + (m : ℝ) + 1 := by dsimp [c]; linarith
        obtain ⟨Q, hQ_id, hQ_sa, hQ_comm, hQ_le, hQ_ge⟩ := hSpecProj ℂ (Hc (H s₁)) H₀' hH₀'_sa c
        have hQ1 : Q = 1 := spectralProj_eq_one_of_norm_lt hc_gt hQ_ge
        have h0 := hv c Q hc_lt hQ_id hQ_sa hQ_comm hQ_le hQ_ge
        rwa [hQ1, one_apply_eq_self] at h0)
      (fun v => by
        have hEq : -M + (m : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) = -M := by push_cast; ring
        rw [hEq]
        have h1 : |RCLike.re ⟪H₀' v, v⟫_ℂ| ≤ M * ‖v‖ ^ 2 := by
          calc |RCLike.re ⟪H₀' v, v⟫_ℂ| ≤ ‖⟪H₀' v, v⟫_ℂ‖ := RCLike.abs_re_le_norm _
            _ ≤ ‖H₀' v‖ * ‖v‖ := norm_inner_le_norm _ _
            _ ≤ (‖H₀'‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (H₀'.le_opNorm v) (norm_nonneg v)
            _ = M * ‖v‖ ^ 2 := by rw [hH₀'_norm]; ring
        linarith [(abs_le.1 h1).1])
    -- **Peeling descent (`r = m` down to `1`):**
    have hpeel : ∀ (r : ℕ), 1 ≤ r → r ≤ m →
        ∀ (s : S)
          (hα_le : ∀ A ∈ k s, ∀ B ∈ k s, ‖opBracket A B‖ ≤ (2 / (m : ℝ)) * ‖A‖ * ‖B‖)
          (Z : Hc (H s) →L[ℂ] Hc (H s)) (hZ_kC : Z ∈ complexifyLieSubmodule (k s))
          (Pp : Hc (H s) →L[ℂ] Hc (H s))
          (hPp_id : Pp * Pp = Pp) (hPp_sa : Pp† = Pp)
          (hPp_Z : Pp * Z = Z * Pp) (hPp_Za : Pp * Z† = Z† * Pp)
          (hPp_su2 : opBracketC (opBracketC (Pp * Z) ((Pp * Z)†)) (Pp * Z) = Pp * Z)
          (hrm_cond : (r < m → Pp * Z ≠ 0 ∧ ‖opBracketC (Pp * Z) ((Pp * Z)†)‖ = (m : ℝ) / 2) ∧
                      (r = m → Pp = 0 ∧ Z ≠ 0)),
        letI : CompleteSpace (projRange ((1 : Hc (H s) →L[ℂ] Hc (H s)) - Pp)) :=
          (isClosed_projRange (by rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hPp_id]; abel)).completeSpace_coe
        (∃ G : OrthoGrading (projRange ((1 : Hc (H s) →L[ℂ] Hc (H s)) - Pp)) r,
            G.IsSuperdiag (restrictToProjRange Z (by rw [sub_mul, mul_sub, one_mul, mul_one, hPp_Z]))) →
        ∃ (sN : S) (J₁ J₂ J₃ : H sN →L[ℝ] H sN),
          J₁ ∈ k sN ∧ J₂ ∈ k sN ∧ J₃ ∈ k sN ∧ J₃ ≠ 0 ∧
          opBracket J₁ J₂ = J₃ ∧ opBracket J₂ J₃ = J₁ ∧ opBracket J₃ J₁ = J₂ ∧
          ‖J₃‖ ≤ (m : ℝ) / 2 := by
      intro r
      induction r with
      | zero => intro hr; omega
      | succ r' ihr =>
        intro hr1 hrm s hα_le Z hZ_kC Pp hPp_id hPp_sa hPp_Z hPp_Za hPp_su2 hrm_cond hG
        by_cases hr'0 : r' = 0
        · subst hr'0
          obtain ⟨hPpZ_ne, hHp_norm⟩ := hrm_cond.1 (by omega : 1 < m)
          obtain ⟨J₁, J₂, J₃, hJ₁, hJ₂, hJ₃, hJ₃_ne, hb1, hb2, hb3, hJ₃_le⟩ :=
            universal_su2_terminal_r1 hArv hSpecProj (hk_closed s) (hk_seqWot s) (hk_skew s) (hk_lie s)
              hm2 hα_le hZ_kC hPp_id hPp_sa hPp_Z hPp_Za hPp_su2 hPpZ_ne hHp_norm hG
          exact ⟨s, J₁, J₂, J₃, hJ₁, hJ₂, hJ₃, hJ₃_ne, hb1, hb2, hb3, hJ₃_le⟩
        · rcases universal_su2_peel_lift hSinclair hArv hSpecProj H k hk_wot hk_closed hk_skew hk_lie hExt
            hlift_kC hm2 hr'0 hrm hfinish_prev s hα_le hZ_kC
            hPp_id hPp_sa hPp_Z hPp_Za hPp_su2 hrm_cond hG with hdone | hnext
          · exact hdone
          · obtain ⟨s_next, hs_next_le, Z_erg, Pp_new, hZ_erg_kC, hPp_new_id, hPp_new_sa,
              hPp_new_Zerg, hPp_new_Zerg_a, hPp_new_su2, hPp_new_ne, hPp_new_norm, hG_next⟩ := hnext
            exact ihr (by omega) (by omega) s_next hs_next_le Z_erg hZ_erg_kC Pp_new
              hPp_new_id hPp_new_sa hPp_new_Zerg hPp_new_Zerg_a hPp_new_su2
              ⟨fun _ => ⟨hPp_new_ne, hPp_new_norm⟩, fun h => by omega⟩ hG_next
    -- Launch `hpeel` at `r = m` with `Pp = 0`, `Z = Z₀`, `G = G₀`!
    refine hpeel m (by omega) le_rfl s₁ hs₁_gt Z₀ hZ₀_kC 0 (by simp) (by simp) (by simp) (by simp)
      (by simp [opBracketC]) ⟨fun h => (lt_irrefl m h).elim, fun _ => ⟨rfl, hZ₀_ne⟩⟩ ?_
    -- Transport `G₀ : OrthoGrading (Hc (H s₁)) m` to `projRange (1 - 0)` (which equals `⊤`)!
    have h10 : (1 : Hc (H s₁) →L[ℂ] Hc (H s₁)) - 0 = 1 := sub_zero 1
    have : CompleteSpace (projRange ((1 : Hc (H s₁) →L[ℂ] Hc (H s₁)) - 0)) :=
      (isClosed_projRange (by simp)).completeSpace_coe
    let eTop : projRange ((1 : Hc (H s₁) →L[ℂ] Hc (H s₁)) - 0) ≃ₗᵢ[ℂ] Hc (H s₁) :=
      { toFun := fun v => v.1
        invFun := fun v => ⟨v, ⟨v, by simp⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        norm_map' := fun _ => rfl }
    refine ⟨{
      proj := fun i => eTop.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((G₀.proj i).comp eTop.toContinuousLinearEquiv.toContinuousLinearMap)
      idem := fun i => by apply ContinuousLinearMap.ext; intro v; apply Subtype.ext; exact DFunLike.congr_fun (G₀.idem i) v.1
      sa := fun i => by
        apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪x.1, G₀.proj i y.1⟫_ℂ = ⟪G₀.proj i x.1, y.1⟫_ℂ
        rw [← ContinuousLinearMap.adjoint_inner_left, G₀.sa i]
      orth := fun i j hij => by
        apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
        exact DFunLike.congr_fun (G₀.orth i j hij) v.1
      sum_one := by
        apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
        have h1 := DFunLike.congr_fun G₀.sum_one v.1
        simp only [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self] at h1
        simp only [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self,
          AddSubmonoidClass.coe_finsetSum]
        exact h1 },
      fun i j hij => by
        apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
        exact DFunLike.congr_fun (hG₀_sd i j hij) v.1⟩

end UniversalSU2Extraction

end MicrotransitiveBanachSpacesAreHilbert.Problem15

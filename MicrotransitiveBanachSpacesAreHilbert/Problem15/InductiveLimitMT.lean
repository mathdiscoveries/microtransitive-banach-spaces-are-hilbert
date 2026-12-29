/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.BanachUltrapowerProps
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.ComplexHilbertIso
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Part I Lemma 7: Skew-Hermitian Dimension Jump and MT Inductive Limit `X_∞`

Pure-kernel formalization of Part I Lemma 7 (using `DynkinBCHClosure` for the local
compact-ball BCH step):

* `skewLieSetOver 𝕜 E`: the norm-closed real Lie subalgebra `Z_𝕜(E) ⊆ E →L[ℝ] E` of `𝕜`-linear
  skew-Hermitian generators.
* `isNormClosedLieSubalgebra_skewLieSetOver`: proves `Z_𝕜(E)` is a norm-closed real Lie subalgebra
  using pure-kernel Lumer's theorem (`ComplexHilbertIso`).
* `exists_new_skew_in_ultrapower`: if `E` is infinite-dimensional `𝕜`-MT and `Z_𝕜(E)` is
  finite-dimensional, then under `DynkinBCHClosure` with `𝒰 = Filter.hyperfilter ℕ`,
  `Z_𝕜(E^𝒰)` strictly contains the diagonal image of `Z_𝕜(E)`
  (`∃ BTld ∈ Z_𝕜(E^𝒰), ∀ B ∈ Z_𝕜(E), 1 ≤ ‖BTld - diagCLM B‖`).
* For a uniformly convex `𝕜`-Banach space `Y` with compatible real scalars, `InductiveLimitMT`
  completes the union of the stages in universe `u` and admits a contractive `𝕜`-linear
  retraction onto `Y`. It inherits microtransitivity from `Y`. For infinite-dimensional
  microtransitive `Y` and `𝒰 = Filter.hyperfilter ℕ`, `DynkinBCHClosure` yields an
  infinite-dimensional real Lie algebra of skew generators on the limit.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology

universe u

/-! ## 0. Pure-Kernel Real Banach-Algebra Exponential Helpers (no `NormedAlgebra ℚ`) -/

/-- Continuity of `NormedSpace.exp` on any real Banach algebra (avoids `NormedAlgebra ℚ`). -/
theorem continuous_exp_real {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] :
    Continuous (NormedSpace.exp : A → A) := by
  rw [Metric.continuous_iff]
  intro X ε hε
  let M : ℝ := ‖X‖ + 1
  have hM_nn : 0 ≤ M := by positivity
  let L : ℝ := Real.exp M
  have hL_pos : 0 < L := Real.exp_pos M
  refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), fun Y hYX => ?_⟩
  rw [dist_eq_norm] at hYX ⊢
  have hYX1 : ‖Y - X‖ < 1 := lt_of_lt_of_le hYX (min_le_left _ _)
  have hYX2 : ‖Y - X‖ < ε / (L + 1) := lt_of_lt_of_le hYX (min_le_right _ _)
  have hXM : ‖X‖ ≤ M := by linarith
  have hYM : ‖Y‖ ≤ M := by
    have h1 : ‖Y‖ ≤ ‖X‖ + ‖Y - X‖ := by
      have : Y = X + (Y - X) := by abel
      calc ‖Y‖ = ‖X + (Y - X)‖ := congrArg norm this
        _ ≤ ‖X‖ + ‖Y - X‖ := norm_add_le _ _
    linarith
  have hpow_diff : ∀ k : ℕ, 1 ≤ k → ‖Y ^ k - X ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖Y - X‖ := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => simp
    | succ m ih =>
        have hsplit : Y ^ (m + 1 + 1) - X ^ (m + 1 + 1) =
            Y * (Y ^ (m + 1) - X ^ (m + 1)) + (Y - X) * X ^ (m + 1) := by
          rw [pow_succ' Y (m + 1), pow_succ' X (m + 1), mul_sub, sub_mul, sub_add_sub_cancel]
        rw [hsplit]
        have h1 : ‖Y * (Y ^ (m + 1) - X ^ (m + 1))‖ ≤ ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖Y - X‖ := by
          calc ‖Y * (Y ^ (m + 1) - X ^ (m + 1))‖
              ≤ ‖Y‖ * ‖Y ^ (m + 1) - X ^ (m + 1)‖ := norm_mul_le _ _
            _ ≤ M * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖Y - X‖) :=
                mul_le_mul hYM (ih (Nat.succ_pos m)) (norm_nonneg _) hM_nn
            _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖Y - X‖ := by rw [pow_succ']; ring
        have h2 : ‖(Y - X) * X ^ (m + 1)‖ ≤ M ^ (m + 1) * ‖Y - X‖ := by
          calc ‖(Y - X) * X ^ (m + 1)‖
              ≤ ‖Y - X‖ * ‖X ^ (m + 1)‖ := norm_mul_le _ _
            _ ≤ ‖Y - X‖ * ‖X‖ ^ (m + 1) :=
                mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.succ_pos m)) (norm_nonneg _)
            _ ≤ ‖Y - X‖ * M ^ (m + 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg X) hXM _) (norm_nonneg _)
            _ = M ^ (m + 1) * ‖Y - X‖ := mul_comm _ _
        have hadd := norm_add_le (Y * (Y ^ (m + 1) - X ^ (m + 1))) ((Y - X) * X ^ (m + 1))
        simp only [Nat.add_sub_cancel] at h1 ⊢
        push_cast at h1 ⊢
        linarith
  have hsumm : ∀ Z : A, Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • Z ^ k) := fun Z => by
    refine Summable.of_norm_bounded_eventually_nat
      (g := fun k : ℕ => ‖Z‖ ^ k / (k.factorial : ℝ)) (Real.summable_pow_div_factorial ‖Z‖) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' Z hk) (by positivity)
  have hsub : NormedSpace.exp Y - NormedSpace.exp X =
      ∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (Y ^ k - X ^ k) := by
    rw [BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) Y,
      BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) X, ← (hsumm Y).tsum_sub (hsumm X)]
    refine tsum_congr fun k => by rw [smul_sub]
  let g : ℕ → ℝ := fun k => if k = 0 then 0 else (M ^ (k - 1) / ((k - 1).factorial : ℝ)) * ‖Y - X‖
  have hg_summ : Summable g := by
    have h1 : Summable (fun m : ℕ => (M ^ m / (m.factorial : ℝ)) * ‖Y - X‖) :=
      (Real.summable_pow_div_factorial M).mul_right ‖Y - X‖
    rw [← summable_nat_add_iff 1]
    simpa [g] using h1
  have hg_tsum : ∑' k : ℕ, g k = L * ‖Y - X‖ := by
    rw [hg_summ.tsum_eq_zero_add]
    have h0 : g 0 = 0 := rfl
    rw [h0, zero_add]
    have h1 : (fun m : ℕ => g (m + 1)) = fun m : ℕ => (M ^ m / (m.factorial : ℝ)) * ‖Y - X‖ := by
      ext m; simp [g]
    rw [h1, tsum_mul_right, ← BanachUltrapower.real_exp_eq_tsum_div M]
  have hterm : ∀ k : ℕ, ‖(k.factorial : ℝ)⁻¹ • (Y ^ k - X ^ k)‖ ≤ g k := fun k => by
    cases k with
    | zero => simp [g]
    | succ m =>
        simp only [g, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 := hpow_diff (m + 1) (Nat.succ_pos m)
        simp only [Nat.add_sub_cancel] at h1
        calc ((m + 1).factorial : ℝ)⁻¹ * ‖Y ^ (m + 1) - X ^ (m + 1)‖
            ≤ ((m + 1).factorial : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖Y - X‖) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (M ^ m / (m.factorial : ℝ)) * ‖Y - X‖ := by
              rw [Nat.factorial_succ, Nat.cast_mul]
              have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
              field_simp [hm1, hmf]
  have hle : ‖NormedSpace.exp Y - NormedSpace.exp X‖ ≤ L * ‖Y - X‖ := by
    rw [hsub, ← hg_tsum]
    exact (norm_tsum_le_tsum_norm (hg_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hterm)).trans
      (Summable.tsum_le_tsum hterm (hg_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hterm) hg_summ)
  have hlt : L * ‖Y - X‖ < ε := by
    have h1 : ‖Y - X‖ * (L + 1) < ε := (lt_div_iff₀ (by linarith)).mp hYX2
    nlinarith [norm_nonneg (Y - X)]
  exact hle.trans_lt hlt

/-- Unit conjugation commutes with `NormedSpace.exp` in any real Banach algebra. -/
theorem exp_units_conj_real {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (u : Aˣ) (x : A) :
    NormedSpace.exp (u.val * x * u.inv) = u.val * NormedSpace.exp x * u.inv := by
  have hpow : ∀ k : ℕ, (u.val * x * u.inv) ^ k = u.val * x ^ k * u.inv := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, pow_succ, ih]
        calc u.val * x ^ k * u.inv * (u.val * x * u.inv)
            = u.val * x ^ k * (u.inv * u.val) * x * u.inv := by simp only [mul_assoc]
          _ = u.val * (x ^ k * x) * u.inv := by rw [u.inv_val, mul_one]; simp only [mul_assoc]
  have hsumm : ∀ Z : A, Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • Z ^ k) := fun Z => by
    refine Summable.of_norm_bounded_eventually_nat
      (g := fun k : ℕ => ‖Z‖ ^ k / (k.factorial : ℝ)) (Real.summable_pow_div_factorial ‖Z‖) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' Z hk) (by positivity)
  have h1 := (hsumm (u.val * x * u.inv)).hasSum
  rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (u.val * x * u.inv)] at h1
  have h2 := ((hsumm x).hasSum.mul_left u.val).mul_right u.inv
  rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) x] at h2
  have hfun : (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (u.val * x * u.inv) ^ k) =
      (fun k : ℕ => u.val * ((k.factorial : ℝ)⁻¹ • x ^ k) * u.inv) := by
    ext k
    rw [hpow k, mul_smul_comm, smul_mul_assoc]
  rw [hfun] at h1
  exact h1.unique h2

/-- Natural-number scaling inside `NormedSpace.exp` in any real Banach algebra. -/
theorem exp_nat_mul_real {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (n : ℕ) (x : A) :
    NormedSpace.exp ((n : ℝ) • x) = (NormedSpace.exp x) ^ n := by
  induction n with
  | zero => simp [NormedSpace.exp_zero]
  | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul,
        exp_add_of_commute_alg (𝕂 := ℝ) ((Commute.refl x).smul_left (n : ℝ)), ih, pow_succ]

/-! ## 1. The Norm-Closed Real Lie Subalgebra `Z_𝕜(E) ⊆ E →L[ℝ] E` -/

section SkewLieSubalgebra

variable (𝕜 : Type) [RCLike 𝕜]
variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E]

/-- The set `Z_𝕜(E)` of `𝕜`-linear bounded operators generating 1-parameter isometric groups,
viewed inside `E →L[ℝ] E`. -/
def skewLieSetOver : Set (E →L[ℝ] E) :=
  {S : E →L[ℝ] E | (∀ (c : 𝕜) (x : E), S (c • x) = c • S x) ∧ IsExpSkewHermitian S}

/-- Converse of Lumer's theorem: `IsExpSkewHermitian S → IsStateSkewHermitian S`. -/
theorem isStateSkewHermitian_of_isExpSkewHermitian {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) :
    IsStateSkewHermitian S := by
  intro x f hx hf hfx
  have hmax : IsLocalMax (fun t : ℝ => f (NormedSpace.exp (t • S) x)) 0 := by
    refine Eventually.of_forall fun t => ?_
    calc f (NormedSpace.exp (t • S) x)
        ≤ ‖f (NormedSpace.exp (t • S) x)‖ := (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
      _ ≤ ‖f‖ * ‖NormedSpace.exp (t • S) x‖ := f.le_opNorm _
      _ = ‖f‖ * 1 := by rw [hS t x, hx]
      _ ≤ 1 := by linarith
      _ = f (NormedSpace.exp ((0 : ℝ) • S) x) := by
          rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self, hfx]
  have hderiv : HasDerivAt (fun t : ℝ => f (NormedSpace.exp (t • S) x)) (f (S x)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • S)) S 0 := by
      simpa [zero_smul, NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℝ) S (0 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • S) x) (S x) 0 :=
      (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp_hasDerivAt 0 h1
    exact f.hasFDerivAt.comp_hasDerivAt 0 h2
  exact IsLocalMax.hasDerivAt_eq_zero hmax hderiv

/-- `skewLieSetOver 𝕜 E` is a norm-closed real Lie subalgebra of `E →L[ℝ] E`. -/
theorem isNormClosedLieSubalgebra_skewLieSetOver [CompleteSpace E] :
    IsNormClosedLieSubalgebra (skewLieSetOver 𝕜 E) := by
  have hclosed : IsClosed (skewLieSetOver 𝕜 E) := by
    have h1 : IsClosed {S : E →L[ℝ] E | ∀ (c : 𝕜) (x : E), S (c • x) = c • S x} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun c => isClosed_iInter fun x => ?_
      exact isClosed_eq (ContinuousLinearMap.apply ℝ E (c • x)).continuous
        ((continuous_const_smul c).comp (ContinuousLinearMap.apply ℝ E x).continuous)
    have h2 : IsClosed {S : E →L[ℝ] E | IsExpSkewHermitian S} := by
      simp only [IsExpSkewHermitian, Set.ofPred_forall]
      refine isClosed_iInter fun t => isClosed_iInter fun x => ?_
      have hcont : Continuous (fun S : E →L[ℝ] E => ‖NormedSpace.exp (t • S) x‖) :=
        continuous_norm.comp ((ContinuousLinearMap.apply ℝ E x).continuous.comp
          (continuous_exp_real.comp (continuous_const_smul t)))
      exact isClosed_eq hcont continuous_const
    exact h1.inter h2
  have hzero : (0 : E →L[ℝ] E) ∈ skewLieSetOver 𝕜 E :=
    ⟨fun c x => by simp, fun t x => by simp [NormedSpace.exp_zero]⟩
  have hadd : ∀ A ∈ skewLieSetOver 𝕜 E, ∀ B ∈ skewLieSetOver 𝕜 E, A + B ∈ skewLieSetOver 𝕜 E := by
    intro A hA B hB
    refine ⟨fun c x => by simp [hA.1 c x, hB.1 c x, smul_add], ?_⟩
    refine lumer_isExpSkewHermitian_of_isStateSkewHermitian fun x f hx hf hfx => ?_
    have h1 := isStateSkewHermitian_of_isExpSkewHermitian hA.2 x f hx hf hfx
    have h2 := isStateSkewHermitian_of_isExpSkewHermitian hB.2 x f hx hf hfx
    simp [h1, h2]
  have hsmul : ∀ (r : ℝ), ∀ A ∈ skewLieSetOver 𝕜 E, r • A ∈ skewLieSetOver 𝕜 E := by
    intro r A hA
    refine ⟨fun c x => by
      simp only [smul_apply, hA.1 c x]
      exact smul_comm r c (A x),
      fun t x => by
        rw [smul_smul]; exact hA.2 (t * r) x⟩
  have hbr : ∀ A ∈ skewLieSetOver 𝕜 E, ∀ B ∈ skewLieSetOver 𝕜 E,
      opBracket A B ∈ skewLieSetOver 𝕜 E := by
    intro A hA B hB
    -- `exp(t A) * B * exp(-t A) ∈ skewLieSetOver 𝕜 E`, so its derivative at `0` (`opBracket A B`) lies in the closed real subspace!
    have hconj : ∀ t : ℝ, NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A) ∈
        skewLieSetOver 𝕜 E := by
      intro t
      have hexp_comm : ∀ (s : ℝ) (c : 𝕜) (x : E),
          NormedSpace.exp (s • A) (c • x) = c • NormedSpace.exp (s • A) x := by
        intro s c x
        rw [BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (s • A)]
        have hpow_c : ∀ k : ℕ, ((s • A) ^ k) (c • x) = c • (((s • A) ^ k) x) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
              smul_apply, hA.1 c]
            exact smul_comm s c _
        have hsumm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (s • A) ^ k) := by
          refine Summable.of_norm_bounded (g := fun k : ℕ => ‖s • A‖ ^ k / (k.factorial : ℝ))
            (Real.summable_pow_div_factorial ‖s • A‖) fun k => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (BanachUltrapower.norm_clm_pow_le (s • A) (norm_nonneg _) le_rfl k) (by positivity)
        have hev1 : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (s • A) ^ k) (c • x) =
            ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • (s • A) ^ k) (c • x) :=
          (ContinuousLinearMap.apply ℝ E (c • x)).map_tsum hsumm
        have hev2 : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (s • A) ^ k) x =
            ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • (s • A) ^ k) x :=
          (ContinuousLinearMap.apply ℝ E x).map_tsum hsumm
        rw [hev1, hev2]
        have hsumm_x : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • (s • A) ^ k) x) :=
          (ContinuousLinearMap.apply ℝ E x).hasSum hsumm.hasSum |>.summable
        have hsmul_tsum : c • ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • (s • A) ^ k) x =
            ∑' k : ℕ, c • (((k.factorial : ℝ)⁻¹ • (s • A) ^ k) x) :=
          ((c • ContinuousLinearMap.id 𝕜 E).restrictScalars ℝ).map_tsum hsumm_x
        rw [hsmul_tsum]
        refine tsum_congr fun k => ?_
        simp only [smul_apply]
        rw [hpow_c k]
        exact smul_comm ((k.factorial : ℝ)⁻¹) c _
      refine ⟨fun c x => by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hexp_comm (-t) c,
          hB.1 c, hexp_comm t c],
        fun s x => ?_⟩
      -- `exp(s • (exp(t A) B exp(-t A))) = exp(t A) * exp(s B) * exp(-t A)`
      let u : (E →L[ℝ] E)ˣ :=
        { val := NormedSpace.exp (t • A)
          inv := NormedSpace.exp ((-t) • A)
          val_inv := by
            rw [← exp_add_of_commute_alg (𝕂 := ℝ) (((Commute.refl A).smul_left t).smul_right (-t))]
            rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
          inv_val := by
            rw [← exp_add_of_commute_alg (𝕂 := ℝ) (((Commute.refl A).smul_left (-t)).smul_right t)]
            rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero] }
      have hconj_exp : NormedSpace.exp (s • (u.val * B * u.inv)) = u.val * NormedSpace.exp (s • B) * u.inv := by
        have hsm : s • (u.val * B * u.inv) = u.val * (s • B) * u.inv := by
          rw [← smul_mul_assoc, ← mul_smul_comm]
        rw [hsm]
        exact exp_units_conj_real u (s • B)
      change ‖NormedSpace.exp (s • (u.val * B * u.inv)) x‖ = ‖x‖
      rw [hconj_exp, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [hA.2 t, hB.2 s, hA.2 (-t)]
    -- Elementary limit `(n+1) • (exp((n+1)⁻¹ A) * B * exp(-(n+1)⁻¹ A) - B) → opBracket A B`
    -- via `norm_exp_sub_one_sub_le_alg` (no `HasDerivAt` typeclass diamond).
    have hlim : Tendsto (fun n : ℕ =>
        ((n : ℝ) + 1) • (NormedSpace.exp (((n : ℝ) + 1)⁻¹ • A) * B *
          NormedSpace.exp ((-((n : ℝ) + 1)⁻¹) • A) - B)) atTop (nhds (opBracket A B)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      let C : ℝ := ‖A‖ ^ 2 * Real.exp ‖A‖ * ‖B‖ * Real.exp ‖A‖ +
        (1 + ‖A‖) * ‖B‖ * (‖A‖ ^ 2 * Real.exp ‖A‖) + ‖A * B * A‖
      have hC_nn : 0 ≤ C := by positivity
      have hC_lim : Tendsto (fun n : ℕ => C * ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
        have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa using h0.const_mul C
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hC_lim
      set h : ℝ := ((n : ℝ) + 1)⁻¹
      have hh_pos : 0 < h := by positivity
      have hh_le1 : h ≤ 1 := by
        change ((n : ℝ) + 1)⁻¹ ≤ 1
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      set Ep : E →L[ℝ] E := NormedSpace.exp (h • A) - 1 - h • A
      set Em : E →L[ℝ] E := NormedSpace.exp ((-h) • A) - 1 - (-h) • A
      have hEp_eq : NormedSpace.exp (h • A) = 1 + h • A + Ep := by simp only [Ep]; abel
      have hEm_eq : NormedSpace.exp ((-h) • A) = 1 - h • A + Em := by
        simp only [Em, neg_smul]; abel
      have hdiff_eq : NormedSpace.exp (h • A) * B * NormedSpace.exp ((-h) • A) - B -
          h • opBracket A B =
          Ep * B * NormedSpace.exp ((-h) • A) + (1 + h • A) * B * Em -
            (h ^ 2) • (A * B * A) := by
        have h1 : (1 + h • A + Ep) * B * (1 - h • A + Em) - B - h • (A * B - B * A) =
            Ep * B * (1 - h • A + Em) + (1 + h • A) * B * Em - (h ^ 2) • (A * B * A) := by
          simp only [add_mul, mul_add, mul_sub, one_mul, mul_one, smul_mul_assoc,
            mul_smul_comm, smul_sub, smul_add, smul_smul, sq, mul_assoc]
          abel
        rw [hEp_eq, hEm_eq]
        simpa only [opBracket] using h1
      have hstep : ((n : ℝ) + 1) • (NormedSpace.exp (h • A) * B * NormedSpace.exp ((-h) • A) - B) -
          opBracket A B =
          h⁻¹ • (NormedSpace.exp (h • A) * B * NormedSpace.exp ((-h) • A) - B - h • opBracket A B) := by
        simp only [h, inv_inv, smul_sub, smul_smul,
          mul_inv_cancel₀ (by positivity : ((n : ℝ) + 1) ≠ 0), one_smul]
      rw [hstep, hdiff_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh_pos]
      have hEp_bd : ‖Ep‖ ≤ h ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖) := by
        have h0 := norm_exp_sub_one_sub_le_alg (h • A)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos, mul_pow] at h0
        have he : Real.exp (h * ‖A‖) ≤ Real.exp ‖A‖ :=
          Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg A) hh_le1)
        exact h0.trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity))
      have hEm_bd : ‖Em‖ ≤ h ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖) := by
        have h0 := norm_exp_sub_one_sub_le_alg ((-h) • A)
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh_pos, mul_pow] at h0
        have he : Real.exp (h * ‖A‖) ≤ Real.exp ‖A‖ :=
          Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg A) hh_le1)
        exact h0.trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity))
      have hexp_m_bd : ‖NormedSpace.exp ((-h) • A)‖ ≤ Real.exp ‖A‖ := by
        have h0 := BanachUltrapower.norm_exp_clm_le ((-h) • A) (norm_nonneg _) le_rfl
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh_pos] at h0
        exact h0.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg A) hh_le1))
      have h1A_bd : ‖(1 : E →L[ℝ] E) + h • A‖ ≤ 1 + ‖A‖ := by
        have h1_le : ‖(1 : E →L[ℝ] E)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp
        calc ‖(1 : E →L[ℝ] E) + h • A‖ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖h • A‖ := norm_add_le _ _
          _ ≤ 1 + h * ‖A‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]; linarith
          _ ≤ 1 + ‖A‖ := by nlinarith [norm_nonneg A]
      have hterm1 : ‖Ep * B * NormedSpace.exp ((-h) • A)‖ ≤
          h ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖ * ‖B‖ * Real.exp ‖A‖) := by
        calc ‖Ep * B * NormedSpace.exp ((-h) • A)‖
            ≤ ‖Ep * B‖ * ‖NormedSpace.exp ((-h) • A)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖Ep‖ * ‖B‖) * ‖NormedSpace.exp ((-h) • A)‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ ≤ ((h ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖)) * ‖B‖) * Real.exp ‖A‖ := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hEp_bd (norm_nonneg B)) hexp_m_bd
                (norm_nonneg _) (by positivity)
          _ = h ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖ * ‖B‖ * Real.exp ‖A‖) := by ring
      have hterm2 : ‖(1 + h • A) * B * Em‖ ≤
          h ^ 2 * ((1 + ‖A‖) * ‖B‖ * (‖A‖ ^ 2 * Real.exp ‖A‖)) := by
        calc ‖(1 + h • A) * B * Em‖
            ≤ ‖(1 + h • A) * B‖ * ‖Em‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖(1 : E →L[ℝ] E) + h • A‖ * ‖B‖) * ‖Em‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ ≤ ((1 + ‖A‖) * ‖B‖) * (h ^ 2 * (‖A‖ ^ 2 * Real.exp ‖A‖)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right h1A_bd (norm_nonneg B)) hEm_bd
                (norm_nonneg _) (by positivity)
          _ = h ^ 2 * ((1 + ‖A‖) * ‖B‖ * (‖A‖ ^ 2 * Real.exp ‖A‖)) := by ring
      have hterm3 : ‖(h ^ 2) • (A * B * A)‖ ≤ h ^ 2 * ‖A * B * A‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsum_bd : ‖Ep * B * NormedSpace.exp ((-h) • A) + (1 + h • A) * B * Em -
          (h ^ 2) • (A * B * A)‖ ≤ h ^ 2 * C := by
        have h1 := norm_sub_le (Ep * B * NormedSpace.exp ((-h) • A) + (1 + h • A) * B * Em)
          ((h ^ 2) • (A * B * A))
        have h2 := norm_add_le (Ep * B * NormedSpace.exp ((-h) • A)) ((1 + h • A) * B * Em)
        simp only [C]
        linarith
      calc h⁻¹ * ‖Ep * B * NormedSpace.exp ((-h) • A) + (1 + h • A) * B * Em -
              (h ^ 2) • (A * B * A)‖
          ≤ h⁻¹ * (h ^ 2 * C) := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
        _ = C * h := by field_simp [hh_pos.ne']
    refine hclosed.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have hnegB : -B ∈ skewLieSetOver 𝕜 E := by
      simpa [neg_one_smul] using hsmul (-1) B hB
    have hdiff : NormedSpace.exp (((n : ℝ) + 1)⁻¹ • A) * B *
        NormedSpace.exp ((-((n : ℝ) + 1)⁻¹) • A) - B ∈ skewLieSetOver 𝕜 E := by
      rw [sub_eq_add_neg]
      exact hadd _ (hconj _) _ hnegB
    exact hsmul _ _ hdiff
  exact ⟨hclosed, hzero, hadd, hsmul, hbr⟩

/-- Real submodule corresponding to `skewLieSetOver 𝕜 E`. -/
def skewSubmoduleOver [CompleteSpace E] : Submodule ℝ (E →L[ℝ] E) where
  carrier := skewLieSetOver 𝕜 E
  add_mem' {a b} ha hb := (isNormClosedLieSubalgebra_skewLieSetOver 𝕜 E).2.2.1 a ha b hb
  zero_mem' := (isNormClosedLieSubalgebra_skewLieSetOver 𝕜 E).2.1
  smul_mem' r {a} ha := (isNormClosedLieSubalgebra_skewLieSetOver 𝕜 E).2.2.2.1 r a ha

end SkewLieSubalgebra

/-! ## 2. Dimension Jump on One Ultrapower (Part I Lemma 7, Part 1) -/

section DimensionJump

variable {𝕜 : Type} [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- In an infinite-dimensional real normed space, a compact subset of `E` cannot contain any
open neighborhood of a unit vector `x₀` in the unit sphere `S_E`. -/
theorem exists_unit_near_not_mem_compact (hInf : ¬ Module.Finite ℝ E)
    {x₀ : E} (hx₀ : ‖x₀‖ = 1) {K : Set E} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : E, ‖y‖ = 1 ∧ ‖y - x₀‖ < δ ∧ y ∉ K := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f₀, hf₀_norm, hf₀x'⟩ := exists_dual_vector ℝ x₀ (by rw [hx₀]; exact one_ne_zero)
  have hf₀x : f₀ x₀ = 1 := by
    simpa [hx₀, RCLike.ofReal_real_eq_id] using hf₀x'
  let V := LinearMap.ker (f₀ : E →ₗ[ℝ] ℝ)
  have hV_inf : ¬ Module.Finite ℝ V := by
    intro hVf
    apply hInf
    -- `E` is spanned by `x₀` and `V`, so `Module.Finite ℝ V → Module.Finite ℝ E`
    have htop : (Submodule.span ℝ ({x₀} : Set E)) ⊔ V = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z = (f₀ z) • x₀ + (z - (f₀ z) • x₀) := by abel
      rw [hz]
      refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) ?_
      change f₀ (z - (f₀ z) • x₀) = 0
      rw [map_sub, map_smul, hf₀x, smul_eq_mul, mul_one, sub_self]
    have hfin_span : Module.Finite ℝ (Submodule.span ℝ ({x₀} : Set E)) :=
      Module.Finite.span_of_finite ℝ (Set.finite_singleton x₀)
    have hfin_sup : Module.Finite ℝ ((Submodule.span ℝ ({x₀} : Set E) ⊔ V : Submodule ℝ E)) :=
      Submodule.finite_sup _ _
    rw [htop] at hfin_sup
    exact Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℝ E) ≃ₗ[ℝ] E)
  -- `closedBall (0 : V) r` is NOT compact in infinite-dimensional `V`
  let r : ℝ := min (δ / 4) (1 / 4)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_le_δ : r ≤ δ / 4 := min_le_left _ _
  have hr_le_q : r ≤ 1 / 4 := min_le_right _ _
  have hnot_comp : ¬ IsCompact (Metric.closedBall (0 : V) r) := by
    intro hcomp
    exact hV_inf (FiniteDimensional.of_isCompact_closedBall ℝ hr_pos hcomp)
  apply hnot_comp
  -- Embed `closedBall (0 : V) r` into `K` via `φ w = ‖x₀ + w‖⁻¹ • (x₀ + w)` with continuous inverse `ψ`
  let φ : V → E := fun w => ‖x₀ + (w : E)‖⁻¹ • (x₀ + (w : E))
  have hnorm_ge : ∀ w : V, 1 ≤ ‖x₀ + (w : E)‖ := fun w => by
    have h1 := f₀.le_opNorm (x₀ + (w : E))
    rw [hf₀_norm, one_mul, map_add, hf₀x, show f₀ (w : E) = 0 from w.2, add_zero,
      Real.norm_eq_abs, abs_one] at h1
    exact h1
  have hφ_mem : ∀ w ∈ Metric.closedBall (0 : V) r, φ w ∈ K := fun w hw => by
    have hw_norm : ‖(w : E)‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hpos : 0 < ‖x₀ + (w : E)‖ := lt_of_lt_of_le one_pos (hnorm_ge w)
    have hφ1 : ‖φ w‖ = 1 := by
      simp only [φ, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have hφ_dist : ‖φ w - x₀‖ < δ := by
      have hhi : ‖x₀ + (w : E)‖ ≤ 1 + ‖(w : E)‖ := by
        calc ‖x₀ + (w : E)‖ ≤ ‖x₀‖ + ‖(w : E)‖ := norm_add_le _ _
          _ = 1 + ‖(w : E)‖ := by rw [hx₀]
      have h1 : ‖φ w - (x₀ + (w : E))‖ = ‖x₀ + (w : E)‖ - 1 := by
        have hrew : φ w - (x₀ + (w : E)) = (‖x₀ + (w : E)‖⁻¹ - 1) • (x₀ + (w : E)) := by
          simp only [φ, sub_smul, one_smul]
        rw [hrew, norm_smul, Real.norm_eq_abs]
        have hle : ‖x₀ + (w : E)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hnorm_ge w)
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, sub_mul, one_mul,
          inv_mul_cancel₀ hpos.ne']
      calc ‖φ w - x₀‖ = ‖(φ w - (x₀ + (w : E))) + (w : E)‖ := by congr 1; abel
        _ ≤ ‖φ w - (x₀ + (w : E))‖ + ‖(w : E)‖ := norm_add_le _ _
        _ = (‖x₀ + (w : E)‖ - 1) + ‖(w : E)‖ := by rw [h1]
        _ ≤ 2 * ‖(w : E)‖ := by linarith
        _ ≤ 2 * r := by linarith
        _ < δ := by linarith
    exact hcon (φ w) hφ1 hφ_dist
  -- Closed subset `S ⊆ K`: `{y ∈ K | (1 + r)⁻¹ ≤ f₀ y ∧ ‖(f₀ y)⁻¹ • y - x₀‖ ≤ r}`
  let S : Set E := {y ∈ K | (1 + r)⁻¹ ≤ f₀ y ∧ ‖(f₀ y)⁻¹ • y - x₀‖ ≤ r}
  have hS_comp : IsCompact S := by
    refine hK.of_isClosed_subset ?_ (fun _ hy => hy.1)
    have hK_cl : IsClosed K := hK.isClosed
    have h1 : IsClosed {y : E | (1 + r)⁻¹ ≤ f₀ y} :=
      isClosed_le continuous_const f₀.continuous
    have h2 : IsClosed {y : E | (1 + r)⁻¹ ≤ f₀ y ∧ ‖(f₀ y)⁻¹ • y - x₀‖ ≤ r} := by
      have hcont : ContinuousOn (fun y : E => ‖(f₀ y)⁻¹ • y - x₀‖) {y : E | (1 + r)⁻¹ ≤ f₀ y} := by
        refine continuous_norm.comp_continuousOn ?_
        refine ((ContinuousOn.inv₀ f₀.continuous.continuousOn fun y hy => ?_).smul
          continuousOn_id).sub continuousOn_const
        have hpos : (0 : ℝ) < (1 + r)⁻¹ := by positivity
        exact (lt_of_lt_of_le hpos hy).ne'
      have hpre := hcont.preimage_isClosed_of_isClosed h1 (isClosed_Iic (a := r))
      simpa [Set.inter_def, Set.mem_Iic] using hpre
    exact hK_cl.inter h2
  -- Map `ψ : S → V` given by `y ↦ ⟨(f₀ y)⁻¹ • y - x₀, ...⟩` maps `S` continuously onto `closedBall (0 : V) r`!
  let ψ : E → E := fun y => (f₀ y)⁻¹ • y - x₀
  have hψ_cont : ContinuousOn ψ S := by
    refine ((ContinuousOn.inv₀ f₀.continuous.continuousOn fun y hy => ?_).smul
      continuousOn_id).sub continuousOn_const
    have hpos : (0 : ℝ) < (1 + r)⁻¹ := by positivity
    exact (lt_of_lt_of_le hpos hy.2.1).ne'
  have hψ_img_eq : ψ '' S = ((↑) : V → E) '' Metric.closedBall (0 : V) r := by
    ext z
    constructor
    · rintro ⟨y, ⟨_, hyf, hyn⟩, rfl⟩
      have hfy_ne : f₀ y ≠ 0 := (lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 + r)⁻¹) hyf).ne'
      have hker : f₀ (ψ y) = 0 := by
        simp only [ψ, map_sub, map_smul, hf₀x, smul_eq_mul, inv_mul_cancel₀ hfy_ne, sub_self]
      refine ⟨⟨ψ y, hker⟩, ?_, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hyn
    · rintro ⟨w, hw, rfl⟩
      have hw_norm : ‖(w : E)‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      have hpos : 0 < ‖x₀ + (w : E)‖ := lt_of_lt_of_le one_pos (hnorm_ge w)
      have hfφ : f₀ (φ w) = ‖x₀ + (w : E)‖⁻¹ := by
        simp only [φ, map_smul, map_add, hf₀x, show f₀ (w : E) = 0 from w.2, add_zero,
          smul_eq_mul, mul_one]
      have hψφ : ψ (φ w) = (w : E) := by
        simp only [ψ, φ, hfφ, inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul,
          add_sub_cancel_left]
      refine ⟨φ w, ⟨hφ_mem w hw, ?_, ?_⟩, hψφ⟩
      · rw [hfφ]
        have hhi : ‖x₀ + (w : E)‖ ≤ 1 + r := by
          calc ‖x₀ + (w : E)‖ ≤ ‖x₀‖ + ‖(w : E)‖ := norm_add_le _ _
            _ ≤ 1 + r := by rw [hx₀]; linarith
        exact inv_anti₀ hpos hhi
      · change ‖ψ (φ w)‖ ≤ r
        rw [hψφ]
        exact hw_norm
  have hcomp_img : IsCompact (((↑) : V → E) '' Metric.closedBall (0 : V) r) := by
    rw [← hψ_img_eq]
    exact hS_comp.image_of_continuousOn hψ_cont
  exact (Topology.IsInducing.subtypeVal.isCompact_iff (s := Metric.closedBall (0 : V) r)).mpr hcomp_img

/-- **Part I Lemma 7 (Part 1 — Strict Dimension Jump on One Ultrapower):**
Assume `DynkinBCHClosure`. If `E` is an infinite-dimensional `𝕜`-microtransitive Banach space whose real Lie algebra
`Z_𝕜(E)` (`skewSubmoduleOver 𝕜 E`) is finite-dimensional, then in `BanachUltrapower E 𝒰`
(for `𝒰 = Filter.hyperfilter ℕ`), there exists `BTld ∈ Z_𝕜(E^𝒰)` at operator-norm distance `≥ 1`
from every constant diagonal generator `diagCLM B` (`B ∈ Z_𝕜(E)`). -/
theorem exists_new_skew_in_ultrapower
    (hInf : ¬ Module.Finite ℝ E) (hMT : IsMicrotransitiveOver 𝕜 E)
    (hBCH : DynkinBCHClosure.{u}) (hFin : Module.Finite ℝ (skewSubmoduleOver 𝕜 E)) :
    let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
    ∃ BTld : BanachUltrapower E 𝒰 →L[ℝ] BanachUltrapower E 𝒰,
      BTld ∈ skewLieSetOver 𝕜 (BanachUltrapower E 𝒰) ∧
      ‖BTld‖ ≤ 1 ∧
      ∀ B ∈ skewLieSetOver 𝕜 E,
        1 ≤ ‖BTld - BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => B) ⟨‖B‖, norm_nonneg B, fun _ => le_rfl⟩‖ := by
  intro 𝒰
  -- Pick a unit vector `x₀ ∈ S_E`
  have hnt : Nontrivial E := by
    by_contra hnot
    have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnot
    have : Finite E := Finite.of_subsingleton
    exact hInf (Module.Finite.of_finite (R := ℝ) (M := E))
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : E)
  have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀
  let x₀ : E := ‖e₀‖⁻¹ • e₀
  have hx₀ : ‖x₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos he₀_pos, inv_mul_cancel₀ he₀_pos.ne']
  -- Compact ball `K₀ = exp(closedBall 0 (1/10) ∩ Z_𝕜(E))`
  let r₀ : ℝ := 1 / 10
  let ballF : Set (skewSubmoduleOver 𝕜 E) := Metric.closedBall 0 r₀
  have hballF_comp : IsCompact ballF := isCompact_closedBall 0 r₀
  let K₀ : Set (E →L[ℝ] E) := (fun A : skewSubmoduleOver 𝕜 E => NormedSpace.exp (A.1 : E →L[ℝ] E)) '' ballF
  have hK₀_comp : IsCompact K₀ :=
    hballF_comp.image (continuous_exp_real.comp continuous_subtype_val)
  have hK₀_ne : K₀.Nonempty := ⟨1, 0, Metric.mem_closedBall_self (by norm_num), NormedSpace.exp_zero⟩
  let K₀x : Set E := (fun T : E →L[ℝ] E => T x₀) '' K₀
  have hK₀x_comp : IsCompact K₀x := hK₀_comp.image (ContinuousLinearMap.apply ℝ E x₀).continuous
  -- Helper: `‖A‖ ≤ 2 * ‖exp A - 1‖` for `‖A‖ ≤ 1/10`
  have hexp_lo : ∀ A : E →L[ℝ] E, ‖A‖ ≤ r₀ → (1 / 2 : ℝ) * ‖A‖ ≤ ‖NormedSpace.exp A - 1‖ := by
    intro A hA
    have hrem := norm_exp_sub_one_sub_le_alg A
    have hexp1 : Real.exp ‖A‖ ≤ 2 := by
      calc Real.exp ‖A‖ ≤ Real.exp (1 / 10 : ℝ) := Real.exp_le_exp.mpr hA
        _ ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
        _ ≤ 2 := by
            have := Real.exp_one_lt_d9
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hA' : ‖A‖ ≤ 1 / 10 := hA
    have hsub_le : ‖NormedSpace.exp A - 1 - A‖ ≤ (1 / 5 : ℝ) * ‖A‖ := by
      calc ‖NormedSpace.exp A - 1 - A‖ ≤ ‖A‖ ^ 2 * Real.exp ‖A‖ := hrem
        _ ≤ ‖A‖ * (1 / 10) * 2 := by
            have : ‖A‖ ^ 2 ≤ ‖A‖ * (1 / 10) := by nlinarith [norm_nonneg A, hA']
            nlinarith [norm_nonneg A, Real.exp_pos ‖A‖]
        _ = (1 / 5 : ℝ) * ‖A‖ := by ring
    have htri := norm_sub_le (NormedSpace.exp A - 1) (NormedSpace.exp A - 1 - A)
    have heq : (NormedSpace.exp A - 1) - (NormedSpace.exp A - 1 - A) = A := by abel
    rw [heq] at htri
    nlinarith [norm_nonneg A]
  -- For each `n : ℕ`, choose `T_n ∈ Iso_𝕜(E)` with `T_n x₀ ∉ K₀x` and `‖T_n - I‖ < 1 / (100 * (n + 1))`
  let ε : ℕ → ℝ := fun n => 1 / (100 * ((n : ℝ) + 1))
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hchooseT : ∀ n : ℕ, ∃ T : E ≃ₗᵢ[𝕜] E, T x₀ ∉ K₀x ∧
      ‖(restrictScalarsLIE T : E →L[ℝ] E) - 1‖ < ε n := by
    intro n
    obtain ⟨δ, hδ, hMTn⟩ := hMT (ε n) (hε_pos n)
    obtain ⟨y, hy1, hy_dist, hy_not⟩ := exists_unit_near_not_mem_compact hInf hx₀ hK₀x_comp hδ
    rw [norm_sub_rev] at hy_dist
    obtain ⟨T, hTxy, hTn⟩ := hMTn x₀ y hx₀ hy1 hy_dist
    refine ⟨T, hTxy ▸ hy_not, ?_⟩
    rw [show (1 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E from rfl, norm_restrictScalarsLIE_sub_id]
    exact hTn
  choose T hT_not hT_norm using hchooseT
  -- Minimize `g ↦ ‖T_n - g‖` on compact `K₀`
  have hchooseA : ∀ n : ℕ, ∃ A : skewSubmoduleOver 𝕜 E, ‖A.1‖ ≤ r₀ ∧
      ∀ g ∈ K₀, ‖(restrictScalarsLIE (T n) : E →L[ℝ] E) - NormedSpace.exp A.1‖ ≤
        ‖(restrictScalarsLIE (T n) : E →L[ℝ] E) - g‖ := by
    intro n
    have hcont : ContinuousOn (fun g : E →L[ℝ] E => ‖(restrictScalarsLIE (T n) : E →L[ℝ] E) - g‖) K₀ :=
      (continuous_norm.comp (continuous_const.sub continuous_id)).continuousOn
    obtain ⟨g_min, hg_mem, hg_le⟩ := hK₀_comp.exists_isMinOn hK₀_ne hcont
    obtain ⟨A, hA_ball, rfl⟩ := hg_mem
    refine ⟨A, ?_, fun g hg => hg_le hg⟩
    simpa [ballF, Metric.mem_closedBall, dist_zero_right] using hA_ball
  choose A hA_r₀ hA_min using hchooseA
  let d : ℕ → ℝ := fun n => ‖(restrictScalarsLIE (T n) : E →L[ℝ] E) - NormedSpace.exp (A n).1‖
  have hd_pos : ∀ n, 0 < d n := fun n => by
    refine norm_pos_iff.mpr fun h0 => ?_
    have heq : (restrictScalarsLIE (T n) : E →L[ℝ] E) = NormedSpace.exp (A n).1 := sub_eq_zero.mp h0
    apply hT_not n
    refine ⟨NormedSpace.exp (A n).1, ⟨A n, ?_, rfl⟩, ?_⟩
    · simpa [ballF, Metric.mem_closedBall, dist_zero_right] using hA_r₀ n
    · have := congrArg (fun S : E →L[ℝ] E => S x₀) heq
      exact this.symm
  have hd_le_ε : ∀ n, d n ≤ ε n := fun n => by
    have h1 := hA_min n 1 ⟨0, Metric.mem_closedBall_self (by norm_num), NormedSpace.exp_zero⟩
    exact h1.trans (hT_norm n).le
  have hA_le_ε : ∀ n, ‖(A n).1‖ ≤ 4 * ε n := fun n => by
    have h1 := hexp_lo (A n).1 (hA_r₀ n)
    have h2 : ‖NormedSpace.exp (A n).1 - 1‖ ≤ d n + ε n := by
      calc ‖NormedSpace.exp (A n).1 - 1‖
          = ‖((restrictScalarsLIE (T n) : E →L[ℝ] E) - 1) -
              ((restrictScalarsLIE (T n) : E →L[ℝ] E) - NormedSpace.exp (A n).1)‖ := by congr 1; abel
        _ ≤ ‖(restrictScalarsLIE (T n) : E →L[ℝ] E) - 1‖ + d n := norm_sub_le _ _
        _ ≤ ε n + d n := add_le_add (hT_norm n).le le_rfl
        _ = d n + ε n := add_comm _ _
    linarith [hd_le_ε n]
  -- Define `TTld_n = exp(-A_n) * T_n` (an isometry!) and `B_n = d_n⁻¹ • (TTld_n - 1)` with `‖B_n‖ = 1`
  let TTld : ℕ → E →L[ℝ] E := fun n =>
    NormedSpace.exp (-(A n).1) * (restrictScalarsLIE (T n) : E →L[ℝ] E)
  have hTTld_iso : ∀ n (z : E), ‖TTld n z‖ = ‖z‖ := fun n z => by
    have h1 : -(A n).1 = (-1 : ℝ) • (A n).1 := by simp
    simp only [TTld, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h1]
    rw [(A n).2.2 (-1) _]
    exact (T n).norm_map z
  have hTTld_norm_sub : ∀ n, ‖TTld n - 1‖ = d n := fun n => by
    have hmul : TTld n - 1 = NormedSpace.exp (-(A n).1) *
        ((restrictScalarsLIE (T n) : E →L[ℝ] E) - NormedSpace.exp (A n).1) := by
      have hinv : NormedSpace.exp (-(A n).1) * NormedSpace.exp (A n).1 = 1 := by
        rw [← exp_add_of_commute_alg (𝕂 := ℝ) (by rw [Commute, SemiconjBy]; simp)]
        rw [neg_add_cancel, NormedSpace.exp_zero]
      simp only [TTld, mul_sub, hinv]
    rw [hmul]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      have h1 : -(A n).1 = (-1 : ℝ) • (A n).1 := by simp
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h1]
      rw [(A n).2.2 (-1) _]
      exact ((restrictScalarsLIE (T n) : E →L[ℝ] E) - NormedSpace.exp (A n).1).le_opNorm z
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      have h1 : -(A n).1 = (-1 : ℝ) • (A n).1 := by simp
      have h2 := (NormedSpace.exp (-(A n).1) *
        ((restrictScalarsLIE (T n) : E →L[ℝ] E) - NormedSpace.exp (A n).1)).le_opNorm z
      have h3 : ‖(NormedSpace.exp (-(A n).1) *
          ((restrictScalarsLIE (T n) : E →L[ℝ] E) - NormedSpace.exp (A n).1)) z‖ =
          ‖((restrictScalarsLIE (T n) : E →L[ℝ] E) - NormedSpace.exp (A n).1) z‖ := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h1]
        exact (A n).2.2 (-1) _
      rwa [h3] at h2
  let Bseq : ℕ → E →L[ℝ] E := fun n => (d n)⁻¹ • (TTld n - 1)
  have hBseq_norm : ∀ n, ‖Bseq n‖ = 1 := fun n => by
    simp only [Bseq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hd_pos n), hTTld_norm_sub n,
      inv_mul_cancel₀ (hd_pos n).ne']
  have hBseq_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Bseq n‖ ≤ C := ⟨1, zero_le_one, fun n => (hBseq_norm n).le⟩
  let BTld : BanachUltrapower E 𝒰 →L[ℝ] BanachUltrapower E 𝒰 :=
    BanachUltrapower.ultraCLM (𝒰 := 𝒰) Bseq hBseq_bdd
  -- Helper: `TTld_n` and `Bseq_n` are `𝕜`-linear!
  have hBseq_𝕜 : ∀ n (c : 𝕜) (z : E), Bseq n (c • z) = c • Bseq n z := by
    intro n c z
    have hexp_c : ∀ (z' : E), NormedSpace.exp (-(A n).1) (c • z') = c • NormedSpace.exp (-(A n).1) z' := by
      intro z'
      have hA_neg : -(A n).1 ∈ skewLieSetOver 𝕜 E := by
        simpa [neg_one_smul] using (isNormClosedLieSubalgebra_skewLieSetOver 𝕜 E).2.2.2.1 (-1) (A n).1 (A n).2
      rw [BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (-(A n).1)]
      have hpow_c : ∀ k : ℕ, ((-(A n).1) ^ k) (c • z') = c • (((-(A n).1) ^ k) z') := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.comp_apply, ih, hA_neg.1 c]
      have hsumm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (-(A n).1) ^ k) := by
        refine Summable.of_norm_bounded (g := fun k : ℕ => ‖-(A n).1‖ ^ k / (k.factorial : ℝ))
          (Real.summable_pow_div_factorial _) fun k => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (BanachUltrapower.norm_clm_pow_le (-(A n).1) (norm_nonneg _) le_rfl k) (by positivity)
      have hev1 : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (-(A n).1) ^ k) (c • z') =
          ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • (-(A n).1) ^ k) (c • z') :=
        (ContinuousLinearMap.apply ℝ E (c • z')).map_tsum hsumm
      have hev2 : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (-(A n).1) ^ k) z' =
          ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • (-(A n).1) ^ k) z' :=
        (ContinuousLinearMap.apply ℝ E z').map_tsum hsumm
      have hsumm_z' : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • (-(A n).1) ^ k) z') :=
        ((ContinuousLinearMap.apply ℝ E z').hasSum hsumm.hasSum).summable
      have hsmul_tsum : c • ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • (-(A n).1) ^ k) z' =
          ∑' k : ℕ, c • (((k.factorial : ℝ)⁻¹ • (-(A n).1) ^ k) z') :=
        ((c • ContinuousLinearMap.id 𝕜 E).restrictScalars ℝ).map_tsum hsumm_z'
      rw [hev1, hev2, hsmul_tsum]
      refine tsum_congr fun k => ?_
      simp only [smul_apply, hpow_c k]
      exact smul_comm ((k.factorial : ℝ)⁻¹) c _
    simp only [Bseq, TTld, smul_apply, sub_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, one_apply_eq_self]
    have hTc : (restrictScalarsLIE (T n) : E →L[ℝ] E) (c • z) =
        c • (restrictScalarsLIE (T n) : E →L[ℝ] E) z := map_smul (T n) c z
    rw [hTc, hexp_c, ← smul_sub]
    exact smul_comm ((d n)⁻¹) c _
  -- `ε_n → 0` and `d_n → 0`
  have hε_zero : Tendsto ε atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have heq : ε = fun n : ℕ => (1 / 100 : ℝ) * (1 / ((n : ℝ) + 1)) := by
      ext n; simp only [ε]; rw [one_div_mul_one_div]
    rw [heq]; simpa using h1.const_mul (1 / 100 : ℝ)
  have hd_zero : Tendsto d atTop (nhds 0) :=
    squeeze_zero (fun n => (hd_pos n).le) hd_le_ε hε_zero
  -- Prove `BTld ∈ skewLieSetOver 𝕜 (BanachUltrapower E 𝒰)`:
  have hBTld_𝕜 : ∀ (c : 𝕜) (a : BanachUltrapower E 𝒰), BTld (c • a) = c • BTld a := by
    intro c a
    obtain ⟨x, rfl⟩ : ∃ x : BoundedSeq E, BanachUltrapower.mk x = a := Quotient.exists_rep a
    change BanachUltrapower.mk ⟨fun n => Bseq n (c • x.seq n), _⟩ =
      BanachUltrapower.mk (BanachUltrapower.smulBoundedSeq c ⟨fun n => Bseq n (x.seq n), _⟩)
    exact congrArg BanachUltrapower.mk (BoundedSeq.ext (funext fun n => hBseq_𝕜 n c (x.seq n)))
  have hBTld_skew : IsExpSkewHermitian BTld := by
    -- Show `‖exp(t • BTld) a‖ = ‖a‖` for `t ≥ 0` first (via `TTld_n^{k_n} → exp(t • B_n)`), then all `t : ℝ`
    have hnonneg : ∀ (t : ℝ), 0 ≤ t → ∀ a : BanachUltrapower E 𝒰, ‖NormedSpace.exp (t • BTld) a‖ = ‖a‖ := by
      intro t ht a
      let k : ℕ → ℕ := fun n => Nat.floor (t / d n)
      have hpow_iso : ∀ n (m : ℕ) (z : E), ‖(TTld n ^ m) z‖ = ‖z‖ := fun n m z => by
        induction m with
        | zero => simp
        | succ m ih =>
            rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
              hTTld_iso n, ih]
      have hpow_norm : ∀ n (m : ℕ), ‖TTld n ^ m‖ ≤ 1 := fun n m =>
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
          rw [one_mul, hpow_iso n m z]
      have happrox : Tendsto (fun n => ‖NormedSpace.exp (t • Bseq n) - TTld n ^ k n‖) atTop (nhds 0) := by
        have hstep : ∀ n, ‖TTld n - NormedSpace.exp (d n • Bseq n)‖ ≤ d n ^ 2 * Real.exp (d n) := fun n => by
          have h1 : TTld n = 1 + d n • Bseq n := by
            simp only [Bseq, smul_smul, mul_inv_cancel₀ (hd_pos n).ne', one_smul]; abel
          rw [h1, norm_sub_rev, ← sub_sub]
          have hrem := norm_exp_sub_one_sub_le_alg (d n • Bseq n)
          have hnorm_dB : ‖d n • Bseq n‖ = d n := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hd_pos n), hBseq_norm n, mul_one]
          rwa [hnorm_dB] at hrem
        have htele : ∀ n, ‖TTld n ^ k n - NormedSpace.exp (((k n : ℝ) * d n) • Bseq n)‖ ≤
            t * d n * Real.exp (d n) * Real.exp t := fun n => by
          have hBpow : NormedSpace.exp (((k n : ℝ) * d n) • Bseq n) =
              NormedSpace.exp (d n • Bseq n) ^ k n := by
            rw [mul_smul, exp_nat_mul_real (k n) (d n • Bseq n)]
          rw [hBpow]
          have hkd : (k n : ℝ) * d n ≤ t := by
            have := Nat.floor_le (div_nonneg ht (hd_pos n).le)
            rwa [le_div_iff₀ (hd_pos n)] at this
          have hB_le : ∀ j : ℕ, j ≤ k n → ‖NormedSpace.exp (d n • Bseq n) ^ j‖ ≤ Real.exp t := by
            intro j hj
            have hej : NormedSpace.exp (d n • Bseq n) ^ j =
                NormedSpace.exp (((j : ℝ) * d n) • Bseq n) := by
              rw [← exp_nat_mul_real j (d n • Bseq n), smul_smul]
            rw [hej]
            refine (BanachUltrapower.norm_exp_clm_le _ (norm_nonneg _) le_rfl).trans (Real.exp_le_exp.mpr ?_)
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hBseq_norm n, mul_one]
            calc (j : ℝ) * d n ≤ (k n : ℝ) * d n :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (hd_pos n).le
              _ ≤ t := hkd
          -- Direct induction up to `k n`
          have hind : ∀ m : ℕ, m ≤ k n →
              ‖TTld n ^ m - NormedSpace.exp (d n • Bseq n) ^ m‖ ≤
                (m : ℝ) * ‖TTld n - NormedSpace.exp (d n • Bseq n)‖ * Real.exp t := by
            intro m hm
            induction m with
            | zero => simp
            | succ m ih =>
              have hsplit : TTld n ^ (m + 1) - NormedSpace.exp (d n • Bseq n) ^ (m + 1) =
                  TTld n * (TTld n ^ m - NormedSpace.exp (d n • Bseq n) ^ m) +
                  (TTld n - NormedSpace.exp (d n • Bseq n)) * NormedSpace.exp (d n • Bseq n) ^ m := by
                rw [pow_succ', pow_succ']; noncomm_ring
              rw [hsplit]
              have h1 : ‖TTld n * (TTld n ^ m - NormedSpace.exp (d n • Bseq n) ^ m)‖ ≤
                  ‖TTld n ^ m - NormedSpace.exp (d n • Bseq n) ^ m‖ := by
                calc _ ≤ ‖TTld n‖ * ‖TTld n ^ m - NormedSpace.exp (d n • Bseq n) ^ m‖ := norm_mul_le _ _
                  _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (by simpa using hpow_norm n 1) (norm_nonneg _)
                  _ = _ := one_mul _
              have h2 : ‖(TTld n - NormedSpace.exp (d n • Bseq n)) * NormedSpace.exp (d n • Bseq n) ^ m‖ ≤
                  ‖TTld n - NormedSpace.exp (d n • Bseq n)‖ * Real.exp t :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_left (hB_le m (Nat.le_of_succ_le hm)) (norm_nonneg _))
              have h3 := ih (Nat.le_of_succ_le hm)
              calc _ ≤ ‖TTld n * (TTld n ^ m - NormedSpace.exp (d n • Bseq n) ^ m)‖ +
                      ‖(TTld n - NormedSpace.exp (d n • Bseq n)) * NormedSpace.exp (d n • Bseq n) ^ m‖ :=
                    norm_add_le _ _
                _ ≤ _ := by push_cast; linarith
          calc ‖TTld n ^ k n - NormedSpace.exp (d n • Bseq n) ^ k n‖
              ≤ (k n : ℝ) * ‖TTld n - NormedSpace.exp (d n • Bseq n)‖ * Real.exp t := hind (k n) le_rfl
            _ ≤ (k n : ℝ) * (d n ^ 2 * Real.exp (d n)) * Real.exp t := by gcongr; exact hstep n
            _ = ((k n : ℝ) * d n) * d n * Real.exp (d n) * Real.exp t := by ring
            _ ≤ t * d n * Real.exp (d n) * Real.exp t := by gcongr
        have hrem_t : ∀ n, ‖NormedSpace.exp (t • Bseq n) - NormedSpace.exp (((k n : ℝ) * d n) • Bseq n)‖ ≤
            (d n + d n ^ 2 * Real.exp (d n)) * Real.exp t := fun n => by
          have hkd : (k n : ℝ) * d n ≤ t := by
            have := Nat.floor_le (div_nonneg ht (hd_pos n).le)
            rwa [le_div_iff₀ (hd_pos n)] at this
          have hkd_hi : t - (k n : ℝ) * d n ≤ d n := by
            have := (Nat.lt_floor_add_one (t / d n)).le
            rw [div_le_iff₀ (hd_pos n)] at this
            linarith
          let s : ℝ := t - (k n : ℝ) * d n
          have hs0 : 0 ≤ s := by linarith
          have hs_le : s ≤ d n := hkd_hi
          have hfac : NormedSpace.exp (t • Bseq n) - NormedSpace.exp (((k n : ℝ) * d n) • Bseq n) =
              NormedSpace.exp (((k n : ℝ) * d n) • Bseq n) * (NormedSpace.exp (s • Bseq n) - 1) := by
            rw [mul_sub, mul_one, ← exp_add_of_commute_alg (𝕂 := ℝ)
              (((Commute.refl (Bseq n)).smul_left _).smul_right _)]
            rw [← add_smul, show (k n : ℝ) * d n + s = t by simp only [s]; ring]
          rw [hfac]
          have h1 : ‖NormedSpace.exp (((k n : ℝ) * d n) • Bseq n)‖ ≤ Real.exp t := by
            refine (BanachUltrapower.norm_exp_clm_le _ (norm_nonneg _) le_rfl).trans (Real.exp_le_exp.mpr ?_)
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hBseq_norm n, mul_one]
            exact hkd
          have h2 : ‖NormedSpace.exp (s • Bseq n) - 1‖ ≤ d n + d n ^ 2 * Real.exp (d n) := by
            have hnorm_sB : ‖s • Bseq n‖ = s := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, hBseq_norm n, mul_one]
            have hrem := norm_exp_sub_one_sub_le_alg (s • Bseq n)
            rw [hnorm_sB] at hrem
            have htri : ‖NormedSpace.exp (s • Bseq n) - 1‖ ≤ s + s ^ 2 * Real.exp s := by
              have := norm_add_le (NormedSpace.exp (s • Bseq n) - 1 - s • Bseq n) (s • Bseq n)
              rw [sub_add_cancel, hnorm_sB] at this
              linarith
            have hsq : s ^ 2 ≤ d n ^ 2 := pow_le_pow_left₀ hs0 hs_le 2
            have hex : Real.exp s ≤ Real.exp (d n) := Real.exp_le_exp.mpr hs_le
            have hprod : s ^ 2 * Real.exp s ≤ d n ^ 2 * Real.exp (d n) :=
              mul_le_mul hsq hex (Real.exp_pos s).le (sq_nonneg (d n))
            linarith
          calc ‖NormedSpace.exp (((k n : ℝ) * d n) • Bseq n) * (NormedSpace.exp (s • Bseq n) - 1)‖
              ≤ ‖NormedSpace.exp (((k n : ℝ) * d n) • Bseq n)‖ * ‖NormedSpace.exp (s • Bseq n) - 1‖ :=
                norm_mul_le _ _
            _ ≤ Real.exp t * (d n + d n ^ 2 * Real.exp (d n)) :=
                mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos t).le
            _ = (d n + d n ^ 2 * Real.exp (d n)) * Real.exp t := mul_comm _ _
        have hsum_le : ∀ n, ‖NormedSpace.exp (t • Bseq n) - TTld n ^ k n‖ ≤
            (t * d n * Real.exp (d n) + d n + d n ^ 2 * Real.exp (d n)) * Real.exp t := fun n => by
          have htri : ‖NormedSpace.exp (t • Bseq n) - TTld n ^ k n‖ ≤
              ‖NormedSpace.exp (t • Bseq n) - NormedSpace.exp (((k n : ℝ) * d n) • Bseq n)‖ +
              ‖TTld n ^ k n - NormedSpace.exp (((k n : ℝ) * d n) • Bseq n)‖ := by
            have heq : NormedSpace.exp (t • Bseq n) - TTld n ^ k n =
                (NormedSpace.exp (t • Bseq n) - NormedSpace.exp (((k n : ℝ) * d n) • Bseq n)) -
                (TTld n ^ k n - NormedSpace.exp (((k n : ℝ) * d n) • Bseq n)) := by abel
            rw [heq]; exact norm_sub_le _ _
          linarith [hrem_t n, htele n]
        have hrhs_zero : Tendsto (fun n => (t * d n * Real.exp (d n) + d n + d n ^ 2 * Real.exp (d n)) * Real.exp t)
            atTop (nhds 0) := by
          have hexp_d : Tendsto (fun n => Real.exp (d n)) atTop (nhds 1) := by
            have h1 := (Real.continuous_exp.tendsto 0).comp hd_zero
            rw [Real.exp_zero] at h1
            exact h1
          have h1 : Tendsto (fun n => t * d n * Real.exp (d n)) atTop (nhds 0) := by
            simpa using (hd_zero.const_mul t).mul hexp_d
          have h2 : Tendsto (fun n => d n ^ 2 * Real.exp (d n)) atTop (nhds 0) := by
            simpa using (hd_zero.pow 2).mul hexp_d
          simpa using ((h1.add hd_zero).add h2).mul_const (Real.exp t)
        exact squeeze_zero (fun n => norm_nonneg _) hsum_le hrhs_zero
      -- Pass to `BanachUltrapower E 𝒰` via `exp_ultraCLM`
      have hsmul_U : t • BTld = BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => t • Bseq n)
          ⟨|t|, abs_nonneg t, fun n => by rw [norm_smul, Real.norm_eq_abs, hBseq_norm n, mul_one]⟩ :=
        (BanachUltrapower.ultraCLM_smul t Bseq hBseq_bdd).symm
      rw [hsmul_U, BanachUltrapower.exp_ultraCLM]
      obtain ⟨x, rfl⟩ : ∃ x : BoundedSeq E, BanachUltrapower.mk x = a := Quotient.exists_rep a
      have hdiff_zero : ‖BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => NormedSpace.exp (t • Bseq n))
            ⟨Real.exp |t|, (Real.exp_pos |t|).le, fun n =>
              BanachUltrapower.norm_exp_clm_le _ (abs_nonneg t)
                (by rw [norm_smul, Real.norm_eq_abs, hBseq_norm n, mul_one])⟩ (BanachUltrapower.mk x) -
          BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => TTld n ^ k n)
            ⟨1, zero_le_one, fun n => hpow_norm n (k n)⟩ (BanachUltrapower.mk x)‖ = 0 := by
        rw [← sub_apply, ← BanachUltrapower.ultraCLM_sub]
        apply le_antisymm _ (norm_nonneg _)
        refine le_of_forall_pos_le_add fun η hη => ?_
        rw [zero_add]
        have hev : ∀ᶠ n in (𝒰 : Filter ℕ), ‖NormedSpace.exp (t • Bseq n) - TTld n ^ k n‖ ≤
            η / (‖(BanachUltrapower.mk x : BanachUltrapower E 𝒰)‖ + 1) := by
          have hpos : 0 < η / (‖(BanachUltrapower.mk x : BanachUltrapower E 𝒰)‖ + 1) := by positivity
          exact ((happrox.mono_left hyperfilter_le_atTop).eventually (Iio_mem_nhds hpos)).mono
            fun _ h => h.le
        have hdiff_bdd : ∃ C : ℝ, 0 ≤ C ∧
            ∀ n, ‖NormedSpace.exp (t • Bseq n) - TTld n ^ k n‖ ≤ C :=
          ⟨Real.exp |t| + 1, by positivity, fun n => (norm_sub_le _ _).trans
            (add_le_add (BanachUltrapower.norm_exp_clm_le _ (abs_nonneg t)
              (by rw [norm_smul, Real.norm_eq_abs, hBseq_norm n, mul_one])) (hpow_norm n (k n)))⟩
        have hop := BanachUltrapower.norm_ultraCLM_le_of_eventually (𝒰 := 𝒰)
          (fun n => NormedSpace.exp (t • Bseq n) - TTld n ^ k n) hdiff_bdd (by positivity) hev
        calc _ ≤ ‖BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => NormedSpace.exp (t • Bseq n) - TTld n ^ k n)
                  hdiff_bdd‖ *
                ‖(BanachUltrapower.mk x : BanachUltrapower E 𝒰)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (η / (‖(BanachUltrapower.mk x : BanachUltrapower E 𝒰)‖ + 1)) *
                ‖(BanachUltrapower.mk x : BanachUltrapower E 𝒰)‖ :=
              mul_le_mul_of_nonneg_right hop (norm_nonneg _)
          _ ≤ η := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              nlinarith [norm_nonneg (BanachUltrapower.mk x : BanachUltrapower E 𝒰)]
      have heq_apply : BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => NormedSpace.exp (t • Bseq n))
            ⟨Real.exp |t|, (Real.exp_pos |t|).le, fun n =>
              BanachUltrapower.norm_exp_clm_le _ (abs_nonneg t)
                (by rw [norm_smul, Real.norm_eq_abs, hBseq_norm n, mul_one])⟩
            (BanachUltrapower.mk x) =
          BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => TTld n ^ k n)
            ⟨1, zero_le_one, fun n => hpow_norm n (k n)⟩ (BanachUltrapower.mk x) :=
        sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)
      rw [heq_apply, BanachUltrapower.ultraCLM_mk]
      obtain ⟨Cx, hCx, hx⟩ := x.bdd
      have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖(TTld n ^ k n) (x.seq n)‖ ≤ C :=
        ⟨Cx, hCx, fun n => (hpow_iso n (k n) (x.seq n)).le.trans (hx n)⟩
      have h1 : Tendsto (fun n => ‖x.seq n‖) (𝒰 : Filter ℕ)
          (nhds ‖(BanachUltrapower.mk ⟨fun n => (TTld n ^ k n) (x.seq n), hbd⟩ :
            BanachUltrapower E 𝒰)‖) :=
        Tendsto.congr (fun n => hpow_iso n (k n) (x.seq n))
          (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) ⟨fun n => (TTld n ^ k n) (x.seq n), hbd⟩)
      exact tendsto_nhds_unique h1 (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) x)
    -- Extend from `t ≥ 0` to all `t : ℝ`
    intro t a
    rcases le_or_gt 0 t with ht | ht
    · exact hnonneg t ht a
    · have hneg : 0 ≤ -t := by linarith
      have hcancel : NormedSpace.exp ((-t) • BTld) (NormedSpace.exp (t • BTld) a) = a := by
        have hmul : NormedSpace.exp ((-t) • BTld) * NormedSpace.exp (t • BTld) = 1 := by
          rw [← exp_add_of_commute_alg (𝕂 := ℝ) (((Commute.refl BTld).smul_left (-t)).smul_right t)]
          rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
        have := congrArg (fun S => S a) hmul
        simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this
      have h1 := hnonneg (-t) hneg (NormedSpace.exp (t • BTld) a)
      rw [hcancel] at h1
      exact h1.symm
  -- Finally, show `1 ≤ ‖BTld - diagCLM B‖` for every `B ∈ skewLieSetOver 𝕜 E` via `hBCH`!
  refine ⟨BTld, ⟨hBTld_𝕜, hBTld_skew⟩,
    BanachUltrapower.norm_ultraCLM_le_of_eventually Bseq hBseq_bdd zero_le_one
      (Eventually.of_forall fun n => (hBseq_norm n).le), ?_⟩
  intro B hB
  -- For sufficiently large `n`, `2 * (‖A n‖ + d n * ‖B‖) < log 2` and BCH norm `≤ 1/10`,
  -- so `exp(A n) * exp(d n • B) ∈ K₀`, giving `‖TTld n - exp(d n • B)‖ ≥ d n` and `‖Bseq n - B‖ ≥ 1 - O(d n)`!
  have hdist_lo : ∀ ε' > (0 : ℝ), 1 - ε' ≤
      ‖BTld - BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => B) ⟨‖B‖, norm_nonneg B, fun _ => le_rfl⟩‖ := by
    intro ε' hε'
    -- Find `N` such that for all `n ≥ N`, `‖A n‖ + d n * ‖B‖ ≤ 1 / 40` and `d n * ‖B‖^2 * exp (d n * ‖B‖) < ε'`
    have hA_zero : Tendsto (fun n => ‖(A n).1‖) atTop (nhds 0) :=
      squeeze_zero (fun n => norm_nonneg _) hA_le_ε (by simpa using hε_zero.const_mul 4)
    have hsum_zero : Tendsto (fun n => ‖(A n).1‖ + d n * ‖B‖) atTop (nhds 0) := by
      simpa using hA_zero.add (hd_zero.mul_const ‖B‖)
    have herr_zero : Tendsto (fun n => d n * ‖B‖ ^ 2 * Real.exp (d n * ‖B‖)) atTop (nhds 0) := by
      have hexp : Tendsto (fun n => Real.exp (d n * ‖B‖)) atTop (nhds 1) := by
        have hmul : Tendsto (fun n => d n * ‖B‖) atTop (nhds 0) := by
          simpa using hd_zero.mul_const ‖B‖
        have h1 := (Real.continuous_exp.tendsto 0).comp hmul
        rw [Real.exp_zero] at h1
        exact h1
      simpa using (hd_zero.mul_const (‖B‖ ^ 2)).mul hexp
    have hev_small : ∀ᶠ n in atTop, ‖(A n).1‖ + d n * ‖B‖ < 1 / 40 ∧
        d n * ‖B‖ ^ 2 * Real.exp (d n * ‖B‖) < ε' / 2 :=
      (hsum_zero.eventually (Iio_mem_nhds (by norm_num))).and
        (herr_zero.eventually (Iio_mem_nhds (half_pos hε')))
    -- For any `n` satisfying `hev_small`, `‖Bseq n - B‖ ≥ 1 - ε' / 2`
    have hstep_ge : ∀ᶠ n in atTop, 1 - ε' / 2 ≤ ‖Bseq n - B‖ := by
      filter_upwards [hev_small] with n ⟨hsm, herr⟩
      have hlog2 : 2 * (‖(A n).1‖ + ‖d n • B‖) < Real.log 2 := by
        have hnorm_dB : ‖d n • B‖ = d n * ‖B‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hd_pos n)]
        rw [hnorm_dB]
        have := Real.log_two_gt_d9
        linarith
      obtain ⟨C, hC_mem, hC_exp, hC_norm⟩ := hBCH E (skewLieSetOver 𝕜 E)
        (isNormClosedLieSubalgebra_skewLieSetOver 𝕜 E) (A n).1 (A n).2 (d n • B)
        ((isNormClosedLieSubalgebra_skewLieSetOver 𝕜 E).2.2.2.1 (d n) B hB) hlog2
      have hC_r₀ : ‖C‖ ≤ r₀ := by
        have hnorm_dB : ‖d n • B‖ = d n * ‖B‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hd_pos n)]
        rw [hnorm_dB] at hC_norm
        -- The exponent is below `1 / 20`, so `2 - exp(·) ≥ 0.9` and `-log(2 - exp(·)) / 2 ≤ 0.1`.
        have hu : 2 * (‖(A n).1‖ + d n * ‖B‖) < 1 / 20 := by linarith
        have hexp_le : Real.exp (2 * (‖(A n).1‖ + d n * ‖B‖)) ≤ Real.exp (1 / 20 : ℝ) :=
          Real.exp_le_exp.mpr hu.le
        have hexp_120 : Real.exp (1 / 20 : ℝ) ≤ 11 / 10 := by
          have := Real.exp_bound (x := (1 / 20 : ℝ)) (by norm_num : |(1 / 20 : ℝ)| ≤ 1) (n := 2) (by norm_num)
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at this
          simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
            Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at this
          rw [abs_le] at this
          norm_num at this
          linarith [this.2]
        have h2sub : (9 / 10 : ℝ) ≤ 2 - Real.exp (2 * (‖(A n).1‖ + d n * ‖B‖)) := by linarith
        have hlog_le : -Real.log (2 - Real.exp (2 * (‖(A n).1‖ + d n * ‖B‖))) ≤ -Real.log (9 / 10 : ℝ) :=
          neg_le_neg (Real.log_le_log (by norm_num) h2sub)
        have hneg_log : -Real.log (9 / 10 : ℝ) ≤ 1 / 5 := by
          rw [neg_le, ← Real.log_exp (-(1 / 5 : ℝ))]
          refine Real.log_le_log (Real.exp_pos _) ?_
          have h1 : Real.exp (-(1 / 5 : ℝ)) = (Real.exp (1 / 5 : ℝ))⁻¹ := Real.exp_neg _
          rw [h1]
          have h2 : (10 / 9 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by
            have := Real.add_one_le_exp (1 / 5 : ℝ)
            linarith
          have h3 := inv_anti₀ (by norm_num : (0 : ℝ) < 10 / 9) h2
          norm_num at h3
          exact h3
        change ‖C‖ ≤ 1 / 10
        linarith
      -- Therefore `exp(A n) * exp(d n • B) = exp C ∈ K₀`!
      have hprod_K₀ : NormedSpace.exp (A n).1 * NormedSpace.exp (d n • B) ∈ K₀ := by
        rw [← hC_exp]
        exact ⟨⟨C, hC_mem⟩, by simpa [ballF, Metric.mem_closedBall, dist_zero_right] using hC_r₀, rfl⟩
      have hmin := hA_min n _ hprod_K₀
      have hTTld_ge : d n ≤ ‖TTld n - NormedSpace.exp (d n • B)‖ := by
        have hmul : TTld n - NormedSpace.exp (d n • B) =
            NormedSpace.exp (-(A n).1) *
              ((restrictScalarsLIE (T n) : E →L[ℝ] E) -
                NormedSpace.exp (A n).1 * NormedSpace.exp (d n • B)) := by
          have hinv : NormedSpace.exp (-(A n).1) * NormedSpace.exp (A n).1 = 1 := by
            rw [← exp_add_of_commute_alg (𝕂 := ℝ) (by rw [Commute, SemiconjBy]; simp)]
            rw [neg_add_cancel, NormedSpace.exp_zero]
          simp only [TTld, mul_sub, ← mul_assoc, hinv, one_mul]
        have hnorm_eq : ‖TTld n - NormedSpace.exp (d n • B)‖ =
            ‖(restrictScalarsLIE (T n) : E →L[ℝ] E) -
              NormedSpace.exp (A n).1 * NormedSpace.exp (d n • B)‖ := by
          rw [hmul]
          apply le_antisymm
          · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
            have h1 : -(A n).1 = (-1 : ℝ) • (A n).1 := by simp
            simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h1]
            rw [(A n).2.2 (-1) _]
            exact ContinuousLinearMap.le_opNorm _ z
          · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
            have h1 : -(A n).1 = (-1 : ℝ) • (A n).1 := by simp
            have h2 := (NormedSpace.exp (-(A n).1) *
              ((restrictScalarsLIE (T n) : E →L[ℝ] E) -
                NormedSpace.exp (A n).1 * NormedSpace.exp (d n • B))).le_opNorm z
            have hiso : ‖(NormedSpace.exp (-(A n).1) *
                ((restrictScalarsLIE (T n) : E →L[ℝ] E) -
                  NormedSpace.exp (A n).1 * NormedSpace.exp (d n • B))) z‖ =
                ‖((restrictScalarsLIE (T n) : E →L[ℝ] E) -
                  NormedSpace.exp (A n).1 * NormedSpace.exp (d n • B)) z‖ := by
              rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h1]
              exact (A n).2.2 (-1) _
            rw [hiso] at h2
            exact h2
        rw [hnorm_eq]
        exact hmin
      -- Divide by `d n`: `1 ≤ ‖Bseq n - B‖ + d n * ‖B‖^2 * exp(d n * ‖B‖)`
      have htri : ‖TTld n - NormedSpace.exp (d n • B)‖ ≤
          ‖(TTld n - 1) - d n • B‖ + ‖NormedSpace.exp (d n • B) - 1 - d n • B‖ := by
        have heq : TTld n - NormedSpace.exp (d n • B) =
            ((TTld n - 1) - d n • B) - (NormedSpace.exp (d n • B) - 1 - d n • B) := by abel
        rw [heq]; exact norm_sub_le _ _
      have hrem := norm_exp_sub_one_sub_le_alg (d n • B)
      have hnorm_dB : ‖d n • B‖ = d n * ‖B‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hd_pos n)]
      rw [hnorm_dB] at hrem
      have hscale : ‖(TTld n - 1) - d n • B‖ = d n * ‖Bseq n - B‖ := by
        have heq : (TTld n - 1) - d n • B = d n • (Bseq n - B) := by
          simp only [Bseq, smul_sub, smul_smul, mul_inv_cancel₀ (hd_pos n).ne', one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (hd_pos n)]
      rw [hscale] at htri
      have hbound : d n ≤ d n * ‖Bseq n - B‖ + (d n * ‖B‖) ^ 2 * Real.exp (d n * ‖B‖) := by linarith
      have hdiv : 1 ≤ ‖Bseq n - B‖ + d n * ‖B‖ ^ 2 * Real.exp (d n * ‖B‖) := by
        have hfact : d n * 1 ≤ d n * (‖Bseq n - B‖ + d n * ‖B‖ ^ 2 * Real.exp (d n * ‖B‖)) := by
          have : d n * (‖Bseq n - B‖ + d n * ‖B‖ ^ 2 * Real.exp (d n * ‖B‖)) =
              d n * ‖Bseq n - B‖ + (d n * ‖B‖) ^ 2 * Real.exp (d n * ‖B‖) := by ring
          linarith
        exact le_of_mul_le_mul_left hfact (hd_pos n)
      linarith
    -- Pick unit vectors `u_n ∈ S_E` with `‖(Bseq n - B) u_n‖ ≥ ‖Bseq n - B‖ - ε' / 2`
    have hpick : ∀ n : ℕ, ∃ u : E, ‖u‖ = 1 ∧ ‖Bseq n - B‖ - ε' / 2 ≤ ‖(Bseq n - B) u‖ := by
      intro n
      by_cases h0 : ‖Bseq n - B‖ = 0
      · refine ⟨x₀, hx₀, ?_⟩
        rw [h0]; linarith [norm_nonneg ((Bseq n - B) x₀)]
      · have hlt : ‖Bseq n - B‖ - ε' / 2 < ‖Bseq n - B‖ := by linarith
        obtain ⟨v, hv_le, hv_gt⟩ := ContinuousLinearMap.exists_lt_apply_of_lt_opNorm (Bseq n - B) hlt
        by_cases hv0 : v = 0
        · subst hv0; simp only [map_zero, norm_zero] at hv_gt
          refine ⟨x₀, hx₀, by linarith [norm_nonneg ((Bseq n - B) x₀)]⟩
        · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvpos,
            inv_mul_cancel₀ hvpos.ne'], ?_⟩
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvpos]
          have hinv : 1 ≤ ‖v‖⁻¹ := one_le_inv₀ hvpos |>.mpr hv_le.le
          have hmul : ‖(Bseq n - B) v‖ ≤ ‖v‖⁻¹ * ‖(Bseq n - B) v‖ :=
            le_mul_of_one_le_left (norm_nonneg _) hinv
          linarith
    choose u hu1 hu_ge using hpick
    let useq : BoundedSeq E := ⟨u, 1, zero_le_one, fun n => (hu1 n).le⟩
    have hu_norm : ‖(BanachUltrapower.mk useq : BanachUltrapower E 𝒰)‖ = 1 :=
      tendsto_nhds_unique (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) useq)
        (tendsto_const_nhds.congr fun n => (hu1 n).symm)
    have hle_op := (BTld - BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => B)
      ⟨‖B‖, norm_nonneg B, fun _ => le_rfl⟩).le_opNorm (BanachUltrapower.mk useq)
    rw [hu_norm, mul_one] at hle_op
    have hge_apply : 1 - ε' ≤
        ‖(BTld - BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => B)
          ⟨‖B‖, norm_nonneg B, fun _ => le_rfl⟩) (BanachUltrapower.mk useq)‖ := by
      show 1 - ε' ≤ ‖(BanachUltrapower.ultraCLM (𝒰 := 𝒰) Bseq hBseq_bdd -
        BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => B)
          ⟨‖B‖, norm_nonneg B, fun _ => le_rfl⟩) (BanachUltrapower.mk useq)‖
      rw [← BanachUltrapower.ultraCLM_sub, BanachUltrapower.ultraCLM_mk]
      refine BanachUltrapower.le_norm_mk_of_eventually ?_
      filter_upwards [hyperfilter_le_atTop hstep_ge] with n hn
      change 1 - ε' ≤ ‖(Bseq n - B) (u n)‖
      linarith [hu_ge n]
    exact hge_apply.trans hle_op
  -- Cleanly close from `∀ ε' > 0, 1 - ε' ≤ ‖...‖`
  by_contra hlt
  push Not at hlt
  have h1 := hdist_lo ((1 - ‖BTld - BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => B)
    ⟨‖B‖, norm_nonneg B, fun _ => le_rfl⟩‖) / 2) (by linarith)
  linarith

/-! Elementary facts about `restrictScalarsLIE T` viewed as a real continuous linear map. -/

omit [CompleteSpace E] in
private theorem rsLIE_apply (T : E ≃ₗᵢ[𝕜] E) (z : E) :
    (restrictScalarsLIE T : E →L[ℝ] E) z = T z :=
  rfl

omit [CompleteSpace E] in
private theorem rsLIE_map_smul (T : E ≃ₗᵢ[𝕜] E) (c : 𝕜) (z : E) :
    (restrictScalarsLIE T : E →L[ℝ] E) (c • z) = c • (restrictScalarsLIE T : E →L[ℝ] E) z :=
  map_smul T c z

omit [CompleteSpace E] in
private theorem rsLIE_norm_map (T : E ≃ₗᵢ[𝕜] E) (z : E) :
    ‖(restrictScalarsLIE T : E →L[ℝ] E) z‖ = ‖z‖ := by
  rw [rsLIE_apply]
  exact T.norm_map z

omit [CompleteSpace E] in
private theorem rsLIE_symm_mul (T : E ≃ₗᵢ[𝕜] E) :
    (restrictScalarsLIE T.symm : E →L[ℝ] E) * (restrictScalarsLIE T : E →L[ℝ] E) = 1 := by
  ext y
  rw [mul_apply_eq_comp, one_apply_eq_self, rsLIE_apply, rsLIE_apply]
  exact T.symm_apply_apply y

omit [CompleteSpace E] in
private theorem rsLIE_mul_symm (T : E ≃ₗᵢ[𝕜] E) :
    (restrictScalarsLIE T : E →L[ℝ] E) * (restrictScalarsLIE T.symm : E →L[ℝ] E) = 1 := by
  ext y
  rw [mul_apply_eq_comp, one_apply_eq_self, rsLIE_apply, rsLIE_apply]
  exact T.apply_symm_apply y

end DimensionJump

/-! ## 3. Iterated-Ultrapower Tower and MT Inductive Limit `X_∞` -/

section InductiveLimitConstruction

variable (𝕜 : Type) [RCLike 𝕜]

/-- One stage of the iterated-ultrapower tower over `𝕜` in universe `u`, bundling its
Banach / `𝕜`-normed / uniformly convex instances to avoid recursive typeclass diamonds. -/
structure TowerStage where
  carrier : Type u
  [nag : NormedAddCommGroup carrier]
  [nsR : NormedSpace ℝ carrier]
  [nsK : NormedSpace 𝕜 carrier]
  [tower : IsScalarTower ℝ 𝕜 carrier]
  [comp : CompleteSpace carrier]
  [uc : UniformConvexSpace carrier]

attribute [instance] TowerStage.nag TowerStage.nsR TowerStage.nsK TowerStage.tower
  TowerStage.comp TowerStage.uc

/-- Advance one stage by taking the Banach ultrapower along `𝒰`. -/
noncomputable def TowerStage.next {𝕜 : Type} [RCLike 𝕜] (S : TowerStage.{u} 𝕜) (𝒰 : Ultrafilter ℕ) :
    TowerStage.{u} 𝕜 where
  carrier := BanachUltrapower S.carrier 𝒰
  nag := inferInstance
  nsR := inferInstance
  nsK := inferInstance
  tower := inferInstance
  comp := inferInstance
  uc := BanachUltrapower.uniformConvexSpace_ultrapower (E := S.carrier) (𝒰 := 𝒰)

variable (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
  [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y] [UniformConvexSpace Y] (𝒰 : Ultrafilter ℕ)

/-- The `k`-th stage `X_k` of the iterated ultrapower tower (`X_0 = Y`, `X_{k+1} = X_k^𝒰`). -/
noncomputable def iterStage : ℕ → TowerStage.{u} 𝕜
  | 0 => ⟨Y⟩
  | k + 1 => (iterStage k).next 𝒰

/-- Carrier type of the `k`-th stage `X_k`. -/
abbrev Stage (k : ℕ) : Type u := (iterStage 𝕜 Y 𝒰 k).carrier

/-- Canonical isometric `𝕜`-linear embedding `X_k →ₗᵢ[𝕜] X_{k+1}`. -/
noncomputable def stageStep (k : ℕ) : Stage 𝕜 Y 𝒰 k →ₗᵢ[𝕜] Stage 𝕜 Y 𝒰 (k + 1) :=
  BanachUltrapower.diagEmbedOver 𝕜 (Stage 𝕜 Y 𝒰 k) 𝒰

/-- Transition isometric `𝕜`-linear embedding `X_j →ₗᵢ[𝕜] X_k` for `j ≤ k`. -/
noncomputable def stageEmb {j k : ℕ} (h : j ≤ k) : Stage 𝕜 Y 𝒰 j →ₗᵢ[𝕜] Stage 𝕜 Y 𝒰 k :=
  Nat.leRecOn h (fun {m} ih => (stageStep 𝕜 Y 𝒰 m).comp ih) LinearIsometry.id

theorem stageEmb_refl (k : ℕ) (x : Stage 𝕜 Y 𝒰 k) :
    stageEmb 𝕜 Y 𝒰 (le_refl k) x = x := by
  simp only [stageEmb, Nat.leRecOn_self]; rfl

theorem stageEmb_succ {j k : ℕ} (h : j ≤ k) (x : Stage 𝕜 Y 𝒰 j) :
    stageEmb 𝕜 Y 𝒰 (Nat.le_succ_of_le h) x = stageStep 𝕜 Y 𝒰 k (stageEmb 𝕜 Y 𝒰 h x) := by
  simp only [stageEmb, Nat.leRecOn_succ h]; rfl

theorem stageEmb_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : Stage 𝕜 Y 𝒰 i) :
    stageEmb 𝕜 Y 𝒰 (hij.trans hjk) x = stageEmb 𝕜 Y 𝒰 hjk (stageEmb 𝕜 Y 𝒰 hij x) := by
  induction hjk with
  | refl => rw [stageEmb_refl]
  | @step m hjm ih =>
      rw [stageEmb_succ 𝕜 Y 𝒰 (hij.trans hjm), stageEmb_succ 𝕜 Y 𝒰 hjm, ih]

/-- Compatible contractive `𝕜`-linear weak-limit projection `Q_k : X_k →L[𝕜] Y`. -/
noncomputable def stageProj : ∀ k : ℕ, Stage 𝕜 Y 𝒰 k →L[𝕜] Y
  | 0 => ContinuousLinearMap.id 𝕜 Y
  | k + 1 => (stageProj k).comp (BanachUltrapower.ultraWeakProjOver 𝕜 (Stage 𝕜 Y 𝒰 k) 𝒰)

theorem norm_stageProj_le (k : ℕ) : ‖stageProj 𝕜 Y 𝒰 k‖ ≤ 1 := by
  induction k with
  | zero =>
      change ‖ContinuousLinearMap.id 𝕜 Y‖ ≤ 1
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp
  | succ k ih =>
      calc ‖stageProj 𝕜 Y 𝒰 (k + 1)‖
          ≤ ‖stageProj 𝕜 Y 𝒰 k‖ * ‖BanachUltrapower.ultraWeakProjOver 𝕜 (Stage 𝕜 Y 𝒰 k) 𝒰‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * 1 := mul_le_mul ih (BanachUltrapower.norm_ultraWeakProjOver_le (𝕜 := 𝕜))
            (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

theorem stageProj_step (k : ℕ) (x : Stage 𝕜 Y 𝒰 k) :
    stageProj 𝕜 Y 𝒰 (k + 1) (stageStep 𝕜 Y 𝒰 k x) = stageProj 𝕜 Y 𝒰 k x := by
  change stageProj 𝕜 Y 𝒰 k
    (BanachUltrapower.ultraWeakProjOver 𝕜 (Stage 𝕜 Y 𝒰 k) 𝒰
      (BanachUltrapower.diagEmbedOver 𝕜 (Stage 𝕜 Y 𝒰 k) 𝒰 x)) = stageProj 𝕜 Y 𝒰 k x
  rw [BanachUltrapower.ultraWeakProjOver_diagEmbedOver]

theorem stageProj_emb {j k : ℕ} (h : j ≤ k) (x : Stage 𝕜 Y 𝒰 j) :
    stageProj 𝕜 Y 𝒰 k (stageEmb 𝕜 Y 𝒰 h x) = stageProj 𝕜 Y 𝒰 j x := by
  induction h with
  | refl => rw [stageEmb_refl]
  | @step m hjm ih =>
      rw [stageEmb_succ 𝕜 Y 𝒰 hjm, stageProj_step, ih]

/-! ### Algebraic Direct Limit `PreLimit` (`⋃_k X_k`) -/

/-- Equivalence relation identifying `x ∈ X_j` with `y ∈ X_k` when their images agree in `X_{max j k}`. -/
def preLimitRel (p q : Σ k : ℕ, Stage 𝕜 Y 𝒰 k) : Prop :=
  stageEmb 𝕜 Y 𝒰 (le_max_left p.1 q.1) p.2 = stageEmb 𝕜 Y 𝒰 (le_max_right p.1 q.1) q.2

theorem preLimitRel_iff_exists {p q : Σ k : ℕ, Stage 𝕜 Y 𝒰 k} :
    preLimitRel 𝕜 Y 𝒰 p q ↔
      ∃ (m : ℕ) (hp : p.1 ≤ m) (hq : q.1 ≤ m),
        stageEmb 𝕜 Y 𝒰 hp p.2 = stageEmb 𝕜 Y 𝒰 hq q.2 := by
  constructor
  · intro h
    exact ⟨max p.1 q.1, le_max_left _ _, le_max_right _ _, h⟩
  · rintro ⟨m, hp, hq, heq⟩
    have hm : max p.1 q.1 ≤ m := max_le hp hq
    apply (stageEmb 𝕜 Y 𝒰 hm).injective
    rw [← stageEmb_trans, ← stageEmb_trans]
    exact heq

def preLimitSetoid : Setoid (Σ k : ℕ, Stage 𝕜 Y 𝒰 k) where
  r := preLimitRel 𝕜 Y 𝒰
  iseqv :=
    { refl := fun p => by
        rw [preLimitRel_iff_exists]
        exact ⟨p.1, le_refl _, le_refl _, rfl⟩
      symm := fun {p q} h => by
        rw [preLimitRel_iff_exists] at h ⊢
        obtain ⟨m, hp, hq, heq⟩ := h
        exact ⟨m, hq, hp, heq.symm⟩
      trans := fun {p q r} hpq hqr => by
        rw [preLimitRel_iff_exists] at hpq hqr ⊢
        obtain ⟨m₁, hp₁, hq₁, h1⟩ := hpq
        obtain ⟨m₂, hq₂, hr₂, h2⟩ := hqr
        let m := max m₁ m₂
        refine ⟨m, hp₁.trans (le_max_left _ _), hr₂.trans (le_max_right _ _), ?_⟩
        calc stageEmb 𝕜 Y 𝒰 (hp₁.trans (le_max_left m₁ m₂)) p.2
            = stageEmb 𝕜 Y 𝒰 (le_max_left m₁ m₂) (stageEmb 𝕜 Y 𝒰 hp₁ p.2) := stageEmb_trans ..
          _ = stageEmb 𝕜 Y 𝒰 (le_max_left m₁ m₂) (stageEmb 𝕜 Y 𝒰 hq₁ q.2) := by rw [h1]
          _ = stageEmb 𝕜 Y 𝒰 (hq₁.trans (le_max_left m₁ m₂)) q.2 := (stageEmb_trans ..).symm
          _ = stageEmb 𝕜 Y 𝒰 (hq₂.trans (le_max_right m₁ m₂)) q.2 := rfl
          _ = stageEmb 𝕜 Y 𝒰 (le_max_right m₁ m₂) (stageEmb 𝕜 Y 𝒰 hq₂ q.2) := stageEmb_trans ..
          _ = stageEmb 𝕜 Y 𝒰 (le_max_right m₁ m₂) (stageEmb 𝕜 Y 𝒰 hr₂ r.2) := by rw [h2]
          _ = stageEmb 𝕜 Y 𝒰 (hr₂.trans (le_max_right m₁ m₂)) r.2 := (stageEmb_trans ..).symm }

/-- Algebraic direct limit `⋃_{k=0}^∞ X_k` with its canonical norm. -/
def PreLimit : Type u := Quotient (preLimitSetoid 𝕜 Y 𝒰)

namespace PreLimit

variable {𝕜 Y 𝒰}

/-- Canonical injection of stage `k` into `PreLimit`. -/
def ofStage (k : ℕ) (x : Stage 𝕜 Y 𝒰 k) : PreLimit 𝕜 Y 𝒰 :=
  Quotient.mk (preLimitSetoid 𝕜 Y 𝒰) ⟨k, x⟩

theorem ofStage_eq_of_le {j k : ℕ} (h : j ≤ k) (x : Stage 𝕜 Y 𝒰 j) :
    ofStage k (stageEmb 𝕜 Y 𝒰 h x) = ofStage j x := by
  apply Quotient.sound
  show preLimitRel 𝕜 Y 𝒰 _ _
  rw [preLimitRel_iff_exists]
  exact ⟨k, le_refl k, h, by rw [stageEmb_refl]⟩

theorem ofStage_eq_iff {j k : ℕ} {x : Stage 𝕜 Y 𝒰 j} {y : Stage 𝕜 Y 𝒰 k} :
    ofStage j x = ofStage k y ↔
      stageEmb 𝕜 Y 𝒰 (le_max_left j k) x = stageEmb 𝕜 Y 𝒰 (le_max_right j k) y :=
  Quotient.eq (r := preLimitSetoid 𝕜 Y 𝒰)

theorem exists_rep (a : PreLimit 𝕜 Y 𝒰) : ∃ k : ℕ, ∃ x : Stage 𝕜 Y 𝒰 k, ofStage k x = a := by
  obtain ⟨⟨k, x⟩, rfl⟩ := Quotient.exists_rep a
  exact ⟨k, x, rfl⟩

theorem exists_rep₂ (a b : PreLimit 𝕜 Y 𝒰) :
    ∃ k : ℕ, ∃ x y : Stage 𝕜 Y 𝒰 k, ofStage k x = a ∧ ofStage k y = b := by
  obtain ⟨j, x, rfl⟩ := exists_rep a
  obtain ⟨k, y, rfl⟩ := exists_rep b
  exact ⟨max j k, stageEmb 𝕜 Y 𝒰 (le_max_left j k) x, stageEmb 𝕜 Y 𝒰 (le_max_right j k) y,
    ofStage_eq_of_le _ _, ofStage_eq_of_le _ _⟩

noncomputable instance : Zero (PreLimit 𝕜 Y 𝒰) := ⟨ofStage 0 0⟩

noncomputable instance : Add (PreLimit 𝕜 Y 𝒰) :=
  ⟨Quotient.lift₂
    (fun p q => ofStage (max p.1 q.1)
      (stageEmb 𝕜 Y 𝒰 (le_max_left p.1 q.1) p.2 + stageEmb 𝕜 Y 𝒰 (le_max_right p.1 q.1) q.2))
    (fun p₁ q₁ p₂ q₂ hp hq => by
      have hp' : preLimitRel 𝕜 Y 𝒰 p₁ p₂ := hp
      have hq' : preLimitRel 𝕜 Y 𝒰 q₁ q₂ := hq
      rw [preLimitRel_iff_exists] at hp' hq'
      obtain ⟨m₁, hp₁, hp₂, h1⟩ := hp'
      obtain ⟨m₂, hq₁, hq₂, h2⟩ := hq'
      let M := max m₁ m₂
      apply Quotient.sound
      show preLimitRel 𝕜 Y 𝒰 _ _
      rw [preLimitRel_iff_exists]
      refine ⟨M, max_le (hp₁.trans (le_max_left _ _)) (hq₁.trans (le_max_right _ _)),
        max_le (hp₂.trans (le_max_left _ _)) (hq₂.trans (le_max_right _ _)), ?_⟩
      simp only [map_add, ← stageEmb_trans]
      congr 1
      · calc stageEmb 𝕜 Y 𝒰 (hp₁.trans (le_max_left m₁ m₂)) p₁.2
            = stageEmb 𝕜 Y 𝒰 (le_max_left m₁ m₂) (stageEmb 𝕜 Y 𝒰 hp₁ p₁.2) := stageEmb_trans ..
          _ = stageEmb 𝕜 Y 𝒰 (le_max_left m₁ m₂) (stageEmb 𝕜 Y 𝒰 hp₂ p₂.2) := by rw [h1]
          _ = stageEmb 𝕜 Y 𝒰 (hp₂.trans (le_max_left m₁ m₂)) p₂.2 := (stageEmb_trans ..).symm
      · calc stageEmb 𝕜 Y 𝒰 (hq₁.trans (le_max_right m₁ m₂)) q₁.2
            = stageEmb 𝕜 Y 𝒰 (le_max_right m₁ m₂) (stageEmb 𝕜 Y 𝒰 hq₁ q₁.2) := stageEmb_trans ..
          _ = stageEmb 𝕜 Y 𝒰 (le_max_right m₁ m₂) (stageEmb 𝕜 Y 𝒰 hq₂ q₂.2) := by rw [h2]
          _ = stageEmb 𝕜 Y 𝒰 (hq₂.trans (le_max_right m₁ m₂)) q₂.2 := (stageEmb_trans ..).symm)⟩

noncomputable instance : Neg (PreLimit 𝕜 Y 𝒰) :=
  ⟨Quotient.lift (fun p => ofStage p.1 (-p.2)) (fun p q h => by
    have h' : preLimitRel 𝕜 Y 𝒰 p q := h
    rw [preLimitRel_iff_exists] at h'
    obtain ⟨m, hp, hq, heq⟩ := h'
    apply Quotient.sound
    show preLimitRel 𝕜 Y 𝒰 _ _
    rw [preLimitRel_iff_exists]
    exact ⟨m, hp, hq, by simp only [map_neg, heq]⟩)⟩

noncomputable instance : Sub (PreLimit 𝕜 Y 𝒰) := ⟨fun a b => a + (-b)⟩

noncomputable instance : SMul ℝ (PreLimit 𝕜 Y 𝒰) :=
  ⟨fun c => Quotient.lift (fun p => ofStage p.1 (c • p.2)) (fun p q h => by
    have h' : preLimitRel 𝕜 Y 𝒰 p q := h
    rw [preLimitRel_iff_exists] at h'
    obtain ⟨m, hp, hq, heq⟩ := h'
    apply Quotient.sound
    show preLimitRel 𝕜 Y 𝒰 _ _
    rw [preLimitRel_iff_exists]
    refine ⟨m, hp, hq, ?_⟩
    rw [← algebraMap_smul 𝕜 c p.2, ← algebraMap_smul 𝕜 c q.2, map_smul, map_smul, heq])⟩

noncomputable instance : SMul 𝕜 (PreLimit 𝕜 Y 𝒰) :=
  ⟨fun c => Quotient.lift (fun p => ofStage p.1 (c • p.2)) (fun p q h => by
    have h' : preLimitRel 𝕜 Y 𝒰 p q := h
    rw [preLimitRel_iff_exists] at h'
    obtain ⟨m, hp, hq, heq⟩ := h'
    apply Quotient.sound
    show preLimitRel 𝕜 Y 𝒰 _ _
    rw [preLimitRel_iff_exists]
    exact ⟨m, hp, hq, by simp only [map_smul, heq]⟩)⟩

noncomputable instance : Norm (PreLimit 𝕜 Y 𝒰) :=
  ⟨Quotient.lift (fun p => ‖p.2‖) (fun p q h => by
    have h1 := (stageEmb 𝕜 Y 𝒰 (le_max_left p.1 q.1)).norm_map p.2
    have h2 := (stageEmb 𝕜 Y 𝒰 (le_max_right p.1 q.1)).norm_map q.2
    rw [← h1, ← h2, h])⟩

theorem ofStage_zero (k : ℕ) : ofStage k (0 : Stage 𝕜 Y 𝒰 k) = (0 : PreLimit 𝕜 Y 𝒰) := by
  change ofStage k 0 = ofStage 0 0
  rw [← ofStage_eq_of_le (Nat.zero_le k) (0 : Stage 𝕜 Y 𝒰 0), map_zero]

theorem ofStage_add (k : ℕ) (x y : Stage 𝕜 Y 𝒰 k) :
    ofStage k (x + y) = ofStage k x + ofStage k y := by
  change ofStage k (x + y) = ofStage (max k k) _
  have hmax : max k k = k := max_self k
  apply Quotient.sound
  show preLimitRel 𝕜 Y 𝒰 _ _
  rw [preLimitRel_iff_exists]
  refine ⟨k, le_refl k, le_of_eq hmax, ?_⟩
  rw [stageEmb_refl, map_add, ← stageEmb_trans, ← stageEmb_trans, stageEmb_refl, stageEmb_refl]

theorem ofStage_neg (k : ℕ) (x : Stage 𝕜 Y 𝒰 k) :
    ofStage k (-x) = -ofStage k x := rfl

theorem ofStage_smul_real (k : ℕ) (c : ℝ) (x : Stage 𝕜 Y 𝒰 k) :
    ofStage k (c • x) = c • ofStage k x := rfl

theorem ofStage_smul (k : ℕ) (c : 𝕜) (x : Stage 𝕜 Y 𝒰 k) :
    ofStage k (c • x) = c • ofStage k x := rfl

theorem norm_ofStage (k : ℕ) (x : Stage 𝕜 Y 𝒰 k) :
    ‖ofStage k x‖ = ‖x‖ := rfl

noncomputable instance : AddCommGroup (PreLimit 𝕜 Y 𝒰) where
  add_assoc a b c := by
    obtain ⟨j, x, y, rfl, rfl⟩ := exists_rep₂ a b
    obtain ⟨k, z, rfl⟩ := exists_rep c
    rw [← ofStage_eq_of_le (le_max_left j k) x, ← ofStage_eq_of_le (le_max_left j k) y,
      ← ofStage_eq_of_le (le_max_right j k) z]
    simp only [← ofStage_add, add_assoc]
  zero_add a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    rw [← ofStage_zero k, ← ofStage_add, zero_add]
  add_zero a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    rw [← ofStage_zero k, ← ofStage_add, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    rw [← ofStage_neg, ← ofStage_add, neg_add_cancel, ofStage_zero]
  add_comm a b := by
    obtain ⟨k, x, y, rfl, rfl⟩ := exists_rep₂ a b
    rw [← ofStage_add, ← ofStage_add, add_comm]
  sub_eq_add_neg _ _ := rfl

theorem ofStage_sub (k : ℕ) (x y : Stage 𝕜 Y 𝒰 k) :
    ofStage k (x - y) = ofStage k x - ofStage k y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ofStage_add, ofStage_neg]

noncomputable instance : NormedAddCommGroup (PreLimit 𝕜 Y 𝒰) where
  dist a b := ‖a - b‖
  dist_self a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    rw [← ofStage_sub, sub_self, norm_ofStage, norm_zero]
  dist_comm a b := by
    obtain ⟨k, x, y, rfl, rfl⟩ := exists_rep₂ a b
    rw [← ofStage_sub, ← ofStage_sub, norm_ofStage, norm_ofStage, norm_sub_rev]
  dist_triangle a b c := by
    obtain ⟨j, x, y, rfl, rfl⟩ := exists_rep₂ a b
    obtain ⟨k, z, rfl⟩ := exists_rep c
    rw [← ofStage_eq_of_le (le_max_left j k) x, ← ofStage_eq_of_le (le_max_left j k) y,
      ← ofStage_eq_of_le (le_max_right j k) z]
    simp only [← ofStage_sub, norm_ofStage]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  eq_of_dist_eq_zero {a b} h := by
    obtain ⟨k, x, y, rfl, rfl⟩ := exists_rep₂ a b
    change ‖ofStage k x - ofStage k y‖ = 0 at h
    rw [← ofStage_sub, norm_ofStage, norm_eq_zero, sub_eq_zero] at h
    rw [h]
  dist_eq a b := by
    obtain ⟨k, x, y, rfl, rfl⟩ := exists_rep₂ a b
    change ‖ofStage k x - ofStage k y‖ = ‖-ofStage k x + ofStage k y‖
    rw [← ofStage_sub, ← ofStage_neg, ← ofStage_add, norm_ofStage, norm_ofStage,
      show -x + y = -(x - y) by abel, norm_neg]

noncomputable instance : NormedSpace ℝ (PreLimit 𝕜 Y 𝒰) where
  one_smul a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    rw [← ofStage_smul_real, one_smul]
  mul_smul r s a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    rw [← ofStage_smul_real, ← ofStage_smul_real, ← ofStage_smul_real, mul_smul]
  smul_zero r := by
    rw [← ofStage_zero 0, ← ofStage_smul_real, smul_zero]
  smul_add r a b := by
    obtain ⟨k, x, y, rfl, rfl⟩ := exists_rep₂ a b
    simp only [← ofStage_add, ← ofStage_smul_real, smul_add]
  add_smul r s a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    simp only [← ofStage_smul_real, ← ofStage_add, add_smul]
  zero_smul a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    rw [← ofStage_smul_real, zero_smul, ofStage_zero]
  norm_smul_le r a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    rw [← ofStage_smul_real, norm_ofStage, norm_ofStage]
    exact norm_smul_le r x

noncomputable instance : NormedSpace 𝕜 (PreLimit 𝕜 Y 𝒰) where
  one_smul a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    rw [← ofStage_smul, one_smul]
  mul_smul r s a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    rw [← ofStage_smul, ← ofStage_smul, ← ofStage_smul, mul_smul]
  smul_zero r := by
    rw [← ofStage_zero 0, ← ofStage_smul, smul_zero]
  smul_add r a b := by
    obtain ⟨k, x, y, rfl, rfl⟩ := exists_rep₂ a b
    simp only [← ofStage_add, ← ofStage_smul, smul_add]
  add_smul r s a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    simp only [← ofStage_smul, ← ofStage_add, add_smul]
  zero_smul a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    rw [← ofStage_smul, zero_smul, ofStage_zero]
  norm_smul_le r a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    rw [← ofStage_smul, norm_ofStage, norm_ofStage]
    exact norm_smul_le r x

instance : IsScalarTower ℝ 𝕜 (PreLimit 𝕜 Y 𝒰) where
  smul_assoc r c a := by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    simp only [← ofStage_smul, ← ofStage_smul_real, smul_assoc]

/-- `ofStage k` as a `𝕜`-linear isometry `Stage 𝕜 Y 𝒰 k →ₗᵢ[𝕜] PreLimit 𝕜 Y 𝒰`. -/
noncomputable def ofStageLi (k : ℕ) : Stage 𝕜 Y 𝒰 k →ₗᵢ[𝕜] PreLimit 𝕜 Y 𝒰 where
  toFun := ofStage k
  map_add' x y := ofStage_add k x y
  map_smul' c x := ofStage_smul k c x
  norm_map' x := norm_ofStage k x

/-- Compatible contractive `𝕜`-linear projection `PreLimit 𝕜 Y 𝒰 →L[𝕜] Y`. -/
noncomputable def projToBase : PreLimit 𝕜 Y 𝒰 →L[𝕜] Y :=
  let f0 : PreLimit 𝕜 Y 𝒰 → Y :=
    Quotient.lift (fun p => stageProj 𝕜 Y 𝒰 p.1 p.2) (fun p q h => by
      have h1 := stageProj_emb 𝕜 Y 𝒰 (le_max_left p.1 q.1) p.2
      have h2 := stageProj_emb 𝕜 Y 𝒰 (le_max_right p.1 q.1) q.2
      rw [← h1, ← h2, h])
  let L : PreLimit 𝕜 Y 𝒰 →ₗ[𝕜] Y :=
    { toFun := f0
      map_add' := fun a b => by
        obtain ⟨k, x, y, rfl, rfl⟩ := exists_rep₂ a b
        rw [← ofStage_add]
        exact (stageProj 𝕜 Y 𝒰 k).map_add x y
      map_smul' := fun c a => by
        obtain ⟨k, x, rfl⟩ := exists_rep a
        rw [← ofStage_smul]
        exact (stageProj 𝕜 Y 𝒰 k).map_smul c x }
  L.mkContinuous 1 fun a => by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    rw [one_mul, norm_ofStage]
    exact ((stageProj 𝕜 Y 𝒰 k).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) (norm_stageProj_le 𝕜 Y 𝒰 k))

theorem projToBase_ofStage (k : ℕ) (x : Stage 𝕜 Y 𝒰 k) :
    projToBase (ofStage k x) = stageProj 𝕜 Y 𝒰 k x := rfl

theorem norm_projToBase_le : ‖projToBase (𝕜 := 𝕜) (Y := Y) (𝒰 := 𝒰)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    obtain ⟨k, x, rfl⟩ := exists_rep a
    rw [one_mul, projToBase_ofStage, norm_ofStage]
    exact ((stageProj 𝕜 Y 𝒰 k).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg x) (norm_stageProj_le 𝕜 Y 𝒰 k))

/-! ### Extending Operators and Isometries from Stage `k` to `PreLimit` -/

/-- Lift an operator `B : Stage k →L[ℝ] Stage k` to any stage `m` with `k ≤ m` via `Nat.leRecOn`. -/
noncomputable def liftOp {k m : ℕ} (h : k ≤ m) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    Stage 𝕜 Y 𝒰 m →L[ℝ] Stage 𝕜 Y 𝒰 m :=
  Nat.leRecOn h
    (fun prev =>
      BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => prev) ⟨‖prev‖, norm_nonneg _, fun _ => le_rfl⟩)
    B

theorem liftOp_refl (k : ℕ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    liftOp (le_refl k) B = B := by
  exact Nat.leRecOn_self (C := fun m => Stage 𝕜 Y 𝒰 m →L[ℝ] Stage 𝕜 Y 𝒰 m) B

theorem liftOp_succ {k m : ℕ} (h : k ≤ m) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    liftOp (Nat.le_succ_of_le h) B =
      BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => liftOp h B)
        ⟨‖liftOp h B‖, norm_nonneg _, fun _ => le_rfl⟩ := by
  exact Nat.leRecOn_succ (C := fun m => Stage 𝕜 Y 𝒰 m →L[ℝ] Stage 𝕜 Y 𝒰 m) h B

theorem norm_liftOp_le {k m : ℕ} (h : k ≤ m) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    ‖liftOp h B‖ ≤ ‖B‖ := by
  induction h with
  | refl => rw [liftOp_refl]
  | @step r hkr ih =>
      rw [liftOp_succ hkr]
      have h1 := BanachUltrapower.norm_ultraCLM_le_of_eventually (𝒰 := 𝒰) (fun _ => liftOp hkr B)
        ⟨‖liftOp hkr B‖, norm_nonneg _, fun _ => le_rfl⟩ (norm_nonneg _)
        (Eventually.of_forall fun _ => le_rfl)
      exact h1.trans ih

theorem liftOp_step {k m : ℕ} (h : k ≤ m) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
    (x : Stage 𝕜 Y 𝒰 m) :
    liftOp (Nat.le_succ_of_le h) B (stageStep 𝕜 Y 𝒰 m x) =
      stageStep 𝕜 Y 𝒰 m (liftOp h B x) := by
  rw [liftOp_succ h]; rfl

theorem liftOp_emb {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) (x : Stage 𝕜 Y 𝒰 m) :
    liftOp (hkm.trans hmn) B (stageEmb 𝕜 Y 𝒰 hmn x) =
      stageEmb 𝕜 Y 𝒰 hmn (liftOp hkm B x) := by
  induction hmn with
  | refl => rw [stageEmb_refl, stageEmb_refl]
  | @step r hmr ih =>
      rw [stageEmb_succ 𝕜 Y 𝒰 hmr, stageEmb_succ 𝕜 Y 𝒰 hmr, liftOp_step (hkm.trans hmr), ih]

/-- Extend an operator `B : Stage k →L[ℝ] Stage k` to `PreLimit →L[ℝ] PreLimit`. -/
noncomputable def extPreOp (k : ℕ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    PreLimit 𝕜 Y 𝒰 →L[ℝ] PreLimit 𝕜 Y 𝒰 :=
  let f0 : PreLimit 𝕜 Y 𝒰 → PreLimit 𝕜 Y 𝒰 :=
    Quotient.lift
      (fun p => ofStage (max k p.1)
        (liftOp (le_max_left k p.1) B (stageEmb 𝕜 Y 𝒰 (le_max_right k p.1) p.2)))
      (fun p q h => by
        have h' : preLimitRel 𝕜 Y 𝒰 p q := h
        rw [preLimitRel_iff_exists] at h'
        obtain ⟨m, hp, hq, heq⟩ := h'
        let M := max k m
        apply Quotient.sound
        show preLimitRel 𝕜 Y 𝒰 _ _
        rw [preLimitRel_iff_exists]
        refine ⟨M, max_le (le_max_left k m) (hp.trans (le_max_right k m)),
          max_le (le_max_left k m) (hq.trans (le_max_right k m)), ?_⟩
        rw [← liftOp_emb (le_max_left k p.1) (max_le (le_max_left k m) (hp.trans (le_max_right k m))),
          ← liftOp_emb (le_max_left k q.1) (max_le (le_max_left k m) (hq.trans (le_max_right k m)))]
        have hp_eq : stageEmb 𝕜 Y 𝒰 (max_le (le_max_left k m) (hp.trans (le_max_right k m)))
            (stageEmb 𝕜 Y 𝒰 (le_max_right k p.1) p.2) =
            stageEmb 𝕜 Y 𝒰 (le_max_right k m) (stageEmb 𝕜 Y 𝒰 hp p.2) := by
          rw [← stageEmb_trans, ← stageEmb_trans]
        have hq_eq : stageEmb 𝕜 Y 𝒰 (max_le (le_max_left k m) (hq.trans (le_max_right k m)))
            (stageEmb 𝕜 Y 𝒰 (le_max_right k q.1) q.2) =
            stageEmb 𝕜 Y 𝒰 (le_max_right k m) (stageEmb 𝕜 Y 𝒰 hq q.2) := by
          rw [← stageEmb_trans, ← stageEmb_trans]
        rw [hp_eq, hq_eq, heq])
  have hf0_stage : ∀ {m : ℕ} (h : k ≤ m) (x : Stage 𝕜 Y 𝒰 m),
      f0 (ofStage m x) = ofStage m (liftOp h B x) := by
    intro m h x
    show ofStage (max k m) (liftOp (le_max_left k m) B (stageEmb 𝕜 Y 𝒰 (le_max_right k m) x)) =
      ofStage m (liftOp h B x)
    apply Quotient.sound
    show preLimitRel 𝕜 Y 𝒰 _ _
    rw [preLimitRel_iff_exists]
    refine ⟨max k m, le_refl _, le_max_right k m, ?_⟩
    rw [stageEmb_refl, ← liftOp_emb h (le_max_right k m)]
  let L : PreLimit 𝕜 Y 𝒰 →ₗ[ℝ] PreLimit 𝕜 Y 𝒰 :=
    { toFun := f0
      map_add' := fun a b => by
        obtain ⟨j, x, y, rfl, rfl⟩ := exists_rep₂ a b
        rw [← ofStage_eq_of_le (le_max_right k j) x, ← ofStage_eq_of_le (le_max_right k j) y,
          ← ofStage_add, hf0_stage (le_max_left k j), hf0_stage (le_max_left k j),
          hf0_stage (le_max_left k j), map_add, ofStage_add]
      map_smul' := fun c a => by
        obtain ⟨j, x, rfl⟩ := exists_rep a
        rw [← ofStage_eq_of_le (le_max_right k j) x, ← ofStage_smul_real,
          hf0_stage (le_max_left k j), hf0_stage (le_max_left k j), map_smul, ofStage_smul_real]
        rfl }
  L.mkContinuous ‖B‖ fun a => by
    obtain ⟨j, x, rfl⟩ := exists_rep a
    rw [← ofStage_eq_of_le (le_max_right k j) x]
    change ‖f0 (ofStage (max k j) _)‖ ≤ _
    rw [hf0_stage (le_max_left k j), norm_ofStage, norm_ofStage]
    exact ((liftOp (le_max_left k j) B).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_liftOp_le (le_max_left k j) B) (norm_nonneg _))

theorem extPreOp_ofStage {k m : ℕ} (h : k ≤ m) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
    (x : Stage 𝕜 Y 𝒰 m) :
    extPreOp k B (ofStage m x) = ofStage m (liftOp h B x) := by
  show ofStage (max k m) (liftOp (le_max_left k m) B (stageEmb 𝕜 Y 𝒰 (le_max_right k m) x)) =
    ofStage m (liftOp h B x)
  apply Quotient.sound
  show preLimitRel 𝕜 Y 𝒰 _ _
  rw [preLimitRel_iff_exists]
  refine ⟨max k m, le_refl _, le_max_right k m, ?_⟩
  rw [stageEmb_refl, ← liftOp_emb h (le_max_right k m)]

theorem extPreOp_ofStage_self (k : ℕ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
    (x : Stage 𝕜 Y 𝒰 k) :
    extPreOp k B (ofStage k x) = ofStage k (B x) := by
  rw [extPreOp_ofStage (le_refl k), liftOp_refl]

theorem norm_extPreOp_le (k : ℕ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    ‖extPreOp k B‖ ≤ ‖B‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun a => by
    obtain ⟨j, x, rfl⟩ := exists_rep a
    rw [← ofStage_eq_of_le (le_max_right k j) x, extPreOp_ofStage (le_max_left k j),
      norm_ofStage, norm_ofStage]
    exact ((liftOp (le_max_left k j) B).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_liftOp_le (le_max_left k j) B) (norm_nonneg _))

theorem liftOp_smul_over {k m : ℕ} (h : k ≤ m) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
    (hB : ∀ (c : 𝕜) (x : Stage 𝕜 Y 𝒰 k), B (c • x) = c • B x) :
    ∀ (c : 𝕜) (x : Stage 𝕜 Y 𝒰 m), liftOp h B (c • x) = c • liftOp h B x := by
  induction h with
  | refl => rw [liftOp_refl]; exact hB
  | @step r hkr ih =>
      intro c a
      rw [liftOp_succ hkr]
      obtain ⟨x, rfl⟩ : ∃ x : BoundedSeq (Stage 𝕜 Y 𝒰 r), BanachUltrapower.mk x = a :=
        Quotient.exists_rep a
      change BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => liftOp hkr B)
        ⟨‖liftOp hkr B‖, norm_nonneg _, fun _ => le_rfl⟩ (c • BanachUltrapower.mk x) =
        c • BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => liftOp hkr B)
          ⟨‖liftOp hkr B‖, norm_nonneg _, fun _ => le_rfl⟩ (BanachUltrapower.mk x)
      rw [← BanachUltrapower.mk_smul_over]
      change BanachUltrapower.mk ⟨fun n => liftOp hkr B (c • x.seq n), _⟩ =
        c • BanachUltrapower.mk ⟨fun n => liftOp hkr B (x.seq n), _⟩
      rw [← BanachUltrapower.mk_smul_over]
      congr 1; ext n; exact ih c (x.seq n)

theorem extPreOp_smul_over (k : ℕ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
    (hB : ∀ (c : 𝕜) (x : Stage 𝕜 Y 𝒰 k), B (c • x) = c • B x)
    (c : 𝕜) (a : PreLimit 𝕜 Y 𝒰) :
    extPreOp k B (c • a) = c • extPreOp k B a := by
  obtain ⟨j, x, rfl⟩ := exists_rep a
  rw [← ofStage_eq_of_le (le_max_right k j) x, ← ofStage_smul,
    extPreOp_ofStage (le_max_left k j), extPreOp_ofStage (le_max_left k j),
    liftOp_smul_over (le_max_left k j) B hB, ofStage_smul]

theorem liftOp_add {k m : ℕ} (h : k ≤ m) (A B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    liftOp h (A + B) = liftOp h A + liftOp h B := by
  induction h with
  | refl => simp only [liftOp_refl]
  | @step r hkr ih =>
      rw [liftOp_succ hkr, liftOp_succ hkr, liftOp_succ hkr, ih]
      exact BanachUltrapower.ultraCLM_add _ _ _ _

theorem liftOp_sub {k m : ℕ} (h : k ≤ m) (A B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    liftOp h (A - B) = liftOp h A - liftOp h B := by
  induction h with
  | refl => simp only [liftOp_refl]
  | @step r hkr ih =>
      rw [liftOp_succ hkr, liftOp_succ hkr, liftOp_succ hkr, ih]
      exact BanachUltrapower.ultraCLM_sub _ _ _ _

theorem liftOp_smul_real {k m : ℕ} (h : k ≤ m) (r : ℝ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    liftOp h (r • B) = r • liftOp h B := by
  induction h with
  | refl => simp only [liftOp_refl]
  | @step m' hkm ih =>
      rw [liftOp_succ hkm, liftOp_succ hkm, ih]
      exact BanachUltrapower.ultraCLM_smul _ _ _

theorem liftOp_mul {k m : ℕ} (h : k ≤ m) (A B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    liftOp h (A * B) = liftOp h A * liftOp h B := by
  induction h with
  | refl => simp only [liftOp_refl]
  | @step r hkr ih =>
      rw [liftOp_succ hkr, liftOp_succ hkr, liftOp_succ hkr, ih]
      exact BanachUltrapower.ultraCLM_mul _ _ _ _

theorem liftOp_one {k m : ℕ} (h : k ≤ m) :
    liftOp h (1 : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) = 1 := by
  induction h with
  | refl => exact liftOp_refl k 1
  | @step r hkr ih =>
      rw [liftOp_succ hkr, ih]
      exact BanachUltrapower.ultraCLM_id (E := Stage 𝕜 Y 𝒰 r) (𝒰 := 𝒰)

theorem liftOp_norm_map {k m : ℕ} (h : k ≤ m) (T : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
    (hT : ∀ x, ‖T x‖ = ‖x‖) :
    ∀ x : Stage 𝕜 Y 𝒰 m, ‖liftOp h T x‖ = ‖x‖ := by
  induction h with
  | refl => rw [liftOp_refl]; exact hT
  | @step r hkr ih =>
      intro a
      rw [liftOp_succ hkr]
      obtain ⟨x, rfl⟩ : ∃ x : BoundedSeq (Stage 𝕜 Y 𝒰 r), BanachUltrapower.mk x = a :=
        Quotient.exists_rep a
      change ‖BanachUltrapower.mk ⟨fun n => liftOp hkr T (x.seq n), _⟩‖ =
        ‖BanachUltrapower.mk x‖
      have h1 := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰)
        ⟨fun n => liftOp hkr T (x.seq n),
          ⟨x.bdd.choose, x.bdd.choose_spec.1, fun n => by rw [ih]; exact x.bdd.choose_spec.2 n⟩⟩
      have h2 := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) x
      have heq : (fun n => ‖liftOp hkr T (x.seq n)‖) = fun n => ‖x.seq n‖ :=
        funext fun n => ih (x.seq n)
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2

theorem extPreOp_add (k : ℕ) (A B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    extPreOp k (A + B) = extPreOp k A + extPreOp k B := by
  ext a
  obtain ⟨j, x, rfl⟩ := exists_rep a
  rw [← ofStage_eq_of_le (le_max_right k j) x]
  simp only [add_apply, extPreOp_ofStage (le_max_left k j), liftOp_add, ofStage_add]

theorem extPreOp_sub (k : ℕ) (A B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    extPreOp k (A - B) = extPreOp k A - extPreOp k B := by
  ext a
  obtain ⟨j, x, rfl⟩ := exists_rep a
  rw [← ofStage_eq_of_le (le_max_right k j) x]
  simp only [sub_apply, extPreOp_ofStage (le_max_left k j), liftOp_sub, ofStage_sub]

theorem extPreOp_smul_real (k : ℕ) (r : ℝ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    extPreOp k (r • B) = r • extPreOp k B := by
  ext a
  obtain ⟨j, x, rfl⟩ := exists_rep a
  rw [← ofStage_eq_of_le (le_max_right k j) x]
  simp only [smul_apply, extPreOp_ofStage (le_max_left k j), liftOp_smul_real, ofStage_smul_real]

theorem extPreOp_mul (k : ℕ) (A B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    extPreOp k (A * B) = extPreOp k A * extPreOp k B := by
  ext a
  obtain ⟨j, x, rfl⟩ := exists_rep a
  rw [← ofStage_eq_of_le (le_max_right k j) x]
  rw [extPreOp_ofStage (le_max_left k j), liftOp_mul]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    extPreOp_ofStage (le_max_left k j)]

theorem extPreOp_one (k : ℕ) :
    extPreOp k (1 : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) = 1 := by
  ext a
  obtain ⟨j, x, rfl⟩ := exists_rep a
  rw [← ofStage_eq_of_le (le_max_right k j) x]
  simp only [one_apply_eq_self, extPreOp_ofStage (le_max_left k j), liftOp_one]

theorem extPreOp_norm_map (k : ℕ) (T : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
    (hT : ∀ x, ‖T x‖ = ‖x‖) (a : PreLimit 𝕜 Y 𝒰) :
    ‖extPreOp k T a‖ = ‖a‖ := by
  obtain ⟨j, x, rfl⟩ := exists_rep a
  rw [← ofStage_eq_of_le (le_max_right k j) x, extPreOp_ofStage (le_max_left k j),
    norm_ofStage, norm_ofStage]
  exact liftOp_norm_map (le_max_left k j) T hT _

end PreLimit

/-! ### Completed Inductive Limit `InductiveLimitMT 𝕜 Y 𝒰` -/

/-- The completed iterated-ultrapower inductive limit `X_∞ = completion (⋃_{k=0}^∞ X_k)` in universe `u`. -/
abbrev InductiveLimitMT : Type u := UniformSpace.Completion (PreLimit 𝕜 Y 𝒰)

namespace InductiveLimitMT

variable {𝕜 Y 𝒰}

/-- Canonical `𝕜`-linear isometry from `PreLimit` into its completion `InductiveLimitMT`. -/
noncomputable def toComplLi : PreLimit 𝕜 Y 𝒰 →ₗᵢ[𝕜] InductiveLimitMT 𝕜 Y 𝒰 where
  toFun := (↑)
  map_add' x y := UniformSpace.Completion.coe_add x y
  map_smul' c x := UniformSpace.Completion.coe_smul c x
  norm_map' x := UniformSpace.Completion.norm_coe x

/-- Canonical `𝕜`-linear isometry from stage `k` into `InductiveLimitMT`. -/
noncomputable def embStage (k : ℕ) : Stage 𝕜 Y 𝒰 k →ₗᵢ[𝕜] InductiveLimitMT 𝕜 Y 𝒰 :=
  toComplLi.comp (PreLimit.ofStageLi k)

/-- Canonical `𝕜`-linear isometry from base space `Y` into `InductiveLimitMT`. -/
noncomputable def embBase : Y →ₗᵢ[𝕜] InductiveLimitMT 𝕜 Y 𝒰 :=
  embStage 0

/-- Contractive `𝕜`-linear retraction `Q_∞ : X_∞ →L[𝕜] Y`. -/
noncomputable def projBase : InductiveLimitMT 𝕜 Y 𝒰 →L[𝕜] Y :=
  let g : InductiveLimitMT 𝕜 Y 𝒰 → Y :=
    UniformSpace.Completion.extension (PreLimit.projToBase (𝕜 := 𝕜) (Y := Y) (𝒰 := 𝒰))
  have hg_cont : Continuous g := UniformSpace.Completion.continuous_extension
  have hg_coe : ∀ a : PreLimit 𝕜 Y 𝒰, g (a : InductiveLimitMT 𝕜 Y 𝒰) = PreLimit.projToBase a :=
    fun a => UniformSpace.Completion.extension_coe
      (PreLimit.projToBase (𝕜 := 𝕜) (Y := Y) (𝒰 := 𝒰)).uniformContinuous a
  { toFun := g
    map_add' := fun x y => by
      refine UniformSpace.Completion.induction_on₂ x y
        (isClosed_eq (hg_cont.comp continuous_add)
          ((hg_cont.comp continuous_fst).add (hg_cont.comp continuous_snd)))
        fun a b => ?_
      rw [← UniformSpace.Completion.coe_add, hg_coe, hg_coe, hg_coe, map_add]
    map_smul' := fun c x => by
      refine UniformSpace.Completion.induction_on x
        (isClosed_eq (hg_cont.comp (continuous_const_smul c))
          ((continuous_const_smul c).comp hg_cont))
        fun a => ?_
      rw [← UniformSpace.Completion.coe_smul, hg_coe, hg_coe, map_smul]; rfl
    cont := hg_cont }

/-- `projBase` agrees with `PreLimit.projToBase` on the dense image of `PreLimit`. -/
theorem projBase_coe (a : PreLimit 𝕜 Y 𝒰) :
    projBase (a : InductiveLimitMT 𝕜 Y 𝒰) = PreLimit.projToBase (𝕜 := 𝕜) (Y := Y) (𝒰 := 𝒰) a :=
  UniformSpace.Completion.extension_coe
    (PreLimit.projToBase (𝕜 := 𝕜) (Y := Y) (𝒰 := 𝒰)).uniformContinuous a

theorem norm_projBase_le : ‖projBase (𝕜 := 𝕜) (Y := Y) (𝒰 := 𝒰)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine UniformSpace.Completion.induction_on x
    (isClosed_le (continuous_norm.comp (projBase (𝕜 := 𝕜) (Y := Y) (𝒰 := 𝒰)).continuous)
      continuous_norm) fun a => ?_
  rw [projBase_coe, UniformSpace.Completion.norm_coe]
  exact ((PreLimit.projToBase (𝕜 := 𝕜) (Y := Y) (𝒰 := 𝒰)).le_opNorm a).trans
    (mul_le_of_le_one_left (norm_nonneg a) PreLimit.norm_projToBase_le)

theorem projBase_embBase (y : Y) : projBase (embBase (𝕜 := 𝕜) (𝒰 := 𝒰) y) = y := by
  show projBase ((PreLimit.ofStage 0 y : PreLimit 𝕜 Y 𝒰) : InductiveLimitMT 𝕜 Y 𝒰) = y
  rw [projBase_coe]
  rfl

/-- Extend a bounded `ℝ`-linear operator `A : PreLimit →L[ℝ] PreLimit` to `InductiveLimitMT →L[ℝ] InductiveLimitMT`. -/
noncomputable def mapPreOp (A : PreLimit 𝕜 Y 𝒰 →L[ℝ] PreLimit 𝕜 Y 𝒰) :
    InductiveLimitMT 𝕜 Y 𝒰 →L[ℝ] InductiveLimitMT 𝕜 Y 𝒰 :=
  let g : InductiveLimitMT 𝕜 Y 𝒰 → InductiveLimitMT 𝕜 Y 𝒰 := UniformSpace.Completion.map A
  have hg_cont : Continuous g := UniformSpace.Completion.continuous_map
  have hg_coe : ∀ a : PreLimit 𝕜 Y 𝒰,
      g (a : InductiveLimitMT 𝕜 Y 𝒰) = ((A a : PreLimit 𝕜 Y 𝒰) : InductiveLimitMT 𝕜 Y 𝒰) :=
    fun a => UniformSpace.Completion.map_coe A.uniformContinuous a
  let L : InductiveLimitMT 𝕜 Y 𝒰 →ₗ[ℝ] InductiveLimitMT 𝕜 Y 𝒰 :=
    { toFun := g
      map_add' := fun x y => by
        refine UniformSpace.Completion.induction_on₂ x y
          (isClosed_eq (hg_cont.comp continuous_add)
            ((hg_cont.comp continuous_fst).add (hg_cont.comp continuous_snd)))
          fun a b => ?_
        rw [← UniformSpace.Completion.coe_add, hg_coe, hg_coe, hg_coe, map_add,
          UniformSpace.Completion.coe_add]
      map_smul' := fun c x => by
        refine UniformSpace.Completion.induction_on x
          (isClosed_eq (hg_cont.comp (continuous_const_smul c))
            ((continuous_const_smul c).comp hg_cont))
          fun a => ?_
        rw [← UniformSpace.Completion.coe_smul, hg_coe, hg_coe, map_smul,
          UniformSpace.Completion.coe_smul]; rfl }
  L.mkContinuous ‖A‖ fun x => by
    refine UniformSpace.Completion.induction_on x
      (isClosed_le (continuous_norm.comp hg_cont) (continuous_const.mul continuous_norm))
      fun a => ?_
    change ‖g (a : InductiveLimitMT 𝕜 Y 𝒰)‖ ≤ ‖A‖ * ‖(a : InductiveLimitMT 𝕜 Y 𝒰)‖
    rw [hg_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact A.le_opNorm a

theorem mapPreOp_coe (A : PreLimit 𝕜 Y 𝒰 →L[ℝ] PreLimit 𝕜 Y 𝒰) (a : PreLimit 𝕜 Y 𝒰) :
    mapPreOp A (a : InductiveLimitMT 𝕜 Y 𝒰) = ((A a : PreLimit 𝕜 Y 𝒰) : InductiveLimitMT 𝕜 Y 𝒰) :=
  UniformSpace.Completion.map_coe A.uniformContinuous a

theorem norm_mapPreOp_le (A : PreLimit 𝕜 Y 𝒰 →L[ℝ] PreLimit 𝕜 Y 𝒰) :
    ‖mapPreOp A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => by
    refine UniformSpace.Completion.induction_on x
      (isClosed_le (continuous_norm.comp (mapPreOp A).continuous) (continuous_const.mul continuous_norm))
      fun a => ?_
    rw [mapPreOp_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact A.le_opNorm a

/-- Extend an operator `B : Stage k →L[ℝ] Stage k` to `InductiveLimitMT →L[ℝ] InductiveLimitMT`. -/
noncomputable def extOp (k : ℕ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    InductiveLimitMT 𝕜 Y 𝒰 →L[ℝ] InductiveLimitMT 𝕜 Y 𝒰 :=
  mapPreOp (PreLimit.extPreOp k B)

theorem extOp_embStage (k : ℕ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) (x : Stage 𝕜 Y 𝒰 k) :
    extOp k B (embStage k x) = embStage k (B x) := by
  show mapPreOp (PreLimit.extPreOp k B) ((PreLimit.ofStage k x : PreLimit 𝕜 Y 𝒰) : InductiveLimitMT 𝕜 Y 𝒰) = _
  rw [mapPreOp_coe, PreLimit.extPreOp_ofStage_self]
  rfl

theorem norm_extOp_le (k : ℕ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    ‖extOp k B‖ ≤ ‖B‖ :=
  (norm_mapPreOp_le _).trans (PreLimit.norm_extPreOp_le k B)

theorem norm_le_norm_extOp (k : ℕ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    ‖B‖ ≤ ‖extOp k B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h1 := (extOp k B).le_opNorm (embStage k x)
  rw [extOp_embStage, (embStage k).norm_map, (embStage k).norm_map] at h1
  exact h1

theorem norm_extOp_eq (k : ℕ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    ‖extOp k B‖ = ‖B‖ :=
  le_antisymm (norm_extOp_le k B) (norm_le_norm_extOp k B)

theorem extOp_add (k : ℕ) (A B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    extOp k (A + B) = extOp k A + extOp k B := by
  ext x
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (extOp k (A + B)).continuous (extOp k A + extOp k B).continuous)
    fun a => ?_
  simp only [extOp, add_apply, mapPreOp_coe, PreLimit.extPreOp_add, UniformSpace.Completion.coe_add]

theorem extOp_sub (k : ℕ) (A B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    extOp k (A - B) = extOp k A - extOp k B := by
  ext x
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (extOp k (A - B)).continuous (extOp k A - extOp k B).continuous)
    fun a => ?_
  simp only [extOp, sub_apply, mapPreOp_coe, PreLimit.extPreOp_sub, UniformSpace.Completion.coe_sub]

theorem extOp_smul_real (k : ℕ) (r : ℝ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    extOp k (r • B) = r • extOp k B := by
  ext x
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (extOp k (r • B)).continuous (r • extOp k B).continuous)
    fun a => ?_
  simp only [extOp, smul_apply, mapPreOp_coe, PreLimit.extPreOp_smul_real,
    UniformSpace.Completion.coe_smul]

theorem extOp_mul (k : ℕ) (A B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    extOp k (A * B) = extOp k A * extOp k B := by
  ext x
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (extOp k (A * B)).continuous (extOp k A * extOp k B).continuous)
    fun a => ?_
  simp only [extOp, mapPreOp_coe, PreLimit.extPreOp_mul]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, mapPreOp_coe]

theorem extOp_one (k : ℕ) :
    extOp k (1 : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) = 1 := by
  ext x
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (extOp k 1).continuous continuous_id)
    fun a => ?_
  simp only [extOp, one_apply_eq_self, mapPreOp_coe, PreLimit.extPreOp_one]

theorem extOp_pow (k : ℕ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) (m : ℕ) :
    extOp k (B ^ m) = (extOp k B) ^ m := by
  induction m with
  | zero => exact extOp_one k
  | succ m ih => rw [pow_succ, pow_succ, extOp_mul, ih]

theorem extOp_smul_over (k : ℕ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
    (hB : ∀ (c : 𝕜) (x : Stage 𝕜 Y 𝒰 k), B (c • x) = c • B x)
    (c : 𝕜) (x : InductiveLimitMT 𝕜 Y 𝒰) :
    extOp k B (c • x) = c • extOp k B x := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq ((extOp k B).continuous.comp (continuous_const_smul c))
      ((continuous_const_smul c).comp (extOp k B).continuous))
    fun a => ?_
  rw [← UniformSpace.Completion.coe_smul, extOp, mapPreOp_coe, mapPreOp_coe,
    PreLimit.extPreOp_smul_over k B hB, UniformSpace.Completion.coe_smul]

theorem extOp_norm_map (k : ℕ) (T : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
    (hT : ∀ x, ‖T x‖ = ‖x‖) (x : InductiveLimitMT 𝕜 Y 𝒰) :
    ‖extOp k T x‖ = ‖x‖ := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (continuous_norm.comp (extOp k T).continuous) continuous_norm)
    fun a => ?_
  rw [extOp, mapPreOp_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  exact PreLimit.extPreOp_norm_map k T hT a

/-- `extOp k` as a continuous `ℝ`-linear isometry on `Stage k →L[ℝ] Stage k`. -/
noncomputable def extOpCLM (k : ℕ) :
    (Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) →L[ℝ]
      (InductiveLimitMT 𝕜 Y 𝒰 →L[ℝ] InductiveLimitMT 𝕜 Y 𝒰) :=
  LinearMap.mkContinuous
    { toFun := extOp k
      map_add' := extOp_add k
      map_smul' := extOp_smul_real k }
    1 (fun B => by rw [one_mul]; exact norm_extOp_le k B)

theorem extOp_exp (k : ℕ) (B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) :
    extOp k (NormedSpace.exp B) = NormedSpace.exp (extOp k B) := by
  have hsummB : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • B ^ m)) :=
    Summable.of_norm_bounded (g := fun m : ℕ => ‖B‖ ^ m / (m.factorial : ℝ))
      (Real.summable_pow_div_factorial ‖B‖) fun m => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (BanachUltrapower.norm_clm_pow_le B (norm_nonneg B) le_rfl m) (by positivity)
  have hsummE : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (extOp k B) ^ m)) :=
    Summable.of_norm_bounded (g := fun m : ℕ => ‖extOp k B‖ ^ m / (m.factorial : ℝ))
      (Real.summable_pow_div_factorial ‖extOp k B‖) fun m => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (BanachUltrapower.norm_clm_pow_le (extOp k B) (norm_nonneg _) le_rfl m) (by positivity)
  have hsumB : HasSum (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • B ^ m)) (NormedSpace.exp B) := by
    rw [BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) B]
    exact hsummB.hasSum
  have hsumE : HasSum (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (extOp k B) ^ m))
      (NormedSpace.exp (extOp k B)) := by
    rw [BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (extOp k B)]
    exact hsummE.hasSum
  have hmap := hsumB.map (extOpCLM k) (extOpCLM k).continuous
  dsimp only [Function.comp_def] at hmap
  have hfun : (fun m : ℕ => extOpCLM k ((m.factorial : ℝ)⁻¹ • B ^ m)) =
      (fun m : ℕ => (m.factorial : ℝ)⁻¹ • (extOp k B) ^ m) := by
    funext m
    change extOp k ((m.factorial : ℝ)⁻¹ • B ^ m) = (m.factorial : ℝ)⁻¹ • (extOp k B) ^ m
    rw [extOp_smul_real, extOp_pow]
  rw [hfun] at hmap
  exact hmap.unique hsumE

theorem extOp_mem_skewLieSetOver (k : ℕ) {B : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k}
    (hB : B ∈ skewLieSetOver 𝕜 (Stage 𝕜 Y 𝒰 k)) :
    extOp k B ∈ skewLieSetOver 𝕜 (InductiveLimitMT 𝕜 Y 𝒰) := by
  refine ⟨extOp_smul_over k B hB.1, fun t x => ?_⟩
  rw [← extOp_smul_real, ← extOp_exp]
  exact extOp_norm_map k (NormedSpace.exp (t • B)) (hB.2 t) x

theorem extOp_rsLIE_map_smul (k : ℕ) (S : Stage 𝕜 Y 𝒰 k ≃ₗᵢ[𝕜] Stage 𝕜 Y 𝒰 k) (c : 𝕜)
    (x : InductiveLimitMT 𝕜 Y 𝒰) :
    extOp k (restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) (c • x) =
      c • extOp k (restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) x :=
  extOp_smul_over k (restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
    (rsLIE_map_smul S) c x

theorem extOp_rsLIE_norm_map (k : ℕ) (S : Stage 𝕜 Y 𝒰 k ≃ₗᵢ[𝕜] Stage 𝕜 Y 𝒰 k)
    (x : InductiveLimitMT 𝕜 Y 𝒰) :
    ‖extOp k (restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) x‖ = ‖x‖ :=
  extOp_norm_map k (restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
    (rsLIE_norm_map S) x

theorem extOp_rsLIE_left (k : ℕ) (S : Stage 𝕜 Y 𝒰 k ≃ₗᵢ[𝕜] Stage 𝕜 Y 𝒰 k)
    (x : InductiveLimitMT 𝕜 Y 𝒰) :
    extOp k (restrictScalarsLIE S.symm : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
      (extOp k (restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) x) = x := by
  have h : extOp k (restrictScalarsLIE S.symm : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) *
      extOp k (restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) = 1 := by
    rw [← extOp_mul, rsLIE_symm_mul S, extOp_one]
  have h2 := DFunLike.congr_fun h x
  rwa [mul_apply_eq_comp, one_apply_eq_self] at h2

theorem extOp_rsLIE_right (k : ℕ) (S : Stage 𝕜 Y 𝒰 k ≃ₗᵢ[𝕜] Stage 𝕜 Y 𝒰 k)
    (x : InductiveLimitMT 𝕜 Y 𝒰) :
    extOp k (restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
      (extOp k (restrictScalarsLIE S.symm : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) x) = x := by
  have h : extOp k (restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) *
      extOp k (restrictScalarsLIE S.symm : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) = 1 := by
    rw [← extOp_mul, rsLIE_mul_symm S, extOp_one]
  have h2 := DFunLike.congr_fun h x
  rwa [mul_apply_eq_comp, one_apply_eq_self] at h2

/-- Extend a `𝕜`-linear isometry equivalence `S : Stage k ≃ₗᵢ[𝕜] Stage k` to `InductiveLimitMT ≃ₗᵢ[𝕜] InductiveLimitMT`. -/
noncomputable def extIso (k : ℕ) (S : Stage 𝕜 Y 𝒰 k ≃ₗᵢ[𝕜] Stage 𝕜 Y 𝒰 k) :
    InductiveLimitMT 𝕜 Y 𝒰 ≃ₗᵢ[𝕜] InductiveLimitMT 𝕜 Y 𝒰 where
  toFun := extOp k (restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
  invFun := extOp k (restrictScalarsLIE S.symm : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k)
  map_add' := map_add (extOp k (restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k))
  map_smul' := extOp_rsLIE_map_smul k S
  left_inv := extOp_rsLIE_left k S
  right_inv := extOp_rsLIE_right k S
  norm_map' := extOp_rsLIE_norm_map k S

theorem extIso_apply (k : ℕ) (S : Stage 𝕜 Y 𝒰 k ≃ₗᵢ[𝕜] Stage 𝕜 Y 𝒰 k)
    (x : InductiveLimitMT 𝕜 Y 𝒰) :
    extIso k S x = extOp k (restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) x :=
  rfl

theorem extIso_embStage (k : ℕ) (S : Stage 𝕜 Y 𝒰 k ≃ₗᵢ[𝕜] Stage 𝕜 Y 𝒰 k) (x : Stage 𝕜 Y 𝒰 k) :
    extIso k S (embStage k x) = embStage k (S x) := by
  rw [extIso_apply, extOp_embStage, rsLIE_apply]

theorem norm_extIso_sub_id_le (k : ℕ) (S : Stage 𝕜 Y 𝒰 k ≃ₗᵢ[𝕜] Stage 𝕜 Y 𝒰 k) :
    ‖((extIso k S : InductiveLimitMT 𝕜 Y 𝒰 ≃ₗᵢ[𝕜] InductiveLimitMT 𝕜 Y 𝒰) :
        InductiveLimitMT 𝕜 Y 𝒰 →L[𝕜] InductiveLimitMT 𝕜 Y 𝒰) -
      ContinuousLinearMap.id 𝕜 (InductiveLimitMT 𝕜 Y 𝒰)‖ ≤
    ‖((S : Stage 𝕜 Y 𝒰 k ≃ₗᵢ[𝕜] Stage 𝕜 Y 𝒰 k) : Stage 𝕜 Y 𝒰 k →L[𝕜] Stage 𝕜 Y 𝒰 k) -
      ContinuousLinearMap.id 𝕜 (Stage 𝕜 Y 𝒰 k)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h1 : extIso k S x - x =
      extOp k ((restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) - 1) x := by
    rw [extOp_sub, extOp_one, sub_apply, one_apply_eq_self, extIso_apply]
  rw [sub_apply, ContinuousLinearMap.id_apply, LinearIsometryEquiv.coe_coe'']
  rw [h1]
  have h2 := (extOp k ((restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) - 1)).le_opNorm x
  have h3 : ‖extOp k ((restrictScalarsLIE S : Stage 𝕜 Y 𝒰 k →L[ℝ] Stage 𝕜 Y 𝒰 k) - 1)‖ ≤
      ‖((S : Stage 𝕜 Y 𝒰 k ≃ₗᵢ[𝕜] Stage 𝕜 Y 𝒰 k) : Stage 𝕜 Y 𝒰 k →L[𝕜] Stage 𝕜 Y 𝒰 k) -
        ContinuousLinearMap.id 𝕜 (Stage 𝕜 Y 𝒰 k)‖ := by
    refine (norm_extOp_le k _).trans ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
    rw [sub_apply, one_apply_eq_self, rsLIE_apply]
    have hy := ((S : Stage 𝕜 Y 𝒰 k →L[𝕜] Stage 𝕜 Y 𝒰 k) -
      ContinuousLinearMap.id 𝕜 (Stage 𝕜 Y 𝒰 k)).le_opNorm y
    rw [sub_apply, ContinuousLinearMap.id_apply] at hy
    exact hy
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg x))

/-! ### Part 2a: Exact Microtransitivity of `InductiveLimitMT 𝕜 Y 𝒰` -/

/-- Non-strict microtransitivity predicate preserved with zero constant loss across ultrapowers. -/
def NonStrictMTOver (𝕜 : Type) [RCLike 𝕜] (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (β δ : ℝ) : Prop :=
  ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → ‖u - v‖ < β →
    ∃ T : E ≃ₗᵢ[𝕜] E, T u = v ∧
      ‖(T : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E‖ ≤ δ

theorem nonStrictMTOver_ultrapower {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] {β δ : ℝ} (hδ : 0 ≤ δ)
    (hE : NonStrictMTOver 𝕜 E β δ) :
    NonStrictMTOver 𝕜 (BanachUltrapower E 𝒰) β δ := by
  intro a b ha hb hab
  obtain ⟨x, rfl, hx⟩ := BanachUltrapower.exists_unit_rep (𝒰 := 𝒰) ha
  obtain ⟨y, rfl, hy⟩ := BanachUltrapower.exists_unit_rep (𝒰 := 𝒰) hb
  have hclose : ∀ᶠ n in (𝒰 : Filter ℕ), ‖x.seq n - y.seq n‖ < β := by
    have ht := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (x - y)
    rw [BanachUltrapower.mk_sub] at ht
    exact ht.eventually (Iio_mem_nhds hab)
  have hchoose : ∀ n : ℕ, ∃ T : E ≃ₗᵢ[𝕜] E,
      ‖x.seq n - y.seq n‖ < β →
        T (x.seq n) = y.seq n ∧ ‖(T : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E‖ ≤ δ := by
    intro n
    by_cases h : ‖x.seq n - y.seq n‖ < β
    · obtain ⟨T, h1, h2⟩ := hE (x.seq n) (y.seq n) (hx n) (hy n) h
      exact ⟨T, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨LinearIsometryEquiv.refl 𝕜 E, fun h' => absurd h' h⟩
  choose T hT using hchoose
  refine ⟨BanachUltrapower.ultraIsoOver (𝒰 := 𝒰) T, ?_, ?_⟩
  · change BanachUltrapower.mk ⟨fun n => T n (x.seq n), _⟩ = BanachUltrapower.mk y
    rw [BanachUltrapower.mk_eq_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hclose] with n hn
    simp [(hT n hn).1]
  · exact BanachUltrapower.norm_ultraIsoOver_sub_id_le T hδ
      (hclose.mono fun n hn => (hT n hn).2)

theorem nonStrictMTOver_stage {β δ : ℝ} (hδ : 0 ≤ δ)
    (hY : NonStrictMTOver 𝕜 Y β δ) (k : ℕ) :
    NonStrictMTOver 𝕜 (Stage 𝕜 Y 𝒰 k) β δ := by
  induction k with
  | zero => exact hY
  | succ k ih => exact nonStrictMTOver_ultrapower hδ ih

/-- Every unit vector in `InductiveLimitMT` is approximated within `η > 0` by a unit vector
in `PreLimit` (hence in some stage `k`). -/
theorem exists_stage_unit_close (x : InductiveLimitMT 𝕜 Y 𝒰) (hx : ‖x‖ = 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ (k : ℕ) (u : Stage 𝕜 Y 𝒰 k), ‖u‖ = 1 ∧ ‖embStage k u - x‖ < η := by
  have hη2 : 0 < min (η / 2) (1 / 2) := lt_min (half_pos hη) (by norm_num)
  have hdense : DenseRange ((↑) : PreLimit 𝕜 Y 𝒰 → InductiveLimitMT 𝕜 Y 𝒰) :=
    UniformSpace.Completion.denseRange_coe
  obtain ⟨y, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (hdense x) (min (η / 2) (1 / 2)) hη2
  rw [dist_comm, dist_eq_norm] at ha
  have ha_pos : 0 < ‖a‖ := by
    have htri : ‖x‖ - ‖(a : InductiveLimitMT 𝕜 Y 𝒰)‖ ≤ ‖(a : InductiveLimitMT 𝕜 Y 𝒰) - x‖ := by
      have := norm_sub_norm_le x (a : InductiveLimitMT 𝕜 Y 𝒰)
      rw [norm_sub_rev] at this
      exact this
    rw [hx, UniformSpace.Completion.norm_coe] at htri
    linarith [min_le_right (η / 2) (1 / 2)]
  obtain ⟨k, u0, rfl⟩ := PreLimit.exists_rep a
  rw [PreLimit.norm_ofStage] at ha_pos
  let u : Stage 𝕜 Y 𝒰 k := ‖u0‖⁻¹ • u0
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha_pos, inv_mul_cancel₀ ha_pos.ne']
  refine ⟨k, u, hu1, ?_⟩
  have hnorm_diff : ‖embStage k u - embStage k u0‖ = |1 - ‖u0‖| := by
    rw [← map_sub, (embStage k).norm_map]
    have heq : u - u0 = (‖u0‖⁻¹ - 1) • u0 := by simp [u, sub_smul]
    rw [heq, norm_smul, Real.norm_eq_abs]
    calc |‖u0‖⁻¹ - 1| * ‖u0‖ = |‖u0‖⁻¹ - 1| * |‖u0‖| := by rw [abs_of_pos ha_pos]
      _ = |(‖u0‖⁻¹ - 1) * ‖u0‖| := (abs_mul _ _).symm
      _ = |1 - ‖u0‖| := by rw [sub_mul, inv_mul_cancel₀ ha_pos.ne', one_mul]
  have htri : ‖embStage k u - x‖ ≤ ‖embStage k u - embStage k u0‖ + ‖embStage k u0 - x‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub (embStage k u) (embStage k u0) x
  have habs : |1 - ‖u0‖| ≤ ‖embStage k u0 - x‖ := by
    have h := abs_norm_sub_norm_le (embStage k u0) x
    rw [(embStage k).norm_map, hx, abs_sub_comm] at h
    exact h
  have hlt : ‖embStage k u0 - x‖ < η / 2 := lt_of_lt_of_le ha (min_le_left _ _)
  linarith

/-- Part I Lemma 7 (microtransitivity): `InductiveLimitMT 𝕜 Y 𝒰` is `𝕜`-microtransitive. -/
theorem isMicrotransitiveOver (hMT : IsMicrotransitiveOver 𝕜 Y) :
    IsMicrotransitiveOver 𝕜 (InductiveLimitMT 𝕜 Y 𝒰) := by
  intro ε hε
  let ε₀ : ℝ := ε / 2
  have hε₀ : 0 < ε₀ := half_pos hε
  -- Choose `β_j ∈ (0, 2⁻¹ ^ j]` with `NonStrictMTOver 𝕜 Y (β_j) (ε₀ / 2^(j+1))`
  have hβ_ex : ∀ j : ℕ, ∃ β : ℝ, 0 < β ∧ β ≤ (2 : ℝ)⁻¹ ^ j ∧
      NonStrictMTOver 𝕜 Y β (ε₀ / (2 : ℝ) ^ (j + 1)) := by
    intro j
    obtain ⟨β₀, hβ₀_pos, hβ₀⟩ := hMT (ε₀ / (2 : ℝ) ^ (j + 1)) (by positivity)
    refine ⟨min β₀ ((2 : ℝ)⁻¹ ^ j), lt_min hβ₀_pos (by positivity), min_le_right _ _, ?_⟩
    intro u v hu hv huv
    obtain ⟨T, hT1, hT2⟩ := hβ₀ u v hu hv (lt_of_lt_of_le huv (min_le_left _ _))
    exact ⟨T, hT1, hT2.le⟩
  choose β hβ_pos hβ_le hβ_mt using hβ_ex
  refine ⟨β 0 / 2, half_pos (hβ_pos 0), fun x y hx hy hxy => ?_⟩
  -- Inductive step: given `(x_j, T_j)` with `‖x_j‖ = 1`, `T_j x = x_j`, `‖x_j - y‖ < β j / 2`,
  -- produce `(x_{j+1}, T_{j+1})` with `‖T_{j+1} - T_j‖ ≤ ε₀ / 2^(j+1)` and same for `.symm`.
  have hstep : ∀ (j : ℕ) (p : { T : InductiveLimitMT 𝕜 Y 𝒰 ≃ₗᵢ[𝕜] InductiveLimitMT 𝕜 Y 𝒰 //
      ‖T x - y‖ < β j / 2 }),
      { T' : InductiveLimitMT 𝕜 Y 𝒰 ≃ₗᵢ[𝕜] InductiveLimitMT 𝕜 Y 𝒰 //
        ‖T' x - y‖ < β (j + 1) / 2 ∧
        ‖(T' : InductiveLimitMT 𝕜 Y 𝒰 →L[𝕜] InductiveLimitMT 𝕜 Y 𝒰) -
          (p.1 : InductiveLimitMT 𝕜 Y 𝒰 →L[𝕜] InductiveLimitMT 𝕜 Y 𝒰)‖ ≤ ε₀ / (2 : ℝ) ^ (j + 1) ∧
        ‖(T'.symm : InductiveLimitMT 𝕜 Y 𝒰 →L[𝕜] InductiveLimitMT 𝕜 Y 𝒰) -
          (p.1.symm : InductiveLimitMT 𝕜 Y 𝒰 →L[𝕜] InductiveLimitMT 𝕜 Y 𝒰)‖ ≤
          ε₀ / (2 : ℝ) ^ (j + 1) } := by
    intro j ⟨T, hT⟩
    let η : ℝ := min (β j / 4) (β (j + 1) / 4)
    have hη : 0 < η := lt_min (by linarith [hβ_pos j]) (by linarith [hβ_pos (j + 1)])
    have hxT : ‖T x‖ = 1 := by rw [T.norm_map, hx]
    have hex : ∃ (k : ℕ) (u v : Stage 𝕜 Y 𝒰 k), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        ‖embStage k u - T x‖ < η ∧ ‖embStage k v - y‖ < η := by
      obtain ⟨k₁, u₁, hu₁, hdu₁⟩ := exists_stage_unit_close (T x) hxT hη
      obtain ⟨k₂, v₂, hv₂, hdv₂⟩ := exists_stage_unit_close y hy hη
      let k := max k₁ k₂
      let u := stageEmb 𝕜 Y 𝒰 (le_max_left k₁ k₂) u₁
      let v := stageEmb 𝕜 Y 𝒰 (le_max_right k₁ k₂) v₂
      have hemb_u : embStage k u = embStage k₁ u₁ := by
        show ((PreLimit.ofStage k (stageEmb 𝕜 Y 𝒰 (le_max_left k₁ k₂) u₁) : PreLimit 𝕜 Y 𝒰) :
          InductiveLimitMT 𝕜 Y 𝒰) = _
        rw [PreLimit.ofStage_eq_of_le]; rfl
      have hemb_v : embStage k v = embStage k₂ v₂ := by
        show ((PreLimit.ofStage k (stageEmb 𝕜 Y 𝒰 (le_max_right k₁ k₂) v₂) : PreLimit 𝕜 Y 𝒰) :
          InductiveLimitMT 𝕜 Y 𝒰) = _
        rw [PreLimit.ofStage_eq_of_le]; rfl
      exact ⟨k, u, v, by rw [(stageEmb 𝕜 Y 𝒰 _).norm_map, hu₁],
        by rw [(stageEmb 𝕜 Y 𝒰 _).norm_map, hv₂],
        by rwa [hemb_u], by rwa [hemb_v]⟩
    let k := Classical.choose hex
    let u := Classical.choose (Classical.choose_spec hex)
    let v := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    have huv_spec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    rcases huv_spec with ⟨hu1, hv1, hdu, hdv⟩
    have huv_lt : ‖u - v‖ < β j := by
      have hnorm : ‖u - v‖ = ‖embStage k u - embStage k v‖ := by
        rw [← map_sub, (embStage k).norm_map]
      rw [hnorm]
      have h1 : ‖embStage k u - embStage k v‖ ≤
          ‖embStage k u - T x‖ + ‖T x - y‖ + ‖y - embStage k v‖ := by
        calc ‖embStage k u - embStage k v‖
            ≤ ‖embStage k u - T x‖ + ‖T x - embStage k v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖embStage k u - T x‖ + (‖T x - y‖ + ‖y - embStage k v‖) := by
              linarith [norm_sub_le_norm_sub_add_norm_sub (T x) y (embStage k v)]
          _ = _ := by ring
      rw [norm_sub_rev y (embStage k v)] at h1
      linarith [min_le_left (β j / 4) (β (j + 1) / 4)]
    have hSk := nonStrictMTOver_stage (by positivity) (hβ_mt j) k u v hu1 hv1 huv_lt
    let S := Classical.choose hSk
    have hS_spec := Classical.choose_spec hSk
    let R := extIso k S
    let T' := T.trans R
    have hR_le : ‖(R : InductiveLimitMT 𝕜 Y 𝒰 →L[𝕜] InductiveLimitMT 𝕜 Y 𝒰) -
        ContinuousLinearMap.id 𝕜 (InductiveLimitMT 𝕜 Y 𝒰)‖ ≤ ε₀ / (2 : ℝ) ^ (j + 1) :=
      (norm_extIso_sub_id_le k S).trans hS_spec.2
    refine ⟨T', ?_, ?_, ?_⟩
    · have hRu : R (embStage k u) = embStage k v := by
        rw [extIso_embStage, hS_spec.1]
      have htri : ‖T' x - y‖ ≤ ‖R (T x) - R (embStage k u)‖ + ‖embStage k v - y‖ := by
        have : T' x - y = (R (T x) - R (embStage k u)) + (embStage k v - y) := by
          change R (T x) - y = _; rw [hRu]; abel
        rw [this]; exact norm_add_le _ _
      rw [← map_sub, R.norm_map, norm_sub_rev (T x) (embStage k u)] at htri
      linarith [min_le_right (β j / 4) (β (j + 1) / 4)]
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
      change ‖R (T z) - T z‖ ≤ _
      have h1 := ((R : InductiveLimitMT 𝕜 Y 𝒰 →L[𝕜] InductiveLimitMT 𝕜 Y 𝒰) -
        ContinuousLinearMap.id 𝕜 (InductiveLimitMT 𝕜 Y 𝒰)).le_opNorm (T z)
      rw [T.norm_map] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hR_le (norm_nonneg z))
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
      change ‖T.symm (R.symm z) - T.symm z‖ ≤ _
      rw [← map_sub, T.symm.norm_map]
      have h1 : ‖R.symm z - z‖ = ‖R (R.symm z) - R z‖ := by
        rw [← map_sub, R.norm_map]
      rw [h1, R.apply_symm_apply, norm_sub_rev]
      have h2 := ((R : InductiveLimitMT 𝕜 Y 𝒰 →L[𝕜] InductiveLimitMT 𝕜 Y 𝒰) -
        ContinuousLinearMap.id 𝕜 (InductiveLimitMT 𝕜 Y 𝒰)).le_opNorm z
      exact h2.trans (mul_le_mul_of_nonneg_right hR_le (norm_nonneg z))
  -- Build the recursive sequence `seq j`
  let seq : ∀ j : ℕ, { T : InductiveLimitMT 𝕜 Y 𝒰 ≃ₗᵢ[𝕜] InductiveLimitMT 𝕜 Y 𝒰 //
      ‖T x - y‖ < β j / 2 } :=
    Nat.rec ⟨LinearIsometryEquiv.refl 𝕜 _, by simpa using hxy⟩
      (fun j p => ⟨(hstep j p).1, (hstep j p).2.1⟩)
  let F : ℕ → (InductiveLimitMT 𝕜 Y 𝒰 →L[𝕜] InductiveLimitMT 𝕜 Y 𝒰) :=
    fun j => ((seq j).1 : InductiveLimitMT 𝕜 Y 𝒰 →L[𝕜] InductiveLimitMT 𝕜 Y 𝒰)
  let G : ℕ → (InductiveLimitMT 𝕜 Y 𝒰 →L[𝕜] InductiveLimitMT 𝕜 Y 𝒰) :=
    fun j => ((seq j).1.symm : InductiveLimitMT 𝕜 Y 𝒰 →L[𝕜] InductiveLimitMT 𝕜 Y 𝒰)
  have hF_step : ∀ j, dist (F j) (F (j + 1)) ≤ (ε₀ / 2) * (1 / 2 : ℝ) ^ j := fun j => by
    rw [dist_comm, dist_eq_norm]
    have h := (hstep j (seq j)).2.2.1
    calc ‖F (j + 1) - F j‖ ≤ ε₀ / (2 : ℝ) ^ (j + 1) := h
      _ = (ε₀ / 2) * (1 / 2 : ℝ) ^ j := by rw [pow_succ, one_div, inv_pow]; ring
  have hG_step : ∀ j, dist (G j) (G (j + 1)) ≤ (ε₀ / 2) * (1 / 2 : ℝ) ^ j := fun j => by
    rw [dist_comm, dist_eq_norm]
    have h := (hstep j (seq j)).2.2.2
    calc ‖G (j + 1) - G j‖ ≤ ε₀ / (2 : ℝ) ^ (j + 1) := h
      _ = (ε₀ / 2) * (1 / 2 : ℝ) ^ j := by rw [pow_succ, one_div, inv_pow]; ring
  have hF_cauchy : CauchySeq F :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) (ε₀ / 2) (by norm_num) hF_step
  have hG_cauchy : CauchySeq G :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) (ε₀ / 2) (by norm_num) hG_step
  obtain ⟨T_lim, hT_lim⟩ := cauchySeq_tendsto_of_complete hF_cauchy
  obtain ⟨S_lim, hS_lim⟩ := cauchySeq_tendsto_of_complete hG_cauchy
  have hleft : ∀ z, S_lim (T_lim z) = z := fun z => by
    have h1 : Tendsto (fun j => G j (F j z)) atTop (nhds (S_lim (T_lim z))) := by
      have hcomp := (ContinuousLinearMap.compL 𝕜 _ _ _).continuous₂.tendsto (S_lim, T_lim)
      have hfg := hcomp.comp (hS_lim.prodMk_nhds hT_lim)
      exact ((ContinuousLinearMap.apply 𝕜 (InductiveLimitMT 𝕜 Y 𝒰) z).continuous.tendsto _).comp hfg
    have h2 : (fun j => G j (F j z)) = fun _ => z := funext fun j => (seq j).1.symm_apply_apply z
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hright : ∀ z, T_lim (S_lim z) = z := fun z => by
    have h1 : Tendsto (fun j => F j (G j z)) atTop (nhds (T_lim (S_lim z))) := by
      have hcomp := (ContinuousLinearMap.compL 𝕜 _ _ _).continuous₂.tendsto (T_lim, S_lim)
      have hfg := hcomp.comp (hT_lim.prodMk_nhds hS_lim)
      exact ((ContinuousLinearMap.apply 𝕜 (InductiveLimitMT 𝕜 Y 𝒰) z).continuous.tendsto _).comp hfg
    have h2 : (fun j => F j (G j z)) = fun _ => z := funext fun j => (seq j).1.apply_symm_apply z
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hnorm_lim : ∀ z, ‖T_lim z‖ = ‖z‖ := fun z => by
    have h1 : Tendsto (fun j => ‖F j z‖) atTop (nhds ‖T_lim z‖) :=
      (continuous_norm.tendsto _).comp
        (((ContinuousLinearMap.apply 𝕜 (InductiveLimitMT 𝕜 Y 𝒰) z).continuous.tendsto _).comp hT_lim)
    have h2 : (fun j => ‖F j z‖) = fun _ => ‖z‖ := funext fun j => (seq j).1.norm_map z
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  let T_iso : InductiveLimitMT 𝕜 Y 𝒰 ≃ₗᵢ[𝕜] InductiveLimitMT 𝕜 Y 𝒰 :=
    { toFun := T_lim
      invFun := S_lim
      left_inv := hleft
      right_inv := hright
      map_add' := T_lim.map_add
      map_smul' := T_lim.map_smul
      norm_map' := hnorm_lim }
  refine ⟨T_iso, ?_, ?_⟩
  · -- `T_lim x = y` because `‖F j x - y‖ < β j / 2 ≤ 2⁻¹ ^ j / 2 → 0`
    have h1 : Tendsto (fun j => F j x) atTop (nhds (T_lim x)) :=
      ((ContinuousLinearMap.apply 𝕜 (InductiveLimitMT 𝕜 Y 𝒰) x).continuous.tendsto _).comp hT_lim
    have h2 : Tendsto (fun j => ‖F j x - y‖) atTop (nhds 0) :=
      squeeze_zero (fun _ => norm_nonneg _)
        (fun j => ((seq j).2.trans_le (div_le_div_of_nonneg_right (hβ_le j) (by norm_num))).le)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          (by norm_num)).div_const (2 : ℝ))
    have h3 : Tendsto (fun j => F j x) atTop (nhds y) := tendsto_iff_norm_sub_tendsto_zero.mpr h2
    exact tendsto_nhds_unique h1 h3
  · -- `‖T_lim - id‖ ≤ ε₀ < ε` via `dist_le_of_le_geometric_of_tendsto₀`
    have hdist : dist (F 0) T_lim ≤ (ε₀ / 2) / (1 - 1 / 2 : ℝ) :=
      dist_le_of_le_geometric_of_tendsto₀ (1 / 2 : ℝ) (ε₀ / 2) (by norm_num) hF_step hT_lim
    have hF0 : F 0 = ContinuousLinearMap.id 𝕜 (InductiveLimitMT 𝕜 Y 𝒰) := rfl
    rw [hF0, dist_comm, dist_eq_norm] at hdist
    have hval : (ε₀ / 2) / (1 - 1 / 2 : ℝ) = ε₀ := by ring
    have hε₀_eq : ε₀ = ε / 2 := rfl
    change ‖T_lim - ContinuousLinearMap.id 𝕜 (InductiveLimitMT 𝕜 Y 𝒰)‖ < ε
    linarith

/-! ### Part 2b: Infinite-Dimensional `skewSubmoduleOver 𝕜 (InductiveLimitMT 𝕜 Y 𝒰)` -/

/-- Part I Lemma 7 (infinite-dimensional skew Lie algebra): if `Y` is infinite-dimensional `𝕜`-MT
and `𝒰 = Filter.hyperfilter ℕ`, then under `DynkinBCHClosure` the algebra `Z_𝕜(X_∞)` is infinite-dimensional over `ℝ`. -/
theorem not_finite_skewSubmoduleOver
    (hBCH : DynkinBCHClosure.{u})
    (hInf : ¬ Module.Finite ℝ Y)
    (hMT : IsMicrotransitiveOver 𝕜 Y) :
    ¬ Module.Finite ℝ (skewSubmoduleOver 𝕜 (InductiveLimitMT 𝕜 Y (Filter.hyperfilter ℕ))) := by
  let 𝒰 := Filter.hyperfilter ℕ
  intro hFin
  -- Under `hFin`, each stage’s skew algebra embeds via `extOp k` into the finite-dimensional limit algebra.
  have hStageInf : ∀ k : ℕ, ¬ Module.Finite ℝ (Stage 𝕜 Y 𝒰 k) := fun k hFk =>
    hInf (Module.Finite.of_injective
      ((stageEmb 𝕜 Y 𝒰 (Nat.zero_le k)).toLinearMap.restrictScalars ℝ)
      (stageEmb 𝕜 Y 𝒰 (Nat.zero_le k)).injective)
  have hStageMT : ∀ k : ℕ, IsMicrotransitiveOver 𝕜 (Stage 𝕜 Y 𝒰 k) := fun k => by
    induction k with
    | zero => exact hMT
    | succ k ih => exact BanachUltrapower.isMicrotransitiveOver_ultrapower ih
  have hStageFin : ∀ k : ℕ,
      Module.Finite ℝ (skewSubmoduleOver 𝕜 (Stage 𝕜 Y 𝒰 k)) ∧
      Module.finrank ℝ (skewSubmoduleOver 𝕜 (Stage 𝕜 Y 𝒰 k)) ≤
        Module.finrank ℝ (skewSubmoduleOver 𝕜 (InductiveLimitMT 𝕜 Y 𝒰)) := by
    intro k
    let φ : skewSubmoduleOver 𝕜 (Stage 𝕜 Y 𝒰 k) →ₗ[ℝ]
        skewSubmoduleOver 𝕜 (InductiveLimitMT 𝕜 Y 𝒰) :=
      { toFun := fun B => ⟨extOp k B.1, extOp_mem_skewLieSetOver k B.2⟩
        map_add' := fun A B => Subtype.ext (extOp_add k A.1 B.1)
        map_smul' := fun r B => Subtype.ext (extOp_smul_real k r B.1) }
    have hφ_inj : Function.Injective φ := fun A B h => by
      have h1 : extOp k A.1 = extOp k B.1 := congrArg Subtype.val h
      have h2 : ‖A.1 - B.1‖ = 0 := by
        rw [← norm_extOp_eq k (A.1 - B.1), extOp_sub, h1, sub_self, norm_zero]
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h2))
    have hFk : Module.Finite ℝ (skewSubmoduleOver 𝕜 (Stage 𝕜 Y 𝒰 k)) :=
      Module.Finite.of_injective φ hφ_inj
    exact ⟨hFk, LinearMap.finrank_le_finrank_of_injective hφ_inj⟩
  -- Each ultrapower step strictly increases `finrank ℝ (skewSubmoduleOver 𝕜 (Stage k))` by at least 1!
  have hStepGrow : ∀ k : ℕ,
      k ≤ Module.finrank ℝ (skewSubmoduleOver 𝕜 (Stage 𝕜 Y 𝒰 k)) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have hFk := (hStageFin k).1
        have hFk1 := (hStageFin (k + 1)).1
        obtain ⟨BTld, hBTld_mem, _, hBTld_far⟩ :=
          exists_new_skew_in_ultrapower (𝕜 := 𝕜) (E := Stage 𝕜 Y 𝒰 k) (hStageInf k) (hStageMT k) hBCH hFk
        -- Diagonal map `Z_𝕜(X_k) →ₗ[ℝ] Z_𝕜(X_{k+1})` is injective and misses `BTld`!
        let diagL : skewSubmoduleOver 𝕜 (Stage 𝕜 Y 𝒰 k) →ₗ[ℝ]
            skewSubmoduleOver 𝕜 (Stage 𝕜 Y 𝒰 (k + 1)) :=
          { toFun := fun B =>
              ⟨BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => B.1)
                ⟨‖B.1‖, norm_nonneg _, fun _ => le_rfl⟩,
               ⟨fun c a => by
                  have h := PreLimit.liftOp_smul_over (Nat.le_succ k) B.1 B.2.1 c a
                  rw [PreLimit.liftOp_succ (le_refl k), PreLimit.liftOp_refl] at h
                  exact h,
                fun t a => by
                  have h1 := PreLimit.liftOp_norm_map (Nat.le_succ k) (NormedSpace.exp (t • B.1)) (B.2.2 t) a
                  rw [PreLimit.liftOp_succ (le_refl k), PreLimit.liftOp_refl] at h1
                  have h2 : BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => NormedSpace.exp (t • B.1))
                        ⟨‖NormedSpace.exp (t • B.1)‖, norm_nonneg _, fun _ => le_rfl⟩ =
                      NormedSpace.exp (t • BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => B.1)
                        ⟨‖B.1‖, norm_nonneg _, fun _ => le_rfl⟩) := by
                    rw [← BanachUltrapower.ultraCLM_smul, BanachUltrapower.exp_ultraCLM]
                  rwa [h2] at h1⟩⟩
            map_add' := fun A B => Subtype.ext (BanachUltrapower.ultraCLM_add (𝒰 := 𝒰)
              (fun _ => A.1) (fun _ => B.1) ⟨‖A.1‖, norm_nonneg _, fun _ => le_rfl⟩
              ⟨‖B.1‖, norm_nonneg _, fun _ => le_rfl⟩)
            map_smul' := fun r B => Subtype.ext (BanachUltrapower.ultraCLM_smul (𝒰 := 𝒰) r
              (fun _ => B.1) ⟨‖B.1‖, norm_nonneg _, fun _ => le_rfl⟩) }
        have hdiag_inj : Function.Injective diagL := fun A B h => by
          have h1 : BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => A.1)
                ⟨‖A.1‖, norm_nonneg _, fun _ => le_rfl⟩ =
              BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => B.1)
                ⟨‖B.1‖, norm_nonneg _, fun _ => le_rfl⟩ := congrArg Subtype.val h
          refine Subtype.ext ?_
          ext x
          have h2 := congrArg (fun T => T (BanachUltrapower.diagEmbed (Stage 𝕜 Y 𝒰 k) 𝒰 x)) h1
          change BanachUltrapower.diagEmbed (Stage 𝕜 Y 𝒰 k) 𝒰 (A.1 x) =
            BanachUltrapower.diagEmbed (Stage 𝕜 Y 𝒰 k) 𝒰 (B.1 x) at h2
          exact (BanachUltrapower.diagEmbed (Stage 𝕜 Y 𝒰 k) 𝒰).injective h2
        have hnot_mem : (⟨BTld, hBTld_mem⟩ : skewSubmoduleOver 𝕜 (Stage 𝕜 Y 𝒰 (k + 1))) ∉
            LinearMap.range diagL := by
          rintro ⟨B, hB⟩
          have h1 : BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => B.1)
              ⟨‖B.1‖, norm_nonneg _, fun _ => le_rfl⟩ = BTld := congrArg Subtype.val hB
          have hfar := hBTld_far B.1 B.2
          rw [h1, sub_self, norm_zero] at hfar
          linarith
        have hlt_range : LinearMap.range diagL < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          exact hnot_mem (htop.symm ▸ Submodule.mem_top)
        have hlt_dim : Module.finrank ℝ (LinearMap.range diagL) <
            Module.finrank ℝ (skewSubmoduleOver 𝕜 (Stage 𝕜 Y 𝒰 (k + 1))) :=
          Submodule.finrank_lt hlt_range.ne
        have heq_dim : Module.finrank ℝ (LinearMap.range diagL) =
            Module.finrank ℝ (skewSubmoduleOver 𝕜 (Stage 𝕜 Y 𝒰 k)) :=
          LinearMap.finrank_range_of_inj hdiag_inj
        omega
  have hcontra := (hStepGrow (Module.finrank ℝ (skewSubmoduleOver 𝕜 (InductiveLimitMT 𝕜 Y 𝒰)) + 1)).trans
    (hStageFin _).2
  omega

end InductiveLimitMT

end InductiveLimitConstruction

end MicrotransitiveBanachSpacesAreHilbert.Problem15

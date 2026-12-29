/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.MilmanPettis
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Properties of the Banach-Space Ultrapower `E^𝒰`

Pure-kernel properties of `BanachUltrapower E 𝒰` (`Problem15/HeadlineDefs.lean`), zero citations:

* `completeSpace`: `BanachUltrapower E 𝒰` is complete whenever `E` is complete (both principal and
  nonprincipal `𝒰`).
* `diagEmbed`, `diagEmbedOver`: isometric diagonal embedding `E →ₗᵢ[𝕜] BanachUltrapower E 𝒰`.
* `SMul 𝕜`, `NormedSpace 𝕜`, `IsScalarTower ℝ 𝕜`: complex/real scalar compatibility.
* `ultraCLM`, `ultraCLMOver`, `ultraIsoOver`: ultrapowers of uniformly bounded operators and
  linear isometries. The real operator construction respects Lie brackets and, for complete
  spaces, commutes with `NormedSpace.exp`.
* `uniformConvexSpace_ultrapower`, `isUniformlySmooth_ultrapower`,
  `isMicrotransitiveOver_ultrapower` (pure-kernel proof of `arXiv:1906.09279` Lem. 2.7).
* `ultraWeakProj` and `ultraWeakProjOver` give contractive weak-limit retractions onto a
  uniformly convex real Banach space `E`. The latter is `𝕜`-linear for compatible scalars.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15.BanachUltrapower

open Filter Topology

universe u

section BasicReps

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝒰 : Ultrafilter ℕ}

/-- Induction principle for `BanachUltrapower E 𝒰` preserving `mk x` (avoiding `⟦x⟧` type mismatch). -/
theorem ind {P : BanachUltrapower E 𝒰 → Prop} (h : ∀ x : BoundedSeq E, P (mk x))
    (a : BanachUltrapower E 𝒰) : P a :=
  Quotient.inductionOn a h

@[simp]
theorem mk_zero : (mk (0 : BoundedSeq E) : BanachUltrapower E 𝒰) = 0 := rfl

@[simp]
theorem mk_add (x y : BoundedSeq E) :
    (mk (x + y) : BanachUltrapower E 𝒰) = mk x + mk y := rfl

@[simp]
theorem mk_neg (x : BoundedSeq E) :
    (mk (-x) : BanachUltrapower E 𝒰) = -mk x := rfl

@[simp]
theorem mk_sub (x y : BoundedSeq E) :
    (mk (x - y) : BanachUltrapower E 𝒰) = mk x - mk y := rfl

@[simp]
theorem mk_smul (c : ℝ) (x : BoundedSeq E) :
    (mk (c • x) : BanachUltrapower E 𝒰) = c • mk x := rfl

theorem tendsto_norm_mk (x : BoundedSeq E) :
    Tendsto (fun n => ‖x.seq n‖) (𝒰 : Filter ℕ) (nhds ‖(mk x : BanachUltrapower E 𝒰)‖) :=
  BoundedSeq.tendsto_ultraNorm 𝒰 x

theorem norm_mk_le_of_eventually {x : BoundedSeq E} {C : ℝ}
    (h : ∀ᶠ n in (𝒰 : Filter ℕ), ‖x.seq n‖ ≤ C) :
    ‖(mk x : BanachUltrapower E 𝒰)‖ ≤ C :=
  le_of_tendsto (tendsto_norm_mk x) h

theorem norm_mk_le_of_forall {x : BoundedSeq E} {C : ℝ} (h : ∀ n, ‖x.seq n‖ ≤ C) :
    ‖(mk x : BanachUltrapower E 𝒰)‖ ≤ C :=
  norm_mk_le_of_eventually (Eventually.of_forall h)

theorem le_norm_mk_of_eventually {x : BoundedSeq E} {C : ℝ}
    (h : ∀ᶠ n in (𝒰 : Filter ℕ), C ≤ ‖x.seq n‖) :
    C ≤ ‖(mk x : BanachUltrapower E 𝒰)‖ :=
  ge_of_tendsto (tendsto_norm_mk x) h

theorem mk_eq_iff (x y : BoundedSeq E) :
    (mk x : BanachUltrapower E 𝒰) = mk y ↔
      Tendsto (fun n => ‖x.seq n - y.seq n‖) (𝒰 : Filter ℕ) (nhds 0) := by
  constructor
  · intro h
    have h0 : ‖(mk (x - y) : BanachUltrapower E 𝒰)‖ = 0 := by
      rw [mk_sub, h, sub_self, norm_zero]
    have ht := tendsto_norm_mk (𝒰 := 𝒰) (x - y)
    rwa [h0] at ht
  · intro h
    have h0 : BoundedSeq.ultraNorm 𝒰 (x - y) = 0 :=
      tendsto_nhds_unique (BoundedSeq.tendsto_ultraNorm 𝒰 (x - y)) h
    exact Quotient.sound h0

/-- Every element of norm `≤ 1` in `E^𝒰` admits a representative with `‖x_n‖ ≤ 1` for all `n`. -/
theorem exists_ball_rep {a : BanachUltrapower E 𝒰} (ha : ‖a‖ ≤ 1) :
    ∃ x : BoundedSeq E, mk x = a ∧ ∀ n : ℕ, ‖x.seq n‖ ≤ 1 := by
  obtain ⟨x₀, rfl⟩ : ∃ x₀ : BoundedSeq E, mk x₀ = a := Quotient.exists_rep a
  let y : BoundedSeq E :=
    ⟨fun n => if ‖x₀.seq n‖ ≤ 1 then x₀.seq n else ‖x₀.seq n‖⁻¹ • x₀.seq n,
      1, zero_le_one, fun n => by
        by_cases h : ‖x₀.seq n‖ ≤ 1
        · simp [h]
        · push Not at h
          have hpos : 0 < ‖x₀.seq n‖ := by linarith
          simp only [not_le.mpr h, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hpos, inv_mul_cancel₀ hpos.ne', le_refl]⟩
  refine ⟨y, ?_, fun n => ?_⟩
  · rw [mk_eq_iff]
    have hnorm : Tendsto (fun n => ‖x₀.seq n‖) (𝒰 : Filter ℕ) (nhds ‖(mk x₀ : BanachUltrapower E 𝒰)‖) :=
      tendsto_norm_mk x₀
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hev : ∀ᶠ n in (𝒰 : Filter ℕ), ‖x₀.seq n‖ < 1 + ε := by
      have hlt : ‖(mk x₀ : BanachUltrapower E 𝒰)‖ < 1 + ε := by linarith
      exact hnorm.eventually (Iio_mem_nhds hlt)
    filter_upwards [hev] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    change ‖y.seq n - x₀.seq n‖ < ε
    by_cases h1 : ‖x₀.seq n‖ ≤ 1
    · simp [y, h1, hε]
    · push Not at h1
      have hpos : 0 < ‖x₀.seq n‖ := by linarith
      have hsub : y.seq n - x₀.seq n = (‖x₀.seq n‖⁻¹ - 1) • x₀.seq n := by
        simp [y, not_le.mpr h1, sub_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have hmul : |‖x₀.seq n‖⁻¹ - 1| * ‖x₀.seq n‖ = ‖x₀.seq n‖ - 1 := by
        have hle : ‖x₀.seq n‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, sub_mul, one_mul,
          inv_mul_cancel₀ hpos.ne']
      rw [hmul]
      linarith
  · by_cases h : ‖x₀.seq n‖ ≤ 1
    · simp [y, h]
    · push Not at h
      have hpos : 0 < ‖x₀.seq n‖ := by linarith
      simp only [y, not_le.mpr h, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hpos, inv_mul_cancel₀ hpos.ne', le_refl]

/-- Every unit vector in `E^𝒰` admits a representative with `‖x_n‖ = 1` for all `n`. -/
theorem exists_unit_rep {a : BanachUltrapower E 𝒰} (ha : ‖a‖ = 1) :
    ∃ x : BoundedSeq E, mk x = a ∧ ∀ n : ℕ, ‖x.seq n‖ = 1 := by
  obtain ⟨x₀, rfl⟩ : ∃ x₀ : BoundedSeq E, mk x₀ = a := Quotient.exists_rep a
  have hnorm : Tendsto (fun n => ‖x₀.seq n‖) (𝒰 : Filter ℕ) (nhds 1) := by
    have ht := tendsto_norm_mk (𝒰 := 𝒰) x₀
    rwa [ha] at ht
  have hpos_ev : ∀ᶠ n in (𝒰 : Filter ℕ), (1 / 2 : ℝ) < ‖x₀.seq n‖ :=
    hnorm.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨k₀, hk₀⟩ := hpos_ev.exists
  have hk₀_pos : 0 < ‖x₀.seq k₀‖ := by linarith
  let e₀ : E := ‖x₀.seq k₀‖⁻¹ • x₀.seq k₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk₀_pos, inv_mul_cancel₀ hk₀_pos.ne']
  let y : BoundedSeq E :=
    ⟨fun n => if ‖x₀.seq n‖ = 0 then e₀ else ‖x₀.seq n‖⁻¹ • x₀.seq n,
      1, zero_le_one, fun n => by
        by_cases h : ‖x₀.seq n‖ = 0
        · simp [h, he₀]
        · have hpos : 0 < ‖x₀.seq n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
          simp only [h, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hpos, inv_mul_cancel₀ hpos.ne', le_refl]⟩
  refine ⟨y, ?_, fun n => ?_⟩
  · rw [mk_eq_iff]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hev : ∀ᶠ n in (𝒰 : Filter ℕ), |‖x₀.seq n‖ - 1| < ε := by
      have := Metric.tendsto_nhds.mp hnorm ε hε
      filter_upwards [this] with n hn
      rwa [Real.dist_eq] at hn
    filter_upwards [hpos_ev, hev] with n hn_pos hn_eps
    have hne : ‖x₀.seq n‖ ≠ 0 := by linarith
    have hpos : 0 < ‖x₀.seq n‖ := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    change ‖y.seq n - x₀.seq n‖ < ε
    have hsub : y.seq n - x₀.seq n = (‖x₀.seq n‖⁻¹ - 1) • x₀.seq n := by
      simp [y, hne, sub_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have hmul : |‖x₀.seq n‖⁻¹ - 1| * ‖x₀.seq n‖ = |‖x₀.seq n‖ - 1| := by
      rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, sub_mul, one_mul,
        inv_mul_cancel₀ hpos.ne', abs_sub_comm]
    rw [hmul]
    exact hn_eps
  · by_cases h : ‖x₀.seq n‖ = 0
    · simp [y, h, he₀]
    · have hpos : 0 < ‖x₀.seq n‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      simp only [y, h, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

end BasicReps

/-! ### Diagonal Embedding and `[RCLike 𝕜]` Scalar Structure -/

section DiagAndScalars

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝒰 : Ultrafilter ℕ}

/-- Constant bounded sequence `n ↦ e`. -/
def diagSeq (e : E) : BoundedSeq E :=
  ⟨fun _ => e, ‖e‖, norm_nonneg e, fun _ => le_rfl⟩

/-- Isometric diagonal embedding `E →ₗᵢ[ℝ] E^𝒰`. -/
noncomputable def diagEmbed (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝒰 : Ultrafilter ℕ) : E →ₗᵢ[ℝ] BanachUltrapower E 𝒰 where
  toFun e := mk (diagSeq e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' e := by
    have ht := tendsto_norm_mk (𝒰 := 𝒰) (diagSeq e)
    have hconst : (fun _ : ℕ => ‖(diagSeq e).seq 0‖) = fun _ : ℕ => ‖e‖ := rfl
    exact tendsto_nhds_unique ht tendsto_const_nhds

theorem diagEmbed_apply (e : E) :
    diagEmbed E 𝒰 e = mk (diagSeq e) := rfl

section RCLikeScalar

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]

/-- Coordinatewise `𝕜`-scalar multiplication on bounded sequences. -/
def smulBoundedSeq (c : 𝕜) (x : BoundedSeq E) : BoundedSeq E :=
  ⟨fun n => c • x.seq n, by
    obtain ⟨Cx, hCx, hx⟩ := x.bdd
    exact ⟨‖c‖ * Cx, mul_nonneg (norm_nonneg c) hCx, fun n => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hx n) (norm_nonneg c)⟩⟩

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
theorem ultraNorm_smulBoundedSeq (c : 𝕜) (x : BoundedSeq E) :
    BoundedSeq.ultraNorm 𝒰 (smulBoundedSeq c x) = ‖c‖ * BoundedSeq.ultraNorm 𝒰 x := by
  have h1 := BoundedSeq.tendsto_ultraNorm 𝒰 (smulBoundedSeq c x)
  have h2 := (BoundedSeq.tendsto_ultraNorm 𝒰 x).const_mul ‖c‖
  have heq : (fun n => ‖(smulBoundedSeq c x).seq n‖) = fun n => ‖c‖ * ‖x.seq n‖ :=
    funext fun n => norm_smul c (x.seq n)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

noncomputable instance : SMul 𝕜 (BanachUltrapower E 𝒰) :=
  ⟨fun c => Quotient.lift (fun x => mk (smulBoundedSeq c x)) fun x₁ x₂ hx => by
    apply Quotient.sound
    show BoundedSeq.ultraNorm 𝒰 (smulBoundedSeq c x₁ - smulBoundedSeq c x₂) = 0
    have hEq : smulBoundedSeq c x₁ - smulBoundedSeq c x₂ = smulBoundedSeq c (x₁ - x₂) :=
      BoundedSeq.ext (funext fun n => (smul_sub c (x₁.seq n) (x₂.seq n)).symm)
    rw [hEq, ultraNorm_smulBoundedSeq, show BoundedSeq.ultraNorm 𝒰 (x₁ - x₂) = 0 from hx,
      mul_zero]⟩

omit [IsScalarTower ℝ 𝕜 E] in
theorem mk_smul_over (c : 𝕜) (x : BoundedSeq E) :
    (mk (smulBoundedSeq c x) : BanachUltrapower E 𝒰) = c • mk x := rfl

noncomputable instance : NormedSpace 𝕜 (BanachUltrapower E 𝒰) where
  one_smul a := Quotient.inductionOn a fun x =>
    congrArg mk (BoundedSeq.ext (funext fun n => one_smul 𝕜 (x.seq n)))
  mul_smul r s a := Quotient.inductionOn a fun x =>
    congrArg mk (BoundedSeq.ext (funext fun n => mul_smul r s (x.seq n)))
  smul_zero r := congrArg mk (BoundedSeq.ext (funext fun _ => smul_zero r))
  smul_add r a b := Quotient.inductionOn₂ a b fun x y =>
    congrArg mk (BoundedSeq.ext (funext fun n => smul_add r (x.seq n) (y.seq n)))
  add_smul r s a := Quotient.inductionOn a fun x =>
    congrArg mk (BoundedSeq.ext (funext fun n => add_smul r s (x.seq n)))
  zero_smul a := Quotient.inductionOn a fun x =>
    congrArg mk (BoundedSeq.ext (funext fun n => zero_smul 𝕜 (x.seq n)))
  norm_smul_le r a := Quotient.inductionOn a fun x => by
    change BoundedSeq.ultraNorm 𝒰 (smulBoundedSeq r x) ≤ ‖r‖ * BoundedSeq.ultraNorm 𝒰 x
    rw [ultraNorm_smulBoundedSeq]

instance : IsScalarTower ℝ 𝕜 (BanachUltrapower E 𝒰) where
  smul_assoc r c a := Quotient.inductionOn a fun x =>
    congrArg mk (BoundedSeq.ext (funext fun n => smul_assoc r c (x.seq n)))

/-- `𝕜`-linear isometric diagonal embedding `E →ₗᵢ[𝕜] E^𝒰`. -/
noncomputable def diagEmbedOver (𝕜 : Type*) [RCLike 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (𝒰 : Ultrafilter ℕ) : E →ₗᵢ[𝕜] BanachUltrapower E 𝒰 where
  toFun e := mk (diagSeq e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' e := (diagEmbed E 𝒰).norm_map' e

end RCLikeScalar

end DiagAndScalars

/-! ### Completeness of `BanachUltrapower E 𝒰` -/

section Completeness

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Completeness of `BanachUltrapower E 𝒰` for every Banach space `E` and every ultrafilter `𝒰`. -/
noncomputable instance instCompleteSpace [CompleteSpace E] (𝒰 : Ultrafilter ℕ) :
    CompleteSpace (BanachUltrapower E 𝒰) := by
  by_cases hprin : ∃ k : ℕ, (𝒰 : Filter ℕ) = pure k
  · obtain ⟨k, hk⟩ := hprin
    have hev : ∀ x : BoundedSeq E, BoundedSeq.ultraNorm 𝒰 x = ‖x.seq k‖ := fun x => by
      have ht : Tendsto (fun n => ‖x.seq n‖) (pure k) (nhds (BoundedSeq.ultraNorm 𝒰 x)) := by
        simpa [hk] using BoundedSeq.tendsto_ultraNorm 𝒰 x
      exact tendsto_nhds_unique ht (tendsto_pure_nhds (fun n => ‖x.seq n‖) k)
    let evalK : BanachUltrapower E 𝒰 ≃ₗᵢ[ℝ] E :=
      { toFun := Quotient.lift (fun x => x.seq k) fun x₁ x₂ hx => by
          have h0 : ‖x₁.seq k - x₂.seq k‖ = 0 := by
            have h1 := hev (x₁ - x₂)
            have h2 : BoundedSeq.ultraNorm 𝒰 (x₁ - x₂) = 0 := hx
            change BoundedSeq.ultraNorm 𝒰 (x₁ - x₂) = ‖x₁.seq k - x₂.seq k‖ at h1
            linarith
          exact sub_eq_zero.mp (norm_eq_zero.mp h0)
        invFun := fun e => mk (diagSeq e)
        left_inv := fun a => Quotient.inductionOn a fun x => by
          apply Quotient.sound
          show BoundedSeq.ultraNorm 𝒰 (diagSeq (x.seq k) - x) = 0
          rw [hev]
          change ‖x.seq k - x.seq k‖ = 0
          simp
        right_inv := fun _ => rfl
        map_add' := fun a b => Quotient.inductionOn₂ a b fun _ _ => rfl
        map_smul' := fun c a => Quotient.inductionOn a fun _ => rfl
        norm_map' := fun a => Quotient.inductionOn a fun x => (hev x).symm }
    exact UniformSpace.complete_of_cauchySeq_tendsto fun u hu => by
      have hv : CauchySeq (fun n => evalK (u n)) :=
        evalK.toContinuousLinearEquiv.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
      obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hv
      refine ⟨evalK.symm e, ?_⟩
      simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
        (evalK.symm.continuous.tendsto e).comp he
  · -- Nonprincipal case: `{n | N ≤ n} ∈ 𝒰` for every `N : ℕ` (by induction on `N`).
    have htail : ∀ N : ℕ, ∀ᶠ n in (𝒰 : Filter ℕ), N ≤ n := by
      intro N
      induction N with
      | zero => exact Eventually.of_forall fun n => Nat.zero_le n
      | succ N ih =>
        have hunion : {n : ℕ | N ≤ n} = {N} ∪ {n : ℕ | N + 1 ≤ n} := by
          ext n; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega
        have hmem : {N} ∪ {n : ℕ | N + 1 ≤ n} ∈ (𝒰 : Filter ℕ) := by
          rw [← hunion]; exact ih
        rcases (Ultrafilter.union_mem_iff (f := 𝒰)).mp hmem with hsing | hnext
        · exfalso
          have hle : (𝒰 : Filter ℕ) ≤ pure N := by
            rw [Filter.le_pure_iff]; exact hsing
          exact hprin ⟨N, Ultrafilter.unique (g := 𝒰) (f := pure N) hle⟩
        · exact hnext
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    -- Extract a rapidly Cauchy subsequence `b k = u (φ k)` with `‖b (k+1) - b k‖ < (1/2)^(k+1)`.
    have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → ‖u m - u n‖ < (1 / 2 : ℝ) ^ (k + 2) := by
      intro k
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ (k + 2)) (by positivity)
      exact ⟨N, fun m n hm hn => by simpa [dist_eq_norm] using hN m hm n hn⟩
    choose N hN using hstep
    let φ : ℕ → ℕ := Nat.rec (N 0) (fun k prev => max (prev + 1) (N (k + 1)))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hφ_ge : ∀ k, N k ≤ φ k := fun k => by
      cases k with
      | zero => exact le_refl _
      | succ k => exact le_max_right _ _
    have hdiff : ∀ k : ℕ, ‖u (φ (k + 1)) - u (φ k)‖ < (1 / 2 : ℝ) ^ (k + 2) := fun k =>
      hN k (φ (k + 1)) (φ k) ((hφ_ge k).trans (hφ_mono.monotone (Nat.le_succ k))) (hφ_ge k)
    have hrep : ∀ k : ℕ, ∃ x : BoundedSeq E, (mk x : BanachUltrapower E 𝒰) = u (φ k) := fun k =>
      Quotient.exists_rep (u (φ k))
    choose x hx using hrep
    -- Define the nested sets `A k ∈ 𝒰`
    let A : ℕ → Set ℕ := fun k =>
      {n : ℕ | k ≤ n ∧ ∀ j < k, ‖(x (j + 1)).seq n - (x j).seq n‖ < (1 / 2 : ℝ) ^ (j + 2)}
    have hA_mem : ∀ k : ℕ, A k ∈ (𝒰 : Filter ℕ) := by
      intro k
      induction k with
      | zero =>
        exact Filter.mem_of_superset Filter.univ_mem fun n _ => ⟨Nat.zero_le n, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      | succ k ih =>
        have h1 : {n : ℕ | k + 1 ≤ n} ∈ (𝒰 : Filter ℕ) := htail (k + 1)
        have h2 : {n : ℕ | ‖(x (k + 1)).seq n - (x k).seq n‖ < (1 / 2 : ℝ) ^ (k + 2)} ∈ (𝒰 : Filter ℕ) := by
          have ht := tendsto_norm_mk (𝒰 := 𝒰) (x (k + 1) - x k)
          have hlt : ‖(mk (x (k + 1) - x k) : BanachUltrapower E 𝒰)‖ < (1 / 2 : ℝ) ^ (k + 2) := by
            rw [mk_sub, hx, hx]; exact hdiff k
          exact ht.eventually (Iio_mem_nhds hlt)
        exact Filter.mem_of_superset (Filter.inter_mem ih (Filter.inter_mem h1 h2)) fun n ⟨⟨_, hprev⟩, hge, hcur⟩ =>
          ⟨hge, fun j hj => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact hprev j hlt
            · exact hcur⟩
    -- For each `n`, pick the largest `k ≤ n` with `n ∈ A k` (always exists since `n ∈ A 0`).
    classical
    let S : ℕ → Finset ℕ := fun n => (Finset.range (n + 1)).filter (fun k => n ∈ A k)
    have hS_ne : ∀ n, (S n).Nonempty := fun n =>
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), Nat.zero_le n,
        fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩
    let m : ℕ → ℕ := fun n => (S n).max' (hS_ne n)
    have hm_mem : ∀ n, n ∈ A (m n) := fun n =>
      (Finset.mem_filter.mp (Finset.max'_mem (S n) (hS_ne n))).2
    have hm_ge : ∀ k n, n ∈ A k → k ≤ m n := fun k n hn => by
      have hk_in : k ∈ S n := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn.1), hn⟩
      exact Finset.le_max' (S n) k hk_in
    -- Telescoping bound: if `k ≤ m n`, then `‖(x (m n)).seq n - (x k).seq n‖ ≤ (1 / 2)^(k + 1)`.
    have htele : ∀ k n, k ≤ m n → ‖(x (m n)).seq n - (x k).seq n‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      intro k n hkm
      have hsum_gen : ∀ r : ℕ, k ≤ r →
          (x r).seq n - (x k).seq n =
            ∑ j ∈ Finset.Ico k r, ((x (j + 1)).seq n - (x j).seq n) := by
        intro r hkr
        induction r with
        | zero =>
          have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkr
          subst hk0; simp
        | succ r' ih =>
          rcases eq_or_lt_of_le hkr with rfl | hlt
          · simp
          · have hkr' : k ≤ r' := Nat.lt_succ_iff.mp hlt
            rw [Finset.sum_Ico_succ_top hkr', ← ih hkr']
            abel
      have hsum_eq := hsum_gen (m n) hkm
      rw [hsum_eq]
      calc ‖∑ j ∈ Finset.Ico k (m n), ((x (j + 1)).seq n - (x j).seq n)‖
          ≤ ∑ j ∈ Finset.Ico k (m n), ‖(x (j + 1)).seq n - (x j).seq n‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico k (m n), (1 / 2 : ℝ) ^ (j + 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            exact le_of_lt ((hm_mem n).2 j (Finset.mem_Ico.mp hj).2)
        _ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
            have hgeo : ∀ a b : ℕ, a ≤ b →
                ∑ j ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ (a + 1) := by
              intro a b hab
              have hval : ∑ j ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ (j + 2) =
                  (1 / 2 : ℝ) ^ (a + 1) - (1 / 2 : ℝ) ^ (b + 1) := by
                induction b with
                | zero =>
                  have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
                  subst ha0; simp
                | succ b' ih =>
                  rcases eq_or_lt_of_le hab with rfl | hlt
                  · simp
                  · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt),
                      ih (Nat.lt_succ_iff.mp hlt)]
                    ring
              rw [hval]
              linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (b + 1)]
            exact hgeo k (m n) hkm
    obtain ⟨C₀, hC₀, hx₀_bdd⟩ := (x 0).bdd
    let y : BoundedSeq E :=
      ⟨fun n => (x (m n)).seq n, C₀ + 1, by linarith, fun n => by
        have h1 := htele 0 n (Nat.zero_le _)
        have h2 : ‖(x (m n)).seq n‖ ≤ ‖(x (m n)).seq n - (x 0).seq n‖ + ‖(x 0).seq n‖ := by
          have := norm_add_le ((x (m n)).seq n - (x 0).seq n) ((x 0).seq n)
          simpa using this
        linarith [hx₀_bdd n]⟩
    refine ⟨mk y, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < ε / 2 := by
      have ht : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      exact (ht.eventually (Iio_mem_nhds (half_pos hε))).exists
    refine ⟨φ k, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖u n - u (φ k)‖ < (1 / 2 : ℝ) ^ (k + 2) :=
      hN k n (φ k) ((hφ_ge k).trans hn) (hφ_ge k)
    have h2 : ‖(mk y : BanachUltrapower E 𝒰) - u (φ k)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      rw [← hx k, ← mk_sub]
      refine norm_mk_le_of_eventually ?_
      filter_upwards [hA_mem k] with j hj
      exact htele k j (hm_ge k j hj)
    calc ‖u n - mk y‖ = ‖(u n - u (φ k)) - (mk y - u (φ k))‖ := by congr 1; abel
      _ ≤ ‖u n - u (φ k)‖ + ‖mk y - u (φ k)‖ := norm_sub_le _ _
      _ < (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 1) := by linarith
      _ < ε := by
        have hpow : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
        linarith

end Completeness

/-! ### Ultrapowers of Operators and Linear Isometries -/

section UltraOperators

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝒰 : Ultrafilter ℕ}

/-- Ultrapower of a uniformly bounded sequence of bounded linear operators. -/
noncomputable def ultraCLM (T : ℕ → E →L[ℝ] E) (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) :
    BanachUltrapower E 𝒰 →L[ℝ] BanachUltrapower E 𝒰 :=
  let C := Classical.choose hT
  have hC : 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C := Classical.choose_spec hT
  let applySeq : BoundedSeq E → BoundedSeq E := fun x =>
    ⟨fun n => T n (x.seq n), by
      obtain ⟨Cx, hCx, hx⟩ := x.bdd
      exact ⟨C * Cx, mul_nonneg hC.1 hCx, fun n =>
        ((T n).le_opNorm (x.seq n)).trans (mul_le_mul (hC.2 n) (hx n) (norm_nonneg _) hC.1)⟩⟩
  let L : BanachUltrapower E 𝒰 →ₗ[ℝ] BanachUltrapower E 𝒰 :=
    { toFun := @Quotient.lift (BoundedSeq E) (BanachUltrapower E 𝒰) (BoundedSeq.ultraSetoid E 𝒰)
        (fun x => mk (applySeq x)) fun x₁ x₂ hx => by
          apply Quotient.sound
          show BoundedSeq.ultraNorm 𝒰 (applySeq x₁ - applySeq x₂) = 0
          have hsub : applySeq x₁ - applySeq x₂ = applySeq (x₁ - x₂) :=
            BoundedSeq.ext (funext fun n => (map_sub (T n) (x₁.seq n) (x₂.seq n)).symm)
          rw [hsub]
          apply le_antisymm _ (BoundedSeq.ultraNorm_nonneg 𝒰 _)
          have hle : BoundedSeq.ultraNorm 𝒰 (applySeq (x₁ - x₂)) ≤
              C * BoundedSeq.ultraNorm 𝒰 (x₁ - x₂) :=
            le_of_tendsto_of_tendsto (BoundedSeq.tendsto_ultraNorm 𝒰 (applySeq (x₁ - x₂)))
              ((BoundedSeq.tendsto_ultraNorm 𝒰 (x₁ - x₂)).const_mul C)
              (Eventually.of_forall fun n =>
                ((T n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC.2 n) (norm_nonneg _)))
          rwa [show BoundedSeq.ultraNorm 𝒰 (x₁ - x₂) = 0 from hx, mul_zero] at hle
      map_add' := fun a b => Quotient.inductionOn₂ a b fun x y =>
        congrArg mk (BoundedSeq.ext (funext fun n => map_add (T n) (x.seq n) (y.seq n)))
      map_smul' := fun r a => Quotient.inductionOn a fun x =>
        congrArg mk (BoundedSeq.ext (funext fun n => map_smul (T n) r (x.seq n))) }
  L.mkContinuous C fun a => Quotient.inductionOn a fun x => by
    change BoundedSeq.ultraNorm 𝒰 (applySeq x) ≤ C * BoundedSeq.ultraNorm 𝒰 x
    exact le_of_tendsto_of_tendsto (BoundedSeq.tendsto_ultraNorm 𝒰 (applySeq x))
      ((BoundedSeq.tendsto_ultraNorm 𝒰 x).const_mul C)
      (Eventually.of_forall fun n =>
        ((T n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC.2 n) (norm_nonneg _)))

theorem ultraCLM_mk (T : ℕ → E →L[ℝ] E) (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C)
    (x : BoundedSeq E) :
    ultraCLM (𝒰 := 𝒰) T hT (mk x) = mk ⟨fun n => T n (x.seq n), by
      obtain ⟨C, hC, hTb⟩ := hT
      obtain ⟨Cx, hCx, hx⟩ := x.bdd
      exact ⟨C * Cx, mul_nonneg hC hCx, fun n =>
        ((T n).le_opNorm _).trans (mul_le_mul (hTb n) (hx n) (norm_nonneg _) hC)⟩⟩ := rfl

theorem norm_ultraCLM_le_of_eventually (T : ℕ → E →L[ℝ] E)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) {M : ℝ} (hM : 0 ≤ M)
    (hev : ∀ᶠ n in (𝒰 : Filter ℕ), ‖T n‖ ≤ M) :
    ‖ultraCLM (𝒰 := 𝒰) T hT‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun a => ?_
  obtain ⟨x, rfl⟩ : ∃ x : BoundedSeq E, mk x = a := Quotient.exists_rep a
  rw [ultraCLM_mk]
  exact le_of_tendsto_of_tendsto (tendsto_norm_mk (𝒰 := 𝒰) _)
    ((tendsto_norm_mk (𝒰 := 𝒰) x).const_mul M)
    (by
      filter_upwards [hev] with n hn
      exact ((T n).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))

theorem ultraCLM_id :
    ultraCLM (𝒰 := 𝒰) (fun _ => ContinuousLinearMap.id ℝ E) ⟨1, zero_le_one, fun _ =>
      ContinuousLinearMap.norm_id_le⟩ = ContinuousLinearMap.id ℝ (BanachUltrapower E 𝒰) := by
  ext a; refine Quotient.inductionOn a fun x => rfl

theorem ultraCLM_add (S T : ℕ → E →L[ℝ] E)
    (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖S n‖ ≤ C) (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) :
    ultraCLM (𝒰 := 𝒰) (fun n => S n + T n) (by
      obtain ⟨Cs, hCs, hs⟩ := hS; obtain ⟨Ct, hCt, ht⟩ := hT
      exact ⟨Cs + Ct, add_nonneg hCs hCt, fun n => (norm_add_le _ _).trans (add_le_add (hs n) (ht n))⟩) =
      ultraCLM (𝒰 := 𝒰) S hS + ultraCLM (𝒰 := 𝒰) T hT := by
  ext a; refine Quotient.inductionOn a fun x => rfl

theorem ultraCLM_sub (S T : ℕ → E →L[ℝ] E)
    (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖S n‖ ≤ C) (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) :
    ultraCLM (𝒰 := 𝒰) (fun n => S n - T n) (by
      obtain ⟨Cs, hCs, hs⟩ := hS; obtain ⟨Ct, hCt, ht⟩ := hT
      exact ⟨Cs + Ct, add_nonneg hCs hCt, fun n => (norm_sub_le _ _).trans (add_le_add (hs n) (ht n))⟩) =
      ultraCLM (𝒰 := 𝒰) S hS - ultraCLM (𝒰 := 𝒰) T hT := by
  ext a; refine Quotient.inductionOn a fun x => rfl

theorem ultraCLM_smul (c : ℝ) (T : ℕ → E →L[ℝ] E)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) :
    ultraCLM (𝒰 := 𝒰) (fun n => c • T n) (by
      obtain ⟨Ct, hCt, ht⟩ := hT
      exact ⟨|c| * Ct, mul_nonneg (abs_nonneg c) hCt, fun n => by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (ht n) (abs_nonneg c)⟩) =
      c • ultraCLM (𝒰 := 𝒰) T hT := by
  ext a; refine Quotient.inductionOn a fun x => rfl

theorem ultraCLM_mul (S T : ℕ → E →L[ℝ] E)
    (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖S n‖ ≤ C) (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) :
    ultraCLM (𝒰 := 𝒰) (fun n => S n * T n) (by
      obtain ⟨Cs, hCs, hs⟩ := hS; obtain ⟨Ct, hCt, ht⟩ := hT
      exact ⟨Cs * Ct, mul_nonneg hCs hCt, fun n =>
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hs n) (ht n) (norm_nonneg _) hCs)⟩) =
      ultraCLM (𝒰 := 𝒰) S hS * ultraCLM (𝒰 := 𝒰) T hT := by
  ext a; refine Quotient.inductionOn a fun x => rfl

theorem norm_clm_pow_le {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (T : A →L[ℝ] A) {C : ℝ} (hC : 0 ≤ C) (hT : ‖T‖ ≤ C) (k : ℕ) : ‖T ^ k‖ ≤ C ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ih hT (norm_nonneg T) (pow_nonneg hC k))

theorem exp_eq_tsum_inv_fact {𝕂 𝔸 : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) :
    NormedSpace.exp x = ∑' k : ℕ, ((k.factorial : 𝕂)⁻¹ • x ^ k) :=
  (by simpa [NormedSpace.expSeries_apply_eq] using
    NormedSpace.expSeries_hasSum_exp (𝕂 := 𝕂) x :
    HasSum (fun k : ℕ => ((k.factorial : 𝕂)⁻¹ • x ^ k)) (NormedSpace.exp x)).tsum_eq.symm

theorem real_exp_eq_tsum_div (C : ℝ) :
    Real.exp C = ∑' k : ℕ, C ^ k / (k.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp C).tsum_eq.symm

theorem norm_exp_clm_le {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (T : A →L[ℝ] A) {C : ℝ} (hC : 0 ≤ C) (hT : ‖T‖ ≤ C) :
    ‖NormedSpace.exp T‖ ≤ Real.exp C := by
  rw [exp_eq_tsum_inv_fact (𝕂 := ℝ) T, real_exp_eq_tsum_div C]
  have hsumm_norm : Summable (fun k : ℕ => ‖(k.factorial : ℝ)⁻¹ • T ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_clm_pow_le T hC hT k) (by positivity))
      (Real.summable_pow_div_factorial C)
  refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
  refine Summable.tsum_le_tsum (fun k => ?_) hsumm_norm (Real.summable_pow_div_factorial C)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_clm_pow_le T hC hT k) (by positivity)

theorem ultraCLM_pow (T : ℕ → E →L[ℝ] E) (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) (k : ℕ) :
    (ultraCLM (𝒰 := 𝒰) T hT) ^ k =
      ultraCLM (𝒰 := 𝒰) (fun n => (T n) ^ k) (by
        obtain ⟨C, hC, ht⟩ := hT
        exact ⟨C ^ k, pow_nonneg hC k, fun n => norm_clm_pow_le (T n) hC (ht n) k⟩) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ultraCLM_id.symm
  | succ k ih =>
    rw [pow_succ, ih, ← ultraCLM_mul]
    ext a
    obtain ⟨x, rfl⟩ : ∃ x : BoundedSeq E, mk x = a := Quotient.exists_rep a
    simp only [pow_succ]

/-- `NormedSpace.exp` commutes with `ultraCLM` (via uniform convergence of the exponential series). -/
theorem exp_ultraCLM [CompleteSpace E] (T : ℕ → E →L[ℝ] E)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) :
    NormedSpace.exp (ultraCLM (𝒰 := 𝒰) T hT) =
      ultraCLM (𝒰 := 𝒰) (fun n => NormedSpace.exp (T n)) (by
        obtain ⟨C, hC, ht⟩ := hT
        exact ⟨Real.exp C, (Real.exp_pos C).le, fun n => norm_exp_clm_le (T n) hC (ht n)⟩) := by
  obtain ⟨C, hC, ht⟩ := hT
  have hnorm_U : ‖ultraCLM (𝒰 := 𝒰) T ⟨C, hC, ht⟩‖ ≤ C :=
    norm_ultraCLM_le_of_eventually T ⟨C, hC, ht⟩ hC (Eventually.of_forall ht)
  ext a
  obtain ⟨x, rfl⟩ : ∃ x : BoundedSeq E, mk x = a := Quotient.exists_rep a
  have hdiff : ∀ N : ℕ,
      ‖NormedSpace.exp (ultraCLM (𝒰 := 𝒰) T ⟨C, hC, ht⟩) (mk x) -
        ultraCLM (𝒰 := 𝒰) (fun n => NormedSpace.exp (T n))
          ⟨Real.exp C, (Real.exp_pos C).le, fun n => norm_exp_clm_le (T n) hC (ht n)⟩ (mk x)‖ ≤
      2 * (∑' k : ℕ, (C ^ (k + N) / ((k + N).factorial : ℝ))) * ‖(mk x : BanachUltrapower E 𝒰)‖ := by
    intro N
    let U := ultraCLM (𝒰 := 𝒰) T ⟨C, hC, ht⟩
    let partialU : BanachUltrapower E 𝒰 →L[ℝ] BanachUltrapower E 𝒰 :=
      ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ • U ^ k)
    let partialT : ℕ → E →L[ℝ] E := fun n =>
      ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ • (T n) ^ k)
    have hpt_eq : partialU (mk x) =
        mk ⟨fun n => partialT n (x.seq n), by
          obtain ⟨Cx, hCx, hxb⟩ := x.bdd
          exact ⟨Real.exp C * Cx, mul_nonneg (Real.exp_pos C).le hCx, fun n => by
            calc ‖partialT n (x.seq n)‖ ≤ ‖partialT n‖ * ‖x.seq n‖ := (partialT n).le_opNorm _
              _ ≤ Real.exp C * Cx := by
                refine mul_le_mul ?_ (hxb n) (norm_nonneg _) (Real.exp_pos C).le
                calc ‖partialT n‖ ≤ ∑ k ∈ Finset.range N, ‖((k.factorial : ℝ)⁻¹ • (T n) ^ k)‖ :=
                      norm_sum_le _ _
                  _ ≤ ∑ k ∈ Finset.range N, C ^ k / (k.factorial : ℝ) := by
                      refine Finset.sum_le_sum fun k _ => ?_
                      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
                      exact mul_le_mul_of_nonneg_left (norm_clm_pow_le (T n) hC (ht n) k) (by positivity)
                  _ ≤ Real.exp C := by
                      rw [real_exp_eq_tsum_div C]
                      exact (Real.summable_pow_div_factorial C).sum_le_tsum (Finset.range N)
                        (fun k _ => by positivity)⟩⟩ := by
      have h_ind : ∀ M : ℕ, (∑ k ∈ Finset.range M, ((k.factorial : ℝ)⁻¹ • U ^ k)) (mk x) =
          mk ⟨fun n => (∑ k ∈ Finset.range M, ((k.factorial : ℝ)⁻¹ • (T n) ^ k)) (x.seq n), by
            obtain ⟨Cx, hCx, hxb⟩ := x.bdd
            exact ⟨(∑ k ∈ Finset.range M, C ^ k / (k.factorial : ℝ)) * Cx,
              mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hCx, fun n => by
                refine ((∑ k ∈ Finset.range M, ((k.factorial : ℝ)⁻¹ • (T n) ^ k)).le_opNorm _).trans ?_
                refine mul_le_mul ?_ (hxb n) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
                exact mul_le_mul_of_nonneg_left (norm_clm_pow_le (T n) hC (ht n) k) (by positivity)⟩⟩ := by
        intro M
        induction M with
        | zero => rfl
        | succ M ih =>
          rw [Finset.sum_range_succ, add_apply, ih, smul_apply, ultraCLM_pow T ⟨C, hC, ht⟩ M,
            ultraCLM_mk, ← mk_smul, ← mk_add]
          congr 1
          ext n
          change (∑ k ∈ Finset.range M, ((k.factorial : ℝ)⁻¹ • (T n) ^ k)) (x.seq n) +
              (M.factorial : ℝ)⁻¹ • (((T n) ^ M) (x.seq n)) = _
          simp [Finset.sum_range_succ]
      exact h_ind N
    have htail_bound : ∀ {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
        (S : A →L[ℝ] A), ‖S‖ ≤ C →
        ‖NormedSpace.exp S - ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ • S ^ k)‖ ≤
          ∑' k : ℕ, C ^ (k + N) / ((k + N).factorial : ℝ) := by
      intro A _ _ _ S hSC
      rw [exp_eq_tsum_inv_fact (𝕂 := ℝ) S]
      have hsumm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • S ^ k) := by
        refine Summable.of_norm_bounded (g := fun k : ℕ => C ^ k / (k.factorial : ℝ))
          (Real.summable_pow_div_factorial C) fun k => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (norm_clm_pow_le S hC hSC k) (by positivity)
      have hsub_eq : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • S ^ k) -
          ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • S ^ k =
          ∑' k : ℕ, ((k + N).factorial : ℝ)⁻¹ • S ^ (k + N) := by
        have hsplit := hsumm.sum_add_tsum_nat_add N
        exact (eq_sub_of_add_eq' hsplit).symm
      rw [hsub_eq]
      have hsumm_norm : Summable (fun k : ℕ => ‖(k.factorial : ℝ)⁻¹ • S ^ k‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (norm_clm_pow_le S hC hSC k) (by positivity))
          (Real.summable_pow_div_factorial C)
      have hsumm_shift : Summable (fun k : ℕ => C ^ (k + N) / ((k + N).factorial : ℝ)) :=
        (Real.summable_pow_div_factorial C).comp_injective (add_left_injective N)
      refine norm_tsum_le_tsum_norm (hsumm_norm.comp_injective (add_left_injective N)) |>.trans ?_
      refine Summable.tsum_le_tsum (fun k => ?_) (hsumm_norm.comp_injective (add_left_injective N)) hsumm_shift
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_clm_pow_le S hC hSC (k + N)) (by positivity)
    have h1 : ‖NormedSpace.exp U (mk x) - partialU (mk x)‖ ≤
        (∑' k : ℕ, C ^ (k + N) / ((k + N).factorial : ℝ)) * ‖(mk x : BanachUltrapower E 𝒰)‖ := by
      rw [← sub_apply]
      exact ((NormedSpace.exp U - partialU).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (htail_bound U hnorm_U) (norm_nonneg _))
    have h2 : ‖partialU (mk x) - ultraCLM (𝒰 := 𝒰) (fun n => NormedSpace.exp (T n))
        ⟨Real.exp C, (Real.exp_pos C).le, fun n => norm_exp_clm_le (T n) hC (ht n)⟩ (mk x)‖ ≤
        (∑' k : ℕ, C ^ (k + N) / ((k + N).factorial : ℝ)) * ‖(mk x : BanachUltrapower E 𝒰)‖ := by
      rw [hpt_eq, ultraCLM_mk, ← mk_sub]
      refine le_of_tendsto_of_tendsto (tendsto_norm_mk (𝒰 := 𝒰) _)
        ((tendsto_norm_mk (𝒰 := 𝒰) x).const_mul _) (Eventually.of_forall fun n => ?_)
      change ‖partialT n (x.seq n) - NormedSpace.exp (T n) (x.seq n)‖ ≤ _
      rw [norm_sub_rev, ← sub_apply]
      exact ((NormedSpace.exp (T n) - partialT n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (htail_bound (T n) (ht n)) (norm_nonneg _))
    calc ‖NormedSpace.exp U (mk x) - ultraCLM (𝒰 := 𝒰) (fun n => NormedSpace.exp (T n)) _ (mk x)‖
        = ‖(NormedSpace.exp U (mk x) - partialU (mk x)) +
            (partialU (mk x) - ultraCLM (𝒰 := 𝒰) (fun n => NormedSpace.exp (T n)) _ (mk x))‖ := by
            congr 1; abel
      _ ≤ ‖NormedSpace.exp U (mk x) - partialU (mk x)‖ +
          ‖partialU (mk x) - ultraCLM (𝒰 := 𝒰) (fun n => NormedSpace.exp (T n)) _ (mk x)‖ :=
            norm_add_le _ _
      _ ≤ _ := by linarith
  have htail_zero : Tendsto (fun N : ℕ =>
      2 * (∑' k : ℕ, C ^ (k + N) / ((k + N).factorial : ℝ)) * ‖(mk x : BanachUltrapower E 𝒰)‖)
      atTop (nhds 0) := by
    have hsum_t : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, C ^ k / (k.factorial : ℝ))
        atTop (nhds (∑' k : ℕ, C ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial C).hasSum.tendsto_sum_nat
    have h0 : Tendsto (fun N : ℕ => ∑' k : ℕ, C ^ (k + N) / ((k + N).factorial : ℝ))
        atTop (nhds 0) := by
      have heq : (fun N : ℕ => ∑' k : ℕ, C ^ (k + N) / ((k + N).factorial : ℝ)) =
          fun N => (∑' k : ℕ, C ^ k / (k.factorial : ℝ)) -
            ∑ k ∈ Finset.range N, C ^ k / (k.factorial : ℝ) := by
        ext N
        exact eq_sub_of_add_eq' ((Real.summable_pow_div_factorial C).sum_add_tsum_nat_add N)
      rw [heq]
      simpa using (tendsto_const_nhds (x := ∑' k : ℕ, C ^ k / (k.factorial : ℝ))).sub hsum_t
    simpa using ((h0.const_mul 2).mul_const ‖(mk x : BanachUltrapower E 𝒰)‖)
  have hzero : ‖NormedSpace.exp (ultraCLM (𝒰 := 𝒰) T ⟨C, hC, ht⟩) (mk x) -
      ultraCLM (𝒰 := 𝒰) (fun n => NormedSpace.exp (T n)) _ (mk x)‖ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htail_zero (Eventually.of_forall hdiff))
      (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Ultrapower of a sequence of `𝕜`-linear isometry equivalences. -/
noncomputable def ultraIsoOver {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (T : ℕ → E ≃ₗᵢ[𝕜] E) : BanachUltrapower E 𝒰 ≃ₗᵢ[𝕜] BanachUltrapower E 𝒰 :=
  let fwd : BoundedSeq E → BoundedSeq E := fun x =>
    ⟨fun n => T n (x.seq n), by
      obtain ⟨Cx, hCx, hx⟩ := x.bdd
      exact ⟨Cx, hCx, fun n => by rw [(T n).norm_map]; exact hx n⟩⟩
  let bwd : BoundedSeq E → BoundedSeq E := fun x =>
    ⟨fun n => (T n).symm (x.seq n), by
      obtain ⟨Cx, hCx, hx⟩ := x.bdd
      exact ⟨Cx, hCx, fun n => by rw [(T n).symm.norm_map]; exact hx n⟩⟩
  { toFun := @Quotient.lift (BoundedSeq E) (BanachUltrapower E 𝒰) (BoundedSeq.ultraSetoid E 𝒰)
      (fun x => mk (fwd x)) fun x₁ x₂ hx => by
        apply Quotient.sound
        show BoundedSeq.ultraNorm 𝒰 (fwd x₁ - fwd x₂) = 0
        have hnorm_eq : (fun n => ‖(fwd x₁ - fwd x₂).seq n‖) = fun n => ‖(x₁ - x₂).seq n‖ :=
          funext fun n => by
            change ‖T n (x₁.seq n) - T n (x₂.seq n)‖ = ‖x₁.seq n - x₂.seq n‖
            rw [← map_sub, (T n).norm_map]
        have h1 := BoundedSeq.tendsto_ultraNorm 𝒰 (fwd x₁ - fwd x₂)
        rw [hnorm_eq] at h1
        have h2 := BoundedSeq.tendsto_ultraNorm 𝒰 (x₁ - x₂)
        rw [show BoundedSeq.ultraNorm 𝒰 (x₁ - x₂) = 0 from hx] at h2
        exact tendsto_nhds_unique h1 h2
    invFun := @Quotient.lift (BoundedSeq E) (BanachUltrapower E 𝒰) (BoundedSeq.ultraSetoid E 𝒰)
      (fun x => mk (bwd x)) fun x₁ x₂ hx => by
        apply Quotient.sound
        show BoundedSeq.ultraNorm 𝒰 (bwd x₁ - bwd x₂) = 0
        have hnorm_eq : (fun n => ‖(bwd x₁ - bwd x₂).seq n‖) = fun n => ‖(x₁ - x₂).seq n‖ :=
          funext fun n => by
            change ‖(T n).symm (x₁.seq n) - (T n).symm (x₂.seq n)‖ = ‖x₁.seq n - x₂.seq n‖
            rw [← map_sub, (T n).symm.norm_map]
        have h1 := BoundedSeq.tendsto_ultraNorm 𝒰 (bwd x₁ - bwd x₂)
        rw [hnorm_eq] at h1
        have h2 := BoundedSeq.tendsto_ultraNorm 𝒰 (x₁ - x₂)
        rw [show BoundedSeq.ultraNorm 𝒰 (x₁ - x₂) = 0 from hx] at h2
        exact tendsto_nhds_unique h1 h2
    left_inv := fun a => Quotient.inductionOn a fun x =>
      congrArg mk (BoundedSeq.ext (funext fun n => (T n).symm_apply_apply (x.seq n)))
    right_inv := fun a => Quotient.inductionOn a fun x =>
      congrArg mk (BoundedSeq.ext (funext fun n => (T n).apply_symm_apply (x.seq n)))
    map_add' := fun a b => Quotient.inductionOn₂ a b fun x y =>
      congrArg mk (BoundedSeq.ext (funext fun n => map_add (T n) (x.seq n) (y.seq n)))
    map_smul' := fun c a => Quotient.inductionOn a fun x =>
      congrArg mk (BoundedSeq.ext (funext fun n => map_smul (T n) c (x.seq n)))
    norm_map' := fun a => Quotient.inductionOn a fun x => by
      change BoundedSeq.ultraNorm 𝒰 (fwd x) = BoundedSeq.ultraNorm 𝒰 x
      have h1 := BoundedSeq.tendsto_ultraNorm 𝒰 (fwd x)
      have hnorm_eq : (fun n => ‖(fwd x).seq n‖) = fun n => ‖x.seq n‖ :=
        funext fun n => (T n).norm_map (x.seq n)
      rw [hnorm_eq] at h1
      exact tendsto_nhds_unique h1 (BoundedSeq.tendsto_ultraNorm 𝒰 x) }

theorem norm_ultraIsoOver_sub_id_le {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (T : ℕ → E ≃ₗᵢ[𝕜] E) {M : ℝ} (hM : 0 ≤ M)
    (hev : ∀ᶠ n in (𝒰 : Filter ℕ),
      ‖(T n : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E‖ ≤ M) :
    ‖((ultraIsoOver (𝒰 := 𝒰) T : BanachUltrapower E 𝒰 ≃ₗᵢ[𝕜] BanachUltrapower E 𝒰) :
        BanachUltrapower E 𝒰 →L[𝕜] BanachUltrapower E 𝒰) -
      ContinuousLinearMap.id 𝕜 (BanachUltrapower E 𝒰)‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun a => Quotient.inductionOn a fun x => ?_
  have h1 := tendsto_norm_mk (𝒰 := 𝒰)
    (⟨fun n => T n (x.seq n), by
      obtain ⟨Cx, hCx, hx⟩ := x.bdd
      exact ⟨Cx, hCx, fun n => by rw [(T n).norm_map]; exact hx n⟩⟩ - x)
  have h2 := (tendsto_norm_mk (𝒰 := 𝒰) x).const_mul M
  exact le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [hev] with n hn
    change ‖T n (x.seq n) - x.seq n‖ ≤ M * ‖x.seq n‖
    have hval : T n (x.seq n) - x.seq n =
        ((T n : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E) (x.seq n) := rfl
    rw [hval]
    exact (((T n : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))

/-- Ultrapower of a uniformly bounded sequence of `𝕜`-linear bounded operators. -/
noncomputable def ultraCLMOver {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (T : ℕ → E →L[𝕜] E) (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) :
    BanachUltrapower E 𝒰 →L[𝕜] BanachUltrapower E 𝒰 :=
  let C := Classical.choose hT
  have hC : 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C := Classical.choose_spec hT
  let Tℝ : ℕ → E →L[ℝ] E := fun n => (T n).restrictScalars ℝ
  have hTℝ : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Tℝ n‖ ≤ C :=
    ⟨C, hC.1, fun n => by
      refine ContinuousLinearMap.opNorm_le_bound _ hC.1 fun e => ?_
      exact ((T n).le_opNorm e).trans (mul_le_mul_of_nonneg_right (hC.2 n) (norm_nonneg e))⟩
  let U := ultraCLM (𝒰 := 𝒰) Tℝ hTℝ
  let L : BanachUltrapower E 𝒰 →ₗ[𝕜] BanachUltrapower E 𝒰 :=
    { toFun := U
      map_add' := U.map_add
      map_smul' := fun c a => Quotient.inductionOn a fun x => by
        change mk ⟨fun n => T n (c • x.seq n), _⟩ = mk (smulBoundedSeq c ⟨fun n => T n (x.seq n), _⟩)
        exact congrArg mk (BoundedSeq.ext (funext fun n => map_smul (T n) c (x.seq n))) }
  L.mkContinuous C fun a => by
    change ‖U a‖ ≤ C * ‖a‖
    exact (U.le_opNorm a).trans (mul_le_mul_of_nonneg_right
      (norm_ultraCLM_le_of_eventually Tℝ hTℝ hC.1 (Eventually.of_forall fun n => by
        refine ContinuousLinearMap.opNorm_le_bound _ hC.1 fun e => ?_
        exact ((T n).le_opNorm e).trans (mul_le_mul_of_nonneg_right (hC.2 n) (norm_nonneg e))))
      (norm_nonneg a))

/-- Constant diagonal operator `diagCLMOver 𝕜 T` acting coordinatewise on `E^𝒰`. -/
noncomputable def diagCLMOver {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (T : E →L[𝕜] E) : BanachUltrapower E 𝒰 →L[𝕜] BanachUltrapower E 𝒰 :=
  ultraCLMOver (𝒰 := 𝒰) (fun _ => T) ⟨‖T‖, norm_nonneg T, fun _ => le_rfl⟩

theorem diagCLMOver_diagEmbedOver {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (T : E →L[𝕜] E) (e : E) :
    diagCLMOver (𝒰 := 𝒰) T (diagEmbedOver 𝕜 E 𝒰 e) = diagEmbedOver 𝕜 E 𝒰 (T e) := rfl

end UltraOperators

/-! ### Preservation of Uniform Convexity, Uniform Smoothness, and Microtransitivity -/

section GeometryPreservation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝒰 : Ultrafilter ℕ}

/-- Uniform convexity passes to `BanachUltrapower E 𝒰` using the estimate at `ε / 2`
for target separation `ε`. -/
theorem uniformConvexSpace_ultrapower [UniformConvexSpace E] :
    UniformConvexSpace (BanachUltrapower E 𝒰) := by
  refine ⟨fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hE⟩ := UniformConvexSpace.uniform_convex (E := E) (half_pos hε)
  refine ⟨δ, hδ, fun a ha b hb hab => ?_⟩
  obtain ⟨x, rfl, hx⟩ := exists_unit_rep (𝒰 := 𝒰) ha
  obtain ⟨y, rfl, hy⟩ := exists_unit_rep (𝒰 := 𝒰) hb
  have hdist : ∀ᶠ n in (𝒰 : Filter ℕ), ε / 2 ≤ ‖x.seq n - y.seq n‖ := by
    have ht := tendsto_norm_mk (𝒰 := 𝒰) (x - y)
    have hlt : ε / 2 < ‖(mk (x - y) : BanachUltrapower E 𝒰)‖ := by
      rw [mk_sub]; linarith
    exact (ht.eventually (Ioi_mem_nhds hlt)).mono fun _ h => h.le
  rw [← mk_add]
  refine norm_mk_le_of_eventually ?_
  filter_upwards [hdist] with n hn
  exact hE (hx n) (hy n) hn

/-- Uniform smoothness passes to `BanachUltrapower E 𝒰` with the same modulus. -/
theorem isUniformlySmooth_ultrapower (hUS : IsUniformlySmooth E) :
    IsUniformlySmooth (BanachUltrapower E 𝒰) := by
  intro ε hε
  obtain ⟨δ, hδ, hE⟩ := hUS ε hε
  refine ⟨δ, hδ, fun t ht0 htδ a b ha hb => ?_⟩
  obtain ⟨x, rfl, hx⟩ := exists_unit_rep (𝒰 := 𝒰) ha
  obtain ⟨y, rfl, hy⟩ := exists_unit_rep (𝒰 := 𝒰) hb
  have h1 := tendsto_norm_mk (𝒰 := 𝒰) (x + t • y)
  have h2 := tendsto_norm_mk (𝒰 := 𝒰) (x - t • y)
  have hcomb : Tendsto (fun n => (‖(x + t • y).seq n‖ + ‖(x - t • y).seq n‖) / 2 - 1)
      (𝒰 : Filter ℕ) (nhds ((‖(mk x : BanachUltrapower E 𝒰) + t • mk y‖ +
        ‖(mk x : BanachUltrapower E 𝒰) - t • mk y‖) / 2 - 1)) := by
    simpa [mk_add, mk_sub, mk_smul] using ((h1.add h2).div_const 2).sub_const 1
  exact le_of_tendsto hcomb (Eventually.of_forall fun n => hE t ht0 htδ (x.seq n) (y.seq n) (hx n) (hy n))

/-- Pure-kernel proof of `arXiv:1906.09279` Lem. 2.7: microtransitivity over `𝕜 = ℝ` or `ℂ`
passes to `BanachUltrapower E 𝒰`. -/
theorem isMicrotransitiveOver_ultrapower {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] (hMT : IsMicrotransitiveOver 𝕜 E) :
    IsMicrotransitiveOver 𝕜 (BanachUltrapower E 𝒰) := by
  intro ε hε
  obtain ⟨δ, hδ, hE⟩ := hMT (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun a b ha hb hab => ?_⟩
  obtain ⟨x, rfl, hx⟩ := exists_unit_rep (𝒰 := 𝒰) ha
  obtain ⟨y, rfl, hy⟩ := exists_unit_rep (𝒰 := 𝒰) hb
  have hclose : ∀ᶠ n in (𝒰 : Filter ℕ), ‖x.seq n - y.seq n‖ < δ := by
    have ht := tendsto_norm_mk (𝒰 := 𝒰) (x - y)
    rw [mk_sub] at ht
    exact ht.eventually (Iio_mem_nhds hab)
  have hchoose : ∀ n : ℕ, ∃ T : E ≃ₗᵢ[𝕜] E,
      ‖x.seq n - y.seq n‖ < δ →
        T (x.seq n) = y.seq n ∧ ‖(T : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E‖ < ε / 2 := by
    intro n
    by_cases h : ‖x.seq n - y.seq n‖ < δ
    · obtain ⟨T, hTxy, hTn⟩ := hE (x.seq n) (y.seq n) (hx n) (hy n) h
      exact ⟨T, fun _ => ⟨hTxy, hTn⟩⟩
    · exact ⟨LinearIsometryEquiv.refl 𝕜 E, fun h' => absurd h' h⟩
  choose T hT using hchoose
  refine ⟨ultraIsoOver (𝒰 := 𝒰) T, ?_, ?_⟩
  · change mk ⟨fun n => T n (x.seq n), _⟩ = mk y
    rw [mk_eq_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hclose] with n hn
    simp [(hT n hn).1]
  · have hle : ‖((ultraIsoOver (𝒰 := 𝒰) T : BanachUltrapower E 𝒰 ≃ₗᵢ[𝕜] BanachUltrapower E 𝒰) :
          BanachUltrapower E 𝒰 →L[𝕜] BanachUltrapower E 𝒰) -
        ContinuousLinearMap.id 𝕜 (BanachUltrapower E 𝒰)‖ ≤ ε / 2 :=
      norm_ultraIsoOver_sub_id_le T (half_pos hε).le (by
        filter_upwards [hclose] with n hn
        exact (hT n hn).2.le)
    linarith

end GeometryPreservation

/-! ### Reflexive Weak-Limit Norm-1 Projection `E^𝒰 → E` -/

section ReflexiveProjection

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [UniformConvexSpace E] {𝒰 : Ultrafilter ℕ}

theorem norm_ultrapowerDualMap_le (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (𝒰 : Ultrafilter ℕ) : ‖ultrapowerDualMap E 𝒰‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  obtain ⟨f, rfl⟩ : ∃ f : BoundedSeq (StrongDual ℝ E), mk f = a := Quotient.exists_rep a
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun b => ?_
  obtain ⟨x, rfl⟩ : ∃ x : BoundedSeq E, mk x = b := Quotient.exists_rep b
  change ‖dualPairing (𝒰 := 𝒰) f x‖ ≤ BoundedSeq.ultraNorm 𝒰 f * BoundedSeq.ultraNorm 𝒰 x
  rw [Real.norm_eq_abs]
  exact abs_dualPairing_le (𝒰 := 𝒰) f x

/-- For a uniformly convex Banach space `E`, every `a ∈ E^𝒰` has a unique weak limit `P_𝒰 a ∈ E`
satisfying `φ (P_𝒰 a) = lim_𝒰 φ(x_n)` for all `φ ∈ E*`. -/
noncomputable def ultraWeakProj (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [UniformConvexSpace E] (𝒰 : Ultrafilter ℕ) :
    BanachUltrapower E 𝒰 →L[ℝ] E :=
  have hJ := inclusionInDoubleDual_surjective (Y := E)
  have hpt : ∀ a : BanachUltrapower E 𝒰, ∃ w : E, ∀ φ : StrongDual ℝ E,
      φ w = ultrapowerDualMap E 𝒰 (diagEmbed (StrongDual ℝ E) 𝒰 φ) a := by
    intro a
    let Fa : StrongDual ℝ (StrongDual ℝ E) :=
      ((ultrapowerDualMap E 𝒰).flip a).comp (diagEmbed (StrongDual ℝ E) 𝒰).toContinuousLinearMap
    obtain ⟨w, hw⟩ := hJ Fa
    refine ⟨w, fun φ => ?_⟩
    have := congrArg (fun f : StrongDual ℝ (StrongDual ℝ E) => f φ) hw
    exact this
  let P0 : BanachUltrapower E 𝒰 → E := fun a => Classical.choose (hpt a)
  have hP0 : ∀ a φ, φ (P0 a) = ultrapowerDualMap E 𝒰 (diagEmbed (StrongDual ℝ E) 𝒰 φ) a :=
    fun a => Classical.choose_spec (hpt a)
  let L : BanachUltrapower E 𝒰 →ₗ[ℝ] E :=
    { toFun := P0
      map_add' := fun a b => (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ => by
        rw [map_add, hP0, hP0, hP0, map_add]
      map_smul' := fun c a => (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ => by
        rw [map_smul, hP0, hP0, map_smul]; rfl }
  L.mkContinuous 1 fun a => by
    rw [one_mul]
    exact NormedSpace.norm_le_dual_bound ℝ (P0 a) (norm_nonneg a) fun φ => by
      rw [hP0 a φ]
      have h1 := (ultrapowerDualMap E 𝒰 (diagEmbed (StrongDual ℝ E) 𝒰 φ)).le_opNorm a
      have h2 : ‖ultrapowerDualMap E 𝒰 (diagEmbed (StrongDual ℝ E) 𝒰 φ)‖ ≤ ‖φ‖ := by
        calc ‖ultrapowerDualMap E 𝒰 (diagEmbed (StrongDual ℝ E) 𝒰 φ)‖
            ≤ ‖ultrapowerDualMap E 𝒰‖ * ‖diagEmbed (StrongDual ℝ E) 𝒰 φ‖ :=
              (ultrapowerDualMap E 𝒰).le_opNorm _
          _ ≤ 1 * ‖φ‖ := by
              rw [(diagEmbed (StrongDual ℝ E) 𝒰).norm_map]
              exact mul_le_mul_of_nonneg_right (norm_ultrapowerDualMap_le E 𝒰) (norm_nonneg φ)
          _ = ‖φ‖ := one_mul _
      calc ‖ultrapowerDualMap E 𝒰 (diagEmbed (StrongDual ℝ E) 𝒰 φ) a‖
          ≤ ‖ultrapowerDualMap E 𝒰 (diagEmbed (StrongDual ℝ E) 𝒰 φ)‖ * ‖a‖ := h1
        _ ≤ ‖φ‖ * ‖a‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg a)
        _ = ‖a‖ * ‖φ‖ := mul_comm _ _

theorem apply_ultraWeakProj (a : BanachUltrapower E 𝒰) (φ : StrongDual ℝ E) :
    φ (ultraWeakProj E 𝒰 a) = ultrapowerDualMap E 𝒰 (diagEmbed (StrongDual ℝ E) 𝒰 φ) a :=
  Classical.choose_spec (by
    have hJ := inclusionInDoubleDual_surjective (Y := E)
    let Fa : StrongDual ℝ (StrongDual ℝ E) :=
      ((ultrapowerDualMap E 𝒰).flip a).comp (diagEmbed (StrongDual ℝ E) 𝒰).toContinuousLinearMap
    obtain ⟨w, hw⟩ := hJ Fa
    exact ⟨w, fun ψ => congrArg (fun f : StrongDual ℝ (StrongDual ℝ E) => f ψ) hw⟩ :
      ∃ w : E, ∀ ψ : StrongDual ℝ E,
        ψ w = ultrapowerDualMap E 𝒰 (diagEmbed (StrongDual ℝ E) 𝒰 ψ) a) φ

theorem norm_ultraWeakProj_le : ‖ultraWeakProj E 𝒰‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  rw [one_mul]
  exact NormedSpace.norm_le_dual_bound ℝ (ultraWeakProj E 𝒰 a) (norm_nonneg a) fun φ => by
    rw [apply_ultraWeakProj]
    have h1 := (ultrapowerDualMap E 𝒰 (diagEmbed (StrongDual ℝ E) 𝒰 φ)).le_opNorm a
    have h2 : ‖ultrapowerDualMap E 𝒰 (diagEmbed (StrongDual ℝ E) 𝒰 φ)‖ ≤ ‖φ‖ := by
      calc ‖ultrapowerDualMap E 𝒰 (diagEmbed (StrongDual ℝ E) 𝒰 φ)‖
          ≤ ‖ultrapowerDualMap E 𝒰‖ * ‖diagEmbed (StrongDual ℝ E) 𝒰 φ‖ :=
            (ultrapowerDualMap E 𝒰).le_opNorm _
        _ ≤ 1 * ‖φ‖ := by
            rw [(diagEmbed (StrongDual ℝ E) 𝒰).norm_map]
            exact mul_le_mul_of_nonneg_right (norm_ultrapowerDualMap_le E 𝒰) (norm_nonneg φ)
        _ = ‖φ‖ := one_mul _
    calc ‖ultrapowerDualMap E 𝒰 (diagEmbed (StrongDual ℝ E) 𝒰 φ) a‖
        ≤ ‖ultrapowerDualMap E 𝒰 (diagEmbed (StrongDual ℝ E) 𝒰 φ)‖ * ‖a‖ := h1
      _ ≤ ‖φ‖ * ‖a‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg a)
      _ = ‖a‖ * ‖φ‖ := mul_comm _ _

theorem ultraWeakProj_diagEmbed (e : E) :
    ultraWeakProj E 𝒰 (diagEmbed E 𝒰 e) = e := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ => ?_
  rw [apply_ultraWeakProj]
  show dualPairing (𝒰 := 𝒰) (diagSeq φ) (diagSeq e) = φ e
  exact tendsto_nhds_unique (tendsto_dualPairing (𝒰 := 𝒰) (diagSeq φ) (diagSeq e))
    tendsto_const_nhds

/-- When `E` is also a `𝕜`-Banach space (`[RCLike 𝕜]`), `ultraWeakProj E 𝒰` is `𝕜`-linear. -/
theorem ultraWeakProj_smul_over {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    (c : 𝕜) (a : BanachUltrapower E 𝒰) :
    ultraWeakProj E 𝒰 (c • a) = c • ultraWeakProj E 𝒰 a := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ => ?_
  let φc : StrongDual ℝ E := φ.comp ((c • ContinuousLinearMap.id 𝕜 E).restrictScalars ℝ)
  have hφc : ∀ e : E, φc e = φ (c • e) := fun _ => rfl
  rw [← hφc, apply_ultraWeakProj, apply_ultraWeakProj]
  refine Quotient.inductionOn a fun x => ?_
  show dualPairing (𝒰 := 𝒰) (diagSeq φ) (smulBoundedSeq c x) =
    dualPairing (𝒰 := 𝒰) (diagSeq φc) x
  rfl

/-- Contractive `𝕜`-linear weak-limit projection `E^𝒰 →L[𝕜] E` for complete uniformly convex `E`. -/
noncomputable def ultraWeakProjOver (𝕜 : Type*) [RCLike 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
    [CompleteSpace E] [UniformConvexSpace E] (𝒰 : Ultrafilter ℕ) :
    BanachUltrapower E 𝒰 →L[𝕜] E :=
  let L : BanachUltrapower E 𝒰 →ₗ[𝕜] E :=
    { toFun := ultraWeakProj E 𝒰
      map_add' := (ultraWeakProj E 𝒰).map_add
      map_smul' := fun c a => ultraWeakProj_smul_over c a }
  L.mkContinuous 1 fun a => by
    rw [one_mul]
    exact ((ultraWeakProj E 𝒰).le_opNorm a).trans
      (mul_le_of_le_one_left (norm_nonneg a) norm_ultraWeakProj_le)

theorem norm_ultraWeakProjOver_le {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] :
    ‖ultraWeakProjOver 𝕜 E 𝒰‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
  rw [one_mul]
  exact ((ultraWeakProj E 𝒰).le_opNorm a).trans
    (mul_le_of_le_one_left (norm_nonneg a) norm_ultraWeakProj_le)

theorem ultraWeakProjOver_diagEmbedOver {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] (e : E) :
    ultraWeakProjOver 𝕜 E 𝒰 (diagEmbedOver 𝕜 E 𝒰 e) = e :=
  ultraWeakProj_diagEmbed e

end ReflexiveProjection

end MicrotransitiveBanachSpacesAreHilbert.Problem15.BanachUltrapower

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic

/-!
# Auxiliary Object Sanity Suite for Problem 1.5 (`SanityHelpers`)

Concrete affirmative (`_pos`) and negative (`_neg`) tests for the 12 auxiliary internal
constructions defined in `Problem15/HeadlineDefs.lean` (24 theorems total):
`BoundedSeq`, `BoundedSeq.ultraNorm`, `BoundedSeq.ultraSetoid`, `BanachUltrapower`,
`BanachUltrapower.dualPairing`, `BanachUltrapower.ultrapowerDualMap`,
`bochnerGroupConv`, `bochnerAdConvC`, `fourierReal`, `fourierComplex`,
`arvesonSpec`, and `hopfMap`.

These auxiliary objects do not appear in the minimal `Challenge.lean` specification surface
(because all 17 classical prerequisites are discharged in pure-kernel Lean 4), so their
tests live in this dedicated module verified by `Problem15/Verify.lean`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology MeasureTheory
open scoped InnerProductSpace InnerProduct

universe u

section HelperData

/-- Constant sequence `1` in `BoundedSeq ℝ`. -/
def constOneSeq : BoundedSeq ℝ :=
  ⟨fun _ => (1 : ℝ), 1, zero_le_one, fun _ => by norm_num⟩

/-- Constant identity functional sequence in `BoundedSeq (StrongDual ℝ ℝ)`. -/
def constIdDualSeq : BoundedSeq (StrongDual ℝ ℝ) :=
  ⟨fun _ => ContinuousLinearMap.id ℝ ℝ, 1, zero_le_one, fun _ => ContinuousLinearMap.norm_id.le⟩

/-- Indicator of `[0, 1]` as a real-valued function. -/
noncomputable def ind01R : ℝ → ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ))

/-- Indicator of `[0, 1]` as a complex-valued function. -/
noncomputable def ind01C : ℝ → ℂ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℂ))


/-- Point `(1, 0, 0, 0)` on `S³ ⊂ ℝ⁴`. -/
noncomputable def northS3 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨WithLp.toLp 2 ![1, 0, 0, 0], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖(WithLp.toLp 2 ![1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))]⟩

/-- Point `(0, 0, 1, 0)` on `S³ ⊂ ℝ⁴`. -/
noncomputable def southS3 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨WithLp.toLp 2 ![0, 0, 1, 0], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖(WithLp.toLp 2 ![0, 0, 1, 0] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, 1, 0] : EuclideanSpace ℝ (Fin 4))]⟩

/-- North pole `(0, 0, 1)` on `S² ⊂ ℝ³`. -/
noncomputable def northS2 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))]⟩

end HelperData

/-! ## Section 1: Banach Ultrapower Definitions (`HeadlineDefs`) -/

section UltrapowerTests

/-- Affirmative test: `constOneSeq : BoundedSeq ℝ` has `0`-th entry `1`. -/
theorem sanity_boundedSeq_pos : (constOneSeq : BoundedSeq ℝ).seq 0 = 1 :=
  rfl

/-- Negative test: `constOneSeq : BoundedSeq ℝ` is nonzero. -/
theorem sanity_boundedSeq_neg : (constOneSeq : BoundedSeq ℝ) ≠ (0 : BoundedSeq ℝ) := by
  intro h
  have h0 := congrArg (fun x : BoundedSeq ℝ => x.seq 0) h
  change (1 : ℝ) = 0 at h0
  norm_num at h0

/-- Affirmative test: the ultralimit norm of the constant `1` sequence along `pure 0` is `1`. -/
theorem sanity_ultraNorm_pos : BoundedSeq.ultraNorm (pure 0) constOneSeq = 1 := by
  have h1 := BoundedSeq.tendsto_ultraNorm (pure 0) constOneSeq
  have h2 : Tendsto (fun n : ℕ => ‖constOneSeq.seq n‖) ((pure 0 : Ultrafilter ℕ) : Filter ℕ)
      (nhds (1 : ℝ)) := by
    have heq : (fun n : ℕ => ‖constOneSeq.seq n‖) = fun _ => (1 : ℝ) :=
      funext fun _ => by simp [constOneSeq]
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

/-- Negative test: the ultralimit norm of `constOneSeq` along `pure 0` is nonzero. -/
theorem sanity_ultraNorm_neg : BoundedSeq.ultraNorm (pure 0) constOneSeq ≠ 0 := by
  rw [sanity_ultraNorm_pos]
  exact one_ne_zero

/-- Affirmative test: `0` is equivalent to `0` in `BoundedSeq.ultraSetoid`. -/
theorem sanity_ultraSetoid_pos : (BoundedSeq.ultraSetoid ℝ (pure 0)).r 0 0 :=
  (BoundedSeq.ultraSetoid ℝ (pure 0)).iseqv.refl 0

/-- Negative test: `constOneSeq` is not equivalent to `0` in `BoundedSeq.ultraSetoid`. -/
theorem sanity_ultraSetoid_neg : ¬ (BoundedSeq.ultraSetoid ℝ (pure 0)).r constOneSeq 0 := by
  intro hr
  have hsub : constOneSeq - 0 = constOneSeq :=
    BoundedSeq.ext (funext fun _ => sub_zero (1 : ℝ))
  change BoundedSeq.ultraNorm (pure 0) (constOneSeq - 0) = 0 at hr
  rw [hsub, sanity_ultraNorm_pos] at hr
  exact one_ne_zero hr

/-- Affirmative test: `BanachUltrapower.mk constOneSeq` has norm `1` in `BanachUltrapower ℝ (pure 0)`. -/
theorem sanity_banachUltrapower_pos :
    ‖(BanachUltrapower.mk (𝒰 := pure 0) constOneSeq : BanachUltrapower ℝ (pure 0))‖ = 1 := by
  rw [BanachUltrapower.norm_mk]
  exact sanity_ultraNorm_pos

/-- Negative test: `BanachUltrapower.mk constOneSeq` is nonzero in `BanachUltrapower ℝ (pure 0)`. -/
theorem sanity_banachUltrapower_neg :
    (BanachUltrapower.mk (𝒰 := pure 0) constOneSeq : BanachUltrapower ℝ (pure 0)) ≠
      (0 : BanachUltrapower ℝ (pure 0)) := by
  intro h0
  have hn := congrArg norm h0
  rw [sanity_banachUltrapower_pos, norm_zero] at hn
  exact one_ne_zero hn

/-- Affirmative test: `BanachUltrapower.dualPairing` of `id` and `1` along `pure 0` equals `1`. -/
theorem sanity_dualPairing_pos :
    BanachUltrapower.dualPairing (𝒰 := pure 0) constIdDualSeq constOneSeq = 1 := by
  have h1 := BanachUltrapower.tendsto_dualPairing (𝒰 := pure 0) constIdDualSeq constOneSeq
  have h2 : Tendsto (fun n : ℕ => constIdDualSeq.seq n (constOneSeq.seq n))
      ((pure 0 : Ultrafilter ℕ) : Filter ℕ) (nhds (1 : ℝ)) := by
    have heq : (fun n : ℕ => constIdDualSeq.seq n (constOneSeq.seq n)) = fun _ => (1 : ℝ) :=
      funext fun _ => by simp [constIdDualSeq, constOneSeq]
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

/-- Negative test: `BanachUltrapower.dualPairing` of `id` and `1` along `pure 0` is nonzero. -/
theorem sanity_dualPairing_neg :
    BanachUltrapower.dualPairing (𝒰 := pure 0) constIdDualSeq constOneSeq ≠ 0 := by
  rw [sanity_dualPairing_pos]
  exact one_ne_zero

/-- Affirmative test: `BanachUltrapower.ultrapowerDualMap` evaluates to `1` on `(id, 1)`. -/
theorem sanity_ultrapowerDualMap_pos :
    BanachUltrapower.ultrapowerDualMap ℝ (pure 0)
      (BanachUltrapower.mk constIdDualSeq) (BanachUltrapower.mk constOneSeq) = 1 :=
  sanity_dualPairing_pos

/-- Negative test: `BanachUltrapower.ultrapowerDualMap` of `mk constIdDualSeq` is nonzero. -/
theorem sanity_ultrapowerDualMap_neg :
    BanachUltrapower.ultrapowerDualMap ℝ (pure 0) (BanachUltrapower.mk constIdDualSeq) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun f : StrongDual ℝ (BanachUltrapower ℝ (pure 0)) =>
    f (BanachUltrapower.mk constOneSeq)) h0
  rw [sanity_ultrapowerDualMap_pos, zero_apply] at h1
  exact one_ne_zero h1

end UltrapowerTests

/-! ## Section 2: Bochner Convolutions, Fourier Transforms, Arveson Spectrum & Hopf Map -/

section ConcreteObjectTests

/-- Affirmative test: `bochnerGroupConv` of `1_{[0,1]}` with generator `0` at `1 : ℝ` equals `1`. -/
theorem sanity_bochnerGroupConv_pos :
    bochnerGroupConv (0 : ℝ →L[ℝ] ℝ) ind01R (1 : ℝ) = 1 := by
  unfold bochnerGroupConv
  have hfun : (fun t : ℝ => ind01R t • NormedSpace.exp (t • (0 : ℝ →L[ℝ] ℝ)) (1 : ℝ)) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) := by
    ext t
    rw [smul_zero, NormedSpace.exp_zero]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ind01R, ht]
  rw [hfun, integral_indicator_const (1 : ℝ) measurableSet_Icc,
    Real.volume_real_Icc_of_le zero_le_one]
  norm_num

/-- Negative test: `bochnerGroupConv` of `1_{[0,1]}` with generator `0` at `1 : ℝ` is nonzero. -/
theorem sanity_bochnerGroupConv_neg :
    bochnerGroupConv (0 : ℝ →L[ℝ] ℝ) ind01R (1 : ℝ) ≠ 0 := by
  rw [sanity_bochnerGroupConv_pos]
  exact one_ne_zero

/-- Affirmative test: `bochnerAdConvC` of `1_{[0,1]}` with `A = 0`, `B = 1` equals `1`. -/
theorem sanity_bochnerAdConvC_pos :
    bochnerAdConvC (0 : ℂ →L[ℂ] ℂ) ind01C (1 : ℂ →L[ℂ] ℂ) = 1 := by
  unfold bochnerAdConvC
  have hzero : ∀ c : ℂ, c • (0 : ℂ →L[ℂ] ℂ) = 0 := fun c => by ext; simp
  have hfun : (fun t : ℝ => ind01C t •
      (NormedSpace.exp (((t : ℂ) * Complex.I) • (0 : ℂ →L[ℂ] ℂ)) * (1 : ℂ →L[ℂ] ℂ) *
        NormedSpace.exp (((-t : ℂ) * Complex.I) • (0 : ℂ →L[ℂ] ℂ)))) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℂ →L[ℂ] ℂ)) := by
    funext t
    rw [hzero, hzero, NormedSpace.exp_zero, mul_one, mul_one]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · simp [ind01C, ht]
    · simp only [ind01C, Set.indicator_of_notMem ht]
      ext
      simp
  rw [hfun, integral_indicator_const (1 : ℂ →L[ℂ] ℂ) measurableSet_Icc,
    Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]

/-- Negative test: `bochnerAdConvC` of `1_{[0,1]}` with `A = 0`, `B = 1` is nonzero. -/
theorem sanity_bochnerAdConvC_neg :
    bochnerAdConvC (0 : ℂ →L[ℂ] ℂ) ind01C (1 : ℂ →L[ℂ] ℂ) ≠ 0 := by
  rw [sanity_bochnerAdConvC_pos]
  intro h0
  have h1 := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) h0
  simp at h1

/-- Affirmative test: `fourierReal` of `1_{[0,1]}` at frequency `0` equals `1`. -/
theorem sanity_fourierReal_pos : fourierReal ind01R 0 = 1 := by
  unfold fourierReal
  have hfun : (fun t : ℝ => Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ)) * (ind01R t : ℂ)) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℂ)) := by
    ext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ind01R, ht]
  rw [hfun, integral_indicator_const (1 : ℂ) measurableSet_Icc,
    Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]

/-- Negative test: `fourierReal` of `1_{[0,1]}` at frequency `0` is nonzero. -/
theorem sanity_fourierReal_neg : fourierReal ind01R 0 ≠ 0 := by
  rw [sanity_fourierReal_pos]
  exact one_ne_zero

/-- Affirmative test: `fourierComplex` of `1_{[0,1]}` at frequency `0` equals `1`. -/
theorem sanity_fourierComplex_pos : fourierComplex ind01C 0 = 1 := by
  unfold fourierComplex
  have hfun : (fun t : ℝ => Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ)) * ind01C t) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℂ)) := by
    ext t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ind01C, ht]
  rw [hfun, integral_indicator_const (1 : ℂ) measurableSet_Icc,
    Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]

/-- Negative test: `fourierComplex` of `1_{[0,1]}` at frequency `0` is nonzero. -/
theorem sanity_fourierComplex_neg : fourierComplex ind01C 0 ≠ 0 := by
  rw [sanity_fourierComplex_pos]
  exact one_ne_zero

/-- Affirmative test: `0 ∈ arvesonSpec 0 1` (for the trivial group, `sp_α(I) = {0}`). -/
theorem sanity_arvesonSpec_pos : (0 : ℝ) ∈ arvesonSpec (0 : ℂ →L[ℂ] ℂ) (1 : ℂ →L[ℂ] ℂ) := by
  intro f _ hconv
  unfold bochnerAdConvC at hconv
  have hzero : ∀ c : ℂ, c • (0 : ℂ →L[ℂ] ℂ) = 0 := fun c => by ext; simp
  have hfun : (fun t : ℝ => f t •
      (NormedSpace.exp (((t : ℂ) * Complex.I) • (0 : ℂ →L[ℂ] ℂ)) * (1 : ℂ →L[ℂ] ℂ) *
        NormedSpace.exp (((-t : ℂ) * Complex.I) • (0 : ℂ →L[ℂ] ℂ)))) =
      fun t : ℝ => f t • (1 : ℂ →L[ℂ] ℂ) := by
    funext t
    rw [hzero, hzero, NormedSpace.exp_zero, mul_one, mul_one]
  rw [hfun, integral_smul_const] at hconv
  have hval : (∫ t : ℝ, f t) = 0 := by
    have h1 := congrArg (fun L : ℂ →L[ℂ] ℂ => L (1 : ℂ)) hconv
    simpa using h1
  unfold fourierComplex
  have hfour : (fun t : ℝ => Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ)) * f t) = f := by
    ext t; simp
  rw [hfour]
  exact hval

/-- Negative test: `0 ∉ arvesonSpec 0 0` (`sp_α(0) = ∅`). -/
theorem sanity_arvesonSpec_neg :
    ¬ ((0 : ℝ) ∈ arvesonSpec (0 : ℂ →L[ℂ] ℂ) (0 : ℂ →L[ℂ] ℂ)) := by
  intro hmem
  have hint : Integrable ind01C MeasureTheory.volume := by
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    exact integrableOn_const (by simp [Real.volume_Icc])
  have hconv : bochnerAdConvC (0 : ℂ →L[ℂ] ℂ) ind01C (0 : ℂ →L[ℂ] ℂ) = 0 := by
    simp [bochnerAdConvC]
  exact sanity_fourierComplex_neg (hmem ind01C hint hconv)

/-- Affirmative test: `hopfMap` sends `(1, 0, 0, 0) ∈ S³` to `(0, 0, 1) ∈ S²`. -/
theorem sanity_hopfMap_pos : hopfMap northS3 = northS2 := by
  ext i
  fin_cases i <;> simp [hopfMap, northS3, northS2]

/-- Negative test: `hopfMap` is non-constant (`hopfMap (1,0,0,0) ≠ hopfMap (0,0,1,0)`). -/
theorem sanity_hopfMap_neg : hopfMap northS3 ≠ hopfMap southS3 := by
  intro h
  have h2 := congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => p.1.ofLp 2) h
  simp [hopfMap, northS3, southS3] at h2
  norm_num at h2

end ConcreteObjectTests


end MicrotransitiveBanachSpacesAreHilbert.Problem15

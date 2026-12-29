/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Headline
public import MicrotransitiveBanachSpacesAreHilbert.HessianAtPoint
public import MicrotransitiveBanachSpacesAreHilbert.Compression
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.NewtonBCH
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.IsotropySplit
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.AmenabilityFreeFix
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BOrbitTransitive
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BUltrapowerKit

/-!
# Exponential Isometry Subgroups, Lemma A1.2, Proposition A1.3, and Proposition A2.2

This module provides the Banach-level bridges connecting infinitesimal transitivity,
`Λ`-Lipschitz transitivity, norm-one projections, and stabilizer fixed-point subspaces:

* `expIso`, `expGroup`: linear isometry `exp(S)` of a skew-Hermitian operator and the
  subgroup `G₀(g) = ⟨exp(g)⟩ ≤ Iso(E)`.
* `ZSet E`: the set `{S : E →L[ℝ] E | IsExpSkewHermitian S}`, proved to be a norm-closed
  real Lie subalgebra (consuming `LumerSkewHermitian`) and `Λ`-uniformly infinitesimally
  transitive on any complete uniformly convex `Λ`-LT space.
* `isUniformlySmooth_of_lt`: every `Λ`-LT space is uniformly smooth (pure kernel from
  `norm_add_sub_one_sub_le`, zero citations).
* `expGroup_lipschitz_transitive`, `isLipschitzTransitive_of_uit`, `expGroup_subgroupMT`,
  `expGroup_transitive` (Lemma A1.2): uniform infinitesimal transitivity on a uniformly
  smooth Banach space (`dim ≥ 2`) implies `Λ'`-Lipschitz transitivity by `G₀(g)`.
* `uit_range_of_norm_one_proj`, `lt_range_of_norm_one_proj`, `euclidean_of_finiteDim_range`
  (Proposition A1.3): assume a real `Λ`-LT Banach space with `Λ ≥ 1` and the UMST convexity,
  Lumer and BCH results. The range of a contractive projection is `Λ′`-LT for some `Λ′ ≥ 1`
  if its dimension is at least two. With Auerbach–Mazur, finite-dimensional ranges are Euclidean.
* `p15_amenability_free_fix`, `fix_lt_of_hilbert_invariant` (Proposition A2.2 bridge): for any
  subgroup `Γ ≤ Iso(Y)` preserving an equivalent Hilbert inner product, `Fix(Γ)` is `1`-complemented
  for a real Banach space `Y`. Under the LT and auxiliary assumptions of A1.3 above,
  `Fix(Γ)` is `Λ'`-LT for some `Λ' ≥ 1` when `dim Fix(Γ) ≥ 2`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace InnerProduct

universe u

section ExpAlgebra

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B` for commuting bounded
operators on a complete real normed space. -/
theorem exp_add_of_commute_clm {A B : E →L[ℝ] E} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B := by
  have hball : ∀ X : E →L[ℝ] E,
      X ∈ Metric.eball (0 : E →L[ℝ] E) (NormedSpace.expSeries ℝ (E →L[ℝ] E)).radius :=
    fun X => (NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top X 0
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h (hball A) (hball B)

/-- `NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B` for commuting bounded
operators on a complete complex normed space. -/
theorem exp_add_of_commute_clmC {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {A B : X →L[ℂ] X} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B := by
  have hball : ∀ T : X →L[ℂ] X,
      T ∈ Metric.eball (0 : X →L[ℂ] X) (NormedSpace.expSeries ℂ (X →L[ℂ] X)).radius :=
    fun T => (NormedSpace.expSeries_radius_eq_top ℂ (X →L[ℂ] X)).symm ▸ edist_lt_top T 0
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h (hball A) (hball B)

/-- `NormedSpace.exp (-A) * NormedSpace.exp A = 1`. -/
theorem exp_neg_mul_exp_clm (A : E →L[ℝ] E) :
    NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  rw [← exp_add_of_commute_clm (Commute.neg_left (Commute.refl A)), neg_add_cancel,
    NormedSpace.exp_zero]

/-- `NormedSpace.exp A * NormedSpace.exp (-A) = 1`. -/
theorem exp_mul_exp_neg_clm (A : E →L[ℝ] E) :
    NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  rw [← exp_add_of_commute_clm (Commute.neg_right (Commute.refl A)), add_neg_cancel,
    NormedSpace.exp_zero]

/-- Conjugation by an invertible operator commutes with `NormedSpace.exp`. -/
theorem exp_conj_clm (U V X : E →L[ℝ] E) (hUV : U * V = 1) (hVU : V * U = 1) :
    NormedSpace.exp (U * X * V) = U * NormedSpace.exp X * V := by
  have hpow : ∀ k : ℕ, (U * X * V) ^ k = U * X ^ k * V := by
    intro k
    induction k with
    | zero => simp [hUV]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      have : U * X ^ k * V * (U * X * V) = U * X ^ k * (V * U) * X * V := by
        simp only [mul_assoc]
      rw [this, hVU, mul_one]
      simp only [mul_assoc]
  have hHas : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • X ^ k) (NormedSpace.exp X) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) X
  have hHas' : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (U * X * V) ^ k)
      (U * NormedSpace.exp X * V) := by
    have h1 := (hHas.mul_left U).mul_right V
    refine h1.congr_fun fun k => ?_
    rw [hpow k, mul_smul_comm, smul_mul_assoc]
  have hExp : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (U * X * V) ^ k)
      (NormedSpace.exp (U * X * V)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (U * X * V)
  exact hExp.unique hHas'

/-- Derivative of `t ↦ exp(t • A)` at `0` is `A`. -/
theorem hasDerivAt_exp_smul_zero (A : E →L[ℝ] E) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [zero_smul, NormedSpace.exp_zero, sub_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := ‖A‖ ^ 2 * Real.exp ‖A‖ + 1
  have hK : 0 < K := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨min 1 (c / K), lt_min one_pos (div_pos hc hK), fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero] at ht
  have ht1 : |t| ≤ 1 := (ht.trans_le (min_le_left _ _)).le
  have htc : |t| ≤ c / K := (ht.trans_le (min_le_right _ _)).le
  have hrem := norm_exp_sub_one_sub_le (t • A)
  have hexp : Real.exp ‖t • A‖ ≤ Real.exp ‖A‖ := by
    apply Real.exp_le_exp.mpr
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg A) ht1
  have hnorm : ‖t • A‖ ^ 2 = |t| ^ 2 * ‖A‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
  calc ‖NormedSpace.exp (t • A) - 1 - t • A‖
      ≤ ‖t • A‖ ^ 2 * Real.exp ‖t • A‖ := hrem
    _ ≤ (|t| ^ 2 * ‖A‖ ^ 2) * Real.exp ‖A‖ := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = |t| * (‖A‖ ^ 2 * Real.exp ‖A‖) * |t| := by ring
    _ ≤ |t| * K * |t| := by
        have hle : ‖A‖ ^ 2 * Real.exp ‖A‖ ≤ K := by dsimp [K]; linarith
        nlinarith [abs_nonneg t]
    _ ≤ (c / K) * K * |t| := by
        have := mul_le_mul_of_nonneg_right htc hK.le
        exact mul_le_mul_of_nonneg_right this (abs_nonneg t)
    _ = c * ‖t‖ := by rw [div_mul_cancel₀ c hK.ne', Real.norm_eq_abs]

/-- Surjective linear isometry `exp(S) : E ≃ₗᵢ[ℝ] E` of a skew-Hermitian operator `S ∈ Z(E)`. -/
noncomputable def expIso {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) : E ≃ₗᵢ[ℝ] E where
  toLinearMap := (NormedSpace.exp S).toLinearMap
  invFun x := NormedSpace.exp (-S) x
  left_inv x := by
    change (NormedSpace.exp (-S) * NormedSpace.exp S) x = x
    rw [exp_neg_mul_exp_clm]; rfl
  right_inv x := by
    change (NormedSpace.exp S * NormedSpace.exp (-S)) x = x
    rw [exp_mul_exp_neg_clm]; rfl
  norm_map' x := by
    have h := hS 1 x
    rwa [one_smul] at h

@[simp] theorem coe_expIso {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) :
    ((expIso hS : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) = NormedSpace.exp S := by
  ext x; rfl

@[simp] theorem expIso_apply {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) (x : E) :
    expIso hS x = NormedSpace.exp S x := rfl

omit [CompleteSpace E] in
theorem isExpSkewHermitian_smul (c : ℝ) {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) :
    IsExpSkewHermitian (c • S) := fun t x => by
  rw [smul_smul]; exact hS (t * c) x

theorem isExpSkewHermitian_conj (T : E ≃ₗᵢ[ℝ] E) {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) :
    IsExpSkewHermitian ((T : E →L[ℝ] E) * S * (T.symm : E →L[ℝ] E)) := by
  have hUV : (T : E →L[ℝ] E) * (T.symm : E →L[ℝ] E) = 1 := by ext x; exact T.apply_symm_apply x
  have hVU : (T.symm : E →L[ℝ] E) * (T : E →L[ℝ] E) = 1 := by ext x; exact T.symm_apply_apply x
  intro t x
  have hsmul : t • ((T : E →L[ℝ] E) * S * (T.symm : E →L[ℝ] E)) =
      (T : E →L[ℝ] E) * (t • S) * (T.symm : E →L[ℝ] E) := by
    rw [mul_smul_comm, smul_mul_assoc]
  rw [hsmul, exp_conj_clm (T : E →L[ℝ] E) (T.symm : E →L[ℝ] E) (t • S) hUV hVU]
  change ‖T (NormedSpace.exp (t • S) (T.symm x))‖ = ‖x‖
  rw [T.norm_map, hS t (T.symm x), T.symm.norm_map]

/-- The subgroup `G₀(g) = ⟨exp(g)⟩ ≤ Iso(E)` generated by exponentials of `g ⊆ Z(E)`. -/
def expGroup (g : Set (E →L[ℝ] E)) (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S) :
    Subgroup (E ≃ₗᵢ[ℝ] E) :=
  Subgroup.closure {T : E ≃ₗᵢ[ℝ] E | ∃ (S : E →L[ℝ] E) (hS : S ∈ g), T = expIso (hg_skew S hS)}

theorem expIso_mem_expGroup {g : Set (E →L[ℝ] E)} (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    {S : E →L[ℝ] E} (hS : S ∈ g) :
    expIso (hg_skew S hS) ∈ expGroup g hg_skew :=
  Subgroup.subset_closure ⟨S, hS, rfl⟩

/-- The full Lie algebra `Z(E) = {S : E →L[ℝ] E | IsExpSkewHermitian S}` of skew-Hermitian
operators on `E`. -/
def ZSet (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (E →L[ℝ] E) :=
  {S | IsExpSkewHermitian S}

omit [CompleteSpace E] in
theorem isExpSkewHermitian_zero : IsExpSkewHermitian (0 : E →L[ℝ] E) := fun t x => by
  simp [NormedSpace.exp_zero]

theorem isStateSkewHermitian_opBracket {A B : E →L[ℝ] E}
    (hA : IsExpSkewHermitian A) (hB : IsExpSkewHermitian B) :
    IsStateSkewHermitian (opBracket A B) := by
  intro x f hx hf hfx
  let C : ℝ → E →L[ℝ] E := fun t => NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A)
  have hC0 : ∀ t : ℝ, f (C t x) = 0 := by
    intro t
    have hCt : IsExpSkewHermitian (C t) := by
      let U : E ≃ₗᵢ[ℝ] E := expIso (isExpSkewHermitian_smul t hA)
      have hUsym : (U.symm : E →L[ℝ] E) = NormedSpace.exp ((-t) • A) := by
        ext y
        change NormedSpace.exp (-(t • A)) y = NormedSpace.exp ((-t) • A) y
        rw [neg_smul]
      have hceq : C t = (U : E →L[ℝ] E) * B * (U.symm : E →L[ℝ] E) := by
        simp only [C, U, coe_expIso, hUsym]
      rw [hceq]
      exact isExpSkewHermitian_conj U hB
    exact exp_skew_state_zero hCt hx hf hfx
  have hd1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := hasDerivAt_exp_smul_zero A
  have hd2 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • A)) (-A) 0 := by
    have h := hasDerivAt_exp_smul_zero (-A)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [smul_neg, neg_smul]
  have hdC : HasDerivAt C (opBracket A B) 0 := by
    have hmul1 : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A)).comp B) (A.comp B) 0 := by
      simpa using hd1.clm_comp (hasDerivAt_const 0 B)
    have hmul2 := hmul1.clm_comp hd2
    simp only [zero_smul, neg_zero, NormedSpace.exp_zero] at hmul2
    have heq : (fun t : ℝ => ((NormedSpace.exp (t • A)).comp B).comp (NormedSpace.exp ((-t) • A))) = C :=
      rfl
    have hd_eq : (A.comp B).comp (1 : E →L[ℝ] E) + ((1 : E →L[ℝ] E).comp B).comp (-A) =
        opBracket A B := by
      ext y; simp [opBracket, sub_eq_add_neg]
    rw [heq, hd_eq] at hmul2
    exact hmul2
  let φ : (E →L[ℝ] E) →L[ℝ] ℝ := f.comp (ContinuousLinearMap.apply ℝ E x)
  have hdφ : HasDerivAt (fun t : ℝ => φ (C t)) (φ (opBracket A B)) 0 :=
    φ.hasFDerivAt.comp_hasDerivAt 0 hdC
  have hdzero : HasDerivAt (fun t : ℝ => φ (C t)) 0 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t => hC0 t)
  exact hdφ.unique hdzero

/-- `Z(E)` is a norm-closed real Lie subalgebra of `L(E)` (consuming `LumerSkewHermitian`). -/
theorem isNormClosedLieSubalgebra_ZSet (hLumer : LumerSkewHermitian.{u}) :
    IsNormClosedLieSubalgebra (ZSet E) := by
  refine ⟨BanachUltrapower.isClosed_setOf_isExpSkewHermitian, isExpSkewHermitian_zero,
    fun A hA B hB => ?_, fun c A hA => isExpSkewHermitian_smul c hA, fun A hA B hB => ?_⟩
  · refine hLumer E (A + B) fun x f hx hf hfx => ?_
    change f (A x + B x) = 0
    rw [map_add, exp_skew_state_zero hA hx hf hfx, exp_skew_state_zero hB hx hf hfx, add_zero]
  · exact hLumer E (opBracket A B) (isStateSkewHermitian_opBracket hA hB)

end ExpAlgebra

section UniformSmoothAndA12

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every `Λ`-Lipschitz-transitive real Banach space is uniformly smooth (pure kernel, from
the quadratic bound `norm_add_sub_one_sub_le`). -/
theorem isUniformlySmooth_of_lt {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) :
    IsUniformlySmooth E := by
  intro ε hε
  by_cases hnt : Nontrivial E
  · obtain ⟨w, hw⟩ := exists_ne (0 : E)
    have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwp, inv_mul_cancel₀ hwp.ne']
    have hΛ1 : 1 ≤ Λ := one_le_of_isLipschitzTransitive hLT hu
    refine ⟨min (1 / (4 * Λ)) (ε / (16 * Λ ^ 2)), lt_min (by positivity) (by positivity),
      fun t ht htd x y hx hy => ?_⟩
    have ht1 : t ≤ 1 / (4 * Λ) := (htd.trans_le (min_le_left _ _)).le
    have ht2 : t ≤ ε / (16 * Λ ^ 2) := (htd.trans_le (min_le_right _ _)).le
    obtain ⟨f, hf1, hfx⟩ := exists_dual_vector ℝ x (by rw [hx]; norm_num)
    have hfx1 : f x = 1 := by rw [hfx, hx]; rfl
    have hkt : ‖t • y‖ ≤ 1 / (4 * Λ) := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, hy, mul_one]; exact ht1
    have hkt' : ‖(-t) • y‖ ≤ 1 / (4 * Λ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht, hy, mul_one]; exact ht1
    have hp := (norm_add_sub_one_sub_le hLT hx hf1.le hfx1 hkt).2
    have hm := (norm_add_sub_one_sub_le hLT hx hf1.le hfx1 hkt').2
    rw [neg_smul, ← sub_eq_add_neg, map_neg, norm_neg] at hm
    have hnt_sq : ‖t • y‖ ^ 2 = t ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, hy, mul_one]
    rw [hnt_sq] at hp hm
    have havg : (‖x + t • y‖ + ‖x - t • y‖) / 2 - 1 ≤ 16 * Λ ^ 2 * t ^ 2 := by linarith
    have hεt : 16 * Λ ^ 2 * t ≤ ε := by
      have := mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ 16 * Λ ^ 2)
      rwa [mul_div_cancel₀ ε (by positivity)] at this
    calc (‖x + t • y‖ + ‖x - t • y‖) / 2 - 1
        ≤ 16 * Λ ^ 2 * t ^ 2 := havg
      _ = (16 * Λ ^ 2 * t) * t := by ring
      _ ≤ ε * t := mul_le_mul_of_nonneg_right hεt ht.le
  · refine ⟨1, one_pos, fun t _ _ x _ hx _ => ?_⟩
    exfalso
    have : Subsingleton E := not_nontrivial_iff_subsingleton.1 hnt
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0] at hx

/-- Any subspace of a uniformly smooth real normed space is uniformly smooth. -/
theorem isUniformlySmooth_submodule (hUS : IsUniformlySmooth E) (S : Submodule ℝ E) :
    IsUniformlySmooth S := fun ε hε => by
  obtain ⟨δ, hδ, h⟩ := hUS ε hε
  exact ⟨δ, hδ, fun t ht htd x y hx hy => h t ht htd x.1 y.1 hx hy⟩

/-- Converting `IsUniformlySmooth E` into the `modulusOfSmoothness` hypothesis of
`p15_newton_bch`. -/
theorem modulusOfSmoothness_le_of_isUniformlySmooth (hUS : IsUniformlySmooth E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ d : ℝ, 0 < d → d < δ → modulusOfSmoothness E d ≤ ε * d := by
  obtain ⟨δ, hδ, h⟩ := hUS ε hε
  refine ⟨δ, hδ, fun d hd hdd => ?_⟩
  by_cases hne : ({r : ℝ | ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = d ∧ r = (‖x + y‖ + ‖x - y‖) / 2 - 1}).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨x, y, hx, hy, rfl⟩
    set u : E := d⁻¹ • y
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd, hy, inv_mul_cancel₀ hd.ne']
    have hyu : d • u = y := by rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    rw [← hyu]
    exact h d hd hdd x u hx hu
  · unfold modulusOfSmoothness
    rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    exact mul_nonneg hε.le hd.le

/-- **Proposition A1.1(2) (infinitesimal transitivity of `Z(E)`).** On a complete uniformly
convex `Λ`-LT space, `Z(E)` is `Λ`-uniformly infinitesimally transitive. -/
theorem isUniformInfTransitive_ZSet_of_lt [CompleteSpace E] [UniformConvexSpace E]
    {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) (hLumer : LumerSkewHermitian.{u}) :
    IsUniformInfTransitive (ZSet E) Λ := by
  obtain ⟨J, hJ, hsm⟩ := lt_exists_J hLT
  intro z f hz hf hfz v hfv
  have hfJ : f = J z := hsm z hz f hf hfz
  rw [hfJ] at hfv
  obtain ⟨S, hSz, hSn, hnr0⟩ := exists_nr0_apply_eq hLT hJ hz hfv
  refine ⟨S, hLumer E S fun y g hy hg hgy => ?_, hSz, hSn⟩
  rw [hsm y hy g hg hgy]
  exact hnr0 y hy

/-- **Lemma A1.2 (local surjectivity + global `Λ'`-LT by `G₀(g)`).** -/
theorem expGroup_lipschitz_transitive [CompleteSpace E]
    (hdim : 1 < Module.rank ℝ E) (hUS : IsUniformlySmooth E)
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀)
    {g : Set (E →L[ℝ] E)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_uit : IsUniformInfTransitive g Λ₀)
    (hBCH : DynkinBCHClosure.{u}) :
    ∃ Λ' : ℝ, 1 ≤ Λ' ∧ ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
      ∃ T ∈ expGroup g hg_skew, T x = y ∧
        ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ Λ' * ‖x - y‖ := by
  obtain ⟨δ, hδ, hmod⟩ := modulusOfSmoothness_le_of_isUniformlySmooth hUS (by norm_num : (0 : ℝ) < 1 / 16)
  set r₀ : ℝ := min (1 / (16 * Λ₀ ^ 2)) (δ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (half_pos hδ)
  have hr₀_le : r₀ ≤ 1 / (16 * Λ₀ ^ 2) := min_le_left _ _
  have hSmoothMod : ∀ d : ℝ, 0 < d → d ≤ r₀ → 2 * modulusOfSmoothness E d ≤ (1 / 8 : ℝ) * d := by
    intro d hd hle
    have hlt : d < δ := hle.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
    linarith [hmod d hd hlt]
  have hloc : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖y - x‖ ≤ r₀ →
      ∃ T ∈ expGroup g hg_skew, T x = y ∧
        ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ (9 / 2 : ℝ) * Λ₀ * ‖y - x‖ := by
    intro x y hx hy hxy
    obtain ⟨W, hWg, hWxy, -, hWnorm⟩ :=
      p15_newton_bch hΛ₀ hr₀_pos hr₀_le hSmoothMod g hg_lie hg_skew hg_uit hBCH x y hx hy hxy
    refine ⟨expIso (hg_skew W hWg), expIso_mem_expGroup hg_skew hWg, hWxy, ?_⟩
    rw [coe_expIso]
    exact hWnorm
  refine ⟨max ((9 / 2 : ℝ) * Λ₀) (2 / r₀), le_trans (by linarith) (le_max_left _ _),
    fun x y hx hy => lipschitz_transitive_of_local hdim (expGroup g hg_skew) hr₀_pos hloc x y hx hy⟩

/-- **Lemma A1.2 (`Λ'`-LT corollary).** -/
theorem isLipschitzTransitive_of_uit [CompleteSpace E]
    (hdim : 1 < Module.rank ℝ E) (hUS : IsUniformlySmooth E)
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀)
    {g : Set (E →L[ℝ] E)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_uit : IsUniformInfTransitive g Λ₀)
    (hBCH : DynkinBCHClosure.{u}) :
    ∃ Λ' : ℝ, 1 ≤ Λ' ∧ IsLipschitzTransitive E Λ' := by
  obtain ⟨Λ', hΛ', h⟩ := expGroup_lipschitz_transitive hdim hUS hΛ₀ hg_lie hg_skew hg_uit hBCH
  exact ⟨Λ', hΛ', fun x y hx hy => (h x y hx hy).imp fun T hT => hT.2⟩

/-- **Lemma A1.2 (subgroup microtransitivity of `G₀(g)`).** -/
theorem expGroup_subgroupMT [CompleteSpace E]
    (hdim : 1 < Module.rank ℝ E) (hUS : IsUniformlySmooth E)
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀)
    {g : Set (E →L[ℝ] E)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_uit : IsUniformInfTransitive g Λ₀)
    (hBCH : DynkinBCHClosure.{u}) :
    IsSubgroupMicrotransitive (expGroup g hg_skew) := by
  obtain ⟨Λ', hΛ', h⟩ := expGroup_lipschitz_transitive hdim hUS hΛ₀ hg_lie hg_skew hg_uit hBCH
  intro ε hε
  refine ⟨ε / Λ', div_pos hε (by linarith), fun x y hx hy hxy => ?_⟩
  obtain ⟨T, hT, hTxy, hTn⟩ := h x y hx hy
  refine ⟨T, hT, hTxy, ?_⟩
  calc ‖(T : E →L[ℝ] E) - 1‖
      ≤ Λ' * ‖x - y‖ := hTn
    _ = Λ' * ‖y - x‖ := by rw [norm_sub_rev]
    _ < Λ' * (ε / Λ') := mul_lt_mul_of_pos_left hxy (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- **Lemma A1.2 (transitivity of `G₀(g)` on the unit sphere).** -/
theorem expGroup_transitive [CompleteSpace E]
    (hdim : 1 < Module.rank ℝ E) (hUS : IsUniformlySmooth E)
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀)
    {g : Set (E →L[ℝ] E)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_uit : IsUniformInfTransitive g Λ₀)
    (hBCH : DynkinBCHClosure.{u}) :
    ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∃ T ∈ expGroup g hg_skew, T x = y := by
  obtain ⟨Λ', -, h⟩ := expGroup_lipschitz_transitive hdim hUS hΛ₀ hg_lie hg_skew hg_uit hBCH
  exact fun x y hx hy => (h x y hx hy).imp fun T hT => ⟨hT.1, hT.2.1⟩

end UniformSmoothAndA12

section NormOneProjAndA13

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The range of a continuous linear projection is closed. -/
theorem isClosed_range_proj {P : X →L[ℝ] X} (hP : P.comp P = P) :
    IsClosed (LinearMap.range (P : X →ₗ[ℝ] X) : Set X) := by
  have heq : (LinearMap.range (P : X →ₗ[ℝ] X) : Set X) = {x : X | P x = x} := by
    ext x
    constructor
    · exact fun hx => proj_apply_of_mem_range hP hx
    · intro hx; exact ⟨x, hx⟩
  rw [heq]
  exact isClosed_eq P.continuous continuous_id

/-- **Proposition A1.3 (infinitesimal transitivity on the range of a norm-1 projection).** -/
theorem uit_range_of_norm_one_proj [CompleteSpace X] [UniformConvexSpace X]
    {Λ : ℝ} (hLT : IsLipschitzTransitive X Λ)
    {P : X →L[ℝ] X} (hP : P.comp P = P) (hP1 : ‖P‖ ≤ 1)
    (hLumer : LumerSkewHermitian.{u}) :
    IsUniformInfTransitive (ZSet (LinearMap.range (P : X →ₗ[ℝ] X))) Λ := by
  set E := LinearMap.range (P : X →ₗ[ℝ] X)
  have : CompleteSpace E := (isClosed_range_proj hP).completeSpace_coe
  have hZ := isUniformInfTransitive_ZSet_of_lt hLT hLumer
  intro y g hy hg hgy v hgv
  let f : StrongDual ℝ X := liftFunctional P g
  obtain ⟨hf1, hfy⟩ := liftFunctional_norming hP hP1 y.2 hg hgy
  have hfv : f (v : X) = 0 := by
    rw [liftFunctional_apply, rangeProj_apply_of_mem_range hP v.2, hgv]
  obtain ⟨S, hSZ, hSy, hSn⟩ := hZ (y : X) f hy hf1 hfy (v : X) hfv
  let SE : E →L[ℝ] E := (rangeProj P).comp (S.comp E.subtypeL)
  have hSE_skew : IsExpSkewHermitian SE := by
    refine hLumer E SE fun z φ hz hφ hφz => ?_
    obtain ⟨hψ1, hψz⟩ := liftFunctional_norming hP hP1 z.2 hφ hφz
    exact exp_skew_state_zero hSZ hz hψ1 hψz
  have hSE_y : SE y = v := by
    change rangeProj P (S (y : X)) = v
    rw [hSy]
    exact rangeProj_apply_of_mem_range hP v.2
  have hSE_norm : ‖SE‖ ≤ Λ * ‖v‖ := by
    have hrp : ‖rangeProj P‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      change ‖P x‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact (P.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hP1 (norm_nonneg x))
    have hsub : ‖E.subtypeL‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    calc ‖SE‖ ≤ ‖rangeProj P‖ * ‖S.comp E.subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖S‖ * ‖E.subtypeL‖) :=
          mul_le_mul hrp (ContinuousLinearMap.opNorm_comp_le S E.subtypeL)
            (norm_nonneg (S.comp E.subtypeL)) zero_le_one
      _ ≤ 1 * (‖S‖ * 1) := by gcongr
      _ = ‖S‖ := by ring
      _ ≤ Λ * ‖v‖ := hSn
  exact ⟨SE, hSE_skew, hSE_y, hSE_norm⟩

/-- **Proposition A1.3 (`Λ'`-LT on the range of a norm-1 projection).** -/
theorem lt_range_of_norm_one_proj [CompleteSpace X]
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive X Λ)
    {P : X →L[ℝ] X} (hP : P.comp P = P) (hP1 : ‖P‖ ≤ 1)
    (hdim : 1 < Module.rank ℝ (LinearMap.range (P : X →ₗ[ℝ] X)))
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hBCH : DynkinBCHClosure.{u}) :
    ∃ Λ' : ℝ, 1 ≤ Λ' ∧ IsLipschitzTransitive (LinearMap.range (P : X →ₗ[ℝ] X)) Λ' := by
  have : UniformConvexSpace X := uniformConvexSpace_of_lt hΛ hLT hUC
  set E := LinearMap.range (P : X →ₗ[ℝ] X)
  have : CompleteSpace E := (isClosed_range_proj hP).completeSpace_coe
  exact isLipschitzTransitive_of_uit hdim
    (isUniformlySmooth_submodule (isUniformlySmooth_of_lt hLT) E) hΛ
    (isNormClosedLieSubalgebra_ZSet hLumer) (fun _ h => h)
    (uit_range_of_norm_one_proj hLT hP hP1 hLumer) hBCH

/-- Any real normed space of dimension `≤ 1` is isometric to a real Hilbert space. -/
theorem isIsometricToHilbert_of_rank_le_one [CompleteSpace X]
    (hdim : Module.rank ℝ X ≤ 1) : IsIsometricToHilbert ℝ X := by
  have hpar : ∀ x y : X,
      ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
    intro x y
    by_cases hx : x = 0
    · subst hx; simp [two_mul]
    have hdep : ¬ LinearIndependent ℝ ![x, y] := by
      intro hli
      have hcard : (2 : Cardinal.{u}) ≤ Module.rank ℝ X := by
        simpa using hli.cardinal_lift_le_rank
      have : (2 : Cardinal.{u}) ≤ 1 := hcard.trans hdim
      norm_num at this
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨c, hsum, i, hci⟩ := hdep
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    have hc1 : c 1 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at hsum
      have hc0 : c 0 = 0 := (smul_eq_zero.1 hsum).resolve_right hx
      fin_cases i
      · exact hci hc0
      · exact hci h0
    have hy : y = (-(c 0 / c 1)) • x := by
      have h1 : c 1 • y = (-c 0) • x := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
      calc y = (c 1)⁻¹ • (c 1 • y) := by rw [inv_smul_smul₀ hc1]
        _ = (c 1)⁻¹ • ((-c 0) • x) := by rw [h1]
        _ = (-(c 0 / c 1)) • x := by rw [smul_smul]; congr 1; ring
    set t : ℝ := -(c 0 / c 1)
    have hx1 : x + t • x = (1 + t) • x := by rw [add_smul, one_smul]
    have hx2 : x - t • x = (1 - t) • x := by rw [sub_smul, one_smul]
    rw [hy, hx1, hx2]
    simp only [norm_smul, Real.norm_eq_abs]
    have h1 : |1 + t| * |1 + t| = (1 + t) ^ 2 := by rw [← sq, sq_abs]
    have h2 : |1 - t| * |1 - t| = (1 - t) ^ 2 := by rw [← sq, sq_abs]
    have h3 : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
    nlinarith [h1, h2, h3]
  let inst : InnerProductSpace ℝ X := InnerProductSpace.ofNorm ℝ hpar
  exact ⟨X, inferInstance, inst, inferInstance, ⟨LinearIsometryEquiv.refl ℝ X⟩⟩

/-- **Proposition A1.3 (finite-dimensional range is Euclidean).** -/
theorem euclidean_of_finiteDim_range [CompleteSpace X]
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive X Λ)
    {P : X →L[ℝ] X} (hP : P.comp P = P) (hP1 : ‖P‖ ≤ 1)
    [Module.Finite ℝ (LinearMap.range (P : X →ₗ[ℝ] X))]
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u}) :
    IsIsometricToHilbert ℝ (LinearMap.range (P : X →ₗ[ℝ] X)) := by
  set E := LinearMap.range (P : X →ₗ[ℝ] X)
  have : CompleteSpace E := (isClosed_range_proj hP).completeSpace_coe
  by_cases hdim : 1 < Module.rank ℝ E
  · obtain ⟨Λ', -, hLTE⟩ := lt_range_of_norm_one_proj hΛ hLT hP hP1 hdim hUC hLumer hBCH
    exact hAuerbach ℝ E fun x y hx hy => (hLTE x y hx hy).imp fun T hT => hT.1
  · push Not at hdim
    exact isIsometricToHilbert_of_rank_le_one hdim

end NormOneProjAndA13

section AmenabilityFreeBridge

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Proposition A2.2 bridge:** for any subgroup `Γ ≤ Iso(Y)` preserving an equivalent Hilbert
inner product `e : Y ≃L[ℝ] H`, `fixedSubspace Γ` is the range of a norm-`≤ 1` projection. For a
real `Λ`-LT Banach space `Y` with `Λ ≥ 1`, assume the UMST convexity, Lumer and BCH results.
The fixed space is then `Λ'`-LT for some `Λ' ≥ 1` in dimension `≥ 2`. With Auerbach–Mazur,
`euclidean_of_finiteDim_range` also gives Euclideanity in finite dimension. -/
theorem fix_lt_of_hilbert_invariant
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : Y ≃L[ℝ] H) (Γ : Subgroup (Y ≃ₗᵢ[ℝ] Y))
    (hΓH : ∀ g ∈ Γ, ∀ u v : Y, ⟪e (g u), e (g v)⟫_ℝ = ⟪e u, e v⟫_ℝ)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive Y Λ)
    (hdim : 1 < Module.rank ℝ (fixedSubspace Γ))
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hBCH : DynkinBCHClosure.{u}) :
    ∃ Λ' : ℝ, 1 ≤ Λ' ∧ IsLipschitzTransitive (fixedSubspace Γ) Λ' := by
  obtain ⟨PFix, hPidem, hPmem, hPfix, -, hPnorm, -⟩ := p15_amenability_free_fix e Γ hΓH
  have hrange : LinearMap.range (PFix : Y →ₗ[ℝ] Y) = fixedSubspace Γ := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩; exact hPmem z
    · intro hy; exact ⟨y, hPfix y hy⟩
  have hPcomp : PFix.comp PFix = PFix := hPidem
  rw [← hrange] at hdim ⊢
  exact lt_range_of_norm_one_proj hΛ hLT hPcomp hPnorm hdim hUC hLumer hBCH

end AmenabilityFreeBridge

end MicrotransitiveBanachSpacesAreHilbert.Problem15

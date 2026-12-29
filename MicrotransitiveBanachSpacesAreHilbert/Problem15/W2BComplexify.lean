/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs

/-!
# Spectral Boundary Approximate Eigenvectors, Taylor Complexification, and Hilbert Complexification

Support kit providing:

* `exists_approx_eigvec_of_mem_frontier_spectrum`: every point on the topological boundary of
  `spectrum ℂ T` of a bounded operator on a complex Banach space is an approximate eigenvalue.
* `spectrum_hermitian_im_eq_zero`, `exists_approx_eigvec_hermitian_norm`: a Hermitian operator
  on a complex Banach space has real spectrum. On a nontrivial space, assuming
  `SinclairSpectralRadius`, one of `±‖H‖` is an approximate eigenvalue.
* `TaylorC E`: the Taylor complexification `(E ⊕ i E, ‖·‖_T)` of a real Banach space `E`, with
  exact norm preservation `‖taylorCLM S‖ = ‖S‖` and `exists_approx_eigvec_sq_add_norm_sq`
  (assuming `SinclairSpectralRadius`, for nontrivial `E` and `S ∈ Z(E)` there are unit vectors
  `w` with `‖(S² + ‖S‖² I) w‖` arbitrarily small).
* `Hc H`: the complex Hilbert space complexification of a real Hilbert space `H`, with
  conjugation `conjHc` and `*-preserving`, norm-preserving operator complexification `opC`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace InnerProduct

universe u

section SpectralBoundary

/-- For a bounded operator `T` on a complex Banach space and `μ` on the boundary of its
spectrum, every `ε > 0` admits a unit `z` with `‖(T - μI) z‖ < ε`. -/
theorem exists_approx_eigvec_of_mem_frontier_spectrum
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : X →L[ℂ] X) {μ : ℂ} (hμ : μ ∈ frontier (spectrum ℂ T)) :
    ∀ ε > (0 : ℝ), ∃ z : X, ‖z‖ = 1 ∧ ‖(T - μ • (1 : X →L[ℂ] X)) z‖ < ε := by
  have hμ_spec : μ ∈ spectrum ℂ T := (spectrum.isClosed T).closure_subset hμ.1
  have hnot_int : μ ∉ interior (spectrum ℂ T) := hμ.2
  have hcl_res : μ ∈ closure (resolventSet ℂ T) := by
    rw [← frontier_compl] at hμ
    simpa [spectrum] using hμ.1
  intro ε hε
  -- Show `‖resolvent T lam‖` is unbounded on `resolventSet ℂ T ∩ ball μ (ε / 2)`.
  have hunb : ∃ lam ∈ resolventSet ℂ T, ‖lam - μ‖ < ε / 2 ∧
      ∃ z : X, ‖z‖ = 1 ∧ ‖(T - lam • (1 : X →L[ℂ] X)) z‖ < ε / 2 := by
    by_contra hall
    push Not at hall
    rw [Metric.mem_closure_iff] at hcl_res
    obtain ⟨lam, hlamres, hlamdist⟩ :=
      hcl_res (min (ε / 2) (ε / 4)) (lt_min (by positivity) (by positivity))
    rw [dist_comm, dist_eq_norm] at hlamdist
    have hlam1 : ‖lam - μ‖ < ε / 2 := hlamdist.trans_le (min_le_left _ _)
    have hlam2 : ‖lam - μ‖ < ε / 4 := hlamdist.trans_le (min_le_right _ _)
    have ⟨U, hU⟩ := hlamres
    have hUinv_le : ‖(U⁻¹ : (X →L[ℂ] X)ˣ).val‖ ≤ 2 / ε := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      set y : X := (U⁻¹ : (X →L[ℂ] X)ˣ).val w
      by_cases hy : y = 0
      · simp [y, hy]; positivity
      have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy
      set z : X := ((‖y‖⁻¹ : ℝ) : ℂ) • y
      have hz1 : ‖z‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hypos,
          inv_mul_cancel₀ hypos.ne']
      have hge := hall lam hlamres hlam1 z hz1
      have hTz : (T - lam • (1 : X →L[ℂ] X)) z = -(((‖y‖⁻¹ : ℝ) : ℂ) • w) := by
        have hUy : (lam • (1 : X →L[ℂ] X) - T) y = w := by
          rw [Algebra.algebraMap_eq_smul_one] at hU
          rw [← hU]
          change ((U : X →L[ℂ] X) * (U⁻¹ : (X →L[ℂ] X)ˣ).val) w = w
          rw [Units.mul_inv]; rfl
        have h1 : (T - lam • (1 : X →L[ℂ] X)) y = -w := by
          rw [← hUy]; simp [sub_eq_add_neg]
        change (T - lam • (1 : X →L[ℂ] X)) (((‖y‖⁻¹ : ℝ) : ℂ) • y) = _
        rw [map_smul, h1, smul_neg]
      rw [hTz, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos hypos] at hge
      have hmul := mul_le_mul_of_nonneg_left hge hypos.le
      rw [← mul_assoc, mul_inv_cancel₀ hypos.ne', one_mul] at hmul
      have hdiv : ‖y‖ ≤ ‖w‖ / (ε / 2) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < ε / 2)).2 (by linarith)
      calc ‖y‖ ≤ ‖w‖ / (ε / 2) := hdiv
        _ = 2 / ε * ‖w‖ := by field_simp
    set A : X →L[ℂ] X := ((lam - μ) • (1 : X →L[ℂ] X)) * (U⁻¹ : (X →L[ℂ] X)ˣ).val
    have hAn : ‖A‖ < 1 := by
      calc ‖A‖ ≤ ‖(lam - μ) • (1 : X →L[ℂ] X)‖ * ‖(U⁻¹ : (X →L[ℂ] X)ˣ).val‖ := norm_mul_le _ _
        _ ≤ ‖lam - μ‖ * (2 / ε) := by
            have h1 : ‖(lam - μ) • (1 : X →L[ℂ] X)‖ ≤ ‖lam - μ‖ := by
              rw [norm_smul]
              exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
            exact mul_le_mul h1 hUinv_le (norm_nonneg _) (norm_nonneg _)
        _ < (ε / 4) * (2 / ε) := mul_lt_mul_of_pos_right hlam2 (by positivity)
        _ = 1 / 2 := by field_simp; ring
        _ < 1 := by norm_num
    have hunit : IsUnit ((1 : X →L[ℂ] X) - A) := isUnit_one_sub_of_norm_lt_one hAn
    have hfact : μ • (1 : X →L[ℂ] X) - T = (1 - A) * (U : X →L[ℂ] X) := by
      have h1 : (1 - A) * (U : X →L[ℂ] X) = (U : X →L[ℂ] X) - (lam - μ) • (1 : X →L[ℂ] X) := by
        rw [sub_mul, one_mul]
        dsimp [A]
        rw [mul_assoc, Units.inv_mul, mul_one]
      rw [h1, hU]
      ext x; simp [sub_smul]
    have hμ_unit : IsUnit (μ • (1 : X →L[ℂ] X) - T) := by
      rw [hfact]; exact hunit.mul U.isUnit
    exact hμ_spec hμ_unit
  obtain ⟨lam, -, hlam, z, hz1, hz⟩ := hunb
  refine ⟨z, hz1, ?_⟩
  have hdiff : (T - μ • (1 : X →L[ℂ] X)) z =
      (T - lam • (1 : X →L[ℂ] X)) z + (lam - μ) • z := by
    simp [sub_smul]
  rw [hdiff]
  calc ‖(T - lam • (1 : X →L[ℂ] X)) z + (lam - μ) • z‖
      ≤ ‖(T - lam • (1 : X →L[ℂ] X)) z‖ + ‖(lam - μ) • z‖ := norm_add_le _ _
    _ = ‖(T - lam • (1 : X →L[ℂ] X)) z‖ + ‖lam - μ‖ := by rw [norm_smul, hz1, mul_one]
    _ < ε / 2 + ε / 2 := add_lt_add hz hlam
    _ = ε := add_halves ε

/-- Every Hermitian operator `H` on a complex Banach space (`exp(i t H)` isometric for all
`t : ℝ`) has purely real spectrum. -/
theorem spectrum_hermitian_im_eq_zero
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (H : X →L[ℂ] X)
    (hH : ∀ (t : ℝ) (x : X), ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H) x‖ = ‖x‖)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ H) : μ.im = 0 := by
  by_contra him
  set t : ℝ := -μ.im
  have hmul : (((t : ℂ) * Complex.I) * μ).re = μ.im ^ 2 := by
    simp [t, sq]
  have hmem : Complex.exp (((t : ℂ) * Complex.I) * μ) ∈
      spectrum ℂ (NormedSpace.exp (((t : ℂ) * Complex.I) • H)) := by
    have hne : ((t : ℂ) * Complex.I) ≠ 0 := by simp [t, him, Complex.I_ne_zero]
    have : Nontrivial (X →L[ℂ] X) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hμ (isUnit_of_subsingleton _)
    have hsm : ((t : ℂ) * Complex.I) * μ ∈ spectrum ℂ (((t : ℂ) * Complex.I) • H) := by
      have h1 := spectrum.smul_eq_smul (𝕜 := ℂ) ((t : ℂ) * Complex.I) H ⟨μ, hμ⟩
      rw [h1]
      exact ⟨μ, hμ, rfl⟩
    have h2 := spectrum.exp_mem_exp (𝕜 := ℂ) (A := X →L[ℂ] X)
      (((t : ℂ) * Complex.I) • H) hsm
    simpa [Complex.exp_eq_exp_ℂ] using h2
  have hnorm_exp_le : ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [hH t x, one_mul]
  have hle : ‖Complex.exp (((t : ℂ) * Complex.I) * μ)‖ ≤ 1 := by
    calc ‖Complex.exp (((t : ℂ) * Complex.I) * μ)‖
        ≤ ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H)‖ * ‖(1 : X →L[ℂ] X)‖ :=
          spectrum.norm_le_norm_mul_of_mem hmem
      _ ≤ 1 * 1 := mul_le_mul hnorm_exp_le ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [Complex.norm_exp, hmul] at hle
  have hgt : 1 < Real.exp (μ.im ^ 2) := Real.one_lt_exp_iff.2 (sq_pos_of_ne_zero him)
  linarith

/-- Consuming `SinclairSpectralRadius`: every Hermitian operator `H` on a nontrivial complex
Banach space admits an approximate eigenvalue in `{+‖H‖, -‖H‖}`. -/
theorem exists_approx_eigvec_hermitian_norm
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
    (hSinclair : SinclairSpectralRadius.{u})
    (H : X →L[ℂ] X)
    (hH : ∀ (t : ℝ) (x : X), ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H) x‖ = ‖x‖) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ ε > (0 : ℝ), ∃ z : X, ‖z‖ = 1 ∧ ‖(H - ((s * ‖H‖ : ℝ) : ℂ) • (1 : X →L[ℂ] X)) z‖ < ε := by
  have hne : (spectrum ℂ H).Nonempty := spectrum.nonempty H
  obtain ⟨μ, hμ_mem, hμ_norm⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty hne
  have hsr := hSinclair X H hH
  rw [hsr] at hμ_norm
  have hnorm_eq : ‖μ‖ = ‖H‖ := congrArg NNReal.toReal (ENNReal.coe_injective hμ_norm)
  have him : μ.im = 0 := spectrum_hermitian_im_eq_zero H hH hμ_mem
  have hμ_re : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [him])
  have habs : |μ.re| = ‖H‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hμ_re, hnorm_eq]
  have hfr : μ ∈ frontier (spectrum ℂ H) := by
    refine ⟨subset_closure hμ_mem, ?_⟩
    intro hint
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    have hmem' : μ + ((r / 2 : ℝ) : ℂ) * Complex.I ∈ spectrum ℂ H := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    have him' := spectrum_hermitian_im_eq_zero H hH hmem'
    simp [him] at him'
    linarith
  have hsign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ μ = ((s * ‖H‖ : ℝ) : ℂ) := by
    rcases le_or_gt 0 μ.re with hge | hlt
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [one_mul, ← habs, abs_of_nonneg hge, ← hμ_re]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [neg_one_mul, ← habs, abs_of_neg hlt, neg_neg, ← hμ_re]
  obtain ⟨s, hs, hμs⟩ := hsign
  refine ⟨s, hs, fun ε hε => ?_⟩
  rw [← hμs]
  exact exists_approx_eigvec_of_mem_frontier_spectrum H hfr ε hε

end SpectralBoundary

section TaylorComplexification

/-- Taylor complexification `E_ℂ = E ⊕ i E` with norm
`‖(u, v)‖_T = sup_θ ‖cos θ • u + sin θ • v‖`. -/
structure TaylorC (E : Type u) where
  re : E
  im : E

namespace TaylorC

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[ext] theorem ext {z w : TaylorC E} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; congr

instance : Zero (TaylorC E) := ⟨⟨0, 0⟩⟩
instance : Add (TaylorC E) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (TaylorC E) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (TaylorC E) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩

instance : AddCommGroup (TaylorC E) where
  add_assoc := fun a b c => ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add := fun a => ext (zero_add _) (zero_add _)
  add_zero := fun a => ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun a => ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm := fun a b => ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg := fun a b => ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : SMul ℂ (TaylorC E) :=
  ⟨fun c z => ⟨c.re • z.re - c.im • z.im, c.im • z.re + c.re • z.im⟩⟩

/-- Taylor norm `‖z‖_T = sup_θ ‖cos θ • z.re + sin θ • z.im‖`. -/
noncomputable def tNorm (z : TaylorC E) : ℝ :=
  ⨆ θ : ℝ, ‖Real.cos θ • z.re + Real.sin θ • z.im‖

theorem tNorm_bddAbove (z : TaylorC E) :
    BddAbove (Set.range fun θ : ℝ => ‖Real.cos θ • z.re + Real.sin θ • z.im‖) := by
  refine ⟨‖z.re‖ + ‖z.im‖, ?_⟩
  rintro _ ⟨θ, rfl⟩
  calc ‖Real.cos θ • z.re + Real.sin θ • z.im‖
      ≤ ‖Real.cos θ • z.re‖ + ‖Real.sin θ • z.im‖ := norm_add_le _ _
    _ = |Real.cos θ| * ‖z.re‖ + |Real.sin θ| * ‖z.im‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖z.re‖ + 1 * ‖z.im‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg _))
    _ = ‖z.re‖ + ‖z.im‖ := by ring

theorem norm_re_le_tNorm (z : TaylorC E) : ‖z.re‖ ≤ tNorm z := by
  unfold tNorm
  have h := le_ciSup (tNorm_bddAbove z) 0
  simpa using h

theorem norm_im_le_tNorm (z : TaylorC E) : ‖z.im‖ ≤ tNorm z := by
  unfold tNorm
  have h := le_ciSup (tNorm_bddAbove z) (Real.pi / 2)
  simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using h

theorem tNorm_le_add (z : TaylorC E) : tNorm z ≤ ‖z.re‖ + ‖z.im‖ := by
  refine ciSup_le fun θ => ?_
  calc ‖Real.cos θ • z.re + Real.sin θ • z.im‖
      ≤ ‖Real.cos θ • z.re‖ + ‖Real.sin θ • z.im‖ := norm_add_le _ _
    _ = |Real.cos θ| * ‖z.re‖ + |Real.sin θ| * ‖z.im‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖z.re‖ + 1 * ‖z.im‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg _))
    _ = ‖z.re‖ + ‖z.im‖ := by ring

theorem tNorm_nonneg (z : TaylorC E) : 0 ≤ tNorm z :=
  (norm_nonneg z.re).trans (norm_re_le_tNorm z)

theorem tNorm_zero : tNorm (0 : TaylorC E) = 0 := by
  have h0 := tNorm_le_add (0 : TaylorC E)
  change tNorm (0 : TaylorC E) ≤ ‖(0 : E)‖ + ‖(0 : E)‖ at h0
  simp only [norm_zero, add_zero] at h0
  exact le_antisymm h0 (tNorm_nonneg 0)

theorem tNorm_neg (z : TaylorC E) : tNorm (-z) = tNorm z := by
  unfold tNorm
  congr 1; ext θ
  change ‖Real.cos θ • (-z.re) + Real.sin θ • (-z.im)‖ = _
  rw [smul_neg, smul_neg, ← neg_add, norm_neg]

theorem tNorm_add_le (z w : TaylorC E) : tNorm (z + w) ≤ tNorm z + tNorm w := by
  refine ciSup_le fun θ => ?_
  have h : Real.cos θ • (z.re + w.re) + Real.sin θ • (z.im + w.im) =
      (Real.cos θ • z.re + Real.sin θ • z.im) + (Real.cos θ • w.re + Real.sin θ • w.im) := by
    simp only [smul_add]; abel
  change ‖Real.cos θ • (z.re + w.re) + Real.sin θ • (z.im + w.im)‖ ≤ _
  rw [h]
  exact (norm_add_le _ _).trans
    (add_le_add (le_ciSup (tNorm_bddAbove z) θ) (le_ciSup (tNorm_bddAbove w) θ))

theorem tNorm_smul (c : ℂ) (z : TaylorC E) : tNorm (c • z) = ‖c‖ * tNorm z := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (0 : ℂ) • z = 0 := ext
      (by change (0 : ℝ) • z.re - (0 : ℝ) • z.im = 0; simp)
      (by change (0 : ℝ) • z.re + (0 : ℝ) • z.im = 0; simp)
    rw [h0, tNorm_zero, norm_zero, zero_mul]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  set φ : ℝ := Complex.arg c
  have hcre : c.re = ‖c‖ * Real.cos φ := (Complex.norm_mul_cos_arg c).symm
  have hcim : c.im = ‖c‖ * Real.sin φ := (Complex.norm_mul_sin_arg c).symm
  have hrot : ∀ θ : ℝ,
      Real.cos θ • (c • z).re + Real.sin θ • (c • z).im =
        ‖c‖ • (Real.cos (θ - φ) • z.re + Real.sin (θ - φ) • z.im) := fun θ => by
    change Real.cos θ • (c.re • z.re - c.im • z.im) +
        Real.sin θ • (c.im • z.re + c.re • z.im) = _
    rw [hcre, hcim, Real.cos_sub, Real.sin_sub]
    simp only [smul_sub, smul_add, smul_smul, add_smul, sub_smul]
    module
  apply le_antisymm
  · refine ciSup_le fun θ => ?_
    rw [hrot θ, norm_smul, Real.norm_of_nonneg hcpos.le]
    exact mul_le_mul_of_nonneg_left (le_ciSup (tNorm_bddAbove z) (θ - φ)) hcpos.le
  · rw [← le_div_iff₀' hcpos]
    refine ciSup_le fun ψ => ?_
    rw [le_div_iff₀' hcpos]
    have h1 := le_ciSup (tNorm_bddAbove (c • z)) (ψ + φ)
    rw [hrot (ψ + φ), add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hcpos.le] at h1
    exact h1

noncomputable instance : Norm (TaylorC E) := ⟨tNorm⟩

noncomputable instance : NormedAddCommGroup (TaylorC E) where
  dist z w := tNorm (z - w)
  dist_self z := by rw [sub_self]; exact tNorm_zero
  dist_comm z w := by rw [← neg_sub, tNorm_neg]
  dist_triangle a b c := by
    have : a - c = (a - b) + (b - c) := by abel
    rw [this]; exact tNorm_add_le _ _
  eq_of_dist_eq_zero {z w} h := by
    have hre : ‖(z - w).re‖ = 0 := le_antisymm (h ▸ norm_re_le_tNorm (z - w)) (norm_nonneg _)
    have him : ‖(z - w).im‖ = 0 := le_antisymm (h ▸ norm_im_le_tNorm (z - w)) (norm_nonneg _)
    exact ext (sub_eq_zero.1 (norm_eq_zero.1 hre)) (sub_eq_zero.1 (norm_eq_zero.1 him))
  dist_eq z w := by
    have : -z + w = -(z - w) := by abel
    rw [this]
    change tNorm (z - w) = tNorm (-(z - w))
    rw [tNorm_neg]

noncomputable instance : NormedSpace ℂ (TaylorC E) where
  one_smul := fun z => ext (by change (1 : ℝ) • z.re - (0 : ℝ) • z.im = z.re; simp)
    (by change (0 : ℝ) • z.re + (1 : ℝ) • z.im = z.im; simp)
  mul_smul := fun a b z => ext
    (by change (a * b).re • z.re - (a * b).im • z.im =
          a.re • (b.re • z.re - b.im • z.im) - a.im • (b.im • z.re + b.re • z.im)
        rw [Complex.mul_re, Complex.mul_im]
        simp only [sub_smul, add_smul, smul_sub, smul_add, smul_smul]; module)
    (by change (a * b).im • z.re + (a * b).re • z.im =
          a.im • (b.re • z.re - b.im • z.im) + a.re • (b.im • z.re + b.re • z.im)
        rw [Complex.mul_re, Complex.mul_im]
        simp only [sub_smul, add_smul, smul_sub, smul_add, smul_smul]; module)
  smul_zero := fun c => ext (by change c.re • (0 : E) - c.im • (0 : E) = 0; simp)
    (by change c.im • (0 : E) + c.re • (0 : E) = 0; simp)
  smul_add := fun c z w => ext
    (by change c.re • (z.re + w.re) - c.im • (z.im + w.im) =
          (c.re • z.re - c.im • z.im) + (c.re • w.re - c.im • w.im)
        simp only [smul_add]; abel)
    (by change c.im • (z.re + w.re) + c.re • (z.im + w.im) =
          (c.im • z.re + c.re • z.im) + (c.im • w.re + c.re • w.im)
        simp only [smul_add]; abel)
  add_smul := fun a b z => ext
    (by change (a.re + b.re) • z.re - (a.im + b.im) • z.im =
          (a.re • z.re - a.im • z.im) + (b.re • z.re - b.im • z.im)
        simp only [add_smul]; abel)
    (by change (a.im + b.im) • z.re + (a.re + b.re) • z.im =
          (a.im • z.re + a.re • z.im) + (b.im • z.re + b.re • z.im)
        simp only [add_smul]; abel)
  zero_smul := fun z => ext (by change (0 : ℝ) • z.re - (0 : ℝ) • z.im = 0; simp)
    (by change (0 : ℝ) • z.re + (0 : ℝ) • z.im = 0; simp)
  norm_smul_le c z := (tNorm_smul c z).le

theorem norm_re_le (z : TaylorC E) : ‖z.re‖ ≤ ‖z‖ := norm_re_le_tNorm z
theorem norm_im_le (z : TaylorC E) : ‖z.im‖ ≤ ‖z‖ := norm_im_le_tNorm z
theorem norm_le_add (z : TaylorC E) : ‖z‖ ≤ ‖z.re‖ + ‖z.im‖ := tNorm_le_add z

instance [CompleteSpace E] : CompleteSpace (TaylorC E) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have hre : CauchySeq fun n => (u n).re := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have hd := hN m hm n hn
      rw [dist_eq_norm] at hd ⊢
      exact (norm_re_le (u m - u n)).trans_lt hd
    have him : CauchySeq fun n => (u n).im := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have hd := hN m hm n hn
      rw [dist_eq_norm] at hd ⊢
      exact (norm_im_le (u m - u n)).trans_lt hd
    obtain ⟨xr, hxr⟩ := cauchySeq_tendsto_of_complete hre
    obtain ⟨xi, hxi⟩ := cauchySeq_tendsto_of_complete him
    refine ⟨⟨xr, xi⟩, ?_⟩
    rw [Metric.tendsto_atTop] at hxr hxi ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hxr (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hxi (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 : ‖(u n).re - xr‖ < ε / 2 := by
      rw [← dist_eq_norm]; exact hN₁ n (le_of_max_le_left hn)
    have h2 : ‖(u n).im - xi‖ < ε / 2 := by
      rw [← dist_eq_norm]; exact hN₂ n (le_of_max_le_right hn)
    rw [dist_eq_norm]
    calc ‖u n - ⟨xr, xi⟩‖ ≤ ‖(u n).re - xr‖ + ‖(u n).im - xi‖ := norm_le_add (u n - ⟨xr, xi⟩)
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

/-- Complexification of a real bounded operator `S : E →L[ℝ] E` on `TaylorC E`. -/
noncomputable def taylorCLM (S : E →L[ℝ] E) : TaylorC E →L[ℂ] TaylorC E :=
  LinearMap.mkContinuous
    { toFun := fun z => ⟨S z.re, S z.im⟩
      map_add' := fun z w => ext (map_add S _ _) (map_add S _ _)
      map_smul' := fun c z => ext
        (by change S (c.re • z.re - c.im • z.im) = c.re • S z.re - c.im • S z.im
            simp [map_sub, map_smul])
        (by change S (c.im • z.re + c.re • z.im) = c.im • S z.re + c.re • S z.im
            simp [map_add, map_smul]) }
    ‖S‖ fun z => by
      change tNorm ⟨S z.re, S z.im⟩ ≤ ‖S‖ * tNorm z
      refine ciSup_le fun θ => ?_
      have h : Real.cos θ • S z.re + Real.sin θ • S z.im =
          S (Real.cos θ • z.re + Real.sin θ • z.im) := by simp [map_add, map_smul]
      rw [h]
      exact (S.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (le_ciSup (tNorm_bddAbove z) θ) (norm_nonneg S))

theorem taylorCLM_norm_eq (S : E →L[ℝ] E) : ‖taylorCLM S‖ = ‖S‖ := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg S) _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have hz : ‖(⟨x, 0⟩ : TaylorC E)‖ = ‖x‖ := by
      change tNorm ⟨x, 0⟩ = ‖x‖
      exact le_antisymm ((tNorm_le_add _).trans (by simp)) (norm_re_le_tNorm ⟨x, 0⟩)
    have hSz : ‖taylorCLM S ⟨x, 0⟩‖ = ‖S x‖ := by
      change tNorm ⟨S x, S 0⟩ = ‖S x‖
      exact le_antisymm ((tNorm_le_add _).trans (by simp)) (norm_re_le_tNorm ⟨S x, S 0⟩)
    rw [← hSz, ← hz]
    exact (taylorCLM S).le_opNorm ⟨x, 0⟩

theorem taylorCLM_mul (S T : E →L[ℝ] E) : taylorCLM (S * T) = taylorCLM S * taylorCLM T := by
  ext z <;> rfl

theorem taylorCLM_pow (S : E →L[ℝ] E) (k : ℕ) : taylorCLM (S ^ k) = (taylorCLM S) ^ k := by
  induction k with
  | zero => ext z <;> rfl
  | succ k ih => rw [pow_succ, pow_succ, taylorCLM_mul, ih]

/-- For `S ∈ Z(E)`, `H = -i S_ℂ` is Hermitian on `TaylorC E`. -/
theorem hermitian_neg_I_smul_taylorCLM [CompleteSpace E] {S : E →L[ℝ] E}
    (hS : IsExpSkewHermitian S) :
    ∀ (t : ℝ) (z : TaylorC E),
      ‖NormedSpace.exp (((t : ℂ) * Complex.I) • ((-Complex.I) • taylorCLM S)) z‖ = ‖z‖ := by
  intro t z
  have hsmul : ((t : ℂ) * Complex.I) • ((-Complex.I) • taylorCLM S) = (t : ℂ) • taylorCLM S := by
    rw [smul_smul]; congr 1
    calc (t : ℂ) * Complex.I * -Complex.I = -((t : ℂ) * (Complex.I * Complex.I)) := by ring
      _ = (t : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [hsmul]
  have hsmul_t : (t : ℂ) • taylorCLM S = taylorCLM (t • S) := by
    ext q
    · change (t : ℂ).re • S q.re - (t : ℂ).im • S q.im = t • S q.re
      simp
    · change (t : ℂ).im • S q.re + (t : ℂ).re • S q.im = t • S q.im
      simp
  -- `exp((t : ℂ) • taylorCLM S) = taylorCLM (exp(t • S))`.
  have hexp_eq : NormedSpace.exp ((t : ℂ) • taylorCLM S) = taylorCLM (NormedSpace.exp (t • S)) := by
    have hHasR : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • S) ^ k)
        (NormedSpace.exp (t • S)) := by
      simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • S)
    have hHasC : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • ((t : ℂ) • taylorCLM S) ^ k)
        (NormedSpace.exp ((t : ℂ) • taylorCLM S)) := by
      simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) ((t : ℂ) • taylorCLM S)
    have hre_cont : Continuous fun q : TaylorC E => q.re :=
      Metric.continuous_iff.2 fun q ε hε => ⟨ε, hε, fun p hp => by
        rw [dist_eq_norm] at hp ⊢
        exact (norm_re_le (p - q)).trans_lt hp⟩
    have him_cont : Continuous fun q : TaylorC E => q.im :=
      Metric.continuous_iff.2 fun q ε hε => ⟨ε, hε, fun p hp => by
        rw [dist_eq_norm] at hp ⊢
        exact (norm_im_le (p - q)).trans_lt hp⟩
    ext w
    · have h1 := hHasR.map (AddMonoidHom.mk' (fun A : E →L[ℝ] E => A w.re) (fun _ _ => rfl))
        (ContinuousLinearMap.apply ℝ E w.re).continuous
      have h2 := hHasC.map (AddMonoidHom.mk' (fun B : TaylorC E →L[ℂ] TaylorC E => (B w).re)
        (fun _ _ => rfl)) (hre_cont.comp (ContinuousLinearMap.apply ℂ (TaylorC E) w).continuous)
      refine h2.unique (h1.congr_fun fun k => ?_)
      have hpow : ((t : ℂ) • taylorCLM S) ^ k = taylorCLM ((t • S) ^ k) := by
        rw [hsmul_t, ← taylorCLM_pow]
      change (((k.factorial : ℂ)⁻¹ • ((t : ℂ) • taylorCLM S) ^ k) w).re =
        (((k.factorial : ℝ)⁻¹ • (t • S) ^ k) w.re)
      rw [hpow]
      change (((k.factorial : ℂ)⁻¹).re • ((t • S) ^ k) w.re -
          ((k.factorial : ℂ)⁻¹).im • ((t • S) ^ k) w.im) = _
      have hcf : ((k.factorial : ℂ)⁻¹) = (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcf, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]; rfl
    · have h1 := hHasR.map (AddMonoidHom.mk' (fun A : E →L[ℝ] E => A w.im) (fun _ _ => rfl))
        (ContinuousLinearMap.apply ℝ E w.im).continuous
      have h2 := hHasC.map (AddMonoidHom.mk' (fun B : TaylorC E →L[ℂ] TaylorC E => (B w).im)
        (fun _ _ => rfl)) (him_cont.comp (ContinuousLinearMap.apply ℂ (TaylorC E) w).continuous)
      refine h2.unique (h1.congr_fun fun k => ?_)
      have hpow : ((t : ℂ) • taylorCLM S) ^ k = taylorCLM ((t • S) ^ k) := by
        rw [hsmul_t, ← taylorCLM_pow]
      change (((k.factorial : ℂ)⁻¹ • ((t : ℂ) • taylorCLM S) ^ k) w).im =
        (((k.factorial : ℝ)⁻¹ • (t • S) ^ k) w.im)
      rw [hpow]
      change (((k.factorial : ℂ)⁻¹).im • ((t • S) ^ k) w.re +
          ((k.factorial : ℂ)⁻¹).re • ((t • S) ^ k) w.im) = _
      have hcf : ((k.factorial : ℂ)⁻¹) = (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcf, Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add]; rfl
  rw [hexp_eq]
  change tNorm ⟨NormedSpace.exp (t • S) z.re, NormedSpace.exp (t • S) z.im⟩ = tNorm z
  unfold tNorm
  congr 1; ext θ
  have hlin : Real.cos θ • NormedSpace.exp (t • S) z.re +
      Real.sin θ • NormedSpace.exp (t • S) z.im =
      NormedSpace.exp (t • S) (Real.cos θ • z.re + Real.sin θ • z.im) := by
    simp [map_add, map_smul]
  rw [hlin, hS t _]

/-- **A4.1(3) Sinclair spectral-norm approximate eigenvector:** for every `S ∈ Z(E)` on a
nontrivial complete real Banach space `E`, there are unit vectors `w ∈ S_E` with
`‖(S² + ‖S‖² I) w‖` arbitrarily small (consuming `SinclairSpectralRadius`). -/
theorem exists_approx_eigvec_sq_add_norm_sq [CompleteSpace E] [Nontrivial E]
    (hSinclair : SinclairSpectralRadius.{u}) {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) :
    ∀ ε > (0 : ℝ), ∃ w : E, ‖w‖ = 1 ∧ ‖(S * S + (‖S‖ ^ 2 : ℝ) • (1 : E →L[ℝ] E)) w‖ < ε := by
  have : Nontrivial (TaylorC E) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨⟨x, 0⟩, 0, fun h => hx (congrArg TaylorC.re h)⟩⟩
  let H : TaylorC E →L[ℂ] TaylorC E := (-Complex.I) • taylorCLM S
  have hH := hermitian_neg_I_smul_taylorCLM hS
  have hHnorm : ‖H‖ = ‖S‖ := by
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, taylorCLM_norm_eq]
  obtain ⟨s, hs, happrox⟩ := exists_approx_eigvec_hermitian_norm hSinclair H hH
  intro ε hε
  set M : ℝ := ‖H‖ + ‖H‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨z, hz1, hz⟩ := happrox (ε / (2 * M)) (by positivity)
  -- `(H + s‖H‖)(H - s‖H‖) z = (H² - ‖H‖² I) z = -(S² + ‖S‖² I)_ℂ z`.
  have hsq : (H + ((s * ‖H‖ : ℝ) : ℂ) • 1) ((H - ((s * ‖H‖ : ℝ) : ℂ) • 1) z) =
      -(taylorCLM (S * S + (‖S‖ ^ 2 : ℝ) • (1 : E →L[ℝ] E)) z) := by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hH2 : H * H = -(taylorCLM (S * S)) := by
      simp only [H, smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg, Complex.I_mul_I,
        taylorCLM_mul, neg_one_smul]
    have hcomb : (H + ((s * ‖H‖ : ℝ) : ℂ) • (1 : TaylorC E →L[ℂ] TaylorC E)) *
          (H - ((s * ‖H‖ : ℝ) : ℂ) • (1 : TaylorC E →L[ℂ] TaylorC E)) =
        H * H - ((‖S‖ ^ 2 : ℝ) : ℂ) • (1 : TaylorC E →L[ℂ] TaylorC E) := by
      have hc : ((s * ‖H‖ : ℝ) : ℂ) * ((s * ‖H‖ : ℝ) : ℂ) = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hHnorm,
          show s * ‖S‖ * (s * ‖S‖) = s ^ 2 * ‖S‖ ^ 2 by ring, hs2, one_mul]
      rw [add_mul, mul_sub, mul_sub]
      simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_smul, hc]
      abel
    change ((H + ((s * ‖H‖ : ℝ) : ℂ) • 1) * (H - ((s * ‖H‖ : ℝ) : ℂ) • 1)) z = _
    rw [hcomb, hH2]
    ext
    · change -(S (S z.re)) - (((‖S‖ ^ 2 : ℝ) : ℂ).re • z.re - ((‖S‖ ^ 2 : ℝ) : ℂ).im • z.im) =
        -(S (S z.re) + ‖S‖ ^ 2 • z.re)
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
      abel
    · change -(S (S z.im)) - (((‖S‖ ^ 2 : ℝ) : ℂ).im • z.re + ((‖S‖ ^ 2 : ℝ) : ℂ).re • z.im) =
        -(S (S z.im) + ‖S‖ ^ 2 • z.im)
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add]
      abel
  have hnorm_fac : ‖H + ((s * ‖H‖ : ℝ) : ℂ) • (1 : TaylorC E →L[ℂ] TaylorC E)‖ ≤ M := by
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    calc _ ≤ ‖H‖ + ‖((s * ‖H‖ : ℝ) : ℂ) • (1 : TaylorC E →L[ℂ] TaylorC E)‖ := norm_add_le _ _
      _ ≤ ‖H‖ + |s * ‖H‖| * 1 := by
          gcongr
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
      _ = ‖H‖ + ‖H‖ := by rw [abs_mul, hsabs, abs_norm]; ring
      _ ≤ M := by dsimp [M]; linarith
  have hA_z : ‖taylorCLM (S * S + (‖S‖ ^ 2 : ℝ) • (1 : E →L[ℝ] E)) z‖ < ε / 2 := by
    rw [← norm_neg, ← hsq]
    calc ‖(H + ((s * ‖H‖ : ℝ) : ℂ) • 1) ((H - ((s * ‖H‖ : ℝ) : ℂ) • 1) z)‖
        ≤ ‖H + ((s * ‖H‖ : ℝ) : ℂ) • (1 : TaylorC E →L[ℂ] TaylorC E)‖ *
            ‖(H - ((s * ‖H‖ : ℝ) : ℂ) • 1) z‖ := (H + _).le_opNorm _
      _ ≤ M * ‖(H - ((s * ‖H‖ : ℝ) : ℂ) • 1) z‖ := mul_le_mul_of_nonneg_right hnorm_fac (norm_nonneg _)
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hz hM
      _ = ε / 2 := by field_simp [hM.ne']
  -- Since `1 = ‖z‖_T ≤ ‖z.re‖ + ‖z.im‖`, one of `z.re`, `z.im` has norm `≥ 1/2`.
  have hsum : 1 ≤ ‖z.re‖ + ‖z.im‖ := by
    have := tNorm_le_add z; change tNorm z = 1 at hz1; linarith
  set A : E →L[ℝ] E := S * S + (‖S‖ ^ 2 : ℝ) • 1
  by_cases hre : (1 / 2 : ℝ) ≤ ‖z.re‖
  · have hpos : 0 < ‖z.re‖ := by linarith
    refine ⟨‖z.re‖⁻¹ • z.re, by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'], ?_⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    have h1 : ‖A z.re‖ < ε / 2 := (norm_re_le_tNorm (taylorCLM A z)).trans_lt hA_z
    have hinv : ‖z.re‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]; linarith
    calc ‖z.re‖⁻¹ * ‖A z.re‖ ≤ 2 * ‖A z.re‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ < 2 * (ε / 2) := by linarith
      _ = ε := by ring
  · have him : (1 / 2 : ℝ) ≤ ‖z.im‖ := by linarith
    have hpos : 0 < ‖z.im‖ := by linarith
    refine ⟨‖z.im‖⁻¹ • z.im, by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'], ?_⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    have h1 : ‖A z.im‖ < ε / 2 := (norm_im_le_tNorm (taylorCLM A z)).trans_lt hA_z
    have hinv : ‖z.im‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2)]; linarith
    calc ‖z.im‖⁻¹ * ‖A z.im‖ ≤ 2 * ‖A z.im‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ < 2 * (ε / 2) := by linarith
      _ = ε := by ring

end TaylorC

end TaylorComplexification

section HilbertComplexification

/-- Complex Hilbert space complexification `H_ℂ = H ⊕ i H` of a real Hilbert space `H`. -/
structure Hc (H : Type u) where
  re : H
  im : H

namespace Hc

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
@[ext] theorem ext {z w : Hc H} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; congr

instance : Zero (Hc H) := ⟨⟨0, 0⟩⟩
instance : Add (Hc H) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (Hc H) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (Hc H) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩

omit [InnerProductSpace ℝ H] in @[simp] theorem zero_re : (0 : Hc H).re = 0 := rfl
omit [InnerProductSpace ℝ H] in @[simp] theorem zero_im : (0 : Hc H).im = 0 := rfl
omit [InnerProductSpace ℝ H] in @[simp] theorem add_re (z w : Hc H) : (z + w).re = z.re + w.re := rfl
omit [InnerProductSpace ℝ H] in @[simp] theorem add_im (z w : Hc H) : (z + w).im = z.im + w.im := rfl
omit [InnerProductSpace ℝ H] in @[simp] theorem neg_re (z : Hc H) : (-z).re = -z.re := rfl
omit [InnerProductSpace ℝ H] in @[simp] theorem neg_im (z : Hc H) : (-z).im = -z.im := rfl
omit [InnerProductSpace ℝ H] in @[simp] theorem sub_re (z w : Hc H) : (z - w).re = z.re - w.re := rfl
omit [InnerProductSpace ℝ H] in @[simp] theorem sub_im (z w : Hc H) : (z - w).im = z.im - w.im := rfl

instance : AddCommGroup (Hc H) where
  add_assoc := fun a b c => ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add := fun a => ext (zero_add _) (zero_add _)
  add_zero := fun a => ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun a => ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm := fun a b => ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg := fun a b => ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : SMul ℂ (Hc H) :=
  ⟨fun c z => ⟨c.re • z.re - c.im • z.im, c.im • z.re + c.re • z.im⟩⟩

theorem smul_def (c : ℂ) (z : Hc H) :
    c • z = ⟨c.re • z.re - c.im • z.im, c.im • z.re + c.re • z.im⟩ := rfl

/-- Hilbert norm `‖(u, v)‖ = √(‖u‖² + ‖v‖²)` on `Hc H`. -/
noncomputable def cNorm (z : Hc H) : ℝ :=
  Real.sqrt (‖z.re‖ ^ 2 + ‖z.im‖ ^ 2)

omit [InnerProductSpace ℝ H] in
theorem cNorm_nonneg (z : Hc H) : 0 ≤ cNorm z := Real.sqrt_nonneg _

omit [InnerProductSpace ℝ H] in
theorem cNorm_sq (z : Hc H) : cNorm z ^ 2 = ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

omit [InnerProductSpace ℝ H] in
theorem cNorm_zero : cNorm (0 : Hc H) = 0 := by
  change Real.sqrt (‖(0 : H)‖ ^ 2 + ‖(0 : H)‖ ^ 2) = 0
  simp

omit [InnerProductSpace ℝ H] in
theorem cNorm_neg (z : Hc H) : cNorm (-z) = cNorm z := by
  change Real.sqrt (‖-z.re‖ ^ 2 + ‖-z.im‖ ^ 2) = Real.sqrt (‖z.re‖ ^ 2 + ‖z.im‖ ^ 2)
  simp

theorem cNorm_add_le (z w : Hc H) : cNorm (z + w) ≤ cNorm z + cNorm w := by
  have hsq : cNorm (z + w) ^ 2 ≤ (cNorm z + cNorm w) ^ 2 := by
    rw [cNorm_sq, add_sq, cNorm_sq, cNorm_sq]
    change ‖z.re + w.re‖ ^ 2 + ‖z.im + w.im‖ ^ 2 ≤ _
    rw [norm_add_sq_real, norm_add_sq_real]
    have hcs1 : ⟪z.re, w.re⟫_ℝ ≤ ‖z.re‖ * ‖w.re‖ := real_inner_le_norm _ _
    have hcs2 : ⟪z.im, w.im⟫_ℝ ≤ ‖z.im‖ * ‖w.im‖ := real_inner_le_norm _ _
    have hprod : ‖z.re‖ * ‖w.re‖ + ‖z.im‖ * ‖w.im‖ ≤ cNorm z * cNorm w := by
      have h1 : (‖z.re‖ * ‖w.re‖ + ‖z.im‖ * ‖w.im‖) ^ 2 ≤ (cNorm z * cNorm w) ^ 2 := by
        rw [mul_pow, cNorm_sq, cNorm_sq]
        nlinarith [sq_nonneg (‖z.re‖ * ‖w.im‖ - ‖z.im‖ * ‖w.re‖)]
      exact (sq_le_sq₀ (by positivity) (mul_nonneg (cNorm_nonneg _) (cNorm_nonneg _))).1 h1
    linarith
  exact (sq_le_sq₀ (cNorm_nonneg _) (add_nonneg (cNorm_nonneg _) (cNorm_nonneg _))).1 hsq

theorem cNorm_smul (c : ℂ) (z : Hc H) : cNorm (c • z) = ‖c‖ * cNorm z := by
  have hsq : cNorm (c • z) ^ 2 = (‖c‖ * cNorm z) ^ 2 := by
    rw [cNorm_sq, mul_pow, cNorm_sq]
    change ‖c.re • z.re - c.im • z.im‖ ^ 2 + ‖c.im • z.re + c.re • z.im‖ ^ 2 = _
    rw [norm_sub_sq_real, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    have hcn : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hcn]; ring
  exact (sq_eq_sq₀ (cNorm_nonneg _) (mul_nonneg (norm_nonneg c) (cNorm_nonneg z))).1 hsq

noncomputable instance : Norm (Hc H) := ⟨cNorm⟩

noncomputable instance : NormedAddCommGroup (Hc H) where
  dist z w := cNorm (z - w)
  dist_self z := by rw [sub_self]; exact cNorm_zero
  dist_comm z w := by rw [← neg_sub, cNorm_neg]
  dist_triangle a b c := by
    have : a - c = (a - b) + (b - c) := by abel
    rw [this]; exact cNorm_add_le _ _
  eq_of_dist_eq_zero {z w} h := by
    have hsq : ‖z.re - w.re‖ ^ 2 + ‖z.im - w.im‖ ^ 2 = 0 := by
      have h1 := cNorm_sq (z - w)
      change cNorm (z - w) ^ 2 = ‖z.re - w.re‖ ^ 2 + ‖z.im - w.im‖ ^ 2 at h1
      rw [h, zero_pow two_ne_zero] at h1
      exact h1.symm
    have h1 : ‖z.re - w.re‖ = 0 :=
      sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖z.re - w.re‖, sq_nonneg ‖z.im - w.im‖])
    have h2 : ‖z.im - w.im‖ = 0 :=
      sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖z.re - w.re‖, sq_nonneg ‖z.im - w.im‖])
    exact ext (sub_eq_zero.1 (norm_eq_zero.1 h1)) (sub_eq_zero.1 (norm_eq_zero.1 h2))
  dist_eq z w := by
    have : -z + w = -(z - w) := by abel
    rw [this]
    change cNorm (z - w) = cNorm (-(z - w))
    rw [cNorm_neg]

noncomputable instance : NormedSpace ℂ (Hc H) where
  one_smul := fun z => ext (by change (1 : ℝ) • z.re - (0 : ℝ) • z.im = z.re; simp)
    (by change (0 : ℝ) • z.re + (1 : ℝ) • z.im = z.im; simp)
  mul_smul := fun a b z => ext
    (by change (a * b).re • z.re - (a * b).im • z.im =
          a.re • (b.re • z.re - b.im • z.im) - a.im • (b.im • z.re + b.re • z.im)
        rw [Complex.mul_re, Complex.mul_im]
        simp only [sub_smul, add_smul, smul_sub, smul_add, smul_smul]; module)
    (by change (a * b).im • z.re + (a * b).re • z.im =
          a.im • (b.re • z.re - b.im • z.im) + a.re • (b.im • z.re + b.re • z.im)
        rw [Complex.mul_re, Complex.mul_im]
        simp only [sub_smul, add_smul, smul_sub, smul_add, smul_smul]; module)
  smul_zero := fun c => ext (by change c.re • (0 : H) - c.im • (0 : H) = 0; simp)
    (by change c.im • (0 : H) + c.re • (0 : H) = 0; simp)
  smul_add := fun c z w => ext
    (by change c.re • (z.re + w.re) - c.im • (z.im + w.im) =
          (c.re • z.re - c.im • z.im) + (c.re • w.re - c.im • w.im)
        simp only [smul_add]; abel)
    (by change c.im • (z.re + w.re) + c.re • (z.im + w.im) =
          (c.im • z.re + c.re • z.im) + (c.im • w.re + c.re • w.im)
        simp only [smul_add]; abel)
  add_smul := fun a b z => ext
    (by change (a.re + b.re) • z.re - (a.im + b.im) • z.im =
          (a.re • z.re - a.im • z.im) + (b.re • z.re - b.im • z.im)
        simp only [add_smul]; abel)
    (by change (a.im + b.im) • z.re + (a.re + b.re) • z.im =
          (a.im • z.re + a.re • z.im) + (b.im • z.re + b.re • z.im)
        simp only [add_smul]; abel)
  zero_smul := fun z => ext (by change (0 : ℝ) • z.re - (0 : ℝ) • z.im = 0; simp)
    (by change (0 : ℝ) • z.re + (0 : ℝ) • z.im = 0; simp)
  norm_smul_le c z := (cNorm_smul c z).le

/-- Sesquilinear inner product (conjugate-linear in the first slot, linear in the second). -/
noncomputable def cInner (z w : Hc H) : ℂ :=
  ⟨⟪z.re, w.re⟫_ℝ + ⟪z.im, w.im⟫_ℝ, ⟪z.re, w.im⟫_ℝ - ⟪z.im, w.re⟫_ℝ⟩

noncomputable instance : InnerProductSpace ℂ (Hc H) where
  toNormedSpace := inferInstance
  inner := cInner
  norm_sq_eq_re_inner z := by
    change cNorm z ^ 2 = (cInner z z).re
    rw [cNorm_sq]; simp [cInner]
  conj_inner_symm := fun z w => by
    apply Complex.ext
    · change ⟪w.re, z.re⟫_ℝ + ⟪w.im, z.im⟫_ℝ = ⟪z.re, w.re⟫_ℝ + ⟪z.im, w.im⟫_ℝ
      rw [real_inner_comm w.re, real_inner_comm w.im]
    · change -(⟪w.re, z.im⟫_ℝ - ⟪w.im, z.re⟫_ℝ) = ⟪z.re, w.im⟫_ℝ - ⟪z.im, w.re⟫_ℝ
      rw [real_inner_comm w.re, real_inner_comm w.im]; ring
  add_left := fun x y z => by
    apply Complex.ext
    · change ⟪x.re + y.re, z.re⟫_ℝ + ⟪x.im + y.im, z.im⟫_ℝ =
        (⟪x.re, z.re⟫_ℝ + ⟪x.im, z.im⟫_ℝ) + (⟪y.re, z.re⟫_ℝ + ⟪y.im, z.im⟫_ℝ)
      simp only [inner_add_left]; ring
    · change ⟪x.re + y.re, z.im⟫_ℝ - ⟪x.im + y.im, z.re⟫_ℝ =
        (⟪x.re, z.im⟫_ℝ - ⟪x.im, z.re⟫_ℝ) + (⟪y.re, z.im⟫_ℝ - ⟪y.im, z.re⟫_ℝ)
      simp only [inner_add_left]; ring
  smul_left := fun x y c => by
    apply Complex.ext
    · simp only [cInner, Complex.mul_re, starRingEnd_apply]
      change ⟪c.re • x.re - c.im • x.im, y.re⟫_ℝ + ⟪c.im • x.re + c.re • x.im, y.im⟫_ℝ =
        c.re * (⟪x.re, y.re⟫_ℝ + ⟪x.im, y.im⟫_ℝ) - (-c.im) * (⟪x.re, y.im⟫_ℝ - ⟪x.im, y.re⟫_ℝ)
      simp only [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
    · simp only [cInner, Complex.mul_im, starRingEnd_apply]
      change ⟪c.re • x.re - c.im • x.im, y.im⟫_ℝ - ⟪c.im • x.re + c.re • x.im, y.re⟫_ℝ =
        c.re * (⟪x.re, y.im⟫_ℝ - ⟪x.im, y.re⟫_ℝ) + (-c.im) * (⟪x.re, y.re⟫_ℝ + ⟪x.im, y.im⟫_ℝ)
      simp only [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring

omit [InnerProductSpace ℝ H] in
theorem norm_sq_eq (z : Hc H) : ‖z‖ ^ 2 = ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 :=
  cNorm_sq z

instance [CompleteSpace H] : CompleteSpace (Hc H) :=
  UniformSpace.complete_of_cauchySeq_tendsto fun u hu => by
    have hle_re : ∀ z : Hc H, ‖z.re‖ ≤ ‖z‖ := fun z => by
      have h := norm_sq_eq z; nlinarith [norm_nonneg z, norm_nonneg z.re, sq_nonneg ‖z.im‖]
    have hle_im : ∀ z : Hc H, ‖z.im‖ ≤ ‖z‖ := fun z => by
      have h := norm_sq_eq z; nlinarith [norm_nonneg z, norm_nonneg z.im, sq_nonneg ‖z.re‖]
    have hre : CauchySeq fun n => (u n).re := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn => by
        rw [dist_eq_norm]
        have hd := hN m hm n hn; rw [dist_eq_norm] at hd
        exact (hle_re (u m - u n)).trans_lt hd⟩
    have him : CauchySeq fun n => (u n).im := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn => by
        rw [dist_eq_norm]
        have hd := hN m hm n hn; rw [dist_eq_norm] at hd
        exact (hle_im (u m - u n)).trans_lt hd⟩
    obtain ⟨xr, hxr⟩ := cauchySeq_tendsto_of_complete hre
    obtain ⟨xi, hxi⟩ := cauchySeq_tendsto_of_complete him
    refine ⟨⟨xr, xi⟩, ?_⟩
    rw [Metric.tendsto_atTop] at hxr hxi ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hxr (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hxi (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 : ‖(u n).re - xr‖ < ε / 2 := by
      rw [← dist_eq_norm]; exact hN₁ n (le_of_max_le_left hn)
    have h2 : ‖(u n).im - xi‖ < ε / 2 := by
      rw [← dist_eq_norm]; exact hN₂ n (le_of_max_le_right hn)
    have hsq : dist (u n) ⟨xr, xi⟩ ^ 2 = ‖(u n).re - xr‖ ^ 2 + ‖(u n).im - xi‖ ^ 2 := by
      rw [dist_eq_norm]; exact norm_sq_eq (u n - ⟨xr, xi⟩)
    have hlt : ‖(u n).re - xr‖ ^ 2 + ‖(u n).im - xi‖ ^ 2 < ε ^ 2 := by
      nlinarith [norm_nonneg ((u n).re - xr), norm_nonneg ((u n).im - xi)]
    nlinarith [dist_nonneg (x := u n) (y := ⟨xr, xi⟩)]

/-- Complex conjugation involution `conjHc (u, v) = (u, -v)` on `Hc H`. -/
def conjHc (z : Hc H) : Hc H := ⟨z.re, -z.im⟩

omit [InnerProductSpace ℝ H] in
theorem conjHc_conjHc (z : Hc H) : conjHc (conjHc z) = z := ext rfl (neg_neg _)

theorem norm_conjHc (z : Hc H) : ‖conjHc z‖ = ‖z‖ := by
  have h1 := norm_sq_eq (conjHc z)
  have h2 := norm_sq_eq z
  have hre : (conjHc z).re = z.re := rfl
  have him : (conjHc z).im = -z.im := rfl
  rw [hre, him, norm_neg] at h1
  nlinarith [norm_nonneg (conjHc z), norm_nonneg z]

/-- Complexification `opC T (u, v) = (T u, T v)` of a real bounded operator `T : H →L[ℝ] H`. -/
noncomputable def opC (T : H →L[ℝ] H) : Hc H →L[ℂ] Hc H :=
  LinearMap.mkContinuous
    { toFun := fun z => ⟨T z.re, T z.im⟩
      map_add' := fun z w => ext (map_add T _ _) (map_add T _ _)
      map_smul' := fun c z => ext
        (by change T (c.re • z.re - c.im • z.im) = c.re • T z.re - c.im • T z.im
            simp [map_sub, map_smul])
        (by change T (c.im • z.re + c.re • z.im) = c.im • T z.re + c.re • T z.im
            simp [map_add, map_smul]) }
    ‖T‖ fun z => by
      change ‖(⟨T z.re, T z.im⟩ : Hc H)‖ ≤ ‖T‖ * ‖z‖
      have hsq : ‖(⟨T z.re, T z.im⟩ : Hc H)‖ ^ 2 ≤ (‖T‖ * ‖z‖) ^ 2 := by
        rw [norm_sq_eq, mul_pow, norm_sq_eq]
        have h1 : ‖T z.re‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖z.re‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm z.re) 2
          rwa [mul_pow] at this
        have h2 : ‖T z.im‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖z.im‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm z.im) 2
          rwa [mul_pow] at this
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg z))).1 hsq

theorem opC_norm_eq (T : H →L[ℝ] H) : ‖opC T‖ = ‖T‖ := by
  apply le_antisymm
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _
  · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg (opC T)) fun x => ?_
    have hz : ‖(⟨x, 0⟩ : Hc H)‖ = ‖x‖ := by
      have h := norm_sq_eq (⟨x, 0⟩ : Hc H); simp at h; nlinarith [norm_nonneg (⟨x, 0⟩ : Hc H), norm_nonneg x]
    have hTz : ‖opC T ⟨x, 0⟩‖ = ‖T x‖ := by
      have h := norm_sq_eq (opC T ⟨x, 0⟩)
      change ‖opC T ⟨x, 0⟩‖ ^ 2 = ‖T x‖ ^ 2 + ‖T 0‖ ^ 2 at h
      rw [map_zero, norm_zero, zero_pow two_ne_zero, add_zero] at h
      nlinarith [norm_nonneg (opC T ⟨x, 0⟩), norm_nonneg (T x)]
    rw [← hTz, ← hz]
    exact (opC T).le_opNorm ⟨x, 0⟩

theorem opC_add (S T : H →L[ℝ] H) : opC (S + T) = opC S + opC T := by
  ext z <;> rfl
theorem opC_smul (r : ℝ) (T : H →L[ℝ] H) : opC (r • T) = (r : ℂ) • opC T := by
  ext z
  · change r • T z.re = (r : ℂ).re • T z.re - (r : ℂ).im • T z.im; simp
  · change r • T z.im = (r : ℂ).im • T z.re + (r : ℂ).re • T z.im; simp
theorem opC_mul (S T : H →L[ℝ] H) : opC (S * T) = opC S * opC T := by ext z <;> rfl

theorem opC_adjoint [CompleteSpace H] (T : H →L[ℝ] H) : (opC T)† = opC (T†) := by
  apply ContinuousLinearMap.ext; intro z; apply ext_inner_right ℂ; intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  apply Complex.ext
  · change ⟪z.re, T w.re⟫_ℝ + ⟪z.im, T w.im⟫_ℝ = ⟪(T†) z.re, w.re⟫_ℝ + ⟪(T†) z.im, w.im⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  · change ⟪z.re, T w.im⟫_ℝ - ⟪z.im, T w.re⟫_ℝ = ⟪(T†) z.re, w.im⟫_ℝ - ⟪(T†) z.im, w.re⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

/-- For skew-adjoint `A : H →L[ℝ] H`, `-i opC A` is self-adjoint on `Hc H`. -/
theorem selfAdjoint_neg_I_smul_opC [CompleteSpace H] {A : H →L[ℝ] H} (hA : A† = -A) :
    ((-Complex.I) • opC A)† = (-Complex.I) • opC A := by
  rw [map_smulₛₗ, starRingEnd_apply, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    opC_adjoint, hA]
  apply ContinuousLinearMap.ext; intro z; apply Hc.ext
  · change Complex.I.re • ((-A) z.re) - Complex.I.im • ((-A) z.im) =
      (-Complex.I).re • A z.re - (-Complex.I).im • A z.im
    simp
  · change Complex.I.im • ((-A) z.re) + Complex.I.re • ((-A) z.im) =
      (-Complex.I).im • A z.re + (-Complex.I).re • A z.im
    simp

end Hc

end HilbertComplexification

end MicrotransitiveBanachSpacesAreHilbert.Problem15

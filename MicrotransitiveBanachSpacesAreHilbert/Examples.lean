/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.SecondOrder
public import MicrotransitiveBanachSpacesAreHilbert.Transitivity
public import MicrotransitiveBanachSpacesAreHilbert.UniformConvex

/-!
# Examples on the real line and at the identity

* L1 at `T = I` (`ε = 0`): the bound pins `f (x - x)` to `0`.
* The citation `UMSTImpliesUniformlyConvex` is not vacuous in its trivial direction: `ℝ`
  satisfies both its premise (`IsUMST ℝ`) and its conclusion (`UniformConvexSpace ℝ`).
* Theorem A instantiated on `ℝ` (`Λ = 1`; no citation needed, `ℝ` is an inner product space).
* `ℝ` is `1`-Lipschitz transitive (the isometries `±I` reach both unit vectors) and hence
  microtransitive; `ℝ` is a Hilbert space, so this is the expected positive instance.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- L1 at the identity isometry with `ε = 0`. -/
theorem l1_refl {x : E} (hx : ‖x‖ = 1) {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1)
    (hfx : f x = 1) :
    -(0 : ℝ) ^ 2 ≤ f (LinearIsometryEquiv.refl ℝ E x - x) ∧
      f (LinearIsometryEquiv.refl ℝ E x - x) ≤ 0 := by
  refine state_apply_isometry_sub_mem_Icc (LinearIsometryEquiv.refl ℝ E) ?_ hx hf hfx
  refine le_of_eq ?_
  rw [norm_eq_zero, sub_eq_zero]
  ext z
  rfl

/-- `I` joins `x` to itself at cost `0`. -/
theorem refl_cost (x y : E) :
    ‖((LinearIsometryEquiv.refl ℝ E : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) -
        ContinuousLinearMap.id ℝ E‖ ≤ 1 * ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  simp; positivity

/-- `-I` joins `x` to `-x` at cost `2 = ‖x - (-x)‖` when `‖x‖ = 1`. -/
theorem neg_cost {x : E} (hx : ‖x‖ = 1) :
    ‖((LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) -
        ContinuousLinearMap.id ℝ E‖ ≤ 1 * ‖x - -x‖ := by
  have h2 : ‖x - -x‖ = 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, hx]; norm_num
  rw [h2]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have : (((LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) -
      ContinuousLinearMap.id ℝ E) z = -((2 : ℝ) • z) := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, LinearIsometryEquiv.coe_coe'',
      LinearIsometryEquiv.coe_neg, two_smul]
    abel
  rw [this, norm_neg, norm_smul]
  norm_num

/-- The real line is `1`-Lipschitz transitive. -/
theorem isLipschitzTransitive_real : IsLipschitzTransitive ℝ 1 := by
  intro x y hx hy
  have hxy : |x| = |y| := by
    rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, hx, hy]
  rcases abs_eq_abs.1 hxy with h | h
  · exact ⟨LinearIsometryEquiv.refl ℝ ℝ, by rw [h]; rfl, refl_cost x y⟩
  · refine ⟨LinearIsometryEquiv.neg ℝ, ?_, ?_⟩
    · rw [h]; simp
    · have hyx : y = -x := by rw [h]; ring
      rw [hyx]; exact neg_cost hx

/-- The real line is microtransitive. -/
theorem isMicrotransitive_real : IsMicrotransitive ℝ :=
  isLipschitzTransitive_real.isMicrotransitive zero_le_one

/-- `ℝ` is uniformly micro-semitransitive (premise of the citation). -/
theorem isUMST_real : IsUMST ℝ := isLipschitzTransitive_real.isUMST one_pos

/-- `ℝ` satisfies both the premise and the conclusion of the citation. -/
theorem citation_sides_real : IsUMST ℝ ∧ UniformConvexSpace ℝ :=
  ⟨isUMST_real, inferInstance⟩

/-- Theorem A on `ℝ` with `Λ = 1`. -/
theorem theoremA_real :
    ∃ c > (0 : ℝ), ∀ x y : ℝ, ‖x‖ = 1 → ‖y‖ = 1 → ∀ f g : StrongDual ℝ ℝ,
      (‖f‖ ≤ 1 ∧ f x = 1) → (‖g‖ ≤ 1 ∧ g y = 1) →
      c * ‖x - y‖ ≤ ‖f - g‖ ∧ ‖f - g‖ ≤ 1 * ‖x - y‖ :=
  theoremA_of_uc isLipschitzTransitive_real le_rfl

end MicrotransitiveBanachSpacesAreHilbert

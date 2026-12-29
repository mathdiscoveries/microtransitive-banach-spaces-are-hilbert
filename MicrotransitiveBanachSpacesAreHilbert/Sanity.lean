/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Examples
public import MicrotransitiveBanachSpacesAreHilbert.Headline
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.Headline
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.SanityP15
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Sanity tests of the `Challenge.lean` definitions and claims

* `IsLipschitzTransitive`: `ℝ` and `ℂ` (as a real Hilbert space) are `1`-LT; `ℝ` is not `(-1)`-LT
  or `0`-LT.
* `modulusOfConvexity`: positive (hence nonzero) at `1/4` on `ℝ`, and equal to `0` (not positive)
  at `1` on `ℝ × ℝ` with the sup norm.
* `UMSTImpliesUniformlyConvex`: its premise holds on `ℝ` (and the proposition itself is proved
  unconditionally in pure-kernel Lean 4 by `Problem15.umstImpliesUniformlyConvex_pure`, retained
  only on the three backwards-compatible baseline signatures).
* Positive and negative tests for all 14 parameterized definitions in `Challenge.lean`
  (baseline and Problem 1.5 definitions via `Problem15.SanityP15` forwarders).
* Witnesses for the geometric inputs of the 13 compared theorems in `Challenge.lean`
  (the common legacy premise is proved separately by `Problem15.umstImpliesUniformlyConvex_pure`) cover
  the 5 baseline theorems (`spec_x1`, `spec_lemmaD`, `spec_theoremA`, `spec_corollaryB`,
  `spec_corollaryC`), the 3 unconditional baseline companions (`spec_theoremA_unconditional`,
  `spec_corollaryB_unconditional`, `spec_corollaryC_unconditional`), and the 5 Problem 1.5
  headline theorems (`Problem15.p15_theorem1`, `Problem15.p15_theorem2`, `Problem15.p15_theorem3`,
  `Problem15.p15_main_theorem`, `Problem15.p15_solves_problem_1_5`).
* Theorem A and Corollary B on `ℝ` with `Λ = 1`.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

open scoped InnerProductSpace

/-! ### `IsLipschitzTransitive` -/

/-- `ℝ` is `1`-Lipschitz transitive. -/
theorem sanity_lt_real : IsLipschitzTransitive ℝ 1 := isLipschitzTransitive_real

/-- `ℂ`, viewed as a real Hilbert space, is `1`-Lipschitz transitive (via unit rotations). -/
theorem sanity_lt_complex : IsLipschitzTransitive ℂ 1 := by
  intro x y hx hy
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; norm_num at hx
  set u : ℂ := y * x⁻¹ with hu_def
  have hu : ‖u‖ = 1 := by rw [hu_def, norm_mul, norm_inv, hx, hy]; norm_num
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  let e : ℂ ≃ₗ[ℝ] ℂ :=
    { toFun := fun z => u * z
      map_add' := fun a b => mul_add u a b
      map_smul' := fun r z => (ContinuousLinearMap.mul ℝ ℂ u).map_smul r z
      invFun := fun z => u⁻¹ * z
      left_inv := fun z => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      right_inv := fun z => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul] }
  let T : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toLinearEquiv := e
      norm_map' := fun z => by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu, one_mul] }
  refine ⟨T, ?_, ?_⟩
  · change u * x = y
    rw [hu_def, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    have hsub : ((T : ℂ →L[ℝ] ℂ) - ContinuousLinearMap.id ℝ ℂ) z = (u - 1) * z := by
      change u * z - z = (u - 1) * z
      ring
    have hu1 : ‖u - 1‖ = ‖x - y‖ := by
      have hmul : (u - 1) * x = y - x := by
        rw [sub_mul, one_mul, hu_def, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
      have := congrArg norm hmul
      rw [norm_mul, hx, mul_one, norm_sub_rev y x] at this
      exact this
    rw [hsub, norm_mul, hu1, one_mul]

/-- `ℝ` is not `(-1)`-Lipschitz transitive: the cost `‖T - I‖` is never negative. -/
theorem sanity_not_lt_neg : ¬ IsLipschitzTransitive ℝ (-1) := by
  intro h
  obtain ⟨T, -, hT⟩ := h 1 (-1) (by norm_num) (by norm_num)
  have h0 := norm_nonneg ((T : ℝ →L[ℝ] ℝ) - ContinuousLinearMap.id ℝ ℝ)
  have h2 : ‖(1 : ℝ) - -1‖ = 2 := by norm_num
  rw [h2] at hT
  linarith

/-- `ℝ` is not `0`-Lipschitz transitive: `‖T - I‖ ≤ 0` forces `T = I`, which cannot send `1`
to `-1`. -/
theorem sanity_not_lt_zero : ¬ IsLipschitzTransitive ℝ 0 := by
  intro h
  obtain ⟨T, hT1, hT⟩ := h 1 (-1) (by norm_num) (by norm_num)
  rw [zero_mul] at hT
  have h0 : ((T : ℝ →L[ℝ] ℝ) - ContinuousLinearMap.id ℝ ℝ) = 0 :=
    norm_le_zero_iff.1 hT
  have hsub : T (1 : ℝ) - 1 = 0 := by
    have := congrArg (fun S : ℝ →L[ℝ] ℝ => S 1) h0
    simpa using this
  rw [hT1] at hsub
  norm_num at hsub

/-! ### `modulusOfConvexity` -/

/-- The modulus of convexity of `ℝ` is positive at `1 / (4 · 1)`. -/
theorem sanity_modulus_real_pos : 0 < modulusOfConvexity ℝ (1 / (4 * 1)) :=
  modulusOfConvexity_pos (by norm_num) (by norm_num)

/-- Negative test: the modulus of convexity of `ℝ` at `1 / 4` is nonzero. -/
theorem sanity_modulus_real_ne_zero : modulusOfConvexity ℝ (1 / (4 * 1)) ≠ 0 :=
  sanity_modulus_real_pos.ne'

/-- On `ℝ × ℝ` with the sup norm (`ℓ_∞²`), the unit ball has flat faces, so `δ(1) = 0`. -/
theorem sanity_modulus_sup_plane_zero : modulusOfConvexity (ℝ × ℝ) 1 = 0 := by
  have ha : ‖((1 : ℝ), (1 : ℝ))‖ ≤ 1 := by
    show max ‖(1 : ℝ)‖ ‖(1 : ℝ)‖ ≤ 1
    norm_num
  have hb : ‖((1 : ℝ), (-1 : ℝ))‖ ≤ 1 := by
    show max ‖(1 : ℝ)‖ ‖(-1 : ℝ)‖ ≤ 1
    norm_num
  have hab : (1 : ℝ) ≤ ‖((1 : ℝ), (1 : ℝ)) - ((1 : ℝ), (-1 : ℝ))‖ := by
    show (1 : ℝ) ≤ max ‖(1 : ℝ) - 1‖ ‖(1 : ℝ) - -1‖
    norm_num
  have hmid_eq : (1 / 2 : ℝ) • (((1 : ℝ), (1 : ℝ)) + ((1 : ℝ), (-1 : ℝ))) = ((1 : ℝ), (0 : ℝ)) := by
    ext <;> norm_num
  have hmid : ‖(1 / 2 : ℝ) • (((1 : ℝ), (1 : ℝ)) + ((1 : ℝ), (-1 : ℝ)))‖ = 1 := by
    rw [hmid_eq]
    show max ‖(1 : ℝ)‖ ‖(0 : ℝ)‖ = 1
    norm_num
  have hle : modulusOfConvexity (ℝ × ℝ) 1 ≤ 0 := by
    have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ u v : ℝ × ℝ, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ (1 : ℝ) ≤ ‖u - v‖ ∧
        r = 1 - ‖(1 / 2 : ℝ) • (u + v)‖} :=
      ⟨(1, 1), (1, -1), ha, hb, hab, by rw [hmid]; norm_num⟩
    exact csInf_le (modulusOfConvexity_bddBelow (E := ℝ × ℝ) 1) hmem
  have hge : 0 ≤ modulusOfConvexity (ℝ × ℝ) 1 := by
    refine le_csInf (modulusOfConvexity_nonempty (E := ℝ × ℝ) (by norm_num)) ?_
    rintro r ⟨u, v, hu, hv, -, rfl⟩
    linarith [norm_half_add_le_one hu hv]
  exact le_antisymm hle hge

/-- Negative test: the modulus of convexity of `ℝ × ℝ` (sup norm) at `1` is not positive. -/
theorem sanity_not_modulus_sup_plane_pos : ¬ (0 < modulusOfConvexity (ℝ × ℝ) 1) := by
  rw [sanity_modulus_sup_plane_zero]
  exact lt_irrefl 0

/-! ### `UMSTImpliesUniformlyConvex` -/

/-- The citation's premise holds on `ℝ`, so the citation yields `UniformConvexSpace ℝ`. -/
theorem sanity_citation_real : UMSTImpliesUniformlyConvex.{0} → UniformConvexSpace ℝ :=
  fun h => h ℝ isUMST_real

/-! ### Hypothesis-satisfiability witnesses (`∃ hypotheses, True`) for all five Spec theorems -/

/-- `ℂ` (as a real Hilbert space), `x = 1`, `y = 3/5 + (4/5)i`, and multiplication by `y`
satisfy every hypothesis of `spec_x1`. -/
theorem spec_x1_nonvacuous :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : UniformConvexSpace E)
      (_ : ∀ z : E, ‖z‖ = 1 → ∀ f g : StrongDual ℝ E,
        (‖f‖ ≤ 1 ∧ f z = 1) → (‖g‖ ≤ 1 ∧ g z = 1) → f = g)
      (x : E) (y : E) (_ : ‖x‖ = 1) (T : E →L[ℝ] E) (_ : ‖T‖ ≤ 1) (_ : T x = y) (_ : ‖y‖ = 1)
      (_ : y ≠ x) (_ : 0 < ‖T - ContinuousLinearMap.id ℝ E‖)
      (_ : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ 1)
      (jx : StrongDual ℝ E) (jy : StrongDual ℝ E)
      (_ : ‖jx‖ ≤ 1 ∧ jx x = 1) (_ : ‖jy‖ ≤ 1 ∧ jy y = 1), True := by
  let y : ℂ := ⟨3 / 5, 4 / 5⟩
  have hy_sq : ‖y‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [y]
  have hy1 : ‖y‖ = 1 := by nlinarith [norm_nonneg y, hy_sq]
  have hy_sub_re : (y - 1).re = -2 / 5 := by simp [y]; norm_num
  have hy_sub_im : (y - 1).im = 4 / 5 := by simp [y]
  have hy_sub_sq : ‖y - 1‖ ^ 2 = 4 / 5 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hy_sub_re, hy_sub_im]
    norm_num
  have hy_sub_pos : 0 < ‖y - 1‖ := by nlinarith [norm_nonneg (y - 1), hy_sub_sq]
  have hy_sub_le : ‖y - 1‖ ≤ 1 := by nlinarith [norm_nonneg (y - 1), hy_sub_sq]
  let T : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ y
  have hT : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [ContinuousLinearMap.mul_apply', norm_mul, hy1, one_mul]
  have hTx : T (1 : ℂ) = y := by rw [ContinuousLinearMap.mul_apply', mul_one]
  have hyx : y ≠ (1 : ℂ) := fun h => by
    have := congrArg Complex.re h
    norm_num [y] at this
  have hε0 : 0 < ‖T - ContinuousLinearMap.id ℝ ℂ‖ := by
    have h1 := (T - ContinuousLinearMap.id ℝ ℂ).le_opNorm (1 : ℂ)
    rw [FunLike.coe_sub, Pi.sub_apply, hTx, ContinuousLinearMap.id_apply, norm_one,
      mul_one] at h1
    exact hy_sub_pos.trans_le h1
  have hε1 : ‖T - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.id_apply, ← sub_one_mul, norm_mul, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg z) hy_sub_le
  have hnorm_inner : ∀ v : ℂ, ‖v‖ = 1 →
      ‖(innerSL ℝ v : StrongDual ℝ ℂ)‖ ≤ 1 ∧ (innerSL ℝ v : StrongDual ℝ ℂ) v = 1 := by
    intro v hv
    refine ⟨?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      rw [innerSL_apply_apply, Real.norm_eq_abs, one_mul]
      simpa [hv] using abs_real_inner_le_norm v w
    · rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hv, one_pow]
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance,
    fun z hz f g hf hg => lt_smooth sanity_lt_complex hz hf.1 hf.2 hg.1 hg.2,
    (1 : ℂ), y, norm_one, T, hT, hTx, hy1, hyx, hε0, hε1,
    innerSL ℝ (1 : ℂ), innerSL ℝ y, hnorm_inner 1 norm_one, hnorm_inner y hy1, trivial⟩

/-- `ℝ`, `x = 1`, `T = -I`, `ε = 2`, and `n = 1` satisfy every hypothesis of `spec_lemmaD`. -/
theorem spec_lemmaD_nonvacuous :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : ∀ z : E, ‖z‖ = 1 → ∀ f g : StrongDual ℝ E,
        (‖f‖ ≤ 1 ∧ f z = 1) → (‖g‖ ≤ 1 ∧ g z = 1) → f = g)
      (x : E) (_ : ‖x‖ = 1) (T : E ≃ₗᵢ[ℝ] E) (ε : ℝ)
      (_ : ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ ε)
      (jx : StrongDual ℝ E) (jTx : StrongDual ℝ E)
      (_ : ‖jx‖ ≤ 1 ∧ jx x = 1) (_ : ‖jTx‖ ≤ 1 ∧ jTx (T x) = 1)
      (n : ℕ) (_ : 1 ≤ n)
      (_ : 0 < n * ‖T x - x‖ - n * (n - 1) * ε * ‖T x - x‖ / 2)
      (_ : n * ‖T x - x‖ - n * (n - 1) * ε * ‖T x - x‖ / 2 ≤ 2), True := by
  have hε : ‖((LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) : ℝ →L[ℝ] ℝ) -
      ContinuousLinearMap.id ℝ ℝ‖ ≤ 2 := by
    have h := neg_cost (x := (1 : ℝ)) norm_one
    have h12 : 1 * ‖(1 : ℝ) - -1‖ = 2 := by norm_num
    linarith
  have h2 : ‖(LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) (1 : ℝ) - 1‖ = 2 := by
    simp
    norm_num
  refine ⟨ℝ, inferInstance, inferInstance,
    fun z hz f g hf hg => lt_smooth isLipschitzTransitive_real hz hf.1 hf.2 hg.1 hg.2,
    (1 : ℝ), norm_one, LinearIsometryEquiv.neg ℝ, 2, hε,
    ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ,
    ⟨ContinuousLinearMap.norm_id.le, rfl⟩,
    ⟨by rw [norm_neg, ContinuousLinearMap.norm_id], by simp⟩,
    1, le_rfl, ?_, ?_, trivial⟩
  · rw [h2]; norm_num
  · rw [h2]; norm_num

/-- `ℝ` with `Λ = 1` meets every geometric hypothesis of the legacy `spec_theoremA` signature
(the retained backwards-compatibility binder `UMSTImpliesUniformlyConvex`, arXiv:1906.09279v1
Cor. 2.13, is proved unconditionally in pure-kernel Lean 4 in this release by
`Problem15.umstImpliesUniformlyConvex_pure`, and `spec_theoremA_unconditional_nonvacuous` below
witnesses the unconditional companion directly). -/
theorem spec_theoremA_nonvacuous :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : Nontrivial E) (_ : CompleteSpace E) (Λ : ℝ) (_ : 1 ≤ Λ)
      (_ : IsLipschitzTransitive E Λ), True :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 1, le_rfl,
    isLipschitzTransitive_real, trivial⟩

/-- `ℝ` with `Λ = 1` and `x = y = id` in `(ℝ)*` meets every geometric hypothesis of the legacy
`spec_corollaryB` signature (the retained backwards-compatibility binder
`UMSTImpliesUniformlyConvex` is proved unconditionally in this release by
`Problem15.umstImpliesUniformlyConvex_pure`; `IsLipschitzTransitive` unfolds its unit-sphere
quantifiers in the conclusion). -/
theorem spec_corollaryB_nonvacuous :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : Nontrivial E) (_ : CompleteSpace E) (Λ : ℝ) (_ : 1 ≤ Λ)
      (_ : IsLipschitzTransitive E Λ) (x : StrongDual ℝ E) (y : StrongDual ℝ E)
      (_ : ‖x‖ = 1) (_ : ‖y‖ = 1), True :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 1, le_rfl,
    isLipschitzTransitive_real, ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.id ℝ ℝ,
    ContinuousLinearMap.norm_id, ContinuousLinearMap.norm_id, trivial⟩

/-- `ℝ` with `Λ = 1` meets every geometric hypothesis of the legacy `spec_corollaryC` signature
(the retained backwards-compatibility binder `UMSTImpliesUniformlyConvex`, arXiv:1906.09279v1
Cor. 2.13, is proved unconditionally in pure-kernel Lean 4 in this release by
`Problem15.umstImpliesUniformlyConvex_pure`). -/
theorem spec_corollaryC_nonvacuous :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : CompleteSpace E) (Λ : ℝ) (_ : 1 ≤ Λ) (_ : IsLipschitzTransitive E Λ), True :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, 1, le_rfl, isLipschitzTransitive_real, trivial⟩

/-! ### Instantiations on `ℝ` -/

/-- Theorem A on `ℝ` with `Λ = 1`. -/
theorem sanity_theoremA_real :
    (∀ x : ℝ, ‖x‖ = 1 → ∃! f : StrongDual ℝ ℝ, ‖f‖ ≤ 1 ∧ f x = 1) ∧
      0 < modulusOfConvexity ℝ (1 / (4 * 1)) ∧
      ∀ x y : ℝ, ‖x‖ = 1 → ‖y‖ = 1 → ∀ f g : StrongDual ℝ ℝ,
        (‖f‖ ≤ 1 ∧ f x = 1) → (‖g‖ ≤ 1 ∧ g y = 1) →
        modulusOfConvexity ℝ (1 / (4 * 1)) * ‖x - y‖ ≤ ‖f - g‖ ∧
          ‖f - g‖ ≤ 1 * ‖x - y‖ :=
  theoremA_of_uniformConvex le_rfl isLipschitzTransitive_real

/-- Corollary B on `ℝ` with `Λ = 1`. -/
theorem sanity_corollaryB_real :
    IsLipschitzTransitive (StrongDual ℝ ℝ) (1 / modulusOfConvexity ℝ (1 / (4 * 1))) :=
  corollaryB_of_uniformConvex isLipschitzTransitive_real

/-- Corollary C on `ℝ` with `Λ = 1` (no citation needed; `ℝ` is uniformly convex). -/
theorem sanity_corollaryC_real :
    IsLipschitzTransitive ℝ 1 ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
        Nonempty (ℝ ≃L[ℝ] H) :=
  ⟨isLipschitzTransitive_real, corollaryC_of_uniformConvex le_rfl isLipschitzTransitive_real⟩

/-! ### Unconditional Baseline Hypothesis-Satisfiability Witnesses (0 External Citations) -/

/-- `ℝ` with `Λ = 1` witnesses every hypothesis of `spec_theoremA_unconditional`. -/
theorem spec_theoremA_unconditional_nonvacuous :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : Nontrivial E) (_ : CompleteSpace E) (Λ : ℝ) (_ : 1 ≤ Λ)
      (_ : IsLipschitzTransitive E Λ), True :=
  spec_theoremA_nonvacuous

/-- `ℝ` with `Λ = 1` witnesses every hypothesis of `spec_corollaryB_unconditional`. -/
theorem spec_corollaryB_unconditional_nonvacuous :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : Nontrivial E) (_ : CompleteSpace E) (Λ : ℝ) (_ : 1 ≤ Λ)
      (_ : IsLipschitzTransitive E Λ) (x : StrongDual ℝ E) (y : StrongDual ℝ E)
      (_ : ‖x‖ = 1) (_ : ‖y‖ = 1), True :=
  spec_corollaryB_nonvacuous

/-- `ℝ` with `Λ = 1` witnesses every hypothesis of `spec_corollaryC_unconditional`. -/
theorem spec_corollaryC_unconditional_nonvacuous :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : CompleteSpace E) (Λ : ℝ) (_ : 1 ≤ Λ) (_ : IsLipschitzTransitive E Λ), True :=
  spec_corollaryC_nonvacuous

/-! ### Direct Top-Level Forwarders for Problem 1.5 Sanity & Hypothesis-Satisfiability Witnesses -/

section Problem15SanityForwarders

open Problem15
open scoped BoundedContinuousFunction

theorem p15_sanity_isLipschitzTransitiveOver_hilbert_pos
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsLipschitzTransitiveOver ℝ H 4 :=
  Problem15.sanity_isLipschitzTransitiveOver_hilbert_pos

theorem p15_sanity_isLipschitzTransitiveOver_real_pos : IsLipschitzTransitiveOver ℝ ℝ 1 :=
  Problem15.sanity_isLipschitzTransitiveOver_real_pos

theorem p15_sanity_isLipschitzTransitiveOver_complex_pos : IsLipschitzTransitiveOver ℂ ℂ 1 :=
  Problem15.sanity_isLipschitzTransitiveOver_complex_pos

theorem p15_sanity_isLipschitzTransitiveOver_sup_plane_neg :
    ¬ IsLipschitzTransitiveOver ℝ (ℝ × ℝ) 2 :=
  Problem15.sanity_isLipschitzTransitiveOver_sup_plane_neg

theorem p15_sanity_isMicrotransitive_real_pos : IsMicrotransitive ℝ :=
  Problem15.sanity_isMicrotransitive_real_pos

theorem p15_sanity_isMicrotransitive_sup_plane_neg : ¬ IsMicrotransitive (ℝ × ℝ) :=
  Problem15.sanity_isMicrotransitive_sup_plane_neg

theorem p15_sanity_isMicrotransitiveOver_real_pos : IsMicrotransitiveOver ℝ ℝ :=
  Problem15.sanity_isMicrotransitiveOver_real_pos

theorem p15_sanity_isMicrotransitiveOver_complex_pos : IsMicrotransitiveOver ℂ ℂ :=
  Problem15.sanity_isMicrotransitiveOver_complex_pos

theorem p15_sanity_isMicrotransitiveOver_sup_plane_neg : ¬ IsMicrotransitiveOver ℝ (ℝ × ℝ) :=
  Problem15.sanity_isMicrotransitiveOver_sup_plane_neg

theorem p15_sanity_isIsometricToHilbert_real_pos : IsIsometricToHilbert ℝ ℝ :=
  Problem15.sanity_isIsometricToHilbert_real_pos

theorem p15_sanity_isIsometricToHilbert_complex_pos : IsIsometricToHilbert ℂ ℂ :=
  Problem15.sanity_isIsometricToHilbert_complex_pos

theorem p15_sanity_isIsometricToHilbert_sup_plane_neg : ¬ IsIsometricToHilbert ℝ (ℝ × ℝ) :=
  Problem15.sanity_isIsometricToHilbert_sup_plane_neg

theorem p15_sanity_isIsomorphicToHilbert_real_pos : IsIsomorphicToHilbert ℝ ℝ :=
  Problem15.sanity_isIsomorphicToHilbert_real_pos

theorem p15_sanity_isIsomorphicToHilbert_complex_pos : IsIsomorphicToHilbert ℂ ℂ :=
  Problem15.sanity_isIsomorphicToHilbert_complex_pos

theorem p15_sanity_isIsomorphicToHilbert_linf_neg : ¬ IsIsomorphicToHilbert ℝ (ℕ →ᵇ ℝ) :=
  Problem15.sanity_isIsomorphicToHilbert_linf_neg

theorem p15_sanity_isUniformlySmooth_hilbert_pos
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsUniformlySmooth H :=
  Problem15.sanity_isUniformlySmooth_hilbert_pos

theorem p15_sanity_isUniformlySmooth_real_pos : IsUniformlySmooth ℝ :=
  Problem15.sanity_isUniformlySmooth_real_pos

theorem p15_sanity_isUniformlySmooth_sup_plane_neg : ¬ IsUniformlySmooth (ℝ × ℝ) :=
  Problem15.sanity_isUniformlySmooth_sup_plane_neg

theorem p15_sanity_isSubgroupMicrotransitive_hilbert_pos
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsSubgroupMicrotransitive (⊤ : Subgroup (H ≃ₗᵢ[ℝ] H)) :=
  Problem15.sanity_isSubgroupMicrotransitive_hilbert_pos

theorem p15_sanity_isSubgroupMicrotransitive_bot_complex_neg :
    ¬ IsSubgroupMicrotransitive (⊥ : Subgroup (ℂ ≃ₗᵢ[ℝ] ℂ)) :=
  Problem15.sanity_isSubgroupMicrotransitive_bot_complex_neg

theorem p15_sanity_opBracket_self_pos :
    opBracket (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) = 0 :=
  Problem15.sanity_opBracket_self_pos

theorem p15_sanity_opBracket_noncomm_neg :
    opBracket ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((1 : ℝ), (0 : ℝ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((0 : ℝ), (1 : ℝ))) ≠ 0 :=
  Problem15.sanity_opBracket_noncomm_neg

theorem p15_sanity_isNormClosedLieSubalgebra_zero_pos :
    IsNormClosedLieSubalgebra ({0} : Set (ℝ →L[ℝ] ℝ)) :=
  Problem15.sanity_isNormClosedLieSubalgebra_zero_pos

theorem p15_sanity_isNormClosedLieSubalgebra_two_pts_neg :
    ¬ IsNormClosedLieSubalgebra ({0, ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)) :=
  Problem15.sanity_isNormClosedLieSubalgebra_two_pts_neg

theorem p15_sanity_isExpSkewHermitian_zero_pos : IsExpSkewHermitian (0 : ℝ →L[ℝ] ℝ) :=
  Problem15.sanity_isExpSkewHermitian_zero_pos

theorem p15_sanity_isExpSkewHermitian_id_neg :
    ¬ IsExpSkewHermitian (ContinuousLinearMap.id ℝ ℝ) :=
  Problem15.sanity_isExpSkewHermitian_id_neg

theorem p15_sanity_isotropySet_zero_pos :
    (0 : ℝ →L[ℝ] ℝ) ∈ isotropySet ({0} : Set (ℝ →L[ℝ] ℝ)) (1 : ℝ) :=
  Problem15.sanity_isotropySet_zero_pos

theorem p15_sanity_isotropySet_id_neg :
    ¬ (ContinuousLinearMap.id ℝ ℝ ∈ isotropySet (Set.univ : Set (ℝ →L[ℝ] ℝ)) (1 : ℝ)) :=
  Problem15.sanity_isotropySet_id_neg

theorem p15_sanity_orbitClosure_zero_pos :
    (0 : ℝ) ∈ orbitClosure ({0} : Set (ℝ →L[ℝ] ℝ)) (1 : ℝ) :=
  Problem15.sanity_orbitClosure_zero_pos

theorem p15_sanity_orbitClosure_one_neg :
    ¬ ((1 : ℝ) ∈ orbitClosure ({0} : Set (ℝ →L[ℝ] ℝ)) (1 : ℝ)) :=
  Problem15.sanity_orbitClosure_one_neg

theorem p15_theorem1_nonvacuous :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
      (_ : UniformConvexSpace W) (_ : IsUniformlySmooth W)
      (_ : 2 ≤ Module.rank ℝ W)
      (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (_ : IsSubgroupMicrotransitive G)
      (g : Set (W →L[ℝ] W)) (_ : IsNormClosedLieSubalgebra g)
      (_ : ∀ S ∈ g, IsExpSkewHermitian S)
      (_ : ∀ T ∈ G, ∀ S ∈ g, (T : W →L[ℝ] W) * S * (T.symm : W →L[ℝ] W) ∈ g)
      (x₀ : W) (_ : ‖x₀‖ = 1)
      (_ : ∃ K ∈ isotropySet g x₀, K ≠ 0)
      (f₀ : StrongDual ℝ W) (_ : ‖f₀‖ ≤ 1 ∧ f₀ x₀ = 1), True :=
  Problem15.p15_theorem1_nonvacuous

theorem p15_theorem2_nonvacuous :
    ∃ (𝕜 : Type) (_ : RCLike 𝕜)
      (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : NormedSpace 𝕜 Y)
      (_ : IsScalarTower ℝ 𝕜 Y) (_ : CompleteSpace Y)
      (_ : IsMicrotransitiveOver 𝕜 Y), True :=
  Problem15.p15_theorem2_nonvacuous

theorem p15_theorem3_nonvacuous :
    ∃ (𝕜 : Type) (_ : RCLike 𝕜)
      (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : NormedSpace 𝕜 X)
      (_ : IsScalarTower ℝ 𝕜 X) (_ : CompleteSpace X)
      (_ : ¬ Module.Finite 𝕜 X)
      (Λ : ℝ) (_ : 0 < Λ) (_ : IsLipschitzTransitiveOver 𝕜 X Λ), True :=
  Problem15.p15_theorem3_nonvacuous

theorem p15_main_theorem_nonvacuous :
    ∃ (𝕜 : Type) (_ : RCLike 𝕜)
      (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : NormedSpace 𝕜 Y)
      (_ : IsScalarTower ℝ 𝕜 Y) (_ : CompleteSpace Y)
      (_ : IsMicrotransitiveOver 𝕜 Y), True :=
  Problem15.p15_main_theorem_nonvacuous

theorem p15_solves_problem_1_5_nonvacuous :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : IsMicrotransitive X), True :=
  Problem15.p15_solves_problem_1_5_nonvacuous

end Problem15SanityForwarders

end MicrotransitiveBanachSpacesAreHilbert

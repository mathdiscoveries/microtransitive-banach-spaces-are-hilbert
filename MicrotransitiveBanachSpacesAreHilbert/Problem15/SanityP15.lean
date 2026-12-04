/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Tactic

/-!
# Core Definition and Non-Vacuity Sanity Suite for Problem 1.5 (`SanityP15`)

Pure-kernel affirmative (`_pos`) and negative (`_neg`) definition tests plus canonical
non-vacuity witnesses (`∃ hypotheses, True`) for all five unconditional Problem 1.5 headline theorems
(`p15_theorem1`, `p15_theorem2`, `p15_theorem3`, `p15_main_theorem`, `p15_solves_problem_1_5`):

1. **Core transitivity, smoothness, and Hilbert predicates (`HeadlineDefs` & `Defs`):**
   - `IsMicrotransitive` and `IsMicrotransitiveOver`: positive on `ℝ` and `ℂ`; negative on
     `ℝ × ℝ` with the sup norm (`ℓ^∞_2`).
   - `IsLipschitzTransitiveOver`: positive (`4`-LT on every real inner product space, `1`-LT on
     `ℝ` and `ℂ`); negative on `ℝ × ℝ` (`ℓ^∞_2`).
   - `IsIsometricToHilbert`: positive on `ℝ` and `ℂ`; negative on `ℝ × ℝ` via the parallelogram law.
   - `IsIsomorphicToHilbert`: positive on `ℝ` and `ℂ`; negative on `ℕ →ᵇ ℝ` (`ℓ^∞(ℕ)`) via
     Rademacher-sign parallelogram averages.
   - `IsUniformlySmooth`: positive on every real inner product space (and `ℝ`); negative on `ℝ × ℝ`.
2. **Theorem 1 Lie-algebra and orbit predicates (`StatementDefs`):**
   - `IsSubgroupMicrotransitive`: positive for `⊤` on every real inner product space; negative
     for `⊥` on `ℂ` (as a real Hilbert space).
   - `opBracket`, `IsNormClosedLieSubalgebra`, `IsExpSkewHermitian`, `isotropySet`, `orbitClosure`:
     concrete affirmative and negative witnesses for every predicate and operator.
3. **Canonical non-vacuity witnesses (`∃ hypotheses, True`) for all 5 unconditional Problem 1.5 headline
   theorems:**
   - `p15_theorem1_nonvacuous`: `EuclideanSpace ℝ (Fin 3)` with `G = ⊤`, `g = so(3)`, `x₀ = e₀`,
     nontrivial isotropy generator `K = curvatureR e₁ e₂`, and `f₀ = innerSL ℝ x₀`.
   - `p15_theorem2_nonvacuous`: `𝕜 = ℝ`, `Y = ℝ`.
   - `p15_theorem3_nonvacuous`: `𝕜 = ℝ`, `X = lp (fun _ : ℕ => ℝ) 2`, `Λ = 4`.
   - `p15_main_theorem_nonvacuous`: `𝕜 = ℂ`, `Y = ℂ`.
   - `p15_solves_problem_1_5_nonvacuous`: `X = ℝ`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace InnerProduct BoundedContinuousFunction

universe u

/-! ## Private Data Constructors (No Helper Theorems Outside Spec Tests) -/

section PrivateData

/-- Reflection `z ↦ 2 ⟪a, z⟫ a - z` across the line `ℝ · a` for a unit vector `a` in a real
inner product space. -/
private noncomputable def reflectAlong {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : H) (ha : ‖a‖ = 1) : H ≃ₗᵢ[ℝ] H :=
  let e : H ≃ₗ[ℝ] H :=
    { toFun := fun z => (2 * ⟪a, z⟫_ℝ) • a - z
      map_add' := fun x y => by
        rw [inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
        ring_nf
      invFun := fun z => (2 * ⟪a, z⟫_ℝ) • a - z
      left_inv := fun z => by
        have haa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
        dsimp only
        rw [inner_sub_right, inner_smul_right, haa, mul_one]
        have hcoef : 2 * (2 * ⟪a, z⟫_ℝ - ⟪a, z⟫_ℝ) = 2 * ⟪a, z⟫_ℝ := by ring
        rw [hcoef]
        abel
      right_inv := fun z => by
        have haa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
        dsimp only
        rw [inner_sub_right, inner_smul_right, haa, mul_one]
        have hcoef : 2 * (2 * ⟪a, z⟫_ℝ - ⟪a, z⟫_ℝ) = 2 * ⟪a, z⟫_ℝ := by ring
        rw [hcoef]
        abel }
  { toLinearEquiv := e
    norm_map' := fun z => by
      change ‖(2 * ⟪a, z⟫_ℝ) • a - z‖ = ‖z‖
      have hsq : ‖(2 * ⟪a, z⟫_ℝ) • a - z‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, ha, mul_one, sq_abs,
          inner_smul_left, starRingEnd_apply, star_trivial]
        ring
      nlinarith [norm_nonneg ((2 * ⟪a, z⟫_ℝ) • a - z), norm_nonneg z] }

/-- Rademacher sign `±1` indexed by `Bool`. -/
private def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Standard `k`-th unit basis vector in `ℕ →ᵇ ℝ` (`ℓ^∞(ℕ)`). -/
private noncomputable def bcfSingle (k : ℕ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun m : ℕ => if m = k then (1 : ℝ) else 0, continuous_of_discreteTopology⟩
    2
    (fun m₁ m₂ => by
      rw [Real.dist_eq]
      change |(if m₁ = k then (1 : ℝ) else 0) - (if m₂ = k then (1 : ℝ) else 0)| ≤ 2
      split_ifs <;> norm_num)


/-- Standard basis vector `e₀ = (1, 0, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
private noncomputable def e3_0 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

/-- Standard basis vector `e₁ = (0, 1, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
private noncomputable def e3_1 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 1, 0]

/-- Standard basis vector `e₂ = (0, 0, 1)` in `EuclideanSpace ℝ (Fin 3)`. -/
private noncomputable def e3_2 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]


end PrivateData

/-! ## Section 1: Core Transitivity, Smoothness & Hilbert Predicates -/

section CorePredicates

/-- Affirmative test: every real inner product space is `4`-Lipschitz-transitive over `ℝ`
(via the double reflection `R_u ∘ R_x` along `x` and `u = (x + y) / ‖x + y‖`). -/
theorem sanity_isLipschitzTransitiveOver_hilbert_pos
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsLipschitzTransitiveOver ℝ H 4 := by
  intro x y hx hy
  by_cases hsum : x + y = 0
  · have hyx : y = -x := eq_neg_of_add_eq_zero_right hsum
    refine ⟨LinearIsometryEquiv.neg ℝ, ?_, ?_⟩
    · simp [hyx]
    · have h2 : ‖x - y‖ = 2 := by
        rw [hyx, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_eq_abs, hx]
        norm_num
      rw [h2]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
      have hsub : (((LinearIsometryEquiv.neg ℝ : H ≃ₗᵢ[ℝ] H) : H →L[ℝ] H) -
          ContinuousLinearMap.id ℝ H) z = -((2 : ℝ) • z) := by
        change -z - z = -((2 : ℝ) • z)
        rw [two_smul]
        abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      nlinarith [norm_nonneg z]
  · have hs_pos : 0 < ‖x + y‖ := norm_pos_iff.mpr hsum
    let u : H := ‖x + y‖⁻¹ • (x + y)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs_pos, inv_mul_cancel₀ hs_pos.ne']
    let Rx : H ≃ₗᵢ[ℝ] H := reflectAlong x hx
    let Ru : H ≃ₗᵢ[ℝ] H := reflectAlong u hu
    let T : H ≃ₗᵢ[ℝ] H := Rx.trans Ru
    have hRx_x : Rx x = x := by
      change (2 * ⟪x, x⟫_ℝ) • x - x = x
      rw [real_inner_self_eq_norm_sq, hx, one_pow]
      module
    have h2ux : (2 * ⟪u, x⟫_ℝ) • u = x + y := by
      have hinner : 2 * ⟪x + y, x⟫_ℝ = ‖x + y‖ ^ 2 := by
        rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, hx, hy,
          real_inner_comm y x]
        ring
      have h1 : 2 * ⟪u, x⟫_ℝ = ‖x + y‖ := by
        change 2 * ⟪‖x + y‖⁻¹ • (x + y), x⟫_ℝ = ‖x + y‖
        rw [inner_smul_left, starRingEnd_apply, star_trivial]
        have hmul : 2 * (‖x + y‖⁻¹ * ⟪x + y, x⟫_ℝ) = ‖x + y‖⁻¹ * (2 * ⟪x + y, x⟫_ℝ) := by ring
        rw [hmul, hinner, sq, ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
      rw [h1]
      change ‖x + y‖ • (‖x + y‖⁻¹ • (x + y)) = x + y
      rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    have hTx : T x = y := by
      change Ru (Rx x) = y
      rw [hRx_x]
      change (2 * ⟪u, x⟫_ℝ) • u - x = y
      rw [h2ux]
      abel
    have hxu_le : ‖x - u‖ ≤ ‖x - y‖ := by
      have hux_val : 2 * ⟪x, u⟫_ℝ = ‖x + y‖ := by
        rw [real_inner_comm]
        have hinner : 2 * ⟪x + y, x⟫_ℝ = ‖x + y‖ ^ 2 := by
          rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, hx, hy,
            real_inner_comm y x]
          ring
        change 2 * ⟪‖x + y‖⁻¹ • (x + y), x⟫_ℝ = ‖x + y‖
        rw [inner_smul_left, starRingEnd_apply, star_trivial]
        have hmul : 2 * (‖x + y‖⁻¹ * ⟪x + y, x⟫_ℝ) = ‖x + y‖⁻¹ * (2 * ⟪x + y, x⟫_ℝ) := by ring
        rw [hmul, hinner, sq, ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
      have hsq_xu : ‖x - u‖ ^ 2 = 2 - ‖x + y‖ := by
        rw [norm_sub_sq_real, hx, hu, hux_val]
        ring
      have hsq_xy : ‖x - y‖ ^ 2 = 4 - ‖x + y‖ ^ 2 := by
        have hpar := parallelogram_law_with_norm ℝ x y
        rw [hx, hy] at hpar
        nlinarith
      have hfac : 4 - ‖x + y‖ ^ 2 = (2 - ‖x + y‖) * (2 + ‖x + y‖) := by ring
      have hle_sq : ‖x - u‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [hsq_xu, hsq_xy, hfac]
        have h2ge : 0 ≤ 2 - ‖x + y‖ := by
          have := norm_add_le x y
          linarith
        nlinarith
      nlinarith [norm_nonneg (x - u), norm_nonneg (x - y)]
    refine ⟨T, hTx, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_⟩
    have hRu_iso : ‖((T : H →L[ℝ] H) - ContinuousLinearMap.id ℝ H) z‖ = ‖Rx z - Ru z‖ := by
      change ‖Ru (Rx z) - z‖ = ‖Rx z - Ru z‖
      have hinv : Ru (Ru z) = z := Ru.left_inv z
      calc ‖Ru (Rx z) - z‖ = ‖Ru (Rx z) - Ru (Ru z)‖ := by rw [hinv]
        _ = ‖Ru (Rx z - Ru z)‖ := by rw [map_sub]
        _ = ‖Rx z - Ru z‖ := Ru.norm_map _
    rw [hRu_iso]
    have hdiff : Rx z - Ru z = (2 * ⟪x - u, z⟫_ℝ) • x + (2 * ⟪u, z⟫_ℝ) • (x - u) := by
      change ((2 * ⟪x, z⟫_ℝ) • x - z) - ((2 * ⟪u, z⟫_ℝ) • u - z) =
        (2 * ⟪x - u, z⟫_ℝ) • x + (2 * ⟪u, z⟫_ℝ) • (x - u)
      rw [inner_sub_left, mul_sub, sub_smul, smul_sub]
      abel
    rw [hdiff]
    calc ‖(2 * ⟪x - u, z⟫_ℝ) • x + (2 * ⟪u, z⟫_ℝ) • (x - u)‖
        ≤ ‖(2 * ⟪x - u, z⟫_ℝ) • x‖ + ‖(2 * ⟪u, z⟫_ℝ) • (x - u)‖ := norm_add_le _ _
      _ = |2 * ⟪x - u, z⟫_ℝ| * ‖x‖ + |2 * ⟪u, z⟫_ℝ| * ‖x - u‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = 2 * |⟪x - u, z⟫_ℝ| + 2 * |⟪u, z⟫_ℝ| * ‖x - u‖ := by
          rw [hx, mul_one, abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * (‖x - u‖ * ‖z‖) + 2 * (‖u‖ * ‖z‖) * ‖x - u‖ := by
          have h1 := abs_real_inner_le_norm (x - u) z
          have h2 := abs_real_inner_le_norm u z
          have h3 : 2 * |⟪u, z⟫_ℝ| * ‖x - u‖ ≤ 2 * (‖u‖ * ‖z‖) * ‖x - u‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
              (norm_nonneg _)
          linarith
      _ = 4 * ‖x - u‖ * ‖z‖ := by rw [hu, one_mul]; ring
      _ ≤ 4 * ‖x - y‖ * ‖z‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hxu_le (by positivity)) (norm_nonneg z)

/-- Affirmative test: `ℝ` is `1`-Lipschitz-transitive over `ℝ`. -/
theorem sanity_isLipschitzTransitiveOver_real_pos : IsLipschitzTransitiveOver ℝ ℝ 1 := by
  intro x y hx hy
  have hxy : |x| = |y| := by rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, hx, hy]
  rcases abs_eq_abs.1 hxy with h | h
  · refine ⟨LinearIsometryEquiv.refl ℝ ℝ, h, ContinuousLinearMap.opNorm_le_bound _
      (by positivity) fun z => ?_⟩
    simp
    positivity
  · refine ⟨LinearIsometryEquiv.neg ℝ, by rw [h]; simp, ?_⟩
    have hyx : y = -x := by rw [h]; ring
    have h2 : ‖x - y‖ = 2 := by
      rw [hyx, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_eq_abs, hx]
      norm_num
    rw [h2, mul_comm, mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
    have hsub : (((LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) : ℝ →L[ℝ] ℝ) -
        ContinuousLinearMap.id ℝ ℝ) z = -((2 : ℝ) * z) := by
      change -z - z = -(2 * z)
      ring
    rw [hsub, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, Real.norm_eq_abs]

/-- Affirmative test: `ℂ` is `1`-Lipschitz-transitive over `ℂ` (via unit scalar rotations). -/
theorem sanity_isLipschitzTransitiveOver_complex_pos : IsLipschitzTransitiveOver ℂ ℂ 1 := by
  intro x y hx hy
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; norm_num at hx
  let u : ℂ := y * x⁻¹
  have hu : ‖u‖ = 1 := by rw [norm_mul, norm_inv, hx, hy]; norm_num
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  let e : ℂ ≃ₗ[ℂ] ℂ :=
    { toFun := fun z => u * z
      map_add' := fun a b => mul_add u a b
      map_smul' := fun c z => by simp [mul_left_comm]
      invFun := fun z => u⁻¹ * z
      left_inv := fun z => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      right_inv := fun z => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul] }
  let T : ℂ ≃ₗᵢ[ℂ] ℂ :=
    { toLinearEquiv := e
      norm_map' := fun z => by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu, one_mul] }
  refine ⟨T, ?_, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_⟩
  · change u * x = y
    dsimp only [u]
    rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
  · have hsub : ((T : ℂ →L[ℂ] ℂ) - ContinuousLinearMap.id ℂ ℂ) z = (u - 1) * z := by
      change u * z - z = (u - 1) * z
      ring
    have hu1 : ‖u - 1‖ = ‖x - y‖ := by
      have hmul : (u - 1) * x = y - x := by
        dsimp only [u]
        rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
      have h := congrArg norm hmul
      rw [norm_mul, hx, mul_one, norm_sub_rev y x] at h
      exact h
    rw [hsub, norm_mul, hu1, one_mul]

/-- Negative test: `ℝ × ℝ` with the sup norm (`ℓ^∞_2`) is not `2`-Lipschitz-transitive over `ℝ`
(no linear isometry maps the non-extreme unit vector `(1, 0)` to `(1, 1/2)`). -/
theorem sanity_isLipschitzTransitiveOver_sup_plane_neg :
    ¬ IsLipschitzTransitiveOver ℝ (ℝ × ℝ) 2 := by
  intro hLT
  have hx : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by
    show max ‖(1 : ℝ)‖ ‖(0 : ℝ)‖ = 1
    norm_num
  have hy : ‖((1 : ℝ), (1 / 2 : ℝ))‖ = 1 := by
    show max ‖(1 : ℝ)‖ ‖(1 / 2 : ℝ)‖ = 1
    norm_num
  obtain ⟨T, hTxy, -⟩ := hLT (1, 0) (1, 1 / 2) hx hy
  let v : ℝ × ℝ := T (0, 1)
  have hv_norm : max |v.1| |v.2| = 1 := by
    have h1 : ‖v‖ = ‖((0 : ℝ), (1 : ℝ))‖ := T.norm_map (0, 1)
    have h2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by show max ‖(0 : ℝ)‖ ‖(1 : ℝ)‖ = 1; norm_num
    rw [h2] at h1
    simpa [Prod.norm_def, Real.norm_eq_abs] using h1
  have hadd : max |1 + v.1| |1 / 2 + v.2| = 1 := by
    have h1 : ‖T ((1, 0) + (0, 1))‖ = ‖((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ))‖ :=
      T.norm_map _
    have h2 : ‖((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ))‖ = 1 := by
      show max ‖(1 : ℝ) + 0‖ ‖(0 : ℝ) + 1‖ = 1
      norm_num
    rw [map_add, hTxy, h2] at h1
    simpa [Prod.norm_def, Real.norm_eq_abs, v] using h1
  have hsub : max |1 - v.1| |1 / 2 - v.2| = 1 := by
    have h1 : ‖T ((1, 0) - (0, 1))‖ = ‖((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ))‖ :=
      T.norm_map _
    have h2 : ‖((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ))‖ = 1 := by
      show max ‖(1 : ℝ) - 0‖ ‖(0 : ℝ) - 1‖ = 1
      norm_num
    rw [map_sub, hTxy, h2] at h1
    simpa [Prod.norm_def, Real.norm_eq_abs, v] using h1
  have ha1 : |1 + v.1| ≤ 1 := (le_max_left _ _).trans hadd.le
  have ha2 : |1 - v.1| ≤ 1 := (le_max_left _ _).trans hsub.le
  have hb1 : |1 / 2 + v.2| ≤ 1 := (le_max_right _ _).trans hadd.le
  have hb2 : |1 / 2 - v.2| ≤ 1 := (le_max_right _ _).trans hsub.le
  have hv1 : v.1 = 0 := by
    rw [abs_le] at ha1 ha2
    linarith
  have hv2 : |v.2| = 1 := by
    rw [hv1, abs_zero, max_eq_right (abs_nonneg _)] at hv_norm
    exact hv_norm
  rcases abs_eq zero_le_one |>.mp hv2 with hpos | hneg
  · rw [hpos] at hb1
    norm_num at hb1
  · rw [hneg] at hb2
    norm_num at hb2

/-- Affirmative test: `ℝ` is microtransitive (baseline `IsMicrotransitive`). -/
theorem sanity_isMicrotransitive_real_pos : IsMicrotransitive ℝ := by
  intro ε hε
  refine ⟨1, one_pos, fun x y hx hy hxy => ?_⟩
  have h1 : x = 1 ∨ x = -1 := abs_eq zero_le_one |>.mp (by simpa [Real.norm_eq_abs] using hx)
  have h2 : y = 1 ∨ y = -1 := abs_eq zero_le_one |>.mp (by simpa [Real.norm_eq_abs] using hy)
  have heq : x = y := by
    rw [Real.norm_eq_abs] at hxy
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    all_goals first | rfl | norm_num at hxy
  refine ⟨LinearIsometryEquiv.refl ℝ ℝ, heq, ?_⟩
  have h0 : ((LinearIsometryEquiv.refl ℝ ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) : ℝ →L[ℝ] ℝ) -
      ContinuousLinearMap.id ℝ ℝ = 0 := by
    ext; simp
  rw [h0, norm_zero]
  exact hε

/-- Negative test: `ℝ × ℝ` with the sup norm (`ℓ^∞_2`) is not microtransitive (`IsMicrotransitive`). -/
theorem sanity_isMicrotransitive_sup_plane_neg : ¬ IsMicrotransitive (ℝ × ℝ) := by
  intro hMT
  obtain ⟨δ, hδ, hstep⟩ := hMT 1 one_pos
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  have hx : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by show max ‖(1 : ℝ)‖ ‖(0 : ℝ)‖ = 1; norm_num
  have hy : ‖((1 : ℝ), t)‖ = 1 := by
    show max ‖(1 : ℝ)‖ ‖t‖ = 1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_pos ht_pos]
    exact max_eq_left (by linarith)
  have hdist : ‖((1 : ℝ), (0 : ℝ)) - ((1 : ℝ), t)‖ < δ := by
    have hnorm : ‖((1 : ℝ), (0 : ℝ)) - ((1 : ℝ), t)‖ = t := by
      show max ‖(1 : ℝ) - 1‖ ‖(0 : ℝ) - t‖ = t
      rw [sub_self, norm_zero, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact max_eq_right ht_pos.le
    rw [hnorm]
    exact ht_lt_δ
  obtain ⟨T, hTxy, -⟩ := hstep (1, 0) (1, t) hx hy hdist
  let v : ℝ × ℝ := T (0, 1)
  have hv_norm : max |v.1| |v.2| = 1 := by
    have h1 : ‖v‖ = ‖((0 : ℝ), (1 : ℝ))‖ := T.norm_map (0, 1)
    have h2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by show max ‖(0 : ℝ)‖ ‖(1 : ℝ)‖ = 1; norm_num
    rw [h2] at h1
    simpa [Prod.norm_def, Real.norm_eq_abs] using h1
  have hadd : max |1 + v.1| |t + v.2| = 1 := by
    have h1 : ‖T ((1, 0) + (0, 1))‖ = ‖((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ))‖ :=
      T.norm_map _
    have h2 : ‖((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ))‖ = 1 := by
      show max ‖(1 : ℝ) + 0‖ ‖(0 : ℝ) + 1‖ = 1; norm_num
    rw [map_add, hTxy, h2] at h1
    simpa [Prod.norm_def, Real.norm_eq_abs, v] using h1
  have hsub : max |1 - v.1| |t - v.2| = 1 := by
    have h1 : ‖T ((1, 0) - (0, 1))‖ = ‖((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ))‖ :=
      T.norm_map _
    have h2 : ‖((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ))‖ = 1 := by
      show max ‖(1 : ℝ) - 0‖ ‖(0 : ℝ) - 1‖ = 1; norm_num
    rw [map_sub, hTxy, h2] at h1
    simpa [Prod.norm_def, Real.norm_eq_abs, v] using h1
  have ha1 : |1 + v.1| ≤ 1 := (le_max_left _ _).trans hadd.le
  have ha2 : |1 - v.1| ≤ 1 := (le_max_left _ _).trans hsub.le
  have hb1 : |t + v.2| ≤ 1 := (le_max_right _ _).trans hadd.le
  have hb2 : |t - v.2| ≤ 1 := (le_max_right _ _).trans hsub.le
  have hv1 : v.1 = 0 := by rw [abs_le] at ha1 ha2; linarith
  have hv2 : |v.2| = 1 := by
    rw [hv1, abs_zero, max_eq_right (abs_nonneg _)] at hv_norm
    exact hv_norm
  rcases abs_eq zero_le_one |>.mp hv2 with hpos | hneg
  · rw [hpos, abs_le] at hb1; linarith
  · rw [hneg, abs_le] at hb2; linarith

/-- Affirmative test: `ℝ` is microtransitive over `ℝ` (`IsMicrotransitiveOver ℝ ℝ`). -/
theorem sanity_isMicrotransitiveOver_real_pos : IsMicrotransitiveOver ℝ ℝ :=
  sanity_isMicrotransitive_real_pos

/-- Affirmative test: `ℂ` is microtransitive over `ℂ` (`IsMicrotransitiveOver ℂ ℂ`). -/
theorem sanity_isMicrotransitiveOver_complex_pos : IsMicrotransitiveOver ℂ ℂ := by
  intro ε hε
  refine ⟨ε, hε, fun x y hx hy hxy => ?_⟩
  obtain ⟨T, hTxy, hTbound⟩ := sanity_isLipschitzTransitiveOver_complex_pos x y hx hy
  rw [one_mul] at hTbound
  exact ⟨T, hTxy, hTbound.trans_lt hxy⟩

/-- Negative test: `ℝ × ℝ` with the sup norm (`ℓ^∞_2`) is not microtransitive over `ℝ`. -/
theorem sanity_isMicrotransitiveOver_sup_plane_neg : ¬ IsMicrotransitiveOver ℝ (ℝ × ℝ) :=
  sanity_isMicrotransitive_sup_plane_neg

/-- Affirmative test: `ℝ` is isometric to a real Hilbert space. -/
theorem sanity_isIsometricToHilbert_real_pos : IsIsometricToHilbert ℝ ℝ :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, ⟨LinearIsometryEquiv.refl ℝ ℝ⟩⟩

/-- Affirmative test: `ℂ` is isometric to a complex Hilbert space. -/
theorem sanity_isIsometricToHilbert_complex_pos : IsIsometricToHilbert ℂ ℂ :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, ⟨LinearIsometryEquiv.refl ℂ ℂ⟩⟩

/-- Negative test: `ℝ × ℝ` with the sup norm (`ℓ^∞_2`) is not isometric to any real Hilbert space
(fails the parallelogram law on `(1, 0)` and `(0, 1)`). -/
theorem sanity_isIsometricToHilbert_sup_plane_neg : ¬ IsIsometricToHilbert ℝ (ℝ × ℝ) := by
  rintro ⟨H, _, _, _, ⟨e⟩⟩
  have hpar := parallelogram_law_with_norm ℝ (e (1, 0)) (e (0, 1))
  rw [← map_add, ← map_sub, e.norm_map, e.norm_map, e.norm_map, e.norm_map] at hpar
  have h1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by show max ‖(1 : ℝ)‖ ‖(0 : ℝ)‖ = 1; norm_num
  have h2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by show max ‖(0 : ℝ)‖ ‖(1 : ℝ)‖ = 1; norm_num
  have h3 : ‖((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ))‖ = 1 := by
    show max ‖(1 : ℝ) + 0‖ ‖(0 : ℝ) + 1‖ = 1; norm_num
  have h4 : ‖((1 : ℝ), (0 : ℝ)) - ((0 : ℝ), (1 : ℝ))‖ = 1 := by
    show max ‖(1 : ℝ) - 0‖ ‖(0 : ℝ) - 1‖ = 1; norm_num
  rw [h1, h2, h3, h4] at hpar
  norm_num at hpar

/-- Affirmative test: `ℝ` is linearly isomorphic to a real Hilbert space. -/
theorem sanity_isIsomorphicToHilbert_real_pos : IsIsomorphicToHilbert ℝ ℝ :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, ⟨ContinuousLinearEquiv.refl ℝ ℝ⟩⟩

/-- Affirmative test: `ℂ` is linearly isomorphic to a complex Hilbert space. -/
theorem sanity_isIsomorphicToHilbert_complex_pos : IsIsomorphicToHilbert ℂ ℂ :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, ⟨ContinuousLinearEquiv.refl ℂ ℂ⟩⟩

/-- Negative test: `ℕ →ᵇ ℝ` (`ℓ^∞(ℕ)`) is not linearly isomorphic to any real Hilbert space
(Rademacher-sign parallelogram averages force `n ≤ (‖φ‖ · ‖φ⁻¹‖)²` for all `n : ℕ`). -/
theorem sanity_isIsomorphicToHilbert_linf_neg : ¬ IsIsomorphicToHilbert ℝ (ℕ →ᵇ ℝ) := by
  rintro ⟨H, _, _, _, ⟨φ⟩⟩
  -- Generalized parallelogram identity over all Rademacher sign assignments `Fin n → Bool`
  have hrademacher : ∀ (n : ℕ) (v : Fin n → H),
      ∑ ε : Fin n → Bool, ‖∑ i : Fin n, rademacherSign (ε i) • v i‖ ^ 2 =
        (2 : ℝ) ^ n * ∑ i : Fin n, ‖v i‖ ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro v
      simp
    | succ m ih =>
      intro v
      let eqv : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun ε => (ε 0, Fin.tail ε)
          left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
          right_inv := fun ε => Fin.cons_self_tail ε }
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
      have hsplit : ∀ (b : Bool) (ε' : Fin m → Bool),
          ∑ i : Fin (m + 1), rademacherSign (eqv (b, ε') i) • v i =
            rademacherSign b • v 0 + ∑ i : Fin m, rademacherSign (ε' i) • v i.succ := by
        intro b ε'
        rw [Fin.sum_univ_succ]
        rfl
      simp_rw [hsplit]
      rw [Fintype.sum_bool]
      have ht : rademacherSign true = 1 := rfl
      have hf : rademacherSign false = -1 := rfl
      simp only [ht, hf, one_smul, neg_smul, ← Finset.sum_add_distrib]
      have hpair : ∀ ε' : Fin m → Bool,
          ‖v 0 + ∑ i : Fin m, rademacherSign (ε' i) • v i.succ‖ ^ 2 +
            ‖-v 0 + ∑ i : Fin m, rademacherSign (ε' i) • v i.succ‖ ^ 2 =
          2 * ‖∑ i : Fin m, rademacherSign (ε' i) • v i.succ‖ ^ 2 + 2 * ‖v 0‖ ^ 2 := by
        intro ε'
        set a : H := ∑ i : Fin m, rademacherSign (ε' i) • v i.succ
        have hpar := parallelogram_law_with_norm ℝ a (v 0)
        have h1 : v 0 + a = a + v 0 := add_comm _ _
        have h2 : -v 0 + a = a - v 0 := by abel
        rw [h1, h2]
        nlinarith
      simp_rw [hpair]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        ih (fun i => v i.succ), Fin.sum_univ_succ]
      push_cast
      ring
  -- Pointwise evaluation of finite sums in `ℕ →ᵇ ℝ`
  have hsum_apply : ∀ {n : ℕ} (s : Finset (Fin n)) (g : Fin n → (ℕ →ᵇ ℝ)) (m : ℕ),
      (∑ i ∈ s, g i) m = ∑ i ∈ s, g i m := by
    intro n s g m
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg (g a m + ·) ih
  let M : ℝ := ‖(φ : (ℕ →ᵇ ℝ) →L[ℝ] H)‖
  let K : ℝ := ‖(φ.symm : H →L[ℝ] (ℕ →ᵇ ℝ))‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hK_nn : 0 ≤ K := norm_nonneg _
  -- Each standard unit vector `bcfSingle k` has norm `≥ 1`, so `1 ≤ K² ‖φ (bcfSingle k)‖²`
  have hlower_single : ∀ k : ℕ, 1 ≤ K ^ 2 * ‖φ (bcfSingle k)‖ ^ 2 := by
    intro k
    have hge1 : (1 : ℝ) ≤ ‖bcfSingle k‖ := by
      have h := BoundedContinuousFunction.norm_coe_le_norm (bcfSingle k) k
      have hval : (bcfSingle k) k = 1 := by
        change (if k = k then (1 : ℝ) else 0) = 1
        simp
      rw [hval, Real.norm_eq_abs, abs_one] at h
      exact h
    have hK : ‖bcfSingle k‖ ≤ K * ‖φ (bcfSingle k)‖ := by
      have h := (φ.symm : H →L[ℝ] (ℕ →ᵇ ℝ)).le_opNorm (φ (bcfSingle k))
      simpa using h
    have h1 : (1 : ℝ) ≤ K * ‖φ (bcfSingle k)‖ := hge1.trans hK
    nlinarith [mul_nonneg hK_nn (norm_nonneg (φ (bcfSingle k)))]
  -- For any `n`, every signed sum `∑ i, s(ε i) • bcfSingle i` has sup norm `≤ 1`
  have hn_bound : ∀ n : ℕ, (n : ℝ) ≤ K ^ 2 * M ^ 2 := by
    intro n
    have hupper : ∑ ε : Fin n → Bool,
        ‖∑ i : Fin n, rademacherSign (ε i) • φ (bcfSingle i.val)‖ ^ 2 ≤
        (2 : ℝ) ^ n * M ^ 2 := by
      calc ∑ ε : Fin n → Bool,
            ‖∑ i : Fin n, rademacherSign (ε i) • φ (bcfSingle i.val)‖ ^ 2
          ≤ ∑ _ε : Fin n → Bool, M ^ 2 := by
            refine Finset.sum_le_sum fun ε _ => ?_
            let xε : ℕ →ᵇ ℝ := ∑ i : Fin n, rademacherSign (ε i) • bcfSingle i.val
            have hxε_norm : ‖xε‖ ≤ 1 := by
              rw [BoundedContinuousFunction.norm_le zero_le_one]
              intro m
              rw [hsum_apply Finset.univ _ m, Real.norm_eq_abs]
              by_cases hm : m < n
              · let j : Fin n := ⟨m, hm⟩
                have hsingle : ∑ i : Fin n, (rademacherSign (ε i) • bcfSingle i.val) m =
                    rademacherSign (ε j) := by
                  rw [Finset.sum_eq_single j]
                  · change rademacherSign (ε j) * (if m = j.val then 1 else 0) = _
                    simp [j]
                  · intro i _ hij
                    have hne : m ≠ i.val := fun h => hij (Fin.ext h.symm)
                    change rademacherSign (ε i) * (if m = i.val then 1 else 0) = 0
                    simp [hne]
                  · intro hj; exact absurd (Finset.mem_univ j) hj
                rw [hsingle]
                dsimp only [rademacherSign]
                split_ifs <;> norm_num
              · have hzero : ∑ i : Fin n, (rademacherSign (ε i) • bcfSingle i.val) m = 0 := by
                  refine Finset.sum_eq_zero fun i _ => ?_
                  have hne : m ≠ i.val := fun h => hm (h ▸ i.isLt)
                  change rademacherSign (ε i) * (if m = i.val then 1 else 0) = 0
                  simp [hne]
                rw [hzero, abs_zero]
                exact zero_le_one
            have hφ_eq : ∑ i : Fin n, rademacherSign (ε i) • φ (bcfSingle i.val) = φ xε := by
              dsimp only [xε]
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => (map_smul φ _ _).symm
            rw [hφ_eq]
            have hleM : ‖φ xε‖ ≤ M := by
              calc ‖φ xε‖ ≤ M * ‖xε‖ := (φ : (ℕ →ᵇ ℝ) →L[ℝ] H).le_opNorm xε
                _ ≤ M * 1 := mul_le_mul_of_nonneg_left hxε_norm hM_nn
                _ = M := mul_one M
            nlinarith [norm_nonneg (φ xε)]
        _ = (2 : ℝ) ^ n * M ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast
            rfl
    have hchain : (2 : ℝ) ^ n * (n : ℝ) ≤ (2 : ℝ) ^ n * (K ^ 2 * M ^ 2) := by
      calc (2 : ℝ) ^ n * (n : ℝ)
          = (2 : ℝ) ^ n * ∑ _i : Fin n, (1 : ℝ) := by simp
        _ ≤ (2 : ℝ) ^ n * ∑ i : Fin n, K ^ 2 * ‖φ (bcfSingle i.val)‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum fun i _ => hlower_single i.val
        _ = K ^ 2 * ((2 : ℝ) ^ n * ∑ i : Fin n, ‖φ (bcfSingle i.val)‖ ^ 2) := by
            rw [← Finset.mul_sum]; ring
        _ = K ^ 2 * ∑ ε : Fin n → Bool,
              ‖∑ i : Fin n, rademacherSign (ε i) • φ (bcfSingle i.val)‖ ^ 2 := by
            rw [hrademacher n (fun i => φ (bcfSingle i.val))]
        _ ≤ K ^ 2 * ((2 : ℝ) ^ n * M ^ 2) :=
            mul_le_mul_of_nonneg_left hupper (sq_nonneg K)
        _ = (2 : ℝ) ^ n * (K ^ 2 * M ^ 2) := by ring
    exact le_of_mul_le_mul_left hchain (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
  let N : ℕ := Nat.ceil (K ^ 2 * M ^ 2) + 1
  have h1 := hn_bound N
  have h2 : K ^ 2 * M ^ 2 < (N : ℝ) := by
    have hceil : K ^ 2 * M ^ 2 ≤ (Nat.ceil (K ^ 2 * M ^ 2) : ℝ) := Nat.le_ceil _
    dsimp only [N]
    push_cast
    linarith
  linarith

/-- Affirmative test: every real inner product space is uniformly smooth (`IsUniformlySmooth`). -/
theorem sanity_isUniformlySmooth_hilbert_pos
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsUniformlySmooth H := by
  intro ε hε
  refine ⟨2 * ε, by linarith, fun t ht_pos ht_lt x y hx hy => ?_⟩
  have hpar := parallelogram_law_with_norm ℝ x (t • y)
  have hty : ‖t • y‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hy, mul_one]
  rw [hx, hty] at hpar
  set a : ℝ := ‖x + t • y‖
  set b : ℝ := ‖x - t • y‖
  have ha_nn : 0 ≤ a := norm_nonneg _
  have hb_nn : 0 ≤ b := norm_nonneg _
  have havg_sq : ((a + b) / 2) ^ 2 ≤ (1 + t ^ 2 / 2) ^ 2 := by
    have ham : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    have hsum : a ^ 2 + b ^ 2 = 2 * (1 + t ^ 2) := by linarith
    have h1 : ((a + b) / 2) ^ 2 ≤ 1 + t ^ 2 := by nlinarith
    have h2 : 1 + t ^ 2 ≤ (1 + t ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg (t ^ 2)]
    exact h1.trans h2
  have havg : (a + b) / 2 ≤ 1 + t ^ 2 / 2 := by
    nlinarith [add_nonneg ha_nn hb_nn, sq_nonneg t]
  nlinarith

/-- Affirmative test: `ℝ` is uniformly smooth. -/
theorem sanity_isUniformlySmooth_real_pos : IsUniformlySmooth ℝ :=
  sanity_isUniformlySmooth_hilbert_pos

/-- Negative test: `ℝ × ℝ` with the sup norm (`ℓ^∞_2`) is not uniformly smooth
(the corner at `(1, 1)` gives `ρ(t) ≥ t`, violating `ρ(t) ≤ (1/4) t`). -/
theorem sanity_isUniformlySmooth_sup_plane_neg : ¬ IsUniformlySmooth (ℝ × ℝ) := by
  intro hUS
  obtain ⟨δ, hδ, hstep⟩ := hUS (1 / 4) (by norm_num)
  let t : ℝ := min (δ / 2) 1
  have ht_pos : 0 < t := lt_min (by linarith) one_pos
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have ht_le_one : t ≤ 1 := min_le_right _ _
  have hx : ‖((1 : ℝ), (1 : ℝ))‖ = 1 := by show max ‖(1 : ℝ)‖ ‖(1 : ℝ)‖ = 1; norm_num
  have hy : ‖((1 : ℝ), (-1 : ℝ))‖ = 1 := by show max ‖(1 : ℝ)‖ ‖(-1 : ℝ)‖ = 1; norm_num
  have hbound := hstep t ht_pos ht_lt_δ (1, 1) (1, -1) hx hy
  have hadd : ‖((1 : ℝ), (1 : ℝ)) + t • ((1 : ℝ), (-1 : ℝ))‖ = 1 + t := by
    show max ‖(1 : ℝ) + t * 1‖ ‖(1 : ℝ) + t * (-1)‖ = 1 + t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_neg_one,
      abs_of_pos (by linarith), abs_of_nonneg (by linarith)]
    exact max_eq_left (by linarith)
  have hsub : ‖((1 : ℝ), (1 : ℝ)) - t • ((1 : ℝ), (-1 : ℝ))‖ = 1 + t := by
    show max ‖(1 : ℝ) - t * 1‖ ‖(1 : ℝ) - t * (-1)‖ = 1 + t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_neg_one, sub_neg_eq_add,
      abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
    exact max_eq_right (by linarith)
  rw [hadd, hsub] at hbound
  linarith

end CorePredicates

/-! ## Section 2: Theorem 1 Lie-Algebra & Orbit Predicates (`StatementDefs`) -/

section Theorem1Predicates

/-- Affirmative test: the full isometry subgroup `⊤` of any real inner product space is
microtransitive (`IsSubgroupMicrotransitive`). -/
theorem sanity_isSubgroupMicrotransitive_hilbert_pos
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsSubgroupMicrotransitive (⊤ : Subgroup (H ≃ₗᵢ[ℝ] H)) := by
  intro ε hε
  refine ⟨ε / 4, by linarith, fun x y hx hy hdist => ?_⟩
  obtain ⟨T, hTxy, hTbound⟩ := sanity_isLipschitzTransitiveOver_hilbert_pos x y hx hy
  refine ⟨T, Subgroup.mem_top T, hTxy, ?_⟩
  rw [norm_sub_rev] at hdist
  change ‖(T : H →L[ℝ] H) - ContinuousLinearMap.id ℝ H‖ < ε
  linarith

/-- Negative test: the trivial subgroup `⊥` on `ℂ` (as a real Hilbert space) is not
microtransitive (rational Pythagorean points near `1` on `S¹` cannot be reached by `I`). -/
theorem sanity_isSubgroupMicrotransitive_bot_complex_neg :
    ¬ IsSubgroupMicrotransitive (⊥ : Subgroup (ℂ ≃ₗᵢ[ℝ] ℂ)) := by
  intro hG
  obtain ⟨δ, hδ, hstep⟩ := hG 1 one_pos
  let r : ℝ := min (δ / 4) (1 / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
  have hden_pos : 0 < 1 + r ^ 2 := by positivity
  let y : ℂ := ⟨(1 - r ^ 2) / (1 + r ^ 2), (2 * r) / (1 + r ^ 2)⟩
  have hy_sq : ‖y‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [y]
    field_simp
    ring
  have hy : ‖y‖ = 1 := by nlinarith [norm_nonneg y, hy_sq]
  have hdiff_sq : ‖y - 1‖ ^ 2 ≤ 4 * r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (y - 1).re = -(2 * r ^ 2) / (1 + r ^ 2) := by
      simp only [Complex.sub_re, Complex.one_re, y]
      field_simp
      ring
    have him : (y - 1).im = (2 * r) / (1 + r ^ 2) := by
      simp only [Complex.sub_im, Complex.one_im, sub_zero, y]
    rw [hre, him]
    have hnum : (-(2 * r ^ 2) / (1 + r ^ 2)) * (-(2 * r ^ 2) / (1 + r ^ 2)) +
        (2 * r / (1 + r ^ 2)) * (2 * r / (1 + r ^ 2)) =
        (4 * r ^ 2) / (1 + r ^ 2) := by
      field_simp
      ring
    rw [hnum]
    rw [div_le_iff₀ hden_pos]
    nlinarith [sq_nonneg r]
  have hdist : ‖y - 1‖ < δ := by
    have hr_le : r ≤ δ / 4 := min_le_left _ _
    have hlt : 4 * r ^ 2 < δ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (y - 1), hdiff_sq, hlt]
  obtain ⟨T, hTmem, hT1, -⟩ := hstep (1 : ℂ) y norm_one hy hdist
  have hTid : T = 1 := Subgroup.mem_bot.mp hTmem
  rw [hTid] at hT1
  have him0 : (1 : ℂ).im = y.im := congrArg Complex.im hT1
  simp only [Complex.one_im, y] at him0
  have him_pos : 0 < (2 * r) / (1 + r ^ 2) := div_pos (by linarith) hden_pos
  linarith

/-- Affirmative test: `[I, I] = 0` (`opBracket`). -/
theorem sanity_opBracket_self_pos :
    opBracket (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) = 0 := by
  simp [opBracket]

/-- Negative test: non-commuting shift operators on `ℝ × ℝ` have nonzero `opBracket`. -/
theorem sanity_opBracket_noncomm_neg :
    opBracket ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((1 : ℝ), (0 : ℝ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((0 : ℝ), (1 : ℝ))) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => (L (1, 0)).1) h0
  simp [opBracket] at h1

/-- Affirmative test: `{0}` is a norm-closed real Lie subalgebra (`IsNormClosedLieSubalgebra`). -/
theorem sanity_isNormClosedLieSubalgebra_zero_pos :
    IsNormClosedLieSubalgebra ({0} : Set (ℝ →L[ℝ] ℝ)) := by
  refine ⟨isClosed_singleton, Set.mem_singleton 0, ?_, ?_, ?_⟩
  · rintro A rfl B rfl; simp
  · rintro c A rfl; simp
  · rintro A rfl B rfl; simp [opBracket]

/-- Negative test: `{0, I}` is not a norm-closed real Lie subalgebra (not closed under addition). -/
theorem sanity_isNormClosedLieSubalgebra_two_pts_neg :
    ¬ IsNormClosedLieSubalgebra ({0, ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)) := by
  rintro ⟨_, _, hadd, _, _⟩
  have hid : ContinuousLinearMap.id ℝ ℝ ∈ ({0, ContinuousLinearMap.id ℝ ℝ} : Set (ℝ →L[ℝ] ℝ)) :=
    Or.inr rfl
  have h2 := hadd _ hid _ hid
  rcases h2 with h0 | h1
  · have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h0; norm_num at this
  · have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h1; norm_num at this

/-- Affirmative test: `0` is exponentially skew-Hermitian (`IsExpSkewHermitian`). -/
theorem sanity_isExpSkewHermitian_zero_pos : IsExpSkewHermitian (0 : ℝ →L[ℝ] ℝ) := by
  intro t x
  rw [smul_zero, NormedSpace.exp_zero]
  rfl

/-- Negative test: the identity operator on `ℝ` is not exponentially skew-Hermitian
(`exp(1 • I)(1) = ∑ 1/n! ≥ 2 ≠ 1`). -/
theorem sanity_isExpSkewHermitian_id_neg :
    ¬ IsExpSkewHermitian (ContinuousLinearMap.id ℝ ℝ) := by
  intro h
  have h1 := h 1 (1 : ℝ)
  rw [one_smul, norm_one] at h1
  have hHas : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹)
      (NormedSpace.exp (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ)) := by
    have h0 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (ContinuousLinearMap.id ℝ ℝ)
    have hmap := h0.map (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous
    refine hmap.congr_fun fun n => ?_
    have hpow : ∀ k : ℕ, ((ContinuousLinearMap.id ℝ ℝ) ^ k) (1 : ℝ) = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ']
        exact ihm
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
      NormedSpace.expSeries_apply_eq, smul_apply, hpow n, smul_eq_mul, mul_one]
  have hge2 : (2 : ℝ) ≤ NormedSpace.exp (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) := by
    have hsum := sum_le_hasSum (Finset.range 2) (fun n _ => by positivity) hHas
    norm_num [Finset.sum_range_succ] at hsum
    exact hsum
  rw [Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
  linarith

/-- Affirmative test: `0 ∈ isotropySet {0} 1`. -/
theorem sanity_isotropySet_zero_pos :
    (0 : ℝ →L[ℝ] ℝ) ∈ isotropySet ({0} : Set (ℝ →L[ℝ] ℝ)) (1 : ℝ) :=
  ⟨Set.mem_singleton 0, rfl⟩

/-- Negative test: `I ∉ isotropySet Set.univ 1`. -/
theorem sanity_isotropySet_id_neg :
    ¬ (ContinuousLinearMap.id ℝ ℝ ∈ isotropySet (Set.univ : Set (ℝ →L[ℝ] ℝ)) (1 : ℝ)) := by
  intro h
  have h0 : (1 : ℝ) = 0 := h.2
  norm_num at h0

/-- Affirmative test: `0 ∈ orbitClosure {0} 1`. -/
theorem sanity_orbitClosure_zero_pos :
    (0 : ℝ) ∈ orbitClosure ({0} : Set (ℝ →L[ℝ] ℝ)) (1 : ℝ) :=
  subset_closure ⟨0, Set.mem_singleton 0, rfl⟩

/-- Negative test: `1 ∉ orbitClosure {0} 1`. -/
theorem sanity_orbitClosure_one_neg :
    ¬ ((1 : ℝ) ∈ orbitClosure ({0} : Set (ℝ →L[ℝ] ℝ)) (1 : ℝ)) := by
  have heq : {v : ℝ | ∃ S ∈ ({0} : Set (ℝ →L[ℝ] ℝ)), S (1 : ℝ) = v} = {0} := by
    ext v
    simp [eq_comm]
  rw [orbitClosure, heq, isClosed_singleton.closure_eq]
  norm_num

end Theorem1Predicates


/-! ## Section 3: Canonical Non-Vacuity Witnesses for All 5 Unconditional Headline Theorems -/

section NonVacuityWitnesses

/-- Canonical non-vacuity witness for unconditional `p15_theorem1`:
`W = EuclideanSpace ℝ (Fin 3)`, `G = ⊤`, `g = {S | S† = -S}`, `x₀ = e₀`,
nontrivial isotropy generator `K = curvatureR e₁ e₂`, and `f₀ = innerSL ℝ e₀`. -/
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
      (f₀ : StrongDual ℝ W) (_ : ‖f₀‖ ≤ 1 ∧ f₀ x₀ = 1), True := by
  have hDim : (2 : Cardinal) ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let G : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) := ⊤
  let g : Set (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    {S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) | ContinuousLinearMap.adjoint S = -S}
  have hg_lie : IsNormClosedLieSubalgebra g := by
    refine ⟨isClosed_eq ContinuousLinearMap.adjoint.continuous continuous_neg, ?_, ?_, ?_, ?_⟩
    · change ContinuousLinearMap.adjoint
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = -0
      simp
    · intro A hA B hB
      change ContinuousLinearMap.adjoint (A + B) = -(A + B)
      rw [map_add, hA, hB, neg_add]
    · intro c A hA
      change ContinuousLinearMap.adjoint (c • A) = -(c • A)
      rw [map_smulₛₗ, starRingEnd_apply, star_trivial, hA, smul_neg]
    · intro A hA B hB
      change ContinuousLinearMap.adjoint (A * B - B * A) = -(A * B - B * A)
      rw [map_sub]
      have hAB : ContinuousLinearMap.adjoint (A * B) =
          ContinuousLinearMap.adjoint B * ContinuousLinearMap.adjoint A :=
        ContinuousLinearMap.adjoint_comp A B
      have hBA : ContinuousLinearMap.adjoint (B * A) =
          ContinuousLinearMap.adjoint A * ContinuousLinearMap.adjoint B :=
        ContinuousLinearMap.adjoint_comp B A
      rw [hAB, hBA, hA, hB]
      simp [neg_mul, mul_neg]
  have hg_skew : ∀ S ∈ g, IsExpSkewHermitian S := by
    intro S hS t x
    have hadj_pow : ∀ n : ℕ, ContinuousLinearMap.adjoint (S ^ n) = (-1 : ℝ) ^ n • S ^ n := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, pow_zero, one_smul]
        exact ContinuousLinearMap.adjoint_id
      | succ m ihm =>
        rw [pow_succ']
        have hcomp : ContinuousLinearMap.adjoint (S * S ^ m) =
            ContinuousLinearMap.adjoint (S ^ m) * ContinuousLinearMap.adjoint S :=
          ContinuousLinearMap.adjoint_comp S (S ^ m)
        rw [hcomp, ihm, hS]
        have hcomm : S ^ m * S = S * S ^ m := (Commute.refl S).pow_left m
        rw [smul_mul_assoc, mul_neg, hcomm, pow_succ', neg_one_mul]
        ext v
        simp [smul_apply, neg_apply]
    have hsmul_pow : ∀ (r : ℝ) (n : ℕ), (r • S) ^ n = r ^ n • S ^ n := by
      intro r n
      induction n with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, pow_succ, pow_succ, ihk]
        apply ContinuousLinearMap.ext; intro v
        change (r ^ k • S ^ k) ((r • S) v) = (r ^ k * r) • (S ^ k) (S v)
        simp only [smul_apply, map_smul, smul_smul]
        rw [mul_comm]
    have hadj_exp : ContinuousLinearMap.adjoint (NormedSpace.exp (t • S)) =
        NormedSpace.exp ((-t) • S) := by
      have hHas1 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * t ^ n) • S ^ n)
          (NormedSpace.exp (t • S)) := by
        refine (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • S)).congr_fun fun n => ?_
        rw [NormedSpace.expSeries_apply_eq, hsmul_pow, smul_smul]
      have hHas2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * (-t) ^ n) • S ^ n)
          (NormedSpace.exp ((-t) • S)) := by
        refine (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) ((-t) • S)).congr_fun fun n => ?_
        rw [NormedSpace.expSeries_apply_eq, hsmul_pow, smul_smul]
      apply ContinuousLinearMap.ext; intro u
      apply ext_inner_right ℝ; intro v
      rw [ContinuousLinearMap.adjoint_inner_left]
      have hR : HasSum (fun n : ℕ => ⟪u, (((n.factorial : ℝ)⁻¹ * t ^ n) • S ^ n) v⟫_ℝ)
          ⟪u, NormedSpace.exp (t • S) v⟫_ℝ :=
        (hHas1.map (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) v)
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) v).continuous).map
          (innerSL ℝ u) (innerSL ℝ u).continuous
      have hL : HasSum (fun n : ℕ => ⟪(((n.factorial : ℝ)⁻¹ * (-t) ^ n) • S ^ n) u, v⟫_ℝ)
          ⟪NormedSpace.exp ((-t) • S) u, v⟫_ℝ := by
        have ha : HasSum (fun n : ℕ => ⟪v, (((n.factorial : ℝ)⁻¹ * (-t) ^ n) • S ^ n) u⟫_ℝ)
            ⟪v, NormedSpace.exp ((-t) • S) u⟫_ℝ :=
          (hHas2.map (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) u)
            (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) u).continuous).map
            (innerSL ℝ v) (innerSL ℝ v).continuous
        simpa only [real_inner_comm] using ha
      have hterm : (fun n : ℕ => ⟪u, (((n.factorial : ℝ)⁻¹ * t ^ n) • S ^ n) v⟫_ℝ) =
          fun n : ℕ => ⟪(((n.factorial : ℝ)⁻¹ * (-t) ^ n) • S ^ n) u, v⟫_ℝ := by
        ext n
        simp only [smul_apply, inner_smul_right, inner_smul_left,
          starRingEnd_apply, star_trivial]
        rw [← ContinuousLinearMap.adjoint_inner_left, hadj_pow n,
          smul_apply, inner_smul_left, starRingEnd_apply, star_trivial,
          neg_eq_neg_one_mul t, mul_pow]
        ring
      rw [hterm] at hR
      exact hR.unique hL
    have hcancel : NormedSpace.exp ((-t) • S) * NormedSpace.exp (t • S) = 1 := by
      have hcomm : Commute ((-t) • S) (t • S) := by
        change ((-t) • S) * (t • S) = (t • S) * ((-t) • S)
        apply ContinuousLinearMap.ext; intro v
        change ((-t) • S) ((t • S) v) = (t • S) (((-t) • S) v)
        simp only [smul_apply, map_smul, smul_smul]
        rw [mul_comm]
      have hball : ∀ Z : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
          Z ∈ Metric.eball (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
            (NormedSpace.expSeries ℝ
              (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))).radius :=
        fun Z => (NormedSpace.expSeries_radius_eq_top ℝ
          (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))).symm ▸ edist_lt_top Z 0
      have hsum0 : (-t) • S + t • S = 0 := by
        apply ContinuousLinearMap.ext; intro v
        change (-t) • S v + t • S v = 0
        rw [← add_smul, neg_add_cancel, zero_smul]
      rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm (hball _) (hball _),
        hsum0, NormedSpace.exp_zero]
    have hsq : ‖NormedSpace.exp (t • S) x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← ContinuousLinearMap.adjoint_inner_right, hadj_exp]
      have hx_eq : NormedSpace.exp ((-t) • S) (NormedSpace.exp (t • S) x) = x := by
        have h := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L x)
          hcancel
        exact h
      rw [hx_eq]
    nlinarith [norm_nonneg (NormedSpace.exp (t • S) x), norm_nonneg x]
  have hg_norm : ∀ T ∈ G, ∀ S ∈ g,
      (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) * S *
        (T.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∈ g := by
    intro T _ S hS
    have hT_adj : ContinuousLinearMap.adjoint
        (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (T.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      apply ContinuousLinearMap.ext; intro u
      apply ext_inner_right ℝ; intro v
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h := T.inner_map_map (T.symm u) v
      simpa using h
    have hTs_adj : ContinuousLinearMap.adjoint
        (T.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      apply ContinuousLinearMap.ext; intro u
      apply ext_inner_right ℝ; intro v
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h := T.symm.inner_map_map (T u) v
      simpa using h
    change ContinuousLinearMap.adjoint
        ((T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) * S *
          (T.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) =
      -((T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) * S *
          (T.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    have h1 : ContinuousLinearMap.adjoint
        ((T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) * S *
          (T.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) =
        ContinuousLinearMap.adjoint
            (T.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) *
          ContinuousLinearMap.adjoint
            ((T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) * S) :=
      ContinuousLinearMap.adjoint_comp _ _
    have h2 : ContinuousLinearMap.adjoint
        ((T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) * S) =
        ContinuousLinearMap.adjoint S *
          ContinuousLinearMap.adjoint
            (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      ContinuousLinearMap.adjoint_comp _ _
    rw [h1, h2, hT_adj, hTs_adj, hS]
    simp [mul_neg, neg_mul, mul_assoc]
  have hx₀ : ‖e3_0‖ = 1 := by
    have hsq : ‖e3_0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      norm_num [e3_0]
    nlinarith [norm_nonneg e3_0]
  let K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := curvatureR e3_1 e3_2
  have hK_mem : K ∈ g := by
    change ContinuousLinearMap.adjoint K = -K
    apply ContinuousLinearMap.ext; intro u
    apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [K, curvatureR, sub_apply, ContinuousLinearMap.smulRight_apply,
      neg_apply, innerSL_apply_apply, inner_sub_right, inner_sub_left,
      inner_smul_right, inner_smul_left, inner_neg_left, starRingEnd_apply, star_trivial]
    rw [real_inner_comm u e3_2, real_inner_comm u e3_1]
    ring
  have hK_x₀ : K e3_0 = 0 := by
    have h10 : ⟪e3_1, e3_0⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three, e3_0, e3_1]
    have h20 : ⟪e3_2, e3_0⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three, e3_0, e3_2]
    simp [K, curvatureR, h10, h20]
  have hK_ne : K ≠ 0 := by
    intro h0
    have h1 := congrArg
      (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => (L e3_1).ofLp 2) h0
    have h11 : ⟪e3_1, e3_1⟫_ℝ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three, e3_1]
    have h21 : ⟪e3_2, e3_1⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three, e3_1, e3_2]
    simp only [K, curvatureR, sub_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, zero_apply] at h1
    rw [h11, h21, one_smul, zero_smul, sub_zero] at h1
    simp [e3_2] at h1
  have hf₀ : ‖(innerSL ℝ e3_0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))‖ ≤ 1 ∧
      (innerSL ℝ e3_0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) e3_0 = 1 := by
    refine ⟨ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_, ?_⟩
    · rw [innerSL_apply_apply, Real.norm_eq_abs, one_mul]
      simpa [hx₀] using abs_real_inner_le_norm e3_0 w
    · rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hx₀, one_pow]
  exact ⟨EuclideanSpace ℝ (Fin 3), inferInstance, inferInstance, inferInstance, inferInstance,
    sanity_isUniformlySmooth_hilbert_pos, hDim, G, sanity_isSubgroupMicrotransitive_hilbert_pos,
    g, hg_lie, hg_skew, hg_norm, e3_0, hx₀, ⟨K, ⟨hK_mem, hK_x₀⟩, hK_ne⟩,
    innerSL ℝ e3_0, hf₀, trivial⟩

/-- Canonical non-vacuity witness for unconditional `p15_theorem2`: `𝕜 = ℝ`, `Y = ℝ`. -/
theorem p15_theorem2_nonvacuous :
    ∃ (𝕜 : Type) (_ : RCLike 𝕜)
      (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : NormedSpace 𝕜 Y)
      (_ : IsScalarTower ℝ 𝕜 Y) (_ : CompleteSpace Y)
      (_ : IsMicrotransitiveOver 𝕜 Y), True :=
  ⟨ℝ, inferInstance, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, sanity_isMicrotransitiveOver_real_pos, trivial⟩

/-- Canonical non-vacuity witness for unconditional `p15_theorem3`:
`𝕜 = ℝ`, infinite-dimensional Hilbert space `X = lp (fun _ : ℕ => ℝ) 2`, and `Λ = 4`. -/
theorem p15_theorem3_nonvacuous :
    ∃ (𝕜 : Type) (_ : RCLike 𝕜)
      (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : NormedSpace 𝕜 X)
      (_ : IsScalarTower ℝ 𝕜 X) (_ : CompleteSpace X)
      (_ : ¬ Module.Finite 𝕜 X)
      (Λ : ℝ) (_ : 0 < Λ) (_ : IsLipschitzTransitiveOver 𝕜 X Λ), True := by
  have hInf : ¬ Module.Finite ℝ (lp (fun _ : ℕ => ℝ) 2) := by
    intro hfin
    have hli : LinearIndependent ℝ (fun n : ℕ => lp.single (2 : ENNReal) n (1 : ℝ)) := by
      rw [linearIndependent_iff']
      intro s g hsum i hi
      have h0 := congrArg (fun f : lp (fun _ : ℕ => ℝ) 2 => f i) hsum
      rw [lp.coeFn_sum, lp.coeFn_zero, Finset.sum_apply, Pi.zero_apply] at h0
      have heval : ∑ j ∈ s, (g j • lp.single (2 : ENNReal) j (1 : ℝ)) i = g i := by
        rw [Finset.sum_eq_single i]
        · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_self, mul_one]
        · intro j _ hji
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply_ne (hij := hji.symm),
            mul_zero]
        · intro hni; exact absurd hi hni
      rw [heval] at h0
      exact h0
    have hcard : Cardinal.aleph0 ≤ Module.rank ℝ (lp (fun _ : ℕ => ℝ) 2) := by
      simpa [Cardinal.mk_nat] using hli.cardinal_le_rank
    exact not_lt_of_ge hcard (Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ => ℝ) 2))
  exact ⟨ℝ, inferInstance, lp (fun _ : ℕ => ℝ) 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hInf, 4, by norm_num,
    sanity_isLipschitzTransitiveOver_hilbert_pos, trivial⟩

/-- Canonical non-vacuity witness for unconditional `p15_main_theorem`: `𝕜 = ℂ`, `Y = ℂ`. -/
theorem p15_main_theorem_nonvacuous :
    ∃ (𝕜 : Type) (_ : RCLike 𝕜)
      (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : NormedSpace 𝕜 Y)
      (_ : IsScalarTower ℝ 𝕜 Y) (_ : CompleteSpace Y)
      (_ : IsMicrotransitiveOver 𝕜 Y), True :=
  ⟨ℂ, inferInstance, ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, sanity_isMicrotransitiveOver_complex_pos, trivial⟩

/-- Canonical non-vacuity witness for unconditional `p15_solves_problem_1_5`
(unfolding `Problem_1_5.{u}`): `X = ℝ`. -/
theorem p15_solves_problem_1_5_nonvacuous :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : IsMicrotransitive X), True :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, sanity_isMicrotransitive_real_pos, trivial⟩

end NonVacuityWitnesses

end MicrotransitiveBanachSpacesAreHilbert.Problem15

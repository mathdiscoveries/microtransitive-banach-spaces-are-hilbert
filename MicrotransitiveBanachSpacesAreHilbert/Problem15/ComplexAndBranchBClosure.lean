/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.CasimirDynkinBounds
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.NewtonBCH
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BCocycleLift
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BQuaternionHopf
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BQuatAction
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BProjectivePlane
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BDyadicAndComplexT1
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Part II: Complex Structures and the Closure of Branch B (Section B6 topology)

The topological and algebraic steps of the proof, Section B6, that need no analytic input:

* `hopfMap_eq_hopfFormula`, `hopfMap_eq_conj` (the formula check): the Hopf map of the
  statement is the `(k, j, i)`-coordinate vector of `q⁻¹ i q` for `q = x₀ + x₁ i + x₂ j + x₃ k`;
  `hopfMap_ne_perm_conj_k`: it is not `q ↦ q k q⁻¹` in any coordinate order.
* `lineSet_finrank_ne_two` (case `c = 1`): a subspace of `ℝ³` closed under the cross product
  is not two-dimensional; with `lineSet_cross_mem` this rules out `dim l(y) = 2`.
* `case_c2_contradiction` (case `c = 2`): a homotopy of line fields from `q ↦ ℝ (q e q⁻¹)` to a
  constant, through any covering map of `S²`, contradicts `HopfFibrationNotNullHomotopic`.
* `case_c3_contradiction` (case `c = 3`): an exact local `Sp(1)`-cocycle along a homotopy from
  `q ↦ q y` to a constant contradicts `IdS3NotNullHomotopic`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Quaternion unitInterval

section HopfFormula

/-- The Hopf map of the statement is `hopfFormula`. -/
theorem hopfMap_eq_hopfFormula : hopfMap = hopfFormula := rfl

/-- **Formula check for `hopfMap`.** For `q = x₀ + x₁ i + x₂ j + x₃ k` on `S³`, `hopfMap x` is the
`(k, j, i)`-coordinate vector of `q̄ i q = q⁻¹ i q`. -/
theorem hopfMap_eq_conj (x : Sph3) :
    ((hopfMap x : Sph2) : EuclideanSpace ℝ (Fin 3)) =
      revCoords (star (quatOf x) * qI * quatOf x) :=
  hopfFormula_eq_conj x

/-- `hopfMap` is not `q ↦ q k q⁻¹` under any permutation of the coordinates of `S²`. -/
theorem hopfMap_ne_perm_conj_k (perm : Equiv.Perm (Fin 3)) :
    ∃ x : Sph3, (fun m => (hopfMap x : EuclideanSpace ℝ (Fin 3)) m) ≠
      fun m => pureCoords (quatOf x * qK * star (quatOf x)) (perm m) :=
  hopfFormula_ne_perm_conj_k perm

end HopfFormula

section CaseC1

/-- **Case `c = 1`.** A subspace of `ℝ³` closed under the cross product is not
two-dimensional. -/
theorem lineSet_finrank_ne_two (L : Submodule ℝ (Fin 3 → ℝ))
    (hcross : ∀ a ∈ L, ∀ b ∈ L, crossProduct a b ∈ L) : Module.finrank ℝ L ≠ 2 := by
  intro h2
  let b := Module.finBasisOfFinrankEq ℝ L h2
  set u : Fin 3 → ℝ := (b 0 : Fin 3 → ℝ)
  set v : Fin 3 → ℝ := (b 1 : Fin 3 → ℝ)
  have hli : LinearIndependent ℝ ![u, v] := by
    have h := b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    convert h using 1
    funext i; fin_cases i <;> rfl
  have hw : crossProduct u v ≠ 0 := crossProduct_ne_zero_of_linearIndependent hli
  have hwL : crossProduct u v ∈ L := hcross u (b 0).2 v (b 1).2
  set w := crossProduct u v with hw_def
  have hwu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact dot_self_cross u v
  have hwv : w ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact dot_cross_self u v
  have hww : w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_self_eq_zero.1 h)
  let f : Fin 3 → L := ![⟨w, hwL⟩, b 0, b 1]
  have hf : LinearIndependent ℝ f := by
    refine LinearIndependent.of_comp L.subtype ?_
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Function.comp_apply, f, Submodule.subtype_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hg
    change g 0 • w + g 1 • u + g 2 • v = 0 at hg
    have hg0 : g 0 = 0 := by
      have := congrArg (fun x => w ⬝ᵥ x) hg
      simp only [dotProduct_add, dotProduct_smul, hwu, hwv, smul_eq_mul, mul_zero, add_zero,
        dotProduct_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hww
    rw [hg0, zero_smul, zero_add] at hg
    have hc := Fintype.linearIndependent_iff.1 hli ![g 1, g 2] (by
      rw [Fin.sum_univ_two]; simpa using hg)
    intro i
    fin_cases i
    · exact hg0
    · simpa using hc 0
    · simpa using hc 1
  have := hf.fintype_card_le_finrank
  rw [h2, Fintype.card_fin] at this
  omega

end CaseC1

section CaseC2

/-- **Case `c = 2` (topology).** Let `p : S² → X` be a covering map (for the proof, the
quotient map onto the projective plane of `s`), `Φ : [0, 1] × S³ → X` a homotopy from
`p ∘ (q ↦ q e q⁻¹)` to a constant. Then the Hopf map is null-homotopic, contradicting
`HopfFibrationNotNullHomotopic`. -/
theorem case_c2_contradiction (hHopf : HopfFibrationNotNullHomotopic) {X : Type*}
    [TopologicalSpace X] {p : Sph2 → X} (cov : IsCoveringMap p) (v : Sph2)
    (Φ : C(I × Sph3, X)) (h0 : ∀ x, Φ (0, x) = p (conjSph v x)) (x₁ : X)
    (h1 : ∀ x, Φ (1, x) = x₁) : False := by
  have : PreconnectedSpace Sph3 := by
    rw [← isPreconnected_iff_preconnectedSpace]
    refine isPreconnected_sphere ?_ 0 1
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by norm_num : (1 : ℕ) < 4)
  obtain ⟨F, hF0, -, hF1⟩ := covering_homotopy_lift_const cov Φ
    ⟨conjSph v, continuous_conjSph v⟩ h0 x₁ h1
  apply hHopf
  rw [hopfMap_eq_hopfFormula]
  obtain ⟨x₀⟩ : Nonempty Sph3 := ⟨⟨toE4 qI, by
    rw [mem_sphere_zero_iff_norm, norm_toE4]
    exact norm_eq_one_of_sq (by rw [norm_sq_eq_sum]; simp [qI])⟩⟩
  exact hopf_nullHomotopic_of_conj_nullHomotopic v
    ⟨F, F (1, x₀), F.continuous, hF0, fun x => hF1 x x₀⟩

end CaseC2

section CaseC3

/-- **Case `c = 3` (topology).** Let `q` be an exact local `Sp(1)`-cocycle on a pseudometric
space `M` (local uniqueness and the cocycle identity of the proof, Section B6), and
`Φ : [0, 1] × Sp(1) → M` a homotopy from a map compatible with `q` in the sense
`u' = q (Φ (0, u)) (Φ (0, u')) * u` (as for `u ↦ u y`) to a constant. Then the identity of
`S³` is null-homotopic, contradicting `IdS3NotNullHomotopic`. -/
theorem case_c3_contradiction (hId : IdS3NotNullHomotopic) {M : Type*} [PseudoMetricSpace M]
    {q : M → M → Metric.sphere (0 : ℍ[ℝ]) 1} {δ : ℝ} (hq : IsLocalCocycle q δ)
    (Φ : C(I × Metric.sphere (0 : ℍ[ℝ]) 1, M)) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hf₀ : ∀ u u' : Metric.sphere (0 : ℍ[ℝ]) 1, dist u u' < η₀ →
      u' = q (Φ (0, u)) (Φ (0, u')) * u)
    (z : M) (h1 : ∀ u, Φ (1, u) = z) : False := by
  have : PreconnectedSpace (Metric.sphere (0 : ℍ[ℝ]) 1) := by
    rw [← isPreconnected_iff_preconnectedSpace]
    refine isPreconnected_sphere ?_ 0 1
    rw [Quaternion.rank_eq_four]
    exact_mod_cast (by norm_num : (1 : ℕ) < 4)
  obtain ⟨F, hF0, hF1⟩ := cocycle_homotopy_lift_const hq Φ (ContinuousMap.id _) hη₀
    (fun u u' h => hf₀ u u' h) z h1
  apply hId
  let one : Metric.sphere (0 : ℍ[ℝ]) 1 := 1
  refine ⟨fun p => sp1Equiv (F (p.1, sp1Equiv.symm p.2)), sp1Equiv (F (1, one)), ?_,
    fun x => ?_, fun x => ?_⟩
  · exact sp1Equiv.continuous.comp
      (F.continuous.comp (continuous_fst.prodMk (sp1Equiv.symm.continuous.comp continuous_snd)))
  · change sp1Equiv (F (0, sp1Equiv.symm x)) = x
    rw [hF0]
    exact sp1Equiv.apply_symm_apply x
  · change sp1Equiv (F (1, sp1Equiv.symm x)) = sp1Equiv (F (1, one))
    rw [hF1 (sp1Equiv.symm x) one]

end CaseC3

/-! ## Section B6: Full Branch-B Topological Closure and Theorem 3 (`p15_theorem3_of_lemma6`) -/

section BranchBClosureB6

open Filter Topology Metric
open scoped InnerProductSpace InnerProduct

universe u

private theorem re_conj_pure_eq_zero (q e : ℍ[ℝ]) (he : e.re = 0) :
    (q * e * star q).re = 0 := by
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, he]
  ring

private theorem mul_star_eq_one_of_norm_one {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q * star q = 1 := by
  have hsq : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    have h := norm_sq_eq_sum q; rw [hq, one_pow] at h; exact h.symm
  ext
  · simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, Quaternion.re_one]
    nlinarith
  · simp only [Quaternion.imI_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, Quaternion.imI_one]; ring
  · simp only [Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, Quaternion.imJ_one]; ring
  · simp only [Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, Quaternion.imK_one]; ring

private def conjHomeoOfIso {A B : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B) :
    (A →L[ℝ] A) ≃ₜ (B →L[ℝ] B) :=
  { toFun := fun T =>
      e.toLinearIsometry.toContinuousLinearMap.comp
        (T.comp e.symm.toLinearIsometry.toContinuousLinearMap)
    invFun := fun T =>
      e.symm.toLinearIsometry.toContinuousLinearMap.comp
        (T.comp e.toLinearIsometry.toContinuousLinearMap)
    left_inv := fun T => by ext v; simp
    right_inv := fun T => by ext v; simp
    continuous_toFun :=
      (ContinuousLinearMap.compL ℝ B A B e.toLinearIsometry.toContinuousLinearMap).continuous.comp
        ((ContinuousLinearMap.compL ℝ B A A).flip
          e.symm.toLinearIsometry.toContinuousLinearMap).continuous
    continuous_invFun :=
      (ContinuousLinearMap.compL ℝ A B A e.symm.toLinearIsometry.toContinuousLinearMap).continuous.comp
        ((ContinuousLinearMap.compL ℝ A B B).flip
          e.toLinearIsometry.toContinuousLinearMap).continuous }

private theorem isExpSkewHermitian_of_isometry_intertwine
    {A B : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (ι : A →ₗᵢ[ℝ] B) {S : B →L[ℝ] B} {T : A →L[ℝ] A}
    (hS : IsExpSkewHermitian S) (hint : ∀ w : A, ι (T w) = S (ι w)) :
    IsExpSkewHermitian T := by
  intro t w
  have hpow : ∀ n : ℕ, ι (((t • T) ^ n) w) = ((t • S) ^ n) (ι w) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        smul_apply, smul_apply, map_smul, hint, ih]
  have hsum1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • T)).map
    (ContinuousLinearMap.apply ℝ A w).toAddMonoidHom
    (ContinuousLinearMap.apply ℝ A w).continuous).map
    ι.toContinuousLinearMap.toAddMonoidHom ι.toContinuousLinearMap.continuous
  have hsum2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • S)).map
    (ContinuousLinearMap.apply ℝ B (ι w)).toAddMonoidHom
    (ContinuousLinearMap.apply ℝ B (ι w)).continuous
  have heq : ι (NormedSpace.exp (t • T) w) = NormedSpace.exp (t • S) (ι w) :=
    (hsum1.congr_fun fun n => by
      change (n.factorial : ℝ)⁻¹ • ((t • S) ^ n) (ι w) =
        ι ((n.factorial : ℝ)⁻¹ • (((t • T) ^ n) w))
      rw [map_smul, hpow n]).unique hsum2
  rw [← ι.norm_map, heq, hS t (ι w), ι.norm_map]

private theorem open_mapping_ball_of_bound
    {A B : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (f : A →ₗ[ℝ] B) (C : ℝ) (hf_bdd : ∀ x : A, ‖f x‖ ≤ C * ‖x‖)
    (hf_surj : Function.Surjective f) :
    ∃ r > 0, ∀ y : B, ‖y‖ < r → ∃ x : A, ‖x‖ < 1 ∧ f x = y := by
  let fL : A →L[ℝ] B := f.mkContinuous C hf_bdd
  have hOpen : IsOpen (fL '' Metric.ball (0 : A) 1) :=
    fL.isOpenMap hf_surj _ Metric.isOpen_ball
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.1 hOpen 0 ⟨0, Metric.mem_ball_self zero_lt_one, map_zero fL⟩
  refine ⟨r, hr_pos, fun y hy => ?_⟩
  obtain ⟨x, hx, hfx⟩ := hr_sub (by rwa [Metric.mem_ball, dist_zero_right])
  exact ⟨x, by rwa [Metric.mem_ball, dist_zero_right] at hx, hfx⟩

/-- Explicit unit quaternion exponential `expPureQuat a ∈ Sp(1)` for `a : Fin 3 → ℝ`. -/
noncomputable def expPureQuat (a : Fin 3 → ℝ) : Metric.sphere (0 : ℍ[ℝ]) 1 :=
  ⟨if ‖pureQuatL a‖ = 0 then 1
   else ⟨Real.cos ‖pureQuatL a‖,
     (Real.sin ‖pureQuatL a‖ / ‖pureQuatL a‖) * a 0,
     (Real.sin ‖pureQuatL a‖ / ‖pureQuatL a‖) * a 1,
     (Real.sin ‖pureQuatL a‖ / ‖pureQuatL a‖) * a 2⟩, by
    rw [mem_sphere_zero_iff_norm]
    split_ifs with h0
    · simp
    · apply norm_eq_one_of_sq
      rw [norm_sq_eq_sum]
      have hsq : ‖pureQuatL a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
        rw [norm_sq_eq_sum]; simp [pureQuatL]
      have hcs := Real.cos_sq_add_sin_sq ‖pureQuatL a‖
      have hr : ‖pureQuatL a‖ ≠ 0 := h0
      simp only []
      calc Real.cos ‖pureQuatL a‖ ^ 2 +
            (Real.sin ‖pureQuatL a‖ / ‖pureQuatL a‖ * a 0) ^ 2 +
            (Real.sin ‖pureQuatL a‖ / ‖pureQuatL a‖ * a 1) ^ 2 +
            (Real.sin ‖pureQuatL a‖ / ‖pureQuatL a‖ * a 2) ^ 2
          = Real.cos ‖pureQuatL a‖ ^ 2 +
            (Real.sin ‖pureQuatL a‖ ^ 2 / ‖pureQuatL a‖ ^ 2) * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) := by
              field_simp [hr]; ring
        _ = Real.cos ‖pureQuatL a‖ ^ 2 + Real.sin ‖pureQuatL a‖ ^ 2 := by
              rw [← hsq]; field_simp [hr]
        _ = 1 := hcs⟩

theorem expPureQuat_zero : expPureQuat 0 = 1 := by
  apply Subtype.ext
  have h0 : ‖pureQuatL 0‖ = 0 := by rw [map_zero, norm_zero]
  change (if ‖pureQuatL 0‖ = 0 then (1 : ℍ[ℝ]) else _) = 1
  rw [ite_eq_left h0]

theorem norm_expPureQuat_sub_one_le (a : Fin 3 → ℝ) :
    ‖(expPureQuat a : ℍ[ℝ]) - 1‖ ≤ ‖pureQuatL a‖ := by
  by_cases h0 : ‖pureQuatL a‖ = 0
  · have h1 : (expPureQuat a : ℍ[ℝ]) = 1 := by
      change (if ‖pureQuatL a‖ = 0 then (1 : ℍ[ℝ]) else _) = 1; rw [ite_eq_left h0]
    rw [h1, sub_self, norm_zero, h0]
  · set r : ℝ := ‖pureQuatL a‖
    have hr0 : 0 ≤ r := norm_nonneg _
    have hsq_a : r ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
      rw [norm_sq_eq_sum]; simp [pureQuatL]
    have hexp_val : (expPureQuat a : ℍ[ℝ]) =
        ⟨Real.cos r, (Real.sin r / r) * a 0, (Real.sin r / r) * a 1, (Real.sin r / r) * a 2⟩ := by
      change (if ‖pureQuatL a‖ = 0 then _ else _) = _
      rw [ite_eq_right h0]
    have hdiff_sq : ‖(expPureQuat a : ℍ[ℝ]) - 1‖ ^ 2 = 2 - 2 * Real.cos r := by
      rw [norm_sq_eq_sum, hexp_val]
      simp only [Quaternion.re_sub, Quaternion.imI_sub,
        Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_one, Quaternion.imI_one,
        Quaternion.imJ_one, Quaternion.imK_one, sub_zero]
      have hcs := Real.cos_sq_add_sin_sq r
      calc (Real.cos r - 1) ^ 2 + (Real.sin r / r * a 0) ^ 2 +
            (Real.sin r / r * a 1) ^ 2 + (Real.sin r / r * a 2) ^ 2
          = (Real.cos r - 1) ^ 2 + (Real.sin r ^ 2 / r ^ 2) * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) := by
              field_simp [h0]; ring
        _ = (Real.cos r - 1) ^ 2 + Real.sin r ^ 2 := by rw [← hsq_a]; field_simp [h0]
        _ = 2 - 2 * Real.cos r := by linarith
    have hle : 2 - 2 * Real.cos r ≤ r ^ 2 := by
      have h1 : 2 - 2 * Real.cos r = 4 * (Real.sin (r / 2)) ^ 2 := by
        have hcos := Real.cos_two_mul (r / 2)
        have hcs := Real.cos_sq_add_sin_sq (r / 2)
        rw [show 2 * (r / 2) = r by ring] at hcos; nlinarith
      have h2 : |Real.sin (r / 2)| ≤ |r / 2| := Real.abs_sin_le_abs
      have h3 : (Real.sin (r / 2)) ^ 2 ≤ (r / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (r / 2)), ← sq_abs (r / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      nlinarith
    nlinarith [norm_nonneg ((expPureQuat a : ℍ[ℝ]) - 1)]

theorem IsQuatUnits.rep_expPureQuat {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {j₁ j₂ j₃ : Y →L[ℝ] Y} (hJ : IsQuatUnits j₁ j₂ j₃) (a : Fin 3 → ℝ) :
    hJ.rep (expPureQuat a : ℍ[ℝ]) = NormedSpace.exp (hJ.rep (pureQuatL a)) := by
  by_cases h0 : ‖pureQuatL a‖ = 0
  · have ha : pureQuatL a = 0 := norm_eq_zero.1 h0
    have h1 : (expPureQuat a : ℍ[ℝ]) = 1 := by
      change (if ‖pureQuatL a‖ = 0 then (1 : ℍ[ℝ]) else _) = 1; rw [ite_eq_left h0]
    rw [h1, ha, map_one, map_zero, NormedSpace.exp_zero]
  · set r : ℝ := ‖pureQuatL a‖
    have hr : r ≠ 0 := h0
    set u : Y →L[ℝ] Y := r⁻¹ • hJ.rep (pureQuatL a)
    have hu_sq : u * u = -1 := by
      have hp_sq : pureQuatL a * pureQuatL a = -(r ^ 2) • (1 : ℍ[ℝ]) := by
        have hsq : r ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
          rw [norm_sq_eq_sum]; simp [pureQuatL]
        ext <;> simp [pureQuatL] <;> linarith
      dsimp only [u]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul hJ.rep (pureQuatL a) (pureQuatL a),
        hp_sq, map_smul, map_one, smul_smul]
      have : r⁻¹ * r⁻¹ * -(r ^ 2) = -1 := by field_simp [hr]
      rw [this, neg_one_smul]
    have hJ_eq : hJ.rep (pureQuatL a) = r • u := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    have hexp_val : (expPureQuat a : ℍ[ℝ]) =
        ⟨Real.cos r, (Real.sin r / r) * a 0, (Real.sin r / r) * a 1, (Real.sin r / r) * a 2⟩ := by
      change (if ‖pureQuatL a‖ = 0 then _ else _) = _
      rw [ite_eq_right h0]
    rw [hJ_eq, exp_smul_eq_cos_add_sin hu_sq r, hexp_val, hJ.rep_apply]
    simp only [u, hJ.rep_pureQuatL, smul_add, smul_smul, div_eq_mul_inv, mul_assoc, add_assoc]

/-- Local quaternion logarithm near `1 ∈ Sp(1)` via `Real.arcsin`. -/
theorem exists_expPureQuat_of_dist_one {q : Metric.sphere (0 : ℍ[ℝ]) 1}
    (hq : dist (q : ℍ[ℝ]) 1 < 1 / 100) :
    ∃ a : Fin 3 → ℝ, expPureQuat a = q ∧ ‖pureQuatL a‖ ≤ 2 * dist (q : ℍ[ℝ]) 1 := by
  have hnorm1 : ‖(q : ℍ[ℝ])‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
  have hre_pos : 0 < (q : ℍ[ℝ]).re := by
    have h1 : |(q : ℍ[ℝ]).re - 1| ≤ ‖(q : ℍ[ℝ]) - 1‖ := by
      have hsq := norm_sq_eq_sum ((q : ℍ[ℝ]) - 1)
      have hle : ((q : ℍ[ℝ]).re - 1) ^ 2 ≤ ‖(q : ℍ[ℝ]) - 1‖ ^ 2 := by
        simp only [Quaternion.re_sub, Quaternion.re_one] at hsq
        nlinarith [sq_nonneg ((q : ℍ[ℝ]) - 1).imI, sq_nonneg ((q : ℍ[ℝ]) - 1).imJ,
          sq_nonneg ((q : ℍ[ℝ]) - 1).imK]
      rw [← sq_abs] at hle
      nlinarith [abs_nonneg ((q : ℍ[ℝ]).re - 1), norm_nonneg ((q : ℍ[ℝ]) - 1)]
    rw [dist_eq_norm] at hq
    linarith [(abs_le.1 (h1.trans hq.le)).1]
  set v : Fin 3 → ℝ := ![(q : ℍ[ℝ]).imI, (q : ℍ[ℝ]).imJ, (q : ℍ[ℝ]).imK]
  set s : ℝ := ‖pureQuatL v‖
  have hs_sq : s ^ 2 = (q : ℍ[ℝ]).imI ^ 2 + (q : ℍ[ℝ]).imJ ^ 2 + (q : ℍ[ℝ]).imK ^ 2 := by
    rw [norm_sq_eq_sum]; simp [pureQuatL, v]
  have hs_le : s ≤ dist (q : ℍ[ℝ]) 1 := by
    rw [dist_eq_norm]
    have hsq := norm_sq_eq_sum ((q : ℍ[ℝ]) - 1)
    simp only [Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.imI_one,
      Quaternion.imJ_one, Quaternion.imK_one, sub_zero] at hsq
    have hle : s ^ 2 ≤ ‖(q : ℍ[ℝ]) - 1‖ ^ 2 := by
      rw [hs_sq]; nlinarith [sq_nonneg ((q : ℍ[ℝ]) - 1).re]
    nlinarith [norm_nonneg (pureQuatL v), norm_nonneg ((q : ℍ[ℝ]) - 1)]
  by_cases hs0 : s = 0
  · have hv0 : pureQuatL v = 0 := norm_eq_zero.1 hs0
    have him0 : (q : ℍ[ℝ]).imI = 0 ∧ (q : ℍ[ℝ]).imJ = 0 ∧ (q : ℍ[ℝ]).imK = 0 :=
      ⟨congrArg QuaternionAlgebra.imI hv0, congrArg QuaternionAlgebra.imJ hv0,
        congrArg QuaternionAlgebra.imK hv0⟩
    have hqre1 : (q : ℍ[ℝ]).re = 1 := by
      have hsq := norm_sq_eq_sum (q : ℍ[ℝ])
      rw [hnorm1, him0.1, him0.2.1, him0.2.2] at hsq; nlinarith
    refine ⟨0, ?_, by rw [map_zero, norm_zero]; exact mul_nonneg zero_le_two dist_nonneg⟩
    apply Subtype.ext; rw [expPureQuat_zero]
    ext <;> simp [hqre1, him0.1, him0.2.1, him0.2.2]
  · have hs_pos : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hs0)
    have hs_lt1 : s < 1 := by linarith
    set θ : ℝ := Real.arcsin s
    have hθ_pos : 0 < θ := Real.arcsin_pos.2 hs_pos
    have hθ_le : θ ≤ 2 * s := by
      -- Since `s ∈ (0, 1/100)`, `sin (2 s) ≥ 2 s - (2 s)^3 / 6 ≥ s` ⇒ `arcsin s ≤ 2 s`!
      have hsin_ge : s ≤ Real.sin (2 * s) := by
        have h1 : Real.sin (2 * s) ≥ 2 * s - (2 * s) ^ 3 / 6 := by
          have hlt := Real.sin_gt_sub_cube (by linarith : (0 : ℝ) < 2 * s)
          linarith
        nlinarith
      have h2s_le : 2 * s ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
      rw [← Real.arcsin_sin (by linarith : -(Real.pi / 2) ≤ 2 * s) h2s_le]
      exact Real.arcsin_le_arcsin hsin_ge
    let a : Fin 3 → ℝ := (θ / s) • v
    have ha_norm : ‖pureQuatL a‖ = θ := by
      have h1 : pureQuatL a = (θ / s) • pureQuatL v := map_smul pureQuatL (θ / s) v
      rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hs_pos.ne']
    refine ⟨a, ?_, by rw [ha_norm]; linarith⟩
    apply Subtype.ext
    have ha0 : ‖pureQuatL a‖ ≠ 0 := by rw [ha_norm]; exact hθ_pos.ne'
    have hcos_eq : Real.cos θ = (q : ℍ[ℝ]).re := by
      rw [Real.cos_arcsin]
      have hsq := norm_sq_eq_sum (q : ℍ[ℝ])
      rw [hnorm1, one_pow] at hsq
      have h1 : 1 - s ^ 2 = (q : ℍ[ℝ]).re ^ 2 := by linarith
      rw [h1, Real.sqrt_sq hre_pos.le]
    have hsin_eq : Real.sin θ = s := Real.sin_arcsin (by linarith) hs_lt1.le
    have hexp_val : (expPureQuat a : ℍ[ℝ]) =
        ⟨Real.cos θ, (Real.sin θ / θ) * a 0, (Real.sin θ / θ) * a 1, (Real.sin θ / θ) * a 2⟩ := by
      change (if ‖pureQuatL a‖ = 0 then _ else _) = _
      rw [ite_eq_right ha0, ha_norm]
    rw [hexp_val, hcos_eq, hsin_eq]
    ext
    · rfl
    · change (s / θ) * ((θ / s) * (q : ℍ[ℝ]).imI) = (q : ℍ[ℝ]).imI
      field_simp [hs_pos.ne', hθ_pos.ne']
    · change (s / θ) * ((θ / s) * (q : ℍ[ℝ]).imJ) = (q : ℍ[ℝ]).imJ
      field_simp [hs_pos.ne', hθ_pos.ne']
    · change (s / θ) * ((θ / s) * (q : ℍ[ℝ]).imK) = (q : ℍ[ℝ]).imK
      field_simp [hs_pos.ne', hθ_pos.ne']

/-- Helper: when `‖T‖ ≤ 1637 / 10000`, `‖T‖ ≤ 2 * ‖NormedSpace.exp T - 1‖`. -/
theorem norm_le_two_mul_norm_exp_sub_one {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {T : Y →L[ℝ] Y} (hT : ‖T‖ ≤ (1637 : ℝ) / 10000) :
    ‖T‖ ≤ 2 * ‖NormedSpace.exp T - 1‖ := by
  have hT0 : 0 ≤ ‖T‖ := norm_nonneg T
  have hrem : ‖NormedSpace.exp T - 1 - T‖ ≤ Real.exp ‖T‖ - 1 - ‖T‖ := by
    have hsum1 : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • T ^ n) (NormedSpace.exp T) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T
    have hsum2 : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * ‖T‖ ^ n) (Real.exp ‖T‖) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa [div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp ‖T‖
    have htail1 : HasSum (fun n : ℕ => ((n + 2).factorial : ℝ)⁻¹ • T ^ (n + 2))
        (NormedSpace.exp T - 1 - T) := by
      have h1 := (hasSum_nat_add_iff' 2).2 hsum1
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one,
        pow_one] at h1
      convert h1 using 1; abel
    have htail2 : HasSum (fun n : ℕ => ((n + 2).factorial : ℝ)⁻¹ * ‖T‖ ^ (n + 2))
        (Real.exp ‖T‖ - 1 - ‖T‖) := by
      have h2 := (hasSum_nat_add_iff' 2).2 hsum2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, Nat.factorial_one,
        pow_one] at h2
      convert h2 using 1; ring
    exact le_of_tendsto_of_tendsto htail1.tendsto_sum_nat.norm htail2.tendsto_sum_nat
      (Eventually.of_forall fun N => (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_pow_le' T (by omega)) (by positivity)))
  have hcub : Real.exp ‖T‖ - 1 ≤ ‖T‖ + ‖T‖ ^ 2 / 2 + ‖T‖ ^ 3 / 3 :=
    p15_dynkin_n5_bounds_and_cocycle.{0, 0, 0}.2.1.2.1 ‖T‖ hT0 (by linarith)
  have htri : ‖T‖ - ‖NormedSpace.exp T - 1‖ ≤ ‖NormedSpace.exp T - 1 - T‖ := by
    have h1 := norm_sub_norm_le T (NormedSpace.exp T - 1)
    rw [norm_sub_rev T (NormedSpace.exp T - 1)] at h1; exact h1
  nlinarith

/-- Helper: if `‖A‖ ≤ 65 / 97` and `NormedSpace.exp A w = w`, then `A w = 0` (by Neumann series on
`f(A) = ∑_{m=0}^∞ A^m / (m+1)!` satisfying `f(A) (A w) = (exp A - 1) w = 0`). -/
theorem apply_eq_zero_of_exp_eq_self {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {A : Y →L[ℝ] Y} (hA : ‖A‖ ≤ (65 : ℝ) / 97) {w : Y}
    (hexp : NormedSpace.exp A w = w) : A w = 0 := by
  -- Define `fA := ∑' m, ((m + 1).factorial : ℝ)⁻¹ • A ^ m`!
  have hsum_norm : Summable (fun m : ℕ => ‖((m + 1).factorial : ℝ)⁻¹ • A ^ m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (Real.summable_pow_div_factorial ‖A‖)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    have hfac : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ m)
    have hinv : (((m + 1).factorial : ℝ)⁻¹) ≤ (m.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hfac
    have hpow : ‖A ^ m‖ ≤ ‖A‖ ^ m := by
      cases m with
      | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
      | succ k => exact norm_pow_le' A (Nat.succ_pos k)
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans
      (mul_le_mul_of_nonneg_right hinv (pow_nonneg (norm_nonneg A) m))
  have hsum_f : Summable (fun m : ℕ => ((m + 1).factorial : ℝ)⁻¹ • A ^ m) :=
    hsum_norm.of_norm
  set fA : Y →L[ℝ] Y := ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ • A ^ m
  -- Check `fA * A = NormedSpace.exp A - 1`!
  have hfA_mul : fA * A = NormedSpace.exp A - 1 := by
    have h1 : HasSum (fun m : ℕ => (((m + 1).factorial : ℝ)⁻¹ • A ^ m) * A) (fA * A) :=
      hsum_f.hasSum.mul_right A
    have h2 : HasSum (fun m : ℕ => ((m + 1).factorial : ℝ)⁻¹ • A ^ (m + 1)) (NormedSpace.exp A - 1) := by
      have h0 := (hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
      simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        one_smul] at h0
      exact h0
    have hfn : (fun m : ℕ => (((m + 1).factorial : ℝ)⁻¹ • A ^ m) * A) =
        fun m : ℕ => ((m + 1).factorial : ℝ)⁻¹ • A ^ (m + 1) := by
      funext m; rw [smul_mul_assoc, ← pow_succ]
    rw [hfn] at h1
    exact h1.unique h2
  -- Bound `‖fA - 1‖ ≤ (1/2) ‖A‖ + (1/3) ‖A‖^2 < 1/2 < 1`!
  have hsub_lt1 : ‖fA - 1‖ < 1 := by
    have htail : HasSum (fun m : ℕ => ((m + 2).factorial : ℝ)⁻¹ • A ^ (m + 1)) (fA - 1) := by
      have h0 := (hasSum_nat_add_iff' 1).2 hsum_f.hasSum
      simp only [Finset.sum_range_one, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero,
        one_smul] at h0
      exact h0
    have htail_real : HasSum (fun m : ℕ => ((m + 2).factorial : ℝ)⁻¹ * ‖A‖ ^ (m + 1))
        ((1 / 2 : ℝ) * ‖A‖ + ∑' m : ℕ, ((m + 3).factorial : ℝ)⁻¹ * ‖A‖ ^ (m + 2)) := by
      have hsum_r : Summable (fun m : ℕ => ((m + 2).factorial : ℝ)⁻¹ * ‖A‖ ^ (m + 1)) := by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
          ((Real.summable_pow_div_factorial ‖A‖).comp_injective (add_left_injective 1))
        simp only [Function.comp_apply, div_eq_inv_mul]
        have hfac : ((m + 1).factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ _)
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hfac) (by positivity)
      have h0 : ∑' m : ℕ, ((m + 2).factorial : ℝ)⁻¹ * ‖A‖ ^ (m + 1) =
          (1 / 2 : ℝ) * ‖A‖ + ∑' m : ℕ, ((m + 3).factorial : ℝ)⁻¹ * ‖A‖ ^ (m + 2) := by
        rw [hsum_r.tsum_eq_zero_add]
        congr 1
        · norm_num [Nat.factorial]
      rw [← h0]; exact hsum_r.hasSum
    have hle1 : ‖fA - 1‖ ≤ (1 / 2 : ℝ) * ‖A‖ + ∑' m : ℕ, ((m + 3).factorial : ℝ)⁻¹ * ‖A‖ ^ (m + 2) :=
      le_of_tendsto_of_tendsto htail.tendsto_sum_nat.norm htail_real.tendsto_sum_nat
        (Eventually.of_forall fun N => (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (norm_pow_le' A (by omega)) (by positivity)))
    have hle2 : ∑' m : ℕ, ((m + 3).factorial : ℝ)⁻¹ * ‖A‖ ^ (m + 2) ≤ (1 / 3 : ℝ) * ‖A‖ ^ 2 := by
      have hA1 : ‖A‖ ≤ 1 := by linarith
      have hexp1 : HasSum (fun m : ℕ => ((m + 3).factorial : ℝ)⁻¹) (Real.exp 1 - 5 / 2) := by
        have hE : HasSum (fun n : ℕ => (1 : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp 1) := by
          rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
        have h0 := (hasSum_nat_add_iff' 3).2 hE
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          one_pow, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
          Nat.cast_ofNat] at h0
        convert h0 using 1
        · funext m; simp [div_eq_inv_mul]
        · ring
      have hsum_lhs : Summable (fun m : ℕ => ((m + 3).factorial : ℝ)⁻¹ * ‖A‖ ^ (m + 2)) := by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
          (hexp1.summable.mul_right (‖A‖ ^ 2))
        have hpow : ‖A‖ ^ (m + 2) ≤ ‖A‖ ^ 2 := by
          rw [pow_add]
          exact mul_le_of_le_one_left (sq_nonneg ‖A‖) (pow_le_one₀ (norm_nonneg A) hA1)
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      have hle_exp : ∑' m : ℕ, ((m + 3).factorial : ℝ)⁻¹ * ‖A‖ ^ (m + 2) ≤
          (Real.exp 1 - 5 / 2) * ‖A‖ ^ 2 := by
        rw [← (hexp1.mul_right (‖A‖ ^ 2)).tsum_eq]
        exact hsum_lhs.tsum_le_tsum (fun m => by
          have hpow : ‖A‖ ^ (m + 2) ≤ ‖A‖ ^ 2 := by
            rw [pow_add]
            exact mul_le_of_le_one_left (sq_nonneg ‖A‖) (pow_le_one₀ (norm_nonneg A) hA1)
          exact mul_le_mul_of_nonneg_left hpow (by positivity)) (hexp1.summable.mul_right _)
      have h13 : Real.exp 1 - 5 / 2 < 1 / 3 := p15_dynkin_n5_bounds_and_cocycle.{0, 0, 0}.2.1.1
      nlinarith [sq_nonneg ‖A‖]
    have ha_b := p15_dynkin_n5_bounds_and_cocycle.{0, 0, 0}.2.1.2.2.2.2.2.2.1 ‖A‖ (norm_nonneg A) hA
    have ha_lt := p15_dynkin_n5_bounds_and_cocycle.{0, 0, 0}.2.1.2.2.2.2.2.2.2.1
    linarith
  -- Now `fA (A w) = (exp A - 1) w = 0`, while `‖fA (A w)‖ ≥ (1 - ‖fA - 1‖) * ‖A w‖`!
  have h0 : fA (A w) = 0 := by
    have h1 := DFunLike.congr_fun hfA_mul w
    change fA (A w) = NormedSpace.exp A w - w at h1
    rw [h1, hexp, sub_self]
  have hge : (1 - ‖fA - 1‖) * ‖A w‖ ≤ 0 := by
    have h1 : ‖A w‖ - ‖(fA - 1) (A w)‖ ≤ ‖fA (A w)‖ := by
      have := norm_sub_norm_le (A w) (-((fA - 1) (A w)))
      rw [norm_neg, sub_neg_eq_add] at this
      have heq : A w + (fA - 1) (A w) = fA (A w) := by simp
      rwa [heq] at this
    rw [h0, norm_zero] at h1
    have h2 : ‖(fA - 1) (A w)‖ ≤ ‖fA - 1‖ * ‖A w‖ := (fA - 1).le_opNorm (A w)
    nlinarith
  have hpos : 0 < 1 - ‖fA - 1‖ := by linarith
  exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right hge hpos) (norm_nonneg _))

set_option maxHeartbeats 2400000 in
/-- Core quaternionic-ideal contradiction on an abstract infinite-dimensional Banach space `Ym`,
extracted polymorphically to prevent concrete-`Submodule` typeclass/whnf blowup. -/
private theorem quaternionic_ideal_contradiction
    {Ym : Type u} [NormedAddCommGroup Ym] [NormedSpace ℝ Ym] [CompleteSpace Ym]
    (hInfNeg : ¬ Module.Finite ℝ Ym)
    (hNonEucNeg : ¬ IsIsometricToHilbert ℝ Ym)
    {Λm : ℝ} (hΛm : 1 ≤ Λm) (hLTNeg : IsLipschitzTransitive Ym Λm)
    {j₁ j₂ j₃ : Ym →L[ℝ] Ym} (hJ : IsQuatUnits j₁ j₂ j₃)
    (hq23 : j₂ * j₃ = j₁) (hq31 : j₃ * j₁ = j₂)
    {gm : Set (Ym →L[ℝ] Ym)} {Λstar : ℝ} (hΛstar : 1 ≤ Λstar)
    (hgm_skew : ∀ S ∈ gm, IsExpSkewHermitian S)
    (hgm_lie : IsNormClosedLieSubalgebra gm)
    (hgm_uit : IsUniformInfTransitive gm Λstar)
    (hj₁_mem : j₁ ∈ gm) (hj₂_mem : j₂ ∈ gm) (hj₃_mem : j₃ ∈ gm)
    (hs_ideal : ∀ T ∈ gm, ∀ a ∈ ({j₁, j₂, j₃} : Set (Ym →L[ℝ] Ym)),
      opBracket T a ∈ Submodule.span ℝ ({j₁, j₂, j₃} : Set (Ym →L[ℝ] Ym)))
    (hL6 : BoundedBelowDimStatement.{u})
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hSinclair : SinclairSpectralRadius.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hArveson : ArvesonSpectralSubspaceAdditivity.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hDixmier : DixmierAbelianUnitarization.{u})
    (hLorch : LorchReflexiveMeanErgodic.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (hJohn : JohnEllipsoidContact)
    (hPeterWeyl : PeterWeylSU2CasimirDensity.{u})
    (hHopf : HopfFibrationNotNullHomotopic)
    (hIdS3 : IdS3NotNullHomotopic) :
    False := by
  have : UniformConvexSpace Ym := uniformConvexSpace_of_lt hΛm hLTNeg hUC
  have : Nontrivial Ym := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have : Subsingleton Ym := hsub
    exact hInfNeg Module.Finite.of_finite
  have hq1 : j₁ * j₁ = -1 := hJ.sq₁
  have hq2 : j₂ * j₂ = -1 := hJ.sq₂
  have hq3 : j₃ * j₃ = -1 := hJ.sq₃
  have hq12 : j₁ * j₂ = j₃ := hJ.mul₁₂
  have hj_norm : ‖j₁‖ ≤ 1 ∧ ‖j₂‖ ≤ 1 ∧ ‖j₃‖ ≤ 1 := by
    have h1 : ∀ (q : Ym →L[ℝ] Ym), IsExpSkewHermitian q → q * q = -1 → ‖q‖ ≤ 1 := fun q hq hq2 => by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      rw [one_mul]
      have he := exp_smul_eq_cos_add_sin hq2 (Real.pi / 2)
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add, one_smul] at he
      rw [← DFunLike.congr_fun he w, hq (Real.pi / 2) w]
    exact ⟨h1 j₁ (hgm_skew j₁ hj₁_mem) hq1, h1 j₂ (hgm_skew j₂ hj₂_mem) hq2,
      h1 j₃ (hgm_skew j₃ hj₃_mem) hq3⟩
  have hJ_mul := hJ.mul_mul 1
  simp only [mul_one] at hJ_mul
  have hCas := p15_casimir_and_su2_closure.1 j₁ j₂ j₃ hq1 hq2 hq3 hq12 hq23 hq31
    hJ_mul.2.2.2.2.1 hJ_mul.2.2.2.2.2.2.1 hJ_mul.2.2.2.2.2.2.2.2 hj_norm.1 hj_norm.2.1 hj_norm.2.2
  -- Define `sSub := span {j₁, j₂, j₃}` and `hm := {S ∈ gm | ∀ a ∈ {j₁, j₂, j₃}, opBracket S a = 0}`!
  let sSub : Submodule ℝ (Ym →L[ℝ] Ym) := Submodule.span ℝ ({j₁, j₂, j₃} : Set (Ym →L[ℝ] Ym))
  let hm : Set (Ym →L[ℝ] Ym) := {S ∈ gm | opBracket S j₁ = 0 ∧ opBracket S j₂ = 0 ∧ opBracket S j₃ = 0}
  have hhm_lie : IsNormClosedLieSubalgebra hm := by
    have hcl : ∀ q : Ym →L[ℝ] Ym, IsClosed {S : Ym →L[ℝ] Ym | opBracket S q = 0} := fun q =>
      isClosed_eq (((ContinuousLinearMap.mul ℝ _).flip q).continuous.sub
        (((ContinuousLinearMap.mul ℝ _) q).continuous)) continuous_const
    have hcomm_br : ∀ (A B q : Ym →L[ℝ] Ym), opBracket A q = 0 → opBracket B q = 0 →
        opBracket (opBracket A B) q = 0 := fun A B q hA hB => by
      have hAq := sub_eq_zero.1 hA; have hBq := sub_eq_zero.1 hB
      apply sub_eq_zero.2
      calc (A * B - B * A) * q = A * (B * q) - B * (A * q) := by rw [sub_mul, mul_assoc, mul_assoc]
        _ = A * (q * B) - B * (q * A) := by rw [hBq, hAq]
        _ = (A * q) * B - (B * q) * A := by rw [← mul_assoc, ← mul_assoc]
        _ = q * (A * B - B * A) := by rw [hAq, hBq, mul_sub, mul_assoc, mul_assoc]
    refine ⟨hgm_lie.1.inter ((hcl j₁).inter ((hcl j₂).inter (hcl j₃))),
      ⟨hgm_lie.2.1, by simp [opBracket], by simp [opBracket], by simp [opBracket]⟩,
      fun A hA B hB => ⟨hgm_lie.2.2.1 A hA.1 B hB.1,
        by apply sub_eq_zero.2; rw [add_mul, mul_add, sub_eq_zero.1 hA.2.1, sub_eq_zero.1 hB.2.1],
        by apply sub_eq_zero.2; rw [add_mul, mul_add, sub_eq_zero.1 hA.2.2.1, sub_eq_zero.1 hB.2.2.1],
        by apply sub_eq_zero.2; rw [add_mul, mul_add, sub_eq_zero.1 hA.2.2.2, sub_eq_zero.1 hB.2.2.2]⟩,
      fun r A hA => ⟨hgm_lie.2.2.2.1 r A hA.1,
        by apply sub_eq_zero.2; rw [smul_mul_assoc, mul_smul_comm, sub_eq_zero.1 hA.2.1],
        by apply sub_eq_zero.2; rw [smul_mul_assoc, mul_smul_comm, sub_eq_zero.1 hA.2.2.1],
        by apply sub_eq_zero.2; rw [smul_mul_assoc, mul_smul_comm, sub_eq_zero.1 hA.2.2.2]⟩,
      fun A hA B hB => ⟨hgm_lie.2.2.2.2 A hA.1 B hB.1,
        hcomm_br A B j₁ hA.2.1 hB.2.1, hcomm_br A B j₂ hA.2.2.1 hB.2.2.1,
        hcomm_br A B j₃ hA.2.2.2 hB.2.2.2⟩⟩
  let hSub : Submodule ℝ (Ym →L[ℝ] Ym) := lieSubmodule hm hhm_lie
  -- For every `T ∈ gm`: `P_s T := casimirProj j₁ j₂ j₃ T ∈ sSub` and `P_h T := T - P_s T ∈ hm`!
  have hs_sub_gm : ∀ J ∈ sSub, J ∈ gm := by
    intro J hJmem
    induction hJmem using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl; exact hj₁_mem; exact hj₂_mem; exact hj₃_mem
    | zero => exact hgm_lie.2.1
    | add x y _ _ hx hy => exact hgm_lie.2.2.1 x hx y hy
    | smul r x _ hx => exact hgm_lie.2.2.2.1 r x hx
  have hPs_mem : ∀ T ∈ gm, casimirProj j₁ j₂ j₃ T ∈ sSub := by
    intro T hT
    have hbr_s : ∀ X ∈ sSub, ∀ q ∈ ({j₁, j₂, j₃} : Set (Ym →L[ℝ] Ym)), opBracket X q ∈ sSub :=
      fun X hX q hq => hs_ideal X (hs_sub_gm X hX) q hq
    unfold casimirProj
    refine sSub.smul_mem _ (sSub.add_mem (sSub.add_mem ?_ ?_) ?_)
    · exact hbr_s _ (hs_ideal T hT j₁ (by simp)) j₁ (by simp)
    · exact hbr_s _ (hs_ideal T hT j₂ (by simp)) j₂ (by simp)
    · exact hbr_s _ (hs_ideal T hT j₃ (by simp)) j₃ (by simp)
  have hPh_mem : ∀ T ∈ gm, T - casimirProj j₁ j₂ j₃ T ∈ hm := by
    intro T hT
    have hPs_gm : casimirProj j₁ j₂ j₃ T ∈ gm := hs_sub_gm _ (hPs_mem T hT)
    have hsub_gm : T - casimirProj j₁ j₂ j₃ T ∈ gm := by
      rw [sub_eq_add_neg]; exact hgm_lie.2.2.1 T hT _ (by simpa using hgm_lie.2.2.2.1 (-1 : ℝ) _ hPs_gm)
    -- Use `sub_quatAvg_mem_span`: `T - quatAvg T = c₀ • 1 + c₁ • j₁ + c₂ • j₂ + c₃ • j₃`,
    -- and `casimirProj T = casimirProj (T - quatAvg T) = c₁ • j₁ + c₂ • j₂ + c₃ • j₃`!
    have hmem_span : T - quatAvg j₁ j₂ j₃ T ∈ Submodule.span ℝ ({1, j₁, j₂, j₃} : Set (Ym →L[ℝ] Ym)) :=
      sub_quatAvg_mem_span hJ T (fun j hj => hs_ideal T hT j hj)
    have hqa_comm := quatAvg_comm hJ T
    have hCas_lin : ∀ (A B : Ym →L[ℝ] Ym), casimirProj j₁ j₂ j₃ (A + B) =
        casimirProj j₁ j₂ j₃ A + casimirProj j₁ j₂ j₃ B := fun A B => by
      simp only [casimirProj, opBracket, add_mul, mul_add, sub_mul, mul_sub, smul_add, smul_sub]; abel
    have hCas_smul : ∀ (r : ℝ) (A : Ym →L[ℝ] Ym), casimirProj j₁ j₂ j₃ (r • A) =
        r • casimirProj j₁ j₂ j₃ A := fun r A => by
      simp only [casimirProj, opBracket, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_add, smul_smul]
      congr 1; ring
    have hCas_qa : casimirProj j₁ j₂ j₃ (quatAvg j₁ j₂ j₃ T) = 0 :=
      hCas.2.2.2.1 _ (sub_eq_zero.2 hqa_comm.1.symm) (sub_eq_zero.2 hqa_comm.2.1.symm)
        (sub_eq_zero.2 hqa_comm.2.2.symm)
    have hCas_1 : casimirProj j₁ j₂ j₃ (1 : Ym →L[ℝ] Ym) = 0 :=
      hCas.2.2.2.1 1 (by simp [opBracket]) (by simp [opBracket]) (by simp [opBracket])
    have hcomm_diff : ∀ X ∈ Submodule.span ℝ ({1, j₁, j₂, j₃} : Set (Ym →L[ℝ] Ym)),
        opBracket (X - casimirProj j₁ j₂ j₃ X) j₁ = 0 ∧
        opBracket (X - casimirProj j₁ j₂ j₃ X) j₂ = 0 ∧
        opBracket (X - casimirProj j₁ j₂ j₃ X) j₃ = 0 := by
      intro X hX
      induction hX using Submodule.span_induction with
      | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [hCas_1, sub_zero]; exact ⟨by simp [opBracket], by simp [opBracket], by simp [opBracket]⟩
        · rw [hCas.1, sub_self]; exact ⟨by simp [opBracket], by simp [opBracket], by simp [opBracket]⟩
        · rw [hCas.2.1, sub_self]; exact ⟨by simp [opBracket], by simp [opBracket], by simp [opBracket]⟩
        · rw [hCas.2.2.1, sub_self]; exact ⟨by simp [opBracket], by simp [opBracket], by simp [opBracket]⟩
      | zero => simp [casimirProj, opBracket]
      | add x y _ _ hx hy =>
        rw [hCas_lin, show x + y - (casimirProj j₁ j₂ j₃ x + casimirProj j₁ j₂ j₃ y) =
          (x - casimirProj j₁ j₂ j₃ x) + (y - casimirProj j₁ j₂ j₃ y) by abel]
        exact ⟨by apply sub_eq_zero.2; rw [add_mul, mul_add, sub_eq_zero.1 hx.1, sub_eq_zero.1 hy.1],
               by apply sub_eq_zero.2; rw [add_mul, mul_add, sub_eq_zero.1 hx.2.1, sub_eq_zero.1 hy.2.1],
               by apply sub_eq_zero.2; rw [add_mul, mul_add, sub_eq_zero.1 hx.2.2, sub_eq_zero.1 hy.2.2]⟩
      | smul r x _ hx =>
        rw [hCas_smul, ← smul_sub]
        exact ⟨by apply sub_eq_zero.2; rw [smul_mul_assoc, mul_smul_comm, sub_eq_zero.1 hx.1],
               by apply sub_eq_zero.2; rw [smul_mul_assoc, mul_smul_comm, sub_eq_zero.1 hx.2.1],
               by apply sub_eq_zero.2; rw [smul_mul_assoc, mul_smul_comm, sub_eq_zero.1 hx.2.2]⟩
    have hT_eq : T - casimirProj j₁ j₂ j₃ T =
        ((T - quatAvg j₁ j₂ j₃ T) - casimirProj j₁ j₂ j₃ (T - quatAvg j₁ j₂ j₃ T)) +
          quatAvg j₁ j₂ j₃ T := by
      have h1 : casimirProj j₁ j₂ j₃ T = casimirProj j₁ j₂ j₃ (T - quatAvg j₁ j₂ j₃ T) := by
        have h2 := hCas_lin (T - quatAvg j₁ j₂ j₃ T) (quatAvg j₁ j₂ j₃ T)
        rw [sub_add_cancel, hCas_qa, add_zero] at h2; exact h2
      rw [h1]; abel
    have hd := hcomm_diff _ hmem_span
    rw [hT_eq]
    refine ⟨hT_eq ▸ hsub_gm, ?_, ?_, ?_⟩
    · apply sub_eq_zero.2; rw [add_mul, mul_add, sub_eq_zero.1 hd.1, hqa_comm.1.symm]
    · apply sub_eq_zero.2; rw [add_mul, mul_add, sub_eq_zero.1 hd.2.1, hqa_comm.2.1.symm]
    · apply sub_eq_zero.2; rw [add_mul, mul_add, sub_eq_zero.1 hd.2.2, hqa_comm.2.2.symm]
  -- Helper: every `J ∈ sSub` equals `hJ.rep (pureQuatL a)` for a unique `a : Fin 3 → ℝ`, with `‖J‖ = ‖pureQuatL a‖`!
  have hs_coords : ∀ J ∈ sSub, ∃ a : Fin 3 → ℝ, J = hJ.rep (pureQuatL a) := by
    intro J hJmem
    induction hJmem using Submodule.span_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨![1, 0, 0], by rw [hJ.rep_pureQuatL]; simp⟩
      · exact ⟨![0, 1, 0], by rw [hJ.rep_pureQuatL]; simp⟩
      · exact ⟨![0, 0, 1], by rw [hJ.rep_pureQuatL]; simp⟩
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add]⟩
    | smul r x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨r • a, by rw [map_smul, map_smul]⟩
  have hnorm_pure : ∀ a : Fin 3 → ℝ, ‖hJ.rep (pureQuatL a)‖ = ‖pureQuatL a‖ := by
    intro a
    by_cases h0 : ‖pureQuatL a‖ = 0
    · have ha : pureQuatL a = 0 := norm_eq_zero.1 h0
      rw [ha, map_zero, norm_zero, norm_zero]
    · set r : ℝ := ‖pureQuatL a‖
      have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have ha_mem : hJ.rep (pureQuatL a) ∈ sSub := by
        rw [hJ.rep_pureQuatL]
        refine sSub.add_mem (sSub.add_mem ?_ ?_) ?_ <;>
          exact sSub.smul_mem _ (Submodule.subset_span (by simp))
      set u : Ym →L[ℝ] Ym := r⁻¹ • hJ.rep (pureQuatL a)
      have hu_skew : IsExpSkewHermitian u := isExpSkewHermitian_smul r⁻¹ (hgm_skew _ (hs_sub_gm _ ha_mem))
      have hu_sq : u * u = -1 := by
        have hp_sq : pureQuatL a * pureQuatL a = -(r ^ 2) • (1 : ℍ[ℝ]) := by
          have hsq : r ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by rw [norm_sq_eq_sum]; simp [pureQuatL]
          ext <;> simp [pureQuatL] <;> linarith
        dsimp only [u]; rw [smul_mul_assoc, mul_smul_comm, smul_smul,
          ← map_mul hJ.rep (pureQuatL a) (pureQuatL a), hp_sq, map_smul,
          map_one, smul_smul, show r⁻¹ * r⁻¹ * -(r ^ 2) = -1 by field_simp [hr.ne'], neg_one_smul]
      have hu_iso : ∀ w : Ym, ‖u w‖ = ‖w‖ := fun w => by
        have he := exp_smul_eq_cos_add_sin hu_sq (Real.pi / 2)
        rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add, one_smul] at he
        rw [← DFunLike.congr_fun he w, hu_skew (Real.pi / 2) w]
      have hJ_eq : hJ.rep (pureQuatL a) = r • u := by
        dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ hr.le fun w => ?_
        rw [hJ_eq, smul_apply, norm_smul, Real.norm_of_nonneg hr.le, hu_iso]
      · obtain ⟨w₀, hw₀⟩ := exists_ne (0 : Ym)
        have hwp : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
        have h1 : r * ‖w₀‖ ≤ ‖hJ.rep (pureQuatL a)‖ * ‖w₀‖ := by
          calc r * ‖w₀‖ = ‖(r • u) w₀‖ := by
                rw [smul_apply, norm_smul, Real.norm_of_nonneg hr.le, hu_iso]
            _ = ‖hJ.rep (pureQuatL a) w₀‖ := by rw [← hJ_eq]
            _ ≤ ‖hJ.rep (pureQuatL a)‖ * ‖w₀‖ := (hJ.rep (pureQuatL a)).le_opNorm w₀
        exact le_of_mul_le_mul_right h1 hwp
  -- Conjugation invariance of `lineSet hJ hSub` under `expGroup gm`:
  -- Every `T ∈ expGroup gm` preserves `hm` and conjugates `sSub` by an `Sp(1)` element!
  have hexp_conj_hm : ∀ (A : Ym →L[ℝ] Ym), A ∈ gm → ∀ S ∈ hm,
      NormedSpace.exp A * S * NormedSpace.exp (-A) ∈ hm := by
    intro A hA S hS
    -- Split `A = P_s A + P_h A` (`[P_s A, P_h A] = 0`). `P_s A` commutes with `S ∈ hm`, so
    -- `exp(A) S exp(-A) = exp(P_h A) S exp(-P_h A)`, which lies in `hm` since `hm` is norm-closed Lie subalgebra!
    set As : Ym →L[ℝ] Ym := casimirProj j₁ j₂ j₃ A
    set Ah : Ym →L[ℝ] Ym := A - As
    have hAs_s : As ∈ sSub := hPs_mem A hA
    have hAh_h : Ah ∈ hm := hPh_mem A hA
    have hAs_comm_h : ∀ X ∈ hm, As * X = X * As := by
      intro X hX
      obtain ⟨a, ha⟩ := hs_coords As hAs_s
      rw [ha, hJ.rep_pureQuatL]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        sub_eq_zero.1 hX.2.1, sub_eq_zero.1 hX.2.2.1, sub_eq_zero.1 hX.2.2.2]
    have hA_split : A = As + Ah := by dsimp [Ah]; abel
    have hcomm_AsAh : Commute As Ah := hAs_comm_h Ah hAh_h
    have hexp_A : NormedSpace.exp A = NormedSpace.exp As * NormedSpace.exp Ah := by
      rw [hA_split]; exact exp_add_of_commute_clm hcomm_AsAh
    have hexp_nA : NormedSpace.exp (-A) = NormedSpace.exp (-Ah) * NormedSpace.exp (-As) := by
      rw [hA_split, neg_add, add_comm]
      exact exp_add_of_commute_clm (hcomm_AsAh.symm.neg_left.neg_right)
    have hS_comm_expAs : NormedSpace.exp As * S = S * NormedSpace.exp As :=
      Commute.exp_left (hAs_comm_h S hS)
    have hconj_eq : NormedSpace.exp A * S * NormedSpace.exp (-A) =
        NormedSpace.exp Ah * S * NormedSpace.exp (-Ah) := by
      have hcomm_AhAs : NormedSpace.exp As * NormedSpace.exp Ah = NormedSpace.exp Ah * NormedSpace.exp As :=
        Commute.exp_left (Commute.exp_right hcomm_AsAh)
      calc NormedSpace.exp A * S * NormedSpace.exp (-A)
          = NormedSpace.exp Ah * (NormedSpace.exp As * S) * (NormedSpace.exp (-Ah) * NormedSpace.exp (-As)) := by
              simp only [hexp_A, hcomm_AhAs, hexp_nA, mul_assoc]
        _ = NormedSpace.exp Ah * S * NormedSpace.exp (-Ah) * (NormedSpace.exp As * NormedSpace.exp (-As)) := by
              rw [hS_comm_expAs]
              have hcomm_nAh : NormedSpace.exp As * NormedSpace.exp (-Ah) = NormedSpace.exp (-Ah) * NormedSpace.exp As :=
                Commute.exp_left (Commute.exp_right hcomm_AsAh.neg_right)
              simp only [mul_assoc]
              rw [← mul_assoc (NormedSpace.exp As), hcomm_nAh, mul_assoc]
        _ = NormedSpace.exp Ah * S * NormedSpace.exp (-Ah) := by
              rw [exp_mul_exp_neg_clm, mul_one]
    rw [hconj_eq]
    -- `exp(Ah) * S * exp(-Ah) = ∑_n (ad Ah)^n(S) / n! ∈ hm` since `hm` is norm-closed Lie subalgebra!
    exact exp_conj_mem_of_ideal hhm_lie.1 hhm_lie.2.1 hhm_lie.2.2.1 hhm_lie.2.2.2.1
      (fun X hX => hhm_lie.2.2.2.2 Ah hAh_h X hX) hS
  have hlineSet_conj_exp : ∀ (A : Ym →L[ℝ] Ym) (hA : A ∈ gm) (w : Ym),
      ∃ q : Metric.sphere (0 : ℍ[ℝ]) 1,
        ∀ a : Fin 3 → ℝ, a ∈ lineSet hJ hSub w ↔
          (fun i => pureCoords (q.1 * pureQuatL a * star q.1) i) ∈
            lineSet hJ hSub (NormedSpace.exp A w) := by
    intro A hA w
    set As : Ym →L[ℝ] Ym := casimirProj j₁ j₂ j₃ A
    set Ah : Ym →L[ℝ] Ym := A - As
    obtain ⟨a₀, ha₀⟩ := hs_coords As (hPs_mem A hA)
    set q : Metric.sphere (0 : ℍ[ℝ]) 1 := expPureQuat a₀
    have hAs_exp : NormedSpace.exp As = hJ.rep q.1 := by rw [ha₀, ← hJ.rep_expPureQuat]
    have hAs_comm_h : ∀ X ∈ hm, As * X = X * As := fun X hX => by
      rw [ha₀, hJ.rep_pureQuatL]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        sub_eq_zero.1 hX.2.1, sub_eq_zero.1 hX.2.2.1, sub_eq_zero.1 hX.2.2.2]
    have hAh_h : Ah ∈ hm := hPh_mem A hA
    have hA_split : A = As + Ah := by dsimp [Ah]; abel
    have hexp_A : NormedSpace.exp A = hJ.rep q.1 * NormedSpace.exp Ah := by
      rw [hA_split, exp_add_of_commute_clm (hAs_comm_h Ah hAh_h), hAs_exp]
    have hexp_Ah_comm : ∀ x : ℍ[ℝ], NormedSpace.exp Ah * hJ.rep x = hJ.rep x * NormedSpace.exp Ah := fun x => by
      have hAh_x : Commute Ah (hJ.rep x) := by
        rw [hJ.rep_apply]
        change Ah * _ = _ * Ah
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
          sub_eq_zero.1 hAh_h.2.1, sub_eq_zero.1 hAh_h.2.2.1, sub_eq_zero.1 hAh_h.2.2.2]
      exact Commute.exp_left hAh_x
    have hq_inv : q.1 * star q.1 = 1 ∧ star q.1 * q.1 = 1 := by
      have h1 : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
      exact ⟨mul_star_eq_one_of_norm_one h1, norm_sq_of_norm_one h1⟩
    have hpure_conj : ∀ a : Fin 3 → ℝ,
        pureQuatL (fun i => pureCoords (q.1 * pureQuatL a * star q.1) i) =
          q.1 * pureQuatL a * star q.1 := fun a => by
      have hre : (q.1 * pureQuatL a * star q.1).re = 0 := re_conj_pure_eq_zero q.1 (pureQuatL a) rfl
      ext
      · exact hre.symm
      · rfl
      · rfl
      · rfl
    refine ⟨q, fun a => ?_⟩
    rw [mem_lineSet, mem_lineSet]
    constructor
    · rintro ⟨S, hS, hSw⟩
      refine ⟨NormedSpace.exp A * S * NormedSpace.exp (-A), hexp_conj_hm A hA S hS, ?_⟩
      change NormedSpace.exp A (S (NormedSpace.exp (-A) (NormedSpace.exp A w))) = _
      rw [← mul_apply_eq_comp (NormedSpace.exp (-A)) (NormedSpace.exp A) w,
        exp_neg_mul_exp_clm, one_apply_eq_self,
        hSw, hpure_conj, map_mul, map_mul, hexp_A]
      change hJ.rep q.1 (NormedSpace.exp Ah (hJ.rep (pureQuatL a) w)) =
        hJ.rep q.1 (hJ.rep (pureQuatL a) (hJ.rep (star q.1) (hJ.rep q.1 (NormedSpace.exp Ah w))))
      rw [← mul_apply_eq_comp (hJ.rep (star q.1)) (hJ.rep q.1), ← map_mul, hq_inv.2,
        map_one, one_apply_eq_self,
        ← mul_apply_eq_comp (NormedSpace.exp Ah) (hJ.rep (pureQuatL a)),
        hexp_Ah_comm]
      rfl
    · rintro ⟨S, hS, hSw⟩
      refine ⟨NormedSpace.exp (-A) * S * NormedSpace.exp A,
        by
          have h1 := hexp_conj_hm (-A) (by simpa using hgm_lie.2.2.2.1 (-1 : ℝ) A hA) S hS
          rwa [neg_neg] at h1, ?_⟩
      change NormedSpace.exp (-A) (S (NormedSpace.exp A w)) = _
      rw [hSw, hpure_conj, map_mul, map_mul, hexp_A]
      have hexp_nA : NormedSpace.exp (-A) = NormedSpace.exp (-Ah) * hJ.rep (star q.1) := by
        have h1 : hJ.rep (star q.1) = NormedSpace.exp (-As) := by
          have hmul : hJ.rep (star q.1) * NormedSpace.exp As = 1 := by
            rw [hAs_exp, ← map_mul, hq_inv.2, map_one]
          calc hJ.rep (star q.1) = hJ.rep (star q.1) * (NormedSpace.exp As * NormedSpace.exp (-As)) := by
                rw [exp_mul_exp_neg_clm, mul_one]
            _ = (hJ.rep (star q.1) * NormedSpace.exp As) * NormedSpace.exp (-As) := by rw [mul_assoc]
            _ = NormedSpace.exp (-As) := by rw [hmul, one_mul]
        have hcomm_AsAh : Commute As Ah := hAs_comm_h Ah hAh_h
        rw [hA_split, neg_add, add_comm, exp_add_of_commute_clm hcomm_AsAh.symm.neg_left.neg_right, ← h1]
      rw [hexp_nA]
      change NormedSpace.exp (-Ah) (hJ.rep (star q.1) (hJ.rep q.1 (hJ.rep (pureQuatL a)
        (hJ.rep (star q.1) (hJ.rep q.1 (NormedSpace.exp Ah w)))))) = hJ.rep (pureQuatL a) w
      rw [← mul_apply_eq_comp (hJ.rep (star q.1)) (hJ.rep q.1), ← map_mul, hq_inv.2,
        map_one, one_apply_eq_self,
        ← mul_apply_eq_comp (hJ.rep (star q.1)) (hJ.rep q.1), ← map_mul, hq_inv.2,
        map_one, one_apply_eq_self,
        ← mul_apply_eq_comp (hJ.rep (pureQuatL a)) (NormedSpace.exp Ah),
        ← hexp_Ah_comm, mul_apply_eq_comp,
        ← mul_apply_eq_comp (NormedSpace.exp (-Ah)) (NormedSpace.exp Ah),
        exp_neg_mul_exp_clm, one_apply_eq_self]
  -- Using `expGroup_transitive`, `finrank (lineSet hJ hSub w)` is CONSTANT on `S_{Ym}`!
  have hdimYm : 1 < Module.rank ℝ Ym := by
    by_contra hle; push Not at hle; exact hInfNeg (finite_of_rank_le_one hle)
  have hUS_Ym : IsUniformlySmooth Ym := isUniformlySmooth_of_lt hLTNeg
  have htrans_gm := expGroup_transitive hdimYm hUS_Ym hΛstar hgm_lie hgm_skew hgm_uit hBCH
  have hfinrank_const : ∀ u v : Ym, ‖u‖ = 1 → ‖v‖ = 1 →
      Module.finrank ℝ (lineSet hJ hSub u) = Module.finrank ℝ (lineSet hJ hSub v) := by
    intro u v hu hv
    obtain ⟨T, hTmem, hTu⟩ := htrans_gm u v hu hv
    -- Induct on `T ∈ expGroup gm`!
    have hind : ∀ T ∈ expGroup gm hgm_skew, ∀ w : Ym,
        Module.finrank ℝ (lineSet hJ hSub w) = Module.finrank ℝ (lineSet hJ hSub (T w)) := by
      intro T hT
      induction hT using Subgroup.closure_induction with
      | mem T hT =>
        rcases hT with ⟨A, hA, rfl⟩
        intro w
        obtain ⟨q, hq⟩ := hlineSet_conj_exp A hA w
        -- Linear equivalence `a ↦ pureCoords (q * pureQuatL a * star q)`!
        let f : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
          { toFun := fun a i => pureCoords (q.1 * pureQuatL a * star q.1) i
            invFun := fun a i => pureCoords (star q.1 * pureQuatL a * q.1) i
            left_inv := fun a => by
              have h1 : pureQuatL (fun i => pureCoords (q.1 * pureQuatL a * star q.1) i) =
                  q.1 * pureQuatL a * star q.1 := by
                have hre : (q.1 * pureQuatL a * star q.1).re = 0 :=
                  re_conj_pure_eq_zero q.1 (pureQuatL a) rfl
                ext
                · exact hre.symm
                · rfl
                · rfl
                · rfl
              have hqi : star q.1 * q.1 = 1 := norm_sq_of_norm_one (mem_sphere_zero_iff_norm.1 q.2)
              have hqi' : q.1 * star q.1 = 1 :=
                mul_star_eq_one_of_norm_one (mem_sphere_zero_iff_norm.1 q.2)
              ext i; dsimp only; rw [h1]
              have hsimp : star q.1 * (q.1 * pureQuatL a * star q.1) * q.1 = pureQuatL a := by
                rw [← mul_assoc, ← mul_assoc, hqi, one_mul, mul_assoc, hqi, mul_one]
              rw [hsimp]; fin_cases i <;> simp [pureCoords, pureQuatL]
            right_inv := fun a => by
              have hqi : star q.1 * q.1 = 1 := norm_sq_of_norm_one (mem_sphere_zero_iff_norm.1 q.2)
              have hqi' : q.1 * star q.1 = 1 :=
                mul_star_eq_one_of_norm_one (mem_sphere_zero_iff_norm.1 q.2)
              have h1 : pureQuatL (fun i => pureCoords (star q.1 * pureQuatL a * q.1) i) =
                  star q.1 * pureQuatL a * q.1 := by
                have hre : (star q.1 * pureQuatL a * q.1).re = 0 := by
                  simpa [star_star] using re_conj_pure_eq_zero (star q.1) (pureQuatL a) rfl
                ext
                · exact hre.symm
                · rfl
                · rfl
                · rfl
              ext i; dsimp only; rw [h1]
              have hsimp : q.1 * (star q.1 * pureQuatL a * q.1) * star q.1 = pureQuatL a := by
                rw [← mul_assoc, ← mul_assoc, hqi', one_mul, mul_assoc, hqi', mul_one]
              rw [hsimp]; fin_cases i <;> simp [pureCoords, pureQuatL]
            map_add' := fun a b => by
              ext i; fin_cases i <;> simp [pureCoords, pureQuatL] <;> ring
            map_smul' := fun r a => by
              ext i; fin_cases i <;> simp [pureCoords, pureQuatL] <;> ring }
        let eL : lineSet hJ hSub w ≃ₗ[ℝ] lineSet hJ hSub (expIso (hgm_skew A hA) w) :=
          { toFun := fun a => ⟨f a.1, (hq a.1).1 a.2⟩
            invFun := fun a => ⟨f.symm a.1, (hq (f.symm a.1)).2 (by
              have hfa : (fun i => pureCoords (q.1 * pureQuatL (f.symm a.1) * star q.1) i) = a.1 :=
                f.apply_symm_apply a.1
              rw [hfa]; exact a.2)⟩
            left_inv := fun a => Subtype.ext (f.symm_apply_apply a.1)
            right_inv := fun a => Subtype.ext (f.apply_symm_apply a.1)
            map_add' := fun a b => Subtype.ext (map_add f a.1 b.1)
            map_smul' := fun r a => Subtype.ext (map_smul f r a.1) }
        exact eL.finrank_eq
      | one => intro w; rfl
      | mul T₁ T₂ _ _ ih₁ ih₂ => intro w; exact (ih₂ w).trans (ih₁ (T₂ w))
      | inv T _ ih => intro w; have h1 := ih (T.symm w); rw [T.apply_symm_apply] at h1; exact h1.symm
    rw [← hTu]; exact hind T hTmem u
  -- Pick a base unit vector `y ∈ S_{Ym}` and split into the 4 values of `d := finrank (lineSet hJ hSub y) ∈ {0, 1, 2, 3}`!
  obtain ⟨y₀', hy₀'⟩ := exists_ne (0 : Ym)
  set y : Ym := ‖y₀'‖⁻¹ • y₀'
  have hy : ‖y‖ = 1 := by
    have hp : 0 < ‖y₀'‖ := norm_pos_iff.2 hy₀'
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  set d : ℕ := Module.finrank ℝ (lineSet hJ hSub y)
  have hd_le : d ≤ 3 := by
    have := Submodule.finrank_le (lineSet hJ hSub y)
    simpa [Module.finrank_pi] using this
  -- Kill all four cases `d = 3`, `d = 2`, `d = 1`, `d = 0`!
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd_cases with hd0 | hd1 | hd2 | hd3
  · -- **Case `d = 0` (`c = 3`):** Exact local `Sp(1)`-cocycle contradicts `IdS3NotNullHomotopic`!
    -- Step A: Pick `z ∈ S_{Ym} \ ℍ y` and form `straightHomotopy`!
    have hex_z : ∃ z : Ym, ‖z‖ = 1 ∧ ∀ a : ℍ[ℝ], hJ.rep a y ≠ z := by
      let hySub : Submodule ℝ Ym := LinearMap.range (evalAt y ∘ₗ hJ.rep.toLinearMap)
      have hfin_hy : Module.Finite ℝ hySub := Module.Finite.range _
      have hne_top : hySub ≠ ⊤ := fun htop => by
        have : Module.Finite ℝ (⊤ : Submodule ℝ Ym) := htop ▸ hfin_hy
        exact hInfNeg (Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := Ym)))
      obtain ⟨w, hw⟩ : ∃ w : Ym, w ∉ hySub := by
        by_contra hall; push Not at hall; exact hne_top (eq_top_iff.2 fun x _ => hall x)
      have hw0 : w ≠ 0 := fun h => hw (h ▸ hySub.zero_mem)
      have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
      refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwp, inv_mul_cancel₀ hwp.ne'],
        fun a ha => hw ?_⟩
      refine ⟨‖w‖ • a, ?_⟩
      change hJ.rep (‖w‖ • a) y = w
      rw [map_smul hJ.rep ‖w‖ a, smul_apply, ha, smul_smul, mul_inv_cancel₀ hwp.ne', one_smul]
    obtain ⟨z, hz1, hz_not⟩ := hex_z
    -- Step B: Uniform local factorization via `p15_newton_bch`!
    obtain ⟨r₀, hr₀_pos, hr₀_mod⟩ :=
      modulusOfSmoothness_le_of_isUniformlySmooth hUS_Ym (show (0 : ℝ) < 1 / 16 by norm_num)
    set δ₀ : ℝ := min (r₀ / 2) (1 / (16 * Λstar ^ 2))
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr₀_pos) (by positivity)
    have hfact : ∀ (w₀ w : Metric.sphere (0 : Ym) 1), dist w₀ w ≤ δ₀ →
        ∃ (a : Fin 3 → ℝ) (S : Ym →L[ℝ] Ym),
          S ∈ hm ∧
          hJ.rep (expPureQuat a : ℍ[ℝ]) (NormedSpace.exp S w₀.1) = w.1 ∧
          ‖pureQuatL a‖ ≤ (27 / 2 : ℝ) * Λstar * dist w₀ w ∧
          ‖S‖ ≤ (45 / 2 : ℝ) * Λstar * dist w₀ w := by
      intro w₀ w hdw
      have hw₀1 : ‖w₀.1‖ = 1 := mem_sphere_zero_iff_norm.1 w₀.2
      have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
      have hdist_eq : ‖w.1 - w₀.1‖ = dist w₀ w := by rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
      obtain ⟨T, hTgm, hTexp, hTnorm, hTexp_sub⟩ :=
        p15_newton_bch hΛstar hδ₀_pos (min_le_right _ _)
          (fun d hd0 hdle => by
            have := hr₀_mod d hd0 (lt_of_le_of_lt (hdle.trans (min_le_left _ _)) (half_lt_self hr₀_pos)); linarith)
          gm hgm_lie hgm_skew hgm_uit hBCH w₀.1 w.1 hw₀1 hw1 (hdist_eq.symm ▸ hdw)
      have hT_lin : ‖T‖ ≤ 9 * Λstar * dist w₀ w := by
        have h2 := norm_le_two_mul_norm_exp_sub_one hTnorm
        rw [hdist_eq] at hTexp_sub; linarith
      set As : Ym →L[ℝ] Ym := casimirProj j₁ j₂ j₃ T
      set Ah : Ym →L[ℝ] Ym := T - As
      obtain ⟨a, ha⟩ := hs_coords As (hPs_mem T hTgm)
      have hAh_h : Ah ∈ hm := hPh_mem T hTgm
      have hcomm : Commute As Ah := by
        rw [ha, hJ.rep_pureQuatL]
        change _ * Ah = Ah * _
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          sub_eq_zero.1 hAh_h.2.1, sub_eq_zero.1 hAh_h.2.2.1, sub_eq_zero.1 hAh_h.2.2.2]
      have hT_split : NormedSpace.exp T = hJ.rep (expPureQuat a : ℍ[ℝ]) * NormedSpace.exp Ah := by
        rw [show T = As + Ah by dsimp [Ah]; abel, exp_add_of_commute_clm hcomm, ha, ← hJ.rep_expPureQuat]
      have hAs_b := (hCas.2.2.2.2 T).1
      have hAh_b := (hCas.2.2.2.2 T).2
      refine ⟨a, Ah, hAh_h, by rw [← mul_apply_eq_comp, ← hT_split, hTexp], ?_, ?_⟩
      · rw [← hnorm_pure a, ← ha]; linarith
      · linarith
    -- Step C: Exact local uniqueness at `ε₀ = 1 / 12`!
    have huniq : ∀ (w₀ : Metric.sphere (0 : Ym) 1) (a₁ a₂ : Fin 3 → ℝ) (S₁ S₂ : Ym →L[ℝ] Ym),
        S₁ ∈ hm → S₂ ∈ hm →
        ‖pureQuatL a₁‖ ≤ 1 / 12 → ‖pureQuatL a₂‖ ≤ 1 / 12 →
        ‖S₁‖ ≤ 1 / 12 → ‖S₂‖ ≤ 1 / 12 →
        hJ.rep (expPureQuat a₁ : ℍ[ℝ]) (NormedSpace.exp S₁ w₀.1) =
          hJ.rep (expPureQuat a₂ : ℍ[ℝ]) (NormedSpace.exp S₂ w₀.1) →
        expPureQuat a₁ = expPureQuat a₂ := by
      intro w₀ a₁ a₂ S₁ S₂ hS₁ hS₂ ha₁ ha₂ hS₁n hS₂n heq
      set J1 : Ym →L[ℝ] Ym := hJ.rep (pureQuatL a₁)
      set J2 : Ym →L[ℝ] Ym := hJ.rep (pureQuatL a₂)
      have hJ1n : ‖J1‖ ≤ 1 / 12 := by rw [hnorm_pure]; exact ha₁
      have hJ2n : ‖J2‖ ≤ 1 / 12 := by rw [hnorm_pure]; exact ha₂
      have hs_lie : IsNormClosedLieSubalgebra (sSub : Set (Ym →L[ℝ] Ym)) := by
        have hfin : Module.Finite ℝ sSub := by
          refine Module.Finite.span_of_finite ℝ (Set.toFinite _)
        refine ⟨Submodule.closed_of_finiteDimensional sSub, sSub.zero_mem,
          fun A hA B hB => sSub.add_mem hA hB, fun r A hA => sSub.smul_mem r hA,
          fun A hA B hB => ?_⟩
        obtain ⟨b, rfl⟩ := hs_coords B hB
        rw [hJ.rep_pureQuatL]
        have hbr_s : ∀ q ∈ ({j₁, j₂, j₃} : Set (Ym →L[ℝ] Ym)), opBracket A q ∈ sSub :=
          hs_ideal A (hs_sub_gm A hA)
        have hexp : opBracket A (b 0 • j₁ + b 1 • j₂ + b 2 • j₃) =
            b 0 • opBracket A j₁ + b 1 • opBracket A j₂ + b 2 • opBracket A j₃ := by
          simp only [opBracket, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
        rw [hexp]
        exact sSub.add_mem (sSub.add_mem (sSub.smul_mem _ (hbr_s j₁ (by simp)))
          (sSub.smul_mem _ (hbr_s j₂ (by simp)))) (sSub.smul_mem _ (hbr_s j₃ (by simp)))
      have hJ1_mem : J1 ∈ (sSub : Set (Ym →L[ℝ] Ym)) := by
        dsimp only [J1]; rw [hJ.rep_pureQuatL]
        exact sSub.add_mem (sSub.add_mem (sSub.smul_mem _ (Submodule.subset_span (by simp)))
          (sSub.smul_mem _ (Submodule.subset_span (by simp))))
          (sSub.smul_mem _ (Submodule.subset_span (by simp)))
      have hJ2_mem : J2 ∈ (sSub : Set (Ym →L[ℝ] Ym)) := by
        dsimp only [J2]; rw [hJ.rep_pureQuatL]
        exact sSub.add_mem (sSub.add_mem (sSub.smul_mem _ (Submodule.subset_span (by simp)))
          (sSub.smul_mem _ (Submodule.subset_span (by simp))))
          (sSub.smul_mem _ (Submodule.subset_span (by simp)))
      have hlog2 : (1 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      obtain ⟨Jt, hJt_s, hJt_exp, hJt_norm⟩ :=
        hBCH Ym (sSub : Set (Ym →L[ℝ] Ym)) hs_lie (-J2) (sSub.neg_mem hJ2_mem) J1 hJ1_mem
          (by rw [norm_neg]; linarith)
      obtain ⟨St, hSt_h, hSt_exp, hSt_norm⟩ :=
        hBCH Ym hm hhm_lie (-S₂) (by simpa using hhm_lie.2.2.2.1 (-1 : ℝ) S₂ hS₂) S₁ hS₁
          (by rw [norm_neg]; linarith)
      -- Bound `‖Jt‖, ‖St‖ ≤ 65 / 194` via `p15_dynkin_n5_bounds_and_cocycle.2`!
      have hbch_bound : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 3 →
          (1 / 2 : ℝ) * (-Real.log (2 - Real.exp u)) ≤ 65 / 194 := by
        intro u hu0 hu1
        have he1 : Real.exp u - 1 ≤ 65 / 162 :=
          (sub_le_sub_right (Real.exp_le_exp.2 hu1) 1).trans p15_dynkin_n5_bounds_and_cocycle.{0, 0, 0}.2.1.2.2.1
        have hlt : 0 < 2 - Real.exp u := by linarith
        -- `-log(1 - x) ≤ x / (1 - x)` for `x = exp u - 1 ∈ [0, 1/2)`!
        set x : ℝ := Real.exp u - 1
        have hx0 : 0 ≤ x := by linarith [Real.one_le_exp hu0]
        have hx_le : x ≤ 65 / 162 := he1
        have h1mx : 0 < 1 - x := by linarith
        have hlog_le : -Real.log (1 - x) ≤ x / (1 - x) := by
          rw [← Real.log_inv]
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 h1mx)
          have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1mx.ne']; ring
          linarith
        have hfrac : x / (1 - x) ≤ (65 / 162 : ℝ) / (1 - 65 / 162) := by
          rw [div_le_div_iff₀ h1mx (by norm_num)]; nlinarith
        have h2me : 2 - Real.exp u = 1 - x := by dsimp [x]; ring
        rw [h2me]
        have heq65 := p15_dynkin_n5_bounds_and_cocycle.{0, 0, 0}.2.1.2.2.2.2.1
        linarith
      have hJt_le : ‖Jt‖ ≤ 65 / 194 :=
        hJt_norm.trans (hbch_bound _ (by positivity) (by rw [norm_neg]; linarith))
      have hSt_le : ‖St‖ ≤ 65 / 194 :=
        hSt_norm.trans (hbch_bound _ (by positivity) (by rw [norm_neg]; linarith))
      have hcomm_JS : Commute Jt St := by
        obtain ⟨at_, hat⟩ := hs_coords Jt hJt_s
        rw [hat, hJ.rep_pureQuatL]; change _ * St = St * _
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          sub_eq_zero.1 hSt_h.2.1, sub_eq_zero.1 hSt_h.2.2.1, sub_eq_zero.1 hSt_h.2.2.2]
      have hcomm_exp : ∀ (X : Ym →L[ℝ] Ym), X ∈ sSub → ∀ (U : Ym →L[ℝ] Ym), U ∈ hm →
          NormedSpace.exp X * NormedSpace.exp U = NormedSpace.exp U * NormedSpace.exp X := by
        intro X hX U hU
        obtain ⟨ax, hax⟩ := hs_coords X hX
        have hXU : Commute X U := by
          rw [hax, hJ.rep_pureQuatL]; change _ * U = U * _
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
            sub_eq_zero.1 hU.2.1, sub_eq_zero.1 hU.2.2.1, sub_eq_zero.1 hU.2.2.2]
        exact Commute.exp_left (Commute.exp_right hXU)
      have hexp_fix : NormedSpace.exp (Jt + St) w₀.1 = w₀.1 := by
        rw [exp_add_of_commute_clm hcomm_JS, hJt_exp, hSt_exp]
        have h1 : NormedSpace.exp J1 (NormedSpace.exp S₁ w₀.1) = NormedSpace.exp J2 (NormedSpace.exp S₂ w₀.1) := by
          simpa [J1, J2, hJ.rep_expPureQuat] using heq
        have h2 := congrArg (fun u => (NormedSpace.exp (-S₂) * NormedSpace.exp (-J2)) u) h1
        change (NormedSpace.exp (-S₂) * NormedSpace.exp (-J2) * NormedSpace.exp J1 * NormedSpace.exp S₁) w₀.1 =
          (NormedSpace.exp (-S₂) * NormedSpace.exp (-J2) * NormedSpace.exp J2 * NormedSpace.exp S₂) w₀.1 at h2
        rw [mul_assoc (NormedSpace.exp (-S₂)) (NormedSpace.exp (-J2)) (NormedSpace.exp J2),
          exp_neg_mul_exp_clm, mul_one, exp_neg_mul_exp_clm, one_apply_eq_self] at h2
        have hc1 := hcomm_exp (-J2) (sSub.neg_mem hJ2_mem) (-S₂) (by simpa using hhm_lie.2.2.2.1 (-1 : ℝ) S₂ hS₂)
        have hc2 := hcomm_exp J1 hJ1_mem (-S₂) (by simpa using hhm_lie.2.2.2.1 (-1 : ℝ) S₂ hS₂)
        have hstep : NormedSpace.exp (-J2) * NormedSpace.exp J1 * (NormedSpace.exp (-S₂) * NormedSpace.exp S₁) =
            NormedSpace.exp (-S₂) * NormedSpace.exp (-J2) * NormedSpace.exp J1 * NormedSpace.exp S₁ := by
          calc NormedSpace.exp (-J2) * NormedSpace.exp J1 * (NormedSpace.exp (-S₂) * NormedSpace.exp S₁)
              = (NormedSpace.exp (-J2) * (NormedSpace.exp J1 * NormedSpace.exp (-S₂))) * NormedSpace.exp S₁ := by
                  simp only [mul_assoc]
            _ = (NormedSpace.exp (-J2) * (NormedSpace.exp (-S₂) * NormedSpace.exp J1)) * NormedSpace.exp S₁ := by
                  rw [hc2]
            _ = ((NormedSpace.exp (-J2) * NormedSpace.exp (-S₂)) * NormedSpace.exp J1) * NormedSpace.exp S₁ := by
                  simp only [mul_assoc]
            _ = ((NormedSpace.exp (-S₂) * NormedSpace.exp (-J2)) * NormedSpace.exp J1) * NormedSpace.exp S₁ := by
                  rw [hc1]
            _ = NormedSpace.exp (-S₂) * NormedSpace.exp (-J2) * NormedSpace.exp J1 * NormedSpace.exp S₁ := by
                  simp only [mul_assoc]
        exact (DFunLike.congr_fun hstep w₀.1).trans h2
      have hA_le : ‖Jt + St‖ ≤ 65 / 97 := by
        calc ‖Jt + St‖ ≤ ‖Jt‖ + ‖St‖ := norm_add_le _ _
          _ ≤ 65 / 194 + 65 / 194 := add_le_add hJt_le hSt_le
          _ = 65 / 97 := by norm_num
      have hAw0 : (Jt + St) w₀.1 = 0 := apply_eq_zero_of_exp_eq_self hA_le hexp_fix
      obtain ⟨at_, hat⟩ := hs_coords Jt hJt_s
      have hat_mem : at_ ∈ lineSet hJ hSub w₀.1 := by
        rw [mem_lineSet]
        refine ⟨-St, hSub.neg_mem hSt_h, ?_⟩
        rw [← hat]
        change -(St w₀.1) = Jt w₀.1
        exact (eq_neg_of_add_eq_zero_left hAw0).symm
      have hfin0 : Module.finrank ℝ (lineSet hJ hSub w₀.1) = 0 :=
        (hfinrank_const w₀.1 y (mem_sphere_zero_iff_norm.1 w₀.2) hy).trans hd0
      have hsub0 : Subsingleton (lineSet hJ hSub w₀.1) := Module.finrank_zero_iff.1 hfin0
      have hat0 : at_ = 0 := congrArg Subtype.val (Subsingleton.elim (⟨at_, hat_mem⟩ : lineSet hJ hSub w₀.1) 0)
      have hJt0 : Jt = 0 := by rw [hat, hat0, map_zero, map_zero]
      have hexp_eq : NormedSpace.exp J1 = NormedSpace.exp J2 := by
        have h1 : NormedSpace.exp (-J2) * NormedSpace.exp J1 = 1 := by
          rw [← hJt_exp, hJt0, NormedSpace.exp_zero]
        calc NormedSpace.exp J1 = (NormedSpace.exp J2 * NormedSpace.exp (-J2)) * NormedSpace.exp J1 := by
              rw [exp_mul_exp_neg_clm, one_mul]
          _ = NormedSpace.exp J2 * (NormedSpace.exp (-J2) * NormedSpace.exp J1) := by rw [mul_assoc]
          _ = NormedSpace.exp J2 := by rw [h1, mul_one]
      have hrep_eq : hJ.rep (expPureQuat a₁ : ℍ[ℝ]) = hJ.rep (expPureQuat a₂ : ℍ[ℝ]) := by
        rw [hJ.rep_expPureQuat, hJ.rep_expPureQuat]; exact hexp_eq
      apply Subtype.ext
      by_contra hne
      have hsub_ne : (expPureQuat a₁ : ℍ[ℝ]) - (expPureQuat a₂ : ℍ[ℝ]) ≠ 0 := sub_ne_zero.2 hne
      exact hJ.rep_apply_ne_zero hsub_ne hy0 (by
        rw [map_sub, sub_apply, hrep_eq, sub_self])
    -- Step D: Define the exact local `Sp(1)`-cocycle `q` at scale `δ₁` and fire `case_c3_contradiction`!
    set δ₁ : ℝ := min δ₀ (1 / (50 * ((45 / 2 : ℝ) * Λstar)))
    have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (by positivity)
    have hδ₁_bound : ∀ d : ℝ, d < δ₁ →
        (27 / 2 : ℝ) * Λstar * d ≤ 1 / 50 ∧ (45 / 2 : ℝ) * Λstar * d ≤ 1 / 50 := fun d hd => by
      have hd_le : d ≤ 1 / (50 * ((45 / 2 : ℝ) * Λstar)) := hd.le.trans (min_le_right _ _)
      have hpos : 0 < (45 / 2 : ℝ) * Λstar := by positivity
      have h2 : (45 / 2 : ℝ) * Λstar * d ≤ 1 / 50 := by
        have := mul_le_mul_of_nonneg_left hd_le hpos.le
        rwa [show (45 / 2 : ℝ) * Λstar * (1 / (50 * ((45 / 2 : ℝ) * Λstar))) = 1 / 50 by
          field_simp [hpos.ne']] at this
      exact ⟨by nlinarith [hΛstar], h2⟩
    classical
    let q : Metric.sphere (0 : Ym) 1 → Metric.sphere (0 : Ym) 1 → Metric.sphere (0 : ℍ[ℝ]) 1 :=
      fun w₀ w =>
        if h : dist w₀ w < δ₁ then
          expPureQuat (Classical.choose (hfact w₀ w (h.le.trans (min_le_left _ _))))
        else 1
    have hq_char : ∀ (w₀ w : Metric.sphere (0 : Ym) 1) (a : Fin 3 → ℝ) (S : Ym →L[ℝ] Ym),
        dist w₀ w < δ₁ → S ∈ hm → ‖pureQuatL a‖ ≤ 1 / 12 → ‖S‖ ≤ 1 / 12 →
        hJ.rep (expPureQuat a : ℍ[ℝ]) (NormedSpace.exp S w₀.1) = w.1 →
        q w₀ w = expPureQuat a := by
      intro w₀ w a S hdw hS ha hSn heq
      simp only [q, hdw, ↓reduceDIte]
      set a' := Classical.choose (hfact w₀ w (hdw.le.trans (min_le_left _ _)))
      obtain ⟨S', hS', heq', ha', hS'n⟩ := Classical.choose_spec (hfact w₀ w (hdw.le.trans (min_le_left _ _)))
      have hb := hδ₁_bound (dist w₀ w) hdw
      exact huniq w₀ a' a S' S hS' hS (by linarith) ha (by linarith) hSn (heq'.trans heq.symm)
    have hq_loc : IsLocalCocycle q δ₁ := by
      refine ⟨hδ₁_pos, fun w => ?_, fun w₀ w₁ w₂ h01 h12 h02 => ?_, fun U hU => ?_⟩
      · rw [hq_char w w 0 0 (by simpa using hδ₁_pos) hhm_lie.2.1
          (by rw [map_zero, norm_zero]; norm_num) (by simp) (by
            rw [expPureQuat_zero]
            change hJ.rep 1 (NormedSpace.exp (0 : Ym →L[ℝ] Ym) w.1) = w.1
            rw [map_one, NormedSpace.exp_zero]; rfl), expPureQuat_zero]
      · -- Cocycle law via BCH on `1/50 + 1/50`: `‖BCH‖ < 1/18 < 1/12`!
        obtain ⟨a₁, S₁, hS₁, heq₁, ha₁, hS₁n⟩ := hfact w₀ w₁ (h01.le.trans (min_le_left _ _))
        obtain ⟨a₂, S₂, hS₂, heq₂, ha₂, hS₂n⟩ := hfact w₁ w₂ (h12.le.trans (min_le_left _ _))
        have hb₁ := hδ₁_bound _ h01; have hb₂ := hδ₁_bound _ h12
        have hq01 : q w₀ w₁ = expPureQuat a₁ := hq_char w₀ w₁ a₁ S₁ h01 hS₁ (by linarith) (by linarith) heq₁
        have hq12 : q w₁ w₂ = expPureQuat a₂ := hq_char w₁ w₂ a₂ S₂ h12 hS₂ (by linarith) (by linarith) heq₂
        have hs_lie : IsNormClosedLieSubalgebra (sSub : Set (Ym →L[ℝ] Ym)) := by
          have hfin : Module.Finite ℝ sSub := Module.Finite.span_of_finite ℝ (Set.toFinite _)
          refine ⟨Submodule.closed_of_finiteDimensional sSub, sSub.zero_mem,
            fun A hA B hB => sSub.add_mem hA hB, fun r A hA => sSub.smul_mem r hA, fun A hA B hB => ?_⟩
          obtain ⟨b, rfl⟩ := hs_coords B hB; rw [hJ.rep_pureQuatL]
          have hbr_s := hs_ideal A (hs_sub_gm A hA)
          have hexp : opBracket A (b 0 • j₁ + b 1 • j₂ + b 2 • j₃) =
              b 0 • opBracket A j₁ + b 1 • opBracket A j₂ + b 2 • opBracket A j₃ := by
            simp only [opBracket, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
          rw [hexp]; exact sSub.add_mem (sSub.add_mem (sSub.smul_mem _ (hbr_s j₁ (by simp)))
            (sSub.smul_mem _ (hbr_s j₂ (by simp)))) (sSub.smul_mem _ (hbr_s j₃ (by simp)))
        have hJ_mem : ∀ a : Fin 3 → ℝ, hJ.rep (pureQuatL a) ∈ (sSub : Set (Ym →L[ℝ] Ym)) := fun a => by
          rw [hJ.rep_pureQuatL]
          exact sSub.add_mem (sSub.add_mem (sSub.smul_mem _ (Submodule.subset_span (by simp)))
            (sSub.smul_mem _ (Submodule.subset_span (by simp))))
            (sSub.smul_mem _ (Submodule.subset_span (by simp)))
        have hlog2_225 : (2 / 25 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        obtain ⟨J12, hJ12_s, hJ12_exp, hJ12_norm⟩ :=
          hBCH Ym (sSub : Set (Ym →L[ℝ] Ym)) hs_lie (hJ.rep (pureQuatL a₂)) (hJ_mem a₂)
            (hJ.rep (pureQuatL a₁)) (hJ_mem a₁) (by rw [hnorm_pure, hnorm_pure]; linarith)
        obtain ⟨S12, hS12_h, hS12_exp, hS12_norm⟩ :=
          hBCH Ym hm hhm_lie S₂ hS₂ S₁ hS₁ (by linarith)
        have hbch12 : ∀ u : ℝ, 0 ≤ u → u ≤ 2 / 25 →
            (1 / 2 : ℝ) * (-Real.log (2 - Real.exp u)) ≤ 1 / 12 := by
          intro u hu0 hu1
          have he1 : Real.exp u - 1 ≤ 3908 / 46875 :=
            (sub_le_sub_right (Real.exp_le_exp.2 hu1) 1).trans p15_dynkin_n5_bounds_and_cocycle.{0, 0, 0}.2.1.2.2.2.2.2.2.2.2.1
          have he2 : (3908 : ℝ) / 46875 < 1 / 10 := p15_dynkin_n5_bounds_and_cocycle.{0, 0, 0}.2.1.2.2.2.2.2.2.2.2.2.1
          set x : ℝ := Real.exp u - 1
          have hx_le : x ≤ 1 / 10 := by linarith
          have h1mx : 0 < 1 - x := by linarith
          have hlog_le : -Real.log (1 - x) ≤ x / (1 - x) := by
            rw [← Real.log_inv]
            have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 h1mx)
            have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1mx.ne']; ring
            linarith
          have hfrac : x / (1 - x) ≤ (1 / 10 : ℝ) / (1 - 1 / 10) := by
            rw [div_le_div_iff₀ h1mx (by norm_num)]; nlinarith
          rw [show 2 - Real.exp u = 1 - x by dsimp [x]; ring]
          have h18 := p15_dynkin_n5_bounds_and_cocycle.{0, 0, 0}.2.1.2.2.2.2.2.2.2.2.2.2.1
          have h18_lt := p15_dynkin_n5_bounds_and_cocycle.{0, 0, 0}.2.1.2.2.2.2.2.2.2.2.2.2.2
          linarith
        obtain ⟨a12, ha12⟩ := hs_coords J12 hJ12_s
        have ha12_n : ‖pureQuatL a12‖ ≤ 1 / 12 := by
          rw [← hnorm_pure a12, ← ha12]
          exact hJ12_norm.trans (hbch12 _ (by positivity) (by rw [hnorm_pure, hnorm_pure]; linarith))
        have hS12_n : ‖S12‖ ≤ 1 / 12 :=
          hS12_norm.trans (hbch12 _ (by positivity) (by linarith))
        have hprod_eq : expPureQuat a12 = expPureQuat a₂ * expPureQuat a₁ := by
          apply Subtype.ext; by_contra hne
          have hsub_ne : (expPureQuat a12 : ℍ[ℝ]) - (expPureQuat a₂ : ℍ[ℝ]) * (expPureQuat a₁ : ℍ[ℝ]) ≠ 0 :=
            sub_ne_zero.2 hne
          refine hJ.rep_apply_ne_zero hsub_ne hy0 ?_
          rw [map_sub, map_mul, hJ.rep_expPureQuat, hJ.rep_expPureQuat, hJ.rep_expPureQuat,
            ← ha12, ← hJ12_exp, sub_self]; rfl
        have heq02 : hJ.rep (expPureQuat a12 : ℍ[ℝ]) (NormedSpace.exp S12 w₀.1) = w₂.1 := by
          rw [hJ.rep_expPureQuat, ← ha12, hJ12_exp, hS12_exp]
          have hcomm_a1S2 : NormedSpace.exp (hJ.rep (pureQuatL a₁)) * NormedSpace.exp S₂ =
              NormedSpace.exp S₂ * NormedSpace.exp (hJ.rep (pureQuatL a₁)) := by
            have hc : Commute (hJ.rep (pureQuatL a₁)) S₂ := by
              rw [hJ.rep_pureQuatL]; change _ * S₂ = S₂ * _
              simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
                sub_eq_zero.1 hS₂.2.1, sub_eq_zero.1 hS₂.2.2.1, sub_eq_zero.1 hS₂.2.2.2]
            exact Commute.exp_left (Commute.exp_right hc)
          calc (NormedSpace.exp (hJ.rep (pureQuatL a₂)) * NormedSpace.exp (hJ.rep (pureQuatL a₁)))
                ((NormedSpace.exp S₂ * NormedSpace.exp S₁) w₀.1)
              = NormedSpace.exp (hJ.rep (pureQuatL a₂)) (NormedSpace.exp S₂
                  (NormedSpace.exp (hJ.rep (pureQuatL a₁)) (NormedSpace.exp S₁ w₀.1))) := by
                    simp only [mul_apply_eq_comp]
                    congr 1
                    exact DFunLike.congr_fun hcomm_a1S2 (NormedSpace.exp S₁ w₀.1)
            _ = NormedSpace.exp (hJ.rep (pureQuatL a₂)) (NormedSpace.exp S₂ w₁.1) := by
                  rw [← hJ.rep_expPureQuat a₁, heq₁]
            _ = w₂.1 := by rw [← hJ.rep_expPureQuat a₂, heq₂]
        rw [hq01, hq12, ← hprod_eq]
        exact hq_char w₀ w₂ a12 S12 h02 hS12_h ha12_n hS12_n heq02
      · -- `small`: `‖q a b - 1‖ ≤ ‖pureQuatL a‖ ≤ (27/2) Λstar * dist a b → 0`!
        rw [Metric.mem_nhds_iff] at hU
        obtain ⟨ε, hε, hball⟩ := hU
        refine ⟨min δ₁ (ε / ((27 / 2 : ℝ) * Λstar + 1)), lt_min hδ₁_pos (by positivity), fun w₀ w hdw => ?_⟩
        have hd1 : dist w₀ w < δ₁ := lt_of_lt_of_le hdw (min_le_left _ _)
        apply hball
        have hq_val : q w₀ w = expPureQuat (Classical.choose (hfact w₀ w (hd1.le.trans (min_le_left _ _)))) := by
          simp only [q, hd1, ↓reduceDIte]
        rw [hq_val, Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
        set a' := Classical.choose (hfact w₀ w (hd1.le.trans (min_le_left _ _)))
        obtain ⟨_, _, _, ha', _⟩ := Classical.choose_spec (hfact w₀ w (hd1.le.trans (min_le_left _ _)))
        have hlt : dist w₀ w < ε / ((27 / 2 : ℝ) * Λstar + 1) := lt_of_lt_of_le hdw (min_le_right _ _)
        have hpos : 0 < (27 / 2 : ℝ) * Λstar + 1 := by positivity
        have h1 : ((27 / 2 : ℝ) * Λstar + 1) * dist w₀ w < ε := by
          have := mul_lt_mul_of_pos_left hlt hpos
          rwa [mul_div_cancel₀ _ hpos.ne'] at this
        calc ‖(expPureQuat a' : ℍ[ℝ]) - 1‖ ≤ ‖pureQuatL a'‖ := norm_expPureQuat_sub_one_le a'
          _ ≤ (27 / 2 : ℝ) * Λstar * dist w₀ w := ha'
          _ < ε := by nlinarith [dist_nonneg (x := w₀) (y := w)]
    -- Check `‖hJ.rep u y‖ = 1` for every `u ∈ Sp(1)`!
    have hrep_iso : ∀ u : Metric.sphere (0 : ℍ[ℝ]) 1, ∀ w : Ym, ‖hJ.rep u.1 w‖ = ‖w‖ := by
      intro u w
      -- Write `u = expPureQuat a` (Wait: `u = cos θ + sin θ • v`, so `hJ.rep u = exp(θ • hJ.rep v)` is an isometry!).
      by_cases hv0 : ‖pureQuatL ![u.1.imI, u.1.imJ, u.1.imK]‖ = 0
      · have h0 := norm_eq_zero.1 hv0
        have him : u.1.imI = 0 ∧ u.1.imJ = 0 ∧ u.1.imK = 0 :=
          ⟨congrArg QuaternionAlgebra.imI h0, congrArg QuaternionAlgebra.imJ h0,
            congrArg QuaternionAlgebra.imK h0⟩
        have hre : u.1.re ^ 2 = 1 := by
          have := norm_sq_eq_sum u.1
          rw [mem_sphere_zero_iff_norm.1 u.2, him.1, him.2.1, him.2.2] at this; linarith
        rcases sq_eq_one_iff.1 hre with h1 | h1
        · have hu1 : u.1 = 1 := by ext <;> simp [h1, him.1, him.2.1, him.2.2]
          rw [hu1, map_one]; rfl
        · have hu1 : u.1 = -1 := by ext <;> simp [h1, him.1, him.2.1, him.2.2]
          rw [hu1, map_neg, map_one]; simp
      · set v : Fin 3 → ℝ := ![u.1.imI, u.1.imJ, u.1.imK]
        set s : ℝ := ‖pureQuatL v‖
        have hs : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
        set θ : ℝ := Real.arccos u.1.re
        have hre_le : |u.1.re| ≤ 1 := by
          have := norm_sq_eq_sum u.1; rw [mem_sphere_zero_iff_norm.1 u.2] at this
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg u.1.imI, sq_nonneg u.1.imJ, sq_nonneg u.1.imK]
        have hcos : Real.cos θ = u.1.re := Real.cos_arccos (abs_le.1 hre_le).1 (abs_le.1 hre_le).2
        have hsin : Real.sin θ = s := by
          rw [Real.sin_arccos]
          have := norm_sq_eq_sum u.1; rw [mem_sphere_zero_iff_norm.1 u.2] at this
          have hsq : s ^ 2 = u.1.imI ^ 2 + u.1.imJ ^ 2 + u.1.imK ^ 2 := by
            rw [norm_sq_eq_sum]; simp [pureQuatL, v]
          rw [show 1 - u.1.re ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs.le]
        let a : Fin 3 → ℝ := (θ / s) • v
        have ha_norm : ‖pureQuatL a‖ = θ := by
          have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
          rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hs.ne']
        have hθ_pos : 0 < θ := by
          by_contra hle; push Not at hle
          have h0 : θ = 0 := le_antisymm hle (Real.arccos_nonneg _)
          rw [h0, Real.sin_zero] at hsin; linarith
        have hu_eq : expPureQuat a = u := by
          apply Subtype.ext
          have ha0 : ‖pureQuatL a‖ ≠ 0 := by rw [ha_norm]; exact hθ_pos.ne'
          have hexp_val : (expPureQuat a : ℍ[ℝ]) =
              ⟨Real.cos θ, (Real.sin θ / θ) * a 0, (Real.sin θ / θ) * a 1, (Real.sin θ / θ) * a 2⟩ := by
            change (if ‖pureQuatL a‖ = 0 then _ else _) = _
            rw [ite_eq_right ha0, ha_norm]
          rw [hexp_val, hcos, hsin]
          ext
          · rfl
          · change (s / θ) * ((θ / s) * u.1.imI) = u.1.imI; field_simp [hs.ne', hθ_pos.ne']
          · change (s / θ) * ((θ / s) * u.1.imJ) = u.1.imJ; field_simp [hs.ne', hθ_pos.ne']
          · change (s / θ) * ((θ / s) * u.1.imK) = u.1.imK; field_simp [hs.ne', hθ_pos.ne']
        rw [← hu_eq, hJ.rep_expPureQuat]
        have ha_mem : hJ.rep (pureQuatL a) ∈ sSub := by
          rw [hJ.rep_pureQuatL]
          exact sSub.add_mem (sSub.add_mem (sSub.smul_mem _ (Submodule.subset_span (by simp)))
            (sSub.smul_mem _ (Submodule.subset_span (by simp))))
            (sSub.smul_mem _ (Submodule.subset_span (by simp)))
        simpa using hgm_skew _ (hs_sub_gm _ ha_mem) 1 w
    -- Fire **`case_c3_contradiction`**!!
    let Φ : C(I × Metric.sphere (0 : ℍ[ℝ]) 1, Metric.sphere (0 : Ym) 1) :=
      ⟨straightHomotopy hJ hy0 hz_not, continuous_straightHomotopy hJ hy0 hz_not⟩
    -- Choose `η₀ > 0` so `dist u u' < η₀ → dist u u' < 1/100 ∧ dist (Φ (0, u)) (Φ (0, u')) < δ₁`!
    have hcont0 : Continuous (fun u : Metric.sphere (0 : ℍ[ℝ]) 1 => Φ (0, u)) :=
      Φ.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hcont0) δ₁ hδ₁_pos
    set η₀ : ℝ := min η₁ (1 / 100)
    have hη₀_pos : 0 < η₀ := lt_min hη₁_pos (by norm_num)
    refine case_c3_contradiction hIdS3 hq_loc Φ hη₀_pos (fun u u' huu' => ?_)
      ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩ (fun u => Subtype.ext (by
        change ((straightHomotopy hJ hy0 hz_not (1, u) : Metric.sphere (0 : Ym) 1) : Ym) = z
        rw [straightHomotopy_one, hz1, inv_one, one_smul]))
    -- Verify `u' = q (Φ (0, u)) (Φ (0, u')) * u` for `dist u u' < η₀`!
    set r : Metric.sphere (0 : ℍ[ℝ]) 1 := u' * u⁻¹
    have hr_dist : dist (r : ℍ[ℝ]) 1 < 1 / 100 := by
      have hu_norm : ‖(u : ℍ[ℝ])‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
      have hu_inv : ((u⁻¹ : Metric.sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = star (u : ℍ[ℝ]) := by
        have h1 : (u : ℍ[ℝ]) * ((u⁻¹ : Metric.sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = 1 :=
          congrArg Subtype.val (mul_inv_cancel u)
        calc ((u⁻¹ : Metric.sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ])
            = (star (u : ℍ[ℝ]) * (u : ℍ[ℝ])) * ((u⁻¹ : Metric.sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) := by
                rw [norm_sq_of_norm_one hu_norm, one_mul]
          _ = star (u : ℍ[ℝ]) * ((u : ℍ[ℝ]) * ((u⁻¹ : Metric.sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ])) := by rw [mul_assoc]
          _ = star (u : ℍ[ℝ]) := by rw [h1, mul_one]
      have hru : (r : ℍ[ℝ]) = (u' : ℍ[ℝ]) * star (u : ℍ[ℝ]) := by
        change (u' : ℍ[ℝ]) * ((u⁻¹ : Metric.sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = _
        rw [hu_inv]
      rw [dist_eq_norm, hru]
      have hsub : (u' : ℍ[ℝ]) * star (u : ℍ[ℝ]) - 1 = ((u' : ℍ[ℝ]) - (u : ℍ[ℝ])) * star (u : ℍ[ℝ]) := by
        rw [sub_mul, mul_star_eq_one_of_norm_one hu_norm]
      rw [hsub, norm_mul, Quaternion.norm_star, hu_norm, mul_one, norm_sub_rev]
      have h1 : ‖(u : ℍ[ℝ]) - (u' : ℍ[ℝ])‖ < η₀ := by rwa [Subtype.dist_eq, dist_eq_norm] at huu'
      exact lt_of_lt_of_le h1 (min_le_right _ _)
    obtain ⟨a, ha_exp, ha_norm⟩ := exists_expPureQuat_of_dist_one hr_dist
    have hd_Φ : dist (Φ (0, u)) (Φ (0, u')) < δ₁ :=
      hη₁ (lt_of_lt_of_le huu' (min_le_left _ _))
    have hΦ0 : ∀ v : Metric.sphere (0 : ℍ[ℝ]) 1, (Φ (0, v)).1 = hJ.rep v.1 y := fun v =>
      straightHomotopy_zero_of_norm hJ hy0 hz_not v (by rw [hrep_iso v y, hy])
    have hact : hJ.rep (expPureQuat a : ℍ[ℝ]) (NormedSpace.exp (0 : Ym →L[ℝ] Ym) (Φ (0, u)).1) = (Φ (0, u')).1 := by
      rw [NormedSpace.exp_zero, one_apply_eq_self, hΦ0 u, hΦ0 u', ha_exp,
        ← mul_apply_eq_comp, ← map_mul]
      have hmul : (r : ℍ[ℝ]) * u.1 = u'.1 := congrArg Subtype.val (inv_mul_cancel_right u' u)
      rw [hmul]
    have hq_eq : q (Φ (0, u)) (Φ (0, u')) = expPureQuat a :=
      hq_char (Φ (0, u)) (Φ (0, u')) a 0 hd_Φ hhm_lie.2.1 (by linarith) (by simp) hact
    rw [hq_eq, ha_exp]
    exact (inv_mul_cancel_right u' u).symm
  · -- **Case `d = 1` (`c = 2`):** Line field `S_{Ym} → projPlane` contradicts `HopfFibrationNotNullHomotopic`!
    -- Step A: Pick `z ∈ S_{Ym} \ ℍ y` and form `straightHomotopy`!
    have hex_z : ∃ z : Ym, ‖z‖ = 1 ∧ ∀ a : ℍ[ℝ], hJ.rep a y ≠ z := by
      let hySub : Submodule ℝ Ym := LinearMap.range (evalAt y ∘ₗ hJ.rep.toLinearMap)
      have hfin_hy : Module.Finite ℝ hySub := Module.Finite.range _
      have hne_top : hySub ≠ ⊤ := fun htop => by
        have : Module.Finite ℝ (⊤ : Submodule ℝ Ym) := htop ▸ hfin_hy
        exact hInfNeg (Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := Ym)))
      obtain ⟨w, hw⟩ : ∃ w : Ym, w ∉ hySub := by
        by_contra hall; push Not at hall; exact hne_top (eq_top_iff.2 fun x _ => hall x)
      have hw0 : w ≠ 0 := fun h => hw (h ▸ hySub.zero_mem)
      have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
      refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwp, inv_mul_cancel₀ hwp.ne'],
        fun a ha => hw ?_⟩
      refine ⟨‖w‖ • a, ?_⟩
      change hJ.rep (‖w‖ • a) y = w
      rw [map_smul hJ.rep ‖w‖ a, smul_apply, ha, smul_smul, mul_inv_cancel₀ hwp.ne', one_smul]
    obtain ⟨z, hz1, hz_not⟩ := hex_z
    -- Step B: For every `w ∈ S_{Ym}`, `lineSet hJ hSub w` has `finrank = 1`, giving a unit vector in `Sph2`!
    have hex_u : ∀ w : Metric.sphere (0 : Ym) 1, ∃ v : Sph2, (fun i => (v : EuclideanSpace ℝ (Fin 3)) i) ∈ lineSet hJ hSub w.1 := by
      intro w
      have hf1 : Module.finrank ℝ (lineSet hJ hSub w.1) = 1 :=
        (hfinrank_const w.1 y (mem_sphere_zero_iff_norm.1 w.2) hy).trans hd1
      have hnt : Nontrivial (lineSet hJ hSub w.1) :=
        Module.nontrivial_of_finrank_pos (by rw [hf1]; exact zero_lt_one)
      obtain ⟨a, ha_ne⟩ := exists_ne (0 : lineSet hJ hSub w.1)
      let e3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 a.1
      have he3_ne : e3 ≠ 0 := fun h => ha_ne (Subtype.ext (funext fun i => congrFun (congrArg WithLp.ofLp h) i))
      have hp : 0 < ‖e3‖ := norm_pos_iff.2 he3_ne
      refine ⟨⟨‖e3‖⁻¹ • e3, by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hp, inv_mul_cancel₀ hp.ne']⟩, ?_⟩
      have hmem : ‖e3‖⁻¹ • a.1 ∈ lineSet hJ hSub w.1 := (lineSet hJ hSub w.1).smul_mem _ a.2
      exact hmem
    let uSph : Metric.sphere (0 : Ym) 1 → Sph2 := fun w => Classical.choose (hex_u w)
    have huSph_mem : ∀ w : Metric.sphere (0 : Ym) 1,
        (fun i => (uSph w : EuclideanSpace ℝ (Fin 3)) i) ∈ lineSet hJ hSub w.1 := fun w =>
      Classical.choose_spec (hex_u w)
    -- Two unit vectors in the same 1D `lineSet` have the SAME `toProjPlane` image!
    have hproj_eq_of_mem : ∀ (w : Metric.sphere (0 : Ym) 1) (v : Sph2),
        (fun i => (v : EuclideanSpace ℝ (Fin 3)) i) ∈ lineSet hJ hSub w.1 →
        toProjPlane v = toProjPlane (uSph w) := by
      intro w v hv
      have hf1 : Module.finrank ℝ (lineSet hJ hSub w.1) = 1 :=
        (hfinrank_const w.1 y (mem_sphere_zero_iff_norm.1 w.2) hy).trans hd1
      have hu_ne : (⟨fun i => (uSph w : EuclideanSpace ℝ (Fin 3)) i, huSph_mem w⟩ : lineSet hJ hSub w.1) ≠ 0 := by
        intro h0
        have h1 : (uSph w : EuclideanSpace ℝ (Fin 3)) = 0 := by
          ext i; exact congrFun (congrArg Subtype.val h0) i
        have h2 := mem_sphere_zero_iff_norm.1 (uSph w).2
        rw [h1, norm_zero] at h2; norm_num at h2
      have htop : Submodule.span ℝ {(⟨fun i => (uSph w : EuclideanSpace ℝ (Fin 3)) i, huSph_mem w⟩ : lineSet hJ hSub w.1)} = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu_ne, hf1])
      have hmem := htop ▸ Submodule.mem_top (x := (⟨fun i => (v : EuclideanSpace ℝ (Fin 3)) i, hv⟩ : lineSet hJ hSub w.1))
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hveq : (v : EuclideanSpace ℝ (Fin 3)) = c • (uSph w : EuclideanSpace ℝ (Fin 3)) := by
        ext i; exact (congrFun (congrArg Subtype.val hc) i).symm
      have hc_abs : |c| = 1 := by
        have h1 := mem_sphere_zero_iff_norm.1 v.2
        rw [hveq, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.1 (uSph w).2, mul_one] at h1
        exact h1
      rw [toProjPlane_eq_iff]
      rcases eq_or_eq_neg_of_abs_eq hc_abs with rfl | rfl
      · left; rw [hveq, one_smul]
      · right; rw [hveq, neg_one_smul]
    -- Define `Ψ : S_{Ym} → projPlane` and prove `Continuous Ψ` via local factorization (`p15_newton_bch`)!
    let Ψ : Metric.sphere (0 : Ym) 1 → projPlane := fun w => toProjPlane (uSph w)
    obtain ⟨r₀, hr₀_pos, hr₀_mod⟩ :=
      modulusOfSmoothness_le_of_isUniformlySmooth hUS_Ym (show (0 : ℝ) < 1 / 16 by norm_num)
    set δ₀ : ℝ := min (r₀ / 2) (1 / (16 * Λstar ^ 2))
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr₀_pos) (by positivity)
    have hΨ_cont : Continuous Ψ := by
      rw [continuous_iff_continuousAt]
      intro w₀
      have hproj_cont : Continuous toProjPlane := continuous_quot_mk
      have hconj_at : ContinuousAt (fun q : Metric.sphere (0 : ℍ[ℝ]) 1 =>
          toProjPlane (conjSph (uSph w₀) (sp1Equiv q))) 1 :=
        (hproj_cont.comp ((continuous_conjSph (uSph w₀)).comp sp1Equiv.continuous)).continuousAt
      have hval1 : toProjPlane (conjSph (uSph w₀) (sp1Equiv 1)) = Ψ w₀ := by
        congr 1; apply Subtype.ext
        ext i; fin_cases i <;> simp [conjSph, pureCoords, pureQuat, sp1Equiv, quatOf_toE4]
      rw [ContinuousAt, hval1] at hconj_at
      rw [ContinuousAt, Filter.tendsto_def]
      intro U hU
      have h1 := Filter.tendsto_def.1 hconj_at U hU
      rw [Metric.mem_nhds_iff] at h1
      obtain ⟨η, hη_pos, hη⟩ := h1
      rw [Metric.mem_nhds_iff]
      refine ⟨min δ₀ (η / ((27 / 2 : ℝ) * Λstar + 1)), lt_min hδ₀_pos (by positivity), fun w hw => ?_⟩
      rw [Metric.mem_ball, dist_comm] at hw
      have hdw0 : dist w₀ w ≤ δ₀ := (lt_of_lt_of_le hw (min_le_left _ _)).le
      have hw₀1 : ‖w₀.1‖ = 1 := mem_sphere_zero_iff_norm.1 w₀.2
      have hw1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
      have hdist_eq : ‖w.1 - w₀.1‖ = dist w₀ w := by rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
      obtain ⟨T, hTgm, hTexp, hTnorm, hTexp_sub⟩ :=
        p15_newton_bch hΛstar hδ₀_pos (min_le_right _ _)
          (fun d hd0 hdle => by
            have := hr₀_mod d hd0 (lt_of_le_of_lt (hdle.trans (min_le_left _ _)) (half_lt_self hr₀_pos)); linarith)
          gm hgm_lie hgm_skew hgm_uit hBCH w₀.1 w.1 hw₀1 hw1 (hdist_eq.symm ▸ hdw0)
      have hT_lin : ‖T‖ ≤ 9 * Λstar * dist w₀ w := by
        have h2 := norm_le_two_mul_norm_exp_sub_one hTnorm
        rw [hdist_eq] at hTexp_sub; linarith
      obtain ⟨a, ha⟩ := hs_coords (casimirProj j₁ j₂ j₃ T) (hPs_mem T hTgm)
      have ha_le : ‖pureQuatL a‖ ≤ (27 / 2 : ℝ) * Λstar * dist w₀ w := by
        rw [← hnorm_pure a, ← ha]; linarith [(hCas.2.2.2.2 T).1]
      set q : Metric.sphere (0 : ℍ[ℝ]) 1 := expPureQuat a
      -- Show `Ψ w = toProjPlane (conjSph (uSph w₀) (sp1Equiv q))`!
      have hΨw : Ψ w = toProjPlane (conjSph (uSph w₀) (sp1Equiv q)) := by
        have hconj_mem : (fun i => ((conjSph (uSph w₀) (sp1Equiv q) : Sph2) : EuclideanSpace ℝ (Fin 3)) i) ∈
            lineSet hJ hSub w.1 := by
          rw [← hTexp]
          -- Note `hlineSet_conj_exp` uses the EXACT same `q = expPureQuat a`!
          set As : Ym →L[ℝ] Ym := casimirProj j₁ j₂ j₃ T
          set Ah : Ym →L[ℝ] Ym := T - As
          have hAh_h : Ah ∈ hm := hPh_mem T hTgm
          have hAs_comm_h : ∀ X ∈ hm, As * X = X * As := fun X hX => by
            rw [ha, hJ.rep_pureQuatL]
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
              sub_eq_zero.1 hX.2.1, sub_eq_zero.1 hX.2.2.1, sub_eq_zero.1 hX.2.2.2]
          have hexp_T : NormedSpace.exp T = hJ.rep q.1 * NormedSpace.exp Ah := by
            rw [show T = As + Ah by dsimp [Ah]; abel, exp_add_of_commute_clm (hAs_comm_h Ah hAh_h),
              ha, ← hJ.rep_expPureQuat]
          have hexp_Ah_comm : ∀ x : ℍ[ℝ], NormedSpace.exp Ah * hJ.rep x = hJ.rep x * NormedSpace.exp Ah := fun x => by
            have hc : Commute Ah (hJ.rep x) := by
              rw [hJ.rep_apply]; change Ah * _ = _ * Ah
              simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
                sub_eq_zero.1 hAh_h.2.1, sub_eq_zero.1 hAh_h.2.2.1, sub_eq_zero.1 hAh_h.2.2.2]
            exact Commute.exp_left hc
          have hqi : star q.1 * q.1 = 1 := norm_sq_of_norm_one (mem_sphere_zero_iff_norm.1 q.2)
          obtain ⟨S, hS, hSw0⟩ := (mem_lineSet hJ hSub w₀.1 _).1 (huSph_mem w₀)
          rw [mem_lineSet]
          refine ⟨NormedSpace.exp T * S * NormedSpace.exp (-T), hexp_conj_hm T hTgm S hS, ?_⟩
          change NormedSpace.exp T (S (NormedSpace.exp (-T) (NormedSpace.exp T w₀.1))) = _
          rw [← mul_apply_eq_comp (NormedSpace.exp (-T)) (NormedSpace.exp T) w₀.1,
            exp_neg_mul_exp_clm, one_apply_eq_self, hSw0]
          have hpc_eq : pureQuatL (fun i => ((conjSph (uSph w₀) (sp1Equiv q) : Sph2) : EuclideanSpace ℝ (Fin 3)) i) =
              q.1 * pureQuatL (fun i => (uSph w₀ : EuclideanSpace ℝ (Fin 3)) i) * star q.1 := by
            have hre : (q.1 * pureQuat (uSph w₀) * star q.1).re = 0 :=
              re_conj_pure_eq_zero q.1 (pureQuat (uSph w₀)) (pureQuat_re _)
            ext
            · exact hre.symm
            · change (quatOf (sp1Equiv q) * pureQuat (uSph w₀) * star (quatOf (sp1Equiv q))).imI = _
              rw [sp1Equiv_apply, quatOf_toE4]; rfl
            · change (quatOf (sp1Equiv q) * pureQuat (uSph w₀) * star (quatOf (sp1Equiv q))).imJ = _
              rw [sp1Equiv_apply, quatOf_toE4]; rfl
            · change (quatOf (sp1Equiv q) * pureQuat (uSph w₀) * star (quatOf (sp1Equiv q))).imK = _
              rw [sp1Equiv_apply, quatOf_toE4]; rfl
          rw [hpc_eq, map_mul, map_mul, hexp_T]
          change hJ.rep q.1 (NormedSpace.exp Ah (hJ.rep (pureQuatL _) w₀.1)) =
            hJ.rep q.1 (hJ.rep (pureQuatL _) (hJ.rep (star q.1) (hJ.rep q.1 (NormedSpace.exp Ah w₀.1))))
          rw [← mul_apply_eq_comp (hJ.rep (star q.1)) (hJ.rep q.1), ← map_mul, hqi,
            map_one, one_apply_eq_self,
            ← mul_apply_eq_comp (NormedSpace.exp Ah) (hJ.rep (pureQuatL _)),
            hexp_Ah_comm]; rfl
        exact (hproj_eq_of_mem w _ hconj_mem).symm
      change Ψ w ∈ U
      rw [hΨw]
      apply hη
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      have hlt : dist w₀ w < η / ((27 / 2 : ℝ) * Λstar + 1) := lt_of_lt_of_le hw (min_le_right _ _)
      have hpos : 0 < (27 / 2 : ℝ) * Λstar + 1 := by positivity
      have h1 : ((27 / 2 : ℝ) * Λstar + 1) * dist w₀ w < η := by
        have := mul_lt_mul_of_pos_left hlt hpos; rwa [mul_div_cancel₀ _ hpos.ne'] at this
      calc ‖(q : ℍ[ℝ]) - 1‖ ≤ ‖pureQuatL a‖ := norm_expPureQuat_sub_one_le a
        _ ≤ (27 / 2 : ℝ) * Λstar * dist w₀ w := ha_le
        _ < η := by nlinarith [dist_nonneg (x := w₀) (y := w)]
    -- Check `‖hJ.rep q y‖ = 1` for every `q ∈ Sp(1)` (same 20-line Euler formula) and fire **`case_c2_contradiction`**!
    have hrep_iso : ∀ q : Metric.sphere (0 : ℍ[ℝ]) 1, ‖hJ.rep q.1 y‖ = 1 := fun q => by
      by_cases hv0 : ‖pureQuatL ![q.1.imI, q.1.imJ, q.1.imK]‖ = 0
      · have h0 := norm_eq_zero.1 hv0
        have him : q.1.imI = 0 ∧ q.1.imJ = 0 ∧ q.1.imK = 0 :=
          ⟨congrArg QuaternionAlgebra.imI h0, congrArg QuaternionAlgebra.imJ h0,
            congrArg QuaternionAlgebra.imK h0⟩
        have hre : q.1.re ^ 2 = 1 := by
          have := norm_sq_eq_sum q.1; rw [mem_sphere_zero_iff_norm.1 q.2, him.1, him.2.1, him.2.2] at this; linarith
        rcases sq_eq_one_iff.1 hre with h1 | h1
        · have hq1 : q.1 = 1 := by ext <;> simp [h1, him.1, him.2.1, him.2.2]
          rw [hq1, map_one]; simpa using hy
        · have hq1 : q.1 = -1 := by ext <;> simp [h1, him.1, him.2.1, him.2.2]
          rw [hq1, map_neg, map_one]; simpa using hy
      · set v : Fin 3 → ℝ := ![q.1.imI, q.1.imJ, q.1.imK]
        set s : ℝ := ‖pureQuatL v‖
        have hs : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
        set θ : ℝ := Real.arccos q.1.re
        have hre_le : |q.1.re| ≤ 1 := by
          have := norm_sq_eq_sum q.1; rw [mem_sphere_zero_iff_norm.1 q.2] at this
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg q.1.imI, sq_nonneg q.1.imJ, sq_nonneg q.1.imK]
        have hcos : Real.cos θ = q.1.re := Real.cos_arccos (abs_le.1 hre_le).1 (abs_le.1 hre_le).2
        have hsin : Real.sin θ = s := by
          rw [Real.sin_arccos]
          have := norm_sq_eq_sum q.1; rw [mem_sphere_zero_iff_norm.1 q.2] at this
          have hsq : s ^ 2 = q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 := by rw [norm_sq_eq_sum]; simp [pureQuatL, v]
          rw [show 1 - q.1.re ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs.le]
        let a : Fin 3 → ℝ := (θ / s) • v
        have ha_norm : ‖pureQuatL a‖ = θ := by
          have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
          rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hs.ne']
        have hθ_pos : 0 < θ := by
          by_contra hle; push Not at hle
          have h0 : θ = 0 := le_antisymm hle (Real.arccos_nonneg _)
          rw [h0, Real.sin_zero] at hsin; linarith
        have hq_eq : expPureQuat a = q := by
          apply Subtype.ext
          have ha0 : ‖pureQuatL a‖ ≠ 0 := by rw [ha_norm]; exact hθ_pos.ne'
          have hexp_val : (expPureQuat a : ℍ[ℝ]) =
              ⟨Real.cos θ, (Real.sin θ / θ) * a 0, (Real.sin θ / θ) * a 1, (Real.sin θ / θ) * a 2⟩ := by
            change (if ‖pureQuatL a‖ = 0 then _ else _) = _
            rw [ite_eq_right ha0, ha_norm]
          rw [hexp_val, hcos, hsin]
          ext
          · rfl
          · change (s / θ) * ((θ / s) * q.1.imI) = q.1.imI; field_simp [hs.ne', hθ_pos.ne']
          · change (s / θ) * ((θ / s) * q.1.imJ) = q.1.imJ; field_simp [hs.ne', hθ_pos.ne']
          · change (s / θ) * ((θ / s) * q.1.imK) = q.1.imK; field_simp [hs.ne', hθ_pos.ne']
        rw [← hq_eq, hJ.rep_expPureQuat]
        have ha_mem : hJ.rep (pureQuatL a) ∈ sSub := by
          rw [hJ.rep_pureQuatL]
          exact sSub.add_mem (sSub.add_mem (sSub.smul_mem _ (Submodule.subset_span (by simp)))
            (sSub.smul_mem _ (Submodule.subset_span (by simp))))
            (sSub.smul_mem _ (Submodule.subset_span (by simp)))
        simpa [hy] using hgm_skew _ (hs_sub_gm _ ha_mem) 1 y
    set ySph : Metric.sphere (0 : Ym) 1 := ⟨y, mem_sphere_zero_iff_norm.2 hy⟩
    let Φ : C(I × Sph3, projPlane) :=
      ⟨fun p => Ψ (straightHomotopy hJ hy0 hz_not (p.1, sp1Equiv.symm p.2)),
       hΨ_cont.comp ((continuous_straightHomotopy hJ hy0 hz_not).comp
         (continuous_fst.prodMk (sp1Equiv.symm.continuous.comp continuous_snd)))⟩
    refine case_c2_contradiction hHopf isCoveringMap_toProjPlane (uSph ySph) Φ (fun x => ?_)
      (Ψ ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩) (fun x => ?_)
    · -- At `t = 0`: `straightHomotopy (0, q) = hJ.rep q y`, and `q • (lineSet y) • q⁻¹ = lineSet (q y)`!
      set q : Metric.sphere (0 : ℍ[ℝ]) 1 := sp1Equiv.symm x
      have hH0 : (straightHomotopy hJ hy0 hz_not (0, q)).1 = hJ.rep q.1 y :=
        straightHomotopy_zero_of_norm hJ hy0 hz_not q (hrep_iso q)
      have hmem : (fun i => ((conjSph (uSph ySph) x : Sph2) : EuclideanSpace ℝ (Fin 3)) i) ∈
          lineSet hJ hSub (straightHomotopy hJ hy0 hz_not (0, q)).1 := by
        rw [hH0, mem_lineSet]
        obtain ⟨S, hS, hSy⟩ := (mem_lineSet hJ hSub y _).1 (huSph_mem ySph)
        refine ⟨S, hS, ?_⟩
        have hS_comm : ∀ a : ℍ[ℝ], S * hJ.rep a = hJ.rep a * S := fun a => by
          rw [hJ.rep_apply]
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
            sub_eq_zero.1 hS.2.1, sub_eq_zero.1 hS.2.2.1, sub_eq_zero.1 hS.2.2.2]
        have hpc : pureQuatL (fun i => ((conjSph (uSph ySph) x : Sph2) : EuclideanSpace ℝ (Fin 3)) i) =
            q.1 * pureQuatL (fun i => (uSph ySph : EuclideanSpace ℝ (Fin 3)) i) * star q.1 := by
          have hre : (q.1 * pureQuat (uSph ySph) * star q.1).re = 0 :=
            re_conj_pure_eq_zero q.1 (pureQuat (uSph ySph)) (pureQuat_re _)
          ext
          · exact hre.symm
          · rfl
          · rfl
          · rfl
        have hqi : star q.1 * q.1 = 1 := norm_sq_of_norm_one (mem_sphere_zero_iff_norm.1 q.2)
        rw [hpc, map_mul, map_mul]
        change S (hJ.rep q.1 y) = hJ.rep q.1 (hJ.rep (pureQuatL _) (hJ.rep (star q.1) (hJ.rep q.1 y)))
        rw [← mul_apply_eq_comp S (hJ.rep q.1), hS_comm q.1, mul_apply_eq_comp,
          hSy, ← mul_apply_eq_comp (hJ.rep (star q.1)) (hJ.rep q.1), ← map_mul, hqi,
          map_one, one_apply_eq_self]
      exact (hproj_eq_of_mem _ _ hmem).symm
    · -- At `t = 1`: `straightHomotopy (1, q) = z`!
      have hH1 : straightHomotopy hJ hy0 hz_not (1, sp1Equiv.symm x) = ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩ :=
        Subtype.ext (by
          change ((straightHomotopy hJ hy0 hz_not (1, sp1Equiv.symm x) : Metric.sphere (0 : Ym) 1) : Ym) = z
          rw [straightHomotopy_one, hz1, inv_one, one_smul])
      change Ψ (straightHomotopy hJ hy0 hz_not (1, sp1Equiv.symm x)) = _
      rw [hH1]
  · -- **Case `d = 2` (`c = 1`):** `lineSet_cross_mem` + `lineSet_finrank_ne_two`!
    refine lineSet_finrank_ne_two (lineSet hJ hSub y) (fun a ha b hb => ?_) hd2
    exact lineSet_cross_mem hJ hSub (fun S hS S' hS' => hhm_lie.2.2.2.2 S hS S' hS')
      (fun S hS c => by
        rw [hJ.rep_pureQuatL]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          sub_eq_zero.1 hS.2.1, sub_eq_zero.1 hS.2.2.1, sub_eq_zero.1 hS.2.2.2]) y ha hb
  · -- **Case `d = 3` (`c = 0`):** Open Mapping Theorem on `ev_y : hm ↠ V_y(Ym)` + `G_-`-transitivity
    -- gives `hm` acting `Λ''`-UIT on `S_{Ym}` commuting with `j₃`, contradicting **Theorem B4 Part B**!
    have htop_line : lineSet hJ hSub y = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_pi] using hd3)
    have : CompleteSpace hSub := hhm_lie.1.completeSpace_coe
    obtain ⟨fJ, hfJ, -⟩ := lt_exists_J hLTNeg
    let Vy : Submodule ℝ Ym := LinearMap.ker ((fJ y : Ym →L[ℝ] ℝ) : Ym →ₗ[ℝ] ℝ)
    have : CompleteSpace Vy := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
    let evyL : hSub →ₗ[ℝ] Vy :=
      { toFun := fun S =>
          ⟨S.1 y, exp_skew_state_zero (hgm_skew S.1 S.2.1) hy (hfJ y hy).1 (hfJ y hy).2⟩
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }
    have hevy_surj : Function.Surjective evyL := by
      intro v
      obtain ⟨T, hTgm, hTy, _⟩ := hgm_uit y (fJ y) hy (hfJ y hy).1 (hfJ y hy).2 v.1 v.2
      obtain ⟨a, ha⟩ := hs_coords (casimirProj j₁ j₂ j₃ T) (hPs_mem T hTgm)
      have ha_mem : a ∈ lineSet hJ hSub y := htop_line ▸ Submodule.mem_top
      obtain ⟨S₁, hS₁, hS₁y⟩ := (mem_lineSet hJ hSub y a).1 ha_mem
      set S₂ : Ym →L[ℝ] Ym := T - casimirProj j₁ j₂ j₃ T
      have hS₂ : S₂ ∈ hm := hPh_mem T hTgm
      refine ⟨⟨S₁ + S₂, hhm_lie.2.2.1 S₁ hS₁ S₂ hS₂⟩, Subtype.ext ?_⟩
      change S₁ y + (T y - casimirProj j₁ j₂ j₃ T y) = v.1
      rw [hS₁y, ← ha, hTy]; abel
    -- Open Mapping Theorem gives `c > 0` with `∀ v ∈ Vy, ∃ S ∈ hm, S y = v ∧ ‖S‖ ≤ c * ‖v‖`!
    obtain ⟨r, hr_pos, hr_sub⟩ := open_mapping_ball_of_bound (A := hSub) (B := Vy) evyL 1
      (fun S : hSub => by
        change ‖S.1 y‖ ≤ 1 * ‖S.1‖
        rw [one_mul]
        exact (S.1.le_opNorm y).trans (by rw [hy, mul_one]))
      hevy_surj
    set Λ'' : ℝ := max 1 (2 / r)
    have hΛ''1 : 1 ≤ Λ'' := le_max_left _ _
    have hhm_uit : IsUniformInfTransitive hm Λ'' := by
      -- First lift at `y`, then transport to any `u ∈ S_{Ym}` via `T ∈ expGroup gm` (which normalizes `hm`!)!
      have hlift_y : ∀ v : Ym, fJ y v = 0 → ∃ S ∈ hm, S y = v ∧ ‖S‖ ≤ Λ'' * ‖v‖ := by
        intro v hv
        by_cases hv0 : v = 0
        · exact ⟨0, hhm_lie.2.1, by simp [hv0], by simp [hv0]⟩
        have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
        set α : ℝ := r / (2 * ‖v‖)
        have hα_pos : 0 < α := by positivity
        have hαv_mem : α • v ∈ Vy := by
          change fJ y (α • v) = 0; rw [map_smul, hv, smul_zero]
        have hball : ‖(⟨α • v, hαv_mem⟩ : Vy)‖ < r := by
          change ‖α • v‖ < r
          rw [norm_smul, Real.norm_of_nonneg hα_pos.le,
            show α * ‖v‖ = r / 2 by dsimp [α]; field_simp [hvp.ne']]
          linarith
        obtain ⟨S', hS'n, hS'eq⟩ := hr_sub ⟨α • v, hαv_mem⟩ hball
        refine ⟨α⁻¹ • S'.1, hhm_lie.2.2.2.1 α⁻¹ S'.1 S'.2, ?_, ?_⟩
        · have h1 := congrArg Subtype.val hS'eq
          change S'.1 y = α • v at h1
          change α⁻¹ • S'.1 y = v
          rw [h1, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
        · change ‖S'.1‖ < 1 at hS'n
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα_pos.le)]
          have hinv : α⁻¹ = (2 / r) * ‖v‖ := by dsimp [α]; field_simp [hr_pos.ne', hvp.ne']
          rw [hinv]
          calc (2 / r) * ‖v‖ * ‖S'.1‖ ≤ (2 / r) * ‖v‖ * 1 := by gcongr
            _ = (2 / r) * ‖v‖ := mul_one _
            _ ≤ Λ'' * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)
      -- Clean symmetric induction for `expGroup gm` normalizing `hm`:
      have hnorm_hm_symm : ∀ T ∈ expGroup gm hgm_skew,
          (∀ S ∈ hm, (T : Ym →L[ℝ] Ym) * S * (T.symm : Ym →L[ℝ] Ym) ∈ hm) ∧
          (∀ S ∈ hm, (T.symm : Ym →L[ℝ] Ym) * S * (T : Ym →L[ℝ] Ym) ∈ hm) := by
        intro T hT
        induction hT using Subgroup.closure_induction with
        | mem T hT =>
          rcases hT with ⟨A, hA, rfl⟩
          refine ⟨fun S hS => hexp_conj_hm A hA S hS, fun S hS => ?_⟩
          have h1 := hexp_conj_hm (-A) (by simpa using hgm_lie.2.2.2.1 (-1 : ℝ) A hA) S hS
          rwa [neg_neg] at h1
        | one =>
          refine ⟨fun S hS => ?_, fun S hS => ?_⟩
          · convert hS using 1; ext w; rfl
          · convert hS using 1; ext w; rfl
        | mul T₁ T₂ _ _ ih₁ ih₂ =>
          have hsymm : ∀ w : Ym, (T₁ * T₂).symm w = T₂.symm (T₁.symm w) := fun w =>
            (T₁ * T₂).injective (by
              rw [(T₁ * T₂).apply_symm_apply]
              change w = T₁ (T₂ (T₂.symm (T₁.symm w)))
              rw [T₂.apply_symm_apply, T₁.apply_symm_apply])
          refine ⟨fun S hS => ?_, fun S hS => ?_⟩
          · have heq : ((T₁ * T₂ : Ym ≃ₗᵢ[ℝ] Ym) : Ym →L[ℝ] Ym) * S * ((T₁ * T₂).symm : Ym →L[ℝ] Ym) =
                (T₁ : Ym →L[ℝ] Ym) * ((T₂ : Ym →L[ℝ] Ym) * S * (T₂.symm : Ym →L[ℝ] Ym)) *
                  (T₁.symm : Ym →L[ℝ] Ym) := by
              ext w
              change T₁ (T₂ (S ((T₁ * T₂).symm w))) = T₁ (T₂ (S (T₂.symm (T₁.symm w))))
              rw [hsymm]
            rw [heq]; exact ih₁.1 _ (ih₂.1 S hS)
          · have heq : (((T₁ * T₂).symm : Ym ≃ₗᵢ[ℝ] Ym) : Ym →L[ℝ] Ym) * S * ((T₁ * T₂ : Ym ≃ₗᵢ[ℝ] Ym) : Ym →L[ℝ] Ym) =
                (T₂.symm : Ym →L[ℝ] Ym) * ((T₁.symm : Ym →L[ℝ] Ym) * S * (T₁ : Ym →L[ℝ] Ym)) *
                  (T₂ : Ym →L[ℝ] Ym) := by
              ext w
              change (T₁ * T₂).symm (S (T₁ (T₂ w))) = T₂.symm (T₁.symm (S (T₁ (T₂ w))))
              rw [hsymm]
            rw [heq]; exact ih₂.2 _ (ih₁.2 S hS)
        | inv T _ ih => exact ⟨ih.2, ih.1⟩
      intro u f hu hf hfu v hfv
      obtain ⟨T, hTmem, hTy⟩ := htrans_gm y u hy hu
      -- Since `Ym` is uniformly smooth, `f ∘ T` is the unique norming functional at `y`, so `f ∘ T = fJ y`!
      have huniq_f : f.comp T.toLinearIsometry.toContinuousLinearMap = fJ y := by
        have hf1 : ‖f.comp T.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
            rw [one_mul]
            exact (f.le_opNorm (T w)).trans (by
              rw [T.norm_map]
              calc ‖f‖ * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg w)
                _ = ‖w‖ := one_mul _)
        have hfy : (f.comp T.toLinearIsometry.toContinuousLinearMap) y = 1 := by
          change f (T y) = 1; rw [hTy]; exact hfu
        exact smooth_norming_of_lt hLTNeg y hy _ (fJ y) ⟨hf1, hfy⟩ (hfJ y hy)
      have hfJ_Tv : fJ y (T.symm v) = 0 := by
        rw [← huniq_f]; change f (T (T.symm v)) = 0; rw [T.apply_symm_apply]; exact hfv
      obtain ⟨S, hShm, hSy, hSn⟩ := hlift_y (T.symm v) hfJ_Tv
      refine ⟨(T : Ym →L[ℝ] Ym) * S * (T.symm : Ym →L[ℝ] Ym), (hnorm_hm_symm T hTmem).1 S hShm, ?_, ?_⟩
      · change T (S (T.symm u)) = v
        rw [← hTy, T.symm_apply_apply, hSy, T.apply_symm_apply]
      · refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun w => ?_).trans
          (hSn.trans (by rw [T.symm.norm_map]))
        change ‖T (S (T.symm w))‖ ≤ ‖S‖ * ‖w‖
        rw [T.norm_map]; exact (S.le_opNorm _).trans (by rw [T.symm.norm_map])
    exact hNonEucNeg (isIsometricToHilbert_of_complex_structure hInfNeg hΛm hLTNeg
      (hgm_skew j₃ hj₃_mem) hq3 hhm_lie (fun S hS => hgm_skew S hS.1) (fun S hS => hS.2.2.2)
      hΛ''1 hhm_uit hL6 hUC hLTAnalytic hLumer hSinclair hBCH hAuerbach hSpecProj hDixmier
      hLorch hPeterWeyl hJohn hArveson)

set_option maxHeartbeats 1600000 in
/-- **Theorem B6 (Real Case, Parameterized by `BoundedBelowDimStatement` and fourteen classical propositions).**
Every infinite-dimensional real `Λ`-Lipschitz-transitive Banach space (`1 ≤ Λ`) is isometric
to a real Hilbert space. -/
theorem real_lt_isIsometricToHilbert_of_lemma6
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hInf : ¬ Module.Finite ℝ X)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive X Λ)
    (hL6 : BoundedBelowDimStatement.{u})
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hSinclair : SinclairSpectralRadius.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hArveson : ArvesonSpectralSubspaceAdditivity.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hDixmier : DixmierAbelianUnitarization.{u})
    (hLorch : LorchReflexiveMeanErgodic.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (hJohn : JohnEllipsoidContact)
    (hPeterWeyl : PeterWeylSU2CasimirDensity.{u})
    (hHopf : HopfFibrationNotNullHomotopic)
    (hIdS3 : IdS3NotNullHomotopic) :
    IsIsometricToHilbert ℝ X := by
  by_contra hNonEuc
  -- Step 1 (Theorem B5): Reduce to `Y = Y_+ ⊕ Y_-` with quaternionic units `j₁, j₂, j₃` on `Y_-`!
  obtain ⟨Y, _, _, _, Λstar, hΛstar, hLTY, hInfY, hNonEucY, g, hg2, hg_ne_id, hg_ne_neg,
    hInfNeg, hNonEucNeg, ⟨Λm, hΛm, hLTNeg⟩, J₁, J₂, J₃, hJ₁, hJ₂, hJ₃,
    hq1, hq2, hq3, hq12, hq23, hq31⟩ :=
    exists_quaternionic_involution_of_nonEuclidean hInf hΛ hLT hNonEuc hL6 hUC hLTAnalytic
      hLumer hSinclair hBCH hAuerbach hSpecProj hDixmier hLorch hPeterWeyl hJohn hArveson
  set Ym := invNegSubspace g
  have : CompleteSpace Ym := (isClosed_invNegSubspace g).completeSpace_coe
  have : UniformConvexSpace Y := uniformConvexSpace_of_lt hΛstar hLTY hUC
  have : UniformConvexSpace Ym := uniformConvexSpace_of_lt hΛm hLTNeg hUC
  have : Nontrivial Ym := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have : Subsingleton Ym := hsub
    exact hInfNeg Module.Finite.of_finite
  set j₁ : Ym →L[ℝ] Ym := (2 : ℝ) • invRestrictNeg g hg2 J₁
  set j₂ : Ym →L[ℝ] Ym := (2 : ℝ) • invRestrictNeg g hg2 J₂
  set j₃ : Ym →L[ℝ] Ym := (2 : ℝ) • invRestrictNeg g hg2 J₃
  have hJ : IsQuatUnits j₁ j₂ j₃ := ⟨hq1, hq2, hq3, hq12⟩
  -- `g_- := invRestrictNeg g hg2 '' invEvenZ g` is norm-closed (by A4.1(4) applied to `-g`!)
  -- and acts `Λstar`-UIT on `S_{Ym}`!
  let gNeg : Y ≃ₗᵢ[ℝ] Y :=
    { toLinearMap := -(g : Y →ₗ[ℝ] Y), invFun := fun y => -(g y),
      left_inv := fun y => by simp [hg2], right_inv := fun y => by simp [hg2],
      norm_map' := fun y => by change ‖-g y‖ = ‖y‖; rw [norm_neg, g.norm_map] }
  have hgNeg2 : ∀ y, gNeg (gNeg y) = y := fun y => by change -g (-g y) = y; simp [hg2]
  have hgNeg_ne_id : gNeg ≠ 1 := by
    intro h; apply hg_ne_neg; ext y
    have h1 := DFunLike.congr_fun h y
    change -g y = y at h1
    change g y = -y
    rw [← neg_neg (g y), h1]
  have hgNeg_ne_neg : (gNeg : Y →L[ℝ] Y) ≠ -1 := by
    intro h; apply hg_ne_id; ext y
    have h1 := DFunLike.congr_fun h y; change -g y = -y at h1; exact neg_inj.1 h1
  have hdimY : 1 < Module.rank ℝ Y := by
    by_contra hle; push Not at hle; exact hInfY (finite_of_rank_le_one hle)
  have hclosed_neg : IsClosed (invRestrictNeg g hg2 '' invEvenZ g) := by
    have hcl := involution_restrict_closed_range_pos hdimY hΛstar hLTY hNonEucY gNeg hgNeg2
      hgNeg_ne_id hgNeg_ne_neg hUC hLTAnalytic hLumer hSinclair hBCH hAuerbach hSpecProj hL6
    -- Identify `invPosSubspace gNeg = invNegSubspace g`, `invEvenZ gNeg = invEvenZ g`, `invRestrictPos gNeg = invRestrictNeg g`!
    have hsub_eq : invPosSubspace gNeg = Ym := by
      ext y; change -g y - y = 0 ↔ g y + y = 0
      constructor <;> intro h
      · exact neg_eq_zero.1 (by rw [neg_add, ← sub_eq_add_neg]; exact h)
      · rw [sub_eq_add_neg, ← neg_add, h, neg_zero]
    have heven_eq : invEvenZ gNeg = invEvenZ g := by
      ext S; simp only [invEvenZ, Set.mem_ofPred_eq]
      refine and_congr_right fun _ => ?_
      constructor <;> intro h <;> ext y
      · have h1 := DFunLike.congr_fun h y; change -g (S y) = S (-g y) at h1
        rw [map_neg] at h1; exact neg_inj.1 h1
      · have h1 := DFunLike.congr_fun h y; change g (S y) = S (g y) at h1
        change -g (S y) = S (-g y); rw [map_neg, h1]
    let eS : invPosSubspace gNeg ≃ₗᵢ[ℝ] Ym :=
      { toFun := fun v => ⟨v.1, hsub_eq ▸ v.2⟩, invFun := fun v => ⟨v.1, hsub_eq.symm ▸ v.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, norm_map' := fun _ => rfl }
    let conjE : (invPosSubspace gNeg →L[ℝ] invPosSubspace gNeg) ≃ₜ (Ym →L[ℝ] Ym) :=
      conjHomeoOfIso eS
    have himg : invRestrictNeg g hg2 '' invEvenZ g =
        conjE '' (invRestrictPos gNeg hgNeg2 '' invEvenZ gNeg) := by
      ext T; constructor
      · rintro ⟨S, hS, rfl⟩
        refine ⟨invRestrictPos gNeg hgNeg2 S, ⟨S, heven_eq.symm ▸ hS, rfl⟩, ?_⟩
        apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
        change (1 / 2 : ℝ) • (S v.1 + (-g (S v.1))) = (1 / 2 : ℝ) • (S v.1 - g (S v.1))
        rw [sub_eq_add_neg]
      · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
        refine ⟨S, heven_eq ▸ hS, ?_⟩
        apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
        change (1 / 2 : ℝ) • (S v.1 - g (S v.1)) = (1 / 2 : ℝ) • (S v.1 + (-g (S v.1)))
        rw [sub_eq_add_neg]
    rw [himg]; exact conjE.isClosedMap _ hcl
  set gm : Set (Ym →L[ℝ] Ym) := invRestrictNeg g hg2 '' invEvenZ g
  have hgm_skew : ∀ S ∈ gm, IsExpSkewHermitian S := by
    rintro _ ⟨S, hS, rfl⟩
    exact isExpSkewHermitian_of_isometry_intertwine Ym.subtypeₗᵢ hS.1 fun w =>
      invRestrictNeg_apply_of_comm hg2 hS.2 w
  have hgm_lie : IsNormClosedLieSubalgebra gm := by
    have hE := isNormClosedLieSubalgebra_invEvenZ g hLumer
    refine ⟨hclosed_neg, ⟨0, hE.2.1, by ext v; simp [invRestrictNeg]⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      exact ⟨A + B, hE.2.2.1 A hA B hB, by ext v; simp [invRestrictNeg]⟩
    · rintro c _ ⟨A, hA, rfl⟩
      exact ⟨c • A, hE.2.2.2.1 c A hA, by ext v; simp [invRestrictNeg]⟩
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      refine ⟨opBracket A B, hE.2.2.2.2 A hA B hB, ?_⟩
      ext v
      change (invRestrictNeg g hg2 (opBracket A B) v).1 =
        (invRestrictNeg g hg2 A (invRestrictNeg g hg2 B v)).1 -
        (invRestrictNeg g hg2 B (invRestrictNeg g hg2 A v)).1
      rw [invRestrictNeg_apply_of_comm hg2 (hE.2.2.2.2 A hA B hB).2,
        invRestrictNeg_apply_of_comm hg2 hA.2, invRestrictNeg_apply_of_comm hg2 hB.2,
        invRestrictNeg_apply_of_comm hg2 hB.2, invRestrictNeg_apply_of_comm hg2 hA.2]; rfl
  -- `gm` acts `Λstar`-UIT on `S_{Ym}` by `g`-even averaging on `ZSet Y`!
  have hgm_uit : IsUniformInfTransitive gm Λstar := by
    have hZ_uit := isUniformInfTransitive_ZSet_of_lt hLTY hLumer
    have hZ_lie := isNormClosedLieSubalgebra_ZSet (E := Y) hLumer
    intro u f hu hf hfu v hfv
    let projNegYm : Y →L[ℝ] Ym := (invProjNeg g).codRestrict Ym fun w =>
      (mem_invNegSubspace_iff g _).2 (by
        change g ((1 / 2 : ℝ) • (w - g w)) = -((1 / 2 : ℝ) • (w - g w))
        rw [map_smul, map_sub, hg2, ← smul_neg, neg_sub])
    let fU : StrongDual ℝ Y := f.comp projNegYm
    have hfU1 : ‖fU‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      rw [one_mul]; calc ‖fU w‖ ≤ ‖f‖ * ‖invProjNeg g w‖ := f.le_opNorm _
        _ ≤ 1 * (‖invProjNeg g‖ * ‖w‖) :=
            mul_le_mul hf ((invProjNeg g).le_opNorm w) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * ‖w‖) := by gcongr; exact norm_invProjNeg_le g
        _ = ‖w‖ := by ring
    have hpu : invProjNeg g u.1 = u.1 := by
      change (1 / 2 : ℝ) • (u.1 - g u.1) = u.1
      rw [(mem_invNegSubspace_iff g _).1 u.2, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
    have hpv : invProjNeg g v.1 = v.1 := by
      change (1 / 2 : ℝ) • (v.1 - g v.1) = v.1
      rw [(mem_invNegSubspace_iff g _).1 v.2, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
    have hfUu : fU u.1 = 1 := by
      have hpu' : projNegYm u.1 = u := Subtype.ext hpu
      change f (projNegYm u.1) = 1; rw [hpu']; exact hfu
    have hfUv : fU v.1 = 0 := by
      have hpv' : projNegYm v.1 = v := Subtype.ext hpv
      change f (projNegYm v.1) = 0; rw [hpv']; exact hfv
    obtain ⟨S, hSZ, hSu, hSn⟩ := hZ_uit u.1 fU hu hfU1 hfUu v.1 hfUv
    let gS : Y →L[ℝ] Y := (g : Y →L[ℝ] Y) * S * (g : Y →L[ℝ] Y)
    have hgS_skew : IsExpSkewHermitian gS := by
      have hsymm : ∀ w : Y, g.symm w = g w := fun w =>
        g.injective (by rw [g.apply_symm_apply, hg2])
      have h1 := isExpSkewHermitian_conj g hSZ
      convert h1 using 1
      ext w; change g (S (g w)) = g (S (g.symm w)); rw [hsymm]
    let S_even : Y →L[ℝ] Y := (1 / 2 : ℝ) • (S + gS)
    have hSe_skew : IsExpSkewHermitian S_even :=
      hZ_lie.2.2.2.1 (1 / 2) _ (hZ_lie.2.2.1 _ hSZ _ hgS_skew)
    have hSe_g : (g : Y →L[ℝ] Y) * S_even = S_even * (g : Y →L[ℝ] Y) := by
      ext w
      change g ((1 / 2 : ℝ) • (S w + g (S (g w)))) = (1 / 2 : ℝ) • (S (g w) + g (S (g (g w))))
      rw [map_smul, map_add, hg2, hg2, add_comm]
    refine ⟨invRestrictNeg g hg2 S_even, ⟨S_even, ⟨hSe_skew, hSe_g⟩, rfl⟩, ?_, ?_⟩
    · apply Subtype.ext; rw [invRestrictNeg_apply_of_comm hg2 hSe_g]
      change (1 / 2 : ℝ) • (S u.1 + g (S (g u.1))) = v.1
      rw [(mem_invNegSubspace_iff g _).1 u.2, map_neg, hSu, map_neg,
        (mem_invNegSubspace_iff g _).1 v.2, neg_neg, ← two_smul ℝ, smul_smul]; norm_num
    · have hgS_n : ‖gS‖ ≤ ‖S‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun w => by
        change ‖g (S (g w))‖ ≤ ‖S‖ * ‖w‖
        rw [g.norm_map]; exact (S.le_opNorm _).trans (by rw [g.norm_map])
      have hSe_n : ‖S_even‖ ≤ ‖S‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun w => by
        change ‖(1 / 2 : ℝ) • (S w + gS w)‖ ≤ ‖S‖ * ‖w‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        have h1 : ‖S w + gS w‖ ≤ ‖S w‖ + ‖gS w‖ := norm_add_le _ _
        have h2 : ‖S w‖ ≤ ‖S‖ * ‖w‖ := S.le_opNorm w
        have h3 : ‖gS w‖ ≤ ‖S‖ * ‖w‖ :=
          (gS.le_opNorm w).trans (mul_le_mul_of_nonneg_right hgS_n (norm_nonneg w))
        linarith
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S_even) fun w => ?_).trans
        (hSe_n.trans hSn)
      change ‖(invRestrictNeg g hg2 S_even w).1‖ ≤ ‖S_even‖ * ‖w.1‖
      rw [invRestrictNeg_apply_of_comm hg2 hSe_g]; exact S_even.le_opNorm w.1
  -- Step 2: Direct-sum splitting `gm = s ⊕ hm` via `casimirProj` + `quatAvg`!
  have hj₁_mem : j₁ ∈ gm := ⟨(2 : ℝ) • J₁, (isNormClosedLieSubalgebra_invEvenZ g hLumer).2.2.2.1 2 J₁ hJ₁.1, by ext v; simp [j₁, invRestrictNeg]⟩
  have hj₂_mem : j₂ ∈ gm := ⟨(2 : ℝ) • J₂, (isNormClosedLieSubalgebra_invEvenZ g hLumer).2.2.2.1 2 J₂ hJ₂.1, by ext v; simp [j₂, invRestrictNeg]⟩
  have hj₃_mem : j₃ ∈ gm := ⟨(2 : ℝ) • J₃, (isNormClosedLieSubalgebra_invEvenZ g hLumer).2.2.2.1 2 J₃ hJ₃.1, by ext v; simp [j₃, invRestrictNeg]⟩
  -- Show `s := span ℝ {j₁, j₂, j₃}` is an ideal of `gm`!
  -- Because `J₁, J₂, J₃ ∈ invIdealNeg g` and `invIdealNeg g` has `dim = 3` (A4.1(3)) and is an ideal of `invEvenZ g`!
  have hs_ideal : ∀ T ∈ gm, ∀ a ∈ ({j₁, j₂, j₃} : Set (Ym →L[ℝ] Ym)),
      opBracket T a ∈ Submodule.span ℝ ({j₁, j₂, j₃} : Set (Ym →L[ℝ] Ym)) := by
    obtain ⟨hIfin, hIdim⟩ := involution_ideal_dim_neg hdimY hΛstar hLTY hNonEucY g hg2
      hg_ne_id hg_ne_neg hUC hLTAnalytic hLumer hSinclair hBCH hAuerbach hSpecProj hL6
    let hI_lie : IsNormClosedLieSubalgebra (invIdealNeg g) :=
      isNormClosedLieSubalgebra_invIdealNeg g hLumer
    have : Module.Finite ℝ (lieSubmodule (invIdealNeg g) hI_lie) := hIfin
    have hJ_li : LinearIndependent ℝ ![J₁, J₂, J₃] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h1 : c 0 • j₁ + c 1 • j₂ + c 2 • j₃ = 0 := by
        ext v
        have hv : (c 0 • J₁ + c 1 • J₂ + c 2 • J₃) v.1 = 0 := by
          have := DFunLike.congr_fun hc v.1
          simpa [Fin.sum_univ_three] using this
        change c 0 • ((2 : ℝ) • (invRestrictNeg g hg2 J₁ v).1) +
          c 1 • ((2 : ℝ) • (invRestrictNeg g hg2 J₂ v).1) +
          c 2 • ((2 : ℝ) • (invRestrictNeg g hg2 J₃ v).1) = 0
        rw [invRestrictNeg_apply_of_comm hg2 hJ₁.1.2, invRestrictNeg_apply_of_comm hg2 hJ₂.1.2,
          invRestrictNeg_apply_of_comm hg2 hJ₃.1.2]
        have h2 : (2 : ℝ) • (c 0 • J₁ v.1 + c 1 • J₂ v.1 + c 2 • J₃ v.1) = 0 := by
          rw [show c 0 • J₁ v.1 + c 1 • J₂ v.1 + c 2 • J₃ v.1 = (c 0 • J₁ + c 1 • J₂ + c 2 • J₃) v.1 by simp,
            hv, smul_zero]
        rw [smul_add, smul_add, smul_comm (2 : ℝ) (c 0), smul_comm (2 : ℝ) (c 1),
          smul_comm (2 : ℝ) (c 2)] at h2; exact h2
      obtain ⟨u, hu⟩ := exists_ne (0 : Ym)
      have hc0 := hJ.pure_apply_eq_zero hu (a := c) (by
        rw [hJ.rep_pureQuatL]; exact DFunLike.congr_fun h1 u)
      intro i; exact congrFun hc0 i
    let eI : Fin 3 → lieSubmodule (invIdealNeg g) hI_lie := ![⟨J₁, hJ₁⟩, ⟨J₂, hJ₂⟩, ⟨J₃, hJ₃⟩]
    have heI_li : LinearIndependent ℝ eI := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      exact Fintype.linearIndependent_iff.1 hJ_li c (by
        have h := congrArg Subtype.val hc; simpa [eI, Fin.sum_univ_three] using h)
    have hfin3 : Module.finrank ℝ (lieSubmodule (invIdealNeg g) hI_lie) = 3 := by
      have h3le : 3 ≤ Module.finrank ℝ (lieSubmodule (invIdealNeg g) hI_lie) := by
        simpa using heI_li.fintype_card_le_finrank
      rcases hIdim with h0 | ⟨h1, _⟩ | ⟨h3, _⟩ <;> omega
    have hspan_I : ∀ K ∈ invIdealNeg g, ∃ c : Fin 3 → ℝ, K = c 0 • J₁ + c 1 • J₂ + c 2 • J₃ := by
      intro K hK
      have htop : Submodule.span ℝ (Set.range eI) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card heI_li, Fintype.card_fin, hfin3])
      have hmem : (⟨K, hK⟩ : lieSubmodule (invIdealNeg g) hI_lie) ∈ Submodule.span ℝ (Set.range eI) :=
        htop ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, by have := congrArg Subtype.val hc; simpa [eI, Fin.sum_univ_three] using this.symm⟩
    have hbr_mem_I : ∀ (S : Y →L[ℝ] Y) (hS : S ∈ invEvenZ g) (K : Y →L[ℝ] Y) (hK : K ∈ invIdealNeg g),
        opBracket S K ∈ invIdealNeg g := fun S hS K hK => by
      refine ⟨(isNormClosedLieSubalgebra_invEvenZ g hLumer).2.2.2.2 S hS K hK.1, fun y hy => ?_⟩
      have hSy : S y ∈ invPosSubspace g := by
        rw [mem_invPosSubspace_iff]
        have h1 := DFunLike.congr_fun hS.2 y; change g (S y) = S (g y) at h1
        rwa [(mem_invPosSubspace_iff g _).1 hy] at h1
      change S (K y) - K (S y) = 0
      rw [hK.2 y hy, map_zero, hK.2 (S y) hSy, sub_self]
    rintro _ ⟨S, hS, rfl⟩ a ha
    have hstep : ∀ (K : Y →L[ℝ] Y) (hK : K ∈ invIdealNeg g),
        opBracket (invRestrictNeg g hg2 S) ((2 : ℝ) • invRestrictNeg g hg2 K) ∈
          Submodule.span ℝ ({j₁, j₂, j₃} : Set (Ym →L[ℝ] Ym)) := by
      intro K hK
      obtain ⟨c, hc⟩ := hspan_I (opBracket S K) (hbr_mem_I S hS K hK)
      have heq : opBracket (invRestrictNeg g hg2 S) ((2 : ℝ) • invRestrictNeg g hg2 K) =
          c 0 • j₁ + c 1 • j₂ + c 2 • j₃ := by
        ext v
        change (invRestrictNeg g hg2 S ((2 : ℝ) • invRestrictNeg g hg2 K v)).1 -
          ((2 : ℝ) • invRestrictNeg g hg2 K (invRestrictNeg g hg2 S v)).1 = _
        rw [map_smul, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
          invRestrictNeg_apply_of_comm hg2 hS.2, invRestrictNeg_apply_of_comm hg2 hK.1.2,
          invRestrictNeg_apply_of_comm hg2 hK.1.2, invRestrictNeg_apply_of_comm hg2 hS.2, ← smul_sub]
        have h1 := DFunLike.congr_fun hc v.1
        change S (K v.1) - K (S v.1) = c 0 • J₁ v.1 + c 1 • J₂ v.1 + c 2 • J₃ v.1 at h1
        rw [h1]
        change (2 : ℝ) • (c 0 • J₁ v.1 + c 1 • J₂ v.1 + c 2 • J₃ v.1) =
          c 0 • ((2 : ℝ) • (invRestrictNeg g hg2 J₁ v).1) +
          c 1 • ((2 : ℝ) • (invRestrictNeg g hg2 J₂ v).1) +
          c 2 • ((2 : ℝ) • (invRestrictNeg g hg2 J₃ v).1)
        rw [invRestrictNeg_apply_of_comm hg2 hJ₁.1.2, invRestrictNeg_apply_of_comm hg2 hJ₂.1.2,
          invRestrictNeg_apply_of_comm hg2 hJ₃.1.2, smul_add, smul_add,
          smul_comm (2 : ℝ) (c 0), smul_comm (2 : ℝ) (c 1), smul_comm (2 : ℝ) (c 2)]
      rw [heq]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact hstep J₁ hJ₁
    · exact hstep J₂ hJ₂
    · exact hstep J₃ hJ₃
  exact quaternionic_ideal_contradiction hInfNeg hNonEucNeg hΛm hLTNeg hJ hq23 hq31
    hΛstar hgm_skew hgm_lie hgm_uit hj₁_mem hj₂_mem hj₃_mem hs_ideal
    hL6 hUC hLTAnalytic hLumer hSinclair hBCH hArveson hSpecProj hDixmier hLorch
    hAuerbach hJohn hPeterWeyl hHopf hIdS3

/-- Helper: upgrading a real Hilbert inner product on a `𝕜`-normed space (`[RCLike 𝕜]`) to a
`𝕜`-inner product inducing the exact same norm (`IsIsometricToHilbert ℝ X → IsIsometricToHilbert 𝕜 X`). -/
theorem isIsometricToHilbert_over_of_real
    {𝕜 : Type} [RCLike 𝕜]
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
    [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    (hReal : IsIsometricToHilbert ℝ X) :
    IsIsometricToHilbert 𝕜 X := by
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := hReal
  let b : X → X → ℝ := fun x y => ⟪e x, e y⟫_ℝ
  have hb_self : ∀ x : X, b x x = ‖x‖ ^ 2 := fun x => by
    dsimp [b]; rw [real_inner_self_eq_norm_sq, e.norm_map]
  have hb_symm : ∀ x y : X, b x y = b y x := fun x y => real_inner_comm _ _
  have hb_add_left : ∀ x y z : X, b (x + y) z = b x z + b y z := fun x y z => by
    dsimp [b]; rw [map_add, inner_add_left]
  have hb_smul_left : ∀ (r : ℝ) (x y : X), b (r • x) y = r * b x y := fun r x y => by
    dsimp [b]; rw [map_smul, inner_smul_left, RCLike.conj_to_real]
  have hb_pol : ∀ x y : X, b x y = (‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2) / 2 := fun x y => by
    have h := hb_self (x + y)
    rw [hb_add_left, hb_symm x (x + y), hb_symm y (x + y), hb_add_left, hb_add_left, hb_self,
      hb_self, hb_symm y x] at h
    linarith
  have hb_I_iso : ∀ x y : X, b ((RCLike.I : 𝕜) • x) ((RCLike.I : 𝕜) • y) =
      ‖(RCLike.I : 𝕜)‖ ^ 2 * b x y := fun x y => by
    rw [hb_pol, hb_pol, ← smul_add, norm_smul, norm_smul, norm_smul]; ring
  have hb_I_skew : ∀ x y : X, b ((RCLike.I : 𝕜) • x) y = -b x ((RCLike.I : 𝕜) • y) := fun x y => by
    rcases RCLike.I_mul_I (K := 𝕜) with hI | hI2
    · simp [hI, b]
    · have hIn : ‖(RCLike.I : 𝕜)‖ = 1 := by
        have h1 := congrArg norm hI2; rw [norm_mul, norm_neg, norm_one] at h1
        nlinarith [norm_nonneg (RCLike.I : 𝕜)]
      have h1 := hb_I_iso ((RCLike.I : 𝕜) • x) y
      rw [hIn, one_pow, one_mul, smul_smul, hI2, neg_one_smul,
        show b (-x) ((RCLike.I : 𝕜) • y) = -b x ((RCLike.I : 𝕜) • y) by
          rw [← neg_one_smul ℝ, hb_smul_left]; ring] at h1
      linarith
  let instIP : InnerProductSpace 𝕜 X :=
    { toNormedSpace := inferInstance
      inner := fun x y => RCLike.ofReal (b x y) - (RCLike.I : 𝕜) * RCLike.ofReal (b x ((RCLike.I : 𝕜) • y))
      norm_sq_eq_re_inner := fun x => by
        have hx0 : b x ((RCLike.I : 𝕜) • x) = 0 := by
          have := hb_I_skew x x; rw [hb_symm] at this; linarith
        simp [hx0, hb_self]
      conj_inner_symm := fun x y => by
        simp only [map_sub, map_mul, RCLike.conj_ofReal, RCLike.conj_I, neg_mul, sub_neg_eq_add,
          hb_symm y x]
        rw [hb_symm y ((RCLike.I : 𝕜) • x), hb_I_skew x y, RCLike.ofReal_neg, mul_neg, sub_eq_add_neg]
      add_left := fun x y z => by
        simp only [hb_add_left, RCLike.ofReal_add, mul_add]; ring
      smul_left := fun x y c => by
        have hc : c = (RCLike.re c : 𝕜) + (RCLike.im c : 𝕜) * (RCLike.I : 𝕜) := (RCLike.re_add_im c).symm
        have hconj : starRingEnd 𝕜 c = (RCLike.re c : 𝕜) - (RCLike.im c : 𝕜) * (RCLike.I : 𝕜) := by
          conv_lhs => rw [hc]
          rw [map_add, map_mul, RCLike.conj_ofReal, RCLike.conj_ofReal, RCLike.conj_I]
          ring
        have hcx : c • x = RCLike.re c • x + RCLike.im c • ((RCLike.I : 𝕜) • x) := by
          conv_lhs => rw [hc]
          rw [add_smul, mul_smul]
          exact congrArg₂ (· + ·) (algebraMap_smul 𝕜 (RCLike.re c) x)
            (algebraMap_smul 𝕜 (RCLike.im c) ((RCLike.I : 𝕜) • x))
        rw [hcx, hb_add_left, hb_add_left, hb_smul_left, hb_smul_left, hb_smul_left, hb_smul_left,
          hb_I_skew x y, hb_I_iso x y, hconj]
        rcases RCLike.I_mul_I (K := 𝕜) with hI | hI2
        · have hb0 : b x 0 = 0 := by rw [hb_symm]; dsimp [b]; simp
          simp [hI, RCLike.ofReal_mul, hb0]
        · have hIn : ‖(RCLike.I : 𝕜)‖ = 1 := by
            have h1 := congrArg norm hI2; rw [norm_mul, norm_neg, norm_one] at h1
            nlinarith [norm_nonneg (RCLike.I : 𝕜)]
          rw [hIn, one_pow, one_mul]
          simp only [RCLike.ofReal_add, RCLike.ofReal_mul, RCLike.ofReal_neg]
          linear_combination -(RCLike.ofReal (RCLike.im c) * RCLike.ofReal (b x ((RCLike.I : 𝕜) • y))) * hI2 }
  exact ⟨X, inferInstance, instIP, inferInstance, ⟨LinearIsometryEquiv.refl 𝕜 X⟩⟩

/-- **Theorem 3 (Isometric Rigidity of Infinite-Dimensional `Λ`-LT Banach Spaces over `ℝ` and `ℂ`,
parameterized by `BoundedBelowDimStatement` and 14 classical propositions).**
Supplying `Problem15.p15_boundedBelowDim_w2b` and the 14 pure-kernel discharged
literature theorems yields `Problem15.p15_theorem3` (`Challenge.lean`) with zero external hypotheses. -/
theorem p15_theorem3_of_lemma6
    {𝕜 : Type} [RCLike 𝕜]
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
    [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    (hInf : ¬ Module.Finite 𝕜 X)
    {Λ : ℝ} (_hΛ : 0 < Λ) (hLT : IsLipschitzTransitiveOver 𝕜 X Λ)
    (hL6 : BoundedBelowDimStatement.{u})
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hSinclair : SinclairSpectralRadius.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hArveson : ArvesonSpectralSubspaceAdditivity.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hDixmier : DixmierAbelianUnitarization.{u})
    (hLorch : LorchReflexiveMeanErgodic.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (hJohn : JohnEllipsoidContact)
    (hPeterWeyl : PeterWeylSU2CasimirDensity.{u})
    (hHopf : HopfFibrationNotNullHomotopic)
    (hIdS3 : IdS3NotNullHomotopic) :
    IsIsometricToHilbert 𝕜 X := by
  have hInfR : ¬ Module.Finite ℝ X := fun hFinR => by
    have := hFinR
    apply hInf
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℝ) (M := X)
    refine Module.Finite.of_fg_top ⟨s, eq_top_iff.2 fun x _ => ?_⟩
    have hsub : Submodule.span ℝ (s : Set X) ≤ (Submodule.span 𝕜 (s : Set X)).restrictScalars ℝ := by
      rw [Submodule.span_le]
      intro y hy
      exact Submodule.subset_span hy
    exact hsub (hs ▸ Submodule.mem_top)
  have hLTR : IsLipschitzTransitive X (max Λ 1) := by
    intro x y hx hy
    obtain ⟨T, hTx, hTn⟩ := hLT x y hx hy
    let TR : X ≃ₗᵢ[ℝ] X :=
      { toLinearMap := T.toLinearMap.restrictScalars ℝ
        invFun := T.symm
        left_inv := T.left_inv
        right_inv := T.right_inv
        norm_map' := T.norm_map }
    refine ⟨TR, hTx, ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    have h1 := ((T : X →L[𝕜] X) - 1).le_opNorm z
    change ‖T z - z‖ ≤ max Λ 1 * ‖x - y‖ * ‖z‖
    calc ‖T z - z‖ ≤ ‖(T : X →L[𝕜] X) - 1‖ * ‖z‖ := h1
      _ ≤ (Λ * ‖x - y‖) * ‖z‖ := mul_le_mul_of_nonneg_right hTn (norm_nonneg z)
      _ ≤ (max Λ 1 * ‖x - y‖) * ‖z‖ := by gcongr; exact le_max_left Λ 1
  exact isIsometricToHilbert_over_of_real
    (real_lt_isIsometricToHilbert_of_lemma6 hInfR (le_max_right Λ 1) hLTR hL6 hUC hLTAnalytic
      hLumer hSinclair hBCH hArveson hSpecProj hDixmier hLorch hAuerbach hJohn hPeterWeyl
      hHopf hIdS3)

end BranchBClosureB6

end MicrotransitiveBanachSpacesAreHilbert.Problem15

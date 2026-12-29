/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.SecondOrder

/-!
# B1, steps 1-2: duality transfer and compression to a 1-complemented subspace

Let `P` be a continuous linear projection on `E` (`P ∘L P = P`) with `‖P‖ ≤ 1`, and let
`F = range P`. For `y ∈ F` and a functional `g` on `F` norming `y` (`‖g‖ ≤ 1`, `g y = 1`):

* (step 1) `g ∘ P` is a functional on `E` with `‖g ∘ P‖ ≤ 1` and `(g ∘ P) y = 1`;
* (step 1, uniqueness form) if the norming functional of `y` in `E` is unique, every
  norming functional `f` of `y` in `E` equals `g ∘ P`;
* (step 1, restriction) every norming functional of `y` in `E` restricts to a norming
  functional of `y` in `F`;
* (step 2) for every surjective linear isometry `T` of `E` with `‖T - I‖ ≤ ε` and unit
  `y ∈ F`, the compression `A_T = P (T - I)` satisfies `g (A_T y) ∈ [-ε², 0]`.

Step 2 needs no smoothness and no uniqueness: `g ∘ P` is itself a state at `y`, so L1
applies to it directly. Uniqueness (smoothness of `E` at `y`) is only what identifies
`g ∘ P` with `J_E(y)`.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The projection `P`, viewed as a map onto its range. -/
noncomputable def rangeProj (P : E →L[ℝ] E) : E →L[ℝ] LinearMap.range (P : E →ₗ[ℝ] E) :=
  P.codRestrict (LinearMap.range (P : E →ₗ[ℝ] E))
    (fun x => LinearMap.mem_range_self (P : E →ₗ[ℝ] E) x)

@[simp] theorem coe_rangeProj_apply (P : E →L[ℝ] E) (x : E) :
    (rangeProj P x : E) = P x := rfl

/-- The functional `g ∘ P` on `E` induced by a functional `g` on `range P`. -/
noncomputable def liftFunctional (P : E →L[ℝ] E) (g : StrongDual ℝ (LinearMap.range (P : E →ₗ[ℝ] E))) :
    StrongDual ℝ E :=
  g.comp (rangeProj P)

theorem liftFunctional_apply (P : E →L[ℝ] E) (g : StrongDual ℝ (LinearMap.range (P : E →ₗ[ℝ] E)))
    (x : E) : liftFunctional P g x = g (rangeProj P x) := rfl

/-- A projection fixes every point of its range. -/
theorem proj_apply_of_mem_range {P : E →L[ℝ] E} (hP : P.comp P = P) {y : E}
    (hy : y ∈ LinearMap.range (P : E →ₗ[ℝ] E)) : P y = y := by
  obtain ⟨z, rfl⟩ := hy
  have := congrArg (fun Q : E →L[ℝ] E => Q z) hP
  simpa using this

/-- On the range, `rangeProj P` is the identity. -/
theorem rangeProj_apply_of_mem_range {P : E →L[ℝ] E} (hP : P.comp P = P) {y : E}
    (hy : y ∈ LinearMap.range (P : E →ₗ[ℝ] E)) : rangeProj P y = ⟨y, hy⟩ :=
  Subtype.ext (proj_apply_of_mem_range hP hy)

/-- **B1 step 1 (norm).** `‖g ∘ P‖ ≤ ‖g‖ * ‖P‖`; in particular `≤ 1` when both are. -/
theorem norm_liftFunctional_le (P : E →L[ℝ] E) (g : StrongDual ℝ (LinearMap.range (P : E →ₗ[ℝ] E))) :
    ‖liftFunctional P g‖ ≤ ‖g‖ * ‖P‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg g) (norm_nonneg P)) fun x => ?_
  calc ‖liftFunctional P g x‖ = ‖g (rangeProj P x)‖ := rfl
    _ ≤ ‖g‖ * ‖rangeProj P x‖ := g.le_opNorm _
    _ = ‖g‖ * ‖P x‖ := rfl
    _ ≤ ‖g‖ * (‖P‖ * ‖x‖) := mul_le_mul_of_nonneg_left (P.le_opNorm x) (norm_nonneg g)
    _ = ‖g‖ * ‖P‖ * ‖x‖ := (mul_assoc _ _ _).symm

/-- **B1 step 1 (duality transfer).** If `P` is a projection with `‖P‖ ≤ 1` and `g` norms
`y ∈ range P` inside the range, then `g ∘ P` norms `y` in `E`. -/
theorem liftFunctional_norming {P : E →L[ℝ] E} (hP : P.comp P = P) (hP1 : ‖P‖ ≤ 1)
    {y : E} (hy : y ∈ LinearMap.range (P : E →ₗ[ℝ] E)) {g : StrongDual ℝ (LinearMap.range (P : E →ₗ[ℝ] E))}
    (hg : ‖g‖ ≤ 1) (hgy : g ⟨y, hy⟩ = 1) :
    ‖liftFunctional P g‖ ≤ 1 ∧ liftFunctional P g y = 1 := by
  refine ⟨(norm_liftFunctional_le P g).trans ?_, ?_⟩
  · calc ‖g‖ * ‖P‖ ≤ 1 * 1 := mul_le_mul hg hP1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · rw [liftFunctional_apply, rangeProj_apply_of_mem_range hP hy, hgy]

/-- **B1 step 1 (uniqueness form).** If the norming functional of `y` in `E` is unique,
then every norming functional `f` of `y` in `E` equals `g ∘ P`, where `g` norms `y` in the range of `P`. -/
theorem eq_liftFunctional_of_unique {P : E →L[ℝ] E} (hP : P.comp P = P) (hP1 : ‖P‖ ≤ 1)
    {y : E} (hy : y ∈ LinearMap.range (P : E →ₗ[ℝ] E)) {g : StrongDual ℝ (LinearMap.range (P : E →ₗ[ℝ] E))}
    (hg : ‖g‖ ≤ 1) (hgy : g ⟨y, hy⟩ = 1)
    (huniq : ∀ f₁ f₂ : StrongDual ℝ E, (‖f₁‖ ≤ 1 ∧ f₁ y = 1) → (‖f₂‖ ≤ 1 ∧ f₂ y = 1) →
      f₁ = f₂)
    {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (hfy : f y = 1) :
    f = liftFunctional P g :=
  huniq f _ ⟨hf, hfy⟩ (liftFunctional_norming hP hP1 hy hg hgy)

/-- **B1 step 1 (restriction).** A norming functional of `y ∈ range P` in `E` restricts to a
norming functional of `y` in the range. -/
theorem restrict_norming {P : E →L[ℝ] E} {y : E} (hy : y ∈ LinearMap.range (P : E →ₗ[ℝ] E))
    {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (hfy : f y = 1) :
    ‖f.comp (LinearMap.range (P : E →ₗ[ℝ] E)).subtypeL‖ ≤ 1 ∧
      f.comp (LinearMap.range (P : E →ₗ[ℝ] E)).subtypeL ⟨y, hy⟩ = 1 := by
  refine ⟨?_, hfy⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  calc ‖f.comp (LinearMap.range (P : E →ₗ[ℝ] E)).subtypeL z‖ = ‖f (z : E)‖ := rfl
    _ ≤ ‖f‖ * ‖(z : E)‖ := f.le_opNorm _
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)

/-- **B1 step 2 (compression).** Let `P` be a projection with `‖P‖ ≤ 1`, `y` a unit vector
in its range, and `g` a functional on the range norming `y`. For every surjective linear
isometry `T` of `E` with `‖T - I‖ ≤ ε`, the compression `P (T - I)` has
`g (P (T y - y)) ∈ [-ε², 0]`. -/
theorem compression_state_mem_Icc {P : E →L[ℝ] E} (hP : P.comp P = P) (hP1 : ‖P‖ ≤ 1)
    {y : E} (hy : y ∈ LinearMap.range (P : E →ₗ[ℝ] E)) (hy1 : ‖y‖ = 1)
    {g : StrongDual ℝ (LinearMap.range (P : E →ₗ[ℝ] E))} (hg : ‖g‖ ≤ 1) (hgy : g ⟨y, hy⟩ = 1)
    (T : E ≃ₗᵢ[ℝ] E) {ε : ℝ}
    (hT : ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ ε) :
    -ε ^ 2 ≤ g (rangeProj P (T y - y)) ∧ g (rangeProj P (T y - y)) ≤ 0 := by
  obtain ⟨hn, hv⟩ := liftFunctional_norming hP hP1 hy hg hgy
  exact state_apply_isometry_sub_mem_Icc T hT hy1 hn hv

/-- **B1 steps 1-2 with uniqueness.** Under the hypotheses of `compression_state_mem_Icc`
and uniqueness of the norming functional of `y` in `E`, the unique norming functional `f`
of `y` in `E` satisfies `f (T y - y) = g (P (T y - y)) ∈ [-ε², 0]`. -/
theorem compression_state_eq_and_mem_Icc_of_unique {P : E →L[ℝ] E} (hP : P.comp P = P)
    (hP1 : ‖P‖ ≤ 1) {y : E} (hy : y ∈ LinearMap.range (P : E →ₗ[ℝ] E)) (hy1 : ‖y‖ = 1)
    {g : StrongDual ℝ (LinearMap.range (P : E →ₗ[ℝ] E))} (hg : ‖g‖ ≤ 1) (hgy : g ⟨y, hy⟩ = 1)
    (huniq : ∀ f₁ f₂ : StrongDual ℝ E, (‖f₁‖ ≤ 1 ∧ f₁ y = 1) → (‖f₂‖ ≤ 1 ∧ f₂ y = 1) →
      f₁ = f₂)
    {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (hfy : f y = 1)
    (T : E ≃ₗᵢ[ℝ] E) {ε : ℝ}
    (hT : ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ ε) :
    f (T y - y) = g (rangeProj P (T y - y)) ∧
      -ε ^ 2 ≤ g (rangeProj P (T y - y)) ∧ g (rangeProj P (T y - y)) ≤ 0 := by
  refine ⟨?_, compression_state_mem_Icc hP hP1 hy hy1 hg hgy T hT⟩
  rw [eq_liftFunctional_of_unique hP hP1 hy hg hgy huniq hf hfy, liftFunctional_apply]

end MicrotransitiveBanachSpacesAreHilbert

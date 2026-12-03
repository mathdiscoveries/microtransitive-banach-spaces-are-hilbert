/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Convex.Uniform

/-!
# The definitions used by the headline statements

`IsLipschitzTransitive`, `modulusOfConvexity` and `UMSTImpliesUniformlyConvex`, in the same
module layout, order and imports as `Challenge.lean`, so that the library constants match the
specification constants definitionally.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

universe u

section Definitions

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Λ`-Lipschitz transitivity (arXiv:2109.01906): any two unit vectors `x, y` are joined
by a surjective linear isometry `T` with `‖T - I‖ ≤ Λ ‖x - y‖`. -/
def IsLipschitzTransitive (Λ : ℝ) : Prop :=
  ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
    ∃ T : E ≃ₗᵢ[ℝ] E, T x = y ∧
      ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ Λ * ‖x - y‖

end Definitions

/-- The modulus of convexity `δ_E(ε)`, an infimum over pairs in the closed unit ball. -/
noncomputable def modulusOfConvexity (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ a b : E, ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ε ≤ ‖a - b‖ ∧
    r = 1 - ‖(1 / 2 : ℝ) • (a + b)‖}

/-- Atomic external citation (arXiv:1906.09279v1 Cor. 2.13): "Every Banach space whose norm
is uniformly micro-semitransitive (in particular, if it is micro-transitive) is both
uniformly smooth and uniformly convex." Only the uniform convexity conclusion is cited,
with arXiv:1906.09279v1 Def. 2.2 (uniform micro-semitransitivity) inlined verbatim and
quantified universe-polymorphically (`Y : Type u`). A hypothesis of this type is an explicit
external citation rather than a proof. -/
def UMSTImpliesUniformlyConvex : Prop :=
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    (∃ β : ℝ → ℝ, (∀ ε, 0 < ε → ε < 2 → 0 < β ε) ∧
      ∀ ε, 0 < ε → ε < 2 → ∀ x y : Y, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ < β ε →
        ∃ T : Y →L[ℝ] Y, ‖T‖ = 1 ∧ T x = y ∧ ‖T - ContinuousLinearMap.id ℝ Y‖ < ε) →
    UniformConvexSpace Y

end MicrotransitiveBanachSpacesAreHilbert

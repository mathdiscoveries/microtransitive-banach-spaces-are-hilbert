/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Citation
public import MicrotransitiveBanachSpacesAreHilbert.Modulus
public import MicrotransitiveBanachSpacesAreHilbert.Headline

/-!
# Statements: headline results as propositions

Headline statements for `Λ`-Lipschitz-transitive real Banach spaces (`X ≠ {0}`,
completeness, `Λ ≥ 1`, `Λ`-LT, plus the retained legacy compatibility premise
`UMSTImpliesUniformlyConvex`, arXiv:1906.09279 Cor. 2.13, proved unconditionally in
`Problem15.umstImpliesUniformlyConvex_pure`). All five are proved below (`solves_*`), via
the `Headline.lean` theorems (whose statements match `Challenge.lean`).
The microtransitive problem `Problem_1_5` is declared in `Defs.lean` and proved unconditionally in
`Problem15.p15_solves_problem_1_5`. For comparison, the separable-transitivity Mazur rotation
statement in formal-conjectures `Arxiv/math.0110202/BanachMazurRotation.lean` reads:
`∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
 [SeparableSpace E] [IsPretransitive (E ≃ₗᵢ[ℝ] E) (sphere (0 : E) 1)],
 ∃ (H : Type*) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H),
 Nonempty (E ≃ₗᵢ[ℝ] H)`.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Statements

universe u

/-- Theorem A: smoothness, `0 < δ_X(1/(4Λ))`, and the two-sided bi-Lipschitz bound for `J`. -/
def TheoremA : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [CompleteSpace E]
    (Λ : ℝ), 1 ≤ Λ → IsLipschitzTransitive E Λ → UMSTImpliesUniformlyConvex.{u} →
    (∀ x : E, ‖x‖ = 1 → ∃! f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ f x = 1) ∧
      0 < modulusOfConvexity E (1 / (4 * Λ)) ∧
      ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∀ f g : StrongDual ℝ E,
        (‖f‖ ≤ 1 ∧ f x = 1) → (‖g‖ ≤ 1 ∧ g y = 1) →
        modulusOfConvexity E (1 / (4 * Λ)) * ‖x - y‖ ≤ ‖f - g‖ ∧ ‖f - g‖ ≤ Λ * ‖x - y‖

/-- Corollary B: the dual of a nontrivial complete `Λ`-LT space is `Λ / δ_X(1/(4Λ))`-LT. -/
def CorollaryB : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [CompleteSpace E]
    (Λ : ℝ), 1 ≤ Λ → IsLipschitzTransitive E Λ → UMSTImpliesUniformlyConvex.{u} →
    IsLipschitzTransitive (StrongDual ℝ E) (Λ / modulusOfConvexity E (1 / (4 * Λ)))

/-- Corollary C: every `Λ`-LT real Banach space is isomorphic to a Hilbert space. -/
def CorollaryC : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Λ : ℝ), 1 ≤ Λ → IsLipschitzTransitive E Λ → UMSTImpliesUniformlyConvex.{u} →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      Nonempty (E ≃L[ℝ] H)

/-- L1: an isometry within `ε` of the identity moves every state by at most `ε ^ 2`. -/
def L1 : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E ≃ₗᵢ[ℝ] E) (ε : ℝ),
    ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ ε →
    ∀ (x : E) (f : StrongDual ℝ E), ‖x‖ = 1 → ‖f‖ ≤ 1 → f x = 1 →
    -ε ^ 2 ≤ f (T x - x) ∧ f (T x - x) ≤ 0

/-- B2: a `Λ`-LT space is smooth (unique norming functional at each unit vector). -/
def LTSmooth : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (Λ : ℝ),
    IsLipschitzTransitive E Λ → ∀ (x : E) (f g : StrongDual ℝ E),
    ‖x‖ = 1 → ‖f‖ ≤ 1 → f x = 1 → ‖g‖ ≤ 1 → g x = 1 → f = g

/-- Theorem A, upper half: the duality map of a `Λ`-LT space is `Λ`-Lipschitz. -/
def LTDualUpper : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (Λ : ℝ),
    IsLipschitzTransitive E Λ → ∀ (x y : E) (f g : StrongDual ℝ E),
    ‖x‖ = 1 → ‖y‖ = 1 → ‖f‖ ≤ 1 → f x = 1 → ‖g‖ ≤ 1 → g y = 1 →
    ‖f - g‖ ≤ Λ * ‖x - y‖

end MicrotransitiveBanachSpacesAreHilbert.Statements

namespace MicrotransitiveBanachSpacesAreHilbert

universe u

/-- The library proves the `Statements.TheoremA` statement. -/
theorem solves_theoremA : Statements.TheoremA.{u} := by
  intro E _ _ _ _ Λ hΛ hLT hcite
  exact spec_theoremA hΛ hLT hcite

/-- The library proves the `Statements.CorollaryB` statement. -/
theorem solves_corollaryB : Statements.CorollaryB.{u} := by
  intro E _ _ _ _ Λ hΛ hLT hcite
  exact spec_corollaryB hΛ hLT hcite

/-- The library proves the `Statements.CorollaryC` statement. -/
theorem solves_corollaryC : Statements.CorollaryC.{u} := by
  intro E _ _ _ Λ hΛ hLT hcite
  exact spec_corollaryC hΛ hLT hcite

/-- The library proves the `Statements.L1` statement. -/
theorem solves_L1 : Statements.L1.{u} := by
  intro E _ _ T ε hT x f hx hf hfx
  exact state_apply_isometry_sub_mem_Icc T hT hx hf hfx

/-- The library proves the `Statements.LTSmooth` statement. -/
theorem solves_LTSmooth : Statements.LTSmooth.{u} := by
  intro E _ _ Λ hLT x f g hx hf hfx hg hgx
  exact lt_smooth hLT hx hf hfx hg hgx

/-- The library proves the `Statements.LTDualUpper` statement. -/
theorem solves_LTDualUpper : Statements.LTDualUpper.{u} := by
  intro E _ _ Λ hLT x y f g hx hy hf hfx hg hgy
  exact lt_norming_sub_le hLT hx hy hf hfx hg hgy

end MicrotransitiveBanachSpacesAreHilbert

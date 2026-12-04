/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.DischargedCitations

/-!
# Unconditional Baseline Companions (`MicrotransitiveBanachSpacesAreHilbert.Problem15.BaselineUnconditional`)

Exports the 3 unconditional (zero-citation) baseline companion theorems in top-level namespace
`MicrotransitiveBanachSpacesAreHilbert` without importing the osculating-jet priority
instances, keeping every `StrongDual ℝ E` typeclass instance structurally identical to
`Challenge.lean`:

* `spec_theoremA_unconditional`
* `spec_corollaryB_unconditional`
* `spec_corollaryC_unconditional`

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

universe u

section TopLevelUnconditionalBaseline

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem A (unconditional, zero external citations).** -/
theorem spec_theoremA_unconditional [Nontrivial E] [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) :
    (∀ x : E, ‖x‖ = 1 → ∃! f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ f x = 1) ∧
      0 < modulusOfConvexity E (1 / (4 * Λ)) ∧
      ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∀ f g : StrongDual ℝ E,
        (‖f‖ ≤ 1 ∧ f x = 1) → (‖g‖ ≤ 1 ∧ g y = 1) →
        modulusOfConvexity E (1 / (4 * Λ)) * ‖x - y‖ ≤ ‖f - g‖ ∧
          ‖f - g‖ ≤ Λ * ‖x - y‖ :=
  Problem15.spec_theoremA_unconditional hΛ hLT

/-- **Corollary B (unconditional, zero external citations).** -/
theorem spec_corollaryB_unconditional [Nontrivial E] [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) :
    IsLipschitzTransitive (StrongDual ℝ E) (Λ / modulusOfConvexity E (1 / (4 * Λ))) :=
  Problem15.spec_corollaryB_unconditional hΛ hLT

/-- **Corollary C (unconditional, zero external citations).** -/
theorem spec_corollaryC_unconditional [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      Nonempty (E ≃L[ℝ] H) :=
  Problem15.spec_corollaryC_unconditional hΛ hLT

end TopLevelUnconditionalBaseline

end MicrotransitiveBanachSpacesAreHilbert

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.StatementDefs
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BOrbitTransitive

/-!
# Part II: Osculating Jets, Infinitesimal-to-Global Transitivity and Irreducibility

Binder-free steps of the proof, Section A1:

* `isLipschitzTransitive_of_local` (Lemma A1.2, last sentence): a subgroup of `Iso(X)` that
  joins unit vectors at distance `≤ r₀` for a fixed `r₀ > 0` with `‖T - I‖ ≤ C ‖y - x‖` makes `X`
  `max(C, 2 / r₀)`-Lipschitz transitive (`dim X ≥ 2`).

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

section LocalToGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma A1.2, last sentence.** Local Lipschitz transitivity by a subgroup of isometries on
a space of dimension `≥ 2` gives `Λ'`-Lipschitz transitivity with `Λ' = max(C, 2 / r₀)`. -/
theorem isLipschitzTransitive_of_local (hdim : 1 < Module.rank ℝ E)
    (G : Subgroup (E ≃ₗᵢ[ℝ] E)) {r₀ C : ℝ} (hr₀ : 0 < r₀)
    (hloc : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖y - x‖ ≤ r₀ →
      ∃ T ∈ G, T x = y ∧ ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ C * ‖y - x‖) :
    IsLipschitzTransitive E (max C (2 / r₀)) := by
  intro x y hx hy
  obtain ⟨T, -, hTx, hT⟩ := lipschitz_transitive_of_local hdim G hr₀ hloc x y hx hy
  exact ⟨T, hTx, hT⟩

end LocalToGlobal

end MicrotransitiveBanachSpacesAreHilbert.Problem15

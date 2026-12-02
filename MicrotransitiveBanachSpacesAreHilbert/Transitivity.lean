/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Defs

/-!
# Elementary facts about the definitions

* `Λ`-Lipschitz transitivity (`Λ ≥ 0`) implies microtransitivity, with `δ = ε / (Λ + 1)`.
* The zero operator has zero numerical range.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Λ`-Lipschitz transitive spaces (`Λ ≥ 0`) are microtransitive. -/
theorem IsLipschitzTransitive.isMicrotransitive {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : IsLipschitzTransitive E Λ) : IsMicrotransitive E := by
  intro ε hε
  have hΛ1 : 0 < Λ + 1 := by linarith
  refine ⟨ε / (Λ + 1), div_pos hε hΛ1, fun x y hx hy hxy => ?_⟩
  obtain ⟨T, hTxy, hT⟩ := h x y hx hy
  refine ⟨T, hTxy, hT.trans_lt ?_⟩
  calc Λ * ‖x - y‖ ≤ Λ * (ε / (Λ + 1)) := mul_le_mul_of_nonneg_left hxy.le hΛ
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hΛ1]
        nlinarith

/-- The zero operator has zero numerical range. -/
theorem isSkewHermitian_zero : IsSkewHermitian (0 : E →L[ℝ] E) := by
  intro x f _ _ _
  simp

end MicrotransitiveBanachSpacesAreHilbert

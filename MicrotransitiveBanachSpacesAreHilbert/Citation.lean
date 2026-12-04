/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Defs
public import MicrotransitiveBanachSpacesAreHilbert.StatementDefs
public import Mathlib.Analysis.Convex.Uniform

/-!
# Legacy compatibility hypothesis: UMST implies uniform convexity

* `IsUMST`: uniform micro-semitransitivity (arXiv:1906.09279 Def. 2.2).
* `UMSTImpliesUniformlyConvex` (declared in `StatementDefs.lean`): arXiv:1906.09279 Cor. 2.13
  (UMST Banach spaces are uniformly convex) as a `Prop`. It is retained as the explicit hypothesis
  (`hcite`) on the 3 backwards-compatible legacy signatures in `Headline.lean`, and is proved
  unconditionally in pure-kernel Lean 4 by `Problem15.umstImpliesUniformlyConvex_pure`.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

universe u

/-- Uniform micro-semitransitivity, arXiv:1906.09279v1 Def. 2.2: a function `β`, positive
on `(0, 2)`, such that unit `x, y` with `‖x - y‖ < β ε` are joined by a norm-one operator
`T` with `T x = y` and `‖T - I‖ < ε`. -/
def IsUMST (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∃ β : ℝ → ℝ, (∀ ε, 0 < ε → ε < 2 → 0 < β ε) ∧
    ∀ ε, 0 < ε → ε < 2 → ∀ x y : Y, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ < β ε →
      ∃ T : Y →L[ℝ] Y, ‖T‖ = 1 ∧ T x = y ∧ ‖T - ContinuousLinearMap.id ℝ Y‖ < ε

end MicrotransitiveBanachSpacesAreHilbert

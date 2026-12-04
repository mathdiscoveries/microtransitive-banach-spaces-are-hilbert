/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import MicrotransitiveBanachSpacesAreHilbert.StatementDefs

/-!
# Definitions: microtransitivity, Lipschitz transitivity, zero numerical range

For a real normed space `E`:

* `IsMicrotransitive E` (MT): for every `ε > 0` there is `δ > 0` such that any two unit
  vectors `x, y` with `‖x - y‖ < δ` are joined by a surjective linear isometry `T`,
  `T x = y`, with `‖T - I‖ < ε` (operator norm).
  Source: Cabello Sánchez, Ferenczi, Randrianantoanina, arXiv:2012.08344v2, §1.6.
* `IsLipschitzTransitive Λ E` (`Λ`-LT, declared in `StatementDefs.lean`): any two unit vectors `x, y` are joined by a
  surjective linear isometry `T` with `T x = y` and `‖T - I‖ ≤ Λ ‖x - y‖`
  (arXiv:2109.01906).
* `IsSkewHermitian S`: the bounded operator `S` has zero numerical range, i.e.
  `f (S x) = 0` for every state `(x, f)` (`‖x‖ = 1`, `‖f‖ ≤ 1`, `f x = 1`).
* `Problem_1_5`: the open question "Are the Hilbert spaces the only microtransitive Banach
  spaces?" (arXiv:2012.08344v2, Problem 1.5), stated as a `Prop`, not as a theorem.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Zero numerical range (skew-Hermitian): `f (S x) = 0` for every state `(x, f)`, i.e.
every unit vector `x` and every functional `f` with `‖f‖ ≤ 1` and `f x = 1`. The set of
such operators is the real Lie algebra `Z(E)` of skew-Hermitian bounded operators on `E`. -/
def IsSkewHermitian (S : E →L[ℝ] E) : Prop :=
  ∀ (x : E) (f : StrongDual ℝ E), ‖x‖ = 1 → ‖f‖ ≤ 1 → f x = 1 → f (S x) = 0

end MicrotransitiveBanachSpacesAreHilbert

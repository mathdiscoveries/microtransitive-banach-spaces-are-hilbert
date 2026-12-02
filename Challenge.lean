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
# Challenge statements: Lipschitz-transitive Banach spaces

Self-contained (Mathlib imports only). The definitions match the library
(`Defs.lean`, `Modulus.lean`, `Citation.lean`) with the same names; the library proves
theorems with the same names and statements in `Headline.lean`.

* `IsLipschitzTransitive E Λ`: `Λ`-Lipschitz transitivity (arXiv:2109.01906 Def. 2.1).
* `modulusOfConvexity E ε`: `δ_X(ε) = inf {1 - ‖(a + b) / 2‖ : ‖a‖, ‖b‖ ≤ 1, ‖a - b‖ ≥ ε}`.
* `UMSTImpliesUniformlyConvex`: the one atomic external citation, arXiv:1906.09279 Cor. 2.13
  (uniformly micro-semitransitive Banach spaces are uniformly convex), with Def. 2.2 inlined.
* `spec_x1` (X1) and `spec_lemmaD` (Lemma D) are lemmas; `spec_theoremA` (Theorem A),
  `spec_corollaryB` (Corollary B), and `spec_corollaryC` (Corollary C) are the main claims.
  "J(x)" is rendered as "any norming functional of x"; Theorem A states that it is unique.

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

section Claims

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **X1 (telescoping bound).** `X` smooth and uniformly convex, `x` unit, `‖T‖ ≤ 1`,
`y = T x` unit, `y ≠ x`, `ε = ‖T - I‖ ∈ (0, 1]`: `2 ε δ_X(‖y - x‖ / (4ε)) ≤ ‖J y - J x‖`. -/
theorem spec_x1 [UniformConvexSpace E]
    (hsmooth : ∀ z : E, ‖z‖ = 1 → ∀ f g : StrongDual ℝ E,
      (‖f‖ ≤ 1 ∧ f z = 1) → (‖g‖ ≤ 1 ∧ g z = 1) → f = g)
    {x y : E} (hx : ‖x‖ = 1) {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) (hy : T x = y) (hy1 : ‖y‖ = 1)
    (hyx : y ≠ x) (hε0 : 0 < ‖T - ContinuousLinearMap.id ℝ E‖)
    (hε1 : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ 1)
    {jx jy : StrongDual ℝ E} (hjx : ‖jx‖ ≤ 1 ∧ jx x = 1) (hjy : ‖jy‖ ≤ 1 ∧ jy y = 1) :
    2 * ‖T - ContinuousLinearMap.id ℝ E‖ *
        modulusOfConvexity E (‖y - x‖ / (4 * ‖T - ContinuousLinearMap.id ℝ E‖)) ≤
      ‖jy - jx‖ := by
  sorry

/-- **Lemma D (discrete orbit).** `X` smooth, `x` unit, `T` a surjective isometry with
`‖T - I‖ ≤ ε`, `t = ‖T x - x‖`; for every `n ≥ 1` with `n t - n (n - 1) ε t / 2 ∈ (0, 2]`:
`2 δ_X(n t - n (n - 1) ε t / 2) ≤ n ‖J (T x) - J x‖`. -/
theorem spec_lemmaD
    (hsmooth : ∀ z : E, ‖z‖ = 1 → ∀ f g : StrongDual ℝ E,
      (‖f‖ ≤ 1 ∧ f z = 1) → (‖g‖ ≤ 1 ∧ g z = 1) → f = g)
    {x : E} (hx : ‖x‖ = 1) (T : E ≃ₗᵢ[ℝ] E) {ε : ℝ}
    (hε : ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ ε)
    {jx jTx : StrongDual ℝ E} (hjx : ‖jx‖ ≤ 1 ∧ jx x = 1) (hjTx : ‖jTx‖ ≤ 1 ∧ jTx (T x) = 1)
    (n : ℕ) (hn : 1 ≤ n)
    (hpos : 0 < n * ‖T x - x‖ - n * (n - 1) * ε * ‖T x - x‖ / 2)
    (hle : n * ‖T x - x‖ - n * (n - 1) * ε * ‖T x - x‖ / 2 ≤ 2) :
    2 * modulusOfConvexity E (n * ‖T x - x‖ - n * (n - 1) * ε * ‖T x - x‖ / 2) ≤
      n * ‖jTx - jx‖ := by
  sorry

-- atomic external citation: 1906.09279 Cor 2.13 (UMST ⇒ UC), the binder `hcite`
/-- **Theorem A.** A nonzero `Λ`-Lipschitz-transitive real Banach space (`Λ ≥ 1`) is smooth,
`c = δ_X(1 / (4Λ)) > 0`, and for unit `x, y` and their norming functionals `f`, `g`:
`c ‖x - y‖ ≤ ‖f - g‖ ≤ Λ ‖x - y‖`. -/
theorem spec_theoremA [Nontrivial E] [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hcite : UMSTImpliesUniformlyConvex.{u}) :
    (∀ x : E, ‖x‖ = 1 → ∃! f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ f x = 1) ∧
      0 < modulusOfConvexity E (1 / (4 * Λ)) ∧
      ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∀ f g : StrongDual ℝ E,
        (‖f‖ ≤ 1 ∧ f x = 1) → (‖g‖ ≤ 1 ∧ g y = 1) →
        modulusOfConvexity E (1 / (4 * Λ)) * ‖x - y‖ ≤ ‖f - g‖ ∧
          ‖f - g‖ ≤ Λ * ‖x - y‖ := by
  sorry

/-- **Corollary B.** The dual of a nonzero `Λ`-Lipschitz-transitive real Banach space
(`Λ ≥ 1`) is `(Λ / c)`-Lipschitz transitive, `c = δ_X(1 / (4Λ))`. -/
theorem spec_corollaryB [Nontrivial E] [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hcite : UMSTImpliesUniformlyConvex.{u}) :
    IsLipschitzTransitive (StrongDual ℝ E) (Λ / modulusOfConvexity E (1 / (4 * Λ))) := by
  sorry

-- atomic external citation: 1906.09279 Cor 2.13 (UMST ⇒ UC), the binder `hcite`
/-- **Corollary C.** Every `Λ`-Lipschitz-transitive real Banach space (`Λ ≥ 1`) is isomorphic
(linearly homeomorphic, not necessarily isometric) to a real Hilbert space: there is a complete
real inner product space `H` and a continuous linear equivalence `E ≃L[ℝ] H`. -/
theorem spec_corollaryC [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hcite : UMSTImpliesUniformlyConvex.{u}) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      Nonempty (E ≃L[ℝ] H) := by
  sorry

end Claims

end MicrotransitiveBanachSpacesAreHilbert

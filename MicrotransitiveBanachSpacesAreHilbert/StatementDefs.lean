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
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Shared statement definitions (`MicrotransitiveBanachSpacesAreHilbert.StatementDefs`)

All 16 definitions used by the 13 compared theorems, in the exact same module layout, order,
options, and Mathlib imports as `Challenge.lean`, so that every library definition matches its
specification constant structurally (`Expr.beq`).

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

/-- Legacy external citation signature (`arXiv:1906.09279v1` Cor. 2.13, UC half), retained solely
so the deposited baseline theorems `spec_theoremA`, `spec_corollaryB`, `spec_corollaryC` stay
byte-identical. Discharged in pure kernel by `Problem15.umstImpliesUniformlyConvex_pure` and
omitted from all unconditional companions and Problem 1.5 headline theorems. -/
def UMSTImpliesUniformlyConvex : Prop :=
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
    (∃ β : ℝ → ℝ, (∀ ε, 0 < ε → ε < 2 → 0 < β ε) ∧
      ∀ ε, 0 < ε → ε < 2 → ∀ x y : Y, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ < β ε →
        ∃ T : Y →L[ℝ] Y, ‖T‖ = 1 ∧ T x = y ∧ ‖T - ContinuousLinearMap.id ℝ Y‖ < ε) →
    UniformConvexSpace Y

section DefsMirror

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Microtransitivity (`arXiv:2012.08344v2`, §1.6): for every `ε > 0` there is `δ > 0` so
that if unit vectors `x, y` satisfy `‖x - y‖ < δ`, some surjective linear isometry `T`
has `T x = y` and `‖T - I‖ < ε`. -/
def IsMicrotransitive : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ < δ →
    ∃ T : E ≃ₗᵢ[ℝ] E, T x = y ∧ ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ < ε

variable {E}

/-- Problem 1.5 of Cabello Sánchez–Ferenczi–Randrianantoanina (`arXiv:2012.08344v2`):
every real microtransitive Banach space is a Hilbert space (`InnerProductSpaceable X`). -/
def Problem_1_5 : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    IsMicrotransitive X → InnerProductSpaceable X

end DefsMirror

namespace Problem15

section StatementDefsMirror

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Operator commutator `[A, B] = A B - B A` in `E →L[ℝ] E`. -/
def opBracket (A B : E →L[ℝ] E) : E →L[ℝ] E :=
  A * B - B * A

/-- Exponentially skew-Hermitian operator (`S ∈ Z(E)`): `exp(t S)` is an isometry for all `t : ℝ`. -/
def IsExpSkewHermitian (S : E →L[ℝ] E) : Prop :=
  ∀ (t : ℝ) (x : E), ‖NormedSpace.exp (t • S) x‖ = ‖x‖

/-- A norm-closed real Lie subalgebra of `E →L[ℝ] E`. -/
def IsNormClosedLieSubalgebra (g : Set (E →L[ℝ] E)) : Prop :=
  IsClosed g ∧ (0 : E →L[ℝ] E) ∈ g ∧
    (∀ A ∈ g, ∀ B ∈ g, A + B ∈ g) ∧
    (∀ (c : ℝ), ∀ A ∈ g, c • A ∈ g) ∧
    (∀ A ∈ g, ∀ B ∈ g, opBracket A B ∈ g)

/-- Subgroup microtransitivity on the unit sphere `S_E`. -/
def IsSubgroupMicrotransitive (G : Subgroup (E ≃ₗᵢ[ℝ] E)) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖y - x‖ < δ →
    ∃ T ∈ G, T x = y ∧ ‖(T : E →L[ℝ] E) - 1‖ < ε

/-- Isotropy subalgebra `k_{x₀}(g) = {K ∈ g : K x₀ = 0}`. -/
def isotropySet (g : Set (E →L[ℝ] E)) (x₀ : E) : Set (E →L[ℝ] E) :=
  {K ∈ g | K x₀ = 0}

/-- Closed infinitesimal orbit `M_{x₀} = closure {S x₀ : S ∈ g}`. -/
def orbitClosure (g : Set (E →L[ℝ] E)) (x₀ : E) : Set E :=
  closure {v : E | ∃ S ∈ g, S x₀ = v}

end StatementDefsMirror

section HeadlineDefsMirror

/-- Microtransitivity over `𝕜 = ℝ` or `ℂ`. -/
def IsMicrotransitiveOver (𝕜 : Type*) [RCLike 𝕜]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ < δ →
    ∃ T : E ≃ₗᵢ[𝕜] E, T x = y ∧ ‖(T : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E‖ < ε

/-- `Λ`-Lipschitz transitivity over `𝕜 = ℝ` or `ℂ`. -/
def IsLipschitzTransitiveOver (𝕜 : Type*) [RCLike 𝕜]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (Λ : ℝ) : Prop :=
  ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
    ∃ T : E ≃ₗᵢ[𝕜] E, T x = y ∧
      ‖(T : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E‖ ≤ Λ * ‖x - y‖

/-- `E` is isometric to a `𝕜`-Hilbert space in the same universe. -/
def IsIsometricToHilbert (𝕜 : Type*) [RCLike 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H),
    Nonempty (E ≃ₗᵢ[𝕜] H)

/-- `E` is linearly isomorphic (linearly homeomorphic) to a `𝕜`-Hilbert space. -/
def IsIsomorphicToHilbert (𝕜 : Type*) [RCLike 𝕜]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H),
    Nonempty (E ≃L[𝕜] H)

/-- Uniform smoothness of a real normed space `E`: `ρ_E(t) / t → 0` as `t → 0⁺`. -/
def IsUniformlySmooth (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t : ℝ, 0 < t → t < δ →
    ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 →
      (‖x + t • y‖ + ‖x - t • y‖) / 2 - 1 ≤ ε * t

end HeadlineDefsMirror

end Problem15

end MicrotransitiveBanachSpacesAreHilbert

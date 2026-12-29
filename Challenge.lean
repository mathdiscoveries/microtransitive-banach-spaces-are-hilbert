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
# Challenge statements: Microtransitive and Lipschitz-transitive Banach spaces

Self-contained (Mathlib imports only). Preserves all 5 baseline Lipschitz-transitive theorems
byte-identically, adds 3 unconditional (zero-citation) baseline companions discharging
`UMSTImpliesUniformlyConvex`, and adds the 5 unconditional (zero-citation) Problem 1.5 headline
theorems solving Problem 1.5 of Cabello Sánchez, Ferenczi, and Randrianantoanina
(`arXiv:2012.08344v2`, §1.6) and Question 4 of Cabello Sánchez (`arXiv:2109.01906`, §4, p. 23) over
both `ℝ` and `ℂ` (`[RCLike 𝕜]`):

* Baseline (5 theorems, preserved byte-identically): `spec_x1`, `spec_lemmaD`, `spec_theoremA`,
  `spec_corollaryB`, `spec_corollaryC`.
* Unconditional baseline companions (3 theorems, 0 external citations):
  `spec_theoremA_unconditional`, `spec_corollaryB_unconditional`, `spec_corollaryC_unconditional`.
* Problem 1.5 headline theorems (5 theorems, 0 external citations):
  `Problem15.p15_theorem1`, `Problem15.p15_theorem2`, `Problem15.p15_theorem3`,
  `Problem15.p15_main_theorem`, `Problem15.p15_solves_problem_1_5`.

All definitions mirror the library declarations (`StatementDefs`, `Defs`,
`Problem15.StatementDefs`, and `Problem15.HeadlineDefs`) in exact order with Mathlib imports only.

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
omitted from all unconditional companions and Problem 1.5 headline theorems below. -/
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

/-- **Theorem A (baseline signature).** A nonzero `Λ`-Lipschitz-transitive real Banach space
(`Λ ≥ 1`) is smooth, `c = δ_X(1 / (4Λ)) > 0`, and for unit `x, y` and their norming functionals
`f`, `g`: `c ‖x - y‖ ≤ ‖f - g‖ ≤ Λ ‖x - y‖`. -/
theorem spec_theoremA [Nontrivial E] [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hcite : UMSTImpliesUniformlyConvex.{u}) :
    (∀ x : E, ‖x‖ = 1 → ∃! f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ f x = 1) ∧
      0 < modulusOfConvexity E (1 / (4 * Λ)) ∧
      ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∀ f g : StrongDual ℝ E,
        (‖f‖ ≤ 1 ∧ f x = 1) → (‖g‖ ≤ 1 ∧ g y = 1) →
        modulusOfConvexity E (1 / (4 * Λ)) * ‖x - y‖ ≤ ‖f - g‖ ∧
          ‖f - g‖ ≤ Λ * ‖x - y‖ := by
  sorry

/-- **Corollary B (baseline signature).** The dual of a nonzero `Λ`-Lipschitz-transitive real
Banach space (`Λ ≥ 1`) is `(Λ / c)`-Lipschitz transitive, `c = δ_X(1 / (4Λ))`. -/
theorem spec_corollaryB [Nontrivial E] [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hcite : UMSTImpliesUniformlyConvex.{u}) :
    IsLipschitzTransitive (StrongDual ℝ E) (Λ / modulusOfConvexity E (1 / (4 * Λ))) := by
  sorry

/-- **Corollary C (baseline signature).** Every `Λ`-Lipschitz-transitive real Banach space
(`Λ ≥ 1`) is isomorphic to a real Hilbert space. -/
theorem spec_corollaryC [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hcite : UMSTImpliesUniformlyConvex.{u}) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      Nonempty (E ≃L[ℝ] H) := by
  sorry

/-- **Theorem A (unconditional, zero external citations).** -/
theorem spec_theoremA_unconditional [Nontrivial E] [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) :
    (∀ x : E, ‖x‖ = 1 → ∃! f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ f x = 1) ∧
      0 < modulusOfConvexity E (1 / (4 * Λ)) ∧
      ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∀ f g : StrongDual ℝ E,
        (‖f‖ ≤ 1 ∧ f x = 1) → (‖g‖ ≤ 1 ∧ g y = 1) →
        modulusOfConvexity E (1 / (4 * Λ)) * ‖x - y‖ ≤ ‖f - g‖ ∧
          ‖f - g‖ ≤ Λ * ‖x - y‖ := by
  sorry

/-- **Corollary B (unconditional, zero external citations).** -/
theorem spec_corollaryB_unconditional [Nontrivial E] [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) :
    IsLipschitzTransitive (StrongDual ℝ E) (Λ / modulusOfConvexity E (1 / (4 * Λ))) := by
  sorry

/-- **Corollary C (unconditional, zero external citations).** -/
theorem spec_corollaryC_unconditional [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      Nonempty (E ≃L[ℝ] H) := by
  sorry

end Claims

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

section HeadlineClaims

/-- **Paper Theorem 3 (legacy package label Theorem 1; Master Density Rigidity — Part I, zero external citations).** -/
theorem p15_theorem1
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [UniformConvexSpace W] (hUS : IsUniformlySmooth W)
    (hDim : 2 ≤ Module.rank ℝ W)
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (hG : IsSubgroupMicrotransitive G)
    (g : Set (W →L[ℝ] W)) (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_norm : ∀ T ∈ G, ∀ S ∈ g, (T : W →L[ℝ] W) * S * (T.symm : W →L[ℝ] W) ∈ g)
    {x₀ : W} (hx₀ : ‖x₀‖ = 1)
    (hIso : ∃ K ∈ isotropySet g x₀, K ≠ 0)
    {f₀ : StrongDual ℝ W} (hf₀ : ‖f₀‖ ≤ 1 ∧ f₀ x₀ = 1) :
    orbitClosure g x₀ = {v : W | f₀ v = 0} := by
  sorry

/-- **Paper Theorem 4 (legacy package label Theorem 2; Microtransitivity to `Λ'`-LT, Dual LT, Hilbert
Isomorphism, `C^ω` Norm off Zero, and Bi-Lipschitz Duality — Part I, zero external citations).** -/
theorem p15_theorem2
    {𝕜 : Type} [RCLike 𝕜]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
    [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y]
    (hMT : IsMicrotransitiveOver 𝕜 Y) :
    (∃ Λ' : ℝ, 1 ≤ Λ' ∧ IsLipschitzTransitiveOver 𝕜 Y Λ') ∧
    IsIsomorphicToHilbert 𝕜 Y ∧
    AnalyticOnNhd ℝ (fun y : Y => ‖y‖) {y : Y | y ≠ 0} ∧
    (∃ c L : ℝ, 0 < c ∧ 0 < L ∧
      (∀ y : Y, ‖y‖ = 1 → ∃! f : StrongDual ℝ Y, ‖f‖ ≤ 1 ∧ f y = 1) ∧
      ∀ x y : Y, ‖x‖ = 1 → ‖y‖ = 1 → ∀ fx fy : StrongDual ℝ Y,
        (‖fx‖ ≤ 1 ∧ fx x = 1) → (‖fy‖ ≤ 1 ∧ fy y = 1) →
        c * ‖x - y‖ ≤ ‖fx - fy‖ ∧ ‖fx - fy‖ ≤ L * ‖x - y‖) ∧
    (∃ Λstar : ℝ, 1 ≤ Λstar ∧ IsLipschitzTransitiveOver 𝕜 (StrongDual 𝕜 Y) Λstar) := by
  sorry

/-- **Paper Theorem 5 (legacy package label Theorem 3; Isometric Rigidity of Infinite-Dimensional
`Λ`-Lipschitz-Transitive Banach Spaces — Part II, zero external citations).** -/
theorem p15_theorem3
    {𝕜 : Type} [RCLike 𝕜]
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
    [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    (hInf : ¬ Module.Finite 𝕜 X)
    {Λ : ℝ} (hΛ : 0 < Λ) (hLT : IsLipschitzTransitiveOver 𝕜 X Λ) :
    IsIsometricToHilbert 𝕜 X := by
  sorry

/-- **Paper Theorem 1 / Main Theorem (Complete Solution of Problem 1.5, zero external citations).** Every real or
complex microtransitive Banach space `Y` (finite- or infinite-dimensional) is isometric to a
`𝕜`-Hilbert space. -/
theorem p15_main_theorem
    {𝕜 : Type} [RCLike 𝕜]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
    [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y]
    (hMT : IsMicrotransitiveOver 𝕜 Y) :
    IsIsometricToHilbert 𝕜 Y := by
  sorry

/-- **Paper Corollary 2 / Direct Bridge to Baseline `Defs.lean` (zero external citations).** Resolves
`MicrotransitiveBanachSpacesAreHilbert.Problem_1_5.{u}` unconditionally. -/
theorem p15_solves_problem_1_5 :
    MicrotransitiveBanachSpacesAreHilbert.Problem_1_5.{u} := by
  sorry

end HeadlineClaims

end Problem15

end MicrotransitiveBanachSpacesAreHilbert

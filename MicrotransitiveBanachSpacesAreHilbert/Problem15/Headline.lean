/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.BaselineUnconditional
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.ComplexAndBranchBClosure

/-!
# Problem 1.5 Unconditional Headline Facade (`MicrotransitiveBanachSpacesAreHilbert.Problem15.Headline`)

Exports the 3 unconditional baseline companion theorems in top-level namespace
`MicrotransitiveBanachSpacesAreHilbert` and the 5 unconditional Problem 1.5 headline theorems
in `MicrotransitiveBanachSpacesAreHilbert.Problem15`, matching `Challenge.lean` and
`comparator.json` with zero external citation hypotheses:

* Top-level `MicrotransitiveBanachSpacesAreHilbert`:
  - `spec_theoremA_unconditional`
  - `spec_corollaryB_unconditional`
  - `spec_corollaryC_unconditional`
* `MicrotransitiveBanachSpacesAreHilbert.Problem15`:
  - `p15_theorem1` (Master Density Rigidity — Part I)
  - `p15_theorem2` (MT ⇒ `Λ'`-LT, Hilbert isomorphism, `C^ω` norm, bi-Lipschitz duality, dual LT)
  - `p15_theorem3` (Isometric Rigidity of Infinite-Dimensional `Λ`-LT Banach Spaces over `ℝ` and `ℂ`)
  - `p15_main_theorem` (Every real or complex microtransitive Banach space is isometric to a Hilbert space)
  - `p15_solves_problem_1_5` (Unconditional proof of `MicrotransitiveBanachSpacesAreHilbert.Problem_1_5.{u}`)

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

universe u

namespace Problem15

/-- **Theorem 1 (Master Density Rigidity — Part I, zero external citations).** -/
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
    orbitClosure g x₀ = {v : W | f₀ v = 0} :=
  p15_theorem1_unconditional hUS hDim G hG g hg_lie hg_skew hg_norm hx₀ hIso hf₀

/-- **Theorem 2 (Equivalence of Microtransitivity and Lipschitz-Transitivity, Dual LT, Hilbert
Isomorphism, `C^ω` Norm, and Bi-Lipschitz Duality — Part I, zero external citations).** -/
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
    (∃ Λstar : ℝ, 1 ≤ Λstar ∧ IsLipschitzTransitiveOver 𝕜 (StrongDual 𝕜 Y) Λstar) :=
  p15_theorem2_unconditional hMT

/-- **Theorem 3 (Isometric Rigidity of Infinite-Dimensional `Λ`-Lipschitz-Transitive Banach
Spaces — Part II, zero external citations).** -/
theorem p15_theorem3
    {𝕜 : Type} [RCLike 𝕜]
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
    [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    (hInf : ¬ Module.Finite 𝕜 X)
    {Λ : ℝ} (hΛ : 0 < Λ) (hLT : IsLipschitzTransitiveOver 𝕜 X Λ) :
    IsIsometricToHilbert 𝕜 X :=
  p15_theorem3_of_lemma6 hInf hΛ hLT
    p15_boundedBelowDim_w2b
    umstImpliesUniformlyConvex_pure
    ltNormAnalytic_pure
    lumerSkewHermitian_pure
    sinclairSpectralRadius_pure
    dynkinBCHClosure_pure
    arvesonSpectralSubspaceAdditivity_pure
    spectralProjectionSelfAdjoint_pure
    dixmierAbelianUnitarization_pure
    lorchReflexiveMeanErgodic_pure
    auerbachMazurFiniteDimMT_pure
    johnEllipsoidContact_pure
    peterWeylSU2CasimirDensity_pure
    hopfFibrationNotNullHomotopic_pure
    idS3NotNullHomotopic_pure

/-- **Main Theorem (Complete Solution of Problem 1.5, zero external citations).** Every real or
complex microtransitive Banach space `Y` (finite- or infinite-dimensional) is isometric to a
`𝕜`-Hilbert space. -/
theorem p15_main_theorem
    {𝕜 : Type} [RCLike 𝕜]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
    [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y]
    (hMT : IsMicrotransitiveOver 𝕜 Y) :
    IsIsometricToHilbert 𝕜 Y := by
  obtain ⟨⟨Λ', hΛ', hLT⟩, -, -, -, -⟩ := p15_theorem2 hMT
  by_cases hFin : Module.Finite 𝕜 Y
  · have : Module.Finite 𝕜 Y := hFin
    exact auerbachMazurFiniteDimMT_pure 𝕜 Y fun x y hx hy =>
      let ⟨T, hTx, _⟩ := hLT x y hx hy
      ⟨T, hTx⟩
  · exact p15_theorem3 hFin (lt_of_lt_of_le zero_lt_one hΛ') hLT

/-- **Direct Bridge to Baseline `Defs.lean` (zero external citations).** Resolves
`MicrotransitiveBanachSpacesAreHilbert.Problem_1_5.{u}` unconditionally. -/
theorem p15_solves_problem_1_5 :
    MicrotransitiveBanachSpacesAreHilbert.Problem_1_5.{u} := by
  intro X _ _ _ hMT
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := p15_main_theorem (𝕜 := ℝ) (Y := X) hMT
  refine ⟨fun x y => ?_⟩
  have hpar := parallelogram_law_with_norm_mul ℝ (e x) (e y)
  simpa only [← map_add, ← map_sub, e.norm_map] using hpar

end Problem15

end MicrotransitiveBanachSpacesAreHilbert

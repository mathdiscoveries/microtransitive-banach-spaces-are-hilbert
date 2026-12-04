/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Headline
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.ComplexHilbertIso
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.BoundedBelowDim
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BIrreducibility
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.DyadicArvesonRigidity
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.MicrotransitiveToLT
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.LorchMeanErgodic
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.AuerbachFiniteDim
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.DixmierUnitarization
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.DynkinBCH
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.JohnEllipsoid
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeinrichDuality
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.BrouwerS3
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HopfInvariant
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.SinclairSpectralRadius
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.SU2CasimirFromSpectral
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.SpectralProjection
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.ArvesonAdditivity
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.PaleyWienerGroup
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.UMSTConvexSmooth
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.RademacherWeakStar
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.LTNormAnalytic

/-!
# Discharged Problem 1.5 Citations (17/17) and Unconditional Part I / Baseline Wrappers

Consolidates all **17 of 17** pure-kernel proofs of the atomic Problem 1.5 citations
(`C1a, C1b, C3, C4, C5, C7, C8a, C8b, C8c, C9, C10a, C10b, C11a, C11b, C12, C13, C14`)
and provides completely zero-citation wrappers for:

1. `lumerSkewHermitian_pure : LumerSkewHermitian.{u}` (`C4`, from `ComplexHilbertIso`).
2. `ltNormAnalytic_pure : LTNormAnalytic.{u}` (`C3`, from `RademacherWeakStar` + `LTNormAnalytic`).
3. `p15_boundedBelowDim_unconditional : BoundedBelowDimSpanStatement.{u}` and
   `p15_boundedBelowDim_w2b : BoundedBelowDimStatement.{u}` (0 external citations).
4. `p15_theorem1_unconditional` (Theorem 1 — Master Density Rigidity, 0 external citations).
5. `p15_isLipschitzTransitiveOver_of_isMicrotransitiveOver_unconditional` (MT ⇒ Λ'-LT over
   `ℝ` and `ℂ`, 0 external citations).
6. `p15_theorem2_unconditional` (full 5-clause Theorem 2 — Λ'-LT, Hilbert isomorphism,
   `C^ω` norm off zero, bi-Lipschitz duality, and dual Λ*-LT — **0 external citations**!).
7. `spec_theoremA_unconditional`, `spec_corollaryB_unconditional`, `spec_corollaryC_unconditional`
   (discharging baseline's sole `UMSTImpliesUniformlyConvex` hypothesis via `C1a`).

Additive integration module: leaves `HeadlineDefs.lean` and baseline `StatementDefs.lean` untouched.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

universe u

section DischargedCitationBundle

/-- **C4** (`LumerSkewHermitian.{u}`): pure-kernel proof wrapping
`ComplexHilbertIso.lumer_isExpSkewHermitian_of_isStateSkewHermitian`. -/
theorem lumerSkewHermitian_pure : LumerSkewHermitian.{u} := by
  intro X _ _ _ S h
  exact lumer_isExpSkewHermitian_of_isStateSkewHermitian h

end DischargedCitationBundle

section UnconditionalPartI

/-- **Part I Lemma 6 / Part II Proposition A1.5(1) (span form, unconditional, 0 external citations):**
`BoundedBelowDimSpanStatement.{u}` plugging `sinclairSpectralRadius_pure` (`C5`) into
`p15_boundedBelowDim`. -/
theorem p15_boundedBelowDim_unconditional : BoundedBelowDimSpanStatement.{u} :=
  p15_boundedBelowDim sinclairSpectralRadius_pure

/-- **Part I Lemma 6 / Part II Proposition A1.5(1) (`W2BIrreducibility` interface, unconditional,
0 external citations):** discharges `BoundedBelowDimStatement.{u}` directly from
`p15_boundedBelowDim_unconditional`. -/
theorem p15_boundedBelowDim_w2b : BoundedBelowDimStatement.{u} := by
  intro E _ _ _ g hg_lie hskew hne hlow
  obtain ⟨hfin, hdim⟩ := p15_boundedBelowDim_unconditional E g hg_lie hskew hne hlow
  have hspan_eq : Submodule.span ℝ g = lieSubmodule g hg_lie :=
    Submodule.span_eq (lieSubmodule g hg_lie)
  rw [hspan_eq] at hfin hdim
  refine ⟨hfin, ?_⟩
  rcases hdim with h1 | ⟨h3, e₁, e₂, e₃, he₁, he₂, he₃, hspan3, h12, h23, h31⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h3, e₁, e₂, e₃, he₁, he₂, he₃, ?_, h12, h23, h31⟩
    have he₁0 : e₁ ≠ 0 := by
      intro h0
      have he₃0 : e₃ = 0 := by rw [← h12, h0]; simp [opBracket]
      have he₂0 : e₂ = 0 := by rw [← h31, he₃0, h0]; simp [opBracket]
      obtain ⟨S, hSg, hS0⟩ := hne
      have hle_bot : lieSubmodule g hg_lie ≤ ⊥ := by
        rw [← hspan3, Submodule.span_le]
        rintro x (rfl | rfl | rfl)
        · rw [h0]; exact Submodule.zero_mem ⊥
        · rw [he₂0]; exact Submodule.zero_mem ⊥
        · rw [he₃0]; exact Submodule.zero_mem ⊥
      exact hS0 ((Submodule.mem_bot ℝ).1 (hle_bot hSg))
    rw [Fintype.linearIndependent_iff]
    intro coef hcoef
    rw [Fin.sum_univ_three] at hcoef
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hcoef
    obtain ⟨h0, h1, h2⟩ := su2_triple_linear_eq_zero he₁0 h12 h23 h31 hcoef
    intro i
    match i with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨_ + 3, hk⟩ => omega

/-- **Theorem 1 (Master Density Rigidity — Part I, unconditional, 0 external citations):**
discharges all 4 citation binders (`C4`, `C7`, `C9`, `C11a`) of `p15_theorem1_of_citations` via pure-kernel
proofs. -/
theorem p15_theorem1_unconditional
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
  p15_theorem1_of_citations hUS hDim G hG g hg_lie hg_skew hg_norm hx₀ hIso hf₀
    lumerSkewHermitian_pure
    heinrichUltrapowerDuality_pure
    dynkinBCHClosure_pure
    paleyWienerBoundedGroupIdentity_pure

/-- **MT ⇒ `Λ'`-LT over `ℝ` and `ℂ` (unconditional, 0 external citations):** every real or complex
microtransitive Banach space is `Λ'`-Lipschitz-transitive over its base field for some `Λ' ≥ 1`. -/
theorem p15_isLipschitzTransitiveOver_of_isMicrotransitiveOver_unconditional
    {𝕜 : Type} [RCLike 𝕜]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
    [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y]
    (hMT : IsMicrotransitiveOver 𝕜 Y) :
    ∃ Λ' : ℝ, 1 ≤ Λ' ∧ IsLipschitzTransitiveOver 𝕜 Y Λ' :=
  isLipschitzTransitiveOver_of_isMicrotransitiveOver hMT
    umstImpliesUniformlyConvex_pure
    umstImpliesUniformlySmooth_pure
    lumerSkewHermitian_pure
    sinclairSpectralRadius_pure
    heinrichUltrapowerDuality_pure
    dynkinBCHClosure_pure
    auerbachMazurFiniteDimMT_pure
    paleyWienerBoundedGroupIdentity_pure

/-- **Theorem 2 (full 5-clause statement, unconditional, 0 external citations):**
discharges all 9 citation binders (`C1a, C1b, C3, C4, C5, C7, C8a, C9, C11a`) of
`p15_theorem2_of_citations` via pure-kernel proofs. -/
theorem p15_theorem2_unconditional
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
  p15_theorem2_of_citations hMT
    umstImpliesUniformlyConvex_pure
    umstImpliesUniformlySmooth_pure
    ltNormAnalytic_pure
    lumerSkewHermitian_pure
    sinclairSpectralRadius_pure
    heinrichUltrapowerDuality_pure
    dynkinBCHClosure_pure
    auerbachMazurFiniteDimMT_pure
    paleyWienerBoundedGroupIdentity_pure

end UnconditionalPartI

section UnconditionalBaseline

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Baseline Theorem A (unconditional, 0 external citations):** discharges the sole `hcite`
binder of `MicrotransitiveBanachSpacesAreHilbert.spec_theoremA` via
`umstImpliesUniformlyConvex_pure` (`C1a`). -/
theorem spec_theoremA_unconditional [Nontrivial E] [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) :
    (∀ x : E, ‖x‖ = 1 → ∃! f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ f x = 1) ∧
      0 < modulusOfConvexity E (1 / (4 * Λ)) ∧
      ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∀ f g : StrongDual ℝ E,
        (‖f‖ ≤ 1 ∧ f x = 1) → (‖g‖ ≤ 1 ∧ g y = 1) →
        modulusOfConvexity E (1 / (4 * Λ)) * ‖x - y‖ ≤ ‖f - g‖ ∧
          ‖f - g‖ ≤ Λ * ‖x - y‖ :=
  spec_theoremA hΛ hLT umstImpliesUniformlyConvex_pure

/-- **Baseline Corollary B (unconditional, 0 external citations):** discharges the sole `hcite`
binder of `MicrotransitiveBanachSpacesAreHilbert.spec_corollaryB` via
`umstImpliesUniformlyConvex_pure` (`C1a`). -/
theorem spec_corollaryB_unconditional [Nontrivial E] [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) :
    IsLipschitzTransitive (StrongDual ℝ E) (Λ / modulusOfConvexity E (1 / (4 * Λ))) :=
  spec_corollaryB hΛ hLT umstImpliesUniformlyConvex_pure

/-- **Baseline Corollary C (unconditional, 0 external citations):** discharges the sole `hcite`
binder of `MicrotransitiveBanachSpacesAreHilbert.spec_corollaryC` via
`umstImpliesUniformlyConvex_pure` (`C1a`). -/
theorem spec_corollaryC_unconditional [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      Nonempty (E ≃L[ℝ] H) :=
  spec_corollaryC hΛ hLT umstImpliesUniformlyConvex_pure

end UnconditionalBaseline

end MicrotransitiveBanachSpacesAreHilbert.Problem15

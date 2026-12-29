/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BIrreducibility
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BOscData
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BSU2Rep

/-!
# Proposition A1.5(2): Infinite-Dimensional Isotropy

This module supplies tools for `isotropy_infinite_dim` in `W2BA15Isotropy.lean`.
That theorem assumes nine supporting results and an infinite-dimensional uniformly smooth
real Banach space `X`. For a norm-closed real Lie subalgebra `g ⊆ Z(X)` acting
`Λ₀`-uniformly infinitesimally transitively on `S_X` with `Λ₀ ≥ 1`, it gives
infinite-dimensional isotropy at each unit vector.

Also provides reusable infrastructure consumed in Sections B1 and B3:
* `expGroup_conj_mem`: every norm-closed Lie subalgebra `g ⊆ Z(X)` is normalized by `expGroup g`.
* `reflexive_of_equiv_hilbert`: every Hilbertian real Banach space is reflexive.
* `exists_closed_proj_of_finiteDimensional`: finite-dimensional subspaces are topologically
  complemented by a bounded linear projection.
* `mean_ergodic_commutant_lift`: Lorch mean-ergodic averaging inside a reflexive closed Lie
  subalgebra produces commuting lifts of fixed vectors.
* `finiteDim_lie_one_or_su2_of_1d_centralizer`: via the Killing form `-Tr(ad X ∘ ad Y)` and
  `DixmierAbelianUnitarization`, every finite-dimensional subalgebra of `Z(X)` with 1D
  centralizers has dimension `1` or is isomorphic to `su(2)`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 2048

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace InnerProduct

universe u

/-- Compact named instances on `E →L[ℝ] E` and its submodules to prevent exponential AST growth
in `sizeWithoutSharing` during depth-3 typeclass synthesis (`(E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)`
and `L →L[ℝ] L` for `L : Submodule ℝ (E →L[ℝ] E)`). -/
@[instance_reducible] noncomputable def w2bInfEndNormedAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
@[instance_reducible] noncomputable def w2bInfEndSeminormedAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : SeminormedAddCommGroup (E →L[ℝ] E) := inferInstance
@[instance_reducible] noncomputable def w2bInfEndNormedSpace (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
@[instance_reducible] noncomputable def w2bInfEndTopologicalSpace (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : TopologicalSpace (E →L[ℝ] E) := inferInstance
@[instance_reducible] noncomputable def w2bInfEndAddCommMonoid (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : AddCommMonoid (E →L[ℝ] E) := inferInstance
@[instance_reducible] noncomputable def w2bInfEndAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : AddCommGroup (E →L[ℝ] E) := inferInstance
@[instance_reducible] noncomputable def w2bInfEndModule (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Module ℝ (E →L[ℝ] E) := inferInstance

@[instance_reducible] noncomputable def w2bInfSubEndNormedAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ (E →L[ℝ] E)) :
    NormedAddCommGroup s := inferInstance
@[instance_reducible] noncomputable def w2bInfSubEndSeminormedAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ (E →L[ℝ] E)) :
    SeminormedAddCommGroup s := inferInstance
@[instance_reducible] noncomputable def w2bInfSubEndNormedSpace (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ (E →L[ℝ] E)) :
    NormedSpace ℝ s := inferInstance
@[instance_reducible] noncomputable def w2bInfSubEndTopologicalSpace (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ (E →L[ℝ] E)) :
    TopologicalSpace s := inferInstance
@[instance_reducible] noncomputable def w2bInfSubEndAddCommMonoid (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ (E →L[ℝ] E)) :
    AddCommMonoid s := inferInstance
@[instance_reducible] noncomputable def w2bInfSubEndAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ (E →L[ℝ] E)) :
    AddCommGroup s := inferInstance
@[instance_reducible] noncomputable def w2bInfSubEndModule (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ (E →L[ℝ] E)) :
    Module ℝ s := inferInstance

attribute [local instance 2000] w2bInfSubEndNormedAddCommGroup w2bInfSubEndSeminormedAddCommGroup
  w2bInfSubEndNormedSpace w2bInfSubEndTopologicalSpace w2bInfSubEndAddCommMonoid
  w2bInfSubEndAddCommGroup w2bInfSubEndModule

section BasicHelpers

attribute [local instance 2000] w2bInfEndNormedAddCommGroup w2bInfEndSeminormedAddCommGroup
  w2bInfEndNormedSpace w2bInfEndTopologicalSpace w2bInfEndAddCommMonoid w2bInfEndAddCommGroup
  w2bInfEndModule

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Iterated adjoint operator `ad(A)^k(B)`. -/
def adIter (A : X →L[ℝ] X) : ℕ → (X →L[ℝ] X) → (X →L[ℝ] X)
  | 0, B => B
  | k + 1, B => opBracket A (adIter A k B)

omit [CompleteSpace X] in
theorem adIter_mem_of_lie {g : Set (X →L[ℝ] X)} (hg_lie : IsNormClosedLieSubalgebra g)
    {A B : X →L[ℝ] X} (hA : A ∈ g) (hB : B ∈ g) (k : ℕ) : adIter A k B ∈ g := by
  induction k with
  | zero => exact hB
  | succ k ih => exact hg_lie.2.2.2.2 A hA (adIter A k B) ih

/-- Exponential conjugation formula `exp(A) * B * exp(-A) = ∑_k (k!)⁻¹ ad(A)^k(B)`. -/
theorem hasSum_exp_conj_adIter (A B : X →L[ℝ] X) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • adIter A k B)
      (NormedSpace.exp A * B * NormedSpace.exp (-A)) := by
  -- Use `exp(ad A)(B) = exp(A) * B * exp(-A)` by differentiating `t ↦ exp(-t A) * exp(t ad A)(B) * exp(t A)`.
  let adA : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
    LinearMap.mkContinuous
      { toFun := fun S => opBracket A S
        map_add' := fun S T => by ext x; simp [opBracket, map_add]; abel
        map_smul' := fun c S => by ext x; simp [opBracket, smul_sub] }
      (2 * ‖A‖) fun S => by
        change ‖A * S - S * A‖ ≤ (2 * ‖A‖) * ‖S‖
        calc ‖A * S - S * A‖ ≤ ‖A * S‖ + ‖S * A‖ := norm_sub_le _ _
          _ ≤ ‖A‖ * ‖S‖ + ‖S‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = (2 * ‖A‖) * ‖S‖ := by ring
  have had_pow : ∀ k : ℕ, (adA ^ k) B = adIter A k B := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]; rfl
  have hHas : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • adIter A k B)
      (NormedSpace.exp adA B) := by
    have h : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • adA ^ k) (NormedSpace.exp adA) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) adA
    have h2 := h.map (AddMonoidHom.mk' (fun T : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) => T B) (fun _ _ => rfl))
      (ContinuousLinearMap.apply ℝ (X →L[ℝ] X) B).continuous
    exact h2.congr_fun fun k => by
      change ((k.factorial : ℝ)⁻¹) • adIter A k B = ((k.factorial : ℝ)⁻¹) • (adA ^ k) B
      rw [had_pow k]
  -- Show `NormedSpace.exp adA B = NormedSpace.exp A * B * NormedSpace.exp (-A)` by zero derivative of
  -- `F(t) := exp(-t A) * (exp(t adA) B) * exp(t A)`.
  let F : ℝ → X →L[ℝ] X := fun t =>
    NormedSpace.exp ((-t) • A) * (NormedSpace.exp (t • adA) B) * NormedSpace.exp (t • A)
  have hderiv_exp : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (M : E →L[ℝ] E) (t : ℝ),
      HasDerivAt (fun s : ℝ => NormedSpace.exp (s • M)) (M * NormedSpace.exp (t • M)) t := by
    intro E _ _ _ M t
    exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) (x := M) (t := t)
  have hderiv_F : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • A))
        ((-A) * NormedSpace.exp ((-t) • A)) t := by
      have h := hderiv_exp X (-A) t
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · dsimp only; rw [smul_neg, neg_smul]
      · rw [smul_neg, neg_smul]
    have hd2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • adA) B)
        (opBracket A (NormedSpace.exp (t • adA) B)) t := by
      have h := (ContinuousLinearMap.apply ℝ (X →L[ℝ] X) B).hasFDerivAt.comp_hasDerivAt t
        (hderiv_exp (X →L[ℝ] X) adA t)
      exact h
    have hd3 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A))
        (A * NormedSpace.exp (t • A)) t := hderiv_exp X A t
    have hcomp1 := hd1.clm_comp hd2
    have hcomp2 := hcomp1.clm_comp hd3
    refine hcomp2.congr_deriv ?_
    set Eneg := NormedSpace.exp ((-t) • A)
    set Epos := NormedSpace.exp (t • A)
    set Mid := NormedSpace.exp (t • adA) B
    have hcommA : A * Epos = Epos * A := by
      have h1 : Commute A (t • A) := (Commute.refl A).smul_right t
      exact h1.exp_right.eq
    change (((-A) * Eneg) * Mid + Eneg * opBracket A Mid) * Epos +
        (Eneg * Mid) * (A * Epos) = 0
    have hcommA_neg : (-A) * Eneg = Eneg * (-A) := by
      have h1 : Commute (-A) ((-t) • A) := ((Commute.refl A).neg_left).smul_right (-t)
      exact h1.exp_right.eq
    rw [hcommA_neg]
    simp only [opBracket]
    noncomm_ring
  have hconst : F 1 = F 0 := is_const_of_deriv_eq_zero (fun t => (hderiv_F t).differentiableAt)
    (fun t => (hderiv_F t).deriv) 1 0
  have hF0 : F 0 = B := by
    dsimp only [F]
    have h0 : (0 : ℝ) • adA = 0 := zero_smul ℝ adA
    rw [h0, neg_zero, zero_smul, NormedSpace.exp_zero, NormedSpace.exp_zero, one_mul, mul_one]
    rfl
  have hF1 : F 1 = NormedSpace.exp (-A) * (NormedSpace.exp adA B) * NormedSpace.exp A := by
    simp [F]
  rw [hF0, hF1] at hconst
  have heq : NormedSpace.exp adA B = NormedSpace.exp A * B * NormedSpace.exp (-A) := by
    calc NormedSpace.exp adA B
        = (NormedSpace.exp A * NormedSpace.exp (-A)) * (NormedSpace.exp adA B) *
            (NormedSpace.exp A * NormedSpace.exp (-A)) := by
            rw [exp_mul_exp_neg_clm, one_mul, mul_one]
      _ = NormedSpace.exp A * (NormedSpace.exp (-A) * (NormedSpace.exp adA B) *
            NormedSpace.exp A) * NormedSpace.exp (-A) := by simp only [mul_assoc]
      _ = NormedSpace.exp A * B * NormedSpace.exp (-A) := by rw [hconst]
  rwa [heq] at hHas

/-- Every norm-closed Lie subalgebra `g ⊆ Z(X)` is normalized by `expGroup g`. -/
theorem expGroup_conj_mem {g : Set (X →L[ℝ] X)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    {T : X ≃ₗᵢ[ℝ] X} (hT : T ∈ expGroup g hg_skew) {B : X →L[ℝ] X} (hB : B ∈ g) :
    (T : X →L[ℝ] X) * B * (T.symm : X →L[ℝ] X) ∈ g := by
  have hgen : ∀ A ∈ g, ∀ S ∈ g, NormedSpace.exp A * S * NormedSpace.exp (-A) ∈ g := by
    intro A hA S hS
    have hHas := hasSum_exp_conj_adIter A S
    refine hg_lie.1.mem_of_tendsto hHas.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
    induction N with
    | zero => simpa using hg_lie.2.1
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact hg_lie.2.2.1 _ ih _ (hg_lie.2.2.2.1 _ _ (adIter_mem_of_lie hg_lie hA hS N))
  suffices hboth : ∀ S ∈ g,
      (T : X →L[ℝ] X) * S * (T.symm : X →L[ℝ] X) ∈ g ∧
      (T.symm : X →L[ℝ] X) * S * (T : X →L[ℝ] X) ∈ g from (hboth B hB).1
  induction hT using Subgroup.closure_induction with
  | mem U hU =>
    obtain ⟨A, hAg, rfl⟩ := hU
    have hsym : ((expIso (hg_skew A hAg)).symm : X →L[ℝ] X) = NormedSpace.exp (-A) := by ext y; rfl
    intro S hS
    rw [coe_expIso, hsym]
    refine ⟨hgen A hAg S hS, ?_⟩
    have hnegA : -A ∈ g := by
      have := hg_lie.2.2.2.1 (-1 : ℝ) A hAg; simpa using this
    simpa [neg_neg] using hgen (-A) hnegA S hS
  | one =>
    intro S hS
    refine ⟨?_, ?_⟩ <;> convert hS using 1 <;> ext x <;> rfl
  | mul U V _ _ ihU ihV =>
    intro S hS
    constructor
    · have h1 : ((U * V : X ≃ₗᵢ[ℝ] X) : X →L[ℝ] X) * S * (((U * V : X ≃ₗᵢ[ℝ] X).symm) : X →L[ℝ] X) =
          (U : X →L[ℝ] X) * ((V : X →L[ℝ] X) * S * (V.symm : X →L[ℝ] X)) * (U.symm : X →L[ℝ] X) := by
        rw [LinearIsometryEquiv.mul_def]; ext x; rfl
      rw [h1]; exact (ihU _ (ihV S hS).1).1
    · have h1 : (((U * V : X ≃ₗᵢ[ℝ] X).symm) : X →L[ℝ] X) * S * ((U * V : X ≃ₗᵢ[ℝ] X) : X →L[ℝ] X) =
          (V.symm : X →L[ℝ] X) * ((U.symm : X →L[ℝ] X) * S * (U : X →L[ℝ] X)) * (V : X →L[ℝ] X) := by
        rw [LinearIsometryEquiv.mul_def]; ext x; rfl
      rw [h1]; exact (ihV _ (ihU S hS).2).2
  | inv U _ ihU =>
    intro S hS
    exact ⟨(ihU S hS).2, (ihU S hS).1⟩

/-- Every Hilbertian real Banach space is reflexive. -/
theorem reflexive_of_equiv_hilbert
    {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : E ≃L[ℝ] H) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro Φ
  -- Pull `Φ` along `e` to a functional on `H` via `InnerProductSpace.toDual ℝ H`.
  let toDualH := InnerProductSpace.toDual ℝ H
  let ψ : StrongDual ℝ H :=
    { toLinearMap :=
        { toFun := fun h => Φ ((toDualH h).comp e.toContinuousLinearMap)
          map_add' := fun h₁ h₂ => by
            have heq : (toDualH (h₁ + h₂)).comp e.toContinuousLinearMap =
                (toDualH h₁).comp e.toContinuousLinearMap +
                  (toDualH h₂).comp e.toContinuousLinearMap := by
              ext x; simp [map_add]
            rw [heq, map_add]
          map_smul' := fun c h => by
            have heq : (toDualH (c • h)).comp e.toContinuousLinearMap =
                c • ((toDualH h).comp e.toContinuousLinearMap) := by
              ext x; simp [map_smul]
            rw [heq, map_smul]; rfl }
      cont := by
        have hc : Continuous fun h : H => (toDualH h).comp e.toContinuousLinearMap :=
          toDualH.continuous.clm_comp continuous_const
        exact Φ.continuous.comp hc }
  let h₀ : H := toDualH.symm ψ
  refine ⟨e.symm h₀, ?_⟩
  ext f
  change f (e.symm h₀) = Φ f
  let g : StrongDual ℝ H := f.comp e.symm.toContinuousLinearMap
  let h : H := toDualH.symm g
  have hf_eq : f = (toDualH h).comp e.toContinuousLinearMap := by
    ext x
    have hgh : toDualH h = g := toDualH.apply_symm_apply g
    rw [ContinuousLinearMap.comp_apply, hgh]
    simp [g]
  rw [hf_eq]
  change (toDualH h) (e (e.symm h₀)) = Φ ((toDualH h).comp e.toContinuousLinearMap)
  rw [e.apply_symm_apply]
  change ⟪h, h₀⟫_ℝ = ψ h
  rw [real_inner_comm]
  change (toDualH h₀) h = ψ h
  simp [h₀]

/-- Every finite-dimensional subspace `K` of a real normed space `E` is the range of a bounded
linear projection `P : E →L[ℝ] E`. -/
theorem exists_closed_proj_of_finiteDimensional
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Submodule ℝ E) [Module.Finite ℝ K] :
    ∃ P : E →L[ℝ] E, P * P = P ∧ LinearMap.range (P : E →ₗ[ℝ] E) = K := by
  let b := Module.finBasis ℝ K
  let d := Module.finrank ℝ K
  have hext : ∀ i : Fin d, ∃ φ : StrongDual ℝ E, ∀ x : K, φ x.1 = b.repr x i := by
    intro i
    let f : K →L[ℝ] ℝ := ((Finsupp.lapply i).comp b.repr.toLinearMap).toContinuousLinearMap
    obtain ⟨φ, hφ_eq, -⟩ := exists_extension_norm_eq K f
    exact ⟨φ, fun x => hφ_eq x⟩
  choose φ hφ using hext
  let P : E →L[ℝ] E := ∑ i : Fin d, (φ i).smulRight (b i).1
  have hP_on : ∀ x : K, P x.1 = x.1 := fun x => by
    have h1 : P x.1 = ∑ i : Fin d, (b.repr x i) • (b i).1 := by
      simp [P, hφ]
    rw [h1]
    conv_rhs => rw [← b.sum_repr x]
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    rfl
  have hP_mem : ∀ x : E, P x ∈ K := fun x => by
    simp only [P, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    exact Submodule.sum_mem K fun i _ => Submodule.smul_mem K _ (b i).2
  refine ⟨P, ?_, ?_⟩
  · ext x; exact hP_on ⟨P x, hP_mem x⟩
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact hP_mem x
    · intro x hx; exact ⟨x, hP_on ⟨x, hx⟩⟩

set_option maxHeartbeats 800000 in
/-- **Lorch mean-ergodic commuting lift:** inside a reflexive norm-closed Lie subalgebra
`g ⊆ Z(X)`, given the Lorch theorem and `K₀, S ∈ g` with `K₀ x = K₀ v = 0` and `S x = v`, `S` can be
averaged into `S' ∈ g` commuting with `K₀` with `S' x = v` and `‖S'‖ ≤ ‖S‖`. -/
theorem mean_ergodic_commutant_lift
    {g : Set (X →L[ℝ] X)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (lieSubmodule g hg_lie)))
    (hLorch : LorchReflexiveMeanErgodic.{u})
    {K₀ S : X →L[ℝ] X} (hK₀ : K₀ ∈ g) (hS : S ∈ g)
    {x v : X} (hK₀x : K₀ x = 0) (hK₀v : K₀ v = 0) (hSx : S x = v) :
    ∃ S' ∈ g, opBracket K₀ S' = 0 ∧ S' x = v ∧ ‖S'‖ ≤ ‖S‖ := by
  let L := lieSubmodule g hg_lie
  have : CompleteSpace L := hg_lie.1.completeSpace_coe
  set t : ℝ := 1 / (4 * ‖K₀‖ + 1)
  have ht_pos : 0 < t := by positivity
  let U : X ≃ₗᵢ[ℝ] X := expIso (isExpSkewHermitian_smul t (hg_skew K₀ hK₀))
  have hU_mem : U ∈ expGroup g hg_skew :=
    expIso_mem_expGroup hg_skew (hg_lie.2.2.2.1 t K₀ hK₀)
  let T : L →L[ℝ] L :=
    LinearMap.mkContinuous
      { toFun := fun A => ⟨(U : X →L[ℝ] X) * A.1 * (U.symm : X →L[ℝ] X),
          expGroup_conj_mem hg_lie hg_skew hU_mem A.2⟩
        map_add' := fun A B => Subtype.ext (by simp only [Submodule.coe_add, add_mul, mul_add, mul_assoc])
        map_smul' := fun c A => Subtype.ext (by simp) }
      1 fun A => by
        rw [one_mul]
        change ‖(U : X →L[ℝ] X) * A.1 * (U.symm : X →L[ℝ] X)‖ ≤ ‖A.1‖
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
        change ‖U (A.1 (U.symm y))‖ ≤ ‖A.1‖ * ‖y‖
        rw [U.norm_map]
        exact (A.1.le_opNorm _).trans (by rw [U.symm.norm_map])
  have hT_norm : ‖T‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hT_pow : ∀ n : ℕ, ‖T ^ n‖ ≤ 1 := fun n =>
    (BanachUltrapower.norm_clm_pow_le T zero_le_one hT_norm n).trans (by simp)
  obtain ⟨S'L, hlim⟩ := hLorch L hrefl T ⟨1, hT_pow⟩ ⟨S, hS⟩
  have hT_fix : T S'L = S'L := by
    let avg : ℕ → L := fun n => ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), (T ^ k) ⟨S, hS⟩
    have hdiff : ∀ n : ℕ, T (avg n) - avg n =
        ((n : ℝ) + 1)⁻¹ • ((T ^ (n + 1)) ⟨S, hS⟩ - ⟨S, hS⟩) := fun n => by
      dsimp only [avg]
      rw [map_smul, map_sum, ← smul_sub]
      congr 1
      have hshift : ∑ k ∈ Finset.range (n + 1), T ((T ^ k) ⟨S, hS⟩) =
          ∑ k ∈ Finset.range (n + 1), (T ^ (k + 1)) ⟨S, hS⟩ :=
        Finset.sum_congr rfl fun k _ => by rw [pow_succ', mul_apply_eq_comp]
      rw [hshift, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [pow_zero, one_apply_eq_self]
      abel
    have hto0 : Tendsto (fun n : ℕ => T (avg n) - avg n) atTop (𝓝 (0 : L)) := by
      refine squeeze_zero_norm (a := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (2 * ‖S‖)) (fun n => ?_) ?_
      · rw [hdiff n, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hbd : ‖(T ^ (n + 1)) ⟨S, hS⟩ - ⟨S, hS⟩‖ ≤ 2 * ‖S‖ := by
          calc ‖(T ^ (n + 1)) ⟨S, hS⟩ - ⟨S, hS⟩‖
              ≤ ‖(T ^ (n + 1)) ⟨S, hS⟩‖ + ‖(⟨S, hS⟩ : L)‖ := norm_sub_le _ _
            _ ≤ 1 * ‖S‖ + ‖S‖ := add_le_add (((T ^ (n + 1)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hT_pow (n + 1)) (norm_nonneg _))) le_rfl
            _ = 2 * ‖S‖ := by ring
        exact mul_le_mul_of_nonneg_left hbd (by positivity)
      · have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using hinv.mul_const (2 * ‖S‖)
    have htoT : Tendsto (fun n : ℕ => T (avg n) - avg n) atTop (𝓝 (T S'L - S'L)) :=
      (T.continuous.tendsto S'L |>.comp hlim).sub hlim
    exact sub_eq_zero.1 (tendsto_nhds_unique htoT hto0)
  -- Show `T S'L = S'L` implies `opBracket K₀ S'L.1 = 0` via `exp(t ad K₀) - 1 = t ad K₀ * (1 + R)`!
  have hcomm : opBracket K₀ S'L.1 = 0 := by
    let D : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
      LinearMap.mkContinuous
        { toFun := fun A => opBracket (t • K₀) A
          map_add' := fun A B => by ext y; simp [opBracket, map_add]; abel
          map_smul' := fun c A => by
            ext y; simp [opBracket, smul_sub]; exact smul_comm t c (A (K₀ y)) }
        (2 * t * ‖K₀‖) fun A => by
          change ‖(t • K₀) * A - A * (t • K₀)‖ ≤ (2 * t * ‖K₀‖) * ‖A‖
          calc ‖(t • K₀) * A - A * (t • K₀)‖
              ≤ ‖(t • K₀) * A‖ + ‖A * (t • K₀)‖ := norm_sub_le _ _
            _ ≤ ‖t • K₀‖ * ‖A‖ + ‖A‖ * ‖t • K₀‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
            _ = (2 * t * ‖K₀‖) * ‖A‖ := by
                rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; ring
    have hD_norm : ‖D‖ ≤ 1 / 2 := by
      refine (LinearMap.mkContinuous_norm_le _ (by positivity) _).trans ?_
      dsimp only [t]
      rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [norm_nonneg K₀]
    -- `exp(D) S'L.1 = S'L.1`.
    have hexp_fix : NormedSpace.exp D S'L.1 = S'L.1 := by
      have hHas1 := hasSum_exp_conj_adIter (t • K₀) S'L.1
      have hHas2 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • adIter (t • K₀) k S'L.1)
          (NormedSpace.exp D S'L.1) := by
        have hpow : ∀ k : ℕ, (D ^ k) S'L.1 = adIter (t • K₀) k S'L.1 := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih]; rfl
        have h : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • D ^ k) (NormedSpace.exp D) :=
          NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) D
        exact (h.map (AddMonoidHom.mk' (fun F : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) => F S'L.1) (fun _ _ => rfl))
          (ContinuousLinearMap.apply ℝ (X →L[ℝ] X) S'L.1).continuous).congr_fun fun k => by
            change ((k.factorial : ℝ)⁻¹) • adIter (t • K₀) k S'L.1 = ((k.factorial : ℝ)⁻¹) • (D ^ k) S'L.1
            rw [hpow k]
      have hconj_eq : NormedSpace.exp (t • K₀) * S'L.1 * NormedSpace.exp (-(t • K₀)) = S'L.1 := by
        have h1 : (U : X →L[ℝ] X) * S'L.1 * (U.symm : X →L[ℝ] X) = S'L.1 :=
          congrArg Subtype.val hT_fix
        have hUsym : (U.symm : X →L[ℝ] X) = NormedSpace.exp (-(t • K₀)) := by ext y; rfl
        rw [hUsym] at h1
        simpa [U, coe_expIso] using h1
      rw [hconj_eq] at hHas1
      exact hHas2.unique hHas1
    -- Define `R := ∑'_{k=0}^∞ ((k + 2)!)⁻¹ • D^(k + 1)` so `exp(D) - 1 = (1 + R) * D` and `‖R‖ < 1`.
    have hsummR_norm : Summable (fun k : ℕ => ‖(((k + 2).factorial : ℝ)⁻¹) • D ^ (k + 1)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_two).comp_injective Nat.succ_injective)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hfac : (((k + 2).factorial : ℝ)⁻¹) ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        exact_mod_cast Nat.factorial_pos (k + 2)
      calc (((k + 2).factorial : ℝ)⁻¹) * ‖D ^ (k + 1)‖
          ≤ 1 * (1 / 2 : ℝ) ^ (k + 1) :=
            mul_le_mul hfac (BanachUltrapower.norm_clm_pow_le D (by norm_num) hD_norm (k + 1))
              (norm_nonneg _) zero_le_one
        _ = (1 / 2 : ℝ) ^ (k + 1) := one_mul _
    have hsummR : Summable (fun k : ℕ => (((k + 2).factorial : ℝ)⁻¹) • D ^ (k + 1)) :=
      hsummR_norm.of_norm
    let R := ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹) • D ^ (k + 1)
    have hR_norm : ‖R‖ < 1 := by
      have hle : ‖R‖ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) := by
        have hsumm_g : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 2)) :=
          (summable_geometric_two).comp_injective fun _ _ h => by omega
        refine (norm_tsum_le_tsum_norm hsummR_norm).trans ?_
        refine Summable.tsum_le_tsum (fun k => ?_) hsummR_norm hsumm_g
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hfac : (((k + 2).factorial : ℝ)⁻¹) ≤ 1 / 2 := by
          have h2 : (2 : ℕ) ≤ (k + 2).factorial := by
            calc 2 = Nat.factorial 2 := rfl
              _ ≤ (k + 2).factorial := Nat.factorial_le (by omega)
          have h2r : (2 : ℝ) ≤ ((k + 2).factorial : ℝ) := by exact_mod_cast h2
          rw [one_div]; exact inv_anti₀ (by norm_num) h2r
        calc (((k + 2).factorial : ℝ)⁻¹) * ‖D ^ (k + 1)‖
            ≤ (1 / 2) * (1 / 2 : ℝ) ^ (k + 1) :=
              mul_le_mul hfac (BanachUltrapower.norm_clm_pow_le D (by norm_num) hD_norm (k + 1))
                (norm_nonneg _) (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 2) := by ring
      have hgeom : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) = 1 / 2 := by
        have h1 : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 2)) = fun k => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k :=
          funext fun k => by rw [pow_add]; ring
        rw [h1, tsum_mul_left, tsum_geometric_two]; norm_num
      linarith
    have hfact : NormedSpace.exp D - 1 = (1 + R) * D := by
      have hHasExp : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • D ^ n) (NormedSpace.exp D) := by
        simpa [NormedSpace.expSeries_apply_eq] using
          NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) D
      have hsplit1 := hHasExp.summable.sum_add_tsum_nat_add 2
      rw [hHasExp.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one] at hsplit1
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
        Nat.factorial_one, pow_one] at hsplit1
      have hRD : R * D = ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹) • D ^ (k + 2) := by
        have hmul : HasSum (fun k : ℕ => ((((k + 2).factorial : ℝ)⁻¹) • D ^ (k + 1)) * D) (R * D) :=
          hsummR.hasSum.mul_right D
        refine hmul.tsum_eq.symm.trans (tsum_congr fun k => ?_)
        apply ContinuousLinearMap.ext; intro S
        simp only [mul_apply_eq_comp, smul_apply]
        congr 1
      rw [add_mul, one_mul, hRD]
      have : NormedSpace.exp D = 1 + D + ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹) • D ^ (k + 2) :=
        hsplit1.symm
      rw [this]; abel
    have hunit : IsUnit (1 + R) := by
      have h1 : 1 + R = 1 - (-R) := by abel
      rw [h1]
      exact isUnit_one_sub_of_norm_lt_one (by rwa [norm_neg])
    have hDS : ((1 + R) * D) S'L.1 = 0 := by
      rw [← hfact, sub_apply, one_apply_eq_self, hexp_fix, sub_self]
    obtain ⟨W, hW⟩ := hunit
    have hD0 : D S'L.1 = 0 := by
      have h1 : (W⁻¹ : (_ →L[ℝ] _)ˣ).val (((1 + R) * D) S'L.1) = 0 := by rw [hDS, map_zero]
      rw [← hW] at h1
      change (((W⁻¹ : (_ →L[ℝ] _)ˣ).val * W.val) * D) S'L.1 = 0 at h1
      rwa [Units.inv_mul, one_mul] at h1
    have hsm : t • opBracket K₀ S'L.1 = 0 := by
      simpa [D, opBracket, smul_mul_assoc, mul_smul_comm, smul_sub] using hD0
    exact (smul_eq_zero.1 hsm).resolve_left ht_pos.ne'
  -- Show `S'L.1 x = v` and `‖S'L.1‖ ≤ ‖S‖`.
  have hU_fix : ∀ w : X, K₀ w = 0 → U w = w ∧ U.symm w = w := by
    intro w hw
    have hexp_fix : ∀ s : ℝ, NormedSpace.exp (s • K₀) w = w := fun s => by
      have hHas := (by simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (s • K₀) :
        HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (s • K₀) ^ k) (NormedSpace.exp (s • K₀)))
      have h1 := hHas.map (AddMonoidHom.mk' (fun A : X →L[ℝ] X => A w) (fun _ _ => rfl))
        (ContinuousLinearMap.apply ℝ X w).continuous
      have hterm : ∀ k : ℕ, (((k.factorial : ℝ)⁻¹) • (s • K₀) ^ k) w = if k = 0 then w else 0 := by
        intro k; cases k with
        | zero => simp
        | succ k =>
          rw [ite_eq_right (Nat.succ_ne_zero k), smul_apply, pow_succ,
            mul_apply_eq_comp, smul_apply, hw, smul_zero, map_zero,
            smul_zero]
      have h0 : HasSum (fun k : ℕ => if k = 0 then w else 0) w := hasSum_ite_eq 0 w
      exact h1.unique (h0.congr_fun fun k => hterm k)
    exact ⟨hexp_fix t, by
      change NormedSpace.exp (-(t • K₀)) w = w
      rw [← neg_smul]; exact hexp_fix (-t)⟩
  have hTk_x : ∀ k : ℕ, ((T ^ k) ⟨S, hS⟩).1 x = v := by
    intro k
    induction k with
    | zero => simpa using hSx
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change U (((T ^ k) ⟨S, hS⟩).1 (U.symm x)) = v
      rw [(hU_fix x hK₀x).2, ih, (hU_fix v hK₀v).1]
  have hS'x : S'L.1 x = v := by
    have hev : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), (T ^ k) ⟨S, hS⟩).1 x)
        atTop (𝓝 (S'L.1 x)) :=
      ((ContinuousLinearMap.apply ℝ X x).continuous.tendsto S'L.1).comp
        ((continuous_subtype_val.tendsto S'L).comp hlim)
    have hconst : ∀ n : ℕ, (((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), (T ^ k) ⟨S, hS⟩).1 x = v := by
      intro n
      have hsum : (∑ k ∈ Finset.range (n + 1), (T ^ k) ⟨S, hS⟩).1 x = ((n : ℝ) + 1) • v := by
        have h1 : (∑ k ∈ Finset.range (n + 1), (T ^ k) ⟨S, hS⟩).1 =
            ∑ k ∈ Finset.range (n + 1), ((T ^ k) ⟨S, hS⟩).1 :=
          AddSubmonoidClass.coe_finsetSum _ _
        rw [h1, FunLike.coe_sum, Finset.sum_apply]
        simp only [hTk_x, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
        push_cast; rfl
      change ((n : ℝ) + 1)⁻¹ • (∑ k ∈ Finset.range (n + 1), (T ^ k) ⟨S, hS⟩).1 x = v
      rw [hsum, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    exact tendsto_nhds_unique hev (tendsto_const_nhds.congr fun n => (hconst n).symm)
  have hS'norm : ‖S'L.1‖ ≤ ‖S‖ := by
    refine le_of_tendsto hlim.norm (Eventually.of_forall fun n => ?_)
    change ‖((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), (T ^ k) ⟨S, hS⟩‖ ≤ ‖S‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsum_le : ‖∑ k ∈ Finset.range (n + 1), (T ^ k) ⟨S, hS⟩‖ ≤ ((n : ℝ) + 1) * ‖S‖ := by
      calc ‖∑ k ∈ Finset.range (n + 1), (T ^ k) ⟨S, hS⟩‖
          ≤ ∑ k ∈ Finset.range (n + 1), ‖(T ^ k) ⟨S, hS⟩‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (n + 1), ‖S‖ := Finset.sum_le_sum fun k _ =>
            ((T ^ k).le_opNorm _).trans (by
              have := mul_le_mul_of_nonneg_right (hT_pow k) (norm_nonneg (⟨S, hS⟩ : L))
              simpa using this)
        _ = ((n : ℝ) + 1) * ‖S‖ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    calc ((n : ℝ) + 1)⁻¹ * ‖∑ k ∈ Finset.range (n + 1), (T ^ k) ⟨S, hS⟩‖
        ≤ ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * ‖S‖) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ‖S‖ := by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact ⟨S'L.1, S'L.2, hcomm, hS'x, hS'norm⟩

end BasicHelpers

section FiniteDimClassification

/-- A symmetric positive-definite real bilinear form on a real vector space `E`. -/
structure PosDefForm (E : Type u) [AddCommGroup E] [Module ℝ E] where
  form : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  symm : ∀ x y : E, form x y = form y x
  pos : ∀ x : E, x ≠ 0 → 0 < form x x

/-- `E` equipped with the real inner product space structure induced by a `PosDefForm`. -/
structure FormHilb {E : Type u} [AddCommGroup E] [Module ℝ E] (F : PosDefForm E) : Type u where
  val : E

namespace FormHilb

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {F : PosDefForm E}

@[ext] theorem ext {x y : FormHilb F} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : Zero (FormHilb F) := ⟨⟨0⟩⟩
instance : Add (FormHilb F) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (FormHilb F) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (FormHilb F) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℝ (FormHilb F) := ⟨fun c x => ⟨c • x.val⟩⟩

instance : AddCommGroup (FormHilb F) where
  add_assoc := fun a b c => ext (add_assoc _ _ _)
  zero_add := fun a => ext (zero_add _)
  add_zero := fun a => ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := fun a => ext (neg_add_cancel _)
  add_comm := fun a b => ext (add_comm _ _)
  sub_eq_add_neg := fun a b => ext (sub_eq_add_neg _ _)

instance : Module ℝ (FormHilb F) where
  one_smul := fun _ => ext (one_smul ℝ _)
  mul_smul := fun r s _ => ext (mul_smul r s _)
  smul_zero := fun r => ext (smul_zero r)
  smul_add := fun r _ _ => ext (smul_add r _ _)
  add_smul := fun r s _ => ext (add_smul r s _)
  zero_smul := fun _ => ext (zero_smul ℝ _)

@[instance_reducible] noncomputable def core (F : PosDefForm E) : InnerProductSpace.Core ℝ (FormHilb F) where
  inner x y := F.form x.val y.val
  conj_inner_symm x y := by simpa using F.symm y.val x.val
  re_inner_nonneg x := by
    by_cases hx : x.val = 0
    · change 0 ≤ F.form x.val x.val; simp [hx]
    · exact (F.pos x.val hx).le
  add_left x y z := by change F.form (x.val + y.val) z.val = _; simp
  smul_left x y r := by change F.form (r • x.val) y.val = _; simp
  definite x hx := by
    by_contra hne
    have hval : x.val ≠ 0 := fun h => hne (ext h)
    have hpos := F.pos x.val hval
    have h0 : F.form x.val x.val = 0 := hx
    linarith

noncomputable instance : NormedAddCommGroup (FormHilb F) := (core F).toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℝ (FormHilb F) := InnerProductSpace.ofCore (core F).toCore

/-- Underlying linear equivalence `FormHilb F ≃ₗ[ℝ] E`. -/
def toLinearEquiv (F : PosDefForm E) : FormHilb F ≃ₗ[ℝ] E where
  toFun := FormHilb.val
  invFun := FormHilb.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module.Finite ℝ E] : Module.Finite ℝ (FormHilb F) :=
  Module.Finite.equiv (toLinearEquiv F).symm

instance [Module.Finite ℝ E] : CompleteSpace (FormHilb F) :=
  FiniteDimensional.complete ℝ (FormHilb F)

noncomputable instance : NormedRing (FormHilb F →L[ℝ] FormHilb F) := inferInstance
noncomputable instance : IsTopologicalRing (FormHilb F →L[ℝ] FormHilb F) := inferInstance
noncomputable instance [Module.Finite ℝ E] : CompleteSpace (FormHilb F →L[ℝ] FormHilb F) :=
  inferInstance
noncomputable instance (s : Submodule ℝ (FormHilb F)) : NormedRing (s →L[ℝ] s) := inferInstance
noncomputable instance (s : Submodule ℝ (FormHilb F)) : IsTopologicalRing (s →L[ℝ] s) := inferInstance
noncomputable instance [Module.Finite ℝ E] (s : Submodule ℝ (FormHilb F)) : CompleteSpace (s →L[ℝ] s) := by
  have : CompleteSpace s := FiniteDimensional.complete ℝ s
  infer_instance

end FormHilb

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem w2bInf_selfAdjoint_I_smul_opC
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {op : H →L[ℝ] H} (hop : op† = -op) :
    (Complex.I • Hc.opC op)† = Complex.I • Hc.opC op := by
  have h := Hc.selfAdjoint_neg_I_smul_opC hop
  have h1 : Complex.I • Hc.opC op = -((-Complex.I) • Hc.opC op) := by rw [neg_smul, neg_neg]
  rw [h1, map_neg, h]

private theorem w2bInf_bracket_I_smul_opC
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b c : H →L[ℝ] H} (hab : opBracket a b = (2 : ℝ) • c) :
    (Complex.I • Hc.opC a) * (Complex.I • Hc.opC b) -
      (Complex.I • Hc.opC b) * (Complex.I • Hc.opC a) =
      ((2 : ℂ) * Complex.I) • (Complex.I • Hc.opC c) := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, ← Hc.opC_mul]
  have h1 : -Hc.opC (a * b) - -Hc.opC (b * a) = -Hc.opC (opBracket a b) := by
    apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [opBracket, Hc.opC] <;> abel
  rw [h1, hab, Hc.opC_smul]
  have hc2 : (2 : ℂ) * Complex.I * Complex.I = -(2 : ℂ) := by
    calc (2 : ℂ) * Complex.I * Complex.I = 2 * (Complex.I * Complex.I) := by ring
      _ = -2 := by rw [Complex.I_mul_I]; ring
  rw [hc2, neg_smul]; rfl

private theorem w2bInf_casimir_I_smul_opC
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (a b c : H →L[ℝ] H) :
    (Complex.I • Hc.opC a) * (Complex.I • Hc.opC a) +
      (Complex.I • Hc.opC b) * (Complex.I • Hc.opC b) +
      (Complex.I • Hc.opC c) * (Complex.I • Hc.opC c) =
      Hc.opC (su2Casimir a b c) := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, ← Hc.opC_mul]
  apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [su2Casimir, Hc.opC] <;> abel

private noncomputable def finAdL {k : Set (X →L[ℝ] X)} (hk_lie : IsNormClosedLieSubalgebra k) :
    lieSubmodule k hk_lie →ₗ[ℝ] (lieSubmodule k hk_lie →ₗ[ℝ] lieSubmodule k hk_lie) :=
  { toFun := fun A =>
      { toFun := fun B => ⟨opBracket A.1 B.1, hk_lie.2.2.2.2 A.1 A.2 B.1 B.2⟩
        map_add' := fun B₁ B₂ => Subtype.ext (by ext y; simp [opBracket, map_add]; abel)
        map_smul' := fun c B => Subtype.ext (by ext y; simp [opBracket, smul_sub]) }
    map_add' := fun A₁ A₂ => by
      ext B : 1; apply Subtype.ext; ext y; simp [opBracket, map_add]; abel
    map_smul' := fun c A => by
      ext B : 1; apply Subtype.ext; ext y; simp [opBracket, smul_sub] }

private noncomputable def finAdK {k : Set (X →L[ℝ] X)} (hk_lie : IsNormClosedLieSubalgebra k)
    [Module.Finite ℝ (lieSubmodule k hk_lie)]
    (FKill : PosDefForm (lieSubmodule k hk_lie)) (A : FormHilb FKill) :
    FormHilb FKill →L[ℝ] FormHilb FKill :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => ⟨finAdL hk_lie A.val B.val⟩
      map_add' := fun _ _ => FormHilb.ext (map_add (finAdL hk_lie A.val) _ _)
      map_smul' := fun c _ => FormHilb.ext (map_smul (finAdL hk_lie A.val) c _) }

private lemma w2bInf_odd_casimir_all_weights
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    (A₁ A₂ A₃ : H →L[ℂ] H)
    (hA1_sa : A₁† = A₁) (hA2_sa : A₂† = A₂) (hA3_sa : A₃† = A₃)
    (hbr12 : A₁ * A₂ - A₂ * A₁ = ((2 : ℂ) * Complex.I) • A₃)
    (hbr23 : A₂ * A₃ - A₃ * A₂ = ((2 : ℂ) * Complex.I) • A₁)
    (hbr31 : A₃ * A₁ - A₁ * A₃ = ((2 : ℂ) * Complex.I) • A₂)
    (m : ℕ)
    (hCas : A₁ * A₁ + A₂ * A₂ + A₃ * A₃ =
      (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : H →L[ℂ] H))
    (z₀ : H) (hz₀_ne : z₀ ≠ 0) :
    ∀ i : Fin (m + 1), ∃ v : H, v ≠ 0 ∧
      A₃ v = ((((m : ℝ) - 2 * (i : ℝ)) : ℝ) : ℂ) • v := by
  obtain ⟨Q, -, hQsum, hQeig⟩ := su2_weight_decomp_of_casimir hSpec A₁ A₂ A₃
    hA1_sa hA2_sa hA3_sa hbr12 hbr23 hbr31 m hCas
  let Ep : H →L[ℂ] H := A₁ + Complex.I • A₂
  let Em : H →L[ℂ] H := A₁ - Complex.I • A₂
  have hEp_adj : Ep† = Em := by
    dsimp [Ep, Em]
    rw [map_add, LinearIsometryEquiv.map_smulₛₗ, hA1_sa, hA2_sa, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hEm_adj : Em† = Ep := by
    dsimp [Ep, Em]
    rw [map_sub, LinearIsometryEquiv.map_smulₛₗ, hA1_sa, hA2_sa, Complex.conj_I, neg_smul, sub_neg_eq_add]
  have hA3_Ep : A₃ * Ep - Ep * A₃ = (2 : ℂ) • Ep := by
    have h1 : A₃ * A₂ - A₂ * A₃ = -(((2 : ℂ) * Complex.I) • A₁) := by rw [← hbr23]; abel
    calc A₃ * (A₁ + Complex.I • A₂) - (A₁ + Complex.I • A₂) * A₃
        = (A₃ * A₁ - A₁ * A₃) + Complex.I • (A₃ * A₂ - A₂ * A₃) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module
      _ = ((2 : ℂ) * Complex.I) • A₂ + Complex.I • (-(((2 : ℂ) * Complex.I) • A₁)) := by
            rw [hbr31, h1]
      _ = (2 : ℂ) • (A₁ + Complex.I • A₂) := by
            simp only [smul_neg, smul_smul, smul_add]
            have hc1 : -(Complex.I * (2 * Complex.I)) = (2 : ℂ) := by
              calc -(Complex.I * (2 * Complex.I)) = -(2 * (Complex.I * Complex.I)) := by ring
                _ = 2 := by rw [Complex.I_mul_I]; ring
            rw [← neg_smul, hc1]; module
  have hA3_Em : A₃ * Em - Em * A₃ = -(2 : ℂ) • Em := by
    have h1 : A₃ * A₂ - A₂ * A₃ = -(((2 : ℂ) * Complex.I) • A₁) := by rw [← hbr23]; abel
    calc A₃ * (A₁ - Complex.I • A₂) - (A₁ - Complex.I • A₂) * A₃
        = (A₃ * A₁ - A₁ * A₃) - Complex.I • (A₃ * A₂ - A₂ * A₃) := by
            simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]; module
      _ = ((2 : ℂ) * Complex.I) • A₂ - Complex.I • (-(((2 : ℂ) * Complex.I) • A₁)) := by
            rw [hbr31, h1]
      _ = -(2 : ℂ) • (A₁ - Complex.I • A₂) := by
            simp only [smul_neg, sub_neg_eq_add, smul_smul, smul_sub, neg_smul]
            have hc1 : Complex.I * (2 * Complex.I) = -(2 : ℂ) := by
              calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
                _ = -2 := by rw [Complex.I_mul_I]; ring
            rw [hc1]; module
  have hEmEp : Em * Ep = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : H →L[ℂ] H) -
      A₃ * A₃ - (2 : ℂ) • A₃ := by
    have hcalc : Em * Ep = A₁ * A₁ + A₂ * A₂ + Complex.I • (A₁ * A₂ - A₂ * A₁) := by
      calc (A₁ - Complex.I • A₂) * (A₁ + Complex.I • A₂)
          = A₁ * A₁ + Complex.I • (A₁ * A₂) - Complex.I • (A₂ * A₁) -
              (Complex.I * Complex.I) • (A₂ * A₂) := by
              simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
        _ = A₁ * A₁ + A₂ * A₂ + Complex.I • (A₁ * A₂ - A₂ * A₁) := by
              rw [Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, smul_sub]; abel
    rw [hcalc, hbr12, smul_smul]
    have hc : Complex.I * (2 * Complex.I) = -(2 : ℂ) := by
      calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    rw [hc, neg_smul, eq_sub_of_add_eq hCas]; abel
  have hEpEm : Ep * Em = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : H →L[ℂ] H) -
      A₃ * A₃ + (2 : ℂ) • A₃ := by
    have hcalc : Ep * Em = A₁ * A₁ + A₂ * A₂ - Complex.I • (A₁ * A₂ - A₂ * A₁) := by
      calc (A₁ + Complex.I • A₂) * (A₁ - Complex.I • A₂)
          = A₁ * A₁ - Complex.I • (A₁ * A₂) + Complex.I • (A₂ * A₁) -
              (Complex.I * Complex.I) • (A₂ * A₂) := by
              simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module
        _ = A₁ * A₁ + A₂ * A₂ - Complex.I • (A₁ * A₂ - A₂ * A₁) := by
              rw [Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, smul_sub]; abel
    rw [hcalc, hbr12, smul_smul]
    have hc : Complex.I * (2 * Complex.I) = -(2 : ℂ) := by
      calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    rw [hc, neg_smul, sub_neg_eq_add, eq_sub_of_add_eq hCas]
  have hex_i : ∃ i : Fin (m + 1), Q i z₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hz₀_ne
    have h1 := DFunLike.congr_fun hQsum z₀
    simp only [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self] at h1
    rw [← h1, Finset.sum_eq_zero fun i _ => hall i]
  obtain ⟨i₀, hi₀⟩ := hex_i
  have htop_wt : ∃ v : H, v ≠ 0 ∧ A₃ v = ((m : ℝ) : ℂ) • v := by
    suffices hup : ∀ (k : ℕ) (hk : k ≤ m) (v : H), v ≠ 0 →
        A₃ v = ((((m : ℝ) - 2 * (k : ℝ)) : ℝ) : ℂ) • v →
        ∃ u : H, u ≠ 0 ∧ A₃ u = ((m : ℝ) : ℂ) • u from
      hup i₀.1 (Nat.le_of_lt_succ i₀.2) (Q i₀ z₀) hi₀ (hQeig i₀ z₀)
    intro k
    induction k with
    | zero => intro _ v hv hve; exact ⟨v, hv, by simpa using hve⟩
    | succ k ih =>
      intro hk v hv hve
      have hEp_ne : Ep v ≠ 0 := by
        intro h0
        have hsq : ‖Ep v‖ ^ 2 = (((m : ℝ) * ((m : ℝ) + 2) -
            ((m : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) ^ 2 -
            2 * ((m : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)))) * ‖v‖ ^ 2 := by
          have h1 : ‖Ep v‖ ^ 2 = RCLike.re ⟪(Em * Ep) v, v⟫_ℂ := by
            change _ = RCLike.re ⟪Em (Ep v), v⟫_ℂ
            rw [← ContinuousLinearMap.adjoint_inner_right, hEm_adj]
            simp [sq]
          rw [h1, hEmEp]
          simp only [sub_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self,
            hve, map_smul, smul_smul, inner_sub_left, inner_smul_left,
            inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v]
          simp only [map_sub, map_mul, Complex.conj_ofReal]
          have hvn : ((‖v‖ : ℂ) ^ 2).re = ‖v‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
          simp [hvn]; ring
        rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
        have hpos_c : 0 < (m : ℝ) * ((m : ℝ) + 2) -
            ((m : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) ^ 2 -
            2 * ((m : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) := by
          have hkm : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith
        have : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v‖]
        exact hv (norm_eq_zero.1 (sq_eq_zero_iff.1 this))
      have hEp_eig : A₃ (Ep v) = ((((m : ℝ) - 2 * (k : ℝ)) : ℝ) : ℂ) • (Ep v) := by
        have h1 := DFunLike.congr_fun hA3_Ep v
        simp only [sub_apply, mul_apply_eq_comp, smul_apply] at h1
        have h2 : A₃ (Ep v) = Ep (A₃ v) + (2 : ℂ) • Ep v := by
          rw [add_comm]; exact eq_add_of_sub_eq h1
        rw [h2, hve, map_smul, ← add_smul]; congr 1; push_cast; ring
      exact ih (Nat.le_of_succ_le hk) (Ep v) hEp_ne hEp_eig
  obtain ⟨vtop, hvtop_ne, hvtop_eig⟩ := htop_wt
  suffices hdn : ∀ k : ℕ, k ≤ m → ∃ v : H, v ≠ 0 ∧
      A₃ v = ((((m : ℝ) - 2 * (k : ℝ)) : ℝ) : ℂ) • v from fun i => hdn i.1 (Nat.le_of_lt_succ i.2)
  intro k
  induction k with
  | zero => intro _; exact ⟨vtop, hvtop_ne, by simpa using hvtop_eig⟩
  | succ k ih =>
    intro hk
    obtain ⟨v, hv, hve⟩ := ih (Nat.le_of_succ_le hk)
    have hEm_ne : Em v ≠ 0 := by
      intro h0
      have hsq : ‖Em v‖ ^ 2 = (((m : ℝ) * ((m : ℝ) + 2) -
          ((m : ℝ) - 2 * (k : ℝ)) ^ 2 +
          2 * ((m : ℝ) - 2 * (k : ℝ)))) * ‖v‖ ^ 2 := by
        have h1 : ‖Em v‖ ^ 2 = RCLike.re ⟪(Ep * Em) v, v⟫_ℂ := by
          change _ = RCLike.re ⟪Ep (Em v), v⟫_ℂ
          rw [← ContinuousLinearMap.adjoint_inner_right, hEp_adj]; simp [sq]
        rw [h1, hEpEm]
        simp only [add_apply, sub_apply, mul_apply_eq_comp, smul_apply,
          one_apply_eq_self, hve, map_smul, smul_smul, inner_add_left, inner_sub_left,
          inner_smul_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v]
        simp only [map_add, map_sub, map_mul, Complex.conj_ofReal]
        have hvn : ((‖v‖ : ℂ) ^ 2).re = ‖v‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
        simp [hvn]; ring
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
      have hpos_c : 0 < (m : ℝ) * ((m : ℝ) + 2) -
          ((m : ℝ) - 2 * (k : ℝ)) ^ 2 + 2 * ((m : ℝ) - 2 * (k : ℝ)) := by
        have hklt : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      have : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v‖]
      exact hv (norm_eq_zero.1 (sq_eq_zero_iff.1 this))
    have hEm_eig : A₃ (Em v) = ((((m : ℝ) - 2 * ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • (Em v) := by
      have h1 := DFunLike.congr_fun hA3_Em v
      simp only [sub_apply, mul_apply_eq_comp, neg_smul] at h1
      have h2 : A₃ (Em v) = Em (A₃ v) - (2 : ℂ) • Em v := by
        rw [sub_eq_add_neg, add_comm]; exact eq_add_of_sub_eq h1
      rw [h2, hve, map_smul, ← sub_smul]; congr 1; push_cast; ring
    exact ⟨Em v, hEm_ne, hEm_eig⟩

private lemma w2bInf_conjHc_opC_A3 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (w₃ T₂ : H →L[ℝ] H) (hanti : T₂ * w₃ = -(w₃ * T₂))
    (z : Hc H) (lam : ℝ) (hz : (Complex.I • Hc.opC w₃) z = (lam : ℂ) • z) :
    (Complex.I • Hc.opC w₃) (Hc.conjHc (Hc.opC T₂ z)) =
      (lam : ℂ) • Hc.conjHc (Hc.opC T₂ z) := by
  let A₃ : Hc H →L[ℂ] Hc H := Complex.I • Hc.opC w₃
  have hconj_A3 : ∀ q : Hc H, A₃ (Hc.conjHc q) = -(Hc.conjHc (A₃ q)) := fun q => by
    apply Hc.ext
    · change (0 : ℝ) • w₃ q.re - (1 : ℝ) • w₃ (-q.im) = -((0 : ℝ) • w₃ q.re - (1 : ℝ) • w₃ q.im)
      simp [map_neg]
    · change (1 : ℝ) • w₃ q.re + (0 : ℝ) • w₃ (-q.im) = -(-((1 : ℝ) • w₃ q.re + (0 : ℝ) • w₃ q.im))
      simp
  have hT2_A3 : ∀ q : Hc H, A₃ (Hc.opC T₂ q) = -(Hc.opC T₂ (A₃ q)) := fun q => by
    have h1 : Hc.opC w₃ * Hc.opC T₂ = -(Hc.opC T₂ * Hc.opC w₃) := by
      rw [← Hc.opC_mul, ← Hc.opC_mul]
      have hanti' : w₃ * T₂ = -(T₂ * w₃) := by rw [hanti, neg_neg]
      apply ContinuousLinearMap.ext; intro p; apply Hc.ext <;> simp [Hc.opC, hanti']
    have h2 : A₃ * Hc.opC T₂ = -(Hc.opC T₂ * A₃) := by
      change (Complex.I • Hc.opC w₃) * Hc.opC T₂ = -(Hc.opC T₂ * (Complex.I • Hc.opC w₃))
      rw [smul_mul_assoc, mul_smul_comm, h1, smul_neg]
    exact DFunLike.congr_fun h2 q
  have hconj_neg : ∀ q : Hc H, Hc.conjHc (-q) = -(Hc.conjHc q) := fun q => by
    apply Hc.ext
    · rfl
    · change -(-q.im) = -(-q.im); rfl
  change A₃ (Hc.conjHc (Hc.opC T₂ z)) = _
  rw [hconj_A3, hT2_A3, hz, map_smul (Hc.opC T₂), hconj_neg, neg_neg]
  apply Hc.ext
  · change lam • (Hc.opC T₂ z).re - (0 : ℝ) • (Hc.opC T₂ z).im =
      lam • (Hc.opC T₂ z).re - (0 : ℝ) • (-(Hc.opC T₂ z).im)
    simp
  · change -((0 : ℝ) • (Hc.opC T₂ z).re + lam • (Hc.opC T₂ z).im) =
      (0 : ℝ) • (Hc.opC T₂ z).re + lam • (-(Hc.opC T₂ z).im)
    simp [smul_neg]

private lemma w2bInf_antilinear_double_dim {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Module.Finite ℂ H] (m : ℕ)
    (A₃ : H →L[ℂ] H) (hA3_sa : A₃† = A₃)
    (Φ : H → H) (hΦ_sq : ∀ z, Φ (Φ z) = -z)
    (hΦ_smul : ∀ (c : ℂ) (z : H), Φ (c • z) = (starRingEnd ℂ c) • Φ z)
    (hΦ_A3 : ∀ (z : H) (lam : ℝ), A₃ z = (lam : ℂ) • z → A₃ (Φ z) = (lam : ℂ) • Φ z)
    (hall_wt : ∀ i : Fin (m + 1), ∃ v : H, v ≠ 0 ∧
      A₃ v = ((((m : ℝ) - 2 * (i : ℝ)) : ℝ) : ℂ) • v) :
    2 * (m + 1) ≤ Module.finrank ℂ H := by
  choose vi hvi_ne hvi_eig using hall_wt
  let vecs : Fin (m + 1) × Fin 2 → H := fun p => if p.2 = 0 then vi p.1 else Φ (vi p.1)
  have hli : LinearIndependent ℂ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpair : ∀ i : Fin (m + 1), c (i, 0) • vi i + c (i, 1) • Φ (vi i) = 0 := by
      intro i
      let ui : H := c (i, 0) • vi i + c (i, 1) • Φ (vi i)
      have hui_eig : A₃ ui = ((((m : ℝ) - 2 * (i : ℝ)) : ℝ) : ℂ) • ui := by
        simp only [ui, map_add, map_smul, hvi_eig i, hΦ_A3 (vi i) _ (hvi_eig i), smul_add]; module
      have horth : ∀ j : Fin (m + 1), j ≠ i →
          ⟪c (j, 0) • vi j + c (j, 1) • Φ (vi j), ui⟫_ℂ = 0 := by
        intro j hji
        let uj : H := c (j, 0) • vi j + c (j, 1) • Φ (vi j)
        have huj_eig : A₃ uj = ((((m : ℝ) - 2 * (j : ℝ)) : ℝ) : ℂ) • uj := by
          simp only [uj, map_add, map_smul, hvi_eig j, hΦ_A3 (vi j) _ (hvi_eig j), smul_add]; module
        have hsym : ⟪A₃ uj, ui⟫_ℂ = ⟪uj, A₃ ui⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, hA3_sa]
        rw [huj_eig, hui_eig, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
        have hne_w : ((((m : ℝ) - 2 * (j : ℝ)) : ℝ) : ℂ) ≠ ((((m : ℝ) - 2 * (i : ℝ)) : ℝ) : ℂ) := by
          intro heq
          have hre := congrArg Complex.re heq
          simp only [Complex.ofReal_re] at hre
          have : (j : ℕ) = (i : ℕ) := by exact_mod_cast (by linarith : (j : ℝ) = (i : ℝ))
          exact hji (Fin.ext this)
        have hsub : (((((m : ℝ) - 2 * (j : ℝ)) : ℝ) : ℂ) - ((((m : ℝ) - 2 * (i : ℝ)) : ℝ) : ℂ)) *
            ⟪uj, ui⟫_ℂ = 0 := by linear_combination hsym
        exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hne_w)
      have hsum_eq : ∑ p : Fin (m + 1) × Fin 2, c p • vecs p =
          ∑ j : Fin (m + 1), (c (j, 0) • vi j + c (j, 1) • Φ (vi j)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => by simp [Fin.sum_univ_two, vecs]
      rw [hsum_eq] at hc
      have hinner0 : ⟪ui, ui⟫_ℂ = 0 := by
        have h1 := congrArg (fun v => ⟪v, ui⟫_ℂ) hc
        rw [sum_inner, inner_zero_left] at h1
        rw [Finset.sum_eq_single i (fun j _ hji => horth j hji) (fun h => absurd (Finset.mem_univ i) h)] at h1
        exact h1
      exact inner_self_eq_zero.1 hinner0
    intro ⟨i, b⟩
    have hp := hpair i
    have hc1 : c (i, 1) = 0 := by
      by_contra h1
      have hΦv : Φ (vi i) = (-(c (i, 0) / c (i, 1))) • vi i := by
        have h2 : c (i, 1) • Φ (vi i) = (-c (i, 0)) • vi i := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hp
        calc Φ (vi i) = (c (i, 1))⁻¹ • (c (i, 1) • Φ (vi i)) := by rw [inv_smul_smul₀ h1]
          _ = (c (i, 1))⁻¹ • ((-c (i, 0)) • vi i) := by rw [h2]
          _ = (-(c (i, 0) / c (i, 1))) • vi i := by rw [smul_smul]; congr 1; ring
      set lam : ℂ := -(c (i, 0) / c (i, 1))
      have hsq : -(vi i) = (starRingEnd ℂ lam * lam) • vi i := by
        calc -(vi i) = Φ (Φ (vi i)) := (hΦ_sq (vi i)).symm
          _ = Φ (lam • vi i) := by rw [hΦv]
          _ = (starRingEnd ℂ lam) • Φ (vi i) := hΦ_smul lam (vi i)
          _ = (starRingEnd ℂ lam * lam) • vi i := by rw [hΦv, smul_smul]
      have hsum0 : (starRingEnd ℂ lam * lam + 1) • vi i = 0 := by
        rw [add_smul, one_smul, ← hsq, neg_add_cancel]
      have hcoeff0 : starRingEnd ℂ lam * lam + 1 = 0 := (smul_eq_zero.1 hsum0).resolve_right (hvi_ne i)
      have hre := congrArg Complex.re hcoeff0
      simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.one_re, Complex.zero_re] at hre
      nlinarith [sq_nonneg lam.re, sq_nonneg lam.im]
    fin_cases b
    · rw [hc1, zero_smul, add_zero] at hp
      exact (smul_eq_zero.1 hp).resolve_right (hvi_ne i)
    · exact hc1
  have hcard_le := hli.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard_le
  omega

omit [CompleteSpace X] in
set_option maxHeartbeats 1000000 in
private theorem finiteDim_odd_casimir_kill
    {k : Set (X →L[ℝ] X)} (hk_lie : IsNormClosedLieSubalgebra k)
    [Module.Finite ℝ (lieSubmodule k hk_lie)]
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    (FKill : PosDefForm (lieSubmodule k hk_lie))
    (e₁ e₂ e₃ : FormHilb FKill)
    (hbr12 : finAdK hk_lie FKill e₁ e₂ = (2 : ℝ) • e₃)
    (hbr23 : finAdK hk_lie FKill e₂ e₃ = (2 : ℝ) • e₁)
    (_hbr31 : finAdK hk_lie FKill e₃ e₁ = (2 : ℝ) • e₂)
    (hsu2_K : IsSU2Triple (finAdK hk_lie FKill e₁) (finAdK hk_lie FKill e₂) (finAdK hk_lie FKill e₃))
    (hs_le_W2 : Submodule.span ℝ ({e₁, e₂, e₃} : Set (FormHilb FKill)) ≤
      casimirSubspace (finAdK hk_lie FKill e₁) (finAdK hk_lie FKill e₂) (finAdK hk_lie FKill e₃) 2)
    (hsperp_dim_le4 : Module.finrank ℝ (Submodule.span ℝ ({e₁, e₂, e₃} : Set (FormHilb FKill)))ᗮ ≤ 4)
    (hexp_ad_aut : ∀ (A X₁ X₂ : FormHilb FKill) (t : ℝ),
      NormedSpace.exp (t • finAdK hk_lie FKill A) (finAdK hk_lie FKill X₁ X₂) =
        finAdK hk_lie FKill (NormedSpace.exp (t • finAdK hk_lie FKill A) X₁)
          (NormedSpace.exp (t • finAdK hk_lie FKill A) X₂))
    (hcas_orth : ∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ →
      ∀ x ∈ casimirSubspace (finAdK hk_lie FKill e₁) (finAdK hk_lie FKill e₂) (finAdK hk_lie FKill e₃) m₁,
      ∀ y ∈ casimirSubspace (finAdK hk_lie FKill e₁) (finAdK hk_lie FKill e₂) (finAdK hk_lie FKill e₃) m₂,
      ⟪x, y⟫_ℝ = 0) :
    ∀ r : ℕ, 1 ≤ r →
      casimirSubspace (finAdK hk_lie FKill e₁) (finAdK hk_lie FKill e₂) (finAdK hk_lie FKill e₃) (2 * r + 1) = ⊥ := by
  let K := FormHilb FKill
  let adK := finAdK hk_lie FKill
  let s : Submodule ℝ K := Submodule.span ℝ ({e₁, e₂, e₃} : Set K)
  intro r hr
  set m : ℕ := 2 * r + 1
  let Wm := casimirSubspace (adK e₁) (adK e₂) (adK e₃) m
  by_contra hWm_ne
  -- Every `w ∈ Wm` lies in `sᗮ` (since `Wm ⊥ casimirSubspace 2 = s`)!
  have hWm_le : Wm ≤ sᗮ := fun w hw y hy =>
    hcas_orth (show 2 ≠ m by omega) y (hs_le_W2 hy) w hw
  have hWm_dim_le4 : Module.finrank ℝ Wm ≤ 4 :=
    (Submodule.finrank_mono hWm_le).trans hsperp_dim_le4
  -- On `Hc Wm`: build `A₁, A₂, A₃` and get weight decomposition `Q : Fin (m + 1) → Hc Wm →L[ℂ] Hc Wm`.
  have : CompleteSpace Wm := FiniteDimensional.complete ℝ Wm
  have hWm_inv : ∀ (op : K →L[ℝ] K),
      su2Casimir (adK e₁) (adK e₂) (adK e₃) * op = op * su2Casimir (adK e₁) (adK e₂) (adK e₃) →
      ∀ w : Wm, op w.1 ∈ Wm := by
    intro op hop w; apply sub_eq_zero.2
    have hw : su2Casimir (adK e₁) (adK e₂) (adK e₃) w.1 = ((m : ℝ) * ((m : ℝ) + 2)) • w.1 :=
      sub_eq_zero.1 w.2
    change (su2Casimir (adK e₁) (adK e₂) (adK e₃) * op) w.1 = ((m : ℝ) * ((m : ℝ) + 2)) • op w.1
    rw [hop, mul_apply_eq_comp, hw, map_smul]
  let mkW (op : K →L[ℝ] K)
      (hop : su2Casimir (adK e₁) (adK e₂) (adK e₃) * op = op * su2Casimir (adK e₁) (adK e₂) (adK e₃)) :
      Wm →L[ℝ] Wm :=
    ((op).comp Wm.subtypeL).codRestrict Wm (fun w => hWm_inv op hop w)
  let w₁ := mkW (adK e₁) hsu2_K.casimir_comm₁
  let w₂ := mkW (adK e₂) hsu2_K.casimir_comm₂
  let w₃ := mkW (adK e₃) hsu2_K.casimir_comm₃
  have hw_skew : ∀ (op : K →L[ℝ] K) (hs : op† = -op) (hc), (mkW op hc)† = -(mkW op hc) := by
    intro op hs hc; apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℝ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x.1, op y.1⟫_ℝ = ⟪-(op x.1), y.1⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_left, hs, neg_apply]
  let A₁ : Hc Wm →L[ℂ] Hc Wm := Complex.I • Hc.opC w₁
  let A₂ : Hc Wm →L[ℂ] Hc Wm := Complex.I • Hc.opC w₂
  let A₃ : Hc Wm →L[ℂ] Hc Wm := Complex.I • Hc.opC w₃
  have hA_adj : ∀ (op : Wm →L[ℝ] Wm), op† = -op → (Complex.I • Hc.opC op)† = Complex.I • Hc.opC op :=
    fun _ hop => w2bInf_selfAdjoint_I_smul_opC hop
  have hbr_W : ∀ (a b c : K →L[ℝ] K) (ca cb cc), opBracket a b = (2 : ℝ) • c →
      (Complex.I • Hc.opC (mkW a ca)) * (Complex.I • Hc.opC (mkW b cb)) -
        (Complex.I • Hc.opC (mkW b cb)) * (Complex.I • Hc.opC (mkW a ca)) =
        ((2 : ℂ) * Complex.I) • (Complex.I • Hc.opC (mkW c cc)) := by
    intro a b c ca cb cc hab
    exact w2bInf_bracket_I_smul_opC (by
      apply ContinuousLinearMap.ext; intro x; apply Subtype.ext; exact DFunLike.congr_fun hab x.1)
  have hCas_W : A₁ * A₁ + A₂ * A₂ + A₃ * A₃ =
      (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc Wm →L[ℂ] Hc Wm) := by
    rw [show A₁ * A₁ + A₂ * A₂ + A₃ * A₃ = Hc.opC (su2Casimir w₁ w₂ w₃) from
      w2bInf_casimir_I_smul_opC w₁ w₂ w₃]
    apply ContinuousLinearMap.ext; intro z; apply Hc.ext
    · apply Subtype.ext
      have h1 : su2Casimir (adK e₁) (adK e₂) (adK e₃) z.re.1 =
          ((m : ℝ) * ((m : ℝ) + 2)) • z.re.1 := sub_eq_zero.1 z.re.2
      change su2Casimir (adK e₁) (adK e₂) (adK e₃) z.re.1 =
        (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).re • z.re.1 -
          (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).im • z.im.1
      rw [h1]; simp
    · apply Subtype.ext
      have h1 : su2Casimir (adK e₁) (adK e₂) (adK e₃) z.im.1 =
          ((m : ℝ) * ((m : ℝ) + 2)) • z.im.1 := sub_eq_zero.1 z.im.2
      change su2Casimir (adK e₁) (adK e₂) (adK e₃) z.im.1 =
        (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).im • z.re.1 +
          (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).re • z.im.1
      rw [h1]; simp
  change Wm ≠ ⊥ at hWm_ne
  rw [Submodule.ne_bot_iff] at hWm_ne
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := hWm_ne
  let z₀ : Hc Wm := ⟨⟨w₀, hw₀_mem⟩, 0⟩
  have hz₀_ne : z₀ ≠ 0 := fun h => hw₀_ne (congrArg (fun q : Hc Wm => q.re.1) h)
  have hall_wt : ∀ i : Fin (m + 1), ∃ v : Hc Wm, v ≠ 0 ∧
      A₃ v = ((((m : ℝ) - 2 * (i : ℝ)) : ℝ) : ℂ) • v :=
    w2bInf_odd_casimir_all_weights hSpec A₁ A₂ A₃
      (hA_adj w₁ (hw_skew (adK e₁) hsu2_K.skew₁ hsu2_K.casimir_comm₁))
      (hA_adj w₂ (hw_skew (adK e₂) hsu2_K.skew₂ hsu2_K.casimir_comm₂))
      (hA_adj w₃ (hw_skew (adK e₃) hsu2_K.skew₃ hsu2_K.casimir_comm₃))
      (hbr_W (adK e₁) (adK e₂) (adK e₃) hsu2_K.casimir_comm₁ hsu2_K.casimir_comm₂ hsu2_K.casimir_comm₃ hsu2_K.br₁₂)
      (hbr_W (adK e₂) (adK e₃) (adK e₁) hsu2_K.casimir_comm₂ hsu2_K.casimir_comm₃ hsu2_K.casimir_comm₁ hsu2_K.br₂₃)
      (hbr_W (adK e₃) (adK e₁) (adK e₂) hsu2_K.casimir_comm₃ hsu2_K.casimir_comm₁ hsu2_K.casimir_comm₂ hsu2_K.br₃₁)
      m hCas_W z₀ hz₀_ne
  -- Step B: Build the antilinear map `Φ(z) := Hc.conjHc (Hc.opC (exp((π/2) • w₂)) z)` on `Hc Wm`
  -- satisfying `Φ² = -1` and `A₃ (Φ z) = Φ (A₃ z)`!
  let T2 : Wm →L[ℝ] Wm := NormedSpace.exp ((Real.pi / 2) • w₂)
  have hT2_sq : T2 * T2 = -1 := by
    have hcomm : Commute ((Real.pi / 2) • w₂) ((Real.pi / 2) • w₂) := Commute.refl _
    have hpi : (Real.pi / 2) • w₂ + (Real.pi / 2) • w₂ = Real.pi • w₂ := by
      ext x; simp [← add_smul, add_halves]
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
      (by simp [NormedSpace.expSeries_radius_eq_top])
      (by simp [NormedSpace.expSeries_radius_eq_top])]
    change NormedSpace.exp ((Real.pi / 2) • w₂ + (Real.pi / 2) • w₂) = -1
    rw [hpi]
    apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
    -- `exp(π • w₂) x = exp(π • adK e₂) x.1 = (-1)^m x.1 = -x.1`!
    have hval : (NormedSpace.exp (Real.pi • w₂) x).1 = NormedSpace.exp (Real.pi • adK e₂) x.1 := by
      have hHas1 := (by simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (Real.pi • w₂) :
        HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (Real.pi • w₂) ^ n) (NormedSpace.exp (Real.pi • w₂)))
      have hHas2 := (by simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (Real.pi • adK e₂) :
        HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (Real.pi • adK e₂) ^ n) (NormedSpace.exp (Real.pi • adK e₂)))
      have h1 := hHas1.map (AddMonoidHom.mk' (fun F : Wm →L[ℝ] Wm => (F x).1) (fun _ _ => rfl))
        (continuous_subtype_val.comp (ContinuousLinearMap.apply ℝ Wm x).continuous)
      have h2 := hHas2.map (AddMonoidHom.mk' (fun F : K →L[ℝ] K => F x.1) (fun _ _ => rfl))
        (ContinuousLinearMap.apply ℝ K x.1).continuous
      refine h1.unique (h2.congr_fun fun n => ?_)
      have hpow : ∀ n : ℕ, (((Real.pi • w₂) ^ n) x).1 = ((Real.pi • adK e₂) ^ n) x.1 := fun n => by
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp,
            mul_apply_eq_comp]; change Real.pi • adK e₂ ((((Real.pi • w₂) ^ n) x).1) = _; rw [ih]; rfl
      change (n.factorial : ℝ)⁻¹ • (((Real.pi • w₂) ^ n) x).1 = (n.factorial : ℝ)⁻¹ • ((Real.pi • adK e₂) ^ n) x.1
      rw [hpow n]
    rw [hval]
    have hx_cyc : x.1 ∈ casimirSubspace (adK e₃) (adK e₁) (adK e₂) m := by
      have hcc : su2Casimir (adK e₃) (adK e₁) (adK e₂) = su2Casimir (adK e₁) (adK e₂) (adK e₃) := by
        rw [IsSU2Triple.casimir_cycle (adK e₂) (adK e₃) (adK e₁),
          IsSU2Triple.casimir_cycle (adK e₁) (adK e₂) (adK e₃)]
      show x.1 ∈ casimirSubspace (adK e₃) (adK e₁) (adK e₂) m
      rw [casimirSubspace, hcc]
      exact x.2
    have hpar := su2_exp_pi_on_casimir hSpec hsu2_K.cycle.cycle m hx_cyc
    have hm_neg : (-1 : ℝ) ^ m = -1 := by
      simp [m, pow_succ, pow_mul]
    rw [hm_neg, neg_one_smul] at hpar
    exact hpar
  have hT2_anti : T2 * w₃ = -(w₃ * T2) := by
    -- `exp((π/2) • adK e₂) (e₃) = -e₃` via differentiating `cos(2t) e₃ + sin(2t) e₁`!
    have he3_rot : NormedSpace.exp ((Real.pi / 2) • adK e₂) e₃ = -e₃ := by
      let f : ℝ → K := fun t => Real.cos (2 * t) • e₃ + Real.sin (2 * t) • e₁
      let G : ℝ → K := fun t => NormedSpace.exp ((-t) • adK e₂) (f t)
      have hderiv_G : ∀ t : ℝ, HasDerivAt G 0 t := by
        intro t
        have hExp_d : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • adK e₂))
            (NormedSpace.exp ((-t) • adK e₂) * (-adK e₂)) t := by
          have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-adK e₂) t
          refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
          · dsimp only; congr 1; ext y; simp [neg_smul, smul_neg]
          · congr 2; ext y; simp [neg_smul, smul_neg]
        have hf_d : HasDerivAt f (adK e₂ (f t)) t := by
          have hc : HasDerivAt (fun s : ℝ => Real.cos (2 * s)) (-Real.sin (2 * t) * 2) t := by
            have h := (Real.hasDerivAt_cos (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
            simpa only [Function.comp_def, id_eq, mul_one] using h
          have hs : HasDerivAt (fun s : ℝ => Real.sin (2 * s)) (Real.cos (2 * t) * 2) t := by
            have h := (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
            simpa only [Function.comp_def, id_eq, mul_one] using h
          have hsum := (hc.smul_const e₃).add (hs.smul_const e₁)
          refine hsum.congr_deriv ?_
          have h21 : adK e₂ e₁ = (-2 : ℝ) • e₃ := by
            have : adK e₂ e₁ = -adK e₁ e₂ := by
              apply FormHilb.ext; apply Subtype.ext
              change opBracket e₂.val.1 e₁.val.1 = -(opBracket e₁.val.1 e₂.val.1); simp [opBracket]
            rw [this, hbr12, neg_smul]
          have h23 : adK e₂ e₃ = (2 : ℝ) • e₁ := hbr23
          simp only [f, map_add, map_smul, h23, h21, smul_smul]
          module
        have hG_d := hExp_d.clm_apply hf_d
        refine hG_d.congr_deriv ?_
        simp
      have hconst := is_const_of_deriv_eq_zero (fun t => (hderiv_G t).differentiableAt)
        (fun t => (hderiv_G t).deriv) (Real.pi / 2) 0
      have hG0 : G 0 = e₃ := by
        have hz0 : (0 : ℝ) • adK e₂ = 0 := by ext y; simp
        dsimp [G, f]; rw [neg_zero, hz0, NormedSpace.exp_zero]; simp
      have hGpi : G (Real.pi / 2) = NormedSpace.exp (-(Real.pi / 2) • adK e₂) (-e₃) := by
        simp only [G, f, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi,
          neg_one_smul, zero_smul, add_zero]
      rw [hG0, hGpi] at hconst
      have hneg_sm : -(Real.pi / 2) • adK e₂ = -((Real.pi / 2) • adK e₂) := by
        ext y; simp [neg_smul]
      calc NormedSpace.exp ((Real.pi / 2) • adK e₂) e₃
          = NormedSpace.exp ((Real.pi / 2) • adK e₂) (NormedSpace.exp (-(Real.pi / 2) • adK e₂) (-e₃)) := by
            conv_lhs => rw [← hconst]
        _ = (NormedSpace.exp ((Real.pi / 2) • adK e₂) * NormedSpace.exp (-((Real.pi / 2) • adK e₂))) (-e₃) := by
            rw [hneg_sm]; rfl
        _ = -e₃ := by rw [exp_mul_exp_neg_clm]; rfl
    apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
    have hT2_val : ∀ y : Wm, (T2 y).1 = NormedSpace.exp ((Real.pi / 2) • adK e₂) y.1 := fun y => by
      have hHas1 := (by simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) ((Real.pi / 2) • w₂) :
        HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ((Real.pi / 2) • w₂) ^ n) T2)
      have hHas2 := (by simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) ((Real.pi / 2) • adK e₂) :
        HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ((Real.pi / 2) • adK e₂) ^ n)
          (NormedSpace.exp ((Real.pi / 2) • adK e₂)))
      have h1 := hHas1.map (AddMonoidHom.mk' (fun F : Wm →L[ℝ] Wm => (F y).1) (fun _ _ => rfl))
        (continuous_subtype_val.comp (ContinuousLinearMap.apply ℝ Wm y).continuous)
      have h2 := hHas2.map (AddMonoidHom.mk' (fun F : K →L[ℝ] K => F y.1) (fun _ _ => rfl))
        (ContinuousLinearMap.apply ℝ K y.1).continuous
      refine h1.unique (h2.congr_fun fun n => ?_)
      have hpow : ∀ n : ℕ, ((((Real.pi / 2) • w₂) ^ n) y).1 =
          (((Real.pi / 2) • adK e₂) ^ n) y.1 := fun n => by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
          change (Real.pi / 2) • adK e₂ (((((Real.pi / 2) • w₂) ^ n) y).1) = _; rw [ih]; rfl
      change (n.factorial : ℝ)⁻¹ • ((((Real.pi / 2) • w₂) ^ n) y).1 =
        (n.factorial : ℝ)⁻¹ • (((Real.pi / 2) • adK e₂) ^ n) y.1
      rw [hpow n]
    change (T2 (w₃ x)).1 = -(adK e₃ (T2 x).1)
    rw [hT2_val (w₃ x), hT2_val x]
    change NormedSpace.exp ((Real.pi / 2) • adK e₂) (adK e₃ x.1) = _
    rw [hexp_ad_aut e₂ e₃ x.1 (Real.pi / 2), he3_rot]
    apply FormHilb.ext; apply Subtype.ext
    change opBracket (-e₃.val.1) (NormedSpace.exp ((Real.pi / 2) • adK e₂) x.1).val.1 =
      -(opBracket e₃.val.1 (NormedSpace.exp ((Real.pi / 2) • adK e₂) x.1).val.1)
    simp [opBracket, neg_mul, mul_neg]; abel
  -- Build `Φ z := Hc.conjHc (Hc.opC T2 z)`: `Φ² = -1`, antilinear, commutes with `A₃`!
  let Φ : Hc Wm → Hc Wm := fun z => Hc.conjHc (Hc.opC T2 z)
  have hΦ_sq : ∀ z : Hc Wm, Φ (Φ z) = -z := fun z => by
    apply Hc.ext
    · change T2 (T2 z.re) = -z.re
      have := DFunLike.congr_fun hT2_sq z.re; exact this
    · change -(T2 (-(T2 z.im))) = -z.im
      rw [map_neg, neg_neg]
      have := DFunLike.congr_fun hT2_sq z.im; exact this
  have hΦ_smul : ∀ (c : ℂ) (z : Hc Wm), Φ (c • z) = (starRingEnd ℂ c) • Φ z := fun c z => by
    have h1 : Hc.opC T2 (c • z) = c • Hc.opC T2 z := map_smul (Hc.opC T2) c z
    dsimp only [Φ]; rw [h1]
    apply Hc.ext
    · change c.re • (Hc.opC T2 z).re - c.im • (Hc.opC T2 z).im =
        c.re • (Hc.opC T2 z).re - (-c.im) • (-(Hc.opC T2 z).im)
      simp [smul_neg]
    · change -(c.im • (Hc.opC T2 z).re + c.re • (Hc.opC T2 z).im) =
        (-c.im) • (Hc.opC T2 z).re + c.re • (-(Hc.opC T2 z).im)
      simp [neg_smul, smul_neg]; abel
  have hΦ_A3 : ∀ (z : Hc Wm) (lam : ℝ), A₃ z = (lam : ℂ) • z → A₃ (Φ z) = (lam : ℂ) • Φ z :=
    fun z lam hz => w2bInf_conjHc_opC_A3 w₃ T2 hT2_anti z lam hz
  -- Compute `finrank ℂ (Hc Wm) ≤ finrank ℝ Wm` and establish `Module.Finite ℂ (Hc Wm)`!
  let bR := Module.finBasis ℝ Wm
  let g : Fin (Module.finrank ℝ Wm) → Hc Wm := fun i => ⟨bR i, 0⟩
  have hg_re : ∀ (r : ℝ) (i : Fin (Module.finrank ℝ Wm)), ((r : ℂ) • g i).re = r • bR i := fun r i => by
    change (r : ℂ).re • bR i - (r : ℂ).im • (0 : Wm) = r • bR i; simp
  have hg_im : ∀ (r : ℝ) (i : Fin (Module.finrank ℝ Wm)), ((r : ℂ) • g i).im = 0 := fun r i => by
    change (r : ℂ).im • bR i + (r : ℂ).re • (0 : Wm) = 0; simp
  have hsum_re_im : ∀ v : Wm, (⟨v, 0⟩ : Hc Wm) = ∑ i, ((bR.repr v i : ℂ) • g i) := fun v => by
    have hgen : ∀ S : Finset (Fin (Module.finrank ℝ Wm)),
        (∑ i ∈ S, ((bR.repr v i : ℂ) • g i)) = ⟨∑ i ∈ S, bR.repr v i • bR i, 0⟩ := by
      intro S
      induction S using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ih]
        apply Hc.ext
        · change ((bR.repr v a : ℂ) • g a).re + _ = _; rw [hg_re]
        · change ((bR.repr v a : ℂ) • g a).im + 0 = 0; rw [hg_im, add_zero]
    rw [hgen Finset.univ, bR.sum_repr v]
  have hspan : Submodule.span ℂ (Set.range g) = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hre_mem : (⟨z.re, 0⟩ : Hc Wm) ∈ Submodule.span ℂ (Set.range g) := by
      rw [hsum_re_im z.re]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have him_mem : (⟨z.im, 0⟩ : Hc Wm) ∈ Submodule.span ℂ (Set.range g) := by
      rw [hsum_re_im z.im]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hz_eq : z = ⟨z.re, 0⟩ + Complex.I • ⟨z.im, 0⟩ := by
      apply Hc.ext
      · change z.re = z.re + (Complex.I.re • z.im - Complex.I.im • (0 : Wm)); simp
      · change z.im = 0 + (Complex.I.im • z.im + Complex.I.re • (0 : Wm)); simp
    rw [hz_eq]
    exact Submodule.add_mem _ hre_mem (Submodule.smul_mem _ Complex.I him_mem)
  have : Module.Finite ℂ (Hc Wm) :=
    Module.Finite.of_fg_top (by rw [← hspan]; exact Submodule.fg_span (Set.finite_range g))
  have hfin_Hc : Module.finrank ℂ (Hc Wm) ≤ Module.finrank ℝ Wm := by
    classical
    have hEq : Set.range g = ((Finset.univ.image g : Finset (Hc Wm)) : Set (Hc Wm)) := by
      ext x; simp
    have hle := finrank_span_le_card (R := ℂ) ((Finset.univ.image g : Finset (Hc Wm)) : Set (Hc Wm))
    have htf : ((Finset.univ.image g : Finset (Hc Wm)) : Set (Hc Wm)).toFinset = Finset.univ.image g := by
      ext x; simp
    rw [htf] at hle
    rw [← hEq, hspan, finrank_top] at hle
    exact hle.trans (Finset.card_image_le.trans (by simp))
  have hcard_le : 2 * (m + 1) ≤ Module.finrank ℂ (Hc Wm) :=
    w2bInf_antilinear_double_dim m A₃
      (hA_adj w₃ (hw_skew (adK e₃) hsu2_K.skew₃ hsu2_K.casimir_comm₃))
      Φ hΦ_sq hΦ_smul hΦ_A3 hall_wt
  omega

omit [CompleteSpace X] in
set_option maxHeartbeats 800000 in
private theorem finiteDim_su2_spin_half_jacobi_absurd
    {k : Set (X →L[ℝ] X)} (hk_lie : IsNormClosedLieSubalgebra k)
    [Module.Finite ℝ (lieSubmodule k hk_lie)]
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    (FKill : PosDefForm (lieSubmodule k hk_lie))
    (hjacobi : ∀ A B C : lieSubmodule k hk_lie,
      finAdL hk_lie (finAdL hk_lie A B) C =
        finAdL hk_lie A (finAdL hk_lie B C) - finAdL hk_lie B (finAdL hk_lie A C))
    (hK_ad_skew : ∀ Z A B : lieSubmodule k hk_lie,
      FKill.form (finAdL hk_lie Z A) B + FKill.form A (finAdL hk_lie Z B) = 0)
    (hadK_skew : ∀ A : FormHilb FKill, (finAdK hk_lie FKill A)† = -finAdK hk_lie FKill A)
    (e₁ e₂ e₃ : FormHilb FKill) (he3_ne : e₃ ≠ 0)
    (hbr12 : finAdK hk_lie FKill e₁ e₂ = (2 : ℝ) • e₃)
    (hbr23 : finAdK hk_lie FKill e₂ e₃ = (2 : ℝ) • e₁)
    (hbr31 : finAdK hk_lie FKill e₃ e₁ = (2 : ℝ) • e₂)
    (hsu2_K : IsSU2Triple (finAdK hk_lie FKill e₁) (finAdK hk_lie FKill e₂) (finAdK hk_lie FKill e₃))
    (he_orth12 : ⟪e₁, e₂⟫_ℝ = 0) (he_orth23 : ⟪e₂, e₃⟫_ℝ = 0) (he_orth31 : ⟪e₃, e₁⟫_ℝ = 0)
    (he_norm12 : ‖e₁‖ ^ 2 = ‖e₂‖ ^ 2) (he_norm23 : ‖e₂‖ ^ 2 = ‖e₃‖ ^ 2)
    (hsperp_ne : (Submodule.span ℝ ({e₁, e₂, e₃} : Set (FormHilb FKill)))ᗮ ≠ ⊥)
    (hbr_sperp : ∀ x ∈ (Submodule.span ℝ ({e₁, e₂, e₃} : Set (FormHilb FKill)))ᗮ,
      ∀ y ∈ (Submodule.span ℝ ({e₁, e₂, e₃} : Set (FormHilb FKill)))ᗮ,
      finAdK hk_lie FKill x y ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (FormHilb FKill)))
    (hsperp_le_W1 : (Submodule.span ℝ ({e₁, e₂, e₃} : Set (FormHilb FKill)))ᗮ ≤
      casimirSubspace (finAdK hk_lie FKill e₁) (finAdK hk_lie FKill e₂) (finAdK hk_lie FKill e₃) 1) :
    False := by
  let L := lieSubmodule k hk_lie
  let K := FormHilb FKill
  let adL := finAdL hk_lie
  let adK := finAdK hk_lie FKill
  let s : Submodule ℝ K := Submodule.span ℝ ({e₁, e₂, e₃} : Set K)
  have hadK_self : ∀ A : K, adK A A = 0 := fun A =>
    FormHilb.ext (Subtype.ext (by change opBracket A.val.1 A.val.1 = 0; simp [opBracket]))
  have hadK_anti : ∀ A B : K, adK A B = -adK B A := fun A B =>
    FormHilb.ext (Subtype.ext (by change opBracket A.val.1 B.val.1 = -(opBracket B.val.1 A.val.1); simp [opBracket]))
  have hadL_anti : ∀ A B : L, adL A B = -adL B A := fun A B =>
    Subtype.ext (by change opBracket A.1 B.1 = -(opBracket B.1 A.1); simp [opBracket])
  have : CompleteSpace sᗮ := FiniteDimensional.complete ℝ sᗮ
  have hsperp_inv : ∀ (a : K), a ∈ ({e₁, e₂, e₃} : Set K) → ∀ w : sᗮ, adK a w.1 ∈ sᗮ := by
    intro a ha w y hy
    have hgen : adK a y ∈ s := by
      have h1 : ∀ b ∈ ({e₁, e₂, e₃} : Set K), adK a b ∈ s := by
        intro b hb; rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb]
        · have : adK e₁ e₁ = 0 := hadK_self e₁
          rw [this]; exact Submodule.zero_mem s
        · rw [hbr12]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · have : adK e₁ e₃ = (-2 : ℝ) • e₂ := by
            rw [hadK_anti e₁ e₃, hbr31, neg_smul]
          rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · have : adK e₂ e₁ = (-2 : ℝ) • e₃ := by
            rw [hadK_anti e₂ e₁, hbr12, neg_smul]
          rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · have : adK e₂ e₂ = 0 := hadK_self e₂
          rw [this]; exact Submodule.zero_mem s
        · rw [hbr23]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · rw [hbr31]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · have : adK e₃ e₂ = (-2 : ℝ) • e₁ := by
            rw [hadK_anti e₃ e₂, hbr23, neg_smul]
          rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · have : adK e₃ e₃ = 0 := hadK_self e₃
          rw [this]; exact Submodule.zero_mem s
      exact Submodule.span_induction (fun b hb => h1 b hb) (by simp)
        (fun x₁ x₂ _ _ hx₁ hx₂ => by rw [map_add]; exact Submodule.add_mem _ hx₁ hx₂)
        (fun c x₁ _ hx₁ => by rw [map_smul]; exact Submodule.smul_mem _ c hx₁) hy
    rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hadK_skew a,
      neg_apply, inner_neg_right, real_inner_comm, w.2 (adK a y) hgen, neg_zero]
  let I₁ : sᗮ →L[ℝ] sᗮ := ((adK e₁).comp sᗮ.subtypeL).codRestrict sᗮ (hsperp_inv e₁ (by simp))
  let I₂ : sᗮ →L[ℝ] sᗮ := ((adK e₂).comp sᗮ.subtypeL).codRestrict sᗮ (hsperp_inv e₂ (by simp))
  let I₃ : sᗮ →L[ℝ] sᗮ := ((adK e₃).comp sᗮ.subtypeL).codRestrict sᗮ (hsperp_inv e₃ (by simp))
  have hI_su2 : IsSU2Triple I₁ I₂ I₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℝ; intro y; rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪x.1, adK e₁ y.1⟫_ℝ = ⟪-(adK e₁ x.1), y.1⟫_ℝ
      rw [← ContinuousLinearMap.adjoint_inner_left, hadK_skew e₁, neg_apply]
    · apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℝ; intro y; rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪x.1, adK e₂ y.1⟫_ℝ = ⟪-(adK e₂ x.1), y.1⟫_ℝ
      rw [← ContinuousLinearMap.adjoint_inner_left, hadK_skew e₂, neg_apply]
    · apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℝ; intro y; rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪x.1, adK e₃ y.1⟫_ℝ = ⟪-(adK e₃ x.1), y.1⟫_ℝ
      rw [← ContinuousLinearMap.adjoint_inner_left, hadK_skew e₃, neg_apply]
    · apply ContinuousLinearMap.ext; intro x; apply Subtype.ext; exact DFunLike.congr_fun hsu2_K.br₁₂ x.1
    · apply ContinuousLinearMap.ext; intro x; apply Subtype.ext; exact DFunLike.congr_fun hsu2_K.br₂₃ x.1
    · apply ContinuousLinearMap.ext; intro x; apply Subtype.ext; exact DFunLike.congr_fun hsu2_K.br₃₁ x.1
  have hI_cas3 : su2Casimir I₁ I₂ I₃ = (3 : ℝ) • (1 : sᗮ →L[ℝ] sᗮ) := by
    apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
    have h1 : su2Casimir (adK e₁) (adK e₂) (adK e₃) x.1 =
        (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 2)) • x.1 := sub_eq_zero.1 (hsperp_le_W1 x.2)
    change su2Casimir (adK e₁) (adK e₂) (adK e₃) x.1 = (3 : ℝ) • x.1
    rw [h1]; norm_num
  obtain ⟨hI1_sq, hI2_sq, hI3_sq, hI12, hI23, hI31⟩ := su2_spin_half_quaternionic hSpec hI_su2 hI_cas3
  have hI21 : I₂ * I₁ = -I₃ := by
    have h : I₃ + -(I₂ * I₁) = I₃ + I₃ := by
      have hbr := hI_su2.br₁₂
      change I₁ * I₂ - I₂ * I₁ = (2 : ℝ) • I₃ at hbr
      rw [hI12, sub_eq_add_neg, two_smul] at hbr; exact hbr
    exact neg_eq_iff_eq_neg.1 (add_left_cancel h)
  have hI32 : I₃ * I₂ = -I₁ := by
    have h : I₁ + -(I₃ * I₂) = I₁ + I₁ := by
      have hbr := hI_su2.br₂₃
      change I₂ * I₃ - I₃ * I₂ = (2 : ℝ) • I₁ at hbr
      rw [hI23, sub_eq_add_neg, two_smul] at hbr; exact hbr
    exact neg_eq_iff_eq_neg.1 (add_left_cancel h)
  have hI13 : I₁ * I₃ = -I₂ := by
    have h : I₂ + -(I₁ * I₃) = I₂ + I₂ := by
      have hbr := hI_su2.br₃₁
      change I₃ * I₁ - I₁ * I₃ = (2 : ℝ) • I₂ at hbr
      rw [hI31, sub_eq_add_neg, two_smul] at hbr; exact hbr
    exact neg_eq_iff_eq_neg.1 (add_left_cancel h)
  rw [Submodule.ne_bot_iff] at hsperp_ne
  obtain ⟨u0, hu0_mem, hu0_ne⟩ := hsperp_ne
  let u : sᗮ := ⟨u0, hu0_mem⟩
  have hu_ne : u ≠ 0 := fun h => hu0_ne (congrArg Subtype.val h)
  set c_e : ℝ := ‖e₃‖ ^ 2
  have hce_pos : 0 < c_e := sq_pos_of_ne_zero (norm_ne_zero_iff.2 he3_ne)
  have hs_expand : ∀ x ∈ s, x = (c_e⁻¹ * ⟪x, e₁⟫_ℝ) • e₁ + (c_e⁻¹ * ⟪x, e₂⟫_ℝ) • e₂ +
      (c_e⁻¹ * ⟪x, e₃⟫_ℝ) • e₃ := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by
        conv_lhs => rw [ha, hb]
        simp only [inner_add_left, mul_add, add_smul]; abel)
      (fun r a _ ha => by
        conv_lhs => rw [ha]
        simp only [inner_smul_left, RCLike.conj_to_real, smul_add, smul_smul]
        congr 1
        · congr 1 <;> (congr 1; ring)
        · congr 1; ring) hx
    rintro y (hy | hy | hy) <;> rw [hy]
    · rw [real_inner_comm e₃ e₁]
      simp only [real_inner_self_eq_norm_sq, he_orth12, he_orth31,
        mul_zero, zero_smul, add_zero, he_norm12, he_norm23, c_e, inv_mul_cancel₀ hce_pos.ne', one_smul]
    · rw [real_inner_comm e₁ e₂]
      simp only [he_orth12, real_inner_self_eq_norm_sq, he_orth23,
        mul_zero, zero_smul, zero_add, add_zero, he_norm23, c_e, inv_mul_cancel₀ hce_pos.ne', one_smul]
    · rw [real_inner_comm e₂ e₃]
      simp only [he_orth31, he_orth23, real_inner_self_eq_norm_sq,
        mul_zero, zero_smul, zero_add, c_e, inv_mul_cancel₀ hce_pos.ne', one_smul]
  have hpair_ad : ∀ (a b : sᗮ) (ea : K) (Ia : sᗮ →L[ℝ] sᗮ),
      (∀ w : sᗮ, (Ia w).1 = adK ea w.1) →
      ⟪adK a.1 b.1, ea⟫_ℝ = -⟪a, Ia b⟫_ℝ := by
    intro a b ea Ia hIa
    have h1 := hK_ad_skew b.1.val a.1.val ea.val
    have hba : adL b.1.val a.1.val = -(adL a.1.val b.1.val) := hadL_anti _ _
    have hbe : adL b.1.val ea.val = -(adL ea.val b.1.val) := hadL_anti _ _
    rw [hba, hbe, map_neg, LinearMap.neg_apply, map_neg] at h1
    change FKill.form (adL a.1.val b.1.val) ea.val = -(FKill.form a.1.val (Ia b).1.val)
    rw [hIa b]; change _ = -(FKill.form a.1.val (adL ea.val b.1.val))
    linarith
  have hskew_inner : ∀ (Ia : sᗮ →L[ℝ] sᗮ), Ia† = -Ia → ∀ w : sᗮ, ⟪w, Ia w⟫_ℝ = 0 := fun Ia hIa w => by
    have h1 : ⟪Ia w, w⟫_ℝ = -⟪w, Ia w⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hIa, neg_apply, inner_neg_right]
    rw [real_inner_comm] at h1; linarith
  have hbr_u1 : adK u.1 (I₁ u).1 = (c_e⁻¹ * ‖u‖ ^ 2) • e₁ := by
    rw [hs_expand _ (hbr_sperp u.1 u.2 (I₁ u).1 (I₁ u).2)]
    have h1 : ⟪adK u.1 (I₁ u).1, e₁⟫_ℝ = ‖u‖ ^ 2 := by
      rw [hpair_ad u (I₁ u) e₁ I₁ (fun _ => rfl)]
      have : I₁ (I₁ u) = -u := DFunLike.congr_fun hI1_sq u
      rw [this, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    have h2 : ⟪adK u.1 (I₁ u).1, e₂⟫_ℝ = 0 := by
      rw [hpair_ad u (I₁ u) e₂ I₂ (fun _ => rfl)]
      have h21 : I₂ (I₁ u) = -(I₃ u) := DFunLike.congr_fun hI21 u
      rw [h21, inner_neg_right, hskew_inner I₃ hI_su2.skew₃ u, neg_zero, neg_zero]
    have h3 : ⟪adK u.1 (I₁ u).1, e₃⟫_ℝ = 0 := by
      rw [hpair_ad u (I₁ u) e₃ I₃ (fun _ => rfl)]
      have h31' : I₃ (I₁ u) = I₂ u := DFunLike.congr_fun hI31 u
      rw [h31', hskew_inner I₂ hI_su2.skew₂ u, neg_zero]
    rw [h1, h2, h3]; simp
  have hbr_u2 : adK u.1 (I₂ u).1 = (c_e⁻¹ * ‖u‖ ^ 2) • e₂ := by
    rw [hs_expand _ (hbr_sperp u.1 u.2 (I₂ u).1 (I₂ u).2)]
    have h1 : ⟪adK u.1 (I₂ u).1, e₁⟫_ℝ = 0 := by
      rw [hpair_ad u (I₂ u) e₁ I₁ (fun _ => rfl)]
      have : I₁ (I₂ u) = I₃ u := DFunLike.congr_fun hI12 u
      rw [this, hskew_inner I₃ hI_su2.skew₃ u, neg_zero]
    have h2 : ⟪adK u.1 (I₂ u).1, e₂⟫_ℝ = ‖u‖ ^ 2 := by
      rw [hpair_ad u (I₂ u) e₂ I₂ (fun _ => rfl)]
      have : I₂ (I₂ u) = -u := DFunLike.congr_fun hI2_sq u
      rw [this, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    have h3 : ⟪adK u.1 (I₂ u).1, e₃⟫_ℝ = 0 := by
      rw [hpair_ad u (I₂ u) e₃ I₃ (fun _ => rfl)]
      have h32 : I₃ (I₂ u) = -(I₁ u) := DFunLike.congr_fun hI32 u
      rw [h32, inner_neg_right, hskew_inner I₁ hI_su2.skew₁ u, neg_zero, neg_zero]
    rw [h1, h2, h3]; simp
  have hbr_12 : adK (I₁ u).1 (I₂ u).1 = (c_e⁻¹ * ‖u‖ ^ 2) • e₃ := by
    rw [hs_expand _ (hbr_sperp (I₁ u).1 (I₁ u).2 (I₂ u).1 (I₂ u).2)]
    have h1 : ⟪adK (I₁ u).1 (I₂ u).1, e₁⟫_ℝ = 0 := by
      rw [hpair_ad (I₁ u) (I₂ u) e₁ I₁ (fun _ => rfl)]
      have : I₁ (I₂ u) = I₃ u := DFunLike.congr_fun hI12 u
      rw [this, ← ContinuousLinearMap.adjoint_inner_right, hI_su2.skew₁, neg_apply,
        inner_neg_right, show I₁ (I₃ u) = -(I₂ u) from DFunLike.congr_fun hI13 u,
        inner_neg_right, neg_neg, hskew_inner I₂ hI_su2.skew₂ u, neg_zero]
    have h2 : ⟪adK (I₁ u).1 (I₂ u).1, e₂⟫_ℝ = 0 := by
      rw [hpair_ad (I₁ u) (I₂ u) e₂ I₂ (fun _ => rfl)]
      have : I₂ (I₂ u) = -u := DFunLike.congr_fun hI2_sq u
      rw [this, inner_neg_right, neg_neg, real_inner_comm, hskew_inner I₁ hI_su2.skew₁ u]
    have h3 : ⟪adK (I₁ u).1 (I₂ u).1, e₃⟫_ℝ = ‖u‖ ^ 2 := by
      rw [hpair_ad (I₁ u) (I₂ u) e₃ I₃ (fun _ => rfl)]
      have h32 : I₃ (I₂ u) = -(I₁ u) := DFunLike.congr_fun hI32 u
      rw [h32, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
      have hI1_norm : ‖I₁ u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right, hI_su2.skew₁,
          neg_apply, inner_neg_right, show I₁ (I₁ u) = -u from DFunLike.congr_fun hI1_sq u,
          inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
      exact hI1_norm
    rw [h1, h2, h3]; simp
  have hjac_zero : adK u.1 (adK (I₁ u).1 (I₂ u).1) +
      adK (I₁ u).1 (adK (I₂ u).1 u.1) + adK (I₂ u).1 (adK u.1 (I₁ u).1) = 0 := by
    have h1 := hjacobi u.1.val (I₁ u).1.val (I₂ u).1.val
    apply FormHilb.ext
    have hanti1 : adL (I₂ u).1.val u.1.val = -(adL u.1.val (I₂ u).1.val) := hadL_anti _ _
    have hanti2 : adL (I₂ u).1.val (adL u.1.val (I₁ u).1.val) =
        -(adL (adL u.1.val (I₁ u).1.val) (I₂ u).1.val) := hadL_anti _ _
    change adL u.1.val (adL (I₁ u).1.val (I₂ u).1.val) +
        adL (I₁ u).1.val (adL (I₂ u).1.val u.1.val) +
        adL (I₂ u).1.val (adL u.1.val (I₁ u).1.val) = 0
    rw [hanti1, hanti2, map_neg, h1]; abel
  have hanti_u2 : adK (I₂ u).1 u.1 = -((c_e⁻¹ * ‖u‖ ^ 2) • e₂) := by
    rw [hadK_anti (I₂ u).1 u.1, hbr_u2]
  rw [hbr_12, hanti_u2, hbr_u1] at hjac_zero
  have hswap : ∀ (x y : K), adK x y = -adK y x := hadK_anti
  have ht1 : adK u.1 ((c_e⁻¹ * ‖u‖ ^ 2) • e₃) = -((c_e⁻¹ * ‖u‖ ^ 2) • (I₃ u).1) := by
    rw [map_smul, hswap u.1 e₃, smul_neg]; rfl
  have ht2 : adK (I₁ u).1 (-((c_e⁻¹ * ‖u‖ ^ 2) • e₂)) = -((c_e⁻¹ * ‖u‖ ^ 2) • (I₃ u).1) := by
    rw [map_neg, map_smul, hswap (I₁ u).1 e₂, smul_neg, neg_neg]
    have : (I₂ (I₁ u)).1 = -(I₃ u).1 := congrArg Subtype.val (DFunLike.congr_fun hI21 u)
    change (c_e⁻¹ * ‖u‖ ^ 2) • (I₂ (I₁ u)).1 = _
    rw [this, smul_neg]
  have ht3 : adK (I₂ u).1 ((c_e⁻¹ * ‖u‖ ^ 2) • e₁) = -((c_e⁻¹ * ‖u‖ ^ 2) • (I₃ u).1) := by
    rw [map_smul, hswap (I₂ u).1 e₁, smul_neg]
    have : (I₁ (I₂ u)).1 = (I₃ u).1 := congrArg Subtype.val (DFunLike.congr_fun hI12 u)
    change -((c_e⁻¹ * ‖u‖ ^ 2) • (I₁ (I₂ u)).1) = _
    rw [this]
  rw [ht1, ht2, ht3] at hjac_zero
  have h3zero : (-3 * (c_e⁻¹ * ‖u‖ ^ 2)) • (I₃ u).1 = 0 := by
    have : (-3 * (c_e⁻¹ * ‖u‖ ^ 2)) • (I₃ u).1 =
        -((c_e⁻¹ * ‖u‖ ^ 2) • (I₃ u).1) + -((c_e⁻¹ * ‖u‖ ^ 2) • (I₃ u).1) +
          -((c_e⁻¹ * ‖u‖ ^ 2) • (I₃ u).1) := by module
    rw [this, hjac_zero]
  have hcoeff_ne : -3 * (c_e⁻¹ * ‖u‖ ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (inv_ne_zero hce_pos.ne')
      (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hu_ne)).ne')
  have hI3u0 : (I₃ u).1 = 0 := (smul_eq_zero.1 h3zero).resolve_left hcoeff_ne
  have hI3u0' : I₃ u = 0 := Subtype.ext hI3u0
  have hneg_u : -u = 0 := by
    have := DFunLike.congr_fun hI3_sq u
    change I₃ (I₃ u) = -u at this
    rw [hI3u0', map_zero] at this; exact this.symm
  exact hu_ne (neg_eq_zero.1 hneg_u)

set_option maxHeartbeats 1000000 in
private theorem finiteDim_su2_span_eq_top
    {k : Set (X →L[ℝ] X)} (hk_lie : IsNormClosedLieSubalgebra k)
    [Module.Finite ℝ (lieSubmodule k hk_lie)]
    (h1d : ∀ A ∈ k, A ≠ 0 → ∀ B ∈ k, opBracket A B = 0 → ∃ c : ℝ, B = c • A)
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    (hPW : PeterWeylSU2CasimirDensity.{u})
    (FKill : PosDefForm (lieSubmodule k hk_lie))
    (hjacobi : ∀ A B C : lieSubmodule k hk_lie,
      finAdL hk_lie (finAdL hk_lie A B) C =
        finAdL hk_lie A (finAdL hk_lie B C) - finAdL hk_lie B (finAdL hk_lie A C))
    (hK_ad_skew : ∀ Z A B : lieSubmodule k hk_lie,
      FKill.form (finAdL hk_lie Z A) B + FKill.form A (finAdL hk_lie Z B) = 0)
    (hadK_skew : ∀ A : FormHilb FKill, (finAdK hk_lie FKill A)† = -finAdK hk_lie FKill A)
    (e₁ e₂ e₃ : FormHilb FKill)
    (he1_ne : e₁ ≠ 0) (he2_ne : e₂ ≠ 0) (he3_ne : e₃ ≠ 0)
    (hbr12 : finAdK hk_lie FKill e₁ e₂ = (2 : ℝ) • e₃)
    (hbr23 : finAdK hk_lie FKill e₂ e₃ = (2 : ℝ) • e₁)
    (hbr31 : finAdK hk_lie FKill e₃ e₁ = (2 : ℝ) • e₂)
    (hsu2_K : IsSU2Triple (finAdK hk_lie FKill e₁) (finAdK hk_lie FKill e₂) (finAdK hk_lie FKill e₃))
    (he_orth12 : ⟪e₁, e₂⟫_ℝ = 0) (he_orth23 : ⟪e₂, e₃⟫_ℝ = 0) (he_orth31 : ⟪e₃, e₁⟫_ℝ = 0)
    (he_norm12 : ‖e₁‖ ^ 2 = ‖e₂‖ ^ 2) (he_norm23 : ‖e₂‖ ^ 2 = ‖e₃‖ ^ 2)
    (hs_finrank : Module.finrank ℝ (Submodule.span ℝ ({e₁, e₂, e₃} : Set (FormHilb FKill))) = 3) :
    Submodule.span ℝ ({e₁, e₂, e₃} : Set (FormHilb FKill)) = ⊤ := by
  let L := lieSubmodule k hk_lie
  let K := FormHilb FKill
  let adL := finAdL hk_lie
  let adK := finAdK hk_lie FKill
  let s : Submodule ℝ K := Submodule.span ℝ ({e₁, e₂, e₃} : Set K)
  have hadK_self : ∀ A : K, adK A A = 0 := fun A =>
    FormHilb.ext (Subtype.ext (by change opBracket A.val.1 A.val.1 = 0; simp [opBracket]))
  have hadK_anti : ∀ A B : K, adK A B = -adK B A := fun A B =>
    FormHilb.ext (Subtype.ext (by change opBracket A.val.1 B.val.1 = -(opBracket B.val.1 A.val.1); simp [opBracket]))
  have hadL_anti : ∀ A B : L, adL A B = -adL B A := fun A B =>
    Subtype.ext (by change opBracket A.1 B.1 = -(opBracket B.1 A.1); simp [opBracket])
  change s = ⊤
  by_contra hne_top
  -- First show `s ⊆ casimirSubspace (adK e₁) (adK e₂) (adK e₃) 2` and `V_+ = ker(exp(π adK e₃) - 1) = s`!
  have he3_cas : e₃ ∈ casimirSubspace (adK e₁) (adK e₂) (adK e₃) 2 := by
    apply sub_eq_zero.2
    have h13 : adK e₁ e₃ = (-2 : ℝ) • e₂ := by
      have hanti : adK e₁ e₃ = -adK e₃ e₁ := by
        apply FormHilb.ext; apply Subtype.ext
        change opBracket e₁.val.1 e₃.val.1 = -(opBracket e₃.val.1 e₁.val.1); simp [opBracket]
      rw [hanti, hbr31, neg_smul]
    have h33 : adK e₃ e₃ = 0 := hadK_self e₃
    change -(adK e₁ (adK e₁ e₃) + adK e₂ (adK e₂ e₃) + adK e₃ (adK e₃ e₃)) =
      ((2 : ℕ) * ((2 : ℕ) + 2 : ℝ)) • e₃
    rw [h13, hbr23, h33, map_smul (adK e₁) (-2 : ℝ) e₂, map_smul (adK e₂) (2 : ℝ) e₁,
      map_zero, hbr12,
      show adK e₂ e₁ = (-2 : ℝ) • e₃ by
        have hanti : adK e₂ e₁ = -adK e₁ e₂ := by
          apply FormHilb.ext; apply Subtype.ext
          change opBracket e₂.val.1 e₁.val.1 = -(opBracket e₁.val.1 e₂.val.1); simp [opBracket]
        rw [hanti, hbr12, neg_smul], smul_smul, smul_smul]
    norm_num; module
  have he1_cas : e₁ ∈ casimirSubspace (adK e₁) (adK e₂) (adK e₃) 2 := by
    apply sub_eq_zero.2
    have h21 : adK e₂ e₁ = (-2 : ℝ) • e₃ := by
      have hanti : adK e₂ e₁ = -adK e₁ e₂ := by
        apply FormHilb.ext; apply Subtype.ext
        change opBracket e₂.val.1 e₁.val.1 = -(opBracket e₁.val.1 e₂.val.1); simp [opBracket]
      rw [hanti, hbr12, neg_smul]
    have h11 : adK e₁ e₁ = 0 := hadK_self e₁
    change -(adK e₁ (adK e₁ e₁) + adK e₂ (adK e₂ e₁) + adK e₃ (adK e₃ e₁)) =
      ((2 : ℕ) * ((2 : ℕ) + 2 : ℝ)) • e₁
    rw [h11, h21, hbr31, map_zero, map_smul (adK e₂) (-2 : ℝ) e₃, map_smul (adK e₃) (2 : ℝ) e₂,
      hbr23,
      show adK e₃ e₂ = (-2 : ℝ) • e₁ by
        have hanti : adK e₃ e₂ = -adK e₂ e₃ := by
          apply FormHilb.ext; apply Subtype.ext
          change opBracket e₃.val.1 e₂.val.1 = -(opBracket e₂.val.1 e₃.val.1); simp [opBracket]
        rw [hanti, hbr23, neg_smul], smul_smul, smul_smul]
    norm_num; module
  have he2_cas : e₂ ∈ casimirSubspace (adK e₁) (adK e₂) (adK e₃) 2 := by
    apply sub_eq_zero.2
    have h32 : adK e₃ e₂ = (-2 : ℝ) • e₁ := by
      have hanti : adK e₃ e₂ = -adK e₂ e₃ := by
        apply FormHilb.ext; apply Subtype.ext
        change opBracket e₃.val.1 e₂.val.1 = -(opBracket e₂.val.1 e₃.val.1); simp [opBracket]
      rw [hanti, hbr23, neg_smul]
    have h22 : adK e₂ e₂ = 0 := hadK_self e₂
    change -(adK e₁ (adK e₁ e₂) + adK e₂ (adK e₂ e₂) + adK e₃ (adK e₃ e₂)) =
      ((2 : ℕ) * ((2 : ℕ) + 2 : ℝ)) • e₂
    rw [hbr12, h22, h32, map_smul (adK e₁) (2 : ℝ) e₃, map_zero, map_smul (adK e₃) (-2 : ℝ) e₁,
      hbr31,
      show adK e₁ e₃ = (-2 : ℝ) • e₂ by
        have hanti : adK e₁ e₃ = -adK e₃ e₁ := by
          apply FormHilb.ext; apply Subtype.ext
          change opBracket e₁.val.1 e₃.val.1 = -(opBracket e₃.val.1 e₁.val.1); simp [opBracket]
        rw [hanti, hbr31, neg_smul], smul_smul, smul_smul]
    norm_num; module
  -- Every even Casimir eigenspace `W_{2r}` with `r ≠ 1` vanishes, and `W_2 = s`!
  have hs_le_W2 : s ≤ casimirSubspace (adK e₁) (adK e₂) (adK e₃) 2 := by
    refine Submodule.span_le.2 ?_
    rintro x (rfl | rfl | rfl) <;> assumption
  have hker3_eq : LinearMap.ker (adK e₃ : K →ₗ[ℝ] K) = Submodule.span ℝ ({e₃} : Set K) := by
    apply le_antisymm
    · intro w hw
      have hbr : opBracket e₃.val.1 w.val.1 = 0 := congrArg Subtype.val (congrArg FormHilb.val hw)
      obtain ⟨c, hc⟩ := h1d e₃.val.1 e₃.val.2 (fun h => he3_ne (FormHilb.ext (Subtype.ext h)))
        w.val.1 w.val.2 hbr
      have hw_eq : w = c • e₃ := FormHilb.ext (Subtype.ext hc)
      rw [hw_eq]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    · refine Submodule.span_le.2 ?_
      rintro x rfl
      exact hadK_self x
  -- `exp(t • adK A) B` equals conjugation `exp(t A) * B * exp(-t A)` in `X →L[ℝ] X`!
  have hexp_ad_conj : ∀ (A B : K) (t : ℝ),
      (NormedSpace.exp (t • adK A) B).val.1 =
        NormedSpace.exp (t • A.val.1) * B.val.1 * NormedSpace.exp (-(t • A.val.1)) := by
    intro A B t
    have hHas1 := hasSum_exp_conj_adIter (t • A.val.1) B.val.1
    have hHas2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((t • adK A) ^ n) B)
        (NormedSpace.exp (t • adK A) B) := by
      have h := (by simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • adK A) :
        HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (t • adK A) ^ n) (NormedSpace.exp (t • adK A)))
      exact h.map (AddMonoidHom.mk' (fun F : K →L[ℝ] K => F B) (fun _ _ => rfl))
        (ContinuousLinearMap.apply ℝ K B).continuous
    let toOp : K →L[ℝ] (X →L[ℝ] X) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w => w.val.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hHas3 := hHas2.map toOp.toAddMonoidHom toOp.continuous
    have hpow : ∀ n : ℕ, (((t • adK A) ^ n) B).val.1 = adIter (t • A.val.1) n B.val.1 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp]
        change t • opBracket A.val.1 ((((t • adK A) ^ n) B).val.1) =
          opBracket (t • A.val.1) (adIter (t • A.val.1) n B.val.1)
        rw [ih]
        simp [opBracket, smul_sub]
    exact hHas3.unique (hHas1.congr_fun fun n => by
      change (((n.factorial : ℝ)⁻¹) • (((t • adK A) ^ n) B).val.1) =
        (((n.factorial : ℝ)⁻¹) • adIter (t • A.val.1) n B.val.1)
      rw [hpow n])
  -- Hence `exp(t • adK A)` is a Lie algebra automorphism of `K`!
  have hexp_ad_aut : ∀ (A X₁ X₂ : K) (t : ℝ),
      NormedSpace.exp (t • adK A) (adK X₁ X₂) =
        adK (NormedSpace.exp (t • adK A) X₁) (NormedSpace.exp (t • adK A) X₂) := by
    intro A X₁ X₂ t
    apply FormHilb.ext; apply Subtype.ext
    change (NormedSpace.exp (t • adK A) (adK X₁ X₂)).val.1 =
      opBracket (NormedSpace.exp (t • adK A) X₁).val.1 (NormedSpace.exp (t • adK A) X₂).val.1
    rw [hexp_ad_conj A (adK X₁ X₂) t, hexp_ad_conj A X₁ t, hexp_ad_conj A X₂ t]
    set E1 := NormedSpace.exp (t • A.val.1)
    set E2 := NormedSpace.exp (-(t • A.val.1))
    have h12 : E2 * E1 = 1 := exp_neg_mul_exp_clm (t • A.val.1)
    change E1 * (X₁.val.1 * X₂.val.1 - X₂.val.1 * X₁.val.1) * E2 =
      (E1 * X₁.val.1 * E2) * (E1 * X₂.val.1 * E2) - (E1 * X₂.val.1 * E2) * (E1 * X₁.val.1 * E2)
    calc E1 * (X₁.val.1 * X₂.val.1 - X₂.val.1 * X₁.val.1) * E2
        = E1 * X₁.val.1 * (E2 * E1) * X₂.val.1 * E2 - E1 * X₂.val.1 * (E2 * E1) * X₁.val.1 * E2 := by
          rw [h12]; noncomm_ring
      _ = (E1 * X₁.val.1 * E2) * (E1 * X₂.val.1 * E2) - (E1 * X₂.val.1 * E2) * (E1 * X₁.val.1 * E2) := by
          noncomm_ring
  -- Show `casimirSubspace (2r) = ⊥` for `r ≠ 1`, and `casimirSubspace 2 = s`!
  have hcas_orth : ∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ → ∀ x ∈ casimirSubspace (adK e₁) (adK e₂) (adK e₃) m₁,
      ∀ y ∈ casimirSubspace (adK e₁) (adK e₂) (adK e₃) m₂, ⟪x, y⟫_ℝ = 0 := by
    intro m₁ m₂ hne x hx y hy
    have h1 : su2Casimir (adK e₁) (adK e₂) (adK e₃) x = ((m₁ : ℝ) * ((m₁ : ℝ) + 2)) • x :=
      sub_eq_zero.1 hx
    have h2 : su2Casimir (adK e₁) (adK e₂) (adK e₃) y = ((m₂ : ℝ) * ((m₂ : ℝ) + 2)) • y :=
      sub_eq_zero.1 hy
    have hsym : ⟪su2Casimir (adK e₁) (adK e₂) (adK e₃) x, y⟫_ℝ =
        ⟪x, su2Casimir (adK e₁) (adK e₂) (adK e₃) y⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hsu2_K.casimir_adjoint]
    rw [h1, h2, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
    have hlam_ne : (m₁ : ℝ) * ((m₁ : ℝ) + 2) ≠ (m₂ : ℝ) * ((m₂ : ℝ) + 2) := by
      intro heq
      have hmne : (m₁ : ℝ) ≠ (m₂ : ℝ) := by exact_mod_cast hne
      have hpos_sum : 0 < (m₁ : ℝ) + (m₂ : ℝ) + 2 := by positivity
      have hfact : ((m₁ : ℝ) - (m₂ : ℝ)) * ((m₁ : ℝ) + (m₂ : ℝ) + 2) = 0 := by linarith
      exact hmne (sub_eq_zero.1 ((mul_eq_zero.1 hfact).resolve_right hpos_sum.ne'))
    exact (mul_eq_zero.1 (by linarith : ((m₁ : ℝ) * ((m₁ : ℝ) + 2) - (m₂ : ℝ) * ((m₂ : ℝ) + 2)) * ⟪x, y⟫_ℝ = 0)).resolve_left
      (sub_ne_zero.2 hlam_ne)
  -- Helper: complexified Casimir subspace `Wc m` with its `su(2)` operators `A₁, A₂, A₃`.
  have heven_kill : ∀ r : ℕ, r ≠ 1 → casimirSubspace (adK e₁) (adK e₂) (adK e₃) (2 * r) = ⊥ := by
    intro r hr
    -- `ker(adK e₃) ⊓ casimirSubspace (2r) = ⊥` since `ker(adK e₃) = ℝ e₃ ⊆ casimirSubspace 2 ⊥ casimirSubspace (2r)`!
    have hbot : LinearMap.ker (adK e₃ : K →ₗ[ℝ] K) ⊓
        casimirSubspace (adK e₁) (adK e₂) (adK e₃) (2 * r) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro w ⟨hw3, hw2r⟩
      rw [SetLike.mem_coe, hker3_eq, Submodule.mem_span_singleton] at hw3
      obtain ⟨c, rfl⟩ := hw3
      have horth := hcas_orth (show 2 ≠ 2 * r by omega) e₃ he3_cas (c • e₃) hw2r
      rw [inner_smul_right, real_inner_self_eq_norm_sq] at horth
      have hc0 : c = 0 := (mul_eq_zero.1 horth).resolve_right
        (sq_pos_of_ne_zero (norm_ne_zero_iff.2 he3_ne)).ne'
      rw [hc0, zero_smul]
    -- Apply `su2_even_casimir_finite_of_ker_A3_finite` on `(casimirSubspace (2r))_ℂ`!
    let Wc : Submodule ℂ (Hc K) :=
      LinearMap.ker ((Hc.opC (su2Casimir (adK e₁) (adK e₂) (adK e₃)) -
        ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc K →L[ℂ] Hc K) :
        Hc K →L[ℂ] Hc K) : Hc K →ₗ[ℂ] Hc K)
    have : CompleteSpace Wc := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
    have hinv : ∀ op : K →L[ℝ] K,
        su2Casimir (adK e₁) (adK e₂) (adK e₃) * op = op * su2Casimir (adK e₁) (adK e₂) (adK e₃) →
        ∀ z : Wc, (Complex.I • Hc.opC op) z.1 ∈ Wc := by
      intro op hop z
      change (Hc.opC (su2Casimir (adK e₁) (adK e₂) (adK e₃)) -
        ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc K →L[ℂ] Hc K))
        ((Complex.I • Hc.opC op) z.1) = 0
      have hcommC : Hc.opC (su2Casimir (adK e₁) (adK e₂) (adK e₃)) * Hc.opC op =
          Hc.opC op * Hc.opC (su2Casimir (adK e₁) (adK e₂) (adK e₃)) := by
        rw [← Hc.opC_mul, ← Hc.opC_mul, hop]
      have hz : Hc.opC (su2Casimir (adK e₁) (adK e₂) (adK e₃)) z.1 =
          ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ) • z.1 := sub_eq_zero.1 z.2
      rw [smul_apply, map_smul, sub_apply,
        smul_apply, one_apply_eq_self]
      change Complex.I • ((Hc.opC (su2Casimir (adK e₁) (adK e₂) (adK e₃)) * Hc.opC op) z.1 - _) = 0
      rw [hcommC, mul_apply_eq_comp, hz, map_smul, sub_self, smul_zero]
    let mkA (op : K →L[ℝ] K)
        (hop : su2Casimir (adK e₁) (adK e₂) (adK e₃) * op = op * su2Casimir (adK e₁) (adK e₂) (adK e₃)) :
        Wc →L[ℂ] Wc :=
      ((Complex.I • Hc.opC op).comp Wc.subtypeL).codRestrict Wc (fun z => hinv op hop z)
    have hA_adj : ∀ (op : K →L[ℝ] K) (hops : op† = -op)
        (hopc : su2Casimir (adK e₁) (adK e₂) (adK e₃) * op = op * su2Casimir (adK e₁) (adK e₂) (adK e₃)),
        (mkA op hopc)† = mkA op hopc := by
      intro op hops hopc; apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪x.1, (Complex.I • Hc.opC op) y.1⟫_ℂ = ⟪(Complex.I • Hc.opC op) x.1, y.1⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_left, w2bInf_selfAdjoint_I_smul_opC hops]
    have hbr : ∀ (a b c : K →L[ℝ] K)
        (ha : su2Casimir (adK e₁) (adK e₂) (adK e₃) * a = a * su2Casimir (adK e₁) (adK e₂) (adK e₃))
        (hb : su2Casimir (adK e₁) (adK e₂) (adK e₃) * b = b * su2Casimir (adK e₁) (adK e₂) (adK e₃))
        (hc : su2Casimir (adK e₁) (adK e₂) (adK e₃) * c = c * su2Casimir (adK e₁) (adK e₂) (adK e₃)),
        opBracket a b = (2 : ℝ) • c →
        mkA a ha * mkA b hb - mkA b hb * mkA a ha = ((2 : ℂ) * Complex.I) • mkA c hc := by
      intro a b c ha hb hc hab
      have hfull := w2bInf_bracket_I_smul_opC hab
      apply ContinuousLinearMap.ext; intro z; apply Subtype.ext; apply Hc.ext
      · exact congrArg Hc.re (DFunLike.congr_fun hfull z.1)
      · exact congrArg Hc.im (DFunLike.congr_fun hfull z.1)
    have hCasWc : mkA (adK e₁) hsu2_K.casimir_comm₁ * mkA (adK e₁) hsu2_K.casimir_comm₁ +
        mkA (adK e₂) hsu2_K.casimir_comm₂ * mkA (adK e₂) hsu2_K.casimir_comm₂ +
        mkA (adK e₃) hsu2_K.casimir_comm₃ * mkA (adK e₃) hsu2_K.casimir_comm₃ =
        ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ) • (1 : Wc →L[ℂ] Wc) := by
      have hfull := w2bInf_casimir_I_smul_opC (adK e₁) (adK e₂) (adK e₃)
      apply ContinuousLinearMap.ext; intro z; apply Subtype.ext; apply Hc.ext
      · exact congrArg Hc.re ((DFunLike.congr_fun hfull z.1).trans (sub_eq_zero.1 z.2))
      · exact congrArg Hc.im ((DFunLike.congr_fun hfull z.1).trans (sub_eq_zero.1 z.2))
    have hsub := (su2_even_casimir_finite_of_ker_A3_finite hSpec
      (mkA (adK e₁) hsu2_K.casimir_comm₁) (mkA (adK e₂) hsu2_K.casimir_comm₂)
      (mkA (adK e₃) hsu2_K.casimir_comm₃)
      (hA_adj _ hsu2_K.skew₁ hsu2_K.casimir_comm₁)
      (hA_adj _ hsu2_K.skew₂ hsu2_K.casimir_comm₂)
      (hA_adj _ hsu2_K.skew₃ hsu2_K.casimir_comm₃)
      (hbr _ _ _ hsu2_K.casimir_comm₁ hsu2_K.casimir_comm₂ hsu2_K.casimir_comm₃ hsu2_K.br₁₂)
      (hbr _ _ _ hsu2_K.casimir_comm₂ hsu2_K.casimir_comm₃ hsu2_K.casimir_comm₁ hsu2_K.br₂₃)
      (hbr _ _ _ hsu2_K.casimir_comm₃ hsu2_K.casimir_comm₁ hsu2_K.casimir_comm₂ hsu2_K.br₃₁)
      r hCasWc).2
    have hkerC : LinearMap.ker ((mkA (adK e₃) hsu2_K.casimir_comm₃) : Wc →ₗ[ℂ] Wc) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro z hz
      have h1 : (Complex.I • Hc.opC (adK e₃)) z.1 = 0 := congrArg Subtype.val hz
      have hre3 : adK e₃ z.1.re = 0 := by
        have := congrArg Hc.im h1
        change (1 : ℝ) • adK e₃ z.1.re + (0 : ℝ) • adK e₃ z.1.im = 0 at this; simpa using this
      have him3 : adK e₃ z.1.im = 0 := by
        have := congrArg Hc.re h1
        change (0 : ℝ) • adK e₃ z.1.re - (1 : ℝ) • adK e₃ z.1.im = 0 at this
        simpa using neg_eq_zero.1 (by simpa using this)
      have hzc := sub_eq_zero.1 z.2
      have hreW : z.1.re ∈ casimirSubspace (adK e₁) (adK e₂) (adK e₃) (2 * r) := by
        apply sub_eq_zero.2; have := congrArg Hc.re hzc
        change su2Casimir (adK e₁) (adK e₂) (adK e₃) z.1.re =
          ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ).re • z.1.re -
            ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ).im • z.1.im at this
        simpa using this
      have himW : z.1.im ∈ casimirSubspace (adK e₁) (adK e₂) (adK e₃) (2 * r) := by
        apply sub_eq_zero.2; have := congrArg Hc.im hzc
        change su2Casimir (adK e₁) (adK e₂) (adK e₃) z.1.im =
          ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ).im • z.1.re +
            ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ).re • z.1.im at this
        simpa using this
      exact Subtype.ext (Hc.ext ((Submodule.mem_bot ℝ).1 (hbot ▸ ⟨hre3, hreW⟩))
        ((Submodule.mem_bot ℝ).1 (hbot ▸ ⟨him3, himW⟩)))
    have : Subsingleton Wc := hsub hkerC
    rw [Submodule.eq_bot_iff]; intro w hw
    have hw_eq := sub_eq_zero.1 hw
    let zw : Wc := ⟨⟨w, 0⟩, by
      apply sub_eq_zero.2; apply Hc.ext
      · change su2Casimir (adK e₁) (adK e₂) (adK e₃) w =
          ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ).re • w -
            ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ).im • (0 : K)
        simpa using hw_eq
      · change su2Casimir (adK e₁) (adK e₂) (adK e₃) 0 =
          ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ).im • w +
            ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ).re • (0 : K)
        simp⟩
    have h0 : zw = 0 := Subsingleton.elim _ _
    exact congrArg (fun z : Wc => z.1.re) h0
  -- Next, show `casimirSubspace 2 = s`! (Any `w ∈ casimirSubspace 2 ∩ s⊥` is `0` because
  -- `casimirSubspace 2 ∩ s⊥` is an `adK e₁, adK e₂, adK e₃`-invariant submodule of `casimirSubspace 2`
  -- meeting `ker(adK e₃) = ℝ e₃ ⊆ s` in `⊥`, so `su2_even_casimir_finite_of_ker_A3_finite` kills it!)
  have hW2_eq_s : casimirSubspace (adK e₁) (adK e₂) (adK e₃) 2 = s := by
    apply le_antisymm _ hs_le_W2
    let W0 : Submodule ℝ K := casimirSubspace (adK e₁) (adK e₂) (adK e₃) 2 ⊓ sᗮ
    -- Show `W0` is preserved by `adK e₁, adK e₂, adK e₃`!
    have hs_inv : ∀ a ∈ ({e₁, e₂, e₃} : Set K), ∀ y ∈ s, adK a y ∈ s := by
      intro a ha y hy
      have hgen : ∀ b ∈ ({e₁, e₂, e₃} : Set K), adK a b ∈ s := by
        intro b hb
        rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb]
        · have : adK e₁ e₁ = 0 := hadK_self e₁
          rw [this]; exact Submodule.zero_mem s
        · rw [hbr12]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · have : adK e₁ e₃ = (-2 : ℝ) • e₂ := by
            rw [hadK_anti e₁ e₃, hbr31, neg_smul]
          rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · have : adK e₂ e₁ = (-2 : ℝ) • e₃ := by
            rw [hadK_anti e₂ e₁, hbr12, neg_smul]
          rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · have : adK e₂ e₂ = 0 := hadK_self e₂
          rw [this]; exact Submodule.zero_mem s
        · rw [hbr23]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · rw [hbr31]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · have : adK e₃ e₂ = (-2 : ℝ) • e₁ := by
            rw [hadK_anti e₃ e₂, hbr23, neg_smul]
          rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · have : adK e₃ e₃ = 0 := hadK_self e₃
          rw [this]; exact Submodule.zero_mem s
      refine Submodule.span_induction (fun b hb => hgen b hb) (by simp)
        (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => by rw [map_smul]; exact Submodule.smul_mem _ c hx) hy
    have hW0_bot : W0 = ⊥ := by
      -- Complexify `W0` as `Hc W0` and apply `su2_even_casimir_finite_of_ker_A3_finite` (`k = 1`)!
      have : CompleteSpace W0 := FiniteDimensional.complete ℝ W0
      have hW0_inv : ∀ a ∈ ({e₁, e₂, e₃} : Set K),
          su2Casimir (adK e₁) (adK e₂) (adK e₃) * adK a = adK a * su2Casimir (adK e₁) (adK e₂) (adK e₃) →
          ∀ w : W0, adK a w.1 ∈ W0 := by
        intro a ha hcomm w
        refine ⟨?_, fun y hy => ?_⟩
        · apply sub_eq_zero.2
          have hw : su2Casimir (adK e₁) (adK e₂) (adK e₃) w.1 =
              ((2 : ℕ) * ((2 : ℕ) + 2 : ℝ)) • w.1 := sub_eq_zero.1 w.2.1
          change (su2Casimir (adK e₁) (adK e₂) (adK e₃) * adK a) w.1 =
            ((2 : ℕ) * ((2 : ℕ) + 2 : ℝ)) • adK a w.1
          rw [hcomm, mul_apply_eq_comp, hw, map_smul]
        · rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hadK_skew a,
            neg_apply, inner_neg_right, real_inner_comm,
            w.2.2 (adK a y) (hs_inv a ha y hy), neg_zero]
      let mkR (a : K) (ha : a ∈ ({e₁, e₂, e₃} : Set K))
          (hc : su2Casimir (adK e₁) (adK e₂) (adK e₃) * adK a = adK a * su2Casimir (adK e₁) (adK e₂) (adK e₃)) :
          W0 →L[ℝ] W0 :=
        ((adK a).comp W0.subtypeL).codRestrict W0 (fun w => hW0_inv a ha hc w)
      let r₁ := mkR e₁ (by simp) hsu2_K.casimir_comm₁
      let r₂ := mkR e₂ (by simp) hsu2_K.casimir_comm₂
      let r₃ := mkR e₃ (by simp) hsu2_K.casimir_comm₃
      have hr_skew : ∀ (a : K) (ha) (hc), (mkR a ha hc)† = -(mkR a ha hc) := by
        intro a ha hc; apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℝ; intro y
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪x.1, adK a y.1⟫_ℝ = ⟪-(adK a x.1), y.1⟫_ℝ
        rw [← ContinuousLinearMap.adjoint_inner_left, hadK_skew a, neg_apply]
      have hr_br : ∀ (a b c : K) (ha hb hc) (ca cb cc),
          opBracket (adK a) (adK b) = (2 : ℝ) • adK c →
          opBracket (mkR a ha ca) (mkR b hb cb) = (2 : ℝ) • mkR c hc cc := by
        intro a b c ha hb hc ca cb cc hab
        apply ContinuousLinearMap.ext; intro x; apply Subtype.ext; exact DFunLike.congr_fun hab x.1
      have hsubC := (su2_even_casimir_finite_of_ker_A3_finite hSpec
        (Complex.I • Hc.opC r₁) (Complex.I • Hc.opC r₂) (Complex.I • Hc.opC r₃)
        (w2bInf_selfAdjoint_I_smul_opC (hr_skew e₁ (by simp) hsu2_K.casimir_comm₁))
        (w2bInf_selfAdjoint_I_smul_opC (hr_skew e₂ (by simp) hsu2_K.casimir_comm₂))
        (w2bInf_selfAdjoint_I_smul_opC (hr_skew e₃ (by simp) hsu2_K.casimir_comm₃))
        (w2bInf_bracket_I_smul_opC (hr_br e₁ e₂ e₃ (by simp) (by simp) (by simp)
          hsu2_K.casimir_comm₁ hsu2_K.casimir_comm₂ hsu2_K.casimir_comm₃ hsu2_K.br₁₂))
        (w2bInf_bracket_I_smul_opC (hr_br e₂ e₃ e₁ (by simp) (by simp) (by simp)
          hsu2_K.casimir_comm₂ hsu2_K.casimir_comm₃ hsu2_K.casimir_comm₁ hsu2_K.br₂₃))
        (w2bInf_bracket_I_smul_opC (hr_br e₃ e₁ e₂ (by simp) (by simp) (by simp)
          hsu2_K.casimir_comm₃ hsu2_K.casimir_comm₁ hsu2_K.casimir_comm₂ hsu2_K.br₃₁))
        1 (by
          rw [w2bInf_casimir_I_smul_opC r₁ r₂ r₃]
          apply ContinuousLinearMap.ext; intro z; apply Hc.ext
          · apply Subtype.ext
            have h1 : su2Casimir (adK e₁) (adK e₂) (adK e₃) z.re.1 =
                ((2 : ℕ) * ((2 : ℕ) + 2 : ℝ)) • z.re.1 := sub_eq_zero.1 z.re.2.1
            change su2Casimir (adK e₁) (adK e₂) (adK e₃) z.re.1 =
              ((((2 * 1 : ℕ) : ℝ) * (((2 * 1 : ℕ) : ℝ) + 2) : ℝ) : ℂ).re • z.re.1 -
                ((((2 * 1 : ℕ) : ℝ) * (((2 * 1 : ℕ) : ℝ) + 2) : ℝ) : ℂ).im • z.im.1
            rw [h1]; simp
          · apply Subtype.ext
            have h1 : su2Casimir (adK e₁) (adK e₂) (adK e₃) z.im.1 =
                ((2 : ℕ) * ((2 : ℕ) + 2 : ℝ)) • z.im.1 := sub_eq_zero.1 z.im.2.1
            change su2Casimir (adK e₁) (adK e₂) (adK e₃) z.im.1 =
              ((((2 * 1 : ℕ) : ℝ) * (((2 * 1 : ℕ) : ℝ) + 2) : ℝ) : ℂ).im • z.re.1 +
                ((((2 * 1 : ℕ) : ℝ) * (((2 * 1 : ℕ) : ℝ) + 2) : ℝ) : ℂ).re • z.im.1
            rw [h1]; simp)).2
      have hkerC : LinearMap.ker ((Complex.I • Hc.opC r₃) : Hc W0 →ₗ[ℂ] Hc W0) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro z hz
        have hre0 : adK e₃ z.re.1 = 0 := by
          have := congrArg (fun q : Hc W0 => q.im.1) hz
          change (1 : ℝ) • adK e₃ z.re.1 + (0 : ℝ) • adK e₃ z.im.1 = 0 at this; simpa using this
        have him0 : adK e₃ z.im.1 = 0 := by
          have := congrArg (fun q : Hc W0 => q.re.1) hz
          change (0 : ℝ) • adK e₃ z.re.1 - (1 : ℝ) • adK e₃ z.im.1 = 0 at this
          simpa using neg_eq_zero.1 (by simpa using this)
        have hkill : ∀ w : W0, adK e₃ w.1 = 0 → w = 0 := fun w hw => by
          have hmem : w.1 ∈ Submodule.span ℝ ({e₃} : Set K) := hker3_eq ▸ hw
          rw [Submodule.mem_span_singleton] at hmem
          obtain ⟨c, hc⟩ := hmem
          have horth := w.2.2 e₃ (Submodule.subset_span (by simp))
          rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq] at horth
          have hc0 : c = 0 := (mul_eq_zero.1 horth).resolve_right
            (sq_pos_of_ne_zero (norm_ne_zero_iff.2 he3_ne)).ne'
          exact Subtype.ext (by rw [← hc, hc0, zero_smul]; rfl)
        exact Hc.ext (hkill z.re hre0) (hkill z.im him0)
      have : Subsingleton (Hc W0) := hsubC hkerC
      rw [Submodule.eq_bot_iff]; intro w hw
      have h0 : (⟨⟨w, hw⟩, 0⟩ : Hc W0) = 0 := Subsingleton.elim _ _
      exact congrArg (fun q : Hc W0 => q.re.1) h0
    intro w hw
    have : CompleteSpace s := FiniteDimensional.complete ℝ s
    let w₁ : K := (s.orthogonalProjectionOnto w : K)
    let w₂ : K := w - w₁
    have hw₂_mem : w₂ ∈ W0 :=
      ⟨Submodule.sub_mem _ hw (hs_le_W2 (s.orthogonalProjectionOnto w).2),
        Submodule.sub_starProjection_mem_orthogonal w⟩
    have hw₂0 : w₂ = 0 := (Submodule.mem_bot ℝ).1 (hW0_bot ▸ hw₂_mem)
    have : w = w₁ := sub_eq_zero.1 hw₂0
    rw [this]; exact (s.orthogonalProjectionOnto w).2
  -- Now let `g_inv := exp(π • adK e₃)`; `V_+ = ker(g_inv - 1) = s`, `V_- = ker(g_inv + 1) = sᗮ ≠ ⊥`!
  let g_inv : K →L[ℝ] K := NormedSpace.exp (Real.pi • adK e₃)
  have hg_sq : g_inv * g_inv = 1 := by
    have hcomm : Commute (Real.pi • adK e₃) (Real.pi • adK e₃) := Commute.refl _
    have h2pi : Real.pi • adK e₃ + Real.pi • adK e₃ = (2 * Real.pi) • adK e₃ := by
      ext x; simp [two_mul, add_smul]
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
      (by simp [NormedSpace.expSeries_radius_eq_top])
      (by simp [NormedSpace.expSeries_radius_eq_top])]
    change NormedSpace.exp (Real.pi • adK e₃ + Real.pi • adK e₃) = 1
    rw [h2pi]
    exact su2_exp_two_pi_eq_one hSpec hPW hsu2_K
  have hg_orth : ∀ x y : K, ⟪g_inv x, g_inv y⟫_ℝ = ⟪x, y⟫_ℝ := by
    have hadj : g_inv† = NormedSpace.exp (-(Real.pi • adK e₃)) := by
      have hHas := (by simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (Real.pi • adK e₃) :
        HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (Real.pi • adK e₃) ^ n) g_inv)
      have hHasNeg := (by simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (-(Real.pi • adK e₃)) :
        HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (-(Real.pi • adK e₃)) ^ n)
          (NormedSpace.exp (-(Real.pi • adK e₃))))
      have hadj_pow : ∀ n : ℕ, ((Real.pi • adK e₃) ^ n)† = (-(Real.pi • adK e₃)) ^ n := fun n => by
        induction n with
        | zero => exact ContinuousLinearMap.adjoint_id
        | succ n ih =>
          conv_lhs => rw [pow_succ]
          conv_rhs => rw [pow_succ']
          rw [adjoint_mul_eq, ih, map_smul, hadK_skew e₃, smul_neg]
      refine (hHas.map (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := K) (F := K)).toAddMonoidHom
        ContinuousLinearMap.adjoint.continuous).unique (hHasNeg.congr_fun fun n => ?_)
      change (((n.factorial : ℝ)⁻¹ • (Real.pi • adK e₃) ^ n)†) = _
      rw [map_smul, hadj_pow n]
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, ← mul_apply_eq_comp,
      ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (Commute.neg_left (Commute.refl _))
        (by simp [NormedSpace.expSeries_radius_eq_top])
        (by simp [NormedSpace.expSeries_radius_eq_top]),
      neg_add_cancel, NormedSpace.exp_zero, one_apply_eq_self]
  have hg_on_s : ∀ x ∈ s, g_inv x = x := fun x hx => by
    have hx2 : x ∈ casimirSubspace (adK e₁) (adK e₂) (adK e₃) 2 := hs_le_W2 hx
    simpa using su2_exp_pi_on_casimir hSpec hsu2_K 2 hx2
  have hg_on_sperp : ∀ x ∈ sᗮ, g_inv x = -x := by
    -- Since `⨆ m, casimirSubspace m` is dense (hence `= ⊤` in finite dim), and `casimirSubspace (2r) ⊆ s`,
    -- `sᗮ ⊆ closure(⨆ r, casimirSubspace (2r+1))` where `g_inv = -1`!
    have hdense := hPW K (adK e₁) (adK e₂) (adK e₃) hsu2_K.skew₁ hsu2_K.skew₂ hsu2_K.skew₃
      hsu2_K.br₁₂ hsu2_K.br₂₃ hsu2_K.br₃₁
    let Vneg : Submodule ℝ K := LinearMap.ker ((g_inv + (1 : K →L[ℝ] K) : K →L[ℝ] K) : K →ₗ[ℝ] K)
    have hodd_le : ∀ r : ℕ, casimirSubspace (adK e₁) (adK e₂) (adK e₃) (2 * r + 1) ≤ Vneg := by
      intro r w hw
      change g_inv w + w = 0
      rw [su2_exp_pi_on_casimir hSpec hsu2_K (2 * r + 1) hw, pow_succ, pow_mul, neg_one_sq,
        one_pow, one_mul, neg_one_smul, neg_add_cancel]
    have hsup_le : (⨆ m : ℕ, casimirSubspace (adK e₁) (adK e₂) (adK e₃) m) ≤ s ⊔ Vneg := by
      refine iSup_le fun m => ?_
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [← two_mul]
        by_cases hr1 : r = 1
        · subst hr1; rw [mul_one, hW2_eq_s]; exact le_sup_left
        · rw [heven_kill r hr1]; exact bot_le
      · exact (hodd_le r).trans le_sup_right
    have htop_sv : s ⊔ Vneg = ⊤ := by
      rw [eq_top_iff, ← hdense]
      exact Submodule.topologicalClosure_minimal _ hsup_le (Submodule.closed_of_finiteDimensional _)
    intro x hx
    have hmem : x ∈ s ⊔ Vneg := htop_sv ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hmem
    obtain ⟨a, ha, b, hb, rfl⟩ := hmem
    have horth_ab : ⟪a, b⟫_ℝ = 0 := by
      have h1 : g_inv a = a := hg_on_s a ha
      have h2 : g_inv b = -b := eq_neg_of_add_eq_zero_left hb
      have h3 := hg_orth a b
      rw [h1, h2, inner_neg_right] at h3; linarith
    have ha0 : a = 0 := by
      have h1 := hx a ha
      rw [inner_add_right, horth_ab, add_zero, real_inner_self_eq_norm_sq] at h1
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 h1)
    rw [ha0, zero_add]
    exact eq_neg_of_add_eq_zero_left hb
  -- Since `s ≠ ⊤`, `sᗮ ≠ ⊥`!
  have hsperp_ne : sᗮ ≠ ⊥ := by
    intro hbot
    apply hne_top
    have : CompleteSpace s := FiniteDimensional.complete ℝ s
    rw [eq_top_iff]; intro x _
    have hmem : x - (s.orthogonalProjectionOnto x : K) ∈ sᗮ :=
      Submodule.sub_starProjection_mem_orthogonal x
    have h0 : x - (s.orthogonalProjectionOnto x : K) = 0 := (Submodule.mem_bot ℝ).1 (hbot ▸ hmem)
    rw [sub_eq_zero.1 h0]; exact (s.orthogonalProjectionOnto x).2
  -- `[sᗮ, sᗮ] ⊆ s`!
  have hbr_sperp : ∀ x ∈ sᗮ, ∀ y ∈ sᗮ, adK x y ∈ s := by
    intro x hx y hy
    have hfix : g_inv (adK x y) = adK x y := by
      rw [hexp_ad_aut e₃ x y Real.pi, hg_on_sperp x hx, hg_on_sperp y hy]
      apply FormHilb.ext; apply Subtype.ext
      change opBracket (-x.val.1) (-y.val.1) = opBracket x.val.1 y.val.1
      simp [opBracket]
    have : CompleteSpace s := FiniteDimensional.complete ℝ s
    let w := adK x y - (s.orthogonalProjectionOnto (adK x y) : K)
    have hw_perp : w ∈ sᗮ := Submodule.sub_starProjection_mem_orthogonal (adK x y)
    have hw_fix : g_inv w = w := by
      simp only [w, map_sub, hfix, hg_on_s _ (s.orthogonalProjectionOnto (adK x y)).2]
    have hw_neg : g_inv w = -w := hg_on_sperp w hw_perp
    have hw0 : w = 0 := by
      have : (2 : ℝ) • w = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (hw_fix.symm.trans hw_neg)
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    rw [sub_eq_zero.1 hw0]; exact (s.orthogonalProjectionOnto (adK x y)).2
  -- `finrank ℝ sᗮ ≤ 4`!
  have hsperp_dim_le4 : Module.finrank ℝ sᗮ ≤ 4 := by
    rw [Submodule.ne_bot_iff] at hsperp_ne
    obtain ⟨U, hU_mem, hU0⟩ := hsperp_ne
    let adU : sᗮ →ₗ[ℝ] s :=
      { toFun := fun w => ⟨adK U w.1, hbr_sperp U hU_mem w.1 w.2⟩
        map_add' := fun a b => Subtype.ext (map_add (adK U) _ _)
        map_smul' := fun c a => Subtype.ext (map_smul (adK U) c _) }
    have hkerU_le1 : Module.finrank ℝ (LinearMap.ker adU) ≤ 1 := by
      have hle : LinearMap.ker adU ≤ Submodule.span ℝ ({(⟨U, hU_mem⟩ : sᗮ)} : Set sᗮ) := by
        intro w hw
        have hbr : opBracket U.val.1 w.1.val.1 = 0 :=
          congrArg Subtype.val (congrArg FormHilb.val (congrArg Subtype.val hw))
        obtain ⟨c, hc⟩ := h1d U.val.1 U.val.2 (fun h => hU0 (FormHilb.ext (Subtype.ext h)))
          w.1.val.1 w.1.val.2 hbr
        have hw_eq : w = c • (⟨U, hU_mem⟩ : sᗮ) := Subtype.ext (FormHilb.ext (Subtype.ext hc))
        rw [hw_eq]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
      exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans (by simp))
    have hran_le3 : Module.finrank ℝ (LinearMap.range adU) ≤ 3 :=
      (Submodule.finrank_le _).trans hs_finrank.le
    have hrn := LinearMap.finrank_range_add_finrank_ker adU
    omega
  have hodd_kill : ∀ r : ℕ, 1 ≤ r → casimirSubspace (adK e₁) (adK e₂) (adK e₃) (2 * r + 1) = ⊥ :=
    finiteDim_odd_casimir_kill hk_lie hSpec FKill e₁ e₂ e₃ hbr12 hbr23 hbr31 hsu2_K hs_le_W2 hsperp_dim_le4
      hexp_ad_aut hcas_orth
  -- Therefore `sᗮ = casimirSubspace 1` (`Ω = 3 • 1` on `sᗮ`), giving the final 3-line Jacobi contradiction!
  have hsperp_le_W1 : sᗮ ≤ casimirSubspace (adK e₁) (adK e₂) (adK e₃) 1 := by
    have hdense := hPW K (adK e₁) (adK e₂) (adK e₃) hsu2_K.skew₁ hsu2_K.skew₂ hsu2_K.skew₃
      hsu2_K.br₁₂ hsu2_K.br₂₃ hsu2_K.br₃₁
    have hsup : (⨆ m : ℕ, casimirSubspace (adK e₁) (adK e₂) (adK e₃) m) ≤
        s ⊔ casimirSubspace (adK e₁) (adK e₂) (adK e₃) 1 := by
      refine iSup_le fun m => ?_
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [← two_mul]
        by_cases hr1 : r = 1
        · subst hr1; rw [mul_one, hW2_eq_s]; exact le_sup_left
        · rw [heven_kill r hr1]; exact bot_le
      · by_cases hr0 : r = 0
        · subst hr0; exact le_sup_right
        · rw [hodd_kill r (by omega)]; exact bot_le
    have htop_s1 : s ⊔ casimirSubspace (adK e₁) (adK e₂) (adK e₃) 1 = ⊤ := by
      rw [eq_top_iff, ← hdense]
      exact Submodule.topologicalClosure_minimal _ hsup (Submodule.closed_of_finiteDimensional _)
    intro x hx
    have hmem : x ∈ s ⊔ casimirSubspace (adK e₁) (adK e₂) (adK e₃) 1 := htop_s1 ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hmem
    obtain ⟨a, ha, b, hb, rfl⟩ := hmem
    have hab : ⟪a, b⟫_ℝ = 0 := hcas_orth (by norm_num : 2 ≠ 1) a (hs_le_W2 ha) b hb
    have ha0 : a = 0 := by
      have h1 := hx a ha
      rw [inner_add_right, hab, add_zero, real_inner_self_eq_norm_sq] at h1
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 h1)
    rw [ha0, zero_add]; exact hb
  -- Restrict `(adK e₁, adK e₂, adK e₃)` to `sᗮ`, apply `su2_spin_half_quaternionic`, and kill via Jacobi!
  exact finiteDim_su2_spin_half_jacobi_absurd hk_lie hSpec FKill hjacobi hK_ad_skew hadK_skew
    e₁ e₂ e₃ he3_ne hbr12 hbr23 hbr31 hsu2_K he_orth12 he_orth23 he_orth31 he_norm12 he_norm23
    hsperp_ne hbr_sperp hsperp_le_W1

set_option maxHeartbeats 800000 in
private theorem finiteDim_killing_pos_def
    {k : Set (X →L[ℝ] X)} (hk_lie : IsNormClosedLieSubalgebra k)
    (hk_skew : ∀ S ∈ k, IsExpSkewHermitian S)
    [Module.Finite ℝ (lieSubmodule k hk_lie)]
    (hge2 : 2 ≤ Module.finrank ℝ (lieSubmodule k hk_lie))
    (h1d : ∀ A ∈ k, A ≠ 0 → ∀ B ∈ k, opBracket A B = 0 → ∃ c : ℝ, B = c • A)
    (hDixmier : DixmierAbelianUnitarization.{u}) :
    ∀ A : lieSubmodule k hk_lie, A ≠ 0 →
      0 < -LinearMap.trace ℝ (lieSubmodule k hk_lie) ((finAdL hk_lie A).comp (finAdL hk_lie A)) := by
  let L := lieSubmodule k hk_lie
  let adL := finAdL hk_lie
  intro A hA0
  have hadA_ne : adL A ≠ 0 := by
    intro h0
    have hspan : ∀ B : L, B ∈ Submodule.span ℝ ({A} : Set L) := by
      intro B
      have hbr : opBracket A.1 B.1 = 0 := congrArg Subtype.val (LinearMap.congr_fun h0 B)
      obtain ⟨c, hc⟩ := h1d A.1 A.2 (fun h => hA0 (Subtype.ext h)) B.1 B.2 hbr
      have hB : B = c • A := Subtype.ext hc
      rw [hB]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have htop : Submodule.span ℝ ({A} : Set L) = ⊤ := eq_top_iff.2 fun B _ => hspan B
    have hfin_le : Module.finrank ℝ L ≤ 1 := by
      rw [← finrank_top (R := ℝ) (M := L), ← htop]
      exact (finrank_span_le_card ({A} : Set L)).trans (by simp)
    have hge2' : 2 ≤ Module.finrank ℝ L := hge2
    omega
  -- Equip `L` with a reference Euclidean inner product from a finite basis.
  let b := Module.finBasis ℝ L
  let F₀ : PosDefForm L :=
    { form :=
        { toFun := fun u =>
            { toFun := fun v => ∑ i, b.repr u i * b.repr v i
              map_add' := fun v₁ v₂ => by simp [map_add, mul_add, Finset.sum_add_distrib]
              map_smul' := fun c v => by
                simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                  RingHom.id_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring }
          map_add' := fun u₁ u₂ => by
            ext v; change ∑ i, b.repr (u₁ + u₂) i * b.repr v i = _
            simp [map_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            ext v; change ∑ i, b.repr (c • u) i * b.repr v i = c * ∑ i, b.repr u i * b.repr v i
            simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring }
      symm := fun u v => by
        change ∑ i, b.repr u i * b.repr v i = ∑ i, b.repr v i * b.repr u i
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      pos := fun u hu => by
        change 0 < ∑ i, b.repr u i * b.repr u i
        have hex : ∃ i, b.repr u i ≠ 0 := by
          by_contra hall; push Not at hall
          exact hu (b.repr.injective (by rw [map_zero]; ext i; exact hall i))
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i₀, Finset.mem_univ i₀,
          mul_self_pos.2 hi₀⟩ }
  let H₀ := FormHilb F₀
  have hiso : Nonempty (H₀ ≃L[ℝ] L) :=
    ⟨(FormHilb.toLinearEquiv F₀).toContinuousLinearEquiv⟩
  obtain ⟨e₀⟩ := hiso
  -- Define the uniformly bounded 1-parameter representation `t ↦ exp(t A) · exp(-t A)` on `H₀`.
  have hconj_mem : ∀ (t : ℝ) (B : L),
      NormedSpace.exp (t • A.1) * B.1 * NormedSpace.exp ((-t) • A.1) ∈ k := by
    intro t B
    let U := expIso (isExpSkewHermitian_smul t (hk_skew A.1 A.2))
    have hU : U ∈ expGroup k hk_skew := expIso_mem_expGroup hk_skew (hk_lie.2.2.2.1 t A.1 A.2)
    have hsym : (U.symm : X →L[ℝ] X) = NormedSpace.exp ((-t) • A.1) := by
      ext y; change NormedSpace.exp (-(t • A.1)) y = _; rw [neg_smul]
    have h := expGroup_conj_mem hk_lie hk_skew hU B.2
    rwa [coe_expIso, hsym] at h
  let conjL (t : ℝ) : L ≃L[ℝ] L :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun B => ⟨NormedSpace.exp (t • A.1) * B.1 * NormedSpace.exp ((-t) • A.1),
          hconj_mem t B⟩
        invFun := fun B => ⟨NormedSpace.exp ((-t) • A.1) * B.1 * NormedSpace.exp (t • A.1),
          by have h := hconj_mem (-t) B; rwa [neg_neg] at h⟩
        left_inv := fun B => Subtype.ext (by
          have h1 : NormedSpace.exp ((-t) • A.1) * NormedSpace.exp (t • A.1) = 1 := by
            rw [neg_smul]; exact exp_neg_mul_exp_clm (t • A.1)
          have h2 : NormedSpace.exp (t • A.1) * NormedSpace.exp ((-t) • A.1) = 1 := by
            rw [neg_smul]; exact exp_mul_exp_neg_clm (t • A.1)
          calc NormedSpace.exp ((-t) • A.1) *
                (NormedSpace.exp (t • A.1) * B.1 * NormedSpace.exp ((-t) • A.1)) *
                NormedSpace.exp (t • A.1)
              = (NormedSpace.exp ((-t) • A.1) * NormedSpace.exp (t • A.1)) * B.1 *
                  (NormedSpace.exp ((-t) • A.1) * NormedSpace.exp (t • A.1)) := by
                  simp only [mul_assoc]
            _ = B.1 := by rw [h1, one_mul, mul_one])
        right_inv := fun B => Subtype.ext (by
          have h1 : NormedSpace.exp (t • A.1) * NormedSpace.exp ((-t) • A.1) = 1 := by
            rw [neg_smul]; exact exp_mul_exp_neg_clm (t • A.1)
          calc NormedSpace.exp (t • A.1) *
                (NormedSpace.exp ((-t) • A.1) * B.1 * NormedSpace.exp (t • A.1)) *
                NormedSpace.exp ((-t) • A.1)
              = (NormedSpace.exp (t • A.1) * NormedSpace.exp ((-t) • A.1)) * B.1 *
                  (NormedSpace.exp (t • A.1) * NormedSpace.exp ((-t) • A.1)) := by
                  simp only [mul_assoc]
            _ = B.1 := by rw [h1, one_mul, mul_one])
        map_add' := fun B₁ B₂ => Subtype.ext (by
          change NormedSpace.exp (t • A.1) * (B₁.1 + B₂.1) * NormedSpace.exp ((-t) • A.1) =
            NormedSpace.exp (t • A.1) * B₁.1 * NormedSpace.exp ((-t) • A.1) +
              NormedSpace.exp (t • A.1) * B₂.1 * NormedSpace.exp ((-t) • A.1)
          noncomm_ring)
        map_smul' := fun c B => Subtype.ext (by simp) }
  have hconjL_norm : ∀ (t : ℝ) (B : L), ‖conjL t B‖ = ‖B‖ := fun t B => by
    let U := expIso (isExpSkewHermitian_smul t (hk_skew A.1 A.2))
    have hsym : (U.symm : X →L[ℝ] X) = NormedSpace.exp ((-t) • A.1) := by
      ext y; change NormedSpace.exp (-(t • A.1)) y = _; rw [neg_smul]
    change ‖NormedSpace.exp (t • A.1) * B.1 * NormedSpace.exp ((-t) • A.1)‖ = ‖B.1‖
    rw [← coe_expIso (isExpSkewHermitian_smul t (hk_skew A.1 A.2)), ← hsym]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      change ‖U (B.1 (U.symm y))‖ ≤ ‖B.1‖ * ‖y‖
      rw [U.norm_map]; exact (B.1.le_opNorm _).trans (by rw [U.symm.norm_map])
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      have heq : B.1 y = U.symm ((U : X →L[ℝ] X) * B.1 * (U.symm : X →L[ℝ] X) |>.toFun (U y)) := by
        simp
      calc ‖B.1 y‖ = ‖((U : X →L[ℝ] X) * B.1 * (U.symm : X →L[ℝ] X)) (U y)‖ := by
            change ‖B.1 y‖ = ‖U (B.1 (U.symm (U y)))‖; rw [U.symm_apply_apply, U.norm_map]
        _ ≤ ‖(U : X →L[ℝ] X) * B.1 * (U.symm : X →L[ℝ] X)‖ * ‖U y‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖(U : X →L[ℝ] X) * B.1 * (U.symm : X →L[ℝ] X)‖ * ‖y‖ := by rw [U.norm_map]
  let π : Multiplicative (ULift.{u} ℝ) →* (H₀ ≃L[ℝ] H₀) :=
    { toFun := fun g => e₀.trans ((conjL (Multiplicative.toAdd g).down).trans e₀.symm)
      map_one' := by
        apply ContinuousLinearEquiv.ext; funext x; apply FormHilb.ext
        change (e₀.symm (conjL 0 (e₀ x))).val = x.val
        have h0 : conjL 0 (e₀ x) = e₀ x := Subtype.ext (by simp [conjL, NormedSpace.exp_zero])
        rw [h0, e₀.symm_apply_apply]
      map_mul' := fun g₁ g₂ => by
        apply ContinuousLinearEquiv.ext; funext x; apply FormHilb.ext
        set t₁ := (Multiplicative.toAdd g₁).down
        set t₂ := (Multiplicative.toAdd g₂).down
        have hcomp : conjL (t₁ + t₂) (e₀ x) = conjL t₁ (conjL t₂ (e₀ x)) := by
          apply Subtype.ext
          have hadd1 : NormedSpace.exp ((t₁ + t₂) • A.1) =
              NormedSpace.exp (t₁ • A.1) * NormedSpace.exp (t₂ • A.1) := by
            rw [add_smul]
            exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
              ((Commute.refl A.1).smul_left _ |>.smul_right _)
              (by simp [NormedSpace.expSeries_radius_eq_top])
              (by simp [NormedSpace.expSeries_radius_eq_top])
          have hadd2 : NormedSpace.exp ((-(t₁ + t₂)) • A.1) =
              NormedSpace.exp ((-t₂) • A.1) * NormedSpace.exp ((-t₁) • A.1) := by
            rw [show -(t₁ + t₂) = (-t₂) + (-t₁) by ring, add_smul]
            exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
              ((Commute.refl A.1).smul_left _ |>.smul_right _)
              (by simp [NormedSpace.expSeries_radius_eq_top])
              (by simp [NormedSpace.expSeries_radius_eq_top])
          change NormedSpace.exp ((t₁ + t₂) • A.1) * (e₀ x).1 * NormedSpace.exp ((-(t₁ + t₂)) • A.1) =
            NormedSpace.exp (t₁ • A.1) *
              (NormedSpace.exp (t₂ • A.1) * (e₀ x).1 * NormedSpace.exp ((-t₂) • A.1)) *
              NormedSpace.exp ((-t₁) • A.1)
          rw [hadd1, hadd2]; simp only [mul_assoc]
        change (e₀.symm (conjL (t₁ + t₂) (e₀ x))).val =
          (e₀.symm (conjL t₁ (e₀ (e₀.symm (conjL t₂ (e₀ x)))))).val
        rw [e₀.apply_symm_apply, hcomp] }
  have hπ_bdd : ∃ C : ℝ, 0 < C ∧ ∀ g : Multiplicative (ULift.{u} ℝ),
      ‖(π g : H₀ →L[ℝ] H₀)‖ ≤ C := by
    refine ⟨‖(e₀.symm : L →L[ℝ] H₀)‖ * ‖(e₀ : H₀ →L[ℝ] L)‖ + 1, by positivity, fun g => ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    set t := (Multiplicative.toAdd g).down
    change ‖e₀.symm (conjL t (e₀ x))‖ ≤ _
    calc ‖e₀.symm (conjL t (e₀ x))‖
        ≤ ‖(e₀.symm : L →L[ℝ] H₀)‖ * ‖conjL t (e₀ x)‖ := (e₀.symm : L →L[ℝ] H₀).le_opNorm _
      _ = ‖(e₀.symm : L →L[ℝ] H₀)‖ * ‖e₀ x‖ := by rw [hconjL_norm t (e₀ x)]
      _ ≤ ‖(e₀.symm : L →L[ℝ] H₀)‖ * (‖(e₀ : H₀ →L[ℝ] L)‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((e₀ : H₀ →L[ℝ] L).le_opNorm x) (norm_nonneg (e₀.symm : L →L[ℝ] H₀))
      _ ≤ (‖(e₀.symm : L →L[ℝ] H₀)‖ * ‖(e₀ : H₀ →L[ℝ] L)‖ + 1) * ‖x‖ := by
          nlinarith [norm_nonneg x]
  obtain ⟨e, he_orth⟩ := hDixmier H₀ (Multiplicative (ULift.{u} ℝ)) π hπ_bdd
  -- Differentiate `t ↦ ⟪e (π t u), e (π t v)⟫ = ⟪e u, e v⟫` at `t = 0`!
  let φ : L ≃L[ℝ] H₀ := e₀.symm.trans e
  let Dφ : H₀ →L[ℝ] H₀ := (φ.toContinuousLinearMap.comp (adL A).toContinuousLinearMap).comp
    φ.symm.toContinuousLinearMap
  have hderiv_conj : ∀ B : L, HasDerivAt (fun t : ℝ => conjL t B) (adL A B) 0 := by
    intro B
    have hd1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A.1)) A.1 0 :=
      hasDerivAt_exp_smul_zero A.1
    have hd2 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • A.1)) (-A.1) 0 := by
      have h := hasDerivAt_exp_smul_zero (-A.1)
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => by dsimp only; rw [smul_neg, neg_smul])
    have hmul1 : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A.1)).comp B.1) (A.1.comp B.1) 0 := by
      simpa using hd1.clm_comp (hasDerivAt_const 0 B.1)
    have hmul2 := hmul1.clm_comp hd2
    simp only [zero_smul, neg_zero, NormedSpace.exp_zero] at hmul2
    have hval : HasDerivAt (fun t : ℝ => (conjL t B).1) (opBracket A.1 B.1) 0 := by
      refine hmul2.congr_deriv ?_
      ext y; simp [opBracket, sub_eq_add_neg]
    exact (hasDerivAt_iff_tendsto_slope.2 (by
      have h := hasDerivAt_iff_tendsto_slope.1 hval
      exact tendsto_subtype_rng.2 (h.congr fun _ => rfl)))
  have hDφ_skew : Dφ† = -Dφ := by
    apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hconst : ∀ t : ℝ, ⟪φ (conjL t (φ.symm u)), φ (conjL t (φ.symm v))⟫_ℝ = ⟪u, v⟫_ℝ := by
      intro t
      have h1 := he_orth (Multiplicative.ofAdd (ULift.up t)) (e.symm u) (e.symm v)
      have heq1 : e (π (Multiplicative.ofAdd (ULift.up t)) (e.symm u)) = φ (conjL t (φ.symm u)) := by
        simp [π, φ]
      have heq2 : e (π (Multiplicative.ofAdd (ULift.up t)) (e.symm v)) = φ (conjL t (φ.symm v)) := by
        simp [π, φ]
      rw [heq1, heq2, e.apply_symm_apply, e.apply_symm_apply] at h1
      exact h1
    have hd_u : HasDerivAt (fun t : ℝ => φ (conjL t (φ.symm u))) (Dφ u) 0 :=
      φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hderiv_conj (φ.symm u))
    have hd_v : HasDerivAt (fun t : ℝ => φ (conjL t (φ.symm v))) (Dφ v) 0 :=
      φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hderiv_conj (φ.symm v))
    have hd_in := HasDerivAt.inner ℝ hd_u hd_v
    have h0u : φ (conjL 0 (φ.symm u)) = u := by
      have : conjL 0 (φ.symm u) = φ.symm u := Subtype.ext (by simp [conjL, NormedSpace.exp_zero])
      rw [this, φ.apply_symm_apply]
    have h0v : φ (conjL 0 (φ.symm v)) = v := by
      have : conjL 0 (φ.symm v) = φ.symm v := Subtype.ext (by simp [conjL, NormedSpace.exp_zero])
      rw [this, φ.apply_symm_apply]
    rw [h0u, h0v] at hd_in
    have hd0 : HasDerivAt (fun t : ℝ => ⟪φ (conjL t (φ.symm u)), φ (conjL t (φ.symm v))⟫_ℝ) 0 0 :=
      (hasDerivAt_const 0 ⟪u, v⟫_ℝ).congr_of_eventuallyEq (Eventually.of_forall hconst)
    have hsum0 : ⟪u, Dφ v⟫_ℝ + ⟪Dφ u, v⟫_ℝ = 0 := hd_in.unique hd0
    change ⟪u, Dφ v⟫_ℝ = ⟪-(Dφ u), v⟫_ℝ
    rw [inner_neg_left]; linarith
  have hDφ_ne : Dφ ≠ 0 := by
    intro h0
    apply hadA_ne
    apply LinearMap.ext; intro B
    have h1 := DFunLike.congr_fun h0 (φ B)
    change φ (adL A (φ.symm (φ B))) = 0 at h1
    rw [φ.symm_apply_apply] at h1
    exact φ.injective (by rw [LinearMap.zero_apply, map_zero]; exact h1)
  -- Trace of `(adL A)²` equals trace of `Dφ² = -∑ ‖Dφ (ob i)‖² < 0`.
  have htr_eq : LinearMap.trace ℝ L ((adL A).comp (adL A)) =
      LinearMap.trace ℝ H₀ ((Dφ : H₀ →ₗ[ℝ] H₀).comp (Dφ : H₀ →ₗ[ℝ] H₀)) := by
    have hconj : (Dφ : H₀ →ₗ[ℝ] H₀).comp (Dφ : H₀ →ₗ[ℝ] H₀) =
        φ.toLinearEquiv.conj ((adL A).comp (adL A)) := by
      apply LinearMap.ext; intro u; simp [LinearEquiv.conj_apply, Dφ]
    rw [hconj, LinearMap.trace_conj']
  let ob := stdOrthonormalBasis ℝ H₀
  have htr_sum : LinearMap.trace ℝ H₀ ((Dφ : H₀ →ₗ[ℝ] H₀).comp (Dφ : H₀ →ₗ[ℝ] H₀)) =
      -∑ i, ‖Dφ (ob i)‖ ^ 2 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, ob.coe_toBasis,
      ob.coe_toBasis_repr_apply, ob.repr_apply_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hDφ_skew,
      neg_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  change 0 < -LinearMap.trace ℝ L ((adL A).comp (adL A))
  rw [htr_eq, htr_sum, neg_neg]
  have hex : ∃ i, Dφ (ob i) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hDφ_ne; apply ContinuousLinearMap.ext; intro u
    have hu : u = ∑ i, ⟪ob i, u⟫_ℝ • ob i := (ob.sum_repr' u).symm
    rw [hu, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hall i, smul_zero]
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀,
    sq_pos_of_ne_zero (norm_ne_zero_iff.2 hi₀)⟩

set_option maxHeartbeats 1000000 in
/-- **Finite-dimensional classification of compact Lie subalgebras with 1D centralizers:**
if `k ⊆ Z(X)` is a finite-dimensional norm-closed Lie subalgebra of dimension `≥ 1` in which
every nonzero element has 1-dimensional centralizer (`ker ad(A) = ℝ A`), then either
`finrank k = 1` or `finrank k = 3` and `k` is spanned by an `su(2)` triple `(j₁, j₂, j₃)`
satisfying `[j₁, j₂] = 2 j₃` cyclically. -/
theorem finiteDim_lie_one_or_su2_of_1d_centralizer
    {k : Set (X →L[ℝ] X)} (hk_lie : IsNormClosedLieSubalgebra k)
    (hk_skew : ∀ S ∈ k, IsExpSkewHermitian S)
    [Module.Finite ℝ (lieSubmodule k hk_lie)]
    (hpos : 1 ≤ Module.finrank ℝ (lieSubmodule k hk_lie))
    (h1d : ∀ A ∈ k, A ≠ 0 → ∀ B ∈ k, opBracket A B = 0 → ∃ c : ℝ, B = c • A)
    (hDixmier : DixmierAbelianUnitarization.{u})
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    (hPW : PeterWeylSU2CasimirDensity.{u}) :
    Module.finrank ℝ (lieSubmodule k hk_lie) = 1 ∨
      (Module.finrank ℝ (lieSubmodule k hk_lie) = 3 ∧
        ∃ j₁ j₂ j₃ : X →L[ℝ] X,
          j₁ ∈ k ∧ j₂ ∈ k ∧ j₃ ∈ k ∧ j₁ ≠ 0 ∧ j₂ ≠ 0 ∧ j₃ ≠ 0 ∧
          opBracket j₁ j₂ = (2 : ℝ) • j₃ ∧
          opBracket j₂ j₃ = (2 : ℝ) • j₁ ∧
          opBracket j₃ j₁ = (2 : ℝ) • j₂) := by
  let L := lieSubmodule k hk_lie
  by_cases h1 : Module.finrank ℝ L = 1
  · exact Or.inl h1
  have hge2 : 2 ≤ Module.finrank ℝ L := by
    have hpos' : 1 ≤ Module.finrank ℝ L := hpos
    omega
  right
  -- Adjoint endomorphism `adL A : L →ₗ[ℝ] L`.
  let adL := finAdL hk_lie
  have hjacobi : ∀ A B C : L, adL (adL A B) C = adL A (adL B C) - adL B (adL A C) := by
    intro A B C
    apply Subtype.ext
    change opBracket (opBracket A.1 B.1) C.1 =
      opBracket A.1 (opBracket B.1 C.1) - opBracket B.1 (opBracket A.1 C.1)
    simp only [opBracket]
    noncomm_ring
  -- Killing form `Kform(A, B) = -Tr(adL A ∘ adL B)`.
  let KformLin : L →ₗ[ℝ] L →ₗ[ℝ] ℝ :=
    { toFun := fun A =>
        { toFun := fun B => -LinearMap.trace ℝ L ((adL A).comp (adL B))
          map_add' := fun B₁ B₂ => by
            have h : (adL A).comp (adL (B₁ + B₂)) = (adL A).comp (adL B₁) + (adL A).comp (adL B₂) := by
              ext C; simp [map_add]
            rw [h, map_add]; ring
          map_smul' := fun c B => by
            have h : (adL A).comp (adL (c • B)) = c • ((adL A).comp (adL B)) := by
              ext C; simp [map_smul]
            rw [h, map_smul]; simp }
      map_add' := fun A₁ A₂ => by
        ext B
        have h : (adL (A₁ + A₂)).comp (adL B) = (adL A₁).comp (adL B) + (adL A₂).comp (adL B) := by
          ext C; simp [map_add]
        change -LinearMap.trace ℝ L ((adL (A₁ + A₂)).comp (adL B)) =
          -LinearMap.trace ℝ L ((adL A₁).comp (adL B)) +
            -LinearMap.trace ℝ L ((adL A₂).comp (adL B))
        rw [h, map_add]; ring
      map_smul' := fun c A => by
        ext B
        have h : (adL (c • A)).comp (adL B) = c • ((adL A).comp (adL B)) := by
          ext C; simp [map_smul]
        change -LinearMap.trace ℝ L ((adL (c • A)).comp (adL B)) =
          (RingHom.id ℝ) c • -LinearMap.trace ℝ L ((adL A).comp (adL B))
        rw [h, map_smul]; simp }
  have hK_symm : ∀ A B : L, KformLin A B = KformLin B A := fun A B => by
    change -LinearMap.trace ℝ L (adL A * adL B) =
      -LinearMap.trace ℝ L (adL B * adL A)
    rw [LinearMap.trace_mul_comm ℝ (adL A) (adL B)]
  have hK_ad_skew : ∀ Z A B : L, KformLin (adL Z A) B + KformLin A (adL Z B) = 0 := by
    intro Z A B
    have h1 : adL (adL Z A) = (adL Z).comp (adL A) - (adL A).comp (adL Z) := by
      apply LinearMap.ext; intro C; exact hjacobi Z A C
    have h2 : adL (adL Z B) = (adL Z).comp (adL B) - (adL B).comp (adL Z) := by
      apply LinearMap.ext; intro C; exact hjacobi Z B C
    have hcomp : (adL (adL Z A)).comp (adL B) + (adL A).comp (adL (adL Z B)) =
        (adL Z).comp ((adL A).comp (adL B)) - ((adL A).comp (adL B)).comp (adL Z) := by
      rw [h1, h2]
      apply LinearMap.ext; intro C
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      abel
    change -LinearMap.trace ℝ L ((adL (adL Z A)).comp (adL B)) +
        -LinearMap.trace ℝ L ((adL A).comp (adL (adL Z B))) = 0
    have hsum : LinearMap.trace ℝ L ((adL (adL Z A)).comp (adL B)) +
        LinearMap.trace ℝ L ((adL A).comp (adL (adL Z B))) = 0 := by
      rw [← map_add (LinearMap.trace ℝ L), hcomp, map_sub (LinearMap.trace ℝ L)]
      exact sub_eq_zero.2 (LinearMap.trace_mul_comm ℝ (adL Z) ((adL A).comp (adL B)))
    linarith
  -- Step 1: Prove `KformLin A A > 0` for every `A ≠ 0` using `DixmierAbelianUnitarization`.
  have hK_pos : ∀ A : L, A ≠ 0 → 0 < KformLin A A :=
    finiteDim_killing_pos_def hk_lie hk_skew hge2 h1d hDixmier
  -- Step 2: Equip `L` with the Killing Hilbert space `K := FormHilb FKill`.
  let FKill : PosDefForm L := ⟨KformLin, hK_symm, hK_pos⟩
  let K := FormHilb FKill
  have : Module.Finite ℝ K := inferInstance
  let adK := finAdK hk_lie FKill
  have hadK_skew : ∀ A : K, (adK A)† = -adK A := by
    intro A
    apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    change KformLin u.val (adL A.val v.val) = -KformLin (adL A.val u.val) v.val
    linarith [hK_ad_skew A.val u.val v.val]
  have hadK_self : ∀ A : K, adK A A = 0 := fun A =>
    FormHilb.ext (Subtype.ext (by change opBracket A.val.1 A.val.1 = 0; simp [opBracket]))
  have hadK_zero_left : ∀ A : K, adK 0 A = 0 := fun A =>
    FormHilb.ext (Subtype.ext (by change opBracket 0 A.val.1 = 0; simp [opBracket]))
  have hadK_smul_left : ∀ (c : ℝ) (A B : K), adK (c • A) B = c • adK A B := fun c A B =>
    FormHilb.ext (Subtype.ext (by
      change opBracket (c • A.val.1) B.val.1 = c • opBracket A.val.1 B.val.1
      simp [opBracket, smul_sub]))
  -- Step 3: Extract an exact `su(2)` triple `(j₁, j₂, j₃)` inside `K` from a nonzero `A : K`.
  have hntK : Nontrivial K := by
    have hgt1 : 1 < Module.finrank ℝ K := by
      rw [(FormHilb.toLinearEquiv FKill).finrank_eq]; omega
    exact Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.zero_lt_of_lt hgt1)
  obtain ⟨A₀, hA₀⟩ := exists_ne (0 : K)
  let T : K →L[ℝ] K := -(adK A₀ * adK A₀)
  have hT_adj : T† = T := by
    simp [T, map_neg, adjoint_mul_eq, hadK_skew A₀]
  have hT_ne : T ≠ 0 := by
    intro h0
    have hKpos := hK_pos A₀.val (fun h => hA₀ (FormHilb.ext h))
    have hzero : ∀ B : K, adK A₀ B = 0 := fun B => by
      have h1 : ⟪T B, B⟫_ℝ = 0 := by rw [h0]; simp
      have h2 : ⟪T B, B⟫_ℝ = ‖adK A₀ B‖ ^ 2 := by
        change ⟪-(adK A₀ (adK A₀ B)), B⟫_ℝ = _
        rw [inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right, hadK_skew A₀,
          neg_apply, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (h2.symm.trans h1))
    -- Contradicts `dim L ≥ 2` and `h1d`!
    have hspan : ∀ B : L, B ∈ Submodule.span ℝ ({A₀.val} : Set L) := by
      intro B
      have hbr : opBracket A₀.val.1 B.1 = 0 :=
        congrArg Subtype.val (congrArg FormHilb.val (hzero ⟨B⟩))
      obtain ⟨c, hc⟩ := h1d A₀.val.1 A₀.val.2 (fun h => hA₀ (FormHilb.ext (Subtype.ext h))) B.1 B.2 hbr
      rw [show B = c • A₀.val from Subtype.ext hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have htop : Submodule.span ℝ ({A₀.val} : Set L) = ⊤ := eq_top_iff.2 fun B _ => hspan B
    have hfin_le : Module.finrank ℝ L ≤ 1 := by
      rw [← finrank_top (R := ℝ) (M := L), ← htop]
      exact (finrank_span_le_card ({A₀.val} : Set L)).trans (by simp)
    omega
  have hT_pos_norm : 0 < ‖T‖ := by
    by_contra hle; push Not at hle
    apply hT_ne
    apply ContinuousLinearMap.ext; intro v
    have hv : ‖T v‖ ≤ 0 := (T.le_opNorm v).trans (mul_nonpos_of_nonpos_of_nonneg hle (norm_nonneg v))
    exact norm_eq_zero.1 (le_antisymm hv (norm_nonneg _))
  -- Cut `T` at `‖T‖ / 2` to isolate a strictly positive eigenvalue `μ ≥ ‖T‖ / 2 > 0`!
  obtain ⟨Pcut, hPcut_id, hPcut_adj, hPcut_comm, hPcut_le, hPcut_ge⟩ :=
    hSpec ℝ K T hT_adj (‖T‖ / 2)
  have hPcut : IsOrthProj Pcut := ⟨hPcut_id, hPcut_adj⟩
  let Qcut : K →L[ℝ] K := (1 : K →L[ℝ] K) - Pcut
  have hQcut : IsOrthProj Qcut := isOrthProj_one_sub hPcut
  have hQcut_ne : Qcut ≠ 0 := by
    intro h0
    have hP1 : Pcut = 1 := (sub_eq_zero.1 h0).symm
    have hle : ‖T‖ ≤ ‖T‖ / 2 := norm_le_of_selfAdjoint_quad_bound hT_adj (by positivity) fun v => by
      have hnn : 0 ≤ ⟪T v, v⟫_ℝ := by
        change 0 ≤ ⟪-(adK A₀ (adK A₀ v)), v⟫_ℝ
        rw [inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right, hadK_skew A₀,
          neg_apply, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
        exact sq_nonneg _
      rw [RCLike.re_to_real, abs_of_nonneg hnn]
      simpa [hP1] using hPcut_le v
    linarith
  have hsub_ne : ∀ R₁ R₂ : K →L[ℝ] K, IsOrthProj R₁ → IsOrthProj R₂ → R₁ * R₂ = R₂ * R₁ →
      R₁ ≠ 0 → R₁ * R₂ ≠ 0 ∨ R₁ * ((1 : K →L[ℝ] K) - R₂) ≠ 0 := by
    intro R₁ R₂ _ _ _ hR0; by_contra h; push Not at h; apply hR0
    calc R₁ = R₁ * R₂ + R₁ * ((1 : K →L[ℝ] K) - R₂) := by noncomm_ring
      _ = 0 := by rw [h.1, h.2, add_zero]
  obtain ⟨μvec, hμvec⟩ := exists_joint_approx_spectrum_of_subadditive hSpec
    (d := 1) (fun _ => T) (fun _ => hT_adj) (fun _ _ => rfl)
    hQcut (fun _ => by simp [Qcut, sub_mul, mul_sub, hPcut_comm T rfl])
    (fun R => R ≠ 0) hsub_ne hQcut_ne
  set μ : ℝ := μvec 0
  -- Extract unit approximate eigenvectors `u n` in `ran Qcut`, take compact cluster point `u`!
  have hseq : ∀ n : ℕ, ∃ u : K, ‖u‖ = 1 ∧ Qcut u = u ∧
      ‖(T - μ • (1 : K →L[ℝ] K)) u‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨R, hR, hQR, _, hR0, hloc⟩ := hμvec (1 / ((n : ℝ) + 1)) (by positivity)
    have hex : ∃ v : K, R v ≠ 0 := by by_contra h; push Not at h; exact hR0 (ContinuousLinearMap.ext h)
    obtain ⟨v, hv⟩ := hex
    let u : K := ‖R v‖⁻¹ • R v
    have hRu : R u = u := by simp only [u, map_smul]; congr 1; exact DFunLike.congr_fun hR.1 v
    have hQu : Qcut u = u := by
      have := DFunLike.congr_fun hQR u
      rw [mul_apply_eq_comp, hRu] at this
      exact this
    have hu1 : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.2 hv),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    refine ⟨u, hu1, hQu, ?_⟩
    have h := hloc 0 u; rwa [hRu, hu1, mul_one] at h
  choose useq hu1 huQ huT using hseq
  obtain ⟨u, hu_sph, φsub, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : K) 1).tendsto_subseq fun n => by
      rw [Metric.mem_sphere, dist_zero_right]; exact hu1 n
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
  have hTu : T u = μ • u := by
    have hlim1 : Tendsto (fun n => ‖(T - μ • (1 : K →L[ℝ] K)) (useq (φsub n))‖) atTop
        (𝓝 ‖(T - μ • (1 : K →L[ℝ] K)) u‖) :=
      ((T - μ • (1 : K →L[ℝ] K)).continuous.tendsto u |>.comp hφ_lim).norm
    have hlim0 : Tendsto (fun n => ‖(T - μ • (1 : K →L[ℝ] K)) (useq (φsub n))‖) atTop (𝓝 0) :=
      squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun _ => norm_nonneg _)
        (fun n => (huT (φsub n)).trans
          (one_div_le_one_div_of_le (by positivity) (by
            have : (n : ℝ) ≤ (φsub n : ℝ) := by exact_mod_cast hφ_mono.id_le n
            linarith)))
        (by simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
    exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique hlim1 hlim0))
  have hu_Q : Qcut u = u := tendsto_nhds_unique
    (Qcut.continuous.tendsto u |>.comp hφ_lim) (hφ_lim.congr fun n => (huQ (φsub n)).symm)
  have hμ_pos : 0 < μ := by
    have hge := hPcut_ge u
    change (‖T‖ / 2) * ‖Qcut u‖ ^ 2 ≤ ⟪T (Qcut u), Qcut u⟫_ℝ at hge
    rw [hu_Q, hTu, hu_norm, one_pow, mul_one, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one] at hge
    linarith
  -- Construct exact `su(2)` triple `e₁, e₂, e₃ : K`!
  set ω : ℝ := Real.sqrt μ
  have hω_pos : 0 < ω := Real.sqrt_pos.2 hμ_pos
  have hω_sq : ω ^ 2 = μ := Real.sq_sqrt hμ_pos.le
  let B₀ : K := u
  let C₀ : K := ω⁻¹ • adK A₀ u
  have hAB : adK A₀ B₀ = ω • C₀ := by
    simp [B₀, C₀, smul_smul, mul_inv_cancel₀ hω_pos.ne']
  have hAC : adK A₀ C₀ = (-ω) • B₀ := by
    have hnegT : adK A₀ (adK A₀ u) = (-μ) • u := by
      have h1 : -(adK A₀ (adK A₀ u)) = μ • u := hTu
      rw [neg_smul]; exact neg_eq_iff_eq_neg.1 h1
    simp only [B₀, C₀, map_smul, hnegT, smul_smul]
    congr 1; rw [← hω_sq]; field_simp [hω_pos.ne']
  have hA_BC : adK A₀ (adK B₀ C₀) = 0 := by
    have hjac := hjacobi A₀.val B₀.val C₀.val
    have h1 : adK A₀ (adK B₀ C₀) = adK (adK A₀ B₀) C₀ + adK B₀ (adK A₀ C₀) := by
      apply FormHilb.ext
      change adL A₀.val (adL B₀.val C₀.val) =
        adL (adL A₀.val B₀.val) C₀.val + adL B₀.val (adL A₀.val C₀.val)
      rw [hjac]; abel
    rw [h1, hAB, hAC]
    have hcc : adK C₀ C₀ = 0 := hadK_self C₀
    have hbb : adK B₀ B₀ = 0 := hadK_self B₀
    have hsm1 : adK (ω • C₀) C₀ = ω • adK C₀ C₀ := by
      apply FormHilb.ext; change adL (ω • C₀.val) C₀.val = ω • adL C₀.val C₀.val; simp [map_smul]
    have hsm2 : adK B₀ ((-ω) • B₀) = (-ω) • adK B₀ B₀ := by
      apply FormHilb.ext; change adL B₀.val ((-ω) • B₀.val) = (-ω) • adL B₀.val B₀.val; simp [map_smul]
    rw [hsm1, hsm2, hcc, hbb, smul_zero, smul_zero, add_zero]
  obtain ⟨κ, hκ_eq⟩ := h1d A₀.val.1 A₀.val.2 (fun h => hA₀ (FormHilb.ext (Subtype.ext h)))
    (adK B₀ C₀).val.1 (adK B₀ C₀).val.2 (congrArg Subtype.val (congrArg FormHilb.val hA_BC))
  have hBC : adK B₀ C₀ = κ • A₀ := FormHilb.ext (Subtype.ext hκ_eq)
  have hκ_pos : 0 < κ := by
    have h1 : ⟪adK B₀ C₀, A₀⟫_ℝ = κ * ‖A₀‖ ^ 2 := by
      rw [hBC, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have h2 : ⟪adK B₀ C₀, A₀⟫_ℝ = ω * ‖B₀‖ ^ 2 := by
      have hskew : ⟪adK B₀ C₀, A₀⟫_ℝ = -⟪C₀, adK B₀ A₀⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hadK_skew B₀, neg_apply,
          inner_neg_right]
      have hanti : adK B₀ A₀ = -adK A₀ B₀ := by
        apply FormHilb.ext; apply Subtype.ext; change opBracket B₀.val.1 A₀.val.1 = -(opBracket A₀.val.1 B₀.val.1)
        simp [opBracket]
      rw [hskew, hanti, hAB, inner_neg_right, neg_neg, inner_smul_right]
      have hC_norm : ⟪C₀, C₀⟫_ℝ = ‖B₀‖ ^ 2 := by
        have : ⟪C₀, C₀⟫_ℝ = ω⁻¹ ^ 2 * ⟪adK A₀ B₀, adK A₀ B₀⟫_ℝ := by
          simp only [C₀, B₀, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
        rw [this]
        have h3 : ⟪adK A₀ B₀, adK A₀ B₀⟫_ℝ = μ * ‖B₀‖ ^ 2 := by
          rw [← ContinuousLinearMap.adjoint_inner_right, hadK_skew A₀,
            neg_apply, inner_neg_right]
          change -⟪B₀, (adK A₀ * adK A₀) B₀⟫_ℝ = _
          have : -(adK A₀ * adK A₀) B₀ = μ • B₀ := hTu
          rw [← inner_neg_right, show -((adK A₀ * adK A₀) B₀) = μ • B₀ from this,
            inner_smul_right, real_inner_self_eq_norm_sq]
        rw [h3, ← hω_sq]; field_simp [hω_pos.ne']
      rw [hC_norm]
    have hA_sq : 0 < ‖A₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hA₀)
    have hB_sq : ‖B₀‖ ^ 2 = 1 := by rw [show B₀ = u from rfl, hu_norm, one_pow]
    nlinarith
  set sKW : ℝ := Real.sqrt (κ * ω)
  have hsKW_pos : 0 < sKW := Real.sqrt_pos.2 (mul_pos hκ_pos hω_pos)
  have hsKW_sq : sKW ^ 2 = κ * ω := Real.sq_sqrt (mul_pos hκ_pos hω_pos).le
  let e₁ : K := (2 / sKW) • B₀
  let e₂ : K := (2 / sKW) • C₀
  let e₃ : K := (2 / ω) • A₀
  have hbr12 : adK e₁ e₂ = (2 : ℝ) • e₃ := by
    have hsm : adK e₁ e₂ = ((2 / sKW) * (2 / sKW)) • adK B₀ C₀ := by
      dsimp only [e₁, e₂]; rw [hadK_smul_left, map_smul, smul_smul]
    rw [hsm, hBC, smul_smul]
    dsimp only [e₃]; rw [smul_smul]; congr 1
    have hsq : sKW * sKW = κ * ω := by rw [← sq, hsKW_sq]
    field_simp [hsKW_pos.ne', hω_pos.ne']
    nlinarith [hsq]
  have hbr31 : adK e₃ e₁ = (2 : ℝ) • e₂ := by
    have hsm : adK e₃ e₁ = ((2 / ω) * (2 / sKW)) • adK A₀ B₀ := by
      dsimp only [e₃, e₁]; rw [hadK_smul_left, map_smul, smul_smul]
    rw [hsm, hAB, smul_smul]
    change (((2 / ω) * (2 / sKW)) * ω) • C₀ = (2 : ℝ) • ((2 / sKW) • C₀)
    rw [smul_smul (2 : ℝ) (2 / sKW) C₀]; congr 1
    field_simp [hω_pos.ne', hsKW_pos.ne']
  have hbr23 : adK e₂ e₃ = (2 : ℝ) • e₁ := by
    have hanti : adK e₂ e₃ = -adK e₃ e₂ := by
      apply FormHilb.ext; apply Subtype.ext
      change opBracket e₂.val.1 e₃.val.1 = -(opBracket e₃.val.1 e₂.val.1); simp [opBracket]
    have hsm : adK e₃ e₂ = ((2 / ω) * (2 / sKW)) • adK A₀ C₀ := by
      dsimp only [e₃, e₂]; rw [hadK_smul_left, map_smul, smul_smul]
    rw [hanti, hsm, hAC, smul_smul, ← neg_smul]
    change (-((2 / ω) * (2 / sKW) * -ω)) • B₀ = (2 : ℝ) • ((2 / sKW) • B₀)
    rw [smul_smul (2 : ℝ) (2 / sKW) B₀]; congr 1
    field_simp [hω_pos.ne', hsKW_pos.ne']
  have he3_ne : e₃ ≠ 0 := smul_ne_zero (div_ne_zero two_ne_zero hω_pos.ne') hA₀
  have he1_ne : e₁ ≠ 0 := smul_ne_zero (div_ne_zero two_ne_zero hsKW_pos.ne')
    (norm_ne_zero_iff.1 (by rw [show B₀ = u from rfl, hu_norm]; norm_num))
  have he2_ne : e₂ ≠ 0 := fun h0 => he1_ne (by
    have h := hbr23; rw [h0] at h
    have hzero : adK (0 : K) e₃ = 0 := hadK_zero_left e₃
    rw [hzero] at h
    exact (smul_eq_zero.1 h.symm).resolve_left two_ne_zero)
  -- Step 4: `(adK e₁, adK e₂, adK e₃)` is a skew-adjoint `su(2)` triple on `K`, and we prove `finrank K = 3`!
  have hsu2_K : IsSU2Triple (adK e₁) (adK e₂) (adK e₃) := by
    refine ⟨hadK_skew e₁, hadK_skew e₂, hadK_skew e₃, ?_, ?_, ?_⟩
    · apply ContinuousLinearMap.ext; intro w; apply FormHilb.ext
      have := hjacobi e₁.val e₂.val w.val
      change adL e₁.val (adL e₂.val w.val) - adL e₂.val (adL e₁.val w.val) =
        (2 : ℝ) • adL e₃.val w.val
      rw [← this, show adL e₁.val e₂.val = (2 : ℝ) • e₃.val from congrArg FormHilb.val hbr12,
        map_smul]; rfl
    · apply ContinuousLinearMap.ext; intro w; apply FormHilb.ext
      have := hjacobi e₂.val e₃.val w.val
      change adL e₂.val (adL e₃.val w.val) - adL e₃.val (adL e₂.val w.val) =
        (2 : ℝ) • adL e₁.val w.val
      rw [← this, show adL e₂.val e₃.val = (2 : ℝ) • e₁.val from congrArg FormHilb.val hbr23,
        map_smul]; rfl
    · apply ContinuousLinearMap.ext; intro w; apply FormHilb.ext
      have := hjacobi e₃.val e₁.val w.val
      change adL e₃.val (adL e₁.val w.val) - adL e₁.val (adL e₃.val w.val) =
        (2 : ℝ) • adL e₂.val w.val
      rw [← this, show adL e₃.val e₁.val = (2 : ℝ) • e₂.val from congrArg FormHilb.val hbr31,
        map_smul]; rfl
  -- `e₁, e₂, e₃` are pairwise orthogonal in `K` with equal squared norm, and lie in `casimirSubspace 2`!
  have he_orth12 : ⟪e₁, e₂⟫_ℝ = 0 := by
    have h := hK_ad_skew e₃.val e₁.val e₁.val
    have : 2 * ⟪adK e₃ e₁, e₁⟫_ℝ = 0 := by
      have h1 : ⟪adK e₃ e₁, e₁⟫_ℝ = KformLin (adL e₃.val e₁.val) e₁.val := rfl
      have h2 : ⟪e₁, adK e₃ e₁⟫_ℝ = KformLin e₁.val (adL e₃.val e₁.val) := rfl
      rw [real_inner_comm] at h2; linarith
    rw [hbr31, inner_smul_left, RCLike.conj_to_real] at this
    rw [real_inner_comm]; linarith
  have he_orth23 : ⟪e₂, e₃⟫_ℝ = 0 := by
    have h := hK_ad_skew e₁.val e₂.val e₂.val
    have : 2 * ⟪adK e₁ e₂, e₂⟫_ℝ = 0 := by
      have h1 : ⟪adK e₁ e₂, e₂⟫_ℝ = KformLin (adL e₁.val e₂.val) e₂.val := rfl
      have h2 : ⟪e₂, adK e₁ e₂⟫_ℝ = KformLin e₂.val (adL e₁.val e₂.val) := rfl
      rw [real_inner_comm] at h2; linarith
    rw [hbr12, inner_smul_left, RCLike.conj_to_real] at this
    rw [real_inner_comm]; linarith
  have he_orth31 : ⟪e₃, e₁⟫_ℝ = 0 := by
    have h := hK_ad_skew e₂.val e₃.val e₃.val
    have : 2 * ⟪adK e₂ e₃, e₃⟫_ℝ = 0 := by
      have h1 : ⟪adK e₂ e₃, e₃⟫_ℝ = KformLin (adL e₂.val e₃.val) e₃.val := rfl
      have h2 : ⟪e₃, adK e₂ e₃⟫_ℝ = KformLin e₃.val (adL e₂.val e₃.val) := rfl
      rw [real_inner_comm] at h2; linarith
    rw [hbr23, inner_smul_left, RCLike.conj_to_real] at this
    rw [real_inner_comm]; linarith
  have he_norm12 : ‖e₁‖ ^ 2 = ‖e₂‖ ^ 2 := by
    have h := hK_ad_skew e₃.val e₁.val e₂.val
    have h1 : KformLin (adL e₃.val e₁.val) e₂.val = 2 * ‖e₂‖ ^ 2 := by
      change ⟪adK e₃ e₁, e₂⟫_ℝ = _
      rw [hbr31, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have h2 : KformLin e₁.val (adL e₃.val e₂.val) = -2 * ‖e₁‖ ^ 2 := by
      have h32 : adK e₃ e₂ = (-2 : ℝ) • e₁ := by
        have hanti : adK e₃ e₂ = -adK e₂ e₃ := by
          apply FormHilb.ext; apply Subtype.ext
          change opBracket e₃.val.1 e₂.val.1 = -(opBracket e₂.val.1 e₃.val.1); simp [opBracket]
        rw [hanti, hbr23, neg_smul]
      change ⟪e₁, adK e₃ e₂⟫_ℝ = _
      rw [h32, inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  have he_norm23 : ‖e₂‖ ^ 2 = ‖e₃‖ ^ 2 := by
    have h := hK_ad_skew e₁.val e₂.val e₃.val
    have h1 : KformLin (adL e₁.val e₂.val) e₃.val = 2 * ‖e₃‖ ^ 2 := by
      change ⟪adK e₁ e₂, e₃⟫_ℝ = _
      rw [hbr12, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have h2 : KformLin e₂.val (adL e₁.val e₃.val) = -2 * ‖e₂‖ ^ 2 := by
      have h13 : adK e₁ e₃ = (-2 : ℝ) • e₂ := by
        have hanti : adK e₁ e₃ = -adK e₃ e₁ := by
          apply FormHilb.ext; apply Subtype.ext
          change opBracket e₁.val.1 e₃.val.1 = -(opBracket e₃.val.1 e₁.val.1); simp [opBracket]
        rw [hanti, hbr31, neg_smul]
      change ⟪e₂, adK e₁ e₃⟫_ℝ = _
      rw [h13, inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  let s : Submodule ℝ K := Submodule.span ℝ ({e₁, e₂, e₃} : Set K)
  have hs_finrank : Module.finrank ℝ s = 3 := by
    have hli : LinearIndependent ℝ ![e₁, e₂, e₃] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_three] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hc
      have h0 : c 0 = 0 := by
        have h := congrArg (fun v => ⟪v, e₁⟫_ℝ) hc
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
          real_inner_self_eq_norm_sq] at h
        rw [real_inner_comm e₁ e₂, he_orth12, he_orth31] at h
        simp only [mul_zero, add_zero] at h
        exact (mul_eq_zero.1 h).resolve_right (sq_pos_of_ne_zero (norm_ne_zero_iff.2 he1_ne)).ne'
      have h1' : c 1 = 0 := by
        have h := congrArg (fun v => ⟪v, e₂⟫_ℝ) hc
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
          real_inner_self_eq_norm_sq] at h
        rw [he_orth12, real_inner_comm e₂ e₃, he_orth23] at h
        simp only [mul_zero, zero_add, add_zero] at h
        exact (mul_eq_zero.1 h).resolve_right (sq_pos_of_ne_zero (norm_ne_zero_iff.2 he2_ne)).ne'
      have h2' : c 2 = 0 := by
        have h := congrArg (fun v => ⟪v, e₃⟫_ℝ) hc
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
          real_inner_self_eq_norm_sq] at h
        rw [real_inner_comm e₃ e₁, he_orth31, he_orth23] at h
        simp only [mul_zero, zero_add] at h
        exact (mul_eq_zero.1 h).resolve_right (sq_pos_of_ne_zero (norm_ne_zero_iff.2 he3_ne)).ne'
      intro i; fin_cases i <;> assumption
    have hrange : Set.range ![e₁, e₂, e₃] = {e₁, e₂, e₃} := by
      ext x; simp; tauto
    change Module.finrank ℝ (Submodule.span ℝ ({e₁, e₂, e₃} : Set K)) = 3
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  -- Prove `s = ⊤` (so `finrank L = finrank K = 3`)!
  have hs_top : s = ⊤ :=
    finiteDim_su2_span_eq_top hk_lie h1d hSpec hPW FKill hjacobi hK_ad_skew hadK_skew
      e₁ e₂ e₃ he1_ne he2_ne he3_ne hbr12 hbr23 hbr31 hsu2_K
      he_orth12 he_orth23 he_orth31 he_norm12 he_norm23 hs_finrank
  have hfin3 : Module.finrank ℝ L = 3 := by
    rw [← (FormHilb.toLinearEquiv FKill).finrank_eq, ← finrank_top (R := ℝ) (M := K), ← hs_top]
    exact hs_finrank
  exact ⟨hfin3, e₁.val.1, e₂.val.1, e₃.val.1, e₁.val.2, e₂.val.2, e₃.val.2,
    fun h => he1_ne (FormHilb.ext (Subtype.ext h)),
    fun h => he2_ne (FormHilb.ext (Subtype.ext h)),
    fun h => he3_ne (FormHilb.ext (Subtype.ext h)),
    congrArg Subtype.val (congrArg FormHilb.val hbr12),
    congrArg Subtype.val (congrArg FormHilb.val hbr23),
    congrArg Subtype.val (congrArg FormHilb.val hbr31)⟩

end FiniteDimClassification

end MicrotransitiveBanachSpacesAreHilbert.Problem15

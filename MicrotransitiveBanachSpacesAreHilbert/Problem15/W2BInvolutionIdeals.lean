/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.RieszLemma
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BIrreducibility
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BSliceKillAndSchur
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BComplexify

/-!
# Theorem A4.1: Involution Ideal Classification and Closed-Range Quotients

For a non-Euclidean complete `Λ`-LT real Banach space `Y` (`dim Y ≥ 2`, `Λ ≥ 1`) admitting a
nontrivial isometric involution `g : Y ≃ₗᵢ[ℝ] Y`:

* `invPosSubspace g` (`Y_+`), `invNegSubspace g` (`Y_-`), `invEvenZ g` (`Z_+`),
  `invOddZ g` (`Z_-`), `invRestrictPos` / `invRestrictNeg` (`ρ_±`), `invIdealNeg` (`I_-`),
  `invFixGroupNeg` (`H_-`).
* `involution_not_irreducible_neg` (Theorem A4.1(2)): `H_-` does not act topologically
  irreducibly on `Y_-`.
* `involution_ideal_dim_neg` (Theorem A4.1(3)): `dim I_- ∈ {0, 1, 3}`; when `dim I_- = 1`,
  every `S ∈ I_-` satisfies `(ρ_- S)² = -‖S‖² I_{Y_-}`; when `dim I_- = 3`, `I_-` has an
  `su(2)` basis.
* `involution_restrict_closed_range_pos` (Theorem A4.1(4)): `ρ_+(Z_+)` is norm-closed in
  `L(Y_+)`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace InnerProduct

universe u

section InvolutionDefs

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Positive eigenspace `Y_+ = ker(g - 1)` of an isometric involution `g`. -/
def invPosSubspace (g : Y ≃ₗᵢ[ℝ] Y) : Submodule ℝ Y :=
  LinearMap.ker (((g : Y →L[ℝ] Y) - 1) : Y →ₗ[ℝ] Y)

/-- Negative eigenspace `Y_- = ker(g + 1)` of an isometric involution `g`. -/
def invNegSubspace (g : Y ≃ₗᵢ[ℝ] Y) : Submodule ℝ Y :=
  LinearMap.ker (((g : Y →L[ℝ] Y) + 1) : Y →ₗ[ℝ] Y)

/-- Even part `Z_+ = {S ∈ Z(Y) : g S = S g}`. -/
def invEvenZ (g : Y ≃ₗᵢ[ℝ] Y) : Set (Y →L[ℝ] Y) :=
  {S ∈ ZSet Y | (g : Y →L[ℝ] Y) * S = S * (g : Y →L[ℝ] Y)}

/-- Odd part `Z_- = {S ∈ Z(Y) : g S = -S g}`. -/
def invOddZ (g : Y ≃ₗᵢ[ℝ] Y) : Set (Y →L[ℝ] Y) :=
  {S ∈ ZSet Y | (g : Y →L[ℝ] Y) * S = -(S * (g : Y →L[ℝ] Y))}

/-- Kernel ideal `I_- = {S ∈ Z_+ : S|_{Y_+} = 0}`. -/
def invIdealNeg (g : Y ≃ₗᵢ[ℝ] Y) : Set (Y →L[ℝ] Y) :=
  {S ∈ invEvenZ g | ∀ y ∈ invPosSubspace g, S y = 0}

/-- Subgroup `H_- = {h ∈ Iso(Y) : h|_{Y_+} = I_{Y_+} ∧ h g = g h}`. -/
def invFixGroupNeg (g : Y ≃ₗᵢ[ℝ] Y) : Subgroup (Y ≃ₗᵢ[ℝ] Y) where
  carrier := {h | (∀ y ∈ invPosSubspace g, h y = y) ∧ (∀ y, h (g y) = g (h y))}
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' {a b} ha hb := ⟨fun y hy => by change a (b y) = y; rw [hb.1 y hy, ha.1 y hy],
    fun y => by change a (b (g y)) = g (a (b y)); rw [hb.2 y, ha.2]⟩
  inv_mem' {h} hh :=
    ⟨fun y hy => h.injective (by change h (h.symm y) = h y; rw [h.apply_symm_apply, hh.1 y hy]),
     fun y => h.injective (by
       change h (h.symm (g y)) = h (g (h.symm y))
       rw [h.apply_symm_apply, hh.2, h.apply_symm_apply])⟩

/-- Norm-1 projection `P_+ = (1 + g)/2` onto `Y_+`. -/
noncomputable def invProjPos (g : Y ≃ₗᵢ[ℝ] Y) : Y →L[ℝ] Y :=
  (1 / 2 : ℝ) • ((1 : Y →L[ℝ] Y) + (g : Y →L[ℝ] Y))

/-- Norm-1 projection `P_- = (1 - g)/2` onto `Y_-`. -/
noncomputable def invProjNeg (g : Y ≃ₗᵢ[ℝ] Y) : Y →L[ℝ] Y :=
  (1 / 2 : ℝ) • ((1 : Y →L[ℝ] Y) - (g : Y →L[ℝ] Y))

theorem isClosed_invPosSubspace (g : Y ≃ₗᵢ[ℝ] Y) : IsClosed (invPosSubspace g : Set Y) :=
  isClosed_singleton.preimage ((g : Y →L[ℝ] Y) - 1).continuous

theorem isClosed_invNegSubspace (g : Y ≃ₗᵢ[ℝ] Y) : IsClosed (invNegSubspace g : Set Y) :=
  isClosed_singleton.preimage ((g : Y →L[ℝ] Y) + 1).continuous

theorem mem_invPosSubspace_iff (g : Y ≃ₗᵢ[ℝ] Y) (y : Y) :
    y ∈ invPosSubspace g ↔ g y = y := sub_eq_zero

theorem mem_invNegSubspace_iff (g : Y ≃ₗᵢ[ℝ] Y) (y : Y) :
    y ∈ invNegSubspace g ↔ g y = -y := add_eq_zero_iff_eq_neg

theorem invProjPos_idem {g : Y ≃ₗᵢ[ℝ] Y} (hg2 : ∀ y, g (g y) = y) :
    (invProjPos g).comp (invProjPos g) = invProjPos g := by
  ext y
  change (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (y + g y) + g ((1 / 2 : ℝ) • (y + g y))) =
    (1 / 2 : ℝ) • (y + g y)
  rw [map_smul, map_add, hg2, ← smul_add, smul_smul]
  have : y + g y + (g y + y) = (2 : ℝ) • (y + g y) := by rw [two_smul]; abel
  rw [this, smul_smul]; congr 1; norm_num

theorem invProjNeg_idem {g : Y ≃ₗᵢ[ℝ] Y} (hg2 : ∀ y, g (g y) = y) :
    (invProjNeg g).comp (invProjNeg g) = invProjNeg g := by
  ext y
  change (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (y - g y) - g ((1 / 2 : ℝ) • (y - g y))) =
    (1 / 2 : ℝ) • (y - g y)
  rw [map_smul, map_sub, hg2, ← smul_sub, smul_smul]
  have : y - g y - (g y - y) = (2 : ℝ) • (y - g y) := by rw [two_smul]; abel
  rw [this, smul_smul]; congr 1; norm_num

theorem norm_invProjPos_le (g : Y ≃ₗᵢ[ℝ] Y) : ‖invProjPos g‖ ≤ 1 := by
  have hg1 : ‖(g : Y →L[ℝ] Y)‖ ≤ 1 := g.toLinearIsometry.norm_toContinuousLinearMap_le
  have h1 : ‖(1 : Y →L[ℝ] Y) + (g : Y →L[ℝ] Y)‖ ≤ 2 :=
    (norm_add_le _ _).trans (by
      linarith [(show ‖(1 : Y →L[ℝ] Y)‖ ≤ 1 from
        ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Y))])
  calc ‖invProjPos g‖ = (1 / 2 : ℝ) * ‖(1 : Y →L[ℝ] Y) + (g : Y →L[ℝ] Y)‖ := by
        rw [invProjPos, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * 2 := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = 1 := by norm_num

theorem norm_invProjNeg_le (g : Y ≃ₗᵢ[ℝ] Y) : ‖invProjNeg g‖ ≤ 1 := by
  have hg1 : ‖(g : Y →L[ℝ] Y)‖ ≤ 1 := g.toLinearIsometry.norm_toContinuousLinearMap_le
  have h1 : ‖(1 : Y →L[ℝ] Y) - (g : Y →L[ℝ] Y)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      linarith [(show ‖(1 : Y →L[ℝ] Y)‖ ≤ 1 from
        ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Y))])
  calc ‖invProjNeg g‖ = (1 / 2 : ℝ) * ‖(1 : Y →L[ℝ] Y) - (g : Y →L[ℝ] Y)‖ := by
        rw [invProjNeg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ (1 / 2 : ℝ) * 2 := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = 1 := by norm_num

/-- Restriction map `ρ_+ : L(Y) → L(Y_+)` given by `S ↦ P_+ S|_{Y_+}`. -/
noncomputable def invRestrictPos (g : Y ≃ₗᵢ[ℝ] Y) (hg2 : ∀ y, g (g y) = y) (S : Y →L[ℝ] Y) :
    invPosSubspace g →L[ℝ] invPosSubspace g :=
  ((invProjPos g).comp (S.comp (invPosSubspace g).subtypeL)).codRestrict (invPosSubspace g)
    fun y => by
      change g ((1 / 2 : ℝ) • (S y.1 + g (S y.1))) - (1 / 2 : ℝ) • (S y.1 + g (S y.1)) = 0
      rw [map_smul, map_add, hg2, add_comm, sub_self]

/-- Restriction map `ρ_- : L(Y) → L(Y_-)` given by `S ↦ P_- S|_{Y_-}`. -/
noncomputable def invRestrictNeg (g : Y ≃ₗᵢ[ℝ] Y) (hg2 : ∀ y, g (g y) = y) (S : Y →L[ℝ] Y) :
    invNegSubspace g →L[ℝ] invNegSubspace g :=
  ((invProjNeg g).comp (S.comp (invNegSubspace g).subtypeL)).codRestrict (invNegSubspace g)
    fun y => by
      change g ((1 / 2 : ℝ) • (S y.1 - g (S y.1))) + (1 / 2 : ℝ) • (S y.1 - g (S y.1)) = 0
      rw [map_smul, map_sub, hg2, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]

theorem invRestrictPos_apply_of_comm {g : Y ≃ₗᵢ[ℝ] Y} (hg2 : ∀ y, g (g y) = y)
    {S : Y →L[ℝ] Y} (hS : (g : Y →L[ℝ] Y) * S = S * (g : Y →L[ℝ] Y)) (y : invPosSubspace g) :
    (invRestrictPos g hg2 S y : Y) = S y.1 := by
  have hy : g y.1 = y.1 := sub_eq_zero.1 y.2
  have hgSy : g (S y.1) = S y.1 := by
    have := congrArg (fun T : Y →L[ℝ] Y => T y.1) hS
    simpa [hy] using this
  change (1 / 2 : ℝ) • (S y.1 + g (S y.1)) = S y.1
  rw [hgSy, ← two_smul ℝ, smul_smul]; norm_num

theorem invRestrictNeg_apply_of_comm {g : Y ≃ₗᵢ[ℝ] Y} (hg2 : ∀ y, g (g y) = y)
    {S : Y →L[ℝ] Y} (hS : (g : Y →L[ℝ] Y) * S = S * (g : Y →L[ℝ] Y)) (y : invNegSubspace g) :
    (invRestrictNeg g hg2 S y : Y) = S y.1 := by
  have hy : g y.1 = -y.1 := add_eq_zero_iff_eq_neg.1 y.2
  have hgSy : g (S y.1) = -S y.1 := by
    have := congrArg (fun T : Y →L[ℝ] Y => T y.1) hS
    simpa [hy, map_neg] using this
  change (1 / 2 : ℝ) • (S y.1 - g (S y.1)) = S y.1
  rw [hgSy, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num

theorem norm_invRestrictNeg_eq_of_mem_ideal {g : Y ≃ₗᵢ[ℝ] Y} (hg2 : ∀ y, g (g y) = y)
    {S : Y →L[ℝ] Y} (hS : S ∈ invIdealNeg g) :
    ‖invRestrictNeg g hg2 S‖ = ‖S‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun y => ?_
    change ‖(invRestrictNeg g hg2 S y : Y)‖ ≤ ‖S‖ * ‖y.1‖
    rw [invRestrictNeg_apply_of_comm hg2 hS.1.2 y]
    exact S.le_opNorm y.1
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (invRestrictNeg g hg2 S)) fun y => ?_
    have hmemP : invProjPos g y ∈ invPosSubspace g := by
      change g ((1 / 2 : ℝ) • (y + g y)) - (1 / 2 : ℝ) • (y + g y) = 0
      rw [map_smul, map_add, hg2, add_comm, sub_self]
    have hmemM : invProjNeg g y ∈ invNegSubspace g := by
      change g ((1 / 2 : ℝ) • (y - g y)) + (1 / 2 : ℝ) • (y - g y) = 0
      rw [map_smul, map_sub, hg2, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
    have hy : y = invProjPos g y + invProjNeg g y := by
      change y = (1 / 2 : ℝ) • (y + g y) + (1 / 2 : ℝ) • (y - g y)
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ y, smul_smul]; norm_num
    have hSy : S y = S (invProjNeg g y) := by
      conv_lhs => rw [hy]
      rw [map_add, hS.2 _ hmemP, zero_add]
    rw [hSy, ← invRestrictNeg_apply_of_comm hg2 hS.1.2 ⟨invProjNeg g y, hmemM⟩]
    calc ‖(invRestrictNeg g hg2 S ⟨invProjNeg g y, hmemM⟩ : Y)‖
        ≤ ‖invRestrictNeg g hg2 S‖ * ‖invProjNeg g y‖ := (invRestrictNeg g hg2 S).le_opNorm _
      _ ≤ ‖invRestrictNeg g hg2 S‖ * (‖invProjNeg g‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left ((invProjNeg g).le_opNorm y) (norm_nonneg (invRestrictNeg g hg2 S))
      _ ≤ ‖invRestrictNeg g hg2 S‖ * (1 * ‖y‖) := by gcongr; exact norm_invProjNeg_le g
      _ = ‖invRestrictNeg g hg2 S‖ * ‖y‖ := by ring

theorem isNormClosedLieSubalgebra_invEvenZ [CompleteSpace Y] (g : Y ≃ₗᵢ[ℝ] Y)
    (hLumer : LumerSkewHermitian.{u}) : IsNormClosedLieSubalgebra (invEvenZ g) := by
  have hZ := isNormClosedLieSubalgebra_ZSet (E := Y) hLumer
  refine ⟨hZ.1.inter (isClosed_eq (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const)), ⟨hZ.2.1, by simp⟩,
    fun A hA B hB => ⟨hZ.2.2.1 A hA.1 B hB.1, by rw [mul_add, add_mul, hA.2, hB.2]⟩,
    fun c A hA => ⟨hZ.2.2.2.1 c A hA.1, by rw [mul_smul_comm, smul_mul_assoc, hA.2]⟩,
    fun A hA B hB => ⟨hZ.2.2.2.2 A hA.1 B hB.1, ?_⟩⟩
  simp only [opBracket, mul_sub, sub_mul, ← mul_assoc]
  rw [hA.2, mul_assoc A, hB.2, ← mul_assoc A, mul_assoc B, hA.2, ← mul_assoc B]

theorem isNormClosedLieSubalgebra_invIdealNeg [CompleteSpace Y] (g : Y ≃ₗᵢ[ℝ] Y)
    (hLumer : LumerSkewHermitian.{u}) : IsNormClosedLieSubalgebra (invIdealNeg g) := by
  have hE := isNormClosedLieSubalgebra_invEvenZ g hLumer
  have hclosed : IsClosed (invIdealNeg g) := by
    have hset : invIdealNeg g = invEvenZ g ∩
        ⋂ y : Y, ⋂ _ : y ∈ invPosSubspace g, {S : Y →L[ℝ] Y | S y = 0} := by
      ext S; simp [invIdealNeg]
    rw [hset]
    exact hE.1.inter (isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq (ContinuousLinearMap.apply ℝ Y y).continuous continuous_const)
  refine ⟨hclosed,
    ⟨hE.2.1, fun _ _ => rfl⟩,
    fun A hA B hB => ⟨hE.2.2.1 A hA.1 B hB.1, fun y hy => by simp [hA.2 y hy, hB.2 y hy]⟩,
    fun c A hA => ⟨hE.2.2.2.1 c A hA.1, fun y hy => by simp [hA.2 y hy]⟩,
    fun A hA B hB => ⟨hE.2.2.2.2 A hA.1 B hB.1, fun y hy => by
      change A (B y) - B (A y) = 0; rw [hA.2 y hy, hB.2 y hy, map_zero, map_zero, sub_self]⟩⟩

end InvolutionDefs

section A41Helpers

/-- A bounded multiplicative function `f : ℝ → ℝ` (`f 0 = 1`, `f(s+t) = f s * f t`) is `≡ 1`. -/
theorem bounded_mul_hom_eq_one {f : ℝ → ℝ} (hf0 : f 0 = 1)
    (hadd : ∀ s t, f (s + t) = f s * f t) {c M : ℝ} (hc : 0 < c)
    (hbdd : ∀ t, c ≤ f t ∧ f t ≤ M) (t : ℝ) : f t = 1 := by
  have hpow : ∀ (x : ℝ) (n : ℕ), f ((n : ℝ) * x) = f x ^ n := by
    intro x n
    induction n with
    | zero => simpa using hf0
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hadd, ih, pow_succ]
  have hle1 : ∀ x : ℝ, f x ≤ 1 := by
    intro x
    by_contra hgt
    push Not at hgt
    have htend : Tendsto (fun n : ℕ => f x ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hgt
    rw [tendsto_atTop_atTop] at htend
    obtain ⟨N, hN⟩ := htend (M + 1)
    have h1 := hN N le_rfl
    have h2 := (hbdd ((N : ℝ) * x)).2
    rw [hpow x N] at h2
    linarith
  have h1 : f t ≤ 1 := hle1 t
  have h2 : f (-t) ≤ 1 := hle1 (-t)
  have hprod : f t * f (-t) = 1 := by rw [← hadd, add_neg_cancel, hf0]
  have hpos : 0 < f t := lt_of_lt_of_le hc (hbdd t).1
  nlinarith

/-- If `S ∈ Z(Y)` is `d2F Y x₀`-skew-adjoint (`d2F(S a, b) + d2F(a, S b) = 0`), then `exp(S)`
preserves `d2F Y x₀`. -/
theorem d2F_exp_preserve_of_skew {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {x₀ : Y} {S : Y →L[ℝ] Y}
    (hsk : ∀ a b : Y, d2F Y x₀ (S a) b + d2F Y x₀ a (S b) = 0) (a b : Y) :
    d2F Y x₀ (NormedSpace.exp S a) (NormedSpace.exp S b) = d2F Y x₀ a b := by
  let g : ℝ → ℝ := fun t => d2F Y x₀ (NormedSpace.exp (t • S) a) (NormedSpace.exp (t • S) b)
  have hderiv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hexp_d : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • S))
        (NormedSpace.exp (t • S) * S) t := by
      have h0 := hasDerivAt_exp_smul_zero S
      have hshift : (fun s : ℝ => NormedSpace.exp (s • S)) =
          fun s => NormedSpace.exp (t • S) * NormedSpace.exp ((s - t) • S) := by
        ext s
        rw [← exp_add_of_commute_clm (by
          change (t • S) * ((s - t) • S) = ((s - t) • S) * (t • S)
          rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm])]
        congr 1; rw [← add_smul, add_sub_cancel]
      rw [hshift]
      have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
      have hc : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s - t) • S)) ((1 : ℝ) • S) t :=
        h0.scomp_of_eq t hsub (sub_self t).symm
      have hm := hc.const_mul (NormedSpace.exp (t • S))
      simpa [one_smul] using hm
    have hda : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • S) a)
        (S (NormedSpace.exp (t • S) a)) t := by
      have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • S) a)
          ((NormedSpace.exp (t • S) * S) a) t :=
        (ContinuousLinearMap.apply ℝ Y a).hasFDerivAt.comp_hasDerivAt t hexp_d
      have hcomm : NormedSpace.exp (t • S) * S = S * NormedSpace.exp (t • S) :=
        ((Commute.refl S).smul_left t).exp_left
      rwa [hcomm] at h1
    have hdb : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • S) b)
        (S (NormedSpace.exp (t • S) b)) t := by
      have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • S) b)
          ((NormedSpace.exp (t • S) * S) b) t :=
        (ContinuousLinearMap.apply ℝ Y b).hasFDerivAt.comp_hasDerivAt t hexp_d
      have hcomm : NormedSpace.exp (t • S) * S = S * NormedSpace.exp (t • S) :=
        ((Commute.refl S).smul_left t).exp_left
      rwa [hcomm] at h1
    have hd1 : HasDerivAt (fun s : ℝ => d2F Y x₀ (NormedSpace.exp (s • S) a))
        (d2F Y x₀ (S (NormedSpace.exp (t • S) a))) t :=
      (d2F Y x₀).hasFDerivAt.comp_hasDerivAt t hda
    have hd := hd1.clm_apply hdb
    convert hd using 1
    exact (hsk (NormedSpace.exp (t • S) a) (NormedSpace.exp (t • S) b)).symm
  have hconst := is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) 1 0
  simpa [g, one_smul, zero_smul, NormedSpace.exp_zero] using hconst

/-- If `l ⊆ L(Y)` is a norm-closed subspace invariant under `ad_A` (`opBracket A ·`), then
`exp(A) * X * exp(-A) ∈ l` for all `X ∈ l`. -/
theorem exp_conj_mem_of_ideal {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {l : Set (Y →L[ℝ] Y)} (hl_closed : IsClosed l)
    (hl_zero : (0 : Y →L[ℝ] Y) ∈ l) (hl_add : ∀ X ∈ l, ∀ Z ∈ l, X + Z ∈ l)
    (hl_smul : ∀ (c : ℝ), ∀ X ∈ l, c • X ∈ l)
    {A : Y →L[ℝ] Y} (had : ∀ X ∈ l, opBracket A X ∈ l) {X : Y →L[ℝ] Y} (hX : X ∈ l) :
    NormedSpace.exp A * X * NormedSpace.exp (-A) ∈ l := by
  let f : ℕ → (Y →L[ℝ] Y) := fun k => ((k.factorial : ℝ)⁻¹) • (A ^ k * X)
  let g : ℕ → (Y →L[ℝ] Y) := fun k => ((k.factorial : ℝ)⁻¹) • ((-A) ^ k)
  have hf_norm : Summable fun k => ‖f k‖ := by
    refine ((NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A).mul_right ‖X‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun k => ?_
    dsimp [f]
    rw [← smul_mul_assoc]
    exact norm_mul_le _ _
  have hg_norm : Summable fun k => ‖g k‖ :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (-A)
  have htsum_f : ∑' k, f k = NormedSpace.exp A * X := by
    have hA : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k) (NormedSpace.exp A) := by
      simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A
    have hAX : HasSum f (NormedSpace.exp A * X) := by
      simpa [f, smul_mul_assoc] using hA.mul_right X
    exact hAX.tsum_eq
  have htsum_g : ∑' k, g k = NormedSpace.exp (-A) := by
    have hnegA : HasSum g (NormedSpace.exp (-A)) := by
      simpa [g, NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (-A)
    exact hnegA.tsum_eq
  have hprod : HasSum (fun n => ∑ k ∈ Finset.range (n + 1), f k * g (n - k))
      (NormedSpace.exp A * X * NormedSpace.exp (-A)) := by
    rw [← htsum_f, ← htsum_g]
    exact hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  let adPow : ℕ → (Y →L[ℝ] Y) := fun n => Nat.rec X (fun _ prev => opBracket A prev) n
  have hadPow_mem : ∀ n, adPow n ∈ l := by
    intro n
    induction n with
    | zero => exact hX
    | succ n ih => exact had _ ih
  have hadPow_eq : ∀ n, adPow n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) • (A ^ k * X * (-A) ^ (n - k)) := by
    intro n
    induction n with
    | zero => simp [adPow]
    | succ n ih =>
      have hstep : adPow (n + 1) = A * adPow n + adPow n * (-A) := by
        change A * adPow n - adPow n * A = _; rw [mul_neg, sub_eq_add_neg]
      rw [hstep, ih, Finset.mul_sum, Finset.sum_mul]
      have hL : ∑ k ∈ Finset.range (n + 1), A * ((n.choose k : ℝ) • (A ^ k * X * (-A) ^ (n - k))) =
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) • (A ^ (k + 1) * X * (-A) ^ (n - k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ']
      have hR : ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) • (A ^ k * X * (-A) ^ (n - k))) * (-A) =
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) • (A ^ k * X * (-A) ^ (n - k + 1)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_mul_assoc, mul_assoc, ← pow_succ]
      rw [hL, hR]
      rw [Finset.sum_range_succ'
        (fun k => ((n + 1).choose k : ℝ) • (A ^ k * X * (-A) ^ (n + 1 - k))) (n + 1)]
      simp only [Nat.choose_succ_succ, Nat.cast_add, add_smul, Finset.sum_add_distrib,
        Nat.add_sub_add_right, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
        Nat.sub_zero]
      have hR_eq : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) • (A ^ k * X * (-A) ^ (n - k + 1)) =
          (∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℝ) • (A ^ (k + 1) * X * (-A) ^ (n - k))) +
            (1 : ℝ) • (X * (-A) ^ (n + 1)) := by
        rw [Finset.sum_range_succ'
          (fun k => (n.choose k : ℝ) • (A ^ k * X * (-A) ^ (n - k + 1))) n]
        rw [Finset.sum_range_succ
          (fun k => (n.choose (k + 1) : ℝ) • (A ^ (k + 1) * X * (-A) ^ (n - k))) n]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_smul, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt : k < n := Finset.mem_range.1 hk
        have hexp : n - (k + 1) + 1 = n - k := by omega
        rw [hexp]
      rw [hR_eq, add_assoc]
  have hterm : ∀ n, ∑ k ∈ Finset.range (n + 1), f k * g (n - k) = ((n.factorial : ℝ)⁻¹) • adPow n := by
    intro n
    rw [hadPow_eq n, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    dsimp [f, g]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    congr 1
    have hfac : ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hkpos : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    have hnkpos : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n - k))
    have hnpos : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    field_simp [hkpos, hnkpos, hnpos]
    rw [← hfac]; ring
  refine hl_closed.mem_of_tendsto hprod.tendsto_sum_nat (Eventually.of_forall fun N => ?_)
  induction N with
  | zero => simpa using hl_zero
  | succ N ih =>
    rw [Finset.sum_range_succ, hterm N]
    exact hl_add _ ih _ (hl_smul _ _ (hadPow_mem N))

end A41Helpers

section TheoremA41

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 600000 in
/-- **Theorem A4.1(2):** `H_-` does not act topologically irreducibly on `Y_-`. -/
theorem involution_not_irreducible_neg [CompleteSpace Y]
    (hdim : 1 < Module.rank ℝ Y) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive Y Λ) (hNonEuc : ¬ IsIsometricToHilbert ℝ Y)
    (g : Y ≃ₗᵢ[ℝ] Y) (hg2 : ∀ y, g (g y) = y)
    (hg_ne_id : g ≠ 1) (hg_ne_neg : (g : Y →L[ℝ] Y) ≠ -1)
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hL6 : BoundedBelowDimStatement.{u}) :
    ¬ (∀ W : Submodule ℝ (invNegSubspace g), IsClosed (W : Set (invNegSubspace g)) → W ≠ ⊥ →
        (∀ (h : Y ≃ₗᵢ[ℝ] Y) (hh : h ∈ invFixGroupNeg g), ∀ w ∈ W,
          (⟨h w.1, by
            change g (h w.1) + h w.1 = 0
            rw [← hh.2, (mem_invNegSubspace_iff g w.1).1 w.2, map_neg, neg_add_cancel]⟩ :
            invNegSubspace g) ∈ W) → W = ⊤) := by
  intro hIrred
  have : UniformConvexSpace Y := uniformConvexSpace_of_lt hΛ hLT hUC
  have hF : ContDiffOn ℝ ⊤ (halfSq Y) {y : Y | y ≠ 0} := contDiffOn_halfSq hΛ hLT hLTAnalytic
  obtain ⟨hInfPos, hInfNeg⟩ := involution_eigenspaces_infinite hdim hΛ hLT hNonEuc g hg2
    hg_ne_id hg_ne_neg hUC hLTAnalytic hLumer hBCH hAuerbach
  -- Pick unit `x₀ ∈ Y_+` and unit `w₀ ∈ Y_-`.
  have hPosNT : Nontrivial (invPosSubspace g) := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    have : Subsingleton (invPosSubspace g) := h
    exact hInfPos (Module.Finite.of_finite (M := invPosSubspace g))
  have hNegNT : Nontrivial (invNegSubspace g) := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    have : Subsingleton (invNegSubspace g) := h
    exact hInfNeg (Module.Finite.of_finite (M := invNegSubspace g))
  obtain ⟨x_raw, hx_raw⟩ := exists_ne (0 : invPosSubspace g)
  have hx_raw_pos : 0 < ‖x_raw.1‖ := norm_pos_iff.2 fun h => hx_raw (Subtype.ext h)
  set x₀ : Y := ‖x_raw.1‖⁻¹ • x_raw.1
  have hx₀ : ‖x₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_raw_pos, inv_mul_cancel₀ hx_raw_pos.ne']
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  have hx₀_pos : x₀ ∈ invPosSubspace g := (invPosSubspace g).smul_mem _ x_raw.2
  have hgx₀ : g x₀ = x₀ := sub_eq_zero.1 hx₀_pos
  obtain ⟨w_raw, hw_raw⟩ := exists_ne (0 : invNegSubspace g)
  have hw_raw_pos : 0 < ‖w_raw.1‖ := norm_pos_iff.2 fun h => hw_raw (Subtype.ext h)
  set w₀ : invNegSubspace g := ‖w_raw.1‖⁻¹ • w_raw
  have hw₀ : ‖w₀.1‖ = 1 := by
    change ‖‖w_raw.1‖⁻¹ • w_raw.1‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_raw_pos, inv_mul_cancel₀ hw_raw_pos.ne']
  -- Build Hilbert space `(Hm, eM)` on `Y_-` with inner product `d2F Y x₀|_{Y_-}`.
  have : CompleteSpace (invNegSubspace g) := (isClosed_invNegSubspace g).completeSpace_coe
  obtain ⟨m_c, hm_c, M_c, hB_c⟩ := d2F_coercive_bounds hΛ hLT hF hx₀
  let Bm : invNegSubspace g →L[ℝ] invNegSubspace g →L[ℝ] ℝ :=
    (d2F Y x₀).bilinearComp (invNegSubspace g).subtypeL (invNegSubspace g).subtypeL
  obtain ⟨Hm, _, _, _, eM, hinnerM⟩ := exists_hilbert_equiv_with_inner (B := Bm)
    (fun a b => d2F_symm hF hx₀0 a.1 b.1) hm_c (fun a => hB_c a.1)
  have : Nontrivial Hm := ⟨⟨eM w₀, 0, fun h => by
    have : w₀ = 0 := eM.injective (by simpa using h)
    have : (0 : ℝ) = 1 := by rw [← hw₀, this]; simp
    norm_num at this⟩⟩
  -- Step 1: For every unit `y ∈ Y_+`, Schur gives `d2F Y y|_{Y_-} = c(y) • d2F Y x₀|_{Y_-}`.
  have hschur_y : ∀ y : Y, ‖y‖ = 1 → y ∈ invPosSubspace g →
      ∃ c : ℝ, ∀ a b : invNegSubspace g, d2F Y y a.1 b.1 = c * d2F Y x₀ a.1 b.1 := by
    intro y hy1 hyP
    have hy0 : y ≠ 0 := by intro h; simp [h] at hy1
    let φ : Hm → Hm →L[ℝ] ℝ := fun p =>
      (d2F Y y (eM.symm p).1).comp ((invNegSubspace g).subtypeL.comp eM.symm.toContinuousLinearMap)
    let Ay : Hm →L[ℝ] Hm :=
      LinearMap.mkContinuous
        { toFun := fun p => (InnerProductSpace.toDual ℝ Hm).symm (φ p)
          map_add' := fun p₁ p₂ => by
            apply (InnerProductSpace.toDual ℝ Hm).injective
            simp only [map_add, LinearIsometryEquiv.apply_symm_apply]
            ext q; simp [φ, map_add]
          map_smul' := fun r p => by
            apply (InnerProductSpace.toDual ℝ Hm).injective
            simp only [map_smul, LinearIsometryEquiv.apply_symm_apply]
            ext q; simp [φ, map_smul] }
        (‖d2F Y y‖ * ‖eM.symm.toContinuousLinearMap‖ ^ 2) fun p => by
          change ‖(InnerProductSpace.toDual ℝ Hm).symm (φ p)‖ ≤ _
          rw [(InnerProductSpace.toDual ℝ Hm).symm.norm_map]
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
          change ‖d2F Y y (eM.symm p).1 (eM.symm q).1‖ ≤ _
          have hp : ‖(eM.symm p).1‖ ≤ ‖eM.symm.toContinuousLinearMap‖ * ‖p‖ :=
            eM.symm.toContinuousLinearMap.le_opNorm p
          have hq : ‖(eM.symm q).1‖ ≤ ‖eM.symm.toContinuousLinearMap‖ * ‖q‖ :=
            eM.symm.toContinuousLinearMap.le_opNorm q
          calc ‖d2F Y y (eM.symm p).1 (eM.symm q).1‖
              ≤ ‖d2F Y y (eM.symm p).1‖ * ‖(eM.symm q).1‖ := (d2F Y y _).le_opNorm _
            _ ≤ ‖d2F Y y‖ * ‖(eM.symm p).1‖ * ‖(eM.symm q).1‖ :=
                mul_le_mul_of_nonneg_right ((d2F Y y).le_opNorm _) (norm_nonneg _)
            _ ≤ ‖d2F Y y‖ * (‖eM.symm.toContinuousLinearMap‖ * ‖p‖) *
                  (‖eM.symm.toContinuousLinearMap‖ * ‖q‖) := by gcongr
            _ = ‖d2F Y y‖ * ‖eM.symm.toContinuousLinearMap‖ ^ 2 * ‖p‖ * ‖q‖ := by ring
    have hAy_inner : ∀ p q : Hm, ⟪Ay p, q⟫_ℝ = d2F Y y (eM.symm p).1 (eM.symm q).1 := fun p q => by
      change (InnerProductSpace.toDual ℝ Hm) ((InnerProductSpace.toDual ℝ Hm).symm (φ p)) q = _
      rw [LinearIsometryEquiv.apply_symm_apply]; rfl
    have hAy_sa : Ay† = Ay := by
      ext p; apply ext_inner_right ℝ; intro q
      rw [ContinuousLinearMap.adjoint_inner_left, hAy_inner, real_inner_comm, hAy_inner,
        d2F_symm hF hy0]
    have hIrredP : ∀ P : Hm →L[ℝ] Hm, P * P = P → P† = P →
        (∀ S : Hm →L[ℝ] Hm, S * Ay = Ay * S → S * P = P * S) → P = 0 ∨ P = 1 := by
      intro P hP2 _ hPcomm
      let W : Submodule ℝ (invNegSubspace g) :=
        (LinearMap.range (P : Hm →ₗ[ℝ] Hm)).comap eM.toLinearMap
      have hW_closed : IsClosed (W : Set (invNegSubspace g)) :=
        (isClosed_range_proj hP2).preimage eM.continuous
      have hW_inv : ∀ (h : Y ≃ₗᵢ[ℝ] Y) (hh : h ∈ invFixGroupNeg g), ∀ w ∈ W,
          (⟨h w.1, by
            change g (h w.1) + h w.1 = 0
            rw [← hh.2, (mem_invNegSubspace_iff g w.1).1 w.2, map_neg, neg_add_cancel]⟩ :
            invNegSubspace g) ∈ W := by
        intro h hh w hw
        let hM : invNegSubspace g →L[ℝ] invNegSubspace g :=
          ((h : Y →L[ℝ] Y).comp (invNegSubspace g).subtypeL).codRestrict (invNegSubspace g) fun z => by
            change g (h z.1) + h z.1 = 0
            rw [← hh.2, (mem_invNegSubspace_iff g z.1).1 z.2, map_neg, neg_add_cancel]
        let hH : Hm →L[ℝ] Hm := eM.toContinuousLinearMap.comp (hM.comp eM.symm.toContinuousLinearMap)
        have hh_comm : hH * Ay = Ay * hH := by
          ext p; apply ext_inner_right ℝ; intro q
          have h1 : ⟪hH (Ay p), q⟫_ℝ = d2F Y x₀ (h (eM.symm (Ay p)).1) (eM.symm q).1 := by
            change ⟪eM (hM (eM.symm (Ay p))), q⟫_ℝ = _
            conv_lhs => rw [← eM.apply_symm_apply q, hinnerM]
            rfl
          have h2 : d2F Y x₀ (h (eM.symm (Ay p)).1) (eM.symm q).1 =
              d2F Y x₀ (eM.symm (Ay p)).1 (h.symm (eM.symm q).1) := by
            have := d2F_iso hF h hx₀0 (eM.symm (Ay p)).1 (h.symm (eM.symm q).1)
            rw [hh.1 x₀ hx₀_pos, h.apply_symm_apply] at this; exact this
          have hqsym : h.symm (eM.symm q).1 ∈ invNegSubspace g := by
            change g (h⁻¹ (eM.symm q).1) + h⁻¹ (eM.symm q).1 = 0
            have hinv := (invFixGroupNeg g).inv_mem hh
            rw [← hinv.2, (mem_invNegSubspace_iff g (eM.symm q).1).1 (eM.symm q).2, map_neg, neg_add_cancel]
          have h3 : d2F Y x₀ (eM.symm (Ay p)).1 (h.symm (eM.symm q).1) =
              ⟪Ay p, eM ⟨h.symm (eM.symm q).1, hqsym⟩⟫_ℝ := by
            have := hinnerM (eM.symm (Ay p)) ⟨h.symm (eM.symm q).1, hqsym⟩
            rw [eM.apply_symm_apply] at this
            exact this.symm
          change ⟪hH (Ay p), q⟫_ℝ = ⟪Ay (hH p), q⟫_ℝ
          rw [h1, h2, h3, hAy_inner, hAy_inner, eM.symm_apply_apply]
          have h4 := d2F_iso hF h hy0 (eM.symm p).1 (h.symm (eM.symm q).1)
          rw [hh.1 y hyP, h.apply_symm_apply] at h4
          change d2F Y y (eM.symm p).1 (h.symm (eM.symm q).1) =
            d2F Y y (eM.symm (eM (hM (eM.symm p)))).1 (eM.symm q).1
          rw [eM.symm_apply_apply]
          exact h4.symm
        have hPh := hPcomm hH hh_comm
        obtain ⟨q, hq⟩ := hw
        refine ⟨hH q, ?_⟩
        have hPq := congrArg (fun T : Hm →L[ℝ] Hm => T q) hPh
        have h' : P (hH q) = hH (P q) := hPq.symm
        have hq' : P q = eM w := hq
        change P (hH q) = eM ⟨h w.1, _⟩
        rw [h', hq']
        change eM (hM (eM.symm (eM w))) = eM ⟨h w.1, _⟩
        rw [eM.symm_apply_apply]
        try rfl
      by_cases hWbot : W = ⊥
      · left; ext p
        have hp : eM.symm (P p) ∈ W := by
          change eM (eM.symm (P p)) ∈ LinearMap.range (P : Hm →ₗ[ℝ] Hm)
          rw [eM.apply_symm_apply]; exact ⟨p, rfl⟩
        rw [hWbot, Submodule.mem_bot] at hp
        rw [← eM.apply_symm_apply (P p), hp, map_zero]; rfl
      · right
        have hWtop := hIrred W hW_closed hWbot hW_inv
        ext p
        have hp : eM.symm p ∈ W := by rw [hWtop]; trivial
        exact proj_apply_of_mem_range hP2 (by simpa [W] using hp)
    obtain ⟨c, hc⟩ := schur_scalar_of_irreducible Ay hAy_sa hIrredP hSpecProj
    refine ⟨c, fun a b => ?_⟩
    have h := hAy_inner (eM a) (eM b)
    rw [hc, eM.symm_apply_apply, eM.symm_apply_apply, smul_apply,
      one_apply_eq_self, inner_smul_left, RCLike.conj_to_real, hinnerM] at h
    exact h.symm
  -- Step 2: For every `S ∈ Z_+`, `t ↦ d2F Y (exp(t S) x₀) w₀ w₀` is constant, so `d3F Y x₀ (S x₀) w w = 0`.
  have hd3_pww : ∀ (S : Y →L[ℝ] Y), S ∈ invEvenZ g → ∀ w : invNegSubspace g,
      d3F Y x₀ (S x₀) w.1 w.1 = 0 := by
    intro S hS w
    have hexp_comm : ∀ t : ℝ, (g : Y →L[ℝ] Y) * NormedSpace.exp (t • S) =
        NormedSpace.exp (t • S) * (g : Y →L[ℝ] Y) := by
      intro t
      have hcomm : Commute (g : Y →L[ℝ] Y) (t • S) := by
        change (g : Y →L[ℝ] Y) * (t • S) = (t • S) * (g : Y →L[ℝ] Y)
        rw [mul_smul_comm, smul_mul_assoc, hS.2]
      have hUV : (g : Y →L[ℝ] Y) * (g : Y →L[ℝ] Y) = 1 := invol_mul_self hg2
      have hconj := exp_conj_clm (g : Y →L[ℝ] Y) (g : Y →L[ℝ] Y) (t • S) hUV hUV
      have hinner : (g : Y →L[ℝ] Y) * (t • S) * (g : Y →L[ℝ] Y) = t • S := by
        rw [hcomm, mul_assoc, hUV, mul_one]
      rw [hinner] at hconj
      calc (g : Y →L[ℝ] Y) * NormedSpace.exp (t • S)
          = ((g : Y →L[ℝ] Y) * NormedSpace.exp (t • S) * (g : Y →L[ℝ] Y)) * (g : Y →L[ℝ] Y) := by
            rw [mul_assoc, hUV, mul_one]
        _ = NormedSpace.exp (t • S) * (g : Y →L[ℝ] Y) := by rw [← hconj]
    have hmem_pos : ∀ t : ℝ, NormedSpace.exp (t • S) x₀ ∈ invPosSubspace g := fun t => by
      change g (NormedSpace.exp (t • S) x₀) - NormedSpace.exp (t • S) x₀ = 0
      have h1 := congrArg (fun T : Y →L[ℝ] Y => T x₀) (hexp_comm t)
      change g (NormedSpace.exp (t • S) x₀) = NormedSpace.exp (t • S) (g x₀) at h1
      rw [h1, hgx₀, sub_self]
    have hmem_neg : ∀ (t : ℝ) (z : invNegSubspace g),
        NormedSpace.exp (t • S) z.1 ∈ invNegSubspace g := fun t z => by
      change g (NormedSpace.exp (t • S) z.1) + NormedSpace.exp (t • S) z.1 = 0
      have h1 := congrArg (fun T : Y →L[ℝ] Y => T z.1) (hexp_comm t)
      change g (NormedSpace.exp (t • S) z.1) = NormedSpace.exp (t • S) (g z.1) at h1
      rw [h1, (mem_invNegSubspace_iff g z.1).1 z.2, map_neg, neg_add_cancel]
    have hconst_w : ∀ t : ℝ, d2F Y (NormedSpace.exp (t • S) x₀) w.1 w.1 = d2F Y x₀ w.1 w.1 := by
      have hex_c : ∀ t : ℝ, ∃ c : ℝ, ∀ a b : invNegSubspace g,
          d2F Y (NormedSpace.exp ((-t) • S) x₀) a.1 b.1 = c * d2F Y x₀ a.1 b.1 := fun t =>
        hschur_y _ (by rw [hS.1 (-t) x₀, hx₀]) (hmem_pos (-t))
      choose fc hfc using hex_c
      have hfc_eq : ∀ (t : ℝ) (z : invNegSubspace g),
          d2F Y x₀ (NormedSpace.exp (t • S) z.1) (NormedSpace.exp (t • S) z.1) =
            fc t * d2F Y x₀ z.1 z.1 := by
        intro t z
        let U : Y ≃ₗᵢ[ℝ] Y := expIso (isExpSkewHermitian_smul (-t) hS.1)
        have h1 := d2F_iso hF U hx₀0 (NormedSpace.exp (t • S) z.1) (NormedSpace.exp (t • S) z.1)
        have hUz : U (NormedSpace.exp (t • S) z.1) = z.1 := by
          change (NormedSpace.exp ((-t) • S) * NormedSpace.exp (t • S)) z.1 = z.1
          rw [neg_smul, exp_neg_mul_exp_clm]; rfl
        rw [hUz] at h1
        exact h1.symm.trans (hfc t z z)
      have hw0_pos : 0 < d2F Y x₀ w₀.1 w₀.1 :=
        lt_of_lt_of_le (mul_pos hm_c (by rw [hw₀]; norm_num)) (hB_c w₀.1).1
      have hfc0 : fc 0 = 1 := by
        have h := hfc_eq 0 w₀
        simp only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at h
        nlinarith
      have hfc_add : ∀ s t : ℝ, fc (s + t) = fc s * fc t := by
        intro s t
        have h1 := hfc_eq (s + t) w₀
        have hexp_st : NormedSpace.exp ((s + t) • S) =
            NormedSpace.exp (s • S) * NormedSpace.exp (t • S) := by
          rw [add_smul]
          exact exp_add_of_commute_clm (by
            change (s • S) * (t • S) = (t • S) * (s • S)
            rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm])
        rw [hexp_st, mul_apply_eq_comp] at h1
        have h2 := hfc_eq s ⟨NormedSpace.exp (t • S) w₀.1, hmem_neg t w₀⟩
        have h3 := hfc_eq t w₀
        rw [h3] at h2
        nlinarith
      have hfc_bdd : ∀ t : ℝ, m_c / M_c ≤ fc t ∧ fc t ≤ M_c / m_c := by
        intro t
        have hMpos : 0 < M_c := by
          have := (hB_c w₀.1).2; rw [hw₀, one_pow, mul_one] at this; linarith
        have hlo : m_c ≤ d2F Y x₀ (NormedSpace.exp (t • S) w₀.1) (NormedSpace.exp (t • S) w₀.1) := by
          have := (hB_c (NormedSpace.exp (t • S) w₀.1)).1
          rwa [hS.1 t w₀.1, hw₀, one_pow, mul_one] at this
        have hhi : d2F Y x₀ (NormedSpace.exp (t • S) w₀.1) (NormedSpace.exp (t • S) w₀.1) ≤ M_c := by
          have := (hB_c (NormedSpace.exp (t • S) w₀.1)).2
          rwa [hS.1 t w₀.1, hw₀, one_pow, mul_one] at this
        have hw_lo : m_c ≤ d2F Y x₀ w₀.1 w₀.1 := by
          have := (hB_c w₀.1).1; rwa [hw₀, one_pow, mul_one] at this
        have hw_hi : d2F Y x₀ w₀.1 w₀.1 ≤ M_c := by
          have := (hB_c w₀.1).2; rwa [hw₀, one_pow, mul_one] at this
        rw [hfc_eq t w₀] at hlo hhi
        constructor
        · rw [div_le_iff₀ hMpos]; nlinarith [hw0_pos]
        · rw [le_div_iff₀ hm_c]; nlinarith [hw0_pos]
      have hMpos : 0 < M_c := by
        have := (hB_c w₀.1).2; rw [hw₀, one_pow, mul_one] at this; linarith
      intro t
      have h1 := hfc (-t) w w
      rw [neg_neg, bounded_mul_hom_eq_one hfc0 hfc_add (div_pos hm_c hMpos) hfc_bdd (-t),
        one_mul] at h1
      exact h1
    -- Differentiate `t ↦ d2F Y (exp(t S) x₀) w w = d2F Y x₀ w w` at `t = 0`.
    let ev : (Y →L[ℝ] Y →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ w.1).comp (ContinuousLinearMap.apply ℝ (Y →L[ℝ] ℝ) w.1)
    have hcurve : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • S) x₀) (S x₀) 0 :=
      (ContinuousLinearMap.apply ℝ Y x₀).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_exp_smul_zero S)
    have h0 : NormedSpace.exp ((0 : ℝ) • S) x₀ = x₀ := by simp [NormedSpace.exp_zero]
    have h_evd2 := ev.hasFDerivAt.comp x₀ (hasFDerivAt_d2F hF hx₀0)
    rw [← h0] at h_evd2
    have hd := h_evd2.comp_hasDerivAt (0 : ℝ) hcurve
    have hd0 : HasDerivAt (fun t : ℝ => ev (d2F Y (NormedSpace.exp (t • S) x₀))) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (d2F Y x₀ w.1 w.1)).congr_of_eventuallyEq (Eventually.of_forall hconst_w)
    simpa [ev] using hd.unique hd0
  -- Step 3: Every `S ∈ Z_-` is `d2F Y x₀`-skew-adjoint on all of `Y`.
  have hg_d1 : ∀ y : Y, d1F Y x₀ (g y) = d1F Y x₀ y := fun y => by
    have h := d1F_iso hF g hx₀0 y; rwa [hgx₀] at h
  have hg_d3 : ∀ a b c : Y, d3F Y x₀ (g a) (g b) (g c) = d3F Y x₀ a b c := fun a b c => by
    have h := d3F_iso hF g hx₀0 a b c; rwa [hgx₀] at h
  have hZ := isUniformInfTransitive_ZSet_of_lt hLT hLumer
  obtain ⟨J, hJ, -⟩ := lt_exists_J hLT
  have hd1_eq : d1F Y x₀ = J x₀ := by
    rw [d1F_eq_norm_smul_J hLT hJ hx₀0, hx₀, inv_one, one_smul, one_smul]
  have hd1_x₀ : d1F Y x₀ x₀ = 1 := by rw [hd1_eq]; exact (hJ x₀ hx₀).2
  have hd3_neg_zero : ∀ w ∈ invNegSubspace g, ∀ a b : Y, d3F Y x₀ w a b = 0 := by
    -- First show `d3F Y x₀ v w₁ w₂ = 0` for `v ∈ V_{x₀} ∩ Y_+` and `w₁, w₂ ∈ Y_-`.
    have hpww_all : ∀ v : Y, d1F Y x₀ v = 0 → g v = v → ∀ w₁ w₂ : invNegSubspace g,
        d3F Y x₀ v w₁.1 w₂.1 = 0 := by
      intro v hv hgv
      have hvJ : J x₀ v = 0 := by rw [← hd1_eq]; exact hv
      obtain ⟨S0, hS0Z, hS0x, -⟩ := hZ x₀ (J x₀) hx₀ (hJ x₀ hx₀).1 (hJ x₀ hx₀).2 v hvJ
      let Sp : Y →L[ℝ] Y := invAvg g S0
      have hSp_even : Sp ∈ invEvenZ g :=
        ⟨isExpSkewHermitian_invAvg hLumer hg2 hS0Z, invAvg_comm hg2 S0⟩
      have hSp_x₀ : Sp x₀ = v := by
        rw [invAvg_apply_of_fix hgx₀ (by rw [hS0x, hgv]), hS0x]
      have hdiag : ∀ w : invNegSubspace g, d3F Y x₀ v w.1 w.1 = 0 := fun w => by
        rw [← hSp_x₀]; exact hd3_pww Sp hSp_even w
      intro w₁ w₂
      have h1 := hdiag (w₁ + w₂)
      have h2 := hdiag w₁
      have h3 := hdiag w₂
      change d3F Y x₀ v (w₁.1 + w₂.1) (w₁.1 + w₂.1) = 0 at h1
      simp only [map_add, add_apply] at h1
      rw [d3F_symm23 hF hx₀0 v w₂.1 w₁.1] at h1
      linarith
    intro w hw a b
    have hgw : g w = -w := add_eq_zero_iff_eq_neg.1 hw
    -- Decompose `a = c_a x₀ + a_+ + a_-`, `b = c_b x₀ + b_+ + b_-`.
    let aV := a - d1F Y x₀ a • x₀
    let bV := b - d1F Y x₀ b • x₀
    have haV : d1F Y x₀ aV = 0 := by simp [aV, map_sub, map_smul, hd1_x₀]
    have hbV : d1F Y x₀ bV = 0 := by simp [bV, map_sub, map_smul, hd1_x₀]
    have ha_eq : a = d1F Y x₀ a • x₀ + invProjPos g aV + invProjNeg g aV := by
      have : invProjPos g aV + invProjNeg g aV = aV := by
        change (1 / 2 : ℝ) • (aV + g aV) + (1 / 2 : ℝ) • (aV - g aV) = aV
        rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ aV, smul_smul]; norm_num
      rw [add_assoc, this]; simp [aV]
    have hb_eq : b = d1F Y x₀ b • x₀ + invProjPos g bV + invProjNeg g bV := by
      have : invProjPos g bV + invProjNeg g bV = bV := by
        change (1 / 2 : ℝ) • (bV + g bV) + (1 / 2 : ℝ) • (bV - g bV) = bV
        rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ bV, smul_smul]; norm_num
      rw [add_assoc, this]; simp [bV]
    have hax₀ : ∀ u, d3F Y x₀ w x₀ u = 0 := fun u => by
      rw [d3F_symm12 hF hx₀0]; exact d3F_self_left hF hx₀0 w u
    have hbx₀ : ∀ u, d3F Y x₀ w u x₀ = 0 := fun u => by
      rw [d3F_symm23 hF hx₀0]; exact hax₀ u
    have hgp : ∀ z : Y, g (invProjPos g z) = invProjPos g z := fun z => by
      change g ((1 / 2 : ℝ) • (z + g z)) = (1 / 2 : ℝ) • (z + g z)
      rw [map_smul, map_add, hg2, add_comm]
    have hgm : ∀ z : Y, g (invProjNeg g z) = -invProjNeg g z := fun z => by
      change g ((1 / 2 : ℝ) • (z - g z)) = -((1 / 2 : ℝ) • (z - g z))
      rw [map_smul, map_sub, hg2, ← smul_neg, neg_sub]
    have hd1_pos : ∀ z : Y, d1F Y x₀ z = 0 → d1F Y x₀ (invProjPos g z) = 0 := fun z hz => by
      change d1F Y x₀ ((1 / 2 : ℝ) • (z + g z)) = 0
      rw [map_smul, map_add, hz, hg_d1, hz, add_zero, smul_zero]
    have hpp : d3F Y x₀ w (invProjPos g aV) (invProjPos g bV) = 0 := by
      have h := hg_d3 w (invProjPos g aV) (invProjPos g bV)
      rw [hgw, hgp, hgp, map_neg, neg_apply, neg_apply] at h
      linarith
    have hpm : d3F Y x₀ w (invProjPos g aV) (invProjNeg g bV) = 0 := by
      rw [d3F_symm12 hF hx₀0]
      exact hpww_all (invProjPos g aV) (hd1_pos aV haV) (hgp aV) ⟨w, hw⟩
        ⟨invProjNeg g bV, add_eq_zero_iff_eq_neg.2 (hgm bV)⟩
    have hmp : d3F Y x₀ w (invProjNeg g aV) (invProjPos g bV) = 0 := by
      rw [d3F_symm23 hF hx₀0, d3F_symm12 hF hx₀0]
      exact hpww_all (invProjPos g bV) (hd1_pos bV hbV) (hgp bV) ⟨w, hw⟩
        ⟨invProjNeg g aV, add_eq_zero_iff_eq_neg.2 (hgm aV)⟩
    have hmm : d3F Y x₀ w (invProjNeg g aV) (invProjNeg g bV) = 0 := by
      have h := hg_d3 w (invProjNeg g aV) (invProjNeg g bV)
      rw [hgw, hgm, hgm] at h
      have h' : d3F Y x₀ (-w) (-invProjNeg g aV) (-invProjNeg g bV) =
          -d3F Y x₀ w (invProjNeg g aV) (invProjNeg g bV) := by simp
      linarith
    rw [ha_eq, hb_eq]
    simp only [map_add, map_smul, add_apply, smul_apply,
      hax₀, hbx₀, hpp, hpm, hmp, hmm, smul_zero, add_zero]
  have hodd_skew : ∀ S ∈ invOddZ g, ∀ a b : Y, d2F Y x₀ (S a) b + d2F Y x₀ a (S b) = 0 := by
    intro S hS a b
    have hSx_neg : S x₀ ∈ invNegSubspace g := by
      change g (S x₀) + S x₀ = 0
      have h1 := congrArg (fun T : Y →L[ℝ] Y => T x₀) hS.2
      change g (S x₀) = -S (g x₀) at h1
      rw [h1, hgx₀, neg_add_cancel]
    have h3 := d3F_skew hLT hF hS.1 hx₀0 a b
    have h0 : d3F Y x₀ b a (S x₀) = 0 := by
      rw [d3F_symm23 hF hx₀0, d3F_symm12 hF hx₀0]
      exact hd3_neg_zero (S x₀) hSx_neg b a
    rw [h0, zero_add, d2F_symm hF hx₀0 b (S a)] at h3
    linarith
  -- Step 4: Build closed ideal `l = closure (span (Z_- ∪ [Z_-, Z_-])) ⊆ so(Y, q_{x₀})`.
  let soQ : Set (Y →L[ℝ] Y) :=
    {S ∈ ZSet Y | ∀ a b : Y, d2F Y x₀ (S a) b + d2F Y x₀ a (S b) = 0}
  have hsoQ_lie : IsNormClosedLieSubalgebra soQ := by
    have hZ_lie := isNormClosedLieSubalgebra_ZSet (E := Y) hLumer
    have hsoQ_closed : IsClosed soQ := by
      have hset : soQ = ZSet Y ∩
          ⋂ a : Y, ⋂ b : Y, {S : Y →L[ℝ] Y | d2F Y x₀ (S a) b + d2F Y x₀ a (S b) = 0} := by
        ext S; simp [soQ]
      rw [hset]
      exact hZ_lie.1.inter (isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (((d2F Y x₀).flip b |>.continuous.comp (ContinuousLinearMap.apply ℝ Y a).continuous).add
          ((d2F Y x₀ a).continuous.comp (ContinuousLinearMap.apply ℝ Y b).continuous)) continuous_const)
    refine ⟨hsoQ_closed,
      ⟨hZ_lie.2.1, fun a b => by simp⟩,
      fun A hA B hB => ⟨hZ_lie.2.2.1 A hA.1 B hB.1, fun a b => by
        simp only [add_apply, map_add]
        linarith [hA.2 a b, hB.2 a b]⟩,
      fun c A hA => ⟨hZ_lie.2.2.2.1 c A hA.1, fun a b => by
        simp only [smul_apply, map_smul, smul_eq_mul]
        calc c * d2F Y x₀ (A a) b + c * d2F Y x₀ a (A b)
            = c * (d2F Y x₀ (A a) b + d2F Y x₀ a (A b)) := by ring
          _ = 0 := by rw [hA.2 a b, mul_zero]⟩,
      fun A hA B hB => ⟨hZ_lie.2.2.2.2 A hA.1 B hB.1, fun a b => by
        simp only [opBracket, sub_apply, mul_apply_eq_comp, map_sub]
        have h1 := hA.2 (B a) b
        have h2 := hB.2 a (A b)
        have h3 := hB.2 (A a) b
        have h4 := hA.2 a (B b)
        linarith⟩⟩
  let gens : Set (Y →L[ℝ] Y) :=
    invOddZ g ∪ {T | ∃ A ∈ invOddZ g, ∃ B ∈ invOddZ g, T = opBracket A B}
  let lSub : Submodule ℝ (Y →L[ℝ] Y) := (Submodule.span ℝ gens).topologicalClosure
  let l : Set (Y →L[ℝ] Y) := (lSub : Set (Y →L[ℝ] Y))
  have hl_sub_soQ : l ⊆ soQ := by
    have hgens_sub : gens ⊆ soQ := by
      rintro S (hS | ⟨A, hA, B, hB, rfl⟩)
      · exact ⟨hS.1, hodd_skew S hS⟩
      · exact hsoQ_lie.2.2.2.2 A ⟨hA.1, hodd_skew A hA⟩ B ⟨hB.1, hodd_skew B hB⟩
    have hspan_sub : (Submodule.span ℝ gens : Set (Y →L[ℝ] Y)) ⊆ soQ := by
      change Submodule.span ℝ gens ≤ lieSubmodule soQ hsoQ_lie
      exact Submodule.span_le.2 hgens_sub
    exact closure_minimal hspan_sub hsoQ_lie.1
  -- Show `l` is a Lie ideal of `Z(Y)`: `∀ A ∈ Z(Y), ∀ X ∈ l, opBracket A X ∈ l`.
  have hl_ideal : ∀ A ∈ ZSet Y, ∀ X ∈ l, opBracket A X ∈ l := by
    have hZ_lie := isNormClosedLieSubalgebra_ZSet (E := Y) hLumer
    have hcomm_odd_even : ∀ A ∈ invEvenZ g, ∀ B ∈ invOddZ g, opBracket A B ∈ invOddZ g := by
      intro A hA B hB
      refine ⟨hZ_lie.2.2.2.2 A hA.1 B hB.1, ?_⟩
      simp only [opBracket, mul_sub, sub_mul, ← mul_assoc]
      rw [hA.2, mul_assoc A, hB.2, mul_neg, ← mul_assoc A, neg_mul, mul_assoc B, hA.2, ← mul_assoc B]
      abel
    have hcomm_odd_odd : ∀ A ∈ invOddZ g, ∀ B ∈ invOddZ g, opBracket A B ∈ invEvenZ g := by
      intro A hA B hB
      refine ⟨hZ_lie.2.2.2.2 A hA.1 B hB.1, ?_⟩
      simp only [opBracket, mul_sub, sub_mul, ← mul_assoc]
      rw [hA.2, neg_mul, mul_assoc A, hB.2, mul_neg, neg_neg, ← mul_assoc A, neg_mul,
        mul_assoc B, hA.2, mul_neg, neg_neg, ← mul_assoc B]
    have hjacobi : ∀ A B C : Y →L[ℝ] Y,
        opBracket A (opBracket B C) = opBracket (opBracket A B) C + opBracket B (opBracket A C) := by
      intro A B C; ext z; simp [opBracket, mul_sub, sub_mul, mul_assoc]; abel
    have hmem_gens : ∀ A ∈ ZSet Y, ∀ X ∈ gens, opBracket A X ∈ Submodule.span ℝ gens := by
      intro A hA X hX
      have hAp : invAvg g A ∈ invEvenZ g :=
        ⟨isExpSkewHermitian_invAvg hLumer hg2 hA, invAvg_comm hg2 A⟩
      have hAm : invOdd g A ∈ invOddZ g := by
        have h1 : invOdd g A = A - invAvg g A := eq_sub_of_add_eq' (invAvg_add_invOdd g A)
        refine ⟨?_, invOdd_anticomm hg2 A⟩
        rw [h1, sub_eq_add_neg]; exact hZ_lie.2.2.1 A hA (-invAvg g A) (by simpa using hZ_lie.2.2.2.1 (-1) _ hAp.1)
      have hsplit : opBracket A X = opBracket (invAvg g A) X + opBracket (invOdd g A) X := by
        conv_lhs => rw [← invAvg_add_invOdd g A]
        ext z; simp [opBracket, add_mul, mul_add]; abel
      rw [hsplit]
      apply Submodule.add_mem
      · rcases hX with hXo | ⟨B, hB, C, hC, rfl⟩
        · exact Submodule.subset_span (Or.inl (hcomm_odd_even _ hAp X hXo))
        · rw [hjacobi]
          exact Submodule.add_mem _
            (Submodule.subset_span (Or.inr ⟨_, hcomm_odd_even _ hAp B hB, C, hC, rfl⟩))
            (Submodule.subset_span (Or.inr ⟨B, hB, _, hcomm_odd_even _ hAp C hC, rfl⟩))
      · rcases hX with hXo | ⟨B, hB, C, hC, rfl⟩
        · exact Submodule.subset_span (Or.inr ⟨_, hAm, X, hXo, rfl⟩)
        · have hBC : opBracket B C ∈ invEvenZ g := hcomm_odd_odd B hB C hC
          have hneg : opBracket (invOdd g A) (opBracket B C) =
              -(opBracket (opBracket B C) (invOdd g A)) := by
            ext z; simp [opBracket]
          rw [hneg]
          exact Submodule.neg_mem _ (Submodule.subset_span (Or.inl (hcomm_odd_even _ hBC _ hAm)))
    intro A hA
    have hcont : Continuous (fun X : Y →L[ℝ] Y => opBracket A X) := by unfold opBracket; fun_prop
    have hspan_mem : ∀ X ∈ Submodule.span ℝ gens, opBracket A X ∈ Submodule.span ℝ gens := by
      intro X hX
      induction hX using Submodule.span_induction with
      | mem x hx => exact hmem_gens A hA x hx
      | zero => simp [opBracket]
      | add x y _ _ ihx ihy =>
        have : opBracket A (x + y) = opBracket A x + opBracket A y := by
          ext z; simp [opBracket, mul_add, add_mul]; abel
        rw [this]; exact Submodule.add_mem _ ihx ihy
      | smul r x _ ihx =>
        have : opBracket A (r • x) = r • opBracket A x := by
          ext z; simp [opBracket, smul_sub]
        rw [this]; exact Submodule.smul_mem _ r ihx
    intro X hX
    exact map_mem_closure hcont hX fun Z hZ => hspan_mem Z hZ
  have hl_lie : IsNormClosedLieSubalgebra l :=
    ⟨Submodule.isClosed_topologicalClosure _, lSub.zero_mem, fun _ ha _ hb => lSub.add_mem ha hb,
      fun c _ ha => lSub.smul_mem c ha, fun A hA B hB => hl_ideal A (hl_sub_soQ hA).1 B hB⟩
  have hl_skew : ∀ S ∈ l, IsExpSkewHermitian S := fun S hS => (hl_sub_soQ hS).1
  -- Show `G₀(Z(Y))` normalizes `l` (both `T` and `T⁻¹`) and `expGroup l` preserves `d2F Y x₀`.
  have hl_norm_both : ∀ T ∈ expGroup (ZSet Y) (fun _ h => h),
      (∀ S ∈ l, (T : Y →L[ℝ] Y) * S * (T.symm : Y →L[ℝ] Y) ∈ l) ∧
      (∀ S ∈ l, (T.symm : Y →L[ℝ] Y) * S * (T : Y →L[ℝ] Y) ∈ l) := by
    have hZ_lie := isNormClosedLieSubalgebra_ZSet (E := Y) hLumer
    intro T hT
    induction hT using Subgroup.closure_induction with
    | mem T hT =>
      rcases hT with ⟨A, hA, rfl⟩
      have hnegA : -A ∈ ZSet Y := by simpa using hZ_lie.2.2.2.1 (-1) A hA
      refine ⟨fun S hS => exp_conj_mem_of_ideal hl_lie.1 hl_lie.2.1 hl_lie.2.2.1 hl_lie.2.2.2.1
        (hl_ideal A hA) hS, fun S hS => ?_⟩
      change NormedSpace.exp (-A) * S * NormedSpace.exp A ∈ l
      have h := exp_conj_mem_of_ideal hl_lie.1 hl_lie.2.1 hl_lie.2.2.1 hl_lie.2.2.2.1
        (hl_ideal (-A) hnegA) hS
      rwa [neg_neg] at h
    | one =>
      have h1 : ((1 : Y ≃ₗᵢ[ℝ] Y) : Y →L[ℝ] Y) = 1 := rfl
      have h1s : ((1 : Y ≃ₗᵢ[ℝ] Y).symm : Y →L[ℝ] Y) = 1 := rfl
      exact ⟨fun S hS => by rw [h1, h1s, one_mul, mul_one]; exact hS,
        fun S hS => by rw [h1, h1s, one_mul, mul_one]; exact hS⟩
    | mul T₁ T₂ _ _ ih₁ ih₂ =>
      refine ⟨fun S hS => ?_, fun S hS => ?_⟩
      · have : ((T₁ * T₂ : Y ≃ₗᵢ[ℝ] Y) : Y →L[ℝ] Y) * S *
            (((T₁ * T₂ : Y ≃ₗᵢ[ℝ] Y).symm : Y →L[ℝ] Y)) =
            (T₁ : Y →L[ℝ] Y) * ((T₂ : Y →L[ℝ] Y) * S * (T₂.symm : Y →L[ℝ] Y)) * (T₁.symm : Y →L[ℝ] Y) := by
          ext z; rfl
        rw [this]; exact ih₁.1 _ (ih₂.1 S hS)
      · have : (((T₁ * T₂ : Y ≃ₗᵢ[ℝ] Y).symm : Y →L[ℝ] Y)) * S *
            ((T₁ * T₂ : Y ≃ₗᵢ[ℝ] Y) : Y →L[ℝ] Y) =
            (T₂.symm : Y →L[ℝ] Y) * ((T₁.symm : Y →L[ℝ] Y) * S * (T₁ : Y →L[ℝ] Y)) * (T₂ : Y →L[ℝ] Y) := by
          ext z; rfl
        rw [this]; exact ih₂.2 _ (ih₁.2 S hS)
    | inv T _ ih => exact ⟨ih.2, ih.1⟩
  have hl_norm : ∀ T ∈ expGroup (ZSet Y) (fun _ h => h), ∀ S ∈ l,
      (T : Y →L[ℝ] Y) * S * (T.symm : Y →L[ℝ] Y) ∈ l := fun T hT => (hl_norm_both T hT).1
  -- `ev_{x₀} : l → Y_-` is surjective, so `l` is infinite-dimensional (`dim l ∉ {1, 3}`).
  have hl_surj : ∀ w : invNegSubspace g, ∃ S ∈ l, S x₀ = w.1 := by
    intro w
    have hgw : g w.1 = -w.1 := add_eq_zero_iff_eq_neg.1 w.2
    have hdw : J x₀ w.1 = 0 := by
      rw [← hd1_eq]
      have h1 := hg_d1 w.1; rw [hgw, map_neg] at h1; linarith
    obtain ⟨S0, hS0Z, hS0x, -⟩ := hZ x₀ (J x₀) hx₀ (hJ x₀ hx₀).1 (hJ x₀ hx₀).2 w.1 hdw
    have hZ_lie := isNormClosedLieSubalgebra_ZSet (E := Y) hLumer
    have hSm_odd : invOdd g S0 ∈ invOddZ g := by
      have hAp : invAvg g S0 ∈ ZSet Y := isExpSkewHermitian_invAvg hLumer hg2 hS0Z
      have h1 : invOdd g S0 = S0 - invAvg g S0 := eq_sub_of_add_eq' (invAvg_add_invOdd g S0)
      refine ⟨?_, invOdd_anticomm hg2 S0⟩
      rw [h1, sub_eq_add_neg]; exact hZ_lie.2.2.1 S0 hS0Z (-invAvg g S0) (by simpa using hZ_lie.2.2.2.1 (-1) _ hAp)
    refine ⟨invOdd g S0, Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl hSm_odd)), ?_⟩
    change (1 / 2 : ℝ) • (S0 x₀ - g (S0 (g x₀))) = w.1
    rw [hgx₀, hS0x, hgw, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  have hl_ne : ∃ S ∈ l, S ≠ 0 := by
    obtain ⟨S, hSl, hSx⟩ := hl_surj w₀
    exact ⟨S, hSl, fun h => by rw [h, zero_apply] at hSx; have : ‖(0 : Y)‖ = 1 := hSx.symm ▸ hw₀; simp at this⟩
  have hl_inf : ¬ Module.Finite ℝ (lieSubmodule l hl_lie) := by
    intro hfin
    let evNeg : lieSubmodule l hl_lie →ₗ[ℝ] invNegSubspace g :=
      { toFun := fun S => ⟨invProjNeg g (S.1 x₀), by
          change g ((1 / 2 : ℝ) • (S.1 x₀ - g (S.1 x₀))) + (1 / 2 : ℝ) • (S.1 x₀ - g (S.1 x₀)) = 0
          rw [map_smul, map_sub, hg2, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]⟩
        map_add' := fun A B => Subtype.ext (by simp [map_add])
        map_smul' := fun c A => Subtype.ext (by simp [map_smul]) }
    have hsurj : Function.Surjective evNeg := by
      intro w
      obtain ⟨S, hSl, hSx⟩ := hl_surj w
      refine ⟨⟨S, hSl⟩, Subtype.ext ?_⟩
      change (1 / 2 : ℝ) • (S x₀ - g (S x₀)) = w.1
      rw [hSx, (mem_invNegSubspace_iff g w.1).1 w.2, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
    exact hInfNeg (Module.Finite.of_surjective evNeg hsurj)
  have hG₀_MT : IsSubgroupMicrotransitive (expGroup (ZSet Y) (fun _ h => h)) :=
    expGroup_subgroupMT hdim (isUniformlySmooth_of_lt hLT) hΛ
      (isNormClosedLieSubalgebra_ZSet hLumer) (fun _ h => h) hZ hBCH
  have hL_irred : ∀ W : Submodule ℝ Y, IsClosed (W : Set Y) → W ≠ ⊥ →
      (∀ U ∈ expGroup l hl_skew, ∀ w ∈ W, U w ∈ W) → W = ⊤ :=
    irreducible_of_dim_not_one_three hdim hG₀_MT hl_lie hl_skew hl_norm hl_ne
      (fun h => hl_inf h.1) hL6
  have hL_norm_G₀ : ∀ T ∈ expGroup (ZSet Y) (fun _ h => h), ∀ U ∈ expGroup l hl_skew,
      T⁻¹ * U * T ∈ expGroup l hl_skew := by
    intro T hT U hU
    have hTinv := (expGroup (ZSet Y) (fun _ h => h)).inv_mem hT
    have hconj := conj_mem_expGroup hl_skew T⁻¹ (hl_norm T⁻¹ hTinv) hU
    simpa using hconj
  have hL_orth : ∀ U ∈ expGroup l hl_skew, ∀ a b : Y, d2F Y x₀ (U a) (U b) = d2F Y x₀ a b := by
    intro U hU
    induction hU using Subgroup.closure_induction with
    | mem U hU =>
      rcases hU with ⟨S, hSl, rfl⟩
      exact d2F_exp_preserve_of_skew (hl_sub_soQ hSl).2
    | one => intro a b; rfl
    | mul U₁ U₂ _ _ ih₁ ih₂ =>
      intro a b; change d2F Y x₀ (U₁ (U₂ a)) (U₁ (U₂ b)) = _; rw [ih₁, ih₂]
    | inv U _ ih =>
      intro a b
      have h := ih (U.symm a) (U.symm b)
      simpa [U.apply_symm_apply] using h.symm
  exact hNonEuc (euclidean_of_irreducible_orthogonal_normal hdim hΛ hLT hUC hLTAnalytic
    hLumer hBCH hSpecProj (expGroup l hl_skew) hL_norm_G₀ hL_irred hx₀ hL_orth)

private theorem exp_hasSum_apply {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] E) (L : E →L[ℝ] F) (z : E) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • L ((A ^ k) z)) (L (NormedSpace.exp A z)) := by
  have h0 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • A ^ k) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have h1 := h0.map
    (AddMonoidHom.mk' (fun B : E →L[ℝ] E => L (B z)) (fun _ _ => map_add L _ _))
    (L.continuous.comp (ContinuousLinearMap.apply ℝ E z).continuous)
  exact h1.congr_fun fun k => (map_smul L ((k.factorial : ℝ)⁻¹) ((A ^ k) z)).symm

private theorem expIso_hasSum_apply {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →L[ℝ] E} (hA : IsExpSkewHermitian A) (L : E →L[ℝ] F) (z : E) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • L ((A ^ k) z)) (L (expIso hA z)) :=
  exp_hasSum_apply A L z

private theorem expIso_inv_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {A B : E →L[ℝ] E} (hA : IsExpSkewHermitian A) (hB : IsExpSkewHermitian B) (h : -A = B) :
    (expIso hA)⁻¹ = expIso hB := by
  subst h; ext x; rfl

set_option maxHeartbeats 600000 in
/-- **Theorem A4.1(3):** `dim I_- ∈ {0, 1, 3}`; when `dim I_- = 1`, every `S ∈ I_-` satisfies
`(ρ_- S)² = -‖S‖² I_{Y_-}`; when `dim I_- = 3`, `I_-` is spanned by an `su(2)` triple. -/
theorem involution_ideal_dim_neg [CompleteSpace Y]
    (hdim : 1 < Module.rank ℝ Y) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive Y Λ) (hNonEuc : ¬ IsIsometricToHilbert ℝ Y)
    (g : Y ≃ₗᵢ[ℝ] Y) (hg2 : ∀ y, g (g y) = y)
    (hg_ne_id : g ≠ 1) (hg_ne_neg : (g : Y →L[ℝ] Y) ≠ -1)
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hSinclair : SinclairSpectralRadius.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hL6 : BoundedBelowDimStatement.{u}) :
    let hI_lie : IsNormClosedLieSubalgebra (invIdealNeg g) :=
      isNormClosedLieSubalgebra_invIdealNeg g hLumer
    Module.Finite ℝ (lieSubmodule (invIdealNeg g) hI_lie) ∧
      (Module.finrank ℝ (lieSubmodule (invIdealNeg g) hI_lie) = 0 ∨
       (Module.finrank ℝ (lieSubmodule (invIdealNeg g) hI_lie) = 1 ∧
          ∀ S ∈ invIdealNeg g,
            invRestrictNeg g hg2 S * invRestrictNeg g hg2 S =
              -(‖S‖ ^ 2 : ℝ) • (1 : invNegSubspace g →L[ℝ] invNegSubspace g)) ∨
       (Module.finrank ℝ (lieSubmodule (invIdealNeg g) hI_lie) = 3 ∧
          ∃ e₁ e₂ e₃ : Y →L[ℝ] Y,
            e₁ ∈ invIdealNeg g ∧ e₂ ∈ invIdealNeg g ∧ e₃ ∈ invIdealNeg g ∧
            LinearIndependent ℝ ![e₁, e₂, e₃] ∧
            opBracket e₁ e₂ = e₃ ∧ opBracket e₂ e₃ = e₁ ∧ opBracket e₃ e₁ = e₂)) := by
  intro hI_lie
  have : UniformConvexSpace Y := uniformConvexSpace_of_lt hΛ hLT hUC
  have : CompleteSpace (invNegSubspace g) := (isClosed_invNegSubspace g).completeSpace_coe
  let : NormedAddCommGroup (invNegSubspace g →L[ℝ] invNegSubspace g) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (invNegSubspace g →L[ℝ] invNegSubspace g) :=
    ContinuousLinearMap.toNormedSpace
  obtain ⟨_, hInfNeg⟩ := involution_eigenspaces_infinite hdim hΛ hLT hNonEuc g hg2
    hg_ne_id hg_ne_neg hUC hLTAnalytic hLumer hBCH hAuerbach
  by_cases hI0 : ∀ S ∈ invIdealNeg g, S = 0
  · have hsub : Subsingleton (lieSubmodule (invIdealNeg g) hI_lie) :=
      ⟨fun a b => Subtype.ext (by rw [hI0 a.1 a.2, hI0 b.1 b.2])⟩
    have := hsub
    exact ⟨Module.Finite.of_finite, Or.inl (Module.finrank_zero_of_subsingleton)⟩
  push Not at hI0
  -- Restrict `I_-` to `g_I = ρ_-(I_-) ⊆ Z(Y_-)` (isometrically!) and `Z_+` to `g_even = closure (ρ_-(Z_+))`.
  let ρ : (Y →L[ℝ] Y) →L[ℝ] (invNegSubspace g →L[ℝ] invNegSubspace g) :=
    LinearMap.mkContinuous
      { toFun := invRestrictNeg g hg2
        map_add' := fun A B => by ext y; simp [invRestrictNeg]
        map_smul' := fun c A => by ext y; simp [invRestrictNeg] }
      1 fun S => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
        change ‖invProjNeg g (S y.1)‖ ≤ 1 * ‖S‖ * ‖y.1‖
        rw [one_mul]
        calc ‖invProjNeg g (S y.1)‖ ≤ ‖invProjNeg g‖ * ‖S y.1‖ := (invProjNeg g).le_opNorm _
          _ ≤ 1 * (‖S‖ * ‖y.1‖) := mul_le_mul (norm_invProjNeg_le g) (S.le_opNorm _) (norm_nonneg _) zero_le_one
          _ = ‖S‖ * ‖y.1‖ := one_mul _
  have hρ_skew : ∀ S ∈ invEvenZ g, IsExpSkewHermitian (ρ S) := by
    intro S hS
    refine hLumer (invNegSubspace g) (ρ S) fun z φ hz hφ hφz => ?_
    have hrange : LinearMap.range (invProjNeg g : Y →ₗ[ℝ] Y) = invNegSubspace g := by
      ext y; constructor
      · rintro ⟨w, rfl⟩
        change g ((1 / 2 : ℝ) • (w - g w)) + (1 / 2 : ℝ) • (w - g w) = 0
        rw [map_smul, map_sub, hg2, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
      · intro hy
        refine ⟨y, ?_⟩
        change (1 / 2 : ℝ) • (y - g y) = y
        rw [(mem_invNegSubspace_iff g y).1 hy, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
    let ψ : StrongDual ℝ Y := φ.comp ((invProjNeg g).codRestrict (invNegSubspace g) fun w => by
      change g ((1 / 2 : ℝ) • (w - g w)) + (1 / 2 : ℝ) • (w - g w) = 0
      rw [map_smul, map_sub, hg2, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero])
    have hψ1 : ‖ψ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      rw [one_mul]
      calc ‖ψ w‖ ≤ ‖φ‖ * ‖invProjNeg g w‖ := φ.le_opNorm _
        _ ≤ 1 * (‖invProjNeg g‖ * ‖w‖) :=
            mul_le_mul hφ ((invProjNeg g).le_opNorm w) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * ‖w‖) := by gcongr; exact norm_invProjNeg_le g
        _ = ‖w‖ := by ring
    have hψz : ψ z.1 = 1 := by
      have hPz : invProjNeg g z.1 = z.1 := by
        change (1 / 2 : ℝ) • (z.1 - g z.1) = z.1
        rw [(mem_invNegSubspace_iff g z.1).1 z.2, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
      change φ ⟨invProjNeg g z.1, _⟩ = 1
      simpa [hPz] using hφz
    exact exp_skew_state_zero hS.1 hz hψ1 hψz
  have hρ_mul : ∀ A ∈ invEvenZ g, ∀ B ∈ invEvenZ g, ρ (A * B) = ρ A * ρ B := by
    intro A hA B hB
    ext y
    change (invRestrictNeg g hg2 (A * B) y : Y) = (invRestrictNeg g hg2 A (invRestrictNeg g hg2 B y) : Y)
    have hAB : (g : Y →L[ℝ] Y) * (A * B) = (A * B) * (g : Y →L[ℝ] Y) := by
      rw [← mul_assoc, hA.2, mul_assoc, hB.2, ← mul_assoc]
    rw [invRestrictNeg_apply_of_comm hg2 hAB y, invRestrictNeg_apply_of_comm hg2 hA.2,
      invRestrictNeg_apply_of_comm hg2 hB.2]
    rfl
  have hρ_br : ∀ A ∈ invEvenZ g, ∀ B ∈ invEvenZ g, ρ (opBracket A B) = opBracket (ρ A) (ρ B) := by
    intro A hA B hB
    change ρ (A * B - B * A) = ρ A * ρ B - ρ B * ρ A
    rw [map_sub, hρ_mul A hA B hB, hρ_mul B hB A hA]
  -- `gI = ρ '' I_-` is a norm-closed Lie subalgebra of `Z(Y_-)`, isometrically isomorphic to `I_-`.
  let gI : Set (invNegSubspace g →L[ℝ] invNegSubspace g) := ρ '' invIdealNeg g
  have hρ_iso : ∀ S ∈ invIdealNeg g, ‖ρ S‖ = ‖S‖ := fun S hS =>
    norm_invRestrictNeg_eq_of_mem_ideal hg2 hS
  have hgI_closed : IsClosed gI := by
    rw [← closure_subset_iff_isClosed]
    intro T hT
    replace hT := Metric.mem_closure_iff.1 hT
    have hex : ∀ n : ℕ, ∃ S ∈ invIdealNeg g, ‖T - ρ S‖ < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨_, ⟨S, hSI, rfl⟩, hdist⟩ := hT (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨S, hSI, by rwa [dist_eq_norm] at hdist⟩
    choose Sn hSn hSn_dist using hex
    have hcs : CauchySeq Sn := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdiff : Sn m - Sn n ∈ invIdealNeg g := by
        rw [sub_eq_add_neg]
        exact hI_lie.2.2.1 _ (hSn m) _ (by simpa using hI_lie.2.2.2.1 (-1) _ (hSn n))
      have hm1 : 1 / ((m : ℝ) + 1) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have hNm : (N : ℝ) ≤ m := Nat.cast_le.2 hm
        have hlt := (div_lt_iff₀ hε).1 (lt_of_lt_of_le hN (by linarith : (N : ℝ) ≤ (m : ℝ) + 1))
        linarith
      have hn1 : 1 / ((n : ℝ) + 1) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have hNn : (N : ℝ) ≤ n := Nat.cast_le.2 hn
        have hlt := (div_lt_iff₀ hε).1 (lt_of_lt_of_le hN (by linarith : (N : ℝ) ≤ (n : ℝ) + 1))
        linarith
      rw [dist_eq_norm, ← hρ_iso _ hdiff, map_sub]
      have htri : ‖ρ (Sn m) - ρ (Sn n)‖ ≤ ‖T - ρ (Sn m)‖ + ‖T - ρ (Sn n)‖ := by
        calc ‖ρ (Sn m) - ρ (Sn n)‖ = ‖(T - ρ (Sn n)) - (T - ρ (Sn m))‖ := by congr 1; abel
          _ ≤ ‖T - ρ (Sn n)‖ + ‖T - ρ (Sn m)‖ := norm_sub_le _ _
          _ = ‖T - ρ (Sn m)‖ + ‖T - ρ (Sn n)‖ := add_comm _ _
      linarith [hSn_dist m, hSn_dist n]
    obtain ⟨S, hS_lim⟩ := cauchySeq_tendsto_of_complete hcs
    have hSI : S ∈ invIdealNeg g := hI_lie.1.mem_of_tendsto hS_lim (Eventually.of_forall hSn)
    have hρS : ρ S = T := by
      have h1 : Tendsto (fun n => ρ (Sn n)) atTop (𝓝 (ρ S)) :=
        (ρ.continuous.tendsto S).comp hS_lim
      have h2 : Tendsto (fun n => ρ (Sn n)) atTop (𝓝 T) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn => ?_⟩
        rw [dist_comm, dist_eq_norm]
        have hn1 : 1 / ((n : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have hNn : (N : ℝ) ≤ n := Nat.cast_le.2 hn
          have hlt := (div_lt_iff₀ hε).1 (lt_of_lt_of_le hN (by linarith : (N : ℝ) ≤ (n : ℝ) + 1))
          linarith
        exact (hSn_dist n).trans hn1
      exact tendsto_nhds_unique h1 h2
    exact ⟨S, hSI, hρS⟩
  have hgI_lie : IsNormClosedLieSubalgebra gI := by
    refine ⟨hgI_closed, ⟨0, hI_lie.2.1, map_zero ρ⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      exact ⟨A + B, hI_lie.2.2.1 A hA B hB, map_add ρ A B⟩
    · rintro c _ ⟨A, hA, rfl⟩
      exact ⟨c • A, hI_lie.2.2.2.1 c A hA, map_smul ρ c A⟩
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      exact ⟨opBracket A B, hI_lie.2.2.2.2 A hA B hB, hρ_br A hA.1 B hB.1⟩
  have hgI_skew : ∀ T ∈ gI, IsExpSkewHermitian T := by
    rintro _ ⟨S, hS, rfl⟩; exact hρ_skew S hS.1
  -- `gEven = closure (ρ '' Z_+)` is `Λ`-UIT on `S_{Y_-}` and its `expGroup` normalizes `gI`.
  let gEven : Set (invNegSubspace g →L[ℝ] invNegSubspace g) := closure (ρ '' invEvenZ g)
  have hEven_lie : IsNormClosedLieSubalgebra (invEvenZ g) := isNormClosedLieSubalgebra_invEvenZ g hLumer
  have hgEven_lie : IsNormClosedLieSubalgebra gEven := by
    refine ⟨isClosed_closure, subset_closure ⟨0, hEven_lie.2.1, map_zero ρ⟩,
      fun A hA B hB => map_mem_closure₂ continuous_add hA hB (by
        rintro _ ⟨X, hX, rfl⟩ _ ⟨Z, hZ, rfl⟩
        exact ⟨X + Z, hEven_lie.2.2.1 X hX Z hZ, map_add ρ X Z⟩),
      fun c A hA => map_mem_closure (continuous_const_smul c) hA (by
        rintro _ ⟨X, hX, rfl⟩
        exact ⟨c • X, hEven_lie.2.2.2.1 c X hX, map_smul ρ c X⟩),
      fun A hA B hB => map_mem_closure₂ (by unfold opBracket; fun_prop) hA hB (by
        rintro _ ⟨X, hX, rfl⟩ _ ⟨Z, hZ, rfl⟩
        exact ⟨opBracket X Z, hEven_lie.2.2.2.2 X hX Z hZ, hρ_br X hX Z hZ⟩)⟩
  have hgEven_skew : ∀ T ∈ gEven, IsExpSkewHermitian T := fun T hT =>
    closure_minimal (by rintro _ ⟨S, hS, rfl⟩; exact hρ_skew S hS)
      BanachUltrapower.isClosed_setOf_isExpSkewHermitian hT
  have hgEven_uit : IsUniformInfTransitive gEven Λ := by
    have hZ := isUniformInfTransitive_ZSet_of_lt hLT hLumer
    intro y φ hy hφ hφy v hφv
    let ψ : StrongDual ℝ Y := φ.comp ((invProjNeg g).codRestrict (invNegSubspace g) fun w => by
      change g ((1 / 2 : ℝ) • (w - g w)) + (1 / 2 : ℝ) • (w - g w) = 0
      rw [map_smul, map_sub, hg2, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero])
    have hψ1 : ‖ψ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      rw [one_mul]
      calc ‖ψ w‖ ≤ ‖φ‖ * ‖invProjNeg g w‖ := φ.le_opNorm _
        _ ≤ 1 * (‖invProjNeg g‖ * ‖w‖) :=
            mul_le_mul hφ ((invProjNeg g).le_opNorm w) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * ‖w‖) := by gcongr; exact norm_invProjNeg_le g
        _ = ‖w‖ := by ring
    have hPy : invProjNeg g y.1 = y.1 := by
      change (1 / 2 : ℝ) • (y.1 - g y.1) = y.1
      rw [(mem_invNegSubspace_iff g y.1).1 y.2, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
    have hPv : invProjNeg g v.1 = v.1 := by
      change (1 / 2 : ℝ) • (v.1 - g v.1) = v.1
      rw [(mem_invNegSubspace_iff g v.1).1 v.2, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
    have hψy : ψ y.1 = 1 := by change φ ⟨invProjNeg g y.1, _⟩ = 1; simpa [hPy] using hφy
    have hψv : ψ v.1 = 0 := by change φ ⟨invProjNeg g v.1, _⟩ = 0; simpa [hPv] using hφv
    obtain ⟨S0, hS0Z, hS0y, hS0n⟩ := hZ y.1 ψ hy hψ1 hψy v.1 hψv
    let Sp : Y →L[ℝ] Y := invAvg g S0
    have hSp_even : Sp ∈ invEvenZ g :=
      ⟨isExpSkewHermitian_invAvg hLumer hg2 hS0Z, invAvg_comm hg2 S0⟩
    refine ⟨ρ Sp, subset_closure ⟨Sp, hSp_even, rfl⟩, Subtype.ext ?_, ?_⟩
    · change (invRestrictNeg g hg2 Sp y : Y) = v.1
      rw [invRestrictNeg_apply_of_comm hg2 hSp_even.2 y]
      change (1 / 2 : ℝ) • (S0 y.1 + g (S0 (g y.1))) = v.1
      rw [(mem_invNegSubspace_iff g y.1).1 y.2, map_neg, map_neg, hS0y,
        (mem_invNegSubspace_iff g v.1).1 v.2, neg_neg, ← two_smul ℝ, smul_smul]; norm_num
    · have hρSp : ‖ρ Sp‖ ≤ ‖Sp‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Sp) fun w => ?_
        change ‖invProjNeg g (Sp w.1)‖ ≤ ‖Sp‖ * ‖w.1‖
        calc ‖invProjNeg g (Sp w.1)‖ ≤ ‖invProjNeg g‖ * ‖Sp w.1‖ := (invProjNeg g).le_opNorm _
          _ ≤ 1 * (‖Sp‖ * ‖w.1‖) := mul_le_mul (norm_invProjNeg_le g) (Sp.le_opNorm _) (norm_nonneg _) zero_le_one
          _ = ‖Sp‖ * ‖w.1‖ := one_mul _
      exact hρSp.trans ((norm_invAvg_le S0).trans hS0n)
  have hNeg_rank : 1 < Module.rank ℝ (invNegSubspace g) := by
    by_contra hle
    push Not at hle
    have hfin : Module.Finite ℝ (invNegSubspace g) :=
      Module.finite_of_rank_eq_nat (n := if Module.rank ℝ (invNegSubspace g) = 0 then 0 else 1) (by
        split_ifs with h0
        · exact h0
        · have hge1 : 1 ≤ Module.rank ℝ (invNegSubspace g) := by
            rw [Cardinal.one_le_iff_ne_zero]; exact h0
          exact le_antisymm hle hge1)
    exact hInfNeg hfin
  have hG_MT : IsSubgroupMicrotransitive (expGroup gEven hgEven_skew) :=
    expGroup_subgroupMT hNeg_rank (isUniformlySmooth_submodule (isUniformlySmooth_of_lt hLT) _)
      hΛ hgEven_lie hgEven_skew hgEven_uit hBCH
  -- `gI` is a Lie ideal of `gEven`, so `expGroup gEven` normalizes `gI`.
  have hgI_ideal : ∀ A ∈ gEven, ∀ X ∈ gI, opBracket A X ∈ gI := by
    intro A hA X hX
    rcases hX with ⟨S, hSI, rfl⟩
    have hcont : Continuous (fun B : invNegSubspace g →L[ℝ] invNegSubspace g => opBracket B (ρ S)) := by
      unfold opBracket; fun_prop
    rw [← hgI_closed.closure_eq]
    refine map_mem_closure (f := fun B => opBracket B (ρ S)) hcont hA ?_
    rintro _ ⟨T, hT, rfl⟩
    refine ⟨opBracket T S, ⟨hEven_lie.2.2.2.2 T hT S hSI.1, fun y hy => ?_⟩, hρ_br T hT S hSI.1⟩
    change T (S y) - S (T y) = 0
    have hTy : T y ∈ invPosSubspace g := by
      change g (T y) - T y = 0
      have h1 := congrArg (fun M : Y →L[ℝ] Y => M y) hT.2
      change g (T y) = T (g y) at h1
      rw [h1, (mem_invPosSubspace_iff g y).1 hy, sub_self]
    rw [hSI.2 y hy, hSI.2 (T y) hTy, map_zero, sub_self]
  have hgI_norm_both : ∀ T ∈ expGroup gEven hgEven_skew,
      (∀ X ∈ gI, (T : invNegSubspace g →L[ℝ] invNegSubspace g) * X *
        (T.symm : invNegSubspace g →L[ℝ] invNegSubspace g) ∈ gI) ∧
      (∀ X ∈ gI, (T.symm : invNegSubspace g →L[ℝ] invNegSubspace g) * X *
        (T : invNegSubspace g →L[ℝ] invNegSubspace g) ∈ gI) := by
    intro T hT
    induction hT using Subgroup.closure_induction with
    | mem T hT =>
      rcases hT with ⟨A, hA, rfl⟩
      have hnegA : -A ∈ gEven := by simpa using hgEven_lie.2.2.2.1 (-1) A hA
      refine ⟨fun X hX => exp_conj_mem_of_ideal hgI_lie.1 hgI_lie.2.1 hgI_lie.2.2.1 hgI_lie.2.2.2.1
        (hgI_ideal A hA) hX, fun X hX => ?_⟩
      change NormedSpace.exp (-A) * X * NormedSpace.exp A ∈ gI
      have h := exp_conj_mem_of_ideal hgI_lie.1 hgI_lie.2.1 hgI_lie.2.2.1 hgI_lie.2.2.2.1
        (hgI_ideal (-A) hnegA) hX
      rwa [neg_neg] at h
    | one =>
      have h1 : ((1 : invNegSubspace g ≃ₗᵢ[ℝ] invNegSubspace g) :
          invNegSubspace g →L[ℝ] invNegSubspace g) = 1 := rfl
      have h1s : ((1 : invNegSubspace g ≃ₗᵢ[ℝ] invNegSubspace g).symm :
          invNegSubspace g →L[ℝ] invNegSubspace g) = 1 := rfl
      exact ⟨fun X hX => by rw [h1, h1s, one_mul, mul_one]; exact hX,
        fun X hX => by rw [h1, h1s, one_mul, mul_one]; exact hX⟩
    | mul T₁ T₂ _ _ ih₁ ih₂ =>
      refine ⟨fun X hX => ?_, fun X hX => ?_⟩
      · have : ((T₁ * T₂ : _ ≃ₗᵢ[ℝ] _) : _ →L[ℝ] _) * X * (((T₁ * T₂).symm : _ →L[ℝ] _)) =
            (T₁ : _ →L[ℝ] _) * ((T₂ : _ →L[ℝ] _) * X * (T₂.symm : _ →L[ℝ] _)) * (T₁.symm : _ →L[ℝ] _) := by
          ext z; rfl
        rw [this]; exact ih₁.1 _ (ih₂.1 X hX)
      · have : (((T₁ * T₂).symm : _ →L[ℝ] _)) * X * ((T₁ * T₂ : _ ≃ₗᵢ[ℝ] _) : _ →L[ℝ] _) =
            (T₂.symm : _ →L[ℝ] _) * ((T₁.symm : _ →L[ℝ] _) * X * (T₁ : _ →L[ℝ] _)) * (T₂ : _ →L[ℝ] _) := by
          ext z; rfl
        rw [this]; exact ih₂.2 _ (ih₁.2 X hX)
    | inv T _ ih => exact ⟨ih.2, ih.1⟩
  -- Every `T ∈ expGroup gI` comes from `h ∈ H_-`, so `expGroup gI` is NOT irreducible (A4.1(2))!
  have hnot_irred := involution_not_irreducible_neg hdim hΛ hLT hNonEuc g hg2 hg_ne_id hg_ne_neg
    hUC hLTAnalytic hLumer hBCH hAuerbach hSpecProj hL6
  push Not at hnot_irred
  obtain ⟨W, hWc, hWne, hWinv, hWtop⟩ := hnot_irred
  obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
    by_contra h; push Not at h; exact hWne ((Submodule.eq_bot_iff _).2 h)
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set y₀ : invNegSubspace g := ‖w‖⁻¹ • w
  have hy₀ : ‖y₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwpos, inv_mul_cancel₀ hwpos.ne']
  have hy₀W : y₀ ∈ W := W.smul_mem _ hwW
  -- Every `T ∈ expGroup gI` preserves `W` (because `exp(S) ∈ H_-` for `S ∈ I_-`!).
  have hW_gI : ∀ T ∈ expGroup gI hgI_skew, ∀ z ∈ W, T z ∈ W := by
    have hgen : ∀ (S : Y →L[ℝ] Y) (hS : S ∈ invIdealNeg g), expIso hS.1.1 ∈ invFixGroupNeg g ∧
        ∀ z : invNegSubspace g, (expIso (hρ_skew S hS.1) z : Y) = expIso hS.1.1 z.1 := by
      intro S hS
      have hcomm : (g : Y →L[ℝ] Y) * NormedSpace.exp S = NormedSpace.exp S * (g : Y →L[ℝ] Y) := by
        have hUV := invol_mul_self hg2
        have hc := exp_conj_clm (g : Y →L[ℝ] Y) (g : Y →L[ℝ] Y) S hUV hUV
        have h1 : (g : Y →L[ℝ] Y) * S * (g : Y →L[ℝ] Y) = S := by
          rw [hS.1.2, mul_assoc, hUV, mul_one]
        rw [h1] at hc
        calc (g : Y →L[ℝ] Y) * NormedSpace.exp S
            = ((g : Y →L[ℝ] Y) * NormedSpace.exp S * (g : Y →L[ℝ] Y)) * (g : Y →L[ℝ] Y) := by
              rw [mul_assoc, hUV, mul_one]
          _ = NormedSpace.exp S * (g : Y →L[ℝ] Y) := by rw [← hc]
      have hfix : ∀ y ∈ invPosSubspace g, NormedSpace.exp S y = y := by
        intro y hy
        have hpow : ∀ k : ℕ, (S ^ (k + 1)) y = 0 := fun k => by
          rw [pow_succ]; change (S ^ k) (S y) = 0; rw [hS.2 y hy, map_zero]
        have hHas : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (S ^ k) y) (NormedSpace.exp S y) :=
          exp_hasSum_apply S (ContinuousLinearMap.id ℝ Y) y
        have h0 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (S ^ k) y) y := by
          rw [← hasSum_nat_add_iff' 1]
          simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
            one_apply_eq_self, one_smul, sub_self]
          have hzero : (fun k : ℕ => (((k + 1).factorial : ℝ)⁻¹) • (S ^ (k + 1)) y) = fun _ => 0 :=
            funext fun k => by rw [hpow k, smul_zero]
          rw [hzero]; exact hasSum_zero
        exact hHas.unique h0
      refine ⟨⟨hfix, fun y => (congrArg (fun M : Y →L[ℝ] Y => M y) hcomm).symm⟩, fun z => ?_⟩
      have hpow_eq : ∀ k : ℕ, ((ρ S ^ k) z : Y) = (S ^ k) z.1 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', pow_succ']
          change (invRestrictNeg g hg2 S ((ρ S ^ k) z) : Y) = S ((S ^ k) z.1)
          rw [invRestrictNeg_apply_of_comm hg2 hS.1.2, ih]
      have h1 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (S ^ k) z.1) (NormedSpace.exp S z.1) :=
        exp_hasSum_apply S (ContinuousLinearMap.id ℝ Y) z.1
      have h2 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • ((ρ S ^ k) z : Y))
          ((expIso (hρ_skew S hS.1) z : invNegSubspace g) : Y) :=
        expIso_hasSum_apply (hρ_skew S hS.1) (invNegSubspace g).subtypeL z
      exact h2.unique (h1.congr_fun fun k => by rw [hpow_eq k])
    have hboth : ∀ T ∈ expGroup gI hgI_skew, (∀ z ∈ W, T z ∈ W) ∧ (∀ z ∈ W, T⁻¹ z ∈ W) := by
      intro T hT
      induction hT using Subgroup.closure_induction with
      | mem T hT =>
        rcases hT with ⟨A, ⟨S, hSI, rfl⟩, rfl⟩
        have hnegSI : -S ∈ invIdealNeg g := by simpa using hI_lie.2.2.2.1 (-1) S hSI
        obtain ⟨hh1, heq1⟩ := hgen S hSI
        obtain ⟨hh2, heq2⟩ := hgen (-S) hnegSI
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · have hmem := hWinv _ hh1 z hz
          convert hmem using 1; exact Subtype.ext (heq1 z)
        · have hmem := hWinv _ hh2 z hz
          convert hmem using 1
          apply Subtype.ext
          rw [expIso_inv_eq (hρ_skew S hSI.1) (hρ_skew (-S) hnegSI.1) (map_neg ρ S).symm]
          exact heq2 z
      | one => exact ⟨fun _ hz => hz, fun _ hz => hz⟩
      | mul T₁ T₂ _ _ ih₁ ih₂ =>
        exact ⟨fun z hz => ih₁.1 _ (ih₂.1 z hz), fun z hz => ih₂.2 _ (ih₁.2 z hz)⟩
      | inv T _ ih => exact ⟨ih.2, ih.1⟩
    exact fun T hT => (hboth T hT).1
  have hleaf_prop : leaf gI hgI_skew y₀ ≠ ⊤ := by
    intro htop
    have hle : leaf gI hgI_skew y₀ ≤ W := by
      refine Submodule.topologicalClosure_minimal _ ?_ hWc
      rw [Submodule.span_le]
      rintro _ ⟨T, hT, rfl⟩
      exact hW_gI T hT y₀ hy₀W
    rw [htop] at hle
    exact hWtop (top_unique hle)
  have hgI_ne : ∃ T ∈ gI, T ≠ 0 := by
    obtain ⟨S, hSI, hSne⟩ := hI0
    refine ⟨ρ S, ⟨S, hSI, rfl⟩, fun h => hSne ?_⟩
    have hn : ‖S‖ = 0 := by rw [← hρ_iso S hSI, h, ContinuousLinearMap.opNorm_zero]
    exact norm_eq_zero.1 hn
  -- Apply Proposition A1.6(1c) to `(Y_-, expGroup gEven, gI)`!
  obtain ⟨hfin_gI, h13_gI⟩ := dim_one_or_three_of_proper_leaf hNeg_rank hG_MT hgI_lie hgI_skew
    (fun T hT => (hgI_norm_both T hT).1) hgI_ne hy₀ hleaf_prop hL6
  -- Transport `dim` and basis back along the isometric linear equivalence `ρ : I_- ≃ₗ gI`!
  let eI : lieSubmodule (invIdealNeg g) hI_lie ≃ₗ[ℝ] lieSubmodule gI hgI_lie :=
    LinearEquiv.ofBijective
      ({ toFun := fun S => ⟨ρ S.1, ⟨S.1, S.2, rfl⟩⟩
         map_add' := fun A B => Subtype.ext (map_add ρ A.1 B.1)
         map_smul' := fun c A => Subtype.ext (map_smul ρ c A.1) } :
         lieSubmodule (invIdealNeg g) hI_lie →ₗ[ℝ] lieSubmodule gI hgI_lie)
      ⟨fun A B h => Subtype.ext (by
          have h0 : ρ (A.1 - B.1) = 0 := by
            rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
          have hdiff : A.1 - B.1 ∈ invIdealNeg g := by
            rw [sub_eq_add_neg]
            exact hI_lie.2.2.1 _ A.2 _ (by simpa using hI_lie.2.2.2.1 (-1) _ B.2)
          have hn : ‖A.1 - B.1‖ = 0 := by rw [← hρ_iso _ hdiff, h0, ContinuousLinearMap.opNorm_zero]
          exact sub_eq_zero.1 (norm_eq_zero.1 hn)),
       fun ⟨_, S, hSI, rfl⟩ => ⟨⟨S, hSI⟩, rfl⟩⟩
  have := hfin_gI
  have hfin_I : Module.Finite ℝ (lieSubmodule (invIdealNeg g) hI_lie) :=
    Module.Finite.equiv eI.symm
  have hfr_eq : Module.finrank ℝ (lieSubmodule (invIdealNeg g) hI_lie) =
      Module.finrank ℝ (lieSubmodule gI hgI_lie) := eI.finrank_eq
  refine ⟨hfin_I, ?_⟩
  rcases h13_gI with h1 | ⟨h3, f₁, f₂, f₃, hf₁, hf₂, hf₃, hli_f, hbr12, hbr23, hbr31⟩
  · right; left
    refine ⟨hfr_eq.trans h1, fun S hSI => ?_⟩
    -- In dim 1, `gI = ℝ (ρ S)` (if `S ≠ 0`); use `exists_approx_eigvec_sq_add_norm_sq` + ultrapower leaf partition!
    by_cases hS0 : S = 0
    · subst hS0; ext y; simp [invRestrictNeg]
    set T := ρ S
    have hTnorm : ‖T‖ = ‖S‖ := hρ_iso S hSI
    have hTne : T ≠ 0 := fun h => hS0 (norm_eq_zero.1 (by rw [← hTnorm, h, ContinuousLinearMap.opNorm_zero]))
    -- Every element of `gI` is a scalar multiple of `T`.
    have hgI_span : ∀ B ∈ gI, ∃ r : ℝ, B = r • T := by
      intro B hB
      have hdep : ¬ LinearIndependent ℝ ![(⟨T, ⟨S, hSI, rfl⟩⟩ : lieSubmodule gI hgI_lie), ⟨B, hB⟩] := by
        intro hli
        have hc := hli.fintype_card_le_finrank
        rw [h1, Fintype.card_fin] at hc; omega
      rw [Fintype.not_linearIndependent_iff] at hdep
      obtain ⟨c, hsum, i, hci⟩ := hdep
      have hv : c 0 • T + c 1 • B = 0 := by
        have h := congrArg Subtype.val hsum
        simpa [Fin.sum_univ_two] using h
      have hc1 : c 1 ≠ 0 := by
        intro h0
        rw [h0, zero_smul, add_zero] at hv
        have hc0 : c 0 = 0 := (smul_eq_zero.1 hv).resolve_right hTne
        fin_cases i
        · exact hci hc0
        · exact hci h0
      refine ⟨-(c 0 / c 1), ?_⟩
      have h1' : c 1 • B = (-c 0) • T := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hv
      calc B = (c 1)⁻¹ • (c 1 • B) := by rw [inv_smul_smul₀ hc1]
        _ = (c 1)⁻¹ • ((-c 0) • T) := by rw [h1']
        _ = (-(c 0 / c 1)) • T := by rw [smul_smul]; congr 1; ring
    -- Apply `exists_approx_eigvec_sq_add_norm_sq` to `T` on `invNegSubspace g`.
    have : Nontrivial (invNegSubspace g) := ⟨⟨y₀, 0, fun h => by rw [h, norm_zero] at hy₀; norm_num at hy₀⟩⟩
    set A : invNegSubspace g →L[ℝ] invNegSubspace g := T * T + (‖T‖ ^ 2 : ℝ) • 1
    suffices hA0 : A = 0 by
      have hsub : T * T = -(‖T‖ ^ 2 : ℝ) • 1 := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hA0
      change invRestrictNeg g hg2 S * invRestrictNeg g hg2 S = -(‖T‖ ^ 2 : ℝ) • 1 at hsub
      rwa [hTnorm] at hsub
    by_contra hAne
    choose wn hwn1 hAwn using fun n : ℕ =>
      TaylorC.exists_approx_eigvec_sq_add_norm_sq hSinclair (hρ_skew S hSI.1)
        (1 / ((n : ℝ) + 1)) (by positivity)
    let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
    let EU := BanachUltrapower (invNegSubspace g) 𝒰
    let GU := BanachUltrapower.ultraSubgroup (𝒰 := 𝒰) (expGroup gEven hgEven_skew)
    let gIU := closure (BanachUltrapower.ultraSet (𝒰 := 𝒰) gI)
    have hgIU_lie : IsNormClosedLieSubalgebra gIU :=
      BanachUltrapower.isNormClosedLieSubalgebra_closure_ultraSet hgI_lie
    have hgIU_skew : ∀ B ∈ gIU, IsExpSkewHermitian B :=
      fun _ hB => BanachUltrapower.closure_ultraSet_subset_skew hgI_skew hB
    have hGU_MT : IsSubgroupMicrotransitive GU :=
      BanachUltrapower.isSubgroupMicrotransitive_ultrapower hG_MT
    have hEU_dim : 1 < Module.rank ℝ EU :=
      lt_of_lt_of_le hNeg_rank (LinearMap.rank_le_of_injective _ (BanachUltrapower.diagEmbed _ 𝒰).injective)
    have hgIU_norm : ∀ U ∈ GU, ∀ B ∈ gIU, (U : EU →L[ℝ] EU) * B * (U.symm : EU →L[ℝ] EU) ∈ gIU := by
      rintro U ⟨Un, hUnG, hU⟩ B hB
      have hcont : Continuous fun M : EU →L[ℝ] EU =>
          (U : EU →L[ℝ] EU) * M * (U.symm : EU →L[ℝ] EU) :=
        (continuous_const.mul continuous_id).mul continuous_const
      refine map_mem_closure
        (f := fun M : EU →L[ℝ] EU => (U : EU →L[ℝ] EU) * M * (U.symm : EU →L[ℝ] EU))
        hcont hB ?_
      rintro _ ⟨Bn, ⟨C, hC, hBnC⟩, hBng, rfl⟩
      refine ⟨fun n => (Un n : invNegSubspace g →L[ℝ] invNegSubspace g) * Bn n *
            ((Un n).symm : invNegSubspace g →L[ℝ] invNegSubspace g),
        ⟨C, hC, fun n => (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
          (norm_nonneg _)).trans (by
            have h1 : ‖(Un n : invNegSubspace g →L[ℝ] invNegSubspace g)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
                rw [one_mul]; exact ((Un n).norm_map x).le
            have h2 : ‖((Un n).symm : invNegSubspace g →L[ℝ] invNegSubspace g)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
                rw [one_mul]; exact ((Un n).symm.norm_map x).le
            have h12 : ‖(Un n : invNegSubspace g →L[ℝ] invNegSubspace g)‖ * ‖Bn n‖ ≤ 1 * C :=
              mul_le_mul h1 (hBnC n) (norm_nonneg _) zero_le_one
            calc ‖(Un n : invNegSubspace g →L[ℝ] invNegSubspace g)‖ * ‖Bn n‖ *
                    ‖((Un n).symm : invNegSubspace g →L[ℝ] invNegSubspace g)‖
                ≤ (1 * C) * 1 := mul_le_mul h12 h2 (norm_nonneg _) (by positivity)
              _ = C := by ring))⟩,
        fun n => (hgI_norm_both (Un n) (hUnG n)).1 (Bn n) (hBng n), ?_⟩
      rw [← hU]
      ext z; induction z using BanachUltrapower.ind with | h xb => rfl
    let TU : EU →L[ℝ] EU := BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => T)
      ⟨‖T‖, norm_nonneg T, fun _ => le_rfl⟩
    let AU : EU →L[ℝ] EU := TU * TU + (‖T‖ ^ 2 : ℝ) • 1
    have hTU_mem : TU ∈ gIU := subset_closure ⟨fun _ => T, ⟨‖T‖, norm_nonneg T, fun _ => le_rfl⟩,
      fun _ => ⟨S, hSI, rfl⟩, rfl⟩
    have hTU_ne : TU ≠ 0 := by
      intro h0
      have h1 : ‖TU‖ = ‖T‖ := tendsto_nhds_unique
        (BanachUltrapower.tendsto_norm_ultraCLM (𝒰 := 𝒰) (fun _ => T)
          ⟨‖T‖, norm_nonneg T, fun _ => le_rfl⟩) tendsto_const_nhds
      rw [h0, norm_zero] at h1; exact hTne ((ContinuousLinearMap.opNorm_zero_iff T).1 h1.symm)
    have hgIU_ne : ∃ B ∈ gIU, B ≠ 0 := ⟨TU, hTU_mem, hTU_ne⟩
    -- Every leaf of `gIU` is proper (by Riesz, identical to `bounded_below_of_proper_leaf`) and `AU`-invariant.
    have hAU_leaf : ∀ z : EU, ∀ u ∈ leaf gIU hgIU_skew z, AU u ∈ leaf gIU hgIU_skew z := by
      intro z u hu
      have h1 : TU u ∈ leaf gIU hgIU_skew z := leaf_invariant_skew hgIU_lie hgIU_skew hTU_mem hu
      have h2 : TU (TU u) ∈ leaf gIU hgIU_skew z := leaf_invariant_skew hgIU_lie hgIU_skew hTU_mem h1
      exact (leaf gIU hgIU_skew z).add_mem h2 ((leaf gIU hgIU_skew z).smul_mem _ hu)
    let wb : BoundedSeq (invNegSubspace g) := ⟨wn, 1, zero_le_one, fun n => (hwn1 n).le⟩
    let a : EU := BanachUltrapower.mk wb
    have ha1 : ‖a‖ = 1 := tendsto_nhds_unique (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) wb)
      (tendsto_const_nhds.congr fun n => (hwn1 n).symm)
    have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha1; norm_num at ha1
    have hAU_a : AU a = 0 := by
      have heq : AU a = BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => A)
          ⟨‖A‖, norm_nonneg A, fun _ => le_rfl⟩ a := by
        change TU (TU a) + (‖T‖ ^ 2 : ℝ) • a = _
        rw [BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk,
          BanachUltrapower.ultraCLM_mk, ← BanachUltrapower.mk_smul, ← BanachUltrapower.mk_add]
        rfl
      rw [heq, BanachUltrapower.ultraCLM_mk, ← BanachUltrapower.mk_zero, BanachUltrapower.mk_eq_iff]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => by
          change ‖(ρ S * ρ S + (‖ρ S‖ ^ 2 : ℝ) • 1) (wn n) - 0‖ ≤ _
          rw [sub_zero]; exact (hAwn n).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)
    -- Show `leaf gIU a ≠ ⊤` using Riesz's lemma on `leaf gI (wn n)`!
    have hprop_n : ∀ n, ∃ u : invNegSubspace g, u ∉ leaf gI hgI_skew (wn n) := by
      intro n
      obtain ⟨U, hUG, hUy⟩ := subgroupMT_transitive hNeg_rank hG_MT y₀ (wn n) hy₀ (hwn1 n)
      have hmap : (leaf gI hgI_skew y₀).map U.toLinearMap = leaf gI hgI_skew (wn n) := by
        rw [← hUy]; exact leaf_map_eq hgI_skew (fun U hU => (hgI_norm_both U hU).1) hUG y₀
      by_contra h; push Not at h; apply hleaf_prop
      rw [Submodule.eq_top_iff']; intro z
      have hUz : U z ∈ leaf gI hgI_skew (wn n) := h (U z)
      rw [← hmap] at hUz; obtain ⟨q, hq, hqz⟩ := hUz; rwa [U.injective hqz] at hq
    choose un _ hun1 hun_dist using fun n =>
      riesz_lemma_of_lt_one (isClosed_leaf gI hgI_skew (wn n)) (hprop_n n) (r := 1 / 2) (by norm_num)
    let L0 : Submodule ℝ EU :=
      { carrier := {b | ∃ s : BoundedSeq (invNegSubspace g), BanachUltrapower.mk s = b ∧
          ∀ n, s.seq n ∈ leaf gI hgI_skew (wn n)}
        zero_mem' := ⟨0, rfl, fun n => (leaf gI hgI_skew (wn n)).zero_mem⟩
        add_mem' := by rintro _ _ ⟨s₁, rfl, h₁⟩ ⟨s₂, rfl, h₂⟩; exact ⟨s₁ + s₂, rfl, fun n => (leaf _ _ _).add_mem (h₁ n) (h₂ n)⟩
        smul_mem' := by rintro c _ ⟨s, rfl, h⟩; exact ⟨c • s, rfl, fun n => (leaf _ _ _).smul_mem c (h n)⟩ }
    let La : Submodule ℝ EU := L0.topologicalClosure
    let ub : BoundedSeq (invNegSubspace g) := ⟨un, 1, zero_le_one, fun n => (hun1 n).le⟩
    have hu_not_La : BanachUltrapower.mk ub ∉ La := by
      intro hmem
      have hcl : (BanachUltrapower.mk ub : EU) ∈ closure (L0 : Set EU) := hmem
      rw [Metric.mem_closure_iff] at hcl
      obtain ⟨b, ⟨s, rfl, hs⟩, hdist⟩ := hcl (1 / 2) (by norm_num)
      have hge : (1 / 2 : ℝ) ≤ ‖(BanachUltrapower.mk ub : EU) - BanachUltrapower.mk s‖ := by
        rw [← BanachUltrapower.mk_sub]
        exact ge_of_tendsto (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (ub - s))
          (Eventually.of_forall fun n => hun_dist n (s.seq n) (hs n))
      rw [dist_eq_norm] at hdist; linarith
    have hgen_La : ∀ B ∈ gIU, ∀ b ∈ La, NormedSpace.exp B b ∈ La := by
      intro B hB b hb
      have h1 : ∀ M ∈ BanachUltrapower.ultraSet (𝒰 := 𝒰) gI, ∀ s ∈ L0, NormedSpace.exp M s ∈ L0 := by
        rintro _ ⟨Mn, hMnB, hMng, rfl⟩ _ ⟨s, rfl, hs⟩
        rw [BanachUltrapower.exp_ultraCLM, BanachUltrapower.ultraCLM_mk]
        exact ⟨_, rfl, fun n => leaf_invariant_expGroup hgI_skew (expIso_mem_expGroup hgI_skew (hMng n)) (hs n)⟩
      have h2 : ∀ s ∈ L0, NormedSpace.exp B s ∈ La := fun s hs =>
        map_mem_closure (f := fun M : EU →L[ℝ] EU => NormedSpace.exp M s)
          ((ContinuousLinearMap.apply ℝ EU s).continuous.comp
            BanachUltrapower.continuous_exp_clm) hB fun M hM => h1 M hM s hs
      exact closure_minimal (fun s hs => h2 s hs)
        ((Submodule.isClosed_topologicalClosure L0).preimage (NormedSpace.exp B).continuous) hb
    have hLa_inv : ∀ U ∈ expGroup gIU hgIU_skew, (∀ b ∈ La, U b ∈ La) ∧ (∀ b ∈ La, U⁻¹ b ∈ La) := by
      intro U hU
      induction hU using Subgroup.closure_induction with
      | mem U hU =>
        rcases hU with ⟨B, hB, rfl⟩
        exact ⟨fun b hb => hgen_La B hB b hb,
          fun b hb => hgen_La (-B) (by simpa using hgIU_lie.2.2.2.1 (-1) B hB) b hb⟩
      | one => exact ⟨fun _ hb => hb, fun _ hb => hb⟩
      | mul U₁ U₂ _ _ ih₁ ih₂ =>
        exact ⟨fun b hb => ih₁.1 _ (ih₂.1 b hb), fun b hb => ih₂.2 _ (ih₁.2 b hb)⟩
      | inv U _ ih => exact ⟨ih.2, ih.1⟩
    have hleaf_le_La : leaf gIU hgIU_skew a ≤ La := by
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure L0)
      rw [Submodule.span_le]; rintro _ ⟨U, hU, rfl⟩
      exact (hLa_inv U hU).1 a (Submodule.le_topologicalClosure _
        ⟨wb, rfl, fun n => mem_leaf_self gI hgI_skew (wn n)⟩)
    have hu_not_leaf : BanachUltrapower.mk ub ∉ leaf gIU hgIU_skew a :=
      fun h => hu_not_La (hleaf_le_La h)
    -- `AU` vanishes off `leaf gIU a` by the leaf partition, hence `AU = 0` by density, contradicting `A ≠ 0`!
    have hAU_off : ∀ w : EU, w ∉ leaf gIU hgIU_skew a → AU w = 0 := by
      intro w hw
      by_contra hAw
      have hw0 : w ≠ 0 := fun h => hAw (by rw [h, map_zero])
      have hwa0 : w + a ≠ 0 := fun h => hw ((eq_neg_of_add_eq_zero_left h) ▸
        (leaf gIU hgIU_skew a).neg_mem (mem_leaf_self gIU hgIU_skew a))
      have hAw_w : AU w ∈ leaf gIU hgIU_skew w := hAU_leaf w w (mem_leaf_self _ _ w)
      have hAw_wa : AU w ∈ leaf gIU hgIU_skew (w + a) := by
        have h1 : AU (w + a) = AU w := by rw [map_add, hAU_a, add_zero]
        rw [← h1]; exact hAU_leaf (w + a) (w + a) (mem_leaf_self _ _ (w + a))
      have hEq1 := leaf_eq_of_mem_nonzero hEU_dim hGU_MT hgIU_lie hgIU_skew hgIU_norm hgIU_ne hw0 hAw hAw_w
      have hEq2 := leaf_eq_of_mem_nonzero hEU_dim hGU_MT hgIU_lie hgIU_skew hgIU_norm hgIU_ne hwa0 hAw hAw_wa
      have ha_in_w : a ∈ leaf gIU hgIU_skew w := by
        have hwa_in_w : w + a ∈ leaf gIU hgIU_skew w := by
          rw [← hEq1, hEq2]; exact mem_leaf_self _ _ (w + a)
        simpa using (leaf gIU hgIU_skew w).sub_mem hwa_in_w (mem_leaf_self _ _ w)
      have hEq3 := leaf_eq_of_mem_nonzero hEU_dim hGU_MT hgIU_lie hgIU_skew hgIU_norm hgIU_ne hw0 ha0 ha_in_w
      exact hw (hEq3 ▸ mem_leaf_self _ _ w)
    have hAU_zero : AU = 0 := by
      ext z
      by_cases hz : z ∈ leaf gIU hgIU_skew a
      · let seq : ℕ → EU := fun n => z + (1 / ((n : ℝ) + 1)) • BanachUltrapower.mk ub
        have hoff : ∀ n, seq n ∉ leaf gIU hgIU_skew a := fun n hm => by
          have h1 : (1 / ((n : ℝ) + 1)) • BanachUltrapower.mk ub ∈ leaf gIU hgIU_skew a := by
            simpa [seq] using (leaf gIU hgIU_skew a).sub_mem hm hz
          have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
          exact hu_not_leaf (by simpa [smul_smul, mul_inv_cancel₀ hpos] using
            (leaf gIU hgIU_skew a).smul_mem ((n : ℝ) + 1) h1)
        have hlim : Tendsto seq atTop (𝓝 z) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          have hnorm : (fun n : ℕ => ‖seq n - z‖) =
              fun n : ℕ => (1 / ((n : ℝ) + 1)) * ‖(BanachUltrapower.mk ub : EU)‖ :=
            funext fun n => by
              change ‖(z + (1 / ((n : ℝ) + 1)) • (BanachUltrapower.mk ub : EU)) - z‖ = _
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
          rw [hnorm]
          have hmul := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
            ‖(BanachUltrapower.mk ub : EU)‖
          rw [zero_mul] at hmul
          exact hmul
        have h0 : (fun n => AU (seq n)) = fun _ => 0 := funext fun n => hAU_off (seq n) (hoff n)
        have hAlim : Tendsto (fun n => AU (seq n)) atTop (𝓝 (AU z)) :=
          (AU.continuous.tendsto z).comp hlim
        rw [h0] at hAlim
        exact tendsto_nhds_unique hAlim tendsto_const_nhds
      · exact hAU_off z hz
    -- `AU = 0` contradicts `A ≠ 0` via `diagEmbed`!
    obtain ⟨v, hv⟩ : ∃ v : invNegSubspace g, A v ≠ 0 := by
      by_contra h; push Not at h; exact hAne (ContinuousLinearMap.ext h)
    have hdiag : AU (BanachUltrapower.diagEmbed (invNegSubspace g) 𝒰 v) =
        BanachUltrapower.diagEmbed (invNegSubspace g) 𝒰 (A v) := by
      change TU (TU (BanachUltrapower.diagEmbed (invNegSubspace g) 𝒰 v)) +
        (‖T‖ ^ 2 : ℝ) • BanachUltrapower.diagEmbed (invNegSubspace g) 𝒰 v = _
      rw [BanachUltrapower.diagEmbed_apply, BanachUltrapower.diagEmbed_apply,
        BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk,
        ← BanachUltrapower.mk_smul, ← BanachUltrapower.mk_add]
      exact congrArg BanachUltrapower.mk (BoundedSeq.ext (funext fun _ => rfl))
    rw [hAU_zero, zero_apply] at hdiag
    exact hv ((BanachUltrapower.diagEmbed (invNegSubspace g) 𝒰).injective (by simpa using hdiag.symm))
  · right; right
    refine ⟨hfr_eq.trans h3, ?_⟩
    obtain ⟨e₁, he₁, hf₁_eq⟩ := hf₁
    obtain ⟨e₂, he₂, hf₂_eq⟩ := hf₂
    obtain ⟨e₃, he₃, hf₃_eq⟩ := hf₃
    have hinj_I : ∀ A ∈ invIdealNeg g, ∀ B ∈ invIdealNeg g, ρ A = ρ B → A = B := by
      intro A hA B hB hAB
      have hdiff : A - B ∈ invIdealNeg g := by
        rw [sub_eq_add_neg]
        exact hI_lie.2.2.1 _ hA _ (by simpa using hI_lie.2.2.2.1 (-1) _ hB)
      have hn : ‖A - B‖ = 0 := by rw [← hρ_iso _ hdiff, map_sub, hAB, sub_self, ContinuousLinearMap.opNorm_zero]
      exact sub_eq_zero.1 (norm_eq_zero.1 hn)
    refine ⟨e₁, e₂, e₃, he₁, he₂, he₃, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.1 hli_f c
      have h := congrArg ρ hc
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, map_add, map_smul, map_zero, hf₁_eq, hf₂_eq, hf₃_eq] at h ⊢
      exact h
    · exact hinj_I _ (hI_lie.2.2.2.2 _ he₁ _ he₂) _ he₃
        (by rw [hρ_br e₁ he₁.1 e₂ he₂.1, hf₁_eq, hf₂_eq, hf₃_eq, hbr12])
    · exact hinj_I _ (hI_lie.2.2.2.2 _ he₂ _ he₃) _ he₁
        (by rw [hρ_br e₂ he₂.1 e₃ he₃.1, hf₂_eq, hf₃_eq, hf₁_eq, hbr23])
    · exact hinj_I _ (hI_lie.2.2.2.2 _ he₃ _ he₁) _ he₂
        (by rw [hρ_br e₃ he₃.1 e₁ he₁.1, hf₃_eq, hf₁_eq, hf₂_eq, hbr31])

set_option maxHeartbeats 600000 in
/-- **Theorem A4.1(4):** `ρ_+(Z_+)` is norm-closed in `L(Y_+)` (by 4 shifted ultraproduct
sequences contradicting `dim I_-(g^𝒰) ≤ 3`). -/
theorem involution_restrict_closed_range_pos [CompleteSpace Y]
    (hdim : 1 < Module.rank ℝ Y) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive Y Λ) (hNonEuc : ¬ IsIsometricToHilbert ℝ Y)
    (g : Y ≃ₗᵢ[ℝ] Y) (hg2 : ∀ y, g (g y) = y)
    (hg_ne_id : g ≠ 1) (hg_ne_neg : (g : Y →L[ℝ] Y) ≠ -1)
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hSinclair : SinclairSpectralRadius.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hL6 : BoundedBelowDimStatement.{u}) :
    IsClosed (invRestrictPos g hg2 '' invEvenZ g) := by
  have : UniformConvexSpace Y := uniformConvexSpace_of_lt hΛ hLT hUC
  have hE_lie := isNormClosedLieSubalgebra_invEvenZ g hLumer
  let Zp := lieSubmodule (invEvenZ g) hE_lie
  let : NormedAddCommGroup Zp := Submodule.normedAddCommGroup Zp
  let : NormedSpace ℝ Zp := Submodule.normedSpace Zp
  have : NormSMulClass ℝ Zp := NormedSpace.toNormSMulClass
  let : NormedAddCommGroup (invPosSubspace g →L[ℝ] invPosSubspace g) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (invPosSubspace g →L[ℝ] invPosSubspace g) :=
    ContinuousLinearMap.toNormedSpace
  have : NormSMulClass ℝ (invPosSubspace g →L[ℝ] invPosSubspace g) :=
    NormedSpace.toNormSMulClass
  have : CompleteSpace Zp := hE_lie.1.completeSpace_coe
  let ρp : Zp →L[ℝ] (invPosSubspace g →L[ℝ] invPosSubspace g) :=
    LinearMap.mkContinuous
      { toFun := fun S => invRestrictPos g hg2 S.1
        map_add' := fun A B => by ext y; simp [invRestrictPos]
        map_smul' := fun c A => by ext y; simp [invRestrictPos] }
      1 fun S => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
        change ‖invProjPos g (S.1 y.1)‖ ≤ 1 * ‖S.1‖ * ‖y.1‖
        rw [one_mul]
        calc ‖invProjPos g (S.1 y.1)‖ ≤ ‖invProjPos g‖ * ‖S.1 y.1‖ := (invProjPos g).le_opNorm _
          _ ≤ 1 * (‖S.1‖ * ‖y.1‖) := mul_le_mul (norm_invProjPos_le g) (S.1.le_opNorm _) (norm_nonneg _) zero_le_one
          _ = ‖S.1‖ * ‖y.1‖ := one_mul _
  -- Note `range ρp = invRestrictPos g hg2 '' invEvenZ g`, and `ker ρp` is isomorphic to `invIdealNeg g` (finite-dim!).
  have hrange_eq : ((LinearMap.range ρp.toLinearMap :
      Submodule ℝ (invPosSubspace g →L[ℝ] invPosSubspace g)) :
      Set (invPosSubspace g →L[ℝ] invPosSubspace g)) = invRestrictPos g hg2 '' invEvenZ g := by
    ext T; constructor
    · rintro ⟨S, rfl⟩; exact ⟨S.1, S.2, rfl⟩
    · rintro ⟨S, hS, rfl⟩; exact ⟨⟨S, hS⟩, rfl⟩
  rw [← hrange_eq]
  by_contra hnot_closed
  -- Obtain finite-dimensionality of `ker ρp` from A4.1(3).
  have hA413 := involution_ideal_dim_neg hdim hΛ hLT hNonEuc g hg2 hg_ne_id hg_ne_neg
    hUC hLTAnalytic hLumer hSinclair hBCH hAuerbach hSpecProj hL6
  have hker_fin : Module.Finite ℝ (LinearMap.ker ρp.toLinearMap) := by
    have := hA413.1
    let eK : LinearMap.ker ρp.toLinearMap ≃ₗ[ℝ]
        lieSubmodule (invIdealNeg g) (isNormClosedLieSubalgebra_invIdealNeg g hLumer) :=
      { toFun := fun S => ⟨S.1.1, ⟨S.1.2, fun y hy => by
          have h0 := congrArg (fun T : invPosSubspace g →L[ℝ] invPosSubspace g => (T ⟨y, hy⟩ : Y)) S.2
          simpa [ρp, invRestrictPos_apply_of_comm hg2 S.1.2.2] using h0⟩⟩
        invFun := fun S => ⟨⟨S.1, S.2.1⟩, by
          ext y; change (invRestrictPos g hg2 S.1 y : Y) = 0
          rw [invRestrictPos_apply_of_comm hg2 S.2.1.2 y]; exact S.2.2 y.1 y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.equiv eK.symm
  -- Key helper: for any finite-dimensional subspace `F ≤ Zp` and `ε > 0`, there is `w ∈ Zp` with
  -- `‖w‖ = 1`, `‖ρp w‖ < ε`, and `∀ u ∈ F, (3 / 7 : ℝ) ≤ ‖w - u‖`.
  have hstep : ∀ (F : Submodule ℝ Zp), Module.Finite ℝ F → ∀ ε > (0 : ℝ),
      ∃ w : Zp, ‖w‖ = 1 ∧ ‖ρp w‖ < ε ∧ ∀ u ∈ F, (3 / 7 : ℝ) ≤ ‖w - u‖ := by
    intro F hF ε hε
    have : Module.Finite ℝ F := hF
    let : NormedAddCommGroup F := Submodule.normedAddCommGroup F
    let : NormedSpace ℝ F := Submodule.normedSpace F
    have : ProperSpace F := FiniteDimensional.proper_real F
    -- Cover compact `S_F` by finitely many balls of radius `1/4`; let `M = ⋂ ker φ_i`.
    have hcomp : IsCompact (Metric.sphere (0 : F) 1) := isCompact_sphere (0 : F) 1
    obtain ⟨t, ht_sub, ht_cov⟩ := hcomp.elim_nhds_subcover (fun u => Metric.ball u (1 / 4))
      (fun u _ => Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
    have hex_phi : ∀ u : F, ∃ φ : StrongDual ℝ Zp, ‖φ‖ ≤ 1 ∧ (‖u‖ = 1 → φ u.1 = 1) := by
      intro u
      by_cases hu : ‖u‖ = 1
      · obtain ⟨φ, hφ1, hφu⟩ := exists_dual_vector ℝ u.1 (by
          change ‖u.1‖ ≠ 0; change ‖u.1‖ = 1 at hu; rw [hu]; norm_num)
        refine ⟨φ, hφ1.le, fun _ => ?_⟩
        rw [hφu]; change ‖u.1‖ = 1 at hu; simpa using hu
      · exact ⟨0, by rw [ContinuousLinearMap.opNorm_zero]; exact zero_le_one, fun h => absurd h hu⟩
    choose φ hφ1 hφu using hex_phi
    let M : Submodule ℝ Zp := ⨅ u ∈ t, LinearMap.ker (φ u).toLinearMap
    have hM_closed : IsClosed (M : Set Zp) := by
      have : (M : Set Zp) = ⋂ u ∈ t, ((φ u) ⁻¹' {0}) := by ext z; simp [M]
      rw [this]
      exact isClosed_biInter fun u _ => isClosed_singleton.preimage (φ u).continuous
    -- `ρp` cannot be bounded below on `M`: otherwise `ρp(M)` is closed and `ρp(Zp) = ρp(M) + finite-dim` is closed!
    have hnot_bb : ¬ ∃ c : ℝ, 0 < c ∧ ∀ w ∈ M, c * ‖w‖ ≤ ‖ρp w‖ := by
      rintro ⟨c, hc, hbb⟩
      have hρM_closed : IsClosed (((M.map ρp.toLinearMap :
          Submodule ℝ (invPosSubspace g →L[ℝ] invPosSubspace g)) :
          Set (invPosSubspace g →L[ℝ] invPosSubspace g))) := by
        rw [← closure_subset_iff_isClosed]
        intro L hL
        replace hL := Metric.mem_closure_iff.1 hL
        have hex : ∀ n : ℕ, ∃ w ∈ M, ‖L - ρp w‖ < 1 / ((n : ℝ) + 1) := fun n => by
          obtain ⟨_, ⟨w, hwM, rfl⟩, hdist⟩ := hL (1 / ((n : ℝ) + 1)) (by positivity)
          exact ⟨w, hwM, by rwa [dist_eq_norm] at hdist⟩
        choose wn hwn hwn_dist using hex
        have hcs : CauchySeq wn := by
          rw [Metric.cauchySeq_iff]
          intro δ hδ
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / (c * δ))
          refine ⟨N, fun m hm n hn => ?_⟩
          have h1 := hbb (wn m - wn n) (M.sub_mem (hwn m) (hwn n))
          rw [map_sub] at h1
          have htri : ‖ρp (wn m) - ρp (wn n)‖ ≤ ‖L - ρp (wn m)‖ + ‖L - ρp (wn n)‖ := by
            calc ‖ρp (wn m) - ρp (wn n)‖ = ‖(L - ρp (wn n)) - (L - ρp (wn m))‖ := by congr 1; abel
              _ ≤ ‖L - ρp (wn n)‖ + ‖L - ρp (wn m)‖ := norm_sub_le _ _
              _ = ‖L - ρp (wn m)‖ + ‖L - ρp (wn n)‖ := add_comm _ _
          have hm1 : 1 / ((m : ℝ) + 1) < c * δ / 2 := by
            rw [div_lt_iff₀ (by positivity)]
            have hNm : (N : ℝ) ≤ m := Nat.cast_le.2 hm
            have hlt := (div_lt_iff₀ (mul_pos hc hδ)).1 (lt_of_lt_of_le hN (by linarith : (N : ℝ) ≤ (m : ℝ) + 1))
            linarith
          have hn1 : 1 / ((n : ℝ) + 1) < c * δ / 2 := by
            rw [div_lt_iff₀ (by positivity)]
            have hNn : (N : ℝ) ≤ n := Nat.cast_le.2 hn
            have hlt := (div_lt_iff₀ (mul_pos hc hδ)).1 (lt_of_lt_of_le hN (by linarith : (N : ℝ) ≤ (n : ℝ) + 1))
            linarith
          rw [dist_eq_norm]; nlinarith [hwn_dist m, hwn_dist n]
        obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hcs
        have hwM : w ∈ M := hM_closed.mem_of_tendsto hw_lim (Eventually.of_forall hwn)
        have hρw : ρp w = L := by
          have h1 : Tendsto (fun n => ρp (wn n)) atTop (𝓝 (ρp w)) :=
            (ρp.continuous.tendsto w).comp hw_lim
          have h2 : Tendsto (fun n => ρp (wn n)) atTop (𝓝 L) := by
            rw [Metric.tendsto_atTop]
            intro δ hδ
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
            refine ⟨N, fun n hn => ?_⟩
            rw [dist_comm, dist_eq_norm]
            have hn1 : 1 / ((n : ℝ) + 1) < δ := by
              rw [div_lt_iff₀ (by positivity)]
              have hNn : (N : ℝ) ≤ n := Nat.cast_le.2 hn
              have hlt := (div_lt_iff₀ hδ).1 (lt_of_lt_of_le hN (by linarith : (N : ℝ) ≤ (n : ℝ) + 1))
              linarith
            exact (hwn_dist n).trans hn1
          exact tendsto_nhds_unique h1 h2
        exact ⟨w, hwM, hρw⟩
      -- `M` has finite codimension (kernel of `Zp → (t → ℝ)`), so `range ρp = ρp(M) ⊔ finite-dim` is closed!
      let Ψ : Zp →ₗ[ℝ] (t → ℝ) :=
        { toFun := fun z u => φ u.1 z
          map_add' := fun a b => funext fun u => map_add (φ u.1) a b
          map_smul' := fun r a => funext fun u => map_smul (φ u.1) r a }
      have hkerΨ : LinearMap.ker Ψ = M := by
        ext z
        constructor
        · intro hz
          rw [Submodule.mem_iInf]
          intro u
          rw [Submodule.mem_iInf]
          intro hu
          exact congrFun hz ⟨u, hu⟩
        · intro hz
          funext u
          have hm := (Submodule.mem_iInf _).1 hz u.1
          exact (Submodule.mem_iInf _).1 hm u.2
      have hcodim : Module.Finite ℝ (Zp ⧸ M) := by
        rw [← hkerΨ]
        exact Module.Finite.equiv Ψ.quotKerEquivRange.symm
      have := hcodim
      obtain ⟨N, hN_compl⟩ := Submodule.exists_isCompl M
      have hN_fin : Module.Finite ℝ N :=
        Module.Finite.equiv (Submodule.quotientEquivOfIsCompl M N hN_compl)
      have := hN_fin
      have hrange_sup : LinearMap.range ρp.toLinearMap =
          M.map ρp.toLinearMap ⊔ N.map ρp.toLinearMap := by
        rw [← Submodule.map_sup, hN_compl.sup_eq_top, Submodule.map_top]
      have hN_map_fin : Module.Finite ℝ (N.map ρp.toLinearMap) :=
        Module.Finite.map N ρp.toLinearMap
      -- Sum of a closed subspace and a finite-dimensional subspace is closed!
      have hclosed_sum : IsClosed (((M.map ρp.toLinearMap ⊔ N.map ρp.toLinearMap :
          Submodule ℝ (invPosSubspace g →L[ℝ] invPosSubspace g)) :
          Set (invPosSubspace g →L[ℝ] invPosSubspace g))) := by
        have hstep_add : ∀ (A B : Submodule ℝ (invPosSubspace g →L[ℝ] invPosSubspace g)),
            IsClosed (A : Set (invPosSubspace g →L[ℝ] invPosSubspace g)) →
            Module.Finite ℝ B →
            IsClosed (((A ⊔ B : Submodule ℝ (invPosSubspace g →L[ℝ] invPosSubspace g)) :
              Set (invPosSubspace g →L[ℝ] invPosSubspace g))) := by
          intro A B hAc hBf
          have : IsClosed (A : Set (invPosSubspace g →L[ℝ] invPosSubspace g)) := hAc
          have := hBf
          let : NormedAddCommGroup ((invPosSubspace g →L[ℝ] invPosSubspace g) ⧸ A) :=
            Submodule.Quotient.normedAddCommGroup A
          let : NormedSpace ℝ ((invPosSubspace g →L[ℝ] invPosSubspace g) ⧸ A) :=
            Submodule.Quotient.normedSpace A ℝ
          have : Module.Finite ℝ (B.map A.mkQ) := Module.Finite.map B A.mkQ
          have hBq_closed : IsClosed ((B.map A.mkQ :
              Submodule ℝ ((invPosSubspace g →L[ℝ] invPosSubspace g) ⧸ A)) :
              Set ((invPosSubspace g →L[ℝ] invPosSubspace g) ⧸ A)) :=
            Submodule.closed_of_finiteDimensional _
          have hpre : ((A ⊔ B : Submodule ℝ (invPosSubspace g →L[ℝ] invPosSubspace g)) :
              Set (invPosSubspace g →L[ℝ] invPosSubspace g)) =
              A.mkQ ⁻¹' ((B.map A.mkQ :
                Submodule ℝ ((invPosSubspace g →L[ℝ] invPosSubspace g) ⧸ A)) :
                Set ((invPosSubspace g →L[ℝ] invPosSubspace g) ⧸ A)) := by
            ext x
            change x ∈ A ⊔ B ↔ A.mkQ x ∈ B.map A.mkQ
            rw [Submodule.mem_sup, Submodule.mem_map]
            constructor
            · rintro ⟨a, ha, b, hb, rfl⟩
              exact ⟨b, hb, by simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).2 ha, zero_add]⟩
            · rintro ⟨b, hb, hbx⟩
              have hsub : x - b ∈ A := by
                rw [← Submodule.Quotient.mk_eq_zero A, ← Submodule.mkQ_apply, map_sub, hbx, sub_self]
              exact ⟨x - b, hsub, b, hb, by abel⟩
          rw [hpre]
          exact hBq_closed.preimage
            (LinearMap.mkContinuous A.mkQ 1 fun x => by
              rw [one_mul]; exact Submodule.Quotient.norm_mk_le A x).continuous
        exact hstep_add _ _ hρM_closed hN_map_fin
      rw [hrange_sup] at hnot_closed
      exact hnot_closed hclosed_sum
    push Not at hnot_bb
    obtain ⟨w0, hw0M, hw0_lt⟩ := hnot_bb ε hε
    have hw0_ne : w0 ≠ 0 := by
      rintro rfl
      simp only [map_zero, norm_zero, mul_zero, lt_self_iff_false] at hw0_lt
    have hw0_pos : 0 < ‖w0‖ := norm_pos_iff.2 hw0_ne
    set w : Zp := ‖w0‖⁻¹ • w0
    have hw1 : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw0_pos, inv_mul_cancel₀ hw0_pos.ne']
    have hwM : w ∈ M := M.smul_mem _ hw0M
    have hρw : ‖ρp w‖ < ε := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw0_pos]
      exact (inv_mul_lt_iff₀ hw0_pos).2 (by linarith)
    refine ⟨w, hw1, hρw, fun u hu => ?_⟩
    by_cases hu0 : u = 0
    · subst hu0; rw [sub_zero, hw1]; norm_num
    have hupos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    set uhat : F := ⟨‖u‖⁻¹ • u, F.smul_mem _ hu⟩
    have huhat1 : uhat ∈ Metric.sphere (0 : F) 1 := by
      refine mem_sphere_zero_iff_norm.2 ?_
      change ‖‖u‖⁻¹ • u‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hupos, inv_mul_cancel₀ hupos.ne']
    have hcov := ht_cov huhat1
    simp only [Set.mem_iUnion, exists_prop] at hcov
    obtain ⟨v, hvt, hvball⟩ := hcov
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 (ht_sub v hvt)
    have hφw : φ v w = 0 := by
      have hm := (Submodule.mem_iInf _).1 hwM v
      exact (Submodule.mem_iInf _).1 hm hvt
    have hφu_bound : (3 / 4 : ℝ) * ‖u‖ ≤ |φ v u| := by
      have hdist : ‖uhat.1 - v.1‖ < 1 / 4 := by
        simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hvball
      have h1 : |φ v uhat.1 - 1| < 1 / 4 := by
        have hsub : φ v uhat.1 - 1 = φ v (uhat.1 - v.1) := by rw [map_sub, hφu v hv1]
        rw [hsub]
        calc |φ v (uhat.1 - v.1)| ≤ ‖φ v‖ * ‖uhat.1 - v.1‖ := (φ v).le_opNorm _
          _ ≤ 1 * ‖uhat.1 - v.1‖ := mul_le_mul_of_nonneg_right (hφ1 v) (norm_nonneg _)
          _ = ‖uhat.1 - v.1‖ := one_mul _
          _ < 1 / 4 := hdist
      have h2 : (3 / 4 : ℝ) ≤ |φ v uhat.1| := by
        have := (abs_le.1 h1.le).1; linarith [le_abs_self (φ v uhat.1)]
      have hu_eq : u = ‖u‖ • uhat.1 := by
        change u = ‖u‖ • (‖u‖⁻¹ • u); rw [smul_smul, mul_inv_cancel₀ hupos.ne', one_smul]
      conv_rhs => rw [hu_eq, map_smul, smul_eq_mul, abs_mul, abs_of_pos hupos]
      nlinarith
    have hlow1 : (3 / 4 : ℝ) * ‖u‖ ≤ ‖w - u‖ := by
      calc (3 / 4 : ℝ) * ‖u‖ ≤ |φ v u| := hφu_bound
        _ = |φ v (w - u)| := by rw [map_sub, hφw, zero_sub, abs_neg]
        _ ≤ ‖φ v‖ * ‖w - u‖ := (φ v).le_opNorm _
        _ ≤ 1 * ‖w - u‖ := mul_le_mul_of_nonneg_right (hφ1 v) (norm_nonneg _)
        _ = ‖w - u‖ := one_mul _
    have hlow2 : 1 - ‖u‖ ≤ ‖w - u‖ := by
      have := norm_sub_norm_le w u; rw [hw1] at this; linarith
    linarith
  -- Recursively choose `S : ℕ → Zp` with `‖S k‖ = 1`, `‖ρp (S k)‖ < 1/(k+1)`, and
  -- `∀ u ∈ ker ρp ⊔ span{S_0, ..., S_{k-1}}, 3/7 ≤ ‖S k - u‖`.
  let build : (n : ℕ) → {f : Fin n → Zp //
      (∀ i, ‖f i‖ = 1) ∧ (∀ i, ‖ρp (f i)‖ < 1 / ((i.1 : ℝ) + 1)) ∧
      (∀ i : Fin n, ∀ u ∈ LinearMap.ker ρp.toLinearMap ⊔
          Submodule.span ℝ {x : Zp | ∃ j : Fin n, j.1 < i.1 ∧ f j = x},
        (3 / 7 : ℝ) ≤ ‖f i - u‖)} :=
    Nat.rec
      ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      fun n prev =>
        let F : Submodule ℝ Zp :=
          LinearMap.ker ρp.toLinearMap ⊔ Submodule.span ℝ (Set.range prev.1)
        have hF : Module.Finite ℝ F := by
          have := hker_fin
          have : Module.Finite ℝ (Submodule.span ℝ (Set.range prev.1)) :=
            Module.Finite.span_of_finite ℝ (Set.finite_range prev.1)
          exact Submodule.finite_sup (LinearMap.ker ρp.toLinearMap) _
        let hex := hstep F hF (1 / ((n : ℝ) + 1)) (by positivity)
        let w : Zp := Classical.choose hex
        have hw : ‖w‖ = 1 ∧ ‖ρp w‖ < 1 / ((n : ℝ) + 1) ∧ ∀ u ∈ F, (3 / 7 : ℝ) ≤ ‖w - u‖ :=
          Classical.choose_spec hex
        ⟨Fin.snoc (α := fun _ => Zp) prev.1 w,
          fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa [Fin.snoc_last] using hw.1
            · simpa [Fin.snoc_castSucc] using prev.2.1 j,
          fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa [Fin.snoc_last] using hw.2.1
            · simpa [Fin.snoc_castSucc] using prev.2.2.1 j,
          fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · intro u hu
              simp only [Fin.snoc_last]
              apply hw.2.2 u
              have hle : LinearMap.ker ρp.toLinearMap ⊔
                  Submodule.span ℝ {x : Zp | ∃ k : Fin (n + 1), k.1 < (Fin.last n).1 ∧
                    Fin.snoc (α := fun _ => Zp) prev.1 w k = x} ≤ F := by
                refine sup_le_sup_left ?_ _
                rw [Submodule.span_le]
                rintro x ⟨k, hk, rfl⟩
                have hkn : k.1 < n := hk
                have hsnoc : Fin.snoc (α := fun _ => Zp) prev.1 w k = prev.1 ⟨k.1, hkn⟩ := by
                  have h1 := congrArg (Fin.snoc (α := fun _ => Zp) prev.1 w)
                    (show k = (⟨k.1, hkn⟩ : Fin n).castSucc from Fin.ext rfl)
                  exact h1.trans (Fin.snoc_castSucc (α := fun _ => Zp) (x := w) (p := prev.1) (i := ⟨k.1, hkn⟩))
                exact Submodule.subset_span ⟨⟨k.1, hkn⟩, hsnoc.symm⟩
              exact hle hu
            · intro u hu
              simp only [Fin.snoc_castSucc]
              apply prev.2.2.2 j u
              have hle : LinearMap.ker ρp.toLinearMap ⊔
                  Submodule.span ℝ {x : Zp | ∃ k : Fin (n + 1), k.1 < j.castSucc.1 ∧
                    Fin.snoc (α := fun _ => Zp) prev.1 w k = x} ≤
                  LinearMap.ker ρp.toLinearMap ⊔
                  Submodule.span ℝ {x : Zp | ∃ k : Fin n, k.1 < j.1 ∧ prev.1 k = x} := by
                refine sup_le_sup_left ?_ _
                rw [Submodule.span_le]
                rintro x ⟨k, hk, rfl⟩
                have hkn : k.1 < n := lt_trans hk j.2
                have hsnoc : Fin.snoc (α := fun _ => Zp) prev.1 w k = prev.1 ⟨k.1, hkn⟩ := by
                  have h1 := congrArg (Fin.snoc (α := fun _ => Zp) prev.1 w)
                    (show k = (⟨k.1, hkn⟩ : Fin n).castSucc from Fin.ext rfl)
                  exact h1.trans (Fin.snoc_castSucc (α := fun _ => Zp) (x := w) (p := prev.1) (i := ⟨k.1, hkn⟩))
                rw [hsnoc]
                exact Submodule.subset_span ⟨⟨k.1, hkn⟩, hk, rfl⟩
              exact hle hu⟩
  -- Since `build (n + 1)` extends `build n` via `Fin.snoc`, `seq k := (build (k + 1)).1 (Fin.last k)` satisfies the exact property!
  let seq : ℕ → Zp := fun k => (build (k + 1)).1 (Fin.last k)
  have hbuild_eq : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      (build n).1 (Fin.castLE hmn i) = (build m).1 i := by
    intro m n hmn
    induction n with
    | zero => intro i; have : m = 0 := Nat.eq_zero_of_le_zero hmn; subst this; exact i.elim0
    | succ n ih =>
      intro i
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hmn' : m ≤ n := Nat.le_of_lt_succ hlt
        have hcast : Fin.castLE hmn i = (Fin.castLE hmn' i).castSucc := Fin.ext rfl
        rw [hcast]
        change Fin.snoc (α := fun _ => Zp) (build n).1 _ (Fin.castLE hmn' i).castSucc = _
        rw [Fin.snoc_castSucc]
        exact ih hmn' i
  have hseq1 : ∀ k, ‖(seq k).1‖ = 1 := fun k => (build (k + 1)).2.1 (Fin.last k)
  have hseq_pos : ∀ k, ‖invRestrictPos g hg2 (seq k).1‖ < 1 / ((k : ℝ) + 1) := fun k =>
    (build (k + 1)).2.2.1 (Fin.last k)
  have hseq_sep : ∀ (k : ℕ) (u : Zp), u ∈ Submodule.span ℝ {x : Zp | ∃ j < k, seq j = x} →
      (3 / 7 : ℝ) ≤ ‖(seq k).1 - u.1‖ := by
    intro k u hu
    have hsub : u ∈ LinearMap.ker ρp.toLinearMap ⊔
        Submodule.span ℝ {x : Zp | ∃ j : Fin (k + 1), j.1 < (Fin.last k).1 ∧ (build (k + 1)).1 j = x} := by
      refine Submodule.mem_sup_right ?_
      refine Submodule.span_mono ?_ hu
      rintro x ⟨j, hjk, rfl⟩
      refine ⟨⟨j, Nat.lt_succ_of_lt hjk⟩, hjk, ?_⟩
      exact hbuild_eq (Nat.le_trans (Nat.succ_le_of_lt hjk) (Nat.le_succ k)) (Fin.last j)
    exact (build (k + 1)).2.2.2 (Fin.last k) u hsub
  -- In the ultrapower `Y^𝒰`, the 4 shifted operators `T_r = ultraCLM (fun n => seq (n + r))` (`r : Fin 4`)
  -- are 4 linearly independent elements of `invIdealNeg gU`, contradicting A4.1(3) on `Y^𝒰`!
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let YU := BanachUltrapower Y 𝒰
  have hLTU : IsLipschitzTransitive YU Λ :=
    BanachUltrapower.isLipschitzTransitive_ultrapower (by linarith) hLT
  have hNonEucU : ¬ IsIsometricToHilbert ℝ YU := fun h =>
    hNonEuc (BanachUltrapower.isIsometricToHilbert_of_ultrapower h)
  have hdimU : 1 < Module.rank ℝ YU :=
    lt_of_lt_of_le hdim (LinearMap.rank_le_of_injective _ (BanachUltrapower.diagEmbed Y 𝒰).injective)
  let gU : YU ≃ₗᵢ[ℝ] YU := BanachUltrapower.ultraIsoOver (𝕜 := ℝ) (𝒰 := 𝒰) (fun _ => g)
  have hgU2 : ∀ y : YU, gU (gU y) = y := fun y => by
    induction y using BanachUltrapower.ind with
    | h s => exact congrArg BanachUltrapower.mk (BoundedSeq.ext (funext fun n => hg2 (s.seq n)))
  have hgU_ne_id : gU ≠ 1 := by
    intro h
    apply hg_ne_id; ext y
    have h1 := congrArg (fun T : YU ≃ₗᵢ[ℝ] YU => T (BanachUltrapower.diagEmbed Y 𝒰 y)) h
    exact (BanachUltrapower.diagEmbed Y 𝒰).injective h1
  have hgU_ne_neg : (gU : YU →L[ℝ] YU) ≠ -1 := by
    intro h
    apply hg_ne_neg; ext y
    have h0 := congrArg (fun T : YU →L[ℝ] YU => T (BanachUltrapower.diagEmbed Y 𝒰 y)) h
    have h1 : BanachUltrapower.diagEmbed Y 𝒰 (g y) = BanachUltrapower.diagEmbed Y 𝒰 (-y) := by
      have h2 : BanachUltrapower.diagEmbed Y 𝒰 (g y) = gU (BanachUltrapower.diagEmbed Y 𝒰 y) := rfl
      rw [h2, map_neg]
      simpa using h0
    exact (BanachUltrapower.diagEmbed Y 𝒰).injective h1
  have hU413 := involution_ideal_dim_neg hdimU hΛ hLTU hNonEucU gU hgU2 hgU_ne_id hgU_ne_neg
    hUC hLTAnalytic hLumer hSinclair hBCH hAuerbach hSpecProj hL6
  let T : Fin 4 → YU →L[ℝ] YU := fun r =>
    BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => (seq (n + r.1)).1)
      ⟨1, zero_le_one, fun n => (hseq1 (n + r.1)).le⟩
  have hT_mem : ∀ r : Fin 4, T r ∈ invIdealNeg gU := by
    intro r
    refine ⟨⟨BanachUltrapower.isExpSkewHermitian_ultraCLM _ _ fun n => (seq (n + r.1)).2.1, ?_⟩, ?_⟩
    · ext a; induction a using BanachUltrapower.ind with
      | h xb =>
        exact congrArg BanachUltrapower.mk (BoundedSeq.ext (funext fun n =>
          congrArg (fun M : Y →L[ℝ] Y => M (xb.seq n)) (seq (n + r.1)).2.2))
    · intro a ha
      obtain ⟨xb, rfl⟩ : ∃ xb : BoundedSeq Y, BanachUltrapower.mk xb = a := Quotient.exists_rep a
      obtain ⟨Cx, hCx, hx_bdd⟩ := xb.bdd
      let gxb : BoundedSeq Y :=
        ⟨fun n => g (xb.seq n), ⟨Cx, hCx, fun n => by rw [g.norm_map]; exact hx_bdd n⟩⟩
      have hg_fix : (BanachUltrapower.mk gxb : YU) = BanachUltrapower.mk xb :=
        (mem_invPosSubspace_iff gU _).1 ha
      have hlim_g : Tendsto (fun n => ‖g (xb.seq n) - xb.seq n‖) (𝒰 : Filter ℕ) (𝓝 0) :=
        (BanachUltrapower.mk_eq_iff (𝒰 := 𝒰) gxb xb).1 hg_fix
      rw [BanachUltrapower.ultraCLM_mk, ← BanachUltrapower.mk_zero, BanachUltrapower.mk_eq_iff]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
        (show Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * Cx + (1 / 2 : ℝ) * ‖g (xb.seq n) - xb.seq n‖)
            (𝒰 : Filter ℕ) (𝓝 0) by
          simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).mul_const Cx).add
            (hlim_g.const_mul (1 / 2 : ℝ)))
      -- Split `xb.seq n = P_+ (xb.seq n) + (1/2) (xb.seq n - g (xb.seq n))`.
      set yp : invPosSubspace g := ⟨invProjPos g (xb.seq n), by
        change g ((1 / 2 : ℝ) • (xb.seq n + g (xb.seq n))) - (1 / 2 : ℝ) • (xb.seq n + g (xb.seq n)) = 0
        rw [map_smul, map_add, hg2, add_comm, sub_self]⟩
      have hsplit : xb.seq n = yp.1 - (1 / 2 : ℝ) • (g (xb.seq n) - xb.seq n) := by
        change xb.seq n = (1 / 2 : ℝ) • (xb.seq n + g (xb.seq n)) - (1 / 2 : ℝ) • (g (xb.seq n) - xb.seq n)
        rw [← smul_sub]; have : (xb.seq n + g (xb.seq n)) - (g (xb.seq n) - xb.seq n) = (2 : ℝ) • xb.seq n := by
          rw [two_smul]; abel
        rw [this, smul_smul]; norm_num
      have hyp_norm : ‖yp.1‖ ≤ Cx :=
        ((invProjPos g).le_opNorm (xb.seq n)).trans
          ((mul_le_mul (norm_invProjPos_le g) (hx_bdd n) (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
      have h1 : ‖(seq (n + r.1)).1 yp.1‖ ≤ (1 / ((n : ℝ) + 1)) * Cx := by
        rw [← invRestrictPos_apply_of_comm hg2 (seq (n + r.1)).2.2 yp]
        have hle := (hseq_pos (n + r.1)).le
        have hmono : (1 : ℝ) / (((n + r.1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r.1])
        calc ‖(invRestrictPos g hg2 (seq (n + r.1)).1 yp : Y)‖
            ≤ ‖invRestrictPos g hg2 (seq (n + r.1)).1‖ * ‖yp.1‖ := (invRestrictPos g hg2 _).le_opNorm yp
          _ ≤ (1 / ((n : ℝ) + 1)) * Cx := mul_le_mul (hle.trans hmono) hyp_norm (norm_nonneg _) (by positivity)
      have h2 : ‖(seq (n + r.1)).1 ((1 / 2 : ℝ) • (g (xb.seq n) - xb.seq n))‖ ≤
          (1 / 2 : ℝ) * ‖g (xb.seq n) - xb.seq n‖ := by
        calc _ ≤ ‖(seq (n + r.1)).1‖ * ‖(1 / 2 : ℝ) • (g (xb.seq n) - xb.seq n)‖ := (seq _).1.le_opNorm _
          _ = 1 * ((1 / 2 : ℝ) * ‖g (xb.seq n) - xb.seq n‖) := by
              rw [hseq1, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          _ = (1 / 2 : ℝ) * ‖g (xb.seq n) - xb.seq n‖ := one_mul _
      change ‖(seq (n + r.1)).1 (xb.seq n) - 0‖ ≤ _
      rw [sub_zero]
      conv_lhs => rw [hsplit, map_sub]
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  -- Show `T 0, T 1, T 2, T 3` are linearly independent!
  have hT_li : LinearIndependent ℝ T := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hex : ∃ r : Fin 4, c r ≠ 0 := by
      by_contra h; push Not at h; exact hne h
    -- Pick the largest index `r₀ : Fin 4` with `c r₀ ≠ 0`.
    let S_idx : Finset (Fin 4) := Finset.univ.filter (fun r => c r ≠ 0)
    have hSne : S_idx.Nonempty := by obtain ⟨r, hr⟩ := hex; exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩⟩
    let r₀ := S_idx.max' hSne
    have hr₀_ne : c r₀ ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem S_idx hSne)).2
    have hr₀_max : ∀ r : Fin 4, r₀ < r → c r = 0 := by
      intro r hr
      by_contra hcr
      have hle := Finset.le_max' S_idx r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcr⟩)
      exact not_lt.2 hle hr
    -- Express `∑ c r • T r = ultraCLM (fun n => ∑ c r • (seq (n + r)).1)`.
    have hsum_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖∑ r : Fin 4, c r • (seq (n + r.1)).1‖ ≤ C := by
      refine ⟨∑ r : Fin 4, |c r|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun n => ?_⟩
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, hseq1, mul_one]
    have hsum_eq : ∑ r : Fin 4, c r • T r =
        BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => ∑ r : Fin 4, c r • (seq (n + r.1)).1) hsum_bdd := by
      ext a; induction a using BanachUltrapower.ind with
      | h xb =>
        have hL : (∑ r : Fin 4, c r • T r) (BanachUltrapower.mk xb) =
            ∑ r : Fin 4, c r • T r (BanachUltrapower.mk xb) := by
          simp
        rw [hL, Fin.sum_univ_four]
        dsimp only [T, YU]
        have hr : ∀ r : Fin 4,
            c r • BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => (seq (n + r.1)).1)
              ⟨1, zero_le_one, fun n => (hseq1 (n + r.1)).le⟩ (BanachUltrapower.mk xb) =
            BanachUltrapower.mk ⟨fun n => c r • (seq (n + r.1)).1 (xb.seq n), by
              obtain ⟨Cx, hCx, hx⟩ := xb.bdd
              exact ⟨|c r| * Cx, mul_nonneg (abs_nonneg _) hCx, fun n => by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left
                  (((seq (n + r.1)).1.le_opNorm _).trans (by rw [hseq1, one_mul]; exact hx n))
                  (abs_nonneg _)⟩⟩ := fun _ => rfl
        rw [hr 0, hr 1, hr 2, hr 3, ← BanachUltrapower.mk_add, ← BanachUltrapower.mk_add,
          ← BanachUltrapower.mk_add, BanachUltrapower.ultraCLM_mk]
        exact congrArg BanachUltrapower.mk (BoundedSeq.ext (funext fun n => by
          change c 0 • (seq (n + 0)).1 (xb.seq n) + c 1 • (seq (n + 1)).1 (xb.seq n) +
            c 2 • (seq (n + 2)).1 (xb.seq n) + c 3 • (seq (n + 3)).1 (xb.seq n) =
            (∑ r : Fin 4, c r • (seq (n + r.1)).1) (xb.seq n)
          simp only [Fin.sum_univ_four, add_apply,
            smul_apply]
          rfl))
    have hnorm0 : ‖∑ r : Fin 4, c r • T r‖ = 0 := by rw [hc, norm_zero]
    rw [hsum_eq] at hnorm0
    have hlim := BanachUltrapower.tendsto_norm_ultraCLM (𝒰 := 𝒰)
      (fun n => ∑ r : Fin 4, c r • (seq (n + r.1)).1) hsum_bdd
    rw [hnorm0] at hlim
    have hge_n : ∀ n : ℕ, (3 / 7 : ℝ) * |c r₀| ≤ ‖∑ r : Fin 4, c r • (seq (n + r.1)).1‖ := by
      intro n
      have hsplit : ∑ r : Fin 4, c r • (seq (n + r.1)).1 =
          c r₀ • ((seq (n + r₀.1)).1 -
            (∑ r ∈ Finset.univ.filter (fun r : Fin 4 => r < r₀), (-(c r / c r₀)) • (seq (n + r.1)).1)) := by
        rw [smul_sub, Finset.smul_sum]
        have hterm : ∀ r : Fin 4, c r₀ • (-(c r / c r₀)) • (seq (n + r.1)).1 = -(c r • (seq (n + r.1)).1) := by
          intro r; rw [smul_smul, ← neg_smul]; congr 1; field_simp [hr₀_ne]
        simp_rw [hterm, Finset.sum_neg_distrib, sub_neg_eq_add]
        have hpart : ∑ r : Fin 4, c r • (seq (n + r.1)).1 =
            c r₀ • (seq (n + r₀.1)).1 + ∑ r ∈ Finset.univ.filter (fun r : Fin 4 => r < r₀), c r • (seq (n + r.1)).1 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin 4 => r < r₀)]
          rw [add_comm]
          congr 1
          have hrest : Finset.univ.filter (fun r : Fin 4 => ¬ r < r₀) =
              insert r₀ (Finset.univ.filter (fun r : Fin 4 => r₀ < r)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro h; rcases eq_or_lt_of_le (not_lt.1 h) with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr hlt
            · rintro (rfl | hlt); exact lt_irrefl _; exact not_lt.2 hlt.le
          rw [hrest, Finset.sum_insert (by simp)]
          have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin 4 => r₀ < r), c r • (seq (n + r.1)).1 = 0 :=
            Finset.sum_eq_zero fun r hr => by rw [hr₀_max r (Finset.mem_filter.1 hr).2, zero_smul]
          rw [h0, add_zero]
        exact hpart
      rw [hsplit, norm_smul, Real.norm_eq_abs]
      let u : Zp := ∑ r ∈ Finset.univ.filter (fun r : Fin 4 => r < r₀), (-(c r / c r₀)) • seq (n + r.1)
      have hu_mem : u ∈ Submodule.span ℝ {x : Zp | ∃ j < n + r₀.1, seq j = x} := by
        refine Submodule.sum_mem _ fun r hr => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨n + r.1, Nat.add_lt_add_left (Finset.mem_filter.1 hr).2 n, rfl⟩
      have hsep := hseq_sep (n + r₀.1) u hu_mem
      have hu_val : u.1 = ∑ r ∈ Finset.univ.filter (fun r : Fin 4 => r < r₀),
          (-(c r / c r₀)) • (seq (n + r.1)).1 := by
        change (∑ r ∈ _, (-(c r / c r₀)) • seq (n + r.1) : Zp).1 = _
        rw [Submodule.coe_sum]
        rfl
      rw [← hu_val]
      have hmul := mul_le_mul_of_nonneg_left hsep (abs_nonneg (c r₀))
      linarith
    have hge0 : (3 / 7 : ℝ) * |c r₀| ≤ 0 :=
      ge_of_tendsto hlim (Eventually.of_forall hge_n)
    have hpos : 0 < (3 / 7 : ℝ) * |c r₀| := mul_pos (by norm_num) (abs_pos.2 hr₀_ne)
    linarith
  -- `T` gives 4 linearly independent elements of `invIdealNeg gU`, contradicting `finrank ∈ {0, 1, 3}`!
  have hIU_lie : IsNormClosedLieSubalgebra (invIdealNeg gU) :=
    isNormClosedLieSubalgebra_invIdealNeg gU hLumer
  have hT_sub_li : LinearIndependent ℝ (fun r : Fin 4 =>
      (⟨T r, hT_mem r⟩ : lieSubmodule (invIdealNeg gU) hIU_lie)) :=
    LinearIndependent.of_comp (lieSubmodule (invIdealNeg gU) hIU_lie).subtype hT_li
  have : Module.Finite ℝ (lieSubmodule (invIdealNeg gU) hIU_lie) := hU413.1
  have h4le : 4 ≤ Module.finrank ℝ (lieSubmodule (invIdealNeg gU) hIU_lie) := by
    have := hT_sub_li.fintype_card_le_finrank
    simpa using this
  rcases hU413.2 with h0 | ⟨h1, -⟩ | ⟨h3, -⟩ <;> omega

/-- **Theorem A5.3 corollary (either eigenspace Hilbert ⇒ whole space Hilbert).** -/
theorem euclidean_of_involution_euclidean_summand [CompleteSpace Y]
    (hdim : 1 < Module.rank ℝ Y) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive Y Λ)
    (g : Y ≃ₗᵢ[ℝ] Y) (hg2 : ∀ y, g (g y) = y)
    (hg_ne_id : g ≠ 1) (hg_ne_neg : (g : Y →L[ℝ] Y) ≠ -1)
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (_hBCH : DynkinBCHClosure.{u})
    (_hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (_hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hSummand : IsIsometricToHilbert ℝ (invPosSubspace g) ∨
      IsIsometricToHilbert ℝ (invNegSubspace g)) :
    IsIsometricToHilbert ℝ Y := by
  rcases hSummand with hPos | hNeg
  · exact euclidean_of_involution_euclidean_fix hdim hΛ hLT g hg2 hg_ne_neg hPos
      hUC hLTAnalytic hLumer
  · let gNeg : Y ≃ₗᵢ[ℝ] Y :=
      { toLinearMap := -(g : Y →ₗ[ℝ] Y)
        invFun := fun y => -(g y)
        left_inv := fun y => by simp [hg2]
        right_inv := fun y => by simp [hg2]
        norm_map' := fun y => by change ‖-g y‖ = ‖y‖; rw [norm_neg, g.norm_map] }
    have hgNeg2 : ∀ y, gNeg (gNeg y) = y := fun y => by change -g (-g y) = y; simp [hg2]
    have hgNeg_ne : (gNeg : Y →L[ℝ] Y) ≠ -1 := by
      intro heq; apply hg_ne_id; ext y
      have h := congrArg (fun T : Y →L[ℝ] Y => T y) heq
      change -g y = -y at h; exact neg_inj.1 h
    have hker : LinearMap.ker (((gNeg : Y →L[ℝ] Y) - 1) : Y →ₗ[ℝ] Y) = invNegSubspace g := by
      ext y; change -g y - y = 0 ↔ g y + y = 0
      constructor <;> intro h
      · exact neg_eq_zero.1 (by rw [neg_add, ← sub_eq_add_neg]; exact h)
      · rw [sub_eq_add_neg, ← neg_add, h, neg_zero]
    exact euclidean_of_involution_euclidean_fix hdim hΛ hLT gNeg hgNeg2 hgNeg_ne
      (hker.symm ▸ hNeg) hUC hLTAnalytic hLumer

end TheoremA41

end MicrotransitiveBanachSpacesAreHilbert.Problem15

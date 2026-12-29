/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BSU2Rep
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BOscData

/-!
# Section A6: Fourier Band-Filter Kit, Lie Newton–Schulz SOT Limit, and Theorem A6.1(2)

Provides:
* `poly_nonneg_of_eval_nonneg`: spectral-cut positivity of real polynomials of a bounded
  self-adjoint operator `T` (`a ≤ T ≤ b`) using `SpectralProjectionSelfAdjoint` (C12).
* Both Newton–Schulz results assume the spectral projection theorem.
  For a WOT-closed Lie subalgebra `k ⊆ so(H)`, `α > 0` and initial pair in `k` with
  `Z₀ = (X₀ - i Y₀)/2` square-zero and `2α‖Z₀‖² ≤ 1`, `lieNewtonSchulz_sot_limit` gives
  a pair in `k` whose corresponding combination `V` satisfies `V² = 0` and `2αVV†V = V`.
  `lieNewtonSchulz_sot_limit_directSum` gives SOT* convergence for a complex operator
  split by a commuting orthogonal projection into a solution of `[[Z, Z†], Z] = Z`
  and a square-zero remainder of squared norm at most `1/2`.
* `fejerKernel`, `trapezoidKernel`: explicit real-even `L¹(ℝ)` kernels whose Fourier transforms
  are exact triangular/trapezoidal bumps, giving the Arveson-support bridge
  `arvesonSpec_bochnerAdConvC_subset` and `arvesonSpec_subset_of_adNorm_le`
  (using the direct trapezoid identity for the adjoint norm bound).
* `su2_triple_of_adNorm_gt` (Theorem A6.1(2)): if `k ⊆ so(H)` is WOT-closed and
  `‖A‖ < ‖ad_A|_{k}‖`, then `k` contains an exact nonzero `su(2)`-triple `(X_∞, Y_∞, H_∞)`
  with `H_∞^3 = -H_∞` (zero ultrapower).

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 2048

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology MeasureTheory
open scoped InnerProductSpace InnerProduct FourierTransform

universe u

/-- Compact named instances on `E →L[ℝ] E`, `ℋ →L[ℂ] ℋ`, and their submodules to prevent
exponential AST growth in `sizeWithoutSharing` during depth-3 typeclass synthesis. -/
@[instance_reducible] noncomputable def w2bBfEndNormedAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
@[instance_reducible] noncomputable def w2bBfEndSeminormedAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : SeminormedAddCommGroup (E →L[ℝ] E) := inferInstance
@[instance_reducible] noncomputable def w2bBfEndNormedSpace (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
@[instance_reducible] noncomputable def w2bBfEndTopologicalSpace (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : TopologicalSpace (E →L[ℝ] E) := inferInstance
@[instance_reducible] noncomputable def w2bBfEndAddCommMonoid (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : AddCommMonoid (E →L[ℝ] E) := inferInstance
@[instance_reducible] noncomputable def w2bBfEndAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : AddCommGroup (E →L[ℝ] E) := inferInstance
@[instance_reducible] noncomputable def w2bBfEndModule (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Module ℝ (E →L[ℝ] E) := inferInstance

attribute [local instance 2000] w2bBfEndNormedAddCommGroup w2bBfEndSeminormedAddCommGroup
  w2bBfEndNormedSpace w2bBfEndTopologicalSpace w2bBfEndAddCommMonoid w2bBfEndAddCommGroup
  w2bBfEndModule

@[instance_reducible] noncomputable def w2bBfSubEndNormedAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ (E →L[ℝ] E)) :
    NormedAddCommGroup s := inferInstance
@[instance_reducible] noncomputable def w2bBfSubEndSeminormedAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ (E →L[ℝ] E)) :
    SeminormedAddCommGroup s := inferInstance
@[instance_reducible] noncomputable def w2bBfSubEndNormedSpace (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ (E →L[ℝ] E)) :
    NormedSpace ℝ s := inferInstance
@[instance_reducible] noncomputable def w2bBfSubEndTopologicalSpace (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ (E →L[ℝ] E)) :
    TopologicalSpace s := inferInstance
@[instance_reducible] noncomputable def w2bBfSubEndAddCommMonoid (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ (E →L[ℝ] E)) :
    AddCommMonoid s := inferInstance
@[instance_reducible] noncomputable def w2bBfSubEndAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ (E →L[ℝ] E)) :
    AddCommGroup s := inferInstance
@[instance_reducible] noncomputable def w2bBfSubEndModule (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Submodule ℝ (E →L[ℝ] E)) :
    Module ℝ s := inferInstance

attribute [local instance 2000] w2bBfSubEndNormedAddCommGroup w2bBfSubEndSeminormedAddCommGroup
  w2bBfSubEndNormedSpace w2bBfSubEndTopologicalSpace w2bBfSubEndAddCommMonoid
  w2bBfSubEndAddCommGroup w2bBfSubEndModule

@[instance_reducible] noncomputable def w2bBfEndCNormedAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] : NormedAddCommGroup (E →L[ℂ] E) := inferInstance
@[instance_reducible] noncomputable def w2bBfEndCSeminormedAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] : SeminormedAddCommGroup (E →L[ℂ] E) := inferInstance
@[instance_reducible] noncomputable def w2bBfEndCNormedSpace (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] : NormedSpace ℂ (E →L[ℂ] E) := inferInstance
@[instance_reducible] noncomputable def w2bBfEndCTopologicalSpace (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] : TopologicalSpace (E →L[ℂ] E) := inferInstance
@[instance_reducible] noncomputable def w2bBfEndCAddCommMonoid (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] : AddCommMonoid (E →L[ℂ] E) := inferInstance
@[instance_reducible] noncomputable def w2bBfEndCAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] : AddCommGroup (E →L[ℂ] E) := inferInstance
@[instance_reducible] noncomputable def w2bBfEndCModule (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] : Module ℂ (E →L[ℂ] E) := inferInstance

attribute [local instance 2000] w2bBfEndCNormedAddCommGroup w2bBfEndCSeminormedAddCommGroup
  w2bBfEndCNormedSpace w2bBfEndCTopologicalSpace w2bBfEndCAddCommMonoid w2bBfEndCAddCommGroup
  w2bBfEndCModule

@[instance_reducible] noncomputable def w2bBfSubEndCNormedAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Submodule ℂ (E →L[ℂ] E)) :
    NormedAddCommGroup s := inferInstance
@[instance_reducible] noncomputable def w2bBfSubEndCSeminormedAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Submodule ℂ (E →L[ℂ] E)) :
    SeminormedAddCommGroup s := inferInstance
@[instance_reducible] noncomputable def w2bBfSubEndCNormedSpace (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Submodule ℂ (E →L[ℂ] E)) :
    NormedSpace ℂ s := inferInstance
@[instance_reducible] noncomputable def w2bBfSubEndCTopologicalSpace (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Submodule ℂ (E →L[ℂ] E)) :
    TopologicalSpace s := inferInstance
@[instance_reducible] noncomputable def w2bBfSubEndCAddCommMonoid (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Submodule ℂ (E →L[ℂ] E)) :
    AddCommMonoid s := inferInstance
@[instance_reducible] noncomputable def w2bBfSubEndCAddCommGroup (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Submodule ℂ (E →L[ℂ] E)) :
    AddCommGroup s := inferInstance
@[instance_reducible] noncomputable def w2bBfSubEndCModule (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Submodule ℂ (E →L[ℂ] E)) :
    Module ℂ s := inferInstance

attribute [local instance 2000] w2bBfSubEndCNormedAddCommGroup w2bBfSubEndCSeminormedAddCommGroup
  w2bBfSubEndCNormedSpace w2bBfSubEndCTopologicalSpace w2bBfSubEndCAddCommMonoid
  w2bBfSubEndCAddCommGroup w2bBfSubEndCModule

/-- Expand `aeval T (P.map (algebraMap ℝ ℂ))` as a finite sum without double-unfolding `algebraMap ℝ ℂ`. -/
private theorem aeval_map_real_eq_sum
    {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (T : ℋ →L[ℂ] ℋ) (P : Polynomial ℝ) :
    Polynomial.aeval T (P.map (algebraMap ℝ ℂ)) =
      ∑ k ∈ P.support, ((P.coeff k : ℝ) : ℂ) • T ^ k := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [RingHom.comp_apply, Complex.coe_algebraMap, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]

/-- Adjoint of a real polynomial evaluated at a self-adjoint operator is itself. -/
private theorem aeval_map_real_adjoint
    {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {T : ℋ →L[ℂ] ℋ} (hT : T† = T) (P : Polynomial ℝ) :
    (Polynomial.aeval T (P.map (algebraMap ℝ ℂ)))† =
      Polynomial.aeval T (P.map (algebraMap ℝ ℂ)) := by
  rw [aeval_map_real_eq_sum, map_sum]
  have hpow : ∀ n : ℕ, (T ^ n)† = T ^ n := fun n => by
    induction n with
    | zero => exact adjoint_one_eq
    | succ m ihm =>
      conv_lhs => rw [pow_succ]
      conv_rhs => rw [pow_succ']
      rw [adjoint_mul_eq, hT, ihm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smulₛₗ, Complex.conj_ofReal, hpow k]

/-- Any real polynomial in `T` commutes with `T`. -/
private theorem aeval_map_real_commute
    {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (T : ℋ →L[ℂ] ℋ) (P : Polynomial ℝ) :
    Commute (Polynomial.aeval T (P.map (algebraMap ℝ ℂ))) T := by
  change Polynomial.aeval T (P.map (algebraMap ℝ ℂ)) * T =
    T * Polynomial.aeval T (P.map (algebraMap ℝ ℂ))
  rw [aeval_map_real_eq_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  exact (Commute.pow_left (Commute.refl T) k).eq

section SpectralPolynomialPositivity

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `T : H →L[ℂ] H` is self-adjoint with `a ‖v‖² ≤ Re ⟪T v, v⟫ ≤ b ‖v‖²` and `p : Polynomial ℝ`
satisfies `0 ≤ p.eval r` for all `r ∈ [a, b]`, then `0 ≤ Re ⟪(p.map Complex.ofReal).aeval T v, v⟫_ℂ`
for every `v : H`. -/
theorem poly_nonneg_of_eval_nonneg
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    {T : H →L[ℂ] H} (hT : T† = T)
    {a b : ℝ} (hab : a ≤ b)
    (hTa : ∀ v : H, a * ‖v‖ ^ 2 ≤ RCLike.re ⟪T v, v⟫_ℂ)
    (hTb : ∀ v : H, RCLike.re ⟪T v, v⟫_ℂ ≤ b * ‖v‖ ^ 2)
    (p : Polynomial ℝ) (hp : ∀ r ∈ Set.Icc a b, 0 ≤ p.eval r) :
    ∀ v : H, 0 ≤ RCLike.re ⟪Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) v, v⟫_ℂ := by
  intro v
  by_cases hv : v = 0
  · subst hv; simp
  have hcut : ∀ t : ℝ, ∃ P : H →L[ℂ] H, IsOrthProj P ∧
      (∀ S : H →L[ℂ] H, S * T = T * S → S * P = P * S) ∧
      (∀ u : H, RCLike.re ⟪T (P u), P u⟫_ℂ ≤ t * ‖P u‖ ^ 2) ∧
      (∀ u : H, t * ‖((1 : H →L[ℂ] H) - P) u‖ ^ 2 ≤
        RCLike.re ⟪T (((1 : H →L[ℂ] H) - P) u), ((1 : H →L[ℂ] H) - P) u⟫_ℂ) := fun t => by
    obtain ⟨P, h1, h2, h3, h4, h5⟩ := hSpec ℂ H T hT t
    exact ⟨P, ⟨h1, h2⟩, h3, h4, h5⟩
  choose E hE_proj hE_comm hE_le hE_ge using hcut
  -- Lipschitz bound for `p(T) - p(c) • 1` on a spectral subspace where `‖(T - c) u‖ ≤ δ ‖u‖`!
  have hpoly_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℝ) (u : H) (δ : ℝ),
      c ∈ Set.Icc a b → 0 ≤ δ →
      (∀ k : ℕ, ‖((T - (c : ℂ) • (1 : H →L[ℂ] H)) ^ (k + 1)) u‖ ≤ δ * (‖T‖ + max |a| |b| + 1) ^ k * ‖u‖) →
      ‖(Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) - ((p.eval c : ℝ) : ℂ) • (1 : H →L[ℂ] H)) u‖ ≤
        C * δ * ‖u‖ := by
    -- Express `p(T) - p(c) • 1 = ∑_{n} coeff_n * (T^n - c^n • 1)` with `T^n - c^n = (T - c) * ∑_{j<n} T^j c^{n-1-j}`!
    set R : ℝ := ‖T‖ + max |a| |b| + 1
    have hR1 : 1 ≤ R := by
      have : 0 ≤ ‖T‖ := norm_nonneg T
      have : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
      dsimp [R]; linarith
    refine ⟨∑ n ∈ p.support, |p.coeff n| * (n : ℝ) * R ^ n,
      Finset.sum_nonneg fun n _ => by positivity, fun c u δ hc hδ hpow => ?_⟩
    have hc_le : |c| ≤ max |a| |b| := by
      rw [abs_le]; constructor
      · linarith [hc.1, neg_abs_le a, le_max_left |a| |b|]
      · linarith [hc.2, le_abs_self b, le_max_right |a| |b|]
    have hT_le_R : ‖T‖ ≤ R := by dsimp [R]; linarith [le_trans (abs_nonneg a) (le_max_left |a| |b|)]
    have hc_le_R : |c| ≤ R := by dsimp [R]; linarith [norm_nonneg T]
    have hdiff_pow : ∀ n : ℕ, ‖(T ^ n - ((c ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H)) u‖ ≤
        (n : ℝ) * R ^ n * δ * ‖u‖ := fun n => by
      cases n with
      | zero => simp
      | succ m =>
        have hfac : T ^ (m + 1) - ((c ^ (m + 1) : ℝ) : ℂ) • (1 : H →L[ℂ] H) =
            (∑ j ∈ Finset.range (m + 1), (((c : ℂ) ^ j) • (T ^ (m - j)))) *
              (T - (c : ℂ) • (1 : H →L[ℂ] H)) := by
          have h1 : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), ((c : ℂ) ^ j) • (T ^ (k - j))) *
              (T - (c : ℂ) • (1 : H →L[ℂ] H)) = T ^ (k + 1) - ((c : ℂ) ^ (k + 1)) • (1 : H →L[ℂ] H) := by
            intro k; induction k with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, add_mul]
              have hprev : (∑ j ∈ Finset.range (k + 1), ((c : ℂ) ^ j) • (T ^ (k + 1 - j))) =
                  (∑ j ∈ Finset.range (k + 1), ((c : ℂ) ^ j) • (T ^ (k - j))) * T := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j hj => ?_
                have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
                rw [smul_mul_assoc, ← pow_succ, show k - j + 1 = k + 1 - j by omega]
              have hcomm : T * (T - (c : ℂ) • (1 : H →L[ℂ] H)) = (T - (c : ℂ) • (1 : H →L[ℂ] H)) * T := by
                simp [mul_sub, sub_mul]
              rw [hprev, mul_assoc, hcomm, ← mul_assoc, ih]
              simp only [Nat.sub_self, pow_zero, smul_mul_assoc, one_mul, sub_mul, mul_sub,
                pow_succ, smul_smul]
              abel
          simpa using (h1 m).symm
        rw [hfac, mul_apply_eq_comp]
        have hstep1 : ‖(T - (c : ℂ) • (1 : H →L[ℂ] H)) u‖ ≤ δ * ‖u‖ := by simpa using hpow 0
        have hsum_norm : ‖∑ j ∈ Finset.range (m + 1), (((c : ℂ) ^ j) • (T ^ (m - j)))‖ ≤
            ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) := by
          calc ‖∑ j ∈ Finset.range (m + 1), (((c : ℂ) ^ j) • (T ^ (m - j)))‖
              ≤ ∑ j ∈ Finset.range (m + 1), ‖((c : ℂ) ^ j) • (T ^ (m - j))‖ := norm_sum_le _ _
            _ ≤ ∑ j ∈ Finset.range (m + 1), R ^ (m + 1) := Finset.sum_le_sum fun j hj => by
                rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
                have hTp : ‖T ^ (m - j)‖ ≤ R ^ (m - j) := by
                  cases hm : m - j with
                  | zero =>
                    rw [pow_zero, pow_zero]
                    exact ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
                  | succ r =>
                    exact le_trans (norm_pow_le' T (Nat.succ_pos r))
                      (pow_le_pow_left₀ (norm_nonneg T) hT_le_R _)
                have hcp : |c| ^ j ≤ R ^ j := pow_le_pow_left₀ (abs_nonneg c) hc_le_R j
                have hjk : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
                calc |c| ^ j * ‖T ^ (m - j)‖ ≤ R ^ j * R ^ (m - j) :=
                      mul_le_mul hcp hTp (norm_nonneg _) (by positivity)
                  _ = R ^ m := by rw [← pow_add, show j + (m - j) = m by omega]
                  _ ≤ R ^ (m + 1) := pow_le_pow_right₀ hR1 (Nat.le_succ m)
            _ = ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) := by simp
        calc ‖(∑ j ∈ Finset.range (m + 1), (((c : ℂ) ^ j) • (T ^ (m - j)))) ((T - (c : ℂ) • (1 : H →L[ℂ] H)) u)‖
            ≤ ‖∑ j ∈ Finset.range (m + 1), (((c : ℂ) ^ j) • (T ^ (m - j)))‖ *
                ‖(T - (c : ℂ) • (1 : H →L[ℂ] H)) u‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (((m + 1 : ℕ) : ℝ) * R ^ (m + 1)) * (δ * ‖u‖) :=
              mul_le_mul hsum_norm hstep1 (norm_nonneg _) (by positivity)
          _ = ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * δ * ‖u‖ := by ring
    have haeval : (Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) - ((p.eval c : ℝ) : ℂ) • (1 : H →L[ℂ] H)) u =
        ∑ n ∈ p.support, ((p.coeff n : ℝ) : ℂ) • ((T ^ n - ((c ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H)) u) := by
      rw [aeval_map_real_eq_sum, Polynomial.eval_eq_sum]
      simp only [Polynomial.sum_def, sub_apply, smul_apply, one_apply_eq_self, FunLike.coe_sum,
        Finset.sum_apply, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_pow, smul_sub, smul_smul]
    rw [haeval]
    calc ‖∑ n ∈ p.support, ((p.coeff n : ℝ) : ℂ) • ((T ^ n - ((c ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H)) u)‖
        ≤ ∑ n ∈ p.support, ‖((p.coeff n : ℝ) : ℂ) • ((T ^ n - ((c ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H)) u)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ p.support, |p.coeff n| * ((n : ℝ) * R ^ n * δ * ‖u‖) := Finset.sum_le_sum fun n _ => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hdiff_pow n) (abs_nonneg _)
      _ = (∑ n ∈ p.support, |p.coeff n| * (n : ℝ) * R ^ n) * δ * ‖u‖ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => by ring
  obtain ⟨Cp, hCp0, hCp⟩ := hpoly_lip
  -- For `a < b`, partition `[a, b]` into `N` bands to bound the quadratic form below by `-ε`. Treat `a = b` separately.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  by_cases heq_ab : a = b
  · subst heq_ab
    have hT_eq : T = (a : ℂ) • (1 : H →L[ℂ] H) := by
      have hquad : ∀ u : H, |RCLike.re ⟪(T - (a : ℂ) • (1 : H →L[ℂ] H)) u, u⟫_ℂ| ≤ 0 * ‖u‖ ^ 2 := fun u => by
        rw [zero_mul, abs_nonpos_iff]
        have hre : RCLike.re ⟪(T - (a : ℂ) • (1 : H →L[ℂ] H)) u, u⟫_ℂ = RCLike.re ⟪T u, u⟫_ℂ - a * ‖u‖ ^ 2 := by
          rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
            Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), map_sub]
          simp [RCLike.re_to_complex, sq]
        rw [hre]; linarith [hTa u, hTb u]
      have hadj : (T - (a : ℂ) • (1 : H →L[ℂ] H))† = T - (a : ℂ) • (1 : H →L[ℂ] H) := by
        rw [map_sub, map_smulₛₗ, hT, adjoint_one_eq, Complex.conj_ofReal]
      have hn0 : ‖T - (a : ℂ) • (1 : H →L[ℂ] H)‖ ≤ 0 := norm_le_of_selfAdjoint_quad_bound hadj le_rfl hquad
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hn0 (norm_nonneg _)))
    have haeval_eq : Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) = ((p.eval a : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
      rw [aeval_map_real_eq_sum, hT_eq, Polynomial.eval_eq_sum]
      simp only [Polynomial.sum_def, Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [smul_pow, one_pow, smul_smul, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [haeval_eq, smul_apply, one_apply_eq_self, inner_smul_left, Complex.conj_ofReal]
    have hre : RCLike.re (((p.eval a : ℝ) : ℂ) * ⟪v, v⟫_ℂ) = p.eval a * ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp [RCLike.re_to_complex, sq]
    rw [hre]
    linarith [mul_nonneg (hp a ⟨le_rfl, le_rfl⟩) (sq_nonneg ‖v‖)]
  have hab_lt : a < b := lt_of_le_of_ne hab heq_ab
  obtain ⟨N, hN⟩ := exists_nat_gt ((Cp * (b - a) * ‖v‖ ^ 2) / ε + 1)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < (Cp * (b - a) * ‖v‖ ^ 2) / ε + 1 := by positivity
    linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (show (0 : ℝ) < N from hNpos)
  set h : ℝ := (b - a) / (N : ℝ)
  have hh_pos : 0 < h := by positivity
  -- Grid points `t j := a + j * h` for `j = 0, ..., N`, with `P_0 = 0` (`< a - h`), `P_N = 1` (`> b + h`),
  -- and `P_j = E (t j)` for `1 ≤ j < N`!
  let gridP : ℕ → H →L[ℂ] H := fun j =>
    if j = 0 then 0 else if j < N then E (a + (j : ℝ) * h) else 1
  have hgridP_proj : ∀ j, IsOrthProj (gridP j) := fun j => by
    dsimp [gridP]; split_ifs
    · exact isOrthProj_zero
    · exact hE_proj _
    · exact isOrthProj_one
  have hgridP_comm : ∀ j, ∀ S : H →L[ℂ] H, S * T = T * S → S * gridP j = gridP j * S := fun j S hST => by
    dsimp [gridP]; split_ifs
    · simp
    · exact hE_comm _ S hST
    · simp
  have hgridP_le : ∀ j, j ≤ N → ∀ u : H, RCLike.re ⟪T (gridP j u), gridP j u⟫_ℂ ≤ (a + (j : ℝ) * h) * ‖gridP j u‖ ^ 2 := by
    intro j hj u; dsimp [gridP]; split_ifs with h0 hlt
    · simp
    · exact hE_le _ u
    · have hjN : j = N := by omega
      have htop : a + (j : ℝ) * h = b := by rw [hjN]; dsimp [h]; field_simp [hNpos.ne']; ring
      rw [htop, one_apply_eq_self]; exact hTb u
  have hgridP_ge : ∀ j, j ≤ N → ∀ u : H, (a + (j : ℝ) * h) * ‖((1 : H →L[ℂ] H) - gridP j) u‖ ^ 2 ≤
      RCLike.re ⟪T (((1 : H →L[ℂ] H) - gridP j) u), ((1 : H →L[ℂ] H) - gridP j) u⟫_ℂ := by
    intro j hj u; dsimp [gridP]; split_ifs with h0 hlt
    · subst h0; simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero, one_apply_eq_self]; exact hTa u
    · exact hE_ge _ u
    · simp
  have hgridP_mul : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ ≤ N → gridP j₂ * gridP j₁ = gridP j₁ := by
    intro j₁ j₂ h12 h2N
    by_cases heq : j₁ = j₂
    · subst heq; exact (hgridP_proj j₁).1
    have hlt : j₁ < j₂ := lt_of_le_of_ne h12 heq
    have ht_lt : a + (j₁ : ℝ) * h < a + (j₂ : ℝ) * h := by
      have : (j₁ : ℝ) < (j₂ : ℝ) := by exact_mod_cast hlt
      nlinarith
    exact spectralProj_mul_eq_of_lt ht_lt (hgridP_proj j₁) (hgridP_proj j₂)
      (hgridP_comm j₂ (gridP j₁) (hgridP_comm j₁ T rfl).symm)
      (hgridP_le j₁ (le_trans h12 h2N)) (hgridP_ge j₂ h2N)
  -- Band projections `Q j := gridP (j + 1) - gridP j` (`j : Fin N`), pairwise orthogonal, summing to `1`!
  let Q (j : Fin N) : H →L[ℂ] H := gridP (j.1 + 1) - gridP j.1
  have hQ_proj : ∀ j : Fin N, IsOrthProj (Q j) := fun j =>
    isOrthProj_sub_of_mul_eq (hgridP_proj (j.1 + 1)) (hgridP_proj j.1)
      (hgridP_mul j.1 (j.1 + 1) (Nat.le_succ j.1) j.2)
  have hQ_comm : ∀ j : Fin N, Q j * T = T * Q j := fun j => by
    simp [Q, sub_mul, mul_sub, (hgridP_comm _ T rfl).symm]
  have hQ_sum : ∑ j : Fin N, Q j = 1 := by
    have htel : ∀ k : ℕ, ∑ j ∈ Finset.range k, (gridP (j + 1) - gridP j) = gridP k - gridP 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; abel
    have h1 := htel N
    rw [Fin.sum_univ_eq_sum_range (fun j => gridP (j + 1) - gridP j) N]
    rw [h1]
    simp [gridP, show N ≠ 0 by omega]
  have hQ_orth : ∀ j₁ j₂ : Fin N, j₁ ≠ j₂ → Q j₁ * Q j₂ = 0 := by
    intro j₁ j₂ hne
    wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
    · have hgt : j₂.1 < j₁.1 := lt_of_le_of_ne (le_of_not_gt hlt) (fun h => hne (Fin.ext h).symm)
      have h0 := this j₂ j₁ hne.symm hgt
      have hadj := congrArg (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)) h0
      rw [adjoint_mul_eq, (hQ_proj j₁).2, (hQ_proj j₂).2, map_zero] at hadj
      exact hadj
    have h12 : j₁.1 + 1 ≤ j₂.1 := hlt
    have hm1 := hgridP_mul (j₁.1 + 1) (j₂.1 + 1) (by omega) j₂.2
    have hm2 := hgridP_mul (j₁.1 + 1) j₂.1 h12 j₂.2.le
    have hm3 := hgridP_mul j₁.1 (j₂.1 + 1) (by omega) j₂.2
    have hm4 := hgridP_mul j₁.1 j₂.1 (by omega) j₂.2.le
    have hc1 := hgridP_comm (j₂.1 + 1) (gridP (j₁.1 + 1)) (hgridP_comm _ T rfl).symm
    have hc2 := hgridP_comm j₂.1 (gridP (j₁.1 + 1)) (hgridP_comm _ T rfl).symm
    have hc3 := hgridP_comm (j₂.1 + 1) (gridP j₁.1) (hgridP_comm _ T rfl).symm
    have hc4 := hgridP_comm j₂.1 (gridP j₁.1) (hgridP_comm _ T rfl).symm
    calc Q j₁ * Q j₂
        = gridP (j₁.1 + 1) * gridP (j₂.1 + 1) - gridP (j₁.1 + 1) * gridP j₂.1 -
            gridP j₁.1 * gridP (j₂.1 + 1) + gridP j₁.1 * gridP j₂.1 := by simp [Q]; noncomm_ring
      _ = gridP (j₂.1 + 1) * gridP (j₁.1 + 1) - gridP j₂.1 * gridP (j₁.1 + 1) -
            gridP (j₂.1 + 1) * gridP j₁.1 + gridP j₂.1 * gridP j₁.1 := by rw [hc1, hc2, hc3, hc4]
      _ = gridP (j₁.1 + 1) - gridP (j₁.1 + 1) - gridP j₁.1 + gridP j₁.1 := by rw [hm1, hm2, hm3, hm4]
      _ = 0 := by abel
  have hQ_comm_poly : ∀ j : Fin N, Q j * Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) =
      Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) * Q j := fun j => by
    rw [aeval_map_real_eq_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1; exact Commute.pow_right (hQ_comm j) n
  -- Norm-squared Pythagoras `∑ j, ‖Q j v‖² = ‖v‖²` and block decomposition of `Re ⟪p(T) v, v⟫_ℂ`!
  have hsum_norm : ∑ j : Fin N, ‖Q j v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hv_sum : v = ∑ j : Fin N, Q j v := by
      have := DFunLike.congr_fun hQ_sum v; simpa using this.symm
    have hinner : ⟪v, v⟫_ℂ = ∑ j : Fin N, ⟪Q j v, Q j v⟫_ℂ := by
      conv_lhs => rw [hv_sum]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [inner_sum, Finset.sum_eq_single j₁]
      · intro j₂ _ hne
        rw [← ContinuousLinearMap.adjoint_inner_left, (hQ_proj j₂).2, ← mul_apply_eq_comp,
          hQ_orth j₂ j₁ hne, zero_apply, inner_zero_left]
      · intro hj; exact absurd (Finset.mem_univ j₁) hj
    have hre := congrArg RCLike.re hinner
    rw [map_sum] at hre
    simpa [inner_self_eq_norm_sq (𝕜 := ℂ), sq] using hre.symm
  have hpoly_sum : RCLike.re ⟪Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) v, v⟫_ℂ =
      ∑ j : Fin N, RCLike.re ⟪Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) (Q j v), Q j v⟫_ℂ := by
    have hv_sum : v = ∑ j : Fin N, Q j v := by
      have := DFunLike.congr_fun hQ_sum v; simpa using this.symm
    have hinner : ⟪Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) v, v⟫_ℂ =
        ∑ j : Fin N, ⟪Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) (Q j v), Q j v⟫_ℂ := by
      conv_lhs => rw [hv_sum, map_sum]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [inner_sum, Finset.sum_eq_single j₁]
      · intro j₂ _ hne
        rw [← ContinuousLinearMap.adjoint_inner_left, (hQ_proj j₂).2, ← mul_apply_eq_comp,
          hQ_comm_poly j₂, mul_apply_eq_comp, ← mul_apply_eq_comp (Q j₂) (Q j₁),
          hQ_orth j₂ j₁ hne, zero_apply, map_zero, inner_zero_left]
      · intro hj; exact absurd (Finset.mem_univ j₁) hj
    rw [hinner, map_sum]
  -- On each band `Q j`, midpoint `c_j := a + (j + 1/2) h ∈ [a, b]` gives `‖(T - c_j) (Q j v)‖ ≤ (h / 2) ‖Q j v‖`!
  have hband_low : ∀ j : Fin N,
      -(Cp * h) * ‖Q j v‖ ^ 2 ≤ RCLike.re ⟪Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) (Q j v), Q j v⟫_ℂ := by
    intro j
    set lo : ℝ := a + (j.1 : ℝ) * h
    set hi : ℝ := a + ((j.1 + 1 : ℕ) : ℝ) * h
    set c : ℝ := (lo + hi) / 2
    have hlo_hi : lo ≤ hi := by dsimp [lo, hi]; push_cast; nlinarith
    have hc_mem : c ∈ Set.Icc a b := by
      have hjN : (j.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.2
      have htop : a + (N : ℝ) * h = b := by dsimp [h]; field_simp [hNpos.ne']; ring
      dsimp [c, lo, hi]; push_cast; constructor <;> nlinarith
    have hloc : ∀ u : H, lo * ‖Q j u‖ ^ 2 ≤ RCLike.re ⟪T (Q j u), Q j u⟫_ℂ ∧
        RCLike.re ⟪T (Q j u), Q j u⟫_ℂ ≤ hi * ‖Q j u‖ ^ 2 := fun u => by
      have h1 : gridP (j.1 + 1) (Q j u) = Q j u := by
        have : gridP (j.1 + 1) * Q j = Q j := by
          simp [Q, mul_sub, (hgridP_proj (j.1 + 1)).1, hgridP_mul j.1 (j.1 + 1) (Nat.le_succ j.1) j.2]
        exact DFunLike.congr_fun this u
      have h2 : ((1 : H →L[ℂ] H) - gridP j.1) (Q j u) = Q j u := by
        have hmul0 : gridP j.1 * Q j = 0 := by
          have hc := hgridP_comm (j.1 + 1) (gridP j.1) (hgridP_comm j.1 T rfl).symm
          calc gridP j.1 * (gridP (j.1 + 1) - gridP j.1)
              = gridP j.1 * gridP (j.1 + 1) - gridP j.1 * gridP j.1 := by noncomm_ring
            _ = gridP (j.1 + 1) * gridP j.1 - gridP j.1 := by rw [hc, (hgridP_proj j.1).1]
            _ = 0 := by rw [hgridP_mul j.1 (j.1 + 1) (Nat.le_succ j.1) j.2, sub_self]
        have : ((1 : H →L[ℂ] H) - gridP j.1) * Q j = Q j := by simp [sub_mul, hmul0]
        exact DFunLike.congr_fun this u
      exact ⟨by have := hgridP_ge j.1 j.2.le (Q j u); rwa [h2] at this,
             by have := hgridP_le (j.1 + 1) j.2 (Q j u); rwa [h1] at this⟩
    have hmid := norm_sub_mid_orthProj_le hT (hQ_proj j) (hQ_comm j) hlo_hi hloc v
    have hhalf : (hi - lo) / 2 ≤ h := by dsimp [lo, hi]; push_cast; linarith
    have hstep1 : ‖(T - (c : ℂ) • (1 : H →L[ℂ] H)) (Q j v)‖ ≤ h * ‖Q j v‖ :=
      hmid.trans (mul_le_mul_of_nonneg_right hhalf (norm_nonneg _))
    have hpow_b : ∀ k : ℕ, ‖((T - (c : ℂ) • (1 : H →L[ℂ] H)) ^ (k + 1)) (Q j v)‖ ≤
        h * (‖T‖ + max |a| |b| + 1) ^ k * ‖Q j v‖ := fun k => by
      have hTc_le : ‖T - (c : ℂ) • (1 : H →L[ℂ] H)‖ ≤ ‖T‖ + max |a| |b| + 1 := by
        have hc_abs : |c| ≤ max |a| |b| := by
          rw [abs_le]; constructor
          · linarith [hc_mem.1, neg_abs_le a, le_max_left |a| |b|]
          · linarith [hc_mem.2, le_abs_self b, le_max_right |a| |b|]
        calc ‖T - (c : ℂ) • (1 : H →L[ℂ] H)‖ ≤ ‖T‖ + ‖(c : ℂ) • (1 : H →L[ℂ] H)‖ := norm_sub_le _ _
          _ ≤ ‖T‖ + |c| * 1 := by
              gcongr; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg c)
          _ ≤ ‖T‖ + max |a| |b| + 1 := by linarith
      rw [pow_succ, mul_apply_eq_comp]
      have hpow_n : ‖(T - (c : ℂ) • (1 : H →L[ℂ] H)) ^ k‖ ≤ (‖T‖ + max |a| |b| + 1) ^ k := by
        cases k with
        | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
        | succ m => exact (norm_pow_le' _ (Nat.succ_pos m)).trans (pow_le_pow_left₀ (norm_nonneg _) hTc_le _)
      calc ‖((T - (c : ℂ) • (1 : H →L[ℂ] H)) ^ k) ((T - (c : ℂ) • (1 : H →L[ℂ] H)) (Q j v))‖
          ≤ ‖(T - (c : ℂ) • (1 : H →L[ℂ] H)) ^ k‖ * ‖(T - (c : ℂ) • (1 : H →L[ℂ] H)) (Q j v)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖T‖ + max |a| |b| + 1) ^ k * (h * ‖Q j v‖) :=
            mul_le_mul hpow_n hstep1 (norm_nonneg _) (by positivity)
        _ = h * (‖T‖ + max |a| |b| + 1) ^ k * ‖Q j v‖ := by ring
    have hlip := hCp c (Q j v) h hc_mem hh_pos.le hpow_b
    have hre_diff : |RCLike.re ⟪Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) (Q j v), Q j v⟫_ℂ -
        p.eval c * ‖Q j v‖ ^ 2| ≤ Cp * h * ‖Q j v‖ ^ 2 := by
      have h1 : RCLike.re ⟪(Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) -
          ((p.eval c : ℝ) : ℂ) • (1 : H →L[ℂ] H)) (Q j v), Q j v⟫_ℂ =
          RCLike.re ⟪Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) (Q j v), Q j v⟫_ℂ -
            p.eval c * ‖Q j v‖ ^ 2 := by
        rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
          Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), map_sub]
        simp [RCLike.re_to_complex, sq]
      rw [← h1]
      calc |RCLike.re ⟪_, Q j v⟫_ℂ| ≤ ‖⟪_, Q j v⟫_ℂ‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖(Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) - ((p.eval c : ℝ) : ℂ) • (1 : H →L[ℂ] H)) (Q j v)‖ *
            ‖Q j v‖ := norm_inner_le_norm _ _
        _ ≤ (Cp * h * ‖Q j v‖) * ‖Q j v‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = Cp * h * ‖Q j v‖ ^ 2 := by ring
    linarith [(abs_le.1 hre_diff).1, mul_nonneg (hp c hc_mem) (sq_nonneg ‖Q j v‖)]
  have hsum_low : -(Cp * h) * ‖v‖ ^ 2 ≤ RCLike.re ⟪Polynomial.aeval T (p.map (algebraMap ℝ ℂ)) v, v⟫_ℂ := by
    rw [hpoly_sum, ← hsum_norm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hband_low j
  have hCp_small : Cp * h * ‖v‖ ^ 2 ≤ ε := by
    dsimp [h]
    rw [show Cp * ((b - a) / (N : ℝ)) * ‖v‖ ^ 2 = (Cp * (b - a) * ‖v‖ ^ 2) / (N : ℝ) by ring]
    rw [div_le_iff₀ hNpos]
    have := (div_lt_iff₀ hε).1 (show (Cp * (b - a) * ‖v‖ ^ 2) / ε < (N : ℝ) by linarith)
    linarith
  linarith

end SpectralPolynomialPositivity

section LieNewtonSchulz

/-- Commutator of complex-linear operators (`opBracket` is real-only). -/
def opBracketC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : E →L[ℂ] E) : E →L[ℂ] E :=
  A * B - B * A

/-- Complex Lie Newton–Schulz iteration `Z_{n+1} = (3/2) Z_n - (α/2) [[Z_n, Z_n†], Z_n]`. -/
noncomputable def lieNSIter {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (α : ℝ) (Z : ℋ →L[ℂ] ℋ) : ℕ → (ℋ →L[ℂ] ℋ)
  | 0 => Z
  | n + 1 =>
      let W := lieNSIter α Z n
      (3 / 2 : ℂ) • W - ((α / 2 : ℝ) : ℂ) • opBracketC (opBracketC W (W†)) W

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 800000 in
/-- Complex-operator Lie Newton–Schulz SOT* limit for `lieNSIter α Z n` assuming the spectral projection
theorem, `α > 0`, `Z * Z = 0` and
`2 * α * ‖Z‖ ^ 2 ≤ 1`. -/
theorem lieNewtonSchulz_sot_limit_complex
    {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    {α : ℝ} (hα : 0 < α)
    {Z₀ : ℋ →L[ℂ] ℋ} (hZ₀_sq : Z₀ * Z₀ = 0)
    (hZ₀_norm : 2 * α * ‖Z₀‖ ^ 2 ≤ 1) :
    ∃ V : ℋ →L[ℂ] ℋ,
      (∀ z : ℋ, Tendsto (fun n => lieNSIter α Z₀ n z) atTop (𝓝 (V z))) ∧
      (∀ z : ℋ, Tendsto (fun n => ((lieNSIter α Z₀ n)†) z) atTop (𝓝 ((V†) z))) ∧
      V * V = 0 ∧
      ((2 * α : ℝ) : ℂ) • (V * V† * V) = V ∧
      ∀ z : ℋ, ‖Z₀ z‖ ≤ ‖V z‖ := by
  let Zn : ℕ → ℋ →L[ℂ] ℋ := lieNSIter α Z₀
  let T : ℋ →L[ℂ] ℋ := ((2 * α : ℝ) : ℂ) • (Z₀† * Z₀)
  have hT_adj : T† = T := by
    have hZZ : (Z₀† * Z₀)† = Z₀† * Z₀ := by
      rw [adjoint_mul_eq, ContinuousLinearMap.adjoint_adjoint]
    change ContinuousLinearMap.adjoint (((2 * α : ℝ) : ℂ) • (Z₀† * Z₀)) = _
    rw [map_smulₛₗ, hZZ, Complex.conj_ofReal]
  have hT_bounds : (∀ z : ℋ, 0 * ‖z‖ ^ 2 ≤ RCLike.re ⟪T z, z⟫_ℂ) ∧
      (∀ z : ℋ, RCLike.re ⟪T z, z⟫_ℂ ≤ 1 * ‖z‖ ^ 2) := by
    have hre : ∀ z : ℋ, RCLike.re ⟪T z, z⟫_ℂ = 2 * α * ‖Z₀ z‖ ^ 2 := fun z => by
      simp only [T, smul_apply, mul_apply_eq_comp, inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp [sq]
    refine ⟨fun z => by
      rw [hre z, zero_mul]; exact mul_nonneg (mul_nonneg zero_le_two hα.le) (sq_nonneg _),
      fun z => ?_⟩
    rw [hre z, one_mul]
    have hle : ‖Z₀ z‖ ^ 2 ≤ ‖Z₀‖ ^ 2 * ‖z‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (Z₀.le_opNorm z) 2; rwa [mul_pow] at this
    calc 2 * α * ‖Z₀ z‖ ^ 2 ≤ (2 * α * ‖Z₀‖ ^ 2) * ‖z‖ ^ 2 := by nlinarith
      _ ≤ 1 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hZ₀_norm (sq_nonneg _)
      _ = ‖z‖ ^ 2 := one_mul _
  let qn : ℕ → Polynomial ℝ :=
    Nat.rec 1 fun _ q => Polynomial.C (3 / 2 : ℝ) * q - Polynomial.C (1 / 2 : ℝ) * Polynomial.X * q ^ 3
  have hqn_props : ∀ n : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ (qn n).eval r ∧ r * (qn n).eval r ^ 2 ≤ 1 ∧ (qn n).eval r ≤ (qn (n + 1)).eval r := by
    have hstep_r : ∀ n : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) 1, 1 ≤ (qn n).eval r ∧ r * (qn n).eval r ^ 2 ≤ 1 := by
      intro n
      induction n with
      | zero => intro r hr; simp [qn, hr.2]
      | succ n ih =>
        intro r hr
        obtain ⟨h1, hr1⟩ := ih r hr
        have hstep : (qn (n + 1)).eval r = (3 / 2 - (1 / 2) * (r * (qn n).eval r ^ 2)) * (qn n).eval r := by
          simp only [qn, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_pow]; ring
        have hfac_ge1 : 1 ≤ 3 / 2 - (1 / 2) * (r * (qn n).eval r ^ 2) := by linarith
        refine ⟨by rw [hstep]; nlinarith, ?_⟩
        rw [hstep]
        set s : ℝ := r * (qn n).eval r ^ 2
        have hs0 : 0 ≤ s := mul_nonneg hr.1 (sq_nonneg _)
        have hEq : r * ((3 / 2 - 1 / 2 * s) * (qn n).eval r) ^ 2 = s * (3 / 2 - 1 / 2 * s) ^ 2 := by
          dsimp [s]; ring
        rw [hEq]
        have h1s : 1 - s * (3 / 2 - 1 / 2 * s) ^ 2 = (1 - s) ^ 2 * (1 - (1 / 4) * s) := by ring
        nlinarith [sq_nonneg (1 - s)]
    intro n r hr
    obtain ⟨h1, hr1⟩ := hstep_r n r hr
    refine ⟨h1, hr1, ?_⟩
    have hstep : (qn (n + 1)).eval r - (qn n).eval r = (1 / 2) * (1 - r * (qn n).eval r ^ 2) * (qn n).eval r := by
      simp only [qn, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]; ring
    nlinarith
  have hT_Z0 : T * Z₀ = 0 := by
    change (((2 * α : ℝ) : ℂ) • (Z₀† * Z₀)) * Z₀ = 0
    rw [smul_mul_assoc, mul_assoc, hZ₀_sq, mul_zero, smul_zero]
  have haeval_Z0 : ∀ P : Polynomial ℝ,
      Polynomial.aeval T (P.map (algebraMap ℝ ℂ)) * Z₀ = ((P.eval 0 : ℝ) : ℂ) • Z₀ := fun P => by
    rw [aeval_map_real_eq_sum, Finset.sum_mul]
    have hterm : ∀ k : ℕ, ((P.coeff k : ℝ) : ℂ) • T ^ k * Z₀ =
        if k = 0 then ((P.coeff 0 : ℝ) : ℂ) • Z₀ else 0 := fun k => by
      rw [smul_mul_assoc]
      cases k with
      | zero => simp
      | succ m =>
        rw [ite_eq_right (Nat.succ_ne_zero m), pow_succ, mul_assoc, hT_Z0, mul_zero, smul_zero]
    simp_rw [hterm]
    by_cases h0 : 0 ∈ P.support
    · rw [Finset.sum_ite_eq', ite_eq_left h0, Polynomial.coeff_zero_eq_eval_zero]
    · rw [Finset.sum_ite_eq', ite_eq_right h0, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.notMem_support_iff.1 h0]
      simp
  have hZn_poly : ∀ n : ℕ, Zn n = Z₀ * Polynomial.aeval T ((qn n).map (algebraMap ℝ ℂ)) ∧
      Zn n * Zn n = 0 := by
    intro n
    induction n with
    | zero => exact ⟨by simp [Zn, lieNSIter, qn], hZ₀_sq⟩
    | succ n ih =>
      obtain ⟨hZ, hZsq⟩ := ih
      have hbr_eq : opBracketC (opBracketC (Zn n) ((Zn n)†)) (Zn n) = (2 : ℂ) • (Zn n * (Zn n)† * Zn n) := by
        have h1 : (Zn n)† * Zn n * Zn n = 0 := by rw [mul_assoc, hZsq, mul_zero]
        have h2 : Zn n * Zn n * (Zn n)† = 0 := by rw [hZsq, zero_mul]
        calc opBracketC (opBracketC (Zn n) ((Zn n)†)) (Zn n)
            = Zn n * (Zn n)† * Zn n - (Zn n)† * Zn n * Zn n - (Zn n * Zn n * (Zn n)† - Zn n * (Zn n)† * Zn n) := by
              simp only [opBracketC]; noncomm_ring
          _ = (2 : ℂ) • (Zn n * (Zn n)† * Zn n) := by rw [h1, h2, sub_zero, zero_sub, sub_neg_eq_add, two_smul]
      set Qp : ℋ →L[ℂ] ℋ := Polynomial.aeval T ((qn n).map (algebraMap ℝ ℂ))
      have hQ_adj : Qp† = Qp := aeval_map_real_adjoint hT_adj (qn n)
      have hcommQ : Commute Qp T := aeval_map_real_commute T (qn n)
      have hZ_step : Zn (n + 1) = Z₀ * Polynomial.aeval T ((qn (n + 1)).map (algebraMap ℝ ℂ)) := by
        have hstep1 : Zn (n + 1) = (3 / 2 : ℂ) • Zn n - (α : ℂ) • (Zn n * (Zn n)† * Zn n) := by
          change (3 / 2 : ℂ) • Zn n - ((α / 2 : ℝ) : ℂ) • opBracketC (opBracketC (Zn n) ((Zn n)†)) (Zn n) = _
          rw [hbr_eq, smul_smul]; congr 1; push_cast; ring
        have htrip : (α : ℂ) • (Zn n * (Zn n)† * Zn n) = (1 / 2 : ℂ) • (Z₀ * (T * Qp ^ 3)) := by
          have hZa : (Zn n)† = Qp * Z₀† := by rw [hZ, adjoint_mul_eq, hQ_adj]
          calc (α : ℂ) • (Zn n * (Zn n)† * Zn n)
              = (1 / 2 : ℂ) • (((2 * α : ℝ) : ℂ) • ((Z₀ * Qp) * (Qp * Z₀†) * (Z₀ * Qp))) := by
                  rw [hZa, hZ, smul_smul]; congr 1; push_cast; ring
            _ = (1 / 2 : ℂ) • (Z₀ * (Qp * Qp * (((2 * α : ℝ) : ℂ) • (Z₀† * Z₀)) * Qp)) := by
                  simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
            _ = (1 / 2 : ℂ) • (Z₀ * (Qp * Qp * T * Qp)) := rfl
            _ = (1 / 2 : ℂ) • (Z₀ * (T * Qp ^ 3)) := by
                  have hQ3 : Qp ^ 3 = Qp * Qp * Qp := by rw [pow_succ, pow_succ, pow_one]
                  rw [hQ3, mul_assoc Qp Qp T, hcommQ.eq, ← mul_assoc Qp T Qp, hcommQ.eq]
                  simp only [mul_assoc]
        rw [hstep1, htrip, hZ]
        have hq1 : Polynomial.aeval T ((qn (n + 1)).map (algebraMap ℝ ℂ)) =
            (3 / 2 : ℂ) • Qp - (1 / 2 : ℂ) • (T * Qp ^ 3) := by
          simp only [qn, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
            Polynomial.map_pow, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Complex.coe_algebraMap,
            Algebra.algebraMap_eq_smul_one (R := ℂ) (A := ℋ →L[ℂ] ℋ),
            smul_mul_assoc, one_mul]
          push_cast; rfl
        rw [hq1, mul_sub, mul_smul_comm, mul_smul_comm]
      have hZ1sq : Zn (n + 1) * Zn (n + 1) = 0 := by
        rw [hZ_step, mul_assoc Z₀, ← mul_assoc (Polynomial.aeval T _), haeval_Z0, smul_mul_assoc,
          mul_smul_comm, ← mul_assoc, hZ₀_sq, zero_mul, smul_zero]
      exact ⟨hZ_step, hZ1sq⟩
  let An (n : ℕ) : ℋ →L[ℂ] ℋ := ((2 * α : ℝ) : ℂ) • ((Zn n)† * Zn n)
  have hAn_eq : ∀ n, An n = Polynomial.aeval T ((Polynomial.X * (qn n) ^ 2).map (algebraMap ℝ ℂ)) := fun n => by
    set Qp := Polynomial.aeval T ((qn n).map (algebraMap ℝ ℂ))
    have hQ_adj : Qp† = Qp := aeval_map_real_adjoint hT_adj (qn n)
    have hcommQ : Commute Qp T := aeval_map_real_commute T (qn n)
    have hZadj : (Zn n)† = Qp * Z₀† := by rw [(hZn_poly n).1, adjoint_mul_eq, hQ_adj]
    rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_pow, map_mul, map_pow,
      Polynomial.aeval_X, sq]
    change An n = T * (Qp * Qp)
    calc An n = ((2 * α : ℝ) : ℂ) • (Qp * Z₀† * (Z₀ * Qp)) := by
            dsimp only [An]; rw [hZadj, (hZn_poly n).1]
      _ = Qp * (((2 * α : ℝ) : ℂ) • (Z₀† * Z₀)) * Qp := by
            simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
      _ = Qp * T * Qp := rfl
      _ = T * (Qp * Qp) := by rw [hcommQ.eq, mul_assoc]
  have hAn_adj : ∀ n, (An n)† = An n := fun n => by
    change ContinuousLinearMap.adjoint (((2 * α : ℝ) : ℂ) • ((Zn n)† * Zn n)) = _
    rw [map_smulₛₗ, adjoint_mul_eq, ContinuousLinearMap.adjoint_adjoint, Complex.conj_ofReal]
  have hAn_nonneg : ∀ n z, 0 ≤ RCLike.re ⟪An n z, z⟫_ℂ := fun n z => by
    simp only [An, smul_apply, mul_apply_eq_comp, inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp [sq]; positivity
  have hAn_le1 : ∀ n z, RCLike.re ⟪An n z, z⟫_ℂ ≤ 1 * ‖z‖ ^ 2 := fun n z => by
    have hpos := poly_nonneg_of_eval_nonneg hSpec hT_adj zero_le_one hT_bounds.1 hT_bounds.2
      (1 - Polynomial.X * (qn n) ^ 2) (fun r hr => by
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow]
        linarith [(hqn_props n r hr).2.1]) z
    simp only [Polynomial.map_sub, Polynomial.map_one, map_sub, map_one, ← hAn_eq n,
      sub_apply, one_apply_eq_self, inner_sub_left, map_sub, inner_self_eq_norm_sq (𝕜 := ℂ)] at hpos
    linarith
  have hAn_mono : ∀ n z, RCLike.re ⟪An n z, z⟫_ℂ ≤ RCLike.re ⟪An (n + 1) z, z⟫_ℂ := fun n z => by
    have hpos := poly_nonneg_of_eval_nonneg hSpec hT_adj zero_le_one hT_bounds.1 hT_bounds.2
      (Polynomial.X * (qn (n + 1)) ^ 2 - Polynomial.X * (qn n) ^ 2) (fun r hr => by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow]
        have hq := hqn_props n r hr
        exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (by nlinarith) hr.1)) z
    simp only [Polynomial.map_sub, map_sub, ← hAn_eq (n + 1), ← hAn_eq n,
      sub_apply, inner_sub_left, map_sub] at hpos
    linarith
  obtain ⟨Ainf, _, _, hAinf_lim⟩ :=
    exists_sot_limit_monotone_selfAdjoint hAn_adj hAn_nonneg hAn_mono zero_le_one hAn_le1
  have hZn_cauchy : ∀ z : ℋ, CauchySeq fun n => Zn n z := by
    intro z
    have hre_cauchy : CauchySeq fun n => RCLike.re ⟪An n z, z⟫_ℂ :=
      ((RCLike.continuous_re.tendsto _).comp ((hAinf_lim z).inner tendsto_const_nhds)).cauchySeq
    rw [Metric.cauchySeq_iff] at hre_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hre_cauchy (2 * α * ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    wlog hnm : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hnm)
    have hqm_ge : ∀ r ∈ Set.Icc (0 : ℝ) 1, (qn n).eval r ≤ (qn m).eval r := by
      intro r hr; clear hm hN; induction hnm with
      | refl => exact le_rfl
      | @step k _ ih => exact ih.trans (hqn_props k r hr).2.2
    have hdiff_le : 2 * α * ‖(Zn m - Zn n) z‖ ^ 2 ≤ RCLike.re ⟪(An m - An n) z, z⟫_ℂ := by
      have hpos := poly_nonneg_of_eval_nonneg hSpec hT_adj zero_le_one hT_bounds.1 hT_bounds.2
        (Polynomial.X * (qn m) ^ 2 - Polynomial.X * (qn n) ^ 2 - Polynomial.X * (qn m - qn n) ^ 2)
        (fun r hr => by
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow]
          have h1 : 0 ≤ (qn n).eval r := by linarith [(hqn_props n r hr).1]
          have h2 : (qn n).eval r ≤ (qn m).eval r := hqm_ge r hr
          have h3 : r * (qn m).eval r ^ 2 - r * (qn n).eval r ^ 2 - r * ((qn m).eval r - (qn n).eval r) ^ 2 =
              2 * r * (qn n).eval r * ((qn m).eval r - (qn n).eval r) := by ring
          rw [h3]; exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hr.1) h1) (sub_nonneg.2 h2)) z
      have hsq_eq : ((2 * α : ℝ) : ℂ) • ((Zn m - Zn n)† * (Zn m - Zn n)) =
          Polynomial.aeval T ((Polynomial.X * (qn m - qn n) ^ 2).map (algebraMap ℝ ℂ)) := by
        set Qp := Polynomial.aeval T ((qn m - qn n).map (algebraMap ℝ ℂ))
        have hsub : Zn m - Zn n = Z₀ * Qp := by
          dsimp only [Qp]
          rw [(hZn_poly m).1, (hZn_poly n).1, ← mul_sub, Polynomial.map_sub, map_sub]
        have hsub_adj : (Zn m - Zn n)† = Qp * Z₀† := by
          rw [hsub, adjoint_mul_eq, aeval_map_real_adjoint hT_adj]
        have hcommQ : Commute Qp T := aeval_map_real_commute T (qn m - qn n)
        rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_pow, map_mul, map_pow,
          Polynomial.aeval_X, sq]
        change ((2 * α : ℝ) : ℂ) • ((Zn m - Zn n)† * (Zn m - Zn n)) = T * (Qp * Qp)
        calc ((2 * α : ℝ) : ℂ) • ((Zn m - Zn n)† * (Zn m - Zn n))
            = Qp * (((2 * α : ℝ) : ℂ) • (Z₀† * Z₀)) * Qp := by
                rw [hsub_adj, hsub]; simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
          _ = T * (Qp * Qp) := by rw [hcommQ.eq, mul_assoc]
      rw [Polynomial.map_sub, Polynomial.map_sub, map_sub, map_sub, ← hAn_eq m, ← hAn_eq n,
        ← hsq_eq] at hpos
      rw [sub_apply, sub_apply, inner_sub_left, inner_sub_left, map_sub, map_sub] at hpos
      have hlhs : RCLike.re ⟪(((2 * α : ℝ) : ℂ) • ((Zn m - Zn n)† * (Zn m - Zn n))) z, z⟫_ℂ =
          2 * α * ‖(Zn m - Zn n) z‖ ^ 2 := by
        simp only [smul_apply, mul_apply_eq_comp, inner_smul_left,
          ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        simp [sq]
      rw [hlhs] at hpos
      simpa [sub_apply, inner_sub_left, map_sub] using (sub_nonneg.1 hpos)
    have hdist_re := hN m hm n hn
    rw [Real.dist_eq] at hdist_re
    have hre_lt : RCLike.re ⟪(An m - An n) z, z⟫_ℂ < 2 * α * ε ^ 2 := by
      have : RCLike.re ⟪(An m - An n) z, z⟫_ℂ = RCLike.re ⟪An m z, z⟫_ℂ - RCLike.re ⟪An n z, z⟫_ℂ := by
        simp [sub_apply, inner_sub_left, map_sub]
      rw [this]; exact (le_abs_self _).trans_lt hdist_re
    rw [dist_eq_norm]
    have hsq_lt : ‖(Zn m - Zn n) z‖ ^ 2 < ε ^ 2 := by nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 hsq_lt
  let S : ℋ →L[ℂ] ℋ := ((2 * α : ℝ) : ℂ) • (Z₀ * Z₀†)
  have hS_adj : S† = S := by
    change ContinuousLinearMap.adjoint (((2 * α : ℝ) : ℂ) • (Z₀ * Z₀†)) = _
    rw [map_smulₛₗ, adjoint_mul_eq, ContinuousLinearMap.adjoint_adjoint, Complex.conj_ofReal]
  have hS_bounds : (∀ z : ℋ, 0 * ‖z‖ ^ 2 ≤ RCLike.re ⟪S z, z⟫_ℂ) ∧
      (∀ z : ℋ, RCLike.re ⟪S z, z⟫_ℂ ≤ 1 * ‖z‖ ^ 2) := by
    have hre : ∀ z : ℋ, RCLike.re ⟪S z, z⟫_ℂ = 2 * α * ‖(Z₀†) z‖ ^ 2 := fun z => by
      simp only [S, smul_apply, mul_apply_eq_comp, inner_smul_left]
      have h1 : ⟪Z₀ ((Z₀†) z), z⟫_ℂ = ⟪(Z₀†) z, (Z₀†) z⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right Z₀ ((Z₀†) z) z).symm
      rw [h1, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp [sq]
    refine ⟨fun z => by rw [hre z, zero_mul]; positivity, fun z => ?_⟩
    rw [hre z, one_mul]
    have hnorm_adj : ‖Z₀†‖ = ‖Z₀‖ := ContinuousLinearMap.adjoint.norm_map Z₀
    have hle : ‖(Z₀†) z‖ ^ 2 ≤ ‖Z₀‖ ^ 2 * ‖z‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) ((Z₀†).le_opNorm z) 2; rwa [hnorm_adj, mul_pow] at this
    calc 2 * α * ‖(Z₀†) z‖ ^ 2 ≤ (2 * α * ‖Z₀‖ ^ 2) * ‖z‖ ^ 2 := by nlinarith
      _ ≤ 1 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hZ₀_norm (sq_nonneg _)
      _ = ‖z‖ ^ 2 := one_mul _
  have hZ0_intertwine : ∀ P : Polynomial ℝ,
      Z₀ * Polynomial.aeval T (P.map (algebraMap ℝ ℂ)) =
        Polynomial.aeval S (P.map (algebraMap ℝ ℂ)) * Z₀ := fun P => by
    have hpow : ∀ k : ℕ, Z₀ * T ^ k = S ^ k * Z₀ := fun k => by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, mul_assoc]
        congr 1; simp only [T, S, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [aeval_map_real_eq_sum, aeval_map_real_eq_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, smul_mul_assoc, hpow k]
  let Bn (n : ℕ) : ℋ →L[ℂ] ℋ := ((2 * α : ℝ) : ℂ) • (Zn n * (Zn n)†)
  have hBn_eq : ∀ n, Bn n = Polynomial.aeval S ((Polynomial.X * (qn n) ^ 2).map (algebraMap ℝ ℂ)) := fun n => by
    set Qp := Polynomial.aeval S ((qn n).map (algebraMap ℝ ℂ))
    have hZ_left : Zn n = Qp * Z₀ := by
      rw [(hZn_poly n).1, hZ0_intertwine]
    have hZ_right : (Zn n)† = Z₀† * Qp := by
      rw [hZ_left, adjoint_mul_eq, aeval_map_real_adjoint hS_adj]
    have hcommQ : Commute Qp S := aeval_map_real_commute S (qn n)
    rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_pow, map_mul, map_pow,
      Polynomial.aeval_X, sq]
    change Bn n = S * (Qp * Qp)
    calc Bn n = ((2 * α : ℝ) : ℂ) • ((Qp * Z₀) * (Z₀† * Qp)) := by
            dsimp only [Bn]; rw [hZ_right, hZ_left]
      _ = Qp * (((2 * α : ℝ) : ℂ) • (Z₀ * Z₀†)) * Qp := by
            simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
      _ = S * (Qp * Qp) := by rw [hcommQ.eq, mul_assoc]
  have hBn_adj : ∀ n, (Bn n)† = Bn n := fun n => by
    change ContinuousLinearMap.adjoint (((2 * α : ℝ) : ℂ) • (Zn n * (Zn n)†)) = _
    rw [map_smulₛₗ, adjoint_mul_eq, ContinuousLinearMap.adjoint_adjoint, Complex.conj_ofReal]
  have hBn_nonneg : ∀ n z, 0 ≤ RCLike.re ⟪Bn n z, z⟫_ℂ := fun n z => by
    simp only [Bn, smul_apply, mul_apply_eq_comp, inner_smul_left]
    have h1 : ⟪Zn n (((Zn n)†) z), z⟫_ℂ = ⟪((Zn n)†) z, ((Zn n)†) z⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right (Zn n) (((Zn n)†) z) z).symm
    rw [h1, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp [sq]; positivity
  have hBn_le1 : ∀ n z, RCLike.re ⟪Bn n z, z⟫_ℂ ≤ 1 * ‖z‖ ^ 2 := fun n z => by
    have hpos := poly_nonneg_of_eval_nonneg hSpec hS_adj zero_le_one hS_bounds.1 hS_bounds.2
      (1 - Polynomial.X * (qn n) ^ 2) (fun r hr => by
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow]
        linarith [(hqn_props n r hr).2.1]) z
    simp only [Polynomial.map_sub, Polynomial.map_one, map_sub, map_one, ← hBn_eq n,
      sub_apply, one_apply_eq_self, inner_sub_left, map_sub, inner_self_eq_norm_sq (𝕜 := ℂ)] at hpos
    linarith
  have hBn_mono : ∀ n z, RCLike.re ⟪Bn n z, z⟫_ℂ ≤ RCLike.re ⟪Bn (n + 1) z, z⟫_ℂ := fun n z => by
    have hpos := poly_nonneg_of_eval_nonneg hSpec hS_adj zero_le_one hS_bounds.1 hS_bounds.2
      (Polynomial.X * (qn (n + 1)) ^ 2 - Polynomial.X * (qn n) ^ 2) (fun r hr => by
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow]
        have hq := hqn_props n r hr
        exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (by nlinarith) hr.1)) z
    simp only [Polynomial.map_sub, map_sub, ← hBn_eq (n + 1), ← hBn_eq n,
      sub_apply, inner_sub_left, map_sub] at hpos
    linarith
  obtain ⟨Binf, _, _, hBinf_lim⟩ :=
    exists_sot_limit_monotone_selfAdjoint hBn_adj hBn_nonneg hBn_mono zero_le_one hBn_le1
  have hZn_adj_cauchy : ∀ z : ℋ, CauchySeq fun n => ((Zn n)†) z := by
    intro z
    have hre_cauchy : CauchySeq fun n => RCLike.re ⟪Bn n z, z⟫_ℂ :=
      ((RCLike.continuous_re.tendsto _).comp ((hBinf_lim z).inner tendsto_const_nhds)).cauchySeq
    rw [Metric.cauchySeq_iff] at hre_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hre_cauchy (2 * α * ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    wlog hnm : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hnm)
    have hqm_ge : ∀ r ∈ Set.Icc (0 : ℝ) 1, (qn n).eval r ≤ (qn m).eval r := by
      intro r hr; clear hm hN; induction hnm with
      | refl => exact le_rfl
      | @step k _ ih => exact ih.trans (hqn_props k r hr).2.2
    have hdiff_le : 2 * α * ‖((Zn m)† - (Zn n)†) z‖ ^ 2 ≤ RCLike.re ⟪(Bn m - Bn n) z, z⟫_ℂ := by
      have hpos := poly_nonneg_of_eval_nonneg hSpec hS_adj zero_le_one hS_bounds.1 hS_bounds.2
        (Polynomial.X * (qn m) ^ 2 - Polynomial.X * (qn n) ^ 2 - Polynomial.X * (qn m - qn n) ^ 2)
        (fun r hr => by
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow]
          have h1 : 0 ≤ (qn n).eval r := by linarith [(hqn_props n r hr).1]
          have h2 : (qn n).eval r ≤ (qn m).eval r := hqm_ge r hr
          have h3 : r * (qn m).eval r ^ 2 - r * (qn n).eval r ^ 2 - r * ((qn m).eval r - (qn n).eval r) ^ 2 =
              2 * r * (qn n).eval r * ((qn m).eval r - (qn n).eval r) := by ring
          rw [h3]; exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hr.1) h1) (sub_nonneg.2 h2)) z
      have hsq_eq : ((2 * α : ℝ) : ℂ) • ((Zn m - Zn n) * (Zn m - Zn n)†) =
          Polynomial.aeval S ((Polynomial.X * (qn m - qn n) ^ 2).map (algebraMap ℝ ℂ)) := by
        set Qp := Polynomial.aeval S ((qn m - qn n).map (algebraMap ℝ ℂ))
        have hsub : Zn m - Zn n = Qp * Z₀ := by
          dsimp only [Qp]
          rw [(hZn_poly m).1, (hZn_poly n).1, hZ0_intertwine, hZ0_intertwine, ← sub_mul,
            Polynomial.map_sub, map_sub]
        have hsub_adj : (Zn m - Zn n)† = Z₀† * Qp := by
          rw [hsub, adjoint_mul_eq, aeval_map_real_adjoint hS_adj]
        have hcommQ : Commute Qp S := aeval_map_real_commute S (qn m - qn n)
        rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_pow, map_mul, map_pow,
          Polynomial.aeval_X, sq]
        change ((2 * α : ℝ) : ℂ) • ((Zn m - Zn n) * (Zn m - Zn n)†) = S * (Qp * Qp)
        calc ((2 * α : ℝ) : ℂ) • ((Zn m - Zn n) * (Zn m - Zn n)†)
            = Qp * (((2 * α : ℝ) : ℂ) • (Z₀ * Z₀†)) * Qp := by
                rw [hsub_adj, hsub]; simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
          _ = S * (Qp * Qp) := by rw [hcommQ.eq, mul_assoc]
      rw [Polynomial.map_sub, Polynomial.map_sub, map_sub, map_sub, ← hBn_eq m, ← hBn_eq n,
        ← hsq_eq] at hpos
      rw [sub_apply, sub_apply, inner_sub_left, inner_sub_left, map_sub, map_sub] at hpos
      have hlhs : RCLike.re ⟪(((2 * α : ℝ) : ℂ) • ((Zn m - Zn n) * (Zn m - Zn n)†)) z, z⟫_ℂ =
          2 * α * ‖((Zn m)† - (Zn n)†) z‖ ^ 2 := by
        simp only [smul_apply, mul_apply_eq_comp, inner_smul_left]
        have h1 : ⟪(Zn m - Zn n) (((Zn m - Zn n)†) z), z⟫_ℂ = ⟪((Zn m - Zn n)†) z, ((Zn m - Zn n)†) z⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right (Zn m - Zn n) (((Zn m - Zn n)†) z) z).symm
        rw [h1, map_sub, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp [sq]
      rw [hlhs] at hpos
      simpa [sub_apply, inner_sub_left, map_sub] using (sub_nonneg.1 hpos)
    have hdist_re := hN m hm n hn
    rw [Real.dist_eq] at hdist_re
    have hre_lt : RCLike.re ⟪(Bn m - Bn n) z, z⟫_ℂ < 2 * α * ε ^ 2 := by
      have : RCLike.re ⟪(Bn m - Bn n) z, z⟫_ℂ = RCLike.re ⟪Bn m z, z⟫_ℂ - RCLike.re ⟪Bn n z, z⟫_ℂ := by
        simp [sub_apply, inner_sub_left, map_sub]
      rw [this]; exact (le_abs_self _).trans_lt hdist_re
    rw [dist_eq_norm]
    have hsq_lt : ‖((Zn m)† - (Zn n)†) z‖ ^ 2 < ε ^ 2 := by nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 hsq_lt
  have hZn_bdd : ∀ n z, ‖Zn n z‖ ≤ (2 * α)⁻¹.sqrt * ‖z‖ := fun n z => by
    have h1 := hAn_le1 n z
    have hre : RCLike.re ⟪An n z, z⟫_ℂ = 2 * α * ‖Zn n z‖ ^ 2 := by
      simp only [An, smul_apply, mul_apply_eq_comp, inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp [sq]
    rw [hre, one_mul] at h1
    have hsq : ‖Zn n z‖ ^ 2 ≤ ((2 * α)⁻¹.sqrt * ‖z‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  choose Vfun hVlim using fun z : ℋ => cauchySeq_tendsto_of_complete (hZn_cauchy z)
  choose Vafun hValim using fun z : ℋ => cauchySeq_tendsto_of_complete (hZn_adj_cauchy z)
  let V : ℋ →L[ℂ] ℋ :=
    LinearMap.mkContinuous
      { toFun := Vfun
        map_add' := fun a b => tendsto_nhds_unique (hVlim (a + b))
          (((hVlim a).add (hVlim b)).congr fun n => (map_add (Zn n) a b).symm)
        map_smul' := fun c a => tendsto_nhds_unique (hVlim (c • a))
          (((hVlim a).const_smul c).congr fun n => (map_smul (Zn n) c a).symm) }
      (Real.sqrt (2 * α)⁻¹) fun z =>
        le_of_tendsto (hVlim z).norm (Eventually.of_forall fun n => hZn_bdd n z)
  have hV_adj : ∀ z, Tendsto (fun n => ((Zn n)†) z) atTop (𝓝 ((V†) z)) := fun z => by
    have heq : Vafun z = (V†) z := by
      apply ext_inner_right ℂ; intro w
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h1 : Tendsto (fun n => ⟪((Zn n)†) z, w⟫_ℂ) atTop (𝓝 ⟪Vafun z, w⟫_ℂ) :=
        (hValim z).inner tendsto_const_nhds
      have h2 : Tendsto (fun n => ⟪z, Zn n w⟫_ℂ) atTop (𝓝 ⟪z, V w⟫_ℂ) :=
        tendsto_const_nhds.inner (hVlim w)
      exact tendsto_nhds_unique h1 (h2.congr fun n => (ContinuousLinearMap.adjoint_inner_left (Zn n) w z).symm)
    rw [← heq]; exact hValim z
  have hmul_sot : ∀ (U₁ U₂ : ℕ → ℋ →L[ℂ] ℋ) (L₁ L₂ : ℋ →L[ℂ] ℋ) (C₁ : ℝ),
      (∀ n, ‖U₁ n‖ ≤ C₁) → (∀ z, Tendsto (fun n => U₁ n z) atTop (𝓝 (L₁ z))) →
      (∀ z, Tendsto (fun n => U₂ n z) atTop (𝓝 (L₂ z))) →
      ∀ z, Tendsto (fun n => (U₁ n * U₂ n) z) atTop (𝓝 ((L₁ * L₂) z)) := by
    intro U₁ U₂ L₁ L₂ C₁ hC₁ h1 h2 z
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 (h1 (L₂ z))) (ε / 2) (half_pos hε)
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 (h2 z)) (ε / (2 * (|C₁| + 1))) (by positivity)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hdiff : U₁ n (U₂ n z) - L₁ (L₂ z) = U₁ n (U₂ n z - L₂ z) + (U₁ n (L₂ z) - L₁ (L₂ z)) := by
      rw [map_sub]; abel
    change ‖U₁ n (U₂ n z) - L₁ (L₂ z)‖ < ε
    rw [hdiff]
    have ht1 : ‖U₁ n (U₂ n z - L₂ z)‖ < ε / 2 := by
      have hlt := hN2 n (le_of_max_le_right hn); rw [dist_eq_norm] at hlt
      calc ‖U₁ n (U₂ n z - L₂ z)‖ ≤ ‖U₁ n‖ * ‖U₂ n z - L₂ z‖ := (U₁ n).le_opNorm _
        _ ≤ |C₁| * ‖U₂ n z - L₂ z‖ := mul_le_mul_of_nonneg_right ((hC₁ n).trans (le_abs_self _)) (norm_nonneg _)
        _ ≤ |C₁| * (ε / (2 * (|C₁| + 1))) := mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)
        _ < ε / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [abs_nonneg C₁]
    have ht2 : ‖U₁ n (L₂ z) - L₁ (L₂ z)‖ < ε / 2 := by
      rw [← dist_eq_norm]; exact hN1 n (le_of_max_le_left hn)
    linarith [norm_add_le (U₁ n (U₂ n z - L₂ z)) (U₁ n (L₂ z) - L₁ (L₂ z))]
  have hZn_op_bdd : ∀ n, ‖Zn n‖ ≤ Real.sqrt (2 * α)⁻¹ := fun n =>
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (hZn_bdd n)
  have hZn_adj_bdd : ∀ n, ‖(Zn n)†‖ ≤ Real.sqrt (2 * α)⁻¹ := fun n => by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact hZn_op_bdd n
  refine ⟨V, hVlim, hV_adj, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext; intro z
    have hlim := hmul_sot Zn Zn V V (Real.sqrt (2 * α)⁻¹) hZn_op_bdd hVlim hVlim z
    have h0 : (fun n => (Zn n * Zn n) z) = fun _ => 0 := funext fun n => by rw [(hZn_poly n).2]; rfl
    rw [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · apply ContinuousLinearMap.ext; intro z
    have hlim_trip : Tendsto (fun n => (Zn n * (Zn n)† * Zn n) z) atTop (𝓝 ((V * V† * V) z)) := by
      have h1 := hmul_sot (fun n => (Zn n)†) Zn (V†) V (Real.sqrt (2 * α)⁻¹) hZn_adj_bdd hV_adj hVlim
      have h2 := hmul_sot Zn (fun n => (Zn n)† * Zn n) V (V† * V) (Real.sqrt (2 * α)⁻¹) hZn_op_bdd hVlim h1 z
      simpa only [mul_assoc] using h2
    have hstep_lim : Tendsto (fun n => Zn (n + 1) z) atTop (𝓝 (((3 / 2 : ℂ) • V - (α : ℂ) • (V * V† * V)) z)) := by
      have h1 := ((hVlim z).const_smul (3 / 2 : ℂ)).sub (hlim_trip.const_smul (α : ℂ))
      refine h1.congr fun n => ?_
      have hZ_step : Zn (n + 1) = (3 / 2 : ℂ) • Zn n - (α : ℂ) • (Zn n * (Zn n)† * Zn n) := by
        have hbr_eq : opBracketC (opBracketC (Zn n) ((Zn n)†)) (Zn n) = (2 : ℂ) • (Zn n * (Zn n)† * Zn n) := by
          have hZsq : Zn n * Zn n = 0 := (hZn_poly n).2
          have h1 : (Zn n)† * Zn n * Zn n = 0 := by rw [mul_assoc, hZsq, mul_zero]
          have h2 : Zn n * Zn n * (Zn n)† = 0 := by rw [hZsq, zero_mul]
          calc opBracketC (opBracketC (Zn n) ((Zn n)†)) (Zn n)
              = Zn n * (Zn n)† * Zn n - (Zn n)† * Zn n * Zn n - (Zn n * Zn n * (Zn n)† - Zn n * (Zn n)† * Zn n) := by
                simp only [opBracketC]; noncomm_ring
            _ = (2 : ℂ) • (Zn n * (Zn n)† * Zn n) := by rw [h1, h2, sub_zero, zero_sub, sub_neg_eq_add, two_smul]
        change (3 / 2 : ℂ) • Zn n - ((α / 2 : ℝ) : ℂ) • opBracketC (opBracketC (Zn n) ((Zn n)†)) (Zn n) = _
        rw [hbr_eq, smul_smul]; congr 1; push_cast; ring
      rw [hZ_step]; rfl
    have hlim_shift : Tendsto (fun n => Zn (n + 1) z) atTop (𝓝 (V z)) :=
      (hVlim z).comp (tendsto_add_atTop_nat 1)
    have hEq := tendsto_nhds_unique hlim_shift hstep_lim
    simp only [sub_apply, smul_apply] at hEq
    have hmul2 := congrArg (fun q : ℋ => (2 : ℂ) • q) hEq
    simp only [smul_sub, smul_smul] at hmul2
    have h23 : (2 : ℂ) * (3 / 2 : ℂ) = 3 := by ring
    rw [h23] at hmul2
    change (((2 * α : ℝ) : ℂ) • (V * V† * V) z) = V z
    have h2a : ((2 * α : ℝ) : ℂ) = (2 : ℂ) * (α : ℂ) := by push_cast; rfl
    rw [h2a]
    have hsub := congrArg (fun q : ℋ => (3 : ℂ) • V z - q) hmul2
    simp only [sub_sub_cancel] at hsub
    have h32 : (3 : ℂ) • V z - (2 : ℂ) • V z = V z := by module
    rw [h32] at hsub; exact hsub.symm
  · intro z
    have hge : ∀ n, ‖Z₀ z‖ ≤ ‖Zn n z‖ := fun n => by
      have hmono : RCLike.re ⟪An 0 z, z⟫_ℂ ≤ RCLike.re ⟪An n z, z⟫_ℂ := by
        induction n with
        | zero => exact le_rfl
        | succ k ih => exact ih.trans (hAn_mono k z)
      have hre : ∀ k, RCLike.re ⟪An k z, z⟫_ℂ = 2 * α * ‖Zn k z‖ ^ 2 := fun k => by
        simp only [An, smul_apply, mul_apply_eq_comp, inner_smul_left,
          ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp [sq]
      rw [hre 0, hre n] at hmono
      change 2 * α * ‖Z₀ z‖ ^ 2 ≤ 2 * α * ‖Zn n z‖ ^ 2 at hmono
      have hsq : ‖Z₀ z‖ ^ 2 ≤ ‖Zn n z‖ ^ 2 := by nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    exact ge_of_tendsto (hVlim z).norm (Eventually.of_forall hge)

set_option maxHeartbeats 800000 in
/-- **Lie Newton–Schulz SOT* limit (used in both Theorem A6.1(2) and Theorem B3(3) terminal stage):**
Given a WOT-closed real Lie subalgebra `k ⊆ so(H)`, a scale `α > 0`, and `X₀, Y₀ ∈ k` whose
complex combination `Z₀ := (1/2) (opC X₀ - i opC Y₀)` satisfies `Z₀² = 0` and
`2 α ‖Z₀‖² ≤ 1`, the real Lie Newton–Schulz iteration
`X_{n+1} = (3/2) X_n + (α / 4) [[X_n, Y_n], Y_n]`, `Y_{n+1} = (3/2) Y_n + (α / 4) [[Y_n, X_n], X_n]`
stays in `k` and converges in SOT* to `(X_∞, Y_∞) ∈ k × k` whose complex combination
`V := (1/2)(opC X_∞ - i opC Y_∞)` satisfies `V² = 0`, `2 α V V† V = V`, and `∀ v, ‖Z₀ v‖ ≤ ‖V v‖`. -/
theorem lieNewtonSchulz_sot_limit
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    {k : Set (H →L[ℝ] H)} (hk_lie : IsNormClosedLieSubalgebra k)
    (hk_wot : IsWOTClosed k) (hk_skew : ∀ S ∈ k, S† = -S)
    {α : ℝ} (hα : 0 < α)
    {X₀ Y₀ : H →L[ℝ] H} (hX₀ : X₀ ∈ k) (hY₀ : Y₀ ∈ k)
    (hZ₀_sq : ((1 / 2 : ℂ) • (Hc.opC X₀ - Complex.I • Hc.opC Y₀)) *
        ((1 / 2 : ℂ) • (Hc.opC X₀ - Complex.I • Hc.opC Y₀)) = 0)
    (hZ₀_norm : 2 * α * ‖(1 / 2 : ℂ) • (Hc.opC X₀ - Complex.I • Hc.opC Y₀)‖ ^ 2 ≤ 1) :
    ∃ Xinf Yinf : H →L[ℝ] H, Xinf ∈ k ∧ Yinf ∈ k ∧
      let V : Hc H →L[ℂ] Hc H := (1 / 2 : ℂ) • (Hc.opC Xinf - Complex.I • Hc.opC Yinf)
      V * V = 0 ∧
      ((2 * α : ℝ) : ℂ) • (V * V† * V) = V ∧
      ∀ z : Hc H, ‖((1 / 2 : ℂ) • (Hc.opC X₀ - Complex.I • Hc.opC Y₀)) z‖ ≤ ‖V z‖ := by
  -- Define the real Lie recursion `(Xn, Yn)` inside `k`!
  let step : (H →L[ℝ] H) × (H →L[ℝ] H) → (H →L[ℝ] H) × (H →L[ℝ] H) := fun p =>
    ((3 / 2 : ℝ) • p.1 + (α / 4 : ℝ) • opBracket (opBracket p.1 p.2) p.2,
     (3 / 2 : ℝ) • p.2 + (α / 4 : ℝ) • opBracket (opBracket p.2 p.1) p.1)
  let seq : ℕ → (H →L[ℝ] H) × (H →L[ℝ] H) := Nat.rec (X₀, Y₀) fun _ p => step p
  let Xn (n : ℕ) : H →L[ℝ] H := (seq n).1
  let Yn (n : ℕ) : H →L[ℝ] H := (seq n).2
  have hXY_k : ∀ n, Xn n ∈ k ∧ Yn n ∈ k := fun n => by
    induction n with
    | zero => exact ⟨hX₀, hY₀⟩
    | succ n ih =>
      exact ⟨hk_lie.2.2.1 _ (hk_lie.2.2.2.1 _ _ ih.1) _
              (hk_lie.2.2.2.1 _ _ (hk_lie.2.2.2.2 _ (hk_lie.2.2.2.2 _ ih.1 _ ih.2) _ ih.2)),
             hk_lie.2.2.1 _ (hk_lie.2.2.2.1 _ _ ih.2) _
              (hk_lie.2.2.2.1 _ _ (hk_lie.2.2.2.2 _ (hk_lie.2.2.2.2 _ ih.2 _ ih.1) _ ih.1))⟩
  let Zn (n : ℕ) : Hc H →L[ℂ] Hc H := (1 / 2 : ℂ) • (Hc.opC (Xn n) - Complex.I • Hc.opC (Yn n))
  have hXn_eq : ∀ n, Hc.opC (Xn n) = Zn n - (Zn n)† := fun n => by
    have hXsk : (Hc.opC (Xn n))† = -Hc.opC (Xn n) := by rw [Hc.opC_adjoint, hk_skew _ (hXY_k n).1]; ext z <;> simp [Hc.opC]
    have hYsk : (Hc.opC (Yn n))† = -Hc.opC (Yn n) := by rw [Hc.opC_adjoint, hk_skew _ (hXY_k n).2]; ext z <;> simp [Hc.opC]
    have hZadj : (Zn n)† = (1 / 2 : ℂ) • (-Hc.opC (Xn n) - Complex.I • Hc.opC (Yn n)) := by
      have h12 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
      simp only [Zn, map_smulₛₗ, map_sub, h12, Complex.conj_I, hXsk, hYsk, neg_smul, smul_neg,
        neg_neg]
    rw [hZadj]; ext1 z; simp only [Zn, sub_apply, smul_apply, neg_apply, ← smul_sub]
    have : (1 / 2 : ℂ) • ((Hc.opC (Xn n) z - Complex.I • Hc.opC (Yn n) z) -
        (-(Hc.opC (Xn n) z) - Complex.I • Hc.opC (Yn n) z)) = Hc.opC (Xn n) z := by module
    exact this.symm
  have hYn_eq : ∀ n, Hc.opC (Yn n) = Complex.I • (Zn n + (Zn n)†) := fun n => by
    have hXsk : (Hc.opC (Xn n))† = -Hc.opC (Xn n) := by rw [Hc.opC_adjoint, hk_skew _ (hXY_k n).1]; ext z <;> simp [Hc.opC]
    have hYsk : (Hc.opC (Yn n))† = -Hc.opC (Yn n) := by rw [Hc.opC_adjoint, hk_skew _ (hXY_k n).2]; ext z <;> simp [Hc.opC]
    have hZadj : (Zn n)† = (1 / 2 : ℂ) • (-Hc.opC (Xn n) - Complex.I • Hc.opC (Yn n)) := by
      have h12 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
      simp only [Zn, map_smulₛₗ, map_sub, h12, Complex.conj_I, hXsk, hYsk, neg_smul, smul_neg,
        neg_neg]
    rw [hZadj]; ext1 z; simp only [Zn, add_apply, sub_apply, smul_apply, neg_apply]
    have : Complex.I • ((1 / 2 : ℂ) • (Hc.opC (Xn n) z - Complex.I • Hc.opC (Yn n) z) +
        (1 / 2 : ℂ) • (-(Hc.opC (Xn n) z) - Complex.I • Hc.opC (Yn n) z)) = Hc.opC (Yn n) z := by
      rw [← smul_add, smul_smul, show Complex.I * (1 / 2 : ℂ) = (1 / 2 : ℂ) * Complex.I by ring]
      have h1 : (Hc.opC (Xn n) z - Complex.I • Hc.opC (Yn n) z) +
          (-(Hc.opC (Xn n) z) - Complex.I • Hc.opC (Yn n) z) = ((-2 : ℂ) * Complex.I) • Hc.opC (Yn n) z := by
        module
      rw [h1, smul_smul]
      have hcoeff : ((1 / 2 : ℂ) * Complex.I) * ((-2 : ℂ) * Complex.I) = 1 := by
        calc _ = (-1 : ℂ) * (Complex.I * Complex.I) := by ring
          _ = 1 := by rw [Complex.I_mul_I]; ring
      rw [hcoeff, one_smul]
    exact this.symm
  have hZn_rec : ∀ n : ℕ, Zn (n + 1) = (3 / 2 : ℂ) • Zn n -
      ((α / 2 : ℝ) : ℂ) • (opBracketC (opBracketC (Zn n) ((Zn n)†)) (Zn n)) := fun n => by
    -- Direct algebraic expansion from `step` and `hXn_eq`/`hYn_eq`!
    have hX1 : Hc.opC (Xn (n + 1)) = (3 / 2 : ℂ) • Hc.opC (Xn n) +
        ((α / 4 : ℝ) : ℂ) • opBracketC (opBracketC (Hc.opC (Xn n)) (Hc.opC (Yn n))) (Hc.opC (Yn n)) := by
      change Hc.opC ((3 / 2 : ℝ) • Xn n + (α / 4 : ℝ) • opBracket (opBracket (Xn n) (Yn n)) (Yn n)) = _
      have hopC_br : ∀ A B : H →L[ℝ] H, Hc.opC (opBracket A B) = opBracketC (Hc.opC A) (Hc.opC B) := fun A B => by
        ext z <;> simp [opBracket, opBracketC, Hc.opC]
      rw [Hc.opC_add, Hc.opC_smul, Hc.opC_smul, hopC_br, hopC_br]; push_cast; rfl
    have hY1 : Hc.opC (Yn (n + 1)) = (3 / 2 : ℂ) • Hc.opC (Yn n) +
        ((α / 4 : ℝ) : ℂ) • opBracketC (opBracketC (Hc.opC (Yn n)) (Hc.opC (Xn n))) (Hc.opC (Xn n)) := by
      change Hc.opC ((3 / 2 : ℝ) • Yn n + (α / 4 : ℝ) • opBracket (opBracket (Yn n) (Xn n)) (Xn n)) = _
      have hopC_br : ∀ A B : H →L[ℝ] H, Hc.opC (opBracket A B) = opBracketC (Hc.opC A) (Hc.opC B) := fun A B => by
        ext z <;> simp [opBracket, opBracketC, Hc.opC]
      rw [Hc.opC_add, Hc.opC_smul, Hc.opC_smul, hopC_br, hopC_br]; push_cast; rfl
    change (1 / 2 : ℂ) • (Hc.opC (Xn (n + 1)) - Complex.I • Hc.opC (Yn (n + 1))) = _
    rw [hX1, hY1, hXn_eq n, hYn_eq n]
    set Z := Zn n; set Zs := (Zn n)†
    have hXY_br : opBracketC (Z - Zs) (Complex.I • (Z + Zs)) = (2 * Complex.I) • opBracketC Z Zs := by
      simp only [opBracketC, mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub, add_mul, mul_add]
      ext1 z; simp only [sub_apply, add_apply, smul_apply]; module
    have hYX_br : opBracketC (Complex.I • (Z + Zs)) (Z - Zs) = (-2 * Complex.I) • opBracketC Z Zs := by
      have : opBracketC (Complex.I • (Z + Zs)) (Z - Zs) = -opBracketC (Z - Zs) (Complex.I • (Z + Zs)) := by simp [opBracketC]
      rw [this, hXY_br, ← neg_smul]; congr 1; ring
    rw [hXY_br, hYX_br]
    set B := opBracketC Z Zs
    have h1 : opBracketC ((2 * Complex.I) • B) (Complex.I • (Z + Zs)) = (-2 : ℂ) • (opBracketC B Z + opBracketC B Zs) := by
      simp only [opBracketC, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, smul_add, smul_smul]
      have hI : (2 * Complex.I) * Complex.I = -2 := by rw [mul_assoc, Complex.I_mul_I]; ring
      have hI2 : Complex.I * (2 * Complex.I) = -2 := by rw [mul_comm Complex.I, mul_assoc, Complex.I_mul_I]; ring
      rw [hI, hI2]; ext1 z; simp only [add_apply, sub_apply, smul_apply]; module
    have h2 : opBracketC ((-2 * Complex.I) • B) (Z - Zs) = (-2 * Complex.I) • (opBracketC B Z - opBracketC B Zs) := by
      simp only [opBracketC, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul]
      ext1 z; simp only [sub_apply, smul_apply]; module
    rw [h1, h2]
    ext1 z
    simp only [add_apply, sub_apply, smul_apply, Complex.ofReal_div, Complex.ofReal_ofNat,
      smul_add, smul_sub, smul_smul]
    have c1 : (1 / 2 : ℂ) * (3 / 2) = 3 / 4 := by ring
    have c2 : (1 / 2 : ℂ) * ((α : ℂ) / 4 * -2) = -((α : ℂ) / 4) := by ring
    have c3 : (1 / 2 : ℂ) * (Complex.I * ((3 / 2 : ℂ) * Complex.I)) = -(3 / 4 : ℂ) := by
      have h : (1 / 2 : ℂ) * (Complex.I * ((3 / 2 : ℂ) * Complex.I)) = (3 / 4 : ℂ) * (Complex.I * Complex.I) := by ring
      rw [h, Complex.I_mul_I]; ring
    have c4 : (1 / 2 : ℂ) * (Complex.I * ((α : ℂ) / 4 * (-2 * Complex.I))) = (α : ℂ) / 4 := by
      have h : (1 / 2 : ℂ) * (Complex.I * ((α : ℂ) / 4 * (-2 * Complex.I))) = -((α : ℂ) / 4) * (Complex.I * Complex.I) := by ring
      rw [h, Complex.I_mul_I]; ring
    rw [c1, c2, c3, c4]; module
  have hZn_iter : ∀ n, Zn n = lieNSIter α ((1 / 2 : ℂ) • (Hc.opC X₀ - Complex.I • Hc.opC Y₀)) n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [hZn_rec n, ih]; rfl
  obtain ⟨V, hVlim_iter, hV_adj_iter, hV_sq, hV_trip, hV_ge⟩ :=
    lieNewtonSchulz_sot_limit_complex hSpec hα hZ₀_sq hZ₀_norm
  have hVlim : ∀ z, Tendsto (fun n => Zn n z) atTop (𝓝 (V z)) := fun z =>
    (hVlim_iter z).congr fun n => by rw [← hZn_iter n]
  have hV_adj : ∀ z, Tendsto (fun n => ((Zn n)†) z) atTop (𝓝 ((V†) z)) := fun z =>
    (hV_adj_iter z).congr fun n => by rw [← hZn_iter n]
  have hXn_lim : ∀ x : H, Tendsto (fun n => Xn n x) atTop (𝓝 ((V ⟨x, 0⟩ - (V†) ⟨x, 0⟩).re)) := fun x => by
    have h1 := (hVlim ⟨x, 0⟩).sub (hV_adj ⟨x, 0⟩)
    have hre_cont : Continuous fun q : Hc H => q.re :=
      Metric.continuous_iff.2 fun q ε hε => ⟨ε, hε, fun p hp => by
        rw [dist_eq_norm] at hp ⊢
        have := Hc.norm_sq_eq (p - q)
        exact (by nlinarith [norm_nonneg (p - q), norm_nonneg (p - q).re, sq_nonneg ‖(p - q).im‖] : ‖(p - q).re‖ ≤ ‖p - q‖).trans_lt hp⟩
    have h2 := (hre_cont.tendsto _).comp h1
    refine h2.congr fun n => ?_
    change ((Zn n - (Zn n)†) ⟨x, 0⟩).re = Xn n x
    rw [← hXn_eq n]; rfl
  have hYn_lim : ∀ x : H, Tendsto (fun n => Yn n x) atTop (𝓝 ((Complex.I • (V ⟨x, 0⟩ + (V†) ⟨x, 0⟩)).re)) := fun x => by
    have h1 := ((hVlim ⟨x, 0⟩).add (hV_adj ⟨x, 0⟩)).const_smul Complex.I
    have hre_cont : Continuous fun q : Hc H => q.re :=
      Metric.continuous_iff.2 fun q ε hε => ⟨ε, hε, fun p hp => by
        rw [dist_eq_norm] at hp ⊢
        have := Hc.norm_sq_eq (p - q)
        exact (by nlinarith [norm_nonneg (p - q), norm_nonneg (p - q).re, sq_nonneg ‖(p - q).im‖] : ‖(p - q).re‖ ≤ ‖p - q‖).trans_lt hp⟩
    have h2 := (hre_cont.tendsto _).comp h1
    refine h2.congr fun n => ?_
    change ((Complex.I • (Zn n + (Zn n)†)) ⟨x, 0⟩).re = Yn n x
    rw [← hYn_eq n]; rfl
  let Xinf : H →L[ℝ] H :=
    LinearMap.mkContinuous
      { toFun := fun x => (V ⟨x, 0⟩ - (V†) ⟨x, 0⟩).re
        map_add' := fun a b => tendsto_nhds_unique (hXn_lim (a + b))
          (((hXn_lim a).add (hXn_lim b)).congr fun n => (map_add (Xn n) a b).symm)
        map_smul' := fun c a => tendsto_nhds_unique (hXn_lim (c • a))
          (((hXn_lim a).const_smul c).congr fun n => (map_smul (Xn n) c a).symm) }
      ‖V - V†‖ fun x => by
        have hre : ‖(V ⟨x, 0⟩ - (V†) ⟨x, 0⟩).re‖ ≤ ‖(V - V†) ⟨x, 0⟩‖ := by
          have hsq := Hc.norm_sq_eq ((V - V†) ⟨x, 0⟩)
          have : ‖((V - V†) ⟨x, 0⟩).re‖ ^ 2 ≤ ‖(V - V†) ⟨x, 0⟩‖ ^ 2 := by
            nlinarith [sq_nonneg ‖((V - V†) ⟨x, 0⟩).im‖]
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
        have hx : ‖(⟨x, 0⟩ : Hc H)‖ = ‖x‖ := by
          have hsq := Hc.norm_sq_eq (⟨x, 0⟩ : Hc H); simp at hsq
          nlinarith [norm_nonneg (⟨x, 0⟩ : Hc H), norm_nonneg x]
        exact hre.trans (((V - V†).le_opNorm ⟨x, 0⟩).trans (by rw [hx]))
  let Yinf : H →L[ℝ] H :=
    LinearMap.mkContinuous
      { toFun := fun x => (Complex.I • (V ⟨x, 0⟩ + (V†) ⟨x, 0⟩)).re
        map_add' := fun a b => tendsto_nhds_unique (hYn_lim (a + b))
          (((hYn_lim a).add (hYn_lim b)).congr fun n => (map_add (Yn n) a b).symm)
        map_smul' := fun c a => tendsto_nhds_unique (hYn_lim (c • a))
          (((hYn_lim a).const_smul c).congr fun n => (map_smul (Yn n) c a).symm) }
      ‖V + V†‖ fun x => by
        have hre : ‖(Complex.I • (V ⟨x, 0⟩ + (V†) ⟨x, 0⟩)).re‖ ≤ ‖(V + V†) ⟨x, 0⟩‖ := by
          have hsq := Hc.norm_sq_eq (Complex.I • (V + V†) ⟨x, 0⟩)
          have hni : ‖Complex.I • (V + V†) ⟨x, 0⟩‖ = ‖(V + V†) ⟨x, 0⟩‖ := by
            rw [norm_smul, Complex.norm_I, one_mul]
          have : ‖(Complex.I • (V + V†) ⟨x, 0⟩).re‖ ^ 2 ≤ ‖(V + V†) ⟨x, 0⟩‖ ^ 2 := by
            rw [← hni]; nlinarith [sq_nonneg ‖(Complex.I • (V + V†) ⟨x, 0⟩).im‖]
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
        have hx : ‖(⟨x, 0⟩ : Hc H)‖ = ‖x‖ := by
          have hsq := Hc.norm_sq_eq (⟨x, 0⟩ : Hc H); simp at hsq
          nlinarith [norm_nonneg (⟨x, 0⟩ : Hc H), norm_nonneg x]
        exact hre.trans (((V + V†).le_opNorm ⟨x, 0⟩).trans (by rw [hx]))
  have hXinf_k : Xinf ∈ k := by
    have hlim : Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (Xn n)) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM Xinf)) :=
      ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto.2 fun x f =>
        (f.continuous.tendsto (Xinf x)).comp (hXn_lim x)
    obtain ⟨S, hS, hSeq⟩ := hk_wot.mem_of_tendsto hlim
      (Eventually.of_forall fun n => ⟨Xn n, (hXY_k n).1, rfl⟩)
    have hEq : S = Xinf := congrArg ContinuousLinearMapWOT.toCLM hSeq
    rwa [← hEq]
  have hYinf_k : Yinf ∈ k := by
    have hlim : Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (Yn n)) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM Yinf)) :=
      ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto.2 fun x f =>
        (f.continuous.tendsto (Yinf x)).comp (hYn_lim x)
    obtain ⟨S, hS, hSeq⟩ := hk_wot.mem_of_tendsto hlim
      (Eventually.of_forall fun n => ⟨Yn n, (hXY_k n).2, rfl⟩)
    have hEq : S = Yinf := congrArg ContinuousLinearMapWOT.toCLM hSeq
    rwa [← hEq]
  -- Identify `V = (1/2)(opC Xinf - i opC Yinf)`!
  have hV_eq : (1 / 2 : ℂ) • (Hc.opC Xinf - Complex.I • Hc.opC Yinf) = V := by
    apply ContinuousLinearMap.ext; intro z
    have hX_sot : Tendsto (fun n => Hc.opC (Xn n) z) atTop (𝓝 (Hc.opC Xinf z)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 (hXn_lim z.re)) (ε / 2) (half_pos hε)
      obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 (hXn_lim z.im)) (ε / 2) (half_pos hε)
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have h1 : ‖Xn n z.re - Xinf z.re‖ < ε / 2 := by rw [← dist_eq_norm]; exact hN1 n (le_of_max_le_left hn)
      have h2 : ‖Xn n z.im - Xinf z.im‖ < ε / 2 := by rw [← dist_eq_norm]; exact hN2 n (le_of_max_le_right hn)
      rw [dist_eq_norm]
      have hsq : ‖Hc.opC (Xn n) z - Hc.opC Xinf z‖ ^ 2 = ‖Xn n z.re - Xinf z.re‖ ^ 2 + ‖Xn n z.im - Xinf z.im‖ ^ 2 :=
        Hc.norm_sq_eq _
      nlinarith [norm_nonneg (Hc.opC (Xn n) z - Hc.opC Xinf z), norm_nonneg (Xn n z.re - Xinf z.re),
        norm_nonneg (Xn n z.im - Xinf z.im)]
    have hY_sot : Tendsto (fun n => Hc.opC (Yn n) z) atTop (𝓝 (Hc.opC Yinf z)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 (hYn_lim z.re)) (ε / 2) (half_pos hε)
      obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 (hYn_lim z.im)) (ε / 2) (half_pos hε)
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have h1 : ‖Yn n z.re - Yinf z.re‖ < ε / 2 := by rw [← dist_eq_norm]; exact hN1 n (le_of_max_le_left hn)
      have h2 : ‖Yn n z.im - Yinf z.im‖ < ε / 2 := by rw [← dist_eq_norm]; exact hN2 n (le_of_max_le_right hn)
      rw [dist_eq_norm]
      have hsq : ‖Hc.opC (Yn n) z - Hc.opC Yinf z‖ ^ 2 = ‖Yn n z.re - Yinf z.re‖ ^ 2 + ‖Yn n z.im - Yinf z.im‖ ^ 2 :=
        Hc.norm_sq_eq _
      nlinarith [norm_nonneg (Hc.opC (Yn n) z - Hc.opC Yinf z), norm_nonneg (Yn n z.re - Yinf z.re),
        norm_nonneg (Yn n z.im - Yinf z.im)]
    have hcomb := (hX_sot.sub (hY_sot.const_smul Complex.I)).const_smul (1 / 2 : ℂ)
    exact tendsto_nhds_unique hcomb (hVlim z)
  exact ⟨Xinf, Yinf, hXinf_k, hYinf_k,
    by rw [hV_eq]; exact hV_sq,
    by rw [hV_eq]; exact hV_trip,
    by rw [hV_eq]; exact hV_ge⟩

end LieNewtonSchulz

section FourierBandFilter

/-- For r > 0, the triangular hat function `Λ_r(ω) = max(0, 1 - |ω| / r)` supported on `[-r, r]`. -/
noncomputable def triHat (r ω : ℝ) : ℝ := max 0 (1 - |ω| / r)

/-- For r > 0, the explicit Fejér kernel `fejerKernel r t = (1 - cos (r t)) / (π r t²)` (`r / (2π)` at `t = 0`),
real-valued, even, nonnegative, `L¹(ℝ)`, with Fourier transform `triHat r`. -/
noncomputable def fejerKernel (r t : ℝ) : ℝ :=
  if t = 0 then r / (2 * Real.pi) else (1 - Real.cos (r * t)) / (Real.pi * r * t ^ 2)

theorem fejerKernel_nonneg {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 ≤ fejerKernel r t := by
  unfold fejerKernel; split_ifs
  · positivity
  · exact div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (by positivity)

theorem fejerKernel_le {r : ℝ} (hr : 0 < r) (t : ℝ) : fejerKernel r t ≤ r / (2 * Real.pi) := by
  unfold fejerKernel; split_ifs with ht
  · exact le_rfl
  · -- `1 - cos u = 2 sin²(u/2) ≤ u² / 2`!
    have hcos : 1 - Real.cos (r * t) ≤ (r * t) ^ 2 / 2 := by
      have h1 : 1 - Real.cos (r * t) = 2 * Real.sin (r * t / 2) ^ 2 := by
        have := Real.cos_two_mul' (r * t / 2)
        have hsin : Real.sin (r * t / 2) ^ 2 + Real.cos (r * t / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
        have h2 : 2 * (r * t / 2) = r * t := by ring
        rw [h2] at this; linarith
      rw [h1]
      have hsin_le : |Real.sin (r * t / 2)| ≤ |r * t / 2| := Real.abs_sin_le_abs
      have hsq : Real.sin (r * t / 2) ^ 2 ≤ (r * t / 2) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hsin_le 2; rwa [sq_abs, sq_abs] at this
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]

theorem fejerKernel_le_inv_sq {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ≠ 0) :
    fejerKernel r t ≤ 2 / (Real.pi * r * t ^ 2) := by
  unfold fejerKernel; rw [ite_eq_right ht]
  exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (r * t)]) (by positivity)

theorem continuous_fejerKernel {r : ℝ} (hr : 0 < r) : Continuous (fejerKernel r) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [← continuousWithinAt_compl_self]
    show Tendsto (fejerKernel r) (𝓝[≠] (0 : ℝ)) (𝓝 (fejerKernel r 0))
    have hsin : Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simpa [slope_def_field, Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using hd
    have hscale : Tendsto (fun s : ℝ => r * s / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Continuous (fun s : ℝ => r * s / 2) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact div_ne_zero (mul_ne_zero hr.ne' hs) two_ne_zero
    have hlim : Tendsto (fun s : ℝ => (r / (2 * Real.pi)) * (Real.sin (r * s / 2) / (r * s / 2)) ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (fejerKernel r 0)) := by
      have h1 := ((hsin.comp hscale).pow 2).const_mul (r / (2 * Real.pi))
      simpa [fejerKernel, one_pow, mul_one] using h1
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [fejerKernel, ite_eq_right hs]
    have hcos : 1 - Real.cos (r * s) = 2 * Real.sin (r * s / 2) ^ 2 := by
      have h1 := Real.cos_two_mul' (r * s / 2)
      have h2 := Real.sin_sq_add_cos_sq (r * s / 2)
      rw [show 2 * (r * s / 2) = r * s by ring] at h1
      linarith
    rw [hcos]
    have hrs : r * s ≠ 0 := mul_ne_zero hr.ne' hs
    field_simp [Real.pi_ne_zero, hr.ne', hs, hrs]
  · have hopen : IsOpen ({s : ℝ | s ≠ 0}) := isOpen_ne
    have hcont_on : ContinuousOn (fun s : ℝ => (1 - Real.cos (r * s)) / (Real.pi * r * s ^ 2)) {s | s ≠ 0} := by
      refine ContinuousOn.div ?_ ?_ (fun s hs =>
        mul_ne_zero (mul_ne_zero Real.pi_ne_zero hr.ne') (pow_ne_zero 2 hs))
      · exact continuousOn_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
      · exact (continuous_const.mul (continuous_pow 2)).continuousOn
    refine (hcont_on.continuousAt (hopen.mem_nhds ht)).congr ?_
    filter_upwards [hopen.mem_nhds ht] with s hs
    simp [fejerKernel, hs]

theorem integrable_fejerKernel {r : ℝ} (hr : 0 < r) : Integrable (fejerKernel r) volume := by
  set C : ℝ := 2 * (r / (2 * Real.pi)) + 4 / (Real.pi * r)
  have hdom : Integrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul C
  refine hdom.mono' (continuous_fejerKernel hr).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (fejerKernel_nonneg hr t)]
  by_cases ht : |t| ≤ 1
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.1 ht]
    have hinv : (1 / 2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
    have hC1 : 2 * (r / (2 * Real.pi)) ≤ C := by dsimp [C]; linarith [show 0 < 4 / (Real.pi * r) by positivity]
    calc fejerKernel r t ≤ r / (2 * Real.pi) := fejerKernel_le hr t
      _ = (2 * (r / (2 * Real.pi))) * (1 / 2) := by ring
      _ ≤ C * (1 + t ^ 2)⁻¹ := mul_le_mul hC1 hinv (by positivity) (by dsimp [C]; positivity)
  · push Not at ht
    have ht0 : t ≠ 0 := by intro h; subst h; simp at ht; linarith
    have ht2 : 1 ≤ t ^ 2 := by
      rcases le_or_gt 0 t with h | h
      · rw [abs_of_nonneg h] at ht; nlinarith
      · rw [abs_of_neg h] at ht; nlinarith
    have hinv : (2 * t ^ 2)⁻¹ ≤ (1 + t ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have hC2 : 4 / (Real.pi * r) ≤ C := by dsimp [C]; linarith [show 0 < 2 * (r / (2 * Real.pi)) by positivity]
    calc fejerKernel r t ≤ 2 / (Real.pi * r * t ^ 2) := fejerKernel_le_inv_sq hr ht0
      _ = (4 / (Real.pi * r)) * (2 * t ^ 2)⁻¹ := by ring
      _ ≤ C * (1 + t ^ 2)⁻¹ := mul_le_mul hC2 hinv (by positivity) (by dsimp [C]; positivity)

/-- Inverse Fourier transform on `ℝ` as an explicit exponential integral (form used below). -/
private theorem fourierInv_real_eq_exp_A (f : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ f t = ∫ w : ℝ, Complex.exp (2 * Real.pi * Complex.I * (w * t : ℝ)) • f w := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  try dsimp only
  congr 2
  push_cast
  ring

/-- Inverse Fourier transform on `ℝ` as an explicit exponential integral (second form). -/
private theorem fourierInv_real_eq_exp_B (f : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ f t = ∫ w : ℝ, Complex.exp (2 * Real.pi * (t : ℂ) * (w : ℂ) * Complex.I) • f w := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  try dsimp only
  congr 2
  push_cast
  ring

/-- Explicit Fourier transform of `fejerKernel r`: `fourierReal (fejerKernel r) ω = triHat r ω`. -/
theorem fourierReal_fejerKernel {r : ℝ} (hr : 0 < r) (ω : ℝ) :
    fourierReal (fejerKernel r) ω = (triHat r ω : ℂ) := by
  -- Compute `Real.fourierIntegralInv (fun w => (triHat r (-2π w) : ℂ)) t = (fejerKernel r t : ℂ)` via FTC,
  -- then apply `Real.fourier_fourierInv_eq`!
  let g : ℝ → ℂ := fun w => (triHat r (2 * Real.pi * w) : ℂ)
  have hg_cont : Continuous g := by
    refine Complex.continuous_ofReal.comp ?_
    unfold triHat; fun_prop
  have hg_supp : ∀ w : ℝ, |w| ≥ r / (2 * Real.pi) → g w = 0 := fun w hw => by
    have hge : 1 ≤ |2 * Real.pi * w| / r := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), le_div_iff₀ hr]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 hw; linarith
    have hge' : 1 ≤ 2 * Real.pi * |w| / r := by
      rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hge
    simp [g, triHat, hge']
  have hg_int : Integrable g volume := by
    refine hg_cont.integrable_of_hasCompactSupport ?_
    rw [hasCompactSupport_iff_eventuallyEq]
    have hbdd : IsCompact (Set.Icc (-(r / (2 * Real.pi))) (r / (2 * Real.pi))) := isCompact_Icc
    rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨(Set.Icc (-(r / (2 * Real.pi))) (r / (2 * Real.pi)))ᶜ,
      hbdd.compl_mem_coclosedCompact_of_isClosed isClosed_Icc, fun w hw => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hw
    apply hg_supp w
    rcases hw with h | h
    · rw [abs_of_neg (by linarith [show 0 < r / (2 * Real.pi) by positivity])]; linarith
    · rw [abs_of_pos (by linarith [show 0 < r / (2 * Real.pi) by positivity])]; linarith
  -- Compute `𝓕⁻ g t = fejerKernel r t` explicitly for every `t : ℝ`!
  have hfinv : ∀ t : ℝ, 𝓕⁻ g t = (fejerKernel r t : ℂ) := by
    intro t
    rw [fourierInv_real_eq_exp_A]
    set L : ℝ := r / (2 * Real.pi)
    have hLpos : 0 < L := by positivity
    have hsplit : ∫ w : ℝ, Complex.exp (2 * Real.pi * Complex.I * (w * t : ℝ)) • g w =
        ∫ w in (-L)..L, Complex.exp (2 * Real.pi * Complex.I * (w * t : ℝ)) • g w := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
      have habs : L ≤ |w| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hw
        rcases hw with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [hg_supp w habs, smul_zero]
    rw [hsplit]
    have hcont_integrand : Continuous fun w : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (w * t : ℝ)) • g w :=
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).smul hg_cont
    have hadd : (∫ w in (-L)..L, Complex.exp (2 * Real.pi * Complex.I * (w * t : ℝ)) • g w) =
        (∫ w in (-L)..0, Complex.exp (2 * Real.pi * Complex.I * (w * t : ℝ)) • g w) +
        (∫ w in (0 : ℝ)..L, Complex.exp (2 * Real.pi * Complex.I * (w * t : ℝ)) • g w) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_integrand.intervalIntegrable _ _) (hcont_integrand.intervalIntegrable _ _)).symm
    rw [hadd]
    have hg_pos : ∀ w ∈ Set.uIcc (0 : ℝ) L, g w = ((1 - w / L : ℝ) : ℂ) := fun w hw => by
      rw [Set.uIcc_of_le hLpos.le] at hw
      have hdiv : |2 * Real.pi * w| / r = w / L := by
        rw [abs_of_nonneg (by nlinarith [Real.pi_pos, hw.1])]
        dsimp [L]; field_simp [Real.pi_ne_zero, hr.ne']
      have hle1 : w / L ≤ 1 := (div_le_one hLpos).2 hw.2
      simp only [g, triHat, hdiv, max_eq_right (sub_nonneg.2 hle1)]
    have hg_neg : ∀ w ∈ Set.uIcc (-L) (0 : ℝ), g w = ((1 + w / L : ℝ) : ℂ) := fun w hw => by
      rw [Set.uIcc_of_le (by linarith)] at hw
      have hdiv : |2 * Real.pi * w| / r = -w / L := by
        rw [abs_of_nonpos (by nlinarith [Real.pi_pos, hw.2])]
        dsimp [L]; field_simp [Real.pi_ne_zero, hr.ne']
      have hle1 : -w / L ≤ 1 := (div_le_one hLpos).2 (by linarith [hw.1])
      have hnn : 0 ≤ 1 + w / L := by rw [neg_div] at hle1; linarith
      simp only [g, triHat, hdiv, neg_div, sub_neg_eq_add, max_eq_right hnn]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [fejerKernel, ↓reduceIte, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_smul]
      have hint1 : (∫ w in (-L)..(0 : ℝ), g w) = ((L / 2 : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_congr hg_neg]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -L) (b := 0)
          (f := fun w : ℝ => ((w + w ^ 2 / (2 * L) : ℝ) : ℂ))
          (f' := fun w : ℝ => ((1 + w / L : ℝ) : ℂ))
          (fun w _ => by
            have hd : HasDerivAt (fun s : ℝ => s + s ^ 2 / (2 * L)) (1 + w / L) w := by
              have h1 := hasDerivAt_id w
              have h2 := ((hasDerivAt_pow 2 w).div_const (2 * L))
              have hsum := h1.add h2
              refine hsum.congr_deriv ?_; field_simp [hLpos.ne']; ring
            exact hd.ofReal_comp)
          ((by fun_prop : Continuous fun w : ℝ => ((1 + w / L : ℝ) : ℂ)).intervalIntegrable _ _)
        rw [hftc]; push_cast; field_simp [hLpos.ne']; ring
      have hint2 : (∫ w in (0 : ℝ)..L, g w) = ((L / 2 : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_congr hg_pos]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
          (f := fun w : ℝ => ((w - w ^ 2 / (2 * L) : ℝ) : ℂ))
          (f' := fun w : ℝ => ((1 - w / L : ℝ) : ℂ))
          (fun w _ => by
            have hd : HasDerivAt (fun s : ℝ => s - s ^ 2 / (2 * L)) (1 - w / L) w := by
              have h1 := hasDerivAt_id w
              have h2 := ((hasDerivAt_pow 2 w).div_const (2 * L))
              have hsub := h1.sub h2
              refine hsub.congr_deriv ?_; field_simp [hLpos.ne']; ring
            exact hd.ofReal_comp)
          ((by fun_prop : Continuous fun w : ℝ => ((1 - w / L : ℝ) : ℂ)).intervalIntegrable _ _)
        rw [hftc]; push_cast; field_simp [hLpos.ne']; ring
      rw [hint1, hint2]; dsimp [L]; push_cast; ring
    · set α : ℂ := 2 * Real.pi * Complex.I * (t : ℂ)
      have hα : α ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.2 ht0)
      have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hLpos.ne'
      have hexp_eq : ∀ w : ℝ, Complex.exp (2 * Real.pi * Complex.I * (w * t : ℝ)) =
          Complex.exp (α * (w : ℂ)) := fun w => by
        congr 1; dsimp [α]; push_cast; ring
      have hderiv_exp : ∀ w : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (α * (s : ℂ)))
          (Complex.exp (α * (w : ℂ)) * α) w := fun w => by
        have hlin : HasDerivAt (fun s : ℝ => α * (s : ℂ)) α w := by
          simpa using ((hasDerivAt_id w).ofReal_comp).const_mul α
        exact (Complex.hasDerivAt_exp (α * (w : ℂ))).comp w hlin
      have hint1 : (∫ w in (-L)..(0 : ℝ), Complex.exp (2 * Real.pi * Complex.I * (w * t : ℝ)) • g w) =
          1 / α + (Complex.exp (α * (-L : ℂ)) - 1) / ((L : ℂ) * α ^ 2) := by
        have hcongr : ∀ w ∈ Set.uIcc (-L) (0 : ℝ),
            Complex.exp (2 * Real.pi * Complex.I * (w * t : ℝ)) • g w =
              Complex.exp (α * (w : ℂ)) * (1 + (w : ℂ) / (L : ℂ)) := fun w hw => by
          rw [smul_eq_mul, hexp_eq w, hg_neg w hw]; push_cast; rfl
        rw [intervalIntegral.integral_congr hcongr]
        let Fm : ℝ → ℂ := fun w =>
          ((1 + (w : ℂ) / (L : ℂ)) / α - 1 / ((L : ℂ) * α ^ 2)) * Complex.exp (α * (w : ℂ))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -L) (b := 0) (f := Fm)
          (f' := fun w : ℝ => Complex.exp (α * (w : ℂ)) * (1 + (w : ℂ) / (L : ℂ)))
          (fun w _ => by
            have hlin : HasDerivAt (fun s : ℝ => (1 + (s : ℂ) / (L : ℂ)) / α - 1 / ((L : ℂ) * α ^ 2))
                ((1 / (L : ℂ)) / α) w := by
              have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) / (L : ℂ)) (1 / (L : ℂ)) w :=
                ((hasDerivAt_id w).ofReal_comp).div_const (L : ℂ)
              have h2 : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) / (L : ℂ)) (1 / (L : ℂ)) w :=
                h1.const_add 1
              exact (h2.div_const α).sub_const (1 / ((L : ℂ) * α ^ 2))
            have hmul := hlin.mul (hderiv_exp w)
            refine hmul.congr_deriv ?_; field_simp [hα, hLc]; ring)
          ((by fun_prop : Continuous fun w : ℝ => Complex.exp (α * (w : ℂ)) * (1 + (w : ℂ) / (L : ℂ))).intervalIntegrable _ _)
        rw [hftc]; dsimp [Fm]; simp only [mul_zero, Complex.exp_zero, mul_one,
          zero_div, add_zero, Complex.ofReal_neg]; field_simp [hα, hLc]; ring
      have hint2 : (∫ w in (0 : ℝ)..L, Complex.exp (2 * Real.pi * Complex.I * (w * t : ℝ)) • g w) =
          (Complex.exp (α * (L : ℂ)) - 1) / ((L : ℂ) * α ^ 2) - 1 / α := by
        have hcongr : ∀ w ∈ Set.uIcc (0 : ℝ) L,
            Complex.exp (2 * Real.pi * Complex.I * (w * t : ℝ)) • g w =
              Complex.exp (α * (w : ℂ)) * (1 - (w : ℂ) / (L : ℂ)) := fun w hw => by
          rw [smul_eq_mul, hexp_eq w, hg_pos w hw]; push_cast; rfl
        rw [intervalIntegral.integral_congr hcongr]
        let Fp : ℝ → ℂ := fun w =>
          ((1 - (w : ℂ) / (L : ℂ)) / α + 1 / ((L : ℂ) * α ^ 2)) * Complex.exp (α * (w : ℂ))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L) (f := Fp)
          (f' := fun w : ℝ => Complex.exp (α * (w : ℂ)) * (1 - (w : ℂ) / (L : ℂ)))
          (fun w _ => by
            have hlin : HasDerivAt (fun s : ℝ => (1 - (s : ℂ) / (L : ℂ)) / α + 1 / ((L : ℂ) * α ^ 2))
                (-(1 / (L : ℂ)) / α) w := by
              have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) / (L : ℂ)) (1 / (L : ℂ)) w :=
                ((hasDerivAt_id w).ofReal_comp).div_const (L : ℂ)
              have h2 : HasDerivAt (fun s : ℝ => 1 - (s : ℂ) / (L : ℂ)) (-(1 / (L : ℂ))) w :=
                h1.const_sub 1
              exact (h2.div_const α).add_const (1 / ((L : ℂ) * α ^ 2))
            have hmul := hlin.mul (hderiv_exp w)
            refine hmul.congr_deriv ?_; field_simp [hα, hLc]; ring)
          ((by fun_prop : Continuous fun w : ℝ => Complex.exp (α * (w : ℂ)) * (1 - (w : ℂ) / (L : ℂ))).intervalIntegrable _ _)
        rw [hftc]; dsimp [Fp]; simp only [mul_zero, Complex.exp_zero, mul_one,
          zero_div, sub_zero]; field_simp [hα, hLc]; ring
      rw [hint1, hint2, fejerKernel, ite_eq_right ht0]
      have hαL : α * (L : ℂ) = ((r * t : ℝ) : ℂ) * Complex.I := by
        dsimp [α, L]; push_cast; field_simp [Complex.ofReal_ne_zero.2 Real.pi_ne_zero]
      have hαnL : α * (-L : ℂ) = -(((r * t : ℝ) : ℂ) * Complex.I) := by
        rw [mul_neg, hαL]
      have hcos : Complex.exp (α * (L : ℂ)) + Complex.exp (α * (-L : ℂ)) =
          2 * (Real.cos (r * t) : ℂ) := by
        rw [hαL, hαnL, Complex.ofReal_cos, Complex.cos]; ring
      have hLa2 : (L : ℂ) * α ^ 2 = -2 * (Real.pi : ℂ) * (r : ℂ) * (t : ℂ) ^ 2 := by
        dsimp [α, L]; push_cast
        rw [mul_pow, mul_pow, mul_pow, Complex.I_sq]
        field_simp [Complex.ofReal_ne_zero.2 Real.pi_ne_zero]
      have hsum : (1 / α + (Complex.exp (α * (-L : ℂ)) - 1) / ((L : ℂ) * α ^ 2)) +
          ((Complex.exp (α * (L : ℂ)) - 1) / ((L : ℂ) * α ^ 2) - 1 / α) =
          (Complex.exp (α * (L : ℂ)) + Complex.exp (α * (-L : ℂ)) - 2) / ((L : ℂ) * α ^ 2) := by
        field_simp [hα, hLc]; ring
      rw [hsum, hcos, hLa2]
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0
      field_simp [hpi, hrc, htc]; ring
  have hfinv_int : Integrable (𝓕⁻ g) volume := by
    have heq : 𝓕⁻ g = fun t => (fejerKernel r t : ℂ) := funext hfinv
    rw [heq]; exact (integrable_fejerKernel hr).ofReal
  have hF_int : Integrable (𝓕 g) volume := by
    have hfun : 𝓕 g = fun w => 𝓕⁻ g (-w) := by
      funext w; rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [hfun]; exact hfinv_int.comp_neg
  have hinv := hg_int.fourier_fourierInv_eq hF_int (hg_cont.continuousAt) (v := -ω / (2 * Real.pi))
  have hfeq : 𝓕 (𝓕⁻ g) (-ω / (2 * Real.pi)) = fourierReal (fejerKernel r) ω := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold fourierReal
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [hfinv t, smul_eq_mul]
    congr 2
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
    push_cast; field_simp [hpi]
  rw [hfeq] at hinv
  rw [hinv]
  simp only [g, triHat]
  have harg : 2 * Real.pi * (-ω / (2 * Real.pi)) = -ω := by field_simp [Real.pi_ne_zero]
  rw [harg, abs_neg]

/-- **Fourier injectivity on continuous `L¹(ℝ)` functions:** if `h : ℝ → ℂ` is continuous,
integrable, and `fourierComplex h ω = 0` for all `ω`, then `h = 0`. -/
theorem eq_zero_of_fourierComplex_eq_zero {h : ℝ → ℂ} (hcont : Continuous h)
    (hint : Integrable h volume) (h0 : ∀ ω : ℝ, fourierComplex h ω = 0) :
    ∀ t : ℝ, h t = 0 := by
  intro t
  have hF0 : 𝓕 h = 0 := by
    ext w
    simp only [Pi.zero_apply]
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h1 := h0 (-2 * Real.pi * w)
    unfold fourierComplex at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [smul_eq_mul]; congr 2; push_cast; ring
  have hinv := hint.fourierInv_fourier_eq (by rw [hF0]; exact integrable_zero _ _ _)
    (hcont.continuousAt) (v := t)
  rw [hF0] at hinv
  have : 𝓕⁻ (0 : ℝ → ℂ) t = 0 := by simp [fourierInv_real_eq_exp_A]
  rw [this] at hinv; exact hinv.symm

/-- Real-even `L¹(ℝ)` trapezoid kernel with Fourier transform equal to `1` on `[-a, a]` and
`0` outside `(-b, b)` (`0 < a < b`). -/
noncomputable def trapezoidKernel (a b t : ℝ) : ℝ :=
  (b / (b - a)) * fejerKernel b t - (a / (b - a)) * fejerKernel a t

theorem continuous_trapezoidKernel {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Continuous (trapezoidKernel a b) := by
  unfold trapezoidKernel
  exact (continuous_const.mul (continuous_fejerKernel (ha.trans hab))).sub
    (continuous_const.mul (continuous_fejerKernel ha))

theorem integrable_trapezoidKernel {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Integrable (trapezoidKernel a b) volume := by
  unfold trapezoidKernel
  exact ((integrable_fejerKernel (ha.trans hab)).const_mul _).sub
    ((integrable_fejerKernel ha).const_mul _)

theorem bounded_trapezoidKernel {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |trapezoidKernel a b t| ≤ M := by
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨(b / (b - a)) * (b / (2 * Real.pi)) + (a / (b - a)) * (a / (2 * Real.pi)),
    by positivity, fun t => ?_⟩
  unfold trapezoidKernel
  have h1 : |(b / (b - a)) * fejerKernel b t| ≤ (b / (b - a)) * (b / (2 * Real.pi)) := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (fejerKernel_nonneg hb t))]
    exact mul_le_mul_of_nonneg_left (fejerKernel_le hb t) (by positivity)
  have h2 : |(a / (b - a)) * fejerKernel a t| ≤ (a / (b - a)) * (a / (2 * Real.pi)) := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (fejerKernel_nonneg ha t))]
    exact mul_le_mul_of_nonneg_left (fejerKernel_le ha t) (by positivity)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem fourierReal_trapezoidKernel {a b : ℝ} (ha : 0 < a) (hab : a < b) (ω : ℝ) :
    fourierReal (trapezoidKernel a b) ω =
      (((b / (b - a)) * triHat b ω - (a / (b - a)) * triHat a ω : ℝ) : ℂ) := by
  have hb : 0 < b := ha.trans hab
  have hint_b : Integrable (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (fejerKernel b t : ℂ)) volume := by
    refine ((integrable_fejerKernel hb).norm).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp (continuous_fejerKernel hb)).aestronglyMeasurable
    · rw [norm_mul, show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hint_a : Integrable (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (fejerKernel a t : ℂ)) volume := by
    refine ((integrable_fejerKernel ha).norm).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp (continuous_fejerKernel ha)).aestronglyMeasurable
    · rw [norm_mul, show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  unfold fourierReal trapezoidKernel
  have hfn : (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((b / (b - a)) * fejerKernel b t - (a / (b - a)) * fejerKernel a t : ℝ) : ℂ)) =
      fun t : ℝ => ((b / (b - a) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (fejerKernel b t : ℂ)) -
        ((a / (b - a) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (fejerKernel a t : ℂ)) := by
    ext t; push_cast; ring
  rw [hfn, integral_sub (hint_b.const_mul _) (hint_a.const_mul _),
    integral_const_mul, integral_const_mul]
  change ((b / (b - a) : ℝ) : ℂ) * fourierReal (fejerKernel b) ω -
    ((a / (b - a) : ℝ) : ℂ) * fourierReal (fejerKernel a) ω = _
  rw [fourierReal_fejerKernel hb ω, fourierReal_fejerKernel ha ω]
  push_cast; rfl

theorem fourierReal_trapezoidKernel_eq_one {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {ω : ℝ} (hω : |ω| ≤ a) : fourierReal (trapezoidKernel a b) ω = 1 := by
  rw [fourierReal_trapezoidKernel ha hab ω]
  have hb : 0 < b := ha.trans hab
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have h1 : triHat b ω = 1 - |ω| / b :=
    max_eq_right (sub_nonneg.2 ((div_le_one hb).2 (hω.trans hab.le)))
  have h2 : triHat a ω = 1 - |ω| / a :=
    max_eq_right (sub_nonneg.2 ((div_le_one ha).2 hω))
  rw [h1, h2]
  have hreal : (b / (b - a)) * (1 - |ω| / b) - (a / (b - a)) * (1 - |ω| / a) = 1 := by
    field_simp [ha.ne', hb.ne', hba]; ring
  rw [hreal, Complex.ofReal_one]

theorem fourierReal_trapezoidKernel_eq_zero {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {ω : ℝ} (hω : b ≤ |ω|) : fourierReal (trapezoidKernel a b) ω = 0 := by
  rw [fourierReal_trapezoidKernel ha hab ω]
  have hb : 0 < b := ha.trans hab
  have h1 : triHat b ω = 0 := max_eq_left (sub_nonpos.2 ((one_le_div hb).2 hω))
  have h2 : triHat a ω = 0 := max_eq_left (sub_nonpos.2 ((one_le_div ha).2 (hab.le.trans hω)))
  rw [h1, h2]; simp

/-- Total integral of the Fejér kernel is `1`. -/
theorem integral_fejerKernel {r : ℝ} (hr : 0 < r) : ∫ t : ℝ, fejerKernel r t = 1 := by
  have h0 := fourierReal_fejerKernel hr 0
  unfold fourierReal at h0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, triHat, abs_zero,
    zero_div, sub_zero, max_eq_right zero_le_one, Complex.ofReal_one] at h0
  rw [integral_complex_ofReal] at h0
  exact_mod_cast h0

/-- Cosine integral representation of `fejerKernel r` (from `Real.fourierInv_fourier_eq`). -/
theorem fejerKernel_eq_cosine_integral {r : ℝ} (hr : 0 < r) (t : ℝ) :
    fejerKernel r t = (1 / (2 * Real.pi)) * ∫ ω in Set.Icc (-r) r, triHat r ω * Real.cos (ω * t) := by
  have hint : Integrable (fun s : ℝ => (fejerKernel r s : ℂ)) volume := (integrable_fejerKernel hr).ofReal
  have hF_eq : 𝓕 (fun s : ℝ => (fejerKernel r s : ℂ)) = fun w : ℝ => (triHat r (-2 * Real.pi * w) : ℂ) := by
    ext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h1 := fourierReal_fejerKernel hr (-2 * Real.pi * w)
    unfold fourierReal at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [smul_eq_mul]; congr 2; push_cast; ring
  have hF_int : Integrable (𝓕 (fun s : ℝ => (fejerKernel r s : ℂ))) volume := by
    rw [hF_eq]
    have hsupp : HasCompactSupport (fun w : ℝ => (triHat r (-2 * Real.pi * w) : ℂ)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(r / (2 * Real.pi))) (b := r / (2 * Real.pi))) ?_
      intro w hw
      rw [Function.mem_support] at hw
      have hne : triHat r (-2 * Real.pi * w) ≠ 0 := fun h => hw (by simp only [h, Complex.ofReal_zero])
      have hlt : |-2 * Real.pi * w| ≤ r := by
        by_contra hgt; push Not at hgt
        apply hne; unfold triHat
        exact max_eq_left (sub_nonpos.2 ((one_le_div hr).2 hgt.le))
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos] at hlt
      rw [Set.mem_Icc, ← abs_le]
      exact (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * Real.pi)).2 (by linarith)
    have hcont : Continuous (fun w : ℝ => (triHat r (-2 * Real.pi * w) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub ((continuous_const.mul continuous_id).abs.div_const r)))
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hinv := hint.fourierInv_fourier_eq hF_int
    ((Complex.continuous_ofReal.comp (continuous_fejerKernel hr)).continuousAt) (v := t)
  rw [fourierInv_real_eq_exp_B, hF_eq] at hinv
  -- Take real part and change variables `ω = -2 * π * w`!
  have hre := congrArg Complex.re hinv
  have hre_int : Complex.re (∫ w : ℝ, Complex.exp (2 * Real.pi * (t : ℂ) * (w : ℂ) * Complex.I) •
      (triHat r (-2 * Real.pi * w) : ℂ)) =
      ∫ w : ℝ, triHat r (-2 * Real.pi * w) * Real.cos (-2 * Real.pi * w * t) := by
    have hint_e : Integrable (fun w : ℝ => Complex.exp (2 * Real.pi * (t : ℂ) * (w : ℂ) * Complex.I) •
        (triHat r (-2 * Real.pi * w) : ℂ)) volume := by
      refine (hF_int.norm).mono' ?_ (Eventually.of_forall fun w => ?_)
      · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.smul
          (hF_eq ▸ hF_int.aestronglyMeasurable)
      · rw [norm_smul, show (2 : ℂ) * ↑Real.pi * ↑t * ↑w * Complex.I = ((2 * Real.pi * t * w : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, hF_eq]
    change Complex.reCLM _ = _
    rw [← Complex.reCLM.integral_comp_comm hint_e]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    change (Complex.exp (2 * Real.pi * (t : ℂ) * (w : ℂ) * Complex.I) * (triHat r (-2 * Real.pi * w) : ℂ)).re = _
    rw [show (2 : ℂ) * ↑Real.pi * ↑t * ↑w * Complex.I = ((2 * Real.pi * t * w : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    rw [show -2 * Real.pi * w * t = -(2 * Real.pi * t * w) by ring, Real.cos_neg, mul_comm]
  rw [hre_int, Complex.ofReal_re] at hre
  have hsub := MeasureTheory.Measure.integral_comp_mul_left (fun ω : ℝ => triHat r ω * Real.cos (ω * t))
    (-2 * Real.pi)
  have habs : |(-2 * Real.pi)⁻¹| = 1 / (2 * Real.pi) := by
    rw [abs_inv, neg_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), one_div]
  rw [habs, smul_eq_mul] at hsub
  rw [← hre, hsub]
  congr 1
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω => ?_
  have hgt : r ≤ |ω| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hω
    rcases hω with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have h0 : triHat r ω = 0 := max_eq_left (sub_nonpos.2 ((one_le_div hr).2 hgt))
  rw [h0, zero_mul]

/-- Approximate-identity convergence of Fejér Bochner convolutions `bochnerGroupConv K (fejerKernel R) x → x`
as `R → ∞` for any bounded strongly continuous one-parameter isometry group `t ↦ exp(t • K)`. -/
theorem tendsto_bochnerGroupConv_fejerKernel
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K) (x : W) :
    Tendsto (fun R : ℝ => bochnerGroupConv K (fejerKernel R) x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : Continuous (fun t : ℝ => NormedSpace.exp (t • K) x) :=
    (ContinuousLinearMap.apply ℝ W x).continuous.comp
      (BanachUltrapower.continuous_exp_clm.comp (continuous_id.smul continuous_const))
  have hcont0 : ContinuousAt (fun t : ℝ => NormedSpace.exp (t • K) x) 0 := hcont.continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 (ε / 2) (half_pos hε)
  refine ⟨16 * ‖x‖ / (Real.pi * δ * ε) + 1, fun R hR => ?_⟩
  have hR_pos : 0 < R := by linarith [show 0 ≤ 16 * ‖x‖ / (Real.pi * δ * ε) by positivity]
  have hint_f : Integrable (fejerKernel R) volume := integrable_fejerKernel hR_pos
  have hint_fx : Integrable (fun t : ℝ => fejerKernel R t • x) volume := hint_f.smul_const x
  have hint_g : Integrable (fun t : ℝ => fejerKernel R t • NormedSpace.exp (t • K) x) volume :=
    (hint_f.norm.mul_const ‖x‖).mono' (hint_f.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
      (Eventually.of_forall fun t => by rw [norm_smul, hK t x])
  have hx_eq : x = ∫ t : ℝ, fejerKernel R t • x := by
    rw [integral_smul_const, integral_fejerKernel hR_pos, one_smul]
  rw [dist_eq_norm]
  have hsplit : bochnerGroupConv K (fejerKernel R) x - x =
      ∫ t : ℝ, (fejerKernel R t • NormedSpace.exp (t • K) x - fejerKernel R t • x) := by
    unfold bochnerGroupConv
    rw [integral_sub hint_g hint_fx, ← hx_eq]
  rw [hsplit]
  -- Pointwise bound: `‖fejerKernel R t • (exp(t K) x - x)‖ ≤ (ε/2) * fejerKernel R t + tail(t)`
  let tail : ℝ → ℝ := fun t => if |t| < δ then 0 else (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹
  have hinv_Ioi : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioi δ) volume ∧
      ∫ t in Set.Ioi δ, (t ^ 2)⁻¹ = δ⁻¹ := by
    have hint_p : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi δ) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hδ_pos
    have hcongr : ∀ t ∈ Set.Ioi δ, t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := fun t ht => by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hδ_pos.trans ht).le,
        Real.rpow_natCast]
    have hint_inv : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioi δ) volume :=
      hint_p.congr_fun hcongr measurableSet_Ioi
    refine ⟨hint_inv, ?_⟩
    have htend1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi δ hint_inv tendsto_id
    have hftc : ∀ T : ℝ, δ ≤ T → ∫ t in δ..T, (t ^ 2)⁻¹ = δ⁻¹ - T⁻¹ := fun T hT => by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => -t⁻¹)
        (f' := fun t : ℝ => (t ^ 2)⁻¹) (fun t ht => by
          rw [Set.uIcc_of_le hT] at ht
          have ht0 : t ≠ 0 := (lt_of_lt_of_le hδ_pos ht.1).ne'
          exact ((hasDerivAt_inv ht0).neg.congr_of_eventuallyEq
            (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp))
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hT]
          exact continuousOn_inv₀.comp (continuousOn_pow 2) fun t ht =>
            pow_ne_zero 2 (lt_of_lt_of_le hδ_pos ht.1).ne'))
      rw [h1]; ring
    have htend2 : Tendsto (fun T : ℝ => ∫ t in δ..T, (t ^ 2)⁻¹) atTop (𝓝 δ⁻¹) := by
      have hlim : Tendsto (fun T : ℝ => δ⁻¹ - T⁻¹) atTop (𝓝 (δ⁻¹ - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_atTop_zero
      rw [sub_zero] at hlim
      exact hlim.congr' (eventually_ge_atTop δ |>.mono fun T hT => (hftc T hT).symm)
    exact tendsto_nhds_unique htend1 htend2
  have htail_int : Integrable tail volume ∧ ∫ t : ℝ, tail t = 8 * ‖x‖ / (Real.pi * R * δ) := by
    have hIio : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Iio (-δ)) volume ∧
        ∫ t in Set.Iio (-δ), (t ^ 2)⁻¹ = δ⁻¹ := by
      have h1 : IntegrableOn (fun x : ℝ => ((-x) ^ 2)⁻¹) (-Set.Ioi δ) volume := hinv_Ioi.1.comp_neg
      rw [Set.neg_Ioi] at h1
      refine ⟨by simpa [neg_sq] using h1, ?_⟩
      rw [setIntegral_congr_set Iio_ae_eq_Iic, ← integral_comp_neg_Ioi δ (fun t : ℝ => (t ^ 2)⁻¹)]
      simpa [neg_sq] using hinv_Ioi.2
    have hsplit : tail = Set.indicator (Set.Ioi δ) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹) +
        Set.indicator (Set.Iio (-δ)) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹) +
        Set.indicator ({-δ, δ} : Set ℝ) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹) := by
      ext t
      simp only [tail, Pi.add_apply, Set.indicator_apply, Set.mem_Ioi, Set.mem_Iio,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases hlt : |t| < δ
      · have h1 : ¬ δ < t := not_lt.2 (le_abs_self t |>.trans hlt.le)
        have h2 : ¬ t < -δ := not_lt.2 (by linarith [(abs_lt.1 hlt).1])
        have h3 : ¬ (t = -δ ∨ t = δ) := by
          rintro (rfl | rfl) <;> [rw [abs_neg, abs_of_pos hδ_pos] at hlt; rw [abs_of_pos hδ_pos] at hlt] <;> linarith
        simp [hlt, h1, h2, h3]
      · simp only [hlt, ↓reduceIte]
        rcases lt_trichotomy t (-δ) with h1 | rfl | h1
        · have h2 : ¬ δ < t := by linarith
          have h3 : ¬ (t = -δ ∨ t = δ) := by rintro (rfl | rfl) <;> linarith
          simp [h1, h2, h3]
        · have h2 : ¬ δ < -δ := by linarith
          simp [h2]
        · rcases lt_trichotomy t δ with h2 | h2 | h2
          · exfalso; exact hlt (abs_lt.2 ⟨h1, h2⟩)
          · rw [h2]
            have h4 : ¬ δ < -δ := by linarith
            simp [h4]
          · have h3 : ¬ t < -δ := by linarith
            have h4 : ¬ (t = -δ ∨ t = δ) := by rintro (rfl | rfl) <;> linarith
            simp [h2, h3, h4]
    have hi1 : Integrable (Set.indicator (Set.Ioi δ) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).2 (hinv_Ioi.1.const_mul _)
    have hi2 : Integrable (Set.indicator (Set.Iio (-δ)) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹)) volume :=
      (integrable_indicator_iff measurableSet_Iio).2 (hIio.1.const_mul _)
    have hfin0 : volume ({-δ, δ} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
    have hi3 : Integrable (Set.indicator ({-δ, δ} : Set ℝ) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹)) volume :=
      (integrable_indicator_iff (Set.Finite.measurableSet (Set.toFinite _))).2 (by
        unfold IntegrableOn; rw [Measure.restrict_eq_zero.2 hfin0]; exact integrable_zero_measure)
    rw [hsplit]
    refine ⟨(hi1.add hi2).add hi3, ?_⟩
    have hadd1 : ∫ t : ℝ,
        ((Set.indicator (Set.Ioi δ) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹) +
          Set.indicator (Set.Iio (-δ)) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹)) +
          Set.indicator ({-δ, δ} : Set ℝ) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹)) t =
        (∫ t : ℝ, (Set.indicator (Set.Ioi δ) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹) +
          Set.indicator (Set.Iio (-δ)) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹)) t) +
        ∫ t : ℝ, Set.indicator ({-δ, δ} : Set ℝ) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹) t :=
      integral_add (hi1.add hi2) hi3
    have hadd2 : ∫ t : ℝ,
        (Set.indicator (Set.Ioi δ) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹) +
          Set.indicator (Set.Iio (-δ)) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹)) t =
        (∫ t : ℝ, Set.indicator (Set.Ioi δ) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹) t) +
        ∫ t : ℝ, Set.indicator (Set.Iio (-δ)) (fun t => (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹) t :=
      integral_add hi1 hi2
    rw [hadd1, hadd2,
      integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iio,
      integral_indicator (Set.Finite.measurableSet (Set.toFinite _)),
      Measure.restrict_eq_zero.2 hfin0, integral_zero_measure, add_zero,
      integral_const_mul, integral_const_mul, hinv_Ioi.2, hIio.2]
    ring
  have hle : ‖∫ t : ℝ, (fejerKernel R t • NormedSpace.exp (t • K) x - fejerKernel R t • x)‖ ≤
      ∫ t : ℝ, ((ε / 2) * fejerKernel R t + tail t) := by
    calc ‖∫ t : ℝ, (fejerKernel R t • NormedSpace.exp (t • K) x - fejerKernel R t • x)‖
        ≤ ∫ t : ℝ, ‖fejerKernel R t • NormedSpace.exp (t • K) x - fejerKernel R t • x‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, ((ε / 2) * fejerKernel R t + tail t) := by
          refine integral_mono (hint_g.sub hint_fx).norm ((hint_f.const_mul (ε / 2)).add htail_int.1) fun t => ?_
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (fejerKernel_nonneg hR_pos t)]
          by_cases ht : |t| < δ
          · have h1 : ‖NormedSpace.exp (t • K) x - x‖ < ε / 2 := by
              have := hδ (by simpa [Real.dist_eq] using ht)
              simpa [dist_eq_norm, zero_smul, NormedSpace.exp_zero] using this
            have htail0 : 0 ≤ tail t := by simp [tail, ht]
            nlinarith [fejerKernel_nonneg hR_pos t]
          · have h1 : ‖NormedSpace.exp (t • K) x - x‖ ≤ 2 * ‖x‖ :=
              (norm_sub_le _ _).trans (by rw [hK t x]; linarith)
            have ht0 : t ≠ 0 := fun h => ht (by rw [h, abs_zero]; exact hδ_pos)
            have hfk := fejerKernel_le_inv_sq hR_pos ht0
            have htail_eq : tail t = (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹ := by simp [tail, ht]
            have hprod : fejerKernel R t * ‖NormedSpace.exp (t • K) x - x‖ ≤ tail t := by
              rw [htail_eq]
              calc fejerKernel R t * ‖NormedSpace.exp (t • K) x - x‖
                  ≤ (2 / (Real.pi * R * t ^ 2)) * (2 * ‖x‖) :=
                    mul_le_mul hfk h1 (norm_nonneg _) (by positivity)
                _ = (4 * ‖x‖ / (Real.pi * R)) * (t ^ 2)⁻¹ := by ring
            linarith [mul_nonneg (half_pos hε).le (fejerKernel_nonneg hR_pos t)]
  rw [integral_add (hint_f.const_mul (ε / 2)) htail_int.1, integral_const_mul,
    integral_fejerKernel hR_pos, mul_one, htail_int.2] at hle
  have htail_lt : 8 * ‖x‖ / (Real.pi * R * δ) < ε / 2 := by
    have hdenom : 0 < Real.pi * R * δ := by positivity
    rw [div_lt_iff₀ hdenom]
    have hR' : 16 * ‖x‖ / (Real.pi * δ * ε) < R := by linarith
    have hmul := mul_lt_mul_of_pos_left hR' (show 0 < Real.pi * δ * ε by positivity)
    rw [mul_div_cancel₀ _ (show Real.pi * δ * ε ≠ 0 by positivity)] at hmul
    linarith
  linarith

/-- `exp (c • 1) = Real.exp c • 1` in the operator algebra `W →L[ℝ] W`. -/
private theorem exp_smul_one_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (c : ℝ) :
    NormedSpace.exp (c • (1 : W →L[ℝ] W)) = Real.exp c • (1 : W →L[ℝ] W) := by
  rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm, Real.exp_eq_exp_ℝ,
    Algebra.algebraMap_eq_smul_one]

set_option maxHeartbeats 800000 in
/-- **Pure-kernel Paley–Wiener identity for trapezoid kernels (eliminating `PaleyWienerBoundedGroupIdentity`):**
for any skew-Hermitian bounded operator `K : W →L[ℝ] W` (`IsExpSkewHermitian K`) with
`‖K‖ < a < b` (`0 < a`), `bochnerGroupConv K (trapezoidKernel a b) x = x` for every `x : W`. -/
theorem trapezoid_bochnerGroupConv_eq_self
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {K : W →L[ℝ] W} (hK : IsExpSkewHermitian K)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hKa : ‖K‖ < a) (x : W) :
    bochnerGroupConv K (trapezoidKernel a b) x = x := by
  -- Step 1: Real resolvent bound for `I_c(ε, ω) = ∫ t, exp(-ε |t|) cos(ω t) • exp(t K) x`
  -- when `|ω| ≥ a > ‖K‖` and `0 < ε < (a - ‖K‖) / 2`!
  have hcos_res : ∀ (ε ω : ℝ), 0 < ε → ε < (a - ‖K‖) / 2 → a ≤ |ω| →
      ‖∫ t : ℝ, (Real.exp (-ε * |t|) * Real.cos (ω * t)) • NormedSpace.exp (t • K) x‖ ≤
        2 * ε * (ω ^ 2 + ε ^ 2 + ‖K‖ ^ 2) / (a ^ 2 - (‖K‖ + ε) ^ 2) ^ 2 * ‖x‖ := by
    intro ε ω hε hε_lt hω_ge
    have hω0 : ω ≠ 0 := fun h => by rw [h, abs_zero] at hω_ge; linarith
    have hω2_pos : 0 < ω ^ 2 := sq_pos_of_ne_zero hω0
    have hKe_lt : ‖K‖ + ε < a := by linarith
    have hdenom_pos : 0 < a ^ 2 - (‖K‖ + ε) ^ 2 := by nlinarith [norm_nonneg K]
    -- Helper: for any `L` with `‖L‖ ≤ ‖K‖ + ε`, build `P_inv` for `P := L * L + ω² • 1` via Neumann series!
    have hres_half : ∀ (L : W →L[ℝ] W) (hL_norm : ‖L‖ ≤ ‖K‖ + ε) (hL_comm : L * K = K * L)
        (hL_exp : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • L) x‖ ≤ Real.exp (-ε * t) * ‖x‖),
        ∃ P_inv : W →L[ℝ] W,
          (L * L + (ω ^ 2 : ℝ) • 1) * P_inv = 1 ∧
          P_inv * (L * L + (ω ^ 2 : ℝ) • 1) = 1 ∧
          P_inv * K = K * P_inv ∧
          ‖P_inv‖ ≤ 1 / (a ^ 2 - (‖K‖ + ε) ^ 2) ∧
          ∫ t in Set.Ioi (0 : ℝ), Real.cos (ω * t) • NormedSpace.exp (t • L) x = P_inv (-(L x)) := by
      intro L hL_norm hL_comm hL_exp
      set B : W →L[ℝ] W := -((ω ^ 2)⁻¹ • (L * L))
      have hB_norm : ‖B‖ ≤ (‖K‖ + ε) ^ 2 / a ^ 2 := by
        dsimp [B]
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hL2 : ‖L * L‖ ≤ (‖K‖ + ε) ^ 2 := (norm_mul_le L L).trans (by nlinarith [norm_nonneg L])
        have ha2_le : a ^ 2 ≤ ω ^ 2 := by
          rw [← sq_abs ω]; exact pow_le_pow_left₀ ha.le hω_ge 2
        calc (ω ^ 2)⁻¹ * ‖L * L‖ ≤ (a ^ 2)⁻¹ * (‖K‖ + ε) ^ 2 :=
              mul_le_mul (inv_anti₀ (sq_pos_of_pos ha) ha2_le) hL2 (norm_nonneg _) (by positivity)
          _ = (‖K‖ + ε) ^ 2 / a ^ 2 := by ring
      have hB_lt1 : ‖B‖ < 1 := hB_norm.trans_lt ((div_lt_one (sq_pos_of_pos ha)).2 (by nlinarith [norm_nonneg K]))
      have hpow_le : ∀ n : ℕ, ‖B ^ n‖ ≤ ‖B‖ ^ n := fun n => by
        cases n with
        | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
        | succ r => exact norm_pow_le' B (Nat.succ_pos r)
      have hgeom : Summable (fun n : ℕ => ‖B‖ ^ n) :=
        summable_geometric_of_lt_one (norm_nonneg B) hB_lt1
      have hsum_B : Summable (fun n : ℕ => B ^ n) :=
        Summable.of_norm_bounded hgeom hpow_le
      have hsum_Bn : Summable (fun n : ℕ => ‖B ^ n‖) :=
        Summable.of_nonneg_of_le (fun n => norm_nonneg _) hpow_le hgeom
      set Q : W →L[ℝ] W := ∑' n : ℕ, B ^ n
      have hBQ : (1 - B) * Q = 1 ∧ Q * (1 - B) = 1 := by
        have h1 : HasSum (fun n : ℕ => B ^ (n + 1)) (Q - 1) := by
          have h0 := (hasSum_nat_add_iff' 1).2 hsum_B.hasSum
          simpa using h0
        have hBQ1 : B * Q = Q - 1 := (hsum_B.hasSum.mul_left B).congr_fun (fun n => pow_succ' B n) |>.unique h1
        have hQB1 : Q * B = Q - 1 := (hsum_B.hasSum.mul_right B).congr_fun (fun n => pow_succ B n) |>.unique h1
        exact ⟨by rw [sub_mul, one_mul, hBQ1, sub_sub_cancel],
               by rw [mul_sub, mul_one, hQB1, sub_sub_cancel]⟩
      set P_inv : W →L[ℝ] W := (ω ^ 2)⁻¹ • Q
      have h1B : (L * L + (ω ^ 2 : ℝ) • 1) = (ω ^ 2 : ℝ) • (1 - B) := by
        dsimp [B]; rw [sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hω2_pos.ne', one_smul, add_comm]
      have hP_right : (L * L + (ω ^ 2 : ℝ) • 1) * P_inv = 1 := by
        rw [h1B, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hω2_pos.ne', one_smul, hBQ.1]
      have hP_left : P_inv * (L * L + (ω ^ 2 : ℝ) • 1) = 1 := by
        rw [h1B, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hω2_pos.ne', one_smul, hBQ.2]
      have hBK : B * K = K * B := by
        dsimp [B]; simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
        rw [mul_assoc, hL_comm, ← mul_assoc, hL_comm, mul_assoc]
      have hQK : Q * K = K * Q := by
        have hpow : ∀ n : ℕ, B ^ n * K = K * B ^ n := fun n => by
          induction n with | zero => simp | succ n ih => rw [pow_succ, mul_assoc, hBK, ← mul_assoc, ih, mul_assoc]
        have h1 := hsum_B.hasSum.mul_right K
        have h2 := hsum_B.hasSum.mul_left K
        rw [show (fun n => B ^ n * K) = fun n => K * B ^ n from funext hpow] at h1
        exact h1.unique h2
      have hPK : P_inv * K = K * P_inv := by dsimp [P_inv]; rw [smul_mul_assoc, mul_smul_comm, hQK]
      have hc : 0 < 1 - (‖K‖ + ε) ^ 2 / a ^ 2 := by
        rw [sub_pos, div_lt_one (sq_pos_of_pos ha)]; nlinarith [norm_nonneg K, hKe_lt, hε]
      have hQ_norm : ‖Q‖ ≤ 1 / (1 - (‖K‖ + ε) ^ 2 / a ^ 2) := by
        have h1 : ‖Q‖ ≤ ∑' n : ℕ, ‖B‖ ^ n :=
          (norm_tsum_le_tsum_norm hsum_Bn).trans (hsum_Bn.tsum_le_tsum hpow_le hgeom)
        rw [tsum_geometric_of_lt_one (norm_nonneg B) hB_lt1] at h1
        refine h1.trans ?_
        rw [← one_div]
        exact one_div_le_one_div_of_le hc (by linarith)
      have hPinv_norm : ‖P_inv‖ ≤ 1 / (a ^ 2 - (‖K‖ + ε) ^ 2) := by
        dsimp [P_inv]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have ha2_le : a ^ 2 ≤ ω ^ 2 := by rw [← sq_abs ω]; exact pow_le_pow_left₀ ha.le hω_ge 2
        calc (ω ^ 2)⁻¹ * ‖Q‖ ≤ (a ^ 2)⁻¹ * (1 / (1 - (‖K‖ + ε) ^ 2 / a ^ 2)) :=
              mul_le_mul (inv_anti₀ (sq_pos_of_pos ha) ha2_le) hQ_norm (norm_nonneg Q)
                (inv_nonneg.2 (sq_nonneg a))
          _ = 1 / (a ^ 2 - (‖K‖ + ε) ^ 2) := by
              rw [(by rw [sub_div, div_self (pow_ne_zero 2 ha.ne')] :
                  (a ^ 2 - (‖K‖ + ε) ^ 2) / a ^ 2 = 1 - (‖K‖ + ε) ^ 2 / a ^ 2).symm,
                one_div_div, div_eq_mul_inv, inv_mul_cancel_left₀ (pow_ne_zero 2 ha.ne'), one_div]
      -- Compute `∫_{Ioi 0} cos(ω t) • exp(t L) x` by FTC on `[0, T]` as `T → ∞`!
      have hint_g : IntegrableOn (fun t : ℝ => Real.cos (ω * t) • NormedSpace.exp (t • L) x) (Set.Ioi 0) volume := by
        have hcont : Continuous (fun t : ℝ => Real.cos (ω * t) • NormedSpace.exp (t • L) x) :=
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul
            ((ContinuousLinearMap.apply ℝ W x).continuous.comp
              (BanachUltrapower.continuous_exp_clm.comp (continuous_id.smul continuous_const)))
        refine ((integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0).mul_const ‖x‖).mono'
          hcont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        calc |Real.cos (ω * t)| * ‖NormedSpace.exp (t • L) x‖
            ≤ 1 * (Real.exp (-ε * t) * ‖x‖) :=
              mul_le_mul (Real.abs_cos_le_one _) (hL_exp t (le_of_lt ht)) (norm_nonneg _) zero_le_one
          _ = Real.exp (-ε * t) * ‖x‖ := one_mul _
      let F : ℝ → W := fun t =>
        (Real.cos (ω * t) • L + (ω * Real.sin (ω * t)) • (1 : W →L[ℝ] W)) (NormedSpace.exp (t • L) x)
      have hderiv_F : ∀ t : ℝ, HasDerivAt F
          ((L * L + (ω ^ 2 : ℝ) • 1) (Real.cos (ω * t) • NormedSpace.exp (t • L) x)) t := fun t => by
        have hE : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • L) x) (L (NormedSpace.exp (t • L) x)) t := by
          have h0 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • L)) (L * NormedSpace.exp (t • L)) t :=
            hasDerivAt_exp_smul_const' L t
          exact (ContinuousLinearMap.apply ℝ W x).hasFDerivAt.comp_hasDerivAt t h0
        have hc : HasDerivAt (fun s : ℝ => Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
          have := (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)
          exact this.congr_deriv (by ring)
        have hs : HasDerivAt (fun s : ℝ => ω * Real.sin (ω * s)) (ω ^ 2 * Real.cos (ω * t)) t := by
          have := ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)).const_mul ω
          exact this.congr_deriv (by ring)
        have h1 := hc.smul (L.hasFDerivAt.comp_hasDerivAt t hE)
        have h2 := hs.smul hE
        have hsum := h1.add h2
        convert hsum using 1
        · ext s; simp [F]
        · simp only [Function.comp_apply, add_apply, mul_apply_eq_comp,
            smul_apply, one_apply_eq_self, map_smul,
            neg_mul, neg_smul]
          module
      -- Clean `squeeze_zero'` for `F t → 0`:
      have hF_lim0 : Tendsto F atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2
          (squeeze_zero' (g := fun t => ((‖L‖ + |ω|) * ‖x‖) * Real.exp (-ε * t))
            (Eventually.of_forall fun _ => norm_nonneg _)
            (eventually_ge_atTop 0 |>.mono fun t ht => ?_) ?_)
        · calc ‖F t‖ ≤ ‖Real.cos (ω * t) • L + (ω * Real.sin (ω * t)) • (1 : W →L[ℝ] W)‖ *
                ‖NormedSpace.exp (t • L) x‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖L‖ + |ω|) * (Real.exp (-ε * t) * ‖x‖) := by
                refine mul_le_mul ?_ (hL_exp t ht) (norm_nonneg _) (by positivity)
                refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
                · rw [norm_smul, Real.norm_eq_abs]
                  exact mul_le_of_le_one_left (norm_nonneg L) (Real.abs_cos_le_one _)
                · rw [norm_smul, Real.norm_eq_abs, abs_mul]
                  calc |ω| * |Real.sin (ω * t)| * ‖(1 : W →L[ℝ] W)‖
                      ≤ |ω| * |Real.sin (ω * t)| * 1 :=
                        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
                    _ = |ω| * |Real.sin (ω * t)| := mul_one _
                    _ ≤ |ω| := mul_le_of_le_one_right (abs_nonneg ω) (Real.abs_sin_le_one _)
            _ = ((‖L‖ + |ω|) * ‖x‖) * Real.exp (-ε * t) := by ring
        · have h1 : Tendsto (fun t : ℝ => -ε * t) atTop atBot :=
            Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 hε) tendsto_id
          simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ((‖L‖ + |ω|) * ‖x‖)
      have hint_Pg : IntegrableOn (fun t : ℝ => (L * L + (ω ^ 2 : ℝ) • 1) (Real.cos (ω * t) • NormedSpace.exp (t • L) x))
          (Set.Ioi 0) volume := (L * L + (ω ^ 2 : ℝ) • 1).integrable_comp hint_g
      have htend1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_Pg tendsto_id
      have htend2 : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T,
          (L * L + (ω ^ 2 : ℝ) • 1) (Real.cos (ω * t) • NormedSpace.exp (t • L) x)) atTop (𝓝 (-(L x))) := by
        have hF0 : F 0 = L x := by simp [F]
        have hlim : Tendsto (fun T : ℝ => F T - F 0) atTop (𝓝 (-(L x))) := by
          rw [← hF0, ← zero_sub (F 0)]
          exact hF_lim0.sub tendsto_const_nhds
        refine hlim.congr fun T => (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => hderiv_F t) ?_).symm
        exact ((L * L + (ω ^ 2 : ℝ) • 1).continuous.comp
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul
            ((ContinuousLinearMap.apply ℝ W x).continuous.comp
              (BanachUltrapower.continuous_exp_clm.comp (continuous_id.smul continuous_const))))).intervalIntegrable _ _
      have hP_int : (L * L + (ω ^ 2 : ℝ) • 1) (∫ t in Set.Ioi (0 : ℝ), Real.cos (ω * t) • NormedSpace.exp (t • L) x) =
          -(L x) := by
        rw [← (L * L + (ω ^ 2 : ℝ) • 1).integral_comp_comm hint_g]
        exact tendsto_nhds_unique htend1 htend2
      refine ⟨P_inv, hP_right, hP_left, hPK, hPinv_norm, ?_⟩
      have hmul := congrArg P_inv hP_int
      rw [← mul_apply_eq_comp, hP_left, one_apply_eq_self] at hmul
      exact hmul
    -- Apply `hres_half` to `Lp := K - ε • 1` and `Lm := -K - ε • 1`!
    set Lp : W →L[ℝ] W := K - ε • 1
    set Lm : W →L[ℝ] W := -K - ε • 1
    have hLp_exp : ∀ t : ℝ, NormedSpace.exp (t • Lp) = Real.exp (-ε * t) • NormedSpace.exp (t • K) := fun t => by
      have hcomm : Commute (t • K) (-(t * ε) • (1 : W →L[ℝ] W)) := by
        change (t • K) * (-(t * ε) • 1) = (-(t * ε) • 1) * (t • K)
        simp
        exact smul_comm _ _ K
      have hsplit : t • Lp = t • K + (-(t * ε)) • (1 : W →L[ℝ] W) := by
        dsimp [Lp]; rw [smul_sub, smul_smul, sub_eq_add_neg, neg_smul]
      rw [hsplit, exp_add_of_commute_clm hcomm, exp_smul_one_clm, mul_smul_comm, mul_one]
      congr 1; ring
    have hLm_exp : ∀ t : ℝ, NormedSpace.exp (t • Lm) = Real.exp (-ε * t) • NormedSpace.exp ((-t) • K) := fun t => by
      have hcomm : Commute ((-t) • K) (-(t * ε) • (1 : W →L[ℝ] W)) := by
        change ((-t) • K) * (-(t * ε) • 1) = (-(t * ε) • 1) * ((-t) • K)
        simp
        exact smul_comm _ _ K
      have hsplit : t • Lm = (-t) • K + (-(t * ε)) • (1 : W →L[ℝ] W) := by
        dsimp [Lm]; rw [smul_sub, smul_neg, neg_smul, smul_smul, sub_eq_add_neg, neg_smul]
      rw [hsplit, exp_add_of_commute_clm hcomm, exp_smul_one_clm, mul_smul_comm, mul_one]
      congr 1; ring
    have hone : ε * ‖(1 : W →L[ℝ] W)‖ ≤ ε :=
      mul_le_of_le_one_right hε.le (show ‖(1 : W →L[ℝ] W)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)
    have hLp_norm : ‖Lp‖ ≤ ‖K‖ + ε := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      linarith
    have hLm_norm : ‖Lm‖ ≤ ‖K‖ + ε := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
      linarith
    obtain ⟨Pp_inv, hPp_r, hPp_l, hPp_K, hPp_n, hIp⟩ := hres_half Lp hLp_norm
      (by dsimp [Lp]; simp [sub_mul, mul_sub])
      (fun t _ => by rw [hLp_exp t, smul_apply, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, hK t x])
    obtain ⟨Pm_inv, hPm_r, hPm_l, hPm_K, hPm_n, hIm⟩ := hres_half Lm hLm_norm
      (by dsimp [Lm]; simp [sub_mul, mul_sub])
      (fun t _ => by rw [hLm_exp t, smul_apply, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, hK (-t) x])
    -- Split `∫_ℝ = ∫_{Ioi 0} + ∫_{Iic 0}` and substitute `t ↦ -t` on `Iic 0`!
    have hint_full : Integrable (fun t : ℝ => (Real.exp (-ε * |t|) * Real.cos (ω * t)) • NormedSpace.exp (t • K) x) volume := by
      have hcont : Continuous (fun t : ℝ => (Real.exp (-ε * |t|) * Real.cos (ω * t)) • NormedSpace.exp (t • K) x) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).smul
          ((ContinuousLinearMap.apply ℝ W x).continuous.comp
            (BanachUltrapower.continuous_exp_clm.comp (continuous_id.smul continuous_const)))
      have hexp_int : Integrable (fun t : ℝ => Real.exp (-ε * |t|)) volume := by
        have h1 : IntegrableOn (fun t : ℝ => Real.exp (-ε * t)) (Set.Ioi 0) volume :=
          integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0
        have h2 : IntegrableOn (fun t : ℝ => Real.exp (ε * t)) (Set.Iic 0) volume := by
          have := h1.comp_neg
          rw [Set.neg_Ioi, neg_zero] at this
          have hae : (Set.Iic (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Iio 0 := Iio_ae_eq_Iic.symm
          exact (this.congr_fun (fun t _ => by ring_nf) measurableSet_Iio).congr_set_ae hae
        rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
        refine IntegrableOn.union ?_ ?_
        · exact h2.congr_fun (fun t ht => by rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic
        · exact h1.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
      refine (hexp_int.mul_const ‖x‖).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hK t x]
      calc Real.exp (-ε * |t|) * |Real.cos (ω * t)| * ‖x‖
          ≤ Real.exp (-ε * |t|) * 1 * ‖x‖ := by gcongr; exact Real.abs_cos_le_one _
        _ = Real.exp (-ε * |t|) * ‖x‖ := by ring
    have hsplit : ∫ t : ℝ, (Real.exp (-ε * |t|) * Real.cos (ω * t)) • NormedSpace.exp (t • K) x =
        (∫ t in Set.Ioi (0 : ℝ), Real.cos (ω * t) • NormedSpace.exp (t • Lp) x) +
        (∫ t in Set.Ioi (0 : ℝ), Real.cos (ω * t) • NormedSpace.exp (t • Lm) x) := by
      have h1 := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint_full
      rw [Set.compl_Ioi] at h1
      rw [← h1]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [abs_of_pos ht, hLp_exp t, smul_apply, smul_smul, mul_comm]
      · have hneg := integral_comp_neg_Ioi (0 : ℝ)
            (fun t : ℝ => (Real.exp (-ε * |t|) * Real.cos (ω * t)) • NormedSpace.exp (t • K) x)
        rw [neg_zero] at hneg
        rw [← hneg]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [abs_neg, abs_of_pos ht, mul_neg, Real.cos_neg, hLm_exp t, smul_apply,
          smul_smul, mul_comm]
    rw [hsplit, hIp, hIm]
    -- Algebraic polynomial cancellation!
    have hsum_eq : Pp_inv (-(Lp x)) + Pm_inv (-(Lm x)) =
        (Pp_inv * Pm_inv) (((2 * ε) • ((ω ^ 2 + ε ^ 2 : ℝ) • (1 : W →L[ℝ] W) - K * K)) x) := by
      have hcomm_Pm : Pm_inv * (Lp * Lp + (ω ^ 2 : ℝ) • 1) = (Lp * Lp + (ω ^ 2 : ℝ) • 1) * Pm_inv := by
        have hLp_Pm : Pm_inv * Lp = Lp * Pm_inv := by
          dsimp [Lp]; rw [mul_sub, sub_mul, hPm_K, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
        rw [mul_add, add_mul, ← mul_assoc, hLp_Pm, mul_assoc, hLp_Pm, ← mul_assoc,
          mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      have hpoly : (Lm * Lm + (ω ^ 2 : ℝ) • 1) * (-Lp) + (Lp * Lp + (ω ^ 2 : ℝ) • 1) * (-Lm) =
          (2 * ε) • ((ω ^ 2 + ε ^ 2 : ℝ) • (1 : W →L[ℝ] W) - K * K) := by
        dsimp [Lp, Lm]
        simp only [neg_sub, sub_mul, mul_sub, add_mul, mul_add, neg_mul, mul_neg,
          smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, smul_add, smul_sub,
          smul_neg, mul_assoc]
        ext w
        simp only [add_apply, sub_apply,
          neg_apply, smul_apply,
          mul_apply_eq_comp, one_apply_eq_self]
        module
      have h1 : Pp_inv * (-Lp) + Pm_inv * (-Lm) =
          Pp_inv * Pm_inv * ((Lm * Lm + (ω ^ 2 : ℝ) • 1) * (-Lp) + (Lp * Lp + (ω ^ 2 : ℝ) • 1) * (-Lm)) := by
        rw [mul_add]
        have ht1 : Pp_inv * Pm_inv * ((Lm * Lm + (ω ^ 2 : ℝ) • 1) * (-Lp)) = Pp_inv * (-Lp) := by
          rw [← mul_assoc, mul_assoc Pp_inv Pm_inv, hPm_l, mul_one]
        have ht2 : Pp_inv * Pm_inv * ((Lp * Lp + (ω ^ 2 : ℝ) • 1) * (-Lm)) = Pm_inv * (-Lm) := by
          rw [← mul_assoc, mul_assoc Pp_inv Pm_inv, hcomm_Pm, ← mul_assoc Pp_inv, hPp_l, one_mul]
        rw [ht1, ht2]
      rw [hpoly] at h1
      exact (DFunLike.congr_fun h1 x).trans rfl
    rw [hsum_eq]
    calc ‖(Pp_inv * Pm_inv) (((2 * ε) • ((ω ^ 2 + ε ^ 2 : ℝ) • (1 : W →L[ℝ] W) - K * K)) x)‖
        ≤ ‖Pp_inv * Pm_inv‖ * ‖((2 * ε) • ((ω ^ 2 + ε ^ 2 : ℝ) • (1 : W →L[ℝ] W) - K * K)) x‖ :=
          (Pp_inv * Pm_inv).le_opNorm _
      _ ≤ (‖Pp_inv‖ * ‖Pm_inv‖) * (‖(2 * ε) • ((ω ^ 2 + ε ^ 2 : ℝ) • (1 : W →L[ℝ] W) - K * K)‖ * ‖x‖) := by
          gcongr; exact norm_mul_le _ _; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((1 / (a ^ 2 - (‖K‖ + ε) ^ 2)) * (1 / (a ^ 2 - (‖K‖ + ε) ^ 2))) *
            ((2 * ε * (ω ^ 2 + ε ^ 2 + ‖K‖ ^ 2)) * ‖x‖) := by
          gcongr
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr
          calc ‖(ω ^ 2 + ε ^ 2 : ℝ) • (1 : W →L[ℝ] W) - K * K‖
              ≤ ‖(ω ^ 2 + ε ^ 2 : ℝ) • (1 : W →L[ℝ] W)‖ + ‖K * K‖ := norm_sub_le _ _
            _ ≤ (ω ^ 2 + ε ^ 2) * 1 + ‖K‖ * ‖K‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by positivity)]
                exact add_le_add (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity))
                  (norm_mul_le K K)
            _ = ω ^ 2 + ε ^ 2 + ‖K‖ ^ 2 := by ring
      _ = 2 * ε * (ω ^ 2 + ε ^ 2 + ‖K‖ ^ 2) / (a ^ 2 - (‖K‖ + ε) ^ 2) ^ 2 * ‖x‖ := by
          rw [div_mul_div_comm, one_mul, ← sq]; ring
  -- Step 2: For any `M > b`, `bochnerGroupConv K (trapezoidKernel M (2 * M) - trapezoidKernel a b) x = 0`!
  have hinvar : ∀ M : ℝ, b < M →
      bochnerGroupConv K (trapezoidKernel M (2 * M)) x = bochnerGroupConv K (trapezoidKernel a b) x := by
    intro M hM
    have hM0 : 0 < M := (ha.trans hab).trans hM
    have h2M : M < 2 * M := by linarith
    set h : ℝ → ℝ := fun t => trapezoidKernel M (2 * M) t - trapezoidKernel a b t
    set hhat : ℝ → ℝ := fun ω =>
      (2 * M / (2 * M - M)) * triHat (2 * M) ω - (M / (2 * M - M)) * triHat M ω -
      ((b / (b - a)) * triHat b ω - (a / (b - a)) * triHat a ω)
    have hh_int : Integrable h volume :=
      (integrable_trapezoidKernel hM0 h2M).sub (integrable_trapezoidKernel ha hab)
    have hh_repr : ∀ t : ℝ, h t = (1 / (2 * Real.pi)) *
        ∫ ω in Set.Icc (-2 * M) (2 * M), hhat ω * Real.cos (ω * t) := fun t => by
      have hsub_int : ∀ r : ℝ, 0 < r → r ≤ 2 * M →
          ∫ ω in Set.Icc (-r) r, triHat r ω * Real.cos (ω * t) =
          ∫ ω in Set.Icc (-2 * M) (2 * M), triHat r ω * Real.cos (ω * t) := fun r hr hle => by
        symm
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet
          (Set.Icc_subset_Icc (by linarith) hle) (Eventually.of_forall fun ω hω => ?_)
        have hnot : ω ∉ Set.Icc (-r) r := hω.2
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        have hge : r ≤ |ω| := by
          rcases hnot with h1 | h1
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [show triHat r ω = 0 from max_eq_left (sub_nonpos.2 ((one_le_div hr).2 hge)), zero_mul]
      have hint_tri : ∀ r : ℝ, 0 < r → IntegrableOn (fun ω : ℝ => triHat r ω * Real.cos (ω * t))
          (Set.Icc (-2 * M) (2 * M)) volume := fun r _ =>
        ((continuous_const.max (continuous_const.sub (continuous_abs.div_const r))).mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const))).continuousOn.integrableOn_Icc
      dsimp [h, trapezoidKernel, hhat]
      rw [fejerKernel_eq_cosine_integral (by positivity : 0 < 2 * M) t,
        fejerKernel_eq_cosine_integral hM0 t,
        fejerKernel_eq_cosine_integral (ha.trans hab) t,
        fejerKernel_eq_cosine_integral ha t,
        show Set.Icc (-(2 * M)) (2 * M) = Set.Icc (-2 * M) (2 * M) by rw [neg_mul],
        hsub_int M hM0 (by linarith), hsub_int b (ha.trans hab) (by linarith),
        hsub_int a ha (by linarith)]
      have hlin : ∫ ω in Set.Icc (-2 * M) (2 * M),
          ((2 * M / (2 * M - M)) * triHat (2 * M) ω - (M / (2 * M - M)) * triHat M ω -
            ((b / (b - a)) * triHat b ω - (a / (b - a)) * triHat a ω)) * Real.cos (ω * t) =
          (2 * M / (2 * M - M)) * (∫ ω in Set.Icc (-2 * M) (2 * M), triHat (2 * M) ω * Real.cos (ω * t)) -
          (M / (2 * M - M)) * (∫ ω in Set.Icc (-2 * M) (2 * M), triHat M ω * Real.cos (ω * t)) -
          ((b / (b - a)) * (∫ ω in Set.Icc (-2 * M) (2 * M), triHat b ω * Real.cos (ω * t)) -
           (a / (b - a)) * (∫ ω in Set.Icc (-2 * M) (2 * M), triHat a ω * Real.cos (ω * t))) := by
        simp only [sub_mul, mul_assoc]
        have hint_m : ∀ (c r : ℝ), 0 < r → IntegrableOn (fun ω : ℝ => c * (triHat r ω * Real.cos (ω * t)))
            (Set.Icc (-2 * M) (2 * M)) volume := fun c r hr => (hint_tri r hr).const_mul c
        have h12 : IntegrableOn (fun ω : ℝ => (2 * M / (2 * M - M)) * (triHat (2 * M) ω * Real.cos (ω * t)) -
            (M / (2 * M - M)) * (triHat M ω * Real.cos (ω * t))) (Set.Icc (-2 * M) (2 * M)) volume :=
          (hint_m _ (2 * M) (by positivity)).sub (hint_m _ M hM0)
        have h34 : IntegrableOn (fun ω : ℝ => (b / (b - a)) * (triHat b ω * Real.cos (ω * t)) -
            (a / (b - a)) * (triHat a ω * Real.cos (ω * t))) (Set.Icc (-2 * M) (2 * M)) volume :=
          (hint_m _ b (ha.trans hab)).sub (hint_m _ a ha)
        rw [integral_sub h12 h34,
          integral_sub (hint_m _ (2 * M) (by positivity)) (hint_m _ M hM0),
          integral_sub (hint_m _ b (ha.trans hab)) (hint_m _ a ha),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hlin]; ring
    have hhhat_zero : ∀ ω : ℝ, |ω| ≤ a → hhat ω = 0 := fun ω hω => by
      have h1 := fourierReal_trapezoidKernel_eq_one hM0 h2M (hω.trans (hab.le.trans hM.le))
      have h2 := fourierReal_trapezoidKernel_eq_one ha hab hω
      rw [fourierReal_trapezoidKernel hM0 h2M] at h1
      rw [fourierReal_trapezoidKernel ha hab] at h2
      have h1R : (2 * M / (2 * M - M)) * triHat (2 * M) ω - (M / (2 * M - M)) * triHat M ω = 1 := by
        exact_mod_cast h1
      have h2R : (b / (b - a)) * triHat b ω - (a / (b - a)) * triHat a ω = 1 := by
        exact_mod_cast h2
      dsimp [hhat]; linarith
    have hhhat_cont : Continuous hhat := by
      have ht : ∀ r : ℝ, Continuous (triHat r) := fun r =>
        continuous_const.max (continuous_const.sub (continuous_abs.div_const r))
      exact ((continuous_const.mul (ht (2 * M))).sub (continuous_const.mul (ht M))).sub
        ((continuous_const.mul (ht b)).sub (continuous_const.mul (ht a)))
    -- Bound `|hhat ω| ≤ C_h` on `[-2 * M, 2 * M]`.
    obtain ⟨Ch, hCh⟩ := (isCompact_Icc (a := -2 * M) (b := 2 * M)).exists_bound_of_continuousOn hhhat_cont.continuousOn
    -- Consider `J(ε) := ∫ t, exp(-ε |t|) * h t • exp(t K) x` as `ε → 0⁺`:
    -- (A) `J(ε) → bochnerGroupConv K h x` by Dominated Convergence;
    -- (B) `J(ε) → 0` by Fubini + `hcos_res`!
    have hcont_exp : Continuous (fun t : ℝ => NormedSpace.exp (t • K) x) :=
      (ContinuousLinearMap.apply ℝ W x).continuous.comp
        (BanachUltrapower.continuous_exp_clm.comp (continuous_id.smul continuous_const))
    have hlim_A : Tendsto (fun ε : ℝ => ∫ t : ℝ, (Real.exp (-ε * |t|) * h t) • NormedSpace.exp (t • K) x)
        (𝓝[>] 0) (𝓝 (bochnerGroupConv K h x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t => |h t| * ‖x‖)
        (Eventually.of_forall fun ε =>
          ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
            hh_int.aestronglyMeasurable).smul hcont_exp.aestronglyMeasurable)
        (eventually_nhdsWithin_of_forall fun ε hε => Eventually.of_forall fun t => by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hK t x]
          have he1 : Real.exp (-ε * |t|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t, Set.mem_Ioi.1 hε])
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) he1) (norm_nonneg x))
        (hh_int.norm.mul_const ‖x‖)
        (Eventually.of_forall fun t => by
          have h1 : Tendsto (fun ε : ℝ => Real.exp (-ε * |t|) * h t) (𝓝[>] 0) (𝓝 (Real.exp (-0 * |t|) * h t)) :=
            ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul continuous_const).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          simpa using h1.smul tendsto_const_nhds)
    have hlim_B : Tendsto (fun ε : ℝ => ∫ t : ℝ, (Real.exp (-ε * |t|) * h t) • NormedSpace.exp (t • K) x)
        (𝓝[>] 0) (𝓝 0) := by
      have hJ_bound : ∀ ε : ℝ, 0 < ε → ε < (a - ‖K‖) / 2 →
          ‖∫ t : ℝ, (Real.exp (-ε * |t|) * h t) • NormedSpace.exp (t • K) x‖ ≤
            (1 / (2 * Real.pi)) * (4 * M) * (max Ch 0) *
              (2 * ε * ((2 * M) ^ 2 + ((a - ‖K‖) / 2) ^ 2 + ‖K‖ ^ 2) /
                (a ^ 2 - (‖K‖ + (a - ‖K‖) / 2) ^ 2) ^ 2 * ‖x‖) := by
        intro ε hε hε_lt
        have hexp_int : Integrable (fun t : ℝ => Real.exp (-ε * |t|)) volume := by
          have h1 : IntegrableOn (fun t : ℝ => Real.exp (-ε * t)) (Set.Ioi 0) volume :=
            integrableOn_exp_mul_Ioi (by linarith : -ε < 0) 0
          have h2 : IntegrableOn (fun t : ℝ => Real.exp (ε * t)) (Set.Iic 0) volume := by
            have := h1.comp_neg
            rw [Set.neg_Ioi, neg_zero] at this
            exact (this.congr_fun (fun t _ => by ring_nf) measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
          rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
          exact IntegrableOn.union
            (h2.congr_fun (fun t ht => by rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic)
            (h1.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi)
        -- Fubini swap on `ℝ × Set.Icc (-2 * M) (2 * M)`!
        let μI : Measure ℝ := volume.restrict (Set.Icc (-2 * M) (2 * M))
        have hFub_int : Integrable (Function.uncurry fun (t ω : ℝ) =>
            (hhat ω * (Real.exp (-ε * |t|) * Real.cos (ω * t))) • NormedSpace.exp (t • K) x)
            (volume.prod μI) := by
          have hcont_p : Continuous (Function.uncurry fun (t ω : ℝ) =>
              (hhat ω * (Real.exp (-ε * |t|) * Real.cos (ω * t))) • NormedSpace.exp (t • K) x) :=
            ((hhhat_cont.comp continuous_snd).mul
              ((Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp continuous_fst))).mul
                (Real.continuous_cos.comp (continuous_snd.mul continuous_fst)))).smul
              (hcont_exp.comp continuous_fst)
          have hdom : Integrable (fun p : ℝ × ℝ => (Real.exp (-ε * |p.1|) * ‖x‖) * (max Ch 0)) (volume.prod μI) :=
            (hexp_int.mul_const ‖x‖).mul_prod (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
          refine hdom.mono' hcont_p.aestronglyMeasurable ?_
          have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μI), p.2 ∈ Set.Icc (-2 * M) (2 * M) :=
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
          refine hae.mono fun p hp => ?_
          change ‖(hhat p.2 * (Real.exp (-ε * |p.1|) * Real.cos (p.2 * p.1))) • NormedSpace.exp (p.1 • K) x‖ ≤ _
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hK p.1 x]
          have h1 : |hhat p.2| ≤ max Ch 0 := (hCh p.2 hp).trans (le_max_left _ _)
          have h2 : |Real.cos (p.2 * p.1)| ≤ 1 := Real.abs_cos_le_one _
          calc |hhat p.2| * (Real.exp (-ε * |p.1|) * |Real.cos (p.2 * p.1)|) * ‖x‖
              ≤ (max Ch 0) * (Real.exp (-ε * |p.1|) * 1) * ‖x‖ := by gcongr
            _ = Real.exp (-ε * |p.1|) * ‖x‖ * max Ch 0 := by ring
        have hswap := MeasureTheory.integral_integral_swap hFub_int
        have hrew : ∫ t : ℝ, (Real.exp (-ε * |t|) * h t) • NormedSpace.exp (t • K) x =
            (1 / (2 * Real.pi)) • ∫ ω in Set.Icc (-2 * M) (2 * M),
              hhat ω • (∫ t : ℝ, (Real.exp (-ε * |t|) * Real.cos (ω * t)) • NormedSpace.exp (t • K) x) := by
          have h1 : (fun t : ℝ => (Real.exp (-ε * |t|) * h t) • NormedSpace.exp (t • K) x) =
              fun t : ℝ => (1 / (2 * Real.pi)) • ∫ ω in Set.Icc (-2 * M) (2 * M),
                (hhat ω * (Real.exp (-ε * |t|) * Real.cos (ω * t))) • NormedSpace.exp (t • K) x := by
            funext t
            have hmul_sc : Real.exp (-ε * |t|) * ((1 / (2 * Real.pi)) *
                ∫ ω in Set.Icc (-2 * M) (2 * M), hhat ω * Real.cos (ω * t)) =
                (1 / (2 * Real.pi)) * ∫ ω in Set.Icc (-2 * M) (2 * M),
                  hhat ω * (Real.exp (-ε * |t|) * Real.cos (ω * t)) := by
              rw [mul_left_comm, ← integral_const_mul]
              congr 1
              refine setIntegral_congr_fun measurableSet_Icc fun ω _ => by ring
            rw [hh_repr t, hmul_sc, mul_smul, integral_smul_const]
          rw [h1, integral_smul, hswap]
          congr 1
          refine setIntegral_congr_fun measurableSet_Icc fun ω _ => ?_
          rw [← integral_smul]
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only
          rw [mul_smul]
        rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hinner_b : ∀ ω ∈ Set.Icc (-2 * M) (2 * M),
            ‖hhat ω • (∫ t : ℝ, (Real.exp (-ε * |t|) * Real.cos (ω * t)) • NormedSpace.exp (t • K) x)‖ ≤
              (max Ch 0) * (2 * ε * ((2 * M) ^ 2 + ((a - ‖K‖) / 2) ^ 2 + ‖K‖ ^ 2) /
                (a ^ 2 - (‖K‖ + (a - ‖K‖) / 2) ^ 2) ^ 2 * ‖x‖) := by
          intro ω hω
          by_cases hle : |ω| ≤ a
          · rw [hhhat_zero ω hle, zero_smul, norm_zero]
            have hden : 0 < a ^ 2 - (‖K‖ + (a - ‖K‖) / 2) ^ 2 := by nlinarith [norm_nonneg K]
            positivity
          · push Not at hle
            rw [norm_smul, Real.norm_eq_abs]
            have h1 : |hhat ω| ≤ max Ch 0 := (hCh ω hω).trans (le_max_left _ _)
            have h2 := hcos_res ε ω hε hε_lt hle.le
            have hω_sq : ω ^ 2 ≤ (2 * M) ^ 2 := by
              rw [← sq_abs ω]; exact pow_le_pow_left₀ (abs_nonneg ω) (abs_le.2 ⟨by linarith [hω.1], hω.2⟩) 2
            have hε_sq : ε ^ 2 ≤ ((a - ‖K‖) / 2) ^ 2 := pow_le_pow_left₀ hε.le hε_lt.le 2
            have hd_pos1 : 0 < a ^ 2 - (‖K‖ + (a - ‖K‖) / 2) ^ 2 := by nlinarith [norm_nonneg K]
            have hd_le : a ^ 2 - (‖K‖ + (a - ‖K‖) / 2) ^ 2 ≤ a ^ 2 - (‖K‖ + ε) ^ 2 := by
              nlinarith [norm_nonneg K]
            have hfrac : 2 * ε * (ω ^ 2 + ε ^ 2 + ‖K‖ ^ 2) / (a ^ 2 - (‖K‖ + ε) ^ 2) ^ 2 ≤
                2 * ε * ((2 * M) ^ 2 + ((a - ‖K‖) / 2) ^ 2 + ‖K‖ ^ 2) /
                  (a ^ 2 - (‖K‖ + (a - ‖K‖) / 2) ^ 2) ^ 2 := by
              gcongr
            exact (mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfrac (norm_nonneg x)) (le_max_right _ _))
        have hint_b := norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hinner_b
        have hvol : volume.real (Set.Icc (-2 * M) (2 * M)) = 4 * M := by
          rw [Real.volume_real_Icc_of_le (by linarith)]; ring
        rw [hvol] at hint_b
        calc (1 / (2 * Real.pi)) * ‖∫ ω in Set.Icc (-2 * M) (2 * M),
                hhat ω • (∫ t : ℝ, (Real.exp (-ε * |t|) * Real.cos (ω * t)) • NormedSpace.exp (t • K) x)‖
            ≤ (1 / (2 * Real.pi)) * ((max Ch 0) * (2 * ε * ((2 * M) ^ 2 + ((a - ‖K‖) / 2) ^ 2 + ‖K‖ ^ 2) /
                (a ^ 2 - (‖K‖ + (a - ‖K‖) / 2) ^ 2) ^ 2 * ‖x‖) * (4 * M)) :=
              mul_le_mul_of_nonneg_left hint_b (by positivity)
          _ = (1 / (2 * Real.pi)) * (4 * M) * (max Ch 0) *
                (2 * ε * ((2 * M) ^ 2 + ((a - ‖K‖) / 2) ^ 2 + ‖K‖ ^ 2) /
                  (a ^ 2 - (‖K‖ + (a - ‖K‖) / 2) ^ 2) ^ 2 * ‖x‖) := by ring
      refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero'
        (g := fun ε : ℝ => (1 / (2 * Real.pi)) * (4 * M) * (max Ch 0) *
          (2 * ε * ((2 * M) ^ 2 + ((a - ‖K‖) / 2) ^ 2 + ‖K‖ ^ 2) /
            (a ^ 2 - (‖K‖ + (a - ‖K‖) / 2) ^ 2) ^ 2 * ‖x‖))
        (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
      · have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo 0 ((a - ‖K‖) / 2) :=
          Ioo_mem_nhdsGT (by linarith)
        exact hev.mono fun ε hε => hJ_bound ε hε.1 hε.2
      · have hcont_r : Continuous (fun ε : ℝ =>
            (1 / (2 * Real.pi)) * (4 * M) * (max Ch 0) *
              (2 * ε * ((2 * M) ^ 2 + ((a - ‖K‖) / 2) ^ 2 + ‖K‖ ^ 2) /
                (a ^ 2 - (‖K‖ + (a - ‖K‖) / 2) ^ 2) ^ 2 * ‖x‖)) := by fun_prop
        simpa using (hcont_r.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hh0 : bochnerGroupConv K h x = 0 := tendsto_nhds_unique hlim_A hlim_B
    have hsub_conv : bochnerGroupConv K h x =
        bochnerGroupConv K (trapezoidKernel M (2 * M)) x - bochnerGroupConv K (trapezoidKernel a b) x := by
      have hint1 : Integrable (fun t : ℝ => trapezoidKernel M (2 * M) t • NormedSpace.exp (t • K) x) volume :=
        ((integrable_trapezoidKernel hM0 h2M).norm.mul_const ‖x‖).mono'
          ((integrable_trapezoidKernel hM0 h2M).aestronglyMeasurable.smul hcont_exp.aestronglyMeasurable)
          (Eventually.of_forall fun t => by rw [norm_smul, hK t x])
      have hint2 : Integrable (fun t : ℝ => trapezoidKernel a b t • NormedSpace.exp (t • K) x) volume :=
        ((integrable_trapezoidKernel ha hab).norm.mul_const ‖x‖).mono'
          ((integrable_trapezoidKernel ha hab).aestronglyMeasurable.smul hcont_exp.aestronglyMeasurable)
          (Eventually.of_forall fun t => by rw [norm_smul, hK t x])
      unfold bochnerGroupConv
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp [h, sub_smul]
    exact sub_eq_zero.1 (hsub_conv.symm.trans hh0)
  -- Step 3: Take `M → ∞`! `bochnerGroupConv K (trapezoidKernel M (2 * M)) x = 2 • fejer(2M) - fejer(M) → 2 • x - x = x`!
  have hlim_trap : Tendsto (fun M : ℝ => bochnerGroupConv K (trapezoidKernel M (2 * M)) x) atTop (𝓝 x) := by
    have h1 := (tendsto_bochnerGroupConv_fejerKernel hK x).comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
    have h2 := tendsto_bochnerGroupConv_fejerKernel hK x
    have hlim : Tendsto (fun M : ℝ => (2 : ℝ) • bochnerGroupConv K (fejerKernel (2 * M)) x -
        bochnerGroupConv K (fejerKernel M) x) atTop (𝓝 ((2 : ℝ) • x - x)) :=
      (h1.const_smul (2 : ℝ)).sub h2
    have h2x : (2 : ℝ) • x - x = x := by rw [two_smul, add_sub_cancel_right]
    rw [h2x] at hlim
    refine hlim.congr' (eventually_gt_atTop 0 |>.mono fun M hM => ?_)
    have hcont_exp : Continuous (fun t : ℝ => NormedSpace.exp (t • K) x) :=
      (ContinuousLinearMap.apply ℝ W x).continuous.comp
        (BanachUltrapower.continuous_exp_clm.comp (continuous_id.smul continuous_const))
    have hint1 : Integrable (fun t : ℝ => fejerKernel (2 * M) t • NormedSpace.exp (t • K) x) volume :=
      ((integrable_fejerKernel (r := 2 * M) (by positivity)).norm.mul_const ‖x‖).mono'
        ((integrable_fejerKernel (r := 2 * M) (by positivity)).aestronglyMeasurable.smul hcont_exp.aestronglyMeasurable)
        (Eventually.of_forall fun t => by rw [norm_smul, hK t x])
    have hint2 : Integrable (fun t : ℝ => fejerKernel M t • NormedSpace.exp (t • K) x) volume :=
      ((integrable_fejerKernel hM).norm.mul_const ‖x‖).mono'
        ((integrable_fejerKernel hM).aestronglyMeasurable.smul hcont_exp.aestronglyMeasurable)
        (Eventually.of_forall fun t => by rw [norm_smul, hK t x])
    have hint1' : Integrable (fun t : ℝ => (2 : ℝ) • (fejerKernel (2 * M) t • NormedSpace.exp (t • K) x)) volume :=
      hint1.smul (2 : ℝ)
    unfold bochnerGroupConv trapezoidKernel
    rw [← integral_smul, ← integral_sub hint1' hint2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hc1 : 2 * M / (2 * M - M) = 2 := by field_simp [hM.ne']; ring
    have hc2 : M / (2 * M - M) = 1 := by field_simp [hM.ne']; ring
    dsimp only
    rw [hc1, hc2, one_mul, sub_smul, smul_smul]
  have hconst : Tendsto (fun M : ℝ => bochnerGroupConv K (trapezoidKernel M (2 * M)) x) atTop
      (𝓝 (bochnerGroupConv K (trapezoidKernel a b) x)) :=
    tendsto_const_nhds.congr' (eventually_gt_atTop b |>.mono fun M hM => (hinvar M hM).symm)
  exact tendsto_nhds_unique hconst hlim_trap

/-- Frequency-shifted trapezoid kernel `e^{-i ω₀ t} trapezoidKernel a b t` (`fourierComplex`
equals `1` on `[ω₀ - a, ω₀ + a]` and `0` outside `(ω₀ - b, ω₀ + b)`). -/
noncomputable def shiftedTrap (ω₀ a b t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (ω₀ : ℂ) * (t : ℂ)) * (trapezoidKernel a b t : ℂ)

theorem continuous_shiftedTrap (ω₀ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Continuous (shiftedTrap ω₀ a b) := by
  unfold shiftedTrap
  exact (Complex.continuous_exp.comp (by fun_prop)).mul
    (Complex.continuous_ofReal.comp (continuous_trapezoidKernel ha hab))

theorem integrable_shiftedTrap (ω₀ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Integrable (shiftedTrap ω₀ a b) volume := by
  refine (integrable_trapezoidKernel ha hab).norm.mono'
    (continuous_shiftedTrap ω₀ ha hab).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  unfold shiftedTrap
  rw [norm_mul, show -Complex.I * (ω₀ : ℂ) * (t : ℂ) = ((-(ω₀ * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

theorem bounded_shiftedTrap (ω₀ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖shiftedTrap ω₀ a b t‖ ≤ M := by
  obtain ⟨M, hM, hMb⟩ := bounded_trapezoidKernel ha hab
  refine ⟨M, hM, fun t => ?_⟩
  unfold shiftedTrap
  rw [norm_mul, show -Complex.I * (ω₀ : ℂ) * (t : ℂ) = ((-(ω₀ * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hMb t

theorem fourierComplex_shiftedTrap (ω₀ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (ω : ℝ) :
    fourierComplex (shiftedTrap ω₀ a b) ω = fourierReal (trapezoidKernel a b) (ω - ω₀) := by
  have _ := And.intro ha hab
  unfold fourierComplex fourierReal shiftedTrap
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem fourierComplex_shiftedTrap_eq_one (ω₀ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {ω : ℝ} (hω : |ω - ω₀| ≤ a) : fourierComplex (shiftedTrap ω₀ a b) ω = 1 := by
  rw [fourierComplex_shiftedTrap ω₀ ha hab ω]
  exact fourierReal_trapezoidKernel_eq_one ha hab hω

theorem fourierComplex_shiftedTrap_eq_zero (ω₀ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {ω : ℝ} (hω : b ≤ |ω - ω₀|) : fourierComplex (shiftedTrap ω₀ a b) ω = 0 := by
  rw [fourierComplex_shiftedTrap ω₀ ha hab ω]
  exact fourierReal_trapezoidKernel_eq_zero ha hab hω

end FourierBandFilter

section BochnerArvesonKit

variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Adjoint of `exp(i t A)` for a self-adjoint operator `A` is `exp(-i t A)`. -/
theorem exp_I_smul_adjoint {A : ℋ →L[ℂ] ℋ} (hA : A† = A) (t : ℝ) :
    (NormedSpace.exp (((t : ℂ) * Complex.I) • A))† =
      NormedSpace.exp (((-t : ℂ) * Complex.I) • A) := by
  have h1 : ∀ k : ℕ, ((((t : ℂ) * Complex.I) • A) ^ k)† =
      ((((-t : ℂ) * Complex.I) • A) ^ k) := fun k => by
    induction k with
    | zero => simpa using adjoint_one_eq (𝕜 := ℂ) (H := ℋ)
    | succ k ih =>
      rw [pow_succ, pow_succ', adjoint_mul_eq, ih, map_smulₛₗ, starRingEnd_apply,
        star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, hA]
      congr 1; ext v; simp [mul_comm]
  have hterm : ∀ k : ℕ,
      (((k.factorial : ℂ)⁻¹ • (((t : ℂ) * Complex.I) • A) ^ k)†) =
        (k.factorial : ℂ)⁻¹ • (((-t : ℂ) * Complex.I) • A) ^ k := fun k => by
    rw [map_smulₛₗ, starRingEnd_apply, star_inv₀, Complex.star_def, map_natCast, h1 k]
  have hsum : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (((t : ℂ) * Complex.I) • A) ^ k)
      (NormedSpace.exp (((t : ℂ) * Complex.I) • A)) := by
    have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (((t : ℂ) * Complex.I) • A)
    simpa [div_eq_inv_mul, smul_eq_mul, inv_mul_eq_div] using this
  have hsum_adj : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (((-t : ℂ) * Complex.I) • A) ^ k)
      (NormedSpace.exp (((-t : ℂ) * Complex.I) • A)) := by
    have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (((-t : ℂ) * Complex.I) • A)
    simpa [div_eq_inv_mul, smul_eq_mul, inv_mul_eq_div] using this
  have hcont : Continuous (ContinuousLinearMap.adjoint : (ℋ →L[ℂ] ℋ) → (ℋ →L[ℂ] ℋ)) :=
    ContinuousLinearMap.adjoint.continuous
  have hmap : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • (((t : ℂ) * Complex.I) • A) ^ k)†)
      ((NormedSpace.exp (((t : ℂ) * Complex.I) • A))†) :=
    hsum.map (ContinuousLinearMap.adjoint.toLinearMap.toAddMonoidHom) hcont
  simp_rw [hterm] at hmap
  exact hmap.unique hsum_adj

/-- `exp(i t A)` is a unitary isometry when `A† = A`. -/
theorem norm_exp_I_smul {A : ℋ →L[ℂ] ℋ} (hA : A† = A) (t : ℝ) (v : ℋ) :
    ‖NormedSpace.exp (((t : ℂ) * Complex.I) • A) v‖ = ‖v‖ := by
  have hmul : NormedSpace.exp (((-t : ℂ) * Complex.I) • A) *
      NormedSpace.exp (((t : ℂ) * Complex.I) • A) = 1 := by
    have hcomm : Commute (((-t : ℂ) * Complex.I) • A) (((t : ℂ) * Complex.I) • A) :=
      ((Commute.refl A).smul_left _).smul_right _
    rw [← exp_add_of_commute_clmC hcomm]
    have h0 : ((-t : ℂ) * Complex.I) • A + ((t : ℂ) * Complex.I) • A = 0 := by
      rw [← add_smul]; simp
    rw [h0, NormedSpace.exp_zero]
  have hsq : ‖NormedSpace.exp (((t : ℂ) * Complex.I) • A) v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : ⟪NormedSpace.exp (((t : ℂ) * Complex.I) • A) v,
        NormedSpace.exp (((t : ℂ) * Complex.I) • A) v⟫_ℂ = ⟪v, v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, exp_I_smul_adjoint hA t]
      change ⟪(NormedSpace.exp (((-t : ℂ) * Complex.I) • A) *
        NormedSpace.exp (((t : ℂ) * Complex.I) • A)) v, v⟫_ℂ = ⟪v, v⟫_ℂ
      rw [hmul, one_apply_eq_self]
    have hre := congrArg RCLike.re h1
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hre
    simpa [RCLike.re_to_complex, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  nlinarith [norm_nonneg (NormedSpace.exp (((t : ℂ) * Complex.I) • A) v), norm_nonneg v]

set_option maxHeartbeats 400000 in
theorem norm_adGroupC_eq {A : ℋ →L[ℂ] ℋ} (hA : A† = A) (t : ℝ) (B : ℋ →L[ℂ] ℋ) :
    ‖NormedSpace.exp (((t : ℂ) * Complex.I) • A) * B *
      NormedSpace.exp (((-t : ℂ) * Complex.I) • A)‖ = ‖B‖ := by
  have hle : ∀ (s : ℝ) (C : ℋ →L[ℂ] ℋ),
      ‖NormedSpace.exp (((s : ℂ) * Complex.I) • A) * C *
        NormedSpace.exp (((-s : ℂ) * Complex.I) • A)‖ ≤ ‖C‖ := fun s C => by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun v => ?_
    change ‖NormedSpace.exp (((s : ℂ) * Complex.I) • A)
      (C (NormedSpace.exp (((-s : ℂ) * Complex.I) • A) v))‖ ≤ ‖C‖ * ‖v‖
    rw [norm_exp_I_smul hA s]
    calc ‖C (NormedSpace.exp (((-s : ℂ) * Complex.I) • A) v)‖
        ≤ ‖C‖ * ‖NormedSpace.exp (((-s : ℂ) * Complex.I) • A) v‖ := C.le_opNorm _
      _ = ‖C‖ * ‖v‖ := by
          have := norm_exp_I_smul hA (-s) v
          simpa using congrArg (‖C‖ * ·) this
  apply le_antisymm (hle t B)
  have hback : NormedSpace.exp (((-t : ℂ) * Complex.I) • A) *
      (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * B *
        NormedSpace.exp (((-t : ℂ) * Complex.I) • A)) *
      NormedSpace.exp (((t : ℂ) * Complex.I) • A) = B := by
    have hc1 : NormedSpace.exp (((-t : ℂ) * Complex.I) • A) *
        NormedSpace.exp (((t : ℂ) * Complex.I) • A) = 1 := by
      rw [← exp_add_of_commute_clmC (((Commute.refl A).smul_left _).smul_right _), ← add_smul,
        show ((-t : ℂ) * Complex.I + (t : ℂ) * Complex.I) = 0 by ring, zero_smul, NormedSpace.exp_zero]
    calc _ = (NormedSpace.exp (((-t : ℂ) * Complex.I) • A) *
            NormedSpace.exp (((t : ℂ) * Complex.I) • A)) * B *
            (NormedSpace.exp (((-t : ℂ) * Complex.I) • A) *
            NormedSpace.exp (((t : ℂ) * Complex.I) • A)) := by simp only [mul_assoc]
      _ = B := by rw [hc1, one_mul, mul_one]
  have hle' := hle (-t) (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * B *
      NormedSpace.exp (((-t : ℂ) * Complex.I) • A))
  rw [Complex.ofReal_neg, neg_neg] at hle'
  rw [hback] at hle'
  exact hle'

theorem continuous_exp_clm_ℂ (A : ℋ →L[ℂ] ℋ) :
    Continuous (fun t : ℝ => NormedSpace.exp (((t : ℂ) * Complex.I) • A)) := by
  have hexp : Continuous (fun S : ℋ →L[ℂ] ℋ => NormedSpace.exp S) := by
    rw [continuous_iff_continuousAt]
    intro S₀
    set R : ℝ := ‖S₀‖ + 1
    have hmem : Metric.ball (0 : ℋ →L[ℂ] ℋ) R ∈ 𝓝 S₀ :=
      Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    refine ContinuousOn.continuousAt (s := Metric.ball 0 R) ?_ hmem
    have heq : (fun S : ℋ →L[ℂ] ℋ => NormedSpace.exp S) =
        fun S => ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • S ^ k) :=
      funext fun S => by
        have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) S
        simpa [div_eq_inv_mul, smul_eq_mul] using this.tsum_eq.symm
    rw [heq]
    refine continuousOn_tsum (u := fun k : ℕ => R ^ k / (k.factorial : ℝ))
      (fun k => ((continuous_pow k).const_smul ((k.factorial : ℂ)⁻¹)).continuousOn)
      (Real.summable_pow_div_factorial R) fun k S hS => ?_
    rw [Metric.mem_ball, dist_zero_right] at hS
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    cases k with
    | zero =>
      simp only [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ m =>
      exact (norm_pow_le' S (Nat.succ_pos m)).trans
        (pow_le_pow_left₀ (norm_nonneg S) hS.le (m + 1))
  exact hexp.comp (by fun_prop)

theorem continuous_adGroupC (A B : ℋ →L[ℂ] ℋ) :
    Continuous (fun t : ℝ => NormedSpace.exp (((t : ℂ) * Complex.I) • A) * B *
      NormedSpace.exp (((-t : ℂ) * Complex.I) • A)) := by
  have h1 := continuous_exp_clm_ℂ A
  have h2 : Continuous (fun t : ℝ => NormedSpace.exp (((-t : ℂ) * Complex.I) • A)) := by
    have := h1.comp continuous_neg
    simpa only [Function.comp_def, Complex.ofReal_neg] using this
  exact (h1.mul continuous_const).mul h2

theorem integrable_adGroupC {A : ℋ →L[ℂ] ℋ} (hA : A† = A) {f : ℝ → ℂ}
    (hf : Integrable f volume) (B : ℋ →L[ℂ] ℋ) :
    Integrable (fun t : ℝ => f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * B *
      NormedSpace.exp (((-t : ℂ) * Complex.I) • A))) volume := by
  refine (hf.norm.mul_const ‖B‖).mono'
    (hf.aestronglyMeasurable.smul (continuous_adGroupC A B).aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  rw [norm_smul, norm_adGroupC_eq hA t B]

theorem bochnerAdConvC_norm_le {A : ℋ →L[ℂ] ℋ} (hA : A† = A) {f : ℝ → ℂ}
    (hf : Integrable f volume) (B : ℋ →L[ℂ] ℋ) :
    ‖bochnerAdConvC A f B‖ ≤ (∫ t : ℝ, ‖f t‖) * ‖B‖ := by
  have _ := hf
  unfold bochnerAdConvC
  refine (norm_integral_le_integral_norm _).trans ?_
  have hEq : (fun t : ℝ => ‖f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * B *
      NormedSpace.exp (((-t : ℂ) * Complex.I) • A))‖) = fun t => ‖f t‖ * ‖B‖ := by
    ext t; rw [norm_smul, norm_adGroupC_eq hA t B]
  rw [hEq, integral_mul_const]

theorem bochnerAdConvC_add_f {A : ℋ →L[ℂ] ℋ} (hA : A† = A) {f g : ℝ → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (B : ℋ →L[ℂ] ℋ) :
    bochnerAdConvC A (fun t => f t + g t) B = bochnerAdConvC A f B + bochnerAdConvC A g B := by
  unfold bochnerAdConvC
  simp_rw [add_smul]
  exact integral_add (integrable_adGroupC hA hf B) (integrable_adGroupC hA hg B)

theorem bochnerAdConvC_smul_f (A : ℋ →L[ℂ] ℋ) (c : ℂ) (f : ℝ → ℂ) (B : ℋ →L[ℂ] ℋ) :
    bochnerAdConvC A (fun t => c * f t) B = c • bochnerAdConvC A f B := by
  unfold bochnerAdConvC
  simp_rw [mul_smul]
  exact integral_smul c _

theorem bochnerAdConvC_add_B {A : ℋ →L[ℂ] ℋ} (hA : A† = A) {f : ℝ → ℂ}
    (hf : Integrable f volume) (B₁ B₂ : ℋ →L[ℂ] ℋ) :
    bochnerAdConvC A f (B₁ + B₂) = bochnerAdConvC A f B₁ + bochnerAdConvC A f B₂ := by
  unfold bochnerAdConvC
  have hEq : (fun t : ℝ => f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * (B₁ + B₂) *
      NormedSpace.exp (((-t : ℂ) * Complex.I) • A))) =
      fun t => f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * B₁ *
        NormedSpace.exp (((-t : ℂ) * Complex.I) • A)) +
      f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * B₂ *
        NormedSpace.exp (((-t : ℂ) * Complex.I) • A)) := by
    ext t; rw [mul_add, add_mul, smul_add]
  rw [hEq]
  exact integral_add (integrable_adGroupC hA hf B₁) (integrable_adGroupC hA hf B₂)

theorem bochnerAdConvC_smul_B (A : ℋ →L[ℂ] ℋ) (f : ℝ → ℂ) (c : ℂ) (B : ℋ →L[ℂ] ℋ) :
    bochnerAdConvC A f (c • B) = c • bochnerAdConvC A f B := by
  unfold bochnerAdConvC
  have hEq : (fun t : ℝ => f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * (c • B) *
      NormedSpace.exp (((-t : ℂ) * Complex.I) • A))) =
      fun t => c • (f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * B *
        NormedSpace.exp (((-t : ℂ) * Complex.I) • A))) := by
    ext t; rw [mul_smul_comm, smul_mul_assoc, smul_comm]
  rw [hEq, integral_smul]

theorem bochnerAdConvC_adjoint {A : ℋ →L[ℂ] ℋ} (hA : A† = A) {f : ℝ → ℂ}
    (hf : Integrable f volume) (B : ℋ →L[ℂ] ℋ) :
    (bochnerAdConvC A f B)† = bochnerAdConvC A (fun t => star (f t)) (B†) := by
  unfold bochnerAdConvC
  -- Use `ℝ`-linear continuous map `adjoint` to pull through the Bochner integral.
  let adjR : (ℋ →L[ℂ] ℋ) →L[ℝ] (ℋ →L[ℂ] ℋ) :=
    { toFun := fun T => T†
      map_add' := fun S T => map_add _ S T
      map_smul' := fun r T => by
        change ((r : ℂ) • T)† = (r : ℂ) • (T†)
        rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
      cont := ContinuousLinearMap.adjoint.continuous }
  change adjR (∫ t : ℝ, _) = _
  rw [← adjR.integral_comp_comm (integrable_adGroupC hA hf B)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change (f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * B *
    NormedSpace.exp (((-t : ℂ) * Complex.I) • A)))† = _
  rw [map_smulₛₗ, starRingEnd_apply, adjoint_mul_eq, adjoint_mul_eq,
    exp_I_smul_adjoint hA t]
  have hneg : (NormedSpace.exp (((-t : ℂ) * Complex.I) • A))† =
      NormedSpace.exp (((t : ℂ) * Complex.I) • A) := by
    have := exp_I_smul_adjoint hA (-t)
    simpa [Complex.ofReal_neg] using this
  dsimp only
  rw [hneg, ← mul_assoc]

/-- Compression by a commuting operator commutes with `bochnerAdConvC`, hence shrinks
`arvesonSpec`. -/
theorem bochnerAdConvC_compress {A P : ℋ →L[ℂ] ℋ} (hA : A† = A) (hPA : P * A = A * P)
    {f : ℝ → ℂ} (hf : Integrable f volume) (B : ℋ →L[ℂ] ℋ) :
    bochnerAdConvC A f (P * B * P) = P * bochnerAdConvC A f B * P := by
  have hPexp : ∀ s : ℝ, P * NormedSpace.exp (((s : ℂ) * Complex.I) • A) =
      NormedSpace.exp (((s : ℂ) * Complex.I) • A) * P := fun s => by
    have hc : Commute P (((s : ℂ) * Complex.I) • A) :=
      (show Commute P A from hPA).smul_right _
    exact hc.exp_right
  let compL : (ℋ →L[ℂ] ℋ) →L[ℂ] (ℋ →L[ℂ] ℋ) :=
    (ContinuousLinearMap.mul ℂ (ℋ →L[ℂ] ℋ) P).comp
      ((ContinuousLinearMap.mul ℂ (ℋ →L[ℂ] ℋ)).flip P)
  have hcomp_eq : ∀ T : ℋ →L[ℂ] ℋ, compL T = P * T * P := fun T => by
    simp [compL, mul_assoc]
  rw [← hcomp_eq (bochnerAdConvC A f B)]
  unfold bochnerAdConvC
  rw [← compL.integral_comp_comm (integrable_adGroupC hA hf B)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [hcomp_eq, mul_smul_comm, smul_mul_assoc]
  congr 1
  calc NormedSpace.exp (((t : ℂ) * Complex.I) • A) * (P * B * P) *
        NormedSpace.exp (((-t : ℂ) * Complex.I) • A)
      = (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * P) * B *
        (P * NormedSpace.exp (((-t : ℂ) * Complex.I) • A)) := by simp only [mul_assoc]
    _ = (P * NormedSpace.exp (((t : ℂ) * Complex.I) • A)) * B *
        (NormedSpace.exp (((-t : ℂ) * Complex.I) • A) * P) := by
          have hPneg := hPexp (-t)
          rw [Complex.ofReal_neg] at hPneg
          rw [← hPexp t, hPneg]
    _ = P * (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * B *
        NormedSpace.exp (((-t : ℂ) * Complex.I) • A)) * P := by simp only [mul_assoc]

theorem arvesonSpec_compress_subset {A P : ℋ →L[ℂ] ℋ} (hA : A† = A) (hPA : P * A = A * P)
    (B : ℋ →L[ℂ] ℋ) : arvesonSpec A (P * B * P) ⊆ arvesonSpec A B := by
  intro ω hω f hf h0
  apply hω f hf
  rw [bochnerAdConvC_compress hA hPA hf B, h0, mul_zero, zero_mul]

/-- The shear `(s, u) ↦ (s, u - s)` preserves Lebesgue measure on `ℝ × ℝ`. -/
private theorem measurePreserving_shear :
    MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1)) (volume.prod volume)
      (volume.prod volume) :=
  MeasurePreserving.skew_product (f := id) (g := fun x y => y - x) (MeasurePreserving.id volume)
    (show Measurable (fun p : ℝ × ℝ => p.2 - p.1) from measurable_snd.sub measurable_fst)
    (Eventually.of_forall fun x => (measurePreserving_sub_right volume x).map_eq)

/-- Convolution of two `L¹(ℝ, ℂ)` functions. -/
noncomputable def convC (f g : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ s : ℝ, f s * g (u - s)

theorem integrable_convC {f g : ℝ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (convC f g) volume := by
  have hprod : Integrable (fun p : ℝ × ℝ => f p.1 * g (p.2 - p.1)) (volume.prod volume) := by
    have h0 : Integrable (fun p : ℝ × ℝ => f p.1 * g p.2) (volume.prod volume) := hf.mul_prod hg
    have hshift : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1))
        (volume.prod volume) (volume.prod volume) := measurePreserving_shear
    exact hshift.integrable_comp_of_integrable h0
  exact hprod.integral_prod_right

theorem continuous_convC {f g : ℝ → ℂ} (hf : Integrable f volume) (hg_cont : Continuous g)
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖g t‖ ≤ M) :
    Continuous (convC f g) := by
  obtain ⟨M, hM, hMb⟩ := hg_bdd
  refine continuous_of_dominated (bound := fun s => ‖f s‖ * M) ?_ ?_ (hf.norm.mul_const M) ?_
  · intro u
    exact hf.aestronglyMeasurable.mul
      (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · intro u
    filter_upwards with s
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hMb (u - s)) (norm_nonneg _)
  · filter_upwards with s
    exact continuous_const.mul (hg_cont.comp (continuous_id.sub continuous_const))

theorem fourierComplex_convC {f g : ℝ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume)
    (ω : ℝ) : fourierComplex (convC f g) ω = fourierComplex f ω * fourierComplex g ω := by
  unfold fourierComplex convC
  have hprod : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (Complex.I * (ω : ℂ) * (p.1 : ℂ)) * (f p.2 * g (p.1 - p.2)))
      (volume.prod volume) := by
    have h0 : Integrable (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2)) (volume.prod volume) := by
      have h1 : Integrable (fun p : ℝ × ℝ => g p.1 * f p.2) (volume.prod volume) := hg.mul_prod hf
      have hshift : MeasurePreserving (fun p : ℝ × ℝ => (p.1 - p.2, p.2))
          (volume.prod volume) (volume.prod volume) := by
        have hswap : MeasurePreserving Prod.swap (volume.prod volume) (volume.prod volume) :=
          Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        have hskew : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 - p.1))
            (volume.prod volume) (volume.prod volume) := measurePreserving_shear
        exact (hswap.comp hskew).comp hswap
      simpa [mul_comm, Function.comp_def] using hshift.integrable_comp_of_integrable h1
    refine h0.norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul h0.aestronglyMeasurable
    · rw [norm_mul, show Complex.I * (ω : ℂ) * (p.1 : ℂ) = ((ω * p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
  calc (∫ u : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * ∫ s : ℝ, f s * g (u - s))
      = ∫ u : ℝ, ∫ s : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * (f s * g (u - s)) := by
          refine integral_congr_ae (Eventually.of_forall fun u => (integral_const_mul _ _).symm)
    _ = ∫ s : ℝ, ∫ u : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) * (f s * g (u - s)) :=
          integral_integral_swap hprod
    _ = ∫ s : ℝ, (Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) * f s) *
          (∫ v : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (v : ℂ)) * g v) := by
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          dsimp only
          rw [← integral_const_mul]
          rw [← integral_add_left_eq_self (fun v : ℝ => (Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) * f s) *
            (Complex.exp (Complex.I * (ω : ℂ) * (v : ℂ)) * g v)) (-s)]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only
          have h1 : Complex.exp (Complex.I * (ω : ℂ) * (u : ℂ)) =
              Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) *
              Complex.exp (Complex.I * (ω : ℂ) * ((-s + u : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [h1, show -s + u = u - s by ring]; ring
    _ = (∫ s : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)) * f s) *
          (∫ v : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (v : ℂ)) * g v) :=
          integral_mul_const _ _

/-- Fubini composition law: `bochnerAdConvC A f (bochnerAdConvC A g B) = bochnerAdConvC A (convC f g) B`. -/
theorem bochnerAdConvC_comp {A : ℋ →L[ℂ] ℋ} (hA : A† = A) {f g : ℝ → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (B : ℋ →L[ℂ] ℋ) :
    bochnerAdConvC A f (bochnerAdConvC A g B) = bochnerAdConvC A (convC f g) B := by
  let α : ℝ → (ℋ →L[ℂ] ℋ) →L[ℂ] (ℋ →L[ℂ] ℋ) := fun s =>
    (ContinuousLinearMap.mul ℂ (ℋ →L[ℂ] ℋ) (NormedSpace.exp (((s : ℂ) * Complex.I) • A))).comp
      ((ContinuousLinearMap.mul ℂ (ℋ →L[ℂ] ℋ)).flip
        (NormedSpace.exp (((-s : ℂ) * Complex.I) • A)))
  have hα_apply : ∀ s C, α s C = NormedSpace.exp (((s : ℂ) * Complex.I) • A) * C *
      NormedSpace.exp (((-s : ℂ) * Complex.I) • A) := fun s C => by
    simp [α, mul_assoc]
  have hα_add : ∀ s t C, α s (α t C) = α (s + t) C := fun s t C => by
    rw [hα_apply, hα_apply, hα_apply]
    have h1 : NormedSpace.exp (((s : ℂ) * Complex.I) • A) *
        NormedSpace.exp (((t : ℂ) * Complex.I) • A) =
        NormedSpace.exp ((((s + t : ℝ) : ℂ) * Complex.I) • A) := by
      rw [← exp_add_of_commute_clmC (((Commute.refl A).smul_left _).smul_right _),
        ← add_smul]
      congr 2; push_cast; ring
    have h2 : NormedSpace.exp (((-t : ℂ) * Complex.I) • A) *
        NormedSpace.exp (((-s : ℂ) * Complex.I) • A) =
        NormedSpace.exp (((-(s + t) : ℝ) * Complex.I) • A) := by
      rw [← exp_add_of_commute_clmC (((Commute.refl A).smul_left _).smul_right _),
        ← add_smul]
      congr 2; push_cast; ring
    calc _ = (NormedSpace.exp (((s : ℂ) * Complex.I) • A) *
            NormedSpace.exp (((t : ℂ) * Complex.I) • A)) * C *
            (NormedSpace.exp (((-t : ℂ) * Complex.I) • A) *
            NormedSpace.exp (((-s : ℂ) * Complex.I) • A)) := by simp only [mul_assoc]
      _ = _ := by rw [h1, h2, Complex.ofReal_neg]
  have hprod : Integrable (fun p : ℝ × ℝ => (f p.1 * g (p.2 - p.1)) • α p.2 B)
      (volume.prod volume) := by
    have hfg : Integrable (fun p : ℝ × ℝ => f p.1 * g (p.2 - p.1)) (volume.prod volume) := by
      have h0 : Integrable (fun p : ℝ × ℝ => f p.1 * g p.2) (volume.prod volume) := hf.mul_prod hg
      exact measurePreserving_shear.integrable_comp_of_integrable h0
    refine (hfg.norm.mul_const ‖B‖).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact hfg.aestronglyMeasurable.smul
        ((continuous_adGroupC A B).comp continuous_snd).aestronglyMeasurable
    · rw [norm_smul, hα_apply, norm_adGroupC_eq hA p.2 B]
  unfold bochnerAdConvC
  have hstep1 : ∀ s : ℝ,
      f s • α s (∫ t : ℝ, g t • α t B) =
        ∫ u : ℝ, (f s * g (u - s)) • α u B := fun s => by
    have hα_int : Integrable (fun t : ℝ => g t • α t B) volume := by
      simpa only [hα_apply] using integrable_adGroupC hA hg B
    rw [← (α s).integral_comp_comm hα_int, ← integral_smul]
    rw [← integral_add_left_eq_self (fun t => f s • α s (g t • α t B)) (-s)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [map_smul, smul_comm, smul_smul, hα_add, show s + (-s + u) = u by ring,
      show -s + u = u - s by ring, mul_comm]
  calc (∫ s : ℝ, f s • (NormedSpace.exp (((s : ℂ) * Complex.I) • A) *
          (∫ t : ℝ, g t • (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * B *
            NormedSpace.exp (((-t : ℂ) * Complex.I) • A))) *
          NormedSpace.exp (((-s : ℂ) * Complex.I) • A)))
      = ∫ s : ℝ, ∫ u : ℝ, (f s * g (u - s)) • α u B := by
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          simpa only [hα_apply] using hstep1 s
    _ = ∫ u : ℝ, ∫ s : ℝ, (f s * g (u - s)) • α u B := integral_integral_swap hprod
    _ = ∫ u : ℝ, convC f g u • α u B := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          exact integral_smul_const _ (α u B)

/-- **Arveson support bridge:** if `g ∈ L¹(ℝ, ℂ)` is continuous and bounded with `ĝ` vanishing
outside a closed set `S ⊆ ℝ`, then `arvesonSpec A (bochnerAdConvC A g B) ⊆ S`. -/
theorem arvesonSpec_bochnerAdConvC_subset {A : ℋ →L[ℂ] ℋ} (hA : A† = A)
    {g : ℝ → ℂ} (hg_cont : Continuous g) (hg_int : Integrable g volume)
    (hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖g t‖ ≤ M)
    {S : Set ℝ} (hS : IsClosed S) (hg_supp : ∀ ω : ℝ, ω ∉ S → fourierComplex g ω = 0)
    (B : ℋ →L[ℂ] ℋ) :
    arvesonSpec A (bochnerAdConvC A g B) ⊆ S := by
  intro ω₀ hω₀
  by_contra hnot
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS.isOpen_compl ω₀ hnot
  set f : ℝ → ℂ := shiftedTrap ω₀ (ε / 2) ε
  have hf_int : Integrable f volume := integrable_shiftedTrap ω₀ (by positivity) (by linarith)
  have hf_one : fourierComplex f ω₀ = 1 :=
    fourierComplex_shiftedTrap_eq_one ω₀ (by positivity) (by linarith) (by simp; positivity)
  have hconv0 : ∀ u : ℝ, convC f g u = 0 := by
    refine eq_zero_of_fourierComplex_eq_zero (continuous_convC hf_int hg_cont hg_bdd)
      (integrable_convC hf_int hg_int) fun ω => ?_
    rw [fourierComplex_convC hf_int hg_int ω]
    by_cases hωS : ω ∈ S
    · have hge : ε ≤ |ω - ω₀| := by
        by_contra hlt
        push Not at hlt
        have hmem : ω ∈ Metric.ball ω₀ ε := by rwa [Metric.mem_ball, Real.dist_eq]
        exact hball hmem hωS
      rw [fourierComplex_shiftedTrap_eq_zero ω₀ (by positivity) (by linarith) hge, zero_mul]
    · rw [hg_supp ω hωS, mul_zero]
  have hcomp0 : bochnerAdConvC A f (bochnerAdConvC A g B) = 0 := by
    rw [bochnerAdConvC_comp hA hf_int hg_int B]
    have hfn : convC f g = 0 := funext hconv0
    rw [hfn]; simp [bochnerAdConvC]
  have h0 := hω₀ f hf_int hcomp0
  rw [hf_one] at h0
  exact one_ne_zero h0

/-- For any approximate eigenvector `Z` of `ad_A` (`‖[A, Z] - μ • Z‖` small),
`bochnerAdConvC A f Z` is close to `(fourierComplex f μ) • Z` (uniformly in `Z`). -/
theorem norm_bochnerAdConvC_sub_fourier_smul_le {A : ℋ →L[ℂ] ℋ} (hA : A† = A)
    {f : ℝ → ℂ} (hf : Integrable f volume) (μ : ℝ) :
    ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ Z : ℋ →L[ℂ] ℋ,
      ‖opBracketC A Z - (μ : ℂ) • Z‖ < ε →
      ‖bochnerAdConvC A f Z - (fourierComplex f μ) • Z‖ < δ * (‖Z‖ + 1) := by
  intro δ hδ
  -- Bound `‖e^{i t A} Z e^{-i t A} - e^{i t μ} Z‖ ≤ |t| * ‖[A, Z] - μ • Z‖` via MVT.
  have hstep : ∀ (Z : ℋ →L[ℂ] ℋ) (t : ℝ),
      ‖NormedSpace.exp (((t : ℂ) * Complex.I) • A) * Z *
          NormedSpace.exp (((-t : ℂ) * Complex.I) • A) -
        Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) • Z‖ ≤
      |t| * ‖opBracketC A Z - (μ : ℂ) • Z‖ := by
    intro Z t
    let γ : ℝ → ℋ →L[ℂ] ℋ := fun s =>
      Complex.exp (-Complex.I * (μ : ℂ) * (s : ℂ)) •
        (NormedSpace.exp (((s : ℂ) * Complex.I) • A) * Z *
          NormedSpace.exp (((-s : ℂ) * Complex.I) • A))
    have hγ0 : γ 0 = Z := by simp [γ]
    have hderiv_exp : ∀ (c : ℂ) (s : ℝ),
        HasDerivAt (fun r : ℝ => NormedSpace.exp (((r : ℂ) * c) • A))
          ((c • A) * NormedSpace.exp (((s : ℂ) * c) • A)) s := fun c s => by
      have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (c • A) s
      have heq : ∀ r : ℝ, r • (c • A) = ((r : ℂ) * c) • A := fun r => by
        rw [← Complex.coe_smul, smul_smul]
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => by dsimp only; rw [heq r])).congr_deriv ?_
      rw [heq s]
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ
        (Complex.exp (-Complex.I * (μ : ℂ) * (s : ℂ)) •
          (Complex.I • (NormedSpace.exp (((s : ℂ) * Complex.I) • A) *
            (opBracketC A Z - (μ : ℂ) • Z) *
            NormedSpace.exp (((-s : ℂ) * Complex.I) • A)))) s := fun s => by
      have hd1 := hderiv_exp Complex.I s
      have hd2 : HasDerivAt (fun r : ℝ => NormedSpace.exp (((-r : ℂ) * Complex.I) • A))
          ((-Complex.I • A) * NormedSpace.exp (((-s : ℂ) * Complex.I) • A)) s := by
        have h := hderiv_exp (-Complex.I) s
        have heq : (fun r : ℝ => NormedSpace.exp (((r : ℂ) * -Complex.I) • A)) =
            fun r : ℝ => NormedSpace.exp (((-r : ℂ) * Complex.I) • A) := by
          ext r; congr 2; ring
        rw [heq] at h
        refine h.congr_deriv ?_; congr 2; ring
      have hd_conj : HasDerivAt (fun r : ℝ => NormedSpace.exp (((r : ℂ) * Complex.I) • A) * Z *
            NormedSpace.exp (((-r : ℂ) * Complex.I) • A))
          (Complex.I • (NormedSpace.exp (((s : ℂ) * Complex.I) • A) * opBracketC A Z *
            NormedSpace.exp (((-s : ℂ) * Complex.I) • A))) s := by
        have hmul1 := (hd1.mul_const Z).mul hd2
        have hcA : A * NormedSpace.exp (((s : ℂ) * Complex.I) • A) =
            NormedSpace.exp (((s : ℂ) * Complex.I) • A) * A :=
          ((Commute.refl A).smul_right _).exp_right
        refine hmul1.congr_deriv ?_
        simp only [opBracketC, neg_smul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
          mul_sub, sub_mul, smul_sub, hcA, mul_assoc]
        abel
      have hd_scalar : HasDerivAt (fun r : ℝ => Complex.exp (-Complex.I * (μ : ℂ) * (r : ℂ)))
          ((-Complex.I * (μ : ℂ)) * Complex.exp (-Complex.I * (μ : ℂ) * (s : ℂ))) s := by
        have hlin : HasDerivAt (fun r : ℝ => -Complex.I * (μ : ℂ) * (r : ℂ)) (-Complex.I * (μ : ℂ)) s := by
          simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (-Complex.I * (μ : ℂ))
        exact ((Complex.hasDerivAt_exp (-Complex.I * (μ : ℂ) * (s : ℂ))).comp s hlin).congr_deriv (by ring)
      have htot := hd_scalar.smul hd_conj
      refine htot.congr_deriv ?_
      simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
      have hsc : -Complex.I * (μ : ℂ) * Complex.exp (-Complex.I * (μ : ℂ) * (s : ℂ)) =
          -(Complex.exp (-Complex.I * (μ : ℂ) * (s : ℂ)) * (Complex.I * (μ : ℂ))) := by ring
      rw [hsc, neg_smul]; abel
    have hγ_bound : ∀ s : ℝ, ‖deriv γ s‖ ≤ ‖opBracketC A Z - (μ : ℂ) • Z‖ := fun s => by
      rw [(hγ_deriv s).deriv, norm_smul, norm_smul,
        show -Complex.I * (μ : ℂ) * (s : ℂ) = ((-(μ * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_I, one_mul, one_mul,
        norm_adGroupC_eq hA s]
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun s _ => (hγ_deriv s).differentiableAt)
      (fun s _ => hγ_bound s) convex_univ (Set.mem_univ 0) (Set.mem_univ t)
    rw [hγ0, sub_zero, Real.norm_eq_abs] at hmv
    have hnorm_eq : ‖NormedSpace.exp (((t : ℂ) * Complex.I) • A) * Z *
          NormedSpace.exp (((-t : ℂ) * Complex.I) • A) -
        Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) • Z‖ = ‖γ t - Z‖ := by
      have hfac : NormedSpace.exp (((t : ℂ) * Complex.I) • A) * Z *
            NormedSpace.exp (((-t : ℂ) * Complex.I) • A) -
          Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) • Z =
          Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) • (γ t - Z) := by
        rw [smul_sub]; dsimp [γ]; rw [smul_smul, ← Complex.exp_add]
        have h0 : Complex.I * (μ : ℂ) * (t : ℂ) + -Complex.I * (μ : ℂ) * (t : ℂ) = 0 := by ring
        rw [h0, Complex.exp_zero, one_smul]
      rw [hfac, norm_smul,
        show Complex.I * (μ : ℂ) * (t : ℂ) = ((μ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hnorm_eq, mul_comm]; exact hmv
  -- Choose cutoff `T > 0` so `∫_{|t| > T} ‖f t‖ < δ / 4`.
  have htail : Tendsto (fun n : ℕ => ∫ t : ℝ, Set.indicator {s : ℝ | (n : ℝ) < |s|} (fun s => ‖f s‖) t)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun s => ‖f s‖) ?_ hf.norm ?_ ?_
    · intro n
      exact hf.norm.aestronglyMeasurable.indicator
        (isOpen_lt continuous_const continuous_abs).measurableSet
    · intro n
      filter_upwards with s
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) s)]
      exact Set.indicator_le_self' (fun _ _ => norm_nonneg _) s
    · filter_upwards with s
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |s|
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hnot : s ∉ {r : ℝ | (n : ℝ) < |r|} := not_lt.2 (hN.le.trans (Nat.cast_le.2 hn))
      simp [Set.indicator_of_notMem hnot]
  obtain ⟨N, hN⟩ := (htail.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 4))).exists
  set T : ℝ := (N : ℝ) + 1
  have hTpos : 0 < T := by positivity
  set L1 : ℝ := ∫ t : ℝ, ‖f t‖
  have hL1_nonneg : 0 ≤ L1 := integral_nonneg fun t => norm_nonneg _
  refine ⟨δ / (2 * T * (L1 + 1)), by positivity, fun Z hε => ?_⟩
  have hdiff : bochnerAdConvC A f Z - (fourierComplex f μ) • Z =
      ∫ t : ℝ, f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * Z *
          NormedSpace.exp (((-t : ℂ) * Complex.I) • A) -
        Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) • Z) := by
    unfold bochnerAdConvC fourierComplex
    have h2 : (∫ t : ℝ, Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) * f t) • Z =
        ∫ t : ℝ, (f t * Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ))) • Z := by
      rw [← integral_smul_const]
      refine integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [mul_comm])
    have hint2 : Integrable (fun t : ℝ => f t • (Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) • Z)) volume := by
      refine (hf.norm.mul_const ‖Z‖).mono' ?_ (Eventually.of_forall fun t => ?_)
      · exact hf.aestronglyMeasurable.smul
          ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.smul aestronglyMeasurable_const)
      · rw [norm_smul, norm_smul,
          show Complex.I * (μ : ℂ) * (t : ℂ) = ((μ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [h2]
    have hsm : (fun t : ℝ => (f t * Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ))) • Z) =
        fun t => f t • (Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) • Z) := by
      ext t; rw [mul_smul]
    rw [hsm, ← integral_sub (integrable_adGroupC hA hf Z) hint2]
    refine integral_congr_ae (Eventually.of_forall fun t => by dsimp only; exact (smul_sub _ _ _).symm)
  rw [hdiff]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  let bnd : ℝ → ℝ := fun t =>
    (T * ‖opBracketC A Z - (μ : ℂ) • Z‖) * ‖f t‖ +
      (2 * ‖Z‖) * Set.indicator {s : ℝ | (N : ℝ) < |s|} (fun s => ‖f s‖) t
  have hbnd_int : Integrable bnd volume :=
    (hf.norm.const_mul _).add
      ((hf.norm.indicator (isOpen_lt continuous_const continuous_abs).measurableSet).const_mul _)
  have hpt : ∀ t : ℝ,
      ‖f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * Z *
          NormedSpace.exp (((-t : ℂ) * Complex.I) • A) -
        Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) • Z)‖ ≤ bnd t := fun t => by
    rw [norm_smul]
    by_cases ht : |t| ≤ (N : ℝ)
    · have h1 := hstep Z t
      have htT : |t| ≤ T := ht.trans (by dsimp [T]; linarith)
      have h2 : ‖f t‖ * (|t| * ‖opBracketC A Z - (μ : ℂ) • Z‖) ≤
          (T * ‖opBracketC A Z - (μ : ℂ) • Z‖) * ‖f t‖ := by
        have := mul_le_mul_of_nonneg_right htT (norm_nonneg (opBracketC A Z - (μ : ℂ) • Z))
        nlinarith [norm_nonneg (f t)]
      have hind : 0 ≤ (2 * ‖Z‖) * Set.indicator {s : ℝ | (N : ℝ) < |s|} (fun s => ‖f s‖) t :=
        mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => norm_nonneg _) t)
      calc _ ≤ ‖f t‖ * (|t| * ‖opBracketC A Z - (μ : ℂ) • Z‖) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ ≤ bnd t := h2.trans (le_add_of_nonneg_right hind)
    · push Not at ht
      have h2 : ‖NormedSpace.exp (((t : ℂ) * Complex.I) • A) * Z *
            NormedSpace.exp (((-t : ℂ) * Complex.I) • A) -
          Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) • Z‖ ≤ 2 * ‖Z‖ := by
        calc _ ≤ ‖NormedSpace.exp (((t : ℂ) * Complex.I) • A) * Z *
              NormedSpace.exp (((-t : ℂ) * Complex.I) • A)‖ +
              ‖Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) • Z‖ := norm_sub_le _ _
          _ = ‖Z‖ + ‖Z‖ := by
              rw [norm_adGroupC_eq hA t Z, norm_smul,
                show Complex.I * (μ : ℂ) * (t : ℂ) = ((μ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, one_mul]
          _ = 2 * ‖Z‖ := by ring
      have hterm1 : 0 ≤ (T * ‖opBracketC A Z - (μ : ℂ) • Z‖) * ‖f t‖ := by positivity
      calc _ ≤ ‖f t‖ * (2 * ‖Z‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = (2 * ‖Z‖) * Set.indicator {s : ℝ | (N : ℝ) < |s|} (fun s => ‖f s‖) t := by
            rw [Set.indicator_of_mem (show t ∈ {s : ℝ | (N : ℝ) < |s|} from ht), mul_comm]
        _ ≤ bnd t := le_add_of_nonneg_left hterm1
  have hint_lhs : Integrable (fun t : ℝ =>
      ‖f t • (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * Z *
          NormedSpace.exp (((-t : ℂ) * Complex.I) • A) -
        Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) • Z)‖) volume := by
    refine hbnd_int.mono' ?_ (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt t)
    exact ((hf.aestronglyMeasurable.smul
      ((continuous_adGroupC A Z).aestronglyMeasurable.sub
        ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.smul
          aestronglyMeasurable_const))).norm)
  calc (∫ t : ℝ, _) ≤ ∫ t : ℝ, bnd t := integral_mono hint_lhs hbnd_int hpt
    _ = (T * ‖opBracketC A Z - (μ : ℂ) • Z‖) * L1 +
          (2 * ‖Z‖) * ∫ t : ℝ, Set.indicator {s : ℝ | (N : ℝ) < |s|} (fun s => ‖f s‖) t := by
        dsimp [bnd, L1]
        rw [integral_add (hf.norm.const_mul _)
          ((hf.norm.indicator (isOpen_lt continuous_const continuous_abs).measurableSet).const_mul _),
          integral_const_mul, integral_const_mul]
    _ < (T * (δ / (2 * T * (L1 + 1)))) * (L1 + 1) + (2 * ‖Z‖) * (δ / 4) := by
        have h1 : (T * ‖opBracketC A Z - (μ : ℂ) • Z‖) * L1 <
            (T * (δ / (2 * T * (L1 + 1)))) * (L1 + 1) := by
          have ha : T * ‖opBracketC A Z - (μ : ℂ) • Z‖ < T * (δ / (2 * T * (L1 + 1))) :=
            mul_lt_mul_of_pos_left hε hTpos
          have hb : (T * ‖opBracketC A Z - (μ : ℂ) • Z‖) * L1 ≤
              (T * ‖opBracketC A Z - (μ : ℂ) • Z‖) * (L1 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact hb.trans_lt (mul_lt_mul_of_pos_right ha (by positivity))
        have h2 : (2 * ‖Z‖) * (∫ t : ℝ, Set.indicator {s : ℝ | (N : ℝ) < |s|} (fun s => ‖f s‖) t) ≤
            (2 * ‖Z‖) * (δ / 4) :=
          mul_le_mul_of_nonneg_left hN.le (by positivity)
        linarith
    _ = δ / 2 + (δ / 2) * ‖Z‖ := by
        have hTne : T ≠ 0 := hTpos.ne'
        have hL1ne : L1 + 1 ≠ 0 := by positivity
        field_simp [hTne, hL1ne]; ring
    _ < δ * (‖Z‖ + 1) := by nlinarith [norm_nonneg Z]

end BochnerArvesonKit

section RealLieAdFilterAndA61

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Real adjoint-action Bochner convolution `∫ t, f t • (exp(t A) * B * exp(-t A))`. -/
noncomputable def bochnerAdConvReal (A : H →L[ℝ] H) (f : ℝ → ℝ) (B : H →L[ℝ] H) : H →L[ℝ] H :=
  ∫ t : ℝ, f t • (NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A))

/-- Derivative of `t ↦ exp(t • A)` on a real Banach algebra (`H →L[ℝ] H`). -/
theorem hasDerivAt_exp_smul_real (A : H →L[ℝ] H) (s : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (r • A)) (A * NormedSpace.exp (s • A)) s :=
  hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s

/-- Skew-adjoint operators on a real Hilbert space generate one-parameter isometry groups. -/
private theorem isExpSkewHermitian_of_skewAdjoint {A : H →L[ℝ] H} (hA : A† = -A) :
    IsExpSkewHermitian A := by
  intro t v
  have hadj : (NormedSpace.exp (t • A))† = NormedSpace.exp ((-t) • A) := by
    have hpow : ∀ k : ℕ, ((t • A) ^ k)† = ((-t) • A) ^ k := fun k => by
      induction k with
      | zero => exact adjoint_one_eq
      | succ m ih =>
        rw [pow_succ, pow_succ', adjoint_mul_eq, ih, map_smulₛₗ, hA]
        simp [smul_neg, neg_smul]
    have hterm : ∀ k : ℕ, (((k.factorial : ℝ)⁻¹ • (t • A) ^ k)†) =
        (k.factorial : ℝ)⁻¹ • ((-t) • A) ^ k := fun k => by
      rw [map_smulₛₗ, hpow k]; simp
    have hsum : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (t • A) ^ k) (NormedSpace.exp (t • A)) := by
      have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
      simpa [div_eq_inv_mul, smul_eq_mul, inv_mul_eq_div] using this
    have hsum_adj : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • ((-t) • A) ^ k)
        (NormedSpace.exp ((-t) • A)) := by
      have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-t) • A)
      simpa [div_eq_inv_mul, smul_eq_mul, inv_mul_eq_div] using this
    have hmap := hsum.map ContinuousLinearMap.adjoint.toLinearMap.toAddMonoidHom
      ContinuousLinearMap.adjoint.continuous
    exact (hmap.congr_fun fun k => (hterm k).symm).unique hsum_adj
  have hmul : NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
    rw [← exp_add_of_commute_clm (((Commute.refl A).smul_left _).smul_right _),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hsq : ‖NormedSpace.exp (t • A) v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : ⟪NormedSpace.exp (t • A) v, NormedSpace.exp (t • A) v⟫_ℝ = ⟪v, v⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
      change ⟪(NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A)) v, v⟫_ℝ = ⟪v, v⟫_ℝ
      rw [hmul, one_apply_eq_self]
    simpa [real_inner_self_eq_norm_sq] using h1
  nlinarith [norm_nonneg (NormedSpace.exp (t • A) v), norm_nonneg v]

/-- For a norm-closed real Lie subalgebra `k ⊆ so(H)` containing `A`, `exp(t • ad_A|_k) B`
equals `exp(t • A) * B * exp(-t • A)` and preserves operator norm. -/
theorem exp_ad_subalgebra_eq_conj {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_closed : IsClosed (k : Set (H →L[ℝ] H)))
    (hk_skew : ∀ B ∈ k, B† = -B)
    (hk_lie : ∀ B ∈ k, ∀ C ∈ k, opBracket B C ∈ k)
    {A : H →L[ℝ] H} (hA : A ∈ k) :
    ∃ (adA : k →L[ℝ] k),
      (∀ B : k, (adA B).1 = opBracket A B.1) ∧
      IsExpSkewHermitian adA ∧
      ∀ (t : ℝ) (B : k),
        (NormedSpace.exp (t • adA) B).1 =
          NormedSpace.exp (t • A) * B.1 * NormedSpace.exp ((-t) • A) := by
  have : CompleteSpace k := hk_closed.completeSpace_coe
  let adA_lin : k →ₗ[ℝ] k :=
    { toFun := fun B => ⟨opBracket A B.1, hk_lie A hA B.1 B.2⟩
      map_add' := fun B C => Subtype.ext (by simp [opBracket, mul_add, add_mul]; abel)
      map_smul' := fun r B => Subtype.ext (by simp [opBracket, smul_sub]) }
  let adA : k →L[ℝ] k := adA_lin.mkContinuous (2 * ‖A‖) fun B => by
    change ‖opBracket A B.1‖ ≤ (2 * ‖A‖) * ‖B.1‖
    unfold opBracket
    calc ‖A * B.1 - B.1 * A‖ ≤ ‖A * B.1‖ + ‖B.1 * A‖ := norm_sub_le _ _
      _ ≤ ‖A‖ * ‖B.1‖ + ‖B.1‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖A‖ * ‖B.1‖ := by ring
  have hadA_val : ∀ B : k, (adA B).1 = opBracket A B.1 := fun _ => rfl
  have hconj : ∀ (t : ℝ) (B : k),
      (NormedSpace.exp (t • adA) B).1 =
        NormedSpace.exp (t • A) * B.1 * NormedSpace.exp ((-t) • A) := by
    intro t B
    let inc : k →L[ℝ] (H →L[ℝ] H) := k.subtypeL
    let F : ℝ → H →L[ℝ] H := fun s =>
      NormedSpace.exp ((-s) • A) * (NormedSpace.exp (s • adA) B).1 * NormedSpace.exp (s • A)
    have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := fun s => by
      have hd_mid : HasDerivAt (fun r : ℝ => (NormedSpace.exp (r • adA) B).1)
          (opBracket A (NormedSpace.exp (s • adA) B).1) s := by
        have h1 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • adA))
            (adA * NormedSpace.exp (s • adA)) s :=
          hasDerivAt_exp_smul_const' (𝕂 := ℝ) adA s
        have h2 := (ContinuousLinearMap.apply ℝ k B).hasFDerivAt.comp_hasDerivAt s h1
        exact (inc.hasFDerivAt.comp_hasDerivAt s h2)
      have hd_pos := hasDerivAt_exp_smul_real A s
      have hd_neg : HasDerivAt (fun r : ℝ => NormedSpace.exp ((-r) • A))
          ((-A) * NormedSpace.exp ((-s) • A)) s := by
        have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) s
        refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
        · dsimp only; rw [smul_neg, neg_smul]
        · rw [smul_neg, neg_smul]
      have hmul := (hd_neg.mul hd_mid).mul hd_pos
      have hc1 : A * NormedSpace.exp ((-s) • A) = NormedSpace.exp ((-s) • A) * A :=
        ((Commute.refl A).smul_right _).exp_right
      refine hmul.congr_deriv ?_
      simp only [opBracket, Pi.mul_apply, neg_mul, mul_sub, hc1]
      noncomm_ring
    have hconst := is_const_of_deriv_eq_zero (fun s => (hF_deriv s).differentiableAt)
      (fun s => (hF_deriv s).deriv) t 0
    have hF0 : F 0 = B.1 := by
      dsimp only [F]
      have h0 : (0 : ℝ) • adA = 0 := zero_smul ℝ adA
      rw [h0, neg_zero, zero_smul, NormedSpace.exp_zero, NormedSpace.exp_zero, one_mul, mul_one]
      rfl
    rw [hF0] at hconst
    have h1 : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
      rw [← exp_add_of_commute_clm (((Commute.refl A).smul_left _).smul_right _),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    have h2 : NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
      rw [← exp_add_of_commute_clm (((Commute.refl A).smul_left _).smul_right _),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    calc (NormedSpace.exp (t • adA) B).1
        = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) *
            (NormedSpace.exp (t • adA) B).1 *
            (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) := by
            rw [h1, one_mul, mul_one]
      _ = NormedSpace.exp (t • A) * F t * NormedSpace.exp ((-t) • A) := by
            dsimp [F]; noncomm_ring
      _ = NormedSpace.exp (t • A) * B.1 * NormedSpace.exp ((-t) • A) := by rw [hconst]
  have hskew : IsExpSkewHermitian adA := by
    intro t B
    change ‖(NormedSpace.exp (t • adA) B).1‖ = ‖B.1‖
    rw [hconj t B]
    have hA_skew : IsExpSkewHermitian A := isExpSkewHermitian_of_skewAdjoint (hk_skew A hA)
    have hle : ∀ (s : ℝ) (C : H →L[ℝ] H),
        ‖NormedSpace.exp (s • A) * C * NormedSpace.exp ((-s) • A)‖ ≤ ‖C‖ := fun s C => by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun v => ?_
      change ‖NormedSpace.exp (s • A) (C (NormedSpace.exp ((-s) • A) v))‖ ≤ ‖C‖ * ‖v‖
      rw [hA_skew s]
      calc ‖C (NormedSpace.exp ((-s) • A) v)‖ ≤ ‖C‖ * ‖NormedSpace.exp ((-s) • A) v‖ := C.le_opNorm _
        _ = ‖C‖ * ‖v‖ := by rw [hA_skew (-s)]
    apply le_antisymm (hle t B.1)
    have hback : NormedSpace.exp ((-t) • A) *
        (NormedSpace.exp (t • A) * B.1 * NormedSpace.exp ((-t) • A)) *
        NormedSpace.exp ((-(-t)) • A) = B.1 := by
      have hc1 : NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
        rw [← exp_add_of_commute_clm (((Commute.refl A).smul_left _).smul_right _),
          ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
      have hc2 : NormedSpace.exp ((-t) • A) * NormedSpace.exp ((-(-t)) • A) = 1 := by
        rw [← exp_add_of_commute_clm (((Commute.refl A).smul_left _).smul_right _),
          ← add_smul, neg_neg, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
      calc _ = (NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A)) * B.1 *
              (NormedSpace.exp ((-t) • A) * NormedSpace.exp ((-(-t)) • A)) := by simp only [mul_assoc]
        _ = B.1 := by rw [hc1, hc2, one_mul, mul_one]
    conv_lhs => rw [← hback]
    exact hle (-t) _
  exact ⟨adA, hadA_val, hskew, hconj⟩

/-- Compatibility of `Hc.opC` with `NormedSpace.exp`: `opC (exp(t • A)) = exp(i t (-i opC A))`. -/
theorem opC_exp_smul (A : H →L[ℝ] H) (t : ℝ) :
    Hc.opC (NormedSpace.exp (t • A)) =
      NormedSpace.exp (((t : ℂ) * Complex.I) • ((-Complex.I) • Hc.opC A)) := by
  have harg : (((t : ℂ) * Complex.I) • ((-Complex.I) • Hc.opC A)) = Hc.opC (t • A) := by
    rw [smul_smul, Hc.opC_smul]
    congr 1; ring_nf; simp [Complex.I_sq]
  rw [harg]
  have hpow : ∀ k : ℕ, Hc.opC ((t • A) ^ k) = (Hc.opC (t • A)) ^ k := fun k => by
    induction k with
    | zero => ext z <;> rfl
    | succ k ih => rw [pow_succ, pow_succ, Hc.opC_mul, ih]
  let opCL : (H →L[ℝ] H) →L[ℝ] (Hc H →L[ℂ] Hc H) :=
    LinearMap.mkContinuous
      { toFun := Hc.opC
        map_add' := Hc.opC_add
        map_smul' := fun r T => by simpa [RingHom.id_apply] using Hc.opC_smul r T }
      1 fun T => by simp [Hc.opC_norm_eq]
  have hsumR : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (t • A) ^ k) (NormedSpace.exp (t • A)) := by
    have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
    simpa [div_eq_inv_mul, smul_eq_mul] using this
  have hsumC : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (Hc.opC (t • A)) ^ k)
      (NormedSpace.exp (Hc.opC (t • A))) := by
    have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Hc.opC (t • A))
    simpa [div_eq_inv_mul, smul_eq_mul] using this
  have hmap := hsumR.map opCL.toLinearMap.toAddMonoidHom opCL.continuous
  have hterm : ∀ k : ℕ, opCL ((k.factorial : ℝ)⁻¹ • (t • A) ^ k) =
      (k.factorial : ℂ)⁻¹ • (Hc.opC (t • A)) ^ k := fun k => by
    change Hc.opC ((k.factorial : ℝ)⁻¹ • (t • A) ^ k) = _
    rw [Hc.opC_smul, hpow k]; push_cast; rfl
  have hmap' : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (Hc.opC (t • A)) ^ k)
      (opCL (NormedSpace.exp (t • A))) :=
    hmap.congr_fun fun k => (hterm k).symm
  exact hmap'.unique hsumC

theorem opC_bochnerAdConvReal {A : H →L[ℝ] H} (hA : A† = -A) {f : ℝ → ℝ}
    (hf : Integrable f volume) (B : H →L[ℝ] H) :
    Hc.opC (bochnerAdConvReal A f B) =
      bochnerAdConvC ((-Complex.I) • Hc.opC A) (fun t => (f t : ℂ)) (Hc.opC B) := by
  let opCL : (H →L[ℝ] H) →L[ℝ] (Hc H →L[ℂ] Hc H) :=
    LinearMap.mkContinuous
      { toFun := Hc.opC
        map_add' := Hc.opC_add
        map_smul' := fun r T => by simpa [RingHom.id_apply] using Hc.opC_smul r T }
      1 fun T => by simp [Hc.opC_norm_eq]
  have hint : Integrable (fun t : ℝ => f t • (NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A))) volume := by
    have hA_skew : IsExpSkewHermitian A := isExpSkewHermitian_of_skewAdjoint hA
    have hcont : Continuous (fun t : ℝ => NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A)) := by
      have h1 : Continuous (fun t : ℝ => NormedSpace.exp (t • A)) :=
        BanachUltrapower.continuous_exp_clm.comp (continuous_id.smul continuous_const)
      exact (h1.mul continuous_const).mul (h1.comp continuous_neg)
    refine (hf.norm.mul_const ‖B‖).mono' (hf.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v => ?_
    change ‖NormedSpace.exp (t • A) (B (NormedSpace.exp ((-t) • A) v))‖ ≤ ‖B‖ * ‖v‖
    rw [hA_skew t]
    exact (B.le_opNorm _).trans (by rw [hA_skew (-t)])
  change opCL (bochnerAdConvReal A f B) = _
  unfold bochnerAdConvReal bochnerAdConvC
  rw [← opCL.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change Hc.opC (f t • (NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A))) = _
  rw [Hc.opC_smul, Hc.opC_mul, Hc.opC_mul, opC_exp_smul A t]
  have hneg := opC_exp_smul A (-t)
  rw [Complex.ofReal_neg] at hneg
  rw [hneg]

/-- For a norm-closed real Lie subalgebra `k ⊆ so(H)` containing `A`, `bochnerAdConvReal A f B ∈ k`
for every `f ∈ L¹(ℝ, ℝ)` and `B ∈ k`. -/
theorem bochnerAdConvReal_mem {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_closed : IsClosed (k : Set (H →L[ℝ] H)))
    (hk_skew : ∀ B ∈ k, B† = -B)
    (hk_lie : ∀ B ∈ k, ∀ C ∈ k, opBracket B C ∈ k)
    {A : H →L[ℝ] H} (hA : A ∈ k) {f : ℝ → ℝ} (hf : Integrable f volume)
    {B : H →L[ℝ] H} (hB : B ∈ k) :
    bochnerAdConvReal A f B ∈ k := by
  have : CompleteSpace k := hk_closed.completeSpace_coe
  obtain ⟨adA, _, hskew, hconj⟩ := exp_ad_subalgebra_eq_conj hk_closed hk_skew hk_lie hA
  let x : k := bochnerGroupConv adA f ⟨B, hB⟩
  have hval : x.1 = bochnerAdConvReal A f B := by
    have hint : Integrable (fun t : ℝ => f t • NormedSpace.exp (t • adA) ⟨B, hB⟩) volume := by
      have hcont : Continuous (fun t : ℝ => NormedSpace.exp (t • adA) ⟨B, hB⟩) :=
        (ContinuousLinearMap.apply ℝ k ⟨B, hB⟩).continuous.comp
          (BanachUltrapower.continuous_exp_clm.comp (continuous_id.smul continuous_const))
      refine (hf.norm.mul_const ‖(⟨B, hB⟩ : k)‖).mono'
        (hf.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [norm_smul, hskew t ⟨B, hB⟩]
    change k.subtypeL (bochnerGroupConv adA f ⟨B, hB⟩) = _
    unfold bochnerGroupConv bochnerAdConvReal
    rw [← k.subtypeL.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change (f t • NormedSpace.exp (t • adA) ⟨B, hB⟩).1 = _
    simp only [Submodule.coe_smul_of_tower, hconj t ⟨B, hB⟩]
  rw [← hval]
  exact x.2

/-- **Arveson spectrum bound from `‖ad_A|_k‖ ≤ R` (pure kernel via `trapezoid_bochnerGroupConv_eq_self`):**
for any `Z = opC B₁ + i • opC B₂` with `B₁, B₂ ∈ k`, `arvesonSpec (-i opC A) Z ⊆ [-R, R]`. -/
theorem arvesonSpec_subset_of_adNorm_le
    {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_closed : IsClosed (k : Set (H →L[ℝ] H)))
    (hk_skew : ∀ B ∈ k, B† = -B)
    (hk_lie : ∀ B ∈ k, ∀ C ∈ k, opBracket B C ∈ k)
    {A : H →L[ℝ] H} (hA : A ∈ k) {R : ℝ} (hR : 0 ≤ R)
    (had_le : ∀ B ∈ k, ‖opBracket A B‖ ≤ R * ‖B‖)
    {B₁ B₂ : H →L[ℝ] H} (hB₁ : B₁ ∈ k) (hB₂ : B₂ ∈ k) :
    arvesonSpec ((-Complex.I) • Hc.opC A) (Hc.opC B₁ + Complex.I • Hc.opC B₂) ⊆ Set.Icc (-R) R := by
  have : CompleteSpace k := hk_closed.completeSpace_coe
  obtain ⟨adA, hadA_val, hskew, hconj⟩ := exp_ad_subalgebra_eq_conj hk_closed hk_skew hk_lie hA
  have hnorm_le : ‖adA‖ ≤ R := ContinuousLinearMap.opNorm_le_bound adA hR fun B => by
    change ‖(adA B).1‖ ≤ R * ‖B.1‖
    rw [hadA_val B]; exact had_le B.1 B.2
  have hHA_sa : ((-Complex.I) • Hc.opC A)† = (-Complex.I) • Hc.opC A :=
    Hc.selfAdjoint_neg_I_smul_opC (hk_skew A hA)
  intro ω hω
  suffices h : ∀ ε > (0 : ℝ), ω ∈ Set.Icc (-(R + ε)) (R + ε) by
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have := (h ((-R - ω) / 2) (by linarith)).1; linarith
    · by_contra hlt; push Not at hlt
      have := (h ((ω - R) / 2) (by linarith)).2; linarith
  intro ε hε
  set a : ℝ := R + ε / 2
  set b : ℝ := R + ε
  have ha : 0 < a := by positivity
  have hab : a < b := by dsimp [a, b]; linarith
  set f : ℝ → ℝ := trapezoidKernel a b
  have hf_int : Integrable f volume := integrable_trapezoidKernel ha hab
  have hfix : ∀ (B : H →L[ℝ] H) (hB : B ∈ k),
      bochnerAdConvC ((-Complex.I) • Hc.opC A) (fun t => (f t : ℂ)) (Hc.opC B) = Hc.opC B := by
    intro B hB
    have hpw := trapezoid_bochnerGroupConv_eq_self hskew ha hab (by dsimp [a]; linarith) ⟨B, hB⟩
    have hval : bochnerAdConvReal A f B = B := by
      have hint : Integrable (fun t : ℝ => f t • NormedSpace.exp (t • adA) ⟨B, hB⟩) volume := by
        have hcont : Continuous (fun t : ℝ => NormedSpace.exp (t • adA) ⟨B, hB⟩) :=
          (ContinuousLinearMap.apply ℝ k ⟨B, hB⟩).continuous.comp
            (BanachUltrapower.continuous_exp_clm.comp (continuous_id.smul continuous_const))
        refine (hf_int.norm.mul_const ‖(⟨B, hB⟩ : k)‖).mono'
          (hf_int.aestronglyMeasurable.smul hcont.aestronglyMeasurable)
          (Eventually.of_forall fun t => by rw [norm_smul, hskew t ⟨B, hB⟩])
      have h1 := congrArg (fun x : k => x.1) hpw
      change k.subtypeL (bochnerGroupConv adA f ⟨B, hB⟩) = B at h1
      unfold bochnerGroupConv at h1
      rw [← k.subtypeL.integral_comp_comm hint] at h1
      have h2 : bochnerAdConvReal A f B = ∫ t : ℝ, k.subtypeL (f t • NormedSpace.exp (t • adA) ⟨B, hB⟩) := by
        unfold bochnerAdConvReal
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        change f t • (NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A)) =
          (f t • NormedSpace.exp (t • adA) ⟨B, hB⟩).1
        simp only [Submodule.coe_smul_of_tower, hconj t ⟨B, hB⟩]
      exact h2.trans h1
    rw [← opC_bochnerAdConvReal (hk_skew A hA) hf_int B, hval]
  have hfC : Integrable (fun t : ℝ => (f t : ℂ)) volume := hf_int.ofReal
  have hfixZ : bochnerAdConvC ((-Complex.I) • Hc.opC A) (fun t => (f t : ℂ))
      (Hc.opC B₁ + Complex.I • Hc.opC B₂) = Hc.opC B₁ + Complex.I • Hc.opC B₂ := by
    rw [bochnerAdConvC_add_B hHA_sa hfC, bochnerAdConvC_smul_B,
      hfix B₁ hB₁, hfix B₂ hB₂]
  have hsub := arvesonSpec_bochnerAdConvC_subset hHA_sa (g := fun t => (f t : ℂ))
    (Complex.continuous_ofReal.comp (continuous_trapezoidKernel ha hab))
    hfC
    (by obtain ⟨M, hM, hMb⟩ := bounded_trapezoidKernel ha hab
        exact ⟨M, hM, fun t => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hMb t⟩)
    (isClosed_Icc (a := -b) (b := b))
    (fun ω' hnot => by
      have hge : b ≤ |ω'| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact fourierReal_trapezoidKernel_eq_zero ha hab hge)
    (Hc.opC B₁ + Complex.I • Hc.opC B₂)
  rw [hfixZ] at hsub
  exact hsub hω

/-- **Direct-sum Lie Newton–Schulz SOT* convergence (for B3(3) terminal stage):**
Given an orthogonal reducing projection `P` (`P * Z = Z * P`, `P * Z† = Z† * P`) splitting
`Z = Z_p + Z_r` (`Z_p = P * Z`, `Z_r = (1 - P) * Z`) where `Z_p` already satisfies
`[[Z_p, Z_p†], Z_p] = Z_p` and `Z_r` satisfies `Z_r^2 = 0` and `‖Z_r‖^2 ≤ 1 / 2`, the real
Lie Newton–Schulz iteration `Z_{n+1} = (3/2) Z_n - (1/2) [[Z_n, Z_n†], Z_n]` fixes `Z_p`,
converges in SOT* to `Z_star = Z_p + V_r` with `[[Z_star, Z_star†], Z_star] = Z_star`,
`P * Z_star = Z_p`, and `‖Z_star z‖ ≥ ‖Z z‖` for all `z`. -/
theorem lieNewtonSchulz_sot_limit_directSum
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    {Z P : Hc H →L[ℂ] Hc H}
    (hP_idem : P * P = P) (hP_sa : P† = P)
    (hPZ : P * Z = Z * P)
    (hZp_su2 : opBracketC (opBracketC (P * Z) ((P * Z)†)) (P * Z) = P * Z)
    (hZr_sq : ((1 - P) * Z) * ((1 - P) * Z) = 0)
    (hZr_norm : ‖(1 - P) * Z‖ ^ 2 ≤ 1 / 2) :
    ∃ (Z_star : Hc H →L[ℂ] Hc H),
      (∀ z : Hc H, Tendsto (fun n => lieNSIter (1 : ℝ) Z n z) atTop (𝓝 (Z_star z))) ∧
      (∀ z : Hc H, Tendsto (fun n => ((lieNSIter (1 : ℝ) Z n)†) z) atTop (𝓝 ((Z_star†) z))) ∧
      opBracketC (opBracketC Z_star (Z_star†)) Z_star = Z_star ∧
      P * Z_star = P * Z ∧
      (∀ z : Hc H, ‖Z z‖ ≤ ‖Z_star z‖) := by
  set Zp : Hc H →L[ℂ] Hc H := P * Z
  set Zr : Hc H →L[ℂ] Hc H := (1 - P) * Z
  set Q : Hc H →L[ℂ] Hc H := 1 - P
  have hQ_idem : Q * Q = Q := by
    dsimp [Q]; rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, hP_idem]; abel
  have hQ_sa : Q† = Q := by
    dsimp [Q]; rw [map_sub, adjoint_one_eq, hP_sa]
  have hPQ : P * Q = 0 := by dsimp [Q]; rw [mul_sub, mul_one, hP_idem, sub_self]
  have hQP : Q * P = 0 := by dsimp [Q]; rw [sub_mul, one_mul, hP_idem, sub_self]
  have hQZ : Q * Z = Z * Q := by
    dsimp [Q]; rw [sub_mul, mul_sub, one_mul, mul_one]; dsimp [Zp] at hPZ; rw [hPZ]
  have hPZ_adj : P * Z† = Z† * P := by
    have h := congrArg ContinuousLinearMap.adjoint hPZ
    rw [adjoint_mul_eq, adjoint_mul_eq, hP_sa] at h
    exact h.symm
  have hQZ_adj : Q * Z† = Z† * Q := by
    dsimp [Q]; rw [sub_mul, mul_sub, one_mul, mul_one, hPZ_adj]
  have hZr_bnd : 2 * (1 : ℝ) * ‖Zr‖ ^ 2 ≤ 1 := by linarith
  obtain ⟨Vr, hVr_lim, hVr_adj, hVr_sq, hVr_cub, hVr_ge⟩ :=
    lieNewtonSchulz_sot_limit_complex hSpecProj (α := 1) one_pos hZr_sq hZr_bnd
  have hQ_pres : ∀ n, Q * lieNSIter (1 : ℝ) Zr n = lieNSIter (1 : ℝ) Zr n ∧
      lieNSIter (1 : ℝ) Zr n * Q = lieNSIter (1 : ℝ) Zr n := fun n => by
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · change Q * (Q * Z) = Q * Z; rw [← mul_assoc, hQ_idem]
      · change Q * Z * Q = Q * Z; rw [mul_assoc, ← hQZ, ← mul_assoc, hQ_idem]
    | succ k ih =>
      set W := lieNSIter (1 : ℝ) Zr k
      have hQW : Q * W = W := ih.1
      have hWQ : W * Q = W := ih.2
      have hQWa : Q * W† = W† := by
        have h := congrArg ContinuousLinearMap.adjoint hWQ
        simpa [adjoint_mul_eq, hQ_sa] using h
      have hWaQ : W† * Q = W† := by
        have h := congrArg ContinuousLinearMap.adjoint hQW
        simpa [adjoint_mul_eq, hQ_sa] using h
      have hbrL : Q * opBracketC (opBracketC W (W†)) W = opBracketC (opBracketC W (W†)) W := by
        simp only [opBracketC, mul_sub, sub_mul, ← mul_assoc]
        rw [hQW, hQWa]
      have hbrR : opBracketC (opBracketC W (W†)) W * Q = opBracketC (opBracketC W (W†)) W := by
        simp only [opBracketC, mul_sub, sub_mul, mul_assoc]
        rw [hWQ, hWaQ]
      refine ⟨?_, ?_⟩
      · change Q * ((3 / 2 : ℂ) • W - (((1 : ℝ) / 2 : ℝ) : ℂ) • opBracketC (opBracketC W (W†)) W) =
          (3 / 2 : ℂ) • W - (((1 : ℝ) / 2 : ℝ) : ℂ) • opBracketC (opBracketC W (W†)) W
        rw [mul_sub, mul_smul_comm, mul_smul_comm, hQW, hbrL]
      · change ((3 / 2 : ℂ) • W - (((1 : ℝ) / 2 : ℝ) : ℂ) • opBracketC (opBracketC W (W†)) W) * Q =
          (3 / 2 : ℂ) • W - (((1 : ℝ) / 2 : ℝ) : ℂ) • opBracketC (opBracketC W (W†)) W
        rw [sub_mul, smul_mul_assoc, smul_mul_assoc, hWQ, hbrR]
  have hiter_split : ∀ n, lieNSIter (1 : ℝ) Z n = Zp + lieNSIter (1 : ℝ) Zr n := fun n => by
    induction n with
    | zero =>
      change Z = P * Z + (1 - P) * Z
      rw [sub_mul, one_mul]; abel
    | succ k ih =>
      set Wr := lieNSIter (1 : ℝ) Zr k
      have hQWr : Q * Wr = Wr := (hQ_pres k).1
      have hWrQ : Wr * Q = Wr := (hQ_pres k).2
      have hPWr : P * Wr = 0 := by rw [← hQWr, ← mul_assoc, hPQ, zero_mul]
      have hWrP : Wr * P = 0 := by rw [← hWrQ, mul_assoc, hQP, mul_zero]
      have hZpP : Zp * P = Zp := by dsimp [Zp]; rw [mul_assoc, ← hPZ, ← mul_assoc, hP_idem]
      have hPZp : P * Zp = Zp := by dsimp [Zp]; rw [← mul_assoc, hP_idem]
      have hZpWr : Zp * Wr = 0 := by rw [← hZpP, mul_assoc, hPWr, mul_zero]
      have hWrZp : Wr * Zp = 0 := by rw [← hPZp, ← mul_assoc, hWrP, zero_mul]
      have hZpWra : Zp * Wr† = 0 := by
        have h := congrArg ContinuousLinearMap.adjoint hWrP
        rw [adjoint_mul_eq, hP_sa, map_zero] at h
        rw [← hZpP, mul_assoc, h, mul_zero]
      have hWraZp : Wr† * Zp = 0 := by
        have h := congrArg ContinuousLinearMap.adjoint hPWr
        rw [adjoint_mul_eq, hP_sa, map_zero] at h
        rw [← hPZp, ← mul_assoc, h, zero_mul]
      have hZpaWr : Zp† * Wr = 0 := by
        have h : Zp† * P = Zp† := by
          have := congrArg ContinuousLinearMap.adjoint hPZp
          simpa [adjoint_mul_eq, hP_sa] using this
        rw [← h, mul_assoc, hPWr, mul_zero]
      have hWrZpa : Wr * Zp† = 0 := by
        have h : P * Zp† = Zp† := by
          have := congrArg ContinuousLinearMap.adjoint hZpP
          simpa [adjoint_mul_eq, hP_sa] using this
        rw [← h, ← mul_assoc, hWrP, zero_mul]
      have hcross1 : opBracketC (Zp + Wr) ((Zp + Wr)†) = opBracketC Zp (Zp†) + opBracketC Wr (Wr†) := by
        rw [map_add]
        simp only [opBracketC, add_mul, mul_add, hZpWra, hWrZpa, hZpaWr, hWraZp, add_zero, zero_add]
        abel
      have hH_orth : opBracketC Zp (Zp†) * Wr = 0 ∧ Wr * opBracketC Zp (Zp†) = 0 ∧
          opBracketC Wr (Wr†) * Zp = 0 ∧ Zp * opBracketC Wr (Wr†) = 0 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [opBracketC, sub_mul, mul_assoc, hZpaWr, hZpWr, mul_zero, sub_self]
        · simp only [opBracketC, mul_sub, ← mul_assoc, hWrZp, hWrZpa, zero_mul, sub_self]
        · simp only [opBracketC, sub_mul, mul_assoc, hWraZp, hWrZp, mul_zero, sub_self]
        · simp only [opBracketC, mul_sub, ← mul_assoc, hZpWr, hZpWra, zero_mul, sub_self]
      have hcross2 : opBracketC (opBracketC (Zp + Wr) ((Zp + Wr)†)) (Zp + Wr) =
          opBracketC (opBracketC Zp (Zp†)) Zp + opBracketC (opBracketC Wr (Wr†)) Wr := by
        rw [hcross1]
        simp only [opBracketC, add_mul, mul_add]
        have h1 := hH_orth.1; have h2 := hH_orth.2.1
        have h3 := hH_orth.2.2.1; have h4 := hH_orth.2.2.2
        simp only [opBracketC] at h1 h2 h3 h4
        rw [h1, h2, h3, h4]; abel
      change (3 / 2 : ℂ) • lieNSIter (1 : ℝ) Z k -
          (((1 : ℝ) / 2 : ℝ) : ℂ) • opBracketC (opBracketC (lieNSIter (1 : ℝ) Z k) ((lieNSIter (1 : ℝ) Z k)†))
            (lieNSIter (1 : ℝ) Z k) = _
      rw [ih, hcross2, hZp_su2]
      change (3 / 2 : ℂ) • (Zp + Wr) - (((1 : ℝ) / 2 : ℝ) : ℂ) • (Zp + opBracketC (opBracketC Wr (Wr†)) Wr) =
        Zp + ((3 / 2 : ℂ) • Wr - (((1 : ℝ) / 2 : ℝ) : ℂ) • opBracketC (opBracketC Wr (Wr†)) Wr)
      rw [smul_add, smul_add]
      have hcoef : (3 / 2 : ℂ) • Zp - (((1 : ℝ) / 2 : ℝ) : ℂ) • Zp = Zp := by
        rw [← sub_smul]; norm_num
      calc (3 / 2 : ℂ) • Zp + (3 / 2 : ℂ) • Wr -
            ((((1 : ℝ) / 2 : ℝ) : ℂ) • Zp + (((1 : ℝ) / 2 : ℝ) : ℂ) • opBracketC (opBracketC Wr (Wr†)) Wr)
          = ((3 / 2 : ℂ) • Zp - (((1 : ℝ) / 2 : ℝ) : ℂ) • Zp) +
            ((3 / 2 : ℂ) • Wr - (((1 : ℝ) / 2 : ℝ) : ℂ) • opBracketC (opBracketC Wr (Wr†)) Wr) := by abel
        _ = Zp + ((3 / 2 : ℂ) • Wr - (((1 : ℝ) / 2 : ℝ) : ℂ) • opBracketC (opBracketC Wr (Wr†)) Wr) := by rw [hcoef]
  have hQVr : Q * Vr = Vr := by
    apply ContinuousLinearMap.ext; intro z
    have h1 : Tendsto (fun n => Q (lieNSIter (1 : ℝ) Zr n z)) atTop (𝓝 (Q (Vr z))) :=
      (Q.continuous.tendsto (Vr z)).comp (hVr_lim z)
    have h2 : (fun n => Q (lieNSIter (1 : ℝ) Zr n z)) = fun n => lieNSIter (1 : ℝ) Zr n z :=
      funext fun n => DFunLike.congr_fun (hQ_pres n).1 z
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hVr_lim z)
  have hVrQ : Vr * Q = Vr := by
    apply ContinuousLinearMap.ext; intro z
    have h1 := hVr_lim (Q z)
    have h2 : (fun n => lieNSIter (1 : ℝ) Zr n (Q z)) = fun n => lieNSIter (1 : ℝ) Zr n z :=
      funext fun n => DFunLike.congr_fun (hQ_pres n).2 z
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hVr_lim z)
  have hPVr : P * Vr = 0 := by rw [← hQVr, ← mul_assoc, hPQ, zero_mul]
  have hVrP : Vr * P = 0 := by rw [← hVrQ, mul_assoc, hQP, mul_zero]
  refine ⟨Zp + Vr, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have hEq : (fun n => lieNSIter (1 : ℝ) Z n z) = fun n => Zp z + lieNSIter (1 : ℝ) Zr n z :=
      funext fun n => by rw [hiter_split n]; rfl
    rw [hEq]
    exact tendsto_const_nhds.add (hVr_lim z)
  · intro z
    have hEq : (fun n => ((lieNSIter (1 : ℝ) Z n)†) z) =
        fun n => (Zp†) z + ((lieNSIter (1 : ℝ) Zr n)†) z :=
      funext fun n => by rw [hiter_split n, map_add]; rfl
    rw [hEq, map_add]
    exact tendsto_const_nhds.add (hVr_adj z)
  · have hZpP : Zp * P = Zp := by dsimp [Zp]; rw [mul_assoc, ← hPZ, ← mul_assoc, hP_idem]
    have hPZp : P * Zp = Zp := by dsimp [Zp]; rw [← mul_assoc, hP_idem]
    have hZpVr : Zp * Vr = 0 := by rw [← hZpP, mul_assoc, hPVr, mul_zero]
    have hVrZp : Vr * Zp = 0 := by rw [← hPZp, ← mul_assoc, hVrP, zero_mul]
    have hZpVra : Zp * Vr† = 0 := by
      have h := congrArg ContinuousLinearMap.adjoint hVrP
      rw [adjoint_mul_eq, hP_sa, map_zero] at h
      rw [← hZpP, mul_assoc, h, mul_zero]
    have hVraZp : Vr† * Zp = 0 := by
      have h := congrArg ContinuousLinearMap.adjoint hPVr
      rw [adjoint_mul_eq, hP_sa, map_zero] at h
      rw [← hPZp, ← mul_assoc, h, zero_mul]
    have hZpaVr : Zp† * Vr = 0 := by
      have h : Zp† * P = Zp† := by
        have := congrArg ContinuousLinearMap.adjoint hPZp
        simpa [adjoint_mul_eq, hP_sa] using this
      rw [← h, mul_assoc, hPVr, mul_zero]
    have hVrZpa : Vr * Zp† = 0 := by
      have h : P * Zp† = Zp† := by
        have := congrArg ContinuousLinearMap.adjoint hZpP
        simpa [adjoint_mul_eq, hP_sa] using this
      rw [← h, ← mul_assoc, hVrP, zero_mul]
    have hbr_Vr : opBracketC (opBracketC Vr (Vr†)) Vr = Vr := by
      have h1 : Vr† * Vr * Vr = 0 := by rw [mul_assoc, hVr_sq, mul_zero]
      have h2 : Vr * Vr * Vr† = 0 := by rw [hVr_sq, zero_mul]
      calc opBracketC (opBracketC Vr (Vr†)) Vr
          = Vr * Vr† * Vr - Vr† * Vr * Vr - (Vr * Vr * Vr† - Vr * Vr† * Vr) := by
              simp only [opBracketC]; noncomm_ring
        _ = (2 : ℂ) • (Vr * Vr† * Vr) := by rw [h1, h2, sub_zero, zero_sub, sub_neg_eq_add, two_smul]
        _ = Vr := by simpa using hVr_cub
    have hc1 : opBracketC (Zp + Vr) ((Zp + Vr)†) = opBracketC Zp (Zp†) + opBracketC Vr (Vr†) := by
      rw [map_add]
      simp only [opBracketC, add_mul, mul_add, hZpVra, hVrZpa, hZpaVr, hVraZp, add_zero, zero_add]
      abel
    have ho1 : opBracketC Zp (Zp†) * Vr = 0 := by
      simp only [opBracketC, sub_mul, mul_assoc, hZpaVr, hZpVr, mul_zero, sub_self]
    have ho2 : Vr * opBracketC Zp (Zp†) = 0 := by
      simp only [opBracketC, mul_sub, ← mul_assoc, hVrZp, hVrZpa, zero_mul, sub_self]
    have ho3 : opBracketC Vr (Vr†) * Zp = 0 := by
      simp only [opBracketC, sub_mul, mul_assoc, hVraZp, hVrZp, mul_zero, sub_self]
    have ho4 : Zp * opBracketC Vr (Vr†) = 0 := by
      simp only [opBracketC, mul_sub, ← mul_assoc, hZpVr, hZpVra, zero_mul, sub_self]
    rw [hc1]
    have hsplit : opBracketC (opBracketC Zp (Zp†) + opBracketC Vr (Vr†)) (Zp + Vr) =
        opBracketC (opBracketC Zp (Zp†)) Zp + opBracketC (opBracketC Vr (Vr†)) Vr := by
      simp only [opBracketC, add_mul, mul_add]
      simp only [opBracketC] at ho1 ho2 ho3 ho4
      rw [ho1, ho2, ho3, ho4]; abel
    rw [hsplit, hZp_su2, hbr_Vr]
  · rw [mul_add, hPVr, add_zero]; dsimp [Zp]; rw [← mul_assoc, hP_idem]
  · intro z
    have hZp_orth : ⟪Zp z, Vr z⟫_ℂ = 0 := by
      have h1 : P (Zp z) = Zp z := by
        change (P * Zp) z = Zp z; dsimp [Zp]; rw [← mul_assoc, hP_idem]
      rw [← h1, ← hP_sa, ContinuousLinearMap.adjoint_inner_left]
      change ⟪Zp z, (P * Vr) z⟫_ℂ = 0
      rw [hPVr, zero_apply, inner_zero_right]
    have hZr_orth : ⟪Zp z, Zr z⟫_ℂ = 0 := by
      have h1 : P (Zp z) = Zp z := by
        change (P * Zp) z = Zp z; dsimp [Zp]; rw [← mul_assoc, hP_idem]
      rw [← h1, ← hP_sa, ContinuousLinearMap.adjoint_inner_left]
      change ⟪Zp z, (P * (Q * Z)) z⟫_ℂ = 0
      rw [← mul_assoc, hPQ, zero_mul, zero_apply, inner_zero_right]
    have hZ_eq : Z z = Zp z + Zr z := by
      change Z z = (P * Z + (1 - P) * Z) z
      rw [sub_mul, one_mul, add_sub_cancel]
    have hpyth1 : ‖Z z‖ ^ 2 = ‖Zp z‖ ^ 2 + ‖Zr z‖ ^ 2 := by
      rw [hZ_eq, norm_add_sq (𝕜 := ℂ), hZr_orth, map_zero, mul_zero, add_zero]
    have hpyth2 : ‖(Zp + Vr) z‖ ^ 2 = ‖Zp z‖ ^ 2 + ‖Vr z‖ ^ 2 := by
      change ‖Zp z + Vr z‖ ^ 2 = _
      rw [norm_add_sq (𝕜 := ℂ), hZp_orth, map_zero, mul_zero, add_zero]
    have hge : ‖Zr z‖ ^ 2 ≤ ‖Vr z‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hVr_ge z) 2
    have hsq : ‖Z z‖ ^ 2 ≤ ‖(Zp + Vr) z‖ ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

set_option maxHeartbeats 1000000 in
/-- **Theorem A6.1(2) (Zero-ultrapower WOT-closed `su(2)` extraction):**
If `k ⊆ so(H)` is a sequentially WOT-closed real Lie subalgebra of skew-adjoint operators on a
real Hilbert space `H`, and `A ∈ k` satisfies `‖A‖ * ‖B‖ < ‖[A, B]‖` for some `B ∈ k` (i.e.
`‖ad_A|_k‖ > ‖A‖`), then `k` itself contains an exact nonzero `su(2)`-triple `(X_∞, Y_∞, H_∞)`
with `[X_∞, Y_∞] = 2 H_∞`, `[H_∞, X_∞] = 2 Y_∞`, `[H_∞, Y_∞] = -2 X_∞`, `H_∞ ≠ 0`, and
`H_∞^3 = -H_∞` (so `exp(π H_∞)` is a nontrivial orthogonal involution). -/
theorem su2_triple_of_adNorm_gt
    (hSinclair : SinclairSpectralRadius.{u})
    (hArv : ArvesonSpectralSubspaceAdditivity.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    {k : Submodule ℝ (H →L[ℝ] H)}
    (hk_wot : ∀ (S : ℕ → H →L[ℝ] H) (T : H →L[ℝ] H), (∀ n, S n ∈ k) →
      (∀ u v : H, Tendsto (fun n => ⟪S n u, v⟫_ℝ) atTop (𝓝 ⟪T u, v⟫_ℝ)) → T ∈ k)
    (hk_skew : ∀ B ∈ k, B† = -B)
    (hk_lie : ∀ B ∈ k, ∀ C ∈ k, opBracket B C ∈ k)
    {A B_wit : H →L[ℝ] H} (hA : A ∈ k) (hB_wit : B_wit ∈ k)
    (hgt : ‖A‖ * ‖B_wit‖ < ‖opBracket A B_wit‖) :
    ∃ (X_inf Y_inf H_inf : H →L[ℝ] H),
      X_inf ∈ k ∧ Y_inf ∈ k ∧ H_inf ∈ k ∧ H_inf ≠ 0 ∧
      opBracket X_inf Y_inf = (2 : ℝ) • H_inf ∧
      opBracket H_inf X_inf = (2 : ℝ) • Y_inf ∧
      opBracket H_inf Y_inf = (-2 : ℝ) • X_inf ∧
      H_inf * H_inf * H_inf = -H_inf := by
  -- Step 1: Norm-closedness of `k` and its complexification `k_C ⊆ B(Hc H)`.
  have hk_closed : IsClosed (k : Set (H →L[ℝ] H)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro S T hSk hlim
    refine hk_wot S T hSk fun u v => ?_
    have hSu : Tendsto (fun n => S n u) atTop (𝓝 (T u)) :=
      ((ContinuousLinearMap.apply ℝ H u).continuous.tendsto T).comp hlim
    exact hSu.inner tendsto_const_nhds
  let reOp : (Hc H →L[ℂ] Hc H) →L[ℝ] (H →L[ℝ] H) :=
    LinearMap.mkContinuous
      { toFun := fun Z => LinearMap.mkContinuous
          { toFun := fun u => (Z ⟨u, 0⟩).re
            map_add' := fun u v => by
              have h : (⟨u + v, 0⟩ : Hc H) = ⟨u, 0⟩ + ⟨v, 0⟩ := by apply Hc.ext <;> simp
              rw [h, map_add]; rfl
            map_smul' := fun r u => by
              have h : (⟨r • u, 0⟩ : Hc H) = (r : ℂ) • (⟨u, 0⟩ : Hc H) := by
                rw [Hc.smul_def]; apply Hc.ext <;> simp
              rw [h, map_smul]; change ((r : ℂ) • Z ⟨u, 0⟩).re = _; rw [Hc.smul_def]; simp }
          ‖Z‖ fun u => by
            have h1 : ‖(Z ⟨u, 0⟩).re‖ ≤ ‖Z ⟨u, 0⟩‖ := by
              have hsq := Hc.norm_sq_eq (Z ⟨u, 0⟩)
              have : ‖(Z ⟨u, 0⟩).re‖ ^ 2 ≤ ‖Z ⟨u, 0⟩‖ ^ 2 := by nlinarith [sq_nonneg ‖(Z ⟨u, 0⟩).im‖]
              exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
            have h2 : ‖(⟨u, 0⟩ : Hc H)‖ = ‖u‖ := by
              have hsq := Hc.norm_sq_eq (⟨u, 0⟩ : Hc H); simp at hsq
              nlinarith [norm_nonneg (⟨u, 0⟩ : Hc H), norm_nonneg u]
            exact h1.trans ((Z.le_opNorm _).trans (by rw [h2]))
        map_add' := fun Z₁ Z₂ => by ext u; rfl
        map_smul' := fun r Z => by
          ext u; change (r • Z ⟨u, 0⟩).re = r • (Z ⟨u, 0⟩).re
          rw [← Complex.coe_smul, Hc.smul_def]; simp }
      1 fun Z => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Z) fun u => by
          have h1 : ‖(Z ⟨u, 0⟩).re‖ ≤ ‖Z ⟨u, 0⟩‖ := by
            have hsq := Hc.norm_sq_eq (Z ⟨u, 0⟩)
            have : ‖(Z ⟨u, 0⟩).re‖ ^ 2 ≤ ‖Z ⟨u, 0⟩‖ ^ 2 := by nlinarith [sq_nonneg ‖(Z ⟨u, 0⟩).im‖]
            exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
          have h2 : ‖(⟨u, 0⟩ : Hc H)‖ = ‖u‖ := by
            have hsq := Hc.norm_sq_eq (⟨u, 0⟩ : Hc H); simp at hsq
            nlinarith [norm_nonneg (⟨u, 0⟩ : Hc H), norm_nonneg u]
          exact h1.trans ((Z.le_opNorm _).trans (by rw [h2]))
  let imOp : (Hc H →L[ℂ] Hc H) →L[ℝ] (H →L[ℝ] H) :=
    LinearMap.mkContinuous
      { toFun := fun Z => LinearMap.mkContinuous
          { toFun := fun u => (Z ⟨u, 0⟩).im
            map_add' := fun u v => by
              have h : (⟨u + v, 0⟩ : Hc H) = ⟨u, 0⟩ + ⟨v, 0⟩ := by apply Hc.ext <;> simp
              rw [h, map_add]; rfl
            map_smul' := fun r u => by
              have h : (⟨r • u, 0⟩ : Hc H) = (r : ℂ) • (⟨u, 0⟩ : Hc H) := by
                rw [Hc.smul_def]; apply Hc.ext <;> simp
              rw [h, map_smul]; change ((r : ℂ) • Z ⟨u, 0⟩).im = _; rw [Hc.smul_def]; simp }
          ‖Z‖ fun u => by
            have h1 : ‖(Z ⟨u, 0⟩).im‖ ≤ ‖Z ⟨u, 0⟩‖ := by
              have hsq := Hc.norm_sq_eq (Z ⟨u, 0⟩)
              have : ‖(Z ⟨u, 0⟩).im‖ ^ 2 ≤ ‖Z ⟨u, 0⟩‖ ^ 2 := by nlinarith [sq_nonneg ‖(Z ⟨u, 0⟩).re‖]
              exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
            have h2 : ‖(⟨u, 0⟩ : Hc H)‖ = ‖u‖ := by
              have hsq := Hc.norm_sq_eq (⟨u, 0⟩ : Hc H); simp at hsq
              nlinarith [norm_nonneg (⟨u, 0⟩ : Hc H), norm_nonneg u]
            exact h1.trans ((Z.le_opNorm _).trans (by rw [h2]))
        map_add' := fun Z₁ Z₂ => by ext u; rfl
        map_smul' := fun r Z => by
          ext u; change (r • Z ⟨u, 0⟩).im = r • (Z ⟨u, 0⟩).im
          rw [← Complex.coe_smul, Hc.smul_def]; simp }
      1 fun Z => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Z) fun u => by
          have h1 : ‖(Z ⟨u, 0⟩).im‖ ≤ ‖Z ⟨u, 0⟩‖ := by
            have hsq := Hc.norm_sq_eq (Z ⟨u, 0⟩)
            have : ‖(Z ⟨u, 0⟩).im‖ ^ 2 ≤ ‖Z ⟨u, 0⟩‖ ^ 2 := by nlinarith [sq_nonneg ‖(Z ⟨u, 0⟩).re‖]
            exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
          have h2 : ‖(⟨u, 0⟩ : Hc H)‖ = ‖u‖ := by
            have hsq := Hc.norm_sq_eq (⟨u, 0⟩ : Hc H); simp at hsq
            nlinarith [norm_nonneg (⟨u, 0⟩ : Hc H), norm_nonneg u]
          exact h1.trans ((Z.le_opNorm _).trans (by rw [h2]))
  have hre_opC : ∀ B₁ B₂ : H →L[ℝ] H, reOp (Hc.opC B₁ + Complex.I • Hc.opC B₂) = B₁ := fun B₁ B₂ => by
    ext u; change B₁ u + ((0 : ℝ) • B₂ u - (1 : ℝ) • B₂ 0) = B₁ u; simp
  have him_opC : ∀ B₁ B₂ : H →L[ℝ] H, imOp (Hc.opC B₁ + Complex.I • Hc.opC B₂) = B₂ := fun B₁ B₂ => by
    ext u; change B₁ 0 + ((1 : ℝ) • B₂ u + (0 : ℝ) • B₂ 0) = B₂ u; simp
  let kC : Submodule ℂ (Hc H →L[ℂ] Hc H) :=
    { carrier := {Z | ∃ B₁ ∈ k, ∃ B₂ ∈ k, Z = Hc.opC B₁ + Complex.I • Hc.opC B₂}
      zero_mem' := ⟨0, k.zero_mem, 0, k.zero_mem, by ext z <;> simp [Hc.opC, Hc.smul_def]⟩
      add_mem' := by
        rintro _ _ ⟨B₁, hB₁, B₂, hB₂, rfl⟩ ⟨C₁, hC₁, C₂, hC₂, rfl⟩
        refine ⟨B₁ + C₁, k.add_mem hB₁ hC₁, B₂ + C₂, k.add_mem hB₂ hC₂, ?_⟩
        rw [Hc.opC_add, Hc.opC_add, smul_add]; abel
      smul_mem' := by
        rintro c _ ⟨B₁, hB₁, B₂, hB₂, rfl⟩
        refine ⟨c.re • B₁ - c.im • B₂, k.sub_mem (k.smul_mem c.re hB₁) (k.smul_mem c.im hB₂),
          c.im • B₁ + c.re • B₂, k.add_mem (k.smul_mem c.im hB₁) (k.smul_mem c.re hB₂), ?_⟩
        have hc : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by
          apply Complex.ext <;> simp
        conv_lhs => rw [hc]
        rw [sub_eq_add_neg, Hc.opC_add, Hc.opC_add, Hc.opC_smul, Hc.opC_smul,
          show Hc.opC (-(c.im • B₂)) = -((c.im : ℂ) • Hc.opC B₂) by
            rw [show -(c.im • B₂) = (-c.im) • B₂ by simp, Hc.opC_smul]; simp,
          Hc.opC_smul]
        simp only [add_smul, smul_add, smul_smul]
        have hcoeff : ((c.re : ℂ) + Complex.I * (c.im : ℂ)) * Complex.I =
            Complex.I * (c.re : ℂ) - (c.im : ℂ) := by
          rw [add_mul, mul_assoc, mul_comm (c.im : ℂ) Complex.I, ← mul_assoc Complex.I,
            Complex.I_mul_I]; ring
        rw [hcoeff, sub_smul]
        abel }
  have hkC_closed : IsClosed (kC : Set (Hc H →L[ℂ] Hc H)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro Zn Z hZn hlim
    have hre_mem : reOp Z ∈ k :=
      hk_closed.mem_of_tendsto ((reOp.continuous.tendsto Z).comp hlim) (Eventually.of_forall fun n => by
        dsimp only [Function.comp_apply]
        obtain ⟨B₁, hB₁, B₂, _, hEq⟩ := hZn n
        rw [hEq, hre_opC]; exact hB₁)
    have him_mem : imOp Z ∈ k :=
      hk_closed.mem_of_tendsto ((imOp.continuous.tendsto Z).comp hlim) (Eventually.of_forall fun n => by
        dsimp only [Function.comp_apply]
        obtain ⟨B₁, _, B₂, hB₂, hEq⟩ := hZn n
        rw [hEq, him_opC]; exact hB₂)
    refine ⟨reOp Z, hre_mem, imOp Z, him_mem, ?_⟩
    have hrec : ∀ n, Zn n = Hc.opC (reOp (Zn n)) + Complex.I • Hc.opC (imOp (Zn n)) := fun n => by
      obtain ⟨B₁, _, B₂, _, hEq⟩ := hZn n
      rw [hEq, hre_opC, him_opC]
    let opCL : (H →L[ℝ] H) →L[ℝ] (Hc H →L[ℂ] Hc H) :=
      LinearMap.mkContinuous
        { toFun := Hc.opC
          map_add' := Hc.opC_add
          map_smul' := fun r T => by simpa [RingHom.id_apply] using Hc.opC_smul r T }
        1 fun T => by simp [Hc.opC_norm_eq]
    have hlim2 : Tendsto (fun n => Hc.opC (reOp (Zn n)) + Complex.I • Hc.opC (imOp (Zn n)))
        atTop (𝓝 (Hc.opC (reOp Z) + Complex.I • Hc.opC (imOp Z))) :=
      ((opCL.continuous.comp reOp.continuous).tendsto Z |>.comp hlim).add
        (tendsto_const_nhds.smul ((opCL.continuous.comp imOp.continuous).tendsto Z |>.comp hlim))
    have hEq_fn : (fun n => Hc.opC (reOp (Zn n)) + Complex.I • Hc.opC (imOp (Zn n))) = Zn :=
      funext fun n => (hrec n).symm
    rw [hEq_fn] at hlim2
    exact tendsto_nhds_unique hlim hlim2
  have : CompleteSpace kC := hkC_closed.completeSpace_coe
  -- Step 2: `H_A = -i opC A`, `D = ad_{H_A}|_{kC}`, `‖H_A‖ < ‖D‖`, and `+‖D‖` is an approximate eigenvalue of `D`.
  set HA : Hc H →L[ℂ] Hc H := (-Complex.I) • Hc.opC A
  have hHA_sa : HA† = HA := Hc.selfAdjoint_neg_I_smul_opC (hk_skew A hA)
  have hHA_norm : ‖HA‖ = ‖A‖ := by
    dsimp [HA]; rw [norm_smul, norm_neg, Complex.norm_I, one_mul, Hc.opC_norm_eq]
  have hbr_kC : ∀ Z ∈ kC, opBracketC HA Z ∈ kC := by
    rintro _ ⟨B₁, hB₁, B₂, hB₂, rfl⟩
    refine ⟨opBracket A B₂, hk_lie A hA B₂ hB₂, -(opBracket A B₁), k.neg_mem (hk_lie A hA B₁ hB₁), ?_⟩
    have h1 : opBracketC HA (Hc.opC B₁) = (-Complex.I) • Hc.opC (opBracket A B₁) := by
      dsimp [HA, opBracketC, opBracket]; rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← Hc.opC_mul, ← Hc.opC_mul]
      have hsub : Hc.opC (A * B₁ - B₁ * A) = Hc.opC (A * B₁) - Hc.opC (B₁ * A) := by
        rw [sub_eq_add_neg, Hc.opC_add, show -(B₁ * A) = (-1 : ℝ) • (B₁ * A) by simp, Hc.opC_smul]; simp [sub_eq_add_neg]
      rw [hsub]
    have h2 : opBracketC HA (Complex.I • Hc.opC B₂) = Hc.opC (opBracket A B₂) := by
      dsimp [HA, opBracketC, opBracket]
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [mul_neg, neg_mul, Complex.I_mul_I, neg_neg, one_smul, one_smul, ← Hc.opC_mul, ← Hc.opC_mul]
      have hsub : Hc.opC (A * B₂ - B₂ * A) = Hc.opC (A * B₂) - Hc.opC (B₂ * A) := by
        rw [sub_eq_add_neg, Hc.opC_add, show -(B₂ * A) = (-1 : ℝ) • (B₂ * A) by simp, Hc.opC_smul]; simp [sub_eq_add_neg]
      rw [hsub]
    have hadd : opBracketC HA (Hc.opC B₁ + Complex.I • Hc.opC B₂) =
        opBracketC HA (Hc.opC B₁) + opBracketC HA (Complex.I • Hc.opC B₂) := by
      simp only [opBracketC, mul_add, add_mul]; abel
    rw [hadd, h1, h2, show Hc.opC (-opBracket A B₁) = -Hc.opC (opBracket A B₁) by
      rw [show -opBracket A B₁ = (-1 : ℝ) • opBracket A B₁ by simp, Hc.opC_smul]; simp]
    simp [add_comm]
  let D : kC →L[ℂ] kC :=
    LinearMap.mkContinuous
      { toFun := fun Z => ⟨opBracketC HA Z.1, hbr_kC Z.1 Z.2⟩
        map_add' := fun Z₁ Z₂ => Subtype.ext (by simp [opBracketC, mul_add, add_mul]; abel)
        map_smul' := fun c Z => Subtype.ext (by simp [opBracketC, smul_sub]) }
      (2 * ‖HA‖) fun Z => by
        change ‖opBracketC HA Z.1‖ ≤ 2 * ‖HA‖ * ‖Z.1‖
        unfold opBracketC
        calc ‖HA * Z.1 - Z.1 * HA‖ ≤ ‖HA * Z.1‖ + ‖Z.1 * HA‖ := norm_sub_le _ _
          _ ≤ ‖HA‖ * ‖Z.1‖ + ‖Z.1‖ * ‖HA‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = 2 * ‖HA‖ * ‖Z.1‖ := by ring
  have hHA_lt_D : ‖HA‖ < ‖D‖ := by
    have hBne : B_wit ≠ 0 := by
      intro h0; subst h0; simp [opBracket] at hgt
    have hBpos : 0 < ‖B_wit‖ := norm_pos_iff.2 hBne
    let Z_wit : kC := ⟨Hc.opC B_wit, B_wit, hB_wit, 0, k.zero_mem, by
      ext z <;> simp [Hc.opC, Hc.smul_def]⟩
    have hZnorm : ‖Z_wit‖ = ‖B_wit‖ := by change ‖Hc.opC B_wit‖ = ‖B_wit‖; exact Hc.opC_norm_eq B_wit
    have hDZ : ‖D Z_wit‖ = ‖opBracket A B_wit‖ := by
      change ‖opBracketC HA (Hc.opC B_wit)‖ = ‖opBracket A B_wit‖
      have h1 : opBracketC HA (Hc.opC B_wit) = (-Complex.I) • Hc.opC (opBracket A B_wit) := by
        dsimp [HA, opBracketC, opBracket]; rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← Hc.opC_mul, ← Hc.opC_mul]
        have hsub : Hc.opC (A * B_wit - B_wit * A) = Hc.opC (A * B_wit) - Hc.opC (B_wit * A) := by
          rw [sub_eq_add_neg, Hc.opC_add, show -(B_wit * A) = (-1 : ℝ) • (B_wit * A) by simp, Hc.opC_smul]; simp [sub_eq_add_neg]
        rw [hsub]
      rw [h1, norm_smul, norm_neg, Complex.norm_I, one_mul, Hc.opC_norm_eq]
    have hle := D.le_opNorm Z_wit
    rw [hDZ, hZnorm] at hle
    rw [hHA_norm]
    have hlt : ‖A‖ * ‖B_wit‖ < ‖D‖ * ‖B_wit‖ := lt_of_lt_of_le hgt hle
    exact (mul_lt_mul_iff_left₀ hBpos).1 hlt
  have hDpos : 0 < ‖D‖ := lt_of_le_of_lt (norm_nonneg HA) hHA_lt_D
  have : Nontrivial kC := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hD0 : D = 0 := Subsingleton.elim _ _
    rw [hD0, norm_zero] at hDpos; exact lt_irrefl 0 hDpos
  have hD_herm : ∀ (t : ℝ) (Z : kC), ‖NormedSpace.exp (((t : ℂ) * Complex.I) • D) Z‖ = ‖Z‖ := by
    intro t Z
    have hconj : (NormedSpace.exp (((t : ℂ) * Complex.I) • D) Z).1 =
        NormedSpace.exp (((t : ℂ) * Complex.I) • HA) * Z.1 *
          NormedSpace.exp (((-t : ℂ) * Complex.I) • HA) := by
      let F : ℝ → Hc H →L[ℂ] Hc H := fun s =>
        NormedSpace.exp (((-s : ℂ) * Complex.I) • HA) *
          (NormedSpace.exp (((s : ℂ) * Complex.I) • D) Z).1 *
          NormedSpace.exp (((s : ℂ) * Complex.I) • HA)
      -- Derivative helper for `exp(s * c • T)` on any complete normed `ℂ`-algebra.
      have hexpD : ∀ (s : ℝ),
          HasDerivAt (fun r : ℝ => NormedSpace.exp (((r : ℂ) * Complex.I) • D))
            ((Complex.I • D) * NormedSpace.exp (((s : ℂ) * Complex.I) • D)) s := fun s => by
        have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • D) s
        have heq : ∀ r : ℝ, r • (Complex.I • D) = ((r : ℂ) * Complex.I) • D := fun r => by
          apply ContinuousLinearMap.ext; intro Z
          change r • (Complex.I • D Z) = ((r : ℂ) * Complex.I) • D Z
          rw [← Complex.coe_smul, smul_smul]
        refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => by dsimp only; rw [heq r])).congr_deriv ?_
        rw [heq s]
      have hexpHA : ∀ (c : ℂ) (s : ℝ),
          HasDerivAt (fun r : ℝ => NormedSpace.exp (((r : ℂ) * c) • HA))
            ((c • HA) * NormedSpace.exp (((s : ℂ) * c) • HA)) s := fun c s => by
        have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (c • HA) s
        have heq : ∀ r : ℝ, r • (c • HA) = ((r : ℂ) * c) • HA := fun r => by
          rw [← Complex.coe_smul, smul_smul]
        refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => by dsimp only; rw [heq r])).congr_deriv ?_
        rw [heq s]
      have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := fun s => by
        let incR : kC →L[ℝ] (Hc H →L[ℂ] Hc H) := kC.subtypeL.restrictScalars ℝ
        have hd_mid : HasDerivAt (fun r : ℝ => (NormedSpace.exp (((r : ℂ) * Complex.I) • D) Z).1)
            (Complex.I • opBracketC HA (NormedSpace.exp (((s : ℂ) * Complex.I) • D) Z).1) s := by
          have h1 := ((ContinuousLinearMap.apply ℂ kC Z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hexpD s)
          have h2 := incR.hasFDerivAt.comp_hasDerivAt s h1
          exact h2
        have hd_pos := hexpHA Complex.I s
        have hd_neg : HasDerivAt (fun r : ℝ => NormedSpace.exp (((-r : ℂ) * Complex.I) • HA))
            ((-Complex.I • HA) * NormedSpace.exp (((-s : ℂ) * Complex.I) • HA)) s := by
          have h := hexpHA (-Complex.I) s
          have hEq : (fun r : ℝ => NormedSpace.exp (((r : ℂ) * -Complex.I) • HA)) =
              fun r : ℝ => NormedSpace.exp (((-r : ℂ) * Complex.I) • HA) := by
            funext r; congr 2; ring
          rw [hEq] at h
          refine h.congr_deriv ?_; congr 2; ring
        have hmul := (hd_neg.mul hd_mid).mul hd_pos
        refine hmul.congr_deriv ?_
        dsimp only [Pi.mul_apply]
        set Em := NormedSpace.exp (((-s : ℂ) * Complex.I) • HA)
        set Ep := NormedSpace.exp (((s : ℂ) * Complex.I) • HA)
        set M := (NormedSpace.exp (((s : ℂ) * Complex.I) • D) Z).1
        have hc1 : HA * Em = Em * HA := ((Commute.refl HA).smul_right _).exp_right
        simp only [opBracketC, neg_smul, neg_mul, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul,
          add_mul, smul_sub]
        rw [hc1]
        simp only [mul_assoc]
        abel
      have hconst := is_const_of_deriv_eq_zero (fun s => (hF_deriv s).differentiableAt)
        (fun s => (hF_deriv s).deriv) t 0
      have hF0 : F 0 = Z.1 := by
        dsimp only [F]
        have h0D : (((0 : ℝ) : ℂ) * Complex.I) • D = 0 := by
          rw [Complex.ofReal_zero, zero_mul]; exact zero_smul ℂ D
        have h0HA : (((0 : ℝ) : ℂ) * Complex.I) • HA = 0 := by
          rw [Complex.ofReal_zero, zero_mul]; exact zero_smul ℂ HA
        have h0HA' : ((-((0 : ℝ) : ℂ)) * Complex.I) • HA = 0 := by
          rw [Complex.ofReal_zero, neg_zero, zero_mul]; exact zero_smul ℂ HA
        rw [h0D, h0HA, h0HA', NormedSpace.exp_zero, NormedSpace.exp_zero, one_mul, mul_one]
        rfl
      rw [hF0] at hconst
      have h1 : NormedSpace.exp (((t : ℂ) * Complex.I) • HA) *
          NormedSpace.exp (((-t : ℂ) * Complex.I) • HA) = 1 := by
        rw [← exp_add_of_commute_clmC (((Commute.refl HA).smul_left _).smul_right _), ← add_smul]
        simp
      have h2 : NormedSpace.exp (((-t : ℂ) * Complex.I) • HA) *
          NormedSpace.exp (((t : ℂ) * Complex.I) • HA) = 1 := by
        rw [← exp_add_of_commute_clmC (((Commute.refl HA).smul_left _).smul_right _), ← add_smul]
        simp
      calc (NormedSpace.exp (((t : ℂ) * Complex.I) • D) Z).1
          = (NormedSpace.exp (((t : ℂ) * Complex.I) • HA) *
              NormedSpace.exp (((-t : ℂ) * Complex.I) • HA)) *
              (NormedSpace.exp (((t : ℂ) * Complex.I) • D) Z).1 *
              (NormedSpace.exp (((t : ℂ) * Complex.I) • HA) *
              NormedSpace.exp (((-t : ℂ) * Complex.I) • HA)) := by rw [h1, one_mul, mul_one]
        _ = NormedSpace.exp (((t : ℂ) * Complex.I) • HA) * F t *
              NormedSpace.exp (((-t : ℂ) * Complex.I) • HA) := by dsimp [F]; simp only [mul_assoc]
        _ = NormedSpace.exp (((t : ℂ) * Complex.I) • HA) * Z.1 *
              NormedSpace.exp (((-t : ℂ) * Complex.I) • HA) := by rw [hconst]
    change ‖(NormedSpace.exp (((t : ℂ) * Complex.I) • D) Z).1‖ = ‖Z.1‖
    rw [hconj, norm_adGroupC_eq hHA_sa t Z.1]
  -- Extract `+‖D‖` as an approximate eigenvalue of `D` on `kC`.
  obtain ⟨s, hs, happrox_s⟩ :=
    exists_approx_eigvec_hermitian_norm hSinclair D hD_herm
  have happrox_pos : ∀ ε > (0 : ℝ), ∃ Z : kC, ‖Z‖ = 1 ∧
      ‖opBracketC HA Z.1 - (‖D‖ : ℂ) • Z.1‖ < ε := by
    intro ε hε
    obtain ⟨Z, hZ1, hZε⟩ := happrox_s ε hε
    rcases hs with rfl | rfl
    · refine ⟨Z, hZ1, ?_⟩
      change ‖opBracketC HA Z.1 - ((1 * ‖D‖ : ℝ) : ℂ) • Z.1‖ < ε at hZε
      simpa [one_mul] using hZε
    · -- Conjugate `Z = opC B₁ + i opC B₂` to `conjZ = opC B₁ - i opC B₂`!
      obtain ⟨B₁, hB₁, B₂, hB₂, hZeq⟩ := Z.2
      let Zbar : kC := ⟨Hc.opC B₁ + Complex.I • Hc.opC (-B₂), B₁, hB₁, -B₂, k.neg_mem hB₂, rfl⟩
      have hconj_eq : ∀ (C₁ C₂ : H →L[ℝ] H) (z : Hc H),
          (Hc.opC C₁ + Complex.I • Hc.opC (-C₂)) (Hc.conjHc z) =
            Hc.conjHc ((Hc.opC C₁ + Complex.I • Hc.opC C₂) z) := fun C₁ C₂ z => by
        apply Hc.ext
        · change C₁ z.re + ((0 : ℝ) • (-C₂ z.re) - (1 : ℝ) • (-C₂ (-z.im))) =
            C₁ z.re + ((0 : ℝ) • C₂ z.re - (1 : ℝ) • C₂ z.im)
          simp
        · change C₁ (-z.im) + ((1 : ℝ) • (-C₂ z.re) + (0 : ℝ) • (-C₂ (-z.im))) =
            -(C₁ z.im + ((1 : ℝ) • C₂ z.re + (0 : ℝ) • C₂ z.im))
          simp; abel
      have hconj_norm : ∀ (C₁ C₂ : H →L[ℝ] H),
          ‖Hc.opC C₁ + Complex.I • Hc.opC (-C₂)‖ = ‖Hc.opC C₁ + Complex.I • Hc.opC C₂‖ := fun C₁ C₂ => by
        have hle : ∀ (X₁ X₂ : H →L[ℝ] H),
            ‖Hc.opC X₁ + Complex.I • Hc.opC (-X₂)‖ ≤ ‖Hc.opC X₁ + Complex.I • Hc.opC X₂‖ := fun X₁ X₂ => by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
          have h1 := hconj_eq X₁ X₂ (Hc.conjHc z)
          rw [Hc.conjHc_conjHc] at h1
          rw [h1, Hc.norm_conjHc]
          calc _ ≤ ‖Hc.opC X₁ + Complex.I • Hc.opC X₂‖ * ‖Hc.conjHc z‖ :=
                (Hc.opC X₁ + Complex.I • Hc.opC X₂).le_opNorm _
            _ = ‖Hc.opC X₁ + Complex.I • Hc.opC X₂‖ * ‖z‖ := by rw [Hc.norm_conjHc]
        apply le_antisymm (hle C₁ C₂)
        have h2 := hle C₁ (-C₂); simpa using h2
      refine ⟨Zbar, ?_, ?_⟩
      · change ‖Hc.opC B₁ + Complex.I • Hc.opC (-B₂)‖ = 1
        rw [hconj_norm B₁ B₂, ← hZeq]; exact hZ1
      · have hbr_opC : ∀ C : H →L[ℝ] H, opBracketC HA (Hc.opC C) = (-Complex.I) • Hc.opC (opBracket A C) := fun C => by
          dsimp [HA, opBracketC, opBracket]
          rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← Hc.opC_mul, ← Hc.opC_mul]
          have hsub : Hc.opC (A * C - C * A) = Hc.opC (A * C) - Hc.opC (C * A) := by
            rw [sub_eq_add_neg, Hc.opC_add, show -(C * A) = (-1 : ℝ) • (C * A) by simp, Hc.opC_smul]
            simp [sub_eq_add_neg]
          rw [hsub]
        have hbr_IopC : ∀ C : H →L[ℝ] H, opBracketC HA (Complex.I • Hc.opC C) = Hc.opC (opBracket A C) := fun C => by
          dsimp [HA, opBracketC, opBracket]
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
          rw [mul_neg, neg_mul, Complex.I_mul_I, neg_neg, one_smul, one_smul, ← Hc.opC_mul, ← Hc.opC_mul]
          have hsub : Hc.opC (A * C - C * A) = Hc.opC (A * C) - Hc.opC (C * A) := by
            rw [sub_eq_add_neg, Hc.opC_add, show -(C * A) = (-1 : ℝ) • (C * A) by simp, Hc.opC_smul]
            simp [sub_eq_add_neg]
          rw [hsub]
        have hopC_neg : ∀ C : H →L[ℝ] H, Hc.opC (-C) = -Hc.opC C := fun C => by
          rw [show -C = (-1 : ℝ) • C by simp, Hc.opC_smul]; simp
        have hopC_sub : ∀ C₁ C₂ : H →L[ℝ] H, Hc.opC (C₁ - C₂) = Hc.opC C₁ - Hc.opC C₂ := fun C₁ C₂ => by
          rw [sub_eq_add_neg, Hc.opC_add, hopC_neg, sub_eq_add_neg]
        have hbr_add : ∀ U V : Hc H →L[ℂ] Hc H, opBracketC HA (U + V) = opBracketC HA U + opBracketC HA V := fun U V => by
          simp only [opBracketC, mul_add, add_mul]; abel
        have hbr_negA : opBracket A (-B₂) = -opBracket A B₂ := by
          simp only [opBracket, mul_neg, neg_mul]; abel
        have hbr1 : opBracketC HA Zbar.1 - (‖D‖ : ℂ) • Zbar.1 =
            -(Hc.opC (opBracket A B₂ + ‖D‖ • B₁) + Complex.I • Hc.opC (opBracket A B₁ - ‖D‖ • B₂)) := by
          change opBracketC HA (Hc.opC B₁ + Complex.I • Hc.opC (-B₂)) -
              (‖D‖ : ℂ) • (Hc.opC B₁ + Complex.I • Hc.opC (-B₂)) = _
          rw [hbr_add, hbr_opC B₁, hbr_IopC (-B₂), hbr_negA, hopC_neg,
            Hc.opC_add, Hc.opC_smul, hopC_sub, Hc.opC_smul, hopC_neg B₂]
          simp only [smul_add, smul_neg, neg_smul, neg_add, sub_eq_add_neg,
            neg_neg, smul_comm (‖D‖ : ℂ) Complex.I]
          abel
        have hbr2 : (D Z - (((-1 : ℝ) * ‖D‖ : ℝ) : ℂ) • Z).1 =
            Hc.opC (opBracket A B₂ + ‖D‖ • B₁) + Complex.I • Hc.opC (-(opBracket A B₁ - ‖D‖ • B₂)) := by
          change opBracketC HA Z.1 - (((-1 : ℝ) * ‖D‖ : ℝ) : ℂ) • Z.1 = _
          rw [hZeq, hbr_add, hbr_opC B₁, hbr_IopC B₂,
            Hc.opC_add, Hc.opC_smul, hopC_neg, hopC_sub, Hc.opC_smul]
          have hneg1 : (((-1 : ℝ) * ‖D‖ : ℝ) : ℂ) = -(‖D‖ : ℂ) := by push_cast; ring
          rw [hneg1]
          simp only [neg_smul, smul_add, smul_neg, neg_add,
            sub_eq_add_neg, neg_neg, smul_comm (‖D‖ : ℂ) Complex.I]
          abel
        have hbr_norm : ‖opBracketC HA Zbar.1 - (‖D‖ : ℂ) • Zbar.1‖ =
            ‖(D Z - (((-1 : ℝ) * ‖D‖ : ℝ) : ℂ) • Z).1‖ := by
          rw [hbr1, norm_neg, hbr2, hconj_norm]
        rw [hbr_norm]; simpa [sub_apply, smul_apply] using hZε
  -- Step 3: Filter with `f_pos = shiftedTrap ‖D‖ (η/2) η` (`η = (‖D‖ - ‖HA‖)/2 > 0`) to get `B ∈ k`
  -- with `Z_0 = bochnerAdConvC HA f_pos (opC B)` satisfying `‖Z_0‖ = 1` and `Z_0^2 = 0`.
  set η : ℝ := (‖D‖ - ‖HA‖) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  set f_pos : ℝ → ℂ := shiftedTrap ‖D‖ (η / 2) η
  have hf_cont : Continuous f_pos := continuous_shiftedTrap ‖D‖ (by positivity) (by linarith)
  have hf_int : Integrable f_pos volume := integrable_shiftedTrap ‖D‖ (by positivity) (by linarith)
  have hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖f_pos t‖ ≤ M :=
    bounded_shiftedTrap ‖D‖ (by positivity) (by linarith)
  have hf_one : fourierComplex f_pos ‖D‖ = 1 :=
    fourierComplex_shiftedTrap_eq_one ‖D‖ (by positivity) (by linarith) (by simp; positivity)
  have hex_B : ∃ B ∈ k, bochnerAdConvC HA f_pos (Hc.opC B) ≠ 0 := by
    -- Pick approximate eigenvector `Z ∈ kC` with `‖Z‖ = 1` and `‖bochnerAdConvC HA f_pos Z - Z‖ < 1/2`.
    obtain ⟨Z, hZ1, hZclose⟩ : ∃ Z : kC, ‖Z‖ = 1 ∧ ‖bochnerAdConvC HA f_pos Z.1 - Z.1‖ < 1 / 2 := by
      obtain ⟨ε, hε, hclose⟩ := norm_bochnerAdConvC_sub_fourier_smul_le hHA_sa hf_int ‖D‖ (1 / 4) (by norm_num)
      obtain ⟨Z, hZ1, hZε⟩ := happrox_pos ε hε
      refine ⟨Z, hZ1, ?_⟩
      have hc := hclose Z.1 hZε
      rw [hf_one, one_smul] at hc
      have hZ1' : ‖Z.1‖ = 1 := hZ1
      rw [hZ1'] at hc
      linarith
    have hne : bochnerAdConvC HA f_pos Z.1 ≠ 0 := by
      intro h0
      rw [h0, zero_sub, norm_neg] at hZclose
      have hZ1' : ‖Z.1‖ = 1 := hZ1
      linarith
    obtain ⟨B₁, hB₁, B₂, hB₂, hZeq⟩ := Z.2
    rw [hZeq, bochnerAdConvC_add_B hHA_sa hf_int, bochnerAdConvC_smul_B] at hne
    by_cases h1 : bochnerAdConvC HA f_pos (Hc.opC B₁) = 0
    · refine ⟨B₂, hB₂, fun h2 => hne ?_⟩
      rw [h1, h2, smul_zero, add_zero]
    · exact ⟨B₁, hB₁, h1⟩
  obtain ⟨B_raw, hB_raw, hZraw_ne⟩ := hex_B
  set Z_raw : Hc H →L[ℂ] Hc H := bochnerAdConvC HA f_pos (Hc.opC B_raw)
  have hZraw_pos : 0 < ‖Z_raw‖ := norm_pos_iff.2 hZraw_ne
  set B₀ : H →L[ℝ] H := ‖Z_raw‖⁻¹ • B_raw
  have hB₀ : B₀ ∈ k := k.smul_mem _ hB_raw
  set Z₀ : Hc H →L[ℂ] Hc H := bochnerAdConvC HA f_pos (Hc.opC B₀)
  have hZ₀_eq : Z₀ = ((‖Z_raw‖⁻¹ : ℝ) : ℂ) • Z_raw := by
    dsimp [Z₀, B₀, Z_raw]; rw [Hc.opC_smul, bochnerAdConvC_smul_B, Complex.coe_smul]
  have hZ₀_norm : ‖Z₀‖ = 1 := by
    rw [hZ₀_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hZraw_pos,
      inv_mul_cancel₀ hZraw_pos.ne']
  have hZ₀_ne : Z₀ ≠ 0 := by intro h; rw [h, norm_zero] at hZ₀_norm; norm_num at hZ₀_norm
  -- Step 4: Arveson spectral subspace additivity (C11b) forces `Z₀ * Z₀ = 0`.
  have hZ₀_spec : arvesonSpec HA Z₀ ⊆ Set.Icc (‖D‖ - η) (‖D‖ + η) := by
    refine arvesonSpec_bochnerAdConvC_subset hHA_sa hf_cont hf_int hf_bdd isClosed_Icc
      (fun ω hnot => ?_) (Hc.opC B₀)
    have hge : η ≤ |ω - ‖D‖| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact fourierComplex_shiftedTrap_eq_zero ‖D‖ (by positivity) (by linarith) hge
  set δ_cut : ℝ := (‖HA‖ + (‖D‖ - η)) / 2
  have hδ_lo : ‖HA‖ < δ_cut := by dsimp [δ_cut, η]; linarith
  have hδ_hi : δ_cut < ‖D‖ - η := by dsimp [δ_cut, η]; linarith
  obtain ⟨P_lo, hPlo_idem, hPlo_sa, hPlo_comm, hPlo_le, hPlo_ge⟩ :=
    hSpecProj ℂ (Hc H) HA hHA_sa (‖HA‖ - δ_cut)
  obtain ⟨P_hi_c, hPhic_idem, hPhic_sa, hPhic_comm, hPhic_le, hPhic_ge⟩ :=
    hSpecProj ℂ (Hc H) HA hHA_sa (δ_cut - ‖HA‖)
  have hHA_re_bnd : ∀ v : Hc H, (-‖HA‖) * ‖v‖ ^ 2 ≤ RCLike.re ⟪HA v, v⟫_ℂ ∧
      RCLike.re ⟪HA v, v⟫_ℂ ≤ ‖HA‖ * ‖v‖ ^ 2 := fun v => by
    have h1 : |RCLike.re ⟪HA v, v⟫_ℂ| ≤ ‖HA‖ * ‖v‖ ^ 2 := by
      calc |RCLike.re ⟪HA v, v⟫_ℂ| ≤ ‖⟪HA v, v⟫_ℂ‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖HA v‖ * ‖v‖ := norm_inner_le_norm _ _
        _ ≤ (‖HA‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (HA.le_opNorm v) (norm_nonneg v)
        _ = ‖HA‖ * ‖v‖ ^ 2 := by ring
    exact ⟨by linarith [(abs_le.1 h1).1], (abs_le.1 h1).2⟩
  have h1Plo_idem : (1 - P_lo) * (1 - P_lo) = 1 - P_lo := by
    calc (1 - P_lo) * (1 - P_lo) = 1 - P_lo - P_lo + P_lo * P_lo := by noncomm_ring
      _ = 1 - P_lo := by rw [hPlo_idem]; abel
  have h1Plo_sa : (1 - P_lo)† = 1 - P_lo := by rw [map_sub, adjoint_one_eq, hPlo_sa]
  have h1Plo_comm : (1 - P_lo) * HA = HA * (1 - P_lo) := by
    have hc := hPlo_comm HA rfl
    rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  have hZ₀_Plo : Z₀ * (1 - P_lo) = 0 := by
    have h := hArv (Hc H) HA Z₀ (1 - P_lo) 1 (‖HA‖ - δ_cut) ‖HA‖ (-‖HA‖) ‖HA‖ (‖D‖ - η) (‖D‖ + η)
      hHA_sa h1Plo_idem h1Plo_sa h1Plo_comm (one_mul 1) (adjoint_one_eq (𝕜 := ℂ) (H := Hc H))
      (by rw [one_mul, mul_one])
      (fun v => ⟨hPlo_ge v, (hHA_re_bnd ((1 - P_lo) v)).2⟩)
      (fun v => by simpa [one_apply_eq_self] using hHA_re_bnd v)
      hZ₀_spec (Or.inr (by linarith))
    simpa [one_mul] using h
  have hPhic_Z₀ : P_hi_c * Z₀ = 0 := by
    have h := hArv (Hc H) HA Z₀ 1 P_hi_c (-‖HA‖) ‖HA‖ (-‖HA‖) (δ_cut - ‖HA‖) (‖D‖ - η) (‖D‖ + η)
      hHA_sa (one_mul 1) (adjoint_one_eq (𝕜 := ℂ) (H := Hc H)) (by rw [one_mul, mul_one])
      hPhic_idem hPhic_sa (hPhic_comm HA rfl).symm
      (fun v => by simpa [one_apply_eq_self] using hHA_re_bnd v)
      (fun v => ⟨(hHA_re_bnd (P_hi_c v)).1, hPhic_le v⟩)
      hZ₀_spec (Or.inr (by linarith))
    simpa [mul_one] using h
  have hPlo_comm_Phic : P_lo * P_hi_c = P_hi_c * P_lo := (hPlo_comm P_hi_c (hPhic_comm HA rfl).symm).symm
  have hPlo_le_Phic : P_lo = P_hi_c * P_lo :=
    (spectralProj_mul_eq_of_lt (by linarith : ‖HA‖ - δ_cut < δ_cut - ‖HA‖)
      ⟨hPlo_idem, hPlo_sa⟩ ⟨hPhic_idem, hPhic_sa⟩ hPlo_comm_Phic hPlo_le hPhic_ge).symm
  have hZ₀_sq : Z₀ * Z₀ = 0 := by
    have h1 : Z₀ * P_lo = Z₀ := by
      have := hZ₀_Plo; rw [mul_sub, mul_one, sub_eq_zero] at this; exact this.symm
    calc Z₀ * Z₀ = (Z₀ * P_lo) * Z₀ := by rw [h1]
      _ = (Z₀ * (P_hi_c * P_lo)) * Z₀ := by rw [← hPlo_le_Phic]
      _ = Z₀ * P_lo * (P_hi_c * Z₀) := by rw [← hPlo_comm_Phic, ← mul_assoc, mul_assoc (Z₀ * P_lo)]
      _ = 0 := by rw [hPhic_Z₀, mul_zero]
  -- Step 5: Real components `X₀, Y₀ ∈ k` with `opC X₀ = Z₀ - Z₀†`, `opC Y₀ = i (Z₀ + Z₀†)`.
  have hf_cos_int : Integrable (fun t : ℝ => 2 * Real.cos (‖D‖ * t) * trapezoidKernel (η / 2) η t) volume := by
    have htrap := integrable_trapezoidKernel (a := η / 2) (b := η) (by positivity) (by linarith)
    refine (htrap.norm.const_mul 2).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (continuous_trapezoidKernel (by positivity) (by linarith))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, Real.norm_eq_abs]
      have hcos : |Real.cos (‖D‖ * t)| ≤ 1 := Real.abs_cos_le_one _
      nlinarith [abs_nonneg (trapezoidKernel (η / 2) η t)]
  have hf_sin_int : Integrable (fun t : ℝ => 2 * Real.sin (‖D‖ * t) * trapezoidKernel (η / 2) η t) volume := by
    have htrap := integrable_trapezoidKernel (a := η / 2) (b := η) (by positivity) (by linarith)
    refine (htrap.norm.const_mul 2).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
        (continuous_trapezoidKernel (by positivity) (by linarith))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, Real.norm_eq_abs]
      have hsin : |Real.sin (‖D‖ * t)| ≤ 1 := Real.abs_sin_le_one _
      nlinarith [abs_nonneg (trapezoidKernel (η / 2) η t)]
  set X₀ : H →L[ℝ] H := bochnerAdConvReal A
    (fun t => 2 * Real.cos (‖D‖ * t) * trapezoidKernel (η / 2) η t) B₀
  set Y₀ : H →L[ℝ] H := bochnerAdConvReal A
    (fun t => 2 * Real.sin (‖D‖ * t) * trapezoidKernel (η / 2) η t) B₀
  have hX₀_k : X₀ ∈ k := bochnerAdConvReal_mem hk_closed hk_skew hk_lie hA hf_cos_int hB₀
  have hY₀_k : Y₀ ∈ k := bochnerAdConvReal_mem hk_closed hk_skew hk_lie hA hf_sin_int hB₀
  have hZ₀_adj : Z₀† = -bochnerAdConvC HA (fun t => (starRingEnd ℂ) (f_pos t)) (Hc.opC B₀) := by
    dsimp [Z₀]
    rw [bochnerAdConvC_adjoint hHA_sa hf_int, Hc.opC_adjoint, hk_skew B₀ hB₀,
      show Hc.opC (-B₀) = -Hc.opC B₀ by
        rw [show -B₀ = (-1 : ℝ) • B₀ by simp, Hc.opC_smul]; simp,
      show -Hc.opC B₀ = (-1 : ℂ) • Hc.opC B₀ by simp, bochnerAdConvC_smul_B, neg_one_smul]
    simp only [Complex.star_def]
  have hf_star_int : Integrable (fun t : ℝ => (starRingEnd ℂ) (f_pos t)) volume :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf_int
  have hX₀_opC : Hc.opC X₀ = Z₀ - Z₀† := by
    rw [opC_bochnerAdConvReal (hk_skew A hA) hf_cos_int B₀, hZ₀_adj, sub_neg_eq_add]
    change bochnerAdConvC HA (fun t => ((2 * Real.cos (‖D‖ * t) * trapezoidKernel (η / 2) η t : ℝ) : ℂ)) (Hc.opC B₀) = _
    dsimp [Z₀]
    rw [← bochnerAdConvC_add_f hHA_sa hf_int hf_star_int]
    congr 1; funext t
    dsimp [f_pos, shiftedTrap]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-Complex.I * (‖D‖ : ℂ) * (t : ℂ)) =
        Complex.I * (‖D‖ : ℂ) * (t : ℂ) := by
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj, ← add_mul]
    have hcos : Complex.exp (-Complex.I * (‖D‖ : ℂ) * (t : ℂ)) +
        Complex.exp (Complex.I * (‖D‖ : ℂ) * (t : ℂ)) = 2 * (Real.cos (‖D‖ * t) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have h1 : -Complex.I * (‖D‖ : ℂ) * (t : ℂ) = -(((‖D‖ * t : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      have h2 : Complex.I * (‖D‖ : ℂ) * (t : ℂ) = ((‖D‖ * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2]; ring
    rw [hcos]; push_cast; ring
  have hY₀_opC : Hc.opC Y₀ = Complex.I • (Z₀ + Z₀†) := by
    rw [opC_bochnerAdConvReal (hk_skew A hA) hf_sin_int B₀, hZ₀_adj, ← sub_eq_add_neg]
    change bochnerAdConvC HA (fun t => ((2 * Real.sin (‖D‖ * t) * trapezoidKernel (η / 2) η t : ℝ) : ℂ)) (Hc.opC B₀) = _
    dsimp [Z₀]
    have hf_neg_int : Integrable (fun t : ℝ => -(starRingEnd ℂ) (f_pos t)) volume := hf_star_int.neg
    rw [sub_eq_add_neg, show -bochnerAdConvC HA (fun t => (starRingEnd ℂ) (f_pos t)) (Hc.opC B₀) =
        bochnerAdConvC HA (fun t => -(starRingEnd ℂ) (f_pos t)) (Hc.opC B₀) by
          simpa using (bochnerAdConvC_smul_f HA (-1 : ℂ) (fun t => (starRingEnd ℂ) (f_pos t)) (Hc.opC B₀)).symm,
      ← bochnerAdConvC_add_f hHA_sa hf_int hf_neg_int, ← bochnerAdConvC_smul_f]
    congr 1; funext t
    dsimp [f_pos, shiftedTrap]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-Complex.I * (‖D‖ : ℂ) * (t : ℂ)) =
        Complex.I * (‖D‖ : ℂ) * (t : ℂ) := by
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj, ← neg_mul, ← add_mul, ← mul_assoc]
    have hsin : Complex.I * (Complex.exp (-Complex.I * (‖D‖ : ℂ) * (t : ℂ)) +
        -Complex.exp (Complex.I * (‖D‖ : ℂ) * (t : ℂ))) = 2 * (Real.sin (‖D‖ * t) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : -Complex.I * (‖D‖ : ℂ) * (t : ℂ) = -(((‖D‖ * t : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      have h2 : Complex.I * (‖D‖ : ℂ) * (t : ℂ) = ((‖D‖ * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2]
      field_simp [Complex.I_ne_zero]
      ring
    rw [hsin]; push_cast; ring
  have hopC_br : ∀ S T : H →L[ℝ] H, Hc.opC (opBracket S T) = opBracketC (Hc.opC S) (Hc.opC T) := fun S T => by
    apply ContinuousLinearMap.ext; intro z; apply Hc.ext <;> simp [opBracket, opBracketC, Hc.opC]
  -- Step 6: Run real Lie Newton–Schulz with `α = 1/2`, take SOT* limit inside WOT-closed `k`.
  obtain ⟨V, hV_lim, hV_adj, hV_sq, hV_cub, hV_ge⟩ :=
    lieNewtonSchulz_sot_limit_complex hSpecProj (α := 1 / 2) (by norm_num) hZ₀_sq (by rw [hZ₀_norm]; norm_num)
  have hiter_k : ∀ n, ∃ Xn Yn : H →L[ℝ] H, Xn ∈ k ∧ Yn ∈ k ∧
      Hc.opC Xn = lieNSIter (1 / 2 : ℝ) Z₀ n - (lieNSIter (1 / 2 : ℝ) Z₀ n)† ∧
      Hc.opC Yn = Complex.I • (lieNSIter (1 / 2 : ℝ) Z₀ n + (lieNSIter (1 / 2 : ℝ) Z₀ n)†) := by
    intro n
    induction n with
    | zero => exact ⟨X₀, Y₀, hX₀_k, hY₀_k, hX₀_opC, hY₀_opC⟩
    | succ m ih =>
      obtain ⟨Xm, Ym, hXm, hYm, hXmC, hYmC⟩ := ih
      set Zm := lieNSIter (1 / 2 : ℝ) Z₀ m
      set Xm1 : H →L[ℝ] H := (3 / 2 : ℝ) • Xm + (1 / 8 : ℝ) • opBracket (opBracket Xm Ym) Ym
      set Ym1 : H →L[ℝ] H := (3 / 2 : ℝ) • Ym + (1 / 8 : ℝ) • opBracket (opBracket Ym Xm) Xm
      have hXm1_k : Xm1 ∈ k := k.add_mem (k.smul_mem _ hXm)
        (k.smul_mem _ (hk_lie _ (hk_lie _ hXm _ hYm) _ hYm))
      have hYm1_k : Ym1 ∈ k := k.add_mem (k.smul_mem _ hYm)
        (k.smul_mem _ (hk_lie _ (hk_lie _ hYm _ hXm) _ hXm))
      -- Algebraic identity matching `lieNSIter (1/2) Z₀ (m + 1)`.
      have hZm1 : lieNSIter (1 / 2 : ℝ) Z₀ (m + 1) =
          (3 / 2 : ℂ) • Zm - (1 / 4 : ℂ) • opBracketC (opBracketC Zm (Zm†)) Zm := by
        change (3 / 2 : ℂ) • Zm - (((1 / 2 : ℝ) / 2 : ℝ) : ℂ) • opBracketC (opBracketC Zm (Zm†)) Zm = _
        norm_num
      have hbrXY : Hc.opC (opBracket Xm Ym) = (2 * Complex.I) • opBracketC Zm (Zm†) := by
        rw [hopC_br, hXmC, hYmC]
        simp only [opBracketC, mul_smul_comm, smul_mul_assoc, ← smul_sub,
          show (2 * Complex.I : ℂ) = Complex.I * 2 by ring, mul_smul, two_smul]
        congr 1; noncomm_ring
      have hadj_br : (opBracketC (opBracketC Zm (Zm†)) Zm)† = -opBracketC (opBracketC Zm (Zm†)) (Zm†) := by
        simp only [opBracketC, map_sub, adjoint_mul_eq, ContinuousLinearMap.adjoint_adjoint]; abel
      have hbrXYY : Hc.opC (opBracket (opBracket Xm Ym) Ym) =
          (-2 : ℂ) • (opBracketC (opBracketC Zm (Zm†)) Zm - (opBracketC (opBracketC Zm (Zm†)) Zm)†) := by
        rw [hopC_br, hbrXY, hYmC, hadj_br, sub_neg_eq_add]
        simp only [opBracketC, smul_mul_assoc, mul_smul_comm, smul_smul]
        have hI1 : (2 * Complex.I : ℂ) * Complex.I = -2 := by rw [mul_assoc, Complex.I_mul_I]; ring
        have hI2 : Complex.I * (2 * Complex.I : ℂ) = -2 := by rw [mul_left_comm, Complex.I_mul_I]; ring
        rw [hI1, hI2, ← smul_sub]
        congr 1; noncomm_ring
      have hbrYXX : Hc.opC (opBracket (opBracket Ym Xm) Xm) =
          (-2 : ℂ) • (Complex.I • (opBracketC (opBracketC Zm (Zm†)) Zm + (opBracketC (opBracketC Zm (Zm†)) Zm)†)) := by
        have hYX : Hc.opC (opBracket Ym Xm) = (-2 * Complex.I) • opBracketC Zm (Zm†) := by
          have hanti : opBracket Ym Xm = -opBracket Xm Ym := by simp [opBracket]
          rw [hanti, show -opBracket Xm Ym = (-1 : ℝ) • opBracket Xm Ym by simp, Hc.opC_smul,
            hbrXY, smul_smul]; congr 1; push_cast; ring
        rw [hopC_br, hYX, hXmC, hadj_br, ← sub_eq_add_neg]
        simp only [opBracketC, smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_sub]
        congr 1; noncomm_ring
      refine ⟨Xm1, Ym1, hXm1_k, hYm1_k, ?_, ?_⟩
      · dsimp [Xm1]
        rw [Hc.opC_add, Hc.opC_smul, Hc.opC_smul, hXmC, hbrXYY, hZm1, map_sub,
          map_smulₛₗ, map_smulₛₗ, starRingEnd_apply, starRingEnd_apply]
        have hc1 : star (3 / 2 : ℂ) = (3 / 2 : ℂ) := by
          rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.star_def, Complex.conj_ofReal]
        have hc2 : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by
          rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.star_def, Complex.conj_ofReal]
        rw [hc1, hc2]; push_cast
        simp only [smul_sub, smul_smul]; module
      · dsimp [Ym1]
        rw [Hc.opC_add, Hc.opC_smul, Hc.opC_smul, hYmC, hbrYXX, hZm1, map_sub,
          map_smulₛₗ, map_smulₛₗ, starRingEnd_apply, starRingEnd_apply]
        have hc1 : star (3 / 2 : ℂ) = (3 / 2 : ℂ) := by
          rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.star_def, Complex.conj_ofReal]
        have hc2 : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by
          rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.star_def, Complex.conj_ofReal]
        rw [hc1, hc2]; push_cast
        simp only [smul_add, smul_sub, smul_smul]; module
  choose Xn Yn hXn_k hYn_k hXnC hYnC using hiter_k
  -- Extract real operators `X_inf`, `Y_inf ∈ k` from SOT limits of `Xn`, `Yn`.
  have hX_sot : ∀ u : H, Tendsto (fun n => Xn n u) atTop (𝓝 (((V - V†) ⟨u, 0⟩).re)) := fun u => by
    have h1 := (hV_lim ⟨u, 0⟩).sub (hV_adj ⟨u, 0⟩)
    have hcont : Continuous (fun z : Hc H => z.re) := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      rw [Metric.continuousAt_iff]
      intro ε hε; refine ⟨ε, hε, fun w hw => ?_⟩
      rw [dist_eq_norm] at hw ⊢
      have hsq := Hc.norm_sq_eq (w - z)
      have hle : ‖w.re - z.re‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
        change ‖(w - z).re‖ ^ 2 ≤ _; nlinarith [sq_nonneg ‖(w - z).im‖]
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hle).trans_lt hw
    have h2 := (hcont.tendsto _).comp h1
    refine h2.congr fun n => ?_
    change ((lieNSIter (1 / 2 : ℝ) Z₀ n - (lieNSIter (1 / 2 : ℝ) Z₀ n)†) ⟨u, 0⟩).re = Xn n u
    rw [← hXnC n]; rfl
  have hY_sot : ∀ u : H, Tendsto (fun n => Yn n u) atTop (𝓝 (((Complex.I • (V + V†)) ⟨u, 0⟩).re)) := fun u => by
    have h1 := ((hV_lim ⟨u, 0⟩).add (hV_adj ⟨u, 0⟩)).const_smul Complex.I
    have hcont : Continuous (fun z : Hc H => z.re) := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      rw [Metric.continuousAt_iff]
      intro ε hε; refine ⟨ε, hε, fun w hw => ?_⟩
      rw [dist_eq_norm] at hw ⊢
      have hsq := Hc.norm_sq_eq (w - z)
      have hle : ‖w.re - z.re‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
        change ‖(w - z).re‖ ^ 2 ≤ _; nlinarith [sq_nonneg ‖(w - z).im‖]
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hle).trans_lt hw
    have h2 := (hcont.tendsto _).comp h1
    refine h2.congr fun n => ?_
    change ((Complex.I • (lieNSIter (1 / 2 : ℝ) Z₀ n + (lieNSIter (1 / 2 : ℝ) Z₀ n)†)) ⟨u, 0⟩).re = Yn n u
    rw [← hYnC n]; rfl
  set X_inf : H →L[ℝ] H := reOp (V - V†)
  set Y_inf : H →L[ℝ] H := reOp (Complex.I • (V + V†))
  have hX_inf_k : X_inf ∈ k := hk_wot Xn X_inf hXn_k fun u v => (hX_sot u).inner tendsto_const_nhds
  have hY_inf_k : Y_inf ∈ k := hk_wot Yn Y_inf hYn_k fun u v => (hY_sot u).inner tendsto_const_nhds
  have hX_inf_opC : Hc.opC X_inf = V - V† := by
    apply ContinuousLinearMap.ext; intro z
    have h1 : Tendsto (fun n => Hc.opC (Xn n) z) atTop (𝓝 ((V - V†) z)) := by
      have h := (hV_lim z).sub (hV_adj z)
      refine h.congr fun n => ?_
      change (lieNSIter (1 / 2 : ℝ) Z₀ n - (lieNSIter (1 / 2 : ℝ) Z₀ n)†) z = Hc.opC (Xn n) z
      rw [← hXnC n]
    have h2 : Tendsto (fun n => Hc.opC (Xn n) z) atTop (𝓝 (Hc.opC X_inf z)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hre := Metric.tendsto_nhds.1 (hX_sot z.re) (ε / 2) (by positivity)
      have him := Metric.tendsto_nhds.1 (hX_sot z.im) (ε / 2) (by positivity)
      filter_upwards [hre, him] with n hn1 hn2
      rw [dist_eq_norm] at hn1 hn2 ⊢
      change ‖Xn n z.re - X_inf z.re‖ < ε / 2 at hn1
      change ‖Xn n z.im - X_inf z.im‖ < ε / 2 at hn2
      have hsq := Hc.norm_sq_eq (Hc.opC (Xn n) z - Hc.opC X_inf z)
      have hle : ‖Hc.opC (Xn n) z - Hc.opC X_inf z‖ ^ 2 ≤ (‖Xn n z.re - X_inf z.re‖ + ‖Xn n z.im - X_inf z.im‖) ^ 2 := by
        change ‖Hc.opC (Xn n) z - Hc.opC X_inf z‖ ^ 2 = ‖Xn n z.re - X_inf z.re‖ ^ 2 + ‖Xn n z.im - X_inf z.im‖ ^ 2 at hsq
        nlinarith [norm_nonneg (Xn n z.re - X_inf z.re), norm_nonneg (Xn n z.im - X_inf z.im)]
      have hlt : ‖Hc.opC (Xn n) z - Hc.opC X_inf z‖ ≤ ‖Xn n z.re - X_inf z.re‖ + ‖Xn n z.im - X_inf z.im‖ :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hle
      linarith
    exact tendsto_nhds_unique h2 h1
  have hY_inf_opC : Hc.opC Y_inf = Complex.I • (V + V†) := by
    apply ContinuousLinearMap.ext; intro z
    have h1 : Tendsto (fun n => Hc.opC (Yn n) z) atTop (𝓝 ((Complex.I • (V + V†)) z)) := by
      have h := ((hV_lim z).add (hV_adj z)).const_smul Complex.I
      refine h.congr fun n => ?_
      change (Complex.I • (lieNSIter (1 / 2 : ℝ) Z₀ n + (lieNSIter (1 / 2 : ℝ) Z₀ n)†)) z = Hc.opC (Yn n) z
      rw [← hYnC n]
    have h2 : Tendsto (fun n => Hc.opC (Yn n) z) atTop (𝓝 (Hc.opC Y_inf z)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hre := Metric.tendsto_nhds.1 (hY_sot z.re) (ε / 2) (by positivity)
      have him := Metric.tendsto_nhds.1 (hY_sot z.im) (ε / 2) (by positivity)
      filter_upwards [hre, him] with n hn1 hn2
      rw [dist_eq_norm] at hn1 hn2 ⊢
      change ‖Yn n z.re - Y_inf z.re‖ < ε / 2 at hn1
      change ‖Yn n z.im - Y_inf z.im‖ < ε / 2 at hn2
      have hsq := Hc.norm_sq_eq (Hc.opC (Yn n) z - Hc.opC Y_inf z)
      have hle : ‖Hc.opC (Yn n) z - Hc.opC Y_inf z‖ ^ 2 ≤ (‖Yn n z.re - Y_inf z.re‖ + ‖Yn n z.im - Y_inf z.im‖) ^ 2 := by
        change ‖Hc.opC (Yn n) z - Hc.opC Y_inf z‖ ^ 2 = ‖Yn n z.re - Y_inf z.re‖ ^ 2 + ‖Yn n z.im - Y_inf z.im‖ ^ 2 at hsq
        nlinarith [norm_nonneg (Yn n z.re - Y_inf z.re), norm_nonneg (Yn n z.im - Y_inf z.im)]
      have hlt : ‖Hc.opC (Yn n) z - Hc.opC Y_inf z‖ ≤ ‖Yn n z.re - Y_inf z.re‖ + ‖Yn n z.im - Y_inf z.im‖ :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hle
      linarith
    exact tendsto_nhds_unique h2 h1
  set H_inf : H →L[ℝ] H := (1 / 2 : ℝ) • opBracket X_inf Y_inf
  have hH_inf_k : H_inf ∈ k := k.smul_mem _ (hk_lie _ hX_inf_k _ hY_inf_k)
  have hV_cub1 : V * V† * V = V := by
    have h := hV_cub; norm_num at h; exact h
  have hVa_sq : V† * V† = 0 := by
    have h := congrArg ContinuousLinearMap.adjoint hV_sq
    simpa [adjoint_mul_eq] using h
  have hVa_cub1 : V† * V * V† = V† := by
    have h := congrArg ContinuousLinearMap.adjoint hV_cub1
    simpa [adjoint_mul_eq, mul_assoc] using h
  have hH_inf_opC : Hc.opC H_inf = Complex.I • (V * V† - V† * V) := by
    dsimp [H_inf]
    rw [Hc.opC_smul, hopC_br, hX_inf_opC, hY_inf_opC]
    simp only [opBracketC, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, sub_mul, mul_sub]
    conv_lhs => rw [← smul_sub, ← smul_sub, smul_smul]
    have hbody : (V * V - V† * V + (V * V† - V† * V†)) - (V * V + V† * V - (V * V† + V† * V†)) =
        (2 : ℂ) • (V * V† - V† * V) := by
      rw [two_smul]; abel
    rw [hbody, smul_smul]
    congr 1; push_cast; ring
  have hopC_inj : ∀ S T : H →L[ℝ] H, Hc.opC S = Hc.opC T → S = T := fun S T h => by
    ext u
    have h1 := congrArg (fun L : Hc H →L[ℂ] Hc H => (L ⟨u, 0⟩).re) h
    exact h1
  have hV_ne : V ≠ 0 := by
    intro h0
    apply hZ₀_ne; apply ContinuousLinearMap.ext; intro z
    have hle := hV_ge z
    rw [h0, zero_apply, norm_zero] at hle
    exact norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))
  have hH_inf_ne : H_inf ≠ 0 := by
    intro h0
    have hC0 : V * V† - V† * V = 0 := by
      have h1 := hH_inf_opC
      rw [h0, show Hc.opC (0 : H →L[ℝ] H) = 0 by ext z <;> rfl] at h1
      exact (smul_eq_zero.1 h1.symm).resolve_left Complex.I_ne_zero
    have hVV : V * V† = V† * V := sub_eq_zero.1 hC0
    have hV0 : V = 0 := by
      calc V = V * V† * V := hV_cub1.symm
        _ = V† * V * V := by rw [hVV]
        _ = V† * (V * V) := by rw [mul_assoc]
        _ = 0 := by rw [hV_sq, mul_zero]
    exact hV_ne hV0
  refine ⟨X_inf, Y_inf, H_inf, hX_inf_k, hY_inf_k, hH_inf_k, hH_inf_ne, ?_, ?_, ?_, ?_⟩
  · dsimp [H_inf]; rw [smul_smul]; norm_num
  · apply hopC_inj
    rw [hopC_br, hH_inf_opC, hX_inf_opC, Hc.opC_smul, hY_inf_opC]
    simp only [opBracketC, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_smul]
    have h1 : V * V† * V = V := hV_cub1
    have h2 : V† * V * V = 0 := by rw [mul_assoc, hV_sq, mul_zero]
    have h3 : V * V† * V† = 0 := by rw [mul_assoc, hVa_sq, mul_zero]
    have h4 : V† * V * V† = V† := hVa_cub1
    have h5 : V * (V * V†) = 0 := by rw [← mul_assoc, hV_sq, zero_mul]
    have h6 : V * (V† * V) = V := by rw [← mul_assoc]; exact hV_cub1
    have h7 : V† * (V * V†) = V† := by rw [← mul_assoc]; exact hVa_cub1
    have h8 : V† * (V† * V) = 0 := by rw [← mul_assoc, hVa_sq, zero_mul]
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    simp only [sub_zero, zero_sub, smul_add, smul_sub, smul_neg]
    have h2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by push_cast; rfl
    rw [h2]
    module
  · apply hopC_inj
    rw [hopC_br, hH_inf_opC, hY_inf_opC, Hc.opC_smul, hX_inf_opC]
    simp only [opBracketC, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, sub_mul, mul_sub]
    have h1 : V * V† * V = V := hV_cub1
    have h2 : V† * V * V = 0 := by rw [mul_assoc, hV_sq, mul_zero]
    have h3 : V * V† * V† = 0 := by rw [mul_assoc, hVa_sq, mul_zero]
    have h4 : V† * V * V† = V† := hVa_cub1
    have h5 : V * (V * V†) = 0 := by rw [← mul_assoc, hV_sq, zero_mul]
    have h6 : V * (V† * V) = V := by rw [← mul_assoc]; exact hV_cub1
    have h7 : V† * (V * V†) = V† := by rw [← mul_assoc]; exact hVa_cub1
    have h8 : V† * (V† * V) = 0 := by rw [← mul_assoc, hVa_sq, zero_mul]
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    simp only [sub_zero, zero_sub, zero_add, add_zero, smul_add, smul_sub, smul_neg,
      smul_smul, Complex.I_mul_I, neg_one_smul]
    have hneg2 : ((-2 : ℝ) : ℂ) = (-2 : ℂ) := by push_cast; rfl
    rw [hneg2]
    module
  · apply hopC_inj
    rw [Hc.opC_mul, Hc.opC_mul, show Hc.opC (-H_inf) = -Hc.opC H_inf by
      rw [show -H_inf = (-1 : ℝ) • H_inf by simp, Hc.opC_smul]; simp, hH_inf_opC]
    set Qp : Hc H →L[ℂ] Hc H := V * V†
    set Qm : Hc H →L[ℂ] Hc H := V† * V
    have hQp_id : Qp * Qp = Qp := by dsimp [Qp]; rw [← mul_assoc, hV_cub1]
    have hQm_id : Qm * Qm = Qm := by dsimp [Qm]; rw [← mul_assoc, hVa_cub1]
    have hQpQm : Qp * Qm = 0 := by
      dsimp [Qp, Qm]; calc V * V† * (V† * V) = V * (V† * V†) * V := by simp only [mul_assoc]
        _ = 0 := by rw [hVa_sq, mul_zero, zero_mul]
    have hQmQp : Qm * Qp = 0 := by
      dsimp [Qp, Qm]; calc V† * V * (V * V†) = V† * (V * V) * V† := by simp only [mul_assoc]
        _ = 0 := by rw [hV_sq, mul_zero, zero_mul]
    have hcub : (Qp - Qm) * (Qp - Qm) * (Qp - Qm) = Qp - Qm := by
      have hsq : (Qp - Qm) * (Qp - Qm) = Qp + Qm := by
        rw [mul_sub, sub_mul, sub_mul, hQp_id, hQm_id, hQpQm, hQmQp]; abel
      rw [hsq, add_mul, mul_sub, mul_sub, hQp_id, hQm_id, hQpQm, hQmQp]; abel
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hcub]
    rw [Complex.I_mul_I, mul_neg_one, neg_smul]

end RealLieAdFilterAndA61

end MicrotransitiveBanachSpacesAreHilbert.Problem15

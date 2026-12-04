/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix

/-!
# Problem 1.5 — Pure-Kernel Proof of John's Ellipsoid Contact Decomposition (`C8b`)

This module discharges **C8b** (`JohnEllipsoidContact`, John 1948; Ball 1997 Thm. 3.1) from
`Problem15.HeadlineDefs` in pure-kernel Lean 4 (`0 sorry`, `0 warnings`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

## Proof Overview (Keith Ball 1997, Thm. 3.1)
1. Handle `d = 0` trivially (`N = 0`). For `d ≥ 1`, symmetry + convexity + nonempty interior
   yield `0 ∈ interior K`, so `r • B₂^d ⊆ K` for some `r > 0`.
2. Maximize `|T.det|` over the compact nonempty set of matrices `T : Matrix (Fin d) (Fin d) ℝ`
   mapping the closed unit ball `B₂^d` into `K`. The maximizer `T₀` has `|T₀.det| ≥ r^d > 0`,
   hence is invertible. Setting `M := T₀⁻¹` and `K' := M '' K` puts `K'` in John position:
   `B₂^d ⊆ K'` and every matrix `A` with `A(B₂^d) ⊆ K'` satisfies `|A.det| ≤ 1`.
3. Let `U := frontier K' ∩ S^{d-1}` and `P := {u ⊗ u : u ∈ U} ⊆ Matrix (Fin d) (Fin d) ℝ`.
   By Carathéodory (`eq_pos_convex_span_of_mem_convexHull` + `AffineIndependent.card_le_finrank_succ`),
   `convexHull ℝ P` is compact, hence closed.
4. Show `d⁻¹ • I ∈ convexHull ℝ P`: otherwise `geometric_hahn_banach_closed_point` gives a
   continuous linear functional separating `convexHull ℝ P` from `d⁻¹ • I`; symmetrizing and
   shifting by `α • I` yields a symmetric matrix `H'` with `⟪H' u, u⟫ < 0` for all `u ∈ U` and
   `H'.trace > 0`. By first-order determinant expansion (`HasDerivAt (fun ε => (1 + ε • H').det)
   H'.trace 0`) and a finite-subcover perturbation on the compact sphere `S^{d-1}`, for small
   `ε > 0` we get `(1 + ε • H')(B₂^d) ⊆ K'` and `(1 + ε • H').det > 1`, contradiction.
5. Express `d⁻¹ • I = ∑ wᵢ (vᵢ ⊗ vᵢ)` with `wᵢ > 0`, `vᵢ ∈ U`, scale by `d / 2`, and
   symmetrize over `± vᵢ` to obtain unit contact points `uⱼ ∈ frontier (M '' K)` with positive
   weights `cⱼ > 0`, `∑ cⱼ uⱼ = 0`, and `∀ x, ∑ (cⱼ * ⟪uⱼ, x⟫) • uⱼ = x`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace Matrix.Norms.Elementwise

/-! ### Section 1: Matrix Action on `EuclideanSpace ℝ (Fin d)` and Rank-One Matrices -/

section MatrixAction

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

private noncomputable def applyMat {d : ℕ} (T : Mat d) (x : Euc d) : Euc d :=
  WithLp.toLp 2 (T.mulVec x.ofLp)

private noncomputable def rankOne {d : ℕ} (u : Euc d) : Mat d :=
  Matrix.of fun i j => u.ofLp i * u.ofLp j

private noncomputable def stdVec {d : ℕ} (j : Fin d) : Euc d :=
  WithLp.toLp 2 (fun i => if i = j then (1 : ℝ) else 0)

private lemma applyMat_ofLp {d : ℕ} (T : Mat d) (x : Euc d) (i : Fin d) :
    (applyMat T x).ofLp i = ∑ j : Fin d, T i j * x.ofLp j :=
  rfl

private lemma applyMat_one {d : ℕ} (x : Euc d) : applyMat (1 : Mat d) x = x := by
  ext i
  rw [applyMat_ofLp]
  change (1 : Mat d).mulVec x.ofLp i = x.ofLp i
  rw [Matrix.one_mulVec]

private lemma applyMat_mul {d : ℕ} (A B : Mat d) (x : Euc d) :
    applyMat (A * B) x = applyMat A (applyMat B x) := by
  ext i
  change (A * B).mulVec x.ofLp i = A.mulVec (B.mulVec x.ofLp) i
  rw [Matrix.mulVec_mulVec]

private lemma applyMat_add_vec {d : ℕ} (T : Mat d) (x y : Euc d) :
    applyMat T (x + y) = applyMat T x + applyMat T y := by
  ext i
  change T.mulVec (x.ofLp + y.ofLp) i = T.mulVec x.ofLp i + T.mulVec y.ofLp i
  rw [Matrix.mulVec_add, Pi.add_apply]

private lemma applyMat_smul_vec {d : ℕ} (T : Mat d) (r : ℝ) (x : Euc d) :
    applyMat T (r • x) = r • applyMat T x := by
  ext i
  change T.mulVec (r • x.ofLp) i = r * T.mulVec x.ofLp i
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

private lemma applyMat_add_mat {d : ℕ} (A B : Mat d) (x : Euc d) :
    applyMat (A + B) x = applyMat A x + applyMat B x := by
  ext i
  change (A + B).mulVec x.ofLp i = A.mulVec x.ofLp i + B.mulVec x.ofLp i
  rw [Matrix.add_mulVec, Pi.add_apply]

private lemma applyMat_smul_mat {d : ℕ} (r : ℝ) (A : Mat d) (x : Euc d) :
    applyMat (r • A) x = r • applyMat A x := by
  ext i
  change (r • A).mulVec x.ofLp i = r * A.mulVec x.ofLp i
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

private lemma applyMat_zero_vec {d : ℕ} (T : Mat d) : applyMat T 0 = 0 := by
  ext i
  change T.mulVec 0 i = 0
  rw [Matrix.mulVec_zero, Pi.zero_apply]

private lemma applyMat_sum_mat {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Mat d) (x : Euc d) :
    applyMat (∑ i ∈ s, f i) x = ∑ i ∈ s, applyMat (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i
    simp [applyMat_ofLp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, applyMat_add_mat, ih]

private lemma continuous_applyMat_mat {d : ℕ} (x : Euc d) :
    Continuous (fun T : Mat d => applyMat T x) := by
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  change Continuous (fun T : Fin d → Fin d → ℝ => ∑ j : Fin d, T i j * x.ofLp j)
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  have hi : Continuous (fun T : Fin d → Fin d → ℝ => T i) := continuous_apply i
  have hj : Continuous (fun r : Fin d → ℝ => r j) := continuous_apply j
  exact (hj.comp hi).mul continuous_const

private lemma continuous_applyMat_vec {d : ℕ} (T : Mat d) :
    Continuous (fun x : Euc d => applyMat T x) := by
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  change Continuous (fun x : Euc d => ∑ j : Fin d, T i j * x.ofLp j)
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  exact continuous_const.mul ((continuous_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous)

private lemma continuous_rankOne {d : ℕ} : Continuous (rankOne (d := d)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact ((continuous_apply i).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous).mul
    ((continuous_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous)

private lemma norm_stdVec {d : ℕ} (j : Fin d) : ‖stdVec j‖ = 1 := by
  have hsq : ‖stdVec j‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    change ∑ i : Fin d, ‖if i = j then (1 : ℝ) else 0‖ ^ 2 = 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  nlinarith [norm_nonneg (stdVec j)]

private lemma applyMat_stdVec_ofLp {d : ℕ} (T : Mat d) (i j : Fin d) :
    (applyMat T (stdVec j)).ofLp i = T i j := by
  rw [applyMat_ofLp]
  change ∑ k : Fin d, T i k * (if k = j then (1 : ℝ) else 0) = T i j
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma euc_inner_eq_sum {d : ℕ} (x y : Euc d) :
    ⟪x, y⟫_ℝ = ∑ i : Fin d, x.ofLp i * y.ofLp i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change y.ofLp i * x.ofLp i = x.ofLp i * y.ofLp i
  ring

private lemma applyMat_rankOne {d : ℕ} (u x : Euc d) :
    applyMat (rankOne u) x = ⟪u, x⟫_ℝ • u := by
  ext i
  rw [applyMat_ofLp, euc_inner_eq_sum]
  change ∑ j : Fin d, (u.ofLp i * u.ofLp j) * x.ofLp j =
    (∑ j : Fin d, u.ofLp j * x.ofLp j) * u.ofLp i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma inner_applyMat {d : ℕ} (H : Mat d) (u : Euc d) :
    ⟪applyMat H u, u⟫_ℝ = ∑ i : Fin d, ∑ j : Fin d, H i j * (u.ofLp i * u.ofLp j) := by
  rw [euc_inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [applyMat_ofLp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma dual_symm_rep {d : ℕ} (f : StrongDual ℝ (Mat d)) :
    ∃ H : Mat d,
      (∀ u : Euc d, f (rankOne u) = ⟪applyMat H u, u⟫_ℝ) ∧
      f (1 : Mat d) = H.trace := by
  let H₀ : Mat d := Matrix.of fun i j => f (Matrix.single i j 1)
  let H : Mat d := (1 / 2 : ℝ) • (H₀ + H₀.transpose)
  have hf_eq : ∀ A : Mat d, f A = ∑ i : Fin d, ∑ j : Fin d, H₀ i j * A i j := by
    intro A
    have hA : A = ∑ i : Fin d, ∑ j : Fin d, A i j • Matrix.single i j (1 : ℝ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'
          simp [hj']
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp [hi']
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    conv_lhs => rw [hA]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  have hsymm_eq : ∀ A : Mat d, (∀ i j : Fin d, A j i = A i j) →
      f A = ∑ i : Fin d, ∑ j : Fin d, H i j * A i j := by
    intro A hA
    have h2 : ∑ i : Fin d, ∑ j : Fin d, H₀ j i * A i j = f A := by
      rw [Finset.sum_comm, hf_eq A]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hA j i]
    have h1 : ∑ i : Fin d, ∑ j : Fin d, H₀ i j * A i j = f A := (hf_eq A).symm
    have hH : ∀ i j : Fin d, H i j * A i j =
        (1 / 2 : ℝ) * (H₀ i j * A i j) + (1 / 2 : ℝ) * (H₀ j i * A i j) := by
      intro i j
      change ((1 / 2 : ℝ) * (H₀ i j + H₀ j i)) * A i j = _
      ring
    simp_rw [hH, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, h2]
    ring
  refine ⟨H, fun u => ?_, ?_⟩
  · rw [inner_applyMat, hsymm_eq (rankOne u) (fun i j => mul_comm (u.ofLp j) (u.ofLp i))]
    rfl
  · rw [hsymm_eq (1 : Mat d) (fun i j => by simp [Matrix.one_apply, eq_comm])]
    change ∑ i : Fin d, ∑ j : Fin d, H i j * (1 : Mat d) i j = ∑ i : Fin d, H i i
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi

private noncomputable def applyMatCLM {d : ℕ} (T : Mat d) : Euc d →L[ℝ] Euc d :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := applyMat T
      map_add' := applyMat_add_vec T
      map_smul' := applyMat_smul_vec T }
    ⟨∑ i : Fin d, ∑ j : Fin d, |T i j|, fun x => by
      have hcoord : ∀ i : Fin d, |(applyMat T x).ofLp i| ≤ (∑ j : Fin d, |T i j|) * ‖x‖ := by
        intro i
        rw [applyMat_ofLp, Finset.sum_mul]
        calc |∑ j : Fin d, T i j * x.ofLp j|
            ≤ ∑ j : Fin d, |T i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin d, |T i j| * ‖x‖ := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  ((Real.norm_eq_abs _).symm ▸ PiLp.norm_apply_le x j) (abs_nonneg _)
      have hsq : ‖applyMat T x‖ ^ 2 ≤ ((∑ i : Fin d, ∑ j : Fin d, |T i j|) * ‖x‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hsum_sq : ∀ i : Fin d, ‖(applyMat T x).ofLp i‖ ^ 2 ≤
            ((∑ j : Fin d, |T i j|) * ‖x‖) ^ 2 := by
          intro i
          rw [Real.norm_eq_abs]
          have h1 := hcoord i
          have h2 : 0 ≤ (∑ j : Fin d, |T i j|) * ‖x‖ :=
            mul_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) (norm_nonneg x)
          nlinarith [abs_nonneg ((applyMat T x).ofLp i)]
        have hle1 : (∑ i : Fin d, ‖(applyMat T x).ofLp i‖ ^ 2) ≤
            ∑ i : Fin d, ((∑ j : Fin d, |T i j|) * ‖x‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => hsum_sq i
        have hle2 : (∑ i : Fin d, ((∑ j : Fin d, |T i j|) * ‖x‖) ^ 2) ≤
            (∑ i : Fin d, (∑ j : Fin d, |T i j|) * ‖x‖) ^ 2 := by
          have ha : ∀ i : Fin d, 0 ≤ (∑ j : Fin d, |T i j|) * ‖x‖ := fun i =>
            mul_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) (norm_nonneg x)
          have hsub : ∀ i : Fin d,
              ((∑ j : Fin d, |T i j|) * ‖x‖) ^ 2 ≤
                ((∑ j : Fin d, |T i j|) * ‖x‖) * (∑ k : Fin d, (∑ j : Fin d, |T k j|) * ‖x‖) := by
            intro i
            rw [sq]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun k _ => ha k) (Finset.mem_univ i)) (ha i)
          calc ∑ i : Fin d, ((∑ j : Fin d, |T i j|) * ‖x‖) ^ 2
              ≤ ∑ i : Fin d, ((∑ j : Fin d, |T i j|) * ‖x‖) *
                  (∑ k : Fin d, (∑ j : Fin d, |T k j|) * ‖x‖) :=
                    Finset.sum_le_sum fun i _ => hsub i
            _ = (∑ i : Fin d, (∑ j : Fin d, |T i j|) * ‖x‖) ^ 2 := by
                  rw [← Finset.sum_mul, sq]
        rw [← Finset.sum_mul] at hle2
        exact hle1.trans hle2
      have hrhs : 0 ≤ (∑ i : Fin d, ∑ j : Fin d, |T i j|) * ‖x‖ :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (norm_nonneg x)
      change ‖applyMat T x‖ ≤ (∑ i : Fin d, ∑ j : Fin d, |T i j|) * ‖x‖
      nlinarith [norm_nonneg (applyMat T x)]⟩

end MatrixAction

/-! ### Section 2: First-Order Determinant Expansion at the Identity -/

section DetDeriv

private lemma hasDerivAt_det_one_add_smul {d : ℕ} (H : Mat d) :
    HasDerivAt (fun ε : ℝ => ((1 : Mat d) + ε • H).det) H.trace 0 := by
  have hfun :
      (fun ε : ℝ => ((1 : Mat d) + ε • H).det) =
      fun ε : ℝ => ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, ((1 : Mat d) (σ i) i + ε * H (σ i) i) := by
    funext ε
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [hfun]
  have hsum :
      HasDerivAt
        (fun ε : ℝ => ∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, ((1 : Mat d) (σ i) i + ε * H (σ i) i))
        (∑ σ : Equiv.Perm (Fin d),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, ((1 : Mat d) (σ j) j + 0 * H (σ j) j)) *
              H (σ i) i) 0 := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have hprod :
        HasDerivAt
          (fun ε : ℝ => ∏ i : Fin d, ((1 : Mat d) (σ i) i + ε * H (σ i) i))
          (∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, ((1 : Mat d) (σ j) j + 0 * H (σ j) j)) •
            H (σ i) i) 0 := by
      refine HasDerivAt.fun_finsetProd fun i _ => ?_
      have hlin : HasDerivAt (fun ε : ℝ => (1 : Mat d) (σ i) i + ε * H (σ i) i)
          (1 * H (σ i) i) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).mul_const (H (σ i) i)).const_add ((1 : Mat d) (σ i) i)
      rwa [one_mul] at hlin
    simpa only [smul_eq_mul] using hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have heval :
      (∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin d, (∏ j ∈ Finset.univ.erase i, ((1 : Mat d) (σ j) j + 0 * H (σ j) j)) *
            H (σ i) i) = H.trace := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
    · simp [Matrix.trace, Matrix.diag, Matrix.one_apply]
    · intro σ _ hσ1
      have hzero : ∀ i : Fin d,
          (∏ j ∈ Finset.univ.erase i, (1 : Mat d) (σ j) j) = 0 := by
        intro i
        by_contra hne
        have hfix : ∀ j : Fin d, j ≠ i → σ j = j := by
          intro j hji
          by_contra hσj
          apply hne
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) ?_
          simp [hσj]
        have hfix_i : σ i = i := by
          by_contra hσi
          have h1 := hfix (σ i) hσi
          exact hσi (σ.injective h1)
        apply hσ1
        refine Equiv.ext fun j => ?_
        by_cases hji : j = i
        · subst hji; exact hfix_i
        · exact hfix j hji
      simp [hzero]
    · intro h1
      exact absurd (Finset.mem_univ (1 : Equiv.Perm (Fin d))) h1
  rw [heval] at hsum
  exact hsum

private lemma exists_pos_det_gt_one {d : ℕ} (H : Mat d) (htrace : 0 < H.trace)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧ 1 < ((1 : Mat d) + ε • H).det := by
  have htend := (hasDerivAt_det_one_add_smul H).tendsto_slope_zero_right
  have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < ε⁻¹ • (((1 : Mat d) + (0 + ε) • H).det - ((1 : Mat d) + (0 : ℝ) • H).det) :=
    htend.eventually (Ioi_mem_nhds htrace)
  have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) ε₀ :=
    Ioo_mem_nhdsGT hε₀
  obtain ⟨ε, hslope, hmem⟩ := (hev1.and hev2).exists
  simp only [zero_add, zero_smul, add_zero, Matrix.det_one, smul_eq_mul] at hslope
  have hdiff_pos : 0 < ((1 : Mat d) + ε • H).det - 1 := by
    have hmul := mul_pos hmem.1 hslope
    rwa [← mul_assoc, mul_inv_cancel₀ hmem.1.ne', one_mul] at hmul
  exact ⟨ε, hmem.1, hmem.2, by linarith⟩

end DetDeriv

/-! ### Section 3: Compactness of Convex Hull in Finite Dimensions via Carathéodory -/

section CompactConvexHull

private lemma isCompact_convexHull_of_isCompact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} (hP : IsCompact P) : IsCompact (convexHull ℝ P) := by
  classical
  by_cases hne : P.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    let D : ℕ := Module.finrank ℝ V
    let Δ : Set (Fin (D + 1) → ℝ) :=
      {w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin (D + 1), w i = 1}
    let P_pow : Set (Fin (D + 1) → V) := Set.pi Set.univ fun _ => P
    have hΔ_compact : IsCompact Δ := by
      have hbox : IsCompact (Set.pi Set.univ fun _ : Fin (D + 1) => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hΔ_closed : IsClosed Δ := by
        have h1 : IsClosed {w : Fin (D + 1) → ℝ | ∀ i, 0 ≤ w i} := by
          have : {w : Fin (D + 1) → ℝ | ∀ i, 0 ≤ w i} =
              ⋂ i : Fin (D + 1), (fun w : Fin (D + 1) → ℝ => w i) ⁻¹' Set.Ici 0 := by
            ext w; simp
          rw [this]
          exact isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)
        have h2 : IsClosed {w : Fin (D + 1) → ℝ | ∑ i : Fin (D + 1), w i = 1} :=
          isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
            continuous_const
        exact h1.inter h2
      have hΔ_sub : Δ ⊆ Set.pi Set.univ fun _ : Fin (D + 1) => Set.Icc (0 : ℝ) 1 := by
        intro w hw i _
        refine ⟨hw.1 i, ?_⟩
        calc w i ≤ ∑ j : Fin (D + 1), w j :=
              Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
          _ = 1 := hw.2
      exact hbox.of_isClosed_subset hΔ_closed hΔ_sub
    have hP_pow_compact : IsCompact P_pow := isCompact_univ_pi fun _ => hP
    let φ : (Fin (D + 1) → ℝ) × (Fin (D + 1) → V) → V :=
      fun q => ∑ i : Fin (D + 1), q.1 i • q.2 i
    have hφ_cont : Continuous φ :=
      continuous_finsetSum Finset.univ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
    have himg : convexHull ℝ P = φ '' (Δ ×ˢ P_pow) := by
      ext x
      constructor
      · intro hx
        obtain ⟨ι, _, z, w, hzP, haff, hw_pos, hw_sum, hzx⟩ :=
          eq_pos_convex_span_of_mem_convexHull hx
        have hcard : Fintype.card ι ≤ D + 1 :=
          haff.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
        let emb : ι ↪ Fin (D + 1) :=
          (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
        let w' : Fin (D + 1) → ℝ := fun j =>
          if h : ∃ i : ι, emb i = j then w h.choose else 0
        let z' : Fin (D + 1) → V := fun j =>
          if h : ∃ i : ι, emb i = j then z h.choose else p₀
        have hw'_at : ∀ i : ι, w' (emb i) = w i := by
          intro i
          dsimp only [w']
          split_ifs with hex
          · have heq : hex.choose = i := emb.injective hex.choose_spec
            rw [heq]
          · exact absurd ⟨i, rfl⟩ hex
        have hz'_at : ∀ i : ι, z' (emb i) = z i := by
          intro i
          dsimp only [z']
          split_ifs with hex
          · have heq : hex.choose = i := emb.injective hex.choose_spec
            rw [heq]
          · exact absurd ⟨i, rfl⟩ hex
        have hw'_zero : ∀ j : Fin (D + 1), j ∉ Finset.univ.image emb → w' j = 0 := by
          intro j hj
          dsimp only [w']
          split_ifs with hex
          · obtain ⟨i, hi⟩ := hex
            exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩) hj
          · rfl
        have hw'_mem : w' ∈ Δ := by
          refine ⟨fun j => ?_, ?_⟩
          · dsimp only [w']
            split_ifs with h
            · exact (hw_pos h.choose).le
            · exact le_rfl
          · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
              (fun j _ hj => hw'_zero j hj),
              Finset.sum_image (fun a _ b _ h => emb.injective h)]
            simp_rw [hw'_at]
            exact hw_sum
        have hz'_mem : z' ∈ P_pow := by
          intro j _
          dsimp only [z']
          split_ifs with h
          · exact hzP ⟨h.choose, rfl⟩
          · exact hp₀
        refine ⟨(w', z'), ⟨hw'_mem, hz'_mem⟩, ?_⟩
        dsimp only [φ]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))
          (fun j _ hj => by rw [hw'_zero j hj, zero_smul]),
          Finset.sum_image (fun a _ b _ h => emb.injective h)]
        simp_rw [hw'_at, hz'_at]
        exact hzx
      · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
        exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i => hz i (Set.mem_univ i)) rfl
    rw [himg]
    exact (hΔ_compact.prod hP_pow_compact).image hφ_cont
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, convexHull_empty]
    exact isCompact_empty

end CompactConvexHull

/-! ### Section 4: Geometric Helpers and Finite-Subcover Perturbation -/

section Geometry

private lemma zero_mem_interior_of_symm {d : ℕ} {K : Set (Euc d)}
    (hconv : Convex ℝ K) (hsymm : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty) :
    (0 : Euc d) ∈ interior K := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r, hr_pos, fun y hy => ?_⟩
  have h1 : x₀ + y ∈ K := hball (by simpa [dist_eq_norm] using hy)
  have h2 : x₀ - y ∈ K := hball (by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    simpa [sub_zero, norm_neg] using hy)
  have h3 : -(x₀ - y) ∈ K := hsymm _ h2
  have hy_eq : y = ((1 / 2 : ℝ) • (x₀ + y)) + ((1 / 2 : ℝ) • (-(x₀ - y))) := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [hy_eq]
  exact hconv h1 h3 (by norm_num) (by norm_num) (by norm_num)

private lemma neg_mem_frontier_of_symm {d : ℕ} {K : Set (Euc d)}
    (hsymm : ∀ x ∈ K, -x ∈ K) {u : Euc d} (hu : u ∈ frontier K) :
    -u ∈ frontier K := by
  have hpre : (Homeomorph.neg (Euc d)) ⁻¹' K = K := by
    ext x
    constructor
    · intro hx
      have h := hsymm (-x) hx
      simpa using h
    · intro hx
      exact hsymm x hx
  have hfr := (Homeomorph.neg (Euc d)).preimage_frontier K
  rw [hpre] at hfr
  have : -u ∈ (Homeomorph.neg (Euc d)) ⁻¹' frontier K := by
    change -(-u) ∈ frontier K
    simpa using hu
  rwa [hfr] at this

private lemma exists_eps_map_closedBall_subset {d : ℕ} {K' : Set (Euc d)}
    (hconv : Convex ℝ K')
    (hball : ∀ x : Euc d, ‖x‖ ≤ 1 → x ∈ K')
    (H' : Mat d)
    (hneg : ∀ u ∈ frontier K' ∩ Metric.sphere (0 : Euc d) 1, ⟪applyMat H' u, u⟫_ℝ < 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ x : Euc d, ‖x‖ ≤ 1 → applyMat ((1 : Mat d) + ε • H') x ∈ K' := by
  classical
  let L_H : Euc d →L[ℝ] Euc d := applyMatCLM H'
  have hLH_bound : ∀ y : Euc d, ‖applyMat H' y‖ ≤ ‖L_H‖ * ‖y‖ := fun y => L_H.le_opNorm y
  have hloc : ∀ x ∈ Metric.sphere (0 : Euc d) 1,
      ∃ U : Set (Euc d), IsOpen U ∧ x ∈ U ∧
        ∃ ε_x : ℝ, 0 < ε_x ∧
          ∀ ε : ℝ, 0 < ε → ε < ε_x →
            ∀ y ∈ U ∩ Metric.sphere (0 : Euc d) 1, applyMat ((1 : Mat d) + ε • H') y ∈ K' := by
    intro x hx
    by_cases hxint : x ∈ interior K'
    · obtain ⟨r, hr_pos, hrball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
      refine ⟨Metric.ball x (r / 2), Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
        (r / 2) / (‖L_H‖ + 1), by positivity, fun ε hε_pos hε_lt y hy => ?_⟩
      refine hrball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hy_ball : ‖y - x‖ < r / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hy.1
      have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy.2
      have hdiff : applyMat ((1 : Mat d) + ε • H') y - x = (y - x) + ε • applyMat H' y := by
        rw [applyMat_add_mat, applyMat_one, applyMat_smul_mat]
        abel
      rw [hdiff]
      have hterm2 : ‖ε • applyMat H' y‖ < r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
        have h1 : ε * ‖applyMat H' y‖ ≤ ε * ‖L_H‖ := by
          have := hLH_bound y
          rw [hy_norm, mul_one] at this
          exact mul_le_mul_of_nonneg_left this hε_pos.le
        have h2 : ε * ‖L_H‖ < ε * (‖L_H‖ + 1) := by nlinarith
        have h3 : ε * (‖L_H‖ + 1) < r / 2 := by
          have hpos : 0 < ‖L_H‖ + 1 := by positivity
          exact (lt_div_iff₀ hpos).mp hε_lt
        linarith
      calc ‖(y - x) + ε • applyMat H' y‖
          ≤ ‖y - x‖ + ‖ε • applyMat H' y‖ := norm_add_le _ _
        _ < r / 2 + r / 2 := add_lt_add hy_ball hterm2
        _ = r := add_halves r
    · have hx_fr : x ∈ frontier K' := by
        refine ⟨subset_closure (hball x ?_), hxint⟩
        have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
        exact hx1.le
      have hx_neg : ⟪applyMat H' x, x⟫_ℝ < 0 := hneg x ⟨hx_fr, hx⟩
      let δ : ℝ := -(1 / 2 : ℝ) * ⟪applyMat H' x, x⟫_ℝ
      have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
      have hcont_q : Continuous (fun y : Euc d => ⟪applyMat H' y, y⟫_ℝ) :=
        (continuous_applyMat_vec H').inner continuous_id
      refine ⟨{y : Euc d | ⟪applyMat H' y, y⟫_ℝ < -δ}, isOpen_lt hcont_q continuous_const,
        by change ⟪applyMat H' x, x⟫_ℝ < -δ; dsimp only [δ]; linarith,
        (2 * δ) / (‖L_H‖ ^ 2 + 1), by positivity, fun ε hε_pos hε_lt y hy => ?_⟩
      refine hball _ ?_
      have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy.2
      have hy_neg : ⟪applyMat H' y, y⟫_ℝ < -δ := hy.1
      have hH_le : ‖applyMat H' y‖ ≤ ‖L_H‖ := by
        have := hLH_bound y
        rwa [hy_norm, mul_one] at this
      have hsq : ‖applyMat ((1 : Mat d) + ε • H') y‖ ^ 2 ≤ 1 := by
        rw [applyMat_add_mat, applyMat_one, applyMat_smul_mat, ← real_inner_self_eq_norm_sq,
          inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (applyMat H' y) y,
          hy_norm, one_pow]
        have hHsq : ‖applyMat H' y‖ ^ 2 ≤ ‖L_H‖ ^ 2 := by
          nlinarith [norm_nonneg (applyMat H' y), norm_nonneg L_H]
        have hε_bound : ε * (‖L_H‖ ^ 2 + 1) < 2 * δ := by
          have hpos : 0 < ‖L_H‖ ^ 2 + 1 := by positivity
          exact (lt_div_iff₀ hpos).mp hε_lt
        have h1 : ε * ⟪applyMat H' y, y⟫_ℝ < ε * (-δ) := mul_lt_mul_of_pos_left hy_neg hε_pos
        have h2 : ε * ‖applyMat H' y‖ ^ 2 ≤ 2 * δ := by nlinarith
        have h3 : ε * (ε * ‖applyMat H' y‖ ^ 2) ≤ ε * (2 * δ) :=
          mul_le_mul_of_nonneg_left h2 hε_pos.le
        linarith
      nlinarith [norm_nonneg (applyMat ((1 : Mat d) + ε • H') y)]
  choose U hU_open hxU ε_of hε_pos hU_prop using fun x : Metric.sphere (0 : Euc d) 1 =>
    hloc x.1 x.2
  have hS_compact : IsCompact (Metric.sphere (0 : Euc d) 1) := isCompact_sphere 0 1
  have hcover : Metric.sphere (0 : Euc d) 1 ⊆ ⋃ x : Metric.sphere (0 : Euc d) 1, U x :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hS_compact.elim_finite_subcover U hU_open hcover
  let ε₀ : ℝ := t.fold min 1 ε_of
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    clear ht
    induction t using Finset.induction_on with
    | empty =>
      simp
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact lt_min (hε_pos a) ih
  have hε₀_le : ∀ a ∈ t, ε₀ ≤ ε_of a := by
    dsimp only [ε₀]
    clear ht hε₀_pos
    induction t using Finset.induction_on with
    | empty => intro a ha; exact absurd ha (Finset.notMem_empty a)
    | insert a s ha ih =>
      intro b hb
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih b hbs)
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos' hε_lt x hx => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    rw [applyMat_zero_vec]
    exact hball 0 (by simp)
  · have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let y : Euc d := ‖x‖⁻¹ • x
    have hy_norm : ‖y‖ = 1 := by
      dsimp only [y]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn_pos.le), inv_mul_cancel₀ hxn_pos.ne']
    have hy_sph : y ∈ Metric.sphere (0 : Euc d) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hy_norm
    obtain ⟨a, ha_t, hy_Ua⟩ := Set.mem_iUnion₂.mp (ht hy_sph)
    have hy_in : applyMat ((1 : Mat d) + ε • H') y ∈ K' :=
      hU_prop a ε hε_pos' (hε_lt.trans_le (hε₀_le a ha_t)) y ⟨hy_Ua, hy_sph⟩
    have hx_eq : x = ‖x‖ • y + (1 - ‖x‖) • (0 : Euc d) := by
      dsimp only [y]
      rw [smul_smul, mul_inv_cancel₀ hxn_pos.ne', one_smul, smul_zero, add_zero]
    rw [hx_eq, applyMat_add_vec, applyMat_smul_vec _ ‖x‖ y, applyMat_smul_vec _ (1 - ‖x‖) 0,
      applyMat_zero_vec]
    exact hconv hy_in (hball 0 (by simp)) hxn_pos.le (sub_nonneg.mpr hx) (by ring)

end Geometry

/-! ### Section 5: Main Theorem — Pure-Kernel Discharge of `C8b` (`JohnEllipsoidContact`) -/

/-- Pure-kernel discharge of **C8b** (`JohnEllipsoidContact`): every compact centrally symmetric
convex body `K ⊂ ℝ^d` with nonempty interior admits a linear automorphism `M` placing its
maximal-volume inscribed ellipsoid at `B₂^d ⊆ M '' K` with unit contact points `u₁, ..., u_N`
and positive weights `c₁, ..., c_N > 0` satisfying `∑ cᵢ uᵢ = 0` and `∑ cᵢ ⟪uᵢ, x⟫ uᵢ = x`. -/
theorem johnEllipsoidContact_pure : JohnEllipsoidContact := by
  classical
  intro d K hK_compact hK_conv hK_symm hK_int
  cases d with
  | zero =>
    obtain ⟨k₀, hk₀⟩ := hK_int
    refine ⟨ContinuousLinearEquiv.refl ℝ (Euc 0), 0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_⟩
    · intro x _
      refine ⟨k₀, interior_subset hk₀, Subsingleton.elim _ _⟩
    · intro i
      exact Fin.elim0 i
    · simp
    · intro x
      exact Subsingleton.elim _ _
  | succ d' =>
    let d : ℕ := d' + 1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have : Module.Finite ℝ (Mat d) := inferInstanceAs (Module.Finite ℝ (Fin d → Fin d → ℝ))
    have : ProperSpace (Mat d) := FiniteDimensional.proper ℝ (Mat d)
    -- Step 1: `0 ∈ interior K` gives an inscribed ball of radius `r > 0`
    have h0_int : (0 : Euc d) ∈ interior K := zero_mem_interior_of_symm hK_conv hK_symm hK_int
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
    -- Step 2: Maximize `|T.det|` over `S_mat = {T : Mat d | T(B₂^d) ⊆ K}`
    let S_mat : Set (Mat d) := {T : Mat d | ∀ x : Euc d, ‖x‖ ≤ 1 → applyMat T x ∈ K}
    have hS_closed : IsClosed S_mat := by
      have hEq : S_mat = ⋂ x ∈ Metric.closedBall (0 : Euc d) 1,
          (fun T : Mat d => applyMat T x) ⁻¹' K := by
        ext T
        simp [S_mat, Metric.mem_closedBall, dist_zero_right]
      rw [hEq]
      exact isClosed_biInter fun x _ => hK_compact.isClosed.preimage (continuous_applyMat_mat x)
    have hS_compact : IsCompact S_mat := by
      obtain ⟨R, hR⟩ := hK_compact.isBounded.subset_closedBall (0 : Euc d)
      let R' : ℝ := max R 0
      have hR'_nn : 0 ≤ R' := le_max_right R 0
      have hS_sub : S_mat ⊆ Metric.closedBall (0 : Mat d) R' := by
        intro T hT
        rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff hR'_nn]
        intro i j
        have hej_in : applyMat T (stdVec j) ∈ K := hT (stdVec j) (norm_stdVec j).le
        have hnorm_ej : ‖applyMat T (stdVec j)‖ ≤ R' := by
          have hmem : applyMat T (stdVec j) ∈ Metric.closedBall (0 : Euc d) R := hR hej_in
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          exact hmem.trans (le_max_left R 0)
        rw [← applyMat_stdVec_ofLp T i j]
        exact (PiLp.norm_apply_le (applyMat T (stdVec j)) i).trans hnorm_ej
      exact (isCompact_closedBall (0 : Mat d) R').of_isClosed_subset hS_closed hS_sub
    let T_init : Mat d := (r / 2) • (1 : Mat d)
    have hT_init_mem : T_init ∈ S_mat := by
      intro x hx
      refine hr_ball ?_
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [T_init]
      rw [applyMat_smul_mat, applyMat_one, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (r / 2) * ‖x‖ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left hx (by positivity)
        _ < r := by linarith
    have hdet_cont : Continuous (fun T : Mat d => |T.det|) :=
      continuous_abs.comp (Continuous.matrix_det continuous_id)
    obtain ⟨T₀, hT₀_mem, hT₀_max⟩ :=
      hS_compact.exists_isMaxOn ⟨T_init, hT_init_mem⟩ hdet_cont.continuousOn
    have hT₀_det_pos : 0 < |T₀.det| := by
      have hinit_det : 0 < |T_init.det| := by
        dsimp only [T_init]
        rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, abs_of_pos (by positivity)]
        positivity
      exact hinit_det.trans_le (hT₀_max hT_init_mem)
    have hT₀_unit : IsUnit T₀.det := isUnit_iff_ne_zero.mpr (abs_pos.mp hT₀_det_pos)
    -- Step 3: Put `K` in John position via `M := T₀⁻¹`
    let M : Euc d ≃L[ℝ] Euc d :=
      { toFun := applyMat T₀⁻¹
        invFun := applyMat T₀
        map_add' := applyMat_add_vec T₀⁻¹
        map_smul' := applyMat_smul_vec T₀⁻¹
        left_inv := fun x => by rw [← applyMat_mul, Matrix.mul_nonsing_inv T₀ hT₀_unit, applyMat_one]
        right_inv := fun x => by rw [← applyMat_mul, Matrix.nonsing_inv_mul T₀ hT₀_unit, applyMat_one]
        continuous_toFun := continuous_applyMat_vec T₀⁻¹
        continuous_invFun := continuous_applyMat_vec T₀ }
    let K' : Set (Euc d) := M '' K
    have hK'_ball : ∀ x : Euc d, ‖x‖ ≤ 1 → x ∈ K' := by
      intro x hx
      refine ⟨applyMat T₀ x, hT₀_mem x hx, ?_⟩
      change applyMat T₀⁻¹ (applyMat T₀ x) = x
      rw [← applyMat_mul, Matrix.nonsing_inv_mul T₀ hT₀_unit, applyMat_one]
    have hK'_conv : Convex ℝ K' := hK_conv.linear_image M.toLinearMap
    have hK'_symm : ∀ x ∈ K', -x ∈ K' := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨-y, hK_symm y hy, map_neg M y⟩
    have hK'_max : ∀ A : Mat d, (∀ x : Euc d, ‖x‖ ≤ 1 → applyMat A x ∈ K') → |A.det| ≤ 1 := by
      intro A hA
      have hTA_mem : T₀ * A ∈ S_mat := by
        intro x hx
        obtain ⟨y, hy, hMy⟩ := hA x hx
        have hy_eq : y = applyMat (T₀ * A) x := by
          have h1 := congr_arg M.symm hMy
          rw [M.symm_apply_apply] at h1
          change y = applyMat T₀ (applyMat A x) at h1
          rwa [← applyMat_mul] at h1
        rwa [← hy_eq]
      have hle : |(T₀ * A).det| ≤ |T₀.det| := hT₀_max hTA_mem
      rw [Matrix.det_mul, abs_mul] at hle
      have h1 : |T₀.det| * |A.det| ≤ |T₀.det| * 1 := by simpa using hle
      exact le_of_mul_le_mul_left h1 hT₀_det_pos
    -- Step 4: Separate `d⁻¹ • I` from `convexHull ℝ {u ⊗ u : u ∈ frontier K' ∩ S^{d-1}}`
    let U : Set (Euc d) := frontier K' ∩ Metric.sphere (0 : Euc d) 1
    have hU_compact : IsCompact U :=
      (isCompact_sphere (0 : Euc d) 1).of_isClosed_subset
        (isClosed_frontier.inter (isCompact_sphere (0 : Euc d) 1).isClosed)
        Set.inter_subset_right
    let P : Set (Mat d) := rankOne '' U
    have hP_compact : IsCompact P := hU_compact.image continuous_rankOne
    have hC_compact : IsCompact (convexHull ℝ P) := isCompact_convexHull_of_isCompact hP_compact
    have hI_mem : ((d : ℝ)⁻¹ • (1 : Mat d)) ∈ convexHull ℝ P := by
      by_contra hnot
      have : LocallyConvexSpace ℝ (Mat d) :=
        inferInstanceAs (LocallyConvexSpace ℝ (Fin d → Fin d → ℝ))
      obtain ⟨f, α, hfC, hfI⟩ :=
        geometric_hahn_banach_closed_point (convex_convexHull ℝ P) hC_compact.isClosed hnot
      obtain ⟨H, hH_u, hH_one⟩ := dual_symm_rep f
      let H' : Mat d := H - α • (1 : Mat d)
      have hH'_neg : ∀ u ∈ U, ⟪applyMat H' u, u⟫_ℝ < 0 := by
        intro u hu
        have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu.2
        have hfu : f (rankOne u) < α := hfC _ (subset_convexHull ℝ P ⟨u, hu, rfl⟩)
        have hq : ⟪applyMat H' u, u⟫_ℝ = ⟪applyMat H u, u⟫_ℝ - α := by
          dsimp only [H']
          rw [sub_eq_add_neg, applyMat_add_mat, ← neg_smul, applyMat_smul_mat, applyMat_one,
            inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow,
            mul_one]
          ring
        rw [hq, ← hH_u u]
        linarith
      have hH'_trace : 0 < H'.trace := by
        have htr : H'.trace = H.trace - α * (d : ℝ) := by
          dsimp only [H']
          rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
            smul_eq_mul]
        rw [map_smul, smul_eq_mul, hH_one] at hfI
        have hmul : α * (d : ℝ) < H.trace := by
          have := mul_lt_mul_of_pos_right hfI hd_pos
          rwa [mul_comm ((d : ℝ)⁻¹) H.trace, mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one] at this
        linarith
      obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := exists_eps_map_closedBall_subset hK'_conv hK'_ball H' hH'_neg
      obtain ⟨ε, hε_pos, hε_lt, hdet_gt⟩ := exists_pos_det_gt_one H' hH'_trace hε₀_pos
      have hle1 : |((1 : Mat d) + ε • H').det| ≤ 1 := hK'_max _ (hε₀_sub ε hε_pos hε_lt)
      have hle2 : ((1 : Mat d) + ε • H').det ≤ 1 := (le_abs_self _).trans hle1
      linarith
    -- Step 5: Decompose `d⁻¹ • I = ∑ wᵢ (vᵢ ⊗ vᵢ)` and symmetrize over `± vᵢ`
    obtain ⟨ι, _, z, w, hzP, _, hw_pos, _, hzw⟩ := eq_pos_convex_span_of_mem_convexHull hI_mem
    have hv_ex : ∀ i : ι, ∃ v : Euc d, v ∈ U ∧ rankOne v = z i := fun i => hzP ⟨i, rfl⟩
    choose v hv_U hv_eq using hv_ex
    let k : ℕ := Fintype.card ι
    let e_ι : Fin k ≃ ι := (Fintype.equivFin ι).symm
    let N : ℕ := k + k
    let u : Fin N → Euc d := fun j =>
      match finSumFinEquiv.symm j with
      | Sum.inl i => v (e_ι i)
      | Sum.inr i => -(v (e_ι i))
    let c : Fin N → ℝ := fun j =>
      match finSumFinEquiv.symm j with
      | Sum.inl i => ((d : ℝ) / 2) * w (e_ι i)
      | Sum.inr i => ((d : ℝ) / 2) * w (e_ι i)
    refine ⟨M, N, u, c, hK'_ball, ?_, ?_, ?_⟩
    · intro j
      rcases hcase : finSumFinEquiv.symm j with i | i
      · have hvu : v (e_ι i) ∈ U := hv_U (e_ι i)
        have hvn : ‖v (e_ι i)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hvu.2
        have hcp : 0 < ((d : ℝ) / 2) * w (e_ι i) :=
          mul_pos (by positivity) (hw_pos (e_ι i))
        simpa [u, c, hcase] using ⟨hvu.1, hvn, hcp⟩
      · have hvu : v (e_ι i) ∈ U := hv_U (e_ι i)
        have hvn : ‖-(v (e_ι i))‖ = 1 := by
          rw [norm_neg]
          simpa [Metric.mem_sphere, dist_zero_right] using hvu.2
        have hcp : 0 < ((d : ℝ) / 2) * w (e_ι i) :=
          mul_pos (by positivity) (hw_pos (e_ι i))
        dsimp only [u, c]
        rw [hcase]
        dsimp only
        exact ⟨neg_mem_frontier_of_symm hK'_symm hvu.1, hvn, hcp⟩
    · rw [Fintype.sum_equiv finSumFinEquiv.symm (fun j => c j • u j)
        (fun s => match s with
          | Sum.inl i => (((d : ℝ) / 2) * w (e_ι i)) • v (e_ι i)
          | Sum.inr i => (((d : ℝ) / 2) * w (e_ι i)) • -(v (e_ι i)))
        (fun j => by
          dsimp only [u, c]
          cases finSumFinEquiv.symm j <;> rfl)]
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      dsimp only
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [smul_neg, add_neg_cancel]
    · intro x
      rw [Fintype.sum_equiv finSumFinEquiv.symm (fun j => (c j * ⟪u j, x⟫_ℝ) • u j)
        (fun s => match s with
          | Sum.inl i => ((((d : ℝ) / 2) * w (e_ι i)) * ⟪v (e_ι i), x⟫_ℝ) • v (e_ι i)
          | Sum.inr i => ((((d : ℝ) / 2) * w (e_ι i)) * ⟪-(v (e_ι i)), x⟫_ℝ) • -(v (e_ι i)))
        (fun j => by
          dsimp only [u, c]
          cases finSumFinEquiv.symm j <;> rfl)]
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      dsimp only
      have hpair : ∀ i : Fin k,
          ((((d : ℝ) / 2) * w (e_ι i)) * ⟪v (e_ι i), x⟫_ℝ) • v (e_ι i) +
            ((((d : ℝ) / 2) * w (e_ι i)) * ⟪-(v (e_ι i)), x⟫_ℝ) • -(v (e_ι i)) =
          ((d : ℝ) * w (e_ι i)) • applyMat (rankOne (v (e_ι i))) x := by
        intro i
        rw [inner_neg_left, mul_neg, neg_smul, smul_neg, neg_neg, applyMat_rankOne, smul_smul,
          ← add_smul]
        congr 1
        ring
      simp_rw [hpair, ← applyMat_smul_mat, ← applyMat_sum_mat]
      have hsum_mat :
          (∑ i : Fin k, ((d : ℝ) * w (e_ι i)) • rankOne (v (e_ι i))) = (1 : Mat d) := by
        rw [Fintype.sum_equiv e_ι _ (fun a : ι => ((d : ℝ) * w a) • z a)
          (fun i => by rw [hv_eq (e_ι i)])]
        have hpull : (∑ a : ι, ((d : ℝ) * w a) • z a) = (d : ℝ) • ∑ a : ι, w a • z a := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun a _ => mul_smul (d : ℝ) (w a) (z a)
        rw [hpull, hzw, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [hsum_mat, applyMat_one]

end MicrotransitiveBanachSpacesAreHilbert.Problem15

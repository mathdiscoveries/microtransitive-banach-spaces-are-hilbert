/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Problem 1.5 — Pure-Kernel Proof that the Hopf Fibration is Not Null-Homotopic (`C10a`)

This module discharges **C10a** (`HopfFibrationNotNullHomotopic`, Hopf 1931, Satz I) from
`Problem15.HeadlineDefs` in pure-kernel Lean 4 (`0 sorry`, `0 warnings`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

## Proof Overview (Whitehead Integral on the 4-Cube `[-1, 1]⁴`)
1. From a hypothetical null-homotopy `H : [0, 1] × S³ → S²` of `hopfMap`, reparametrize radially,
   mollify via `Continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le`, blend with the
   degree-0 homogeneous Hopf map `hopfHomog` via a radial `ContDiffBump (0 : ℝ⁴)`, and normalize
   to obtain a `C^∞` map `f : ℝ⁴ → S²` agreeing identically with `hopfHomog` on `‖x‖ ≥ 7/8`
   (a set containing an open neighborhood of the boundary `∂([-1, 1]⁴)`).
2. Define the smooth pullback 2-form `ω i j x := det3 (f x) (∂_i f x) (∂_j f x)`. Using `‖f‖² = 1`
   and Schwarz's theorem (`ContDiffAt.isSymmSndFDerivAt`), verify `ω` is skew-symmetric, closed
   (`d ω = 0`), and satisfies `ω ∧ ω = 0` (rank-2 Pfaffian polynomial identity).
3. Define the Poincaré primitive `α j x := ∫ t in 0..1, t * ∑ i, x_i * ω i j (t • x)`.
   Differentiation under the integral (`intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`)
   plus `d ω = 0` and 1D FTC gives `∂_k α_j - ∂_j α_k = ω k j` everywhere on `ℝ⁴`.
4. Define the 4-component Whitehead vector field `V k` (3 explicit terms per component) from `α`
   and `ω`. Direct product rule + `d ω = 0` + `ω ∧ ω = 0` yields `∑ k, ∂_k (V k) = 0` everywhere,
   so iterated 1D FTC + Fubini swaps force the total boundary flux `cubeFlux V = 0` across `∂([-1, 1]⁴)`.
5. On `Ω := {x | 7/8 < ‖x‖}`, the explicit contact 1-form `α₀ x = (2 / ‖x‖²) (x₁, -x₀, x₃, -x₂)`
   satisfies `∂_i α₀_j - ∂_j α₀_i = ω i j` and generates `V₀ k x = 8 x_k / ‖x‖⁴`. Setting
   `β := α - α₀` (closed on `Ω`) and the skew-symmetric 2-tensor `U k m` from `β` and `α₀` gives
   `V k - V₀ k = -∑_{m ≠ k} ∂_m (U k m)` on `Ω`. Integrating across each 3-face by 1D FTC reduces
   `cubeFlux (V - V₀)` to pairwise-cancelling 2-face integrals (`U k m = -U m k`), hence
   `cubeFlux (V - V₀) = 0`.
6. Thus `cubeFlux V₀ = cubeFlux V - cubeFlux (V - V₀) = 0`, contradicting `cubeFlux V₀ ≥ 32 > 0`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter MeasureTheory Topology
open scoped ContDiff InnerProductSpace

private abbrev Euc4 := EuclideanSpace ℝ (Fin 4)
private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Coordinates, Partial Derivatives, `det3`, and Iterated 1D Cube Integrals -/

section CalcAndCube

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := fun i => by fin_cases i; exacts [h0, h1, h2, h3]

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ a : Fin 3, P a := fun a => by fin_cases a; exacts [h0, h1, h2]

private noncomputable def e4 (i : Fin 4) : Euc4 :=
  WithLp.toLp 2 (fun j : Fin 4 => if j = i then (1 : ℝ) else 0)

private lemma norm_e4_zero : ‖e4 0‖ = 1 := by
  have hsq : ‖e4 0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [e4]
  nlinarith [norm_nonneg (e4 0)]

private noncomputable def coord4 (i : Fin 4) : Euc4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap

private noncomputable def coord3 (i : Fin 3) : Euc3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

private noncomputable def mk4 (a b c d : ℝ) : Euc4 := WithLp.toLp 2 ![a, b, c, d]
private noncomputable def mk3 (a b c : ℝ) : Euc3 := WithLp.toLp 2 ![a, b, c]

private lemma mk4_ofLp_0 (a b c d : ℝ) : (mk4 a b c d).ofLp 0 = a := rfl
private lemma mk4_ofLp_1 (a b c d : ℝ) : (mk4 a b c d).ofLp 1 = b := rfl
private lemma mk4_ofLp_2 (a b c d : ℝ) : (mk4 a b c d).ofLp 2 = c := rfl
private lemma mk4_ofLp_3 (a b c d : ℝ) : (mk4 a b c d).ofLp 3 = d := rfl

private lemma mk3_ofLp_0 (a b c : ℝ) : (mk3 a b c).ofLp 0 = a := rfl
private lemma mk3_ofLp_1 (a b c : ℝ) : (mk3 a b c).ofLp 1 = b := rfl
private lemma mk3_ofLp_2 (a b c : ℝ) : (mk3 a b c).ofLp 2 = c := rfl

private lemma continuous_mk4 {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => mk4 (a x) (b x) (c x) (d x)) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private lemma contDiff_mk3 {a b c : Euc4 → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun x => mk3 (a x) (b x) (c x)) := by
  have hpi : ContDiff ℝ ∞ (fun x : Euc4 => ![a x, b x, c x]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp hpi

private lemma euc4_eq_sum (x : Euc4) : x = ∑ i : Fin 4, x.ofLp i • e4 i := by
  ext j
  rw [Fin.sum_univ_four]
  revert j
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [e4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private noncomputable def upd (x : Euc4) (k : Fin 4) (s : ℝ) : Euc4 :=
  x + (s - x.ofLp k) • e4 k

private lemma upd_self (x : Euc4) (k : Fin 4) : upd x k (x.ofLp k) = x := by
  simp [upd]

private lemma upd_ofLp (x : Euc4) (k j : Fin 4) (s : ℝ) :
    (upd x k s).ofLp j = if j = k then s else x.ofLp j := by
  simp only [upd, e4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

private lemma upd_mk4_0 (a b c d s : ℝ) : upd (mk4 a b c d) 0 s = mk4 s b c d := by
  ext i; rw [upd_ofLp]; fin_cases i <;> rfl

private lemma upd_mk4_1 (a b c d s : ℝ) : upd (mk4 a b c d) 1 s = mk4 a s c d := by
  ext i; rw [upd_ofLp]; fin_cases i <;> rfl

private lemma upd_mk4_2 (a b c d s : ℝ) : upd (mk4 a b c d) 2 s = mk4 a b s d := by
  ext i; rw [upd_ofLp]; fin_cases i <;> rfl

private lemma upd_mk4_3 (a b c d s : ℝ) : upd (mk4 a b c d) 3 s = mk4 a b c s := by
  ext i; rw [upd_ofLp]; fin_cases i <;> rfl

private lemma hasDerivAt_upd (x : Euc4) (k : Fin 4) (s : ℝ) :
    HasDerivAt (fun t : ℝ => upd x k t) (e4 k) s := by
  have h1 : HasDerivAt (fun t : ℝ => (t - x.ofLp k) • e4 k) ((1 : ℝ) • e4 k) s :=
    ((hasDerivAt_id s).sub_const (x.ofLp k)).smul_const (e4 k)
  rw [one_smul] at h1
  exact h1.const_add x

private lemma continuous_upd (k : Fin 4) : Continuous (fun p : Euc4 × ℝ => upd p.1 k p.2) := by
  unfold upd
  exact continuous_fst.add
    ((continuous_snd.sub ((coord4 k).continuous.comp continuous_fst)).smul continuous_const)

private noncomputable def pderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (g : Euc4 → F) (x : Euc4) : F :=
  fderiv ℝ g x (e4 i)

private lemma contDiff_pderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Euc4 → F} (hg : ContDiff ℝ ∞ g) (i : Fin 4) :
    ContDiff ℝ ∞ (pderiv i g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

private lemma pderiv_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Euc4 → F} (hg : ContDiff ℝ ∞ g) (i j : Fin 4) (x : Euc4) :
    pderiv i (pderiv j g) x = pderiv j (pderiv i g) x := by
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).differentiable (by simp) x
  have hstep : ∀ a b : Fin 4,
      pderiv a (pderiv b g) x = fderiv ℝ (fderiv ℝ g) x (e4 a) (e4 b) := by
    intro a b
    have hclm := hf'_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (e4 b) x)
    have hfd : fderiv ℝ (pderiv b g) x =
        (fderiv ℝ g x).comp (0 : Euc4 →L[ℝ] Euc4) + (fderiv ℝ (fderiv ℝ g) x).flip (e4 b) :=
      hclm.fderiv
    dsimp only [pderiv]
    rw [hfd]
    simp
  rw [hstep i j, hstep j i]
  exact hg.contDiffAt.isSymmSndFDerivAt (by simp) (e4 i) (e4 j)

private lemma hasDerivAt_comp_upd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Euc4 → F} {x : Euc4} {k : Fin 4} {s : ℝ}
    (hg : DifferentiableAt ℝ g (upd x k s)) :
    HasDerivAt (fun t : ℝ => g (upd x k t)) (pderiv k g (upd x k s)) s :=
  hg.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_upd x k s)

private lemma hasDerivAt_comp_upd_self {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Euc4 → F} {x : Euc4} {k : Fin 4} (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t : ℝ => g (upd x k t)) (pderiv k g x) (x.ofLp k) := by
  have h : DifferentiableAt ℝ g (upd x k (x.ofLp k)) := by rwa [upd_self]
  simpa [upd_self] using hasDerivAt_comp_upd h

private lemma pderiv_eq_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Euc4 → F} {x : Euc4} {k : Fin 4} {v : F}
    (hg : DifferentiableAt ℝ g x)
    (hd : HasDerivAt (fun t : ℝ => g (upd x k t)) v (x.ofLp k)) :
    pderiv k g x = v :=
  (hasDerivAt_comp_upd_self hg).unique hd

private lemma pderiv_ofLp {g : Euc4 → Euc3} {x : Euc4} (hg : DifferentiableAt ℝ g x)
    (k : Fin 4) (a : Fin 3) :
    (pderiv k g x).ofLp a = pderiv k (fun y => (g y).ofLp a) x := by
  have h1 : HasFDerivAt (fun y : Euc4 => (g y).ofLp a)
      ((coord3 a).comp (fderiv ℝ g x)) x :=
    (coord3 a).hasFDerivAt.comp x hg.hasFDerivAt
  dsimp only [pderiv]
  rw [h1.fderiv]
  rfl

private noncomputable def det3 (u v w : Euc3) : ℝ :=
  u.ofLp 0 * (v.ofLp 1 * w.ofLp 2 - v.ofLp 2 * w.ofLp 1) -
  u.ofLp 1 * (v.ofLp 0 * w.ofLp 2 - v.ofLp 2 * w.ofLp 0) +
  u.ofLp 2 * (v.ofLp 0 * w.ofLp 1 - v.ofLp 1 * w.ofLp 0)

private lemma det3_skew (u v w : Euc3) : det3 u v w = -det3 u w v := by
  unfold det3; ring

private lemma det3_smul_left (c : ℝ) (u v w : Euc3) : det3 (c • u) v w = c * det3 u v w := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring

private lemma det3_smul_mid (c : ℝ) (u v w : Euc3) : det3 u (c • v) w = c * det3 u v w := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring

private lemma det3_smul_right (c : ℝ) (u v w : Euc3) : det3 u v (c • w) = c * det3 u v w := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring

private lemma det3_add_mid (u v₁ v₂ w : Euc3) :
    det3 u (v₁ + v₂) w = det3 u v₁ w + det3 u v₂ w := by
  simp only [det3, PiLp.add_apply]; ring

private lemma det3_add_right (u v w₁ w₂ : Euc3) :
    det3 u v (w₁ + w₂) = det3 u v w₁ + det3 u v w₂ := by
  simp only [det3, PiLp.add_apply]; ring

private lemma det3_self_mid (u w : Euc3) : det3 u u w = 0 := by
  unfold det3; ring

private lemma det3_self_right (u v : Euc3) : det3 u v u = 0 := by
  unfold det3; ring

private lemma det3_pfaffian (n v₀ v₁ v₂ v₃ : Euc3) :
    det3 n v₀ v₁ * det3 n v₂ v₃ - det3 n v₀ v₂ * det3 n v₁ v₃ +
      det3 n v₀ v₃ * det3 n v₁ v₂ = 0 := by
  unfold det3; ring

private lemma det3_eq_zero_of_orth {n u v w : Euc3} (hn : ‖n‖ = 1)
    (hu : ⟪u, n⟫_ℝ = 0) (hv : ⟪v, n⟫_ℝ = 0) (hw : ⟪w, n⟫_ℝ = 0) :
    det3 u v w = 0 := by
  have hnsq : n.ofLp 0 ^ 2 + n.ofLp 1 ^ 2 + n.ofLp 2 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq n
    rw [hn, one_pow, Fin.sum_univ_three] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  have hinner : ∀ a : Euc3, ⟪a, n⟫_ℝ = 0 →
      a.ofLp 0 * n.ofLp 0 + a.ofLp 1 * n.ofLp 1 + a.ofLp 2 * n.ofLp 2 = 0 := by
    intro a ha
    rw [PiLp.inner_apply, Fin.sum_univ_three] at ha
    simpa [mul_comm] using ha
  have hu' := hinner u hu
  have hv' := hinner v hv
  have hw' := hinner w hw
  have h0 : n.ofLp 0 * det3 u v w = 0 := by
    unfold det3
    linear_combination (v.ofLp 1 * w.ofLp 2 - v.ofLp 2 * w.ofLp 1) * hu' -
      (u.ofLp 1 * w.ofLp 2 - u.ofLp 2 * w.ofLp 1) * hv' +
      (u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1) * hw'
  have h1 : n.ofLp 1 * det3 u v w = 0 := by
    unfold det3
    linear_combination -(v.ofLp 0 * w.ofLp 2 - v.ofLp 2 * w.ofLp 0) * hu' +
      (u.ofLp 0 * w.ofLp 2 - u.ofLp 2 * w.ofLp 0) * hv' -
      (u.ofLp 0 * v.ofLp 2 - u.ofLp 2 * v.ofLp 0) * hw'
  have h2 : n.ofLp 2 * det3 u v w = 0 := by
    unfold det3
    linear_combination (v.ofLp 0 * w.ofLp 1 - v.ofLp 1 * w.ofLp 0) * hu' -
      (u.ofLp 0 * w.ofLp 1 - u.ofLp 1 * w.ofLp 0) * hv' +
      (u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0) * hw'
  linear_combination n.ofLp 0 * h0 + n.ofLp 1 * h1 + n.ofLp 2 * h2 - det3 u v w * hnsq

private lemma contDiff_det3 {u v w : Euc4 → Euc3}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x => det3 (u x) (v x) (w x)) := by
  have hc : ∀ {g : Euc4 → Euc3}, ContDiff ℝ ∞ g → ∀ a : Fin 3, ContDiff ℝ ∞ (fun x => (g x).ofLp a) :=
    fun hg a => (coord3 a).contDiff.comp hg
  unfold det3
  exact (((hc hu 0).mul (((hc hv 1).mul (hc hw 2)).sub ((hc hv 2).mul (hc hw 1)))).sub
    ((hc hu 1).mul (((hc hv 0).mul (hc hw 2)).sub ((hc hv 2).mul (hc hw 0))))).add
    ((hc hu 2).mul (((hc hv 0).mul (hc hw 1)).sub ((hc hv 1).mul (hc hw 0))))

private lemma pderiv_det3 {u v w : Euc4 → Euc3} {x : Euc4}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x)
    (k : Fin 4) :
    pderiv k (fun y => det3 (u y) (v y) (w y)) x =
      det3 (pderiv k u x) (v x) (w x) + det3 (u x) (pderiv k v x) (w x) +
        det3 (u x) (v x) (pderiv k w x) := by
  have hd : ∀ {g : Euc4 → Euc3}, DifferentiableAt ℝ g x → ∀ a : Fin 3,
      HasDerivAt (fun s => (g (upd x k s)).ofLp a) ((pderiv k g x).ofLp a) (x.ofLp k) := by
    intro g hg a
    rw [pderiv_ofLp hg k a]
    exact hasDerivAt_comp_upd_self ((coord3 a).differentiableAt.comp x hg)
  have hdiff_det : DifferentiableAt ℝ (fun y => det3 (u y) (v y) (w y)) x := by
    have hdc : ∀ {g : Euc4 → Euc3}, DifferentiableAt ℝ g x → ∀ a : Fin 3,
        DifferentiableAt ℝ (fun y => (g y).ofLp a) x :=
      fun hg a => (coord3 a).differentiableAt.comp x hg
    unfold det3
    exact (((hdc hu 0).mul (((hdc hv 1).mul (hdc hw 2)).sub ((hdc hv 2).mul (hdc hw 1)))).sub
      ((hdc hu 1).mul (((hdc hv 0).mul (hdc hw 2)).sub ((hdc hv 2).mul (hdc hw 0))))).add
      ((hdc hu 2).mul (((hdc hv 0).mul (hdc hw 1)).sub ((hdc hv 1).mul (hdc hw 0))))
  have hderiv : HasDerivAt (fun s => det3 (u (upd x k s)) (v (upd x k s)) (w (upd x k s)))
      (det3 (pderiv k u x) (v x) (w x) + det3 (u x) (pderiv k v x) (w x) +
        det3 (u x) (v x) (pderiv k w x)) (x.ofLp k) := by
    have hraw :=
      (((hd hu 0).mul (((hd hv 1).mul (hd hw 2)).sub ((hd hv 2).mul (hd hw 1)))).sub
        ((hd hu 1).mul (((hd hv 0).mul (hd hw 2)).sub ((hd hv 2).mul (hd hw 0))))).add
        ((hd hu 2).mul (((hd hv 0).mul (hd hw 1)).sub ((hd hv 1).mul (hd hw 0))))
    dsimp only [det3]
    refine hraw.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, upd_self]
    ring
  exact pderiv_eq_of_hasDerivAt hdiff_det hderiv

/-! #### Iterated 1D Interval Integrals on `[-1, 1]` -/

private lemma intervalIntegral_swap_of_continuous {F : ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    ∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, F a b =
      ∫ b in (-1 : ℝ)..1, ∫ a in (-1 : ℝ)..1, F a b := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  simp_rw [intervalIntegral.integral_of_le hle]
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (-1 : ℝ) 1)).prod (volume.restrict (Set.Ioc (-1 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact ((show Continuous (Function.uncurry F) from hF).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private noncomputable def edgeInt2 (g : ℝ → ℝ → ℝ) : ℝ :=
  ∫ p in (-1 : ℝ)..1, ∫ q in (-1 : ℝ)..1, g p q

private noncomputable def faceInt3 (g : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, ∫ c in (-1 : ℝ)..1, g a b c

private noncomputable def int4 (g : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, ∫ c in (-1 : ℝ)..1, ∫ d in (-1 : ℝ)..1, g a b c d

private noncomputable def cubeFlux (V : Fin 4 → Euc4 → ℝ) : ℝ :=
  faceInt3 (fun b c d => V 0 (mk4 1 b c d) - V 0 (mk4 (-1) b c d)) +
  faceInt3 (fun a c d => V 1 (mk4 a 1 c d) - V 1 (mk4 a (-1) c d)) +
  faceInt3 (fun a b d => V 2 (mk4 a b 1 d) - V 2 (mk4 a b (-1) d)) +
  faceInt3 (fun a b c => V 3 (mk4 a b c 1) - V 3 (mk4 a b c (-1)))

private lemma continuous_faceInt_inner {X : Type*} [TopologicalSpace X] {g : X → ℝ → ℝ}
    (hg : Continuous (fun p : X × ℝ => g p.1 p.2)) :
    Continuous (fun x => ∫ s in (-1 : ℝ)..1, g x s) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (Function.uncurry g) from hg) (-1) 1

private lemma faceInt3_add {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2))
    (hg : Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2)) :
    faceInt3 (fun a b c => f a b c + g a b c) = faceInt3 f + faceInt3 g := by
  have hf1 : ∀ a b, Continuous (fun c => f a b c) := fun a b =>
    hf.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)
  have hg1 : ∀ a b, Continuous (fun c => g a b c) := fun a b =>
    hg.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)
  have hf2 : Continuous (fun p : ℝ × ℝ => ∫ c in (-1 : ℝ)..1, f p.1 p.2 c) :=
    continuous_faceInt_inner hf
  have hg2 : Continuous (fun p : ℝ × ℝ => ∫ c in (-1 : ℝ)..1, g p.1 p.2 c) :=
    continuous_faceInt_inner hg
  have hf3 : Continuous (fun a : ℝ => ∫ b in (-1 : ℝ)..1, ∫ c in (-1 : ℝ)..1, f a b c) :=
    continuous_faceInt_inner hf2
  have hg3 : Continuous (fun a : ℝ => ∫ b in (-1 : ℝ)..1, ∫ c in (-1 : ℝ)..1, g a b c) :=
    continuous_faceInt_inner hg2
  unfold faceInt3
  have hstep1 : ∀ a b, (∫ c in (-1 : ℝ)..1, (f a b c + g a b c)) =
      (∫ c in (-1 : ℝ)..1, f a b c) + (∫ c in (-1 : ℝ)..1, g a b c) := fun a b =>
    intervalIntegral.integral_add ((hf1 a b).intervalIntegrable _ _)
      ((hg1 a b).intervalIntegrable _ _)
  simp_rw [hstep1]
  have hstep2 : ∀ a, (∫ b in (-1 : ℝ)..1, ((∫ c in (-1 : ℝ)..1, f a b c) +
        (∫ c in (-1 : ℝ)..1, g a b c))) =
      (∫ b in (-1 : ℝ)..1, ∫ c in (-1 : ℝ)..1, f a b c) +
        (∫ b in (-1 : ℝ)..1, ∫ c in (-1 : ℝ)..1, g a b c) := fun a =>
    intervalIntegral.integral_add
      ((hf2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hg2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [hstep2]
  exact intervalIntegral.integral_add (hf3.intervalIntegrable _ _) (hg3.intervalIntegrable _ _)

private lemma faceInt3_neg {f : ℝ → ℝ → ℝ → ℝ} :
    faceInt3 (fun a b c => -f a b c) = -faceInt3 f := by
  unfold faceInt3
  simp_rw [intervalIntegral.integral_neg]

private lemma faceInt3_sub {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : (ℝ × ℝ) × ℝ => f p.1.1 p.1.2 p.2))
    (hg : Continuous (fun p : (ℝ × ℝ) × ℝ => g p.1.1 p.1.2 p.2)) :
    faceInt3 (fun a b c => f a b c - g a b c) = faceInt3 f - faceInt3 g := by
  simp_rw [sub_eq_add_neg]
  rw [faceInt3_add hf hg.neg, faceInt3_neg]

private lemma int4_add {f g : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => f p.1.1.1 p.1.1.2 p.1.2 p.2))
    (hg : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => g p.1.1.1 p.1.1.2 p.1.2 p.2)) :
    int4 (fun a b c d => f a b c d + g a b c d) = int4 f + int4 g := by
  have hf3 : Continuous (fun p : (ℝ × ℝ) × ℝ => ∫ d in (-1 : ℝ)..1, f p.1.1 p.1.2 p.2 d) :=
    continuous_faceInt_inner hf
  have hg3 : Continuous (fun p : (ℝ × ℝ) × ℝ => ∫ d in (-1 : ℝ)..1, g p.1.1 p.1.2 p.2 d) :=
    continuous_faceInt_inner hg
  have hstep : ∀ a b c, (∫ d in (-1 : ℝ)..1, (f a b c d + g a b c d)) =
      (∫ d in (-1 : ℝ)..1, f a b c d) + (∫ d in (-1 : ℝ)..1, g a b c d) := fun a b c =>
    intervalIntegral.integral_add
      ((hf.comp (((continuous_const.prodMk continuous_const).prodMk continuous_const).prodMk
        continuous_id)).intervalIntegrable _ _)
      ((hg.comp (((continuous_const.prodMk continuous_const).prodMk continuous_const).prodMk
        continuous_id)).intervalIntegrable _ _)
  unfold int4
  simp_rw [hstep]
  exact faceInt3_add hf3 hg3

private lemma int4_zero : int4 (fun _ _ _ _ => (0 : ℝ)) = 0 := by
  unfold int4; simp

private lemma faceInt3_ftc_0 {G dG : ℝ → ℝ → ℝ → ℝ}
    (hdG : Continuous (fun p : (ℝ × ℝ) × ℝ => dG p.1.1 p.1.2 p.2))
    (hderiv : ∀ a b c, HasDerivAt (fun s => G s b c) (dG a b c) a) :
    faceInt3 dG = edgeInt2 (fun b c => G 1 b c - G (-1) b c) := by
  have hd_inner : Continuous (fun p : ℝ × ℝ => ∫ c in (-1 : ℝ)..1, dG p.1 p.2 c) :=
    continuous_faceInt_inner hdG
  have hswap1 : faceInt3 dG =
      ∫ b in (-1 : ℝ)..1, ∫ a in (-1 : ℝ)..1, ∫ c in (-1 : ℝ)..1, dG a b c :=
    intervalIntegral_swap_of_continuous hd_inner
  rw [hswap1]
  unfold edgeInt2
  refine intervalIntegral.integral_congr fun b _ => ?_
  have hd_ac : Continuous (fun p : ℝ × ℝ => dG p.1 b p.2) :=
    hdG.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  rw [intervalIntegral_swap_of_continuous hd_ac]
  refine intervalIntegral.integral_congr fun c _ => ?_
  have hc : Continuous (fun a => dG a b c) :=
    hdG.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hderiv a b c)
    (hc.intervalIntegrable _ _)

private lemma faceInt3_ftc_1 {G dG : ℝ → ℝ → ℝ → ℝ}
    (hdG : Continuous (fun p : (ℝ × ℝ) × ℝ => dG p.1.1 p.1.2 p.2))
    (hderiv : ∀ a b c, HasDerivAt (fun s => G a s c) (dG a b c) b) :
    faceInt3 dG = edgeInt2 (fun a c => G a 1 c - G a (-1) c) := by
  unfold faceInt3 edgeInt2
  refine intervalIntegral.integral_congr fun a _ => ?_
  have hd_bc : Continuous (fun p : ℝ × ℝ => dG a p.1 p.2) :=
    hdG.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  rw [intervalIntegral_swap_of_continuous hd_bc]
  refine intervalIntegral.integral_congr fun c _ => ?_
  have hc : Continuous (fun b => dG a b c) :=
    hdG.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hderiv a b c)
    (hc.intervalIntegrable _ _)

private lemma faceInt3_ftc_2 {G dG : ℝ → ℝ → ℝ → ℝ}
    (hdG : Continuous (fun p : (ℝ × ℝ) × ℝ => dG p.1.1 p.1.2 p.2))
    (hderiv : ∀ a b c, HasDerivAt (fun s => G a b s) (dG a b c) c) :
    faceInt3 dG = edgeInt2 (fun a b => G a b 1 - G a b (-1)) := by
  unfold faceInt3 edgeInt2
  refine intervalIntegral.integral_congr fun a _ => intervalIntegral.integral_congr fun b _ => ?_
  have hc : Continuous (fun c => dG a b c) :=
    hdG.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun c _ => hderiv a b c)
    (hc.intervalIntegrable _ _)

private lemma cubeFlux_eq_zero_of_div_zero
    {V dV : Fin 4 → Euc4 → ℝ}
    (hdV_cont : ∀ k : Fin 4, Continuous (dV k))
    (hderiv : ∀ (k : Fin 4) (x : Euc4), HasDerivAt (fun s => V k (upd x k s)) (dV k x) (x.ofLp k))
    (hdiv : ∀ x : Euc4, dV 0 x + dV 1 x + dV 2 x + dV 3 x = 0) :
    cubeFlux V = 0 := by
  have hmk_cont : ∀ k : Fin 4,
      Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ => dV k (mk4 p.1.1.1 p.1.1.2 p.1.2 p.2)) :=
    fun k => (hdV_cont k).comp (continuous_mk4
      (continuous_fst.comp (continuous_fst.comp continuous_fst))
      (continuous_snd.comp (continuous_fst.comp continuous_fst))
      (continuous_snd.comp continuous_fst) continuous_snd)
  have h3 : int4 (fun a b c d => dV 3 (mk4 a b c d)) =
      faceInt3 (fun a b c => V 3 (mk4 a b c 1) - V 3 (mk4 a b c (-1))) := by
    unfold int4 faceInt3
    refine intervalIntegral.integral_congr fun a _ => intervalIntegral.integral_congr fun b _ =>
      intervalIntegral.integral_congr fun c _ => ?_
    dsimp only
    have hc : Continuous (fun d => dV 3 (mk4 a b c d)) :=
      (hdV_cont 3).comp (continuous_mk4 continuous_const continuous_const continuous_const continuous_id)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun d => V 3 (mk4 a b c d)) (fun d _ => ?_) (hc.intervalIntegrable (-1) 1)
    simpa [upd_mk4_3, mk4_ofLp_3] using hderiv 3 (mk4 a b c d)
  have h2 : int4 (fun a b c d => dV 2 (mk4 a b c d)) =
      faceInt3 (fun a b d => V 2 (mk4 a b 1 d) - V 2 (mk4 a b (-1) d)) := by
    unfold int4 faceInt3
    refine intervalIntegral.integral_congr fun a _ => intervalIntegral.integral_congr fun b _ => ?_
    dsimp only
    have hcd : Continuous (fun p : ℝ × ℝ => dV 2 (mk4 a b p.1 p.2)) :=
      (hdV_cont 2).comp (continuous_mk4 continuous_const continuous_const continuous_fst continuous_snd)
    rw [intervalIntegral_swap_of_continuous hcd]
    refine intervalIntegral.integral_congr fun d _ => ?_
    have hc : Continuous (fun c => dV 2 (mk4 a b c d)) :=
      (hdV_cont 2).comp (continuous_mk4 continuous_const continuous_const continuous_id continuous_const)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun c => V 2 (mk4 a b c d)) (fun c _ => ?_) (hc.intervalIntegrable (-1) 1)
    simpa [upd_mk4_2, mk4_ofLp_2] using hderiv 2 (mk4 a b c d)
  have h1 : int4 (fun a b c d => dV 1 (mk4 a b c d)) =
      faceInt3 (fun a c d => V 1 (mk4 a 1 c d) - V 1 (mk4 a (-1) c d)) := by
    unfold int4 faceInt3
    refine intervalIntegral.integral_congr fun a _ => ?_
    dsimp only
    have hbc_int : Continuous (fun p : ℝ × ℝ => ∫ d in (-1 : ℝ)..1, dV 1 (mk4 a p.1 p.2 d)) :=
      continuous_faceInt_inner ((hdV_cont 1).comp
        (continuous_mk4 continuous_const (continuous_fst.comp continuous_fst)
          (continuous_snd.comp continuous_fst) continuous_snd))
    rw [intervalIntegral_swap_of_continuous hbc_int]
    refine intervalIntegral.integral_congr fun c _ => ?_
    have hbd : Continuous (fun p : ℝ × ℝ => dV 1 (mk4 a p.1 c p.2)) :=
      (hdV_cont 1).comp (continuous_mk4 continuous_const continuous_fst continuous_const continuous_snd)
    rw [intervalIntegral_swap_of_continuous hbd]
    refine intervalIntegral.integral_congr fun d _ => ?_
    have hc : Continuous (fun b => dV 1 (mk4 a b c d)) :=
      (hdV_cont 1).comp (continuous_mk4 continuous_const continuous_id continuous_const continuous_const)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun b => V 1 (mk4 a b c d)) (fun b _ => ?_) (hc.intervalIntegrable (-1) 1)
    simpa [upd_mk4_1, mk4_ofLp_1] using hderiv 1 (mk4 a b c d)
  have h0 : int4 (fun a b c d => dV 0 (mk4 a b c d)) =
      faceInt3 (fun b c d => V 0 (mk4 1 b c d) - V 0 (mk4 (-1) b c d)) := by
    unfold int4 faceInt3
    dsimp only
    have hab_int : Continuous (fun p : ℝ × ℝ =>
        ∫ c in (-1 : ℝ)..1, ∫ d in (-1 : ℝ)..1, dV 0 (mk4 p.1 p.2 c d)) :=
      continuous_faceInt_inner (continuous_faceInt_inner (hmk_cont 0))
    rw [intervalIntegral_swap_of_continuous hab_int]
    refine intervalIntegral.integral_congr fun b _ => ?_
    have hac_int : Continuous (fun p : ℝ × ℝ => ∫ d in (-1 : ℝ)..1, dV 0 (mk4 p.1 b p.2 d)) :=
      continuous_faceInt_inner ((hdV_cont 0).comp
        (continuous_mk4 (continuous_fst.comp continuous_fst) continuous_const
          (continuous_snd.comp continuous_fst) continuous_snd))
    rw [intervalIntegral_swap_of_continuous hac_int]
    refine intervalIntegral.integral_congr fun c _ => ?_
    have had : Continuous (fun p : ℝ × ℝ => dV 0 (mk4 p.1 b c p.2)) :=
      (hdV_cont 0).comp (continuous_mk4 continuous_fst continuous_const continuous_const continuous_snd)
    rw [intervalIntegral_swap_of_continuous had]
    refine intervalIntegral.integral_congr fun d _ => ?_
    have hc : Continuous (fun a => dV 0 (mk4 a b c d)) :=
      (hdV_cont 0).comp (continuous_mk4 continuous_id continuous_const continuous_const continuous_const)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun a => V 0 (mk4 a b c d)) (fun a _ => ?_) (hc.intervalIntegrable (-1) 1)
    simpa [upd_mk4_0, mk4_ofLp_0] using hderiv 0 (mk4 a b c d)
  unfold cubeFlux
  rw [← h0, ← h1, ← h2, ← h3, ← int4_add (hmk_cont 0) (hmk_cont 1),
    ← int4_add ((hmk_cont 0).add (hmk_cont 1)) (hmk_cont 2),
    ← int4_add (((hmk_cont 0).add (hmk_cont 1)).add (hmk_cont 2)) (hmk_cont 3)]
  have hzero : (fun a b c d =>
      dV 0 (mk4 a b c d) + dV 1 (mk4 a b c d) + dV 2 (mk4 a b c d) + dV 3 (mk4 a b c d)) =
      fun _ _ _ _ => (0 : ℝ) := by
    funext a b c d; exact hdiv (mk4 a b c d)
  rw [hzero, int4_zero]

private lemma norm_mk4_ge_one_of_coord_pm_one {a b c d : ℝ}
    (h : |a| = 1 ∨ |b| = 1 ∨ |c| = 1 ∨ |d| = 1) : (7 / 8 : ℝ) < ‖mk4 a b c d‖ := by
  have hsq : ‖mk4 a b c d‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [mk4, Real.norm_eq_abs, sq_abs]
  have hge1 : 1 ≤ ‖mk4 a b c d‖ ^ 2 := by
    rw [hsq]
    rcases h with ha | hb | hc | hd
    · have : a ^ 2 = 1 := by rw [← sq_abs, ha, one_pow]
      nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    · have : b ^ 2 = 1 := by rw [← sq_abs, hb, one_pow]
      nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
    · have : c ^ 2 = 1 := by rw [← sq_abs, hc, one_pow]
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
    · have : d ^ 2 = 1 := by rw [← sq_abs, hd, one_pow]
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  nlinarith [norm_nonneg (mk4 a b c d)]

private lemma cubeFlux_eq_zero_of_curl_diff
    {W : Fin 4 → Euc4 → ℝ}
    {U : Fin 4 → Fin 4 → Euc4 → ℝ}
    {dU : Fin 4 → Fin 4 → Fin 4 → Euc4 → ℝ}
    (hU_skew : ∀ (k m : Fin 4) (x : Euc4), (7 / 8 : ℝ) < ‖x‖ → U k m x = -U m k x)
    (hdU_cont : ∀ (m k l : Fin 4), ContinuousOn (dU m k l) {x : Euc4 | (7 / 8 : ℝ) < ‖x‖})
    (hdU_deriv : ∀ (k m : Fin 4) (x : Euc4), (7 / 8 : ℝ) < ‖x‖ →
      HasDerivAt (fun s => U k m (upd x m s)) (dU m k m x) (x.ofLp m))
    (hW0 : ∀ x : Euc4, (7 / 8 : ℝ) < ‖x‖ → W 0 x = -(dU 1 0 1 x + dU 2 0 2 x + dU 3 0 3 x))
    (hW1 : ∀ x : Euc4, (7 / 8 : ℝ) < ‖x‖ → W 1 x = -(dU 0 1 0 x + dU 2 1 2 x + dU 3 1 3 x))
    (hW2 : ∀ x : Euc4, (7 / 8 : ℝ) < ‖x‖ → W 2 x = -(dU 0 2 0 x + dU 1 2 1 x + dU 3 2 3 x))
    (hW3 : ∀ x : Euc4, (7 / 8 : ℝ) < ‖x‖ → W 3 x = -(dU 0 3 0 x + dU 1 3 1 x + dU 2 3 2 x)) :
    cubeFlux W = 0 := by
  let Ω : Set Euc4 := {x : Euc4 | (7 / 8 : ℝ) < ‖x‖}
  have hmem0 : ∀ s b c d, |s| = 1 → mk4 s b c d ∈ Ω :=
    fun _ _ _ _ hs => norm_mk4_ge_one_of_coord_pm_one (Or.inl hs)
  have hmem1 : ∀ a s c d, |s| = 1 → mk4 a s c d ∈ Ω :=
    fun _ _ _ _ hs => norm_mk4_ge_one_of_coord_pm_one (Or.inr (Or.inl hs))
  have hmem2 : ∀ a b s d, |s| = 1 → mk4 a b s d ∈ Ω :=
    fun _ _ _ _ hs => norm_mk4_ge_one_of_coord_pm_one (Or.inr (Or.inr (Or.inl hs)))
  have hmem3 : ∀ a b c s, |s| = 1 → mk4 a b c s ∈ Ω :=
    fun _ _ _ _ hs => norm_mk4_ge_one_of_coord_pm_one (Or.inr (Or.inr (Or.inr hs)))
  have hc0 : ∀ m k l (s : ℝ), |s| = 1 →
      Continuous (fun p : (ℝ × ℝ) × ℝ => dU m k l (mk4 s p.1.1 p.1.2 p.2)) :=
    fun m k l s hs => (hdU_cont m k l).comp_continuous
      (continuous_mk4 continuous_const (continuous_fst.comp continuous_fst)
        (continuous_snd.comp continuous_fst) continuous_snd) (fun p => hmem0 s p.1.1 p.1.2 p.2 hs)
  have hc1 : ∀ m k l (s : ℝ), |s| = 1 →
      Continuous (fun p : (ℝ × ℝ) × ℝ => dU m k l (mk4 p.1.1 s p.1.2 p.2)) :=
    fun m k l s hs => (hdU_cont m k l).comp_continuous
      (continuous_mk4 (continuous_fst.comp continuous_fst) continuous_const
        (continuous_snd.comp continuous_fst) continuous_snd) (fun p => hmem1 p.1.1 s p.1.2 p.2 hs)
  have hc2 : ∀ m k l (s : ℝ), |s| = 1 →
      Continuous (fun p : (ℝ × ℝ) × ℝ => dU m k l (mk4 p.1.1 p.1.2 s p.2)) :=
    fun m k l s hs => (hdU_cont m k l).comp_continuous
      (continuous_mk4 (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
        continuous_const continuous_snd) (fun p => hmem2 p.1.1 p.1.2 s p.2 hs)
  have hc3 : ∀ m k l (s : ℝ), |s| = 1 →
      Continuous (fun p : (ℝ × ℝ) × ℝ => dU m k l (mk4 p.1.1 p.1.2 p.2 s)) :=
    fun m k l s hs => (hdU_cont m k l).comp_continuous
      (continuous_mk4 (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
        continuous_snd continuous_const) (fun p => hmem3 p.1.1 p.1.2 p.2 s hs)
  have hp1 : |(1 : ℝ)| = 1 := by norm_num
  have hm1 : |(-1 : ℝ)| = 1 := by norm_num
  have hd0 : ∀ k a b c d, mk4 a b c d ∈ Ω →
      HasDerivAt (fun s => U k 0 (mk4 s b c d)) (dU 0 k 0 (mk4 a b c d)) a := fun k a b c d h => by
    simpa [upd_mk4_0, mk4_ofLp_0] using hdU_deriv k 0 (mk4 a b c d) h
  have hd1 : ∀ k a b c d, mk4 a b c d ∈ Ω →
      HasDerivAt (fun s => U k 1 (mk4 a s c d)) (dU 1 k 1 (mk4 a b c d)) b := fun k a b c d h => by
    simpa [upd_mk4_1, mk4_ofLp_1] using hdU_deriv k 1 (mk4 a b c d) h
  have hd2 : ∀ k a b c d, mk4 a b c d ∈ Ω →
      HasDerivAt (fun s => U k 2 (mk4 a b s d)) (dU 2 k 2 (mk4 a b c d)) c := fun k a b c d h => by
    simpa [upd_mk4_2, mk4_ofLp_2] using hdU_deriv k 2 (mk4 a b c d) h
  have hd3 : ∀ k a b c d, mk4 a b c d ∈ Ω →
      HasDerivAt (fun s => U k 3 (mk4 a b c s)) (dU 3 k 3 (mk4 a b c d)) d := fun k a b c d h => by
    simpa [upd_mk4_3, mk4_ofLp_3] using hdU_deriv k 3 (mk4 a b c d) h
  -- The 6 canonical 2-face double integrals
  let E01 : ℝ := edgeInt2 fun c d =>
    (U 0 1 (mk4 1 1 c d) - U 0 1 (mk4 (-1) 1 c d)) -
      (U 0 1 (mk4 1 (-1) c d) - U 0 1 (mk4 (-1) (-1) c d))
  let E02 : ℝ := edgeInt2 fun b d =>
    (U 0 2 (mk4 1 b 1 d) - U 0 2 (mk4 (-1) b 1 d)) -
      (U 0 2 (mk4 1 b (-1) d) - U 0 2 (mk4 (-1) b (-1) d))
  let E03 : ℝ := edgeInt2 fun b c =>
    (U 0 3 (mk4 1 b c 1) - U 0 3 (mk4 (-1) b c 1)) -
      (U 0 3 (mk4 1 b c (-1)) - U 0 3 (mk4 (-1) b c (-1)))
  let E12 : ℝ := edgeInt2 fun a d =>
    (U 1 2 (mk4 a 1 1 d) - U 1 2 (mk4 a (-1) 1 d)) -
      (U 1 2 (mk4 a 1 (-1) d) - U 1 2 (mk4 a (-1) (-1) d))
  let E13 : ℝ := edgeInt2 fun a c =>
    (U 1 3 (mk4 a 1 c 1) - U 1 3 (mk4 a (-1) c 1)) -
      (U 1 3 (mk4 a 1 c (-1)) - U 1 3 (mk4 a (-1) c (-1)))
  let E23 : ℝ := edgeInt2 fun a b =>
    (U 2 3 (mk4 a b 1 1) - U 2 3 (mk4 a b (-1) 1)) -
      (U 2 3 (mk4 a b 1 (-1)) - U 2 3 (mk4 a b (-1) (-1)))
  -- Face k = 0
  have hF0 : faceInt3 (fun b c d => W 0 (mk4 1 b c d) - W 0 (mk4 (-1) b c d)) =
      -(E01 + E02 + E03) := by
    have heq : (fun b c d => W 0 (mk4 1 b c d) - W 0 (mk4 (-1) b c d)) =
        fun b c d =>
          -((dU 1 0 1 (mk4 1 b c d) - dU 1 0 1 (mk4 (-1) b c d)) +
            (dU 2 0 2 (mk4 1 b c d) - dU 2 0 2 (mk4 (-1) b c d)) +
            (dU 3 0 3 (mk4 1 b c d) - dU 3 0 3 (mk4 (-1) b c d))) := by
      funext b c d
      rw [hW0 _ (hmem0 1 b c d hp1), hW0 _ (hmem0 (-1) b c d hm1)]
      ring
    rw [heq, faceInt3_neg,
      faceInt3_add (((hc0 1 0 1 1 hp1).sub (hc0 1 0 1 (-1) hm1)).add
        ((hc0 2 0 2 1 hp1).sub (hc0 2 0 2 (-1) hm1)))
        ((hc0 3 0 3 1 hp1).sub (hc0 3 0 3 (-1) hm1)),
      faceInt3_add ((hc0 1 0 1 1 hp1).sub (hc0 1 0 1 (-1) hm1))
        ((hc0 2 0 2 1 hp1).sub (hc0 2 0 2 (-1) hm1))]
    have h01 : faceInt3 (fun b c d => dU 1 0 1 (mk4 1 b c d) - dU 1 0 1 (mk4 (-1) b c d)) = E01 :=
      faceInt3_ftc_0 (G := fun b c d => U 0 1 (mk4 1 b c d) - U 0 1 (mk4 (-1) b c d))
        ((hc0 1 0 1 1 hp1).sub (hc0 1 0 1 (-1) hm1)) fun b c d =>
        (hd1 0 1 b c d (hmem0 1 b c d hp1)).sub (hd1 0 (-1) b c d (hmem0 (-1) b c d hm1))
    have h02 : faceInt3 (fun b c d => dU 2 0 2 (mk4 1 b c d) - dU 2 0 2 (mk4 (-1) b c d)) = E02 :=
      faceInt3_ftc_1 (G := fun b c d => U 0 2 (mk4 1 b c d) - U 0 2 (mk4 (-1) b c d))
        ((hc0 2 0 2 1 hp1).sub (hc0 2 0 2 (-1) hm1)) fun b c d =>
        (hd2 0 1 b c d (hmem0 1 b c d hp1)).sub (hd2 0 (-1) b c d (hmem0 (-1) b c d hm1))
    have h03 : faceInt3 (fun b c d => dU 3 0 3 (mk4 1 b c d) - dU 3 0 3 (mk4 (-1) b c d)) = E03 :=
      faceInt3_ftc_2 (G := fun b c d => U 0 3 (mk4 1 b c d) - U 0 3 (mk4 (-1) b c d))
        ((hc0 3 0 3 1 hp1).sub (hc0 3 0 3 (-1) hm1)) fun b c d =>
        (hd3 0 1 b c d (hmem0 1 b c d hp1)).sub (hd3 0 (-1) b c d (hmem0 (-1) b c d hm1))
    rw [h01, h02, h03]
  -- Face k = 1
  have hF1 : faceInt3 (fun a c d => W 1 (mk4 a 1 c d) - W 1 (mk4 a (-1) c d)) =
      -(-E01 + E12 + E13) := by
    have heq : (fun a c d => W 1 (mk4 a 1 c d) - W 1 (mk4 a (-1) c d)) =
        fun a c d =>
          -((dU 0 1 0 (mk4 a 1 c d) - dU 0 1 0 (mk4 a (-1) c d)) +
            (dU 2 1 2 (mk4 a 1 c d) - dU 2 1 2 (mk4 a (-1) c d)) +
            (dU 3 1 3 (mk4 a 1 c d) - dU 3 1 3 (mk4 a (-1) c d))) := by
      funext a c d
      rw [hW1 _ (hmem1 a 1 c d hp1), hW1 _ (hmem1 a (-1) c d hm1)]
      ring
    rw [heq, faceInt3_neg,
      faceInt3_add (((hc1 0 1 0 1 hp1).sub (hc1 0 1 0 (-1) hm1)).add
        ((hc1 2 1 2 1 hp1).sub (hc1 2 1 2 (-1) hm1)))
        ((hc1 3 1 3 1 hp1).sub (hc1 3 1 3 (-1) hm1)),
      faceInt3_add ((hc1 0 1 0 1 hp1).sub (hc1 0 1 0 (-1) hm1))
        ((hc1 2 1 2 1 hp1).sub (hc1 2 1 2 (-1) hm1))]
    have h10 : faceInt3 (fun a c d => dU 0 1 0 (mk4 a 1 c d) - dU 0 1 0 (mk4 a (-1) c d)) = -E01 := by
      rw [faceInt3_ftc_0 (G := fun a c d => U 1 0 (mk4 a 1 c d) - U 1 0 (mk4 a (-1) c d))
        ((hc1 0 1 0 1 hp1).sub (hc1 0 1 0 (-1) hm1)) fun a c d =>
        (hd0 1 a 1 c d (hmem1 a 1 c d hp1)).sub (hd0 1 a (-1) c d (hmem1 a (-1) c d hm1))]
      dsimp only [E01, edgeInt2]
      simp_rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun c _ => intervalIntegral.integral_congr fun d _ => ?_
      rw [hU_skew 1 0 _ (hmem1 1 1 c d hp1), hU_skew 1 0 _ (hmem1 (-1) 1 c d hp1),
        hU_skew 1 0 _ (hmem1 1 (-1) c d hm1), hU_skew 1 0 _ (hmem1 (-1) (-1) c d hm1)]
      ring
    have h12 : faceInt3 (fun a c d => dU 2 1 2 (mk4 a 1 c d) - dU 2 1 2 (mk4 a (-1) c d)) = E12 :=
      faceInt3_ftc_1 (G := fun a c d => U 1 2 (mk4 a 1 c d) - U 1 2 (mk4 a (-1) c d))
        ((hc1 2 1 2 1 hp1).sub (hc1 2 1 2 (-1) hm1)) fun a c d =>
        (hd2 1 a 1 c d (hmem1 a 1 c d hp1)).sub (hd2 1 a (-1) c d (hmem1 a (-1) c d hm1))
    have h13 : faceInt3 (fun a c d => dU 3 1 3 (mk4 a 1 c d) - dU 3 1 3 (mk4 a (-1) c d)) = E13 :=
      faceInt3_ftc_2 (G := fun a c d => U 1 3 (mk4 a 1 c d) - U 1 3 (mk4 a (-1) c d))
        ((hc1 3 1 3 1 hp1).sub (hc1 3 1 3 (-1) hm1)) fun a c d =>
        (hd3 1 a 1 c d (hmem1 a 1 c d hp1)).sub (hd3 1 a (-1) c d (hmem1 a (-1) c d hm1))
    rw [h10, h12, h13]
  -- Face k = 2
  have hF2 : faceInt3 (fun a b d => W 2 (mk4 a b 1 d) - W 2 (mk4 a b (-1) d)) =
      -(-E02 - E12 + E23) := by
    have heq : (fun a b d => W 2 (mk4 a b 1 d) - W 2 (mk4 a b (-1) d)) =
        fun a b d =>
          -((dU 0 2 0 (mk4 a b 1 d) - dU 0 2 0 (mk4 a b (-1) d)) +
            (dU 1 2 1 (mk4 a b 1 d) - dU 1 2 1 (mk4 a b (-1) d)) +
            (dU 3 2 3 (mk4 a b 1 d) - dU 3 2 3 (mk4 a b (-1) d))) := by
      funext a b d
      rw [hW2 _ (hmem2 a b 1 d hp1), hW2 _ (hmem2 a b (-1) d hm1)]
      ring
    rw [heq, faceInt3_neg,
      faceInt3_add (((hc2 0 2 0 1 hp1).sub (hc2 0 2 0 (-1) hm1)).add
        ((hc2 1 2 1 1 hp1).sub (hc2 1 2 1 (-1) hm1)))
        ((hc2 3 2 3 1 hp1).sub (hc2 3 2 3 (-1) hm1)),
      faceInt3_add ((hc2 0 2 0 1 hp1).sub (hc2 0 2 0 (-1) hm1))
        ((hc2 1 2 1 1 hp1).sub (hc2 1 2 1 (-1) hm1))]
    have h20 : faceInt3 (fun a b d => dU 0 2 0 (mk4 a b 1 d) - dU 0 2 0 (mk4 a b (-1) d)) = -E02 := by
      rw [faceInt3_ftc_0 (G := fun a b d => U 2 0 (mk4 a b 1 d) - U 2 0 (mk4 a b (-1) d))
        ((hc2 0 2 0 1 hp1).sub (hc2 0 2 0 (-1) hm1)) fun a b d =>
        (hd0 2 a b 1 d (hmem2 a b 1 d hp1)).sub (hd0 2 a b (-1) d (hmem2 a b (-1) d hm1))]
      dsimp only [E02, edgeInt2]
      simp_rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun b _ => intervalIntegral.integral_congr fun d _ => ?_
      rw [hU_skew 2 0 _ (hmem2 1 b 1 d hp1), hU_skew 2 0 _ (hmem2 (-1) b 1 d hp1),
        hU_skew 2 0 _ (hmem2 1 b (-1) d hm1), hU_skew 2 0 _ (hmem2 (-1) b (-1) d hm1)]
      ring
    have h21 : faceInt3 (fun a b d => dU 1 2 1 (mk4 a b 1 d) - dU 1 2 1 (mk4 a b (-1) d)) = -E12 := by
      rw [faceInt3_ftc_1 (G := fun a b d => U 2 1 (mk4 a b 1 d) - U 2 1 (mk4 a b (-1) d))
        ((hc2 1 2 1 1 hp1).sub (hc2 1 2 1 (-1) hm1)) fun a b d =>
        (hd1 2 a b 1 d (hmem2 a b 1 d hp1)).sub (hd1 2 a b (-1) d (hmem2 a b (-1) d hm1))]
      dsimp only [E12, edgeInt2]
      simp_rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun a _ => intervalIntegral.integral_congr fun d _ => ?_
      rw [hU_skew 2 1 _ (hmem2 a 1 1 d hp1), hU_skew 2 1 _ (hmem2 a (-1) 1 d hp1),
        hU_skew 2 1 _ (hmem2 a 1 (-1) d hm1), hU_skew 2 1 _ (hmem2 a (-1) (-1) d hm1)]
      ring
    have h23 : faceInt3 (fun a b d => dU 3 2 3 (mk4 a b 1 d) - dU 3 2 3 (mk4 a b (-1) d)) = E23 :=
      faceInt3_ftc_2 (G := fun a b d => U 2 3 (mk4 a b 1 d) - U 2 3 (mk4 a b (-1) d))
        ((hc2 3 2 3 1 hp1).sub (hc2 3 2 3 (-1) hm1)) fun a b d =>
        (hd3 2 a b 1 d (hmem2 a b 1 d hp1)).sub (hd3 2 a b (-1) d (hmem2 a b (-1) d hm1))
    rw [h20, h21, h23]
    ring
  -- Face k = 3
  have hF3 : faceInt3 (fun a b c => W 3 (mk4 a b c 1) - W 3 (mk4 a b c (-1))) =
      -(-E03 - E13 - E23) := by
    have heq : (fun a b c => W 3 (mk4 a b c 1) - W 3 (mk4 a b c (-1))) =
        fun a b c =>
          -((dU 0 3 0 (mk4 a b c 1) - dU 0 3 0 (mk4 a b c (-1))) +
            (dU 1 3 1 (mk4 a b c 1) - dU 1 3 1 (mk4 a b c (-1))) +
            (dU 2 3 2 (mk4 a b c 1) - dU 2 3 2 (mk4 a b c (-1)))) := by
      funext a b c
      rw [hW3 _ (hmem3 a b c 1 hp1), hW3 _ (hmem3 a b c (-1) hm1)]
      ring
    rw [heq, faceInt3_neg,
      faceInt3_add (((hc3 0 3 0 1 hp1).sub (hc3 0 3 0 (-1) hm1)).add
        ((hc3 1 3 1 1 hp1).sub (hc3 1 3 1 (-1) hm1)))
        ((hc3 2 3 2 1 hp1).sub (hc3 2 3 2 (-1) hm1)),
      faceInt3_add ((hc3 0 3 0 1 hp1).sub (hc3 0 3 0 (-1) hm1))
        ((hc3 1 3 1 1 hp1).sub (hc3 1 3 1 (-1) hm1))]
    have h30 : faceInt3 (fun a b c => dU 0 3 0 (mk4 a b c 1) - dU 0 3 0 (mk4 a b c (-1))) = -E03 := by
      rw [faceInt3_ftc_0 (G := fun a b c => U 3 0 (mk4 a b c 1) - U 3 0 (mk4 a b c (-1)))
        ((hc3 0 3 0 1 hp1).sub (hc3 0 3 0 (-1) hm1)) fun a b c =>
        (hd0 3 a b c 1 (hmem3 a b c 1 hp1)).sub (hd0 3 a b c (-1) (hmem3 a b c (-1) hm1))]
      dsimp only [E03, edgeInt2]
      simp_rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun b _ => intervalIntegral.integral_congr fun c _ => ?_
      rw [hU_skew 3 0 _ (hmem3 1 b c 1 hp1), hU_skew 3 0 _ (hmem3 (-1) b c 1 hp1),
        hU_skew 3 0 _ (hmem3 1 b c (-1) hm1), hU_skew 3 0 _ (hmem3 (-1) b c (-1) hm1)]
      ring
    have h31 : faceInt3 (fun a b c => dU 1 3 1 (mk4 a b c 1) - dU 1 3 1 (mk4 a b c (-1))) = -E13 := by
      rw [faceInt3_ftc_1 (G := fun a b c => U 3 1 (mk4 a b c 1) - U 3 1 (mk4 a b c (-1)))
        ((hc3 1 3 1 1 hp1).sub (hc3 1 3 1 (-1) hm1)) fun a b c =>
        (hd1 3 a b c 1 (hmem3 a b c 1 hp1)).sub (hd1 3 a b c (-1) (hmem3 a b c (-1) hm1))]
      dsimp only [E13, edgeInt2]
      simp_rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun a _ => intervalIntegral.integral_congr fun c _ => ?_
      rw [hU_skew 3 1 _ (hmem3 a 1 c 1 hp1), hU_skew 3 1 _ (hmem3 a (-1) c 1 hp1),
        hU_skew 3 1 _ (hmem3 a 1 c (-1) hm1), hU_skew 3 1 _ (hmem3 a (-1) c (-1) hm1)]
      ring
    have h32 : faceInt3 (fun a b c => dU 2 3 2 (mk4 a b c 1) - dU 2 3 2 (mk4 a b c (-1))) = -E23 := by
      rw [faceInt3_ftc_2 (G := fun a b c => U 3 2 (mk4 a b c 1) - U 3 2 (mk4 a b c (-1)))
        ((hc3 2 3 2 1 hp1).sub (hc3 2 3 2 (-1) hm1)) fun a b c =>
        (hd2 3 a b c 1 (hmem3 a b c 1 hp1)).sub (hd2 3 a b c (-1) (hmem3 a b c (-1) hm1))]
      dsimp only [E23, edgeInt2]
      simp_rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun a _ => intervalIntegral.integral_congr fun b _ => ?_
      rw [hU_skew 3 2 _ (hmem3 a b 1 1 hp1), hU_skew 3 2 _ (hmem3 a b (-1) 1 hp1),
        hU_skew 3 2 _ (hmem3 a b 1 (-1) hm1), hU_skew 3 2 _ (hmem3 a b (-1) (-1) hm1)]
      ring
    rw [h30, h31, h32]
    ring
  unfold cubeFlux
  rw [hF0, hF1, hF2, hF3]
  ring

end CalcAndCube

/-! ### Section 2: Homogeneous Hopf Map, Explicit Contact Form `α₀`, and `cubeFlux V₀ > 0` -/

section HopfModel

private noncomputable def r2 (x : Euc4) : ℝ :=
  x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 + x.ofLp 3 ^ 2

private lemma r2_eq_norm_sq (x : Euc4) : r2 x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [r2, Real.norm_eq_abs, sq_abs]

private lemma r2_pos {x : Euc4} (hx : x ≠ 0) : 0 < r2 x := by
  rw [r2_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hx)

private lemma contDiff_r2 : ContDiff ℝ ∞ r2 := by
  unfold r2
  exact (((((coord4 0).contDiff.pow 2).add ((coord4 1).contDiff.pow 2)).add
    ((coord4 2).contDiff.pow 2)).add ((coord4 3).contDiff.pow 2))

private noncomputable def hopfNum (x : Euc4) : Euc3 :=
  mk3 (2 * (x.ofLp 0 * x.ofLp 2 + x.ofLp 1 * x.ofLp 3))
      (2 * (x.ofLp 1 * x.ofLp 2 - x.ofLp 0 * x.ofLp 3))
      (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - x.ofLp 2 ^ 2 - x.ofLp 3 ^ 2)

private lemma contDiff_hopfNum : ContDiff ℝ ∞ hopfNum := by
  unfold hopfNum
  refine contDiff_mk3 ?_ ?_ ?_
  · exact contDiff_const.mul
      (((coord4 0).contDiff.mul (coord4 2).contDiff).add
        ((coord4 1).contDiff.mul (coord4 3).contDiff))
  · exact contDiff_const.mul
      (((coord4 1).contDiff.mul (coord4 2).contDiff).sub
        ((coord4 0).contDiff.mul (coord4 3).contDiff))
  · exact ((((coord4 0).contDiff.pow 2).add ((coord4 1).contDiff.pow 2)).sub
      ((coord4 2).contDiff.pow 2)).sub ((coord4 3).contDiff.pow 2)

private lemma norm_hopfNum (x : Euc4) : ‖hopfNum x‖ = r2 x := by
  have hsq : ‖hopfNum x‖ ^ 2 = (r2 x) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [hopfNum, mk3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, r2]
    ring
  have hr2_nn : 0 ≤ r2 x := by rw [r2_eq_norm_sq]; positivity
  nlinarith [norm_nonneg (hopfNum x)]

private noncomputable def hopfHomog (x : Euc4) : Euc3 := (r2 x)⁻¹ • hopfNum x

private lemma norm_hopfHomog {x : Euc4} (hx : x ≠ 0) : ‖hopfHomog x‖ = 1 := by
  have hr : 0 < r2 x := r2_pos hx
  dsimp only [hopfHomog]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, norm_hopfNum, inv_mul_cancel₀ hr.ne']

private lemma hopfHomog_eq_hopfMap (x : Metric.sphere (0 : Euc4) 1) :
    hopfHomog x.1 = (hopfMap x).1 := by
  have hx : ‖x.1‖ = 1 := by
    have h := x.2
    rw [Metric.mem_sphere, dist_zero_right] at h
    exact h
  have hr : r2 x.1 = 1 := by rw [r2_eq_norm_sq, hx, one_pow]
  dsimp only [hopfHomog]
  rw [hr, inv_one, one_smul]
  rfl

private lemma contDiffAt_hopfHomog {x : Euc4} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ hopfHomog x :=
  (contDiff_r2.contDiffAt.inv (r2_pos hx).ne').smul contDiff_hopfNum.contDiffAt

private noncomputable def dHopfNum (i : Fin 4) (x : Euc4) : Euc3 :=
  match i with
  | 0 => mk3 (2 * x.ofLp 2) (-2 * x.ofLp 3) (2 * x.ofLp 0)
  | 1 => mk3 (2 * x.ofLp 3) (2 * x.ofLp 2) (2 * x.ofLp 1)
  | 2 => mk3 (2 * x.ofLp 0) (2 * x.ofLp 1) (-2 * x.ofLp 2)
  | 3 => mk3 (2 * x.ofLp 1) (-2 * x.ofLp 0) (-2 * x.ofLp 3)

private lemma pderiv_hopfNum (i : Fin 4) (x : Euc4) :
    pderiv i hopfNum x = dHopfNum i x := by
  have hdiff : DifferentiableAt ℝ hopfNum x := contDiff_hopfNum.differentiable (by simp) x
  ext a
  rw [pderiv_ofLp hdiff i a]
  have hdc : DifferentiableAt ℝ (fun y => (hopfNum y).ofLp a) x :=
    (coord3 a).differentiableAt.comp x hdiff
  refine pderiv_eq_of_hasDerivAt hdc ?_
  clear hdc hdiff
  revert i a
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
    simp only [hopfNum, dHopfNum, mk3_ofLp_0, mk3_ofLp_1, mk3_ofLp_2, upd_ofLp, Fin.reduceEq,
      ↓reduceIte]
  · exact ((((hasDerivAt_id (x.ofLp 0)).mul_const (x.ofLp 2)).add
      (hasDerivAt_const _ _)).const_mul 2).congr_deriv (by ring)
  · exact (((hasDerivAt_const _ _).sub
      ((hasDerivAt_id (x.ofLp 0)).mul_const (x.ofLp 3))).const_mul 2).congr_deriv (by ring)
  · exact (((((hasDerivAt_pow 2 (x.ofLp 0)).add (hasDerivAt_const _ _)).sub
      (hasDerivAt_const _ _)).sub (hasDerivAt_const _ _))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  · exact (((hasDerivAt_const _ _).add
      ((hasDerivAt_id (x.ofLp 1)).mul_const (x.ofLp 3))).const_mul 2).congr_deriv (by ring)
  · exact ((((hasDerivAt_id (x.ofLp 1)).mul_const (x.ofLp 2)).sub
      (hasDerivAt_const _ _)).const_mul 2).congr_deriv (by ring)
  · exact (((((hasDerivAt_const _ _).add (hasDerivAt_pow 2 (x.ofLp 1))).sub
      (hasDerivAt_const _ _)).sub (hasDerivAt_const _ _))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  · exact ((((hasDerivAt_id (x.ofLp 2)).const_mul (x.ofLp 0)).add
      (hasDerivAt_const _ _)).const_mul 2).congr_deriv (by ring)
  · exact ((((hasDerivAt_id (x.ofLp 2)).const_mul (x.ofLp 1)).sub
      (hasDerivAt_const _ _)).const_mul 2).congr_deriv (by ring)
  · exact (((((hasDerivAt_const _ _).add (hasDerivAt_const _ _)).sub
      (hasDerivAt_pow 2 (x.ofLp 2))).sub (hasDerivAt_const _ _))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  · exact (((hasDerivAt_const _ _).add
      ((hasDerivAt_id (x.ofLp 3)).const_mul (x.ofLp 1))).const_mul 2).congr_deriv (by ring)
  · exact (((hasDerivAt_const _ _).sub
      ((hasDerivAt_id (x.ofLp 3)).const_mul (x.ofLp 0))).const_mul 2).congr_deriv (by ring)
  · exact (((((hasDerivAt_const _ _).add (hasDerivAt_const _ _)).sub
      (hasDerivAt_const _ _)).sub (hasDerivAt_pow 2 (x.ofLp 3)))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)

private lemma pderiv_r2 (i : Fin 4) (x : Euc4) : pderiv i r2 x = 2 * x.ofLp i := by
  have hdiff : DifferentiableAt ℝ r2 x := contDiff_r2.differentiable (by simp) x
  refine pderiv_eq_of_hasDerivAt hdiff ?_
  clear hdiff
  revert i
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp only [r2, upd_ofLp, Fin.reduceEq, ↓reduceIte]
  · simpa using hasDerivAt_pow 2 (x.ofLp 0)
  · simpa using hasDerivAt_pow 2 (x.ofLp 1)
  · simpa using hasDerivAt_pow 2 (x.ofLp 2)
  · simpa using hasDerivAt_pow 2 (x.ofLp 3)

private lemma pderiv_hopfHomog {x : Euc4} (hx : x ≠ 0) (i : Fin 4) :
    pderiv i hopfHomog x =
      (r2 x)⁻¹ • dHopfNum i x + (-(2 * x.ofLp i) / (r2 x) ^ 2) • hopfNum x := by
  have hr : r2 x ≠ 0 := (r2_pos hx).ne'
  have hdiff_h : DifferentiableAt ℝ hopfHomog x :=
    (contDiffAt_hopfHomog hx).differentiableAt (by simp)
  have hdiff_r2 : HasDerivAt (fun s => r2 (upd x i s)) (2 * x.ofLp i) (x.ofLp i) := by
    rw [← pderiv_r2 i x]
    exact hasDerivAt_comp_upd_self (contDiff_r2.differentiable (by simp) x)
  have hdiff_inv : HasDerivAt (fun s => (r2 (upd x i s))⁻¹)
      (-(2 * x.ofLp i) / (r2 x) ^ 2) (x.ofLp i) :=
    (hdiff_r2.inv (by rw [upd_self]; exact hr)).congr_deriv (by rw [upd_self])
  have hdiff_num : HasDerivAt (fun s => hopfNum (upd x i s)) (dHopfNum i x) (x.ofLp i) := by
    rw [← pderiv_hopfNum i x]
    exact hasDerivAt_comp_upd_self (contDiff_hopfNum.differentiable (by simp) x)
  have hsmul : HasDerivAt (fun s => hopfHomog (upd x i s))
      ((r2 x)⁻¹ • dHopfNum i x + (-(2 * x.ofLp i) / (r2 x) ^ 2) • hopfNum x) (x.ofLp i) := by
    dsimp only [hopfHomog]
    refine (hdiff_inv.smul hdiff_num).congr_deriv ?_
    rw [upd_self]
  exact pderiv_eq_of_hasDerivAt hdiff_h hsmul

private lemma det3_hopfHomog_eq {x : Euc4} (hx : x ≠ 0) (i j : Fin 4) :
    det3 (hopfHomog x) (pderiv i hopfHomog x) (pderiv j hopfHomog x) =
      (r2 x)⁻¹ ^ 3 * det3 (hopfNum x) (dHopfNum i x) (dHopfNum j x) := by
  rw [pderiv_hopfHomog hx i, pderiv_hopfHomog hx j]
  dsimp only [hopfHomog]
  simp only [det3_smul_left, det3_add_mid, det3_add_right, det3_smul_mid, det3_smul_right,
    det3_self_mid, det3_self_right]
  ring

private noncomputable def α₀ (j : Fin 4) : Euc4 → ℝ :=
  match j with
  | 0 => fun x => 2 * x.ofLp 1 / r2 x
  | 1 => fun x => -2 * x.ofLp 0 / r2 x
  | 2 => fun x => 2 * x.ofLp 3 / r2 x
  | 3 => fun x => -2 * x.ofLp 2 / r2 x

private lemma contDiffAt_α₀ {x : Euc4} (hx : x ≠ 0) (j : Fin 4) :
    ContDiffAt ℝ ∞ (α₀ j) x := by
  have hr : r2 x ≠ 0 := (r2_pos hx).ne'
  revert j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> dsimp only [α₀]
  · exact (contDiffAt_const.mul (coord4 1).contDiff.contDiffAt).div contDiff_r2.contDiffAt hr
  · exact (contDiffAt_const.mul (coord4 0).contDiff.contDiffAt).div contDiff_r2.contDiffAt hr
  · exact (contDiffAt_const.mul (coord4 3).contDiff.contDiffAt).div contDiff_r2.contDiffAt hr
  · exact (contDiffAt_const.mul (coord4 2).contDiff.contDiffAt).div contDiff_r2.contDiffAt hr

private noncomputable def α₀Num (j : Fin 4) : Euc4 → ℝ :=
  match j with
  | 0 => fun x => 2 * x.ofLp 1
  | 1 => fun x => -2 * x.ofLp 0
  | 2 => fun x => 2 * x.ofLp 3
  | 3 => fun x => -2 * x.ofLp 2

private noncomputable def dα₀Num (i j : Fin 4) : ℝ :=
  match i, j with
  | 1, 0 => 2
  | 0, 1 => -2
  | 3, 2 => 2
  | 2, 3 => -2
  | _, _ => 0

private lemma pderiv_α₀ {x : Euc4} (hx : x ≠ 0) (i j : Fin 4) :
    pderiv i (α₀ j) x = (dα₀Num i j * r2 x - α₀Num j x * (2 * x.ofLp i)) / (r2 x) ^ 2 := by
  have hr : r2 x ≠ 0 := (r2_pos hx).ne'
  have hdiff : DifferentiableAt ℝ (α₀ j) x := (contDiffAt_α₀ hx j).differentiableAt (by simp)
  have hdiff_r2 : HasDerivAt (fun s => r2 (upd x i s)) (2 * x.ofLp i) (x.ofLp i) := by
    rw [← pderiv_r2 i x]
    exact hasDerivAt_comp_upd_self (contDiff_r2.differentiable (by simp) x)
  have hdiff_num : HasDerivAt (fun s => α₀Num j (upd x i s)) (dα₀Num i j) (x.ofLp i) := by
    clear hr hdiff hdiff_r2
    revert i j
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp only [α₀Num, dα₀Num, upd_ofLp, Fin.reduceEq, ↓reduceIte]
    all_goals first
      | exact hasDerivAt_const _ _
      | exact ((hasDerivAt_id _).const_mul (2 : ℝ)).congr_deriv (by ring)
      | exact ((hasDerivAt_id _).const_mul (-2 : ℝ)).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun s => α₀ j (upd x i s))
      ((dα₀Num i j * r2 x - α₀Num j x * (2 * x.ofLp i)) / (r2 x) ^ 2) (x.ofLp i) := by
    have heq : (fun s => α₀ j (upd x i s)) = fun s => α₀Num j (upd x i s) / r2 (upd x i s) := by
      funext s; clear hr hdiff hdiff_r2 hdiff_num; revert j; refine fin4_cases rfl rfl rfl rfl
    rw [heq]
    exact (hdiff_num.div hdiff_r2 (by rw [upd_self]; exact hr)).congr_deriv (by rw [upd_self])
  exact pderiv_eq_of_hasDerivAt hdiff hdiv

private lemma dα₀_eq_ωh {x : Euc4} (hx : x ≠ 0) (i j : Fin 4) :
    pderiv i (α₀ j) x - pderiv j (α₀ i) x =
      det3 (hopfHomog x) (pderiv i hopfHomog x) (pderiv j hopfHomog x) := by
  have hr : r2 x ≠ 0 := (r2_pos hx).ne'
  rw [pderiv_α₀ hx i j, pderiv_α₀ hx j i, det3_hopfHomog_eq hx i j]
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp only [dα₀Num, α₀Num, det3, hopfNum, dHopfNum, mk3_ofLp_0, mk3_ofLp_1, mk3_ofLp_2] <;>
    field_simp [hr] <;> simp only [r2] <;> ring

private noncomputable def V₀ (k : Fin 4) (x : Euc4) : ℝ := 8 * x.ofLp k / (r2 x) ^ 2

private lemma V₀_eq_contact {x : Euc4} (hx : x ≠ 0) :
    let ωh := fun i j => det3 (hopfHomog x) (pderiv i hopfHomog x) (pderiv j hopfHomog x)
    (α₀ 1 x * ωh 2 3 - α₀ 2 x * ωh 1 3 + α₀ 3 x * ωh 1 2 = V₀ 0 x) ∧
    (-α₀ 0 x * ωh 2 3 + α₀ 2 x * ωh 0 3 - α₀ 3 x * ωh 0 2 = V₀ 1 x) ∧
    (α₀ 0 x * ωh 1 3 - α₀ 1 x * ωh 0 3 + α₀ 3 x * ωh 0 1 = V₀ 2 x) ∧
    (-α₀ 0 x * ωh 1 2 + α₀ 1 x * ωh 0 2 - α₀ 2 x * ωh 0 1 = V₀ 3 x) := by
  have hr : r2 x ≠ 0 := (r2_pos hx).ne'
  have hω : ∀ i j : Fin 4, det3 (hopfHomog x) (pderiv i hopfHomog x) (pderiv j hopfHomog x) =
      (dα₀Num i j * r2 x - α₀Num j x * (2 * x.ofLp i)) / (r2 x) ^ 2 -
        (dα₀Num j i * r2 x - α₀Num i x * (2 * x.ofLp j)) / (r2 x) ^ 2 := fun i j => by
    rw [← pderiv_α₀ hx i j, ← pderiv_α₀ hx j i, dα₀_eq_ωh hx i j]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [hω, α₀, V₀, dα₀Num, α₀Num] <;> field_simp [hr] <;> simp only [r2] <;> ring

private lemma faceInt3_pos_model :
    (8 : ℝ) ≤ faceInt3 (fun a b c => 16 / (1 + a ^ 2 + b ^ 2 + c ^ 2) ^ 2) := by
  have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      16 / (1 + p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2) ^ 2) := by
    refine continuous_const.div ?_ fun p => ?_
    · exact (((continuous_const.add ((continuous_fst.comp continuous_fst).pow 2)).add
        ((continuous_snd.comp continuous_fst).pow 2)).add (continuous_snd.pow 2)).pow 2
    · positivity
  have hge1 : ∀ a ∈ Set.Icc (-1 : ℝ) 1, ∀ b ∈ Set.Icc (-1 : ℝ) 1, ∀ c ∈ Set.Icc (-1 : ℝ) 1,
      (1 : ℝ) ≤ 16 / (1 + a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
    intro a ha b hb c hc
    have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
    have hb2 : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
    have hc2 : c ^ 2 ≤ 1 := by nlinarith [hc.1, hc.2]
    have hden_pos : 0 < (1 + a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos]
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hconst : (8 : ℝ) = faceInt3 (fun _ _ _ => (1 : ℝ)) := by
    unfold faceInt3
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hcont2 : Continuous (fun p : ℝ × ℝ =>
      ∫ c in (-1 : ℝ)..1, 16 / (1 + p.1 ^ 2 + p.2 ^ 2 + c ^ 2) ^ 2) :=
    continuous_faceInt_inner hcont
  have hcont1 : Continuous (fun a : ℝ =>
      ∫ b in (-1 : ℝ)..1, ∫ c in (-1 : ℝ)..1, 16 / (1 + a ^ 2 + b ^ 2 + c ^ 2) ^ 2) :=
    continuous_faceInt_inner hcont2
  rw [hconst]
  unfold faceInt3
  refine intervalIntegral.integral_mono_on hle (continuous_const.intervalIntegrable _ _)
    (hcont1.intervalIntegrable _ _) fun a ha => ?_
  refine intervalIntegral.integral_mono_on hle (continuous_const.intervalIntegrable _ _)
    ((hcont2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) fun b hb => ?_
  refine intervalIntegral.integral_mono_on hle (continuous_const.intervalIntegrable _ _)
    ((hcont.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)).intervalIntegrable _ _)
    fun c hc => hge1 a ha b hb c hc

private lemma cubeFlux_V₀_pos : 0 < cubeFlux V₀ := by
  have h0 : faceInt3 (fun b c d => V₀ 0 (mk4 1 b c d) - V₀ 0 (mk4 (-1) b c d)) =
      faceInt3 (fun b c d => 16 / (1 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2) := by
    congr 1; funext b c d; simp [V₀, r2, mk4_ofLp_0, mk4_ofLp_1, mk4_ofLp_2, mk4_ofLp_3]; ring
  have h1 : faceInt3 (fun a c d => V₀ 1 (mk4 a 1 c d) - V₀ 1 (mk4 a (-1) c d)) =
      faceInt3 (fun a c d => 16 / (1 + a ^ 2 + c ^ 2 + d ^ 2) ^ 2) := by
    congr 1; funext a c d; simp [V₀, r2, mk4_ofLp_0, mk4_ofLp_1, mk4_ofLp_2, mk4_ofLp_3]; ring
  have h2 : faceInt3 (fun a b d => V₀ 2 (mk4 a b 1 d) - V₀ 2 (mk4 a b (-1) d)) =
      faceInt3 (fun a b d => 16 / (1 + a ^ 2 + b ^ 2 + d ^ 2) ^ 2) := by
    congr 1; funext a b d; simp [V₀, r2, mk4_ofLp_0, mk4_ofLp_1, mk4_ofLp_2, mk4_ofLp_3]; ring
  have h3 : faceInt3 (fun a b c => V₀ 3 (mk4 a b c 1) - V₀ 3 (mk4 a b c (-1))) =
      faceInt3 (fun a b c => 16 / (1 + a ^ 2 + b ^ 2 + c ^ 2) ^ 2) := by
    congr 1; funext a b c; simp [V₀, r2, mk4_ofLp_0, mk4_ofLp_1, mk4_ofLp_2, mk4_ofLp_3]; ring
  unfold cubeFlux
  rw [h0, h1, h2, h3]
  linarith [faceInt3_pos_model]

end HopfModel

/-! ### Section 3: Smooth Extension `f : ℝ⁴ → S²` from a Null-Homotopy of `hopfMap` -/

section SmoothExtension

private lemma smooth_hopf_extension
    (H : unitInterval × Metric.sphere (0 : Euc4) 1 → Metric.sphere (0 : Euc3) 1)
    (c : Metric.sphere (0 : Euc3) 1)
    (hH_cont : Continuous H) (hH0 : ∀ x, H (0, x) = hopfMap x) (hH1 : ∀ x, H (1, x) = c) :
    ∃ f : Euc4 → Euc3,
      ContDiff ℝ ∞ f ∧
      (∀ x : Euc4, ‖f x‖ = 1) ∧
      (∀ x : Euc4, (7 / 8 : ℝ) ≤ ‖x‖ → f x = hopfHomog x) := by
  let τ : ℝ → unitInterval := fun s =>
    ⟨max 0 (min 1 (2 * s - 1 / 2)),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hτ_cont : Continuous τ :=
    Continuous.subtype_mk
      (continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const))) _
  have hτ_zero : ∀ s : ℝ, s ≤ 1 / 4 → τ s = 0 := by
    intro s hs
    apply Subtype.ext
    change max (0 : ℝ) (min 1 (2 * s - 1 / 2)) = 0
    have h1 : 2 * s - 1 / 2 ≤ 0 := by linarith
    exact max_eq_left ((min_le_right _ _).trans h1)
  have hτ_one : ∀ s : ℝ, 3 / 4 ≤ s → τ s = 1 := by
    intro s hs
    apply Subtype.ext
    change max (0 : ℝ) (min 1 (2 * s - 1 / 2)) = 1
    rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 * s - 1 / 2)]
    norm_num
  let e0 : Metric.sphere (0 : Euc4) 1 := ⟨e4 0, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_e4_zero⟩
  let projS : Euc4 → Metric.sphere (0 : Euc4) 1 := fun x =>
    if hx : x = 0 then e0
    else ⟨‖x‖⁻¹ • x, by
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩
  let r : Euc4 → Euc3 := fun x => (H (τ (1 - ‖x‖), projS x)).1
  have hr_norm : ∀ x : Euc4, ‖r x‖ = 1 := fun x => by
    have h := (H (τ (1 - ‖x‖), projS x)).2
    rw [Metric.mem_sphere, dist_zero_right] at h
    exact h
  have hr_small : ∀ x : Euc4, ‖x‖ ≤ 1 / 4 → r x = c.1 := by
    intro x hx
    dsimp only [r]
    rw [hτ_one (1 - ‖x‖) (by linarith), hH1]
  have hr_large : ∀ x : Euc4, 3 / 4 ≤ ‖x‖ → r x = hopfHomog x := by
    intro x hx
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    dsimp only [r]
    rw [hτ_zero (1 - ‖x‖) (by linarith), hH0, ← hopfHomog_eq_hopfMap]
    have hp : (projS x).1 = ‖x‖⁻¹ • x := by simp [projS, hx_ne]
    rw [hp]
    have hscale : hopfHomog (‖x‖⁻¹ • x) = hopfHomog x := by
      have hnr : r2 (‖x‖⁻¹ • x) = 1 := by
        rw [r2_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
          inv_mul_cancel₀ hpos.ne', one_pow]
      have hnum : hopfNum (‖x‖⁻¹ • x) = (r2 x)⁻¹ • hopfNum x := by
        ext a
        rw [r2_eq_norm_sq]
        revert a
        refine fin3_cases ?_ ?_ ?_ <;>
          simp only [hopfNum, mk3_ofLp_0, mk3_ofLp_1, mk3_ofLp_2, PiLp.smul_apply, smul_eq_mul] <;>
          field_simp [hpos.ne']
      dsimp only [hopfHomog]
      rw [hnr, inv_one, one_smul, hnum]
    exact hscale
  have hr_cont : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hlt : ‖x₀‖ < 1 / 4
    · have hev : r =ᶠ[𝓝 x₀] fun _ => c.1 := by
        have hmem : x₀ ∈ Metric.ball (0 : Euc4) (1 / 4) := by
          simpa [Metric.mem_ball, dist_zero_right] using hlt
        filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with x hx
        rw [Metric.mem_ball, dist_zero_right] at hx
        exact hr_small x hx.le
      exact continuousAt_const.congr hev.symm
    · have hne₀ : ‖x₀‖ ≠ 0 := by linarith
      have hx₀_ne : x₀ ≠ 0 := norm_ne_zero_iff.mp hne₀
      have hproj_cont : ContinuousAt projS x₀ := by
        rw [ContinuousAt, tendsto_subtype_rng]
        have hev : (fun x : Euc4 => (projS x).1) =ᶠ[𝓝 x₀] fun x => ‖x‖⁻¹ • x := by
          filter_upwards [isOpen_ne.mem_nhds hx₀_ne] with x hx
          simp [projS, hx]
        exact ((continuous_norm.continuousAt.inv₀ hne₀).smul continuousAt_id).congr hev.symm
      have hτ_at : ContinuousAt (fun x : Euc4 => τ (1 - ‖x‖)) x₀ :=
        hτ_cont.continuousAt.comp (continuousAt_const.sub continuous_norm.continuousAt)
      exact continuous_subtype_val.continuousAt.comp
        (hH_cont.continuousAt.comp (hτ_at.prodMk hproj_cont))
  have huc : UniformContinuousOn r (Metric.closedBall (0 : Euc4) 2) :=
    (isCompact_closedBall (0 : Euc4) 2).uniformContinuousOn_of_continuous hr_cont.continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (1 / 4) (by norm_num)
  let δ : ℝ := min δ₁ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by norm_num)
  obtain ⟨g, hg_smooth, hg_approx⟩ :=
    hr_cont.exists_contDiff_dist_le_of_forall_mem_ball_dist_le hδ_pos
  have hg_close : ∀ a : Euc4, ‖a‖ ≤ 1 → ‖g a - r a‖ ≤ 1 / 4 := by
    intro a ha
    have hdist : dist (g a) (r a) ≤ 1 / 4 := by
      refine hg_approx a (1 / 4) fun x hx => ?_
      have hx_dist : dist x a < min δ₁ (1 / 2) := Metric.mem_ball.mp hx
      have hx_le2 : x ∈ Metric.closedBall (0 : Euc4) 2 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hxa : ‖x - a‖ < 1 / 2 := by rw [← dist_eq_norm]; exact (lt_min_iff.mp hx_dist).2
        have htri : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by simpa [sub_add_cancel] using norm_add_le (x - a) a
        linarith
      have ha_le2 : a ∈ Metric.closedBall (0 : Euc4) 2 := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      exact (hδ₁ x hx_le2 a ha_le2 (lt_min_iff.mp hx_dist).1).le
    simpa [dist_eq_norm] using hdist
  let φ : ContDiffBump (0 : Euc4) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
  let fTilde : Euc4 → Euc3 := fun x => φ x • g x + (1 - φ x) • hopfHomog x
  have hfTilde_smooth : ContDiff ℝ ∞ fTilde := by
    have h1 : ContDiff ℝ ∞ (fun x : Euc4 => φ x • g x) := φ.contDiff.smul hg_smooth
    have h2 : ContDiff ℝ ∞ (fun x : Euc4 => (1 - φ x) • hopfHomog x) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hlt : ‖x‖ < 3 / 4
      · have hev : (fun y : Euc4 => (1 - φ y) • hopfHomog y) =ᶠ[𝓝 x] fun _ => (0 : Euc3) := by
          have hmem : x ∈ Metric.ball (0 : Euc4) (3 / 4) := by
            simpa [Metric.mem_ball, dist_zero_right] using hlt
          filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with y hy
          have hy_cb : y ∈ Metric.closedBall (0 : Euc4) φ.rIn := by
            rw [Metric.mem_ball] at hy; rw [Metric.mem_closedBall]; exact hy.le
          rw [φ.one_of_mem_closedBall hy_cb, sub_self, zero_smul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hx_ne : x ≠ 0 := by intro hx0; subst hx0; norm_num at hlt
        exact (contDiffAt_const.sub φ.contDiffAt).smul (contDiffAt_hopfHomog hx_ne)
    exact h1.add h2
  have hfTilde_ge : ∀ x : Euc4, (3 / 4 : ℝ) ≤ ‖fTilde x‖ := by
    intro x
    by_cases h1 : ‖x‖ ≤ 3 / 4
    · have hx_cb : x ∈ Metric.closedBall (0 : Euc4) φ.rIn := by
        simpa [φ, Metric.mem_closedBall, dist_zero_right] using h1
      have hfx : fTilde x = g x := by simp [fTilde, φ.one_of_mem_closedBall hx_cb]
      rw [hfx]
      have hclose := hg_close x (by linarith)
      have htri : ‖r x‖ ≤ ‖g x‖ + ‖g x - r x‖ := by
        calc ‖r x‖ = ‖g x + (r x - g x)‖ := by congr 1; abel
          _ ≤ ‖g x‖ + ‖r x - g x‖ := norm_add_le _ _
          _ = ‖g x‖ + ‖g x - r x‖ := by rw [norm_sub_rev]
      rw [hr_norm x] at htri
      linarith
    · by_cases h2 : ‖x‖ ≤ 7 / 8
      · have hrx : r x = hopfHomog x := hr_large x (by linarith)
        have hdiff : fTilde x - r x = φ x • (g x - r x) := by
          dsimp only [fTilde]
          rw [← hrx, sub_smul, one_smul, smul_sub]
          abel
        have hdn : ‖fTilde x - r x‖ ≤ 1 / 4 := by
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]
          nlinarith [φ.le_one (x := x), hg_close x (by linarith), norm_nonneg (g x - r x)]
        have htri : ‖r x‖ ≤ ‖fTilde x‖ + ‖fTilde x - r x‖ := by
          calc ‖r x‖ = ‖fTilde x + (r x - fTilde x)‖ := by congr 1; abel
            _ ≤ ‖fTilde x‖ + ‖r x - fTilde x‖ := norm_add_le _ _
            _ = ‖fTilde x‖ + ‖fTilde x - r x‖ := by rw [norm_sub_rev]
        rw [hr_norm x] at htri
        linarith
      · have hdist : φ.rOut ≤ dist x 0 := by simpa [φ, dist_zero_right] using le_of_not_ge h2
        have hfx : fTilde x = hopfHomog x := by simp [fTilde, φ.zero_of_le_dist hdist]
        have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        rw [hfx, norm_hopfHomog hx_ne]
        norm_num
  have hfTilde_ne : ∀ x : Euc4, fTilde x ≠ 0 := fun x =>
    norm_ne_zero_iff.mp (by linarith [hfTilde_ge x])
  let f : Euc4 → Euc3 := fun x => ‖fTilde x‖⁻¹ • fTilde x
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    exact ((hfTilde_smooth.contDiffAt.norm ℝ (hfTilde_ne x)).inv
      (norm_ne_zero_iff.mpr (hfTilde_ne x))).smul hfTilde_smooth.contDiffAt
  · intro x
    have hpos : 0 < ‖fTilde x‖ := norm_pos_iff.mpr (hfTilde_ne x)
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  · intro x hx
    have hdist : φ.rOut ≤ dist x 0 := by simpa [φ, dist_zero_right] using hx
    have hfx : fTilde x = hopfHomog x := by simp [fTilde, φ.zero_of_le_dist hdist]
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    dsimp only [f]
    rw [hfx, norm_hopfHomog hx_ne, inv_one, one_smul]

end SmoothExtension

/-! ### Section 4: Pullback 2-Form `ω`, Poincaré Primitive `α`, and Main Theorem `C10a` -/

section WhiteheadProof

private lemma poincare_primitive_properties
    {om : Fin 4 → Fin 4 → Euc4 → ℝ}
    (hom_smooth : ∀ i j : Fin 4, ContDiff ℝ ∞ (om i j))
    (hom_skew : ∀ i j x, om i j x = -om j i x)
    (hom_closed : ∀ k i j x, pderiv k (om i j) x + pderiv i (om j k) x + pderiv j (om k i) x = 0) :
    let α : Fin 4 → Euc4 → ℝ := fun j x =>
      ∫ t in (0 : ℝ)..1, t * ∑ i : Fin 4, x.ofLp i * om i j (t • x)
    let dα : Fin 4 → Fin 4 → Euc4 → ℝ := fun k j x =>
      ∫ t in (0 : ℝ)..1, (t * om k j (t • x) +
        t ^ 2 * ∑ i : Fin 4, x.ofLp i * pderiv k (om i j) (t • x))
    (∀ j, Continuous (α j)) ∧
    (∀ k j, Continuous (dα k j)) ∧
    (∀ k j x, HasDerivAt (fun s => α j (upd x k s)) (dα k j x) (x.ofLp k)) ∧
    (∀ k j x, dα k j x - dα j k x = om k j x) := by
  intro α dα
  have hom_cont : ∀ i j, Continuous (om i j) := fun i j => (hom_smooth i j).continuous
  have hom_diff : ∀ i j, Differentiable ℝ (om i j) := fun i j => (hom_smooth i j).differentiable (by simp)
  have hdom_cont : ∀ k i j, Continuous (pderiv k (om i j)) := fun k i j =>
    (contDiff_pderiv (hom_smooth i j) k).continuous
  have hK_cont : ∀ j : Fin 4, Continuous (fun p : Euc4 × ℝ =>
      p.2 * ∑ i : Fin 4, p.1.ofLp i * om i j (p.2 • p.1)) := fun j =>
    continuous_snd.mul (continuous_finsetSum Finset.univ fun i _ =>
      ((coord4 i).continuous.comp continuous_fst).mul
        ((hom_cont i j).comp (continuous_snd.smul continuous_fst)))
  have hK'_cont : ∀ k j : Fin 4, Continuous (fun p : Euc4 × ℝ =>
      p.2 * om k j (p.2 • p.1) +
        p.2 ^ 2 * ∑ i : Fin 4, p.1.ofLp i * pderiv k (om i j) (p.2 • p.1)) := fun k j =>
    (continuous_snd.mul ((hom_cont k j).comp (continuous_snd.smul continuous_fst))).add
      ((continuous_snd.pow 2).mul (continuous_finsetSum Finset.univ fun i _ =>
        ((coord4 i).continuous.comp continuous_fst).mul
          ((hdom_cont k i j).comp (continuous_snd.smul continuous_fst))))
  have hα_cont : ∀ j, Continuous (α j) := fun j =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry fun x t =>
        t * ∑ i : Fin 4, x.ofLp i * om i j (t • x)) from hK_cont j) 0 1
  have hdα_cont : ∀ k j, Continuous (dα k j) := fun k j =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry fun x t =>
        t * om k j (t • x) +
          t ^ 2 * ∑ i : Fin 4, x.ofLp i * pderiv k (om i j) (t • x)) from hK'_cont k j) 0 1
  have hα_deriv : ∀ k j x, HasDerivAt (fun s => α j (upd x k s)) (dα k j x) (x.ofLp k) := by
    intro k j x
    let F : ℝ → ℝ → ℝ := fun s t =>
      t * ∑ i : Fin 4, (upd x k s).ofLp i * om i j (t • upd x k s)
    let F' : ℝ → ℝ → ℝ := fun s t =>
      t * om k j (t • upd x k s) +
        t ^ 2 * ∑ i : Fin 4, (upd x k s).ofLp i * pderiv k (om i j) (t • upd x k s)
    have hF_cont : Continuous (Function.uncurry F) :=
      (hK_cont j).comp (((continuous_upd k).comp (continuous_const.prodMk continuous_fst)).prodMk
        continuous_snd)
    have hF'_cont : Continuous (Function.uncurry F') :=
      (hK'_cont k j).comp (((continuous_upd k).comp (continuous_const.prodMk continuous_fst)).prodMk
        continuous_snd)
    have hF_s : ∀ s : ℝ, Continuous (F s) := fun s =>
      hF_cont.comp (continuous_const.prodMk continuous_id)
    have hF'_x : Continuous (F' (x.ofLp k)) :=
      hF'_cont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (x.ofLp k) 1).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hF'_cont.continuousOn
    have hF_deriv : ∀ t s : ℝ, HasDerivAt (fun u => F u t) (F' s t) s := by
      intro t s
      have hterm : ∀ i : Fin 4, HasDerivAt
          (fun u => (upd x k u).ofLp i * om i j (t • upd x k u))
          ((if i = k then (1 : ℝ) else 0) * om i j (t • upd x k s) +
            (upd x k s).ofLp i * (t * pderiv k (om i j) (t • upd x k s))) s := by
        intro i
        have h1 : HasDerivAt (fun u => (upd x k u).ofLp i) (if i = k then (1 : ℝ) else 0) s := by
          simp_rw [upd_ofLp]
          by_cases hik : i = k
          · simp only [hik, ↓reduceIte]; exact hasDerivAt_id s
          · simp only [hik, ↓reduceIte]; exact hasDerivAt_const s (x.ofLp i)
        have h2 : HasDerivAt (fun u => om i j (t • upd x k u))
            (t * pderiv k (om i j) (t • upd x k s)) s := by
          have hlin : HasDerivAt (fun u => t • upd x k u) (t • e4 k) s :=
            (hasDerivAt_upd x k s).const_smul t
          have hcomp := (hom_diff i j (t • upd x k s)).hasFDerivAt.comp_hasDerivAt s hlin
          exact hcomp.congr_deriv (by simp only [pderiv, map_smul, smul_eq_mul])
        exact h1.mul h2
      have hsum := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i).const_mul t
      refine hsum.congr_deriv ?_
      dsimp only [F']
      rw [Finset.sum_add_distrib, mul_add]
      congr 1
      · rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    have hres : IntervalIntegrable (F' (x.ofLp k)) volume 0 1 ∧
        HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, F s t)
          (∫ t in (0 : ℝ)..1, F' (x.ofLp k) t) (x.ofLp k) :=
      intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (bound := fun _ => max B 0) (s := Metric.ball (x.ofLp k) 1)
        (Metric.ball_mem_nhds _ zero_lt_one)
        (Eventually.of_forall fun s => (hF_s s).aestronglyMeasurable)
        ((hF_s (x.ofLp k)).intervalIntegrable 0 1)
        hF'_x.aestronglyMeasurable
        (Eventually.of_forall fun t ht s hs => by
          have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by
            rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
            exact Set.Ioc_subset_Icc_self ht
          have hs_cb : s ∈ Metric.closedBall (x.ofLp k) 1 := Metric.ball_subset_closedBall hs
          exact (hB (s, t) ⟨hs_cb, ht_icc⟩).trans (le_max_left B 0))
        (continuous_const.intervalIntegrable 0 1)
        (Eventually.of_forall fun t _ s _ => hF_deriv t s)
    exact hres.2.congr_deriv (by simp only [F', dα, upd_self])
  have hdα_sub : ∀ k j x, dα k j x - dα j k x = om k j x := by
    intro k j x
    have hc1 : Continuous (fun t => t * om k j (t • x) +
        t ^ 2 * ∑ i : Fin 4, x.ofLp i * pderiv k (om i j) (t • x)) :=
      (hK'_cont k j).comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (fun t => t * om j k (t • x) +
        t ^ 2 * ∑ i : Fin 4, x.ofLp i * pderiv j (om i k) (t • x)) :=
      (hK'_cont j k).comp (continuous_const.prodMk continuous_id)
    dsimp only [dα]
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)]
    have hftc : ∀ t : ℝ, HasDerivAt (fun s => s ^ 2 * om k j (s • x))
        ((t * om k j (t • x) + t ^ 2 * ∑ i : Fin 4, x.ofLp i * pderiv k (om i j) (t • x)) -
          (t * om j k (t • x) + t ^ 2 * ∑ i : Fin 4, x.ofLp i * pderiv j (om i k) (t • x))) t := by
      intro t
      have hγ : HasDerivAt (fun s : ℝ => s • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      have hom_t : HasDerivAt (fun s : ℝ => om k j (s • x))
          (∑ i : Fin 4, x.ofLp i * pderiv i (om k j) (t • x)) t := by
        have hcomp := (hom_diff k j (t • x)).hasFDerivAt.comp_hasDerivAt t hγ
        refine hcomp.congr_deriv ?_
        calc (fderiv ℝ (om k j) (t • x)) x
            = (fderiv ℝ (om k j) (t • x)) (∑ i : Fin 4, x.ofLp i • e4 i) := by rw [← euc4_eq_sum x]
          _ = ∑ i : Fin 4, x.ofLp i * pderiv i (om k j) (t • x) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, smul_eq_mul]
              rfl
      have hprod := (hasDerivAt_pow 2 t).mul hom_t
      refine hprod.congr_deriv ?_
      have hskew_t : om j k (t • x) = -om k j (t • x) := hom_skew j k (t • x)
      have hsum_eq : (∑ i : Fin 4, x.ofLp i * pderiv k (om i j) (t • x)) -
          (∑ i : Fin 4, x.ofLp i * pderiv j (om i k) (t • x)) =
          ∑ i : Fin 4, x.ofLp i * pderiv i (om k j) (t • x) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcl := hom_closed k i j (t • x)
        have h1 : pderiv j (om k i) (t • x) = -pderiv j (om i k) (t • x) := by
          have heq : om k i = fun y => -om i k y := funext fun y => hom_skew k i y
          rw [heq]
          exact pderiv_eq_of_hasDerivAt (hom_diff i k (t • x)).neg
            (hasDerivAt_comp_upd_self (hom_diff i k (t • x))).neg
        have h2 : pderiv i (om j k) (t • x) = -pderiv i (om k j) (t • x) := by
          have heq : om j k = fun y => -om k j y := funext fun y => hom_skew j k y
          rw [heq]
          exact pderiv_eq_of_hasDerivAt (hom_diff k j (t • x)).neg
            (hasDerivAt_comp_upd_self (hom_diff k j (t • x))).neg
        rw [h1, h2] at hcl
        linear_combination x.ofLp i * hcl
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      rw [hskew_t]
      linear_combination -t ^ 2 * hsum_eq
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hftc t)
      ((hc1.sub hc2).intervalIntegrable 0 1)
    simpa using hval
  exact ⟨hα_cont, hdα_cont, hα_deriv, hdα_sub⟩

/-- Pure-kernel discharge of **C10a** (`HopfFibrationNotNullHomotopic`, Hopf 1931, Satz I):
the Hopf fibration `S³ → S²` is not null-homotopic. -/
theorem hopfFibrationNotNullHomotopic_pure : HopfFibrationNotNullHomotopic := by
  rintro ⟨H, c, hH_cont, hH0, hH1⟩
  obtain ⟨f, hf_smooth, hf_norm, hf_large⟩ := smooth_hopf_extension H c hH_cont hH0 hH1
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by simp)
  have hf_orth : ∀ (x : Euc4) (k : Fin 4), ⟪pderiv k f x, f x⟫_ℝ = 0 := by
    intro x k
    have hinner : HasFDerivAt (fun y : Euc4 => ⟪f y, f y⟫_ℝ)
        ((fderivInnerCLM ℝ (f x, f x)).comp ((fderiv ℝ f x).prod (fderiv ℝ f x))) x :=
      HasFDerivAt.inner ℝ (hf_diff x).hasFDerivAt (hf_diff x).hasFDerivAt
    have hconst : (fun y : Euc4 => ⟪f y, f y⟫_ℝ) = fun _ => (1 : ℝ) := funext fun y => by
      rw [real_inner_self_eq_norm_sq, hf_norm y, one_pow]
    rw [hconst] at hinner
    have hzero := hinner.unique (hasFDerivAt_const (1 : ℝ) x)
    have hv := congr_arg (fun L : Euc4 →L[ℝ] ℝ => L (e4 k)) hzero
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, zero_apply] at hv
    rw [real_inner_comm (f x)] at hv
    dsimp only [pderiv]
    rw [real_inner_comm]
    linarith
  -- Smooth pullback 2-form `om`
  let om : Fin 4 → Fin 4 → Euc4 → ℝ := fun i j x => det3 (f x) (pderiv i f x) (pderiv j f x)
  have hom_smooth : ∀ i j : Fin 4, ContDiff ℝ ∞ (om i j) := fun i j =>
    contDiff_det3 hf_smooth (contDiff_pderiv hf_smooth i) (contDiff_pderiv hf_smooth j)
  have hom_cont : ∀ i j, Continuous (om i j) := fun i j => (hom_smooth i j).continuous
  have hom_diff : ∀ i j, Differentiable ℝ (om i j) := fun i j => (hom_smooth i j).differentiable (by simp)
  have hdom_cont : ∀ k i j, Continuous (pderiv k (om i j)) := fun k i j =>
    (contDiff_pderiv (hom_smooth i j) k).continuous
  have hom_skew : ∀ i j x, om i j x = -om j i x := fun i j x => det3_skew _ _ _
  have hom_closed : ∀ k i j x, pderiv k (om i j) x + pderiv i (om j k) x + pderiv j (om k i) x = 0 := by
    intro k i j x
    have hdf : ∀ a : Fin 4, DifferentiableAt ℝ (pderiv a f) x := fun a =>
      (contDiff_pderiv hf_smooth a).differentiable (by simp) x
    rw [pderiv_det3 (hf_diff x) (hdf i) (hdf j) k,
      pderiv_det3 (hf_diff x) (hdf j) (hdf k) i,
      pderiv_det3 (hf_diff x) (hdf k) (hdf i) j]
    have h0a : det3 (pderiv k f x) (pderiv i f x) (pderiv j f x) = 0 :=
      det3_eq_zero_of_orth (hf_norm x) (hf_orth x k) (hf_orth x i) (hf_orth x j)
    have h0b : det3 (pderiv i f x) (pderiv j f x) (pderiv k f x) = 0 :=
      det3_eq_zero_of_orth (hf_norm x) (hf_orth x i) (hf_orth x j) (hf_orth x k)
    have h0c : det3 (pderiv j f x) (pderiv k f x) (pderiv i f x) = 0 :=
      det3_eq_zero_of_orth (hf_norm x) (hf_orth x j) (hf_orth x k) (hf_orth x i)
    rw [h0a, h0b, h0c, pderiv_comm hf_smooth k i x, pderiv_comm hf_smooth k j x,
      pderiv_comm hf_smooth i j x,
      det3_skew (f x) (pderiv j f x) (pderiv i (pderiv k f) x),
      det3_skew (f x) (pderiv i f x) (pderiv j (pderiv k f) x),
      det3_skew (f x) (pderiv k f x) (pderiv j (pderiv i f) x)]
    ring
  have hom_wedge : ∀ x : Euc4,
      om 0 1 x * om 2 3 x - om 0 2 x * om 1 3 x + om 0 3 x * om 1 2 x = 0 := fun x =>
    det3_pfaffian (f x) (pderiv 0 f x) (pderiv 1 f x) (pderiv 2 f x) (pderiv 3 f x)
  -- Poincaré primitive `α` and its coordinate derivatives `dα`
  let α : Fin 4 → Euc4 → ℝ := fun j x =>
    ∫ t in (0 : ℝ)..1, t * ∑ i : Fin 4, x.ofLp i * om i j (t • x)
  let dα : Fin 4 → Fin 4 → Euc4 → ℝ := fun k j x =>
    ∫ t in (0 : ℝ)..1, (t * om k j (t • x) +
      t ^ 2 * ∑ i : Fin 4, x.ofLp i * pderiv k (om i j) (t • x))
  obtain ⟨hα_cont, hdα_cont, hα_deriv, hdα_sub⟩ :=
    poincare_primitive_properties hom_smooth hom_skew hom_closed
  -- Whitehead vector field `V` and its coordinate derivatives `dV`
  let V : Fin 4 → Euc4 → ℝ := fun k x =>
    match k with
    | 0 => α 1 x * om 2 3 x - α 2 x * om 1 3 x + α 3 x * om 1 2 x
    | 1 => -α 0 x * om 2 3 x + α 2 x * om 0 3 x - α 3 x * om 0 2 x
    | 2 => α 0 x * om 1 3 x - α 1 x * om 0 3 x + α 3 x * om 0 1 x
    | 3 => -α 0 x * om 1 2 x + α 1 x * om 0 2 x - α 2 x * om 0 1 x
  let dV : Fin 4 → Euc4 → ℝ := fun k x =>
    match k with
    | 0 => (dα 0 1 x * om 2 3 x + α 1 x * pderiv 0 (om 2 3) x) -
           (dα 0 2 x * om 1 3 x + α 2 x * pderiv 0 (om 1 3) x) +
           (dα 0 3 x * om 1 2 x + α 3 x * pderiv 0 (om 1 2) x)
    | 1 => -(dα 1 0 x * om 2 3 x + α 0 x * pderiv 1 (om 2 3) x) +
           (dα 1 2 x * om 0 3 x + α 2 x * pderiv 1 (om 0 3) x) -
           (dα 1 3 x * om 0 2 x + α 3 x * pderiv 1 (om 0 2) x)
    | 2 => (dα 2 0 x * om 1 3 x + α 0 x * pderiv 2 (om 1 3) x) -
           (dα 2 1 x * om 0 3 x + α 1 x * pderiv 2 (om 0 3) x) +
           (dα 2 3 x * om 0 1 x + α 3 x * pderiv 2 (om 0 1) x)
    | 3 => -(dα 3 0 x * om 1 2 x + α 0 x * pderiv 3 (om 1 2) x) +
           (dα 3 1 x * om 0 2 x + α 1 x * pderiv 3 (om 0 2) x) -
           (dα 3 2 x * om 0 1 x + α 2 x * pderiv 3 (om 0 1) x)
  have hdV_cont : ∀ k : Fin 4, Continuous (dV k) := by
    refine fin4_cases ?_ ?_ ?_ ?_ <;> dsimp only [dV]
    · exact ((((hdα_cont 0 1).mul (hom_cont 2 3)).add ((hα_cont 1).mul (hdom_cont 0 2 3))).sub
        (((hdα_cont 0 2).mul (hom_cont 1 3)).add ((hα_cont 2).mul (hdom_cont 0 1 3)))).add
        (((hdα_cont 0 3).mul (hom_cont 1 2)).add ((hα_cont 3).mul (hdom_cont 0 1 2)))
    · exact (((((hdα_cont 1 0).mul (hom_cont 2 3)).add ((hα_cont 0).mul (hdom_cont 1 2 3))).neg).add
        (((hdα_cont 1 2).mul (hom_cont 0 3)).add ((hα_cont 2).mul (hdom_cont 1 0 3)))).sub
        (((hdα_cont 1 3).mul (hom_cont 0 2)).add ((hα_cont 3).mul (hdom_cont 1 0 2)))
    · exact ((((hdα_cont 2 0).mul (hom_cont 1 3)).add ((hα_cont 0).mul (hdom_cont 2 1 3))).sub
        (((hdα_cont 2 1).mul (hom_cont 0 3)).add ((hα_cont 1).mul (hdom_cont 2 0 3)))).add
        (((hdα_cont 2 3).mul (hom_cont 0 1)).add ((hα_cont 3).mul (hdom_cont 2 0 1)))
    · exact (((((hdα_cont 3 0).mul (hom_cont 1 2)).add ((hα_cont 0).mul (hdom_cont 3 1 2))).neg).add
        (((hdα_cont 3 1).mul (hom_cont 0 2)).add ((hα_cont 1).mul (hdom_cont 3 0 2)))).sub
        (((hdα_cont 3 2).mul (hom_cont 0 1)).add ((hα_cont 2).mul (hdom_cont 3 0 1)))
  have hom_upd : ∀ k i j x,
      HasDerivAt (fun s => om i j (upd x k s)) (pderiv k (om i j) x) (x.ofLp k) :=
    fun k i j x => hasDerivAt_comp_upd_self (hom_diff i j x)
  have hV_deriv : ∀ k x, HasDerivAt (fun s => V k (upd x k s)) (dV k x) (x.ofLp k) := by
    refine fin4_cases ?_ ?_ ?_ ?_ <;> intro x <;> dsimp only [V, dV]
    · exact ((((hα_deriv 0 1 x).mul (hom_upd 0 2 3 x)).sub
        ((hα_deriv 0 2 x).mul (hom_upd 0 1 3 x))).add
        ((hα_deriv 0 3 x).mul (hom_upd 0 1 2 x))).congr_deriv (by simp only [upd_self]; rfl)
    · have h0 := (((hα_deriv 1 0 x).mul (hom_upd 1 2 3 x)).neg.add
        ((hα_deriv 1 2 x).mul (hom_upd 1 0 3 x))).sub
        ((hα_deriv 1 3 x).mul (hom_upd 1 0 2 x))
      have heq : (fun s => -α 0 (upd x 1 s) * om 2 3 (upd x 1 s) +
          α 2 (upd x 1 s) * om 0 3 (upd x 1 s) - α 3 (upd x 1 s) * om 0 2 (upd x 1 s)) =
          fun s => -(α 0 (upd x 1 s) * om 2 3 (upd x 1 s)) +
            α 2 (upd x 1 s) * om 0 3 (upd x 1 s) - α 3 (upd x 1 s) * om 0 2 (upd x 1 s) := by
        funext s; ring
      rw [heq]
      exact h0.congr_deriv (by simp only [upd_self]; rfl)
    · exact ((((hα_deriv 2 0 x).mul (hom_upd 2 1 3 x)).sub
        ((hα_deriv 2 1 x).mul (hom_upd 2 0 3 x))).add
        ((hα_deriv 2 3 x).mul (hom_upd 2 0 1 x))).congr_deriv (by simp only [upd_self]; rfl)
    · have h0 := (((hα_deriv 3 0 x).mul (hom_upd 3 1 2 x)).neg.add
        ((hα_deriv 3 1 x).mul (hom_upd 3 0 2 x))).sub
        ((hα_deriv 3 2 x).mul (hom_upd 3 0 1 x))
      have heq : (fun s => -α 0 (upd x 3 s) * om 1 2 (upd x 3 s) +
          α 1 (upd x 3 s) * om 0 2 (upd x 3 s) - α 2 (upd x 3 s) * om 0 1 (upd x 3 s)) =
          fun s => -(α 0 (upd x 3 s) * om 1 2 (upd x 3 s)) +
            α 1 (upd x 3 s) * om 0 2 (upd x 3 s) - α 2 (upd x 3 s) * om 0 1 (upd x 3 s) := by
        funext s; ring
      rw [heq]
      exact h0.congr_deriv (by simp only [upd_self]; rfl)
  have hdiv_zero : ∀ x : Euc4, dV 0 x + dV 1 x + dV 2 x + dV 3 x = 0 := by
    intro x
    have hneg_p : ∀ k i j, pderiv k (om j i) x = -pderiv k (om i j) x := fun k i j => by
      have heq : om j i = fun y => -om i j y := funext fun y => hom_skew j i y
      rw [heq]
      exact pderiv_eq_of_hasDerivAt (hom_diff i j x).neg
        (hasDerivAt_comp_upd_self (hom_diff i j x)).neg
    have hc0 : -pderiv 1 (om 2 3) x + pderiv 2 (om 1 3) x - pderiv 3 (om 1 2) x = 0 := by
      have h := hom_closed 1 2 3 x
      rw [hneg_p 2 1 3] at h
      linarith
    have hc1 : pderiv 0 (om 2 3) x - pderiv 2 (om 0 3) x + pderiv 3 (om 0 2) x = 0 := by
      have h := hom_closed 0 2 3 x
      rw [hneg_p 2 0 3] at h
      linarith
    have hc2 : -pderiv 0 (om 1 3) x + pderiv 1 (om 0 3) x - pderiv 3 (om 0 1) x = 0 := by
      have h := hom_closed 0 1 3 x
      rw [hneg_p 1 0 3] at h
      linarith
    have hc3 : pderiv 0 (om 1 2) x - pderiv 1 (om 0 2) x + pderiv 2 (om 0 1) x = 0 := by
      have h := hom_closed 0 1 2 x
      rw [hneg_p 1 0 2] at h
      linarith
    dsimp only [dV]
    linear_combination
      α 0 x * hc0 + α 1 x * hc1 + α 2 x * hc2 + α 3 x * hc3 +
      om 2 3 x * hdα_sub 0 1 x - om 1 3 x * hdα_sub 0 2 x + om 1 2 x * hdα_sub 0 3 x +
      om 0 3 x * hdα_sub 1 2 x - om 0 2 x * hdα_sub 1 3 x + om 0 1 x * hdα_sub 2 3 x +
      2 * hom_wedge x
  have hflux_V : cubeFlux V = 0 := cubeFlux_eq_zero_of_div_zero hdV_cont hV_deriv hdiv_zero
  -- On `Ω := {x | 7/8 < ‖x‖}`, `om = d α₀`, so `V - V₀ = -div U` with skew-symmetric `U`
  let Ω : Set Euc4 := {x : Euc4 | (7 / 8 : ℝ) < ‖x‖}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hf_eq_Ω : ∀ x ∈ Ω, f =ᶠ[𝓝 x] hopfHomog := by
    intro x hx
    filter_upwards [hΩ_open.mem_nhds hx] with y hy
    exact hf_large y hy.le
  have hom_eq_Ω : ∀ (i j : Fin 4) {x : Euc4}, x ∈ Ω →
      om i j x = det3 (hopfHomog x) (pderiv i hopfHomog x) (pderiv j hopfHomog x) := by
    intro i j x hx
    have hfd : fderiv ℝ f x = fderiv ℝ hopfHomog x := (hf_eq_Ω x hx).fderiv_eq
    have hfx : f x = hopfHomog x := hf_large x hx.le
    simp only [om, pderiv, hfd, hfx]
  have hdα₀_eq_Ω : ∀ (i j : Fin 4) {x : Euc4}, x ∈ Ω →
      pderiv i (α₀ j) x - pderiv j (α₀ i) x = om i j x := by
    intro i j x hx
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [show (7 / 8 : ℝ) < ‖x‖ from hx])
    rw [hom_eq_Ω i j hx, dα₀_eq_ωh hx_ne i j]
  let β : Fin 4 → Euc4 → ℝ := fun j x => α j x - α₀ j x
  let dβ : Fin 4 → Fin 4 → Euc4 → ℝ := fun k j x => dα k j x - pderiv k (α₀ j) x
  have hdβ_symm : ∀ (k j : Fin 4) {x : Euc4}, x ∈ Ω → dβ k j x = dβ j k x := by
    intro k j x hx
    dsimp only [dβ]
    linarith [hdα_sub k j x, hdα₀_eq_Ω k j hx]
  have hα₀_upd : ∀ (k j : Fin 4) {x : Euc4}, x ∈ Ω →
      HasDerivAt (fun s => α₀ j (upd x k s)) (pderiv k (α₀ j) x) (x.ofLp k) := by
    intro k j x hx
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [show (7 / 8 : ℝ) < ‖x‖ from hx])
    exact hasDerivAt_comp_upd_self ((contDiffAt_α₀ hx_ne j).differentiableAt (by simp))
  have hβ_deriv : ∀ (k j : Fin 4) {x : Euc4}, x ∈ Ω →
      HasDerivAt (fun s => β j (upd x k s)) (dβ k j x) (x.ofLp k) :=
    fun k j x hx => (hα_deriv k j x).sub (hα₀_upd k j hx)
  have hα₀_contOn : ∀ j : Fin 4, ContinuousOn (α₀ j) Ω := fun j x hx =>
    (contDiffAt_α₀ (norm_ne_zero_iff.mp (by linarith [show (7 / 8 : ℝ) < ‖x‖ from hx])) j).continuousAt.continuousWithinAt
  have hdα₀_contOn : ∀ k j : Fin 4, ContinuousOn (pderiv k (α₀ j)) Ω := by
    intro k j x hx
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [show (7 / 8 : ℝ) < ‖x‖ from hx])
    have hev : pderiv k (α₀ j) =ᶠ[𝓝 x]
        fun y => (dα₀Num k j * r2 y - α₀Num j y * (2 * y.ofLp k)) / (r2 y) ^ 2 := by
      filter_upwards [hΩ_open.mem_nhds hx] with y hy
      exact pderiv_α₀ (norm_ne_zero_iff.mp (by linarith [show (7 / 8 : ℝ) < ‖y‖ from hy])) k j
    have hnum_cont : Continuous (fun y => dα₀Num k j * r2 y - α₀Num j y * (2 * y.ofLp k)) := by
      have hαN : Continuous (α₀Num j) := by
        clear hx hx_ne hev
        revert j
        refine fin4_cases ?_ ?_ ?_ ?_ <;> dsimp only [α₀Num]
        · exact continuous_const.mul (coord4 1).continuous
        · exact continuous_const.mul (coord4 0).continuous
        · exact continuous_const.mul (coord4 3).continuous
        · exact continuous_const.mul (coord4 2).continuous
      exact (continuous_const.mul contDiff_r2.continuous).sub
        (hαN.mul (continuous_const.mul (coord4 k).continuous))
    have hrat : ContinuousAt (fun y => (dα₀Num k j * r2 y - α₀Num j y * (2 * y.ofLp k)) / (r2 y) ^ 2) x :=
      hnum_cont.continuousAt.div (contDiff_r2.continuous.pow 2).continuousAt
        (pow_ne_zero 2 (r2_pos hx_ne).ne')
    exact (hrat.congr hev.symm).continuousWithinAt
  have hβ_contOn : ∀ j, ContinuousOn (β j) Ω := fun j =>
    (hα_cont j).continuousOn.sub (hα₀_contOn j)
  have hdβ_contOn : ∀ k j, ContinuousOn (dβ k j) Ω := fun k j =>
    (hdα_cont k j).continuousOn.sub (hdα₀_contOn k j)
  -- Skew-symmetric 2-tensor `U k m` with `V k - V₀ k = -∑_{m ≠ k} ∂_m (U k m)` on `Ω`
  let U : Fin 4 → Fin 4 → Euc4 → ℝ := fun k m x =>
    match k, m with
    | 0, 1 => β 2 x * α₀ 3 x - β 3 x * α₀ 2 x
    | 1, 0 => -(β 2 x * α₀ 3 x - β 3 x * α₀ 2 x)
    | 0, 2 => -(β 1 x * α₀ 3 x - β 3 x * α₀ 1 x)
    | 2, 0 => β 1 x * α₀ 3 x - β 3 x * α₀ 1 x
    | 0, 3 => β 1 x * α₀ 2 x - β 2 x * α₀ 1 x
    | 3, 0 => -(β 1 x * α₀ 2 x - β 2 x * α₀ 1 x)
    | 1, 2 => β 0 x * α₀ 3 x - β 3 x * α₀ 0 x
    | 2, 1 => -(β 0 x * α₀ 3 x - β 3 x * α₀ 0 x)
    | 1, 3 => -(β 0 x * α₀ 2 x - β 2 x * α₀ 0 x)
    | 3, 1 => β 0 x * α₀ 2 x - β 2 x * α₀ 0 x
    | 2, 3 => β 0 x * α₀ 1 x - β 1 x * α₀ 0 x
    | 3, 2 => -(β 0 x * α₀ 1 x - β 1 x * α₀ 0 x)
    | _, _ => 0
  let dPair : Fin 4 → Fin 4 → Fin 4 → Euc4 → ℝ := fun m i j x =>
    (dβ m i x * α₀ j x + β i x * pderiv m (α₀ j) x) -
      (dβ m j x * α₀ i x + β j x * pderiv m (α₀ i) x)
  let dU : Fin 4 → Fin 4 → Fin 4 → Euc4 → ℝ := fun m k l x =>
    match k, l with
    | 0, 1 => dPair m 2 3 x
    | 1, 0 => -dPair m 2 3 x
    | 0, 2 => -dPair m 1 3 x
    | 2, 0 => dPair m 1 3 x
    | 0, 3 => dPair m 1 2 x
    | 3, 0 => -dPair m 1 2 x
    | 1, 2 => dPair m 0 3 x
    | 2, 1 => -dPair m 0 3 x
    | 1, 3 => -dPair m 0 2 x
    | 3, 1 => dPair m 0 2 x
    | 2, 3 => dPair m 0 1 x
    | 3, 2 => -dPair m 0 1 x
    | _, _ => 0
  have hU_skew : ∀ (k m : Fin 4) (x : Euc4), (7 / 8 : ℝ) < ‖x‖ → U k m x = -U m k x := by
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      intro x _ <;> simp only [U] <;> ring
  have hdU_cont : ∀ m k l : Fin 4, ContinuousOn (dU m k l) Ω := by
    have hpair_cont : ∀ m i j : Fin 4, ContinuousOn (dPair m i j) Ω := fun m i j =>
      (((hdβ_contOn m i).mul (hα₀_contOn j)).add ((hβ_contOn i).mul (hdα₀_contOn m j))).sub
        (((hdβ_contOn m j).mul (hα₀_contOn i)).add ((hβ_contOn j).mul (hdα₀_contOn m i)))
    intro m
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> dsimp only [dU]
    all_goals first | exact continuousOn_const | exact hpair_cont m _ _ | exact (hpair_cont m _ _).neg
  have hdU_deriv : ∀ (k m : Fin 4) (x : Euc4), (7 / 8 : ℝ) < ‖x‖ →
      HasDerivAt (fun s => U k m (upd x m s)) (dU m k m x) (x.ofLp m) := by
    have hpair_d : ∀ (m i j : Fin 4) (x : Euc4), (7 / 8 : ℝ) < ‖x‖ → HasDerivAt
        (fun s => β i (upd x m s) * α₀ j (upd x m s) - β j (upd x m s) * α₀ i (upd x m s))
        (dPair m i j x) (x.ofLp m) := fun m i j x hx =>
      (((hβ_deriv m i hx).mul (hα₀_upd m j hx)).sub
        ((hβ_deriv m j hx).mul (hα₀_upd m i hx))).congr_deriv (by simp only [upd_self]; rfl)
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;> intro x hx <;>
      dsimp only [U, dU]
    all_goals first | exact hasDerivAt_const _ _ | exact hpair_d _ _ _ x hx | exact (hpair_d _ _ _ x hx).neg
  have hW_id : ∀ (x : Euc4), (7 / 8 : ℝ) < ‖x‖ →
      (V 0 x - V₀ 0 x = -(dU 1 0 1 x + dU 2 0 2 x + dU 3 0 3 x)) ∧
      (V 1 x - V₀ 1 x = -(dU 0 1 0 x + dU 2 1 2 x + dU 3 1 3 x)) ∧
      (V 2 x - V₀ 2 x = -(dU 0 2 0 x + dU 1 2 1 x + dU 3 2 3 x)) ∧
      (V 3 x - V₀ 3 x = -(dU 0 3 0 x + dU 1 3 1 x + dU 2 3 2 x)) := by
    intro x hx
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    obtain ⟨hV0_0, hV0_1, hV0_2, hV0_3⟩ := V₀_eq_contact hx_ne
    dsimp only at hV0_0 hV0_1 hV0_2 hV0_3
    have hom_01 := hom_eq_Ω 0 1 hx; have hom_02 := hom_eq_Ω 0 2 hx; have hom_03 := hom_eq_Ω 0 3 hx
    have hom_12 := hom_eq_Ω 1 2 hx; have hom_13 := hom_eq_Ω 1 3 hx; have hom_23 := hom_eq_Ω 2 3 hx
    have hd01 := hdα₀_eq_Ω 0 1 hx; have hd02 := hdα₀_eq_Ω 0 2 hx; have hd03 := hdα₀_eq_Ω 0 3 hx
    have hd12 := hdα₀_eq_Ω 1 2 hx; have hd13 := hdα₀_eq_Ω 1 3 hx; have hd23 := hdα₀_eq_Ω 2 3 hx
    have hs01 := hdβ_symm 0 1 hx; have hs02 := hdβ_symm 0 2 hx; have hs03 := hdβ_symm 0 3 hx
    have hs12 := hdβ_symm 1 2 hx; have hs13 := hdβ_symm 1 3 hx; have hs23 := hdβ_symm 2 3 hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [V, dU, dPair]
      rw [← hV0_0, ← hom_23, ← hom_13, ← hom_12, ← hd23, ← hd13, ← hd12, hs12, hs13, hs23]
      simp only [β]
      ring
    · simp only [V, dU, dPair]
      rw [← hV0_1, ← hom_23, ← hom_03, ← hom_02, ← hd23, ← hd03, ← hd02, hs02, hs03, hs23]
      simp only [β]
      ring
    · simp only [V, dU, dPair]
      rw [← hV0_2, ← hom_13, ← hom_03, ← hom_01, ← hd13, ← hd03, ← hd01, hs01, hs03, hs13]
      simp only [β]
      ring
    · simp only [V, dU, dPair]
      rw [← hV0_3, ← hom_12, ← hom_02, ← hom_01, ← hd12, ← hd02, ← hd01, hs01, hs02, hs12]
      simp only [β]
      ring
  have hflux_diff : cubeFlux (fun k x => V k x - V₀ k x) = 0 :=
    cubeFlux_eq_zero_of_curl_diff hU_skew hdU_cont hdU_deriv
      (fun x hx => (hW_id x hx).1) (fun x hx => (hW_id x hx).2.1)
      (fun x hx => (hW_id x hx).2.2.1) (fun x hx => (hW_id x hx).2.2.2)
  have hV_cont : ∀ k : Fin 4, Continuous (V k) := by
    refine fin4_cases ?_ ?_ ?_ ?_ <;> dsimp only [V]
    · exact (((hα_cont 1).mul (hom_cont 2 3)).sub ((hα_cont 2).mul (hom_cont 1 3))).add
        ((hα_cont 3).mul (hom_cont 1 2))
    · exact (((hα_cont 0).neg.mul (hom_cont 2 3)).add ((hα_cont 2).mul (hom_cont 0 3))).sub
        ((hα_cont 3).mul (hom_cont 0 2))
    · exact (((hα_cont 0).mul (hom_cont 1 3)).sub ((hα_cont 1).mul (hom_cont 0 3))).add
        ((hα_cont 3).mul (hom_cont 0 1))
    · exact (((hα_cont 0).neg.mul (hom_cont 1 2)).add ((hα_cont 1).mul (hom_cont 0 2))).sub
        ((hα_cont 2).mul (hom_cont 0 1))
  have hV₀_contOn : ∀ k : Fin 4, ContinuousOn (V₀ k) Ω := fun k x hx =>
    ((continuous_const.mul (coord4 k).continuous).continuousAt.div
      (contDiff_r2.continuous.pow 2).continuousAt
      (pow_ne_zero 2 (r2_pos (norm_ne_zero_iff.mp (by linarith [show (7 / 8 : ℝ) < ‖x‖ from hx]))).ne')).continuousWithinAt
  have hflux_sub : cubeFlux (fun k x => V k x - V₀ k x) = cubeFlux V - cubeFlux V₀ := by
    have hp1 : |(1 : ℝ)| = 1 := by norm_num
    have hm1 : |(-1 : ℝ)| = 1 := by norm_num
    have hV_f0 : Continuous (fun p : (ℝ × ℝ) × ℝ => V 0 (mk4 1 p.1.1 p.1.2 p.2) - V 0 (mk4 (-1) p.1.1 p.1.2 p.2)) :=
      ((hV_cont 0).comp (continuous_mk4 continuous_const (continuous_fst.comp continuous_fst)
        (continuous_snd.comp continuous_fst) continuous_snd)).sub
      ((hV_cont 0).comp (continuous_mk4 continuous_const (continuous_fst.comp continuous_fst)
        (continuous_snd.comp continuous_fst) continuous_snd))
    have hV0_f0 : Continuous (fun p : (ℝ × ℝ) × ℝ => V₀ 0 (mk4 1 p.1.1 p.1.2 p.2) - V₀ 0 (mk4 (-1) p.1.1 p.1.2 p.2)) :=
      ((hV₀_contOn 0).comp_continuous (continuous_mk4 continuous_const (continuous_fst.comp continuous_fst)
        (continuous_snd.comp continuous_fst) continuous_snd) fun _ => norm_mk4_ge_one_of_coord_pm_one (Or.inl hp1)).sub
      ((hV₀_contOn 0).comp_continuous (continuous_mk4 continuous_const (continuous_fst.comp continuous_fst)
        (continuous_snd.comp continuous_fst) continuous_snd) fun _ => norm_mk4_ge_one_of_coord_pm_one (Or.inl hm1))
    have hV_f1 : Continuous (fun p : (ℝ × ℝ) × ℝ => V 1 (mk4 p.1.1 1 p.1.2 p.2) - V 1 (mk4 p.1.1 (-1) p.1.2 p.2)) :=
      ((hV_cont 1).comp (continuous_mk4 (continuous_fst.comp continuous_fst) continuous_const
        (continuous_snd.comp continuous_fst) continuous_snd)).sub
      ((hV_cont 1).comp (continuous_mk4 (continuous_fst.comp continuous_fst) continuous_const
        (continuous_snd.comp continuous_fst) continuous_snd))
    have hV0_f1 : Continuous (fun p : (ℝ × ℝ) × ℝ => V₀ 1 (mk4 p.1.1 1 p.1.2 p.2) - V₀ 1 (mk4 p.1.1 (-1) p.1.2 p.2)) :=
      ((hV₀_contOn 1).comp_continuous (continuous_mk4 (continuous_fst.comp continuous_fst) continuous_const
        (continuous_snd.comp continuous_fst) continuous_snd) fun _ => norm_mk4_ge_one_of_coord_pm_one (Or.inr (Or.inl hp1))).sub
      ((hV₀_contOn 1).comp_continuous (continuous_mk4 (continuous_fst.comp continuous_fst) continuous_const
        (continuous_snd.comp continuous_fst) continuous_snd) fun _ => norm_mk4_ge_one_of_coord_pm_one (Or.inr (Or.inl hm1)))
    have hV_f2 : Continuous (fun p : (ℝ × ℝ) × ℝ => V 2 (mk4 p.1.1 p.1.2 1 p.2) - V 2 (mk4 p.1.1 p.1.2 (-1) p.2)) :=
      ((hV_cont 2).comp (continuous_mk4 (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
        continuous_const continuous_snd)).sub
      ((hV_cont 2).comp (continuous_mk4 (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
        continuous_const continuous_snd))
    have hV0_f2 : Continuous (fun p : (ℝ × ℝ) × ℝ => V₀ 2 (mk4 p.1.1 p.1.2 1 p.2) - V₀ 2 (mk4 p.1.1 p.1.2 (-1) p.2)) :=
      ((hV₀_contOn 2).comp_continuous (continuous_mk4 (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
        continuous_const continuous_snd) fun _ => norm_mk4_ge_one_of_coord_pm_one (Or.inr (Or.inr (Or.inl hp1)))).sub
      ((hV₀_contOn 2).comp_continuous (continuous_mk4 (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
        continuous_const continuous_snd) fun _ => norm_mk4_ge_one_of_coord_pm_one (Or.inr (Or.inr (Or.inl hm1))))
    have hV_f3 : Continuous (fun p : (ℝ × ℝ) × ℝ => V 3 (mk4 p.1.1 p.1.2 p.2 1) - V 3 (mk4 p.1.1 p.1.2 p.2 (-1))) :=
      ((hV_cont 3).comp (continuous_mk4 (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
        continuous_snd continuous_const)).sub
      ((hV_cont 3).comp (continuous_mk4 (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
        continuous_snd continuous_const))
    have hV0_f3 : Continuous (fun p : (ℝ × ℝ) × ℝ => V₀ 3 (mk4 p.1.1 p.1.2 p.2 1) - V₀ 3 (mk4 p.1.1 p.1.2 p.2 (-1))) :=
      ((hV₀_contOn 3).comp_continuous (continuous_mk4 (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
        continuous_snd continuous_const) fun _ => norm_mk4_ge_one_of_coord_pm_one (Or.inr (Or.inr (Or.inr hp1)))).sub
      ((hV₀_contOn 3).comp_continuous (continuous_mk4 (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
        continuous_snd continuous_const) fun _ => norm_mk4_ge_one_of_coord_pm_one (Or.inr (Or.inr (Or.inr hm1))))
    unfold cubeFlux
    have hr0 : (fun b c d => (V 0 (mk4 1 b c d) - V₀ 0 (mk4 1 b c d)) -
        (V 0 (mk4 (-1) b c d) - V₀ 0 (mk4 (-1) b c d))) =
        fun b c d => (V 0 (mk4 1 b c d) - V 0 (mk4 (-1) b c d)) -
          (V₀ 0 (mk4 1 b c d) - V₀ 0 (mk4 (-1) b c d)) := by funext b c d; ring
    have hr1 : (fun a c d => (V 1 (mk4 a 1 c d) - V₀ 1 (mk4 a 1 c d)) -
        (V 1 (mk4 a (-1) c d) - V₀ 1 (mk4 a (-1) c d))) =
        fun a c d => (V 1 (mk4 a 1 c d) - V 1 (mk4 a (-1) c d)) -
          (V₀ 1 (mk4 a 1 c d) - V₀ 1 (mk4 a (-1) c d)) := by funext a c d; ring
    have hr2 : (fun a b d => (V 2 (mk4 a b 1 d) - V₀ 2 (mk4 a b 1 d)) -
        (V 2 (mk4 a b (-1) d) - V₀ 2 (mk4 a b (-1) d))) =
        fun a b d => (V 2 (mk4 a b 1 d) - V 2 (mk4 a b (-1) d)) -
          (V₀ 2 (mk4 a b 1 d) - V₀ 2 (mk4 a b (-1) d)) := by funext a b d; ring
    have hr3 : (fun a b c => (V 3 (mk4 a b c 1) - V₀ 3 (mk4 a b c 1)) -
        (V 3 (mk4 a b c (-1)) - V₀ 3 (mk4 a b c (-1)))) =
        fun a b c => (V 3 (mk4 a b c 1) - V 3 (mk4 a b c (-1))) -
          (V₀ 3 (mk4 a b c 1) - V₀ 3 (mk4 a b c (-1))) := by funext a b c; ring
    have hs0 := faceInt3_sub
      (f := fun b c d => V 0 (mk4 1 b c d) - V 0 (mk4 (-1) b c d))
      (g := fun b c d => V₀ 0 (mk4 1 b c d) - V₀ 0 (mk4 (-1) b c d)) hV_f0 hV0_f0
    have hs1 := faceInt3_sub
      (f := fun a c d => V 1 (mk4 a 1 c d) - V 1 (mk4 a (-1) c d))
      (g := fun a c d => V₀ 1 (mk4 a 1 c d) - V₀ 1 (mk4 a (-1) c d)) hV_f1 hV0_f1
    have hs2 := faceInt3_sub
      (f := fun a b d => V 2 (mk4 a b 1 d) - V 2 (mk4 a b (-1) d))
      (g := fun a b d => V₀ 2 (mk4 a b 1 d) - V₀ 2 (mk4 a b (-1) d)) hV_f2 hV0_f2
    have hs3 := faceInt3_sub
      (f := fun a b c => V 3 (mk4 a b c 1) - V 3 (mk4 a b c (-1)))
      (g := fun a b c => V₀ 3 (mk4 a b c 1) - V₀ 3 (mk4 a b c (-1))) hV_f3 hV0_f3
    rw [hr0, hr1, hr2, hr3, hs0, hs1, hs2, hs3]
    ring
  linarith [cubeFlux_V₀_pos]

end WhiteheadProof

end MicrotransitiveBanachSpacesAreHilbert.Problem15

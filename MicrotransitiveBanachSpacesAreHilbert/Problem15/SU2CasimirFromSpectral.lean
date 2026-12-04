/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic

/-!
# Pure-Kernel Discharge of `PeterWeylSU2CasimirDensity` (`C8c`) from `SpectralProjectionSelfAdjoint` (`C12`)

Proves `peterWeylSU2CasimirDensity_of_spectralProjection`: for any bounded skew-adjoint
representation `(j₁, j₂, j₃)` of `su(2)` (`[j₁, j₂] = 2 j₃` cyclically) on an arbitrary real
Hilbert space `H`, the Casimir eigenspaces `ker (Ω - m(m + 2) I)` (`Ω = -(j₁² + j₂² + j₃²)`,
`m ∈ ℕ`) have dense linear span in `H`, using only `SpectralProjectionSelfAdjoint` (`C12`) and
elementary `su(2)` ladder algebra (zero Peter–Weyl, zero measure theory, zero Lie integration).

Also proves `spectralProjectionSelfAdjoint_real_of_complex` and
`spectralProjectionSelfAdjoint_of_complex`: both the real-Hilbert-space and the general
`[RCLike 𝕜]` spectral projection statements (`SpectralProjectionSelfAdjoint`) follow purely in
Lean from the complex-Hilbert-space spectral projection statement via `Complexify H`, rank-1
commutant symmetry on `ker(T_ℂ - a I)`, and `RCLike.I_mul_I_ax` field transport, matching the
open-access complex spectral theorem of Teschl (*Mathematical Methods in Quantum Mechanics*,
2nd ed., AMS GSM 157, 2014, Thm. 3.6 & Lem. 4.5 / Cor. 4.7).

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace InnerProduct ComplexConjugate

universe u

/-! ## 1. Complexification of a Real Hilbert Space -/

/-- Complexification `K ⊕ i K` of a real Hilbert space `K`. -/
structure Complexify (K : Type u) where
  re : K
  im : K

namespace Complexify

section AddGroup

variable {K : Type u}

@[ext]
theorem ext {z w : Complexify K} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; congr

variable [AddCommGroup K]

instance : Zero (Complexify K) := ⟨⟨0, 0⟩⟩
instance : Add (Complexify K) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (Complexify K) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (Complexify K) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩

@[simp] theorem zero_re : (0 : Complexify K).re = 0 := rfl
@[simp] theorem zero_im : (0 : Complexify K).im = 0 := rfl
@[simp] theorem add_re (z w : Complexify K) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : Complexify K) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : Complexify K) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : Complexify K) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : Complexify K) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : Complexify K) : (z - w).im = z.im - w.im := rfl

instance : AddCommGroup (Complexify K) where
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := ext (zero_add _) (zero_add _)
  add_zero a := ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

/-- Coordinatewise complex conjugation on `Complexify K`. -/
def cconj (z : Complexify K) : Complexify K := ⟨z.re, -z.im⟩

@[simp] theorem cconj_re (z : Complexify K) : (cconj z).re = z.re := rfl
@[simp] theorem cconj_im (z : Complexify K) : (cconj z).im = -z.im := rfl

@[simp] theorem cconj_zero : cconj (0 : Complexify K) = 0 := by
  apply ext <;> simp

theorem cconj_cconj (z : Complexify K) : cconj (cconj z) = z := by
  apply ext <;> simp

theorem cconj_add (z w : Complexify K) : cconj (z + w) = cconj z + cconj w := by
  apply ext <;> simp; abel

end AddGroup

section ModuleC

variable {K : Type u} [AddCommGroup K] [Module ℝ K]

instance : SMul ℂ (Complexify K) :=
  ⟨fun c z => ⟨c.re • z.re - c.im • z.im, c.re • z.im + c.im • z.re⟩⟩

@[simp] theorem smul_re (c : ℂ) (z : Complexify K) :
    (c • z).re = c.re • z.re - c.im • z.im := rfl
@[simp] theorem smul_im (c : ℂ) (z : Complexify K) :
    (c • z).im = c.re • z.im + c.im • z.re := rfl

instance : Module ℂ (Complexify K) where
  one_smul z := ext (by simp) (by simp)
  mul_smul c d z := by
    apply ext <;>
    · simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im,
        sub_smul, add_smul, smul_sub, smul_add, mul_smul]
      abel
  smul_zero c := ext (by simp) (by simp)
  smul_add c z w := by
    apply ext <;>
    · simp only [smul_re, smul_im, add_re, add_im, smul_add]
      abel
  add_smul c d z := by
    apply ext <;>
    · simp only [smul_re, smul_im, add_re, add_im, Complex.add_re, Complex.add_im, add_smul]
      abel
  zero_smul z := ext (by simp) (by simp)

theorem cconj_smul (c : ℂ) (z : Complexify K) : cconj (c • z) = starRingEnd ℂ c • cconj z := by
  apply ext <;>
  · simp only [cconj_re, cconj_im, smul_re, smul_im, Complex.conj_re, Complex.conj_im,
      neg_smul, smul_neg]
    abel

end ModuleC

section Hilbert

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Sesquilinear inner product on `Complexify K` (conjugate-linear in 1st argument). -/
def ip (z w : Complexify K) : ℂ :=
  ⟨⟪z.re, w.re⟫_ℝ + ⟪z.im, w.im⟫_ℝ, ⟪z.re, w.im⟫_ℝ - ⟪z.im, w.re⟫_ℝ⟩

@[simp] theorem ip_re (z w : Complexify K) :
    (ip z w).re = ⟪z.re, w.re⟫_ℝ + ⟪z.im, w.im⟫_ℝ := rfl
@[simp] theorem ip_im (z w : Complexify K) :
    (ip z w).im = ⟪z.re, w.im⟫_ℝ - ⟪z.im, w.re⟫_ℝ := rfl

theorem ip_conj_symm (z w : Complexify K) : starRingEnd ℂ (ip w z) = ip z w := by
  apply Complex.ext
  · simp only [Complex.conj_re, ip_re, real_inner_comm]
  · simp only [Complex.conj_im, ip_im, real_inner_comm]; ring

theorem ip_re_self (z : Complexify K) : (ip z z).re = ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 := by
  simp only [ip_re, real_inner_self_eq_norm_sq]

theorem ip_re_nonneg (z : Complexify K) : 0 ≤ (ip z z).re := by
  rw [ip_re_self]; positivity

theorem ip_add_left (z₁ z₂ w : Complexify K) :
    ip (z₁ + z₂) w = ip z₁ w + ip z₂ w := by
  apply Complex.ext <;>
  · simp only [ip_re, ip_im, add_re, add_im, Complex.add_re, Complex.add_im, inner_add_left]
    ring

theorem ip_smul_left (c : ℂ) (z w : Complexify K) :
    ip (c • z) w = starRingEnd ℂ c * ip z w := by
  apply Complex.ext <;>
  · simp only [ip_re, ip_im, smul_re, smul_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, inner_sub_left, inner_add_left, real_inner_smul_left]
    ring

theorem ip_definite (z : Complexify K) (hz : ip z z = 0) : z = 0 := by
  have hre : ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 = 0 := by
    have := congrArg Complex.re hz
    simpa [ip_re_self] using this
  have h1 : ‖z.re‖ = 0 := by nlinarith [sq_nonneg ‖z.re‖, sq_nonneg ‖z.im‖, norm_nonneg z.re]
  have h2 : ‖z.im‖ = 0 := by nlinarith [sq_nonneg ‖z.re‖, sq_nonneg ‖z.im‖, norm_nonneg z.im]
  exact ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2)

/-- `InnerProductSpace.Core` for `Complexify K`. -/
@[instance_reducible]
def core (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℝ K] :
    InnerProductSpace.Core ℂ (Complexify K) where
  inner := ip
  conj_inner_symm := ip_conj_symm
  re_inner_nonneg := ip_re_nonneg
  add_left := ip_add_left
  smul_left := fun x y c => ip_smul_left c x y
  definite := ip_definite

noncomputable instance : NormedAddCommGroup (Complexify K) :=
  (core K).toNormedAddCommGroup

noncomputable instance : NormedSpace ℂ (Complexify K) where
  norm_smul_le c z := by
    change Real.sqrt (ip (c • z) (c • z)).re ≤ ‖c‖ * Real.sqrt (ip z z).re
    have hcc : ip (c • z) (c • z) = ((‖c‖ ^ 2 : ℝ) : ℂ) * ip z z := by
      have h1 := ip_smul_left c z (c • z)
      have h2 : ip z (c • z) = c * ip z z := by
        rw [← ip_conj_symm, ip_smul_left, map_mul, RingHomCompTriple.comp_apply,
          RingHom.id_apply, ip_conj_symm]
      rw [h1, h2, ← mul_assoc, RCLike.conj_mul]
      change ((‖c‖ : ℂ) ^ 2) * ip z z = ((‖c‖ ^ 2 : ℝ) : ℂ) * ip z z
      rw [Complex.ofReal_pow]
    rw [hcc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

noncomputable instance : InnerProductSpace ℂ (Complexify K) where
  toNormedSpace := inferInstance
  inner := ip
  norm_sq_eq_re_inner z := by
    change (Real.sqrt (ip z z).re) ^ 2 = (ip z z).re
    exact Real.sq_sqrt (ip_re_nonneg z)
  conj_inner_symm := ip_conj_symm
  add_left := ip_add_left
  smul_left := fun x y c => ip_smul_left c x y

theorem inner_eq_ip (z w : Complexify K) : ⟪z, w⟫_ℂ = ip z w := rfl

theorem norm_sq_eq (z : Complexify K) : ‖z‖ ^ 2 = ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq_ip]
  exact ip_re_self z

theorem norm_re_le (z : Complexify K) : ‖z.re‖ ≤ ‖z‖ := by
  have hsq : ‖z.re‖ ^ 2 ≤ ‖z‖ ^ 2 := by rw [norm_sq_eq]; linarith [sq_nonneg ‖z.im‖]
  nlinarith [norm_nonneg z.re, norm_nonneg z]

theorem norm_im_le (z : Complexify K) : ‖z.im‖ ≤ ‖z‖ := by
  have hsq : ‖z.im‖ ^ 2 ≤ ‖z‖ ^ 2 := by rw [norm_sq_eq]; linarith [sq_nonneg ‖z.re‖]
  nlinarith [norm_nonneg z.im, norm_nonneg z]

theorem norm_le_add (z : Complexify K) : ‖z‖ ≤ ‖z.re‖ + ‖z.im‖ := by
  have hsq : ‖z‖ ^ 2 ≤ (‖z.re‖ + ‖z.im‖) ^ 2 := by
    rw [norm_sq_eq]
    nlinarith [norm_nonneg z.re, norm_nonneg z.im]
  nlinarith [norm_nonneg z, norm_nonneg z.re, norm_nonneg z.im]

theorem inner_cconj (z w : Complexify K) : ⟪cconj z, cconj w⟫_ℂ = starRingEnd ℂ ⟪z, w⟫_ℂ := by
  apply Complex.ext
  · simp only [inner_eq_ip, ip_re, cconj_re, cconj_im, Complex.conj_re, inner_neg_left,
      inner_neg_right, neg_neg]
  · simp only [inner_eq_ip, ip_im, cconj_re, cconj_im, Complex.conj_im, inner_neg_left,
      inner_neg_right]
    ring

theorem norm_cconj (z : Complexify K) : ‖cconj z‖ = ‖z‖ := by
  have hsq : ‖cconj z‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [norm_sq_eq, cconj_re, cconj_im, norm_neg]
  nlinarith [norm_nonneg (cconj z), norm_nonneg z]

instance [CompleteSpace K] : CompleteSpace (Complexify K) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hre_c : CauchySeq (fun n => (u n).re) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    calc dist (u m).re (u n).re = ‖(u m - u n).re‖ := by rw [dist_eq_norm]; rfl
      _ ≤ ‖u m - u n‖ := norm_re_le _
      _ = dist (u m) (u n) := (dist_eq_norm _ _).symm
      _ < ε := hN m hm n hn
  have him_c : CauchySeq (fun n => (u n).im) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    calc dist (u m).im (u n).im = ‖(u m - u n).im‖ := by rw [dist_eq_norm]; rfl
      _ ≤ ‖u m - u n‖ := norm_im_le _
      _ = dist (u m) (u n) := (dist_eq_norm _ _).symm
      _ < ε := hN m hm n hn
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hre_c
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete him_c
  refine ⟨⟨a, b⟩, ?_⟩
  rw [Metric.tendsto_atTop] at ha hb ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [dist_eq_norm] at h1 h2 ⊢
  calc ‖u n - ⟨a, b⟩‖ ≤ ‖(u n - ⟨a, b⟩).re‖ + ‖(u n - ⟨a, b⟩).im‖ := norm_le_add _
    _ = ‖(u n).re - a‖ + ‖(u n).im - b‖ := rfl
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Complex-linear lift of a bounded real-linear operator `T : K →L[ℝ] K`. -/
noncomputable def liftCLM (T : K →L[ℝ] K) : Complexify K →L[ℂ] Complexify K :=
  LinearMap.mkContinuous
    { toFun := fun z => ⟨T z.re, T z.im⟩
      map_add' := fun z w => ext (map_add T _ _) (map_add T _ _)
      map_smul' := fun c z => by
        apply ext
        · simp only [smul_re, map_sub, map_smul, RingHom.id_apply]
        · simp only [smul_im, map_add, map_smul, RingHom.id_apply] }
    ‖T‖ fun z => by
      change ‖(⟨T z.re, T z.im⟩ : Complexify K)‖ ≤ ‖T‖ * ‖z‖
      have hsq : ‖(⟨T z.re, T z.im⟩ : Complexify K)‖ ^ 2 ≤ (‖T‖ * ‖z‖) ^ 2 := by
        rw [norm_sq_eq, mul_pow, norm_sq_eq]
        have h1 : ‖T z.re‖ ^ 2 ≤ (‖T‖ * ‖z.re‖) ^ 2 := by
          nlinarith [T.le_opNorm z.re, norm_nonneg (T z.re), norm_nonneg T, norm_nonneg z.re]
        have h2 : ‖T z.im‖ ^ 2 ≤ (‖T‖ * ‖z.im‖) ^ 2 := by
          nlinarith [T.le_opNorm z.im, norm_nonneg (T z.im), norm_nonneg T, norm_nonneg z.im]
        nlinarith
      have hnn : 0 ≤ ‖T‖ * ‖z‖ := mul_nonneg (norm_nonneg T) (norm_nonneg z)
      nlinarith [norm_nonneg (⟨T z.re, T z.im⟩ : Complexify K), hnn]

@[simp] theorem liftCLM_re (T : K →L[ℝ] K) (z : Complexify K) :
    (liftCLM T z).re = T z.re := rfl
@[simp] theorem liftCLM_im (T : K →L[ℝ] K) (z : Complexify K) :
    (liftCLM T z).im = T z.im := rfl

theorem liftCLM_cconj (T : K →L[ℝ] K) (z : Complexify K) :
    liftCLM T (cconj z) = cconj (liftCLM T z) := by
  apply ext <;> simp

theorem liftCLM_add (S T : K →L[ℝ] K) : liftCLM (S + T) = liftCLM S + liftCLM T := by
  apply ContinuousLinearMap.ext; intro z; apply ext <;> simp

theorem liftCLM_sub (S T : K →L[ℝ] K) : liftCLM (S - T) = liftCLM S - liftCLM T := by
  apply ContinuousLinearMap.ext; intro z; apply ext <;> simp

theorem liftCLM_neg (T : K →L[ℝ] K) : liftCLM (-T) = -liftCLM T := by
  apply ContinuousLinearMap.ext; intro z; apply ext <;> simp

theorem liftCLM_mul (S T : K →L[ℝ] K) : liftCLM (S * T) = liftCLM S * liftCLM T := by
  apply ContinuousLinearMap.ext; intro z; apply ext <;> rfl

theorem liftCLM_smul_real (r : ℝ) (T : K →L[ℝ] K) :
    liftCLM (r • T) = (r : ℂ) • liftCLM T := by
  apply ContinuousLinearMap.ext; intro z; apply ext
  · simp only [liftCLM_re, smul_apply, smul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_smul, sub_zero]
  · simp only [liftCLM_im, smul_apply, smul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_smul, add_zero]

theorem liftCLM_adjoint [CompleteSpace K] (T : K →L[ℝ] K) :
    ContinuousLinearMap.adjoint (liftCLM T) = liftCLM (ContinuousLinearMap.adjoint T) := by
  apply ContinuousLinearMap.ext
  intro z
  apply ext_inner_right ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  apply Complex.ext
  · simp only [inner_eq_ip, ip_re, liftCLM_re, liftCLM_im,
      ContinuousLinearMap.adjoint_inner_left]
  · simp only [inner_eq_ip, ip_im, liftCLM_re, liftCLM_im,
      ContinuousLinearMap.adjoint_inner_left]

end Hilbert

end Complexify

/-! ## 2. Elementary Self-Adjoint Bounds and Sylvester Separation Lemma -/

section Sylvester

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem adjoint_smul_clm (c : ℂ) (T : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (c • T) = starRingEnd ℂ c • ContinuousLinearMap.adjoint T := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [smul_apply, inner_smul_right, inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, Complex.conj_conj]

private theorem adjoint_one_clm :
    ContinuousLinearMap.adjoint (1 : H →L[ℂ] H) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  rfl

omit [CompleteSpace H] in
private theorem complex_re_inner_self (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 :=
  (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

private theorem complex_abs_re_le_norm (z : ℂ) : |z.re| ≤ ‖z‖ :=
  RCLike.abs_re_le_norm z

private theorem complex_re_le_norm (z : ℂ) : z.re ≤ ‖z‖ :=
  (le_abs_self z.re).trans (complex_abs_re_le_norm z)

/-- An orthogonal projection (`R² = R`, `R† = R`) is contractive: `‖R v‖ ≤ ‖v‖`. -/
private theorem norm_orth_proj_le {R : H →L[ℂ] H}
    (hR2 : R * R = R) (hR_sa : ContinuousLinearMap.adjoint R = R) (v : H) :
    ‖R v‖ ≤ ‖v‖ := by
  have hsq : ‖R v‖ ^ 2 ≤ ‖R v‖ * ‖v‖ := by
    have hinner : ⟪R v, R v⟫_ℂ = ⟪R v, v⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hR_sa]
      have hRR : R (R v) = R v := congrArg (fun T : H →L[ℂ] H => T v) hR2
      rw [hRR]
    calc ‖R v‖ ^ 2 = (⟪R v, R v⟫_ℂ).re := (complex_re_inner_self (R v)).symm
      _ = (⟪R v, v⟫_ℂ).re := by rw [hinner]
      _ ≤ ‖⟪R v, v⟫_ℂ‖ := complex_re_le_norm _
      _ ≤ ‖R v‖ * ‖v‖ := norm_inner_le_norm _ _
  nlinarith [norm_nonneg (R v), norm_nonneg v]

/-- Positive-semidefinite norm bound on an invariant projection range: if `S† = S`, `Q² = Q`,
`Q S = S Q`, `α > 0`, and `0 ≤ Re ⟪S (Q u), Q u⟫ ≤ α ‖Q u‖²` for all `u`, then
`‖S (Q u)‖ ≤ α ‖Q u‖`. -/
private theorem norm_le_of_psd_le {S Q : H →L[ℂ] H} {α : ℝ} (hα : 0 < α)
    (hS_sa : ContinuousLinearMap.adjoint S = S)
    (hQ2 : Q * Q = Q) (hQS : Q * S = S * Q)
    (hlo : ∀ u : H, 0 ≤ (⟪S (Q u), Q u⟫_ℂ).re)
    (hhi : ∀ u : H, (⟪S (Q u), Q u⟫_ℂ).re ≤ α * ‖Q u‖ ^ 2)
    (u : H) :
    ‖S (Q u)‖ ≤ α * ‖Q u‖ := by
  set x : H := Q u
  have hQx : Q x = x := congrArg (fun T : H →L[ℂ] H => T u) hQ2
  have hQSx : Q (S x) = S x := by
    have h1 := congrArg (fun T : H →L[ℂ] H => T x) hQS
    change Q (S x) = S (Q x) at h1
    rw [h1, hQx]
  set t : ℝ := α⁻¹
  set w : H := x - (t : ℂ) • S x
  have hQw : Q w = w := by
    simp only [w, map_sub, map_smul, hQx, hQSx]
  have hnn : 0 ≤ (⟪S w, w⟫_ℂ).re := by
    have := hlo w
    rwa [hQw] at this
  have hSS_inner : ⟪S (S x), x⟫_ℂ = ⟪S x, S x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hS_sa]
  have hS_norm_sq : (⟪S x, S x⟫_ℂ).re = ‖S x‖ ^ 2 := complex_re_inner_self (S x)
  have hexp : (⟪S w, w⟫_ℂ).re =
      (⟪S x, x⟫_ℂ).re - 2 * t * ‖S x‖ ^ 2 + t ^ 2 * (⟪S (S x), S x⟫_ℂ).re := by
    have hSw : S w = S x - (t : ℂ) • S (S x) := by simp [w, map_sub]
    rw [hSw]
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hSS_inner, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hS_norm_sq]
    ring
  have h1 : (⟪S x, x⟫_ℂ).re ≤ α * ‖x‖ ^ 2 := hhi u
  have h2 : (⟪S (S x), S x⟫_ℂ).re ≤ α * ‖S x‖ ^ 2 := by
    have := hhi (S x); rwa [hQSx] at this
  have h3 : 0 ≤ α * ‖x‖ ^ 2 - 2 * t * ‖S x‖ ^ 2 + t ^ 2 * (α * ‖S x‖ ^ 2) := by
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith [hnn, hexp, h1, mul_le_mul_of_nonneg_left h2 ht2]
  have h4 : t ^ 2 * (α * ‖S x‖ ^ 2) = t * ‖S x‖ ^ 2 := by
    simp only [t]; field_simp [hα.ne']
  have h5 : t * ‖S x‖ ^ 2 ≤ α * ‖x‖ ^ 2 := by linarith
  have h6 : ‖S x‖ ^ 2 ≤ (α * ‖x‖) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h5 hα.le
    have hmul : α * (t * ‖S x‖ ^ 2) = ‖S x‖ ^ 2 := by
      simp only [t]; field_simp [hα.ne']
    nlinarith
  have hnn_rhs : 0 ≤ α * ‖x‖ := mul_nonneg hα.le (norm_nonneg x)
  nlinarith [norm_nonneg (S x), hnn_rhs]

/-- Coercive operator on an invariant projection range is bounded below and surjective onto `ran R`. -/
private theorem coercive_on_range_surj {T R : H →L[ℂ] H} {γ : ℝ} (hγ : 0 < γ)
    (hR2 : R * R = R) (hRT : R * T = T * R)
    (hlo : ∀ v : H, γ * ‖R v‖ ^ 2 ≤ (⟪T (R v), R v⟫_ℂ).re) :
    (∀ v : H, γ * ‖R v‖ ≤ ‖T (R v)‖) ∧ (∀ v : H, ∃ u : H, T (R u) = R v) := by
  have hlb : ∀ v : H, γ * ‖R v‖ ≤ ‖T (R v)‖ := fun v => by
    have h1 : γ * ‖R v‖ ^ 2 ≤ ‖T (R v)‖ * ‖R v‖ := calc
      γ * ‖R v‖ ^ 2 ≤ (⟪T (R v), R v⟫_ℂ).re := hlo v
      _ ≤ ‖⟪T (R v), R v⟫_ℂ‖ := complex_re_le_norm _
      _ ≤ ‖T (R v)‖ * ‖R v‖ := norm_inner_le_norm _ _
    nlinarith [norm_nonneg (R v), norm_nonneg (T (R v))]
  refine ⟨hlb, ?_⟩
  set V : Submodule ℂ H := LinearMap.range ((T * R : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have hR_V : ∀ w ∈ V, R w = w := by
    rintro w ⟨u, rfl⟩
    change R (T (R u)) = T (R u)
    have h1 := congrArg (fun S : H →L[ℂ] H => S (R u)) hRT
    change R (T (R u)) = T (R (R u)) at h1
    have h2 : R (R u) = R u := congrArg (fun S : H →L[ℂ] H => S u) hR2
    rw [h1, h2]
  have hV_closed : IsClosed (V : Set H) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    have hseq : ∀ n : ℕ, ∃ u : H, dist (T (R u)) y < 1 / ((n : ℝ) + 1) := fun n => by
      obtain ⟨w, ⟨u, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hy (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨u, by simpa [dist_comm] using hdist⟩
    choose u hu using hseq
    have hTR_tend : Tendsto (fun n => T (R (u n))) atTop (nhds y) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => (hu n).trans ?_⟩
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h1 : 1 < ε * (N : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hN
      nlinarith
    have hRu_cauchy : CauchySeq (fun n => R (u n)) := by
      have hTR_cauchy : CauchySeq (fun n => T (R (u n))) := hTR_tend.cauchySeq
      rw [Metric.cauchySeq_iff] at hTR_cauchy ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hTR_cauchy (γ * ε) (mul_pos hγ hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdiff : γ * ‖R (u m) - R (u n)‖ ≤ ‖T (R (u m)) - T (R (u n))‖ := by
        have := hlb (u m - u n)
        simpa only [map_sub] using this
      have hdist := hN m hm n hn
      rw [dist_eq_norm] at hdist ⊢
      nlinarith
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hRu_cauchy
    have hRw : R w = w := by
      have h1 : Tendsto (fun n => R (R (u n))) atTop (nhds (R w)) :=
        (R.continuous.tendsto w).comp hw
      have h2 : (fun n => R (R (u n))) = fun n => R (u n) := by
        funext n; exact congrArg (fun S : H →L[ℂ] H => S (u n)) hR2
      rw [h2] at h1
      exact tendsto_nhds_unique h1 hw
    have hTw : T (R w) = y := by
      have h1 : Tendsto (fun n => T (R (u n))) atTop (nhds (T w)) :=
        (T.continuous.tendsto w).comp hw
      rw [hRw]
      exact tendsto_nhds_unique h1 hTR_tend
    exact ⟨w, hTw⟩
  have : CompleteSpace V := hV_closed.completeSpace_coe
  intro v
  set p : H := V.starProjection (R v)
  have hpV : p ∈ V := Submodule.starProjection_apply_mem V (R v)
  set z : H := R v - p
  have hRz : R z = z := by
    simp only [z, map_sub, hR_V p hpV]
    have hRR : R (R v) = R v := congrArg (fun S : H →L[ℂ] H => S v) hR2
    rw [hRR]
  have hz_orth : z ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal (R v)
  have hTz_mem : T (R z) ∈ V := ⟨z, rfl⟩
  have hinner0 : ⟪T (R z), z⟫_ℂ = 0 := (Submodule.mem_orthogonal V z).mp hz_orth (T (R z)) hTz_mem
  have hinner0' : ⟪T (R z), R z⟫_ℂ = 0 := (congrArg (fun u => ⟪T (R z), u⟫_ℂ) hRz).trans hinner0
  have hle0 : γ * ‖R z‖ ^ 2 ≤ 0 := by
    have := hlo z
    rw [hinner0', Complex.zero_re] at this
    exact this
  have hRz0 : ‖R z‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖R z‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
    linarith [mul_pos hγ hpos]
  have hz0 : z = 0 := by rw [← hRz]; exact norm_eq_zero.mp hRz0
  have hRv_eq : R v = p := sub_eq_zero.mp hz0
  rw [hRv_eq]
  exact hpV

/-- **Sylvester separation lemma:** If `B₁, B₂` are bounded self-adjoint on a complex Hilbert space,
`Q, R` are orthogonal projections commuting with `B₁, B₂` respectively, `B₁ * X = X * B₂`,
`B₁ ≤ b` on `ran Q`, `B₂ ≥ c` on `ran R`, and `b < c`, then `Q * X * R = 0`. -/
private theorem sylvester_separation
    {B₁ B₂ X Q R : H →L[ℂ] H} {b c : ℝ}
    (hB₁_sa : ContinuousLinearMap.adjoint B₁ = B₁)
    (hQ2 : Q * Q = Q) (hQB₁ : Q * B₁ = B₁ * Q)
    (hR2 : R * R = R) (hR_sa : ContinuousLinearMap.adjoint R = R) (hRB₂ : R * B₂ = B₂ * R)
    (hinter : B₁ * X = X * B₂)
    (hb : ∀ u : H, (⟪B₁ (Q u), Q u⟫_ℂ).re ≤ b * ‖Q u‖ ^ 2)
    (hc : ∀ v : H, c * ‖R v‖ ^ 2 ≤ (⟪B₂ (R v), R v⟫_ℂ).re)
    (hbc : b < c) :
    Q * X * R = 0 := by
  set M : ℝ := (b + c) / 2
  set δ : ℝ := (c - b) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  set C : ℝ := ‖B₁ - (M : ℂ) • (1 : H →L[ℂ] H)‖ + ‖B₂ - (M : ℂ) • (1 : H →L[ℂ] H)‖ + δ + 1
  have hC_sub_pos : 0 < C - δ := by
    have : C - δ = ‖B₁ - (M : ℂ) • (1 : H →L[ℂ] H)‖ + ‖B₂ - (M : ℂ) • (1 : H →L[ℂ] H)‖ + 1 := by
      simp only [C]; ring
    rw [this]; positivity
  have hC_add_pos : 0 < C + δ := by linarith
  set T₁ : H →L[ℂ] H := B₁ + ((C - M : ℝ) : ℂ) • (1 : H →L[ℂ] H)
  set T₂ : H →L[ℂ] H := B₂ + ((C - M : ℝ) : ℂ) • (1 : H →L[ℂ] H)
  have hT₁_sa : ContinuousLinearMap.adjoint T₁ = T₁ := by
    simp only [T₁, map_add, adjoint_smul_clm, adjoint_one_clm, hB₁_sa, Complex.conj_ofReal]
  have hQT₁ : Q * T₁ = T₁ * Q := by
    simp only [T₁, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hQB₁]
  have hRT₂ : R * T₂ = T₂ * R := by
    simp only [T₂, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hRB₂]
  have hT_inter : T₁ * X = X * T₂ := by
    simp only [T₁, T₂, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hinter]
  have hT₁_lo : ∀ u : H, 0 ≤ (⟪T₁ (Q u), Q u⟫_ℂ).re := fun u => by
    have hsplit : T₁ (Q u) = (B₁ - (M : ℂ) • (1 : H →L[ℂ] H)) (Q u) + (C : ℂ) • Q u := by
      simp only [T₁, add_apply, sub_apply, smul_apply, one_apply_eq_self, Complex.ofReal_sub,
        sub_smul]
      abel
    rw [hsplit, inner_add_left, inner_smul_left, Complex.add_re, Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      complex_re_inner_self]
    have hnorm : -‖B₁ - (M : ℂ) • (1 : H →L[ℂ] H)‖ * ‖Q u‖ ^ 2 ≤
        (⟪(B₁ - (M : ℂ) • (1 : H →L[ℂ] H)) (Q u), Q u⟫_ℂ).re := by
      have h1 : |(⟪(B₁ - (M : ℂ) • (1 : H →L[ℂ] H)) (Q u), Q u⟫_ℂ).re| ≤
          ‖B₁ - (M : ℂ) • (1 : H →L[ℂ] H)‖ * ‖Q u‖ ^ 2 := calc
        |(⟪(B₁ - (M : ℂ) • (1 : H →L[ℂ] H)) (Q u), Q u⟫_ℂ).re|
            ≤ ‖⟪(B₁ - (M : ℂ) • (1 : H →L[ℂ] H)) (Q u), Q u⟫_ℂ‖ := complex_abs_re_le_norm _
        _ ≤ ‖(B₁ - (M : ℂ) • (1 : H →L[ℂ] H)) (Q u)‖ * ‖Q u‖ := norm_inner_le_norm _ _
        _ ≤ (‖B₁ - (M : ℂ) • (1 : H →L[ℂ] H)‖ * ‖Q u‖) * ‖Q u‖ :=
            mul_le_mul_of_nonneg_right ((B₁ - (M : ℂ) • (1 : H →L[ℂ] H)).le_opNorm _) (norm_nonneg _)
        _ = ‖B₁ - (M : ℂ) • (1 : H →L[ℂ] H)‖ * ‖Q u‖ ^ 2 := by ring
      linarith [(abs_le.mp h1).1]
    have hCge : ‖B₁ - (M : ℂ) • (1 : H →L[ℂ] H)‖ ≤ C := by
      simp only [C]; linarith [norm_nonneg (B₂ - (M : ℂ) • (1 : H →L[ℂ] H))]
    nlinarith [sq_nonneg ‖Q u‖]
  have hT₁_hi : ∀ u : H, (⟪T₁ (Q u), Q u⟫_ℂ).re ≤ (C - δ) * ‖Q u‖ ^ 2 := fun u => by
    have hsplit : T₁ (Q u) = B₁ (Q u) + ((C - M : ℝ) : ℂ) • Q u := by
      simp only [T₁, add_apply, smul_apply, one_apply_eq_self]
    rw [hsplit, inner_add_left, inner_smul_left, Complex.add_re, Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      complex_re_inner_self]
    have hCM : b + (C - M) = C - δ := by simp only [M, δ]; ring
    nlinarith [hb u, sq_nonneg ‖Q u‖]
  have hT₁_norm : ∀ u : H, ‖T₁ (Q u)‖ ≤ (C - δ) * ‖Q u‖ :=
    norm_le_of_psd_le hC_sub_pos hT₁_sa hQ2 hQT₁ hT₁_lo hT₁_hi
  have hT₂_lo : ∀ v : H, (C + δ) * ‖R v‖ ^ 2 ≤ (⟪T₂ (R v), R v⟫_ℂ).re := fun v => by
    have hsplit : T₂ (R v) = B₂ (R v) + ((C - M : ℝ) : ℂ) • R v := by
      simp only [T₂, add_apply, smul_apply, one_apply_eq_self]
    rw [hsplit, inner_add_left, inner_smul_left, Complex.add_re, Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      complex_re_inner_self]
    have hCM : c + (C - M) = C + δ := by simp only [M, δ]; ring
    nlinarith [hc v, sq_nonneg ‖R v‖]
  obtain ⟨hT₂_lb, hT₂_surj⟩ := coercive_on_range_surj hC_add_pos hR2 hRT₂ hT₂_lo
  set Y : H →L[ℂ] H := Q * X * R
  have hQY : Q * Y = Y := by simp only [Y, ← mul_assoc, hQ2]
  have hYR : Y * R = Y := by simp only [Y, mul_assoc, hR2]
  have hY_inter : T₁ * Y = Y * T₂ := by
    calc T₁ * (Q * X * R) = (T₁ * Q) * X * R := by simp only [mul_assoc]
      _ = (Q * T₁) * X * R := by rw [← hQT₁]
      _ = Q * (T₁ * X) * R := by simp only [mul_assoc]
      _ = Q * (X * T₂) * R := by rw [hT_inter]
      _ = Q * X * (T₂ * R) := by simp only [mul_assoc]
      _ = Q * X * (R * T₂) := by rw [← hRT₂]
      _ = (Q * X * R) * T₂ := by simp only [mul_assoc]
  have hY_le : ‖Y‖ ≤ ((C - δ) / (C + δ)) * ‖Y‖ := by
    refine ContinuousLinearMap.opNorm_le_bound Y (by positivity) fun v => ?_
    obtain ⟨u, hu⟩ := hT₂_surj v
    have hQYu : Q (Y (R u)) = Y (R u) := congrArg (fun S : H →L[ℂ] H => S (R u)) hQY
    have hYv : Y v = T₁ (Q (Y (R u))) := by
      have h1 : Y v = Y (R v) := (congrArg (fun S : H →L[ℂ] H => S v) hYR).symm
      have h2 : Y (T₂ (R u)) = T₁ (Y (R u)) :=
        (congrArg (fun S : H →L[ℂ] H => S (R u)) hY_inter).symm
      rw [h1, ← hu, h2, hQYu]
    have hstep1 : ‖Y v‖ ≤ (C - δ) * (‖Y‖ * ‖R u‖) := by
      rw [hYv]
      calc ‖T₁ (Q (Y (R u)))‖ ≤ (C - δ) * ‖Q (Y (R u))‖ := hT₁_norm _
        _ = (C - δ) * ‖Y (R u)‖ := by rw [hQYu]
        _ ≤ (C - δ) * (‖Y‖ * ‖R u‖) :=
            mul_le_mul_of_nonneg_left (Y.le_opNorm _) hC_sub_pos.le
    have hstep2 : (C + δ) * ‖R u‖ ≤ ‖v‖ := calc
      (C + δ) * ‖R u‖ ≤ ‖T₂ (R u)‖ := hT₂_lb u
      _ = ‖R v‖ := by rw [hu]
      _ ≤ ‖v‖ := norm_orth_proj_le hR2 hR_sa v
    have hmul : (C + δ) * ‖Y v‖ ≤ (C - δ) * ‖Y‖ * ‖v‖ := by
      calc (C + δ) * ‖Y v‖ ≤ (C + δ) * ((C - δ) * (‖Y‖ * ‖R u‖)) :=
            mul_le_mul_of_nonneg_left hstep1 hC_add_pos.le
        _ = (C - δ) * ‖Y‖ * ((C + δ) * ‖R u‖) := by ring
        _ ≤ (C - δ) * ‖Y‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hC_add_pos]
    linarith
  have hY_zero : ‖Y‖ = 0 := by
    have h1 : (C + δ) * ‖Y‖ ≤ (C - δ) * ‖Y‖ := by
      have := mul_le_mul_of_nonneg_left hY_le hC_add_pos.le
      have hsimp : (C + δ) * ((C - δ) / (C + δ) * ‖Y‖) = (C - δ) * ‖Y‖ := by
        field_simp [hC_add_pos.ne']
      linarith
    nlinarith [norm_nonneg Y]
  exact norm_eq_zero.mp hY_zero

end Sylvester

/-! ## 3. Complex `su(2)` Ladder Contradiction via `C12` -/

section ComplexSU2

private theorem exists_last_nonzero {α : Type*} [Zero α] (f : ℕ → α)
    (h0 : f 0 ≠ 0) {N : ℕ} (hN : f N = 0) :
    ∃ k : ℕ, f k ≠ 0 ∧ f (k + 1) = 0 := by
  induction N with
  | zero => exact absurd hN h0
  | succ n ih =>
    by_cases hn : f n = 0
    · exact ih hn
    · exact ⟨n, hn, hN⟩

/-- On a complex Hilbert space `H`, if `(J₁, J₂, J₃)` is a bounded skew-adjoint `su(2)`
representation whose Casimir `Ω = -(J₁² + J₂² + J₃²)` has no eigenvector of eigenvalue `m(m + 2)`
for any `m : ℕ`, then `H = {0}` (using `SpectralProjectionSelfAdjoint`). -/
private theorem su2_complex_trivial_of_no_casimir_eigenvector
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hC12 : SpectralProjectionSelfAdjoint.{u})
    (J₁ J₂ J₃ : H →L[ℂ] H)
    (hJ₁ : ContinuousLinearMap.adjoint J₁ = -J₁)
    (hJ₂ : ContinuousLinearMap.adjoint J₂ = -J₂)
    (hJ₃ : ContinuousLinearMap.adjoint J₃ = -J₃)
    (h12 : J₁ * J₂ - J₂ * J₁ = (2 : ℂ) • J₃)
    (h23 : J₂ * J₃ - J₃ * J₂ = (2 : ℂ) • J₁)
    (h31 : J₃ * J₁ - J₁ * J₃ = (2 : ℂ) • J₂)
    (hno_eig : ∀ m : ℕ, ∀ w : H,
      (-(J₁ * J₁ + J₂ * J₂ + J₃ * J₃)) w = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • w → w = 0) :
    ∀ x : H, x = 0 := by
  intro x₀
  by_contra hx₀
  set Ω : H →L[ℂ] H := -(J₁ * J₁ + J₂ * J₂ + J₃ * J₃)
  set A : H →L[ℂ] H := Complex.I • J₃
  set Lp : H →L[ℂ] H := J₁ + Complex.I • J₂
  set Lm : H →L[ℂ] H := J₁ - Complex.I • J₂
  have hA_sa : ContinuousLinearMap.adjoint A = A := by
    simp only [A, adjoint_smul_clm, hJ₃, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  have hLp_adj : ContinuousLinearMap.adjoint Lp = -Lm := by
    simp only [Lp, Lm, map_add, adjoint_smul_clm, hJ₁, hJ₂, Complex.conj_I,
      neg_smul, smul_neg, neg_neg, neg_sub]
    abel
  have hLm_adj : ContinuousLinearMap.adjoint Lm = -Lp := by
    simp only [Lp, Lm, map_sub, adjoint_smul_clm, hJ₁, hJ₂, Complex.conj_I,
      neg_smul, smul_neg, neg_neg, neg_add]
    abel
  have h32 : J₃ * J₂ - J₂ * J₃ = (-2 : ℂ) • J₁ := by
    have := congrArg Neg.neg h23
    simpa [neg_sub, neg_smul] using this
  have hALp : A * Lp = Lp * (A + (2 : ℂ) • (1 : H →L[ℂ] H)) := by
    have hcomm : A * Lp - Lp * A = (2 : ℂ) • Lp := by
      calc A * Lp - Lp * A
          = Complex.I • (J₃ * J₁ - J₁ * J₃) + (Complex.I * Complex.I) • (J₃ * J₂ - J₂ * J₃) := by
              simp only [A, Lp, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add,
                smul_sub, smul_smul]
              abel
        _ = Complex.I • ((2 : ℂ) • J₂) + (-1 : ℂ) • ((-2 : ℂ) • J₁) := by
              rw [h31, h32, Complex.I_mul_I]
        _ = (2 : ℂ) • (J₁ + Complex.I • J₂) := by
              simp only [smul_smul, smul_add]
              have h1 : Complex.I * (2 : ℂ) = 2 * Complex.I := by ring
              have h2 : (-1 : ℂ) * (-2 : ℂ) = 2 := by ring
              rw [h1, h2, add_comm]
    conv_rhs => rw [mul_add, mul_smul_comm (2 : ℂ), mul_one]
    exact eq_add_of_sub_eq' hcomm
  have hALm : A * Lm = Lm * (A - (2 : ℂ) • (1 : H →L[ℂ] H)) := by
    have hcomm : A * Lm - Lm * A = (-2 : ℂ) • Lm := by
      calc A * Lm - Lm * A
          = Complex.I • (J₃ * J₁ - J₁ * J₃) - (Complex.I * Complex.I) • (J₃ * J₂ - J₂ * J₃) := by
              simp only [A, Lm, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub,
                smul_smul]
              abel
        _ = Complex.I • ((2 : ℂ) • J₂) - (-1 : ℂ) • ((-2 : ℂ) • J₁) := by
              rw [h31, h32, Complex.I_mul_I]
        _ = (-2 : ℂ) • (J₁ - Complex.I • J₂) := by
              simp only [smul_smul, smul_sub]
              have h1 : Complex.I * (2 : ℂ) = -((-2 : ℂ) * Complex.I) := by ring
              have h2 : (-1 : ℂ) * (-2 : ℂ) = -(-2 : ℂ) := by ring
              rw [h1, h2, neg_smul, neg_smul]; abel
    conv_rhs => rw [mul_sub, mul_smul_comm (2 : ℂ), mul_one]
    have hsub : A * Lm - Lm * A = -((2 : ℂ) • Lm) := by rwa [neg_smul] at hcomm
    exact eq_sub_of_add_eq (by
      have := eq_add_of_sub_eq hsub
      rw [this]; abel)
  have hLmA : Lm * A = (A + (2 : ℂ) • (1 : H →L[ℂ] H)) * Lm := by
    have h1 : A * Lm = Lm * A - (2 : ℂ) • Lm := by
      have h2 := hALm
      conv_rhs at h2 => rw [mul_sub, mul_smul_comm (2 : ℂ), mul_one]
      exact h2
    rw [add_mul, smul_mul_assoc (2 : ℂ), one_mul]
    exact eq_add_of_sub_eq h1.symm
  have hLm_pow_A : ∀ k : ℕ, Lm ^ k * A = (A + (2 * (k : ℂ)) • (1 : H →L[ℂ] H)) * Lm ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc Lm ^ (k + 1) * A
          = Lm ^ k * (Lm * A) := by rw [pow_succ, mul_assoc]
        _ = Lm ^ k * ((A + (2 : ℂ) • (1 : H →L[ℂ] H)) * Lm) := by rw [hLmA]
        _ = (Lm ^ k * A + (2 : ℂ) • Lm ^ k) * Lm := by
            rw [← mul_assoc, mul_add, mul_smul_comm (2 : ℂ), mul_one]
        _ = ((A + (2 * (k : ℂ)) • (1 : H →L[ℂ] H)) * Lm ^ k + (2 : ℂ) • Lm ^ k) * Lm := by
            rw [ih]
        _ = (A + (2 * ((k + 1 : ℕ) : ℂ)) • (1 : H →L[ℂ] H)) * Lm ^ (k + 1) := by
            rw [pow_succ, ← mul_assoc]
            congr 1
            rw [add_mul, smul_mul_assoc (2 * (k : ℂ)), one_mul, add_mul,
              smul_mul_assoc (2 * ((k + 1 : ℕ) : ℂ)), one_mul, add_assoc]
            congr 1
            rw [← add_smul]
            congr 1
            push_cast
            ring
  have hLp_sq : ContinuousLinearMap.adjoint Lp * Lp = Ω - A * A - (2 : ℂ) • A := by
    rw [hLp_adj]
    have hAA : A * A = -(J₃ * J₃) := by
      simp only [A, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
    calc (-Lm) * Lp
        = -(J₁ * J₁ + J₂ * J₂) - Complex.I • (J₁ * J₂ - J₂ * J₁) := by
            simp only [Lm, Lp, neg_mul, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm,
              smul_sub, smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
            abel
      _ = -(J₁ * J₁ + J₂ * J₂) - Complex.I • ((2 : ℂ) • J₃) := by rw [h12]
      _ = Ω - A * A - (2 : ℂ) • A := by
            simp only [Ω, hAA, A, smul_smul]
            have hI2 : Complex.I * (2 : ℂ) = 2 * Complex.I := by ring
            rw [hI2]
            abel
  have hLm_sq : ContinuousLinearMap.adjoint Lm * Lm = Ω - A * A + (2 : ℂ) • A := by
    rw [hLm_adj]
    have hAA : A * A = -(J₃ * J₃) := by
      simp only [A, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
    calc (-Lp) * Lm
        = -(J₁ * J₁ + J₂ * J₂) + Complex.I • (J₁ * J₂ - J₂ * J₁) := by
            simp only [Lm, Lp, neg_mul, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
              smul_add, smul_sub, smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
            abel
      _ = -(J₁ * J₁ + J₂ * J₂) + Complex.I • ((2 : ℂ) • J₃) := by rw [h12]
      _ = Ω - A * A + (2 : ℂ) • A := by
            simp only [Ω, hAA, A, smul_smul]
            have hI2 : Complex.I * (2 : ℂ) = 2 * Complex.I := by ring
            rw [hI2]
            abel
  have hΩ_J₁ : Ω * J₁ = J₁ * Ω := by
    have h13 : J₁ * J₃ - J₃ * J₁ = -((2 : ℂ) • J₂) := by
      have := congrArg Neg.neg h31; simpa [neg_sub] using this
    have hcomm : J₁ * (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) - (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) * J₁ = 0 := by
      have h2 : J₁ * (J₂ * J₂) - (J₂ * J₂) * J₁ = (J₁ * J₂ - J₂ * J₁) * J₂ + J₂ * (J₁ * J₂ - J₂ * J₁) := by
        simp only [sub_mul, mul_sub, mul_assoc]; abel
      have h3 : J₁ * (J₃ * J₃) - (J₃ * J₃) * J₁ = (J₁ * J₃ - J₃ * J₁) * J₃ + J₃ * (J₁ * J₃ - J₃ * J₁) := by
        simp only [sub_mul, mul_sub, mul_assoc]; abel
      have hsum : J₁ * (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) - (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) * J₁ =
          (J₁ * (J₂ * J₂) - (J₂ * J₂) * J₁) + (J₁ * (J₃ * J₃) - (J₃ * J₃) * J₁) := by
        simp only [mul_add, add_mul, mul_assoc]; abel
      rw [hsum, h2, h3, h12, h13]
      simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
      abel
    have heq := sub_eq_zero.mp hcomm
    simp only [Ω, neg_mul, mul_neg, heq]
  have hΩ_J₂ : Ω * J₂ = J₂ * Ω := by
    have h21 : J₂ * J₁ - J₁ * J₂ = -((2 : ℂ) • J₃) := by
      have := congrArg Neg.neg h12; simpa [neg_sub] using this
    have hcomm : J₂ * (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) - (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) * J₂ = 0 := by
      have h1 : J₂ * (J₁ * J₁) - (J₁ * J₁) * J₂ = (J₂ * J₁ - J₁ * J₂) * J₁ + J₁ * (J₂ * J₁ - J₁ * J₂) := by
        simp only [sub_mul, mul_sub, mul_assoc]; abel
      have h3 : J₂ * (J₃ * J₃) - (J₃ * J₃) * J₂ = (J₂ * J₃ - J₃ * J₂) * J₃ + J₃ * (J₂ * J₃ - J₃ * J₂) := by
        simp only [sub_mul, mul_sub, mul_assoc]; abel
      have hsum : J₂ * (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) - (J₁ * J₁ + J₂ * J₂ + J₃ * J₃) * J₂ =
          (J₂ * (J₁ * J₁) - (J₁ * J₁) * J₂) + (J₂ * (J₃ * J₃) - (J₃ * J₃) * J₂) := by
        simp only [mul_add, add_mul, mul_assoc]; abel
      rw [hsum, h1, h3, h21, h23]
      simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
      abel
    have heq := sub_eq_zero.mp hcomm
    simp only [Ω, neg_mul, mul_neg, heq]
  have hΩ_Lm : Ω * Lm = Lm * Ω := by
    simp only [Lm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hΩ_J₁, hΩ_J₂]
  have hΩ_Lm_pow : ∀ k : ℕ, Ω * Lm ^ k = Lm ^ k * Ω := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hΩ_Lm, ← mul_assoc]
  -- Spectral cuts of `A` from `C12`
  choose P hP_idem hP_sa hP_comm hP_le hP_ge using fun a : ℝ => hC12 ℂ H A hA_sa a
  have hP_commA : ∀ a : ℝ, P a * A = A * P a := fun a => (hP_comm a A rfl).symm
  -- Upper threshold `M = sInf {a | P a = 1}`
  set S : Set ℝ := {a : ℝ | P a = 1}
  have htop_mem : ‖A‖ + 1 ∈ S := by
    change P (‖A‖ + 1) = 1
    have hdiff0 : (1 : H →L[ℂ] H) - P (‖A‖ + 1) = 0 := by
      ext v
      have hge : (‖A‖ + 1) * ‖((1 : H →L[ℂ] H) - P (‖A‖ + 1)) v‖ ^ 2 ≤
          (⟪A (((1 : H →L[ℂ] H) - P (‖A‖ + 1)) v), ((1 : H →L[ℂ] H) - P (‖A‖ + 1)) v⟫_ℂ).re :=
        hP_ge (‖A‖ + 1) v
      set y : H := ((1 : H →L[ℂ] H) - P (‖A‖ + 1)) v
      have hup : (⟪A y, y⟫_ℂ).re ≤ ‖A‖ * ‖y‖ ^ 2 := calc
        (⟪A y, y⟫_ℂ).re ≤ ‖⟪A y, y⟫_ℂ‖ := complex_re_le_norm _
        _ ≤ ‖A y‖ * ‖y‖ := norm_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right (A.le_opNorm y) (norm_nonneg y)
        _ = ‖A‖ * ‖y‖ ^ 2 := by ring
      have hy0 : ‖y‖ = 0 := by nlinarith [hge, hup, sq_nonneg ‖y‖, norm_nonneg y]
      exact norm_eq_zero.mp hy0
    exact (sub_eq_zero.mp hdiff0).symm
  have hS_ne : S.Nonempty := ⟨‖A‖ + 1, htop_mem⟩
  have hS_bdd : BddBelow S := by
    refine ⟨-‖A‖, fun a ha => ?_⟩
    have hPa : P a = 1 := ha
    have hle : (⟪A (P a x₀), P a x₀⟫_ℂ).re ≤ a * ‖P a x₀‖ ^ 2 := hP_le a x₀
    rw [hPa, one_apply_eq_self] at hle
    have hlo : -‖A‖ * ‖x₀‖ ^ 2 ≤ (⟪A x₀, x₀⟫_ℂ).re := by
      have h1 : |(⟪A x₀, x₀⟫_ℂ).re| ≤ ‖A‖ * ‖x₀‖ ^ 2 := calc
        |(⟪A x₀, x₀⟫_ℂ).re| ≤ ‖⟪A x₀, x₀⟫_ℂ‖ := complex_abs_re_le_norm _
        _ ≤ ‖A x₀‖ * ‖x₀‖ := norm_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖x₀‖) * ‖x₀‖ := mul_le_mul_of_nonneg_right (A.le_opNorm x₀) (norm_nonneg x₀)
        _ = ‖A‖ * ‖x₀‖ ^ 2 := by ring
      linarith [(abs_le.mp h1).1]
    have hx_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
    nlinarith
  have hP_zero_below : ∀ b : ℝ, b < -‖A‖ → P b = 0 := by
    intro b hb
    ext v
    have hle : (⟪A (P b v), P b v⟫_ℂ).re ≤ b * ‖P b v‖ ^ 2 := hP_le b v
    set y : H := P b v
    have hlo : -‖A‖ * ‖y‖ ^ 2 ≤ (⟪A y, y⟫_ℂ).re := by
      have h1 : |(⟪A y, y⟫_ℂ).re| ≤ ‖A‖ * ‖y‖ ^ 2 := calc
        |(⟪A y, y⟫_ℂ).re| ≤ ‖⟪A y, y⟫_ℂ‖ := complex_abs_re_le_norm _
        _ ≤ ‖A y‖ * ‖y‖ := norm_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right (A.le_opNorm y) (norm_nonneg y)
        _ = ‖A‖ * ‖y‖ ^ 2 := by ring
      linarith [(abs_le.mp h1).1]
    have hy0 : ‖y‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hne))
      have hlt : b * ‖y‖ ^ 2 < -‖A‖ * ‖y‖ ^ 2 := mul_lt_mul_of_pos_right hb hpos
      linarith
    exact norm_eq_zero.mp hy0
  -- Pick `a₀ ∈ S` near `M = sInf S` and nonzero `R = 1 - P (M - 1/4)`
  set M : ℝ := sInf S
  obtain ⟨a₀, ha₀_mem, ha₀_lt⟩ := exists_lt_of_csInf_lt hS_ne (show M < M + 1 / 4 by linarith)
  have hPa₀ : P a₀ = 1 := ha₀_mem
  set R : H →L[ℂ] H := 1 - P (M - 1 / 4)
  have hR_ne : R ≠ 0 := by
    intro hR0
    have hP1 : P (M - 1 / 4) = 1 := (sub_eq_zero.mp hR0).symm
    have hle : M ≤ M - 1 / 4 := csInf_le hS_bdd hP1
    linarith
  have hR_idem : R * R = R := by
    simp only [R, mul_sub, sub_mul, one_mul, mul_one, hP_idem]; abel
  have hR_sa : ContinuousLinearMap.adjoint R = R := by
    simp only [R, map_sub, adjoint_one_clm, hP_sa]
  have hRA : R * A = A * R := by
    simp only [R, sub_mul, mul_sub, one_mul, mul_one, hP_commA]
  -- Sylvester gives `Lp * R = 0`
  have hLpR : Lp * R = 0 := by
    have hsep := sylvester_separation
      (B₁ := A) (B₂ := A + (2 : ℂ) • (1 : H →L[ℂ] H)) (X := Lp) (Q := P a₀) (R := R)
      (b := a₀) (c := M - 1 / 4 + 2)
      hA_sa
      (hP_idem a₀) (hP_commA a₀)
      hR_idem hR_sa
      (by simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hRA])
      hALp
      (fun u => hP_le a₀ u)
      (fun v => by
        have h1 : (M - 1 / 4) * ‖R v‖ ^ 2 ≤ (⟪A (R v), R v⟫_ℂ).re := hP_ge (M - 1 / 4) v
        have h2 : (A + (2 : ℂ) • (1 : H →L[ℂ] H)) (R v) = A (R v) + ((2 : ℝ) : ℂ) • R v := by
          simp
        rw [h2, inner_add_left, inner_smul_left, Complex.add_re, Complex.conj_ofReal,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          complex_re_inner_self]
        linarith)
      (by linarith)
    simpa only [hPa₀, one_mul] using hsep
  have hΩR : Ω * R = (A * A + (2 : ℂ) • A) * R := by
    have h0 : (ContinuousLinearMap.adjoint Lp * Lp) * R = 0 := by
      rw [mul_assoc, hLpR, mul_zero]
    rw [hLp_sq, sub_mul, sub_mul] at h0
    have h1 : Ω * R - A * A * R = (2 : ℂ) • A * R := sub_eq_zero.mp h0
    have h2 : Ω * R = (2 : ℂ) • A * R + A * A * R := eq_add_of_sub_eq h1
    rw [h2, add_mul, add_comm]
  -- Sylvester on `Lm` gives `(1 - P (d - 3/2)) * Lm * P d = 0`, hence `Lm ^ N = 0`
  have hLm_shift : ∀ d : ℝ, Lm * P d = P (d - 3 / 2) * (Lm * P d) := by
    intro d
    set Q₁ : H →L[ℂ] H := 1 - P (d - 3 / 2)
    have hQ₁_idem : Q₁ * Q₁ = Q₁ := by
      simp only [Q₁, mul_sub, sub_mul, one_mul, mul_one, hP_idem]; abel
    have hQ₁_A : Q₁ * A = A * Q₁ := by
      simp only [Q₁, sub_mul, mul_sub, one_mul, mul_one, hP_commA]
    have hsep := sylvester_separation
      (B₁ := -A) (B₂ := -(A - (2 : ℂ) • (1 : H →L[ℂ] H))) (X := Lm)
      (Q := Q₁) (R := P d)
      (b := -(d - 3 / 2)) (c := -(d - 2))
      (by simp only [map_neg, hA_sa])
      hQ₁_idem (by simp only [mul_neg, neg_mul, hQ₁_A])
      (hP_idem d) (hP_sa d)
      (by simp only [mul_neg, neg_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
            mul_one, one_mul, hP_commA])
      (by simp only [neg_mul, mul_neg, hALm])
      (fun u => by
        have h1 : (d - 3 / 2) * ‖Q₁ u‖ ^ 2 ≤ (⟪A (Q₁ u), Q₁ u⟫_ℂ).re := hP_ge (d - 3 / 2) u
        have h2 : (-A) (Q₁ u) = -(A (Q₁ u)) := rfl
        rw [h2, inner_neg_left, Complex.neg_re]
        linarith)
      (fun v => by
        have h1 : (⟪A (P d v), P d v⟫_ℂ).re ≤ d * ‖P d v‖ ^ 2 := hP_le d v
        have h2 : (-(A - (2 : ℂ) • (1 : H →L[ℂ] H))) (P d v) =
            -(A (P d v)) + ((2 : ℝ) : ℂ) • P d v := by
          simp; abel
        rw [h2, inner_add_left, inner_neg_left, inner_smul_left, Complex.add_re, Complex.neg_re,
          Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, complex_re_inner_self]
        linarith)
      (by linarith)
    simp only [Q₁, sub_mul, one_mul, mul_assoc] at hsep
    exact sub_eq_zero.mp hsep
  have hLm_pow_proj : ∀ n : ℕ, Lm ^ n = P (a₀ - (3 / 2 : ℝ) * (n : ℝ)) * Lm ^ n := by
    intro n
    induction n with
    | zero => simp [hPa₀]
    | succ n ih =>
      have hstep := hLm_shift (a₀ - (3 / 2 : ℝ) * (n : ℝ))
      have harg : a₀ - (3 / 2 : ℝ) * (n : ℝ) - 3 / 2 = a₀ - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [harg] at hstep
      calc Lm ^ (n + 1) = Lm * Lm ^ n := pow_succ' Lm n
        _ = Lm * (P (a₀ - (3 / 2 : ℝ) * (n : ℝ)) * Lm ^ n) := by conv_lhs => rw [ih]
        _ = (Lm * P (a₀ - (3 / 2 : ℝ) * (n : ℝ))) * Lm ^ n := (mul_assoc _ _ _).symm
        _ = (P (a₀ - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ)) *
              (Lm * P (a₀ - (3 / 2 : ℝ) * (n : ℝ)))) * Lm ^ n := by rw [← hstep]
        _ = P (a₀ - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ)) *
              (Lm * (P (a₀ - (3 / 2 : ℝ) * (n : ℝ)) * Lm ^ n)) := by simp only [mul_assoc]
        _ = P (a₀ - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ)) * (Lm * Lm ^ n) := by rw [← ih]
        _ = P (a₀ - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ)) * Lm ^ (n + 1) := by rw [← pow_succ']
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 / 3 : ℝ) * (a₀ + ‖A‖ + 1))
  have hLmN : Lm ^ N = 0 := by
    rw [hLm_pow_proj N, hP_zero_below (a₀ - (3 / 2 : ℝ) * (N : ℝ)) (by linarith), zero_mul]
  -- Maximal `k` with `Lm^k * R ≠ 0` gives a nonzero Casimir eigenvector `Ω w = k(k+2) w`
  obtain ⟨k, hk_ne, hk1_zero⟩ := exists_last_nonzero (fun n => Lm ^ n * R)
    (by simpa using hR_ne) (by rw [hLmN, zero_mul])
  have hex_u : ∃ u : H, (Lm ^ k * R) u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk_ne (ContinuousLinearMap.ext hall)
  obtain ⟨u, hu⟩ := hex_u
  set w : H := (Lm ^ k * R) u
  have hLm_w : Lm w = 0 := by
    have h1 : Lm ((Lm ^ k) (R u)) = (Lm ^ (k + 1) * R) u := by
      change (Lm * Lm ^ k * R) u = (Lm ^ (k + 1) * R) u
      rw [← pow_succ']
    change Lm ((Lm ^ k) (R u)) = 0
    rw [h1, hk1_zero, zero_apply]
  have hΩ_w1 : Ω w = (A * A - (2 : ℂ) • A) w := by
    have h0 : (ContinuousLinearMap.adjoint Lm * Lm) w = 0 := by
      change ContinuousLinearMap.adjoint Lm (Lm w) = 0
      rw [hLm_w, map_zero]
    rw [hLm_sq] at h0
    simp only [add_apply, sub_apply, smul_apply] at h0 ⊢
    calc Ω w = (Ω w - (A * A) w + (2 : ℂ) • A w) + ((A * A) w - (2 : ℂ) • A w) := by abel
      _ = (A * A) w - (2 : ℂ) • A w := by rw [h0, zero_add]
  have hΩ_w2 : Ω w =
      ((A + (2 * (k : ℂ)) • (1 : H →L[ℂ] H)) * (A + (2 * (k : ℂ)) • (1 : H →L[ℂ] H)) +
        (2 : ℂ) • (A + (2 * (k : ℂ)) • (1 : H →L[ℂ] H))) w := by
    set B : H →L[ℂ] H := A + (2 * (k : ℂ)) • (1 : H →L[ℂ] H)
    have hBA : Lm ^ k * A = B * Lm ^ k := hLm_pow_A k
    have hBAA : Lm ^ k * (A * A) = (B * B) * Lm ^ k := by
      calc Lm ^ k * (A * A) = (Lm ^ k * A) * A := (mul_assoc _ _ _).symm
        _ = (B * Lm ^ k) * A := by rw [hBA]
        _ = B * (Lm ^ k * A) := mul_assoc _ _ _
        _ = B * (B * Lm ^ k) := by rw [hBA]
        _ = (B * B) * Lm ^ k := (mul_assoc _ _ _).symm
    have h1 : Ω * (Lm ^ k * R) = (B * B + (2 : ℂ) • B) * (Lm ^ k * R) := by
      calc Ω * (Lm ^ k * R) = (Ω * Lm ^ k) * R := (mul_assoc _ _ _).symm
        _ = (Lm ^ k * Ω) * R := by rw [hΩ_Lm_pow k]
        _ = Lm ^ k * (Ω * R) := mul_assoc _ _ _
        _ = Lm ^ k * ((A * A + (2 : ℂ) • A) * R) := by rw [hΩR]
        _ = (Lm ^ k * (A * A) + (2 : ℂ) • (Lm ^ k * A)) * R := by
            rw [← mul_assoc, mul_add, mul_smul_comm (2 : ℂ)]
        _ = ((B * B) * Lm ^ k + (2 : ℂ) • (B * Lm ^ k)) * R := by rw [hBAA, hBA]
        _ = (B * B + (2 : ℂ) • B) * (Lm ^ k * R) := by
            simp only [add_mul, smul_mul_assoc, mul_assoc]
    exact congrArg (fun T : H →L[ℂ] H => T u) h1
  have hAw : A w = (-(k : ℂ)) • w := by
    have hdiff : ((4 * ((k : ℂ) + 1)) • (A w + (k : ℂ) • w)) = 0 := by
      have heq : (A * A - (2 : ℂ) • A) w =
          ((A + (2 * (k : ℂ)) • (1 : H →L[ℂ] H)) * (A + (2 * (k : ℂ)) • (1 : H →L[ℂ] H)) +
            (2 : ℂ) • (A + (2 * (k : ℂ)) • (1 : H →L[ℂ] H))) w := hΩ_w1.symm.trans hΩ_w2
      simp only [add_apply, sub_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self,
        map_add, map_smul, smul_add] at heq
      have hcalc :
          (4 * ((k : ℂ) + 1)) • (A w + (k : ℂ) • w) =
          (A (A w) + (2 * (k : ℂ)) • A w + ((2 * (k : ℂ)) • A w + (2 * (k : ℂ)) • (2 * (k : ℂ)) • w) +
            ((2 : ℂ) • A w + (2 : ℂ) • (2 * (k : ℂ)) • w)) - (A (A w) - (2 : ℂ) • A w) := by
        simp only [smul_add, smul_smul]
        have h1 : (4 * ((k : ℂ) + 1)) • A w =
            (2 * (k : ℂ)) • A w + (2 * (k : ℂ)) • A w + (2 : ℂ) • A w + (2 : ℂ) • A w := by
          rw [← add_smul, ← add_smul, ← add_smul]; congr 1; ring
        have h2 : (4 * ((k : ℂ) + 1) * (k : ℂ)) • w =
            (2 * (k : ℂ) * (2 * (k : ℂ))) • w + (2 * (2 * (k : ℂ))) • w := by
          rw [← add_smul]; congr 1; ring
        rw [h1, h2]
        abel
      rw [hcalc, ← heq, sub_self]
    have h4k_ne : (4 * ((k : ℂ) + 1)) ≠ 0 := by
      have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      exact mul_ne_zero (by norm_num) hk1
    have hsum0 : A w + (k : ℂ) • w = 0 := (smul_eq_zero.mp hdiff).resolve_left h4k_ne
    rw [eq_neg_of_add_eq_zero_left hsum0, neg_smul]
  have hΩ_eig : Ω w = (((k : ℝ) * ((k : ℝ) + 2) : ℝ) : ℂ) • w := by
    rw [hΩ_w1]
    simp only [sub_apply, mul_apply_eq_comp, smul_apply, hAw, map_smul, smul_smul]
    rw [← sub_smul]
    congr 1
    push_cast
    ring
  exact hu (hno_eig k w hΩ_eig)

end ComplexSU2

/-! ## 4. Main Theorem: `C12` Implies `C8c` (`PeterWeylSU2CasimirDensity`) -/

section MainTheorem

/-- Pure-kernel discharge of `PeterWeylSU2CasimirDensity` (`C8c`) from
`SpectralProjectionSelfAdjoint` (`C12`). -/
theorem peterWeylSU2CasimirDensity_of_spectralProjection
    (hC12 : SpectralProjectionSelfAdjoint.{u}) :
    PeterWeylSU2CasimirDensity.{u} := by
  intro H _ _ _ j₁ j₂ j₃ hj₁ hj₂ hj₃ h12 h23 h31
  set Ω : H →L[ℝ] H := -(j₁ * j₁ + j₂ * j₂ + j₃ * j₃)
  set E_span : Submodule ℝ H :=
    ⨆ m : ℕ, LinearMap.ker
      ((Ω - ((m : ℝ) * ((m : ℝ) + 2)) • (1 : H →L[ℝ] H) : H →L[ℝ] H) : H →ₗ[ℝ] H)
  -- Commutativity of `j₁, j₂, j₃` with `Ω`
  have hΩ_j₁ : Ω * j₁ = j₁ * Ω := by
    have h13 : j₁ * j₃ - j₃ * j₁ = -((2 : ℝ) • j₂) := by
      have := congrArg Neg.neg h31
      simpa [opBracket, neg_sub] using this
    have h12' : j₁ * j₂ - j₂ * j₁ = (2 : ℝ) • j₃ := h12
    have hcomm : j₁ * (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) - (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) * j₁ = 0 := by
      have h2 : j₁ * (j₂ * j₂) - (j₂ * j₂) * j₁ = (j₁ * j₂ - j₂ * j₁) * j₂ + j₂ * (j₁ * j₂ - j₂ * j₁) := by
        simp only [sub_mul, mul_sub, mul_assoc]; abel
      have h3 : j₁ * (j₃ * j₃) - (j₃ * j₃) * j₁ = (j₁ * j₃ - j₃ * j₁) * j₃ + j₃ * (j₁ * j₃ - j₃ * j₁) := by
        simp only [sub_mul, mul_sub, mul_assoc]; abel
      have hsum : j₁ * (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) - (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) * j₁ =
          (j₁ * (j₂ * j₂) - (j₂ * j₂) * j₁) + (j₁ * (j₃ * j₃) - (j₃ * j₃) * j₁) := by
        simp only [mul_add, add_mul, mul_assoc]; abel
      rw [hsum, h2, h3, h12', h13]
      simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
      abel
    have heq := sub_eq_zero.mp hcomm
    simp only [Ω, neg_mul, mul_neg, heq]
  have hΩ_j₂ : Ω * j₂ = j₂ * Ω := by
    have h21 : j₂ * j₁ - j₁ * j₂ = -((2 : ℝ) • j₃) := by
      have := congrArg Neg.neg h12
      simpa [opBracket, neg_sub] using this
    have h23' : j₂ * j₃ - j₃ * j₂ = (2 : ℝ) • j₁ := h23
    have hcomm : j₂ * (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) - (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) * j₂ = 0 := by
      have h1 : j₂ * (j₁ * j₁) - (j₁ * j₁) * j₂ = (j₂ * j₁ - j₁ * j₂) * j₁ + j₁ * (j₂ * j₁ - j₁ * j₂) := by
        simp only [sub_mul, mul_sub, mul_assoc]; abel
      have h3 : j₂ * (j₃ * j₃) - (j₃ * j₃) * j₂ = (j₂ * j₃ - j₃ * j₂) * j₃ + j₃ * (j₂ * j₃ - j₃ * j₂) := by
        simp only [sub_mul, mul_sub, mul_assoc]; abel
      have hsum : j₂ * (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) - (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) * j₂ =
          (j₂ * (j₁ * j₁) - (j₁ * j₁) * j₂) + (j₂ * (j₃ * j₃) - (j₃ * j₃) * j₂) := by
        simp only [mul_add, add_mul, mul_assoc]; abel
      rw [hsum, h1, h3, h21, h23']
      simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
      abel
    have heq := sub_eq_zero.mp hcomm
    simp only [Ω, neg_mul, mul_neg, heq]
  have hΩ_j₃ : Ω * j₃ = j₃ * Ω := by
    have h32 : j₃ * j₂ - j₂ * j₃ = -((2 : ℝ) • j₁) := by
      have := congrArg Neg.neg h23
      simpa [opBracket, neg_sub] using this
    have h31' : j₃ * j₁ - j₁ * j₃ = (2 : ℝ) • j₂ := h31
    have hcomm : j₃ * (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) - (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) * j₃ = 0 := by
      have h1 : j₃ * (j₁ * j₁) - (j₁ * j₁) * j₃ = (j₃ * j₁ - j₁ * j₃) * j₁ + j₁ * (j₃ * j₁ - j₁ * j₃) := by
        simp only [sub_mul, mul_sub, mul_assoc]; abel
      have h2 : j₃ * (j₂ * j₂) - (j₂ * j₂) * j₃ = (j₃ * j₂ - j₂ * j₃) * j₂ + j₂ * (j₃ * j₂ - j₂ * j₃) := by
        simp only [sub_mul, mul_sub, mul_assoc]; abel
      have hsum : j₃ * (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) - (j₁ * j₁ + j₂ * j₂ + j₃ * j₃) * j₃ =
          (j₃ * (j₁ * j₁) - (j₁ * j₁) * j₃) + (j₃ * (j₂ * j₂) - (j₂ * j₂) * j₃) := by
        simp only [mul_add, add_mul, mul_assoc]; abel
      rw [hsum, h1, h2, h31', h32]
      simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
      abel
    have heq := sub_eq_zero.mp hcomm
    simp only [Ω, neg_mul, mul_neg, heq]
  -- Any skew-adjoint operator commuting with `Ω` preserves `K := E_spanᗮ`
  set K : Submodule ℝ H := E_spanᗮ
  have hK_closed : IsClosed (K : Set H) := by
    have hset : (K : Set H) = ⋂ y ∈ (E_span : Set H), (innerSL ℝ y) ⁻¹' {(0 : ℝ)} := by
      ext x
      simp only [SetLike.mem_coe, K, Submodule.mem_orthogonal, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff, innerSL_apply_apply]
    rw [hset]
    exact isClosed_biInter fun y _ => isClosed_singleton.preimage (innerSL ℝ y).continuous
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hinv_K : ∀ T : H →L[ℝ] H, ContinuousLinearMap.adjoint T = -T → Ω * T = T * Ω →
      ∀ x ∈ K, T x ∈ K := by
    intro T hT_skew hΩT x hx
    have hT_E : E_span ≤ E_span.comap (T : H →ₗ[ℝ] H) := by
      refine iSup_le fun m => ?_
      intro y hy
      have hy' : Ω y = ((m : ℝ) * ((m : ℝ) + 2)) • y := by
        have h0 : (Ω - ((m : ℝ) * ((m : ℝ) + 2)) • (1 : H →L[ℝ] H)) y = 0 := hy
        simpa [sub_apply, smul_apply, sub_eq_zero] using h0
      have hTy_ker : T y ∈ LinearMap.ker
          ((Ω - ((m : ℝ) * ((m : ℝ) + 2)) • (1 : H →L[ℝ] H) : H →L[ℝ] H) : H →ₗ[ℝ] H) := by
        change (Ω - ((m : ℝ) * ((m : ℝ) + 2)) • (1 : H →L[ℝ] H)) (T y) = 0
        have hcomm_y : Ω (T y) = T (Ω y) := congrArg (fun S : H →L[ℝ] H => S y) hΩT
        simp only [sub_apply, smul_apply, one_apply_eq_self, hcomm_y, hy', map_smul, sub_self]
      exact Submodule.mem_comap.mpr (le_iSup (fun n : ℕ => LinearMap.ker
        ((Ω - ((n : ℝ) * ((n : ℝ) + 2)) • (1 : H →L[ℝ] H) : H →L[ℝ] H) : H →ₗ[ℝ] H)) m hTy_ker)
    rw [Submodule.mem_orthogonal]
    intro y hy
    have h1 : ⟪y, T x⟫_ℝ = -⟪T y, x⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hT_skew]
      simp [inner_neg_left]
    rw [h1, (Submodule.mem_orthogonal E_span x).mp hx (T y) (hT_E hy), neg_zero]
  -- Restrict `j₁, j₂, j₃` to `K →L[ℝ] K`
  let mkK : ∀ (T : H →L[ℝ] H), (∀ x ∈ K, T x ∈ K) → (K →L[ℝ] K) := fun T hT =>
    LinearMap.mkContinuous
      { toFun := fun x => ⟨T x.1, hT x.1 x.2⟩
        map_add' := fun x y => Subtype.ext (map_add T x.1 y.1)
        map_smul' := fun r x => Subtype.ext (map_smul T r x.1) }
      ‖T‖ fun x => T.le_opNorm x.1
  let j₁K : K →L[ℝ] K := mkK j₁ (hinv_K j₁ hj₁ hΩ_j₁)
  let j₂K : K →L[ℝ] K := mkK j₂ (hinv_K j₂ hj₂ hΩ_j₂)
  let j₃K : K →L[ℝ] K := mkK j₃ (hinv_K j₃ hj₃ hΩ_j₃)
  have hmk_adj : ∀ (T : H →L[ℝ] H) (hT : ∀ x ∈ K, T x ∈ K),
      ContinuousLinearMap.adjoint T = -T →
      ContinuousLinearMap.adjoint (mkK T hT) = -mkK T hT := by
    intro T hT hT_skew
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x.1, T y.1⟫_ℝ = ⟪-(T x.1), y.1⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_left, hT_skew]
    rfl
  have hj₁K : ContinuousLinearMap.adjoint j₁K = -j₁K := hmk_adj j₁ _ hj₁
  have hj₂K : ContinuousLinearMap.adjoint j₂K = -j₂K := hmk_adj j₂ _ hj₂
  have hj₃K : ContinuousLinearMap.adjoint j₃K = -j₃K := hmk_adj j₃ _ hj₃
  have h12K : j₁K * j₂K - j₂K * j₁K = (2 : ℝ) • j₃K := by
    apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
    exact congrArg (fun S : H →L[ℝ] H => S x.1) h12
  have h23K : j₂K * j₃K - j₃K * j₂K = (2 : ℝ) • j₁K := by
    apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
    exact congrArg (fun S : H →L[ℝ] H => S x.1) h23
  have h31K : j₃K * j₁K - j₁K * j₃K = (2 : ℝ) • j₂K := by
    apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
    exact congrArg (fun S : H →L[ℝ] H => S x.1) h31
  have hno_eig_K : ∀ m : ℕ, ∀ x : K,
      (-(j₁K * j₁K + j₂K * j₂K + j₃K * j₃K)) x = ((m : ℝ) * ((m : ℝ) + 2)) • x → x = 0 := by
    intro m x hx
    have hx_val : Ω x.1 = ((m : ℝ) * ((m : ℝ) + 2)) • x.1 :=
      congrArg Subtype.val hx
    have hx_E : x.1 ∈ E_span := by
      have hx_ker : x.1 ∈ LinearMap.ker
          ((Ω - ((m : ℝ) * ((m : ℝ) + 2)) • (1 : H →L[ℝ] H) : H →L[ℝ] H) : H →ₗ[ℝ] H) := by
        change (Ω - ((m : ℝ) * ((m : ℝ) + 2)) • (1 : H →L[ℝ] H)) x.1 = 0
        simp [hx_val]
      exact le_iSup (fun n : ℕ => LinearMap.ker
        ((Ω - ((n : ℝ) * ((n : ℝ) + 2)) • (1 : H →L[ℝ] H) : H →L[ℝ] H) : H →ₗ[ℝ] H)) m hx_ker
    have hinner0 : ⟪x.1, x.1⟫_ℝ = 0 := (Submodule.mem_orthogonal E_span x.1).mp x.2 x.1 hx_E
    exact Subtype.ext (inner_self_eq_zero.mp hinner0)
  -- Complexify `K` and lift `(j₁K, j₂K, j₃K)`
  let J₁ : Complexify K →L[ℂ] Complexify K := Complexify.liftCLM j₁K
  let J₂ : Complexify K →L[ℂ] Complexify K := Complexify.liftCLM j₂K
  let J₃ : Complexify K →L[ℂ] Complexify K := Complexify.liftCLM j₃K
  have hJ₁ : ContinuousLinearMap.adjoint J₁ = -J₁ := by
    simp only [J₁, Complexify.liftCLM_adjoint, hj₁K, Complexify.liftCLM_neg]
  have hJ₂ : ContinuousLinearMap.adjoint J₂ = -J₂ := by
    simp only [J₂, Complexify.liftCLM_adjoint, hj₂K, Complexify.liftCLM_neg]
  have hJ₃ : ContinuousLinearMap.adjoint J₃ = -J₃ := by
    simp only [J₃, Complexify.liftCLM_adjoint, hj₃K, Complexify.liftCLM_neg]
  have hJ12 : J₁ * J₂ - J₂ * J₁ = (2 : ℂ) • J₃ := by
    have := congrArg Complexify.liftCLM h12K
    simpa only [Complexify.liftCLM_sub, Complexify.liftCLM_mul, Complexify.liftCLM_smul_real,
      Complex.ofReal_ofNat] using this
  have hJ23 : J₂ * J₃ - J₃ * J₂ = (2 : ℂ) • J₁ := by
    have := congrArg Complexify.liftCLM h23K
    simpa only [Complexify.liftCLM_sub, Complexify.liftCLM_mul, Complexify.liftCLM_smul_real,
      Complex.ofReal_ofNat] using this
  have hJ31 : J₃ * J₁ - J₁ * J₃ = (2 : ℂ) • J₂ := by
    have := congrArg Complexify.liftCLM h31K
    simpa only [Complexify.liftCLM_sub, Complexify.liftCLM_mul, Complexify.liftCLM_smul_real,
      Complex.ofReal_ofNat] using this
  have hno_eig_C : ∀ m : ℕ, ∀ w : Complexify K,
      (-(J₁ * J₁ + J₂ * J₂ + J₃ * J₃)) w = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • w → w = 0 := by
    intro m w hw
    have hΩC : -(J₁ * J₁ + J₂ * J₂ + J₃ * J₃) =
        Complexify.liftCLM (-(j₁K * j₁K + j₂K * j₂K + j₃K * j₃K)) := by
      simp only [J₁, J₂, J₃, Complexify.liftCLM_neg, Complexify.liftCLM_add, Complexify.liftCLM_mul]
    rw [hΩC] at hw
    have hre : (-(j₁K * j₁K + j₂K * j₂K + j₃K * j₃K)) w.re = ((m : ℝ) * ((m : ℝ) + 2)) • w.re := by
      have := congrArg Complexify.re hw
      simpa only [Complexify.liftCLM_re, Complexify.smul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_smul, sub_zero] using this
    have him : (-(j₁K * j₁K + j₂K * j₂K + j₃K * j₃K)) w.im = ((m : ℝ) * ((m : ℝ) + 2)) • w.im := by
      have := congrArg Complexify.im hw
      simpa only [Complexify.liftCLM_im, Complexify.smul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_smul, add_zero] using this
    exact Complexify.ext (hno_eig_K m w.re hre) (hno_eig_K m w.im him)
  -- Every element of `Complexify K` is zero, hence `K = ⊥`, hence `E_span.topologicalClosure = ⊤`
  have hC_zero : ∀ z : Complexify K, z = 0 :=
    su2_complex_trivial_of_no_casimir_eigenvector hC12 J₁ J₂ J₃ hJ₁ hJ₂ hJ₃ hJ12 hJ23 hJ31 hno_eig_C
  have hK_zero : ∀ x ∈ K, x = 0 := fun x hx => by
    have hz := hC_zero ⟨⟨x, hx⟩, 0⟩
    exact congrArg (fun z : Complexify K => z.re.1) hz
  -- Conclude `E_span.topologicalClosure = ⊤` via `starProjection`
  have : CompleteSpace E_span.topologicalClosure :=
    E_span.isClosed_topologicalClosure.completeSpace_coe
  rw [eq_top_iff]
  intro x _
  set p : H := E_span.topologicalClosure.starProjection x
  have hdiff_orth : x - p ∈ (E_span.topologicalClosure)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  have hdiff_K : x - p ∈ K := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    exact (Submodule.mem_orthogonal _ _).mp hdiff_orth y (Submodule.le_topologicalClosure E_span hy)
  have hdiff0 : x - p = 0 := hK_zero (x - p) hdiff_K
  rw [sub_eq_zero.mp hdiff0]
  exact Submodule.starProjection_apply_mem E_span.topologicalClosure x

end MainTheorem

/-! ## 5. Real Spectral Projections from Complex Spectral Projections (`C12` Scope Reduction) -/

section RealFromComplexC12

/-- Pure-kernel reduction of real-Hilbert-space spectral projections (`C12` over `ℝ`) to the
complex-Hilbert-space spectral projection statement (`C12` over `ℂ`, matching Teschl 2014 OA
Thm. 3.6 + Lem. 4.5 / Cor. 4.7 on arbitrary complex Hilbert spaces). -/
theorem spectralProjectionSelfAdjoint_real_of_complex
    (hC12C : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : H →L[ℂ] H), ContinuousLinearMap.adjoint T = T → ∀ a : ℝ,
      ∃ P : H →L[ℂ] H,
        P * P = P ∧ ContinuousLinearMap.adjoint P = P ∧
        (∀ S : H →L[ℂ] H, S * T = T * S → S * P = P * S) ∧
        (∀ v : H, RCLike.re ⟪T (P v), P v⟫_ℂ ≤ a * ‖P v‖ ^ 2) ∧
        (∀ v : H, a * ‖(1 - P) v‖ ^ 2 ≤ RCLike.re ⟪T ((1 - P) v), (1 - P) v⟫_ℂ)) :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : H →L[ℝ] H), ContinuousLinearMap.adjoint T = T → ∀ a : ℝ,
      ∃ P : H →L[ℝ] H,
        P * P = P ∧ ContinuousLinearMap.adjoint P = P ∧
        (∀ S : H →L[ℝ] H, S * T = T * S → S * P = P * S) ∧
        (∀ v : H, RCLike.re ⟪T (P v), P v⟫_ℝ ≤ a * ‖P v‖ ^ 2) ∧
        (∀ v : H, a * ‖(1 - P) v‖ ^ 2 ≤ RCLike.re ⟪T ((1 - P) v), (1 - P) v⟫_ℝ) := by
  intro H _ _ _ T hT_sa a
  set TC : Complexify H →L[ℂ] Complexify H := Complexify.liftCLM T
  have hTC_sa : ContinuousLinearMap.adjoint TC = TC := by
    simp only [TC, Complexify.liftCLM_adjoint, hT_sa]
  obtain ⟨P, hP2, hP_sa, hP_comm, hP_le, hP_ge⟩ := hC12C (Complexify H) TC hTC_sa a
  -- Conjugated projection `P' z = cconj (P (cconj z))`
  let P' : Complexify H →L[ℂ] Complexify H :=
    LinearMap.mkContinuous
      { toFun := fun z => Complexify.cconj (P (Complexify.cconj z))
        map_add' := fun z w => by rw [Complexify.cconj_add, map_add, Complexify.cconj_add]
        map_smul' := fun c z => by
          simp only [Complexify.cconj_smul, map_smul, Complex.conj_conj, RingHom.id_apply] }
      ‖P‖ fun z => by
        change ‖Complexify.cconj (P (Complexify.cconj z))‖ ≤ ‖P‖ * ‖z‖
        rw [Complexify.norm_cconj]
        calc ‖P (Complexify.cconj z)‖ ≤ ‖P‖ * ‖Complexify.cconj z‖ := P.le_opNorm _
          _ = ‖P‖ * ‖z‖ := by rw [Complexify.norm_cconj]
  have hP'_apply : ∀ z, P' z = Complexify.cconj (P (Complexify.cconj z)) := fun _ => rfl
  have hP'2 : P' * P' = P' := by
    apply ContinuousLinearMap.ext; intro z
    change Complexify.cconj (P (Complexify.cconj (Complexify.cconj (P (Complexify.cconj z))))) =
      Complexify.cconj (P (Complexify.cconj z))
    rw [Complexify.cconj_cconj]
    have hPP : P (P (Complexify.cconj z)) = P (Complexify.cconj z) :=
      congrArg (fun S : Complexify H →L[ℂ] Complexify H => S (Complexify.cconj z)) hP2
    rw [hPP]
  have hP'_sa : ContinuousLinearMap.adjoint P' = P' := by
    apply ContinuousLinearMap.ext; intro z
    apply ext_inner_right ℂ; intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    calc ⟪z, P' w⟫_ℂ = ⟪Complexify.cconj (Complexify.cconj z), Complexify.cconj (P (Complexify.cconj w))⟫_ℂ := by
            rw [Complexify.cconj_cconj]; rfl
      _ = starRingEnd ℂ ⟪Complexify.cconj z, P (Complexify.cconj w)⟫_ℂ := Complexify.inner_cconj _ _
      _ = starRingEnd ℂ ⟪P (Complexify.cconj z), Complexify.cconj w⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_left, hP_sa]
      _ = ⟪Complexify.cconj (P (Complexify.cconj z)), Complexify.cconj (Complexify.cconj w)⟫_ℂ :=
            (Complexify.inner_cconj _ _).symm
      _ = ⟪P' z, w⟫_ℂ := by rw [Complexify.cconj_cconj]; rfl
  have hP'_comm_TC : P' * TC = TC * P' := by
    have hP_TC : P * TC = TC * P := (hP_comm TC rfl).symm
    apply ContinuousLinearMap.ext; intro z
    change Complexify.cconj (P (Complexify.cconj (TC z))) =
      TC (Complexify.cconj (P (Complexify.cconj z)))
    rw [← Complexify.liftCLM_cconj T z, Complexify.liftCLM_cconj T (P (Complexify.cconj z))]
    congr 1
    exact congrArg (fun S : Complexify H →L[ℂ] Complexify H => S (Complexify.cconj z)) hP_TC
  have hP'P : P' * P = P * P' := hP_comm P' hP'_comm_TC
  -- Show `D = P * (1 - P') = 0` via PSD norm bound + rank-1 commutant symmetry on `ker(TC - a)`
  set D : Complexify H →L[ℂ] Complexify H := P * (1 - P')
  have hD2 : D * D = D := by
    have h1P' : (1 - P') * (1 - P') = 1 - P' := by
      simp only [mul_sub, sub_mul, one_mul, mul_one, hP'2]; abel
    have hcomm1 : (1 - P') * P = P * (1 - P') := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hP'P]
    calc D * D = P * ((1 - P') * P) * (1 - P') := by simp only [D, mul_assoc]
      _ = P * (P * (1 - P')) * (1 - P') := by rw [hcomm1]
      _ = (P * P) * ((1 - P') * (1 - P')) := by simp only [mul_assoc]
      _ = D := by rw [hP2, h1P']
  have hD_TC : D * TC = TC * D := by
    have hP_TC : P * TC = TC * P := (hP_comm TC rfl).symm
    simp only [D, mul_sub, sub_mul, mul_one, mul_assoc]
    rw [hP'_comm_TC, ← mul_assoc P TC P', hP_TC, mul_assoc]
  have hPD : ∀ v, P (D v) = D v := fun v => by
    have h1 : P * D = D := by simp only [D, ← mul_assoc, hP2]
    exact congrArg (fun S : Complexify H →L[ℂ] Complexify H => S v) h1
  have h1P'D : ∀ v, (1 - P') (D v) = D v := fun v => by
    have h1 : (1 - P') * D = D := by
      have hcomm1 : (1 - P') * P = P * (1 - P') := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, hP'P]
      have h1P' : (1 - P') * (1 - P') = 1 - P' := by
        simp only [mul_sub, sub_mul, one_mul, mul_one, hP'2]; abel
      calc (1 - P') * (P * (1 - P')) = ((1 - P') * P) * (1 - P') := (mul_assoc _ _ _).symm
        _ = (P * (1 - P')) * (1 - P') := by rw [hcomm1]
        _ = P * ((1 - P') * (1 - P')) := mul_assoc _ _ _
        _ = D := by rw [h1P']
    exact congrArg (fun S : Complexify H →L[ℂ] Complexify H => S v) h1
  have hP'_ge : ∀ v, a * ‖(1 - P') v‖ ^ 2 ≤ (⟪TC ((1 - P') v), (1 - P') v⟫_ℂ).re := fun v => by
    have hconj1 : Complexify.cconj ((1 - P') v) = (1 - P) (Complexify.cconj v) := by
      change Complexify.cconj (v - Complexify.cconj (P (Complexify.cconj v))) =
        Complexify.cconj v - P (Complexify.cconj v)
      apply Complexify.ext
      · simp
      · simp; abel
    have hge := hP_ge (Complexify.cconj v)
    change a * ‖(1 - P) (Complexify.cconj v)‖ ^ 2 ≤
      (⟪TC ((1 - P) (Complexify.cconj v)), (1 - P) (Complexify.cconj v)⟫_ℂ).re at hge
    rw [← hconj1, Complexify.norm_cconj, Complexify.liftCLM_cconj, Complexify.inner_cconj,
      Complex.conj_re] at hge
    exact hge
  have hD_eig : ∀ v, TC (D v) = (a : ℂ) • D v := fun v => by
    set S₀ : Complexify H →L[ℂ] Complexify H := TC - (a : ℂ) • (1 : Complexify H →L[ℂ] Complexify H)
    have hS₀_sa : ContinuousLinearMap.adjoint S₀ = S₀ := by
      simp only [S₀, map_sub, adjoint_smul_clm, adjoint_one_clm, hTC_sa, Complex.conj_ofReal]
    have hDS₀ : D * S₀ = S₀ * D := by
      simp only [S₀, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hD_TC]
    have hS₀_zero : ∀ u, (⟪S₀ (D u), D u⟫_ℂ).re = 0 := fun u => by
      have hle_u : (⟪TC (D u), D u⟫_ℂ).re ≤ a * ‖D u‖ ^ 2 := by
        have := hP_le (D u); change (⟪TC (P (D u)), P (D u)⟫_ℂ).re ≤ a * ‖P (D u)‖ ^ 2 at this
        rwa [hPD u] at this
      have hge_u : a * ‖D u‖ ^ 2 ≤ (⟪TC (D u), D u⟫_ℂ).re := by
        have := hP'_ge (D u); rwa [h1P'D u] at this
      have hsplit : S₀ (D u) = TC (D u) - (a : ℂ) • D u := by
        simp only [S₀, sub_apply, smul_apply, one_apply_eq_self]
      rw [hsplit, inner_sub_left, inner_smul_left, Complex.sub_re, Complex.conj_ofReal,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        complex_re_inner_self]
      linarith
    have hnorm0 : ‖S₀ (D v)‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖S₀ (D v)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have hbd := norm_le_of_psd_le (S := S₀) (Q := D) (α := ‖S₀ (D v)‖ / (2 * (‖D v‖ + 1)))
        (by positivity) hS₀_sa hD2 hDS₀
        (fun u => by rw [hS₀_zero u])
        (fun u => by rw [hS₀_zero u]; positivity)
        v
      have hlt : (‖S₀ (D v)‖ / (2 * (‖D v‖ + 1))) * ‖D v‖ < ‖S₀ (D v)‖ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (‖D v‖ + 1))]
        nlinarith [norm_nonneg (D v)]
      linarith
    have hsub0 : TC (D v) - (a : ℂ) • D v = 0 := by
      have := norm_eq_zero.mp hnorm0
      simpa only [S₀, sub_apply, smul_apply, one_apply_eq_self] using this
    exact sub_eq_zero.mp hsub0
  have hD0 : D = 0 := by
    by_contra hDne
    have hex : ∃ z, D z ≠ 0 := by
      by_contra hall; push Not at hall; exact hDne (ContinuousLinearMap.ext hall)
    obtain ⟨z, hz⟩ := hex
    set u : Complexify H := D z
    set v : Complexify H := Complexify.cconj u
    have hv_ne : v ≠ 0 := fun hv0 => hz (by
      have := congrArg Complexify.cconj hv0
      simpa [v, Complexify.cconj_cconj] using this)
    have hTu : TC u = (a : ℂ) • u := hD_eig z
    have hTv : TC v = (a : ℂ) • v := by
      calc TC (Complexify.cconj u) = Complexify.cconj (TC u) := Complexify.liftCLM_cconj T u
        _ = Complexify.cconj ((a : ℂ) • u) := by rw [hTu]
        _ = (a : ℂ) • Complexify.cconj u := by rw [Complexify.cconj_smul, Complex.conj_ofReal]
    have hPu : P u = u := hPD z
    have hPv : P v = 0 := by
      have hP'u : P' u = 0 := by
        have h1 : u - P' u = u := h1P'D z
        exact sub_eq_self.mp h1
      have hconj := congrArg Complexify.cconj hP'u
      simpa [P', v, Complexify.cconj_cconj] using hconj
    let S : Complexify H →L[ℂ] Complexify H := (innerSL ℂ v).smulRight u
    have hSTC : S * TC = TC * S := by
      apply ContinuousLinearMap.ext; intro w
      change ⟪v, TC w⟫_ℂ • u = TC (⟪v, w⟫_ℂ • u)
      rw [← ContinuousLinearMap.adjoint_inner_left, hTC_sa, hTv, inner_smul_left,
        Complex.conj_ofReal, map_smul, hTu, smul_smul, mul_comm]
    have hSP : S * P = P * S := hP_comm S hSTC
    have hSPv := congrArg (fun M : Complexify H →L[ℂ] Complexify H => M v) hSP
    change ⟪v, P v⟫_ℂ • u = P (⟪v, v⟫_ℂ • u) at hSPv
    rw [hPv, inner_zero_right, zero_smul, map_smul, hPu] at hSPv
    have hvv_ne : ⟪v, v⟫_ℂ ≠ 0 := fun h0 => hv_ne (inner_self_eq_zero.mp h0)
    exact hz ((smul_eq_zero.mp hSPv.symm).resolve_left hvv_ne)
  have hP_eq_P' : P = P' := by
    have hPP' : P = P * P' := by
      have h1 : P - P * P' = 0 := by simpa only [D, mul_sub, mul_one] using hD0
      exact sub_eq_zero.mp h1
    have hP'_eq : P' = P * P' := by
      -- Conjugating `P = P * P'` gives `P' = P' * P = P * P'`.
      apply ContinuousLinearMap.ext; intro z
      have h1 := congrArg (fun M : Complexify H →L[ℂ] Complexify H => Complexify.cconj (M (Complexify.cconj z))) hPP'
      change P' z = Complexify.cconj (P (P' (Complexify.cconj z))) at h1
      rw [h1, hP'_apply, Complexify.cconj_cconj]
      change Complexify.cconj (P (Complexify.cconj (P z))) = (P * P') z
      have h2 : (P' * P) z = (P * P') z := congrArg (fun M : Complexify H →L[ℂ] Complexify H => M z) hP'P
      rw [← h2]
      change Complexify.cconj (P (Complexify.cconj (P z))) = P' (P z)
      rfl
    exact hPP'.trans hP'_eq.symm
  have hP_cconj : ∀ z, Complexify.cconj (P z) = P (Complexify.cconj z) := fun z => by
    have h1 := congrArg (fun M : Complexify H →L[ℂ] Complexify H => M (Complexify.cconj z)) hP_eq_P'
    simpa only [hP'_apply, Complexify.cconj_cconj] using h1.symm
  have hP_real_im : ∀ x : H, (P ⟨x, 0⟩).im = 0 := fun x => by
    have h1 : Complexify.cconj (P ⟨x, 0⟩) = P ⟨x, 0⟩ := by
      rw [hP_cconj]
      congr 1; apply Complexify.ext <;> simp
    have h2 : -(P ⟨x, 0⟩).im = (P ⟨x, 0⟩).im := congrArg Complexify.im h1
    have h3 : (2 : ℝ) • (P ⟨x, 0⟩).im = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h2.symm
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  -- Restrict `P` to real `H`
  let PR : H →L[ℝ] H :=
    LinearMap.mkContinuous
      { toFun := fun x => (P ⟨x, 0⟩).re
        map_add' := fun x y => by
          have hxy : (⟨x + y, 0⟩ : Complexify H) = ⟨x, 0⟩ + ⟨y, 0⟩ := by apply Complexify.ext <;> simp
          rw [hxy, map_add]; rfl
        map_smul' := fun r x => by
          have hrx : (⟨r • x, 0⟩ : Complexify H) = (r : ℂ) • ⟨x, 0⟩ := by
            apply Complexify.ext
            · simp only [Complexify.smul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_smul, sub_zero]
            · simp only [Complexify.smul_im, Complex.ofReal_re, Complex.ofReal_im,
                smul_zero, zero_smul, add_zero]
          change (P ⟨r • x, 0⟩).re = r • (P ⟨x, 0⟩).re
          rw [hrx, map_smul]
          simp only [Complexify.smul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_smul, sub_zero] }
      ‖P‖ fun x => by
        change ‖(P ⟨x, 0⟩).re‖ ≤ ‖P‖ * ‖x‖
        calc ‖(P ⟨x, 0⟩).re‖ ≤ ‖P ⟨x, 0⟩‖ := Complexify.norm_re_le _
          _ ≤ ‖P‖ * ‖(⟨x, 0⟩ : Complexify H)‖ := P.le_opNorm _
          _ = ‖P‖ * ‖x‖ := by
              have hnx : ‖(⟨x, 0⟩ : Complexify H)‖ = ‖x‖ := by
                have hsq : ‖(⟨x, 0⟩ : Complexify H)‖ ^ 2 = ‖x‖ ^ 2 := by
                  simp [Complexify.norm_sq_eq]
                nlinarith [norm_nonneg (⟨x, 0⟩ : Complexify H), norm_nonneg x]
              rw [hnx]
  have hP_emb : ∀ x : H, P ⟨x, 0⟩ = ⟨PR x, 0⟩ := fun x =>
    Complexify.ext rfl (hP_real_im x)
  have h1P_emb : ∀ x : H, (1 - P) ⟨x, 0⟩ = ⟨(1 - PR) x, 0⟩ := fun x => by
    change ⟨x, 0⟩ - P ⟨x, 0⟩ = ⟨x - PR x, 0⟩
    rw [hP_emb x]; apply Complexify.ext <;> simp
  have hnorm_emb : ∀ x : H, ‖(⟨x, 0⟩ : Complexify H)‖ = ‖x‖ := fun x => by
    have hsq : ‖(⟨x, 0⟩ : Complexify H)‖ ^ 2 = ‖x‖ ^ 2 := by simp [Complexify.norm_sq_eq]
    nlinarith [norm_nonneg (⟨x, 0⟩ : Complexify H), norm_nonneg x]
  refine ⟨PR, ?_, ?_, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext; intro x
    have h1 := congrArg (fun M : Complexify H →L[ℂ] Complexify H => (M ⟨x, 0⟩).re) hP2
    change (P (P ⟨x, 0⟩)).re = (P ⟨x, 0⟩).re at h1
    rw [hP_emb x] at h1
    exact h1
  · apply ContinuousLinearMap.ext; intro x
    apply ext_inner_right ℝ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 : (⟪P ⟨x, 0⟩, ⟨y, 0⟩⟫_ℂ).re = (⟪⟨x, 0⟩, P ⟨y, 0⟩⟫_ℂ).re := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hP_sa]
    rw [hP_emb x, hP_emb y] at h1
    simpa only [Complexify.inner_eq_ip, Complexify.ip_re, inner_zero_left, add_zero] using h1.symm
  · intro S hST
    have hSC : Complexify.liftCLM S * TC = TC * Complexify.liftCLM S := by
      simp only [TC, ← Complexify.liftCLM_mul, hST]
    have hSP := hP_comm (Complexify.liftCLM S) hSC
    apply ContinuousLinearMap.ext; intro x
    have h1 := congrArg (fun M : Complexify H →L[ℂ] Complexify H => (M ⟨x, 0⟩).re) hSP
    change (Complexify.liftCLM S (P ⟨x, 0⟩)).re = (P (Complexify.liftCLM S ⟨x, 0⟩)).re at h1
    rw [hP_emb x] at h1
    have hS0 : Complexify.liftCLM S ⟨x, 0⟩ = ⟨S x, 0⟩ := by
      apply Complexify.ext <;> simp
    rw [hS0] at h1
    exact h1
  · intro v
    have h1 := hP_le ⟨v, 0⟩
    change (⟪TC (P ⟨v, 0⟩), P ⟨v, 0⟩⟫_ℂ).re ≤ a * ‖P ⟨v, 0⟩‖ ^ 2 at h1
    rw [hP_emb v, hnorm_emb] at h1
    simpa only [TC, Complexify.inner_eq_ip, Complexify.ip_re, Complexify.liftCLM_re,
      Complexify.liftCLM_im, map_zero, inner_zero_left, add_zero, RCLike.re_to_real] using h1
  · intro v
    have h1 := hP_ge ⟨v, 0⟩
    change a * ‖(1 - P) ⟨v, 0⟩‖ ^ 2 ≤ (⟪TC ((1 - P) ⟨v, 0⟩), (1 - P) ⟨v, 0⟩⟫_ℂ).re at h1
    rw [h1P_emb v, hnorm_emb] at h1
    simpa only [TC, Complexify.inner_eq_ip, Complexify.ip_re, Complexify.liftCLM_re,
      Complexify.liftCLM_im, map_zero, inner_zero_left, add_zero, RCLike.re_to_real] using h1

end RealFromComplexC12

/-! ## 6. General `[RCLike 𝕜]` Spectral Projections from Complex Spectral Projections -/

section RCLikeFromComplexC12

/-- Thin wrapper type used locally inside `spectralProjectionSelfAdjoint_of_complex` to transport
a `[RCLike 𝕜]` Hilbert space to `ℝ` (when `RCLike.I = 0`) or `ℂ` (when `RCLike.I * RCLike.I = -1`)
without creating scalar-multiplication or norm typeclass diamonds. -/
private structure RCLikeWrap (H : Type u) where
  val : H

private instance {H : Type u} [Zero H] : Zero (RCLikeWrap H) := ⟨⟨0⟩⟩
private instance {H : Type u} [Add H] : Add (RCLikeWrap H) := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance {H : Type u} [Neg H] : Neg (RCLikeWrap H) := ⟨fun x => ⟨-x.val⟩⟩
private instance {H : Type u} [Sub H] : Sub (RCLikeWrap H) := ⟨fun x y => ⟨x.val - y.val⟩⟩

private instance {H : Type u} [AddCommGroup H] : AddCommGroup (RCLikeWrap H) where
  add_assoc a b c := by cases a; cases b; cases c; exact congrArg RCLikeWrap.mk (add_assoc _ _ _)
  zero_add a := by cases a; exact congrArg RCLikeWrap.mk (zero_add _)
  add_zero a := by cases a; exact congrArg RCLikeWrap.mk (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by cases a; exact congrArg RCLikeWrap.mk (neg_add_cancel _)
  add_comm a b := by cases a; cases b; exact congrArg RCLikeWrap.mk (add_comm _ _)
  sub_eq_add_neg a b := by cases a; cases b; exact congrArg RCLikeWrap.mk (sub_eq_add_neg _ _)

/-- Pure-kernel reduction of the full `[RCLike 𝕜]` spectral projection binder
`SpectralProjectionSelfAdjoint.{u}` to the complex-Hilbert-space spectral projection statement
(backed by Teschl 2014 OA Thm. 3.6 & Lem. 4.5 / Cor. 4.7 on arbitrary complex Hilbert spaces). -/
theorem spectralProjectionSelfAdjoint_of_complex
    (hC12C : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : H →L[ℂ] H), ContinuousLinearMap.adjoint T = T → ∀ a : ℝ,
      ∃ P : H →L[ℂ] H,
        P * P = P ∧ ContinuousLinearMap.adjoint P = P ∧
        (∀ S : H →L[ℂ] H, S * T = T * S → S * P = P * S) ∧
        (∀ v : H, RCLike.re ⟪T (P v), P v⟫_ℂ ≤ a * ‖P v‖ ^ 2) ∧
        (∀ v : H, a * ‖(1 - P) v‖ ^ 2 ≤ RCLike.re ⟪T ((1 - P) v), (1 - P) v⟫_ℂ)) :
    SpectralProjectionSelfAdjoint.{u} := by
  intro 𝕜 _ H _ _ _ T hT_sa a
  rcases RCLike.I_mul_I_ax (K := 𝕜) with hI0 | hI1
  · -- Case `𝕜 ≅ ℝ` (`RCLike.I = 0`): reduce to `spectralProjectionSelfAdjoint_real_of_complex`.
    have hre_eq : ∀ c : 𝕜, (RCLike.re c : 𝕜) = c := fun c => by
      have h := RCLike.re_add_im c
      rw [hI0, mul_zero, add_zero] at h
      exact h
    have hconj_id : ∀ c : 𝕜, starRingEnd 𝕜 c = c := fun c => by
      rw [← hre_eq c, RCLike.conj_ofReal]
    let : SMul ℝ (RCLikeWrap H) := ⟨fun r x => ⟨(r : 𝕜) • x.val⟩⟩
    let : Module ℝ (RCLikeWrap H) :=
      { one_smul := fun x => by
          cases x
          change RCLikeWrap.mk (((1 : ℝ) : 𝕜) • _) = _
          simp
        mul_smul := fun r s x => by
          cases x
          change RCLikeWrap.mk (((r * s : ℝ) : 𝕜) • _) = RCLikeWrap.mk ((r : 𝕜) • ((s : 𝕜) • _))
          rw [RCLike.ofReal_mul, mul_smul]
        smul_zero := fun r => by
          change RCLikeWrap.mk ((r : 𝕜) • (0 : H)) = RCLikeWrap.mk 0
          rw [smul_zero]
        smul_add := fun r x y => by
          cases x; cases y
          change RCLikeWrap.mk ((r : 𝕜) • (_ + _)) = RCLikeWrap.mk ((r : 𝕜) • _ + (r : 𝕜) • _)
          rw [smul_add]
        add_smul := fun r s x => by
          cases x
          change RCLikeWrap.mk (((r + s : ℝ) : 𝕜) • _) = RCLikeWrap.mk ((r : 𝕜) • _ + (s : 𝕜) • _)
          rw [RCLike.ofReal_add, add_smul]
        zero_smul := fun x => by
          cases x
          change RCLikeWrap.mk (((0 : ℝ) : 𝕜) • _) = RCLikeWrap.mk 0
          rw [RCLike.ofReal_zero, zero_smul] }
    let ipR : RCLikeWrap H → RCLikeWrap H → ℝ := fun x y => RCLike.re ⟪x.val, y.val⟫_𝕜
    let coreR : InnerProductSpace.Core ℝ (RCLikeWrap H) :=
      { inner := ipR
        conj_inner_symm := fun x y => by
          change RCLike.re ⟪y.val, x.val⟫_𝕜 = RCLike.re ⟪x.val, y.val⟫_𝕜
          rw [← inner_conj_symm, hconj_id]
        re_inner_nonneg := fun x => by
          change 0 ≤ RCLike.re ⟪x.val, x.val⟫_𝕜
          rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
          positivity
        add_left := fun x y z => by
          change RCLike.re ⟪x.val + y.val, z.val⟫_𝕜 =
            RCLike.re ⟪x.val, z.val⟫_𝕜 + RCLike.re ⟪y.val, z.val⟫_𝕜
          rw [inner_add_left, map_add]
        smul_left := fun x y r => by
          change RCLike.re ⟪(r : 𝕜) • x.val, y.val⟫_𝕜 = r * RCLike.re ⟪x.val, y.val⟫_𝕜
          rw [inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
        definite := fun x hx => by
          change RCLike.re ⟪x.val, x.val⟫_𝕜 = 0 at hx
          rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)] at hx
          have h0 : ‖x.val‖ = 0 := by nlinarith [norm_nonneg x.val]
          cases x
          exact congrArg RCLikeWrap.mk (norm_eq_zero.mp h0) }
    let : NormedAddCommGroup (RCLikeWrap H) := coreR.toNormedAddCommGroup
    have hnormR : ∀ x : RCLikeWrap H, ‖x‖ = ‖x.val‖ := fun x => by
      change Real.sqrt (RCLike.re ⟪x.val, x.val⟫_𝕜) = ‖x.val‖
      rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), Real.sqrt_sq (norm_nonneg _)]
    let : NormedSpace ℝ (RCLikeWrap H) :=
      { norm_smul_le := fun r x => by
          rw [hnormR, hnormR]
          change ‖(r : 𝕜) • x.val‖ ≤ ‖r‖ * ‖x.val‖
          rw [norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs] }
    let : InnerProductSpace ℝ (RCLikeWrap H) :=
      { toNormedSpace := inferInstance
        inner := ipR
        norm_sq_eq_re_inner := fun x => by
          rw [hnormR]
          simp [ipR, RCLike.re_to_real]
        conj_inner_symm := coreR.conj_inner_symm
        add_left := coreR.add_left
        smul_left := coreR.smul_left }
    let : CompleteSpace (RCLikeWrap H) := by
      refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
      have huc : CauchySeq (fun n => (u n).val) := by
        rw [Metric.cauchySeq_iff] at hu ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hu ε hε
        refine ⟨N, fun m hm n hn => ?_⟩
        have h1 := hN m hm n hn
        rw [dist_eq_norm, hnormR] at h1
        rw [dist_eq_norm]
        exact h1
      obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete huc
      refine ⟨⟨x₀⟩, ?_⟩
      rw [Metric.tendsto_atTop] at hx₀ ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hx₀ ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      rw [dist_eq_norm, hnormR]
      rw [dist_eq_norm] at h1
      exact h1
    let liftR : (H →L[𝕜] H) → (RCLikeWrap H →L[ℝ] RCLikeWrap H) := fun S =>
      LinearMap.mkContinuous
        { toFun := fun x => ⟨S x.val⟩
          map_add' := fun x y => congrArg RCLikeWrap.mk (map_add S x.val y.val)
          map_smul' := fun r x => congrArg RCLikeWrap.mk (map_smul S (r : 𝕜) x.val) }
        ‖S‖ fun x => by
          change ‖(⟨S x.val⟩ : RCLikeWrap H)‖ ≤ ‖S‖ * ‖x‖
          rw [hnormR, hnormR]
          exact S.le_opNorm x.val
    let TR : RCLikeWrap H →L[ℝ] RCLikeWrap H := liftR T
    have hTR_sa : ContinuousLinearMap.adjoint TR = TR := by
      apply ContinuousLinearMap.ext; intro x
      apply ext_inner_right ℝ; intro y
      rw [ContinuousLinearMap.adjoint_inner_left]
      change RCLike.re ⟪x.val, T y.val⟫_𝕜 = RCLike.re ⟪T x.val, y.val⟫_𝕜
      rw [← ContinuousLinearMap.adjoint_inner_left, hT_sa]
    obtain ⟨PR, hPR2, hPR_sa, hPR_comm, hPR_le, hPR_ge⟩ :=
      spectralProjectionSelfAdjoint_real_of_complex hC12C (RCLikeWrap H) TR hTR_sa a
    let P : H →L[𝕜] H :=
      LinearMap.mkContinuous
        { toFun := fun x => (PR ⟨x⟩).val
          map_add' := fun x y => congrArg RCLikeWrap.val (map_add PR ⟨x⟩ ⟨y⟩)
          map_smul' := fun c x => by
            change (PR ⟨c • x⟩).val = c • (PR ⟨x⟩).val
            have h1 : (⟨c • x⟩ : RCLikeWrap H) = (RCLike.re c) • (⟨x⟩ : RCLikeWrap H) :=
              congrArg RCLikeWrap.mk (by rw [hre_eq c])
            rw [h1, map_smul]
            change (RCLike.re c : 𝕜) • (PR ⟨x⟩).val = c • (PR ⟨x⟩).val
            rw [hre_eq c] }
        ‖PR‖ fun x => by
          change ‖(PR ⟨x⟩).val‖ ≤ ‖PR‖ * ‖x‖
          rw [← hnormR (PR ⟨x⟩), ← hnormR ⟨x⟩]
          exact PR.le_opNorm ⟨x⟩
    refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
    · apply ContinuousLinearMap.ext; intro x
      exact congrArg (fun M : RCLikeWrap H →L[ℝ] RCLikeWrap H => (M ⟨x⟩).val) hPR2
    · apply ContinuousLinearMap.ext; intro x
      apply ext_inner_right 𝕜; intro y
      rw [ContinuousLinearMap.adjoint_inner_left]
      rw [← hre_eq ⟪x, P y⟫_𝕜, ← hre_eq ⟪P x, y⟫_𝕜]
      congr 1
      have h1 : ⟪(⟨x⟩ : RCLikeWrap H), PR ⟨y⟩⟫_ℝ = ⟪PR ⟨x⟩, (⟨y⟩ : RCLikeWrap H)⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hPR_sa]
      exact h1
    · intro S hST
      have hST_R : liftR S * TR = TR * liftR S := by
        apply ContinuousLinearMap.ext; intro x
        exact congrArg RCLikeWrap.mk (congrArg (fun M : H →L[𝕜] H => M x.val) hST)
      have hSP_R := hPR_comm (liftR S) hST_R
      apply ContinuousLinearMap.ext; intro x
      exact congrArg (fun M : RCLikeWrap H →L[ℝ] RCLikeWrap H => (M ⟨x⟩).val) hSP_R
    · intro v
      have h1 := hPR_le ⟨v⟩
      change RCLike.re (RCLike.re ⟪T (P v), P v⟫_𝕜) ≤ a * ‖PR ⟨v⟩‖ ^ 2 at h1
      rw [RCLike.re_to_real, hnormR] at h1
      exact h1
    · intro v
      have h1 := hPR_ge ⟨v⟩
      change a * ‖(1 - PR) ⟨v⟩‖ ^ 2 ≤ RCLike.re (RCLike.re ⟪T ((1 - P) v), (1 - P) v⟫_𝕜) at h1
      rw [RCLike.re_to_real, hnormR] at h1
      exact h1
  · -- Case `𝕜 ≅ ℂ` (`RCLike.I * RCLike.I = -1`): transport directly to `hC12C`.
    let φ : ℂ → 𝕜 := fun z => (z.re : 𝕜) + (z.im : 𝕜) * RCLike.I
    let ψ : 𝕜 → ℂ := fun c => ⟨RCLike.re c, RCLike.im c⟩
    have hφψ : ∀ c : 𝕜, φ (ψ c) = c := fun c => RCLike.re_add_im c
    have hψφ : ∀ z : ℂ, ψ (φ z) = z := fun z => by
      have h1 : (RCLike.re (φ z) : 𝕜) + (RCLike.im (φ z) : 𝕜) * RCLike.I =
          (z.re : 𝕜) + (z.im : 𝕜) * RCLike.I := RCLike.re_add_im (φ z)
      have h2 := congrArg (starRingEnd 𝕜) h1
      simp only [map_add, map_mul, RCLike.conj_ofReal, RCLike.conj_I, mul_neg] at h2
      have hre : RCLike.re (φ z) = z.re := by
        have hadd : ((RCLike.re (φ z) : 𝕜) + (RCLike.im (φ z) : 𝕜) * RCLike.I) +
            ((RCLike.re (φ z) : 𝕜) + -((RCLike.im (φ z) : 𝕜) * RCLike.I)) =
            ((z.re : 𝕜) + (z.im : 𝕜) * RCLike.I) +
            ((z.re : 𝕜) + -((z.im : 𝕜) * RCLike.I)) := congrArg₂ (· + ·) h1 h2
        have h2eq : ((2 * RCLike.re (φ z) : ℝ) : 𝕜) = ((2 * z.re : ℝ) : 𝕜) := by
          rw [RCLike.ofReal_mul, RCLike.ofReal_mul, RCLike.ofReal_ofNat]
          linear_combination hadd
        have hre2 := congrArg RCLike.re h2eq
        rw [RCLike.ofReal_re, RCLike.ofReal_re] at hre2
        linarith
      have him : RCLike.im (φ z) = z.im := by
        have hsub : ((RCLike.re (φ z) : 𝕜) + (RCLike.im (φ z) : 𝕜) * RCLike.I) -
            ((RCLike.re (φ z) : 𝕜) + -((RCLike.im (φ z) : 𝕜) * RCLike.I)) =
            ((z.re : 𝕜) + (z.im : 𝕜) * RCLike.I) -
            ((z.re : 𝕜) + -((z.im : 𝕜) * RCLike.I)) := congrArg₂ (· - ·) h1 h2
        have hmulI := congrArg (· * (RCLike.I : 𝕜)) hsub
        have h2eq : ((-2 * RCLike.im (φ z) : ℝ) : 𝕜) = ((-2 * z.im : ℝ) : 𝕜) := by
          rw [RCLike.ofReal_mul, RCLike.ofReal_mul, RCLike.ofReal_neg, RCLike.ofReal_ofNat]
          linear_combination hmulI - (2 * (RCLike.im (φ z) : 𝕜) - 2 * (z.im : 𝕜)) * hI1
        have hre2 := congrArg RCLike.re h2eq
        rw [RCLike.ofReal_re, RCLike.ofReal_re] at hre2
        linarith
      exact Complex.ext hre him
    have hφ_zero : φ 0 = 0 := by
      simp [φ]
    have hφ_one : φ 1 = 1 := by
      simp [φ]
    have hφ_add : ∀ z w : ℂ, φ (z + w) = φ z + φ w := fun z w => by
      simp only [φ, Complex.add_re, Complex.add_im, RCLike.ofReal_add]
      ring
    have hφ_mul : ∀ z w : ℂ, φ (z * w) = φ z * φ w := fun z w => by
      simp only [φ, Complex.mul_re, Complex.mul_im, RCLike.ofReal_sub, RCLike.ofReal_add,
        RCLike.ofReal_mul]
      linear_combination -((z.im : 𝕜) * (w.im : 𝕜)) * hI1
    have hφ_conj : ∀ z : ℂ, φ (starRingEnd ℂ z) = starRingEnd 𝕜 (φ z) := fun z => by
      simp only [φ, Complex.conj_re, Complex.conj_im, RCLike.ofReal_neg, map_add, map_mul,
        RCLike.conj_ofReal, RCLike.conj_I]
      ring
    have hψ_add : ∀ c d : 𝕜, ψ (c + d) = ψ c + ψ d := fun c d => by
      conv_lhs => rw [← hφψ c, ← hφψ d, ← hφ_add]
      exact hψφ _
    have hψ_mul : ∀ c d : 𝕜, ψ (c * d) = ψ c * ψ d := fun c d => by
      conv_lhs => rw [← hφψ c, ← hφψ d, ← hφ_mul]
      exact hψφ _
    have hψ_conj : ∀ c : 𝕜, ψ (starRingEnd 𝕜 c) = starRingEnd ℂ (ψ c) := fun c => by
      conv_lhs => rw [← hφψ c, ← hφ_conj]
      exact hψφ _
    have hφ_norm : ∀ z : ℂ, ‖φ z‖ = ‖z‖ := fun z => by
      have hsq : ‖φ z‖ ^ 2 = ‖z‖ ^ 2 := by
        have hk : RCLike.re (starRingEnd 𝕜 (φ z) * φ z) = ‖φ z‖ ^ 2 := by
          rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
        have hc : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
          have h1 := RCLike.conj_mul z
          have h2 := congrArg Complex.re h1
          simpa [← Complex.ofReal_pow] using h2
        have hre_eq : RCLike.re (starRingEnd 𝕜 (φ z) * φ z) = (starRingEnd ℂ z * z).re := by
          rw [← hφ_conj, ← hφ_mul]
          exact congrArg Complex.re (hψφ (starRingEnd ℂ z * z))
        linarith
      nlinarith [norm_nonneg (φ z), norm_nonneg z]
    let : SMul ℂ (RCLikeWrap H) := ⟨fun z x => ⟨φ z • x.val⟩⟩
    let : Module ℂ (RCLikeWrap H) :=
      { one_smul := fun x => by
          cases x
          change RCLikeWrap.mk (φ 1 • _) = _
          rw [hφ_one, one_smul]
        mul_smul := fun z w x => by
          cases x
          change RCLikeWrap.mk (φ (z * w) • _) = RCLikeWrap.mk (φ z • (φ w • _))
          rw [hφ_mul, mul_smul]
        smul_zero := fun z => by
          change RCLikeWrap.mk (φ z • (0 : H)) = RCLikeWrap.mk 0
          rw [smul_zero]
        smul_add := fun z x y => by
          cases x; cases y
          change RCLikeWrap.mk (φ z • (_ + _)) = RCLikeWrap.mk (φ z • _ + φ z • _)
          rw [smul_add]
        add_smul := fun z w x => by
          cases x
          change RCLikeWrap.mk (φ (z + w) • _) = RCLikeWrap.mk (φ z • _ + φ w • _)
          rw [hφ_add, add_smul]
        zero_smul := fun x => by
          cases x
          change RCLikeWrap.mk (φ 0 • _) = RCLikeWrap.mk 0
          rw [hφ_zero, zero_smul] }
    let ipC : RCLikeWrap H → RCLikeWrap H → ℂ := fun x y => ψ ⟪x.val, y.val⟫_𝕜
    let coreC : InnerProductSpace.Core ℂ (RCLikeWrap H) :=
      { inner := ipC
        conj_inner_symm := fun x y => by
          change starRingEnd ℂ (ψ ⟪y.val, x.val⟫_𝕜) = ψ ⟪x.val, y.val⟫_𝕜
          rw [← hψ_conj, inner_conj_symm]
        re_inner_nonneg := fun x => by
          change 0 ≤ RCLike.re ⟪x.val, x.val⟫_𝕜
          rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
          positivity
        add_left := fun x y z => by
          change ψ ⟪x.val + y.val, z.val⟫_𝕜 = ψ ⟪x.val, z.val⟫_𝕜 + ψ ⟪y.val, z.val⟫_𝕜
          rw [inner_add_left, hψ_add]
        smul_left := fun x y z => by
          change ψ ⟪φ z • x.val, y.val⟫_𝕜 = starRingEnd ℂ z * ψ ⟪x.val, y.val⟫_𝕜
          rw [inner_smul_left, hψ_mul, hψ_conj, hψφ]
        definite := fun x hx => by
          have hre0 : RCLike.re ⟪x.val, x.val⟫_𝕜 = 0 := congrArg Complex.re hx
          rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)] at hre0
          have h0 : ‖x.val‖ = 0 := by nlinarith [norm_nonneg x.val]
          cases x
          exact congrArg RCLikeWrap.mk (norm_eq_zero.mp h0) }
    let : NormedAddCommGroup (RCLikeWrap H) := coreC.toNormedAddCommGroup
    have hnormC : ∀ x : RCLikeWrap H, ‖x‖ = ‖x.val‖ := fun x => by
      change Real.sqrt (RCLike.re ⟪x.val, x.val⟫_𝕜) = ‖x.val‖
      rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), Real.sqrt_sq (norm_nonneg _)]
    let : NormedSpace ℂ (RCLikeWrap H) :=
      { norm_smul_le := fun z x => by
          rw [hnormC, hnormC]
          change ‖φ z • x.val‖ ≤ ‖z‖ * ‖x.val‖
          rw [norm_smul, hφ_norm] }
    let : InnerProductSpace ℂ (RCLikeWrap H) :=
      { toNormedSpace := inferInstance
        inner := ipC
        norm_sq_eq_re_inner := fun x => by
          rw [hnormC]
          exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) x.val
        conj_inner_symm := coreC.conj_inner_symm
        add_left := coreC.add_left
        smul_left := coreC.smul_left }
    let : CompleteSpace (RCLikeWrap H) := by
      refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
      have huc : CauchySeq (fun n => (u n).val) := by
        rw [Metric.cauchySeq_iff] at hu ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hu ε hε
        refine ⟨N, fun m hm n hn => ?_⟩
        have h1 := hN m hm n hn
        rw [dist_eq_norm, hnormC] at h1
        rw [dist_eq_norm]
        exact h1
      obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete huc
      refine ⟨⟨x₀⟩, ?_⟩
      rw [Metric.tendsto_atTop] at hx₀ ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hx₀ ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      rw [dist_eq_norm, hnormC]
      rw [dist_eq_norm] at h1
      exact h1
    let liftC : (H →L[𝕜] H) → (RCLikeWrap H →L[ℂ] RCLikeWrap H) := fun S =>
      LinearMap.mkContinuous
        { toFun := fun x => ⟨S x.val⟩
          map_add' := fun x y => congrArg RCLikeWrap.mk (map_add S x.val y.val)
          map_smul' := fun z x => congrArg RCLikeWrap.mk (map_smul S (φ z) x.val) }
        ‖S‖ fun x => by
          change ‖(⟨S x.val⟩ : RCLikeWrap H)‖ ≤ ‖S‖ * ‖x‖
          rw [hnormC, hnormC]
          exact S.le_opNorm x.val
    let TC : RCLikeWrap H →L[ℂ] RCLikeWrap H := liftC T
    have hTC_sa : ContinuousLinearMap.adjoint TC = TC := by
      apply ContinuousLinearMap.ext; intro x
      apply ext_inner_right ℂ; intro y
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ψ ⟪x.val, T y.val⟫_𝕜 = ψ ⟪T x.val, y.val⟫_𝕜
      rw [← ContinuousLinearMap.adjoint_inner_left, hT_sa]
    obtain ⟨PC, hPC2, hPC_sa, hPC_comm, hPC_le, hPC_ge⟩ :=
      hC12C (RCLikeWrap H) TC hTC_sa a
    let P : H →L[𝕜] H :=
      LinearMap.mkContinuous
        { toFun := fun x => (PC ⟨x⟩).val
          map_add' := fun x y => congrArg RCLikeWrap.val (map_add PC ⟨x⟩ ⟨y⟩)
          map_smul' := fun c x => by
            change (PC ⟨c • x⟩).val = c • (PC ⟨x⟩).val
            have h1 : (⟨c • x⟩ : RCLikeWrap H) = (ψ c) • (⟨x⟩ : RCLikeWrap H) :=
              congrArg RCLikeWrap.mk (by rw [hφψ c])
            rw [h1, map_smul]
            change φ (ψ c) • (PC ⟨x⟩).val = c • (PC ⟨x⟩).val
            rw [hφψ c] }
        ‖PC‖ fun x => by
          change ‖(PC ⟨x⟩).val‖ ≤ ‖PC‖ * ‖x‖
          rw [← hnormC (PC ⟨x⟩), ← hnormC ⟨x⟩]
          exact PC.le_opNorm ⟨x⟩
    refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
    · apply ContinuousLinearMap.ext; intro x
      exact congrArg (fun M : RCLikeWrap H →L[ℂ] RCLikeWrap H => (M ⟨x⟩).val) hPC2
    · apply ContinuousLinearMap.ext; intro x
      apply ext_inner_right 𝕜; intro y
      rw [ContinuousLinearMap.adjoint_inner_left]
      rw [← hφψ ⟪x, P y⟫_𝕜, ← hφψ ⟪P x, y⟫_𝕜]
      congr 1
      have h1 : ⟪(⟨x⟩ : RCLikeWrap H), PC ⟨y⟩⟫_ℂ = ⟪PC ⟨x⟩, (⟨y⟩ : RCLikeWrap H)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hPC_sa]
      exact h1
    · intro S hST
      have hST_C : liftC S * TC = TC * liftC S := by
        apply ContinuousLinearMap.ext; intro x
        exact congrArg RCLikeWrap.mk (congrArg (fun M : H →L[𝕜] H => M x.val) hST)
      have hSP_C := hPC_comm (liftC S) hST_C
      apply ContinuousLinearMap.ext; intro x
      exact congrArg (fun M : RCLikeWrap H →L[ℂ] RCLikeWrap H => (M ⟨x⟩).val) hSP_C
    · intro v
      have h1 := hPC_le ⟨v⟩
      change RCLike.re ⟪T (P v), P v⟫_𝕜 ≤ a * ‖PC ⟨v⟩‖ ^ 2 at h1
      rw [hnormC] at h1
      exact h1
    · intro v
      have h1 := hPC_ge ⟨v⟩
      change a * ‖(1 - PC) ⟨v⟩‖ ^ 2 ≤ RCLike.re ⟪T ((1 - P) v), (1 - P) v⟫_𝕜 at h1
      rw [hnormC] at h1
      exact h1

end RCLikeFromComplexC12

end MicrotransitiveBanachSpacesAreHilbert.Problem15

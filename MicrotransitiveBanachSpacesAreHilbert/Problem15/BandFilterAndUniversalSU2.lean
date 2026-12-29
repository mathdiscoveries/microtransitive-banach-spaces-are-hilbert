/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BB3UniversalSU2
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BB1DerivedIsotropy
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.LadderParabolaNMax

/-!
# Sections A6 & B3: Band-Pass Filtering, Universal `su(2)` Extraction, and Pure-Spin-1/2 Splitting with Auxiliary Premises

Exports the full Section A6 + Section B3 toolkit and proves **Theorem B3(4)**:
* `UltraChain`, `IterBanach`, `iterBanach`, `iterPoint`: finite iterated nonprincipal ultrapowers
  of a real Banach space preserving completeness, infinite-dimensionality, `Λ`-LT, and
  non-Euclideanity.
* `exists_tangentUltrapowerIso` uses `LTNormAnalytic` and the stated LT and osculating data
  to construct a real Hilbert isometry `BanachUltrapower O.HV 𝒰 ≃ₗᵢ[ℝ] O'.HV` intertwining
  skew parts and ultrapowers for uniformly bounded isotropy sequences with bounded skew parts.
* `su2_in_isotropy_of_ultra_wot_family`: unified **Theorem B3(4) Part 1** (and **Theorem B4(B)**
  Step 2) extracting an exact nonzero `su(2)`-triple inside the isotropy subalgebra of a finite
  iterated ultrapower for an ultrapower-stable family of WOT-closed Lie subalgebras of
  skew-Hermitian operators. This uses a unit base point, UIT at the initial infinite-dimensional
  non-Euclidean real `Λ`-LT Banach space (both constants at least one) and twelve auxiliary results.
* `su2_automorphism_is_orthogonal`: in the cyclic basis of `su(2)`, the third column of
  an injective bracket-preserving matrix has squared Euclidean norm one.
* `su2_half_int_nmax_gap`: elementary `c = -c` real-structure identity eliminating half-integer
  spins `j_max ≥ 3/2` via the `𝒩_max` gap (`p15_lie_newton_schulz_and_nmax_and_dyadic`).
* `pure_spin_half_of_no_int_spin` (**Theorem B3(4) Part 2**) uses nine auxiliary results.
  Under the geometric and isotropy hypotheses below, absence of positive integer spin yields
  a nontrivial involution with infinite-dimensional non-Euclidean `Λ′`-LT negative eigenspace
  for some `Λ′ ≥ 1`. The three generators lie in the negative ideal and their doubled
  restrictions satisfy the quaternion relations.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace InnerProduct

universe u

/-- A real vector space of rank at most one is finite-dimensional. -/
theorem finite_of_rank_le_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h : Module.rank ℝ V ≤ 1) : Module.Finite ℝ V :=
  Module.rank_lt_aleph0_iff.1 (h.trans_lt Cardinal.one_lt_aleph0)

private theorem oscData_C_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} (O : OscData x₀) : O.C 0 = 0 := by
  have h := O.hC.2.1 0 (0 : O.HV)
  simpa using h

private theorem su2_ladder_identities
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {A₁ A₂ A₃ : W →L[ℂ] W}
    (hA₁ : A₁† = A₁) (hA₂ : A₂† = A₂)
    (hbr₁₂ : A₁ * A₂ - A₂ * A₁ = ((2 : ℂ) * Complex.I) • A₃)
    (hbr₂₃ : A₂ * A₃ - A₃ * A₂ = ((2 : ℂ) * Complex.I) • A₁)
    (hbr₃₁ : A₃ * A₁ - A₁ * A₃ = ((2 : ℂ) * Complex.I) • A₂)
    {c : ℂ} (hCas : A₁ * A₁ + A₂ * A₂ + A₃ * A₃ = c • (1 : W →L[ℂ] W)) :
    (A₁ + Complex.I • A₂)† = A₁ - Complex.I • A₂ ∧
    (A₁ - Complex.I • A₂)† = A₁ + Complex.I • A₂ ∧
    A₃ * (A₁ + Complex.I • A₂) - (A₁ + Complex.I • A₂) * A₃ = (2 : ℂ) • (A₁ + Complex.I • A₂) ∧
    A₃ * (A₁ - Complex.I • A₂) - (A₁ - Complex.I • A₂) * A₃ = -(2 : ℂ) • (A₁ - Complex.I • A₂) ∧
    (A₁ - Complex.I • A₂) * (A₁ + Complex.I • A₂) = c • (1 : W →L[ℂ] W) - A₃ * A₃ - (2 : ℂ) • A₃ ∧
    (A₁ + Complex.I • A₂) * (A₁ - Complex.I • A₂) = c • (1 : W →L[ℂ] W) - A₃ * A₃ + (2 : ℂ) • A₃ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_add, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I, hA₁, hA₂,
      neg_smul, sub_eq_add_neg]
  · rw [map_sub, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I, hA₁, hA₂,
      neg_smul, sub_neg_eq_add]
  · have h1 : A₃ * A₂ - A₂ * A₃ = -(((2 : ℂ) * Complex.I) • A₁) := by rw [← hbr₂₃]; abel
    calc A₃ * (A₁ + Complex.I • A₂) - (A₁ + Complex.I • A₂) * A₃
        = (A₃ * A₁ - A₁ * A₃) + Complex.I • (A₃ * A₂ - A₂ * A₃) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
      _ = ((2 : ℂ) * Complex.I) • A₂ + Complex.I • (-(((2 : ℂ) * Complex.I) • A₁)) := by rw [hbr₃₁, h1]
      _ = (2 : ℂ) • (A₁ + Complex.I • A₂) := by
            simp only [smul_neg, smul_smul, smul_add]
            have hc1 : -(Complex.I * (2 * Complex.I)) = (2 : ℂ) := by
              calc -(Complex.I * (2 * Complex.I)) = -(2 * (Complex.I * Complex.I)) := by ring
                _ = 2 := by rw [Complex.I_mul_I]; ring
            rw [← neg_smul, hc1]; abel
  · have h1 : A₃ * A₂ - A₂ * A₃ = -(((2 : ℂ) * Complex.I) • A₁) := by rw [← hbr₂₃]; abel
    calc A₃ * (A₁ - Complex.I • A₂) - (A₁ - Complex.I • A₂) * A₃
        = (A₃ * A₁ - A₁ * A₃) - Complex.I • (A₃ * A₂ - A₂ * A₃) := by
            simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
      _ = ((2 : ℂ) * Complex.I) • A₂ - Complex.I • (-(((2 : ℂ) * Complex.I) • A₁)) := by rw [hbr₃₁, h1]
      _ = -(2 : ℂ) • (A₁ - Complex.I • A₂) := by
            simp only [smul_neg, sub_neg_eq_add, smul_sub, neg_smul, smul_smul]
            have hc1 : Complex.I * (2 * Complex.I) = -(2 : ℂ) := by
              calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
                _ = -2 := by rw [Complex.I_mul_I]; ring
            rw [hc1, neg_smul]; module
  · have hcalc : (A₁ - Complex.I • A₂) * (A₁ + Complex.I • A₂) =
        A₁ * A₁ + A₂ * A₂ + Complex.I • (A₁ * A₂ - A₂ * A₁) := by
      calc (A₁ - Complex.I • A₂) * (A₁ + Complex.I • A₂)
          = A₁ * A₁ + Complex.I • (A₁ * A₂) - Complex.I • (A₂ * A₁) -
              (Complex.I * Complex.I) • (A₂ * A₂) := by
              simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]; abel
        _ = A₁ * A₁ + A₂ * A₂ + Complex.I • (A₁ * A₂ - A₂ * A₁) := by
              rw [Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, smul_sub]; abel
    rw [hcalc, hbr₁₂, smul_smul]
    have hc : Complex.I * (2 * Complex.I) = -(2 : ℂ) := by
      calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    rw [hc, neg_smul, eq_sub_of_add_eq hCas]; abel
  · have hcalc : (A₁ + Complex.I • A₂) * (A₁ - Complex.I • A₂) =
        A₁ * A₁ + A₂ * A₂ - Complex.I • (A₁ * A₂ - A₂ * A₁) := by
      calc (A₁ + Complex.I • A₂) * (A₁ - Complex.I • A₂)
          = A₁ * A₁ - Complex.I • (A₁ * A₂) + Complex.I • (A₂ * A₁) -
              (Complex.I * Complex.I) • (A₂ * A₂) := by
              simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]; abel
        _ = A₁ * A₁ + A₂ * A₂ - Complex.I • (A₁ * A₂ - A₂ * A₁) := by
              rw [Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, smul_sub]; abel
    rw [hcalc, hbr₁₂, smul_smul]
    have hc : Complex.I * (2 * Complex.I) = -(2 : ℂ) := by
      calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    rw [hc, neg_smul, sub_neg_eq_add, eq_sub_of_add_eq hCas]

private theorem exp_intertwine_clm
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ι : X →L[ℝ] Y) {T : X →L[ℝ] X} {S : Y →L[ℝ] Y}
    (hact : ∀ x : X, ι (T x) = S (ι x)) (x : X) :
    ι (NormedSpace.exp T x) = NormedSpace.exp S (ι x) := by
  have hpow : ∀ n : ℕ, ι ((T ^ n) x) = (S ^ n) (ι x) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hact, ih]
  have hHas1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T).map
    (ContinuousLinearMap.apply ℝ X x).toAddMonoidHom
    (ContinuousLinearMap.apply ℝ X x).continuous).map
    ι.toAddMonoidHom ι.continuous
  have hHas2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) S).map
    (ContinuousLinearMap.apply ℝ Y (ι x)).toAddMonoidHom
    (ContinuousLinearMap.apply ℝ Y (ι x)).continuous
  refine hHas1.unique (hHas2.congr_fun fun n => ?_)
  change ι (((n.factorial : ℝ)⁻¹ • (T ^ n)) x) = ((n.factorial : ℝ)⁻¹ • (S ^ n)) (ι x)
  rw [smul_apply, smul_apply, map_smul, hpow n]

section IteratedUltrapower

/-- A finite chain of nonprincipal ultrafilters (`𝒰 ≤ atTop`) indexing finite iterated
Banach ultrapowers of a base space `E`. -/
inductive UltraChain : Type
  | nil : UltraChain
  | cons (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (prev : UltraChain) : UltraChain

/-- Bundled real Banach space in universe `u`. -/
structure IterBanach where
  carrier : Type u
  [instNorm : NormedAddCommGroup carrier]
  [instSpace : NormedSpace ℝ carrier]
  [instComplete : CompleteSpace carrier]

attribute [instance] IterBanach.instNorm IterBanach.instSpace IterBanach.instComplete

/-- Iterated Banach ultrapower `E^{𝒰₁ ⋯ 𝒰_N}` along an `UltraChain`. -/
noncomputable def iterBanach (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    UltraChain → IterBanach.{u}
  | .nil => ⟨E⟩
  | .cons 𝒰 _ prev => ⟨BanachUltrapower (iterBanach E prev).carrier 𝒰⟩

/-- Diagonal image of a base point `x₀ : E` along an `UltraChain`. -/
noncomputable def iterPoint {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x₀ : E) : (c : UltraChain) → (iterBanach E c).carrier
  | .nil => x₀
  | .cons 𝒰 _ prev => BanachUltrapower.diagEmbed _ 𝒰 (iterPoint x₀ prev)

theorem iterPoint_norm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x₀ : E} (hx₀ : ‖x₀‖ = 1) : ∀ c : UltraChain, ‖iterPoint x₀ c‖ = 1
  | .nil => hx₀
  | .cons 𝒰 _ prev => by
      change ‖BanachUltrapower.diagEmbed _ 𝒰 (iterPoint x₀ prev)‖ = 1
      rw [LinearIsometry.norm_map]
      exact iterPoint_norm hx₀ prev

theorem iterBanach_isLipschitzTransitive {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Λ : ℝ} (hΛ : 0 ≤ Λ) (hLT : IsLipschitzTransitive E Λ) :
    ∀ c : UltraChain, IsLipschitzTransitive (iterBanach E c).carrier Λ
  | .nil => hLT
  | .cons 𝒰 _ prev =>
      BanachUltrapower.isLipschitzTransitive_ultrapower (𝒰 := 𝒰) hΛ
        (iterBanach_isLipschitzTransitive hΛ hLT prev)

theorem iterBanach_not_hilbert {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hNonEuc : ¬ IsIsometricToHilbert ℝ E) :
    ∀ c : UltraChain, ¬ IsIsometricToHilbert ℝ (iterBanach E c).carrier
  | .nil => hNonEuc
  | .cons _ _ prev => fun hH =>
      iterBanach_not_hilbert hNonEuc prev (BanachUltrapower.isIsometricToHilbert_of_ultrapower hH)

theorem iterBanach_not_finite {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hInf : ¬ Module.Finite ℝ E) :
    ∀ c : UltraChain, ¬ Module.Finite ℝ (iterBanach E c).carrier
  | .nil => hInf
  | .cons 𝒰 _ prev => fun hFin => by
      have : Module.Finite ℝ (BanachUltrapower (iterBanach E prev).carrier 𝒰) := hFin
      exact iterBanach_not_finite hInf prev
        (Module.Finite.of_injective (BanachUltrapower.diagEmbed _ 𝒰).toLinearMap
          (BanachUltrapower.diagEmbed _ 𝒰).injective)

theorem iterBanach_uniformlySmooth {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hUS : IsUniformlySmooth E) :
    ∀ c : UltraChain, IsUniformlySmooth (iterBanach E c).carrier
  | .nil => hUS
  | .cons 𝒰 _ prev =>
      BanachUltrapower.isUniformlySmooth_ultrapower (𝒰 := 𝒰)
        (iterBanach_uniformlySmooth hUS prev)

end IteratedUltrapower

section TangentUltrapowerIso

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Canonical real Hilbert linear isometry equivalence `BanachUltrapower O.HV 𝒰 ≃ₗᵢ[ℝ] O'.HV`
identifying the ultrapower of the osculating tangent Hilbert space `(V_{x₀}(E), β_{x₀})` with
the osculating tangent Hilbert space `(V_{diagEmbed x₀}(E^𝒰), β_{diagEmbed x₀})`, intertwining
`O.skewPart` with `BanachUltrapower.ultraCLM` on isotropy operators. -/
theorem exists_tangentUltrapowerIso
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive E Λ) (hLTAnalytic : LTNormAnalytic.{u})
    {x₀ : E} (hx₀ : ‖x₀‖ = 1) (hd1 : d1F E x₀ x₀ = 1) (O : OscData x₀)
    (𝒰 : Ultrafilter ℕ)
    (hd1' : d1F (BanachUltrapower E 𝒰) (BanachUltrapower.diagEmbed _ 𝒰 x₀)
      (BanachUltrapower.diagEmbed _ 𝒰 x₀) = 1)
    (O' : OscData (BanachUltrapower.diagEmbed _ 𝒰 x₀)) :
    ∃ e : BanachUltrapower O.HV 𝒰 ≃ₗᵢ[ℝ] O'.HV,
      ∀ (K : ℕ → E →L[ℝ] E) (hK : ∃ C, 0 ≤ C ∧ ∀ n, ‖K n‖ ≤ C)
        (_ : ∀ n, IsExpSkewHermitian (K n)) (_ : ∀ n, K n x₀ = 0)
        (hB : ∃ C, 0 ≤ C ∧ ∀ n, ‖O.skewPart hd1 (K n)‖ ≤ C),
        conjRealIso e (BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => O.skewPart hd1 (K n)) hB) =
          O'.skewPart hd1' (BanachUltrapower.ultraCLM (𝒰 := 𝒰) K hK) := by
  have hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0} := contDiffOn_halfSq hΛ hLT hLTAnalytic
  have hLTU : IsLipschitzTransitive (BanachUltrapower E 𝒰) Λ :=
    BanachUltrapower.isLipschitzTransitive_ultrapower (by linarith) hLT
  have hFU : ContDiffOn ℝ ⊤ (halfSq (BanachUltrapower E 𝒰)) {y | y ≠ 0} :=
    contDiffOn_halfSq hΛ hLTU hLTAnalytic
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  let x' : BanachUltrapower E 𝒰 := BanachUltrapower.diagEmbed _ 𝒰 x₀
  have hx'1 : ‖x'‖ = 1 := ((BanachUltrapower.diagEmbed E 𝒰).norm_map x₀).trans hx₀
  have hx'0 : x' ≠ 0 := by intro h; simp [h] at hx'1
  let xSeq : BoundedSeq E := ⟨fun _ => x₀, 1, zero_le_one, fun _ => hx₀.le⟩
  have hxSeq_mk : BanachUltrapower.mk xSeq = x' := rfl
  -- Map `BoundedSeq O.HV → BoundedSeq E` via `O.eV.symm`.
  let toE : BoundedSeq O.HV → BoundedSeq E := fun a =>
    ⟨fun n => (O.eV.symm (a.seq n)).1, by
      obtain ⟨Ca, hCa, ha⟩ := a.bdd
      refine ⟨‖O.eV.symm.toContinuousLinearMap‖ * Ca,
        mul_nonneg (norm_nonneg O.eV.symm.toContinuousLinearMap) hCa, fun n => ?_⟩
      change ‖O.eV.symm (a.seq n)‖ ≤ _
      exact (O.eV.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (ha n) (norm_nonneg O.eV.symm.toContinuousLinearMap))⟩
  have htoE_ker : ∀ a : BoundedSeq O.HV,
      d1F (BanachUltrapower E 𝒰) x' (BanachUltrapower.mk (toE a)) = 0 := fun a => by
    have hlim := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 xSeq (fun _ => hx₀) (toE a)).1
    have hfn : (fun n => d1F E (xSeq.seq n) ((toE a).seq n)) = fun _ => (0 : ℝ) :=
      funext fun n => (O.eV.symm (a.seq n)).2
    rw [hfn, hxSeq_mk] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have htoE_norm : ∀ a : BoundedSeq O.HV,
      ‖O'.eV ⟨BanachUltrapower.mk (toE a), htoE_ker a⟩‖ = ‖(BanachUltrapower.mk a : BanachUltrapower O.HV 𝒰)‖ := fun a => by
    have hlim := tendsto_d2F_ultrapower hΛ hLT hLTAnalytic 𝒰 xSeq (fun _ => hx₀) (toE a) (toE a)
    rw [hxSeq_mk] at hlim
    have hfn : (fun n => d2F E (xSeq.seq n) ((toE a).seq n) ((toE a).seq n)) = fun n => ‖a.seq n‖ ^ 2 :=
      funext fun n => by
        have h1 := O.inner_eV (O.eV.symm (a.seq n)) (O.eV.symm (a.seq n))
        rw [O.eV.apply_symm_apply, real_inner_self_eq_norm_sq] at h1
        exact h1.symm
    rw [hfn] at hlim
    have hsq1 : ‖O'.eV ⟨BanachUltrapower.mk (toE a), htoE_ker a⟩‖ ^ 2 =
        d2F (BanachUltrapower E 𝒰) x' (BanachUltrapower.mk (toE a)) (BanachUltrapower.mk (toE a)) := by
      rw [← real_inner_self_eq_norm_sq, O'.inner_eV]
    have hlim2 := (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) a).pow 2
    have hsq_eq : ‖O'.eV ⟨BanachUltrapower.mk (toE a), htoE_ker a⟩‖ ^ 2 =
        ‖(BanachUltrapower.mk a : BanachUltrapower O.HV 𝒰)‖ ^ 2 := by
      rw [hsq1]; exact tendsto_nhds_unique hlim hlim2
    nlinarith [norm_nonneg (O'.eV ⟨BanachUltrapower.mk (toE a), htoE_ker a⟩),
      norm_nonneg (BanachUltrapower.mk a : BanachUltrapower O.HV 𝒰)]
  -- Lift to `φ : BanachUltrapower O.HV 𝒰 → O'.HV` via `Classical.choose` on `BanachUltrapower.ind`.
  have hrep : ∀ u : BanachUltrapower O.HV 𝒰, ∃ a : BoundedSeq O.HV, BanachUltrapower.mk a = u := fun u => by
    induction u using BanachUltrapower.ind with | _ a => exact ⟨a, rfl⟩
  let φ0 : BoundedSeq O.HV → O'.HV := fun a => O'.eV ⟨BanachUltrapower.mk (toE a), htoE_ker a⟩
  have hφ0_congr : ∀ a b : BoundedSeq O.HV,
      (BanachUltrapower.mk a : BanachUltrapower O.HV 𝒰) = BanachUltrapower.mk b → φ0 a = φ0 b := by
    intro a b hab
    apply sub_eq_zero.1; apply norm_eq_zero.1
    have hsub : φ0 a - φ0 b = φ0 (a - b) := by
      dsimp [φ0]; rw [← map_sub]; congr 1; apply Subtype.ext
      change BanachUltrapower.mk (toE a) - BanachUltrapower.mk (toE b) = BanachUltrapower.mk (toE (a - b))
      rw [← BanachUltrapower.mk_sub]; congr 1; ext n
      change (O.eV.symm (a.seq n)).1 - (O.eV.symm (b.seq n)).1 = (O.eV.symm (a.seq n - b.seq n)).1
      rw [map_sub]; rfl
    rw [hsub, htoE_norm (a - b), BanachUltrapower.mk_sub, hab, sub_self, norm_zero]
  let φ : BanachUltrapower O.HV 𝒰 → O'.HV := fun u => φ0 (Classical.choose (hrep u))
  have hφ_mk : ∀ a : BoundedSeq O.HV, φ (BanachUltrapower.mk a) = φ0 a := fun a =>
    hφ0_congr _ a (Classical.choose_spec (hrep (BanachUltrapower.mk a)))
  have hφ_add : ∀ u v, φ (u + v) = φ u + φ v := fun u v => by
    induction u using BanachUltrapower.ind with | _ a =>
    induction v using BanachUltrapower.ind with | _ b =>
    rw [← BanachUltrapower.mk_add, hφ_mk, hφ_mk, hφ_mk]
    dsimp [φ0]; rw [← map_add]; congr 1; apply Subtype.ext
    change BanachUltrapower.mk (toE (a + b)) = BanachUltrapower.mk (toE a) + BanachUltrapower.mk (toE b)
    rw [← BanachUltrapower.mk_add]; congr 1; ext n
    change (O.eV.symm (a.seq n + b.seq n)).1 = (O.eV.symm (a.seq n)).1 + (O.eV.symm (b.seq n)).1
    rw [map_add]; rfl
  have hφ_smul : ∀ (r : ℝ) u, φ (r • u) = r • φ u := fun r u => by
    induction u using BanachUltrapower.ind with | _ a =>
    rw [← BanachUltrapower.mk_smul, hφ_mk, hφ_mk]
    dsimp [φ0]; rw [← map_smul]; congr 1; apply Subtype.ext
    change BanachUltrapower.mk (toE (r • a)) = r • BanachUltrapower.mk (toE a)
    rw [← BanachUltrapower.mk_smul]; congr 1; ext n
    change (O.eV.symm (r • a.seq n)).1 = r • (O.eV.symm (a.seq n)).1
    rw [map_smul]; rfl
  have hφ_norm : ∀ u, ‖φ u‖ = ‖u‖ := fun u => by
    induction u using BanachUltrapower.ind with | _ a =>
    rw [hφ_mk]; exact htoE_norm a
  have hφ_surj : Function.Surjective φ := by
    intro w
    obtain ⟨y, hy_eq⟩ : ∃ y : BoundedSeq E, (BanachUltrapower.mk y : BanachUltrapower E 𝒰) = (O'.eV.symm w).1 := by
      generalize (O'.eV.symm w).1 = z
      induction z using BanachUltrapower.ind with | _ y => exact ⟨y, rfl⟩
    have hz_ker : d1F (BanachUltrapower E 𝒰) x' (BanachUltrapower.mk y) = 0 := by
      rw [hy_eq]; exact (O'.eV.symm w).2
    let a : BoundedSeq O.HV := ⟨fun n => O.projV hd1 (y.seq n), by
      obtain ⟨Cy, hCy, hy⟩ := y.bdd
      exact ⟨‖O.projV hd1‖ * Cy, mul_nonneg (norm_nonneg _) hCy, fun n =>
        ((O.projV hd1).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hy n) (norm_nonneg _))⟩⟩
    refine ⟨BanachUltrapower.mk a, ?_⟩
    rw [hφ_mk]; dsimp [φ0]
    have hmk_eq : (BanachUltrapower.mk (toE a) : BanachUltrapower E 𝒰) = BanachUltrapower.mk y := by
      rw [BanachUltrapower.mk_eq_iff]
      have hlim1 := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 xSeq (fun _ => hx₀) y).1
      rw [hxSeq_mk, hz_ker] at hlim1
      have hlim_abs := hlim1.abs
      rw [abs_zero] at hlim_abs
      refine hlim_abs.congr fun n => ?_
      change |d1F E x₀ (y.seq n)| = ‖(O.eV.symm (O.projV hd1 (y.seq n))).1 - y.seq n‖
      rw [O.coe_symm_projV hd1, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hx₀, mul_one]
    have hsub_eq : (⟨BanachUltrapower.mk (toE a), htoE_ker a⟩ :
        LinearMap.ker (d1F (BanachUltrapower E 𝒰) x' : BanachUltrapower E 𝒰 →ₗ[ℝ] ℝ)) =
        O'.eV.symm w := Subtype.ext (hmk_eq.trans hy_eq)
    rw [hsub_eq, O'.eV.apply_symm_apply]
  let eLin : BanachUltrapower O.HV 𝒰 ≃ₗ[ℝ] O'.HV :=
    LinearEquiv.ofBijective
      { toFun := φ, map_add' := hφ_add, map_smul' := hφ_smul }
      ⟨fun u v huv => by
        change φ u = φ v at huv
        apply sub_eq_zero.1; apply norm_eq_zero.1
        rw [← hφ_norm (u - v), sub_eq_add_neg, hφ_add, show φ (-v) = -φ v by
          rw [← neg_one_smul ℝ v, hφ_smul, neg_one_smul], ← sub_eq_add_neg, huv, sub_self, norm_zero],
       hφ_surj⟩
  let e : BanachUltrapower O.HV 𝒰 ≃ₗᵢ[ℝ] O'.HV :=
    { eLin with norm_map' := hφ_norm }
  refine ⟨e, fun K hK hK_skew hK_x₀ hB => ?_⟩
  apply ContinuousLinearMap.ext; intro w
  obtain ⟨u, rfl⟩ := e.surjective w
  induction u using BanachUltrapower.ind with | _ a =>
  change e (BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => O.skewPart hd1 (K n)) hB
      (e.symm (e (BanachUltrapower.mk a)))) =
    O'.skewPart hd1' (BanachUltrapower.ultraCLM (𝒰 := 𝒰) K hK) (e (BanachUltrapower.mk a))
  rw [e.symm_apply_apply, BanachUltrapower.ultraCLM_mk]
  have he_mk : e (BanachUltrapower.mk a) = O'.eV ⟨BanachUltrapower.mk (toE a), htoE_ker a⟩ := hφ_mk a
  have hKU_x' : BanachUltrapower.ultraCLM (𝒰 := 𝒰) K hK x' = 0 := by
    rw [← hxSeq_mk, BanachUltrapower.ultraCLM_mk, ← BanachUltrapower.mk_zero]
    congr 1; ext n; exact hK_x₀ n
  have hKU_skew : IsExpSkewHermitian (BanachUltrapower.ultraCLM (𝒰 := 𝒰) K hK) :=
    BanachUltrapower.isExpSkewHermitian_ultraCLM K hK hK_skew
  -- Both sides simplify to `O'.eV ⟨mk (fun n => K n (O.eV.symm (a.seq n)).1), ...⟩`!
  have hEq_n : ∀ n, (O.eV.symm (O.skewPart hd1 (K n) (a.seq n))).1 = K n (O.eV.symm (a.seq n)).1 := fun n => by
    have hsk : O.skewPart hd1 (K n) = O.blockA hd1 (K n) := by
      dsimp [OscData.skewPart]; rw [hK_x₀ n, map_zero, oscData_C_zero O, smul_zero, add_zero]
    rw [hsk]
    have hdec := O.apply_skew_decomp hLT hF hx₀0 hd1 (hK_skew n) (a.seq n)
    rw [hK_x₀ n, map_zero, inner_zero_left, neg_zero, zero_smul, zero_add] at hdec
    exact hdec.symm
  have hEq_U : (O'.eV.symm (O'.skewPart hd1' (BanachUltrapower.ultraCLM (𝒰 := 𝒰) K hK) (e (BanachUltrapower.mk a)))).1 =
      BanachUltrapower.ultraCLM (𝒰 := 𝒰) K hK (BanachUltrapower.mk (toE a)) := by
    have hsk : O'.skewPart hd1' (BanachUltrapower.ultraCLM (𝒰 := 𝒰) K hK) =
        O'.blockA hd1' (BanachUltrapower.ultraCLM (𝒰 := 𝒰) K hK) := by
      dsimp [OscData.skewPart]; rw [hKU_x', map_zero, oscData_C_zero O', smul_zero, add_zero]
    rw [hsk]
    have hdec := O'.apply_skew_decomp hLTU hFU hx'0 hd1' hKU_skew (e (BanachUltrapower.mk a))
    rw [hKU_x', map_zero, inner_zero_left, neg_zero, zero_smul, zero_add, he_mk, O'.eV.symm_apply_apply] at hdec
    rw [he_mk]; exact hdec.symm
  apply O'.eV.symm.injective; apply Subtype.ext
  rw [hEq_U, show e (BanachUltrapower.mk _) = O'.eV ⟨BanachUltrapower.mk (toE _), _⟩ from hφ_mk _,
    O'.eV.symm_apply_apply, BanachUltrapower.ultraCLM_mk]
  change BanachUltrapower.mk (toE _) = BanachUltrapower.mk _
  congr 1; apply BoundedSeq.ext; funext n; exact hEq_n n

end TangentUltrapowerIso

section UnifiedB34Extraction

/-- **Unified Theorem B3(4) Part 1 (also drives Theorem B4(B) Step 2):**
Assume the twelve auxiliary results below and `Λ₀ ≥ 1`. Given an infinite-dimensional
non-Euclidean real `Λ`-LT Banach space `E` (`1 ≤ Λ`), a unit vector `x₀ : E`,
and an ultrapower-stable WOT-closed Lie subalgebra family `g c ⊆ ZSet (iterBanach E c).carrier`
acting `Λ₀`-uniformly infinitesimally transitively on `S_E` at `c = .nil`, there exists a finite
iterated ultrapower `Y := (iterBanach E c).carrier` (still infinite-dimensional, non-Euclidean,
and `Λ`-LT) with `x := iterPoint x₀ c` (`‖x‖ = 1`) and an exact nonzero `su(2)`-triple
`(J₁, J₂, J₃)` inside `isotropySet (g c) x` satisfying `[J₁, J₂] = J₃` cyclically and `J₃ ≠ 0`. -/
theorem su2_in_isotropy_of_ultra_wot_family
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hInf : ¬ Module.Finite ℝ E)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive E Λ)
    (hNonEuc : ¬ IsIsometricToHilbert ℝ E)
    {x₀ : E} (hx₀ : ‖x₀‖ = 1)
    (g : ∀ c : UltraChain, Set ((iterBanach E c).carrier →L[ℝ] (iterBanach E c).carrier))
    (hg_lie : ∀ c, IsNormClosedLieSubalgebra (g c))
    (hg_wot : ∀ c, IsWOTClosed (g c))
    (hg_sub : ∀ c, g c ⊆ ZSet (iterBanach E c).carrier)
    (hg_ultra : ∀ (c : UltraChain) (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
      (K : ℕ → (iterBanach E c).carrier →L[ℝ] (iterBanach E c).carrier)
      (hK : ∃ C, 0 ≤ C ∧ ∀ n, ‖K n‖ ≤ C),
      (∀ n, K n ∈ g c) → BanachUltrapower.ultraCLM (𝒰 := 𝒰) K hK ∈ g (.cons 𝒰 h𝒰 c))
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀) (hg_uit : IsUniformInfTransitive (g .nil) Λ₀)
    (hL6 : BoundedBelowDimStatement.{u})
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hDixmier : DixmierAbelianUnitarization.{u})
    (hLorch : LorchReflexiveMeanErgodic.{u})
    (hPW_su2 : PeterWeylSU2CasimirDensity.{u})
    (hJohn : JohnEllipsoidContact)
    (hSinclair : SinclairSpectralRadius.{u})
    (hArv : ArvesonSpectralSubspaceAdditivity.{u}) :
    ∃ (c : UltraChain) (J₁ J₂ J₃ : (iterBanach E c).carrier →L[ℝ] (iterBanach E c).carrier),
      J₁ ∈ isotropySet (g c) (iterPoint x₀ c) ∧
      J₂ ∈ isotropySet (g c) (iterPoint x₀ c) ∧
      J₃ ∈ isotropySet (g c) (iterPoint x₀ c) ∧
      J₃ ≠ 0 ∧
      opBracket J₁ J₂ = J₃ ∧ opBracket J₂ J₃ = J₁ ∧ opBracket J₃ J₁ = J₂ := by
  have _ := hNonEuc
  have hUS_base : IsUniformlySmooth E := isUniformlySmooth_of_lt hLT
  -- Choose `OscData (iterPoint x₀ c)` for every `c : UltraChain`.
  have hLT_c : ∀ c, IsLipschitzTransitive (iterBanach E c).carrier Λ :=
    iterBanach_isLipschitzTransitive (by linarith) hLT
  have hUC_c : ∀ c, UniformConvexSpace (iterBanach E c).carrier := fun c =>
    uniformConvexSpace_of_lt hΛ (hLT_c c) hUC
  have hF_c : ∀ c, ContDiffOn ℝ ⊤ (halfSq (iterBanach E c).carrier) {y | y ≠ 0} := fun c =>
    contDiffOn_halfSq hΛ (hLT_c c) hLTAnalytic
  have hd1_c : ∀ c, d1F (iterBanach E c).carrier (iterPoint x₀ c) (iterPoint x₀ c) = 1 := fun c => by
    obtain ⟨J, hJ, -⟩ := lt_exists_J (hLT_c c)
    have hx1 : ‖iterPoint x₀ c‖ = 1 := iterPoint_norm hx₀ c
    have hx0 : iterPoint x₀ c ≠ 0 := by intro h; simp [h] at hx1
    rw [d1F_eq_norm_smul_J (hLT_c c) hJ hx0, hx1, inv_one, one_smul, one_smul]
    exact (hJ _ hx1).2
  let O : ∀ c : UltraChain, OscData (iterPoint x₀ c) := fun c =>
    letI := hUC_c c
    Classical.choice (exists_oscData hΛ (hLT_c c) (hF_c c) (iterPoint_norm hx₀ c))
  -- Extension `extV c : (O c).HV →L[ℝ] (O c).HV ↦ (iterBanach E c).carrier →L[ℝ] (iterBanach E c).carrier`.
  let extV (c : UltraChain) (T : (O c).HV →L[ℝ] (O c).HV) :
      (iterBanach E c).carrier →L[ℝ] (iterBanach E c).carrier :=
    (LinearMap.ker (d1F (iterBanach E c).carrier (iterPoint x₀ c) : _ →ₗ[ℝ] ℝ)).subtypeL.comp
      ((O c).eV.symm.toContinuousLinearMap.comp (T.comp ((O c).projV (hd1_c c))))
  have hextV_x : ∀ c T, extV c T (iterPoint x₀ c) = 0 := fun c T => by
    change ((O c).eV.symm (T ((O c).projV (hd1_c c) (iterPoint x₀ c)))).1 = 0
    have h0 : (O c).projV (hd1_c c) (iterPoint x₀ c) = 0 := by
      apply (O c).eV.symm.injective; apply Subtype.ext
      rw [(O c).coe_symm_projV (hd1_c c), hd1_c c, one_smul, sub_self, map_zero]; rfl
    rw [h0, map_zero, map_zero]; rfl
  have hextV_skew : ∀ c T, (O c).skewPart (hd1_c c) (extV c T) = T := fun c T => by
    have h0 : (O c).skewPart (hd1_c c) (extV c T) = (O c).blockA (hd1_c c) (extV c T) := by
      dsimp [OscData.skewPart]; rw [hextV_x, map_zero, oscData_C_zero (O c), smul_zero, add_zero]
    rw [h0]; apply ContinuousLinearMap.ext; intro a
    change (O c).projV (hd1_c c) ((O c).eV.symm (T ((O c).projV (hd1_c c) ((O c).eV.symm a).1))).1 = T a
    rw [(O c).projV_symm (hd1_c c), (O c).projV_symm (hd1_c c)]
  have hskew_extV : ∀ c (K : (iterBanach E c).carrier →L[ℝ] (iterBanach E c).carrier),
      IsExpSkewHermitian K → K (iterPoint x₀ c) = 0 → extV c ((O c).skewPart (hd1_c c) K) = K := fun c K hKs hKx => by
    have hsk : (O c).skewPart (hd1_c c) K = (O c).blockA (hd1_c c) K := by
      dsimp [OscData.skewPart]; rw [hKx, map_zero, oscData_C_zero (O c), smul_zero, add_zero]
    rw [hsk]; apply ContinuousLinearMap.ext; intro w
    have hx1 := iterPoint_norm hx₀ c
    have hx0 : iterPoint x₀ c ≠ 0 := by intro h; simp [h] at hx1
    have hdec := (O c).apply_skew_decomp (hLT_c c) (hF_c c) hx0 (hd1_c c) hKs ((O c).projV (hd1_c c) w)
    rw [hKx, map_zero, inner_zero_left, neg_zero, zero_smul, zero_add, (O c).coe_symm_projV (hd1_c c),
      map_sub, map_smul, hKx, smul_zero, sub_zero] at hdec
    exact hdec.symm
  have hextV_bracket : ∀ c S T, opBracket (extV c S) (extV c T) = extV c (opBracket S T) := fun c S T => by
    apply ContinuousLinearMap.ext; intro w
    change extV c S (extV c T w) - extV c T (extV c S w) = _
    have hmul : ∀ A B : (O c).HV →L[ℝ] (O c).HV, extV c A (extV c B w) = extV c (A * B) w := fun A B => by
      change ((O c).eV.symm (A ((O c).projV (hd1_c c) ((O c).eV.symm (B ((O c).projV (hd1_c c) w))).1))).1 = _
      rw [(O c).projV_symm (hd1_c c)]; rfl
    rw [hmul S T, hmul T S]
    change ((O c).eV.symm (S (T ((O c).projV (hd1_c c) w)))).1 -
      ((O c).eV.symm (T (S ((O c).projV (hd1_c c) w)))).1 =
      ((O c).eV.symm ((S * T - T * S) ((O c).projV (hd1_c c) w))).1
    rw [← Submodule.coe_sub, ← map_sub]; rfl
  -- Define `k c : Submodule ℝ ((O c).HV →L[ℝ] (O c).HV)` := `{T | extV c T ∈ isotropySet (g c) (iterPoint x₀ c)}`.
  let k : ∀ c : UltraChain, Submodule ℝ ((O c).HV →L[ℝ] (O c).HV) := fun c =>
    { carrier := {T | extV c T ∈ isotropySet (g c) (iterPoint x₀ c)}
      zero_mem' := by
        have h0 : extV c 0 = 0 := by ext w; simp [extV]
        change extV c 0 ∈ isotropySet (g c) (iterPoint x₀ c)
        rw [h0]; exact ⟨(hg_lie c).2.1, by simp⟩
      add_mem' := fun {S T} hS hT => by
        have hadd : extV c (S + T) = extV c S + extV c T := by
          ext w; change ((O c).eV.symm (S _ + T _)).1 = _; rw [map_add]; rfl
        change extV c (S + T) ∈ isotropySet (g c) (iterPoint x₀ c)
        rw [hadd]; exact ⟨(hg_lie c).2.2.1 _ hS.1 _ hT.1, by simp [hS.2, hT.2]⟩
      smul_mem' := fun r {T} hT => by
        have hsm : extV c (r • T) = r • extV c T := by
          ext w; change ((O c).eV.symm (r • T _)).1 = _; rw [map_smul]; rfl
        change extV c (r • T) ∈ isotropySet (g c) (iterPoint x₀ c)
        rw [hsm]; exact ⟨(hg_lie c).2.2.2.1 r _ hT.1, by simp [hT.2]⟩ }
  have hk_skew : ∀ c, ∀ B ∈ k c, B† = -B := fun c B hB => by
    have hx1 := iterPoint_norm hx₀ c
    have hx0 : iterPoint x₀ c ≠ 0 := by intro h; simp [h] at hx1
    have h1 := (O c).skewPart_isSkewAdjoint (hLT_c c) (hF_c c) hx0 (hd1_c c) (hg_sub c hB.1)
    rwa [hextV_skew] at h1
  have hk_lie : ∀ c, ∀ B ∈ k c, ∀ C ∈ k c, opBracket B C ∈ k c := fun c B hB C hC => by
    change extV c (opBracket B C) ∈ isotropySet (g c) (iterPoint x₀ c)
    rw [← hextV_bracket]
    exact ⟨(hg_lie c).2.2.2.2 _ hB.1 _ hC.1, by change extV c B (extV c C _) - extV c C (extV c B _) = 0; simp [hB.2, hC.2]⟩
  have hk_wot : ∀ c (U : Ultrafilter ℕ) (B : ℕ → (O c).HV →L[ℝ] (O c).HV) (T : (O c).HV →L[ℝ] (O c).HV),
      (∀ n, B n ∈ k c) →
      (∀ u v : (O c).HV, Tendsto (fun n => ⟪B n u, v⟫_ℝ) (U : Filter ℕ) (𝓝 ⟪T u, v⟫_ℝ)) →
      T ∈ k c := by
    intro c U B T hBk hlim
    have hWOT : IsWOTClosed (isotropySet (g c) (iterPoint x₀ c)) :=
      isWOTClosed_isotropySet (hg_wot c) (iterPoint x₀ c)
    have hlim_E : Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (extV c (B n))) (U : Filter ℕ)
        (𝓝 (ContinuousLinearMapWOT.ofCLM (extV c T))) := by
      rw [tendsto_ofCLM_iff]
      intro z φ
      let ψ : StrongDual ℝ (O c).HV :=
        φ.comp ((LinearMap.ker (d1F (iterBanach E c).carrier (iterPoint x₀ c) : _ →ₗ[ℝ] ℝ)).subtypeL.comp
          (O c).eV.symm.toContinuousLinearMap)
      let v_φ : (O c).HV := (InnerProductSpace.toDual ℝ (O c).HV).symm ψ
      have hψ : ∀ a : (O c).HV, ψ a = ⟪a, v_φ⟫_ℝ := fun a => by
        rw [real_inner_comm]; exact (InnerProductSpace.toDual_symm_apply (y := ψ) (x := a)).symm
      have hfn : (fun n => φ ((extV c (B n)) z)) = fun n => ⟪B n ((O c).projV (hd1_c c) z), v_φ⟫_ℝ :=
        funext fun n => hψ (B n ((O c).projV (hd1_c c) z))
      have htarget : φ ((extV c T) z) = ⟪T ((O c).projV (hd1_c c) z), v_φ⟫_ℝ :=
        hψ (T ((O c).projV (hd1_c c) z))
      rw [hfn, htarget]
      exact hlim ((O c).projV (hd1_c c) z) v_φ
    have hmem := hWOT.mem_of_tendsto hlim_E (Eventually.of_forall fun n => ⟨extV c (B n), hBk n, rfl⟩)
    obtain ⟨S, hS, hSeq⟩ := hmem
    have hEq : S = extV c T := congrArg ContinuousLinearMapWOT.toCLM hSeq
    change extV c T ∈ isotropySet (g c) (iterPoint x₀ c)
    rwa [← hEq]
  have hExt : ∀ (c : UltraChain) (𝒰 : Ultrafilter ℕ), (𝒰 : Filter ℕ) ≤ atTop →
      ∃ (c' : UltraChain) (e : BanachUltrapower (O c).HV 𝒰 ≃ₗᵢ[ℝ] (O c').HV),
        ∀ (B : ℕ → (O c).HV →L[ℝ] (O c).HV) (hB : ∃ C, 0 ≤ C ∧ ∀ n, ‖B n‖ ≤ C),
          (∀ n, B n ∈ k c) → conjRealIso e (BanachUltrapower.ultraCLM (𝒰 := 𝒰) B hB) ∈ k c' := by
    intro c 𝒰 h𝒰
    let c' : UltraChain := .cons 𝒰 h𝒰 c
    obtain ⟨e, he_conj⟩ := exists_tangentUltrapowerIso hΛ (hLT_c c) hLTAnalytic
      (iterPoint_norm hx₀ c) (hd1_c c) (O c) 𝒰 (hd1_c c') (O c')
    refine ⟨c', e, fun B hB hBk => ?_⟩
    obtain ⟨C, hC, hBbd⟩ := hB
    have hK_bd : ∃ C', 0 ≤ C' ∧ ∀ n, ‖extV c (B n)‖ ≤ C' := by
      set M1 : ℝ := ‖(O c).eV.symm.toContinuousLinearMap‖
      set M2 : ℝ := ‖(O c).projV (hd1_c c)‖
      refine ⟨M1 * C * M2, by positivity, fun n =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_⟩
      change ‖((O c).eV.symm (B n ((O c).projV (hd1_c c) w))).1‖ ≤ _
      calc ‖((O c).eV.symm (B n ((O c).projV (hd1_c c) w))).1‖
          ≤ M1 * ‖B n ((O c).projV (hd1_c c) w)‖ := (O c).eV.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ M1 * (‖B n‖ * ‖(O c).projV (hd1_c c) w‖) :=
            mul_le_mul_of_nonneg_left ((B n).le_opNorm _) (norm_nonneg (O c).eV.symm.toContinuousLinearMap)
        _ ≤ M1 * (C * (M2 * ‖w‖)) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hBbd n) (((O c).projV (hd1_c c)).le_opNorm w) (norm_nonneg _) hC)
            (norm_nonneg (O c).eV.symm.toContinuousLinearMap)
        _ = M1 * C * M2 * ‖w‖ := by ring
    have hB_skew_bd : ∃ C', 0 ≤ C' ∧ ∀ n, ‖(O c).skewPart (hd1_c c) (extV c (B n))‖ ≤ C' :=
      ⟨C, hC, fun n => by rw [hextV_skew]; exact hBbd n⟩
    have hEq := he_conj (fun n => extV c (B n)) hK_bd (fun n => hg_sub c (hBk n).1) (fun n => (hBk n).2)
      hB_skew_bd
    have hKU_mem : BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => extV c (B n)) hK_bd ∈
        isotropySet (g c') (iterPoint x₀ c') := by
      refine ⟨hg_ultra c 𝒰 h𝒰 (fun n => extV c (B n)) hK_bd (fun n => (hBk n).1), ?_⟩
      change BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => extV c (B n)) hK_bd
        (BanachUltrapower.diagEmbed _ 𝒰 (iterPoint x₀ c)) = 0
      rw [BanachUltrapower.diagEmbed_apply, BanachUltrapower.ultraCLM_mk, ← BanachUltrapower.mk_zero]
      congr 1; ext n; exact (hBk n).2
    have hultra_eq : BanachUltrapower.ultraCLM (𝒰 := 𝒰) B ⟨C, hC, hBbd⟩ =
        BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => (O c).skewPart (hd1_c c) (extV c (B n))) hB_skew_bd := by
      apply ContinuousLinearMap.ext; intro u
      induction u using BanachUltrapower.ind with | _ a =>
      rw [BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk]
      congr 1; ext n
      exact congrArg (fun f : (O c).HV →L[ℝ] (O c).HV => f (a.seq n)) (hextV_skew c (B n)).symm
    have hconj_eq : conjRealIso e (BanachUltrapower.ultraCLM (𝒰 := 𝒰) B ⟨C, hC, hBbd⟩) =
        (O c').skewPart (hd1_c c') (BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => extV c (B n)) hK_bd) := by
      rw [hultra_eq]; exact hEq
    change extV c' (conjRealIso e (BanachUltrapower.ultraCLM (𝒰 := 𝒰) B ⟨C, hC, hBbd⟩)) ∈
      isotropySet (g c') (iterPoint x₀ c')
    rw [hconj_eq, hskew_extV c' _ (hg_sub c' hKU_mem.1) hKU_mem.2]
    exact hKU_mem
  -- By Theorem B1(3) (`isotropy_nonabelian`), `k .nil` is non-abelian!
  obtain ⟨K₁, hK₁, K₂, hK₂, hK12⟩ := isotropy_nonabelian hInf hUS_base hΛ₀ (hg_lie .nil)
    (fun S hS => hg_sub .nil hS) hg_uit hx₀ hL6 hUC hLTAnalytic hLumer hBCH hSpecProj
    hDixmier hLorch hPW_su2 hJohn
  set A₀ : (O .nil).HV →L[ℝ] (O .nil).HV := (O .nil).skewPart (hd1_c .nil) K₁
  set B₀ : (O .nil).HV →L[ℝ] (O .nil).HV := (O .nil).skewPart (hd1_c .nil) K₂
  have hA₀_k : A₀ ∈ k .nil := by
    change extV .nil A₀ ∈ isotropySet (g .nil) (iterPoint x₀ .nil)
    rw [hskew_extV .nil K₁ (hg_sub .nil hK₁.1) hK₁.2]; exact hK₁
  have hB₀_k : B₀ ∈ k .nil := by
    change extV .nil B₀ ∈ isotropySet (g .nil) (iterPoint x₀ .nil)
    rw [hskew_extV .nil K₂ (hg_sub .nil hK₂.1) hK₂.2]; exact hK₂
  have hAB_ne : opBracket A₀ B₀ ≠ 0 := by
    intro h0; apply hK12
    have h1 := congrArg (extV .nil) h0
    rw [← hextV_bracket, hskew_extV .nil K₁ (hg_sub .nil hK₁.1) hK₁.2,
      hskew_extV .nil K₂ (hg_sub .nil hK₂.1) hK₂.2] at h1
    have h0E : extV .nil (0 : (O .nil).HV →L[ℝ] (O .nil).HV) = 0 := by ext w; simp [extV]
    rw [h0E] at h1
    exact h1
  have hAB_pos : 0 < ‖opBracket A₀ B₀‖ := norm_pos_iff.2 hAB_ne
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (2 * ‖A₀‖ * ‖B₀‖ / ‖opBracket A₀ B₀‖)
  set m' : ℕ := max 1 m
  have hm'_pos : 0 < ((m' : ℝ) + 1) := by positivity
  have hgt_m' : (2 / ((m' : ℝ) + 1)) * ‖A₀‖ * ‖B₀‖ < ‖opBracket A₀ B₀‖ := by
    have hm_le : (m : ℝ) ≤ (m' : ℝ) := Nat.cast_le.2 (le_max_right 1 m)
    have h1 : 2 * ‖A₀‖ * ‖B₀‖ / ‖opBracket A₀ B₀‖ < (m' : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hAB_pos] at h1
    have h2 : (2 / ((m' : ℝ) + 1)) * ‖A₀‖ * ‖B₀‖ = (2 * ‖A₀‖ * ‖B₀‖) / ((m' : ℝ) + 1) := by ring
    rw [h2, div_lt_iff₀ hm'_pos]; linarith
  obtain ⟨cN, j₁, j₂, j₃, hj₁, hj₂, hj₃, hj₃_ne, hb1, hb2, hb3, _⟩ :=
    universal_su2_extraction hSinclair hArv hSpecProj (fun c => (O c).HV) k
      hk_wot hk_skew hk_lie hExt m' (le_max_left 1 m) .nil ⟨A₀, hA₀_k, B₀, hB₀_k, hgt_m'⟩
  refine ⟨cN, extV cN j₁, extV cN j₂, extV cN j₃, hj₁, hj₂, hj₃, ?_,
    by rw [hextV_bracket, hb1], by rw [hextV_bracket, hb2], by rw [hextV_bracket, hb3]⟩
  intro h0; apply hj₃_ne
  have h := congrArg ((O cN).skewPart (hd1_c cN)) h0
  rw [hextV_skew] at h; simpa [OscData.skewPart, OscData.blockA, oscData_C_zero (O cN)] using h

end UnifiedB34Extraction

section PureSpinHalf

set_option maxHeartbeats 800000 in
/-- In a linearly independent triple with cyclic `su(2)` brackets, an injective
bracket-preserving matrix `M` has third column of squared Euclidean norm one. -/
theorem su2_automorphism_is_orthogonal
    {A : Type*} [Ring A] [Algebra ℝ A]
    {e₁ e₂ e₃ : A} (hlin : LinearIndependent ℝ ![e₁, e₂, e₃])
    (h12 : e₁ * e₂ - e₂ * e₁ = e₃) (h23 : e₂ * e₃ - e₃ * e₂ = e₁) (h31 : e₃ * e₁ - e₁ * e₃ = e₂)
    (M : Fin 3 → Fin 3 → ℝ)
    (hM_inj : ∀ v : Fin 3 → ℝ, (∀ i, ∑ j, M i j * v j = 0) → v = 0)
    (hbr : ∀ (u v : Fin 3 → ℝ),
      (∑ i, (∑ j, M i j * u j) • (![e₁, e₂, e₃] i)) *
        (∑ i, (∑ j, M i j * v j) • (![e₁, e₂, e₃] i)) -
      (∑ i, (∑ j, M i j * v j) • (![e₁, e₂, e₃] i)) *
        (∑ i, (∑ j, M i j * u j) • (![e₁, e₂, e₃] i)) =
      ∑ i, (∑ j, M i j * ((![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]) j)) •
        (![e₁, e₂, e₃] i)) :
    (M 0 2) ^ 2 + (M 1 2) ^ 2 + (M 2 2) ^ 2 = 1 := by
  -- Extract column vectors `c₀, c₁, c₂ : Fin 3 → ℝ` with `c_j i = M i j`.
  let col : Fin 3 → Fin 3 → ℝ := fun j i => M i j
  have he2 : (![e₁, e₂, e₃] : Fin 3 → A) 2 = e₃ := rfl
  -- Expand bracket of two linear combinations of `e₁, e₂, e₃` into cross product!
  have hcross : ∀ a b : Fin 3 → ℝ,
      (∑ i, a i • (![e₁, e₂, e₃] i)) * (∑ i, b i • (![e₁, e₂, e₃] i)) -
      (∑ i, b i • (![e₁, e₂, e₃] i)) * (∑ i, a i • (![e₁, e₂, e₃] i)) =
      (a 1 * b 2 - a 2 * b 1) • e₁ + (a 2 * b 0 - a 0 * b 2) • e₂ + (a 0 * b 1 - a 1 * b 0) • e₃ := by
    intro a b
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, he2]
    have h12' : e₂ * e₁ = e₁ * e₂ - e₃ := by rw [← h12]; abel
    have h23' : e₃ * e₂ = e₂ * e₃ - e₁ := by rw [← h23]; abel
    have h31' : e₁ * e₃ = e₃ * e₁ - e₂ := by rw [← h31]; abel
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, sub_smul,
      smul_smul, h12', h23', h31']
    simp only [show ∀ i j, b i * a j = a j * b i from fun _ _ => mul_comm _ _]
    abel
  -- Extract coordinate equations from `hbr` on standard basis pairs `(e₀, e₁)`, `(e₁, e₂)`, `(e₂, e₀)`!
  have hcol_eq : ∀ (a b c : Fin 3 → ℝ),
      (∑ i, a i • (![e₁, e₂, e₃] i)) * (∑ i, b i • (![e₁, e₂, e₃] i)) -
      (∑ i, b i • (![e₁, e₂, e₃] i)) * (∑ i, a i • (![e₁, e₂, e₃] i)) =
      ∑ i, c i • (![e₁, e₂, e₃] i) →
      c 0 = a 1 * b 2 - a 2 * b 1 ∧ c 1 = a 2 * b 0 - a 0 * b 2 ∧ c 2 = a 0 * b 1 - a 1 * b 0 := by
    intro a b c heq
    rw [hcross a b] at heq
    have hvec2 : ∀ x y z : ℝ, (![x, y, z] : Fin 3 → ℝ) 2 = z := fun _ _ _ => rfl
    have h0 : ∑ i : Fin 3, ((![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] i) - c i) •
        (![e₁, e₂, e₃] i) = 0 := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, he2, hvec2, sub_smul]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, he2] at heq
      rw [← sub_eq_zero] at heq
      calc _ = ((a 1 * b 2 - a 2 * b 1) • e₁ + (a 2 * b 0 - a 0 * b 2) • e₂ + (a 0 * b 1 - a 1 * b 0) • e₃) -
          (c 0 • e₁ + c 1 • e₂ + c 2 • e₃) := by simp only [sub_smul]; abel
        _ = 0 := heq
    have hcoef := linearIndependent_iff'.1 hlin Finset.univ _ h0
    exact ⟨(sub_eq_zero.1 (hcoef 0 (Finset.mem_univ _))).symm,
           (sub_eq_zero.1 (hcoef 1 (Finset.mem_univ _))).symm,
           (sub_eq_zero.1 (hcoef 2 (Finset.mem_univ _))).symm⟩
  have hc01 := hcol_eq (col 0) (col 1) (col 2) (by
    have h := hbr ![1, 0, 0] ![0, 1, 0]
    simpa [col, Fin.sum_univ_three] using h)
  have hc12 := hcol_eq (col 1) (col 2) (col 0) (by
    have h := hbr ![0, 1, 0] ![0, 0, 1]
    simpa [col, Fin.sum_univ_three] using h)
  have hc20 := hcol_eq (col 2) (col 0) (col 1) (by
    have h := hbr ![0, 0, 1] ![1, 0, 0]
    simpa [col, Fin.sum_univ_three] using h)
  -- Lagrange identity: `‖u × v‖^2 = ‖u‖^2 ‖v‖^2 - (u · v)^2` and orthogonality `col 0 · col 1 = 0` etc.!
  set n0 : ℝ := col 0 0 ^ 2 + col 0 1 ^ 2 + col 0 2 ^ 2
  set n1 : ℝ := col 1 0 ^ 2 + col 1 1 ^ 2 + col 1 2 ^ 2
  set n2 : ℝ := col 2 0 ^ 2 + col 2 1 ^ 2 + col 2 2 ^ 2
  have hdot01 : col 0 0 * col 1 0 + col 0 1 * col 1 1 + col 0 2 * col 1 2 = 0 := by
    rw [hc12.1, hc12.2.1, hc12.2.2]; ring
  have hdot12 : col 1 0 * col 2 0 + col 1 1 * col 2 1 + col 1 2 * col 2 2 = 0 := by
    rw [hc20.1, hc20.2.1, hc20.2.2]; ring
  have hdot20 : col 2 0 * col 0 0 + col 2 1 * col 0 1 + col 2 2 * col 0 2 = 0 := by
    rw [hc01.1, hc01.2.1, hc01.2.2]; ring
  have hsq2 : n2 = n0 * n1 := by
    dsimp [n0, n1, n2]; rw [hc01.1, hc01.2.1, hc01.2.2]
    have hlag : (col 0 1 * col 1 2 - col 0 2 * col 1 1) ^ 2 +
        (col 0 2 * col 1 0 - col 0 0 * col 1 2) ^ 2 +
        (col 0 0 * col 1 1 - col 0 1 * col 1 0) ^ 2 =
        (col 0 0 ^ 2 + col 0 1 ^ 2 + col 0 2 ^ 2) * (col 1 0 ^ 2 + col 1 1 ^ 2 + col 1 2 ^ 2) -
        (col 0 0 * col 1 0 + col 0 1 * col 1 1 + col 0 2 * col 1 2) ^ 2 := by ring
    rw [hlag, hdot01]; ring
  have hsq0 : n0 = n1 * n2 := by
    dsimp [n0, n1, n2]; rw [hc12.1, hc12.2.1, hc12.2.2]
    have hlag : (col 1 1 * col 2 2 - col 1 2 * col 2 1) ^ 2 +
        (col 1 2 * col 2 0 - col 1 0 * col 2 2) ^ 2 +
        (col 1 0 * col 2 1 - col 1 1 * col 2 0) ^ 2 =
        (col 1 0 ^ 2 + col 1 1 ^ 2 + col 1 2 ^ 2) * (col 2 0 ^ 2 + col 2 1 ^ 2 + col 2 2 ^ 2) -
        (col 1 0 * col 2 0 + col 1 1 * col 2 1 + col 1 2 * col 2 2) ^ 2 := by ring
    rw [hlag, hdot12]; ring
  have hsq1 : n1 = n2 * n0 := by
    dsimp [n0, n1, n2]; rw [hc20.1, hc20.2.1, hc20.2.2]
    have hlag : (col 2 1 * col 0 2 - col 2 2 * col 0 1) ^ 2 +
        (col 2 2 * col 0 0 - col 2 0 * col 0 2) ^ 2 +
        (col 2 0 * col 0 1 - col 2 1 * col 0 0) ^ 2 =
        (col 2 0 ^ 2 + col 2 1 ^ 2 + col 2 2 ^ 2) * (col 0 0 ^ 2 + col 0 1 ^ 2 + col 0 2 ^ 2) -
        (col 2 0 * col 0 0 + col 2 1 * col 0 1 + col 2 2 * col 0 2) ^ 2 := by ring
    rw [hlag, hdot20]; ring
  have hn2_pos : 0 < n2 := by
    by_contra h0; push Not at h0
    have h00 : col 2 0 = 0 := by nlinarith [sq_nonneg (col 2 0), sq_nonneg (col 2 1), sq_nonneg (col 2 2)]
    have h01 : col 2 1 = 0 := by nlinarith [sq_nonneg (col 2 0), sq_nonneg (col 2 1), sq_nonneg (col 2 2)]
    have h02 : col 2 2 = 0 := by nlinarith [sq_nonneg (col 2 0), sq_nonneg (col 2 1), sq_nonneg (col 2 2)]
    have hv := hM_inj ![0, 0, 1] fun i => by
      fin_cases i <;> simp [Fin.sum_univ_three, col] at h00 h01 h02 ⊢ <;> assumption
    have h1 := congrFun hv 2; norm_num at h1
  have hn0_pos : 0 < n0 := by
    by_contra h0; push Not at h0
    have h00 : col 0 0 = 0 := by nlinarith [sq_nonneg (col 0 0), sq_nonneg (col 0 1), sq_nonneg (col 0 2)]
    have h01 : col 0 1 = 0 := by nlinarith [sq_nonneg (col 0 0), sq_nonneg (col 0 1), sq_nonneg (col 0 2)]
    have h02 : col 0 2 = 0 := by nlinarith [sq_nonneg (col 0 0), sq_nonneg (col 0 1), sq_nonneg (col 0 2)]
    have hv := hM_inj ![1, 0, 0] fun i => by
      fin_cases i <;> simp [Fin.sum_univ_three, col] at h00 h01 h02 ⊢ <;> assumption
    have h1 := congrFun hv 0; norm_num at h1
  have hn2_sq : n2 ^ 2 = 1 := by
    have h1 : n0 * n2 ^ 2 = n0 := by
      calc n0 * n2 ^ 2 = (n2 * n0) * n2 := by ring
        _ = n1 * n2 := by rw [hsq1]
        _ = n0 := hsq0.symm
    exact mul_left_cancel₀ hn0_pos.ne' (h1.trans (mul_one n0).symm)
  nlinarith [hn2_pos, hn2_sq]

set_option maxHeartbeats 800000 in
/-- **Elementary `𝒩_max` gap for half-integer spins `m ≥ 3` (`j = m/2 ≥ 3/2`):**
On any nonzero odd Casimir eigenspace `casimirSubspace j₁ j₂ j₃ m ≠ ⊥` with `m = 2k + 1 ≥ 3`,
there exists a nonzero real vector `u ∈ casimirSubspace j₁ j₂ j₃ m` such that for EVERY unit
vector `(n₁, n₂, n₃) ∈ S²`, `‖(n₁ • j₁ + n₂ • j₂ + n₃ • j₃) u‖^2 < (m : ℝ)^2 * ‖u‖^2`
(in particular `(n₁ • j₁ + n₂ • j₂ + n₃ • j₃)^2 u ≠ -(m : ℝ)^2 • u`). -/
theorem su2_half_int_nmax_gap
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {j₁ j₂ j₃ : H →L[ℝ] H} (h : IsSU2Triple j₁ j₂ j₃)
    {k : ℕ} (hk : 1 ≤ k) (hne : casimirSubspace j₁ j₂ j₃ (2 * k + 1) ≠ ⊥) :
    ∃ u : H, u ∈ casimirSubspace j₁ j₂ j₃ (2 * k + 1) ∧ u ≠ 0 ∧
      ∀ n₁ n₂ n₃ : ℝ, n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1 →
        ‖(n₁ • j₁ + n₂ • j₂ + n₃ • j₃) u‖ ^ 2 < (((2 * k + 1 : ℕ) : ℝ)) ^ 2 * ‖u‖ ^ 2 := by
  set m : ℕ := 2 * k + 1
  -- Work on the complexified Casimir eigenspace `Wc = ker(Ω_ℂ - m(m+2) I)`.
  let Wc : Submodule ℂ (Hc H) :=
    LinearMap.ker ((Hc.opC (su2Casimir j₁ j₂ j₃) -
      (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H) : Hc H →L[ℂ] Hc H) :
      Hc H →ₗ[ℂ] Hc H)
  have hWc_closed : IsClosed (Wc : Set (Hc H)) := ContinuousLinearMap.isClosed_ker _
  have : CompleteSpace Wc := hWc_closed.completeSpace_coe
  have hinv : ∀ op : H →L[ℝ] H, su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃ →
      ∀ z : Wc, (Complex.I • Hc.opC op) z.1 ∈ Wc := by
    intro op hop z
    change (Hc.opC (su2Casimir j₁ j₂ j₃) -
      (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H)) ((Complex.I • Hc.opC op) z.1) = 0
    have hcommC : Hc.opC (su2Casimir j₁ j₂ j₃) * Hc.opC op = Hc.opC op * Hc.opC (su2Casimir j₁ j₂ j₃) := by
      rw [← Hc.opC_mul, ← Hc.opC_mul, hop]
    have hz : Hc.opC (su2Casimir j₁ j₂ j₃) z.1 = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • z.1 := sub_eq_zero.1 z.2
    rw [sub_apply, smul_apply,
      smul_apply, one_apply_eq_self, map_smul]
    change Complex.I • ((Hc.opC (su2Casimir j₁ j₂ j₃) * Hc.opC op) z.1) - _ = 0
    rw [hcommC, mul_apply_eq_comp, hz, map_smul, smul_comm, sub_self]
  let mkA (op : H →L[ℝ] H) (hop : su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃) : Wc →L[ℂ] Wc :=
    ((Complex.I • Hc.opC op).comp Wc.subtypeL).codRestrict Wc (fun z => hinv op hop z)
  let A₁ := mkA j₁ h.casimir_comm₁
  let A₂ := mkA j₂ h.casimir_comm₂
  let A₃ := mkA j₃ h.casimir_comm₃
  have hA_adj : ∀ (op : H →L[ℝ] H) (hops : op† = -op)
      (hopc : su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃),
      (mkA op hopc)† = mkA op hopc := by
    intro op hops hopc
    apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x.1, (Complex.I • Hc.opC op) y.1⟫_ℂ = ⟪(Complex.I • Hc.opC op) x.1, y.1⟫_ℂ
    have hadj : (Complex.I • Hc.opC op)† = Complex.I • Hc.opC op := by
      rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I, Hc.opC_adjoint, hops]
      apply ContinuousLinearMap.ext; intro z; apply Hc.ext <;> simp [Hc.opC, Hc.smul_def]
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
  have hbr : ∀ (a b c : H →L[ℝ] H)
      (ha : su2Casimir j₁ j₂ j₃ * a = a * su2Casimir j₁ j₂ j₃)
      (hb : su2Casimir j₁ j₂ j₃ * b = b * su2Casimir j₁ j₂ j₃)
      (hc : su2Casimir j₁ j₂ j₃ * c = c * su2Casimir j₁ j₂ j₃),
      opBracket a b = (2 : ℝ) • c →
      mkA a ha * mkA b hb - mkA b hb * mkA a ha = ((2 : ℂ) * Complex.I) • mkA c hc := by
    intro a b c ha hb hc hab
    have hfull : (Complex.I • Hc.opC a) * (Complex.I • Hc.opC b) -
        (Complex.I • Hc.opC b) * (Complex.I • Hc.opC a) =
        ((2 : ℂ) * Complex.I) • (Complex.I • Hc.opC c) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [← Hc.opC_mul, ← Hc.opC_mul]
      have : -Hc.opC (a * b) - -Hc.opC (b * a) = -Hc.opC (opBracket a b) := by
        apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [opBracket, Hc.opC] <;> abel
      rw [this, hab, Hc.opC_smul]
      have hc2 : (2 : ℂ) * Complex.I * Complex.I = -(2 : ℂ) := by
        calc (2 : ℂ) * Complex.I * Complex.I = 2 * (Complex.I * Complex.I) := by ring
          _ = -2 := by rw [Complex.I_mul_I]; ring
      rw [hc2, neg_smul]; rfl
    apply ContinuousLinearMap.ext; intro z; apply Subtype.ext
    exact DFunLike.congr_fun hfull z.1
  have hCasWc : A₁ * A₁ + A₂ * A₂ + A₃ * A₃ =
      (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : Wc →L[ℂ] Wc) := by
    have hfull : (Complex.I • Hc.opC j₁) * (Complex.I • Hc.opC j₁) +
        (Complex.I • Hc.opC j₂) * (Complex.I • Hc.opC j₂) +
        (Complex.I • Hc.opC j₃) * (Complex.I • Hc.opC j₃) = Hc.opC (su2Casimir j₁ j₂ j₃) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [← Hc.opC_mul, ← Hc.opC_mul, ← Hc.opC_mul]
      apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [su2Casimir, Hc.opC] <;> abel
    apply ContinuousLinearMap.ext; intro z; apply Subtype.ext
    exact (DFunLike.congr_fun hfull z.1).trans (sub_eq_zero.1 z.2)
  have hA₁ := hA_adj j₁ h.skew₁ h.casimir_comm₁
  have hA₂ := hA_adj j₂ h.skew₂ h.casimir_comm₂
  have hA₃ := hA_adj j₃ h.skew₃ h.casimir_comm₃
  have hbr₁₂ := hbr j₁ j₂ j₃ h.casimir_comm₁ h.casimir_comm₂ h.casimir_comm₃ h.br₁₂
  have hbr₂₃ := hbr j₂ j₃ j₁ h.casimir_comm₂ h.casimir_comm₃ h.casimir_comm₁ h.br₂₃
  have hbr₃₁ := hbr j₃ j₁ j₂ h.casimir_comm₃ h.casimir_comm₁ h.casimir_comm₂ h.br₃₁
  -- Ladder operators `Ep = A₁ + i A₂`, `Em = A₁ - i A₂`.
  let Ep : Wc →L[ℂ] Wc := A₁ + Complex.I • A₂
  let Em : Wc →L[ℂ] Wc := A₁ - Complex.I • A₂
  obtain ⟨hEp_adj, hEm_adj, hA3_Ep, hA3_Em, hEmEp, hEpEm⟩ :=
    su2_ladder_identities hA₁ hA₂ hbr₁₂ hbr₂₃ hbr₃₁ hCasWc
  -- Step 1: Produce a nonzero weight-`+1` vector `w : Wc` (`A₃ w = w`)!
  obtain ⟨Q, -, hQsum, hQeig⟩ := su2_weight_decomp_of_casimir hSpec A₁ A₂ A₃
    hA₁ hA₂ hA₃ hbr₁₂ hbr₂₃ hbr₃₁ m hCasWc
  rw [Submodule.ne_bot_iff] at hne
  obtain ⟨v₀, hv₀W, hv₀ne⟩ := hne
  have hv₀_eq : su2Casimir j₁ j₂ j₃ v₀ = ((m : ℝ) * ((m : ℝ) + 2)) • v₀ := sub_eq_zero.1 hv₀W
  let z₀ : Wc := ⟨⟨v₀, 0⟩, by
    change (Hc.opC (su2Casimir j₁ j₂ j₃) -
      (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H)) ⟨v₀, 0⟩ = 0
    apply Hc.ext
    · change su2Casimir j₁ j₂ j₃ v₀ -
        ((((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).re • v₀ - (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).im • (0 : H)) = 0
      simp [hv₀_eq]
    · change su2Casimir j₁ j₂ j₃ 0 -
        ((((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).im • v₀ + (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).re • (0 : H)) = 0
      simp⟩
  have hex_r : ∃ r : Fin (m + 1), Q r z₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 := DFunLike.congr_fun hQsum z₀
    simp only [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self, hall,
      Finset.sum_const_zero] at h1
    exact hv₀ne (congrArg (fun z : Wc => z.1.re) h1.symm)
  obtain ⟨r, hr_ne⟩ := hex_r
  -- Walk `Q r z₀` (weight `m - 2r`) by `Em` or `Ep` to weight `+1` (`r = k`)!
  have hwalk : ∃ w : Wc, w ≠ 0 ∧ A₃ w = w := by
    have hEm_step : ∀ (μ : ℝ) (z : Wc), z ≠ 0 → 1 < μ → μ ≤ (m : ℝ) → A₃ z = (μ : ℂ) • z →
        Em z ≠ 0 ∧ A₃ (Em z) = ((μ - 2 : ℝ) : ℂ) • Em z := by
      intro μ z hz hμ1 hμm hAz
      have h1 := DFunLike.congr_fun hA3_Em z
      change A₃ (Em z) - Em (A₃ z) = -(2 : ℂ) • Em z at h1
      have h2 : A₃ (Em z) = ((μ - 2 : ℝ) : ℂ) • Em z := by
        have := eq_add_of_sub_eq h1
        rw [this, hAz, map_smul, neg_smul, add_comm, ← sub_eq_add_neg, ← sub_smul]; congr 1; push_cast; ring
      refine ⟨fun h0 => hz ?_, h2⟩
      have hsq : ‖Em z‖ ^ 2 = ((m : ℝ) * ((m : ℝ) + 2) - μ ^ 2 + 2 * μ) * ‖z‖ ^ 2 := by
        have ha : ‖Em z‖ ^ 2 = RCLike.re ⟪(Ep * Em) z, z⟫_ℂ := by
          change _ = RCLike.re ⟪Ep (Em z), z⟫_ℂ
          rw [← ContinuousLinearMap.adjoint_inner_right, hEp_adj]
          exact (inner_self_eq_norm_sq (𝕜 := ℂ) (Em z)).symm
        have hval : (Ep * Em) z = (((m : ℝ) * ((m : ℝ) + 2) - μ ^ 2 + 2 * μ : ℝ) : ℂ) • z := by
          rw [hEpEm]
          change (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • z - A₃ (A₃ z) + (2 : ℂ) • A₃ z = _
          rw [hAz, map_smul, hAz, smul_smul, smul_smul, ← sub_smul, ← add_smul]
          congr 1; push_cast; ring
        rw [ha, hval, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
          Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ) z]
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
      have hpos : 0 < (m : ℝ) * ((m : ℝ) + 2) - μ ^ 2 + 2 * μ := by nlinarith
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖z‖]))
    have hEp_step : ∀ (μ : ℝ) (z : Wc), z ≠ 0 → -(m : ℝ) ≤ μ → μ < 1 → A₃ z = (μ : ℂ) • z →
        Ep z ≠ 0 ∧ A₃ (Ep z) = ((μ + 2 : ℝ) : ℂ) • Ep z := by
      intro μ z hz hμm hμ1 hAz
      have h1 := DFunLike.congr_fun hA3_Ep z
      change A₃ (Ep z) - Ep (A₃ z) = (2 : ℂ) • Ep z at h1
      have h2 : A₃ (Ep z) = ((μ + 2 : ℝ) : ℂ) • Ep z := by
        have := eq_add_of_sub_eq h1
        rw [this, hAz, map_smul, ← add_smul]; congr 1; push_cast; ring
      refine ⟨fun h0 => hz ?_, h2⟩
      have hsq : ‖Ep z‖ ^ 2 = ((m : ℝ) * ((m : ℝ) + 2) - μ ^ 2 - 2 * μ) * ‖z‖ ^ 2 := by
        have ha : ‖Ep z‖ ^ 2 = RCLike.re ⟪(Em * Ep) z, z⟫_ℂ := by
          change _ = RCLike.re ⟪Em (Ep z), z⟫_ℂ
          rw [← ContinuousLinearMap.adjoint_inner_right, hEm_adj]
          exact (inner_self_eq_norm_sq (𝕜 := ℂ) (Ep z)).symm
        have hval : (Em * Ep) z = (((m : ℝ) * ((m : ℝ) + 2) - μ ^ 2 - 2 * μ : ℝ) : ℂ) • z := by
          rw [hEmEp]
          change (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • z - A₃ (A₃ z) - (2 : ℂ) • A₃ z = _
          rw [hAz, map_smul, hAz, smul_smul, smul_smul, ← sub_smul, ← sub_smul]
          congr 1; push_cast; ring
        rw [ha, hval, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
          Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ) z]
      rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
      have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
      have hpos : 0 < (m : ℝ) * ((m : ℝ) + 2) - μ ^ 2 - 2 * μ := by nlinarith
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖z‖]))
    rcases le_or_gt (r : ℕ) k with hrk | hkr
    · -- Walk down `s := k - r` steps by `Em` from weight `m - 2r = 1 + 2s` to `1`!
      have hiter : ∀ (s : ℕ), s ≤ k → ∀ z : Wc, z ≠ 0 → A₃ z = (((1 + 2 * (s : ℝ)) : ℝ) : ℂ) • z →
          ∃ w : Wc, w ≠ 0 ∧ A₃ w = w := by
        intro s; induction s with
        | zero => intro _ z hz hAz; exact ⟨z, hz, by simpa using hAz⟩
        | succ s ih =>
          intro hsk z hz hAz
          have hμm : 1 + 2 * ((s + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
            have : 1 + 2 * (s + 1) ≤ m := by omega
            exact_mod_cast this
          obtain ⟨h1, h2⟩ := hEm_step (1 + 2 * ((s + 1 : ℕ) : ℝ)) z hz
            (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) s]) hμm hAz
          refine ih (by omega) (Em z) h1 ?_
          convert h2 using 2; push_cast; ring
      refine hiter (k - r) (Nat.sub_le k r) (Q r z₀) hr_ne ?_
      have hEq : (m : ℝ) - 2 * (r : ℝ) = 1 + 2 * ((k - r : ℕ) : ℝ) := by
        have : 1 + 2 * (k - r) + 2 * (r : ℕ) = m := by omega
        have h1 : ((1 + 2 * (k - r) + 2 * (r : ℕ) : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast this
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1; linarith
      rw [← hEq]; exact hQeig r z₀
    · -- Walk up `s := r - k` steps by `Ep` from weight `m - 2r = 1 - 2s` to `1`!
      have hiter : ∀ (s : ℕ), s ≤ k + 1 → ∀ z : Wc, z ≠ 0 → A₃ z = (((1 - 2 * (s : ℝ)) : ℝ) : ℂ) • z →
          ∃ w : Wc, w ≠ 0 ∧ A₃ w = w := by
        intro s; induction s with
        | zero => intro _ z hz hAz; exact ⟨z, hz, by simpa using hAz⟩
        | succ s ih =>
          intro hsk z hz hAz
          have hμm : -(m : ℝ) ≤ 1 - 2 * ((s + 1 : ℕ) : ℝ) := by
            have : 2 * (s + 1) ≤ m + 1 := by omega
            have h1 : ((2 * (s + 1) : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast this
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1 ⊢; linarith
          obtain ⟨h1, h2⟩ := hEp_step (1 - 2 * ((s + 1 : ℕ) : ℝ)) z hz hμm (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) s]) hAz
          refine ih (by omega) (Ep z) h1 ?_
          convert h2 using 2; push_cast; ring
      refine hiter ((r : ℕ) - k) (by omega) (Q r z₀) hr_ne ?_
      have hEq : (m : ℝ) - 2 * (r : ℝ) = 1 - 2 * (((r : ℕ) - k : ℕ) : ℝ) := by
        have : m + 2 * ((r : ℕ) - k) = 1 + 2 * (r : ℕ) := by omega
        have h1 : ((m + 2 * ((r : ℕ) - k) : ℕ) : ℝ) = ((1 + 2 * (r : ℕ) : ℕ) : ℝ) := by exact_mod_cast this
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1; linarith
      rw [← hEq]; exact hQeig r z₀
  obtain ⟨w, hw_ne, hw_A3⟩ := hwalk
  -- Step 2: Real-structure conjugation `τ ⟨a, b⟩ = ⟨a, -b⟩` on `Wc`, and our 4-line `c = -c` identity!
  have hτ_mem : ∀ z : Wc, (⟨z.1.re, -z.1.im⟩ : Hc H) ∈ Wc := fun z => by
    have hz : Hc.opC (su2Casimir j₁ j₂ j₃) z.1 = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • z.1 := sub_eq_zero.1 z.2
    have hre : su2Casimir j₁ j₂ j₃ z.1.re = ((m : ℝ) * ((m : ℝ) + 2)) • z.1.re := by
      have := congrArg Hc.re hz; simpa [Hc.opC, Hc.smul_def] using this
    have him : su2Casimir j₁ j₂ j₃ z.1.im = ((m : ℝ) * ((m : ℝ) + 2)) • z.1.im := by
      have := congrArg Hc.im hz; simpa [Hc.opC, Hc.smul_def] using this
    change (Hc.opC (su2Casimir j₁ j₂ j₃) -
      (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H)) ⟨z.1.re, -z.1.im⟩ = 0
    apply Hc.ext
    · change su2Casimir j₁ j₂ j₃ z.1.re -
        ((((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).re • z.1.re - (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).im • (-z.1.im)) = 0
      simp [hre]
    · change su2Casimir j₁ j₂ j₃ (-z.1.im) -
        ((((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).im • z.1.re + (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ).re • (-z.1.im)) = 0
      simp [map_neg, him]
  let τ : Wc → Wc := fun z => ⟨⟨z.1.re, -z.1.im⟩, hτ_mem z⟩
  have hτ_inv : ∀ z : Wc, τ (τ z) = z := fun z => Subtype.ext (Hc.ext rfl (neg_neg _))
  have hτ_inner : ∀ x y : Wc, ⟪τ x, τ y⟫_ℂ = ⟪y, x⟫_ℂ := fun x y => by
    change Hc.cInner ⟨x.1.re, -x.1.im⟩ ⟨y.1.re, -y.1.im⟩ = Hc.cInner y.1 x.1
    apply Complex.ext
    · simp [Hc.cInner, real_inner_comm]
    · simp [Hc.cInner, real_inner_comm]; ring
  have hτ_mkA : ∀ (op : H →L[ℝ] H) (hopc : su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃) (z : Wc),
      τ (mkA op hopc z) = -(mkA op hopc (τ z)) := fun op hopc z => by
    apply Subtype.ext; apply Hc.ext
    · change ((0 : ℝ) • op z.1.re - (1 : ℝ) • op z.1.im) = -((0 : ℝ) • op z.1.re - (1 : ℝ) • op (-z.1.im))
      simp [map_neg]
    · change -((1 : ℝ) • op z.1.re + (0 : ℝ) • op z.1.im) = -((1 : ℝ) • op z.1.re + (0 : ℝ) • op (-z.1.im))
      simp
  have hτ_Ep : ∀ z : Wc, τ (Ep z) = -(Em (τ z)) := fun z => by
    have h1 := hτ_mkA j₁ h.casimir_comm₁ z
    have h2 := hτ_mkA j₂ h.casimir_comm₂ z
    apply Subtype.ext; apply Hc.ext
    · have h1re := congrArg (fun q : Wc => q.1.re) h1
      have h2im := congrArg (fun q : Wc => q.1.im) h2
      change (A₁ z).1.re + ((0 : ℝ) • (A₂ z).1.re - (1 : ℝ) • (A₂ z).1.im) =
        -((A₁ (τ z)).1.re - ((0 : ℝ) • (A₂ (τ z)).1.re - (1 : ℝ) • (A₂ (τ z)).1.im))
      change (A₁ z).1.re = -(A₁ (τ z)).1.re at h1re
      change -(A₂ z).1.im = -(A₂ (τ z)).1.im at h2im
      simp only [zero_smul, one_smul, zero_sub, h1re, neg_inj.1 h2im]; abel
    · have h1im := congrArg (fun q : Wc => q.1.im) h1
      have h2re := congrArg (fun q : Wc => q.1.re) h2
      change -((A₁ z).1.im + ((1 : ℝ) • (A₂ z).1.re + (0 : ℝ) • (A₂ z).1.im)) =
        -((A₁ (τ z)).1.im - ((1 : ℝ) • (A₂ (τ z)).1.re + (0 : ℝ) • (A₂ (τ z)).1.im))
      change -(A₁ z).1.im = -(A₁ (τ z)).1.im at h1im
      change (A₂ z).1.re = -(A₂ (τ z)).1.re at h2re
      simp only [zero_smul, one_smul, add_zero, neg_inj.1 h1im, h2re]; abel
  -- **4-line `c = -c` identity:** `⟪w, Ep (τ w)⟫_ℂ = 0`!
  have hw_Ep_τw : ⟪w, Ep (τ w)⟫_ℂ = 0 := by
    have h1 : ⟪w, Ep (τ w)⟫_ℂ = -⟪w, Ep (τ w)⟫_ℂ := by
      calc ⟪w, Ep (τ w)⟫_ℂ = ⟪τ (Ep (τ w)), τ w⟫_ℂ := (hτ_inner (Ep (τ w)) w).symm
        _ = ⟪-(Em (τ (τ w))), τ w⟫_ℂ := by rw [hτ_Ep]
        _ = -⟪Em w, τ w⟫_ℂ := by rw [hτ_inv, inner_neg_left]
        _ = -⟪w, Ep (τ w)⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_right, hEm_adj]
    have h2 : (2 : ℂ) * ⟪w, Ep (τ w)⟫_ℂ = 0 := by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.1 h1
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  -- Eigenvalue orthogonality helper for self-adjoint `A₃`.
  have horth_A3 : ∀ {x y : Wc} {a b : ℝ}, a ≠ b → A₃ x = (a : ℂ) • x → A₃ y = (b : ℂ) • y → ⟪x, y⟫_ℂ = 0 := by
    intro x y a b hab hx hy
    have hsym : ⟪A₃ x, y⟫_ℂ = ⟪x, A₃ y⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_right, hA₃]
    rw [hx, hy, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
    have hsub : (((a : ℝ) - (b : ℝ) : ℝ) : ℂ) * ⟪x, y⟫_ℂ = 0 := by
      push_cast; rw [sub_mul]; exact sub_eq_zero.2 hsym
    exact (mul_eq_zero.1 hsub).resolve_left (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hab))
  -- Weights of `τ w` (-1), `Ep w` (+3), `Em w` (-1), `Ep (τ w)` (+1), `Em (τ w)` (-3), `Ep² w` (+5), `Em² w` (-3).
  have hA3_τw : A₃ (τ w) = ((-1 : ℝ) : ℂ) • τ w := by
    have h1 := hτ_mkA j₃ h.casimir_comm₃ w
    rw [show mkA j₃ h.casimir_comm₃ w = A₃ w from rfl, hw_A3] at h1
    have := congrArg Neg.neg h1; simpa using this.symm
  have hA3_Ep_apply : ∀ {z : Wc} {μ : ℝ}, A₃ z = (μ : ℂ) • z → A₃ (Ep z) = ((μ + 2 : ℝ) : ℂ) • Ep z := by
    intro z μ hz
    have h1 := DFunLike.congr_fun hA3_Ep z; change A₃ (Ep z) - Ep (A₃ z) = (2 : ℂ) • Ep z at h1
    rw [eq_add_of_sub_eq h1, hz, map_smul, ← add_smul]; congr 1; push_cast; ring
  have hA3_Em_apply : ∀ {z : Wc} {μ : ℝ}, A₃ z = (μ : ℂ) • z → A₃ (Em z) = ((μ - 2 : ℝ) : ℂ) • Em z := by
    intro z μ hz
    have h1 := DFunLike.congr_fun hA3_Em z; change A₃ (Em z) - Em (A₃ z) = -(2 : ℂ) • Em z at h1
    rw [eq_add_of_sub_eq h1, hz, map_smul, neg_smul, add_comm, ← sub_eq_add_neg, ← sub_smul]; congr 1; push_cast; ring
  have hw_A3' : A₃ w = ((1 : ℝ) : ℂ) • w := by simpa using hw_A3
  have hA3_Epw : A₃ (Ep w) = ((3 : ℝ) : ℂ) • Ep w := by simpa [show (1 : ℝ) + 2 = 3 by norm_num] using hA3_Ep_apply hw_A3'
  have hA3_Emw : A₃ (Em w) = ((-1 : ℝ) : ℂ) • Em w := by simpa [show (1 : ℝ) - 2 = -1 by norm_num] using hA3_Em_apply hw_A3'
  have hA3_Epτw : A₃ (Ep (τ w)) = ((1 : ℝ) : ℂ) • Ep (τ w) := by simpa [show (-1 : ℝ) + 2 = 1 by norm_num] using hA3_Ep_apply hA3_τw
  have hA3_Emτw : A₃ (Em (τ w)) = ((-3 : ℝ) : ℂ) • Em (τ w) := by simpa [show (-1 : ℝ) - 2 = -3 by norm_num] using hA3_Em_apply hA3_τw
  have hA3_Ep2w : A₃ (Ep (Ep w)) = ((5 : ℝ) : ℂ) • Ep (Ep w) := by simpa [show (3 : ℝ) + 2 = 5 by norm_num] using hA3_Ep_apply hA3_Epw
  have hA3_Em2w : A₃ (Em (Em w)) = ((-3 : ℝ) : ℂ) • Em (Em w) := by simpa [show (-1 : ℝ) - 2 = -3 by norm_num] using hA3_Em_apply hA3_Emw
  -- Express `A₁ = (1/2) (Ep + Em)` and `A₂ = (-I/2) (Ep - Em)`.
  have hA1_eq : ∀ z : Wc, A₁ z = (1 / 2 : ℂ) • (Ep z + Em z) := fun z => by
    dsimp [Ep, Em]; simp only [add_apply, sub_apply]
    rw [show A₁ z + (Complex.I • A₂) z + (A₁ z - (Complex.I • A₂) z) = (2 : ℂ) • A₁ z by rw [two_smul]; abel,
      smul_smul]; norm_num
  have hA2_eq : ∀ z : Wc, A₂ z = (-(Complex.I / 2) : ℂ) • (Ep z - Em z) := fun z => by
    dsimp [Ep, Em]; simp only [add_apply, sub_apply, smul_apply]
    rw [show A₁ z + Complex.I • A₂ z - (A₁ z - Complex.I • A₂ z) = ((2 : ℂ) * Complex.I) • A₂ z by
        rw [mul_smul, two_smul]; abel, smul_smul]
    have hc : -(Complex.I / 2) * (2 * Complex.I) = 1 := by
      calc -(Complex.I / 2) * (2 * Complex.I) = -(Complex.I * Complex.I) := by ring
        _ = 1 := by rw [Complex.I_mul_I]; ring
    rw [hc, one_smul]
  -- All cross terms `⟪A_a w, A_b (τ w)⟫_ℂ = 0`!
  have hcross_τ : ∀ (S : Wc →L[ℂ] Wc), S = A₁ ∨ S = A₂ ∨ S = A₃ →
      ∀ (T : Wc →L[ℂ] Wc), T = A₁ ∨ T = A₂ ∨ T = A₃ → ⟪S w, T (τ w)⟫_ℂ = 0 := by
    have h00 : ⟪w, τ w⟫_ℂ = 0 := horth_A3 (by norm_num) hw_A3' hA3_τw
    have h01 : ⟪w, Em (τ w)⟫_ℂ = 0 := horth_A3 (by norm_num) hw_A3' hA3_Emτw
    have h10 : ⟪Ep w, τ w⟫_ℂ = 0 := horth_A3 (by norm_num) hA3_Epw hA3_τw
    have h11 : ⟪Ep w, Ep (τ w)⟫_ℂ = 0 := horth_A3 (by norm_num) hA3_Epw hA3_Epτw
    have h12 : ⟪Ep w, Em (τ w)⟫_ℂ = 0 := horth_A3 (by norm_num) hA3_Epw hA3_Emτw
    have h21 : ⟪Em w, Ep (τ w)⟫_ℂ = 0 := horth_A3 (by norm_num) hA3_Emw hA3_Epτw
    have h22 : ⟪Em w, Em (τ w)⟫_ℂ = 0 := horth_A3 (by norm_num) hA3_Emw hA3_Emτw
    have h20 : ⟪Em w, τ w⟫_ℂ = 0 := by rw [← ContinuousLinearMap.adjoint_inner_right, hEm_adj]; exact hw_Ep_τw
    intro S hS T hT
    rcases hS with rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl
    · rw [hA1_eq w, hA1_eq (τ w)]; simp [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, h11, h12, h21, h22]
    · rw [hA1_eq w, hA2_eq (τ w)]; simp [inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, h11, h12, h21, h22]
    · rw [hA1_eq w, hA3_τw]; simp [inner_smul_left, inner_add_left, h10, h20]
    · rw [hA2_eq w, hA1_eq (τ w)]; simp [inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right, h11, h12, h21, h22]
    · rw [hA2_eq w, hA2_eq (τ w)]; simp [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, h11, h12, h21, h22]
    · rw [hA2_eq w, hA3_τw]; simp [inner_smul_left, inner_sub_left, h10, h20]
    · rw [hw_A3, hA1_eq (τ w)]; simp [inner_smul_right, inner_add_right, hw_Ep_τw, h01]
    · rw [hw_A3, hA2_eq (τ w)]; simp [inner_smul_right, inner_sub_right, hw_Ep_τw, h01]
    · rw [hw_A3, hA3_τw]; simp [h00]
  -- Also diagonal/off-diagonal identities for `⟪A_a w, A_b w⟫_ℂ`:
  have h13 : ⟪A₁ w, A₃ w⟫_ℂ = 0 := by
    rw [hA1_eq w, hw_A3, inner_smul_left, inner_add_left,
      horth_A3 (by norm_num) hA3_Epw hw_A3', horth_A3 (by norm_num) hA3_Emw hw_A3']; simp
  have h23 : ⟪A₂ w, A₃ w⟫_ℂ = 0 := by
    rw [hA2_eq w, hw_A3, inner_smul_left, inner_sub_left,
      horth_A3 (by norm_num) hA3_Epw hw_A3', horth_A3 (by norm_num) hA3_Emw hw_A3']; simp
  have h12_re : RCLike.re ⟪A₁ w, A₂ w⟫_ℂ = 0 := by
    have hEpm : ⟪Ep w, Em w⟫_ℂ = 0 := horth_A3 (by norm_num) hA3_Epw hA3_Emw
    have hEmp : ⟪Em w, Ep w⟫_ℂ = 0 := horth_A3 (by norm_num) hA3_Emw hA3_Epw
    have hnorm_Ep : ‖Ep w‖ ^ 2 = RCLike.re ⟪Ep w, Ep w⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    -- `⟪A₁ w, A₂ w⟫ = (1/2) * (-I/2) * (⟪Ep w, Ep w⟫ - ⟪Em w, Em w⟫)` is PURELY IMAGINARY!
    have hval : ⟪A₁ w, A₂ w⟫_ℂ = (-(Complex.I / 4) : ℂ) * (⟪Ep w, Ep w⟫_ℂ - ⟪Em w, Em w⟫_ℂ) := by
      rw [hA1_eq w, hA2_eq w, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
        inner_sub_right, hEpm, hEmp, show starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp [map_ofNat]]
      ring
    have hEp_sq : ⟪Ep w, Ep w⟫_ℂ = ((‖Ep w‖ ^ 2 : ℝ) : ℂ) :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Ep w)).trans (by rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow])
    have hEm_sq : ⟪Em w, Em w⟫_ℂ = ((‖Em w‖ ^ 2 : ℝ) : ℂ) :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Em w)).trans (by rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow])
    rw [hval, hEp_sq, hEm_sq, ← Complex.ofReal_sub]
    change ((-(Complex.I / 4 : ℂ)) * ((‖Ep w‖ ^ 2 - ‖Em w‖ ^ 2 : ℝ) : ℂ)).re = 0
    rw [Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hre0 : (-(Complex.I / 4 : ℂ)).re = 0 := by simp
    rw [hre0, zero_mul]
  have h11_eq_22 : ‖A₁ w‖ ^ 2 = ‖A₂ w‖ ^ 2 := by
    have hEpm : ⟪Ep w, Em w⟫_ℂ = 0 := horth_A3 (by norm_num) hA3_Epw hA3_Emw
    have hEmp : ⟪Em w, Ep w⟫_ℂ = 0 := horth_A3 (by norm_num) hA3_Emw hA3_Epw
    have h1 : ‖A₁ w‖ ^ 2 = (1 / 4 : ℝ) * (‖Ep w‖ ^ 2 + ‖Em w‖ ^ 2) := by
      rw [hA1_eq w, norm_smul, mul_pow, norm_add_sq (𝕜 := ℂ), hEpm,
        show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      simp only [map_zero, mul_zero, add_zero]; ring
    have h2 : ‖A₂ w‖ ^ 2 = (1 / 4 : ℝ) * (‖Ep w‖ ^ 2 + ‖Em w‖ ^ 2) := by
      rw [hA2_eq w, norm_smul, mul_pow, norm_sub_sq (𝕜 := ℂ), hEpm]
      have hn : ‖-(Complex.I / 2)‖ = 1 / 2 := by rw [norm_neg, norm_div, Complex.norm_I]; norm_num
      rw [hn]; simp only [map_zero, mul_zero, sub_zero]; ring
    rw [h1, h2]
  have hsum_A : ‖A₁ w‖ ^ 2 + ‖A₂ w‖ ^ 2 + ‖A₃ w‖ ^ 2 = ((m : ℝ) * ((m : ℝ) + 2)) * ‖w‖ ^ 2 := by
    have hsq_op : ∀ T : Wc →L[ℂ] Wc, T† = T → RCLike.re ⟪(T * T) w, w⟫_ℂ = ‖T w‖ ^ 2 := fun T hT => by
      change RCLike.re ⟪T (T w), w⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_right, hT, inner_self_eq_norm_sq (𝕜 := ℂ)]
    have h1 : RCLike.re ⟪(A₁ * A₁ + A₂ * A₂ + A₃ * A₃) w, w⟫_ℂ = ‖A₁ w‖ ^ 2 + ‖A₂ w‖ ^ 2 + ‖A₃ w‖ ^ 2 := by
      simp only [add_apply, inner_add_left, map_add,
        hsq_op A₁ hA₁, hsq_op A₂ hA₂, hsq_op A₃ hA₃]
    rw [← h1, hCasWc, smul_apply, one_apply_eq_self, inner_smul_left,
      Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
      inner_self_eq_norm_sq (𝕜 := ℂ) w]
  have hA3_sq : ‖A₃ w‖ ^ 2 = ‖w‖ ^ 2 := by rw [hw_A3]
  -- Pick `u := w.1.re ∈ casimirSubspace j₁ j₂ j₃ m`!
  have hw_re_norm : ‖w.1.re‖ ^ 2 = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    have h0 : ⟪w, τ w⟫_ℂ = 0 := horth_A3 (by norm_num) hw_A3' hA3_τw
    have hre0 : (Hc.cInner w.1 ⟨w.1.re, -w.1.im⟩).re = 0 := congrArg Complex.re h0
    simp only [Hc.cInner, inner_neg_right, real_inner_self_eq_norm_sq] at hre0
    have htot := Hc.norm_sq_eq w.1
    change ‖w.1‖ ^ 2 = ‖w.1.re‖ ^ 2 + ‖w.1.im‖ ^ 2 at htot
    change ‖w.1.re‖ ^ 2 = (1 / 2 : ℝ) * ‖w.1‖ ^ 2
    linarith
  have hu_mem : w.1.re ∈ casimirSubspace j₁ j₂ j₃ m := by
    have hz : Hc.opC (su2Casimir j₁ j₂ j₃) w.1 = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • w.1 := sub_eq_zero.1 w.2
    apply sub_eq_zero.2
    have hre := congrArg Hc.re hz; simpa [Hc.opC, Hc.smul_def] using hre
  have hu_ne : w.1.re ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hw_re_norm
    have hwp : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hw_ne)
    linarith
  refine ⟨w.1.re, hu_mem, hu_ne, fun n₁ n₂ n₃ hn => ?_⟩
  -- Compute `‖(n₁ j₁ + n₂ j₂ + n₃ j₃) w.1.re‖^2 = (1/2) ‖(n₁ A₁ + n₂ A₂ + n₃ A₃) w‖^2`!
  set S : H →L[ℝ] H := n₁ • j₁ + n₂ • j₂ + n₃ • j₃
  set AS : Wc →L[ℂ] Wc := (n₁ : ℂ) • A₁ + (n₂ : ℂ) • A₂ + (n₃ : ℂ) • A₃
  have hAS_val : (AS w).1 = Complex.I • Hc.opC S w.1 := by
    change ((n₁ : ℂ) • (Complex.I • Hc.opC j₁ w.1) + (n₂ : ℂ) • (Complex.I • Hc.opC j₂ w.1)) +
      (n₃ : ℂ) • (Complex.I • Hc.opC j₃ w.1) = Complex.I • Hc.opC (n₁ • j₁ + n₂ • j₂ + n₃ • j₃) w.1
    simp only [Hc.opC_add, Hc.opC_smul, add_apply, smul_apply,
      smul_add, smul_smul, mul_comm Complex.I]
  have hAS_τ : (AS (τ w)).1 = Complex.I • Hc.opC S (τ w).1 := by
    change ((n₁ : ℂ) • (Complex.I • Hc.opC j₁ (τ w).1) + (n₂ : ℂ) • (Complex.I • Hc.opC j₂ (τ w).1)) +
      (n₃ : ℂ) • (Complex.I • Hc.opC j₃ (τ w).1) = Complex.I • Hc.opC (n₁ • j₁ + n₂ • j₂ + n₃ • j₃) (τ w).1
    simp only [Hc.opC_add, Hc.opC_smul, add_apply, smul_apply,
      smul_add, smul_smul, mul_comm Complex.I]
  have hAS_orth : ⟪AS w, AS (τ w)⟫_ℂ = 0 := by
    change ⟪(n₁ : ℂ) • A₁ w + (n₂ : ℂ) • A₂ w + (n₃ : ℂ) • A₃ w,
      (n₁ : ℂ) • A₁ (τ w) + (n₂ : ℂ) • A₂ (τ w) + (n₃ : ℂ) • A₃ (τ w)⟫_ℂ = 0
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hcross_τ A₁ (Or.inl rfl) A₁ (Or.inl rfl), hcross_τ A₁ (Or.inl rfl) A₂ (Or.inr (Or.inl rfl)),
      hcross_τ A₁ (Or.inl rfl) A₃ (Or.inr (Or.inr rfl)),
      hcross_τ A₂ (Or.inr (Or.inl rfl)) A₁ (Or.inl rfl), hcross_τ A₂ (Or.inr (Or.inl rfl)) A₂ (Or.inr (Or.inl rfl)),
      hcross_τ A₂ (Or.inr (Or.inl rfl)) A₃ (Or.inr (Or.inr rfl)),
      hcross_τ A₃ (Or.inr (Or.inr rfl)) A₁ (Or.inl rfl), hcross_τ A₃ (Or.inr (Or.inr rfl)) A₂ (Or.inr (Or.inl rfl)),
      hcross_τ A₃ (Or.inr (Or.inr rfl)) A₃ (Or.inr (Or.inr rfl)), mul_zero, add_zero]
  have hSu_sq : ‖S w.1.re‖ ^ 2 = (1 / 2 : ℝ) * ‖AS w‖ ^ 2 := by
    have h1 : ⟪Hc.opC S w.1, Hc.opC S (τ w).1⟫_ℂ = 0 := by
      have h2 : ⟪(AS w).1, (AS (τ w)).1⟫_ℂ = 0 := hAS_orth
      rw [hAS_val, hAS_τ, inner_smul_left, inner_smul_right, Complex.conj_I] at h2
      have : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      rw [← mul_assoc, this, one_mul] at h2; exact h2
    have hre0 : ‖S w.1.re‖ ^ 2 - ‖S w.1.im‖ ^ 2 = 0 := by
      have h := congrArg Complex.re h1
      change ⟪S w.1.re, S w.1.re⟫_ℝ + ⟪S w.1.im, S (-w.1.im)⟫_ℝ = 0 at h
      rwa [map_neg, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        ← sub_eq_add_neg] at h
    have htot : ‖AS w‖ ^ 2 = ‖S w.1.re‖ ^ 2 + ‖S w.1.im‖ ^ 2 := by
      change ‖(AS w).1‖ ^ 2 = _
      rw [hAS_val, norm_smul, Complex.norm_I, one_mul, Hc.norm_sq_eq]; rfl
    linarith
  have hAS_sq : ‖AS w‖ ^ 2 = (n₃ ^ 2 + (n₁ ^ 2 + n₂ ^ 2) * (((m : ℝ) * ((m : ℝ) + 2) - 1) / 2)) * ‖w‖ ^ 2 := by
    have hnorm : ‖AS w‖ ^ 2 = RCLike.re ⟪AS w, AS w⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    rw [hnorm]
    change RCLike.re ⟪(n₁ : ℂ) • A₁ w + (n₂ : ℂ) • A₂ w + (n₃ : ℂ) • A₃ w,
      (n₁ : ℂ) • A₁ w + (n₂ : ℂ) • A₂ w + (n₃ : ℂ) • A₃ w⟫_ℂ = _
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      map_add, RCLike.re_to_complex, Complex.add_re, Complex.re_ofReal_mul]
    have h31 : ⟪A₃ w, A₁ w⟫_ℂ = 0 := by rw [← inner_conj_symm, h13, map_zero]
    have h32 : ⟪A₃ w, A₂ w⟫_ℂ = 0 := by rw [← inner_conj_symm, h23, map_zero]
    have h21_re : (⟪A₂ w, A₁ w⟫_ℂ).re = 0 := by rw [← inner_conj_symm, Complex.conj_re]; exact h12_re
    have h12_re' : (⟪A₁ w, A₂ w⟫_ℂ).re = 0 := h12_re
    have hA1_re : (⟪A₁ w, A₁ w⟫_ℂ).re = ‖A₁ w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (A₁ w)
    have hA2_re : (⟪A₂ w, A₂ w⟫_ℂ).re = ‖A₂ w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (A₂ w)
    have hA3_re : (⟪A₃ w, A₃ w⟫_ℂ).re = ‖A₃ w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (A₃ w)
    rw [h13, h23, h31, h32, Complex.zero_re, h12_re', h21_re, hA1_re, hA2_re, hA3_re]
    simp only [mul_zero, add_zero, zero_add]
    have h11 : ‖A₁ w‖ ^ 2 = (((m : ℝ) * ((m : ℝ) + 2) - 1) / 2) * ‖w‖ ^ 2 := by linarith [h11_eq_22, hsum_A, hA3_sq]
    have h22 : ‖A₂ w‖ ^ 2 = (((m : ℝ) * ((m : ℝ) + 2) - 1) / 2) * ‖w‖ ^ 2 := by linarith [h11_eq_22, h11]
    rw [h11, h22, hA3_sq]; ring
  -- Apply `p15_lie_newton_schulz_and_nmax_and_dyadic.2.1` at `j = m / 2 ≥ 3 / 2`!
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
  have hgap := p15_lie_newton_schulz_and_nmax_and_dyadic.2.1 ((m : ℝ) / 2) n₁ n₂ n₃ (by linarith) hn
  rw [hSu_sq, hAS_sq, hw_re_norm]
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hw_ne)
  have hstrict : n₃ ^ 2 + (n₁ ^ 2 + n₂ ^ 2) * (((m : ℝ) * ((m : ℝ) + 2) - 1) / 2) < (m : ℝ) ^ 2 := by
    have h1 := hgap.1; have h2 := hgap.2
    have hident : (1 / 4 : ℝ) * n₃ ^ 2 + (n₁ ^ 2 + n₂ ^ 2) * (((m : ℝ) / 2 * ((m : ℝ) / 2 + 1) - 1 / 4) / 2) =
        (1 / 4 : ℝ) * (n₃ ^ 2 + (n₁ ^ 2 + n₂ ^ 2) * (((m : ℝ) * ((m : ℝ) + 2) - 1) / 2)) := by ring
    have hident2 : ((m : ℝ) / 2) ^ 2 = (1 / 4 : ℝ) * (m : ℝ) ^ 2 := by ring
    rw [hident, hident2] at h1
    linarith
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **Theorem B3(4) Part 2.** Assume the nine auxiliary results below. Let `Y` be an
infinite-dimensional non-Euclidean real `Λ`-LT Banach space (`Λ ≥ 1`), with unit `x₀`,
`d1F Y x₀ x₀ = 1` and `O : OscData x₀`. Suppose an isotropy triple in `ZSet Y` has cyclic
`su(2)` brackets, `J₃ ≠ 0` and no positive integer spin on `O.HV` for the doubled skew parts.
There is an involution `g₀ ≠ ±1` with infinite-dimensional non-Euclidean negative eigenspace
that is `Λ′`-LT for some `Λ′ ≥ 1`. The generators lie in `invIdealNeg g₀` and their doubled
restrictions satisfy `q_a² = -1` and `q₁ q₂ = q₃` cyclically. -/
theorem pure_spin_half_of_no_int_spin
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hInf : ¬ Module.Finite ℝ Y)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive Y Λ)
    (hNonEuc : ¬ IsIsometricToHilbert ℝ Y)
    {x₀ : Y} (hx₀ : ‖x₀‖ = 1) (hd1 : d1F Y x₀ x₀ = 1) (O : OscData x₀)
    {J₁ J₂ J₃ : Y →L[ℝ] Y}
    (hJ₁ : J₁ ∈ isotropySet (ZSet Y) x₀)
    (hJ₂ : J₂ ∈ isotropySet (ZSet Y) x₀)
    (hJ₃ : J₃ ∈ isotropySet (ZSet Y) x₀)
    (hJ₃_ne : J₃ ≠ 0)
    (hbr₁₂ : opBracket J₁ J₂ = J₃) (hbr₂₃ : opBracket J₂ J₃ = J₁) (hbr₃₁ : opBracket J₃ J₁ = J₂)
    (hno_int : ∀ k : ℕ, 1 ≤ k →
      casimirSubspace ((2 : ℝ) • O.skewPart hd1 J₁) ((2 : ℝ) • O.skewPart hd1 J₂)
        ((2 : ℝ) • O.skewPart hd1 J₃) (2 * k) = ⊥)
    (hL6 : BoundedBelowDimStatement.{u})
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hSinclair : SinclairSpectralRadius.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hPW_su2 : PeterWeylSU2CasimirDensity.{u}) :
    ∃ (g₀ : Y ≃ₗᵢ[ℝ] Y) (hg2 : ∀ y, g₀ (g₀ y) = y),
      g₀ ≠ 1 ∧ (g₀ : Y →L[ℝ] Y) ≠ -1 ∧
      ¬ Module.Finite ℝ (invNegSubspace g₀) ∧
      ¬ IsIsometricToHilbert ℝ (invNegSubspace g₀) ∧
      (∃ Λ' : ℝ, 1 ≤ Λ' ∧ IsLipschitzTransitive (invNegSubspace g₀) Λ') ∧
      J₁ ∈ invIdealNeg g₀ ∧ J₂ ∈ invIdealNeg g₀ ∧ J₃ ∈ invIdealNeg g₀ ∧
      let q₁ : invNegSubspace g₀ →L[ℝ] invNegSubspace g₀ := (2 : ℝ) • invRestrictNeg g₀ hg2 J₁
      let q₂ : invNegSubspace g₀ →L[ℝ] invNegSubspace g₀ := (2 : ℝ) • invRestrictNeg g₀ hg2 J₂
      let q₃ : invNegSubspace g₀ →L[ℝ] invNegSubspace g₀ := (2 : ℝ) • invRestrictNeg g₀ hg2 J₃
      q₁ * q₁ = -1 ∧ q₂ * q₂ = -1 ∧ q₃ * q₃ = -1 ∧
      q₁ * q₂ = q₃ ∧ q₂ * q₃ = q₁ ∧ q₃ * q₁ = q₂ := by
  have hF : ContDiffOn ℝ ⊤ (halfSq Y) {y : Y | y ≠ 0} := contDiffOn_halfSq hΛ hLT hLTAnalytic
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  have hdim : 1 < Module.rank ℝ Y := by
    by_contra hle; push Not at hle
    apply hInf
    have : FiniteDimensional ℝ Y := finite_of_rank_le_one hle
    infer_instance
  -- Build `j_a := 2 • O.skewPart hd1 J_a` on `O.HV`, satisfying `IsSU2Triple j₁ j₂ j₃`!
  set j₁ : O.HV →L[ℝ] O.HV := (2 : ℝ) • O.skewPart hd1 J₁
  set j₂ : O.HV →L[ℝ] O.HV := (2 : ℝ) • O.skewPart hd1 J₂
  set j₃ : O.HV →L[ℝ] O.HV := (2 : ℝ) • O.skewPart hd1 J₃
  have hskew_br : ∀ (A B : Y →L[ℝ] Y), A ∈ isotropySet (ZSet Y) x₀ → B ∈ isotropySet (ZSet Y) x₀ →
      O.skewPart hd1 (opBracket A B) = opBracket (O.skewPart hd1 A) (O.skewPart hd1 B) := by
    intro A B hA hB
    have hskA : O.skewPart hd1 A = O.blockA hd1 A := by
      dsimp [OscData.skewPart]; rw [hA.2, map_zero, oscData_C_zero O, smul_zero, add_zero]
    have hskB : O.skewPart hd1 B = O.blockA hd1 B := by
      dsimp [OscData.skewPart]; rw [hB.2, map_zero, oscData_C_zero O, smul_zero, add_zero]
    have hABx : opBracket A B x₀ = 0 := by change A (B x₀) - B (A x₀) = 0; simp [hA.2, hB.2]
    have hskAB : O.skewPart hd1 (opBracket A B) = O.blockA hd1 (opBracket A B) := by
      dsimp [OscData.skewPart]; rw [hABx, map_zero, oscData_C_zero O, smul_zero, add_zero]
    rw [hskA, hskB, hskAB]
    apply ContinuousLinearMap.ext; intro a
    have hA_act : ∀ v : O.HV, A (O.eV.symm v).1 = (O.eV.symm (O.blockA hd1 A v)).1 := fun v => by
      have h := O.apply_skew_decomp hLT hF hx₀0 hd1 hA.1 v
      rwa [hA.2, map_zero, inner_zero_left, neg_zero, zero_smul, zero_add] at h
    have hB_act : ∀ v : O.HV, B (O.eV.symm v).1 = (O.eV.symm (O.blockA hd1 B v)).1 := fun v => by
      have h := O.apply_skew_decomp hLT hF hx₀0 hd1 hB.1 v
      rwa [hB.2, map_zero, inner_zero_left, neg_zero, zero_smul, zero_add] at h
    change O.projV hd1 (A (B (O.eV.symm a).1) - B (A (O.eV.symm a).1)) =
      O.blockA hd1 A (O.blockA hd1 B a) - O.blockA hd1 B (O.blockA hd1 A a)
    rw [hB_act a, hA_act (O.blockA hd1 B a), hA_act a, hB_act (O.blockA hd1 A a), map_sub,
      O.projV_symm hd1, O.projV_symm hd1]
  have htrip : IsSU2Triple j₁ j₂ j₃ :=
    { skew₁ := by dsimp [j₁]; rw [map_smul, O.skewPart_isSkewAdjoint hLT hF hx₀0 hd1 hJ₁.1, smul_neg]
      skew₂ := by dsimp [j₂]; rw [map_smul, O.skewPart_isSkewAdjoint hLT hF hx₀0 hd1 hJ₂.1, smul_neg]
      skew₃ := by dsimp [j₃]; rw [map_smul, O.skewPart_isSkewAdjoint hLT hF hx₀0 hd1 hJ₃.1, smul_neg]
      br₁₂ := by
        dsimp [j₁, j₂, j₃]; unfold opBracket
        rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_sub, smul_smul]
        change (2 * 2 : ℝ) • opBracket (O.skewPart hd1 J₁) (O.skewPart hd1 J₂) = _
        rw [← hskew_br J₁ J₂ hJ₁ hJ₂, hbr₁₂, smul_smul]
      br₂₃ := by
        dsimp [j₁, j₂, j₃]; unfold opBracket
        rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_sub, smul_smul]
        change (2 * 2 : ℝ) • opBracket (O.skewPart hd1 J₂) (O.skewPart hd1 J₃) = _
        rw [← hskew_br J₂ J₃ hJ₂ hJ₃, hbr₂₃, smul_smul]
      br₃₁ := by
        dsimp [j₁, j₂, j₃]; unfold opBracket
        rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_sub, smul_smul]
        change (2 * 2 : ℝ) • opBracket (O.skewPart hd1 J₃) (O.skewPart hd1 J₁) = _
        rw [← hskew_br J₃ J₁ hJ₃ hJ₁, hbr₃₁, smul_smul] }
  -- Intertwining of `exp(t • J₃)` with `exp((t / 2) • j₃)` on `O.HV`!
  have hexp_J3 : ∀ (t : ℝ) (a : O.HV),
      NormedSpace.exp (t • J₃) (O.eV.symm a).1 =
        (O.eV.symm (NormedSpace.exp ((t / 2) • j₃) a)).1 := by
    intro t a
    let ιV : O.HV →L[ℝ] Y :=
      (LinearMap.ker (d1F Y x₀ : Y →ₗ[ℝ] ℝ)).subtypeL.comp O.eV.symm.toContinuousLinearMap
    have hact : ∀ v : O.HV, ιV (((t / 2) • j₃) v) = (t • J₃) (ιV v) := fun v => by
      have hsk : O.skewPart hd1 J₃ = O.blockA hd1 J₃ := by
        dsimp [OscData.skewPart]; rw [hJ₃.2, map_zero, oscData_C_zero O, smul_zero, add_zero]
      have hdec := O.apply_skew_decomp hLT hF hx₀0 hd1 hJ₃.1 v
      rw [hJ₃.2, map_zero, inner_zero_left, neg_zero, zero_smul, zero_add, ← hsk] at hdec
      change (O.eV.symm ((t / 2) • ((2 : ℝ) • O.skewPart hd1 J₃ v))).1 = t • J₃ (O.eV.symm v).1
      rw [smul_smul, show (t / 2) * 2 = t by ring, map_smul, Submodule.coe_smul_of_tower, hdec]
    exact (exp_intertwine_clm ιV hact a).symm
  have hexp_J3_x₀ : ∀ t : ℝ, NormedSpace.exp (t • J₃) x₀ = x₀ := fun t => by
    have hpow : ∀ n : ℕ, 1 ≤ n → ((t • J₃) ^ n) x₀ = 0 := fun n hn => by
      cases n with
      | zero => omega
      | succ n =>
        rw [pow_succ, mul_apply_eq_comp, smul_apply, hJ₃.2, smul_zero, map_zero]
    have hHas := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • J₃)).map
      (ContinuousLinearMap.apply ℝ Y x₀).toAddMonoidHom
      (ContinuousLinearMap.apply ℝ Y x₀).continuous
    have h0 : HasSum (fun n : ℕ => if n = 0 then x₀ else 0) x₀ := hasSum_ite_eq 0 x₀
    refine hHas.unique (h0.congr_fun fun n => ?_)
    cases n with
    | zero => simp [NormedSpace.expSeries_apply_eq]
    | succ n => simp [NormedSpace.expSeries_apply_eq, hpow (n + 1) (Nat.succ_pos n)]
  -- Define `g₀ := expIso (2π • J₃)` (isometric involution fixing `x₀`).
  have h2pi_skew : IsExpSkewHermitian ((2 * Real.pi) • J₃) :=
    (isNormClosedLieSubalgebra_ZSet hLumer).2.2.2.1 (2 * Real.pi) J₃ hJ₃.1
  let g₀ : Y ≃ₗᵢ[ℝ] Y := expIso h2pi_skew
  have hg2 : ∀ y : Y, g₀ (g₀ y) = y := by
    intro y
    change NormedSpace.exp ((2 * Real.pi) • J₃) (NormedSpace.exp ((2 * Real.pi) • J₃) y) = y
    rw [← mul_apply_eq_comp, ← exp_add_of_commute_clm (Commute.refl _),
      ← add_smul, show 2 * Real.pi + 2 * Real.pi = 4 * Real.pi by ring]
    have hy : y = d1F Y x₀ y • x₀ + (O.eV.symm (O.projV hd1 y)).1 := by
      rw [O.coe_symm_projV hd1]; abel
    conv_lhs => rw [hy]
    rw [map_add, map_smul, hexp_J3_x₀, hexp_J3,
      show 4 * Real.pi / 2 = 2 * Real.pi by ring,
      su2_exp_two_pi_eq_one hSpecProj hPW_su2 htrip, one_apply_eq_self, ← hy]
  -- `g₀ ≠ -1` (since `g₀ x₀ = x₀ ≠ -x₀`) and `g₀ ≠ 1` (since `J₃ ≠ 0` and no even positive spin occurs!).
  have hg_ne_neg : (g₀ : Y →L[ℝ] Y) ≠ -1 := by
    intro hneg
    have h1 := DFunLike.congr_fun hneg x₀
    change g₀ x₀ = -x₀ at h1
    have hx_fix : g₀ x₀ = x₀ := hexp_J3_x₀ (2 * Real.pi)
    rw [hx_fix] at h1
    have h2 : (2 : ℝ) • x₀ = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h1
    exact hx₀0 ((smul_eq_zero.1 h2).resolve_left (by norm_num))
  have hg_ne_id : g₀ ≠ 1 := by
    intro hid
    have hexp_pi_1 : NormedSpace.exp (Real.pi • j₃) = 1 := by
      apply ContinuousLinearMap.ext; intro a
      apply O.eV.symm.injective; apply Subtype.ext
      have h1 := hexp_J3 (2 * Real.pi) a
      rw [show 2 * Real.pi / 2 = Real.pi by ring] at h1
      have h2 : NormedSpace.exp ((2 * Real.pi) • J₃) (O.eV.symm a).1 = (O.eV.symm a).1 := by
        change g₀ (O.eV.symm a).1 = (O.eV.symm a).1; rw [hid]; rfl
      rw [h2] at h1; exact h1.symm
    -- Every `casimirSubspace j₁ j₂ j₃ m` with `m ≥ 1` is `⊥`: even by `hno_int`, odd by `exp(π j₃) = 1`!
    have hcas_le : (⨆ m : ℕ, casimirSubspace j₁ j₂ j₃ m) ≤ casimirSubspace j₁ j₂ j₃ 0 := by
      refine iSup_le fun m v hv => ?_
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · by_cases hr0 : r = 0
        · subst hr0; simpa using hv
        · rw [← two_mul, hno_int r (by omega)] at hv
          rw [(Submodule.mem_bot ℝ).1 hv]; exact Submodule.zero_mem _
      · have hpar := su2_exp_pi_on_casimir hSpecProj htrip (2 * r + 1) hv
        rw [hexp_pi_1, one_apply_eq_self, pow_succ, pow_mul, neg_one_sq, one_pow,
          one_mul, neg_one_smul] at hpar
        have hv0 : v = 0 := by
          have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 hpar
          exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
        rw [hv0]; exact Submodule.zero_mem _
    have hdense := hPW_su2 O.HV j₁ j₂ j₃ htrip.skew₁ htrip.skew₂ htrip.skew₃ htrip.br₁₂ htrip.br₂₃ htrip.br₃₁
    have htop : casimirSubspace j₁ j₂ j₃ 0 = ⊤ := by
      rw [eq_top_iff, ← hdense]
      exact Submodule.topologicalClosure_minimal _ hcas_le (isClosed_casimirSubspace j₁ j₂ j₃ 0)
    -- Hence `Ω = 0`, forcing `j₃ = 0` and `J₃ = 0`, contradicting `hJ₃_ne`!
    have hj3_0 : j₃ = 0 := by
      apply ContinuousLinearMap.ext; intro a
      have ha : a ∈ casimirSubspace j₁ j₂ j₃ 0 := htop ▸ Submodule.mem_top
      have hΩ : su2Casimir j₁ j₂ j₃ a = 0 := by simpa [casimirSubspace] using ha
      have hsq : ‖j₁ a‖ ^ 2 + ‖j₂ a‖ ^ 2 + ‖j₃ a‖ ^ 2 = 0 := by
        have h1 := htrip.casimir_inner_self a
        rw [hΩ, inner_zero_left] at h1; exact h1.symm
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖j₁ a‖, sq_nonneg ‖j₂ a‖, sq_nonneg ‖j₃ a‖]))
    apply hJ₃_ne
    apply ContinuousLinearMap.ext; intro y
    have hy : y = d1F Y x₀ y • x₀ + (O.eV.symm (O.projV hd1 y)).1 := by rw [O.coe_symm_projV hd1]; abel
    have hsk0 : O.skewPart hd1 J₃ = 0 := (smul_eq_zero.1 hj3_0).resolve_left (by norm_num)
    have hact : J₃ (O.eV.symm (O.projV hd1 y)).1 = 0 := by
      have hdec := O.apply_skew_decomp hLT hF hx₀0 hd1 hJ₃.1 (O.projV hd1 y)
      have hsk : O.skewPart hd1 J₃ = O.blockA hd1 J₃ := by
        dsimp [OscData.skewPart]; rw [hJ₃.2, map_zero, oscData_C_zero O, smul_zero, add_zero]
      rw [hJ₃.2, map_zero, inner_zero_left, neg_zero, zero_smul, zero_add, ← hsk, hsk0] at hdec
      simpa using hdec
    rw [hy, map_add, map_smul, hJ₃.2, smul_zero, zero_add, hact]; rfl
  -- By `W2BInvolutionIdeals` (Theorem A4.1 + A5.3), `invNegSubspace g₀` is infinite-dimensional,
  -- non-Euclidean and `Λ′`-LT for some `Λ′ ≥ 1`. We also show membership of the generators in `I_-(g₀)`.
  have : UniformConvexSpace Y := uniformConvexSpace_of_lt hΛ hLT hUC
  have : CompleteSpace (invNegSubspace g₀) := (isClosed_invNegSubspace g₀).completeSpace_coe
  obtain ⟨_, hInfNeg⟩ := involution_eigenspaces_infinite hdim hΛ hLT hNonEuc g₀ hg2
    hg_ne_id hg_ne_neg hUC hLTAnalytic hLumer hBCH hAuerbach
  have hdimNeg : 1 < Module.rank ℝ (invNegSubspace g₀) := by
    by_contra hle; push Not at hle
    exact hInfNeg (finite_of_rank_le_one hle)
  have hrange_neg : LinearMap.range (invProjNeg g₀ : Y →ₗ[ℝ] Y) = invNegSubspace g₀ := by
    ext y; simp [invProjNeg, mem_invNegSubspace_iff, LinearMap.mem_range]; constructor
    · rintro ⟨w, rfl⟩; simp only [map_smul, map_sub, hg2]; rw [← smul_neg, neg_sub]
    · intro hy; refine ⟨y, ?_⟩; rw [hy, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  have hLTNeg : ∃ Λ' : ℝ, 1 ≤ Λ' ∧ IsLipschitzTransitive (invNegSubspace g₀) Λ' := by
    obtain ⟨Λ', hΛ', hLT'⟩ := lt_range_of_norm_one_proj hΛ hLT (invProjNeg_idem hg2)
      (norm_invProjNeg_le g₀) (hrange_neg.symm ▸ hdimNeg) hUC hLumer hBCH
    refine ⟨Λ', hΛ', fun x y hx hy => ?_⟩
    obtain ⟨T, hTx, hTn⟩ := hLT' ⟨x.1, hrange_neg.symm ▸ x.2⟩ ⟨y.1, hrange_neg.symm ▸ y.2⟩ hx hy
    let eR : invNegSubspace g₀ ≃ₗᵢ[ℝ] LinearMap.range (invProjNeg g₀ : Y →ₗ[ℝ] Y) :=
      { toFun := fun v => ⟨v.1, hrange_neg.symm ▸ v.2⟩
        invFun := fun v => ⟨v.1, hrange_neg ▸ v.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, norm_map' := fun _ => rfl }
    refine ⟨eR.trans (T.trans eR.symm), by ext; exact congrArg (fun v => v.1) hTx, ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    change ‖(T ⟨z.1, hrange_neg.symm ▸ z.2⟩).1 - z.1‖ ≤ Λ' * ‖x - y‖ * ‖z‖
    have h1 := ((T : LinearMap.range (invProjNeg g₀ : Y →ₗ[ℝ] Y) →L[ℝ]
      LinearMap.range (invProjNeg g₀ : Y →ₗ[ℝ] Y)) - 1).le_opNorm ⟨z.1, hrange_neg.symm ▸ z.2⟩
    exact h1.trans (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
  have hNonEucNeg : ¬ IsIsometricToHilbert ℝ (invNegSubspace g₀) := fun hH =>
    hNonEuc (euclidean_of_involution_euclidean_summand hdim hΛ hLT g₀ hg2 hg_ne_id hg_ne_neg
      hUC hLTAnalytic hLumer hBCH hAuerbach hSpecProj (Or.inr hH))
  -- Check `J₁, J₂, J₃ ∈ invIdealNeg g₀`: each commutes with `g₀` and vanishes on `invPosSubspace g₀`!
  have hJa_ideal : J₁ ∈ invIdealNeg g₀ ∧ J₂ ∈ invIdealNeg g₀ ∧ J₃ ∈ invIdealNeg g₀ := by
    -- On `O.HV`, `g₀` acts as `exp(π j₃)`, which acts as `+1` on `ker Ω` and `-1` on all odd Casimir subspaces!
    -- Since `j_a` preserves every `casimirSubspace` (as `Ω * j_a = j_a * Ω`), `j_a` commutes with `exp(π j₃)`
    -- and vanishes on `casimirSubspace 0 = ker Ω` (because `‖j₁ v‖² + ‖j₂ v‖² + ‖j₃ v‖² = ⟪Ω v, v⟫ = 0`)!
    have hcomm_and_zero : ∀ (Ja : Y →L[ℝ] Y) (ja : O.HV →L[ℝ] O.HV),
        Ja ∈ isotropySet (ZSet Y) x₀ → ja = (2 : ℝ) • O.skewPart hd1 Ja →
        su2Casimir j₁ j₂ j₃ * ja = ja * su2Casimir j₁ j₂ j₃ →
        (∀ v : O.HV, su2Casimir j₁ j₂ j₃ v = 0 → ja v = 0) →
        Ja ∈ invIdealNeg g₀ := by
      intro Ja ja hJa hja hcommΩ hker0
      have hcomm_exp : ja * NormedSpace.exp (Real.pi • j₃) = NormedSpace.exp (Real.pi • j₃) * ja := by
        have hdense := hPW_su2 O.HV j₁ j₂ j₃ htrip.skew₁ htrip.skew₂ htrip.skew₃ htrip.br₁₂ htrip.br₂₃ htrip.br₃₁
        let kerC : Submodule ℝ O.HV :=
          LinearMap.ker ((ja * NormedSpace.exp (Real.pi • j₃) - NormedSpace.exp (Real.pi • j₃) * ja : O.HV →L[ℝ] O.HV) : O.HV →ₗ[ℝ] O.HV)
        have hle : (⨆ m : ℕ, casimirSubspace j₁ j₂ j₃ m) ≤ kerC := by
          refine iSup_le fun m v hv => ?_
          have hjav : ja v ∈ casimirSubspace j₁ j₂ j₃ m := by
            have hv' : su2Casimir j₁ j₂ j₃ v = ((m : ℝ) * ((m : ℝ) + 2)) • v := sub_eq_zero.1 hv
            change su2Casimir j₁ j₂ j₃ (ja v) - ((m : ℝ) * ((m : ℝ) + 2)) • ja v = 0
            rw [← mul_apply_eq_comp, hcommΩ, mul_apply_eq_comp,
              hv', map_smul, sub_self]
          change ja (NormedSpace.exp (Real.pi • j₃) v) - NormedSpace.exp (Real.pi • j₃) (ja v) = 0
          rw [su2_exp_pi_on_casimir hSpecProj htrip m hv, map_smul,
            su2_exp_pi_on_casimir hSpecProj htrip m hjav, sub_self]
        have htop : kerC = ⊤ := by
          rw [eq_top_iff, ← hdense]
          exact Submodule.topologicalClosure_minimal _ hle (ContinuousLinearMap.isClosed_ker _)
        apply ContinuousLinearMap.ext; intro v
        exact sub_eq_zero.1 (show v ∈ kerC from htop ▸ Submodule.mem_top)
      have hzero_pos : ∀ a : O.HV, NormedSpace.exp (Real.pi • j₃) a = a → ja a = 0 := by
        intro a ha
        -- `a` is orthogonal to every odd `casimirSubspace`, hence `ja a` is orthogonal to every `casimirSubspace`?
        -- Even simpler: `a ∈ ker(exp(π j₃) - 1) = casimirSubspace 0`!
        have ha_mem : a ∈ casimirSubspace j₁ j₂ j₃ 0 := by
          -- Wait: since `∀ k ≥ 1, casimirSubspace (2k) = ⊥`, `Eeven = casimirSubspace 0`!
          -- And `exp(π j₃) a = a` means `a` is orthogonal to every odd `casimirSubspace (2k + 1)`!
          -- Let `u := a - proj_{W0} a`; then `u` is orthogonal to `W0`, to every `W_{2k}` (`= ⊥`), and to every `W_{2k+1}`!
          let W0 := casimirSubspace j₁ j₂ j₃ 0
          have : CompleteSpace W0 := (isClosed_casimirSubspace j₁ j₂ j₃ 0).completeSpace_coe
          let u₁ : O.HV := W0.starProjection a
          let u₂ : O.HV := a - u₁
          have hu₁_fix : NormedSpace.exp (Real.pi • j₃) u₁ = u₁ := by
            have h := su2_exp_pi_on_casimir hSpecProj htrip 0 (Submodule.starProjection_apply_mem W0 a)
            simpa using h
          have hu₂_fix : NormedSpace.exp (Real.pi • j₃) u₂ = u₂ := by
            dsimp [u₂]; rw [map_sub, ha, hu₁_fix]
          have hexp_orth : ∀ u w : O.HV,
              ⟪NormedSpace.exp (Real.pi • j₃) u, NormedSpace.exp (Real.pi • j₃) w⟫_ℝ = ⟪u, w⟫_ℝ := by
            intro u w
            have h1 : NormedSpace.exp ((2 * Real.pi) • J₃) (O.eV.symm u).1 = (O.eV.symm (NormedSpace.exp (Real.pi • j₃) u)).1 := by
              simpa [show 2 * Real.pi / 2 = Real.pi by ring] using hexp_J3 (2 * Real.pi) u
            have h2 : NormedSpace.exp ((2 * Real.pi) • J₃) (O.eV.symm w).1 = (O.eV.symm (NormedSpace.exp (Real.pi • j₃) w)).1 := by
              simpa [show 2 * Real.pi / 2 = Real.pi by ring] using hexp_J3 (2 * Real.pi) w
            have h3 := O.inner_eV (O.eV.symm (NormedSpace.exp (Real.pi • j₃) u)) (O.eV.symm (NormedSpace.exp (Real.pi • j₃) w))
            rw [O.eV.apply_symm_apply, O.eV.apply_symm_apply, ← h1, ← h2] at h3
            have h4 : d2F Y x₀ (NormedSpace.exp ((2 * Real.pi) • J₃) (O.eV.symm u).1)
                (NormedSpace.exp ((2 * Real.pi) • J₃) (O.eV.symm w).1) =
                d2F Y x₀ (O.eV.symm u).1 (O.eV.symm w).1 := by
              have h4' := d2F_iso hF g₀ hx₀0 (O.eV.symm u).1 (O.eV.symm w).1
              have hgx : g₀ x₀ = x₀ := hexp_J3_x₀ (2 * Real.pi)
              rw [hgx] at h4'; exact h4'
            rw [h3, h4, ← O.inner_eV (O.eV.symm u) (O.eV.symm w), O.eV.apply_symm_apply, O.eV.apply_symm_apply]
          have hu₂_orth : ∀ m : ℕ, ∀ w ∈ casimirSubspace j₁ j₂ j₃ m, ⟪u₂, w⟫_ℝ = 0 := by
            intro m w hw
            rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · by_cases hr0 : r = 0
              · subst hr0; simp only [add_zero] at hw
                have hsub : u₂ ∈ W0ᗮ := Submodule.sub_starProjection_mem_orthogonal a
                have h1 := (Submodule.mem_orthogonal W0 u₂).1 hsub w hw
                rwa [real_inner_comm] at h1
              · rw [← two_mul, hno_int r (by omega)] at hw
                rw [(Submodule.mem_bot ℝ).1 hw, inner_zero_right]
            · have hw_neg : NormedSpace.exp (Real.pi • j₃) w = -w := by
                rw [su2_exp_pi_on_casimir hSpecProj htrip (2 * r + 1) hw, pow_succ, pow_mul, neg_one_sq,
                  one_pow, one_mul, neg_one_smul]
              have h3 := hexp_orth u₂ w
              rw [hu₂_fix, hw_neg, inner_neg_right] at h3; linarith
          have hdense := hPW_su2 O.HV j₁ j₂ j₃ htrip.skew₁ htrip.skew₂ htrip.skew₃ htrip.br₁₂ htrip.br₂₃ htrip.br₃₁
          let orthS : Submodule ℝ O.HV :=
            LinearMap.ker ((InnerProductSpace.toDual ℝ O.HV u₂ : O.HV →L[ℝ] ℝ) : O.HV →ₗ[ℝ] ℝ)
          have htop_o : orthS = ⊤ := by
            rw [eq_top_iff, ← hdense]
            exact Submodule.topologicalClosure_minimal _ (iSup_le fun m w hw => hu₂_orth m w hw)
              (ContinuousLinearMap.isClosed_ker _)
          have hu₂0 : u₂ = 0 := inner_self_eq_zero.1 (show u₂ ∈ orthS from htop_o ▸ Submodule.mem_top)
          rw [sub_eq_zero.1 hu₂0]; exact Submodule.starProjection_apply_mem W0 a
        exact hker0 a (by simpa [casimirSubspace] using ha_mem)
      have hJa_act : ∀ v : O.HV, Ja (O.eV.symm v).1 = (O.eV.symm ((1 / 2 : ℝ) • ja v)).1 := fun v => by
        have hsk : O.skewPart hd1 Ja = O.blockA hd1 Ja := by
          dsimp [OscData.skewPart]; rw [hJa.2, map_zero, oscData_C_zero O, smul_zero, add_zero]
        have hdec := O.apply_skew_decomp hLT hF hx₀0 hd1 hJa.1 v
        rw [hJa.2, map_zero, inner_zero_left, neg_zero, zero_smul, zero_add, ← hsk] at hdec
        rw [hja, smul_apply, smul_smul]; norm_num; exact hdec
      refine ⟨⟨hJa.1, ?_⟩, ?_⟩
      · apply ContinuousLinearMap.ext; intro y
        have hy : y = d1F Y x₀ y • x₀ + (O.eV.symm (O.projV hd1 y)).1 := by rw [O.coe_symm_projV hd1]; abel
        conv_lhs => rw [hy]
        conv_rhs => rw [hy]
        change g₀ (Ja _) = Ja (g₀ _)
        have hgx : g₀ x₀ = x₀ := hexp_J3_x₀ (2 * Real.pi)
        have hg_v : ∀ v : O.HV, g₀ (O.eV.symm v).1 = (O.eV.symm (NormedSpace.exp (Real.pi • j₃) v)).1 := fun v => by
          simpa [g₀, show 2 * Real.pi / 2 = Real.pi by ring] using hexp_J3 (2 * Real.pi) v
        simp only [map_add, map_smul, hJa.2, hgx, smul_zero, zero_add, hJa_act, hg_v]
        have hc := DFunLike.congr_fun hcomm_exp (O.projV hd1 y)
        change ja (NormedSpace.exp (Real.pi • j₃) (O.projV hd1 y)) =
          NormedSpace.exp (Real.pi • j₃) (ja (O.projV hd1 y)) at hc
        rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, map_smul, hg_v, ← hc]
      · intro y hy
        have hy_dec : y = d1F Y x₀ y • x₀ + (O.eV.symm (O.projV hd1 y)).1 := by rw [O.coe_symm_projV hd1]; abel
        have hgy : g₀ y = y := (mem_invPosSubspace_iff g₀ y).1 hy
        have ha_fix : NormedSpace.exp (Real.pi • j₃) (O.projV hd1 y) = O.projV hd1 y := by
          apply O.eV.symm.injective; apply Subtype.ext
          have h1 : g₀ (O.eV.symm (O.projV hd1 y)).1 = (O.eV.symm (O.projV hd1 y)).1 := by
            have hgx : g₀ x₀ = x₀ := hexp_J3_x₀ (2 * Real.pi)
            have h2 : g₀ (d1F Y x₀ y • x₀ + (O.eV.symm (O.projV hd1 y)).1) =
                d1F Y x₀ y • x₀ + (O.eV.symm (O.projV hd1 y)).1 := by rw [← hy_dec]; exact hgy
            rw [map_add, map_smul, hgx] at h2
            exact add_left_cancel h2
          have hg_v : g₀ (O.eV.symm (O.projV hd1 y)).1 =
              (O.eV.symm (NormedSpace.exp (Real.pi • j₃) (O.projV hd1 y))).1 := by
            simpa [g₀, show 2 * Real.pi / 2 = Real.pi by ring] using hexp_J3 (2 * Real.pi) (O.projV hd1 y)
          rw [← hg_v, h1]
        rw [hy_dec, map_add, map_smul, hJa.2, smul_zero, zero_add, hJa_act, hzero_pos _ ha_fix,
          smul_zero, map_zero]; rfl
    have hkerΩ : ∀ v : O.HV, su2Casimir j₁ j₂ j₃ v = 0 → j₁ v = 0 ∧ j₂ v = 0 ∧ j₃ v = 0 := fun v hΩ => by
      have hsq : ‖j₁ v‖ ^ 2 + ‖j₂ v‖ ^ 2 + ‖j₃ v‖ ^ 2 = 0 := by
        have h1 := htrip.casimir_inner_self v
        rw [hΩ, inner_zero_left] at h1; exact h1.symm
      exact ⟨norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖j₁ v‖, sq_nonneg ‖j₂ v‖, sq_nonneg ‖j₃ v‖])),
             norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖j₁ v‖, sq_nonneg ‖j₂ v‖, sq_nonneg ‖j₃ v‖])),
             norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖j₁ v‖, sq_nonneg ‖j₂ v‖, sq_nonneg ‖j₃ v‖]))⟩
    exact ⟨hcomm_and_zero J₁ j₁ hJ₁ rfl htrip.casimir_comm₁ (fun v hv => (hkerΩ v hv).1),
           hcomm_and_zero J₂ j₂ hJ₂ rfl htrip.casimir_comm₂ (fun v hv => (hkerΩ v hv).2.1),
           hcomm_and_zero J₃ j₃ hJ₃ rfl htrip.casimir_comm₃ (fun v hv => (hkerΩ v hv).2.2)⟩
  -- **Eliminate every odd spin `2k + 1 ≥ 3` (`k ≥ 1`) via `su2_half_int_nmax_gap` + `su2_automorphism_is_orthogonal`!**
  have hno_high_odd : ∀ k : ℕ, 1 ≤ k → casimirSubspace j₁ j₂ j₃ (2 * k + 1) = ⊥ := by
    by_contra hhas; push Not at hhas
    -- Find the maximum `k ≥ 1` with `casimirSubspace j₁ j₂ j₃ (2 * k + 1) ≠ ⊥` (bounded by `‖Ω‖`)!
    have hbdd_k : ∀ k : ℕ, casimirSubspace j₁ j₂ j₃ (2 * k + 1) ≠ ⊥ →
        (((2 * k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) + 2)) ≤ ‖su2Casimir j₁ j₂ j₃‖ := by
      intro k hk
      rw [Submodule.ne_bot_iff] at hk
      obtain ⟨v, hvW, hv0⟩ := hk
      have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have heig : su2Casimir j₁ j₂ j₃ v = (((2 * k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) + 2)) • v := sub_eq_zero.1 hvW
      have hle := (su2Casimir j₁ j₂ j₃).le_opNorm v
      rw [heig, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
      exact le_of_mul_le_mul_right hle hvp
    obtain ⟨N, hN⟩ := exists_nat_gt ‖su2Casimir j₁ j₂ j₃‖
    have hfin_k : ({k : ℕ | 1 ≤ k ∧ casimirSubspace j₁ j₂ j₃ (2 * k + 1) ≠ ⊥}).Finite := by
      refine (Set.finite_Iio N).subset fun k hk => ?_
      have h1 := hbdd_k k hk.2
      have h2 : (k : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) * (((2 * k + 1 : ℕ) : ℝ) + 2) := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact_mod_cast (by linarith : (k : ℝ) < (N : ℝ))
    have hne_k : ({k : ℕ | 1 ≤ k ∧ casimirSubspace j₁ j₂ j₃ (2 * k + 1) ≠ ⊥}).Nonempty := by
      obtain ⟨k, hk1, hk2⟩ := hhas; exact ⟨k, hk1, hk2⟩
    let kmax : ℕ := hfin_k.toFinset.max' (by rwa [Set.Finite.toFinset_nonempty])
    have hkmax_mem : 1 ≤ kmax ∧ casimirSubspace j₁ j₂ j₃ (2 * kmax + 1) ≠ ⊥ :=
      hfin_k.mem_toFinset.1 (Finset.max'_mem _ _)
    have hkmax_ge : ∀ k : ℕ, 1 ≤ k → casimirSubspace j₁ j₂ j₃ (2 * k + 1) ≠ ⊥ → k ≤ kmax :=
      fun k hk1 hk2 => Finset.le_max' _ k (hfin_k.mem_toFinset.2 ⟨hk1, hk2⟩)
    set mmax : ℕ := 2 * kmax + 1
    -- `I_-(g₀)` has dimension 3, spanned by `{J₁, J₂, J₃}`!
    have hJ_lin : LinearIndependent ℝ ![J₁, J₂, J₃] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : c 0 • J₁ + c 1 • J₂ + c 2 • J₃ = 0 := by simpa [Fin.sum_univ_three] using hc
      -- Bracket with `J₁, J₂, J₃` to kill coordinates!
      have hb1 : c 1 • J₃ - c 2 • J₂ = 0 := by
        have h := congrArg (opBracket J₁) h0
        have hbr0 : opBracket J₁ (c 0 • J₁ + c 1 • J₂ + c 2 • J₃) =
            c 1 • opBracket J₁ J₂ + c 2 • opBracket J₁ J₃ := by
          unfold opBracket; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
        have h13 : opBracket J₁ J₃ = -J₂ := by rw [← hbr₃₁]; unfold opBracket; abel
        rw [hbr0, hbr₁₂, h13, smul_neg, ← sub_eq_add_neg] at h; simpa [opBracket] using h
      have hb2 : c 2 • J₁ - c 0 • J₃ = 0 := by
        have h := congrArg (opBracket J₂) h0
        have hbr0 : opBracket J₂ (c 0 • J₁ + c 1 • J₂ + c 2 • J₃) =
            c 0 • opBracket J₂ J₁ + c 2 • opBracket J₂ J₃ := by
          unfold opBracket; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
        have h21 : opBracket J₂ J₁ = -J₃ := by rw [← hbr₁₂]; unfold opBracket; abel
        rw [hbr0, h21, hbr₂₃, smul_neg, add_comm, ← sub_eq_add_neg] at h; simpa [opBracket] using h
      have hb3 : c 1 • J₂ + c 2 • J₃ = 0 := by
        have h := congrArg (opBracket J₁) hb1
        have h13 : opBracket J₁ J₃ = -J₂ := by rw [← hbr₃₁]; unfold opBracket; abel
        have h1 : opBracket J₁ (c 1 • J₃ - c 2 • J₂) = -(c 1 • J₂ + c 2 • J₃) := by
          have hlin : opBracket J₁ (c 1 • J₃ - c 2 • J₂) =
              c 1 • opBracket J₁ J₃ - c 2 • opBracket J₁ J₂ := by
            unfold opBracket; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
          rw [hlin, h13, hbr₁₂, smul_neg]; abel
        rw [h1] at h
        have h0' : -(c 1 • J₂ + c 2 • J₃) = 0 := by simpa [opBracket] using h
        exact neg_eq_zero.1 h0'
      have hc0_J1 : c 0 • J₁ = 0 := by rw [add_assoc, hb3, add_zero] at h0; exact h0
      have hc1_J3 : c 1 • J₃ = 0 := by
        have hJ₁_ne : J₁ ≠ 0 := fun h => hJ₃_ne (by rw [← hbr₁₂, h]; simp [opBracket])
        have hc0 : c 0 = 0 := (smul_eq_zero.1 hc0_J1).resolve_right hJ₁_ne
        rw [hc0, zero_smul, sub_zero] at hb2
        have hc2 : c 2 = 0 := (smul_eq_zero.1 hb2).resolve_right hJ₁_ne
        rw [hc2, zero_smul, sub_zero] at hb1; exact hb1
      have hJ₁_ne : J₁ ≠ 0 := fun h => hJ₃_ne (by rw [← hbr₁₂, h]; simp [opBracket])
      have hc0 : c 0 = 0 := (smul_eq_zero.1 hc0_J1).resolve_right hJ₁_ne
      have hc1 : c 1 = 0 := (smul_eq_zero.1 hc1_J3).resolve_right hJ₃_ne
      rw [hc0, zero_smul, sub_zero] at hb2
      have hc2 : c 2 = 0 := (smul_eq_zero.1 hb2).resolve_right hJ₁_ne
      intro i; fin_cases i <;> assumption
    obtain ⟨hIfin, hIdim⟩ := involution_ideal_dim_neg hdim hΛ hLT hNonEuc g₀ hg2 hg_ne_id hg_ne_neg
      hUC hLTAnalytic hLumer hSinclair hBCH hAuerbach hSpecProj hL6
    let hI_lie : IsNormClosedLieSubalgebra (invIdealNeg g₀) :=
      isNormClosedLieSubalgebra_invIdealNeg g₀ hLumer
    have : Module.Finite ℝ (lieSubmodule (invIdealNeg g₀) hI_lie) := hIfin
    let eI : Fin 3 → lieSubmodule (invIdealNeg g₀) hI_lie :=
      ![⟨J₁, hJa_ideal.1⟩, ⟨J₂, hJa_ideal.2.1⟩, ⟨J₃, hJa_ideal.2.2⟩]
    have heI_lin : LinearIndependent ℝ eI := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      exact Fintype.linearIndependent_iff.1 hJ_lin c (by
        have h := congrArg Subtype.val hc
        simpa [eI, Fin.sum_univ_three] using h)
    have hcard_le : 3 ≤ Module.finrank ℝ (lieSubmodule (invIdealNeg g₀) hI_lie) := by
      simpa using heI_lin.fintype_card_le_finrank
    have hfin3 : Module.finrank ℝ (lieSubmodule (invIdealNeg g₀) hI_lie) = 3 := by
      rcases hIdim with h0 | ⟨h1, _⟩ | ⟨h3, _⟩ <;> omega
    have hspan_I : ∀ S ∈ invIdealNeg g₀, ∃ c : Fin 3 → ℝ, S = c 0 • J₁ + c 1 • J₂ + c 2 • J₃ := by
      intro S hS
      have htop : Submodule.span ℝ (Set.range eI) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card heI_lin, Fintype.card_fin, hfin3])
      have hmem : (⟨S, hS⟩ : lieSubmodule (invIdealNeg g₀) hI_lie) ∈ Submodule.span ℝ (Set.range eI) :=
        htop ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, by have := congrArg Subtype.val hc; simpa [eI, Fin.sum_univ_three] using this.symm⟩
    -- Pick a top-weight real vector `v_top ∈ casimirSubspace j₁ j₂ j₃ mmax` (`J₃² v_top = -(mmax/2)² v_top`)
    -- and the `𝒩_max`-gap vector `u ∈ casimirSubspace j₁ j₂ j₃ mmax` from `su2_half_int_nmax_gap`!
    obtain ⟨u, huW, hu_ne, hu_gap⟩ := su2_half_int_nmax_gap hSpecProj htrip hkmax_mem.1 hkmax_mem.2
    -- Build `v_top ∈ O.HV` with `v_top ≠ 0`, `v_top ∈ casimirSubspace j₁ j₂ j₃ mmax`, `j₃ * j₃ v_top = -(mmax : ℝ)^2 • v_top`!
    have hex_vtop : ∃ v_top : O.HV, v_top ∈ casimirSubspace j₁ j₂ j₃ mmax ∧ v_top ≠ 0 ∧
        (j₃ * j₃) v_top = -(((mmax : ℝ) ^ 2)) • v_top := by
      -- Walk `w` from `casimirSubspace mmax` up to weight `mmax` via `su2_weight_decomp_of_casimir`!
      let Wc : Submodule ℂ (Hc O.HV) :=
        LinearMap.ker ((Hc.opC (su2Casimir j₁ j₂ j₃) -
          (((mmax : ℝ) * ((mmax : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc O.HV →L[ℂ] Hc O.HV) : Hc O.HV →L[ℂ] Hc O.HV) :
          Hc O.HV →ₗ[ℂ] Hc O.HV)
      have : CompleteSpace Wc := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
      have hinv : ∀ op : O.HV →L[ℝ] O.HV, su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃ →
          ∀ z : Wc, (Complex.I • Hc.opC op) z.1 ∈ Wc := by
        intro op hop z
        change (Hc.opC (su2Casimir j₁ j₂ j₃) -
          (((mmax : ℝ) * ((mmax : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc O.HV →L[ℂ] Hc O.HV)) ((Complex.I • Hc.opC op) z.1) = 0
        have hcommC : Hc.opC (su2Casimir j₁ j₂ j₃) * Hc.opC op = Hc.opC op * Hc.opC (su2Casimir j₁ j₂ j₃) := by
          rw [← Hc.opC_mul, ← Hc.opC_mul, hop]
        have hz : Hc.opC (su2Casimir j₁ j₂ j₃) z.1 = (((mmax : ℝ) * ((mmax : ℝ) + 2) : ℝ) : ℂ) • z.1 := sub_eq_zero.1 z.2
        rw [sub_apply, smul_apply,
          smul_apply, one_apply_eq_self, map_smul]
        change Complex.I • ((Hc.opC (su2Casimir j₁ j₂ j₃) * Hc.opC op) z.1) - _ = 0
        rw [hcommC, mul_apply_eq_comp, hz, map_smul, smul_comm, sub_self]
      let mkA (op : O.HV →L[ℝ] O.HV) (hop : su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃) : Wc →L[ℂ] Wc :=
        ((Complex.I • Hc.opC op).comp Wc.subtypeL).codRestrict Wc (fun z => hinv op hop z)
      let A₁ := mkA j₁ htrip.casimir_comm₁; let A₂ := mkA j₂ htrip.casimir_comm₂; let A₃ := mkA j₃ htrip.casimir_comm₃
      have hA_adj : ∀ (op : O.HV →L[ℝ] O.HV) (hops : op† = -op)
          (hopc : su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃), (mkA op hopc)† = mkA op hopc := by
        intro op hops hopc
        apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪x.1, (Complex.I • Hc.opC op) y.1⟫_ℂ = ⟪(Complex.I • Hc.opC op) x.1, y.1⟫_ℂ
        have hadj : (Complex.I • Hc.opC op)† = Complex.I • Hc.opC op := by
          rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I, Hc.opC_adjoint, hops]
          apply ContinuousLinearMap.ext; intro z; apply Hc.ext <;> simp [Hc.opC, Hc.smul_def]
        rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
      have hbr : ∀ (a b c : O.HV →L[ℝ] O.HV)
          (ha : su2Casimir j₁ j₂ j₃ * a = a * su2Casimir j₁ j₂ j₃)
          (hb : su2Casimir j₁ j₂ j₃ * b = b * su2Casimir j₁ j₂ j₃)
          (hc : su2Casimir j₁ j₂ j₃ * c = c * su2Casimir j₁ j₂ j₃),
          opBracket a b = (2 : ℝ) • c →
          mkA a ha * mkA b hb - mkA b hb * mkA a ha = ((2 : ℂ) * Complex.I) • mkA c hc := by
        intro a b c ha hb hc hab
        have hfull : (Complex.I • Hc.opC a) * (Complex.I • Hc.opC b) -
            (Complex.I • Hc.opC b) * (Complex.I • Hc.opC a) =
            ((2 : ℂ) * Complex.I) • (Complex.I • Hc.opC c) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
          rw [← Hc.opC_mul, ← Hc.opC_mul]
          have : -Hc.opC (a * b) - -Hc.opC (b * a) = -Hc.opC (opBracket a b) := by
            apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [opBracket, Hc.opC] <;> abel
          rw [this, hab, Hc.opC_smul]
          have hc2 : (2 : ℂ) * Complex.I * Complex.I = -(2 : ℂ) := by
            calc (2 : ℂ) * Complex.I * Complex.I = 2 * (Complex.I * Complex.I) := by ring
              _ = -2 := by rw [Complex.I_mul_I]; ring
          rw [hc2, neg_smul]; rfl
        apply ContinuousLinearMap.ext; intro z; apply Subtype.ext; exact DFunLike.congr_fun hfull z.1
      have hCasWc : A₁ * A₁ + A₂ * A₂ + A₃ * A₃ = (((mmax : ℝ) * ((mmax : ℝ) + 2) : ℝ) : ℂ) • (1 : Wc →L[ℂ] Wc) := by
        have hfull : (Complex.I • Hc.opC j₁) * (Complex.I • Hc.opC j₁) +
            (Complex.I • Hc.opC j₂) * (Complex.I • Hc.opC j₂) +
            (Complex.I • Hc.opC j₃) * (Complex.I • Hc.opC j₃) = Hc.opC (su2Casimir j₁ j₂ j₃) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
          rw [← Hc.opC_mul, ← Hc.opC_mul, ← Hc.opC_mul]
          apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [su2Casimir, Hc.opC] <;> abel
        apply ContinuousLinearMap.ext; intro z; apply Subtype.ext
        exact (DFunLike.congr_fun hfull z.1).trans (sub_eq_zero.1 z.2)
      have hA₁ := hA_adj j₁ htrip.skew₁ htrip.casimir_comm₁
      have hA₂ := hA_adj j₂ htrip.skew₂ htrip.casimir_comm₂
      have hA₃ := hA_adj j₃ htrip.skew₃ htrip.casimir_comm₃
      have hbr₁₂_w := hbr j₁ j₂ j₃ htrip.casimir_comm₁ htrip.casimir_comm₂ htrip.casimir_comm₃ htrip.br₁₂
      have hbr₂₃_w := hbr j₂ j₃ j₁ htrip.casimir_comm₂ htrip.casimir_comm₃ htrip.casimir_comm₁ htrip.br₂₃
      have hbr₃₁_w := hbr j₃ j₁ j₂ htrip.casimir_comm₃ htrip.casimir_comm₁ htrip.casimir_comm₂ htrip.br₃₁
      obtain ⟨Q, -, hQsum, hQeig⟩ := su2_weight_decomp_of_casimir hSpecProj A₁ A₂ A₃
        hA₁ hA₂ hA₃ hbr₁₂_w hbr₂₃_w hbr₃₁_w mmax hCasWc
      let Ep : Wc →L[ℂ] Wc := A₁ + Complex.I • A₂
      let Em : Wc →L[ℂ] Wc := A₁ - Complex.I • A₂
      obtain ⟨_, hEm_adj, hA3_Ep, _, hEmEp, _⟩ :=
        su2_ladder_identities hA₁ hA₂ hbr₁₂_w hbr₂₃_w hbr₃₁_w hCasWc
      let z0 : Wc := ⟨⟨u, 0⟩, by
        have hv : su2Casimir j₁ j₂ j₃ u = ((mmax : ℝ) * ((mmax : ℝ) + 2)) • u := sub_eq_zero.1 huW
        change (Hc.opC (su2Casimir j₁ j₂ j₃) -
          (((mmax : ℝ) * ((mmax : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc O.HV →L[ℂ] Hc O.HV)) ⟨u, 0⟩ = 0
        apply Hc.ext
        · change su2Casimir j₁ j₂ j₃ u -
            ((((mmax : ℝ) * ((mmax : ℝ) + 2) : ℝ) : ℂ).re • u - (((mmax : ℝ) * ((mmax : ℝ) + 2) : ℝ) : ℂ).im • (0 : O.HV)) = 0
          simp [hv]
        · change su2Casimir j₁ j₂ j₃ 0 -
            ((((mmax : ℝ) * ((mmax : ℝ) + 2) : ℝ) : ℂ).im • u + (((mmax : ℝ) * ((mmax : ℝ) + 2) : ℝ) : ℂ).re • (0 : O.HV)) = 0
          simp⟩
      have hex_r : ∃ r : Fin (mmax + 1), Q r z0 ≠ 0 := by
        by_contra hall; push Not at hall
        have h1 := DFunLike.congr_fun hQsum z0
        simp only [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self, hall,
          Finset.sum_const_zero] at h1
        exact hu_ne (congrArg (fun z : Wc => z.1.re) h1.symm)
      obtain ⟨r, hr_ne⟩ := hex_r
      -- Raise `Q r z0` `r` times by `Ep` to reach top weight `mmax`!
      have hraise : ∀ (s : ℕ), s ≤ mmax → ∀ z : Wc, z ≠ 0 →
          A₃ z = ((((mmax : ℝ) - 2 * (s : ℝ)) : ℝ) : ℂ) • z →
          ∃ w : Wc, w ≠ 0 ∧ A₃ w = ((mmax : ℝ) : ℂ) • w := by
        intro s; induction s with
        | zero => intro _ z hz hAz; exact ⟨z, hz, by simpa using hAz⟩
        | succ s ih =>
          intro hs z hz hAz
          have h1 := DFunLike.congr_fun hA3_Ep z; change A₃ (Ep z) - Ep (A₃ z) = (2 : ℂ) • Ep z at h1
          have h2 : A₃ (Ep z) = ((((mmax : ℝ) - 2 * (s : ℝ)) : ℝ) : ℂ) • Ep z := by
            rw [eq_add_of_sub_eq h1, hAz, map_smul, ← add_smul]; congr 1; push_cast; ring
          have hne' : Ep z ≠ 0 := by
            intro h0; apply hz
            have hsq : ‖Ep z‖ ^ 2 = ((mmax : ℝ) * ((mmax : ℝ) + 2) - ((mmax : ℝ) - 2 * ((s + 1 : ℕ) : ℝ)) ^ 2 -
                2 * ((mmax : ℝ) - 2 * ((s + 1 : ℕ) : ℝ))) * ‖z‖ ^ 2 := by
              have ha : ‖Ep z‖ ^ 2 = RCLike.re ⟪(Em * Ep) z, z⟫_ℂ := by
                change _ = RCLike.re ⟪Em (Ep z), z⟫_ℂ
                rw [← ContinuousLinearMap.adjoint_inner_right, hEm_adj]
                exact (inner_self_eq_norm_sq (𝕜 := ℂ) (Ep z)).symm
              have hval : (Em * Ep) z =
                  (((mmax : ℝ) * ((mmax : ℝ) + 2) - ((mmax : ℝ) - 2 * ((s + 1 : ℕ) : ℝ)) ^ 2 -
                    2 * ((mmax : ℝ) - 2 * ((s + 1 : ℕ) : ℝ)) : ℝ) : ℂ) • z := by
                rw [hEmEp]
                change (((mmax : ℝ) * ((mmax : ℝ) + 2) : ℝ) : ℂ) • z - A₃ (A₃ z) - (2 : ℂ) • A₃ z = _
                rw [hAz, map_smul, hAz, smul_smul, smul_smul, ← sub_smul, ← sub_smul]
                congr 1; push_cast; ring
              rw [ha, hval, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
                Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ) z]
            rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
            have hpos : 0 < (mmax : ℝ) * ((mmax : ℝ) + 2) - ((mmax : ℝ) - 2 * ((s + 1 : ℕ) : ℝ)) ^ 2 -
                2 * ((mmax : ℝ) - 2 * ((s + 1 : ℕ) : ℝ)) := by
              have h1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
              have h2 : ((s + 1 : ℕ) : ℝ) ≤ (mmax : ℝ) := by exact_mod_cast hs
              nlinarith
            exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖z‖]))
          exact ih (by omega) (Ep z) hne' h2
      obtain ⟨wtop, hwtop_ne, hwtop_A3⟩ := hraise r (Nat.le_of_lt_succ r.2) (Q r z0) hr_ne (hQeig r z0)
      -- `(i • opC j₃)^2 wtop = mmax^2 • wtop` ⇒ `j₃^2 wtop.re = -mmax^2 • wtop.re` and `j₃^2 wtop.im = -mmax^2 • wtop.im`!
      have hsq_top : Hc.opC (j₃ * j₃) wtop.1 = ((-(mmax : ℝ) ^ 2 : ℝ) : ℂ) • wtop.1 := by
        have h1 : (Complex.I • Hc.opC j₃) ((Complex.I • Hc.opC j₃) wtop.1) =
            ((mmax : ℝ) : ℂ) • (((mmax : ℝ) : ℂ) • wtop.1) := by
          have ha : (Complex.I • Hc.opC j₃) wtop.1 = ((mmax : ℝ) : ℂ) • wtop.1 := congrArg Subtype.val hwtop_A3
          rw [ha, map_smul, ha]
        rw [← mul_apply_eq_comp, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
          neg_one_smul, ← Hc.opC_mul, smul_smul] at h1
        have h2 := congrArg Neg.neg h1
        simp only [neg_apply, neg_neg, ← neg_smul] at h2
        rw [h2]; congr 1; push_cast; ring
      have hre_W : wtop.1.re ∈ casimirSubspace j₁ j₂ j₃ mmax := by
        have hz := sub_eq_zero.1 wtop.2
        apply sub_eq_zero.2; have := congrArg Hc.re hz; simpa [Hc.opC, Hc.smul_def] using this
      have him_W : wtop.1.im ∈ casimirSubspace j₁ j₂ j₃ mmax := by
        have hz := sub_eq_zero.1 wtop.2
        apply sub_eq_zero.2; have := congrArg Hc.im hz; simpa [Hc.opC, Hc.smul_def] using this
      by_cases hre0 : wtop.1.re ≠ 0
      · refine ⟨wtop.1.re, hre_W, hre0, ?_⟩
        have hre := congrArg Hc.re hsq_top
        simp only [Hc.opC, Hc.smul_def,
          Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero] at hre
        exact hre
      · push Not at hre0
        have him0 : wtop.1.im ≠ 0 := fun h => hwtop_ne (Subtype.ext (Hc.ext hre0 h))
        refine ⟨wtop.1.im, him_W, him0, ?_⟩
        have him := congrArg Hc.im hsq_top
        simp only [Hc.opC, Hc.smul_def,
          Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add] at him
        exact him
    obtain ⟨v_top, hv_top_W, hv_top_ne, hv_top_sq⟩ := hex_vtop
    -- Both `(O.eV.symm u).1` and `(O.eV.symm v_top).1` lie in `invNegSubspace g₀`!
    have hmem_neg : ∀ w : O.HV, w ∈ casimirSubspace j₁ j₂ j₃ mmax → (O.eV.symm w).1 ∈ invNegSubspace g₀ := by
      intro w hw
      rw [mem_invNegSubspace_iff]
      have h1 : g₀ (O.eV.symm w).1 = (O.eV.symm (NormedSpace.exp (Real.pi • j₃) w)).1 := by
        simpa [g₀, show 2 * Real.pi / 2 = Real.pi by ring] using hexp_J3 (2 * Real.pi) w
      rw [h1, su2_exp_pi_on_casimir hSpecProj htrip mmax hw]
      have hpow : (-1 : ℝ) ^ mmax = -1 := by
        dsimp [mmax]; rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hpow, neg_one_smul, map_neg]; rfl
    set yu : invNegSubspace g₀ := ⟨(O.eV.symm u).1, hmem_neg u huW⟩
    set ytop : invNegSubspace g₀ := ⟨(O.eV.symm v_top).1, hmem_neg v_top hv_top_W⟩
    have hyu_ne : yu ≠ 0 := fun h => by
      have h1 : (O.eV.symm u).1 = (0 : Y) := congrArg (fun v : invNegSubspace g₀ => v.1) h
      exact hu_ne (O.eV.symm.injective (Subtype.ext (by rw [h1, map_zero]; rfl)))
    have hytop_ne : ytop ≠ 0 := fun h => by
      have h1 : (O.eV.symm v_top).1 = (0 : Y) := congrArg (fun v : invNegSubspace g₀ => v.1) h
      exact hv_top_ne (O.eV.symm.injective (Subtype.ext (by rw [h1, map_zero]; rfl)))
    -- By `g₀`-even averaging + `involution_restrict_closed_range_pos` (on `-g₀`) + `expGroup_transitive`,
    -- there exists `T ∈ expGroup (invEvenZ g₀)` mapping `‖ytop‖⁻¹ • ytop.1` to `‖yu‖⁻¹ • yu.1`!
    let ng₀ : Y ≃ₗᵢ[ℝ] Y :=
      { toFun := fun y => -g₀ y
        invFun := fun y => -g₀ y
        left_inv := fun y => by simp [map_neg, hg2]
        right_inv := fun y => by simp [map_neg, hg2]
        map_add' := fun a b => by simp [map_add]; abel
        map_smul' := fun c a => by simp [map_smul]
        norm_map' := fun y => by change ‖-g₀ y‖ = ‖y‖; rw [norm_neg, g₀.norm_map] }
    have hng2 : ∀ y, ng₀ (ng₀ y) = y := fun y => by change -g₀ (-g₀ y) = y; simp [map_neg, hg2]
    have hng_ne_id : ng₀ ≠ 1 := fun h => hg_ne_neg (by
      apply ContinuousLinearMap.ext; intro y
      have h1 : -g₀ y = y := congrArg (fun f : Y ≃ₗᵢ[ℝ] Y => f y) h
      change g₀ y = -y; exact neg_eq_iff_eq_neg.1 h1)
    have hng_ne_neg : (ng₀ : Y →L[ℝ] Y) ≠ -1 := fun h => hg_ne_id (by
      ext y; have h1 : -g₀ y = -y := DFunLike.congr_fun h y; exact neg_inj.1 h1)
    have hpos_ng : invPosSubspace ng₀ = invNegSubspace g₀ := by
      ext y; simp [mem_invPosSubspace_iff, mem_invNegSubspace_iff, ng₀, neg_eq_iff_eq_neg]
    have heven_ng : invEvenZ ng₀ = invEvenZ g₀ := by
      ext S; simp only [invEvenZ, Set.mem_ofPred_eq, ng₀]
      refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · apply ContinuousLinearMap.ext; intro y
        have h1 := DFunLike.congr_fun h y; change -g₀ (S y) = S (-g₀ y) at h1
        rw [map_neg] at h1; exact neg_inj.1 h1
      · apply ContinuousLinearMap.ext; intro y
        change -g₀ (S y) = S (-g₀ y); rw [map_neg]
        exact congrArg Neg.neg (DFunLike.congr_fun h y)
    have hclosed_neg_img : IsClosed (invRestrictNeg g₀ hg2 '' invEvenZ g₀) := by
      have hcl := involution_restrict_closed_range_pos hdim hΛ hLT hNonEuc ng₀ hng2 hng_ne_id hng_ne_neg
        hUC hLTAnalytic hLumer hSinclair hBCH hAuerbach hSpecProj hL6
      -- Transport across the identity isometry `invPosSubspace ng₀ ≃ₗᵢ[ℝ] invNegSubspace g₀`!
      let ePN : invPosSubspace ng₀ ≃ₗᵢ[ℝ] invNegSubspace g₀ :=
        { toFun := fun v => ⟨v.1, hpos_ng ▸ v.2⟩
          invFun := fun v => ⟨v.1, hpos_ng.symm ▸ v.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, norm_map' := fun _ => rfl }
      let conjE : (invNegSubspace g₀ →L[ℝ] invNegSubspace g₀) →
          (invPosSubspace ng₀ →L[ℝ] invPosSubspace ng₀) :=
        fun T => ePN.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (T.comp ePN.toContinuousLinearEquiv.toContinuousLinearMap)
      have hconj_cont : Continuous conjE := by
        have hc1 : Continuous (fun T : invNegSubspace g₀ →L[ℝ] invNegSubspace g₀ =>
            T.comp ePN.toContinuousLinearEquiv.toContinuousLinearMap) :=
          ((ContinuousLinearMap.compL ℝ (invPosSubspace ng₀) (invNegSubspace g₀) (invNegSubspace g₀)).flip
            ePN.toContinuousLinearEquiv.toContinuousLinearMap).continuous
        have hc2 : Continuous (fun U : invPosSubspace ng₀ →L[ℝ] invNegSubspace g₀ =>
            ePN.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp U) :=
          (ContinuousLinearMap.compL ℝ (invPosSubspace ng₀) (invNegSubspace g₀) (invPosSubspace ng₀)
            ePN.symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous
        exact hc2.comp hc1
      have hpre : invRestrictNeg g₀ hg2 '' invEvenZ g₀ = conjE ⁻¹' (invRestrictPos ng₀ hng2 '' invEvenZ ng₀) := by
        ext T; constructor
        · rintro ⟨S, hS, rfl⟩; refine ⟨S, heven_ng.symm ▸ hS, ?_⟩
          apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
          change invProjPos ng₀ (S v.1) = invProjNeg g₀ (S v.1)
          simp [invProjPos, invProjNeg, ng₀, sub_eq_add_neg]
        · rintro ⟨S, hS, hEq⟩; refine ⟨S, heven_ng ▸ hS, ?_⟩
          apply ContinuousLinearMap.ext; intro v; apply Subtype.ext
          have h1 := congrArg (fun x : invPosSubspace ng₀ => x.1)
            (DFunLike.congr_fun hEq ⟨v.1, hpos_ng.symm ▸ v.2⟩)
          change invProjPos ng₀ (S v.1) = (T v).1 at h1
          change invProjNeg g₀ (S v.1) = (T v).1
          rw [← h1]
          simp [invProjPos, invProjNeg, ng₀, sub_eq_add_neg]
      rw [hpre]; exact hcl.preimage hconj_cont
    let g_neg : Set (invNegSubspace g₀ →L[ℝ] invNegSubspace g₀) := invRestrictNeg g₀ hg2 '' invEvenZ g₀
    have hE_lie := isNormClosedLieSubalgebra_invEvenZ g₀ hLumer
    have hg_neg_lie : IsNormClosedLieSubalgebra g_neg := by
      refine ⟨hclosed_neg_img, ⟨0, hE_lie.2.1, by ext v; simp [invRestrictNeg]⟩, ?_, ?_, ?_⟩
      · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
        exact ⟨A + B, hE_lie.2.2.1 A hA B hB, by ext v; simp [invRestrictNeg]⟩
      · rintro c _ ⟨A, hA, rfl⟩
        exact ⟨c • A, hE_lie.2.2.2.1 c A hA, by ext v; simp [invRestrictNeg]⟩
      · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
        refine ⟨opBracket A B, hE_lie.2.2.2.2 A hA B hB, ?_⟩
        ext v
        have hAB : (invRestrictNeg g₀ hg2 (opBracket A B) v).1 = opBracket A B v.1 :=
          invRestrictNeg_apply_of_comm hg2 (hE_lie.2.2.2.2 A hA B hB).2 v
        have hA' : ∀ w : invNegSubspace g₀, (invRestrictNeg g₀ hg2 A w).1 = A w.1 :=
          invRestrictNeg_apply_of_comm hg2 hA.2
        have hB' : ∀ w : invNegSubspace g₀, (invRestrictNeg g₀ hg2 B w).1 = B w.1 :=
          invRestrictNeg_apply_of_comm hg2 hB.2
        rw [hAB]; change A (B v.1) - B (A v.1) = (invRestrictNeg g₀ hg2 A (invRestrictNeg g₀ hg2 B v)).1 -
          (invRestrictNeg g₀ hg2 B (invRestrictNeg g₀ hg2 A v)).1
        rw [hA', hB', hB', hA']
    let eRangeNeg : LinearMap.range (invProjNeg g₀ : Y →ₗ[ℝ] Y) →L[ℝ] invNegSubspace g₀ :=
      { toFun := fun v => ⟨v.1, hrange_neg ▸ v.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_subtype_val.subtype_mk _ }
    have heRangeNeg_norm : ‖eRangeNeg‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp [eRangeNeg]
    have hg_neg_skew : ∀ T ∈ g_neg, IsExpSkewHermitian T := by
      rintro _ ⟨S, hS, rfl⟩
      refine hLumer (invNegSubspace g₀) _ fun z φ hz hφ hφz => ?_
      have hcomm := invRestrictNeg_apply_of_comm hg2 hS.2 z
      have hP1 := norm_invProjNeg_le g₀
      have hPid := invProjNeg_idem hg2
      let f : StrongDual ℝ Y := liftFunctional (invProjNeg g₀) (φ.comp eRangeNeg)
      have hf_norm : ‖f‖ ≤ 1 ∧ f z.1 = 1 :=
        liftFunctional_norming hPid hP1 (hrange_neg.symm ▸ z.2)
          ((ContinuousLinearMap.opNorm_comp_le φ eRangeNeg).trans
            ((mul_le_of_le_one_right (norm_nonneg φ) heRangeNeg_norm).trans hφ))
          (by simpa [eRangeNeg] using hφz)
      have h0 : f (S z.1) = 0 := exp_skew_state_zero hS.1 hz hf_norm.1 hf_norm.2
      have hfSz : f (S z.1) = φ (invRestrictNeg g₀ hg2 S z) := rfl
      rwa [hfSz] at h0
    have hg_neg_uit : IsUniformInfTransitive g_neg Λ := by
      have hZ := isUniformInfTransitive_ZSet_of_lt hLT hLumer
      intro z φ hz hφ hφz v hφv
      have hP1 := norm_invProjNeg_le g₀; have hPid := invProjNeg_idem hg2
      let f : StrongDual ℝ Y := liftFunctional (invProjNeg g₀) (φ.comp eRangeNeg)
      have hf_norm : ‖f‖ ≤ 1 ∧ f z.1 = 1 :=
        liftFunctional_norming hPid hP1 (hrange_neg.symm ▸ z.2)
          ((ContinuousLinearMap.opNorm_comp_le φ eRangeNeg).trans
            ((mul_le_of_le_one_right (norm_nonneg φ) heRangeNeg_norm).trans hφ))
          (by simpa [eRangeNeg] using hφz)
      have hfv : f v.1 = 0 := by
        change φ ⟨invProjNeg g₀ v.1, _⟩ = 0
        have hEq : invProjNeg g₀ v.1 = v.1 := by
          have hv : g₀ v.1 = -v.1 := (mem_invNegSubspace_iff g₀ _).1 v.2
          change (1 / 2 : ℝ) • (v.1 - g₀ v.1) = v.1
          rw [hv, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
        convert hφv using 1; congr 1; apply Subtype.ext; exact hEq
      obtain ⟨S, hSZ, hSz, hSn⟩ := hZ z.1 f hz hf_norm.1 hf_norm.2 v.1 hfv
      -- Average `S_even := (1/2) • (S + g₀ * S * g₀) ∈ invEvenZ g₀`!
      set gCLM : Y →L[ℝ] Y := (g₀ : Y →L[ℝ] Y)
      let Seven : Y →L[ℝ] Y := (1 / 2 : ℝ) • (S + gCLM * S * gCLM)
      have hSeven_mem : Seven ∈ invEvenZ g₀ := by
        have hconj : gCLM * S * gCLM ∈ ZSet Y := by
          have hgsym : g₀.symm = g₀ := by ext y; exact g₀.injective (by simp [hg2])
          have h1 := isExpSkewHermitian_conj g₀ hSZ
          change IsExpSkewHermitian (gCLM * S * gCLM)
          simpa [gCLM, hgsym] using h1
        refine ⟨(isNormClosedLieSubalgebra_ZSet hLumer).2.2.2.1 (1 / 2) _
            ((isNormClosedLieSubalgebra_ZSet hLumer).2.2.1 S hSZ _ hconj), ?_⟩
        apply ContinuousLinearMap.ext; intro y
        change g₀ ((1 / 2 : ℝ) • (S y + g₀ (S (g₀ y)))) = (1 / 2 : ℝ) • (S (g₀ y) + g₀ (S (g₀ (g₀ y))))
        rw [map_smul, map_add, hg2, hg2, add_comm]
      have hSeven_z : Seven z.1 = v.1 := by
        have hgz : g₀ z.1 = -z.1 := (mem_invNegSubspace_iff g₀ _).1 z.2
        have hgv : g₀ v.1 = -v.1 := (mem_invNegSubspace_iff g₀ _).1 v.2
        change (1 / 2 : ℝ) • (S z.1 + g₀ (S (g₀ z.1))) = v.1
        rw [hgz, map_neg, hSz, map_neg, hgv, neg_neg, ← two_smul ℝ, smul_smul]; norm_num
      have hSeven_norm : ‖Seven‖ ≤ Λ * ‖v‖ := by
        have hconj_n : ‖gCLM * S * gCLM‖ ≤ ‖S‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun y => by
          change ‖g₀ (S (g₀ y))‖ ≤ ‖S‖ * ‖y‖
          rw [g₀.norm_map]; exact (S.le_opNorm _).trans (by rw [g₀.norm_map])
        calc ‖Seven‖ = (1 / 2 : ℝ) * ‖S + gCLM * S * gCLM‖ := by
                dsimp [Seven]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
          _ ≤ (1 / 2 : ℝ) * (‖S‖ + ‖gCLM * S * gCLM‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
          _ ≤ ‖S‖ := by linarith
          _ ≤ Λ * ‖v‖ := hSn
      refine ⟨invRestrictNeg g₀ hg2 Seven, ⟨Seven, hSeven_mem, rfl⟩, ?_, ?_⟩
      · apply Subtype.ext; rw [invRestrictNeg_apply_of_comm hg2 hSeven_mem.2 z, hSeven_z]
      · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
        change ‖(invRestrictNeg g₀ hg2 Seven w).1‖ ≤ _
        rw [invRestrictNeg_apply_of_comm hg2 hSeven_mem.2 w]
        exact (Seven.le_opNorm w.1).trans (mul_le_mul_of_nonneg_right hSeven_norm (norm_nonneg w))
    -- Apply `expGroup_transitive` on `invNegSubspace g₀`!
    have hytop_pos : 0 < ‖ytop‖ := norm_pos_iff.2 hytop_ne
    have hyu_pos : 0 < ‖yu‖ := norm_pos_iff.2 hyu_ne
    set ytop1 : invNegSubspace g₀ := ‖ytop‖⁻¹ • ytop
    set yu1 : invNegSubspace g₀ := ‖yu‖⁻¹ • yu
    have hytop1 : ‖ytop1‖ = 1 := by
      change ‖‖ytop‖⁻¹ • ytop‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hytop_pos, inv_mul_cancel₀ hytop_pos.ne']
    have hyu1 : ‖yu1‖ = 1 := by
      change ‖‖yu‖⁻¹ • yu‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hyu_pos, inv_mul_cancel₀ hyu_pos.ne']
    obtain ⟨T_neg, hT_neg_mem, hT_neg_map⟩ := expGroup_transitive hdimNeg
      (isUniformlySmooth_submodule (isUniformlySmooth_of_lt hLT) (invNegSubspace g₀))
      hΛ hg_neg_lie hg_neg_skew hg_neg_uit hBCH ytop1 yu1 hytop1 hyu1
    -- Lift `T_neg ∈ expGroup g_neg` to `T ∈ expGroup (invEvenZ g₀)`!
    have hlift_all : ∀ U ∈ expGroup g_neg hg_neg_skew,
        ∃ T ∈ expGroup (invEvenZ g₀) (fun S hS => hS.1), ∀ w : invNegSubspace g₀, (U w).1 = T w.1 := by
      intro U hU
      induction hU using Subgroup.closure_induction with
      | mem A hA =>
        rcases hA with ⟨_, ⟨S, hS, rfl⟩, rfl⟩
        refine ⟨expIso hS.1, expIso_mem_expGroup (fun S hS => hS.1) hS, fun w => ?_⟩
        exact exp_intertwine_clm (T := invRestrictNeg g₀ hg2 S) (S := S)
          (invNegSubspace g₀).subtypeL (fun y => invRestrictNeg_apply_of_comm hg2 hS.2 y) w
      | one => exact ⟨1, Subgroup.one_mem _, fun _ => rfl⟩
      | mul A B _ _ ihA ihB =>
        obtain ⟨TA, hTA, hA⟩ := ihA; obtain ⟨TB, hTB, hB⟩ := ihB
        exact ⟨TA * TB, Subgroup.mul_mem _ hTA hTB, fun w => by change (A (B w)).1 = TA (TB w.1); rw [hA, hB]⟩
      | inv A _ ihA =>
        obtain ⟨TA, hTA, hA⟩ := ihA
        refine ⟨TA⁻¹, Subgroup.inv_mem _ hTA, fun w => ?_⟩
        have h1 := hA (A⁻¹ w); rw [show A (A⁻¹ w) = w from A.apply_symm_apply w] at h1
        exact (TA.injective (by
          rw [show TA (TA⁻¹ w.1) = w.1 from TA.apply_symm_apply w.1, ← h1])).symm
    obtain ⟨T, hT_mem, hT_eq⟩ := hlift_all T_neg hT_neg_mem
    -- Conjugation by `T ∈ expGroup (invEvenZ g₀)` preserves `invIdealNeg g₀ = span {J₁, J₂, J₃}`!
    have hT_conj_all : ∀ U ∈ expGroup (invEvenZ g₀) (fun S hS => hS.1),
        ∀ S ∈ invIdealNeg g₀, (U : Y →L[ℝ] Y) * S * (U.symm : Y →L[ℝ] Y) ∈ invIdealNeg g₀ := by
      have hI_ideal : ∀ A ∈ invEvenZ g₀, ∀ B ∈ invIdealNeg g₀, opBracket A B ∈ invIdealNeg g₀ := fun A hA B hB =>
        ⟨hE_lie.2.2.2.2 A hA B hB.1, fun y hy => by
          have hAy : A y ∈ invPosSubspace g₀ := by
            rw [mem_invPosSubspace_iff]
            have h1 := DFunLike.congr_fun hA.2 y
            change g₀ (A y) = A (g₀ y) at h1
            rw [h1, (mem_invPosSubspace_iff g₀ y).1 hy]
          change A (B y) - B (A y) = 0; rw [hB.2 y hy, hB.2 (A y) hAy, map_zero, sub_self]⟩
      intro U hU
      induction hU using Subgroup.closure_induction with
      | mem U hU =>
        rcases hU with ⟨A, hA, rfl⟩
        intro S hS
        have hEq : (expIso hA.1 : Y →L[ℝ] Y) * S * ((expIso hA.1).symm : Y →L[ℝ] Y) =
            NormedSpace.exp A * S * NormedSpace.exp (-A) := rfl
        rw [hEq]
        exact exp_conj_mem_of_ideal hI_lie.1 hI_lie.2.1 hI_lie.2.2.1 hI_lie.2.2.2.1
          (fun B hB => hI_ideal A hA B hB) hS
      | one =>
        intro S hS
        have hEq : ((1 : Y ≃ₗᵢ[ℝ] Y) : Y →L[ℝ] Y) * S * ((1 : Y ≃ₗᵢ[ℝ] Y).symm : Y →L[ℝ] Y) = S := by
          ext y; rfl
        rw [hEq]; exact hS
      | mul U V _ _ ihU ihV =>
        intro S hS
        have hEq : ((U * V : Y ≃ₗᵢ[ℝ] Y) : Y →L[ℝ] Y) * S * ((U * V).symm : Y →L[ℝ] Y) =
            (U : Y →L[ℝ] Y) * ((V : Y →L[ℝ] Y) * S * (V.symm : Y →L[ℝ] Y)) * (U.symm : Y →L[ℝ] Y) := by
          ext y; rfl
        rw [hEq]; exact ihU _ (ihV S hS)
      | inv U _ ihU =>
        have hfinI : Module.Finite ℝ (lieSubmodule (invIdealNeg g₀) hI_lie) := hIfin
        let φU : lieSubmodule (invIdealNeg g₀) hI_lie →ₗ[ℝ] lieSubmodule (invIdealNeg g₀) hI_lie :=
          { toFun := fun S => ⟨(U : Y →L[ℝ] Y) * S.1 * (U.symm : Y →L[ℝ] Y), ihU S.1 S.2⟩
            map_add' := fun a b => Subtype.ext (by simp [mul_add, add_mul])
            map_smul' := fun c a => Subtype.ext (by simp) }
        have hφU_inj : Function.Injective φU := fun a b hab => Subtype.ext (by
          have h1 := congrArg Subtype.val hab
          ext y; have h2 := DFunLike.congr_fun h1 (U y)
          change U (a.1 (U.symm (U y))) = U (b.1 (U.symm (U y))) at h2
          rw [U.symm_apply_apply] at h2; exact U.injective h2)
        have hφU_surj : Function.Surjective φU := LinearMap.surjective_of_injective hφU_inj
        intro S hS
        obtain ⟨R, hR⟩ := hφU_surj ⟨S, hS⟩
        have hEq : (U.symm : Y →L[ℝ] Y) * S * (U : Y →L[ℝ] Y) = R.1 := by
          have h1 := congrArg Subtype.val hR
          ext y; have h2 := DFunLike.congr_fun h1 (U y)
          change U (R.1 (U.symm (U y))) = S (U y) at h2
          rw [U.symm_apply_apply] at h2
          change U.symm (S (U y)) = R.1 y; rw [← h2, U.symm_apply_apply]
        change (U.symm : Y →L[ℝ] Y) * S * (U : Y →L[ℝ] Y) ∈ invIdealNeg g₀
        rw [hEq]; exact R.2
    have hT_conj_ideal : ∀ S ∈ invIdealNeg g₀, (T : Y →L[ℝ] Y) * S * (T.symm : Y →L[ℝ] Y) ∈ invIdealNeg g₀ :=
      hT_conj_all T hT_mem
    -- Express `T * J_a * T⁻¹ = ∑_i M i a • J_i` and apply `su2_automorphism_is_orthogonal`!
    have hex_M : ∀ a : Fin 3, ∃ c : Fin 3 → ℝ,
        (T : Y →L[ℝ] Y) * (![J₁, J₂, J₃] a) * (T.symm : Y →L[ℝ] Y) = c 0 • J₁ + c 1 • J₂ + c 2 • J₃ := fun a => by
      fin_cases a
      · exact hspan_I _ (hT_conj_ideal J₁ hJa_ideal.1)
      · exact hspan_I _ (hT_conj_ideal J₂ hJa_ideal.2.1)
      · exact hspan_I _ (hT_conj_ideal J₃ hJa_ideal.2.2)
    choose Mcol hMcol using hex_M
    let M : Fin 3 → Fin 3 → ℝ := fun i j => Mcol j i
    have hJ2 : (![J₁, J₂, J₃] : Fin 3 → Y →L[ℝ] Y) 2 = J₃ := rfl
    have hM0 : (T : Y →L[ℝ] Y) * J₁ * (T.symm : Y →L[ℝ] Y) = M 0 0 • J₁ + M 1 0 • J₂ + M 2 0 • J₃ := hMcol 0
    have hM1 : (T : Y →L[ℝ] Y) * J₂ * (T.symm : Y →L[ℝ] Y) = M 0 1 • J₁ + M 1 1 • J₂ + M 2 1 • J₃ := hMcol 1
    have hM2 : (T : Y →L[ℝ] Y) * J₃ * (T.symm : Y →L[ℝ] Y) = M 0 2 • J₁ + M 1 2 • J₂ + M 2 2 • J₃ := hMcol 2
    have hconj_lin : ∀ u : Fin 3 → ℝ,
        (T : Y →L[ℝ] Y) * (∑ j : Fin 3, u j • (![J₁, J₂, J₃] j)) * (T.symm : Y →L[ℝ] Y) =
          ∑ i : Fin 3, (∑ j : Fin 3, M i j * u j) • (![J₁, J₂, J₃] i) := fun u => by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, hJ2,
        mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hM0, hM1, hM2, smul_add,
        smul_smul, add_smul]
      simp only [mul_comm (u _)]
      abel
    have hM_inj : ∀ v : Fin 3 → ℝ, (∀ i, ∑ j, M i j * v j = 0) → v = 0 := by
      intro v hv
      have h0 : (T : Y →L[ℝ] Y) * (∑ j : Fin 3, v j • (![J₁, J₂, J₃] j)) * (T.symm : Y →L[ℝ] Y) = 0 := by
        rw [hconj_lin v]; exact Finset.sum_eq_zero fun i _ => by rw [hv i, zero_smul]
      have hsum0 : ∑ j : Fin 3, v j • (![J₁, J₂, J₃] j) = 0 := by
        apply ContinuousLinearMap.ext; intro y
        have h1 := DFunLike.congr_fun h0 (T y)
        change T ((∑ j : Fin 3, v j • (![J₁, J₂, J₃] j)) (T.symm (T y))) = 0 at h1
        rw [T.symm_apply_apply] at h1; exact T.injective (by simpa using h1)
      exact funext (Fintype.linearIndependent_iff.1 hJ_lin v hsum0)
    have hM_br : ∀ (a b : Fin 3 → ℝ),
        (∑ i, (∑ j, M i j * a j) • (![J₁, J₂, J₃] i)) * (∑ i, (∑ j, M i j * b j) • (![J₁, J₂, J₃] i)) -
        (∑ i, (∑ j, M i j * b j) • (![J₁, J₂, J₃] i)) * (∑ i, (∑ j, M i j * a j) • (![J₁, J₂, J₃] i)) =
        ∑ i, (∑ j, M i j * ((![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]) j)) •
          (![J₁, J₂, J₃] i) := by
      intro a b
      rw [← hconj_lin a, ← hconj_lin b, ← hconj_lin]
      have hconj_mul : ∀ A B : Y →L[ℝ] Y,
          ((T : Y →L[ℝ] Y) * A * (T.symm : Y →L[ℝ] Y)) * ((T : Y →L[ℝ] Y) * B * (T.symm : Y →L[ℝ] Y)) =
            (T : Y →L[ℝ] Y) * (A * B) * (T.symm : Y →L[ℝ] Y) := fun A B => by
        ext y
        change T (A (T.symm (T (B (T.symm y))))) = T (A (B (T.symm y)))
        rw [T.symm_apply_apply]
      rw [hconj_mul, hconj_mul, ← sub_mul, ← mul_sub]
      congr 2
      have hvec2 : ∀ x y z : ℝ, (![x, y, z] : Fin 3 → ℝ) 2 = z := fun _ _ _ => rfl
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, hJ2, hvec2]
      have h12' : J₂ * J₁ = J₁ * J₂ - J₃ := by rw [← hbr₁₂]; unfold opBracket; abel
      have h23' : J₃ * J₂ = J₂ * J₃ - J₁ := by rw [← hbr₂₃]; unfold opBracket; abel
      have h31' : J₁ * J₃ = J₃ * J₁ - J₂ := by rw [← hbr₃₁]; unfold opBracket; abel
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, sub_smul,
        smul_smul, h12', h23', h31']
      simp only [show ∀ i j, b i * a j = a j * b i from fun _ _ => mul_comm _ _]
      abel
    have hunit := su2_automorphism_is_orthogonal hJ_lin hbr₁₂ hbr₂₃ hbr₃₁ M hM_inj hM_br
    -- `S := M 0 2 • J₁ + M 1 2 • J₂ + M 2 2 • J₃ = T * J₃ * T⁻¹` satisfies `4 S² yu = -mmax² yu`,
    -- contradicting `hu_gap (M 0 2) (M 1 2) (M 2 2) hunit`!
    set n₁ : ℝ := M 0 2; set n₂ : ℝ := M 1 2; set n₃ : ℝ := M 2 2
    set S : Y →L[ℝ] Y := n₁ • J₁ + n₂ • J₂ + n₃ • J₃
    have hS_eq : (T : Y →L[ℝ] Y) * J₃ * (T.symm : Y →L[ℝ] Y) = S := by simpa [S, n₁, n₂, n₃, M] using hMcol 2
    have hJ3_sq_ytop : (4 : ℝ) • ((J₃ * J₃) ytop.1) = -((mmax : ℝ) ^ 2) • ytop.1 := by
      have hact : ∀ v : O.HV, (2 : ℝ) • J₃ (O.eV.symm v).1 = (O.eV.symm (j₃ v)).1 := fun v => by
        have hsk : O.skewPart hd1 J₃ = O.blockA hd1 J₃ := by
          dsimp [OscData.skewPart]; rw [hJ₃.2, map_zero, oscData_C_zero O, smul_zero, add_zero]
        have hdec := O.apply_skew_decomp hLT hF hx₀0 hd1 hJ₃.1 v
        rw [hJ₃.2, map_zero, inner_zero_left, neg_zero, zero_smul, zero_add, ← hsk] at hdec
        dsimp [j₃]; rw [smul_apply, map_smul, hdec]; rfl
      have h1 : (4 : ℝ) • (J₃ (J₃ (O.eV.symm v_top).1)) = (O.eV.symm ((j₃ * j₃) v_top)).1 := by
        calc (4 : ℝ) • (J₃ (J₃ (O.eV.symm v_top).1)) = (2 : ℝ) • (J₃ ((2 : ℝ) • J₃ (O.eV.symm v_top).1)) := by
              rw [map_smul, smul_smul]; norm_num
          _ = (2 : ℝ) • (J₃ (O.eV.symm (j₃ v_top)).1) := by rw [hact v_top]
          _ = (O.eV.symm (j₃ (j₃ v_top))).1 := hact (j₃ v_top)
      change (4 : ℝ) • (J₃ (J₃ (O.eV.symm v_top).1)) = -((mmax : ℝ) ^ 2) • (O.eV.symm v_top).1
      rw [h1, hv_top_sq, map_smul]; rfl
    have hTytop : T ytop.1 = (‖ytop‖ * ‖yu‖⁻¹) • yu.1 := by
      have h1 := congrArg Subtype.val hT_neg_map
      rw [hT_eq] at h1
      change T (‖ytop‖⁻¹ • ytop.1) = ‖yu‖⁻¹ • yu.1 at h1
      rw [map_smul] at h1
      have h2 := congrArg (fun w : Y => ‖ytop‖ • w) h1
      simp only [smul_smul, mul_inv_cancel₀ hytop_pos.ne', one_smul] at h2
      exact h2
    have hS_sq_yu : (4 : ℝ) • ((S * S) yu.1) = -((mmax : ℝ) ^ 2) • yu.1 := by
      have hconj2 : (S * S) (T ytop.1) = T ((J₃ * J₃) ytop.1) := by
        rw [← hS_eq]
        change T (J₃ (T.symm (T (J₃ (T.symm (T ytop.1)))))) = T (J₃ (J₃ ytop.1))
        rw [T.symm_apply_apply, T.symm_apply_apply]
      have h1 : (4 : ℝ) • ((S * S) (T ytop.1)) = -((mmax : ℝ) ^ 2) • (T ytop.1) := by
        rw [hconj2, ← map_smul, hJ3_sq_ytop, map_smul]
      rw [hTytop, map_smul, smul_comm (4 : ℝ), smul_comm (-((mmax : ℝ) ^ 2))] at h1
      have hsc_ne : ‖ytop‖ * ‖yu‖⁻¹ ≠ 0 := mul_ne_zero hytop_pos.ne' (inv_ne_zero hyu_pos.ne')
      exact smul_right_injective Y hsc_ne h1
    -- Translate `4 • (S * S) yu = -mmax^2 • yu` to `(n₁ j₁ + n₂ j₂ + n₃ j₃)^2 u = -mmax^2 • u`!
    set js : O.HV →L[ℝ] O.HV := n₁ • j₁ + n₂ • j₂ + n₃ • j₃
    have hS_act : ∀ v : O.HV, (2 : ℝ) • S (O.eV.symm v).1 = (O.eV.symm (js v)).1 := fun v => by
      have hact : ∀ (Ja : Y →L[ℝ] Y) (ja : O.HV →L[ℝ] O.HV),
          Ja ∈ isotropySet (ZSet Y) x₀ → ja = (2 : ℝ) • O.skewPart hd1 Ja →
          (2 : ℝ) • Ja (O.eV.symm v).1 = (O.eV.symm (ja v)).1 := fun Ja ja hJa hja => by
        have hsk : O.skewPart hd1 Ja = O.blockA hd1 Ja := by
          dsimp [OscData.skewPart]; rw [hJa.2, map_zero, oscData_C_zero O, smul_zero, add_zero]
        have hdec := O.apply_skew_decomp hLT hF hx₀0 hd1 hJa.1 v
        rw [hJa.2, map_zero, inner_zero_left, neg_zero, zero_smul, zero_add, ← hsk] at hdec
        rw [hja, smul_apply, map_smul, hdec]; rfl
      dsimp [S, js]
      simp only [add_apply, smul_apply, smul_add, map_add, map_smul]
      rw [smul_comm (2 : ℝ) n₁, smul_comm (2 : ℝ) n₂, smul_comm (2 : ℝ) n₃,
        hact J₁ j₁ hJ₁ rfl, hact J₂ j₂ hJ₂ rfl, hact J₃ j₃ hJ₃ rfl]
      rfl
    have hjs_sq : (js * js) u = -((mmax : ℝ) ^ 2) • u := by
      apply O.eV.symm.injective; apply Subtype.ext
      have h1 : (4 : ℝ) • ((S * S) yu.1) = (O.eV.symm ((js * js) u)).1 := by
        change (4 : ℝ) • (S (S (O.eV.symm u).1)) = _
        calc (4 : ℝ) • (S (S (O.eV.symm u).1)) = (2 : ℝ) • (S ((2 : ℝ) • S (O.eV.symm u).1)) := by
              rw [map_smul, smul_smul]; norm_num
          _ = (2 : ℝ) • (S (O.eV.symm (js u)).1) := by rw [hS_act u]
          _ = (O.eV.symm (js (js u))).1 := hS_act (js u)
      rw [← h1, hS_sq_yu, map_smul]; rfl
    have hjs_skew : js† = -js := by
      dsimp [js]; simp only [map_add, map_smul, htrip.skew₁, htrip.skew₂, htrip.skew₃, smul_neg]; abel
    have hnorm_eq : ‖js u‖ ^ 2 = ((mmax : ℝ) ^ 2) * ‖u‖ ^ 2 := by
      calc ‖js u‖ ^ 2 = ⟪js u, js u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪(js† * js) u, u⟫_ℝ := by rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪-((js * js) u), u⟫_ℝ := by rw [hjs_skew, neg_mul]; rfl
        _ = ⟪((mmax : ℝ) ^ 2) • u, u⟫_ℝ := by rw [hjs_sq, neg_smul, neg_neg]
        _ = ((mmax : ℝ) ^ 2) * ‖u‖ ^ 2 := by rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hlt := hu_gap n₁ n₂ n₃ hunit
    linarith
  -- Step 4: Now on `H_- := ker(exp(π j₃) + 1) ≤ O.HV`, `Ω = 3 • 1`, so `su2_spin_half_quaternionic`
  -- gives `q_a^2 = -1` and `q₁ q₂ = q₃` cyclically on `invNegSubspace g₀`!
  let Hneg : Submodule ℝ O.HV :=
    LinearMap.ker ((NormedSpace.exp (Real.pi • j₃) + (1 : O.HV →L[ℝ] O.HV) : O.HV →L[ℝ] O.HV) : O.HV →ₗ[ℝ] O.HV)
  have : CompleteSpace Hneg := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
  have hja_Hneg : ∀ (ja : O.HV →L[ℝ] O.HV),
      su2Casimir j₁ j₂ j₃ * ja = ja * su2Casimir j₁ j₂ j₃ → ∀ v : Hneg, ja v.1 ∈ Hneg := by
    intro ja hcomm v
    have hcomm_exp : ja * NormedSpace.exp (Real.pi • j₃) = NormedSpace.exp (Real.pi • j₃) * ja := by
      have hdense := hPW_su2 O.HV j₁ j₂ j₃ htrip.skew₁ htrip.skew₂ htrip.skew₃ htrip.br₁₂ htrip.br₂₃ htrip.br₃₁
      let kerC : Submodule ℝ O.HV :=
        LinearMap.ker ((ja * NormedSpace.exp (Real.pi • j₃) - NormedSpace.exp (Real.pi • j₃) * ja : O.HV →L[ℝ] O.HV) : O.HV →ₗ[ℝ] O.HV)
      have hle : (⨆ m : ℕ, casimirSubspace j₁ j₂ j₃ m) ≤ kerC := by
        refine iSup_le fun m w hw => ?_
        have hjaw : ja w ∈ casimirSubspace j₁ j₂ j₃ m := by
          have hw' : su2Casimir j₁ j₂ j₃ w = ((m : ℝ) * ((m : ℝ) + 2)) • w := sub_eq_zero.1 hw
          change su2Casimir j₁ j₂ j₃ (ja w) - ((m : ℝ) * ((m : ℝ) + 2)) • ja w = 0
          rw [← mul_apply_eq_comp, hcomm, mul_apply_eq_comp,
            hw', map_smul, sub_self]
        change ja (NormedSpace.exp (Real.pi • j₃) w) - NormedSpace.exp (Real.pi • j₃) (ja w) = 0
        rw [su2_exp_pi_on_casimir hSpecProj htrip m hw, map_smul,
          su2_exp_pi_on_casimir hSpecProj htrip m hjaw, sub_self]
      have htop : kerC = ⊤ := by
        rw [eq_top_iff, ← hdense]; exact Submodule.topologicalClosure_minimal _ hle (ContinuousLinearMap.isClosed_ker _)
      apply ContinuousLinearMap.ext; intro w; exact sub_eq_zero.1 (show w ∈ kerC from htop ▸ Submodule.mem_top)
    have hv : NormedSpace.exp (Real.pi • j₃) v.1 = -v.1 := eq_neg_of_add_eq_zero_left v.2
    change NormedSpace.exp (Real.pi • j₃) (ja v.1) + ja v.1 = 0
    rw [← mul_apply_eq_comp, ← hcomm_exp, mul_apply_eq_comp, hv, map_neg, neg_add_cancel]
  let rj (ja : O.HV →L[ℝ] O.HV) (hcomm : su2Casimir j₁ j₂ j₃ * ja = ja * su2Casimir j₁ j₂ j₃) : Hneg →L[ℝ] Hneg :=
    (ja.comp Hneg.subtypeL).codRestrict Hneg (hja_Hneg ja hcomm)
  let rj₁ := rj j₁ htrip.casimir_comm₁
  let rj₂ := rj j₂ htrip.casimir_comm₂
  let rj₃ := rj j₃ htrip.casimir_comm₃
  have hrtrip : IsSU2Triple rj₁ rj₂ rj₃ :=
    { skew₁ := by apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℝ; intro y; rw [ContinuousLinearMap.adjoint_inner_left]; change ⟪x.1, j₁ y.1⟫_ℝ = ⟪(-j₁) x.1, y.1⟫_ℝ; rw [← ContinuousLinearMap.adjoint_inner_left, htrip.skew₁]
      skew₂ := by apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℝ; intro y; rw [ContinuousLinearMap.adjoint_inner_left]; change ⟪x.1, j₂ y.1⟫_ℝ = ⟪(-j₂) x.1, y.1⟫_ℝ; rw [← ContinuousLinearMap.adjoint_inner_left, htrip.skew₂]
      skew₃ := by apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℝ; intro y; rw [ContinuousLinearMap.adjoint_inner_left]; change ⟪x.1, j₃ y.1⟫_ℝ = ⟪(-j₃) x.1, y.1⟫_ℝ; rw [← ContinuousLinearMap.adjoint_inner_left, htrip.skew₃]
      br₁₂ := by apply ContinuousLinearMap.ext; intro x; apply Subtype.ext; exact DFunLike.congr_fun htrip.br₁₂ x.1
      br₂₃ := by apply ContinuousLinearMap.ext; intro x; apply Subtype.ext; exact DFunLike.congr_fun htrip.br₂₃ x.1
      br₃₁ := by apply ContinuousLinearMap.ext; intro x; apply Subtype.ext; exact DFunLike.congr_fun htrip.br₃₁ x.1 }
  have hrCas3 : su2Casimir rj₁ rj₂ rj₃ = (3 : ℝ) • (1 : Hneg →L[ℝ] Hneg) := by
    have hdense := hPW_su2 Hneg rj₁ rj₂ rj₃ hrtrip.skew₁ hrtrip.skew₂ hrtrip.skew₃ hrtrip.br₁₂ hrtrip.br₂₃ hrtrip.br₃₁
    have hle : (⨆ m : ℕ, casimirSubspace rj₁ rj₂ rj₃ m) ≤ casimirSubspace rj₁ rj₂ rj₃ 1 := by
      refine iSup_le fun m v hv => ?_
      have hv_in : v.1 ∈ casimirSubspace j₁ j₂ j₃ m := congrArg Subtype.val hv
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · by_cases hr0 : r = 0
        · subst hr0; simp only [add_zero] at hv_in
          have h1 : NormedSpace.exp (Real.pi • j₃) v.1 = v.1 := by simpa using su2_exp_pi_on_casimir hSpecProj htrip 0 hv_in
          have h2 : NormedSpace.exp (Real.pi • j₃) v.1 = -v.1 := eq_neg_of_add_eq_zero_left v.2
          have hv0 : v.1 = 0 := by
            have : (2 : ℝ) • v.1 = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (h1.symm.trans h2)
            exact (smul_eq_zero.1 this).resolve_left (by norm_num)
          rw [show v = 0 from Subtype.ext hv0]; exact Submodule.zero_mem _
        · rw [← two_mul, hno_int r (by omega)] at hv_in
          rw [show v = 0 from Subtype.ext ((Submodule.mem_bot ℝ).1 hv_in)]; exact Submodule.zero_mem _
      · by_cases hr0 : r = 0
        · subst hr0; simpa using hv
        · rw [hno_high_odd r (by omega)] at hv_in
          rw [show v = 0 from Subtype.ext ((Submodule.mem_bot ℝ).1 hv_in)]; exact Submodule.zero_mem _
    have htop : casimirSubspace rj₁ rj₂ rj₃ 1 = ⊤ := by
      rw [eq_top_iff, ← hdense]
      exact Submodule.topologicalClosure_minimal _ hle (isClosed_casimirSubspace rj₁ rj₂ rj₃ 1)
    apply ContinuousLinearMap.ext; intro v
    have hv : v ∈ casimirSubspace rj₁ rj₂ rj₃ 1 := htop ▸ Submodule.mem_top
    have heq : su2Casimir rj₁ rj₂ rj₃ v = (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 2)) • v := sub_eq_zero.1 hv
    change su2Casimir rj₁ rj₂ rj₃ v = (3 : ℝ) • v
    rw [heq]; congr 1; norm_num
  obtain ⟨hq1, hq2, hq3, hq12, hq23, hq31⟩ := su2_spin_half_quaternionic hSpecProj hrtrip hrCas3
  -- Transport `rj_a` on `Hneg` to `q_a = 2 • invRestrictNeg g₀ hg2 J_a` on `invNegSubspace g₀`!
  have hneg_to_Hneg : ∀ y : invNegSubspace g₀, d1F Y x₀ y.1 = 0 ∧ O.projV hd1 y.1 ∈ Hneg := fun y => by
    have hgy : g₀ y.1 = -y.1 := (mem_invNegSubspace_iff g₀ _).1 y.2
    have hgx : g₀ x₀ = x₀ := hexp_J3_x₀ (2 * Real.pi)
    have hd1_neg : d1F Y x₀ y.1 = 0 := by
      have h1 := d1F_iso hF g₀ hx₀0 y.1
      rw [hgx, hgy, map_neg] at h1; linarith
    refine ⟨hd1_neg, ?_⟩
    change NormedSpace.exp (Real.pi • j₃) (O.projV hd1 y.1) + O.projV hd1 y.1 = 0
    apply O.eV.symm.injective; apply Subtype.ext
    have h1 : (O.eV.symm (O.projV hd1 y.1)).1 = y.1 := by rw [O.coe_symm_projV hd1, hd1_neg, zero_smul, sub_zero]
    have h2 := hexp_J3 (2 * Real.pi) (O.projV hd1 y.1)
    rw [show 2 * Real.pi / 2 = Real.pi by ring, h1] at h2
    rw [map_add, Submodule.coe_add, map_zero, Submodule.coe_zero, ← h2, h1]
    exact add_eq_zero_iff_eq_neg.2 hgy
  have hq_act : ∀ (Ja : Y →L[ℝ] Y) (hJa : Ja ∈ isotropySet (ZSet Y) x₀) (hJ_id : Ja ∈ invIdealNeg g₀)
      (ja : O.HV →L[ℝ] O.HV) (hja : ja = (2 : ℝ) • O.skewPart hd1 Ja) (y : invNegSubspace g₀),
      (((2 : ℝ) • invRestrictNeg g₀ hg2 Ja) y).1 = (O.eV.symm (ja (O.projV hd1 y.1))).1 := by
    intro Ja hJa hJ_id ja hja y
    have h1 : (O.eV.symm (O.projV hd1 y.1)).1 = y.1 := by
      rw [O.coe_symm_projV hd1, (hneg_to_Hneg y).1, zero_smul, sub_zero]
    have hsk : O.skewPart hd1 Ja = O.blockA hd1 Ja := by
      dsimp [OscData.skewPart]; rw [hJa.2, map_zero, oscData_C_zero O, smul_zero, add_zero]
    have hdec := O.apply_skew_decomp hLT hF hx₀0 hd1 hJa.1 (O.projV hd1 y.1)
    rw [hJa.2, map_zero, inner_zero_left, neg_zero, zero_smul, zero_add, ← hsk, h1] at hdec
    change (2 : ℝ) • (invRestrictNeg g₀ hg2 Ja y).1 = _
    rw [invRestrictNeg_apply_of_comm hg2 hJ_id.1.2 y, hja, smul_apply, map_smul, hdec]; rfl
  have hq_mul : ∀ (Ja Jb : Y →L[ℝ] Y) (hJa : Ja ∈ isotropySet (ZSet Y) x₀) (hJb : Jb ∈ isotropySet (ZSet Y) x₀)
      (hJa_id : Ja ∈ invIdealNeg g₀) (hJb_id : Jb ∈ invIdealNeg g₀)
      (ja jb : O.HV →L[ℝ] O.HV) (hja : ja = (2 : ℝ) • O.skewPart hd1 Ja) (hjb : jb = (2 : ℝ) • O.skewPart hd1 Jb)
      (y : invNegSubspace g₀),
      ((((2 : ℝ) • invRestrictNeg g₀ hg2 Ja) * ((2 : ℝ) • invRestrictNeg g₀ hg2 Jb)) y).1 =
        (O.eV.symm ((ja * jb) (O.projV hd1 y.1))).1 := by
    intro Ja Jb hJa hJb hJa_id hJb_id ja jb hja hjb y
    rw [mul_apply_eq_comp, hq_act Ja hJa hJa_id ja hja, hq_act Jb hJb hJb_id jb hjb,
      O.projV_symm hd1]; rfl
  refine ⟨g₀, hg2, hg_ne_id, hg_ne_neg, hInfNeg, hNonEucNeg, hLTNeg,
    hJa_ideal.1, hJa_ideal.2.1, hJa_ideal.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext; intro y; apply Subtype.ext
    rw [hq_mul J₁ J₁ hJ₁ hJ₁ hJa_ideal.1 hJa_ideal.1 j₁ j₁ rfl rfl y]
    have h1 := congrArg Subtype.val (DFunLike.congr_fun hq1 ⟨O.projV hd1 y.1, (hneg_to_Hneg y).2⟩)
    change (j₁ * j₁) (O.projV hd1 y.1) = -(O.projV hd1 y.1) at h1
    rw [h1, map_neg]; change -(O.eV.symm (O.projV hd1 y.1)).1 = -y.1
    rw [O.coe_symm_projV hd1, (hneg_to_Hneg y).1, zero_smul, sub_zero]
  · apply ContinuousLinearMap.ext; intro y; apply Subtype.ext
    rw [hq_mul J₂ J₂ hJ₂ hJ₂ hJa_ideal.2.1 hJa_ideal.2.1 j₂ j₂ rfl rfl y]
    have h1 := congrArg Subtype.val (DFunLike.congr_fun hq2 ⟨O.projV hd1 y.1, (hneg_to_Hneg y).2⟩)
    change (j₂ * j₂) (O.projV hd1 y.1) = -(O.projV hd1 y.1) at h1
    rw [h1, map_neg]; change -(O.eV.symm (O.projV hd1 y.1)).1 = -y.1
    rw [O.coe_symm_projV hd1, (hneg_to_Hneg y).1, zero_smul, sub_zero]
  · apply ContinuousLinearMap.ext; intro y; apply Subtype.ext
    rw [hq_mul J₃ J₃ hJ₃ hJ₃ hJa_ideal.2.2 hJa_ideal.2.2 j₃ j₃ rfl rfl y]
    have h1 := congrArg Subtype.val (DFunLike.congr_fun hq3 ⟨O.projV hd1 y.1, (hneg_to_Hneg y).2⟩)
    change (j₃ * j₃) (O.projV hd1 y.1) = -(O.projV hd1 y.1) at h1
    rw [h1, map_neg]; change -(O.eV.symm (O.projV hd1 y.1)).1 = -y.1
    rw [O.coe_symm_projV hd1, (hneg_to_Hneg y).1, zero_smul, sub_zero]
  · apply ContinuousLinearMap.ext; intro y; apply Subtype.ext
    rw [hq_mul J₁ J₂ hJ₁ hJ₂ hJa_ideal.1 hJa_ideal.2.1 j₁ j₂ rfl rfl y,
      hq_act J₃ hJ₃ hJa_ideal.2.2 j₃ rfl y]
    have h1 := congrArg Subtype.val (DFunLike.congr_fun hq12 ⟨O.projV hd1 y.1, (hneg_to_Hneg y).2⟩)
    change (j₁ * j₂) (O.projV hd1 y.1) = j₃ (O.projV hd1 y.1) at h1
    rw [h1]
  · apply ContinuousLinearMap.ext; intro y; apply Subtype.ext
    rw [hq_mul J₂ J₃ hJ₂ hJ₃ hJa_ideal.2.1 hJa_ideal.2.2 j₂ j₃ rfl rfl y,
      hq_act J₁ hJ₁ hJa_ideal.1 j₁ rfl y]
    have h1 := congrArg Subtype.val (DFunLike.congr_fun hq23 ⟨O.projV hd1 y.1, (hneg_to_Hneg y).2⟩)
    change (j₂ * j₃) (O.projV hd1 y.1) = j₁ (O.projV hd1 y.1) at h1
    rw [h1]
  · apply ContinuousLinearMap.ext; intro y; apply Subtype.ext
    rw [hq_mul J₃ J₁ hJ₃ hJ₁ hJa_ideal.2.2 hJa_ideal.1 j₃ j₁ rfl rfl y,
      hq_act J₂ hJ₂ hJa_ideal.2.1 j₂ rfl y]
    have h1 := congrArg Subtype.val (DFunLike.congr_fun hq31 ⟨O.projV hd1 y.1, (hneg_to_Hneg y).2⟩)
    change (j₃ * j₁) (O.projV hd1 y.1) = j₂ (O.projV hd1 y.1) at h1
    rw [h1]

end PureSpinHalf

end MicrotransitiveBanachSpacesAreHilbert.Problem15

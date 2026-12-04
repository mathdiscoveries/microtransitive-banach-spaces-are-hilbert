/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.CorollaryC
public import MicrotransitiveBanachSpacesAreHilbert.HilbertIso
public import MicrotransitiveBanachSpacesAreHilbert.MilmanPettis
public import MicrotransitiveBanachSpacesAreHilbert.WOTCompact
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.BanachUltrapowerProps
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Extend

/-!
# Pure-Kernel Lumer Theorem, Complex Hilbert Isomorphism, Dual `Λ*`-LT, and Infinitesimal Lifting

Pure-kernel lemmas for Problem 1.5 (zero external citations):

* `lumer_isExpSkewHermitian_of_isStateSkewHermitian`: direct 1-parameter exponential proof of
  Lumer's theorem (`IsStateSkewHermitian S → IsExpSkewHermitian S`) via `‖y‖ ≤ ‖(I - h S) y‖`
  and `(I - (t / n) S)⁻ⁿ → exp(t S)`.
* `isMicrotransitive_of_over`, `isLipschitzTransitive_of_over`, `isMicrotransitive_implies_UMST`,
  `isLipschitzTransitiveOver_implies_MT`: real/complex scalar restriction and UMST bridges.
* `isIsomorphicToHilbert_over_of_real_bilinear` & `isIsomorphicToHilbert_over_of_lt`: uniform
  `[RCLike 𝕜]` Hilbert isomorphism via baseline `CorollaryC` and Hermitian averaging (no Kwapień).
* `biLipschitz_duality_of_lt` & `dual_isLipschitzTransitiveOver`: Part I Lemma 1(1)–(2) over both
  `ℝ` and `ℂ` via baseline `TheoremA`/`CorollaryB` and `RCLike.reCLM`.
* `exists_skew_lift_of_lt` & `compress_skew_by_retraction`: Part I Lemma 2 (infinitesimal
  transitivity and norm-1 retraction permanence) via baseline `WOTCompact` and pure-kernel Lumer.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace InnerProduct

universe u

/-! ## 1. Pure-Kernel Lumer Theorem (`IsSkewHermitian → IsExpSkewHermitian`) -/

section PureLumer

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- If `S` has zero numerical range (`IsStateSkewHermitian S`), then `‖y‖ ≤ ‖y - h • S y‖` for all
`y : E` and `h : ℝ`. -/
theorem norm_le_norm_sub_smul_of_isStateSkewHermitian {S : E →L[ℝ] E} (hS : IsStateSkewHermitian S)
    (y : E) (h : ℝ) : ‖y‖ ≤ ‖y - h • S y‖ := by
  by_cases hy : y = 0
  · subst hy; simp
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let u : E := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos, inv_mul_cancel₀ hypos.ne']
  obtain ⟨f, hf_norm, hfu⟩ := exists_dual_vector ℝ u (by rw [hu]; exact one_ne_zero)
  rw [hu] at hfu
  have hfSy : f (S y) = 0 := by
    have hSu : f (S u) = 0 := hS u f hu hf_norm.le (by simpa using hfu)
    have hy_eq : y = ‖y‖ • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ hypos.ne', one_smul]
    rw [hy_eq, map_smul, map_smul, hSu, smul_zero]
  have hfy : f y = ‖y‖ := by
    have hy_eq : y = ‖y‖ • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ hypos.ne', one_smul]
    calc f y = f (‖y‖ • u) := congrArg f hy_eq
      _ = ‖y‖ * f u := by rw [map_smul, smul_eq_mul]
      _ = ‖y‖ := by rw [show f u = 1 by simpa using hfu, mul_one]
  calc ‖y‖ = f y := hfy.symm
    _ = f (y - h • S y) := by rw [map_sub, map_smul, hfSy, smul_zero, sub_zero]
    _ ≤ |f (y - h • S y)| := le_abs_self _
    _ = ‖f (y - h • S y)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖y - h • S y‖ := f.le_opNorm _
    _ = ‖y - h • S y‖ := by rw [hf_norm, one_mul]

/-- `exp (x + y) = exp x * exp y` for commuting elements in any complete `RCLike`-Banach algebra
(without requiring a `NormedAlgebra ℚ 𝔸` instance). -/
theorem exp_add_of_commute_alg {𝕂 : Type*} [RCLike 𝕂] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸] {x y : 𝔸} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := 𝕂) hxy
    ((NormedSpace.expSeries_radius_eq_top 𝕂 𝔸).symm ▸ edist_lt_top x 0)
    ((NormedSpace.expSeries_radius_eq_top 𝕂 𝔸).symm ▸ edist_lt_top y 0)

/-- Auxiliary tail bound: `‖exp X - 1 - X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖` in any real Banach algebra. -/
theorem norm_exp_sub_one_sub_le_alg {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (X : A) : ‖NormedSpace.exp X - 1 - X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  rw [BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) X]
  have hpow_le : ∀ k : ℕ, 1 ≤ k → ‖X ^ k‖ ≤ ‖X‖ ^ k := fun k hk =>
    norm_pow_le' X (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hsumm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • X ^ k) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => max 1 ‖(1 : A)‖ * (‖X‖ ^ k / (k.factorial : ℝ)))
      ((Real.summable_pow_div_factorial ‖X‖).mul_left (max 1 ‖(1 : A)‖)) fun k => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    cases k with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, mul_one]
      exact le_max_right 1 ‖(1 : A)‖
    | succ k' =>
      have h1 : ‖X ^ (k' + 1)‖ ≤ ‖X‖ ^ (k' + 1) := hpow_le (k' + 1) (Nat.succ_pos k')
      have h2 : (1 : ℝ) ≤ max 1 ‖(1 : A)‖ := le_max_left 1 _
      calc ((k' + 1).factorial : ℝ)⁻¹ * ‖X ^ (k' + 1)‖
          ≤ ((k' + 1).factorial : ℝ)⁻¹ * ‖X‖ ^ (k' + 1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ max 1 ‖(1 : A)‖ * (((k' + 1).factorial : ℝ)⁻¹ * ‖X‖ ^ (k' + 1)) :=
            le_mul_of_one_le_left (by positivity) h2
  have hsplit := hsumm.sum_add_tsum_nat_add 2
  have hsum2 : ∑ k ∈ Finset.range 2, (k.factorial : ℝ)⁻¹ • X ^ k = 1 + X := by
    simp [Finset.sum_range_succ]
  rw [hsum2] at hsplit
  have hsub : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • X ^ k) - 1 - X =
      ∑' k : ℕ, ((k + 2).factorial : ℝ)⁻¹ • X ^ (k + 2) := by
    have h1 := (eq_sub_of_add_eq' hsplit).symm
    rw [sub_sub]; exact h1
  rw [hsub]
  have hshift : Summable (fun k : ℕ => ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ‖X‖).mul_left (‖X‖ ^ 2)
  have hterm_le : ∀ k : ℕ, ‖((k + 2).factorial : ℝ)⁻¹ • X ^ (k + 2)‖ ≤
      ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ)) := fun k => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k 2)
    have hpow : ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ 2 * ‖X‖ ^ k := by
      calc ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ (k + 2) := hpow_le (k + 2) (by omega)
        _ = ‖X‖ ^ 2 * ‖X‖ ^ k := by ring
    calc ((k + 2).factorial : ℝ)⁻¹ * ‖X ^ (k + 2)‖
        ≤ (k.factorial : ℝ)⁻¹ * (‖X‖ ^ 2 * ‖X‖ ^ k) :=
          mul_le_mul (inv_anti₀ (by positivity) hfac) hpow (norm_nonneg _) (by positivity)
      _ = ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ)) := by ring
  have hsumm_shift_norm : Summable (fun k : ℕ => ‖((k + 2).factorial : ℝ)⁻¹ • X ^ (k + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hshift
  refine (norm_tsum_le_tsum_norm hsumm_shift_norm).trans ?_
  calc ∑' k : ℕ, ‖((k + 2).factorial : ℝ)⁻¹ • X ^ (k + 2)‖
      ≤ ∑' k : ℕ, ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ)) :=
        Summable.tsum_le_tsum hterm_le hsumm_shift_norm hshift
    _ = ‖X‖ ^ 2 * Real.exp ‖X‖ := by
        rw [tsum_mul_left, BanachUltrapower.real_exp_eq_tsum_div ‖X‖]

/-- Telescoping bound `‖A ^ n - B ^ n‖ ≤ n * ‖A - B‖ * M` when `‖A ^ k‖ ≤ 1` and `‖B ^ k‖ ≤ M`. -/
theorem norm_pow_sub_pow_le {A : Type*} [NormedRing A] (a b : A) {M : ℝ} (_hM : 0 ≤ M)
    (ha : ∀ k : ℕ, ‖a ^ k‖ ≤ 1) (hb : ∀ k : ℕ, ‖b ^ k‖ ≤ M) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [hsplit]
    have h1 : ‖a * (a ^ n - b ^ n)‖ ≤ ‖a ^ n - b ^ n‖ := by
      have ha1 : ‖a‖ ≤ 1 := by simpa using ha 1
      calc ‖a * (a ^ n - b ^ n)‖ ≤ ‖a‖ * ‖a ^ n - b ^ n‖ := norm_mul_le _ _
        _ ≤ 1 * ‖a ^ n - b ^ n‖ := mul_le_mul_of_nonneg_right ha1 (norm_nonneg _)
        _ = ‖a ^ n - b ^ n‖ := one_mul _
    have h2 : ‖(a - b) * b ^ n‖ ≤ ‖a - b‖ * M :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
    calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖
        ≤ ‖a * (a ^ n - b ^ n)‖ + ‖(a - b) * b ^ n‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * ‖a - b‖ * M + ‖a - b‖ * M := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * ‖a - b‖ * M := by push_cast; ring

/-- **Pure-kernel Lumer's Theorem:** every bounded real operator with zero numerical range
(`IsStateSkewHermitian S`) generates a 1-parameter group of linear isometries
(`IsExpSkewHermitian S`). -/
theorem lumer_isExpSkewHermitian_of_isStateSkewHermitian {S : E →L[ℝ] E}
    (hS : IsStateSkewHermitian S) :
    IsExpSkewHermitian S := by
  -- First prove `‖exp (t • S) x‖ ≤ ‖x‖` for every `t : ℝ` and `x : E`.
  have hle_all : ∀ (t : ℝ) (x : E), ‖NormedSpace.exp (t • S) x‖ ≤ ‖x‖ := by
    intro t x
    by_cases hS0 : ‖S‖ = 0
    · have hSzero : S = 0 := norm_eq_zero.mp hS0
      subst hSzero; simp [NormedSpace.exp_zero]
    have hSpos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hS0)
    -- Use `A_n = (1 - (t / n) • S)⁻¹` and `B_n = exp ((t / n) • S)`.
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let K : ℝ := (1 + Real.exp 1) * t ^ 2 * ‖S‖ ^ 2 * Real.exp (|t| * ‖S‖) * (‖x‖ + 1)
    have hK0 : 0 ≤ K := by positivity
    obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n : ℕ, 1 ≤ n ∧ |t| * ‖S‖ < (n : ℝ) ∧ K / (n : ℝ) < ε := by
      obtain ⟨N, hN⟩ := exists_nat_gt (max (max 1 (|t| * ‖S‖)) (K / ε))
      refine ⟨N, ?_, ?_, ?_⟩
      · have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN
        exact_mod_cast this.le
      · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN
      · have hNpos : (0 : ℝ) < (N : ℝ) :=
          lt_of_lt_of_le (by positivity) (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN).le
        rw [div_lt_iff₀ hNpos]
        have hlt : K / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
        rwa [div_lt_iff₀ hε, mul_comm] at hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    let h : ℝ := t / (n : ℝ)
    have hhS : ‖h • S‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos, div_mul_eq_mul_div,
        div_lt_one hn_pos]
      exact hn2
    let u : (E →L[ℝ] E)ˣ := Units.oneSub (h • S) hhS
    let A : E →L[ℝ] E := (u⁻¹ : (E →L[ℝ] E)ˣ)
    let B : E →L[ℝ] E := NormedSpace.exp (h • S)
    have hA_inv : (1 - h • S) * A = 1 := u.mul_inv
    have hA_norm : ‖A‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
      rw [one_mul]
      have hz : A z - h • S (A z) = z := by
        have := congrArg (fun T : E →L[ℝ] E => T z) hA_inv
        change (1 - h • S) (A z) = z at this
        simpa [sub_apply, smul_apply] using this
      calc ‖A z‖ ≤ ‖A z - h • S (A z)‖ := norm_le_norm_sub_smul_of_isStateSkewHermitian hS (A z) h
        _ = ‖z‖ := by rw [hz]
    have hA_pow : ∀ k : ℕ, ‖A ^ k‖ ≤ 1 := fun k => by
      simpa [one_pow] using BanachUltrapower.norm_clm_pow_le A zero_le_one hA_norm k
    have hexp_pow : ∀ (k : ℕ), B ^ k = NormedSpace.exp ((k : ℝ) • (h • S)) := fun k => by
      induction k with
      | zero => simp [NormedSpace.exp_zero]
      | succ k ih =>
        rw [pow_succ, ih, ← exp_add_of_commute_alg (𝕂 := ℝ)
          (((Commute.refl (h • S)).smul_left (k : ℝ)))]
        congr 1; push_cast; rw [add_smul, one_smul]
    have hB_pow : ∀ k : ℕ, k ≤ n → ‖B ^ k‖ ≤ Real.exp (|t| * ‖S‖) := by
      intro k hk
      rw [hexp_pow k]
      refine (BanachUltrapower.norm_exp_clm_le _ (norm_nonneg _) le_rfl).trans (Real.exp_le_exp.mpr ?_)
      rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
        abs_div, abs_of_pos hn_pos]
      have hkn : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk)
      calc (k : ℝ) * (|t| / (n : ℝ)) * ‖S‖ = ((k : ℝ) / (n : ℝ)) * (|t| * ‖S‖) := by ring
        _ ≤ 1 * (|t| * ‖S‖) := mul_le_mul_of_nonneg_right hkn (by positivity)
        _ = |t| * ‖S‖ := one_mul _
    -- Bound `‖A - B‖`
    have hA_approx : ‖A - (1 + h • S)‖ ≤ ‖h • S‖ ^ 2 := by
      have hid : A - (1 + h • S) = A * ((h • S) * (h • S)) := by
        have hmul : (1 - h • S) * (A - (1 + h • S)) = (h • S) * (h • S) := by
          have h12 : (1 - h • S) * (1 + h • S) = 1 - (h • S) * (h • S) := by
            set X : E →L[ℝ] E := h • S
            noncomm_ring
          rw [mul_sub, hA_inv, h12]; abel
        calc A - (1 + h • S) = (A * (1 - h • S)) * (A - (1 + h • S)) := by
              rw [show A * (1 - h • S) = 1 from u.inv_mul, one_mul]
          _ = A * ((1 - h • S) * (A - (1 + h • S))) := mul_assoc _ _ _
          _ = A * ((h • S) * (h • S)) := by rw [hmul]
      rw [hid]
      calc ‖A * ((h • S) * (h • S))‖ ≤ ‖A‖ * ‖(h • S) * (h • S)‖ := norm_mul_le _ _
        _ ≤ 1 * (‖h • S‖ * ‖h • S‖) := mul_le_mul hA_norm (norm_mul_le _ _) (norm_nonneg _) zero_le_one
        _ = ‖h • S‖ ^ 2 := by ring
    have hB_approx : ‖B - (1 + h • S)‖ ≤ ‖h • S‖ ^ 2 * Real.exp 1 := by
      have h1 := norm_exp_sub_one_sub_le_alg (h • S)
      rw [sub_sub] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hhS.le) (sq_nonneg _))
    have hAB : ‖A - B‖ ≤ (1 + Real.exp 1) * (t ^ 2 * ‖S‖ ^ 2 / (n : ℝ) ^ 2) := by
      have hhs_sq : ‖h • S‖ ^ 2 = t ^ 2 * ‖S‖ ^ 2 / (n : ℝ) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
        ring
      calc ‖A - B‖ = ‖(A - (1 + h • S)) - (B - (1 + h • S))‖ := by congr 1; abel
        _ ≤ ‖A - (1 + h • S)‖ + ‖B - (1 + h • S)‖ := norm_sub_le _ _
        _ ≤ ‖h • S‖ ^ 2 + ‖h • S‖ ^ 2 * Real.exp 1 := add_le_add hA_approx hB_approx
        _ = (1 + Real.exp 1) * ‖h • S‖ ^ 2 := by ring
        _ = (1 + Real.exp 1) * (t ^ 2 * ‖S‖ ^ 2 / (n : ℝ) ^ 2) := by rw [hhs_sq]
    -- Apply telescoping on `n` (note `hB_pow` is only needed for `k ≤ n`, so do direct induction!)
    have htele : ∀ m : ℕ, m ≤ n → ‖A ^ m - B ^ m‖ ≤ (m : ℝ) * ‖A - B‖ * Real.exp (|t| * ‖S‖) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hsplit : A ^ (m + 1) - B ^ (m + 1) = A * (A ^ m - B ^ m) + (A - B) * B ^ m := by
          rw [pow_succ', pow_succ']; noncomm_ring
        rw [hsplit]
        have h1 : ‖A * (A ^ m - B ^ m)‖ ≤ ‖A ^ m - B ^ m‖ := by
          calc ‖A * (A ^ m - B ^ m)‖ ≤ ‖A‖ * ‖A ^ m - B ^ m‖ := norm_mul_le _ _
            _ ≤ 1 * ‖A ^ m - B ^ m‖ := mul_le_mul_of_nonneg_right hA_norm (norm_nonneg _)
            _ = ‖A ^ m - B ^ m‖ := one_mul _
        have h2 : ‖(A - B) * B ^ m‖ ≤ ‖A - B‖ * Real.exp (|t| * ‖S‖) :=
          (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (hB_pow m (Nat.le_of_succ_le hm)) (norm_nonneg _))
        have h3 := ih (Nat.le_of_succ_le hm)
        calc ‖A * (A ^ m - B ^ m) + (A - B) * B ^ m‖
            ≤ ‖A * (A ^ m - B ^ m)‖ + ‖(A - B) * B ^ m‖ := norm_add_le _ _
          _ ≤ (m : ℝ) * ‖A - B‖ * Real.exp (|t| * ‖S‖) + ‖A - B‖ * Real.exp (|t| * ‖S‖) := by linarith
          _ = ((m + 1 : ℕ) : ℝ) * ‖A - B‖ * Real.exp (|t| * ‖S‖) := by push_cast; ring
    have hBn : B ^ n = NormedSpace.exp (t • S) := by
      rw [hexp_pow n, smul_smul]
      congr 1; simp only [h, mul_div_cancel₀ _ hn_pos.ne']
    have hdiff_n : ‖NormedSpace.exp (t • S) - A ^ n‖ ≤ K / ((n : ℝ) * (‖x‖ + 1)) := by
      rw [← hBn, norm_sub_rev]
      calc ‖A ^ n - B ^ n‖ ≤ (n : ℝ) * ‖A - B‖ * Real.exp (|t| * ‖S‖) := htele n le_rfl
        _ ≤ (n : ℝ) * ((1 + Real.exp 1) * (t ^ 2 * ‖S‖ ^ 2 / (n : ℝ) ^ 2)) *
              Real.exp (|t| * ‖S‖) := by
            gcongr
        _ = K / ((n : ℝ) * (‖x‖ + 1)) := by
            simp only [K]
            have hne : (‖x‖ + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hn_pos.ne', hne]
    calc ‖NormedSpace.exp (t • S) x‖
        = ‖(A ^ n) x + (NormedSpace.exp (t • S) - A ^ n) x‖ := by
            simp [sub_apply]
      _ ≤ ‖(A ^ n) x‖ + ‖(NormedSpace.exp (t • S) - A ^ n) x‖ := norm_add_le _ _
      _ ≤ ‖A ^ n‖ * ‖x‖ + ‖NormedSpace.exp (t • S) - A ^ n‖ * ‖x‖ :=
            add_le_add ((A ^ n).le_opNorm x) ((NormedSpace.exp (t • S) - A ^ n).le_opNorm x)
      _ ≤ 1 * ‖x‖ + (K / ((n : ℝ) * (‖x‖ + 1))) * ‖x‖ := by
            gcongr; exact hA_pow n
      _ ≤ ‖x‖ + K / (n : ℝ) := by
            rw [one_mul]
            have hfrac : K / ((n : ℝ) * (‖x‖ + 1)) * ‖x‖ ≤ K / (n : ℝ) := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hn_pos]
              nlinarith [norm_nonneg x]
            linarith
      _ ≤ ‖x‖ + ε := by linarith
  intro t x
  apply le_antisymm (hle_all t x)
  have hrev := hle_all (-t) (NormedSpace.exp (t • S) x)
  have hcancel : NormedSpace.exp ((-t) • S) (NormedSpace.exp (t • S) x) = x := by
    have hmul : NormedSpace.exp ((-t) • S) * NormedSpace.exp (t • S) = 1 := by
      rw [← exp_add_of_commute_alg (𝕂 := ℝ) (((Commute.refl S).smul_left (-t)).smul_right t)]
      rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    have := congrArg (fun T : E →L[ℝ] E => T x) hmul
    exact this
  rwa [hcancel] at hrev

end PureLumer

/-! ## 2. Real/Complex Scalar Restriction and UMST Bridges -/

section ScalarBridges

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E]

/-- Restrict a `𝕜`-linear isometry equivalence to an `ℝ`-linear isometry equivalence. -/
def restrictScalarsLIE (T : E ≃ₗᵢ[𝕜] E) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := T.toLinearEquiv.restrictScalars ℝ
  norm_map' := T.norm_map'

theorem norm_restrictScalarsLIE_sub_id (T : E ≃ₗᵢ[𝕜] E) :
    ‖(restrictScalarsLIE T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ =
      ‖(T : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    exact ((T : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E).le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    exact ((restrictScalarsLIE T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E).le_opNorm x

/-- Every `𝕜`-microtransitive space is real microtransitive. -/
theorem isMicrotransitive_of_over (hMT : IsMicrotransitiveOver 𝕜 E) :
    IsMicrotransitive E := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hMT ε hε
  refine ⟨δ, hδ, fun x y hx hy hxy => ?_⟩
  obtain ⟨T, hTxy, hTn⟩ := h x y hx hy hxy
  exact ⟨restrictScalarsLIE T, hTxy, by rwa [norm_restrictScalarsLIE_sub_id]⟩

/-- Every `𝕜`-`Λ`-Lipschitz-transitive space is real `Λ`-Lipschitz-transitive. -/
theorem isLipschitzTransitive_of_over {Λ : ℝ} (hLT : IsLipschitzTransitiveOver 𝕜 E Λ) :
    IsLipschitzTransitive E Λ := by
  intro x y hx hy
  obtain ⟨T, hTxy, hTn⟩ := hLT x y hx hy
  exact ⟨restrictScalarsLIE T, hTxy, by rwa [norm_restrictScalarsLIE_sub_id]⟩

/-- Every real microtransitive space satisfies the UMST hypothesis of `arXiv:1906.09279` Cor. 2.13. -/
theorem isMicrotransitive_implies_UMST {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hMT : IsMicrotransitive Y) :
    ∃ β : ℝ → ℝ, (∀ ε, 0 < ε → ε < 2 → 0 < β ε) ∧
      ∀ ε, 0 < ε → ε < 2 → ∀ x y : Y, ‖x‖ = 1 → ‖y‖ = 1 → ‖x - y‖ < β ε →
        ∃ T : Y →L[ℝ] Y, ‖T‖ = 1 ∧ T x = y ∧ ‖T - ContinuousLinearMap.id ℝ Y‖ < ε := by
  choose β hβ_pos hβ using fun ε : {ε : ℝ // 0 < ε} => hMT ε.1 ε.2
  refine ⟨fun ε => if h : 0 < ε then β ⟨ε, h⟩ else 1,
    fun ε hε _ => by simp [hε, hβ_pos ⟨ε, hε⟩],
    fun ε hε _ x y hx hy hxy => ?_⟩
  simp only [hε, ↓reduceDIte] at hxy
  obtain ⟨T, hTxy, hTn⟩ := hβ ⟨ε, hε⟩ x y hx hy hxy
  refine ⟨(T : Y →L[ℝ] Y), ?_, hTxy, hTn⟩
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [one_mul]; exact (T.norm_map z).le
  · have h1 := (T : Y →L[ℝ] Y).le_opNorm x
    change ‖T x‖ ≤ ‖(T : Y →L[ℝ] Y)‖ * ‖x‖ at h1
    rwa [T.norm_map, hx, mul_one] at h1

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- Every `𝕜`-`Λ`-LT space (`0 < Λ`) is `𝕜`-microtransitive. -/
theorem isLipschitzTransitiveOver_implies_MT {Λ : ℝ} (hΛ : 0 < Λ)
    (hLT : IsLipschitzTransitiveOver 𝕜 E Λ) : IsMicrotransitiveOver 𝕜 E := by
  intro ε hε
  refine ⟨ε / Λ, div_pos hε hΛ, fun x y hx hy hxy => ?_⟩
  obtain ⟨T, hTxy, hTn⟩ := hLT x y hx hy
  refine ⟨T, hTxy, hTn.trans_lt ?_⟩
  rwa [lt_div_iff₀' hΛ] at hxy

end ScalarBridges

/-! ## 3. Uniform `[RCLike 𝕜]` Hilbert Isomorphism via Hermitian Averaging -/

section ComplexHilbert

variable {𝕜 : Type} [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]

/-- Thin wrapper around `E` for equipping `E` with a `𝕜`-Hermitian inner product without
creating a `NormedAddCommGroup` diamond with `E`'s original norm. -/
structure HilbertRenormOver (𝕜 : Type) (E : Type u) where
  val : E

namespace HilbertRenormOver

variable {𝕜 : Type} [RCLike 𝕜] {E : Type u} [AddCommGroup E] [Module 𝕜 E]

instance : Zero (HilbertRenormOver 𝕜 E) := ⟨⟨0⟩⟩
instance : Add (HilbertRenormOver 𝕜 E) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (HilbertRenormOver 𝕜 E) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (HilbertRenormOver 𝕜 E) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul 𝕜 (HilbertRenormOver 𝕜 E) := ⟨fun r x => ⟨r • x.val⟩⟩

omit [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] in
@[ext]
theorem ext {x y : HilbertRenormOver 𝕜 E} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup (HilbertRenormOver 𝕜 E) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.val)
  add_comm a b := ext (add_comm a.val b.val)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)

instance : Module 𝕜 (HilbertRenormOver 𝕜 E) where
  one_smul a := ext (one_smul 𝕜 a.val)
  mul_smul r s a := ext (mul_smul r s a.val)
  smul_zero r := ext (smul_zero r)
  smul_add r a b := ext (smul_add r a.val b.val)
  add_smul r s a := ext (add_smul r s a.val)
  zero_smul a := ext (zero_smul 𝕜 a.val)

end HilbertRenormOver

/-- Given a real symmetric coercive continuous bilinear form `B` on a `𝕜`-Banach space `E`
(`[RCLike 𝕜]`), Hermitian averaging `B₁(u,v) = B(u,v) + B(I•u, I•v)`,
`⟨u, v⟩_𝕜 = B₁(u, v) - I * B₁(u, I•v)` produces a `𝕜`-Hilbert space linearly homeomorphic to `E`. -/
theorem isIsomorphicToHilbert_over_of_real_bilinear {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hsymm : ∀ a b, B a b = B b a) {m M : ℝ} (hm : 0 < m)
    (hB : ∀ a, m * ‖a‖ ^ 2 ≤ B a a ∧ B a a ≤ M * ‖a‖ ^ 2) :
    IsIsomorphicToHilbert 𝕜 E := by
  let I : 𝕜 := RCLike.I
  let B₁ : E → E → ℝ := fun u v => B u v + B (I • u) (I • v)
  have hB₁_symm : ∀ u v, B₁ u v = B₁ v u := fun u v => by
    simp only [B₁, hsymm u v, hsymm (I • u) (I • v)]
  have hB₁_add_left : ∀ u₁ u₂ v, B₁ (u₁ + u₂) v = B₁ u₁ v + B₁ u₂ v := fun u₁ u₂ v => by
    simp only [B₁, smul_add, map_add, add_apply]; ring
  have hB₁_smul_left : ∀ (r : ℝ) u v, B₁ (r • u) v = r * B₁ u v := fun r u v => by
    have hcomm : I • (r • u) = r • (I • u) := by
      rw [← algebraMap_smul 𝕜 r u, smul_comm, algebraMap_smul]
    simp only [B₁, hcomm, map_smul, smul_apply, smul_eq_mul]; ring
  have hI_sq : I * I = -1 ∨ I = 0 := by
    rcases RCLike.I_mul_I_ax (K := 𝕜) with h0 | h1
    · exact Or.inr h0
    · exact Or.inl h1
  have hI_conj : starRingEnd 𝕜 I = -I := RCLike.conj_I
  have hI_mul_re : ∀ x : ℝ, RCLike.re (I * (x : 𝕜)) = 0 := fun x => by
    simp [I]
  have hB₁_I : ∀ u v, B₁ (I • u) (I • v) = ‖I‖ ^ 2 * B₁ u v := fun u v => by
    rcases hI_sq with hI | hI
    · have hInorm : ‖I‖ = 1 := by
        have h1 : ‖I‖ ^ 2 = 1 := by
          rw [sq, ← norm_mul, hI, norm_neg, norm_one]
        nlinarith [norm_nonneg I]
      simp only [B₁, smul_smul, hI, neg_smul, one_smul, map_neg, neg_apply,
        neg_neg, hInorm, one_pow, one_mul, add_comm]
    · simp only [B₁, hI, zero_smul, map_zero, norm_zero, sq, zero_mul, add_zero]
  have hB₁_I_skew : ∀ u v, B₁ (I • u) v = -B₁ u (I • v) := fun u v => by
    rcases hI_sq with hI | hI
    · simp only [B₁, smul_smul, hI, neg_smul, one_smul, map_neg, neg_apply]
      ring
    · simp only [B₁, hI, zero_smul, map_zero, zero_apply, add_zero, neg_zero]
  have hB₁_lo : ∀ u, m * ‖u‖ ^ 2 ≤ B₁ u u := fun u => by
    have h0 : 0 ≤ B (I • u) (I • u) :=
      (mul_nonneg hm.le (sq_nonneg ‖I • u‖)).trans (hB (I • u)).1
    change m * ‖u‖ ^ 2 ≤ B u u + B (I • u) (I • u)
    linarith [(hB u).1]
  have hB₁_hi : ∀ u, B₁ u u ≤ (1 + ‖I‖ ^ 2) * max M 0 * ‖u‖ ^ 2 := fun u => by
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    have h1 : B u u ≤ max M 0 * ‖u‖ ^ 2 :=
      (hB u).2.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (sq_nonneg _))
    have h2 : B (I • u) (I • u) ≤ max M 0 * (‖I‖ ^ 2 * ‖u‖ ^ 2) := by
      have := (hB (I • u)).2.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (sq_nonneg _))
      rwa [norm_smul, mul_pow] at this
    change B u u + B (I • u) (I • u) ≤ _
    linarith
  -- Sesquilinear form (conjugate-linear in 1st arg, linear in 2nd arg per Mathlib convention)
  let ip : E → E → 𝕜 := fun u v => (B₁ u v : 𝕜) - I * (B₁ u (I • v) : 𝕜)
  have hip_conj : ∀ u v, starRingEnd 𝕜 (ip v u) = ip u v := fun u v => by
    simp only [ip, map_sub, map_mul, RCLike.conj_ofReal, hI_conj]
    rw [hB₁_symm v u, hB₁_symm v (I • u), hB₁_I_skew u v, RCLike.ofReal_neg]
    ring
  have hip_re : ∀ u, RCLike.re (ip u u) = B₁ u u := fun u => by
    simp only [ip, map_sub, RCLike.ofReal_re, hI_mul_re, sub_zero]
  have hip_add_left : ∀ u₁ u₂ v, ip (u₁ + u₂) v = ip u₁ v + ip u₂ v := fun u₁ u₂ v => by
    simp only [ip, hB₁_add_left, RCLike.ofReal_add]; ring
  have hip_smul_left : ∀ (c : 𝕜) u v, ip (c • u) v = starRingEnd 𝕜 c * ip u v := by
    intro c u v
    have hc : c = (RCLike.re c : 𝕜) + (RCLike.im c : 𝕜) * I := (RCLike.re_add_im c).symm
    have hconj : starRingEnd 𝕜 c = (RCLike.re c : 𝕜) - (RCLike.im c : 𝕜) * I := by
      conv_lhs => rw [hc]
      simp only [map_add, map_mul, RCLike.conj_ofReal, hI_conj, mul_neg, sub_eq_add_neg]
    have hsmul_eq : c • u = (RCLike.re c) • u + (RCLike.im c) • (I • u) := by
      conv_lhs => rw [hc]
      rw [add_smul, mul_smul]
      simp only [algebraMap_smul]
    rw [hsmul_eq, hip_add_left, hconj]
    have hreal : ∀ (r : ℝ) (w : E), ip (r • w) v = (r : 𝕜) * ip w v := fun r w => by
      simp only [ip, hB₁_smul_left, RCLike.ofReal_mul]; ring
    rw [hreal (RCLike.re c) u, hreal (RCLike.im c) (I • u)]
    have hI_ip : ip (I • u) v = -I * ip u v := by
      rcases hI_sq with hI | hI
      · simp only [ip]
        have h1 : B₁ (I • u) (I • v) = B₁ u v := by
          have := hB₁_I u v
          have hIn : ‖I‖ = 1 := by
            have : ‖I‖ ^ 2 = 1 := by rw [sq, ← norm_mul, hI, norm_neg, norm_one]
            nlinarith [norm_nonneg I]
          rwa [hIn, one_pow, one_mul] at this
        rw [h1, hB₁_I_skew u v, RCLike.ofReal_neg]
        calc -(B₁ u (I • v) : 𝕜) - I * (B₁ u v : 𝕜)
            = -I * (B₁ u v : 𝕜) + I * I * (B₁ u (I • v) : 𝕜) := by
              rw [hI]; ring
          _ = -I * ((B₁ u v : 𝕜) - I * (B₁ u (I • v) : 𝕜)) := by ring
      · simp only [ip, hI, zero_smul, zero_mul, neg_zero, sub_zero, B₁, map_zero,
          zero_apply, add_zero]
    rw [hI_ip]
    ring
  let cd : InnerProductSpace.Core 𝕜 (HilbertRenormOver 𝕜 E) :=
    { inner := fun x y => ip x.val y.val
      conj_inner_symm := fun x y => hip_conj x.val y.val
      re_inner_nonneg := fun x => by
        rw [hip_re]
        exact (mul_nonneg hm.le (sq_nonneg ‖x.val‖)).trans (hB₁_lo x.val)
      add_left := fun x y z => hip_add_left x.val y.val z.val
      smul_left := fun x y c => hip_smul_left c x.val y.val
      definite := fun x hx => by
        have hre : B₁ x.val x.val = 0 := by
          have := congrArg RCLike.re hx
          simpa [hip_re] using this
        have h1 : m * ‖x.val‖ ^ 2 ≤ 0 := by linarith [hB₁_lo x.val]
        have h2 : ‖x.val‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hm
        have h3 : ‖x.val‖ = 0 := by nlinarith [sq_nonneg ‖x.val‖, norm_nonneg x.val]
        exact HilbertRenormOver.ext (norm_eq_zero.mp h3) }
  let : NormedAddCommGroup (HilbertRenormOver 𝕜 E) := cd.toNormedAddCommGroup
  let : NormedSpace 𝕜 (HilbertRenormOver 𝕜 E) :=
    { norm_smul_le := fun c x => by
        change Real.sqrt (RCLike.re (ip (c • x.val) (c • x.val))) ≤
          ‖c‖ * Real.sqrt (RCLike.re (ip x.val x.val))
        have hip_cc : ip (c • x.val) (c • x.val) = ((‖c‖ ^ 2 : ℝ) : 𝕜) * ip x.val x.val := by
          have h1 := hip_smul_left c x.val (c • x.val)
          have h2 : ip x.val (c • x.val) = c * ip x.val x.val := by
            rw [← hip_conj, hip_smul_left, map_mul, RingHomCompTriple.comp_apply,
              RingHom.id_apply, hip_conj]
          rw [h1, h2, ← mul_assoc, RCLike.conj_mul, RCLike.ofReal_pow]
        rw [hip_cc, RCLike.re_ofReal_mul, Real.sqrt_mul (sq_nonneg ‖c‖),
          Real.sqrt_sq (norm_nonneg c)] }
  let : InnerProductSpace 𝕜 (HilbertRenormOver 𝕜 E) :=
    { toNormedSpace := inferInstance
      inner := fun x y => ip x.val y.val
      norm_sq_eq_re_inner := fun x => by
        change (Real.sqrt (RCLike.re (ip x.val x.val))) ^ 2 = RCLike.re (ip x.val x.val)
        exact Real.sq_sqrt (cd.re_inner_nonneg x)
      conj_inner_symm := cd.conj_inner_symm
      add_left := cd.add_left
      smul_left := cd.smul_left }
  set M' : ℝ := (1 + ‖I‖ ^ 2) * max M 0
  have hM'0 : 0 ≤ M' := by positivity
  let eLin : E ≃ₗ[𝕜] HilbertRenormOver 𝕜 E :=
    { toFun := HilbertRenormOver.mk
      invFun := HilbertRenormOver.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hnorm_eq : ∀ a : E, ‖(HilbertRenormOver.mk a : HilbertRenormOver 𝕜 E)‖ = Real.sqrt (B₁ a a) := by
    intro a
    change Real.sqrt (RCLike.re (ip a a)) = Real.sqrt (B₁ a a)
    rw [hip_re]
  have hcont_to : Continuous eLin := by
    let hclm := LinearMap.mkContinuous eLin.toLinearMap (Real.sqrt M') fun a => by
      change ‖(HilbertRenormOver.mk a : HilbertRenormOver 𝕜 E)‖ ≤ Real.sqrt M' * ‖a‖
      rw [hnorm_eq]
      calc Real.sqrt (B₁ a a) ≤ Real.sqrt (M' * ‖a‖ ^ 2) := Real.sqrt_le_sqrt (hB₁_hi a)
        _ = Real.sqrt M' * Real.sqrt (‖a‖ ^ 2) := Real.sqrt_mul hM'0 (‖a‖ ^ 2)
        _ = Real.sqrt M' * ‖a‖ := by rw [Real.sqrt_sq (norm_nonneg a)]
    exact hclm.continuous.congr fun _ => rfl
  have hcont_inv : Continuous eLin.symm := by
    let hclm := LinearMap.mkContinuous eLin.symm.toLinearMap (Real.sqrt m)⁻¹ fun b => by
      change ‖b.val‖ ≤ (Real.sqrt m)⁻¹ * ‖b‖
      rw [show b = HilbertRenormOver.mk b.val from rfl, hnorm_eq]
      have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
      have h1 : Real.sqrt m * ‖b.val‖ ≤ Real.sqrt (B₁ b.val b.val) := by
        calc Real.sqrt m * ‖b.val‖ = Real.sqrt m * Real.sqrt (‖b.val‖ ^ 2) := by
              rw [Real.sqrt_sq (norm_nonneg b.val)]
          _ = Real.sqrt (m * ‖b.val‖ ^ 2) := (Real.sqrt_mul hm.le (‖b.val‖ ^ 2)).symm
          _ ≤ Real.sqrt (B₁ b.val b.val) := Real.sqrt_le_sqrt (hB₁_lo b.val)
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hsm.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hsm.ne', one_mul] at h2
    exact hclm.continuous.congr fun _ => rfl
  let eCL : E ≃L[𝕜] HilbertRenormOver 𝕜 E :=
    { eLin with
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }
  have : CompleteSpace (HilbertRenormOver 𝕜 E) :=
    UniformSpace.complete_of_cauchySeq_tendsto fun u hu => by
      have hv : CauchySeq (fun n => eCL.symm (u n)) :=
        eCL.symm.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hv
      refine ⟨eCL x, ?_⟩
      simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
        (eCL.continuous.tendsto x).comp hx
  exact ⟨HilbertRenormOver 𝕜 E, inferInstance, inferInstance, inferInstance, ⟨eCL⟩⟩

/-- Every uniformly convex complete `𝕜`-Banach space whose underlying real norm is `Λ`-LT
(`Λ ≥ 1`) is linearly isomorphic to a `𝕜`-Hilbert space (no Kwapień needed). -/
theorem isIsomorphicToHilbert_over_of_lt [UniformConvexSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) : IsIsomorphicToHilbert 𝕜 E := by
  by_cases hnt : Nontrivial E
  · obtain ⟨w, hw0⟩ := exists_ne (0 : E)
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    let x₀ : E := ‖w‖⁻¹ • w
    have hx₀ : ‖x₀‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwpos, inv_mul_cancel₀ hwpos.ne']
    obtain ⟨J, hJ, -⟩ := lt_exists_J hLT
    have hG := hasFDerivAt_half_norm_sq_of_lt hLT hJ
    obtain ⟨H_sq, hH_sq⟩ := hasFDerivAt_G_sq_at_unit hLT hJ hx₀
    have hc : 0 < modulusOfConvexity E (1 / (4 * Λ)) :=
      modulusOfConvexity_pos (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
    obtain ⟨B, hsymm, m, hm, M, hB⟩ :=
      corollaryC hLT modulusOfConvexity_monotoneOn modulusOfConvexity_ineq hc hG hx₀ hH_sq
    exact isIsomorphicToHilbert_over_of_real_bilinear hsymm hm hB
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    let : InnerProductSpace 𝕜 E :=
      { toNormedSpace := inferInstance
        inner := fun _ _ => 0
        norm_sq_eq_re_inner := fun x => by simp [Subsingleton.elim x 0]
        conj_inner_symm := fun _ _ => by simp
        add_left := fun _ _ _ => by simp
        smul_left := fun _ _ _ => by simp }
    exact ⟨E, inferInstance, inferInstance, inferInstance, ⟨ContinuousLinearEquiv.refl 𝕜 E⟩⟩

end ComplexHilbert

/-! ## 4. Bi-Lipschitz Duality and Dual `Λ*`-LT over `[RCLike 𝕜]` (Part I Lemma 1) -/

section DualLT

variable {𝕜 : Type} [RCLike 𝕜]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] [UniformConvexSpace E]

omit [CompleteSpace E] in
/-- Part I Lemma 1(1): every uniformly convex `Λ`-LT space (`Λ ≥ 1`) has a unique bi-Lipschitz
real duality map on its unit sphere. -/
theorem biLipschitz_duality_of_lt {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive E Λ) :
    ∃ c L : ℝ, 0 < c ∧ 0 < L ∧
      (∀ y : E, ‖y‖ = 1 → ∃! f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ f y = 1) ∧
      ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∀ fx fy : StrongDual ℝ E,
        (‖fx‖ ≤ 1 ∧ fx x = 1) → (‖fy‖ ≤ 1 ∧ fy y = 1) →
        c * ‖x - y‖ ≤ ‖fx - fy‖ ∧ ‖fx - fy‖ ≤ L * ‖x - y‖ := by
  by_cases hnt : Nontrivial E
  · obtain ⟨J, hJ, hsmooth⟩ := lt_exists_J hLT
    have hc : 0 < modulusOfConvexity E (1 / (4 * Λ)) :=
      modulusOfConvexity_pos (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
    refine ⟨modulusOfConvexity E (1 / (4 * Λ)), Λ, hc, by linarith, ?_, ?_⟩
    · intro y hy
      exact ⟨J y, hJ y hy, fun f hf => hsmooth y hy f hf.1 hf.2⟩
    · intro x y hx hy fx fy hfx hfy
      have hfx_eq : fx = J x := hsmooth x hx fx hfx.1 hfx.2
      have hfy_eq : fy = J y := hsmooth y hy fy hfy.1 hfy.2
      rw [hfx_eq, hfy_eq]
      exact theoremA_canonical modulusOfConvexity_monotoneOn modulusOfConvexity_ineq
        J hJ hsmooth hLT hx hy
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨1, 1, one_pos, one_pos, ?_, ?_⟩
    · intro y hy; exfalso; rw [Subsingleton.elim y 0, norm_zero] at hy; norm_num at hy
    · intro x _ hx; exfalso; rw [Subsingleton.elim x 0, norm_zero] at hx; norm_num at hx

/-- `𝕜`-linear dual precomposition `φ ↦ φ ∘ T⁻¹` as a `𝕜`-linear isometry equivalence of
`StrongDual 𝕜 E`. -/
noncomputable def dualPrecompOver (T : E ≃ₗᵢ[𝕜] E) : StrongDual 𝕜 E ≃ₗᵢ[𝕜] StrongDual 𝕜 E where
  toFun φ := φ.comp (T.symm : E →L[𝕜] E)
  invFun φ := φ.comp (T : E →L[𝕜] E)
  map_add' _ _ := ContinuousLinearMap.add_comp _ _ _
  map_smul' _ _ := ContinuousLinearMap.smul_comp _ _ _
  left_inv φ := by ext z; simp
  right_inv φ := by ext z; simp
  norm_map' φ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      calc ‖φ (T.symm z)‖ ≤ ‖φ‖ * ‖T.symm z‖ := φ.le_opNorm _
        _ = ‖φ‖ * ‖z‖ := by rw [T.symm.norm_map]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      calc ‖φ z‖ = ‖φ.comp (T.symm : E →L[𝕜] E) (T z)‖ := by simp
        _ ≤ ‖φ.comp (T.symm : E →L[𝕜] E)‖ * ‖T z‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖φ.comp (T.symm : E →L[𝕜] E)‖ * ‖z‖ := by rw [T.norm_map]

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] [UniformConvexSpace E] in
theorem norm_dualPrecompOver_sub_id_le (T : E ≃ₗᵢ[𝕜] E) :
    ‖((dualPrecompOver T : StrongDual 𝕜 E ≃ₗᵢ[𝕜] StrongDual 𝕜 E) :
        StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) - ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E)‖ ≤
      ‖(T : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E‖ := by
  set ε := ‖(T : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have hval : (((dualPrecompOver T : StrongDual 𝕜 E ≃ₗᵢ[𝕜] StrongDual 𝕜 E) :
        StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) - ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E))
        φ z = -φ (((T : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E) (T.symm z)) := by
    change φ (T.symm z) - φ z = -φ (T (T.symm z) - T.symm z)
    rw [T.apply_symm_apply, map_sub]; abel
  rw [hval, norm_neg]
  calc ‖φ (((T : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E) (T.symm z))‖
      ≤ ‖φ‖ * ‖((T : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E) (T.symm z)‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * (ε * ‖T.symm z‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ε * ‖φ‖ * ‖z‖ := by rw [T.symm.norm_map]; ring

/-- Part I Lemma 1(2) over `𝕜 = ℝ` or `ℂ`: if `E` is complete, uniformly convex, and `Λ`-LT over
`𝕜` (`Λ ≥ 1`), then `StrongDual 𝕜 E` is `Λ*`-LT over `𝕜` for some `Λ* ≥ 1`. -/
theorem dual_isLipschitzTransitiveOver {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitiveOver 𝕜 E Λ) :
    ∃ Λstar : ℝ, 1 ≤ Λstar ∧ IsLipschitzTransitiveOver 𝕜 (StrongDual 𝕜 E) Λstar := by
  by_cases hnt : Nontrivial E
  · have hLT_real : IsLipschitzTransitive E Λ := isLipschitzTransitive_of_over hLT
    obtain ⟨J, hJ, hsmooth⟩ := lt_exists_J hLT_real
    have hc : 0 < modulusOfConvexity E (1 / (4 * Λ)) :=
      modulusOfConvexity_pos (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
    refine ⟨max 1 (Λ / modulusOfConvexity E (1 / (4 * Λ))), le_max_left _ _, fun φ ψ hφ hψ => ?_⟩
    -- Map `φ, ψ ∈ StrongDual 𝕜 E` isometrically to `StrongDual ℝ E` via `RCLike.reCLM`.
    let toRealDual : StrongDual 𝕜 E →ₗ[ℝ] StrongDual ℝ E :=
      { toFun := fun f => RCLike.reCLM.comp (f.restrictScalars ℝ)
        map_add' := fun f g => by ext z; simp
        map_smul' := fun r f => by ext z; simp }
    let fromRealDual : StrongDual ℝ E →ₗ[ℝ] StrongDual 𝕜 E :=
      { toFun := fun g =>
          LinearMap.mkContinuous
            { toFun := fun z => (g z : 𝕜) - RCLike.I * (g ((RCLike.I : 𝕜) • z) : 𝕜)
              map_add' := fun u v => by simp; ring
              map_smul' := fun c u => by
                have hc : c = (RCLike.re c : 𝕜) + (RCLike.im c : 𝕜) * RCLike.I := (RCLike.re_add_im c).symm
                have hsmul : c • u = RCLike.re c • u + RCLike.im c • ((RCLike.I : 𝕜) • u) := by
                  conv_lhs => rw [hc]
                  rw [add_smul, mul_smul]; simp only [algebraMap_smul]
                have hI_comm : (RCLike.I : 𝕜) • (RCLike.re c • u) = RCLike.re c • ((RCLike.I : 𝕜) • u) := by
                  rw [← algebraMap_smul 𝕜 (RCLike.re c) u, smul_comm, algebraMap_smul]
                have hI_comm2 : (RCLike.I : 𝕜) • (RCLike.im c • ((RCLike.I : 𝕜) • u)) =
                    RCLike.im c • ((RCLike.I : 𝕜) • ((RCLike.I : 𝕜) • u)) := by
                  rw [← algebraMap_smul 𝕜 (RCLike.im c), smul_comm, algebraMap_smul]
                have hg1 : g (c • u) = RCLike.re c * g u + RCLike.im c * g ((RCLike.I : 𝕜) • u) := by
                  rw [hsmul, g.map_add, g.map_smul, g.map_smul, smul_eq_mul, smul_eq_mul]
                have hg2 : g ((RCLike.I : 𝕜) • (c • u)) =
                    RCLike.re c * g ((RCLike.I : 𝕜) • u) + RCLike.im c * g (((RCLike.I : 𝕜) * RCLike.I) • u) := by
                  rw [hsmul, smul_add, hI_comm, hI_comm2, g.map_add, g.map_smul, g.map_smul,
                    smul_eq_mul, smul_eq_mul, smul_smul]
                change (g (c • u) : 𝕜) - RCLike.I * (g ((RCLike.I : 𝕜) • (c • u)) : 𝕜) =
                  c * ((g u : 𝕜) - RCLike.I * (g ((RCLike.I : 𝕜) • u) : 𝕜))
                rw [hg1, hg2]
                rcases RCLike.I_mul_I_ax (K := 𝕜) with hI0 | hI1
                · rw [hI0, zero_smul, g.map_zero, mul_zero, add_zero, zero_mul, sub_zero,
                    RCLike.ofReal_mul]
                  conv_rhs => rw [hc, hI0, mul_zero, add_zero, zero_mul, sub_zero]
                · rw [hI1, neg_one_smul, g.map_neg]
                  simp only [RCLike.ofReal_add, RCLike.ofReal_mul, RCLike.ofReal_neg]
                  conv_rhs => rw [hc]
                  have : RCLike.I * RCLike.I = (-1 : 𝕜) := hI1
                  linear_combination (RCLike.im c : 𝕜) * (g ((RCLike.I : 𝕜) • u) : 𝕜) * this }
            ((1 + ‖(RCLike.I : 𝕜)‖) * ‖g‖) fun z => by
              calc ‖(g z : 𝕜) - RCLike.I * (g ((RCLike.I : 𝕜) • z) : 𝕜)‖
                  ≤ ‖(g z : 𝕜)‖ + ‖RCLike.I * (g ((RCLike.I : 𝕜) • z) : 𝕜)‖ := norm_sub_le _ _
                _ = |g z| + ‖(RCLike.I : 𝕜)‖ * |g ((RCLike.I : 𝕜) • z)| := by
                    rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
                _ ≤ ‖g‖ * ‖z‖ + ‖(RCLike.I : 𝕜)‖ * (‖g‖ * ‖(RCLike.I : 𝕜) • z‖) := by
                    refine add_le_add (by simpa [Real.norm_eq_abs] using g.le_opNorm z) ?_
                    exact mul_le_mul_of_nonneg_left
                      (by simpa [Real.norm_eq_abs] using g.le_opNorm _) (norm_nonneg _)
                _ ≤ (1 + ‖(RCLike.I : 𝕜)‖) * ‖g‖ * ‖z‖ := by
                    rw [norm_smul]
                    have hI_le : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
                      rcases RCLike.I_mul_I_ax (K := 𝕜) with h0 | h1
                      · rw [h0, norm_zero]; norm_num
                      · have : ‖(RCLike.I : 𝕜)‖ ^ 2 = 1 := by rw [sq, ← norm_mul, h1, norm_neg, norm_one]
                        nlinarith [norm_nonneg (RCLike.I : 𝕜)]
                    have hI_sq : ‖(RCLike.I : 𝕜)‖ * ‖(RCLike.I : 𝕜)‖ ≤ ‖(RCLike.I : 𝕜)‖ :=
                      mul_le_of_le_one_left (norm_nonneg _) hI_le
                    have hterm : ‖(RCLike.I : 𝕜)‖ * (‖g‖ * (‖(RCLike.I : 𝕜)‖ * ‖z‖)) ≤
                        ‖(RCLike.I : 𝕜)‖ * (‖g‖ * ‖z‖) := by
                      calc ‖(RCLike.I : 𝕜)‖ * (‖g‖ * (‖(RCLike.I : 𝕜)‖ * ‖z‖))
                          = (‖(RCLike.I : 𝕜)‖ * ‖(RCLike.I : 𝕜)‖) * (‖g‖ * ‖z‖) := by ring
                        _ ≤ ‖(RCLike.I : 𝕜)‖ * (‖g‖ * ‖z‖) :=
                            mul_le_mul_of_nonneg_right hI_sq (by positivity)
                    linarith
        map_add' := fun f g => by ext z; simp; ring
        map_smul' := fun r f => by
          ext z
          change ((r * f z : ℝ) : 𝕜) - RCLike.I * ((r * f ((RCLike.I : 𝕜) • z) : ℝ) : 𝕜) =
            r • ((f z : 𝕜) - RCLike.I * (f ((RCLike.I : 𝕜) • z) : 𝕜))
          rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul, RCLike.ofReal_mul]; ring }
    have hreDual_norm : ∀ f : StrongDual 𝕜 E, ‖toRealDual f‖ = ‖f‖ := fun f => by
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun z => ?_
        change |RCLike.re (f z)| ≤ ‖f‖ * ‖z‖
        exact (RCLike.abs_re_le_norm (f z)).trans (f.le_opNorm z)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
        by_cases hfz : f z = 0
        · rw [hfz, norm_zero]; positivity
        · let u : 𝕜 := (‖f z‖ : 𝕜)⁻¹ * starRingEnd 𝕜 (f z)
          have hu1 : ‖u‖ = 1 := by
            rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hfz),
              RCLike.norm_conj, inv_mul_cancel₀ (norm_pos_iff.mpr hfz).ne']
          have hval : f (u • z) = (‖f z‖ : 𝕜) := by
            rw [map_smul, smul_eq_mul]
            simp only [u, mul_assoc, RCLike.conj_mul]
            have hne : (‖f z‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr hfz).ne'
            rw [sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
          have hre_val : toRealDual f (u • z) = ‖f z‖ := by
            change RCLike.re (f (u • z)) = ‖f z‖
            rw [hval, RCLike.ofReal_re]
          have hle := (toRealDual f).le_opNorm (u • z)
          rw [hre_val, norm_smul, hu1, one_mul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hle
          exact hle
    let reDual : StrongDual 𝕜 E ≃ₗᵢ[ℝ] StrongDual ℝ E :=
      { toFun := toRealDual
        invFun := fromRealDual
        left_inv := fun f => by
          ext z
          change (RCLike.re (f z) : 𝕜) - RCLike.I * (RCLike.re (f ((RCLike.I : 𝕜) • z)) : 𝕜) = f z
          rw [map_smul, smul_eq_mul, RCLike.I_mul_re, RCLike.ofReal_neg, mul_neg, sub_neg_eq_add,
            mul_comm RCLike.I, RCLike.re_add_im]
        right_inv := fun g => by
          ext z
          change RCLike.re ((g z : 𝕜) - RCLike.I * (g ((RCLike.I : 𝕜) • z) : 𝕜)) = g z
          simp
        map_add' := toRealDual.map_add
        map_smul' := toRealDual.map_smul
        norm_map' := hreDual_norm }
    have hφr : ‖reDual φ‖ = 1 := by rw [reDual.norm_map, hφ]
    have hψr : ‖reDual ψ‖ = 1 := by rw [reDual.norm_map, hψ]
    obtain ⟨x, hx, hφx⟩ := exists_eq_J_of_norm_eq_one modulusOfConvexity_monotoneOn
      (fun r hr0 hr2 => modulusOfConvexity_pos hr0 hr2) modulusOfConvexity_ineq J hsmooth hφr
    obtain ⟨y, hy, hψy⟩ := exists_eq_J_of_norm_eq_one modulusOfConvexity_monotoneOn
      (fun r hr0 hr2 => modulusOfConvexity_pos hr0 hr2) modulusOfConvexity_ineq J hsmooth hψr
    obtain ⟨T, hTxy, hTn⟩ := hLT x y hx hy
    refine ⟨dualPrecompOver T, ?_, ?_⟩
    · apply reDual.injective
      have hcomm : reDual (dualPrecompOver T φ) = dualPrecomp (restrictScalarsLIE T) (reDual φ) := by
        ext z; rfl
      have hTx' : (restrictScalarsLIE T) x = y := hTxy
      rw [hcomm, hφx, dualPrecomp_apply_J J hJ hsmooth (restrictScalarsLIE T) hx, hTx', ← hψy]
    · have hlow := (theoremA_canonical modulusOfConvexity_monotoneOn modulusOfConvexity_ineq
        J hJ hsmooth hLT_real hx hy).1
      rw [← hφx, ← hψy, ← map_sub, reDual.norm_map] at hlow
      have hxy : ‖x - y‖ ≤ ‖φ - ψ‖ / modulusOfConvexity E (1 / (4 * Λ)) := by
        rw [le_div_iff₀ hc, mul_comm]; exact hlow
      calc ‖((dualPrecompOver T : StrongDual 𝕜 E ≃ₗᵢ[𝕜] StrongDual 𝕜 E) :
              StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) - ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E)‖
          ≤ ‖(T : E →L[𝕜] E) - ContinuousLinearMap.id 𝕜 E‖ := norm_dualPrecompOver_sub_id_le T
        _ ≤ Λ * ‖x - y‖ := hTn
        _ ≤ Λ * (‖φ - ψ‖ / modulusOfConvexity E (1 / (4 * Λ))) :=
            mul_le_mul_of_nonneg_left hxy (by linarith)
        _ = (Λ / modulusOfConvexity E (1 / (4 * Λ))) * ‖φ - ψ‖ := by ring
        _ ≤ max 1 (Λ / modulusOfConvexity E (1 / (4 * Λ))) * ‖φ - ψ‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨1, le_refl 1, fun φ _ hφ _ => ?_⟩
    exfalso
    have h0 : φ = 0 := by ext x; rw [Subsingleton.elim x 0, map_zero, zero_apply]
    rw [h0, norm_zero] at hφ; norm_num at hφ

end DualLT

/-! ## 5. Infinitesimal Transitivity and Norm-1 Retraction Permanence (Part I Lemma 2) -/

section InfinitesimalTransitivity

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [UniformConvexSpace E]

/-- Part I Lemma 2(1): in a complete uniformly convex `Λ`-LT real Banach space (`Λ ≥ 1`), every
unit `x` and tangent vector `v ∈ ker J_E(x)` lift to a skew-Hermitian generator `S` with
`IsExpSkewHermitian S`, `S x = v`, and `‖S‖ ≤ Λ * ‖v‖`. -/
theorem exists_skew_lift_of_lt {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive E Λ)
    {x v : E} (hx : ‖x‖ = 1) {fx : StrongDual ℝ E} (hfx : ‖fx‖ ≤ 1 ∧ fx x = 1) (hv : fx v = 0) :
    ∃ S : E →L[ℝ] E, IsExpSkewHermitian S ∧ S x = v ∧ ‖S‖ ≤ Λ * ‖v‖ := by
  by_cases hv0 : v = 0
  · subst hv0
    refine ⟨0, fun t z => by simp [NormedSpace.exp_zero], by simp, by simp⟩
  -- Reduce to unit `v` by scaling
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  suffices hunit : ∀ w : E, ‖w‖ = 1 → fx w = 0 →
      ∃ S : E →L[ℝ] E, IsExpSkewHermitian S ∧ S x = w ∧ ‖S‖ ≤ Λ by
    obtain ⟨S0, hS0_skew, hS0x, hS0n⟩ := hunit (‖v‖⁻¹ • v)
      (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne'])
      (by rw [map_smul, hv, smul_zero])
    refine ⟨‖v‖ • S0, ?_, ?_, ?_⟩
    · intro t z
      have : t • (‖v‖ • S0) = (t * ‖v‖) • S0 := by rw [smul_smul]
      rw [this]; exact hS0_skew (t * ‖v‖) z
    · rw [smul_apply, hS0x, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hS0n hv_pos.le
  intro w hw hfw
  -- Choose sequence `t_k = 1 / (4 Λ (k + 1))`
  let t : ℕ → ℝ := fun k => 1 / (4 * Λ * ((k : ℝ) + 1))
  have ht_pos : ∀ k, 0 < t k := fun k => by positivity
  have h4Λt : ∀ k, 4 * Λ ^ 2 * (t k) ^ 2 < 1 := fun k => by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 4 * Λ ^ 2 * (t k) ^ 2 = 1 / (4 * ((k : ℝ) + 1) ^ 2) := by
      simp only [t]; field_simp
    rw [h1, div_lt_one (by positivity)]
    nlinarith
  have hnorm_lo : ∀ k, 1 ≤ ‖x + t k • w‖ := fun k => by
    have := apply_le_norm_of_norm_le_one hfx.1 (x + t k • w)
    rw [map_add, map_smul, hfx.2, hfw, smul_zero, add_zero] at this
    exact this
  have hnorm_hi : ∀ k, ‖x + t k • w‖ ≤ 1 / (1 - 4 * Λ ^ 2 * (t k) ^ 2) := fun k => by
    have := lt_norm_upper hLT hx hw.le hfx.1 hfx.2 (ht_pos k) (h4Λt k)
    rwa [hfw, mul_zero, add_zero] at this
  let y : ℕ → E := fun k => ‖x + t k • w‖⁻¹ • (x + t k • w)
  have hy1 : ∀ k, ‖y k‖ = 1 := fun k => by
    have hpos : 0 < ‖x + t k • w‖ := lt_of_lt_of_le one_pos (hnorm_lo k)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hchoose : ∀ k, ∃ T : E ≃ₗᵢ[ℝ] E, T x = y k ∧
      ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ Λ * ‖x - y k‖ :=
    fun k => hLT x (y k) hx (hy1 k)
  choose T hTxy hTn using hchoose
  let S_seq : ℕ → E →L[ℝ] E := fun k =>
    (t k)⁻¹ • ((T k : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E)
  -- Show `(y k - x) / t k → w` and `‖S_seq k‖ ≤ Λ * (1 + ε_k)` with `ε_k → 0`
  have ht_zero : Tendsto t atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : t = fun k : ℕ => (1 / (4 * Λ)) * (1 / ((k : ℝ) + 1)) := by
      ext k; simp only [t]
      have h1 : (4 * Λ : ℝ) ≠ 0 := by positivity
      have h2' : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h1, h2']
    rw [h2]; simpa using h1.const_mul (1 / (4 * Λ))
  have hdiff_ratio : Tendsto (fun k => (t k)⁻¹ • (y k - x)) atTop (nhds w) := by
    have hnorm_err : ∀ k, ‖(t k)⁻¹ • (y k - x) - w‖ ≤
        4 * Λ ^ 2 * t k / (1 - 4 * Λ ^ 2 * (t k) ^ 2) * (1 + t k) := by
      intro k
      set N := ‖x + t k • w‖
      have hN1 : 1 ≤ N := hnorm_lo k
      have hN0 : 0 < N := by linarith
      have hNhi : N ≤ 1 / (1 - 4 * Λ ^ 2 * (t k) ^ 2) := hnorm_hi k
      have hden : 0 < 1 - 4 * Λ ^ 2 * (t k) ^ 2 := sub_pos.mpr (h4Λt k)
      have hNsub : N - 1 ≤ 4 * Λ ^ 2 * (t k) ^ 2 / (1 - 4 * Λ ^ 2 * (t k) ^ 2) := by
        calc N - 1 ≤ 1 / (1 - 4 * Λ ^ 2 * (t k) ^ 2) - 1 := sub_le_sub_right hNhi 1
          _ = 4 * Λ ^ 2 * (t k) ^ 2 / (1 - 4 * Λ ^ 2 * (t k) ^ 2) := by field_simp; ring
      have hrew : (t k)⁻¹ • (y k - x) - w =
          ((t k)⁻¹ * (N⁻¹ - 1)) • (x + t k • w) := by
        simp only [y, N]
        have h1 : N⁻¹ • (x + t k • w) - x = (N⁻¹ - 1) • (x + t k • w) + t k • w := by
          rw [sub_smul, one_smul]; abel
        rw [h1, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (ht_pos k).ne', one_smul]
        abel
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (ht_pos k)]
      have habs : |N⁻¹ - 1| ≤ N - 1 := by
        have hinv : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
        rw [abs_of_nonpos (sub_nonpos.mpr hinv), neg_sub]
        have : N⁻¹ * N = 1 := inv_mul_cancel₀ hN0.ne'
        nlinarith
      have hxtw : ‖x + t k • w‖ ≤ 1 + t k := by
        calc ‖x + t k • w‖ ≤ ‖x‖ + ‖t k • w‖ := norm_add_le _ _
          _ = 1 + t k := by rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos k), hw, mul_one]
      calc (t k)⁻¹ * |N⁻¹ - 1| * ‖x + t k • w‖
          ≤ (t k)⁻¹ * (4 * Λ ^ 2 * (t k) ^ 2 / (1 - 4 * Λ ^ 2 * (t k) ^ 2)) * (1 + t k) := by
            gcongr; exact habs.trans hNsub
        _ = 4 * Λ ^ 2 * t k / (1 - 4 * Λ ^ 2 * (t k) ^ 2) * (1 + t k) := by
            field_simp [(ht_pos k).ne']
    have hrhs_zero : Tendsto (fun k => 4 * Λ ^ 2 * t k / (1 - 4 * Λ ^ 2 * (t k) ^ 2) * (1 + t k))
        atTop (nhds 0) := by
      have hnum : Tendsto (fun k => 4 * Λ ^ 2 * t k) atTop (nhds 0) := by
        simpa using ht_zero.const_mul (4 * Λ ^ 2)
      have hden : Tendsto (fun k => 1 - 4 * Λ ^ 2 * (t k) ^ 2) atTop (nhds 1) := by
        have hsq : Tendsto (fun k => 4 * Λ ^ 2 * (t k) ^ 2) atTop (nhds 0) := by
          simpa using (ht_zero.pow 2).const_mul (4 * Λ ^ 2)
        simpa using tendsto_const_nhds.sub hsq
      have h1t : Tendsto (fun k => 1 + t k) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add ht_zero
      simpa using (hnum.div hden one_ne_zero).mul h1t
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hrhs_zero.eventually (Iio_mem_nhds hε)] with k hk
    rw [dist_eq_norm]
    exact (hnorm_err k).trans_lt hk
  -- Operator norm bound: `‖S_seq k‖ ≤ Λ * ‖(t k)⁻¹ • (y k - x)‖ → Λ`.
  have hS_norm_le : ∀ k, ‖S_seq k‖ ≤ Λ * ‖(t k)⁻¹ • (y k - x)‖ := fun k => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (ht_pos k), norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos (ht_pos k), norm_sub_rev (y k) x]
    calc (t k)⁻¹ * ‖(T k : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖
        ≤ (t k)⁻¹ * (Λ * ‖x - y k‖) := mul_le_mul_of_nonneg_left (hTn k) (by positivity)
      _ = Λ * ((t k)⁻¹ * ‖x - y k‖) := by ring
  have hS_bdd : ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), ‖S_seq k‖ ≤ Λ + 1 := by
    have hnorm_lim : Tendsto (fun k => ‖(t k)⁻¹ • (y k - x)‖) atTop (nhds 1) := by
      simpa [hw] using hdiff_ratio.norm
    have hlt1 : (1 : ℝ) < 1 + 1 / Λ := by
      have : 0 < 1 / Λ := by positivity
      linarith
    have hev : ∀ᶠ k in atTop, ‖(t k)⁻¹ • (y k - x)‖ ≤ 1 + 1 / Λ :=
      (hnorm_lim.eventually (Iio_mem_nhds hlt1)).mono fun _ h => h.le
    refine Filter.Eventually.mono (hyperfilter_le_atTop hev) fun k hk => ?_
    calc ‖S_seq k‖ ≤ Λ * ‖(t k)⁻¹ • (y k - x)‖ := hS_norm_le k
      _ ≤ Λ * (1 + 1 / Λ) := mul_le_mul_of_nonneg_left hk (by linarith)
      _ = Λ + 1 := by field_simp
  -- Take WOT ultralimit along `Filter.hyperfilter ℕ` via baseline `WOTCompact`!
  obtain ⟨S, _, hS_lim⟩ := exists_tendsto_ultrafilter_apply
    (inclusionInDoubleDual_surjective (Y := E)) (Filter.hyperfilter ℕ) hS_bdd
  -- Exact norm bound `‖S‖ ≤ Λ`
  have hS_norm : ‖S‖ ≤ Λ := by
    refine norm_le_of_tendsto_apply_of_forall_pos hS_lim fun ε hε => ?_
    have hnorm_lim : Tendsto (fun k => ‖(t k)⁻¹ • (y k - x)‖) atTop (nhds 1) := by
      simpa [hw] using hdiff_ratio.norm
    have hev : ∀ᶠ k in atTop, ‖(t k)⁻¹ • (y k - x)‖ ≤ 1 + ε / Λ :=
      (hnorm_lim.eventually (Iio_mem_nhds (by
        have : 0 < ε / Λ := div_pos hε (by linarith); linarith))).mono fun _ h => h.le
    refine Filter.Eventually.mono (hyperfilter_le_atTop hev) fun k hk => ?_
    calc ‖S_seq k‖ ≤ Λ * ‖(t k)⁻¹ • (y k - x)‖ := hS_norm_le k
      _ ≤ Λ * (1 + ε / Λ) := mul_le_mul_of_nonneg_left hk (by linarith)
      _ = Λ + ε := by field_simp
  -- `S x = w`
  have hSx : S x = w := by
    refine apply_eq_of_tendsto_apply hS_lim ?_
    have heq : (fun k => S_seq k x) = fun k => (t k)⁻¹ • (y k - x) := by
      ext k; simp [S_seq, hTxy k]
    rw [heq]
    exact hdiff_ratio.mono_left hyperfilter_le_atTop
  -- `IsStateSkewHermitian S` via baseline `SecondOrder.state_apply_isometry_sub_mem_Icc`!
  have hS_skew : IsStateSkewHermitian S := by
    intro z f hz hf hfz
    have hlim_f := hS_lim z f
    have hzero : Tendsto (fun k => f (S_seq k z)) atTop (nhds 0) := by
      have hnorm_lim : Tendsto (fun k => ‖(t k)⁻¹ • (y k - x)‖) atTop (nhds 1) := by
        simpa [hw] using hdiff_ratio.norm
      have hε_zero : Tendsto (fun k => ‖(T k : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ^ 2 / t k)
          atTop (nhds 0) := by
        have hbound : ∀ k, 0 ≤ ‖(T k : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ^ 2 / t k ∧
            ‖(T k : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ^ 2 / t k ≤
              (Λ * ‖(t k)⁻¹ • (y k - x)‖) ^ 2 * t k := fun k => by
          refine ⟨by positivity, ?_⟩
          have h1 : ‖(T k : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤
              (Λ * ‖(t k)⁻¹ • (y k - x)‖) * t k := by
            have := hS_norm_le k
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (ht_pos k)] at this
            have hmul := mul_le_mul_of_nonneg_right this (ht_pos k).le
            rwa [mul_comm (t k)⁻¹, mul_assoc, inv_mul_cancel₀ (ht_pos k).ne', mul_one] at hmul
          calc ‖(T k : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ^ 2 / t k
              ≤ ((Λ * ‖(t k)⁻¹ • (y k - x)‖) * t k) ^ 2 / t k :=
                div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) (ht_pos k).le
            _ = (Λ * ‖(t k)⁻¹ • (y k - x)‖) ^ 2 * t k := by field_simp [(ht_pos k).ne']
        have hrhs : Tendsto (fun k => (Λ * ‖(t k)⁻¹ • (y k - x)‖) ^ 2 * t k) atTop (nhds 0) := by
          have h1 : Tendsto (fun k => (Λ * ‖(t k)⁻¹ • (y k - x)‖) ^ 2) atTop (nhds (Λ ^ 2)) := by
            simpa using (hnorm_lim.const_mul Λ).pow 2
          simpa using h1.mul ht_zero
        exact squeeze_zero (fun k => (hbound k).1) (fun k => (hbound k).2) hrhs
      refine squeeze_zero_norm' ?_ hε_zero
      refine Eventually.of_forall fun k => ?_
      rw [Real.norm_eq_abs]
      have hstate := state_apply_isometry_sub_mem_Icc (T k) (le_refl _) hz hf hfz
      have hval : f (S_seq k z) = (t k)⁻¹ * f ((T k) z - z) := by
        simp [S_seq, smul_apply, sub_apply]
      rw [hval, abs_le]
      constructor
      · have h1 := mul_le_mul_of_nonneg_left hstate.1 (inv_nonneg.mpr (ht_pos k).le)
        have : (t k)⁻¹ * (-‖(T k : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ^ 2) =
            -(‖(T k : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ^ 2 / t k) := by ring
        linarith
      · have h2 := mul_le_mul_of_nonneg_left hstate.2 (inv_nonneg.mpr (ht_pos k).le)
        rw [mul_zero] at h2
        exact h2.trans (by positivity)
    exact tendsto_nhds_unique hlim_f (hzero.mono_left hyperfilter_le_atTop)
  exact ⟨S, lumer_isExpSkewHermitian_of_isStateSkewHermitian hS_skew, hSx, hS_norm⟩

omit [UniformConvexSpace E] in
/-- Part I Lemma 2(2): a norm-1 retraction `Q : E →L[ℝ] Y` along an isometric embedding
`ι : Y →ₗᵢ[ℝ] E` (`Q ∘ ι = id`) compresses skew-Hermitian generators `S ∈ Z(E)` to
`Q ∘ S ∘ ι ∈ Z(Y)` with `‖Q ∘ S ∘ ι‖ ≤ ‖S‖`. -/
theorem compress_skew_by_retraction {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (ι : Y →ₗᵢ[ℝ] E) (Q : E →L[ℝ] Y) (hQ : ‖Q‖ ≤ 1)
    (hQi : ∀ y : Y, Q (ι y) = y) {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) :
    IsExpSkewHermitian (Q.comp (S.comp ι.toContinuousLinearMap)) ∧
      ‖Q.comp (S.comp ι.toContinuousLinearMap)‖ ≤ ‖S‖ := by
  have hSkew : IsStateSkewHermitian (Q.comp (S.comp ι.toContinuousLinearMap)) := by
    intro y f hy hf hfy
    let fE : StrongDual ℝ E := f.comp Q
    have hfE_norm : ‖fE‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le f Q).trans
        ((mul_le_mul hf hQ (norm_nonneg Q) zero_le_one).trans (by norm_num))
    have hfE_val : fE (ι y) = 1 := by simp [fE, hQi y, hfy]
    have hiy : ‖ι y‖ = 1 := by rw [ι.norm_map, hy]
    -- Direct 2-sided difference quotient via `norm_exp_sub_one_sub_le_alg`!
    have hpos_le : ∀ t : ℝ, 0 < t → fE (S (ι y)) ≤ t * ‖S‖ ^ 2 * Real.exp (t * ‖S‖) := by
      intro t ht
      have hle1 : fE (NormedSpace.exp (t • S) (ι y)) ≤ 1 := by
        calc fE (NormedSpace.exp (t • S) (ι y))
            ≤ ‖fE (NormedSpace.exp (t • S) (ι y))‖ := (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
          _ ≤ ‖fE‖ * ‖NormedSpace.exp (t • S) (ι y)‖ := fE.le_opNorm _
          _ ≤ 1 * 1 := mul_le_mul hfE_norm (by rw [hS t (ι y), hiy]) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hrem := norm_exp_sub_one_sub_le_alg (t • S)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hrem
      have hdiff_le : |fE ((NormedSpace.exp (t • S) - 1 - t • S) (ι y))| ≤
          (t * ‖S‖) ^ 2 * Real.exp (t * ‖S‖) := by
        have h1 : ‖fE ((NormedSpace.exp (t • S) - 1 - t • S) (ι y))‖ ≤
            ‖fE‖ * ‖(NormedSpace.exp (t • S) - 1 - t • S) (ι y)‖ := fE.le_opNorm _
        have h2 : ‖(NormedSpace.exp (t • S) - 1 - t • S) (ι y)‖ ≤
            ‖NormedSpace.exp (t • S) - 1 - t • S‖ * ‖ι y‖ :=
          (NormedSpace.exp (t • S) - 1 - t • S).le_opNorm (ι y)
        rw [hiy, mul_one] at h2
        rw [← Real.norm_eq_abs]
        exact h1.trans ((mul_le_mul hfE_norm (h2.trans hrem) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hexpand : fE (NormedSpace.exp (t • S) (ι y)) - 1 - t * fE (S (ι y)) =
          fE ((NormedSpace.exp (t • S) - 1 - t • S) (ι y)) := by
        change fE (NormedSpace.exp (t • S) (ι y)) - 1 - t * fE (S (ι y)) =
          fE (NormedSpace.exp (t • S) (ι y) - ι y - t • S (ι y))
        rw [map_sub, map_sub, map_smul, smul_eq_mul, hfE_val]
      have hlo := (abs_le.mp hdiff_le).1
      rw [← hexpand] at hlo
      have hmul_le : t * fE (S (ι y)) ≤ t * (t * ‖S‖ ^ 2 * Real.exp (t * ‖S‖)) := by
        have : (t * ‖S‖) ^ 2 * Real.exp (t * ‖S‖) = t * (t * ‖S‖ ^ 2 * Real.exp (t * ‖S‖)) := by ring
        linarith
      exact le_of_mul_le_mul_left hmul_le ht
    have hneg_ge : ∀ t : ℝ, 0 < t → -(t * ‖S‖ ^ 2 * Real.exp (t * ‖S‖)) ≤ fE (S (ι y)) := by
      intro t ht
      have hle1 : fE (NormedSpace.exp ((-t) • S) (ι y)) ≤ 1 := by
        calc fE (NormedSpace.exp ((-t) • S) (ι y))
            ≤ ‖fE (NormedSpace.exp ((-t) • S) (ι y))‖ := (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
          _ ≤ ‖fE‖ * ‖NormedSpace.exp ((-t) • S) (ι y)‖ := fE.le_opNorm _
          _ ≤ 1 * 1 := mul_le_mul hfE_norm (by rw [hS (-t) (ι y), hiy]) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hrem := norm_exp_sub_one_sub_le_alg ((-t) • S)
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht] at hrem
      have hdiff_le : |fE ((NormedSpace.exp ((-t) • S) - 1 - (-t) • S) (ι y))| ≤
          (t * ‖S‖) ^ 2 * Real.exp (t * ‖S‖) := by
        have h1 : ‖fE ((NormedSpace.exp ((-t) • S) - 1 - (-t) • S) (ι y))‖ ≤
            ‖fE‖ * ‖(NormedSpace.exp ((-t) • S) - 1 - (-t) • S) (ι y)‖ := fE.le_opNorm _
        have h2 : ‖(NormedSpace.exp ((-t) • S) - 1 - (-t) • S) (ι y)‖ ≤
            ‖NormedSpace.exp ((-t) • S) - 1 - (-t) • S‖ * ‖ι y‖ :=
          (NormedSpace.exp ((-t) • S) - 1 - (-t) • S).le_opNorm (ι y)
        rw [hiy, mul_one] at h2
        rw [← Real.norm_eq_abs]
        exact h1.trans ((mul_le_mul hfE_norm (h2.trans hrem) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hexpand : fE (NormedSpace.exp ((-t) • S) (ι y)) - 1 + t * fE (S (ι y)) =
          fE ((NormedSpace.exp ((-t) • S) - 1 - (-t) • S) (ι y)) := by
        change fE (NormedSpace.exp ((-t) • S) (ι y)) - 1 + t * fE (S (ι y)) =
          fE (NormedSpace.exp ((-t) • S) (ι y) - ι y - (-t) • S (ι y))
        rw [map_sub, map_sub, map_smul, smul_eq_mul, hfE_val]; ring
      have hlo := (abs_le.mp hdiff_le).1
      rw [← hexpand] at hlo
      have hmul_le : t * (-fE (S (ι y))) ≤ t * (t * ‖S‖ ^ 2 * Real.exp (t * ‖S‖)) := by
        have : (t * ‖S‖) ^ 2 * Real.exp (t * ‖S‖) = t * (t * ‖S‖ ^ 2 * Real.exp (t * ‖S‖)) := by ring
        linarith
      linarith [le_of_mul_le_mul_left hmul_le ht]
    have hzero_lim : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) * ‖S‖ ^ 2 *
        Real.exp (((1 : ℝ) / ((n : ℝ) + 1)) * ‖S‖)) atTop (nhds 0) := by
      have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hmul : Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) * ‖S‖) atTop (nhds 0) := by
        simpa using ht.mul_const ‖S‖
      have hexp : Tendsto (fun n : ℕ => Real.exp (((1 : ℝ) / ((n : ℝ) + 1)) * ‖S‖)) atTop (nhds 1) := by
        have h1 := (Real.continuous_exp.tendsto 0).comp hmul
        rw [Real.exp_zero] at h1
        exact h1
      simpa using (ht.mul_const (‖S‖ ^ 2)).mul hexp
    apply le_antisymm
    · exact le_of_tendsto_of_tendsto tendsto_const_nhds hzero_lim
        (Eventually.of_forall fun n => hpos_le _ (by positivity))
    · exact le_of_tendsto_of_tendsto (by simpa using hzero_lim.neg) tendsto_const_nhds
        (Eventually.of_forall fun n => hneg_ge _ (by positivity))
  refine ⟨lumer_isExpSkewHermitian_of_isStateSkewHermitian hSkew, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun y => ?_
  calc ‖Q (S (ι y))‖ ≤ ‖Q‖ * ‖S (ι y)‖ := Q.le_opNorm _
    _ ≤ 1 * (‖S‖ * ‖ι y‖) := mul_le_mul hQ (S.le_opNorm _) (norm_nonneg _) zero_le_one
    _ = ‖S‖ * ‖y‖ := by rw [one_mul, ι.norm_map]

end InfinitesimalTransitivity

end MicrotransitiveBanachSpacesAreHilbert.Problem15

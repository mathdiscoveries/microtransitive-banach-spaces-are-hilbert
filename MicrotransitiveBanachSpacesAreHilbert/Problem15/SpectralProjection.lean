/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.SU2CasimirFromSpectral
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Tactic

/-!
# Pure-Kernel Proof of `SpectralProjectionSelfAdjoint` (`C12`) and `PeterWeylSU2CasimirDensity` (`C8c`)

Proves `spectralProjectionSelfAdjoint_pure : SpectralProjectionSelfAdjoint.{u}` uniformly for any
`[RCLike 𝕜]` (`ℝ` or `ℂ`) and any Hilbert space `H : Type u` (possibly non-separable, finite- or
infinite-dimensional), using zero external citations, zero continuous functional calculus, and zero
measure theory:

1. Given self-adjoint `T : H →L[𝕜] H` and `a : ℝ`, form `A := T - (a : 𝕜) • 1`. If `A = 0`, `P = 1`
   works immediately. Otherwise let `M := ‖A‖ > 0` and `B := 1 - ((M ^ 2)⁻¹ : 𝕜) • (A * A)`.
   Direct expansion of `‖v - c • A (A v)‖²` yields `‖B‖ ≤ 1` uniformly over `[RCLike 𝕜]`.
2. Define the fourth-root binomial coefficients `q₀ = 1`, `q_{n+1} = q_n * (4n - 1) / (4(n + 1))`
   of `(1 - t)^{1/4}`. Termwise differentiation of `Q(t) = ∑' n, q_n t^n` gives
   `4(1 - t) Q'(t) + Q(t) = 0`, hence `(Q(t)^4 / (1 - t))' = 0` and `Q(t)^4 = 1 - t` on `[0, 1)`.
   Since `q_n < 0` for `n ≥ 1`, `|Q(t)| ≤ 1` implies `∑_{n=1}^N (-q_n) ≤ 2` for all `N`, giving
   `Summable (fun n => |q_n|)` and the exact quadruple Cauchy convolution `(q * q) * (q * q) = (1, -1, 0, …)`.
3. Form `R := (√M : 𝕜) • ∑' n, (q_n : 𝕜) • B ^ n` and `absA := R * R`. Then `R† = R`,
   `absA† = absA`, `absA * absA = A * A`, and every `S` commuting with `T` commutes with `R`,
   `absA`, `A_pos := (1/2)(absA + A)`, and `A_neg := (1/2)(absA - A)`, while `A_pos * A_neg = 0`.
4. Take `P := (LinearMap.ker A_pos).starProjection`. Then `P * P = P`, `P† = P`, `S * T = T * S`
   implies `S` preserves both `ker A_pos` and `(ker A_pos)ᗮ` (hence `S * P = P * S`), on `ran P`
   we have `A u = -R (R u)` (`Re ⟪A u, u⟫ = -‖R u‖² ≤ 0`), and on `ker P = (ker A_pos)ᗮ` we have
   `A_neg u = 0`, hence `A u = R (R u)` (`Re ⟪A u, u⟫ = ‖R u‖² ≥ 0`).

As a 2-line corollary via `peterWeylSU2CasimirDensity_of_spectralProjection`, also discharges
`peterWeylSU2CasimirDensity_pure : PeterWeylSU2CasimirDensity.{u}` (`C8c`) in pure-kernel Lean 4.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace InnerProduct

universe u

/-! ## 1. Elementary Calculus and Real Power-Series Helpers -/

section Helpers

/-- Zero-derivative theorem on `[a, b]` for real-valued functions. -/
private theorem real_eq_of_hasDerivAt_zero_Icc
    {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt F 0 t) :
    F b = F a := by
  suffices h0 : |F b - F a| = 0 from sub_eq_zero.mp (abs_eq_zero.mp h0)
  apply le_antisymm _ (abs_nonneg _)
  by_contra hpos
  push Not at hpos
  have hab_lt : a < b := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp at hpos
    · exact hlt
  set ε : ℝ := |F b - F a| / (2 * (b - a))
  have hε_pos : 0 < ε := by
    have : 0 < b - a := sub_pos.mpr hab_lt
    positivity
  let S : Set ℝ := {t : ℝ | a ≤ t ∧ t ≤ b ∧ |F t - F a| ≤ ε * (t - a)}
  have haS : a ∈ S := by simp [S, hab]
  have hSbdd : BddAbove S := ⟨b, fun _ ht => ht.2.1⟩
  set t₀ : ℝ := sSup S
  have ht₀_ge : a ≤ t₀ := le_csSup hSbdd haS
  have ht₀_le : t₀ ≤ b := csSup_le ⟨a, haS⟩ fun _ ht => ht.2.1
  have hlo := (Asymptotics.isLittleO_iff.mp
    (hasDerivAt_iff_isLittleO.mp (hderiv t₀ ⟨ht₀_ge, ht₀_le⟩)))
    (c := ε / 2) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hlo
  have hnear : ∀ s : ℝ, |s - t₀| < δ → |F s - F t₀| ≤ (ε / 2) * |s - t₀| := by
    intro s hs
    have h1 := hδ (by rwa [Real.dist_eq])
    simpa [Real.norm_eq_abs] using h1
  have ht₀_S : |F t₀ - F a| ≤ ε * (t₀ - a) := by
    by_contra hgt
    push Not at hgt
    set η : ℝ := |F t₀ - F a| - ε * (t₀ - a)
    have hη_pos : 0 < η := sub_pos.mpr hgt
    set r : ℝ := min δ (η / (ε + 1))
    have hr_pos : 0 < r := lt_min hδ_pos (div_pos hη_pos (by positivity))
    obtain ⟨t, htS, ht_gt⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ (show t₀ - r < t₀ by linarith)
    have ht_le : t ≤ t₀ := le_csSup hSbdd htS
    have hdiff_lt : |t - t₀| < δ := by
      rw [abs_of_nonpos (by linarith)]
      have : r ≤ δ := min_le_left _ _
      linarith
    have hFt := hnear t hdiff_lt
    have habs_t : |t - t₀| = t₀ - t := by rw [abs_of_nonpos (by linarith)]; ring
    rw [habs_t] at hFt
    have htri : |F t₀ - F a| ≤ |F t₀ - F t| + |F t - F a| := by
      simpa [sub_add_sub_cancel] using abs_add_le (F t₀ - F t) (F t - F a)
    have hsym : |F t₀ - F t| = |F t - F t₀| := abs_sub_comm (F t₀) (F t)
    have hr_le_eta : r ≤ η / (ε + 1) := min_le_right _ _
    have hr_mul : r * (ε + 1) ≤ η := (le_div_iff₀ (by positivity)).mp hr_le_eta
    have hε_t : ε * (t - a) ≤ ε * (t₀ - a) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
    have hFt_bound : (ε / 2) * (t₀ - t) < η := by nlinarith
    have hη_def : η = |F t₀ - F a| - ε * (t₀ - a) := rfl
    linarith [htS.2.2]
  have ht₀_eq : t₀ = b := by
    by_contra hne
    have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀_le hne
    set t₁ : ℝ := min b (t₀ + δ / 2)
    have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
    have ht₁_le : t₁ ≤ b := min_le_left _ _
    have hdiff_lt : |t₁ - t₀| < δ := by
      rw [abs_of_pos (by linarith)]
      have : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
      linarith
    have hFt₁ := hnear t₁ hdiff_lt
    have habs_t₁ : |t₁ - t₀| = t₁ - t₀ := abs_of_pos (by linarith)
    rw [habs_t₁] at hFt₁
    have htri : |F t₁ - F a| ≤ |F t₁ - F t₀| + |F t₀ - F a| := by
      simpa [sub_add_sub_cancel] using abs_add_le (F t₁ - F t₀) (F t₀ - F a)
    have ht₁S : t₁ ∈ S := ⟨by linarith, ht₁_le, by nlinarith⟩
    have := le_csSup hSbdd ht₁S
    linarith
  rw [ht₀_eq] at ht₀_S
  have hεb : ε * (b - a) = |F b - F a| / 2 := by
    dsimp [ε]
    field_simp [(sub_pos.mpr hab_lt).ne']
  linarith

/-- Elementary summability of `n ↦ n * r ^ n` for `0 ≤ r < 1` via Bernoulli's inequality. -/
private theorem summable_nat_mul_pow_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
  by_cases h0 : r = 0
  · subst h0
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
  set u : ℝ := (r + 1) / 2
  have hu_gt : r < u := by dsimp [u]; linarith
  have hu_lt : u < 1 := by dsimp [u]; linarith
  have hu_nn : 0 ≤ u := by linarith
  set ε : ℝ := u / r - 1
  have hε_pos : 0 < ε := by
    have h1 : 1 < u / r := (one_lt_div hr_pos).mpr hu_gt
    linarith
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one hu_nn hu_lt).mul_left ε⁻¹)
  have hbern : 1 + (n : ℝ) * ε ≤ (1 + ε) ^ n := one_add_mul_le_pow (by linarith) n
  have h1ε : 1 + ε = u / r := by dsimp [ε]; ring
  rw [h1ε, div_pow] at hbern
  have hmul : (n : ℝ) * ε * r ^ n ≤ u ^ n := by
    have hne : (n : ℝ) * ε ≤ u ^ n / r ^ n := by linarith
    exact (le_div_iff₀ (pow_pos hr_pos n)).mp hne
  rw [← div_eq_inv_mul, le_div_iff₀ hε_pos]
  linarith

/-- A real power series with bounded coefficients vanishing on `(0, 1 / 2)` has all coefficients zero. -/
private theorem real_powerSeries_coeff_eq_zero
    {c : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n : ℕ, |c n| ≤ M)
    (hzero : ∀ t : ℝ, 0 < t → t < 1 / 2 → ∑' n : ℕ, c n * t ^ n = 0) :
    ∀ n : ℕ, c n = 0 := by
  have hsumm_t : ∀ t : ℝ, 0 < t → t < 1 / 2 → Summable (fun n : ℕ => c n * t ^ n) := by
    intro t ht0 ht_lt
    refine Summable.of_norm_bounded (g := fun n => M * (1 / 2 : ℝ) ^ n)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht0]
    exact mul_le_mul (hbound n) (pow_le_pow_left₀ ht0.le ht_lt.le n) (pow_nonneg ht0.le n) hM
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_contra hne
    have hpos : 0 < |c N| := abs_pos.mpr hne
    set K : ℝ := 2 * M + 1
    have hK_pos : 0 < K := by positivity
    set t : ℝ := min (1 / 4) (|c N| / (2 * K))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt : t < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hsum_full := hsumm_t t ht_pos ht_lt
    have hsplit : ∑' n : ℕ, c n * t ^ n =
        (∑ n ∈ Finset.range N, c n * t ^ n) + ∑' k : ℕ, c (k + N) * t ^ (k + N) :=
      (hsum_full.sum_add_tsum_nat_add N).symm
    have hfin0 : ∑ n ∈ Finset.range N, c n * t ^ n = 0 :=
      Finset.sum_eq_zero fun m hm => by rw [ih m (Finset.mem_range.mp hm), zero_mul]
    have htail_zero : ∑' k : ℕ, c (k + N) * t ^ (k + N) = 0 := by
      have h0 := hzero t ht_pos ht_lt
      rw [hsplit, hfin0, zero_add] at h0
      exact h0
    have htail_summ : Summable (fun k : ℕ => c (k + N) * t ^ (k + N)) :=
      hsum_full.comp_injective (add_left_injective N)
    have htail_eq : ∑' k : ℕ, c (k + N) * t ^ (k + N) =
        c N * t ^ N + ∑' k : ℕ, c (k + 1 + N) * t ^ (k + 1 + N) := by
      simpa [Nat.zero_add] using htail_summ.tsum_eq_zero_add
    have hfact_summ : Summable (fun k : ℕ => |c (k + N + 1) * t ^ k|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left M)
      rw [abs_mul, abs_pow, abs_of_pos ht_pos]
      exact mul_le_mul (hbound _) (pow_le_pow_left₀ ht_pos.le ht_lt.le k) (pow_nonneg ht_pos.le k) hM
    have htail_fact : ∑' k : ℕ, c (k + 1 + N) * t ^ (k + 1 + N) =
        t ^ N * (t * ∑' k : ℕ, c (k + N + 1) * t ^ k) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [show k + 1 + N = k + N + 1 by omega, pow_succ, pow_add]; ring
    have hcn_eq : c N = -(t * ∑' k : ℕ, c (k + N + 1) * t ^ k) := by
      have h1 : t ^ N * (c N + t * ∑' k : ℕ, c (k + N + 1) * t ^ k) = 0 := by
        calc t ^ N * (c N + t * ∑' k : ℕ, c (k + N + 1) * t ^ k)
            = c N * t ^ N + t ^ N * (t * ∑' k : ℕ, c (k + N + 1) * t ^ k) := by ring
          _ = ∑' k : ℕ, c (k + N) * t ^ (k + N) := by rw [← htail_fact, ← htail_eq]
          _ = 0 := htail_zero
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero N ht_pos.ne'))
    have hrem_abs : |∑' k : ℕ, c (k + N + 1) * t ^ k| ≤ K := by
      have hgeom : Summable (fun k : ℕ => M * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
      have hle : ∑' k : ℕ, |c (k + N + 1) * t ^ k| ≤ ∑' k : ℕ, M * (1 / 2 : ℝ) ^ k :=
        hfact_summ.tsum_le_tsum (fun k => by
          rw [abs_mul, abs_pow, abs_of_pos ht_pos]
          exact mul_le_mul (hbound _) (pow_le_pow_left₀ ht_pos.le ht_lt.le k)
            (pow_nonneg ht_pos.le k) hM) hgeom
      have hgeom_val : ∑' k : ℕ, M * (1 / 2 : ℝ) ^ k = 2 * M := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      have hfact_norm : Summable (fun k : ℕ => ‖c (k + N + 1) * t ^ k‖) := by
        simpa only [Real.norm_eq_abs] using hfact_summ
      have hnorm_tsum : |∑' k : ℕ, c (k + N + 1) * t ^ k| ≤ ∑' k : ℕ, |c (k + N + 1) * t ^ k| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hfact_norm
      dsimp [K]; linarith
    have hcn_le : |c N| ≤ t * K := by
      rw [hcn_eq, abs_neg, abs_mul, abs_of_pos ht_pos]
      exact mul_le_mul_of_nonneg_left hrem_abs ht_pos.le
    have htK : t * K ≤ |c N| / 2 := by
      have h1 : t ≤ |c N| / (2 * K) := min_le_right _ _
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp h1
      linarith
    linarith

/-- If `a, b : ℕ → ℝ` are nonneg and summable, their Cauchy convolution is nonneg and summable. -/
private theorem summable_antidiagonal_mul_nonneg {a b : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (hb_nn : ∀ n, 0 ≤ b n)
    (ha : Summable a) (hb : Summable b) :
    Summable (fun n : ℕ => ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2) := by
  refine summable_of_sum_range_le (c := (∑' j, a j) * (∑' k, b k))
    (fun n => Finset.sum_nonneg fun (ij : ℕ × ℕ) _ => mul_nonneg (ha_nn ij.1) (hb_nn ij.2))
    fun N => ?_
  have hsum_le :
      ∑ n ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2 ≤
      ∑ ij ∈ Finset.range N ×ˢ Finset.range N, a ij.1 * b ij.2 := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun ij _ _ => mul_nonneg (ha_nn ij.1) (hb_nn ij.2)
      intro ij hij
      rw [Finset.mem_biUnion] at hij
      obtain ⟨n, hn, hij_mem⟩ := hij
      rw [Finset.mem_range] at hn
      rw [Finset.mem_antidiagonal] at hij_mem
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      omega
    · intro m _ n _ hmn
      rw [Function.onFun, Finset.disjoint_left]
      intro ij hm hn
      rw [Finset.mem_antidiagonal] at hm hn
      exact hmn (hm.symm.trans hn)
  calc ∑ n ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2
      ≤ ∑ ij ∈ Finset.range N ×ˢ Finset.range N, a ij.1 * b ij.2 := hsum_le
    _ = (∑ j ∈ Finset.range N, a j) * (∑ k ∈ Finset.range N, b k) := by
        rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
    _ ≤ (∑' j, a j) * (∑' k, b k) :=
        mul_le_mul
          (ha.sum_le_tsum _ fun j _ => ha_nn j)
          (hb.sum_le_tsum _ fun k _ => hb_nn k)
          (Finset.sum_nonneg fun k _ => hb_nn k)
          (tsum_nonneg ha_nn)

end Helpers

/-! ## 2. Fourth-Root Binomial Series `(1 - t)^{1/4}` -/

section FourthRootSeries

/-- Binomial coefficients `q_n` of `(1 - t)^{1/4} = ∑_{n=0}^∞ q_n t^n`. -/
noncomputable def fourthRootCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((4 * (n : ℝ) - 1) / (4 * ((n : ℝ) + 1))) * fourthRootCoeff n

/-- Cauchy square `s_n = ∑_{j+k=n} q_j q_k` (coefficients of `(1 - t)^{1/2}`). -/
noncomputable def sqrtCoeff (n : ℕ) : ℝ :=
  ∑ ij ∈ Finset.antidiagonal n, fourthRootCoeff ij.1 * fourthRootCoeff ij.2

/-- Quadruple Cauchy convolution `w_n = ∑_{j+k=n} s_j s_k` (coefficients of `1 - t`). -/
noncomputable def fourthPowerCoeff (n : ℕ) : ℝ :=
  ∑ ij ∈ Finset.antidiagonal n, sqrtCoeff ij.1 * sqrtCoeff ij.2

private theorem fourthRootCoeff_rec (n : ℕ) :
    4 * ((n : ℝ) + 1) * fourthRootCoeff (n + 1) = (4 * (n : ℝ) - 1) * fourthRootCoeff n := by
  simp only [fourthRootCoeff]
  have hne : (4 * ((n : ℝ) + 1)) ≠ 0 := by positivity
  rw [← mul_assoc, mul_div_cancel₀ _ hne]

private theorem fourthRootCoeff_neg_of_pos {n : ℕ} (hn : 1 ≤ n) : fourthRootCoeff n < 0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [fourthRootCoeff, Nat.cast_zero]
      norm_num
    | succ k =>
      have hprev : fourthRootCoeff (k + 1) < 0 := ih (by omega)
      simp only [fourthRootCoeff]
      have hfrac : 0 < (4 * ((k + 1 : ℕ) : ℝ) - 1) / (4 * (((k + 1 : ℕ) : ℝ) + 1)) := by
        refine div_pos ?_ (by positivity)
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
        linarith
      exact mul_neg_of_pos_of_neg hfrac hprev

private theorem abs_fourthRootCoeff_le_one (n : ℕ) : |fourthRootCoeff n| ≤ 1 := by
  induction n with
  | zero => simp [fourthRootCoeff]
  | succ m ih =>
    simp only [fourthRootCoeff, abs_mul]
    have hfrac : |(4 * (m : ℝ) - 1) / (4 * ((m : ℝ) + 1))| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * ((m : ℝ) + 1)),
        div_le_one (by positivity), abs_le]
      constructor <;> linarith
    calc |(4 * (m : ℝ) - 1) / (4 * ((m : ℝ) + 1))| * |fourthRootCoeff m|
        ≤ 1 * 1 := mul_le_mul hfrac ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Scalar identity `(∑' n, q_n * t ^ n) ^ 4 = 1 - t` for every `t ∈ [0, 1)`. -/
private theorem fourthRootSeries_pow_four {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∑' n : ℕ, fourthRootCoeff n * t ^ n) ^ 4 = 1 - t := by
  set r : ℝ := (t + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have ht_lt_r : t < r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  let Q : ℝ → ℝ := fun s => ∑' n : ℕ, fourthRootCoeff n * s ^ n
  let g : ℕ → ℝ → ℝ := fun n s => fourthRootCoeff n * s ^ n
  let g' : ℕ → ℝ → ℝ := fun n s =>
    if n = 0 then 0 else ((n : ℝ) * fourthRootCoeff n) * s ^ (n - 1)
  have hg_deriv : ∀ n s, s ∈ Set.Ioo (-r) r → HasDerivAt (g n) (g' n s) s := by
    intro n s _
    cases n with
    | zero =>
      simp only [g, g', ite_true, pow_zero, mul_one]
      exact hasDerivAt_const s (fourthRootCoeff 0)
    | succ m =>
      simp only [g, g', Nat.succ_ne_zero, ite_false]
      have h1 := (hasDerivAt_pow (m + 1) s).const_mul (fourthRootCoeff (m + 1))
      convert h1 using 1
      push_cast; ring
  let u : ℕ → ℝ := fun n => (n : ℝ) * r ^ (n - 1)
  have hu : Summable u := by
    have hbase := summable_nat_mul_pow_real hr_pos.le hr_lt1
    have hshift : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ k) := by
      have h1 := hbase.add (summable_geometric_of_lt_one hr_pos.le hr_lt1)
      exact h1.congr fun k => by push_cast; ring
    have hu1 : Summable (fun k : ℕ => u (k + 1)) :=
      hshift.congr fun k => by dsimp [u]
    exact (summable_nat_add_iff 1).mp hu1
  have hg'_bd : ∀ n s, s ∈ Set.Ioo (-r) r → ‖g' n s‖ ≤ u n := by
    intro n s hs
    cases n with
    | zero => simp [g', u]
    | succ m =>
      have hs_abs : |s| < r := abs_lt.mpr hs
      simp only [g', Nat.succ_ne_zero, ite_false, u, Nat.add_sub_cancel, Real.norm_eq_abs]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)), abs_pow]
      calc ((m + 1 : ℕ) : ℝ) * |fourthRootCoeff (m + 1)| * |s| ^ m
          ≤ ((m + 1 : ℕ) : ℝ) * 1 * r ^ m := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg s) hs_abs.le m)
              (pow_nonneg (abs_nonneg s) m) (by positivity)
            exact mul_le_mul_of_nonneg_left (abs_fourthRootCoeff_le_one (m + 1)) (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) * r ^ m := by ring
  have hg0 : Summable (fun n => g n 0) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [g, zero_pow hn0]
  have hQ_deriv : ∀ s ∈ Set.Ioo (-r) r, HasDerivAt Q (∑' n : ℕ, g' n s) s := fun s hs =>
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hg_deriv hg'_bd ⟨by linarith, hr_pos⟩ hg0 hs
  -- Verify `4 * (1 - s) * Q'(s) + Q(s) = 0` on `(-r, r)`.
  have hODE : ∀ s ∈ Set.Ioo (-r) r, 4 * (1 - s) * (∑' n : ℕ, g' n s) + Q s = 0 := by
    intro s hs
    have hsum_g' : Summable (fun n : ℕ => g' n s) :=
      Summable.of_norm_bounded hu fun n => hg'_bd n s hs
    have h4g' : 4 * (∑' n : ℕ, g' n s) =
        ∑' n : ℕ, (4 * (n : ℝ) - 1) * fourthRootCoeff n * s ^ n := by
      rw [hsum_g'.tsum_eq_zero_add]
      simp only [g', ite_true, zero_add]
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have hrec := fourthRootCoeff_rec n
      push_cast
      linarith [congrArg (· * s ^ n) hrec]
    have h4sg' : 4 * s * (∑' n : ℕ, g' n s) =
        ∑' n : ℕ, (4 * (n : ℝ)) * fourthRootCoeff n * s ^ n := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      cases n with
      | zero => simp [g']
      | succ m =>
        simp only [g', Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [pow_succ]; ring
    have hsum1 : Summable (fun n : ℕ => (4 * (n : ℝ) - 1) * fourthRootCoeff n * s ^ n) := by
      have h1 := ((summable_nat_add_iff 1).mpr hsum_g').mul_left 4
      refine h1.congr fun n => ?_
      simp only [g', Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have hrec := fourthRootCoeff_rec n
      push_cast
      linarith [congrArg (· * s ^ n) hrec]
    have hsum2 : Summable (fun n : ℕ => (4 * (n : ℝ)) * fourthRootCoeff n * s ^ n) := by
      have h1 := hsum_g'.mul_left (4 * s)
      refine h1.congr fun n => ?_
      cases n with
      | zero => simp [g']
      | succ m =>
        simp only [g', Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        rw [pow_succ]; ring
    have hdiff : 4 * (1 - s) * (∑' n : ℕ, g' n s) = -Q s := by
      calc 4 * (1 - s) * (∑' n : ℕ, g' n s)
          = 4 * (∑' n : ℕ, g' n s) - 4 * s * (∑' n : ℕ, g' n s) := by ring
        _ = (∑' n : ℕ, (4 * (n : ℝ) - 1) * fourthRootCoeff n * s ^ n) -
            (∑' n : ℕ, (4 * (n : ℝ)) * fourthRootCoeff n * s ^ n) := by rw [h4sg', h4g']
        _ = ∑' n : ℕ, ((4 * (n : ℝ) - 1) * fourthRootCoeff n * s ^ n -
            (4 * (n : ℝ)) * fourthRootCoeff n * s ^ n) := (hsum1.tsum_sub hsum2).symm
        _ = ∑' n : ℕ, -(fourthRootCoeff n * s ^ n) := by
            refine tsum_congr fun n => by ring
        _ = -Q s := tsum_neg
    linarith
  -- Differentiate `F(s) := (Q s) ^ 4 * (1 - s)⁻¹` on `[0, t]`.
  let F : ℝ → ℝ := fun s => (Q s) ^ 4 * (1 - s)⁻¹
  have hF_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt F 0 s := by
    intro s hs
    have hs_mem : s ∈ Set.Ioo (-r) r := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1s_pos : 0 < 1 - s := by linarith [hs.2]
    have h1s_ne : 1 - s ≠ 0 := h1s_pos.ne'
    have hnum : HasDerivAt (fun x => (Q x) ^ 4) (4 * (Q s) ^ 3 * (∑' n : ℕ, g' n s)) s :=
      (hQ_deriv s hs_mem).pow 4
    have hinv : HasDerivAt (fun x : ℝ => (1 - x)⁻¹) ((1 - s) ^ 2)⁻¹ s := by
      rw [hasDerivAt_iff_isLittleO]
      refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
      set δ : ℝ := min ((1 - s) / 2) (ε * (1 - s) ^ 3 / 2)
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun y hy => ?_⟩
      rw [Real.dist_eq] at hy
      have h1y_ge : (1 - s) / 2 < 1 - y := by
        have hlt : |y - s| < (1 - s) / 2 := lt_of_lt_of_le hy (min_le_left _ _)
        linarith [(abs_lt.mp hlt).2]
      have h1y_pos : 0 < 1 - y := by linarith
      have hid : (1 - y)⁻¹ - (1 - s)⁻¹ - (y - s) * ((1 - s) ^ 2)⁻¹ =
          (y - s) ^ 2 / ((1 - y) * (1 - s) ^ 2) := by
        field_simp [h1y_pos.ne', h1s_ne]; ring
      rw [smul_eq_mul, hid, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (mul_pos h1y_pos (pow_pos h1s_pos 2)),
        div_le_iff₀ (mul_pos h1y_pos (pow_pos h1s_pos 2))]
      have hys_le : |y - s| ≤ ε * (1 - s) ^ 3 / 2 :=
        le_of_lt (lt_of_lt_of_le hy (min_le_right _ _))
      have hmul1 : |y - s| ^ 2 ≤ (ε * (1 - s) ^ 3 / 2) * |y - s| := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hys_le (abs_nonneg _)
      have hcube : (1 - s) ^ 3 / 2 ≤ (1 - y) * (1 - s) ^ 2 := by
        have hsq_pos : 0 < (1 - s) ^ 2 := pow_pos h1s_pos 2
        nlinarith [show (1 - s) ^ 3 = (1 - s) * (1 - s) ^ 2 by ring]
      have hmul2 : (ε * (1 - s) ^ 3 / 2) * |y - s| ≤ ε * |y - s| * ((1 - y) * (1 - s) ^ 2) := by
        have hεy : 0 ≤ ε * |y - s| := mul_nonneg hε.le (abs_nonneg _)
        nlinarith
      linarith
    have hmul := HasDerivAt.mul hnum hinv
    convert hmul using 1
    have hode := hODE s hs_mem
    have htop : 4 * (Q s) ^ 3 * (∑' n : ℕ, g' n s) * (1 - s) + (Q s) ^ 4 = 0 := by
      linear_combination (Q s) ^ 3 * hode
    field_simp [h1s_ne]
    linarith
  have hFt : F t = F 0 := real_eq_of_hasDerivAt_zero_Icc ht0 hF_deriv
  have hQ0 : Q 0 = 1 := by
    dsimp [Q]
    rw [tsum_eq_single 0 fun n hn => by simp [zero_pow hn]]
    simp [fourthRootCoeff]
  have hF0 : F 0 = 1 := by simp [F, hQ0]
  rw [hF0] at hFt
  have h1t_ne : 1 - t ≠ 0 := by linarith
  have hFt' : (Q t) ^ 4 * (1 - t)⁻¹ = 1 := hFt
  field_simp [h1t_ne] at hFt'
  linarith

/-- Absolute summability of `fourthRootCoeff`: `Summable (fun n => |fourthRootCoeff n|)`. -/
private theorem summable_abs_fourthRootCoeff : Summable (fun n : ℕ => |fourthRootCoeff n|) := by
  have hfin : ∀ N : ℕ, ∑ k ∈ Finset.range N, (-fourthRootCoeff (k + 1)) ≤ 2 := by
    intro N
    have hseq : ∀ m : ℕ, ∑ k ∈ Finset.range N,
        (-fourthRootCoeff (k + 1)) * (1 - 1 / ((m : ℝ) + 2)) ^ (k + 1) ≤ 2 := by
      intro m
      set x : ℝ := 1 - 1 / ((m : ℝ) + 2)
      have hx0 : 0 ≤ x := by
        dsimp [x]
        have : 1 / ((m : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      have hx1 : x < 1 := by
        dsimp [x]
        have : 0 < 1 / ((m : ℝ) + 2) := by positivity
        linarith
      have hsumm_full : Summable (fun n : ℕ => fourthRootCoeff n * x ^ n) := by
        refine Summable.of_norm_bounded (g := fun n => x ^ n)
          (summable_geometric_of_lt_one hx0 hx1) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0]
        calc |fourthRootCoeff n| * x ^ n ≤ 1 * x ^ n :=
              mul_le_mul_of_nonneg_right (abs_fourthRootCoeff_le_one n) (pow_nonneg hx0 n)
          _ = x ^ n := one_mul _
      have hsumm_neg : Summable (fun k : ℕ => (-fourthRootCoeff (k + 1)) * x ^ (k + 1)) := by
        have h1 := ((summable_nat_add_iff 1).mpr hsumm_full).neg
        exact h1.congr fun k => by ring
      have hQ4 := fourthRootSeries_pow_four hx0 hx1
      have hQ_ge : -1 ≤ ∑' n : ℕ, fourthRootCoeff n * x ^ n := by
        set y : ℝ := ∑' n : ℕ, fourthRootCoeff n * x ^ n
        have hy4 : y ^ 4 ≤ 1 := by linarith
        by_contra hlt
        push Not at hlt
        have hy2 : 1 < y ^ 2 := by nlinarith
        have hy4' : 1 < y ^ 4 := by
          have : y ^ 4 = (y ^ 2) ^ 2 := by ring
          nlinarith
        linarith
      have hsplit := hsumm_full.tsum_eq_zero_add
      have hq0 : fourthRootCoeff 0 = 1 := rfl
      rw [hq0, pow_zero, mul_one] at hsplit
      have htsum_neg : ∑' k : ℕ, (-fourthRootCoeff (k + 1)) * x ^ (k + 1) =
          1 - ∑' n : ℕ, fourthRootCoeff n * x ^ n := by
        have h1 : ∑' k : ℕ, (-fourthRootCoeff (k + 1)) * x ^ (k + 1) =
            -(∑' k : ℕ, fourthRootCoeff (k + 1) * x ^ (k + 1)) := by
          rw [← tsum_neg]
          refine tsum_congr fun k => by ring
        linarith
      calc ∑ k ∈ Finset.range N, (-fourthRootCoeff (k + 1)) * x ^ (k + 1)
          ≤ ∑' k : ℕ, (-fourthRootCoeff (k + 1)) * x ^ (k + 1) :=
            hsumm_neg.sum_le_tsum _ fun k _ => by
              have hneg := fourthRootCoeff_neg_of_pos (by omega : 1 ≤ k + 1)
              exact mul_nonneg (by linarith) (pow_nonneg hx0 _)
        _ = 1 - ∑' n : ℕ, fourthRootCoeff n * x ^ n := htsum_neg
        _ ≤ 2 := by linarith
    have htend : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range N,
        (-fourthRootCoeff (k + 1)) * (1 - 1 / ((m : ℝ) + 2)) ^ (k + 1))
        atTop (nhds (∑ k ∈ Finset.range N, (-fourthRootCoeff (k + 1)))) := by
      have hx_tend : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m : ℝ) + 2)) atTop (nhds 1) := by
        have h0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (nhds 0) := by
          refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m => ?_
          dsimp; push_cast; ring
        simpa using tendsto_const_nhds.sub h0
      have hsum_tend := tendsto_finsetSum (Finset.range N) fun k _ =>
        (hx_tend.pow (k + 1)).const_mul (-fourthRootCoeff (k + 1))
      simpa using hsum_tend
    exact le_of_tendsto htend (Eventually.of_forall hseq)
  have hs_shift : Summable (fun k : ℕ => |fourthRootCoeff (k + 1)|) := by
    have h1 := summable_of_sum_range_le
      (fun k => by have := fourthRootCoeff_neg_of_pos (by omega : 1 ≤ k + 1); linarith) hfin
    refine h1.congr fun k => ?_
    have := fourthRootCoeff_neg_of_pos (by omega : 1 ≤ k + 1)
    rw [abs_of_neg this]
  exact (summable_nat_add_iff 1).mp hs_shift

/-- Absolute summability of the square-root coefficients `sqrtCoeff`. -/
private theorem summable_abs_sqrtCoeff : Summable (fun n : ℕ => |sqrtCoeff n|) := by
  have hconv := summable_antidiagonal_mul_nonneg
    (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    summable_abs_fourthRootCoeff summable_abs_fourthRootCoeff
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hconv
  dsimp [sqrtCoeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
  rw [abs_mul]

/-- Exact quadruple convolution: `fourthPowerCoeff 0 = 1`, `fourthPowerCoeff 1 = -1`,
and `fourthPowerCoeff n = 0` for all `n ≥ 2`. -/
private theorem fourthPowerCoeff_eq :
    fourthPowerCoeff 0 = 1 ∧ fourthPowerCoeff 1 = -1 ∧ ∀ n : ℕ, 2 ≤ n → fourthPowerCoeff n = 0 := by
  have hconv_w := summable_antidiagonal_mul_nonneg
    (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    summable_abs_sqrtCoeff summable_abs_sqrtCoeff
  have hw_abs_summ : Summable (fun n : ℕ => |fourthPowerCoeff n|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hconv_w
    dsimp [fourthPowerCoeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
    rw [abs_mul]
  set M : ℝ := (∑' n : ℕ, |fourthPowerCoeff n|) + 2
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ ∑' n : ℕ, |fourthPowerCoeff n| := tsum_nonneg fun _ => abs_nonneg _
    dsimp [M]; linarith
  have hw_le : ∀ n : ℕ, |fourthPowerCoeff n| ≤ ∑' k : ℕ, |fourthPowerCoeff k| := fun n =>
    hw_abs_summ.le_tsum n fun _ _ => abs_nonneg _
  let c : ℕ → ℝ := fun n =>
    if n = 0 then fourthPowerCoeff 0 - 1
    else if n = 1 then fourthPowerCoeff 1 + 1
    else fourthPowerCoeff n
  have hc_bd : ∀ n : ℕ, |c n| ≤ M := by
    intro n
    dsimp [c]
    split_ifs
    · have h1 := hw_le 0
      calc |fourthPowerCoeff 0 - 1| ≤ |fourthPowerCoeff 0| + |1| := abs_sub _ _
        _ ≤ M := by norm_num; dsimp [M]; linarith
    · have h1 := hw_le 1
      calc |fourthPowerCoeff 1 + 1| ≤ |fourthPowerCoeff 1| + |1| := abs_add_le _ _
        _ ≤ M := by norm_num; dsimp [M]; linarith
    · have h1 := hw_le n; dsimp [M]; linarith
  have hc_zero : ∀ t : ℝ, 0 < t → t < 1 / 2 → ∑' n : ℕ, c n * t ^ n = 0 := by
    intro t ht0 ht_lt
    have hs_q : Summable (fun n : ℕ => ‖fourthRootCoeff n * t ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        summable_abs_fourthRootCoeff
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht0]
      have hpow : t ^ n ≤ 1 := pow_le_one₀ ht0.le (by linarith)
      exact mul_le_of_le_one_right (abs_nonneg _) hpow
    have hs_s : Summable (fun n : ℕ => ‖sqrtCoeff n * t ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        summable_abs_sqrtCoeff
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht0]
      have hpow : t ^ n ≤ 1 := pow_le_one₀ ht0.le (by linarith)
      exact mul_le_of_le_one_right (abs_nonneg _) hpow
    have hq2 : (∑' n : ℕ, fourthRootCoeff n * t ^ n) ^ 2 = ∑' n : ℕ, sqrtCoeff n * t ^ n := by
      rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_q hs_q]
      refine tsum_congr fun n => ?_
      dsimp [sqrtCoeff]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hsum_ij : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
      rw [← hsum_ij, pow_add]; ring
    have hs2 : (∑' n : ℕ, sqrtCoeff n * t ^ n) ^ 2 = ∑' n : ℕ, fourthPowerCoeff n * t ^ n := by
      rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_s hs_s]
      refine tsum_congr fun n => ?_
      dsimp [fourthPowerCoeff]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hsum_ij : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
      rw [← hsum_ij, pow_add]; ring
    have hw_sum_eq : ∑' n : ℕ, fourthPowerCoeff n * t ^ n = 1 - t := by
      have h4 := fourthRootSeries_pow_four ht0.le (by linarith)
      have hp4 : (∑' n : ℕ, fourthRootCoeff n * t ^ n) ^ 4 =
          ((∑' n : ℕ, fourthRootCoeff n * t ^ n) ^ 2) ^ 2 := by ring
      rw [hp4, hq2, hs2] at h4
      exact h4
    have hs_w : Summable (fun n : ℕ => fourthPowerCoeff n * t ^ n) := by
      refine Summable.of_norm_bounded hw_abs_summ fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht0]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht0.le (by linarith))
    have hs_c : Summable (fun n : ℕ => c n * t ^ n) := by
      refine hs_w.congr_atTop ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      dsimp only [c]
      split_ifs <;> first | omega | rfl
    have hsplit_w := hs_w.sum_add_tsum_nat_add 2
    have hsplit_c := hs_c.sum_add_tsum_nat_add 2
    have htail_eq : ∑' k : ℕ, c (k + 2) * t ^ (k + 2) =
        ∑' k : ℕ, fourthPowerCoeff (k + 2) * t ^ (k + 2) :=
      tsum_congr fun k => by dsimp only [c]; split_ifs <;> first | omega | contradiction | rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one] at hsplit_w hsplit_c
    simp only [c, ite_true, one_ne_zero, ite_false] at hsplit_c
    linarith
  have hc_all := real_powerSeries_coeff_eq_zero hM_nn hc_bd hc_zero
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hc_all 0; simp only [c, ite_true] at h0; linarith
  · have h1 := hc_all 1; simp only [c, one_ne_zero, ite_false, ite_true] at h1; linarith
  · intro n hn
    have h := hc_all n
    dsimp only [c] at h
    split_ifs at h
    · omega
    · omega
    · exact h

end FourthRootSeries

/-! ## 3. Pure-Kernel Proof of `SpectralProjectionSelfAdjoint` (`C12`) and `C8c` Corollary -/

section MainTheorem

private theorem adjoint_mul_clm
    {𝕜 : Type} [RCLike 𝕜] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (S T : H →L[𝕜] H) :
    ContinuousLinearMap.adjoint (S * T) =
      ContinuousLinearMap.adjoint T * ContinuousLinearMap.adjoint S := by
  apply ContinuousLinearMap.ext; intro x
  apply ext_inner_right 𝕜; intro y
  rw [ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

private theorem adjoint_pow_eq_self
    {𝕜 : Type} [RCLike 𝕜] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {B : H →L[𝕜] H} (hB : ContinuousLinearMap.adjoint B = B) (n : ℕ) :
    ContinuousLinearMap.adjoint (B ^ n) = B ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply ContinuousLinearMap.ext; intro x
    apply ext_inner_right 𝕜; intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  | succ m ih =>
    rw [pow_succ, adjoint_mul_clm, hB, ih]
    exact (Commute.pow_right (Commute.refl B) m).eq

private theorem adjoint_tsum_real_pow_eq_self
    {𝕜 : Type} [RCLike 𝕜] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {a : ℕ → ℝ} {B : H →L[𝕜] H}
    (hB_sa : ContinuousLinearMap.adjoint B = B)
    (hs : Summable (fun n : ℕ => (a n : 𝕜) • B ^ n)) :
    ContinuousLinearMap.adjoint (∑' n : ℕ, (a n : 𝕜) • B ^ n) =
      ∑' n : ℕ, (a n : 𝕜) • B ^ n := by
  set Q : H →L[𝕜] H := ∑' n : ℕ, (a n : 𝕜) • B ^ n
  apply ContinuousLinearMap.ext; intro x
  apply ext_inner_right 𝕜; intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hQy : HasSum (fun n : ℕ => ((a n : 𝕜) • B ^ n) y) (Q y) :=
    hs.hasSum.map (ContinuousLinearMap.apply 𝕜 H y) (ContinuousLinearMap.apply 𝕜 H y).continuous
  have hQx : HasSum (fun n : ℕ => ((a n : 𝕜) • B ^ n) x) (Q x) :=
    hs.hasSum.map (ContinuousLinearMap.apply 𝕜 H x) (ContinuousLinearMap.apply 𝕜 H x).continuous
  have hR : HasSum (fun n : ℕ => ⟪x, ((a n : 𝕜) • B ^ n) y⟫_𝕜) ⟪x, Q y⟫_𝕜 :=
    hQy.map (innerSL 𝕜 x) (innerSL 𝕜 x).continuous
  have hL : HasSum (fun n : ℕ => ⟪((a n : 𝕜) • B ^ n) x, y⟫_𝕜) ⟪Q x, y⟫_𝕜 := by
    have h1 : HasSum (fun n : ℕ => ⟪y, ((a n : 𝕜) • B ^ n) x⟫_𝕜) ⟪y, Q x⟫_𝕜 :=
      hQx.map (innerSL 𝕜 y) (innerSL 𝕜 y).continuous
    have h2 : HasSum (fun n : ℕ => starRingEnd 𝕜 ⟪y, ((a n : 𝕜) • B ^ n) x⟫_𝕜)
        (starRingEnd 𝕜 ⟪y, Q x⟫_𝕜) :=
      h1.map (starRingEnd 𝕜) continuous_star
    simpa [inner_conj_symm] using h2
  have hterm : (fun n : ℕ => ⟪x, ((a n : 𝕜) • B ^ n) y⟫_𝕜) =
      fun n : ℕ => ⟪((a n : 𝕜) • B ^ n) x, y⟫_𝕜 := by
    ext n
    simp only [smul_apply, inner_smul_right, inner_smul_left, RCLike.conj_ofReal]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_pow_eq_self hB_sa n]
  rw [hterm] at hR
  exact hR.unique hL

/-- Pure-kernel proof of **C12** (`SpectralProjectionSelfAdjoint.{u}`): for every bounded
self-adjoint operator `T` on any real or complex Hilbert space `H` and every real cut `a`,
there exists a self-adjoint projection `P ∈ {T}''` with `T ≤ a` on `ran P` and `T ≥ a` on `ker P`. -/
theorem spectralProjectionSelfAdjoint_pure : SpectralProjectionSelfAdjoint.{u} := by
  intro 𝕜 _ H _ _ _ T hT_sa a
  set A : H →L[𝕜] H := T - (a : 𝕜) • (1 : H →L[𝕜] H)
  have hadj_one : ContinuousLinearMap.adjoint (1 : H →L[𝕜] H) = 1 := by
    apply ContinuousLinearMap.ext; intro x
    apply ext_inner_right 𝕜; intro y
    rw [ContinuousLinearMap.adjoint_inner_left]; rfl
  have hadj_real_smul : ∀ (r : ℝ) (S : H →L[𝕜] H),
      ContinuousLinearMap.adjoint ((r : 𝕜) • S) = (r : 𝕜) • ContinuousLinearMap.adjoint S := by
    intro r S
    apply ContinuousLinearMap.ext; intro x
    apply ext_inner_right 𝕜; intro y
    rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, smul_apply,
      inner_smul_right, inner_smul_left, RCLike.conj_ofReal,
      ← ContinuousLinearMap.adjoint_inner_left]
  have hA_sa : ContinuousLinearMap.adjoint A = A := by
    simp only [A, map_sub, hadj_real_smul, hadj_one, hT_sa]
  -- Trivial case `A = 0`: `T = a • 1`, so `P = 1` works immediately.
  by_cases hA0 : A = 0
  · refine ⟨1, mul_one 1, hadj_one, fun S _ => by simp, ?_, ?_⟩
    · intro v
      have hTv : T v = (a : 𝕜) • v := by
        have h1 : A v = 0 := by rw [hA0]; rfl
        simp only [A, sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at h1
        exact h1
      simp only [one_apply_eq_self, hTv, inner_smul_left, RCLike.conj_ofReal,
        RCLike.re_ofReal_mul, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
      exact le_rfl
    · intro v
      simp only [sub_self, zero_apply, norm_zero, sq, mul_zero,
        map_zero, inner_zero_left, le_rfl]
  -- Nonzero case: `M = ‖A‖ > 0` and `B = 1 - M⁻² A²` satisfies `B† = B` and `‖B‖ ≤ 1`.
  set M : ℝ := ‖A‖
  have hM_pos : 0 < M := norm_pos_iff.mpr hA0
  set c : ℝ := (M ^ 2)⁻¹
  have hc_pos : 0 < c := by positivity
  set B : H →L[𝕜] H := 1 - (c : 𝕜) • (A * A)
  have hB_sa : ContinuousLinearMap.adjoint B = B := by
    simp only [B, map_sub, hadj_one, hadj_real_smul, adjoint_mul_clm, hA_sa]
  have hB_norm : ‖B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound B zero_le_one fun v => ?_
    rw [one_mul]
    have hBv : B v = v - (c : 𝕜) • A (A v) := by
      simp [B, sub_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp]
    have hsq : ‖B v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hBv, norm_sub_sq (𝕜 := 𝕜)]
      have hinner : RCLike.re ⟪v, (c : 𝕜) • A (A v)⟫_𝕜 = c * ‖A v‖ ^ 2 := by
        rw [inner_smul_right, RCLike.re_ofReal_mul, ← ContinuousLinearMap.adjoint_inner_left,
          hA_sa, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
      have hnorm_y : ‖(c : 𝕜) • A (A v)‖ ^ 2 ≤ c * ‖A v‖ ^ 2 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc_pos.le, mul_pow]
        have hAA : ‖A (A v)‖ ≤ M * ‖A v‖ := A.le_opNorm (A v)
        have hAA_sq : ‖A (A v)‖ ^ 2 ≤ M ^ 2 * ‖A v‖ ^ 2 := by
          nlinarith [norm_nonneg (A (A v)), norm_nonneg (A v), mul_nonneg hM_pos.le (norm_nonneg (A v))]
        have hcM : c ^ 2 * M ^ 2 = c := by
          dsimp [c]; field_simp [hM_pos.ne']
        calc c ^ 2 * ‖A (A v)‖ ^ 2 ≤ c ^ 2 * (M ^ 2 * ‖A v‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hAA_sq (sq_nonneg c)
          _ = (c ^ 2 * M ^ 2) * ‖A v‖ ^ 2 := by ring
          _ = c * ‖A v‖ ^ 2 := by rw [hcM]
      rw [hinner]
      nlinarith [mul_nonneg hc_pos.le (sq_nonneg ‖A v‖)]
    nlinarith [norm_nonneg (B v), norm_nonneg v]
  have hBpow_le : ∀ n : ℕ, ‖B ^ n‖ ≤ 1 := fun n => by
    cases n with
    | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    | succ m =>
      calc ‖B ^ (m + 1)‖ ≤ ‖B‖ ^ (m + 1) := norm_pow_le' B (Nat.succ_pos m)
        _ ≤ 1 ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg B) hB_norm _
        _ = 1 := one_pow _
  -- Construct `Q_op = (1 - B)^{1/4}`, `S_op = (1 - B)^{1/2}`, `R = √M Q_op`, `absA = R * R`.
  have hs_Q : Summable (fun n : ℕ => ‖(fourthRootCoeff n : 𝕜) • B ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      summable_abs_fourthRootCoeff
    rw [norm_smul, RCLike.norm_ofReal]
    exact mul_le_of_le_one_right (abs_nonneg _) (hBpow_le n)
  have hs_S : Summable (fun n : ℕ => ‖(sqrtCoeff n : 𝕜) • B ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      summable_abs_sqrtCoeff
    rw [norm_smul, RCLike.norm_ofReal]
    exact mul_le_of_le_one_right (abs_nonneg _) (hBpow_le n)
  set Q_op : H →L[𝕜] H := ∑' n : ℕ, (fourthRootCoeff n : 𝕜) • B ^ n
  set S_op : H →L[𝕜] H := ∑' n : ℕ, (sqrtCoeff n : 𝕜) • B ^ n
  have hQ_sq : Q_op * Q_op = S_op := by
    dsimp [Q_op, S_op]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_Q hs_Q]
    refine tsum_congr fun n => ?_
    dsimp [sqrtCoeff]
    rw [RCLike.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hsum_ij : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, hsum_ij, RCLike.ofReal_mul]
  have hS_sq : S_op * S_op = 1 - B := by
    dsimp [S_op]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_S hs_S]
    have hterm : ∀ n : ℕ,
        (∑ ij ∈ Finset.antidiagonal n,
          ((sqrtCoeff ij.1 : 𝕜) • B ^ ij.1) * ((sqrtCoeff ij.2 : 𝕜) • B ^ ij.2)) =
        (fourthPowerCoeff n : 𝕜) • B ^ n := by
      intro n
      dsimp [fourthPowerCoeff]
      rw [RCLike.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hsum_ij : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, hsum_ij, RCLike.ofReal_mul]
    simp_rw [hterm]
    obtain ⟨hw0, hw1, hw2⟩ := fourthPowerCoeff_eq
    have hfin : ∑' n : ℕ, (fourthPowerCoeff n : 𝕜) • B ^ n =
        ∑ n ∈ Finset.range 2, (fourthPowerCoeff n : 𝕜) • B ^ n := by
      refine tsum_eq_sum fun n hn => ?_
      have hge : 2 ≤ n := by rw [Finset.mem_range] at hn; omega
      rw [hw2 n hge, RCLike.ofReal_zero, zero_smul]
    rw [hfin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hw0, hw1, RCLike.ofReal_one, RCLike.ofReal_neg, RCLike.ofReal_one, pow_zero, pow_one,
      one_smul, neg_one_smul, ← sub_eq_add_neg]
  set R : H →L[𝕜] H := (Real.sqrt M : 𝕜) • Q_op
  set absA : H →L[𝕜] H := R * R
  have hQ_sa : ContinuousLinearMap.adjoint Q_op = Q_op :=
    adjoint_tsum_real_pow_eq_self hB_sa hs_Q.of_norm
  have hR_sa : ContinuousLinearMap.adjoint R = R := by
    simp only [R, hadj_real_smul, hQ_sa]
  have habsA_sa : ContinuousLinearMap.adjoint absA = absA := by
    simp only [absA, adjoint_mul_clm, hR_sa]
  have habsA_sq : absA * absA = A * A := by
    have hR2 : absA = (M : 𝕜) • S_op := by
      dsimp [absA, R]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← RCLike.ofReal_mul,
        Real.mul_self_sqrt hM_pos.le, hQ_sq]
    rw [hR2, smul_mul_assoc, mul_smul_comm, smul_smul, ← RCLike.ofReal_mul, hS_sq]
    have h1B : 1 - B = (c : 𝕜) • (A * A) := by dsimp [B]; abel
    rw [h1B, smul_smul, ← RCLike.ofReal_mul]
    have hMc : M * M * c = 1 := by dsimp [c]; field_simp [hM_pos.ne']
    rw [hMc, RCLike.ofReal_one, one_smul]
  -- Commutant preservation through `A`, `B`, `Q_op`, `R`, `absA`.
  have hcomm_absA : ∀ S : H →L[𝕜] H, S * T = T * S → S * absA = absA * S := by
    intro S hST
    have hSA : S * A = A * S := by
      simp only [A, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hST]
    have hSB : S * B = B * S := by
      have hSA2 : S * (A * A) = (A * A) * S := by
        rw [← mul_assoc, hSA, mul_assoc, hSA, ← mul_assoc]
      simp only [B, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hSA2]
    have hSBpow : ∀ n : ℕ, S * B ^ n = B ^ n * S := fun n =>
      (Commute.pow_right hSB n).eq
    have hSQ : S * Q_op = Q_op * S := by
      have hL := hs_Q.of_norm.hasSum.mul_left S
      have hR := hs_Q.of_norm.hasSum.mul_right S
      have heq : (fun n : ℕ => S * ((fourthRootCoeff n : 𝕜) • B ^ n)) =
          fun n : ℕ => ((fourthRootCoeff n : 𝕜) • B ^ n) * S := by
        ext n; rw [mul_smul_comm, smul_mul_assoc, hSBpow n]
      rw [heq] at hL
      exact hL.unique hR
    have hSR : S * R = R * S := by
      simp only [R, mul_smul_comm, smul_mul_assoc, hSQ]
    calc S * (R * R) = (S * R) * R := (mul_assoc _ _ _).symm
      _ = (R * S) * R := by rw [hSR]
      _ = R * (S * R) := mul_assoc _ _ _
      _ = R * (R * S) := by rw [hSR]
      _ = (R * R) * S := (mul_assoc _ _ _).symm
  have hA_absA : A * absA = absA * A := by
    have hAT : A * T = T * A := by
      simp only [A, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    exact hcomm_absA A hAT
  -- Positive and negative parts `A_pos = (1/2)(absA + A)` and `A_neg = (1/2)(absA - A)`.
  set half : ℝ := (2 : ℝ)⁻¹
  have hhalf_ne : (half : 𝕜) ≠ 0 := by
    intro h
    have hre := congrArg RCLike.re h
    simp [half] at hre
  set A_pos : H →L[𝕜] H := (half : 𝕜) • (absA + A)
  set A_neg : H →L[𝕜] H := (half : 𝕜) • (absA - A)
  have hA_pos_sa : ContinuousLinearMap.adjoint A_pos = A_pos := by
    simp only [A_pos, hadj_real_smul, map_add, habsA_sa, hA_sa]
  have hA_neg_sa : ContinuousLinearMap.adjoint A_neg = A_neg := by
    simp only [A_neg, hadj_real_smul, map_sub, habsA_sa, hA_sa]
  have hpos_neg_zero : A_pos * A_neg = 0 := by
    dsimp [A_pos, A_neg]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hdiff : (absA + A) * (absA - A) = 0 := by
      rw [mul_sub, add_mul, add_mul, habsA_sq, hA_absA]
      abel
    rw [hdiff, smul_zero]
  -- Closed kernel `K = ker A_pos` and orthogonal projection `P = K.starProjection`.
  set K : Submodule 𝕜 H := LinearMap.ker (A_pos : H →ₗ[𝕜] H)
  have hK_closed : IsClosed (K : Set H) := by
    have hset : (K : Set H) = A_pos ⁻¹' {(0 : H)} := by
      ext x; rfl
    rw [hset]
    exact isClosed_singleton.preimage A_pos.continuous
  have : CompleteSpace K := hK_closed.completeSpace_coe
  set P : H →L[𝕜] H := K.starProjection
  have hP_mem : ∀ x : H, P x ∈ K := fun x => Submodule.starProjection_apply_mem K x
  have hP_orth : ∀ x : H, x - P x ∈ Kᗮ := fun x => Submodule.sub_starProjection_mem_orthogonal x
  have hP_on_K : ∀ x ∈ K, P x = x := fun x hx => Submodule.starProjection_eq_self_iff.mpr hx
  have hP_on_Korth : ∀ x ∈ Kᗮ, P x = 0 := fun x hx => by
    have h1 : P x ∈ K := hP_mem x
    have h2 : P x ∈ Kᗮ := by
      have hsub : x - P x ∈ Kᗮ := hP_orth x
      have heq : P x = x - (x - P x) := by abel
      rw [heq]
      exact Kᗮ.sub_mem hx hsub
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal K (P x)).mp h2 (P x) h1)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · -- `P * P = P`
    apply ContinuousLinearMap.ext; intro x
    exact hP_on_K (P x) (hP_mem x)
  · -- `P† = P`
    apply ContinuousLinearMap.ext; intro x
    apply ext_inner_right 𝕜; intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hx : x = P x + (x - P x) := by abel
    have hy : y = P y + (y - P y) := by abel
    have h1 : ⟪x - P x, P y⟫_𝕜 = 0 := by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal K (x - P x)).mp (hP_orth x) (P y) (hP_mem y),
        map_zero]
    have h2 : ⟪P x, y - P y⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal K (y - P y)).mp (hP_orth y) (P x) (hP_mem x)
    calc ⟪x, P y⟫_𝕜 = ⟪P x + (x - P x), P y⟫_𝕜 := by rw [← hx]
      _ = ⟪P x, P y⟫_𝕜 + ⟪x - P x, P y⟫_𝕜 := inner_add_left _ _ _
      _ = ⟪P x, P y⟫_𝕜 := by rw [h1, add_zero]
      _ = ⟪P x, P y⟫_𝕜 + ⟪P x, y - P y⟫_𝕜 := by rw [h2, add_zero]
      _ = ⟪P x, P y + (y - P y)⟫_𝕜 := (inner_add_right _ _ _).symm
      _ = ⟪P x, y⟫_𝕜 := by rw [← hy]
  · -- Commutant: `S * T = T * S → S * P = P * S`
    intro S hST
    have hS_comm_pos : S * A_pos = A_pos * S := by
      have hSA : S * A = A * S := by
        simp only [A, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hST]
      simp only [A_pos, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hcomm_absA S hST, hSA]
    have hSadj_T : ContinuousLinearMap.adjoint S * T = T * ContinuousLinearMap.adjoint S := by
      have h1 := congrArg ContinuousLinearMap.adjoint hST
      simp only [adjoint_mul_clm, hT_sa] at h1
      exact h1.symm
    have hSadj_comm_pos : ContinuousLinearMap.adjoint S * A_pos =
        A_pos * ContinuousLinearMap.adjoint S := by
      have hSA : ContinuousLinearMap.adjoint S * A = A * ContinuousLinearMap.adjoint S := by
        simp only [A, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hSadj_T]
      simp only [A_pos, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
        hcomm_absA _ hSadj_T, hSA]
    have hS_K : ∀ u ∈ K, S u ∈ K := fun u hu => by
      change A_pos (S u) = 0
      have hcomm_u : A_pos (S u) = S (A_pos u) :=
        (congrArg (fun L : H →L[𝕜] H => L u) hS_comm_pos).symm
      rw [hcomm_u, show A_pos u = 0 from hu, map_zero]
    have hSadj_K : ∀ w ∈ K, ContinuousLinearMap.adjoint S w ∈ K := fun w hw => by
      change A_pos (ContinuousLinearMap.adjoint S w) = 0
      have hcomm_w : A_pos (ContinuousLinearMap.adjoint S w) =
          ContinuousLinearMap.adjoint S (A_pos w) :=
        (congrArg (fun L : H →L[𝕜] H => L w) hSadj_comm_pos).symm
      rw [hcomm_w, show A_pos w = 0 from hw, map_zero]
    have hS_Korth : ∀ v ∈ Kᗮ, S v ∈ Kᗮ := fun v hv => by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact (Submodule.mem_orthogonal K v).mp hv (ContinuousLinearMap.adjoint S w) (hSadj_K w hw)
    apply ContinuousLinearMap.ext; intro x
    have hx : x = P x + (x - P x) := by abel
    change S (P x) = P (S x)
    symm
    calc P (S x) = P (S (P x + (x - P x))) := by rw [← hx]
      _ = P (S (P x)) + P (S (x - P x)) := by rw [map_add, map_add]
      _ = S (P x) + 0 := by
          rw [hP_on_K (S (P x)) (hS_K (P x) (hP_mem x)),
            hP_on_Korth (S (x - P x)) (hS_Korth (x - P x) (hP_orth x))]
      _ = S (P x) := add_zero _
  · -- Lower spectral cut: `Re ⟪T (P v), P v⟫_𝕜 ≤ a * ‖P v‖ ^ 2`
    intro v
    set u : H := P v
    have hApos_u : A_pos u = 0 := hP_mem v
    have hsum0 : absA u + A u = 0 := by
      have h1 : (half : 𝕜) • (absA u + A u) = 0 := by
        simpa [A_pos, smul_apply, add_apply] using hApos_u
      exact (smul_eq_zero.mp h1).resolve_left hhalf_ne
    have hAu : A u = -(R (R u)) := eq_neg_of_add_eq_zero_right hsum0
    have hTu : T u = A u + (a : 𝕜) • u := by
      simp only [A, sub_apply, smul_apply, one_apply_eq_self]
      abel
    rw [hTu, inner_add_left, inner_smul_left, RCLike.conj_ofReal, map_add, RCLike.re_ofReal_mul,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), hAu, inner_neg_left, map_neg,
      ← ContinuousLinearMap.adjoint_inner_right, hR_sa,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
    linarith [sq_nonneg ‖R u‖]
  · -- Upper spectral cut: `a * ‖(1 - P) v‖ ^ 2 ≤ Re ⟪T ((1 - P) v), (1 - P) v⟫_𝕜`
    intro v
    set u : H := (1 - P) v
    have hu_orth : u ∈ Kᗮ := by
      have : u = v - P v := rfl
      rw [this]; exact hP_orth v
    have hAneg_u : A_neg u = 0 := by
      have hinner0 : ⟪A_neg u, A_neg u⟫_𝕜 = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hA_neg_sa]
        have hmem : A_neg (A_neg u) ∈ K := by
          change A_pos (A_neg (A_neg u)) = 0
          have h1 : (A_pos * A_neg) (A_neg u) = 0 := by rw [hpos_neg_zero]; rfl
          exact h1
        rw [← inner_conj_symm,
          (Submodule.mem_orthogonal K u).mp hu_orth (A_neg (A_neg u)) hmem, map_zero]
      exact inner_self_eq_zero.mp hinner0
    have hdiff0 : absA u - A u = 0 := by
      have h1 : (half : 𝕜) • (absA u - A u) = 0 := by
        simpa [A_neg, smul_apply, sub_apply] using hAneg_u
      exact (smul_eq_zero.mp h1).resolve_left hhalf_ne
    have hAu : A u = R (R u) := (sub_eq_zero.mp hdiff0).symm
    have hTu : T u = A u + (a : 𝕜) • u := by
      simp only [A, sub_apply, smul_apply, one_apply_eq_self]
      abel
    rw [hTu, inner_add_left, inner_smul_left, RCLike.conj_ofReal, map_add, RCLike.re_ofReal_mul,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), hAu,
      ← ContinuousLinearMap.adjoint_inner_right, hR_sa,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
    linarith [sq_nonneg ‖R u‖]

/-- Pure-kernel proof of **C8c** (`PeterWeylSU2CasimirDensity.{u}`): zero external citations,
combining `peterWeylSU2CasimirDensity_of_spectralProjection` with `spectralProjectionSelfAdjoint_pure`. -/
theorem peterWeylSU2CasimirDensity_pure : PeterWeylSU2CasimirDensity.{u} :=
  peterWeylSU2CasimirDensity_of_spectralProjection spectralProjectionSelfAdjoint_pure

end MainTheorem

end MicrotransitiveBanachSpacesAreHilbert.Problem15

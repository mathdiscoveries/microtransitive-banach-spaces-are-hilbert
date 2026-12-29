/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Tactic

/-!
# Pure-Kernel Proof of Sinclair's Spectral Radius Theorem (`SinclairSpectralRadius`, `C5`)

Proves `sinclairSpectralRadius_pure : SinclairSpectralRadius.{u}`: for every bounded Hermitian
operator `H` on a complex Banach space `X` (meaning `exp(i t H)` is a linear isometry for all
`t : ℝ`), the spectral radius equals the operator norm:

    spectralRadius ℂ H = (‖H‖₊ : ENNReal).

The proof is completely elementary and self-contained in four pure-kernel blocks (zero
Weierstrass products, zero Phragmén–Lindelöf, zero external citations):

1. **Secant power series (`isUnit_opCos_of_spectralRadius_lt`):** `Complex.cos z` is nonvanishing
   on the open disk `‖z‖ < π / 2`; its Cauchy–Taylor inverse series evaluates via Gelfand's
   spectral radius formula to a two-sided inverse of `opCos A` whenever `r(A) < π / 2`.
2. **Sine spectral radius (`spectralRadius_opSin_lt_one`):** Quadratic factorization
   `(e^{i A} - u₁)(e^{i A} - u₂) = 2 i e^{i A} (opSin A - μ I)` with `u₁ u₂ = -1` reduces
   invertibility of `opSin A - μ I` (`‖μ‖ ≥ 1`) to Neumann series when `‖u₁‖ ≠ 1` and to
   `IsUnit (opCos A)` when `μ = ±1`. For nontrivial `X` and `r(H) < π / 2`, this gives
   `r(opSin(t H)) < 1` for every `t ∈ [0, 1]`.
3. **Arcsine Taylor series (`arcsinDerivCoeff`, `arcsinCoeff`):** The recursive series
   `A(x) = ∑ aₙ x^{2n}` satisfies `(1 - x²) A'(x) = x A(x)`, giving `(1 - x²) A(x)² = 1`, the
   exact Cauchy convolution identity `∑_{j+k=n} aⱼ aₖ = 1`, `F(x) = ∑ cₙ x^{2n+1} = arcsin x` on
   `[0, 1)`, and `∑' n, cₙ ≤ π / 2`.
4. **Arcsine inversion (`norm_le_pi_div_two_of_spectralRadius_lt`):** For nontrivial `X` with
   `r(H) < π / 2`, locally on `[0, 1]`,
   `f(t) = ∑ cₙ (opSin(t H))^{2n+1}` differentiates termwise to `g(t) * H`, where
   `g(t) = (∑ aₙ (opSin(t H))^{2n}) * opCos(t H)` satisfies `g(t)² = 1` and `g(0) = 1`, hence
   `g(t) = 1` and `f(1) = H`, giving `‖H‖ = ‖f(1)‖ ≤ ∑' n, cₙ ≤ π / 2`. Rescaling concludes
   `‖H‖ ≤ r(H)`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped NNReal

universe u

/-! ## 1. Elementary Calculus, Series, and Algebra Helpers -/

section Helpers

/-- Zero-derivative theorem on a closed interval `[a, b]` for any real normed space `E`. -/
private theorem eq_of_hasDerivAt_zero_Icc
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt F 0 t) :
    F b = F a := by
  suffices h0 : ‖F b - F a‖ = 0 from sub_eq_zero.mp (norm_eq_zero.mp h0)
  apply le_antisymm _ (norm_nonneg _)
  by_contra hpos
  push Not at hpos
  have hab_lt : a < b := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp at hpos
    · exact hlt
  set ε : ℝ := ‖F b - F a‖ / (2 * (b - a))
  have hε_pos : 0 < ε := by
    have : 0 < b - a := sub_pos.mpr hab_lt
    positivity
  let S : Set ℝ := {t : ℝ | a ≤ t ∧ t ≤ b ∧ ‖F t - F a‖ ≤ ε * (t - a)}
  have haS : a ∈ S := by simp [S, hab]
  have hSbdd : BddAbove S := ⟨b, fun _ ht => ht.2.1⟩
  set t₀ : ℝ := sSup S
  have ht₀_ge : a ≤ t₀ := le_csSup hSbdd haS
  have ht₀_le : t₀ ≤ b := csSup_le ⟨a, haS⟩ fun _ ht => ht.2.1
  have hlo := (Asymptotics.isLittleO_iff.mp
    (hasDerivAt_iff_isLittleO.mp (hderiv t₀ ⟨ht₀_ge, ht₀_le⟩)))
    (c := ε / 2) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hlo
  have hnear : ∀ s : ℝ, |s - t₀| < δ → ‖F s - F t₀‖ ≤ (ε / 2) * |s - t₀| := by
    intro s hs
    have h1 := hδ (by rwa [Real.dist_eq])
    simpa [Real.norm_eq_abs] using h1
  have ht₀_S : ‖F t₀ - F a‖ ≤ ε * (t₀ - a) := by
    by_contra hgt
    push Not at hgt
    set η : ℝ := ‖F t₀ - F a‖ - ε * (t₀ - a)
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
    rw [abs_of_nonpos (by linarith)] at hFt
    have htri : ‖F t₀ - F a‖ ≤ ‖F t₀ - F t‖ + ‖F t - F a‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (F t₀ - F t) (F t - F a)
    have hsym : ‖F t₀ - F t‖ = ‖F t - F t₀‖ := norm_sub_rev (F t₀) (F t)
    have hr_le_eta : r ≤ η / (ε + 1) := min_le_right _ _
    have hr_mul : r * (ε + 1) ≤ η := (le_div_iff₀ (by positivity)).mp hr_le_eta
    have hε_t : ε * (t - a) ≤ ε * (t₀ - a) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
    have hFt_bound : (ε / 2) * (t₀ - t) < η := by nlinarith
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
    rw [abs_of_pos (by linarith)] at hFt₁
    have htri : ‖F t₁ - F a‖ ≤ ‖F t₁ - F t₀‖ + ‖F t₀ - F a‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (F t₁ - F t₀) (F t₀ - F a)
    have ht₁S : t₁ ∈ S := ⟨by linarith, ht₁_le, by nlinarith⟩
    have := le_csSup hSbdd ht₁S
    linarith
  rw [ht₀_eq] at ht₀_S
  have hεb : ε * (b - a) = ‖F b - F a‖ / 2 := by
    dsimp [ε]
    field_simp [(sub_pos.mpr hab_lt).ne']
  linarith

/-- Elementary summability of `n ↦ n * r ^ n` for `0 ≤ r < 1` via Bernoulli's inequality. -/
private theorem summable_nat_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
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
    have hrn : 0 < r ^ n := pow_pos hr_pos n
    exact (le_div_iff₀ hrn).mp hne
  have hstep : (n : ℝ) * r ^ n ≤ ε⁻¹ * u ^ n := by
    rw [← div_eq_inv_mul, le_div_iff₀ hε_pos]
    linarith
  exact hstep

/-- A complex power series with geometric coefficient bound that vanishes on a real interval
`(0, δ)` has all coefficients zero. -/
private theorem powerSeries_coeff_eq_zero_of_eq_zero_on_Ioo
    {c : ℕ → ℂ} {R M δ : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hδ : 0 < δ) (hδR : δ ≤ R / 2)
    (hbound : ∀ n : ℕ, ‖c n‖ * R ^ n ≤ M)
    (hzero : ∀ t : ℝ, 0 < t → t < δ → ∑' n : ℕ, c n * (t : ℂ) ^ n = 0) :
    ∀ n : ℕ, c n = 0 := by
  have hc_norm : ∀ n : ℕ, ‖c n‖ ≤ M / R ^ n := fun n =>
    (le_div_iff₀ (pow_pos hR n)).mpr (hbound n)
  have hsumm_t : ∀ t : ℝ, 0 < t → t < δ → Summable (fun n : ℕ => c n * (t : ℂ) ^ n) := by
    intro t ht0 htδ
    refine Summable.of_norm_bounded (g := fun n => M * (1 / 2 : ℝ) ^ n)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M) fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have htR : t / R ≤ 1 / 2 := by
      rw [div_le_iff₀ hR]; linarith
    calc ‖c n‖ * t ^ n ≤ (M / R ^ n) * t ^ n :=
          mul_le_mul_of_nonneg_right (hc_norm n) (pow_nonneg ht0.le n)
      _ = M * (t / R) ^ n := by rw [div_pow]; ring
      _ ≤ M * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (div_nonneg ht0.le hR.le) htR n) hM
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_contra hne
    have hpos : 0 < ‖c N‖ := norm_pos_iff.mpr hne
    set K : ℝ := 2 * M / R ^ (N + 1) + 1
    have hK_pos : 0 < K := by positivity
    set t : ℝ := min (δ / 2) (‖c N‖ / (2 * K))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_lt : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hsum_full := hsumm_t t ht_pos ht_lt
    have hsplit : ∑' n : ℕ, c n * (t : ℂ) ^ n =
        (∑ n ∈ Finset.range N, c n * (t : ℂ) ^ n) +
        ∑' k : ℕ, c (k + N) * (t : ℂ) ^ (k + N) :=
      (hsum_full.sum_add_tsum_nat_add N).symm
    have hfin0 : ∑ n ∈ Finset.range N, c n * (t : ℂ) ^ n = 0 :=
      Finset.sum_eq_zero fun m hm => by rw [ih m (Finset.mem_range.mp hm), zero_mul]
    have htail_zero : ∑' k : ℕ, c (k + N) * (t : ℂ) ^ (k + N) = 0 := by
      have h0 := hzero t ht_pos ht_lt
      rw [hsplit, hfin0, zero_add] at h0
      exact h0
    have htail_summ : Summable (fun k : ℕ => c (k + N) * (t : ℂ) ^ (k + N)) :=
      hsum_full.comp_injective (add_left_injective N)
    have htail_eq : ∑' k : ℕ, c (k + N) * (t : ℂ) ^ (k + N) =
        c N * (t : ℂ) ^ N + ∑' k : ℕ, c (k + 1 + N) * (t : ℂ) ^ (k + 1 + N) := by
      simpa [Nat.zero_add] using htail_summ.tsum_eq_zero_add
    have hfact_summ : Summable (fun k : ℕ => c (k + N + 1) * (t : ℂ) ^ k) := by
      refine Summable.of_norm_bounded (g := fun k => (M / R ^ (N + 1)) * (1 / 2 : ℝ) ^ k)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun k => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have htR : t / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
      calc ‖c (k + N + 1)‖ * t ^ k
          ≤ (M / R ^ (k + N + 1)) * t ^ k :=
            mul_le_mul_of_nonneg_right (hc_norm _) (pow_nonneg ht_pos.le k)
        _ = (M / R ^ (N + 1)) * (t / R) ^ k := by
            rw [show k + N + 1 = (N + 1) + k by omega, pow_add, div_pow]
            field_simp [hR.ne']
        _ ≤ (M / R ^ (N + 1)) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg ht_pos.le hR.le) htR k) (by positivity)
    have htail_fact : ∑' k : ℕ, c (k + 1 + N) * (t : ℂ) ^ (k + 1 + N) =
        (t : ℂ) ^ N * ((t : ℂ) * ∑' k : ℕ, c (k + N + 1) * (t : ℂ) ^ k) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      congr 1; ext k
      have hidx : k + 1 + N = k + N + 1 := by omega
      rw [hidx, pow_succ, pow_add]
      ring
    have hcn_eq : c N = -((t : ℂ) * ∑' k : ℕ, c (k + N + 1) * (t : ℂ) ^ k) := by
      have h1 : (t : ℂ) ^ N * (c N + (t : ℂ) * ∑' k : ℕ, c (k + N + 1) * (t : ℂ) ^ k) = 0 := by
        calc (t : ℂ) ^ N * (c N + (t : ℂ) * ∑' k : ℕ, c (k + N + 1) * (t : ℂ) ^ k)
            = c N * (t : ℂ) ^ N + (t : ℂ) ^ N * ((t : ℂ) * ∑' k : ℕ, c (k + N + 1) * (t : ℂ) ^ k) := by
              ring
          _ = ∑' k : ℕ, c (k + N) * (t : ℂ) ^ (k + N) := by rw [← htail_fact, ← htail_eq]
          _ = 0 := htail_zero
      have htn : (t : ℂ) ^ N ≠ 0 := pow_ne_zero N (Complex.ofReal_ne_zero.mpr ht_pos.ne')
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h1).resolve_left htn)
    have hrem_norm : ‖∑' k : ℕ, c (k + N + 1) * (t : ℂ) ^ k‖ ≤ K := by
      have hsum_norm : Summable (fun k : ℕ => ‖c (k + N + 1) * (t : ℂ) ^ k‖) :=
        hfact_summ.norm
      have hgeom : Summable (fun k : ℕ => (M / R ^ (N + 1)) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hle : ∑' k : ℕ, ‖c (k + N + 1) * (t : ℂ) ^ k‖ ≤
          ∑' k : ℕ, (M / R ^ (N + 1)) * (1 / 2 : ℝ) ^ k := by
        refine hsum_norm.tsum_le_tsum (fun k => ?_) hgeom
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        have htR : t / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
        calc ‖c (k + N + 1)‖ * t ^ k
            ≤ (M / R ^ (k + N + 1)) * t ^ k :=
              mul_le_mul_of_nonneg_right (hc_norm _) (pow_nonneg ht_pos.le k)
          _ = (M / R ^ (N + 1)) * (t / R) ^ k := by
              rw [show k + N + 1 = (N + 1) + k by omega, pow_add, div_pow]
              field_simp [hR.ne']
          _ ≤ (M / R ^ (N + 1)) * (1 / 2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (div_nonneg ht_pos.le hR.le) htR k) (by positivity)
      have hgeom_val : ∑' k : ℕ, (M / R ^ (N + 1)) * (1 / 2 : ℝ) ^ k = 2 * M / R ^ (N + 1) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      calc ‖∑' k : ℕ, c (k + N + 1) * (t : ℂ) ^ k‖
          ≤ ∑' k : ℕ, ‖c (k + N + 1) * (t : ℂ) ^ k‖ := norm_tsum_le_tsum_norm hsum_norm
        _ ≤ 2 * M / R ^ (N + 1) := by linarith
        _ ≤ K := by dsimp [K]; linarith
    have hcn_le : ‖c N‖ ≤ t * K := by
      rw [hcn_eq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact mul_le_mul_of_nonneg_left hrem_norm ht_pos.le
    have ht_le : t ≤ ‖c N‖ / (2 * K) := min_le_right _ _
    have htK : t * K ≤ ‖c N‖ / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp ht_le
      linarith
    linarith

/-- Explicit complex square root: every `z : ℂ` has a square root `s : ℂ` with `s ^ 2 = z`. -/
private theorem exists_complex_sq_eq (z : ℂ) : ∃ s : ℂ, s ^ 2 = z := by
  set r : ℝ := ‖z‖
  have hr_ge : |z.re| ≤ r := Complex.abs_re_le_norm z
  have hra_nn : 0 ≤ (r + z.re) / 2 := by linarith [(abs_le.mp hr_ge).1]
  have hrb_nn : 0 ≤ (r - z.re) / 2 := by linarith [(abs_le.mp hr_ge).2]
  set x : ℝ := Real.sqrt ((r + z.re) / 2)
  set sg : ℝ := if 0 ≤ z.im then 1 else -1
  set y : ℝ := sg * Real.sqrt ((r - z.re) / 2)
  refine ⟨⟨x, y⟩, ?_⟩
  have hsg_sq : sg ^ 2 = 1 := by
    dsimp [sg]; split_ifs <;> norm_num
  have hsg_im : sg * |z.im| = z.im := by
    dsimp [sg]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [abs_of_neg h]; ring
  have hprod : Real.sqrt ((r + z.re) / 2) * Real.sqrt ((r - z.re) / 2) = |z.im| / 2 := by
    rw [← Real.sqrt_mul hra_nn]
    have hsq : ((r + z.re) / 2) * ((r - z.re) / 2) = (|z.im| / 2) ^ 2 := by
      have hnorm : r ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        dsimp [r]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [div_pow, sq_abs]
      linarith
    rw [hsq, Real.sqrt_sq (by positivity)]
  apply Complex.ext
  · rw [sq, Complex.mul_re]
    have hx2 : x * x = (r + z.re) / 2 := Real.mul_self_sqrt hra_nn
    have hy2 : y * y = (r - z.re) / 2 := by
      dsimp [y]
      calc (sg * Real.sqrt ((r - z.re) / 2)) * (sg * Real.sqrt ((r - z.re) / 2))
          = sg ^ 2 * (Real.sqrt ((r - z.re) / 2) * Real.sqrt ((r - z.re) / 2)) := by ring
        _ = 1 * ((r - z.re) / 2) := by rw [hsg_sq, Real.mul_self_sqrt hrb_nn]
        _ = (r - z.re) / 2 := one_mul _
    linarith
  · rw [sq, Complex.mul_im]
    have hxy : x * y = z.im / 2 := by
      dsimp [x, y]
      calc Real.sqrt ((r + z.re) / 2) * (sg * Real.sqrt ((r - z.re) / 2))
          = sg * (Real.sqrt ((r + z.re) / 2) * Real.sqrt ((r - z.re) / 2)) := by ring
        _ = sg * (|z.im| / 2) := by rw [hprod]
        _ = (sg * |z.im|) / 2 := by ring
        _ = z.im / 2 := by rw [hsg_im]
    linarith

/-- If commuting elements `a, b` have a unit product `a * b`, then both `a` and `b` are units. -/
private theorem isUnit_of_mul_commute {𝔸 : Type u} [Ring 𝔸] {a b : 𝔸}
    (hcomm : Commute a b) (hu : IsUnit (a * b)) : IsUnit a ∧ IsUnit b := by
  obtain ⟨u, hu_eq⟩ := hu
  have hab : a * b = (u : 𝔸) := hu_eq.symm
  have hba : b * a = (u : 𝔸) := hcomm.eq.symm.trans hab
  have hu_comm_a : (u⁻¹ : 𝔸ˣ) * a = a * (u⁻¹ : 𝔸ˣ) := by
    have h1 : (u : 𝔸) * a = a * (u : 𝔸) := by
      rw [← hab, mul_assoc, hcomm.eq, ← mul_assoc]
    calc (↑u⁻¹ : 𝔸) * a = (↑u⁻¹ : 𝔸) * (a * (u : 𝔸)) * (↑u⁻¹ : 𝔸) := by
          rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      _ = (↑u⁻¹ : 𝔸) * ((u : 𝔸) * a) * (↑u⁻¹ : 𝔸) := by rw [h1]
      _ = a * (↑u⁻¹ : 𝔸) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hu_comm_b : (u⁻¹ : 𝔸ˣ) * b = b * (u⁻¹ : 𝔸ˣ) := by
    have h1 : (u : 𝔸) * b = b * (u : 𝔸) := by
      rw [← hba, mul_assoc, hcomm.eq.symm, ← mul_assoc]
    calc (↑u⁻¹ : 𝔸) * b = (↑u⁻¹ : 𝔸) * (b * (u : 𝔸)) * (↑u⁻¹ : 𝔸) := by
          rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      _ = (↑u⁻¹ : 𝔸) * ((u : 𝔸) * b) * (↑u⁻¹ : 𝔸) := by rw [h1]
      _ = b * (↑u⁻¹ : 𝔸) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨⟨⟨a, b * (↑u⁻¹ : 𝔸), ?_, ?_⟩, rfl⟩, ⟨⟨b, a * (↑u⁻¹ : 𝔸), ?_, ?_⟩, rfl⟩⟩
  · rw [← mul_assoc, hab, Units.mul_inv]
  · rw [mul_assoc, hu_comm_a, ← mul_assoc, hba, Units.mul_inv]
  · rw [← mul_assoc, hba, Units.mul_inv]
  · rw [mul_assoc, hu_comm_b, ← mul_assoc, hab, Units.mul_inv]

/-- Second-order remainder bound for `NormedSpace.exp` in a complex Banach algebra:
`‖exp A - 1 - A‖ ≤ ‖A‖ ^ 2 * Real.exp ‖A‖`. -/
private theorem norm_exp_sub_one_sub_le_C
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (A : 𝔸) :
    ‖NormedSpace.exp A - 1 - A‖ ≤ ‖A‖ ^ 2 * Real.exp ‖A‖ := by
  have hHas : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) A
  have hShift : HasSum (fun n : ℕ => (((n + 2).factorial : ℂ)⁻¹) • A ^ (n + 2))
      (NormedSpace.exp A - 1 - A) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr hHas
    have hfin : ∑ i ∈ Finset.range 2, ((i.factorial : ℂ)⁻¹) • A ^ i = 1 + A := by
      simp [Finset.sum_range_succ]
    rw [hfin, sub_add_eq_sub_sub] at h1
    exact h1
  have hReal : HasSum (fun n : ℕ => ‖A‖ ^ 2 * (‖A‖ ^ n / (n.factorial : ℝ)))
      (‖A‖ ^ 2 * Real.exp ‖A‖) := by
    have h0 : HasSum (fun n : ℕ => ‖A‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖A‖) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ‖A‖
    exact h0.mul_left (‖A‖ ^ 2)
  have hTerm : ∀ n : ℕ, ‖(((n + 2).factorial : ℂ)⁻¹) • A ^ (n + 2)‖ ≤
      ‖A‖ ^ 2 * (‖A‖ ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfact_le : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : n ≤ n + 2)
    have hinv_le : (((n + 2).factorial : ℝ)⁻¹) ≤ (n.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hfact_le
    have hpow : ‖A ^ (n + 2)‖ ≤ ‖A‖ ^ (n + 2) := norm_pow_le' A (by omega)
    calc (((n + 2).factorial : ℝ)⁻¹) * ‖A ^ (n + 2)‖
        ≤ (n.factorial : ℝ)⁻¹ * ‖A‖ ^ (n + 2) :=
          mul_le_mul hinv_le hpow (norm_nonneg _) (by positivity)
      _ = ‖A‖ ^ 2 * (‖A‖ ^ n / (n.factorial : ℝ)) := by
          rw [pow_add, div_eq_mul_inv]; ring
  have hSumm : Summable (fun n : ℕ => ‖(((n + 2).factorial : ℂ)⁻¹) • A ^ (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm hReal.summable
  calc ‖NormedSpace.exp A - 1 - A‖
      = ‖∑' n : ℕ, (((n + 2).factorial : ℂ)⁻¹) • A ^ (n + 2)‖ := by rw [hShift.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖(((n + 2).factorial : ℂ)⁻¹) • A ^ (n + 2)‖ := norm_tsum_le_tsum_norm hSumm
    _ ≤ ∑' n : ℕ, (‖A‖ ^ 2 * (‖A‖ ^ n / (n.factorial : ℝ))) :=
        hSumm.tsum_le_tsum hTerm hReal.summable
    _ = ‖A‖ ^ 2 * Real.exp ‖A‖ := hReal.tsum_eq

/-- Derivative of `s : ℝ ↦ exp ((s : ℂ) • B)` at `t : ℝ` is `exp ((t : ℂ) • B) * B`. -/
private theorem hasDerivAt_exp_real_smul
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (B : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • B))
      (NormedSpace.exp ((t : ℂ) • B) * B) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set K : ℝ := ‖NormedSpace.exp ((t : ℂ) • B)‖ * ‖B‖ ^ 2 * Real.exp ‖B‖ + 1
  have hK_pos : 0 < K := by positivity
  set δ : ℝ := min 1 (c / K)
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hc hK_pos)
  filter_upwards [Metric.ball_mem_nhds t hδ_pos] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  set h : ℝ := s - t
  have hs_eq : s = t + h := by dsimp [h]; ring
  have hcomm : Commute ((t : ℂ) • B) ((h : ℂ) • B) :=
    ((Commute.refl B).smul_left (t : ℂ)).smul_right (h : ℂ)
  have hball : ∀ X : 𝔸, X ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℂ 𝔸).radius :=
    fun X => (NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top X 0
  have hexp_add : NormedSpace.exp ((s : ℂ) • B) =
      NormedSpace.exp ((t : ℂ) • B) * NormedSpace.exp ((h : ℂ) • B) := by
    rw [hs_eq, Complex.ofReal_add, add_smul]
    exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm (hball _) (hball _)
  have hdiff : NormedSpace.exp ((s : ℂ) • B) - NormedSpace.exp ((t : ℂ) • B) -
      h • (NormedSpace.exp ((t : ℂ) • B) * B) =
      NormedSpace.exp ((t : ℂ) • B) * (NormedSpace.exp ((h : ℂ) • B) - 1 - (h : ℂ) • B) := by
    rw [hexp_add, mul_sub, mul_sub, mul_one, mul_smul_comm]
    simp only [Complex.coe_smul]
  have hh_lt1 : |h| ≤ 1 := le_trans (le_of_lt hs) (min_le_left _ _)
  have hh_ltc : |h| ≤ c / K := le_trans (le_of_lt hs) (min_le_right _ _)
  have hnorm_hB : ‖(h : ℂ) • B‖ = |h| * ‖B‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hexp_hB : Real.exp ‖(h : ℂ) • B‖ ≤ Real.exp ‖B‖ := by
    rw [hnorm_hB]
    exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg B])
  have hrem_le : ‖NormedSpace.exp ((h : ℂ) • B) - 1 - (h : ℂ) • B‖ ≤
      |h| ^ 2 * ‖B‖ ^ 2 * Real.exp ‖B‖ := by
    calc ‖NormedSpace.exp ((h : ℂ) • B) - 1 - (h : ℂ) • B‖
        ≤ ‖(h : ℂ) • B‖ ^ 2 * Real.exp ‖(h : ℂ) • B‖ := norm_exp_sub_one_sub_le_C _
      _ = |h| ^ 2 * ‖B‖ ^ 2 * Real.exp ‖(h : ℂ) • B‖ := by rw [hnorm_hB, mul_pow]
      _ ≤ |h| ^ 2 * ‖B‖ ^ 2 * Real.exp ‖B‖ :=
          mul_le_mul_of_nonneg_left hexp_hB (by positivity)
  have hK_le : ‖NormedSpace.exp ((t : ℂ) • B)‖ * ‖B‖ ^ 2 * Real.exp ‖B‖ ≤ K := by
    dsimp [K]; linarith
  have hKh : |h| * K ≤ c := (le_div_iff₀ hK_pos).mp hh_ltc
  calc ‖NormedSpace.exp ((s : ℂ) • B) - NormedSpace.exp ((t : ℂ) • B) -
          (s - t) • (NormedSpace.exp ((t : ℂ) • B) * B)‖
      = ‖NormedSpace.exp ((t : ℂ) • B) * (NormedSpace.exp ((h : ℂ) • B) - 1 - (h : ℂ) • B)‖ := by
          rw [hdiff]
    _ ≤ ‖NormedSpace.exp ((t : ℂ) • B)‖ * ‖NormedSpace.exp ((h : ℂ) • B) - 1 - (h : ℂ) • B‖ :=
          norm_mul_le _ _
    _ ≤ ‖NormedSpace.exp ((t : ℂ) • B)‖ * (|h| ^ 2 * ‖B‖ ^ 2 * Real.exp ‖B‖) :=
          mul_le_mul_of_nonneg_left hrem_le (norm_nonneg _)
    _ = |h| * (‖NormedSpace.exp ((t : ℂ) • B)‖ * ‖B‖ ^ 2 * Real.exp ‖B‖) * |h| := by ring
    _ ≤ |h| * K * |h| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hK_le (abs_nonneg h)) (abs_nonneg h)
    _ ≤ c * |h| := mul_le_mul_of_nonneg_right hKh (abs_nonneg h)
    _ = c * ‖s - t‖ := by rw [Real.norm_eq_abs]

end Helpers

/-! ## 2. Operator Sine & Cosine (`opSin`, `opCos`) and Block 1 (`IsUnit (opCos A)`) -/

section OpTrigAndBlock1

/-- Operator sine `sin(A) = (exp(i A) - exp(-i A)) / (2 i)` in a complex Banach algebra. -/
noncomputable def opSin {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] (A : 𝔸) : 𝔸 :=
  (2 * Complex.I)⁻¹ • (NormedSpace.exp (Complex.I • A) - NormedSpace.exp ((-Complex.I) • A))

/-- Operator cosine `cos(A) = (exp(i A) + exp(-i A)) / 2` in a complex Banach algebra. -/
noncomputable def opCos {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] (A : 𝔸) : 𝔸 :=
  (2 : ℂ)⁻¹ • (NormedSpace.exp (Complex.I • A) + NormedSpace.exp ((-Complex.I) • A))

/-- Power-series coefficient `n ↦ (i^n + (-i)^n) / (2 * n!)` of `cos`. -/
noncomputable def cosCoeff (n : ℕ) : ℂ :=
  (2 : ℂ)⁻¹ * ((Complex.I ^ n + (-Complex.I) ^ n) / (n.factorial : ℂ))

private theorem norm_cosCoeff_le (n : ℕ) : ‖cosCoeff n‖ ≤ (n.factorial : ℝ)⁻¹ := by
  dsimp [cosCoeff]
  rw [norm_mul, norm_inv, norm_div, Complex.norm_ofNat, Complex.norm_natCast]
  have hsum : ‖Complex.I ^ n + (-Complex.I) ^ n‖ ≤ 2 := calc
    ‖Complex.I ^ n + (-Complex.I) ^ n‖ ≤ ‖Complex.I ^ n‖ + ‖(-Complex.I) ^ n‖ := norm_add_le _ _
    _ = ‖Complex.I‖ ^ n + ‖-Complex.I‖ ^ n := by rw [norm_pow, norm_pow]
    _ = 2 := by simp [Complex.norm_I]; norm_num
  have hdiv : ‖Complex.I ^ n + (-Complex.I) ^ n‖ / (n.factorial : ℝ) ≤ 2 / (n.factorial : ℝ) :=
    div_le_div_of_nonneg_right hsum (by positivity)
  calc (2 : ℝ)⁻¹ * (‖Complex.I ^ n + (-Complex.I) ^ n‖ / (n.factorial : ℝ))
      ≤ (2 : ℝ)⁻¹ * (2 / (n.factorial : ℝ)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = (n.factorial : ℝ)⁻¹ := by ring

private theorem exp_I_mul_exp_neg_I
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (A : 𝔸) :
    NormedSpace.exp (Complex.I • A) * NormedSpace.exp ((-Complex.I) • A) = 1 := by
  have hball : ∀ X : 𝔸, X ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℂ 𝔸).radius :=
    fun X => (NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top X 0
  have hcomm : Commute (Complex.I • A) ((-Complex.I) • A) :=
    ((Commute.refl A).smul_left Complex.I).smul_right (-Complex.I)
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm (hball _) (hball _),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private theorem exp_neg_I_mul_exp_I
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (A : 𝔸) :
    NormedSpace.exp ((-Complex.I) • A) * NormedSpace.exp (Complex.I • A) = 1 := by
  have hball : ∀ X : 𝔸, X ∈ Metric.eball (0 : 𝔸) (NormedSpace.expSeries ℂ 𝔸).radius :=
    fun X => (NormedSpace.expSeries_radius_eq_top ℂ 𝔸).symm ▸ edist_lt_top X 0
  have hcomm : Commute ((-Complex.I) • A) (Complex.I • A) :=
    ((Commute.refl A).smul_left (-Complex.I)).smul_right Complex.I
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm (hball _) (hball _),
    ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

private theorem opCos_sq_add_opSin_sq
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (A : 𝔸) :
    opCos A * opCos A + opSin A * opSin A = 1 := by
  set E : 𝔸 := NormedSpace.exp (Complex.I • A)
  set F : 𝔸 := NormedSpace.exp ((-Complex.I) • A)
  have hEF : E * F = 1 := exp_I_mul_exp_neg_I A
  have hFE : F * E = 1 := exp_neg_I_mul_exp_I A
  have hcos : opCos A * opCos A = ((4 : ℂ)⁻¹) • (E * E + 1 + 1 + F * F) := by
    dsimp [opCos]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have h4 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
    rw [h4, mul_add, add_mul, add_mul, hEF, hFE]
    congr 1; abel
  have hsin : opSin A * opSin A = (-((4 : ℂ)⁻¹)) • (E * E - 1 - 1 + F * F) := by
    dsimp [opSin]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have h4 : (2 * Complex.I)⁻¹ * (2 * Complex.I)⁻¹ = -((4 : ℂ)⁻¹) := by
      have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [hne]
      rw [Complex.I_sq]; norm_num
    rw [h4, mul_sub, sub_mul, sub_mul, hEF, hFE]
    congr 1; abel
  rw [hcos, hsin, neg_smul, ← sub_eq_add_neg, ← smul_sub]
  have hdiff : (E * E + 1 + 1 + F * F) - (E * E - 1 - 1 + F * F) = (4 : ℂ) • (1 : 𝔸) := by
    have h4 : (4 : ℂ) • (1 : 𝔸) = 1 + 1 + 1 + 1 := by
      rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
    rw [h4]; abel
  rw [hdiff, smul_smul, inv_mul_cancel₀ (by norm_num : (4 : ℂ) ≠ 0), one_smul]

private theorem commute_opCos_opSin
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (A : 𝔸) :
    Commute (opCos A) (opSin A) := by
  set E : 𝔸 := NormedSpace.exp (Complex.I • A)
  set F : 𝔸 := NormedSpace.exp ((-Complex.I) • A)
  have hEF : E * F = 1 := exp_I_mul_exp_neg_I A
  have hFE : F * E = 1 := exp_neg_I_mul_exp_I A
  change ((2 : ℂ)⁻¹ • (E + F)) * ((2 * Complex.I)⁻¹ • (E - F)) =
    ((2 * Complex.I)⁻¹ • (E - F)) * ((2 : ℂ)⁻¹ • (E + F))
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_comm (2 : ℂ)⁻¹]
  congr 1
  simp only [mul_sub, sub_mul, add_mul, mul_add, hEF, hFE]
  abel

private theorem opSin_zero {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] :
    opSin (0 : 𝔸) = 0 := by
  simp [opSin, NormedSpace.exp_zero]

private theorem opCos_zero {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] :
    opCos (0 : 𝔸) = 1 := by
  have h2 : (1 : 𝔸) + 1 = (2 : ℂ) • (1 : 𝔸) := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  simp only [opCos, smul_zero, NormedSpace.exp_zero, h2, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

private theorem hasSum_opCos
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] (A : 𝔸) :
    HasSum (fun n : ℕ => cosCoeff n • A ^ n) (opCos A) := by
  have hE : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * Complex.I ^ n) • A ^ n)
      (NormedSpace.exp (Complex.I • A)) := by
    have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (Complex.I • A)
    simpa [NormedSpace.expSeries_apply_eq, smul_pow, smul_smul] using h
  have hF : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * (-Complex.I) ^ n) • A ^ n)
      (NormedSpace.exp ((-Complex.I) • A)) := by
    have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) ((-Complex.I) • A)
    convert h using 1
    ext n
    rw [NormedSpace.expSeries_apply_eq, smul_pow, smul_smul]
  have hadd := (hE.add hF).const_smul (2 : ℂ)⁻¹
  dsimp [opCos]
  convert hadd using 1
  ext n
  dsimp [cosCoeff]
  rw [← add_smul, smul_smul]
  congr 1
  ring

private theorem opCos_complex (z : ℂ) : opCos z = Complex.cos z := by
  dsimp [opCos]
  rw [Complex.cos, ← Complex.exp_eq_exp_ℂ]
  simp only [neg_mul, mul_comm Complex.I z]
  ring

/-- `Complex.cos z ≠ 0` on the open disk `‖z‖ < π / 2`. -/
private theorem complex_cos_ne_zero_of_norm_lt {z : ℂ} (hz : ‖z‖ < Real.pi / 2) :
    Complex.cos z ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h0
  have hnorm : ‖z‖ = |2 * (k : ℝ) + 1| * (Real.pi / 2) := by
    rw [hk]
    have hcast : ((2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2) =
        (((2 * (k : ℝ) + 1) * (Real.pi / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
  have hge1 : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    rcases le_or_gt (0 : ℤ) k with hk0 | hk0
    · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      rw [abs_of_pos (by linarith)]; linarith
    · have hk1 : k ≤ -1 := by omega
      have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      rw [abs_of_neg (by linarith)]; linarith
  have hpi : Real.pi / 2 ≤ ‖z‖ := by
    rw [hnorm]
    nlinarith [Real.pi_pos]
  linarith

/-- Gelfand power bound: if `spectralRadius ℂ A < ρ` (`0 < ρ`), then `∃ C > 0, ∀ n, ‖A ^ n‖ ≤ C * ρ ^ n`. -/
private theorem exists_pow_norm_le_of_spectralRadius_lt
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]
    {A : 𝔸} {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hr : spectralRadius ℂ A < ENNReal.ofReal ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖A ^ n‖ ≤ C * ρ ^ n := by
  have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (A := 𝔸) A
  have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ))) < ENNReal.ofReal ρ :=
    htend.eventually (Iio_mem_nhds hr)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  set N : ℕ := max N₀ 1
  have hgeN : ∀ n : ℕ, N ≤ n → ‖A ^ n‖ ≤ ρ ^ n := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlt_enn := hN₀ n (le_trans (le_max_left _ _) hn)
    have hlt_real : ‖A ^ n‖ ^ (1 / (n : ℝ)) < ρ :=
      (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mp hlt_enn
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt_real.le hn_pos.le
    rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow
    exact hpow
  set C : ℝ := 1 + ∑ k ∈ Finset.range N, ‖A ^ k‖ / ρ ^ k
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖A ^ k‖ / ρ ^ k :=
      Finset.sum_nonneg fun k _ => div_nonneg (norm_nonneg _) (pow_nonneg hρ_pos.le k)
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun n => ?_⟩
  by_cases hn : N ≤ n
  · have hC1 : 1 ≤ C := by
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ‖A ^ k‖ / ρ ^ k :=
        Finset.sum_nonneg fun k _ => div_nonneg (norm_nonneg _) (pow_nonneg hρ_pos.le k)
      dsimp [C]; linarith
    calc ‖A ^ n‖ ≤ 1 * ρ ^ n := by rw [one_mul]; exact hgeN n hn
      _ ≤ C * ρ ^ n := mul_le_mul_of_nonneg_right hC1 (pow_nonneg hρ_pos.le n)
  · push Not at hn
    have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
    have hterm : ‖A ^ n‖ / ρ ^ n ≤ C := by
      have hle := Finset.single_le_sum
        (f := fun k => ‖A ^ k‖ / ρ ^ k)
        (fun k _ => div_nonneg (norm_nonneg _) (pow_nonneg hρ_pos.le k)) hmem
      dsimp [C]; linarith
    exact (div_le_iff₀ (pow_pos hρ_pos n)).mp hterm

/-- **Block 1:** Whenever `spectralRadius ℂ A < π / 2` in a complex Banach algebra with `‖1‖ = 1`,
`opCos A` is a two-sided unit (inverted by the Cauchy–Taylor secant power series). -/
private theorem isUnit_opCos_of_spectralRadius_lt
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]
    {A : 𝔸} (hr : spectralRadius ℂ A < ENNReal.ofReal (Real.pi / 2)) :
    IsUnit (opCos A) := by
  have hr_ne_top : spectralRadius ℂ A ≠ ⊤ := ne_top_of_lt hr
  set rA : ℝ := (spectralRadius ℂ A).toReal
  have hrA_lt : rA < Real.pi / 2 := by
    have h1 : ENNReal.ofReal rA < ENNReal.ofReal (Real.pi / 2) := by
      rwa [ENNReal.ofReal_toReal hr_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
  have hrA_nn : 0 ≤ rA := ENNReal.toReal_nonneg
  set ρ : ℝ := (rA + Real.pi / 2) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [Real.pi_pos]
  have hρ_gt : rA < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < Real.pi / 2 := by dsimp [ρ]; linarith
  have hr_lt_ρ : spectralRadius ℂ A < ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_toReal hr_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hρ_gt
  set R : ℝ := (ρ + Real.pi / 2) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hρ_lt_R : ρ < R := by dsimp [R]; linarith
  have hR_lt_pi : R < Real.pi / 2 := by dsimp [R]; linarith
  set r₀ : ℝ := (ρ + R) / 2
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hρ_lt_r₀ : ρ < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt_R : r₀ < R := by dsimp [r₀]; linarith
  -- Holomorphicity of `(Complex.cos z)⁻¹` on `closedBall 0 R` gives a Taylor power series on `ball 0 R`.
  set R_nn : ℝ≥0 := ⟨R, hR_pos.le⟩
  have hR_nn_pos : (0 : ℝ≥0) < R_nn := by exact_mod_cast hR_pos
  have hdiff_cl : DifferentiableOn ℂ (fun z : ℂ => (Complex.cos z)⁻¹) (Metric.closedBall 0 R_nn) := by
    refine Complex.differentiable_cos.differentiableOn.inv fun z hz => ?_
    have hz_lt : ‖z‖ < Real.pi / 2 := by
      have h1 : ‖z‖ ≤ (R_nn : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact lt_of_le_of_lt h1 hR_lt_pi
    exact complex_cos_ne_zero_of_norm_lt hz_lt
  have hdc : DiffContOnCl ℂ (fun z : ℂ => (Complex.cos z)⁻¹) (Metric.ball 0 R_nn) :=
    ⟨hdiff_cl.mono Metric.ball_subset_closedBall,
      hdiff_cl.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have hp := hdc.hasFPowerSeriesOnBall hR_nn_pos
  set p := cauchyPowerSeries (fun z : ℂ => (Complex.cos z)⁻¹) 0 R_nn
  let secCoeff : ℕ → ℂ := fun n => p n fun _ => 1
  have hsec_hasSum : ∀ z : ℂ, ‖z‖ < R →
      HasSum (fun n : ℕ => secCoeff n * z ^ n) (Complex.cos z)⁻¹ := by
    intro z hz
    have hmem : z ∈ Metric.eball (0 : ℂ) (R_nn : ENNReal) := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      have hR_eq : (R_nn : ENNReal) = ENNReal.ofReal R := (ENNReal.ofReal_eq_coe_nnreal hR_pos.le).symm
      rw [hR_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hz
    have h1 := hp.hasSum hmem
    rw [zero_add] at h1
    convert h1 using 1
    ext n
    dsimp [secCoeff]
    have hsmul : (fun _ : Fin n => z) = fun _ : Fin n => z • (1 : ℂ) := by
      ext _; simp
    rw [hsmul, (p n).map_smul_univ (fun _ : Fin n => z) (fun _ : Fin n => (1 : ℂ))]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  -- Extract geometric coefficient bound `‖secCoeff n‖ * r₀ ^ n ≤ B` from summability at `r₀ < R`.
  have hsec_r₀ : Summable (fun n : ℕ => secCoeff n * (r₀ : ℂ) ^ n) :=
    (hsec_hasSum (r₀ : ℂ) (by simpa [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le] using hr₀_lt_R)).summable
  have htend0 : Tendsto (fun n : ℕ => ‖secCoeff n * (r₀ : ℂ) ^ n‖) atTop (nhds 0) := by
    simpa using hsec_r₀.tendsto_atTop_zero.norm
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend0) 1 zero_lt_one
  set B : ℝ := 1 + ∑ k ∈ Finset.range N₀, ‖secCoeff k‖ * r₀ ^ k
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ ∑ k ∈ Finset.range N₀, ‖secCoeff k‖ * r₀ ^ k :=
      Finset.sum_nonneg fun k _ => by positivity
    dsimp [B]; linarith
  have hsec_bd : ∀ n : ℕ, ‖secCoeff n‖ * r₀ ^ n ≤ B := by
    intro n
    by_cases hn : N₀ ≤ n
    · have h1 := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le] at h1
      have : 0 ≤ ∑ k ∈ Finset.range N₀, ‖secCoeff k‖ * r₀ ^ k :=
        Finset.sum_nonneg fun k _ => by positivity
      dsimp [B]; linarith
    · push Not at hn
      have hle := Finset.single_le_sum
        (f := fun k => ‖secCoeff k‖ * r₀ ^ k)
        (fun k _ => by positivity) (Finset.mem_range.mpr hn)
      dsimp [B]; linarith
  -- Identify the Cauchy product `d n := ∑_{j+k=n} secCoeff j * cosCoeff k = δ_{n,0}`.
  let d : ℕ → ℂ := fun n => ∑ ij ∈ Finset.antidiagonal n, secCoeff ij.1 * cosCoeff ij.2
  have hd_bd : ∀ n : ℕ, ‖d n‖ * (r₀ / 2) ^ n ≤ 2 * B * Real.exp (r₀ / 2) := by
    intro n
    have htri : ‖d n‖ ≤ ∑ ij ∈ Finset.antidiagonal n, ‖secCoeff ij.1‖ * ‖cosCoeff ij.2‖ := by
      dsimp [d]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
      rw [norm_mul]
    have hterm_le : ∀ ij ∈ Finset.antidiagonal n,
        (‖secCoeff ij.1‖ * ‖cosCoeff ij.2‖) * (r₀ / 2) ^ n ≤
        (B * (1 / 2 : ℝ) ^ ij.1) * ((r₀ / 2) ^ ij.2 / (ij.2.factorial : ℝ)) := by
      intro ij hij
      have hsum_ij : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
      rw [← hsum_ij, pow_add]
      have h1 : ‖secCoeff ij.1‖ * (r₀ / 2) ^ ij.1 ≤ B * (1 / 2 : ℝ) ^ ij.1 := by
        have hsec1 : ‖secCoeff ij.1‖ ≤ B / r₀ ^ ij.1 :=
          (le_div_iff₀ (pow_pos hr₀_pos ij.1)).mpr (hsec_bd ij.1)
        calc ‖secCoeff ij.1‖ * (r₀ / 2) ^ ij.1
            ≤ (B / r₀ ^ ij.1) * (r₀ / 2) ^ ij.1 :=
              mul_le_mul_of_nonneg_right hsec1 (pow_nonneg (div_nonneg hr₀_pos.le two_pos.le) ij.1)
          _ = B * (1 / 2 : ℝ) ^ ij.1 := by
              have hdiv : (r₀ / 2) / r₀ = 1 / 2 := by rw [div_right_comm, div_self hr₀_pos.ne']
              rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow, hdiv]
      have h2 : ‖cosCoeff ij.2‖ * (r₀ / 2) ^ ij.2 ≤ (r₀ / 2) ^ ij.2 / (ij.2.factorial : ℝ) := by
        conv_rhs => rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (norm_cosCoeff_le ij.2)
          (pow_nonneg (div_nonneg hr₀_pos.le two_pos.le) ij.2)
      calc (‖secCoeff ij.1‖ * ‖cosCoeff ij.2‖) * ((r₀ / 2) ^ ij.1 * (r₀ / 2) ^ ij.2)
          = (‖secCoeff ij.1‖ * (r₀ / 2) ^ ij.1) * (‖cosCoeff ij.2‖ * (r₀ / 2) ^ ij.2) := by ring
        _ ≤ (B * (1 / 2 : ℝ) ^ ij.1) * ((r₀ / 2) ^ ij.2 / (ij.2.factorial : ℝ)) :=
            mul_le_mul h1 h2
              (mul_nonneg (norm_nonneg _) (pow_nonneg (div_nonneg hr₀_pos.le two_pos.le) ij.2))
              (mul_nonneg hB_nn (by positivity))
    have hs1 : Summable (fun j : ℕ => B * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B
    have hs2 : Summable (fun k : ℕ => (r₀ / 2) ^ k / (k.factorial : ℝ)) := by
      have h0 : HasSum (fun k : ℕ => (r₀ / 2) ^ k / (k.factorial : ℝ)) (Real.exp (r₀ / 2)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (r₀ / 2)
      exact h0.summable
    have hfin_le : ∑ ij ∈ Finset.antidiagonal n,
        (B * (1 / 2 : ℝ) ^ ij.1) * ((r₀ / 2) ^ ij.2 / (ij.2.factorial : ℝ)) ≤
        (∑' j : ℕ, B * (1 / 2 : ℝ) ^ j) * (∑' k : ℕ, (r₀ / 2) ^ k / (k.factorial : ℝ)) := by
      have hrect : Finset.antidiagonal n ⊆ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
        intro ij hij
        rw [Finset.mem_antidiagonal] at hij
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
      calc ∑ ij ∈ Finset.antidiagonal n,
            (B * (1 / 2 : ℝ) ^ ij.1) * ((r₀ / 2) ^ ij.2 / (ij.2.factorial : ℝ))
          ≤ ∑ ij ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
            (B * (1 / 2 : ℝ) ^ ij.1) * ((r₀ / 2) ^ ij.2 / (ij.2.factorial : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hrect fun _ _ _ => by positivity
        _ = (∑ j ∈ Finset.range (n + 1), B * (1 / 2 : ℝ) ^ j) *
            (∑ k ∈ Finset.range (n + 1), (r₀ / 2) ^ k / (k.factorial : ℝ)) := by
            rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
        _ ≤ (∑' j : ℕ, B * (1 / 2 : ℝ) ^ j) *
            (∑' k : ℕ, (r₀ / 2) ^ k / (k.factorial : ℝ)) := by
            exact mul_le_mul
              (hs1.sum_le_tsum _ fun _ _ => by positivity)
              (hs2.sum_le_tsum _ fun _ _ => by positivity)
              (Finset.sum_nonneg fun _ _ => by positivity)
              (tsum_nonneg fun _ => by positivity)
    have hval1 : ∑' j : ℕ, B * (1 / 2 : ℝ) ^ j = 2 * B := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hval2 : ∑' k : ℕ, (r₀ / 2) ^ k / (k.factorial : ℝ) = Real.exp (r₀ / 2) := by
      have h0 : HasSum (fun k : ℕ => (r₀ / 2) ^ k / (k.factorial : ℝ)) (Real.exp (r₀ / 2)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (r₀ / 2)
      exact h0.tsum_eq
    calc ‖d n‖ * (r₀ / 2) ^ n
        ≤ (∑ ij ∈ Finset.antidiagonal n, ‖secCoeff ij.1‖ * ‖cosCoeff ij.2‖) * (r₀ / 2) ^ n :=
          mul_le_mul_of_nonneg_right htri (pow_nonneg (by positivity) n)
      _ = ∑ ij ∈ Finset.antidiagonal n, (‖secCoeff ij.1‖ * ‖cosCoeff ij.2‖) * (r₀ / 2) ^ n :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ ij ∈ Finset.antidiagonal n,
            (B * (1 / 2 : ℝ) ^ ij.1) * ((r₀ / 2) ^ ij.2 / (ij.2.factorial : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ ≤ 2 * B * Real.exp (r₀ / 2) := by rw [← hval1, ← hval2]; exact hfin_le
  -- Show `d 0 = 1` and `∀ n ≥ 1, d n = 0` by comparing Cauchy product with `1` on `(0, r₀ / 4)`.
  let d' : ℕ → ℂ := fun n => if n = 0 then d 0 - 1 else d n
  have hd'_bd : ∀ n : ℕ, ‖d' n‖ * (r₀ / 2) ^ n ≤ 2 * B * Real.exp (r₀ / 2) + 1 := by
    intro n
    by_cases h0 : n = 0
    · subst h0
      simp only [d', ite_true, pow_zero, mul_one]
      have h1 := hd_bd 0
      simp only [pow_zero, mul_one] at h1
      calc ‖d 0 - 1‖ ≤ ‖d 0‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 * B * Real.exp (r₀ / 2) + 1 := by simp only [norm_one]; linarith
    · simp only [d', h0, ite_false]
      linarith [hd_bd n]
  have hd'_zero : ∀ t : ℝ, 0 < t → t < r₀ / 4 → ∑' n : ℕ, d' n * (t : ℂ) ^ n = 0 := by
    intro t ht0 ht_lt
    have ht_lt_r₀ : t < r₀ := by linarith
    have ht_lt_R : t < R := by linarith
    have hs_sec : Summable (fun n : ℕ => ‖secCoeff n * (t : ℂ) ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        ((summable_geometric_of_lt_one (div_nonneg ht0.le hr₀_pos.le)
          ((div_lt_one hr₀_pos).mpr ht_lt_r₀)).mul_left B)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have hsec1 : ‖secCoeff n‖ ≤ B / r₀ ^ n :=
        (le_div_iff₀ (pow_pos hr₀_pos n)).mpr (hsec_bd n)
      calc ‖secCoeff n‖ * t ^ n ≤ (B / r₀ ^ n) * t ^ n :=
            mul_le_mul_of_nonneg_right hsec1 (pow_nonneg ht0.le n)
        _ = B * (t / r₀) ^ n := by
            conv_rhs => rw [div_pow]
            rw [div_mul_eq_mul_div, mul_div_assoc]
    have hs_cos : Summable (fun n : ℕ => ‖cosCoeff n * (t : ℂ) ^ n‖) := by
      have h0 : HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp t
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h0.summable
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (norm_cosCoeff_le n) (pow_nonneg ht0.le n)
    have htsum_sec : ∑' n : ℕ, secCoeff n * (t : ℂ) ^ n = (Complex.cos (t : ℂ))⁻¹ :=
      (hsec_hasSum (t : ℂ) (by simpa [Complex.norm_real, Real.norm_of_nonneg ht0.le] using ht_lt_R)).tsum_eq
    have htsum_cos : ∑' n : ℕ, cosCoeff n * (t : ℂ) ^ n = Complex.cos (t : ℂ) := by
      have h := hasSum_opCos (t : ℂ)
      rw [opCos_complex] at h
      simpa [smul_eq_mul] using h.tsum_eq
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_sec hs_cos
    have hcos_ne : Complex.cos (t : ℂ) ≠ 0 :=
      complex_cos_ne_zero_of_norm_lt (by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]; linarith)
    have hprod1 : ∑' n : ℕ, d n * (t : ℂ) ^ n = 1 := by
      have hlhs : (∑' n : ℕ, secCoeff n * (t : ℂ) ^ n) * (∑' n : ℕ, cosCoeff n * (t : ℂ) ^ n) = 1 := by
        rw [htsum_sec, htsum_cos, inv_mul_cancel₀ hcos_ne]
      rw [← hlhs, hcauchy]
      congr 1; ext n
      dsimp [d]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hsum_ij : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
      rw [← hsum_ij, pow_add]; ring
    have hs_d : Summable (fun n : ℕ => d n * (t : ℂ) ^ n) := by
      refine Summable.of_norm_bounded (g := fun n => (2 * B * Real.exp (r₀ / 2)) * (1 / 2 : ℝ) ^ n)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun n => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have ht_half : t / (r₀ / 2) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      have hdn : ‖d n‖ ≤ (2 * B * Real.exp (r₀ / 2)) / (r₀ / 2) ^ n :=
        (le_div_iff₀ (pow_pos (by positivity) n)).mpr (hd_bd n)
      calc ‖d n‖ * t ^ n ≤ ((2 * B * Real.exp (r₀ / 2)) / (r₀ / 2) ^ n) * t ^ n :=
            mul_le_mul_of_nonneg_right hdn (pow_nonneg ht0.le n)
        _ = (2 * B * Real.exp (r₀ / 2)) * (t / (r₀ / 2)) ^ n := by
            conv_rhs => rw [div_pow]
            rw [div_mul_eq_mul_div, mul_div_assoc]
        _ ≤ (2 * B * Real.exp (r₀ / 2)) * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (div_nonneg ht0.le (by positivity)) ht_half n) (by positivity)
    have hs_d' : Summable (fun n : ℕ => d' n * (t : ℂ) ^ n) := by
      refine hs_d.congr_atTop ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      simp [d', Nat.ne_of_gt hn]
    have hsplit_d := hs_d.tsum_eq_zero_add
    have hsplit_d' := hs_d'.tsum_eq_zero_add
    have htail_eq : (∑' n : ℕ, d' (n + 1) * (t : ℂ) ^ (n + 1)) =
        (∑' n : ℕ, d (n + 1) * (t : ℂ) ^ (n + 1)) :=
      tsum_congr fun n => by simp [d']
    rw [hsplit_d', htail_eq]
    simp only [d', ite_true, pow_zero, mul_one]
    rw [hsplit_d] at hprod1
    simp only [pow_zero, mul_one] at hprod1
    linear_combination hprod1
  have hd'_all : ∀ n : ℕ, d' n = 0 :=
    powerSeries_coeff_eq_zero_of_eq_zero_on_Ioo
      (R := r₀ / 2) (M := 2 * B * Real.exp (r₀ / 2) + 1) (δ := r₀ / 4)
      (by positivity) (by positivity) (by positivity) (by linarith) hd'_bd hd'_zero
  have hd0 : d 0 = 1 := sub_eq_zero.mp (by simpa [d'] using hd'_all 0)
  have hd_succ : ∀ n : ℕ, n ≠ 0 → d n = 0 := fun n hn => by
    simpa [d', hn, ite_false] using hd'_all n
  -- Evaluate `Q := ∑' n, secCoeff n • A ^ n` via Gelfand's bound `‖A ^ n‖ ≤ C * ρ ^ n`.
  obtain ⟨C, hC_pos, hApow⟩ := exists_pow_norm_le_of_spectralRadius_lt hρ_pos hr_lt_ρ
  have hs_Q : Summable (fun n : ℕ => ‖secCoeff n • A ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (div_nonneg hρ_pos.le hr₀_pos.le)
        ((div_lt_one hr₀_pos).mpr hρ_lt_r₀)).mul_left (B * C))
    rw [norm_smul]
    have hsec1 : ‖secCoeff n‖ ≤ B / r₀ ^ n :=
      (le_div_iff₀ (pow_pos hr₀_pos n)).mpr (hsec_bd n)
    calc ‖secCoeff n‖ * ‖A ^ n‖
        ≤ (B / r₀ ^ n) * (C * ρ ^ n) :=
          mul_le_mul hsec1 (hApow n) (norm_nonneg _) (by positivity)
      _ = B * C * (ρ / r₀) ^ n := by
          conv_rhs => rw [div_pow]
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ac_rfl
  have hs_cosA : Summable (fun n : ℕ => ‖cosCoeff n • A ^ n‖) := by
    have h0 : HasSum (fun n : ℕ => ‖A‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖A‖) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ‖A‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h0.summable
    rw [norm_smul, div_eq_inv_mul]
    have hpow : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
      cases n with
      | zero => simp
      | succ m => exact norm_pow_le' A (Nat.succ_pos m)
    exact mul_le_mul (norm_cosCoeff_le n) hpow (norm_nonneg _) (by positivity)
  set Q : 𝔸 := ∑' n : ℕ, secCoeff n • A ^ n
  have hcosA_eq : opCos A = ∑' n : ℕ, cosCoeff n • A ^ n := (hasSum_opCos A).tsum_eq.symm
  have hQ_cos : Q * opCos A = 1 := by
    rw [hcosA_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_Q hs_cosA]
    have hterm : ∀ n : ℕ,
        (∑ ij ∈ Finset.antidiagonal n, (secCoeff ij.1 • A ^ ij.1) * (cosCoeff ij.2 • A ^ ij.2)) =
        d n • A ^ n := by
      intro n
      dsimp [d]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hsum_ij : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, hsum_ij]
    simp_rw [hterm]
    rw [tsum_eq_single 0 fun n hn => by rw [hd_succ n hn, zero_smul]]
    simp [hd0]
  have hcos_Q : opCos A * Q = 1 := by
    rw [hcosA_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_cosA hs_Q]
    have hterm : ∀ n : ℕ,
        (∑ ij ∈ Finset.antidiagonal n, (cosCoeff ij.1 • A ^ ij.1) * (secCoeff ij.2 • A ^ ij.2)) =
        d n • A ^ n := by
      intro n
      dsimp [d]
      rw [Finset.sum_smul]
      have hswap :
          (∑ ij ∈ Finset.antidiagonal n, (cosCoeff ij.1 • A ^ ij.1) * (secCoeff ij.2 • A ^ ij.2)) =
          ∑ ij ∈ Finset.antidiagonal n, (secCoeff ij.1 * cosCoeff ij.2) • A ^ n := by
        refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
        · intro ij hij
          simp only [Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hij ⊢
          omega
        · intro a _ b _ hab
          exact Prod.swap_injective hab
        · intro ij hij
          refine ⟨ij.swap, ?_, Prod.swap_swap ij⟩
          simp only [Finset.mem_coe, Finset.mem_antidiagonal, Prod.fst_swap, Prod.snd_swap] at hij ⊢
          omega
        · intro ij hij
          have hsum_ij : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, hsum_ij, mul_comm]
          rfl
      exact hswap
    simp_rw [hterm]
    rw [tsum_eq_single 0 fun n hn => by rw [hd_succ n hn, zero_smul]]
    simp [hd0]
  exact ⟨⟨opCos A, Q, hcos_Q, hQ_cos⟩, rfl⟩

end OpTrigAndBlock1

/-! ## 3. Block 2: `spectralRadius ℂ (opSin A) < 1` for Hermitian `A` with `r(A) < π / 2` -/

section Block2

/-- If `E * F = 1`, `F * E = 1`, `‖E‖ ≤ 1`, `‖F‖ ≤ 1`, and `‖u‖ ≠ 1`, then `E - u • 1` is a unit. -/
private theorem isUnit_sub_smul_of_norm_ne_one
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    {E F : 𝔸} (hEF : E * F = 1) (hFE : F * E = 1)
    (hEn : ‖E‖ ≤ 1) (hFn : ‖F‖ ≤ 1) {u : ℂ} (hu : ‖u‖ ≠ 1) :
    IsUnit (E - u • (1 : 𝔸)) := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hnorm : ‖u • F‖ < 1 := by
      rw [norm_smul]
      calc ‖u‖ * ‖F‖ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left hFn (norm_nonneg u)
        _ = ‖u‖ := mul_one _
        _ < 1 := hlt
    have hU : IsUnit (1 - u • F) := ⟨Units.oneSub (u • F) hnorm, rfl⟩
    have hE : IsUnit E := ⟨⟨E, F, hEF, hFE⟩, rfl⟩
    have hfac : E - u • (1 : 𝔸) = E * (1 - u • F) := by
      rw [mul_sub, mul_one, mul_smul_comm, hEF]
    rw [hfac]
    exact hE.mul hU
  · have hu_ne : u ≠ 0 := by
      intro h0; subst h0; simp at hgt; norm_num at hgt
    have hnorm : ‖u⁻¹ • E‖ < 1 := by
      rw [norm_smul, norm_inv]
      have hinv_lt : ‖u‖⁻¹ < 1 := (inv_lt_one_iff₀).mpr (Or.inr hgt)
      calc ‖u‖⁻¹ * ‖E‖ ≤ ‖u‖⁻¹ * 1 := mul_le_mul_of_nonneg_left hEn (by positivity)
        _ = ‖u‖⁻¹ := mul_one _
        _ < 1 := hinv_lt
    have hU : IsUnit (1 - u⁻¹ • E) := ⟨Units.oneSub (u⁻¹ • E) hnorm, rfl⟩
    have hfac : E - u • (1 : 𝔸) = ((-u) • (1 : 𝔸)) * (1 - u⁻¹ • E) := by
      rw [smul_mul_assoc, one_mul, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hu_ne,
        neg_one_smul, sub_neg_eq_add, neg_smul, add_comm, sub_eq_add_neg]
    have hsc : IsUnit ((-u) • (1 : 𝔸)) := by
      refine ⟨⟨(-u) • (1 : 𝔸), (-u)⁻¹ • (1 : 𝔸), ?_, ?_⟩, rfl⟩
      · rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
          mul_inv_cancel₀ (neg_ne_zero.mpr hu_ne), one_smul]
      · rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
          inv_mul_cancel₀ (neg_ne_zero.mpr hu_ne), one_smul]
    rw [hfac]
    exact hsc.mul hU

/-- **Block 2:** If `E = exp(i A)` and `F = exp(-i A)` satisfy `‖E‖ ≤ 1`, `‖F‖ ≤ 1`, and
`spectralRadius ℂ A < π / 2`, then `spectralRadius ℂ (opSin A) < 1`. -/
private theorem spectralRadius_opSin_lt_one
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]
    [Nontrivial 𝔸]
    {A : 𝔸} (hEn : ‖NormedSpace.exp (Complex.I • A)‖ ≤ 1)
    (hFn : ‖NormedSpace.exp ((-Complex.I) • A)‖ ≤ 1)
    (hr : spectralRadius ℂ A < ENNReal.ofReal (Real.pi / 2)) :
    spectralRadius ℂ (opSin A) < (1 : ℝ≥0) := by
  have hcos_unit : IsUnit (opCos A) := isUnit_opCos_of_spectralRadius_lt hr
  set E : 𝔸 := NormedSpace.exp (Complex.I • A)
  set F : 𝔸 := NormedSpace.exp ((-Complex.I) • A)
  have hEF : E * F = 1 := exp_I_mul_exp_neg_I A
  have hFE : F * E = 1 := exp_neg_I_mul_exp_I A
  have hE_unit : IsUnit E := ⟨⟨E, F, hEF, hFE⟩, rfl⟩
  have hF_unit : IsUnit F := ⟨⟨F, E, hFE, hEF⟩, rfl⟩
  have h2I_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have hsmul_unit : ∀ (c : ℂ), c ≠ 0 → IsUnit (c • (1 : 𝔸)) := fun c hc =>
    ⟨⟨c • (1 : 𝔸), c⁻¹ • (1 : 𝔸),
      by rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul],
      by rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩,
      rfl⟩
  have hcancel : ∀ μ : ℂ,
      IsUnit (((2 * Complex.I) • (1 : 𝔸)) * (E * (opSin A - μ • (1 : 𝔸)))) →
      IsUnit (opSin A - μ • (1 : 𝔸)) := by
    intro μ hprod_u
    have hinv_eq : opSin A - μ • (1 : 𝔸) =
        ((2 * Complex.I)⁻¹ • (1 : 𝔸)) *
          (F * (((2 * Complex.I) • (1 : 𝔸)) * (E * (opSin A - μ • (1 : 𝔸))))) := by
      rw [smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ h2I_ne, one_smul, ← mul_assoc, hFE, one_mul]
    rw [hinv_eq]
    exact (hsmul_unit (2 * Complex.I)⁻¹ (inv_ne_zero h2I_ne)).mul (hF_unit.mul hprod_u)
  -- Quadratic factorization `(E - u₁ • 1) * (E - u₂ • 1) = (2 i) • (E * (opSin A - μ • 1))`.
  have hquad : ∀ (μ u₁ u₂ : ℂ), u₁ + u₂ = 2 * Complex.I * μ → u₁ * u₂ = -1 →
      (E - u₁ • (1 : 𝔸)) * (E - u₂ • (1 : 𝔸)) =
      ((2 * Complex.I) • (1 : 𝔸)) * (E * (opSin A - μ • (1 : 𝔸))) := by
    intro μ u₁ u₂ hsum hprod
    have hlhs : (E - u₁ • (1 : 𝔸)) * (E - u₂ • (1 : 𝔸)) =
        E * E - (2 * Complex.I * μ) • E - 1 := by
      have hmul : (E - u₁ • (1 : 𝔸)) * (E - u₂ • (1 : 𝔸)) =
          E * E - u₂ • E - u₁ • E + (u₁ * u₂) • (1 : 𝔸) := by
        rw [sub_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
          mul_smul_comm, smul_smul, mul_one, one_mul, mul_one]
        abel
      rw [hmul, hprod, neg_one_smul, ← sub_eq_add_neg, ← hsum, add_smul]
      abel
    have hrhs : ((2 * Complex.I) • (1 : 𝔸)) * (E * (opSin A - μ • (1 : 𝔸))) =
        E * E - (2 * Complex.I * μ) • E - 1 := by
      dsimp [opSin]
      rw [smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, mul_smul_comm, mul_one,
        smul_sub, smul_smul, mul_inv_cancel₀ h2I_ne, one_smul, mul_sub, hEF, smul_smul]
      abel
    rw [hlhs, hrhs]
  -- `E - i • 1` and `E + i • 1` are units via `(E - i • 1) * (E + i • 1) = 2 • (E * opCos A)`.
  have hEI_units : IsUnit (E - Complex.I • (1 : 𝔸)) ∧ IsUnit (E + Complex.I • (1 : 𝔸)) := by
    have hprod : (E - Complex.I • (1 : 𝔸)) * (E + Complex.I • (1 : 𝔸)) =
        ((2 : ℂ) • (1 : 𝔸)) * (E * opCos A) := by
      have hlhs : (E - Complex.I • (1 : 𝔸)) * (E + Complex.I • (1 : 𝔸)) = E * E + 1 := by
        rw [sub_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
          mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, mul_one, one_mul, mul_one]
        abel
      have hrhs : ((2 : ℂ) • (1 : 𝔸)) * (E * opCos A) = E * E + 1 := by
        dsimp [opCos]
        rw [smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, mul_inv_cancel₀ h2_ne,
          one_smul, mul_add, hEF]
      rw [hlhs, hrhs]
    have hcomm : Commute (E - Complex.I • (1 : 𝔸)) (E + Complex.I • (1 : 𝔸)) := by
      dsimp [Commute, SemiconjBy]
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        smul_add, smul_sub, smul_smul, mul_one, one_mul]
      abel
    have hunit_prod : IsUnit ((E - Complex.I • (1 : 𝔸)) * (E + Complex.I • (1 : 𝔸))) := by
      rw [hprod]
      exact (hsmul_unit 2 h2_ne).mul (hE_unit.mul hcos_unit)
    exact isUnit_of_mul_commute hcomm hunit_prod
  -- Now prove every `μ ∈ spectrum ℂ (opSin A)` satisfies `‖μ‖₊ < 1`.
  refine spectrum.spectralRadius_lt_of_forall_lt (opSin A) fun μ hμ => ?_
  by_contra hge
  push Not at hge
  have hμ_ge : (1 : ℝ) ≤ ‖μ‖ := by exact_mod_cast hge
  suffices hunit : IsUnit (opSin A - μ • (1 : 𝔸)) by
    have hneg : IsUnit (algebraMap ℂ 𝔸 μ - opSin A) := by
      have h1 : algebraMap ℂ 𝔸 μ - opSin A = -(opSin A - μ • (1 : 𝔸)) := by
        rw [Algebra.algebraMap_eq_smul_one, neg_sub]
      rw [h1]
      exact hunit.neg
    exact hμ hneg
  obtain ⟨s, hs⟩ := exists_complex_sq_eq (1 - μ ^ 2)
  set u₁ : ℂ := Complex.I * μ + s
  set u₂ : ℂ := Complex.I * μ - s
  have hu_sum : u₁ + u₂ = 2 * Complex.I * μ := by dsimp [u₁, u₂]; ring
  have hu_prod : u₁ * u₂ = -1 := by
    dsimp [u₁, u₂]
    calc (Complex.I * μ + s) * (Complex.I * μ - s)
        = (Complex.I ^ 2) * μ ^ 2 - s ^ 2 := by ring
      _ = (-1) * μ ^ 2 - (1 - μ ^ 2) := by rw [Complex.I_sq, hs]
      _ = -1 := by ring
  have hfrom_prod : IsUnit ((E - u₁ • (1 : 𝔸)) * (E - u₂ • (1 : 𝔸))) →
      IsUnit (opSin A - μ • (1 : 𝔸)) := by
    intro hprod_u
    rw [hquad μ u₁ u₂ hu_sum hu_prod] at hprod_u
    exact hcancel μ hprod_u
  by_cases hu1 : ‖u₁‖ = 1
  · -- When `‖u₁‖ = 1`, `u₂ = -conj u₁` forces `μ = ±1`.
    have hu2_eq : u₂ = -starRingEnd ℂ u₁ := by
      have hmul_conj : u₁ * starRingEnd ℂ u₁ = 1 := by
        rw [mul_comm, RCLike.conj_mul, hu1]; simp
      have hu1_ne : u₁ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hu1; norm_num at hu1
      apply mul_left_cancel₀ hu1_ne
      rw [hu_prod, mul_neg, hmul_conj]
    have hμ_im : μ = (u₁.im : ℂ) := by
      have h1 : (2 * Complex.I) * μ = (2 * Complex.I) * (u₁.im : ℂ) := by
        calc (2 * Complex.I) * μ = u₁ + u₂ := hu_sum.symm
          _ = u₁ - starRingEnd ℂ u₁ := by rw [hu2_eq, sub_eq_add_neg]
          _ = (2 * Complex.I) * (u₁.im : ℂ) := by
              apply Complex.ext
              · simp
              · simp; ring
      exact mul_left_cancel₀ h2I_ne h1
    have him_abs : |u₁.im| = 1 := by
      have h1 : |u₁.im| ≤ 1 := by
        have hle := Complex.abs_im_le_norm u₁
        linarith
      have h2 : 1 ≤ |u₁.im| := by
        rw [hμ_im, Complex.norm_real, Real.norm_eq_abs] at hμ_ge
        exact hμ_ge
      linarith
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp him_abs with him1 | him_neg1
    · have hμ1 : μ = 1 := by rw [hμ_im, him1]; simp
      rw [hμ1]
      have hfac := hquad 1 Complex.I Complex.I (by ring) Complex.I_mul_I
      have hprod_u : IsUnit (((2 * Complex.I) • (1 : 𝔸)) * (E * (opSin A - (1 : ℂ) • (1 : 𝔸)))) := by
        rw [← hfac]
        exact hEI_units.1.mul hEI_units.1
      exact hcancel 1 hprod_u
    · have hμn1 : μ = -1 := by rw [hμ_im, him_neg1]; simp
      rw [hμn1]
      have hfac := hquad (-1) (-Complex.I) (-Complex.I) (by ring) (by simp [Complex.I_mul_I])
      have hsub_add : E - (-Complex.I) • (1 : 𝔸) = E + Complex.I • (1 : 𝔸) := by
        rw [neg_smul, sub_neg_eq_add]
      have hprod_u : IsUnit (((2 * Complex.I) • (1 : 𝔸)) * (E * (opSin A - (-1 : ℂ) • (1 : 𝔸)))) := by
        rw [← hfac, hsub_add]
        exact hEI_units.2.mul hEI_units.2
      exact hcancel (-1) hprod_u
  · have hu2 : ‖u₂‖ ≠ 1 := by
      intro h2
      have hprod_norm : ‖u₁‖ * ‖u₂‖ = 1 := by
        rw [← norm_mul, hu_prod, norm_neg, norm_one]
      rw [h2, mul_one] at hprod_norm
      exact hu1 hprod_norm
    exact hfrom_prod
      ((isUnit_sub_smul_of_norm_ne_one hEF hFE hEn hFn hu1).mul
        (isUnit_sub_smul_of_norm_ne_one hEF hFE hEn hFn hu2))

end Block2

/-! ## 4. Block 3: Arcsine Taylor Series, Convolution `∑ a_j a_k = 1`, and `∑' c_n ≤ π / 2` -/

section Block3

/-- Taylor coefficients `a_n = (2n)! / (4^n (n!)^2)` of `(1 - x^2)^{-1/2}`. -/
noncomputable def arcsinDerivCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * arcsinDerivCoeff n

/-- Taylor coefficients `c_n = a_n / (2n + 1)` of `arcsin x = ∑ c_n x^{2n+1}`. -/
noncomputable def arcsinCoeff (n : ℕ) : ℝ :=
  arcsinDerivCoeff n / (2 * (n : ℝ) + 1)

private theorem arcsinDerivCoeff_pos (n : ℕ) : 0 < arcsinDerivCoeff n := by
  induction n with
  | zero => simp [arcsinDerivCoeff]
  | succ n ih =>
    simp only [arcsinDerivCoeff]
    positivity

private theorem arcsinDerivCoeff_le_one (n : ℕ) : arcsinDerivCoeff n ≤ 1 := by
  induction n with
  | zero => simp [arcsinDerivCoeff]
  | succ n ih =>
    simp only [arcsinDerivCoeff]
    have hfrac : (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * arcsinDerivCoeff n
        ≤ 1 * 1 := mul_le_mul hfrac ih (arcsinDerivCoeff_pos n).le zero_le_one
      _ = 1 := one_mul 1

private theorem arcsinDerivCoeff_rec (n : ℕ) :
    2 * ((n : ℝ) + 1) * arcsinDerivCoeff (n + 1) = (2 * (n : ℝ) + 1) * arcsinDerivCoeff n := by
  simp only [arcsinDerivCoeff]
  have hne : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have h2 : 2 * ((n : ℝ) + 1) = 2 * (n : ℝ) + 2 := by ring
  rw [h2, ← mul_assoc, mul_div_cancel₀ _ hne]

private theorem arcsinCoeff_pos (n : ℕ) : 0 < arcsinCoeff n := by
  dsimp [arcsinCoeff]
  exact div_pos (arcsinDerivCoeff_pos n) (by positivity)

private theorem arcsinCoeff_le_one (n : ℕ) : arcsinCoeff n ≤ 1 := by
  dsimp [arcsinCoeff]
  rw [div_le_one (by positivity)]
  linarith [arcsinDerivCoeff_le_one n]

/-- Scalar series `A(x) = ∑' n, a_n * x^{2n}` satisfies `(1 - x^2) * A(x)^2 = 1` on `[0, 1)`. -/
private theorem one_sub_sq_mul_arcsinDerivSeries_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (1 - x ^ 2) * (∑' n : ℕ, arcsinDerivCoeff n * x ^ (2 * n)) ^ 2 = 1 := by
  set r : ℝ := (x + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hx_lt_r : x < r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  let A : ℝ → ℝ := fun s => ∑' n : ℕ, arcsinDerivCoeff n * s ^ (2 * n)
  let g : ℕ → ℝ → ℝ := fun n s => arcsinDerivCoeff n * s ^ (2 * n)
  let g' : ℕ → ℝ → ℝ := fun n s =>
    if n = 0 then 0 else (2 * (n : ℝ) * arcsinDerivCoeff n) * s ^ (2 * n - 1)
  have hg_deriv : ∀ n s, s ∈ Set.Ioo (-r) r → HasDerivAt (g n) (g' n s) s := by
    intro n s _
    cases n with
    | zero =>
      simp only [g, g', ite_true, mul_zero, pow_zero, mul_one]
      exact hasDerivAt_const s (arcsinDerivCoeff 0)
    | succ m =>
      simp only [g, g', Nat.succ_ne_zero, ite_false]
      have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * (m + 1)))
          (((2 * (m + 1) : ℕ) : ℝ) * s ^ (2 * (m + 1) - 1)) s :=
        hasDerivAt_pow (2 * (m + 1)) s
      have h1 := hpow.const_mul (arcsinDerivCoeff (m + 1))
      convert h1 using 1
      push_cast; ring
  let u : ℕ → ℝ := fun n => 2 * (n : ℝ) * (r ^ 2) ^ (n - 1) * r
  have hu : Summable u := by
    have hbase : Summable (fun k : ℕ => (k : ℝ) * (r ^ 2) ^ k) :=
      summable_nat_mul_pow (sq_nonneg r) (by nlinarith)
    have hshift : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (r ^ 2) ^ k) := by
      have h1 : Summable (fun k : ℕ => (k : ℝ) * (r ^ 2) ^ k + (r ^ 2) ^ k) :=
        hbase.add (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith))
      exact h1.congr fun k => by push_cast; ring
    have hu1 : Summable (fun k : ℕ => u (k + 1)) := by
      have hmul := (hshift.mul_left 2).mul_right r
      exact hmul.congr fun k => by dsimp [u]; ring
    exact (summable_nat_add_iff 1).mp hu1
  have hg'_bd : ∀ n s, s ∈ Set.Ioo (-r) r → ‖g' n s‖ ≤ u n := by
    intro n s hs
    cases n with
    | zero => simp [g', u]
    | succ m =>
      have hs_abs : |s| < r := abs_lt.mpr hs
      simp only [g', Nat.succ_ne_zero, ite_false, u, Nat.add_sub_cancel, Real.norm_eq_abs]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
        abs_of_pos (arcsinDerivCoeff_pos (m + 1)), abs_pow]
      have hpow_le : |s| ^ (2 * (m + 1) - 1) ≤ (r ^ 2) ^ m * r := by
        rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ, pow_mul]
        exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _)
          (by nlinarith [abs_nonneg s]) m) hs_abs.le (abs_nonneg s) (by positivity)
      calc 2 * ((m + 1 : ℕ) : ℝ) * arcsinDerivCoeff (m + 1) * |s| ^ (2 * (m + 1) - 1)
          ≤ 2 * ((m + 1 : ℕ) : ℝ) * 1 * ((r ^ 2) ^ m * r) := by
            refine mul_le_mul ?_ hpow_le (pow_nonneg (abs_nonneg s) _) (by positivity)
            exact mul_le_mul_of_nonneg_left (arcsinDerivCoeff_le_one (m + 1)) (by positivity)
        _ = 2 * ((m + 1 : ℕ) : ℝ) * (r ^ 2) ^ m * r := by ring
  have hg0 : Summable (fun n => g n 0) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [g, zero_pow (by omega : 2 * n ≠ 0)]
  have hA_deriv : ∀ s ∈ Set.Ioo (-r) r, HasDerivAt A (∑' n, g' n s) s := fun s hs =>
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hg_deriv hg'_bd ⟨by linarith, hr_pos⟩ hg0 hs
  -- Verify `(1 - s^2) * A'(s) = s * A(s)` for all `s ∈ (-r, r)`.
  have hODE : ∀ s ∈ Set.Ioo (-r) r, (1 - s ^ 2) * (∑' n, g' n s) = s * A s := by
    intro s hs
    have hs_abs : |s| < r := abs_lt.mpr hs
    have hs2_lt : s ^ 2 < 1 := by nlinarith [abs_nonneg s, sq_abs s]
    have hsum_g' : Summable (fun n => g' n s) :=
      Summable.of_norm_bounded hu fun n => hg'_bd n s hs
    have hsum_A : Summable (fun n => arcsinDerivCoeff n * s ^ (2 * n)) := by
      refine Summable.of_norm_bounded (g := fun n => (r ^ 2) ^ n)
        (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)) fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (arcsinDerivCoeff_pos n), abs_pow, pow_mul,
        sq_abs]
      calc arcsinDerivCoeff n * (s ^ 2) ^ n ≤ 1 * (r ^ 2) ^ n :=
            mul_le_mul (arcsinDerivCoeff_le_one n)
              (pow_le_pow_left₀ (sq_nonneg s) (by nlinarith [abs_nonneg s, sq_abs s]) n)
              (pow_nonneg (sq_nonneg s) n) zero_le_one
        _ = (r ^ 2) ^ n := one_mul _
    have hshift : ∑' n : ℕ, g' n s = ∑' n : ℕ, (2 * (n : ℝ) + 1) * arcsinDerivCoeff n * s ^ (2 * n + 1) := by
      rw [hsum_g'.tsum_eq_zero_add]
      simp only [g', ite_true, zero_add]
      congr 1; ext n
      simp only [Nat.succ_ne_zero, ite_false, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      have hrec := arcsinDerivCoeff_rec n
      push_cast
      linarith [congrArg (· * s ^ (2 * n + 1)) hrec]
    have hmul_s2 : s ^ 2 * (∑' n : ℕ, g' n s) =
        ∑' n : ℕ, (2 * (n : ℝ)) * arcsinDerivCoeff n * s ^ (2 * n + 1) := by
      rw [← tsum_mul_left]
      congr 1; ext n
      cases n with
      | zero => simp [g']
      | succ m =>
        simp only [g', Nat.succ_ne_zero, ite_false, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
        ring
    have hsum1 : Summable (fun n : ℕ => (2 * (n : ℝ) + 1) * arcsinDerivCoeff n * s ^ (2 * n + 1)) := by
      have h1 := (summable_nat_add_iff 1).mpr hsum_g'
      refine h1.congr fun n => ?_
      simp only [g', Nat.succ_ne_zero, ite_false, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      have hrec := arcsinDerivCoeff_rec n
      push_cast
      linarith [congrArg (· * s ^ (2 * n + 1)) hrec]
    have hsum2 : Summable (fun n : ℕ => (2 * (n : ℝ)) * arcsinDerivCoeff n * s ^ (2 * n + 1)) := by
      have h1 := hsum_g'.mul_left (s ^ 2)
      refine h1.congr fun n => ?_
      cases n with
      | zero => simp [g']
      | succ m =>
        simp only [g', Nat.succ_ne_zero, ite_false, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
        ring
    calc (1 - s ^ 2) * (∑' n : ℕ, g' n s)
        = (∑' n : ℕ, g' n s) - s ^ 2 * (∑' n : ℕ, g' n s) := by ring
      _ = (∑' n : ℕ, (2 * (n : ℝ) + 1) * arcsinDerivCoeff n * s ^ (2 * n + 1)) -
          (∑' n : ℕ, (2 * (n : ℝ)) * arcsinDerivCoeff n * s ^ (2 * n + 1)) := by
          rw [hmul_s2, hshift]
      _ = ∑' n : ℕ, ((2 * (n : ℝ) + 1) * arcsinDerivCoeff n * s ^ (2 * n + 1) -
          (2 * (n : ℝ)) * arcsinDerivCoeff n * s ^ (2 * n + 1)) :=
          (hsum1.tsum_sub hsum2).symm
      _ = ∑' n : ℕ, s * (arcsinDerivCoeff n * s ^ (2 * n)) := by
          congr 1; ext n; rw [pow_succ]; ring
      _ = s * A s := tsum_mul_left
  -- Differentiate `H(s) := (1 - s^2) * (A s)^2` on `[0, x]`.
  let H : ℝ → ℝ := fun s => (1 - s ^ 2) * (A s) ^ 2
  have hH_deriv : ∀ s ∈ Set.Icc (0 : ℝ) x, HasDerivAt H 0 s := by
    intro s hs
    have hs_mem : s ∈ Set.Ioo (-r) r := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * s) s := by
      have hp := (hasDerivAt_pow 2 s).const_sub 1
      convert hp using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => (A t) ^ 2) (2 * A s * (∑' n, g' n s)) s := by
      have hp := (hA_deriv s hs_mem).pow 2
      convert hp using 1; ring
    have hmul := h1.mul h2
    convert hmul using 1
    have hode := hODE s hs_mem
    linear_combination -(2 * A s) * hode
  have hHx : H x = H 0 := eq_of_hasDerivAt_zero_Icc hx0 hH_deriv
  have hA0 : A 0 = 1 := by
    dsimp [A]
    rw [tsum_eq_single 0 fun n hn => by simp [zero_pow (by omega : 2 * n ≠ 0)]]
    simp [arcsinDerivCoeff]
  have hH0 : H 0 = 1 := by simp [H, hA0]
  rw [hH0] at hHx
  exact hHx

/-- Exact Cauchy convolution identity `∑_{j+k=n} a_j * a_k = 1` for every `n : ℕ`. -/
private theorem sum_antidiagonal_arcsinDerivCoeff (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal n, arcsinDerivCoeff ij.1 * arcsinDerivCoeff ij.2 = 1 := by
  let b : ℕ → ℝ := fun k => ∑ ij ∈ Finset.antidiagonal k, arcsinDerivCoeff ij.1 * arcsinDerivCoeff ij.2
  have hb_bd : ∀ k : ℕ, 0 ≤ b k ∧ b k ≤ (k : ℝ) + 1 := by
    intro k
    refine ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (arcsinDerivCoeff_pos _).le
      (arcsinDerivCoeff_pos _).le, ?_⟩
    calc b k ≤ ∑ _ij ∈ Finset.antidiagonal k, (1 : ℝ) :=
          Finset.sum_le_sum fun ij _ => by
            nlinarith [arcsinDerivCoeff_le_one ij.1, arcsinDerivCoeff_le_one ij.2,
              arcsinDerivCoeff_pos ij.1, arcsinDerivCoeff_pos ij.2]
      _ = ((Finset.antidiagonal k).card : ℝ) := by simp
      _ = (k : ℝ) + 1 := by
          have hcard : (Finset.antidiagonal k).card = k + 1 := by
            have heq : Finset.antidiagonal k = (Finset.range (k + 1)).image (fun i => (i, k - i)) := by
              ext ⟨i, j⟩
              simp only [Finset.mem_antidiagonal, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
              constructor
              · intro hij; exact ⟨i, by omega, rfl, by omega⟩
              · rintro ⟨m, hm, rfl, rfl⟩; omega
            rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
          rw [hcard]; push_cast; ring
  let c : ℕ → ℂ := fun k => if k = 0 then ((b 0 - 1 : ℝ) : ℂ) else ((b k - b (k - 1) : ℝ) : ℂ)
  have hc_bd : ∀ k : ℕ, ‖c k‖ * (1 / 2 : ℝ) ^ k ≤ 4 := by
    intro k
    have hpow_le : ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k ≤ 2 := by
      have hbern : 1 + (k : ℝ) * 1 ≤ (1 + (1 : ℝ)) ^ k := one_add_mul_le_pow (by norm_num) k
      have h2k : (k : ℝ) + 1 ≤ 2 ^ k := by linarith [show (1 + (1 : ℝ)) ^ k = 2 ^ k by norm_num]
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      have hle1 : ((k : ℝ) + 1) / (2 : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr h2k
      linarith
    by_cases h0 : k = 0
    · subst h0
      simp only [c, ite_true, pow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hb0 : b 0 = 1 := by simp [b, arcsinDerivCoeff]
      rw [hb0]; norm_num
    · simp only [c, h0, ite_false, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |b k - b (k - 1)| ≤ (k : ℝ) + 1 + ((k - 1 : ℕ) : ℝ) + 1 := by
        have hk1 := hb_bd k
        have hk2 := hb_bd (k - 1)
        rw [abs_le]; constructor <;> linarith
      have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have h2 : |b k - b (k - 1)| ≤ 2 * ((k : ℝ) + 1) := by linarith
      calc |b k - b (k - 1)| * (1 / 2 : ℝ) ^ k
          ≤ (2 * ((k : ℝ) + 1)) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg (by norm_num) k)
        _ = 2 * (((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by ring
        _ ≤ 2 * 2 := by linarith
        _ = 4 := by norm_num
  have hc_zero : ∀ t : ℝ, 0 < t → t < 1 / 4 → ∑' k : ℕ, c k * (t : ℂ) ^ k = 0 := by
    intro t ht0 ht_lt
    set x : ℝ := Real.sqrt t
    have hx0 : 0 ≤ x := Real.sqrt_nonneg t
    have hx_sq : x ^ 2 = t := Real.sq_sqrt ht0.le
    have hx1 : x < 1 := by
      have : x ^ 2 < 1 ^ 2 := by rw [hx_sq]; linarith
      nlinarith
    have hid := one_sub_sq_mul_arcsinDerivSeries_sq hx0 hx1
    rw [hx_sq] at hid
    have hs_a : Summable (fun k : ℕ => ‖arcsinDerivCoeff k * x ^ (2 * k)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (summable_geometric_of_lt_one ht0.le (by linarith : t < 1))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (arcsinDerivCoeff_pos k).le (pow_nonneg hx0 _)),
        pow_mul, hx_sq]
      nlinarith [arcsinDerivCoeff_le_one k, pow_nonneg ht0.le k]
    have hsq_eq : (∑' k : ℕ, arcsinDerivCoeff k * x ^ (2 * k)) ^ 2 = ∑' k : ℕ, b k * t ^ k := by
      rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_a hs_a]
      congr 1; ext k
      dsimp [b]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hsum_ij : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
      rw [pow_mul, pow_mul, hx_sq, ← hsum_ij, pow_add]; ring
    rw [hsq_eq] at hid
    have hs_b : Summable (fun k : ℕ => b k * t ^ k) := by
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hb_bd k).1 (pow_nonneg ht0.le k))
        (fun k => mul_le_mul_of_nonneg_right (hb_bd k).2 (pow_nonneg ht0.le k)) ?_
      have h1 := (summable_nat_mul_pow ht0.le (by linarith : t < 1)).add
        (summable_geometric_of_lt_one ht0.le (by linarith : t < 1))
      exact h1.congr fun k => by ring
    have hs_bt : Summable (fun k : ℕ => b k * t ^ (k + 1)) := by
      have h1 := hs_b.mul_right t
      exact h1.congr fun k => by rw [pow_succ]; ring
    have hreal_zero : ∑' k : ℕ, (if k = 0 then b 0 - 1 else b k - b (k - 1)) * t ^ k = 0 := by
      have h1 : (∑' k : ℕ, b k * t ^ k) - (∑' k : ℕ, b k * t ^ (k + 1)) = 1 := by
        have hmul : t * (∑' k : ℕ, b k * t ^ k) = ∑' k : ℕ, b k * t ^ (k + 1) := by
          rw [← tsum_mul_left]; congr 1; ext k; rw [pow_succ]; ring
        linarith
      have hsplit := hs_b.tsum_eq_zero_add
      have hdiff_summ : Summable (fun k : ℕ => (b (k + 1) - b k) * t ^ (k + 1)) := by
        have hs1 := (summable_nat_add_iff 1).mpr hs_b
        exact (hs1.sub hs_bt).congr fun k => by ring
      have hdiff_eq : ∑' k : ℕ, (b (k + 1) - b k) * t ^ (k + 1) = 1 - b 0 := by
        have hs1 := (summable_nat_add_iff 1).mpr hs_b
        have hsub := hs1.tsum_sub hs_bt
        have hsub' : ∑' k : ℕ, (b (k + 1) - b k) * t ^ (k + 1) =
            (∑' k : ℕ, b (k + 1) * t ^ (k + 1)) - ∑' k : ℕ, b k * t ^ (k + 1) := by
          rw [← hsub]; congr 1; ext k; ring
        rw [hsub']
        simp only [pow_zero, mul_one] at hsplit
        linarith
      have hfull_summ : Summable (fun k : ℕ => (if k = 0 then b 0 - 1 else b k - b (k - 1)) * t ^ k) := by
        refine (summable_nat_add_iff 1).mp ?_
        simpa using hdiff_summ
      rw [hfull_summ.tsum_eq_zero_add]
      simp only [ite_true, pow_zero, mul_one, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      linarith
    have hcast : ∑' k : ℕ, c k * (t : ℂ) ^ k =
        ((∑' k : ℕ, (if k = 0 then b 0 - 1 else b k - b (k - 1)) * t ^ k : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      congr 1; ext k
      by_cases h0 : k = 0
      · subst h0; simp [c]
      · simp [c, h0]
    rw [hcast, hreal_zero, Complex.ofReal_zero]
  have hc_all := powerSeries_coeff_eq_zero_of_eq_zero_on_Ioo
    (R := 1 / 2) (M := 4) (δ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hc_bd hc_zero
  induction n with
  | zero => simp [arcsinDerivCoeff]
  | succ m ih =>
    have hcm := hc_all (m + 1)
    simp only [c, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Complex.ofReal_eq_zero] at hcm
    change b (m + 1) = 1
    change b m = 1 at ih
    linarith

/-- Scalar `arcsin` Taylor series equals `Real.arcsin x` on `[0, 1)`. -/
private theorem tsum_arcsinCoeff_eq_arcsin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑' n : ℕ, arcsinCoeff n * x ^ (2 * n + 1) = Real.arcsin x := by
  set r : ℝ := (x + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hx_lt_r : x < r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  let F : ℝ → ℝ := fun s => ∑' n : ℕ, arcsinCoeff n * s ^ (2 * n + 1)
  let g : ℕ → ℝ → ℝ := fun n s => arcsinCoeff n * s ^ (2 * n + 1)
  let g' : ℕ → ℝ → ℝ := fun n s => arcsinDerivCoeff n * s ^ (2 * n)
  have hg_deriv : ∀ n s, s ∈ Set.Ioo (-r) r → HasDerivAt (g n) (g' n s) s := by
    intro n s _
    have h1 := (hasDerivAt_pow (2 * n + 1) s).const_mul (arcsinCoeff n)
    convert h1 using 1
    dsimp [g', arcsinCoeff]
    have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  have hu : Summable (fun n : ℕ => (r ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)
  have hg'_bd : ∀ n s, s ∈ Set.Ioo (-r) r → ‖g' n s‖ ≤ (r ^ 2) ^ n := by
    intro n s hs
    have hs_abs : |s| < r := abs_lt.mpr hs
    change |arcsinDerivCoeff n * s ^ (2 * n)| ≤ (r ^ 2) ^ n
    rw [abs_mul, abs_of_pos (arcsinDerivCoeff_pos n), abs_pow, pow_mul, sq_abs]
    calc arcsinDerivCoeff n * (s ^ 2) ^ n ≤ 1 * (r ^ 2) ^ n :=
          mul_le_mul (arcsinDerivCoeff_le_one n)
            (pow_le_pow_left₀ (sq_nonneg s) (by nlinarith [abs_nonneg s, sq_abs s]) n)
            (pow_nonneg (sq_nonneg s) n) zero_le_one
      _ = (r ^ 2) ^ n := one_mul _
  have hg0 : Summable (fun n => g n 0) := by
    have : (fun n => g n 0) = fun _ => 0 := by ext n; simp [g]
    rw [this]; exact summable_zero
  have hdiff_deriv : ∀ s ∈ Set.Icc (0 : ℝ) x, HasDerivAt (fun t => F t - Real.arcsin t) 0 s := by
    intro s hs
    have hs_mem : s ∈ Set.Ioo (-r) r := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hF := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hg_deriv hg'_bd ⟨by linarith, hr_pos⟩ hg0 hs_mem
    have hA_eq : ∑' n : ℕ, g' n s = (Real.sqrt (1 - s ^ 2))⁻¹ := by
      have hid := one_sub_sq_mul_arcsinDerivSeries_sq hs.1 (by linarith [hs.2])
      have hA_nn : 0 ≤ ∑' n : ℕ, g' n s :=
        tsum_nonneg fun n => mul_nonneg (arcsinDerivCoeff_pos n).le (pow_nonneg hs.1 _)
      have hsqrt_pos : 0 < Real.sqrt (1 - s ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])
      have hsq : (Real.sqrt (1 - s ^ 2) * ∑' n : ℕ, g' n s) ^ 2 = 1 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith [hs.1, hs.2])]
        exact hid
      have hmul1 : Real.sqrt (1 - s ^ 2) * ∑' n : ℕ, g' n s = 1 := by
        nlinarith [mul_nonneg hsqrt_pos.le hA_nn]
      exact eq_inv_of_mul_eq_one_right hmul1
    have harcsin : HasDerivAt Real.arcsin (Real.sqrt (1 - s ^ 2))⁻¹ s := by
      have h := Real.hasDerivAt_arcsin (by linarith [hs.1] : s ≠ -1) (by linarith [hs.2] : s ≠ 1)
      simpa [one_div] using h
    rw [hA_eq] at hF
    have hsub := hF.sub harcsin
    rw [sub_self] at hsub
    exact hsub
  have heq := eq_of_hasDerivAt_zero_Icc hx0 hdiff_deriv
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, Real.arcsin_zero, sub_self] at heq
  exact sub_eq_zero.mp heq

/-- **Block 3:** The arcsine Taylor coefficients `c_n` are summable with `∑' n, c_n ≤ π / 2`. -/
private theorem summable_and_tsum_arcsinCoeff_le :
    Summable arcsinCoeff ∧ ∑' n : ℕ, arcsinCoeff n ≤ Real.pi / 2 := by
  have hfin : ∀ N : ℕ, ∑ n ∈ Finset.range N, arcsinCoeff n ≤ Real.pi / 2 := by
    intro N
    have hseq : ∀ k : ℕ, ∑ n ∈ Finset.range N,
        arcsinCoeff n * (1 - 1 / ((k : ℝ) + 2)) ^ (2 * n + 1) ≤ Real.pi / 2 := by
      intro k
      set x : ℝ := 1 - 1 / ((k : ℝ) + 2)
      have hx0 : 0 ≤ x := by
        dsimp [x]
        have : 1 / ((k : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      have hx1 : x < 1 := by
        dsimp [x]
        have : 0 < 1 / ((k : ℝ) + 2) := by positivity
        linarith
      have hsumm : Summable (fun n : ℕ => arcsinCoeff n * x ^ (2 * n + 1)) := by
        refine Summable.of_nonneg_of_le
          (fun n => mul_nonneg (arcsinCoeff_pos n).le (pow_nonneg hx0 _)) (fun n => ?_)
          (summable_geometric_of_lt_one (sq_nonneg x) (by nlinarith))
        calc arcsinCoeff n * x ^ (2 * n + 1)
            ≤ 1 * ((x ^ 2) ^ n * 1) := by
              rw [pow_succ, pow_mul]
              exact mul_le_mul (arcsinCoeff_le_one n)
                (mul_le_mul_of_nonneg_left hx1.le (pow_nonneg (sq_nonneg x) n))
                (mul_nonneg (pow_nonneg (sq_nonneg x) n) hx0) zero_le_one
          _ = (x ^ 2) ^ n := by ring
      calc ∑ n ∈ Finset.range N, arcsinCoeff n * x ^ (2 * n + 1)
          ≤ ∑' n : ℕ, arcsinCoeff n * x ^ (2 * n + 1) :=
            hsumm.sum_le_tsum _ fun n _ => mul_nonneg (arcsinCoeff_pos n).le (pow_nonneg hx0 _)
        _ = Real.arcsin x := tsum_arcsinCoeff_eq_arcsin hx0 hx1
        _ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two x
    have htend : Tendsto (fun k : ℕ => ∑ n ∈ Finset.range N,
        arcsinCoeff n * (1 - 1 / ((k : ℝ) + 2)) ^ (2 * n + 1))
        atTop (nhds (∑ n ∈ Finset.range N, arcsinCoeff n)) := by
      have hx_tend : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (nhds 1) := by
        have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (nhds 0) := by
          refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
          dsimp; push_cast; ring
        simpa using tendsto_const_nhds.sub h0
      have hsum_tend := tendsto_finsetSum (Finset.range N) fun n _ =>
        (hx_tend.pow (2 * n + 1)).const_mul (arcsinCoeff n)
      simpa using hsum_tend
    exact le_of_tendsto htend (Eventually.of_forall hseq)
  have hs : Summable arcsinCoeff :=
    summable_of_sum_range_le (fun n => (arcsinCoeff_pos n).le) hfin
  exact ⟨hs, hs.tsum_le_of_sum_range_le hfin⟩

end Block3

/-! ## 5. Block 4: Arcsine Inversion `‖H‖ ≤ π / 2` when `r(H) < π / 2` -/

section Block4

/-- Commutativity passes through a convergent `tsum` in a normed ring. -/
private theorem commute_tsum_left
    {𝔸 : Type u} [NormedRing 𝔸]
    {a : ℕ → 𝔸} {b : 𝔸} (ha : Summable a) (hcomm : ∀ n, Commute (a n) b) :
    Commute (∑' n, a n) b := by
  have h1 := ha.hasSum.mul_right b
  have h2 := ha.hasSum.mul_left b
  have heq : (fun n => a n * b) = fun n => b * a n := funext fun n => (hcomm n).eq
  rw [heq] at h1
  exact h1.unique h2

private theorem commute_exp_smul
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (H : 𝔸) (c : ℂ) : Commute (NormedSpace.exp (c • H)) H := by
  have hHas : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (c • H) ^ n)
      (NormedSpace.exp (c • H)) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (c • H)
  have h1 := hHas.mul_right H
  have h2 := hHas.mul_left H
  have heq : (fun n : ℕ => (((n.factorial : ℂ)⁻¹) • (c • H) ^ n) * H) =
      fun n : ℕ => H * (((n.factorial : ℂ)⁻¹) • (c • H) ^ n) := by
    ext n
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    exact (((Commute.refl H).smul_left c).pow_left n).eq
  rw [heq] at h1
  exact h1.unique h2

private theorem hasDerivAt_opSin_smul
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (H : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ => opSin ((s : ℂ) • H)) (opCos ((t : ℂ) • H) * H) t := by
  have hE : HasDerivAt (fun s : ℝ => NormedSpace.exp (Complex.I • ((s : ℂ) • H)))
      (NormedSpace.exp (Complex.I • ((t : ℂ) • H)) * (Complex.I • H)) t := by
    have h := hasDerivAt_exp_real_smul (Complex.I • H) t
    convert h using 1
    · ext s; congr 1; rw [smul_comm]
    · congr 2; rw [smul_comm]
  have hF : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-Complex.I) • ((s : ℂ) • H)))
      (NormedSpace.exp ((-Complex.I) • ((t : ℂ) • H)) * ((-Complex.I) • H)) t := by
    have h := hasDerivAt_exp_real_smul ((-Complex.I) • H) t
    convert h using 1
    · ext s; congr 1; rw [smul_comm]
    · congr 2; rw [smul_comm]
  have hsub := (hE.sub hF).const_mul ((2 * Complex.I)⁻¹ • (1 : 𝔸))
  convert hsub using 1
  · ext s; dsimp [opSin]; rw [smul_mul_assoc, one_mul]
  · dsimp [opCos]
    conv_rhs =>
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm, neg_smul, sub_neg_eq_add,
        ← smul_add, smul_smul, ← add_mul]
    rw [smul_mul_assoc]
    congr 1
    have hI : (2 * Complex.I)⁻¹ * Complex.I = (2 : ℂ)⁻¹ := by
      field_simp [Complex.I_ne_zero]
    rw [hI]

private theorem hasDerivAt_opCos_smul
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (H : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ => opCos ((s : ℂ) • H)) (-(opSin ((t : ℂ) • H) * H)) t := by
  have hE : HasDerivAt (fun s : ℝ => NormedSpace.exp (Complex.I • ((s : ℂ) • H)))
      (NormedSpace.exp (Complex.I • ((t : ℂ) • H)) * (Complex.I • H)) t := by
    have h := hasDerivAt_exp_real_smul (Complex.I • H) t
    convert h using 1
    · ext s; congr 1; rw [smul_comm]
    · congr 2; rw [smul_comm]
  have hF : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-Complex.I) • ((s : ℂ) • H)))
      (NormedSpace.exp ((-Complex.I) • ((t : ℂ) • H)) * ((-Complex.I) • H)) t := by
    have h := hasDerivAt_exp_real_smul ((-Complex.I) • H) t
    convert h using 1
    · ext s; congr 1; rw [smul_comm]
    · congr 2; rw [smul_comm]
  have hadd := (hE.add hF).const_mul ((2 : ℂ)⁻¹ • (1 : 𝔸))
  convert hadd using 1
  · ext s; dsimp [opCos]; rw [smul_mul_assoc, one_mul]
  · dsimp [opSin]
    conv_rhs =>
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm, neg_smul, ← sub_eq_add_neg,
        ← smul_sub, smul_smul, ← sub_mul]
    rw [smul_mul_assoc, ← neg_smul]
    congr 1
    have hI : -((2 * Complex.I)⁻¹ : ℂ) = (2 : ℂ)⁻¹ * Complex.I := by
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
    rw [hI]

private theorem hasDerivAt_opSin_smul_pow
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (H : 𝔸) (t : ℝ) :
    ∀ k : ℕ, HasDerivAt (fun s : ℝ => (opSin ((s : ℂ) • H)) ^ (k + 1))
      (((k : ℝ) + 1) • ((opSin ((t : ℂ) • H)) ^ k * (opCos ((t : ℂ) • H) * H))) t := by
  have hcomm_H : ∀ s : ℝ, Commute (opSin ((s : ℂ) • H)) H := by
    intro s
    dsimp [opSin]
    have h1 : Commute (NormedSpace.exp (Complex.I • ((s : ℂ) • H))) H := by
      rw [smul_smul]; exact commute_exp_smul H _
    have h2 : Commute (NormedSpace.exp ((-Complex.I) • ((s : ℂ) • H))) H := by
      rw [smul_smul]; exact commute_exp_smul H _
    exact (h1.sub_left h2).smul_left _
  have hcomm_d : Commute (opSin ((t : ℂ) • H)) (opCos ((t : ℂ) • H) * H) :=
    (commute_opCos_opSin _).symm.mul_right (hcomm_H t)
  have hbase := hasDerivAt_opSin_smul H t
  intro k
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    have hmul := ih.mul hbase
    have hfun : (fun s : ℝ => (opSin ((s : ℂ) • H)) ^ (k + 2)) =
        fun s : ℝ => (opSin ((s : ℂ) • H)) ^ (k + 1) * opSin ((s : ℂ) • H) := by
      ext s; rw [pow_succ]
    rw [hfun]
    convert hmul using 1
    have h1 : (((k : ℝ) + 1) • ((opSin ((t : ℂ) • H)) ^ k * (opCos ((t : ℂ) • H) * H))) *
        opSin ((t : ℂ) • H) =
        (((k : ℝ) + 1) • ((opSin ((t : ℂ) • H)) ^ (k + 1) * (opCos ((t : ℂ) • H) * H))) := by
      rw [smul_mul_assoc, mul_assoc, hcomm_d.symm.eq, ← mul_assoc, ← pow_succ]
    rw [h1]
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 := by push_cast; ring
    rw [hcast, add_smul, one_smul]

/-- **Block 4:** For every Hermitian `H : X →L[ℂ] X` (`[Nontrivial X]`) with
`spectralRadius ℂ H < π / 2`, we have `‖H‖ ≤ π / 2`. -/
private theorem norm_le_pi_div_two_of_spectralRadius_lt
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
    {H : X →L[ℂ] X}
    (hH : ∀ (t : ℝ) (x : X), ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H) x‖ = ‖x‖)
    (hrH : spectralRadius ℂ H < ENNReal.ofReal (Real.pi / 2)) :
    ‖H‖ ≤ Real.pi / 2 := by
  let S : ℝ → (X →L[ℂ] X) := fun s => opSin ((s : ℂ) • H)
  let C : ℝ → (X →L[ℂ] X) := fun s => opCos ((s : ℂ) • H)
  let A_op : ℝ → (X →L[ℂ] X) := fun s =>
    ∑' n : ℕ, arcsinDerivCoeff n • (S s) ^ (2 * n)
  let f : ℝ → (X →L[ℂ] X) := fun s =>
    ∑' n : ℕ, arcsinCoeff n • (S s) ^ (2 * n + 1)
  let g : ℝ → (X →L[ℂ] X) := fun s => A_op s * C s
  -- Uniform norm bounds `‖exp(±i s H)‖ ≤ 1`, `‖S s‖ ≤ 1`, `‖C s‖ ≤ 1` for all `s : ℝ`.
  have hexp_le : ∀ s : ℝ, ‖NormedSpace.exp (Complex.I • ((s : ℂ) • H))‖ ≤ 1 := fun s => by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [smul_smul, mul_comm Complex.I (s : ℂ), hH s x, one_mul]
  have hexp_neg_le : ∀ s : ℝ, ‖NormedSpace.exp ((-Complex.I) • ((s : ℂ) • H))‖ ≤ 1 := fun s => by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have hsm : (-Complex.I) • ((s : ℂ) • H) = (((-s : ℝ) : ℂ) * Complex.I) • H := by
      rw [smul_smul, Complex.ofReal_neg]; congr 1; ring
    rw [hsm, hH (-s) x, one_mul]
  have hS_le : ∀ s : ℝ, ‖S s‖ ≤ 1 := fun s => by
    have hsub : ‖NormedSpace.exp (Complex.I • ((s : ℂ) • H)) -
        NormedSpace.exp ((-Complex.I) • ((s : ℂ) • H))‖ ≤ 2 := calc
      _ ≤ ‖NormedSpace.exp (Complex.I • ((s : ℂ) • H))‖ +
          ‖NormedSpace.exp ((-Complex.I) • ((s : ℂ) • H))‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hexp_le s) (hexp_neg_le s)
      _ = 2 := by norm_num
    calc ‖S s‖ = ‖(2 * Complex.I)⁻¹‖ *
            ‖NormedSpace.exp (Complex.I • ((s : ℂ) • H)) -
              NormedSpace.exp ((-Complex.I) • ((s : ℂ) • H))‖ := norm_smul _ _
      _ = (2 : ℝ)⁻¹ * ‖NormedSpace.exp (Complex.I • ((s : ℂ) • H)) -
            NormedSpace.exp ((-Complex.I) • ((s : ℂ) • H))‖ := by
          rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      _ ≤ (2 : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = 1 := by norm_num
  have hC_le : ∀ s : ℝ, ‖C s‖ ≤ 1 := fun s => by
    have hadd : ‖NormedSpace.exp (Complex.I • ((s : ℂ) • H)) +
        NormedSpace.exp ((-Complex.I) • ((s : ℂ) • H))‖ ≤ 2 := calc
      _ ≤ ‖NormedSpace.exp (Complex.I • ((s : ℂ) • H))‖ +
          ‖NormedSpace.exp ((-Complex.I) • ((s : ℂ) • H))‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (hexp_le s) (hexp_neg_le s)
      _ = 2 := by norm_num
    calc ‖C s‖ = ‖(2 : ℂ)⁻¹‖ *
            ‖NormedSpace.exp (Complex.I • ((s : ℂ) • H)) +
              NormedSpace.exp ((-Complex.I) • ((s : ℂ) • H))‖ := norm_smul _ _
      _ = (2 : ℝ)⁻¹ * ‖NormedSpace.exp (Complex.I • ((s : ℂ) • H)) +
            NormedSpace.exp ((-Complex.I) • ((s : ℂ) • H))‖ := by
          rw [norm_inv, Complex.norm_ofNat]
      _ ≤ (2 : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left hadd (by positivity)
      _ = 1 := by norm_num
  -- Commutativity among `S s`, `C s`, and `H`.
  have hcomm_SH : ∀ s : ℝ, Commute (S s) H := fun s => by
    dsimp [S, opSin]
    have h1 : Commute (NormedSpace.exp (Complex.I • ((s : ℂ) • H))) H := by
      rw [smul_smul]; exact commute_exp_smul H _
    have h2 : Commute (NormedSpace.exp ((-Complex.I) • ((s : ℂ) • H))) H := by
      rw [smul_smul]; exact commute_exp_smul H _
    exact (h1.sub_left h2).smul_left _
  have hcomm_CH : ∀ s : ℝ, Commute (C s) H := fun s => by
    dsimp [C, opCos]
    have h1 : Commute (NormedSpace.exp (Complex.I • ((s : ℂ) • H))) H := by
      rw [smul_smul]; exact commute_exp_smul H _
    have h2 : Commute (NormedSpace.exp ((-Complex.I) • ((s : ℂ) • H))) H := by
      rw [smul_smul]; exact commute_exp_smul H _
    exact (h1.add_left h2).smul_left _
  -- Spectral radius `r(S t₀) < 1` for every `t₀ ∈ [0, 1]`.
  have hrS : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, spectralRadius ℂ (S t₀) < (1 : ℝ≥0) := by
    intro t₀ ht₀
    have hr_t₀ : spectralRadius ℂ ((t₀ : ℂ) • H) < ENNReal.ofReal (Real.pi / 2) := by
      by_cases h0 : t₀ = 0
      · subst h0; simp [spectrum.spectralRadius_zero, Real.pi_pos]
      have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm h0)
      have ht₀_ne : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀_pos.ne'
      have hspec_sub : ∀ μ ∈ spectrum ℂ ((t₀ : ℂ) • H), (t₀ : ℂ)⁻¹ * μ ∈ spectrum ℂ H := by
        intro μ hμ hu
        apply hμ
        have hfac : algebraMap ℂ (X →L[ℂ] X) μ - (t₀ : ℂ) • H =
            ((t₀ : ℂ) • (1 : X →L[ℂ] X)) *
              (algebraMap ℂ (X →L[ℂ] X) ((t₀ : ℂ)⁻¹ * μ) - H) := by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul, smul_sub, smul_smul, mul_inv_cancel_left₀ ht₀_ne]
        have hsc : IsUnit ((t₀ : ℂ) • (1 : X →L[ℂ] X)) :=
          ⟨⟨(t₀ : ℂ) • 1, (t₀ : ℂ)⁻¹ • 1,
            by rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_inv_cancel₀ ht₀_ne, one_smul],
            by rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, inv_mul_cancel₀ ht₀_ne, one_smul]⟩,
            rfl⟩
        change IsUnit (algebraMap ℂ (X →L[ℂ] X) μ - (t₀ : ℂ) • H)
        rw [hfac]
        exact hsc.mul hu
      have hr_le : spectralRadius ℂ ((t₀ : ℂ) • H) ≤ spectralRadius ℂ H := by
        -- Compare via `exists_nnnorm_eq_spectralRadius`
        obtain ⟨μ, hμ_mem, hμ_eq⟩ := spectrum.exists_nnnorm_eq_spectralRadius ((t₀ : ℂ) • H)
        rw [← hμ_eq]
        have hmemH := hspec_sub μ hμ_mem
        have hnorm_le : ‖μ‖ ≤ ‖(t₀ : ℂ)⁻¹ * μ‖ := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
          have h1 : 1 ≤ t₀⁻¹ := (one_le_inv₀ ht₀_pos).mpr ht₀.2
          nlinarith [norm_nonneg μ]
        have hle_spec : (‖(t₀ : ℂ)⁻¹ * μ‖₊ : ENNReal) ≤ spectralRadius ℂ H := by
          rw [spectralRadius_eq_of_unital]
          exact le_iSup₂_of_le ((t₀ : ℂ)⁻¹ * μ) hmemH (by simp)
        exact le_trans (by exact_mod_cast hnorm_le) hle_spec
      exact lt_of_le_of_lt hr_le hrH
    exact spectralRadius_opSin_lt_one (hexp_le t₀) (hexp_neg_le t₀) hr_t₀
  -- Local derivative and square-one properties around every `t₀ ∈ [0, 1]`.
  have hlocal : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f (g t₀ * H) t₀ ∧ HasDerivAt g 0 t₀ := by
    intro t₀ ht₀
    have hr_lt := hrS t₀ ht₀
    have hr_lt_half : spectralRadius ℂ (S t₀) < ENNReal.ofReal 1 := by simpa using hr_lt
    -- Pick `m ≥ 1` with `‖(S t₀) ^ m‖ < 1 / 2` via Gelfand's formula.
    have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (A := X →L[ℂ] X) (S t₀)
    have hne_top : spectralRadius ℂ (S t₀) ≠ ⊤ := ne_top_of_lt hr_lt_half
    have hto_lt : (spectralRadius ℂ (S t₀)).toReal < 1 :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by rwa [ENNReal.ofReal_toReal hne_top])
    set ρ₀ : ℝ := (1 + (spectralRadius ℂ (S t₀)).toReal) / 2
    have hρ₀_lt1 : ρ₀ < 1 := by dsimp [ρ₀]; linarith
    have hρ₀_pos : 0 < ρ₀ := by
      dsimp [ρ₀]; linarith [ENNReal.toReal_nonneg (a := spectralRadius ℂ (S t₀))]
    have hlt_enn : spectralRadius ℂ (S t₀) < ENNReal.ofReal ρ₀ := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hρ₀_pos).mpr (by dsimp [ρ₀]; linarith)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hlt_enn))
    have hpow_zero : Tendsto (fun m : ℕ => ρ₀ ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀_pos.le hρ₀_lt1
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hpow_zero) (1 / 2) (by norm_num)
    set m : ℕ := max (max N₁ N₂) 1
    have hm_pos : 1 ≤ m := le_max_right _ _
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hSm_lt : ‖(S t₀) ^ m‖ < 1 / 2 := by
      have h1 := hN₁ m (le_trans (le_max_left _ _) (le_max_left _ _))
      have h1_real : ‖(S t₀) ^ m‖ ^ (1 / (m : ℝ)) < ρ₀ :=
        (ENNReal.ofReal_lt_ofReal_iff hρ₀_pos).mp h1
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1_real.le hm_real_pos.le
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hm_real_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hpow
      have h2 := hN₂ m (le_trans (le_max_right _ _) (le_max_left _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ₀_pos.le m)] at h2
      linarith
    -- Continuity of `s ↦ (S s) ^ m` at `t₀` gives a neighborhood `Ioo (t₀ - δ) (t₀ + δ)` where `‖(S s)^m‖ ≤ 3 / 4`.
    have hcont : ContinuousAt (fun s : ℝ => ‖(S s) ^ m‖) t₀ :=
      (((hasDerivAt_opSin_smul H t₀).continuousAt).pow m).norm
    have hmem_nhds : {s : ℝ | ‖(S s) ^ m‖ < 3 / 4} ∈ nhds t₀ :=
      hcont.preimage_mem_nhds (Iio_mem_nhds (by linarith))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hmem_nhds
    set U : Set ℝ := Set.Ioo (t₀ - δ) (t₀ + δ)
    have ht₀_U : t₀ ∈ U := ⟨by linarith, by linarith⟩
    have hSm_U : ∀ s ∈ U, ‖(S s) ^ m‖ ≤ 3 / 4 := fun s hs => by
      have hdist : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
      exact (hδ hdist).le
    -- Uniform geometric bound `‖(S s) ^ k‖ ≤ (4 / 3) * q ^ k` on `U`, where `q = (3/4)^(1/m) < 1`.
    set q : ℝ := (3 / 4 : ℝ) ^ ((m : ℝ)⁻¹)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hq_lt1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
    have hqm : q ^ m = 3 / 4 := by
      dsimp [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hm_real_pos.ne',
        Real.rpow_one]
    have hSk_U : ∀ s ∈ U, ∀ k : ℕ, ‖(S s) ^ k‖ ≤ (4 / 3 : ℝ) * q ^ k := by
      intro s hs k
      have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
      have h1 : ‖(S s) ^ k‖ ≤ (3 / 4 : ℝ) ^ (k / m) := by
        conv_lhs => rw [hdiv, pow_add, pow_mul]
        calc ‖((S s) ^ m) ^ (k / m) * (S s) ^ (k % m)‖
            ≤ ‖((S s) ^ m) ^ (k / m)‖ * ‖(S s) ^ (k % m)‖ := norm_mul_le _ _
          _ ≤ ‖(S s) ^ m‖ ^ (k / m) * 1 := by
              refine mul_le_mul ?_ ?_ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
              · cases hkm : k / m with
                | zero => simp
                | succ r => exact norm_pow_le' _ (Nat.succ_pos r)
              · cases hkr : k % m with
                | zero => simp
                | succ r =>
                  calc ‖(S s) ^ (r + 1)‖ ≤ ‖S s‖ ^ (r + 1) := norm_pow_le' _ (Nat.succ_pos r)
                    _ ≤ 1 ^ (r + 1) := pow_le_pow_left₀ (norm_nonneg _) (hS_le s) _
                    _ = 1 := one_pow _
          _ = ‖(S s) ^ m‖ ^ (k / m) := mul_one _
          _ ≤ (3 / 4 : ℝ) ^ (k / m) := pow_le_pow_left₀ (norm_nonneg _) (hSm_U s hs) _
      have h2 : (3 / 4 : ℝ) ^ (k / m) ≤ (4 / 3 : ℝ) * q ^ k := by
        rw [← hqm, ← pow_mul]
        have hle_exp : k ≤ m * (k / m) + m := by
          have := Nat.mod_lt k (by omega : 0 < m)
          omega
        have hqpow : q ^ (m * (k / m) + m) ≤ q ^ k :=
          pow_le_pow_of_le_one hq_pos.le hq_lt1.le hle_exp
        rw [pow_add, hqm] at hqpow
        linarith
      exact h1.trans h2
    have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
    have hq2_lt1 : q ^ 2 < 1 := by nlinarith
    -- Step A: `HasDerivAt f (g t₀ * H) t₀` via `hasDerivAt_tsum_of_isPreconnected`.
    have hf_deriv : HasDerivAt f (g t₀ * H) t₀ := by
      let fg : ℕ → ℝ → (X →L[ℂ] X) := fun n s => arcsinCoeff n • (S s) ^ (2 * n + 1)
      let fg' : ℕ → ℝ → (X →L[ℂ] X) := fun n s =>
        arcsinDerivCoeff n • ((S s) ^ (2 * n) * (C s * H))
      let uf : ℕ → ℝ := fun n => ((4 / 3 : ℝ) * ‖H‖) * (q ^ 2) ^ n
      have huf : Summable uf :=
        (summable_geometric_of_lt_one hq2_nn hq2_lt1).mul_left _
      have hfg_d : ∀ n s, s ∈ U → HasDerivAt (fg n) (fg' n s) s := by
        intro n s _
        have h1 := (hasDerivAt_opSin_smul_pow H s (2 * n)).const_smul (arcsinCoeff n)
        convert h1 using 1
        dsimp [fg', arcsinCoeff]
        rw [smul_smul]
        congr 1
        have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hne]
      have hfg'_bd : ∀ n s, s ∈ U → ‖fg' n s‖ ≤ uf n := by
        intro n s hs
        dsimp [fg', uf]
        rw [norm_smul, Real.norm_of_nonneg (arcsinDerivCoeff_pos n).le]
        have hCH : ‖C s * H‖ ≤ ‖H‖ := calc
          ‖C s * H‖ ≤ ‖C s‖ * ‖H‖ := norm_mul_le _ _
          _ ≤ 1 * ‖H‖ := mul_le_mul_of_nonneg_right (hC_le s) (norm_nonneg H)
          _ = ‖H‖ := one_mul _
        calc arcsinDerivCoeff n * ‖(S s) ^ (2 * n) * (C s * H)‖
            ≤ 1 * (‖(S s) ^ (2 * n)‖ * ‖C s * H‖) :=
              mul_le_mul (arcsinDerivCoeff_le_one n) (norm_mul_le _ _) (norm_nonneg _) zero_le_one
          _ ≤ ((4 / 3 : ℝ) * q ^ (2 * n)) * ‖H‖ := by
              rw [one_mul]
              exact mul_le_mul (hSk_U s hs (2 * n)) hCH (norm_nonneg _) (by positivity)
          _ = ((4 / 3 : ℝ) * ‖H‖) * (q ^ 2) ^ n := by rw [pow_mul]; ring
      have hfg0 : Summable (fun n => fg n t₀) := by
        refine Summable.of_norm_bounded (g := fun n => (4 / 3 : ℝ) * (q ^ 2) ^ n)
          ((summable_geometric_of_lt_one hq2_nn hq2_lt1).mul_left _) fun n => ?_
        dsimp [fg]
        rw [norm_smul, Real.norm_of_nonneg (arcsinCoeff_pos n).le]
        have hpow : ‖(S t₀) ^ (2 * n + 1)‖ ≤ (4 / 3 : ℝ) * (q ^ 2) ^ n := by
          calc ‖(S t₀) ^ (2 * n + 1)‖ ≤ (4 / 3 : ℝ) * q ^ (2 * n + 1) := hSk_U t₀ ht₀_U _
            _ = (4 / 3 : ℝ) * ((q ^ 2) ^ n * q) := by rw [pow_succ, pow_mul]
            _ ≤ (4 / 3 : ℝ) * ((q ^ 2) ^ n * 1) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hq_lt1.le (by positivity)) (by positivity)
            _ = (4 / 3 : ℝ) * (q ^ 2) ^ n := by ring
        calc arcsinCoeff n * ‖(S t₀) ^ (2 * n + 1)‖ ≤ 1 * ((4 / 3 : ℝ) * (q ^ 2) ^ n) :=
              mul_le_mul (arcsinCoeff_le_one n) hpow (norm_nonneg _) zero_le_one
          _ = (4 / 3 : ℝ) * (q ^ 2) ^ n := one_mul _
      have hres := hasDerivAt_tsum_of_isPreconnected huf isOpen_Ioo isPreconnected_Ioo
        hfg_d hfg'_bd ht₀_U hfg0 ht₀_U
      have hsum_A : Summable (fun n : ℕ => arcsinDerivCoeff n • (S t₀) ^ (2 * n)) := by
        refine Summable.of_norm_bounded (g := fun n => (4 / 3 : ℝ) * (q ^ 2) ^ n)
          ((summable_geometric_of_lt_one hq2_nn hq2_lt1).mul_left _) fun n => ?_
        rw [norm_smul, Real.norm_of_nonneg (arcsinDerivCoeff_pos n).le]
        calc arcsinDerivCoeff n * ‖(S t₀) ^ (2 * n)‖
            ≤ 1 * ((4 / 3 : ℝ) * q ^ (2 * n)) :=
              mul_le_mul (arcsinDerivCoeff_le_one n) (hSk_U t₀ ht₀_U (2 * n))
                (norm_nonneg _) zero_le_one
          _ = (4 / 3 : ℝ) * (q ^ 2) ^ n := by rw [one_mul, pow_mul]
      have hderiv_eq : (∑' n : ℕ, fg' n t₀) = g t₀ * H := by
        have h1 := (hsum_A.hasSum.mul_right (C t₀ * H)).tsum_eq
        dsimp [g, A_op]
        rw [mul_assoc, ← h1]
        refine tsum_congr fun n => ?_
        dsimp [fg']
        rw [smul_mul_assoc]
      rw [hderiv_eq] at hres
      exact hres
    -- Step B: `HasDerivAt A_op A_op' t₀` and `HasDerivAt g g' t₀` with `Commute (g t₀) g'`.
    let ag : ℕ → ℝ → (X →L[ℂ] X) := fun n s => arcsinDerivCoeff n • (S s) ^ (2 * n)
    let ag' : ℕ → ℝ → (X →L[ℂ] X) := fun n s =>
      if n = 0 then 0
      else (2 * (n : ℝ) * arcsinDerivCoeff n) • ((S s) ^ (2 * n - 1) * (C s * H))
    let ua : ℕ → ℝ := fun n => (2 * (n : ℝ)) * ((4 / 3 : ℝ) * q⁻¹ * ‖H‖) * (q ^ 2) ^ n
    have hua : Summable ua := by
      have h1 := (summable_nat_mul_pow hq2_nn hq2_lt1).mul_left (2 * ((4 / 3 : ℝ) * q⁻¹ * ‖H‖))
      exact h1.congr fun n => by dsimp [ua]; ring
    have hag_d : ∀ n s, s ∈ U → HasDerivAt (ag n) (ag' n s) s := by
      intro n s _
      cases n with
      | zero =>
        simp only [ag, ag', ite_true, mul_zero, pow_zero]
        exact hasDerivAt_const s (arcsinDerivCoeff 0 • (1 : X →L[ℂ] X))
      | succ k =>
        simp only [ag, ag', Nat.succ_ne_zero, ite_false]
        have h1 := (hasDerivAt_opSin_smul_pow H s (2 * k + 1)).const_smul (arcsinDerivCoeff (k + 1))
        convert h1 using 1
        rw [smul_smul, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
        congr 1; push_cast; ring
    have hag'_bd : ∀ n s, s ∈ U → ‖ag' n s‖ ≤ ua n := by
      intro n s hs
      cases n with
      | zero => simp [ag', ua]
      | succ k =>
        simp only [ag', Nat.succ_ne_zero, ite_false, ua]
        have hcoeff_nn : 0 ≤ 2 * ((k + 1 : ℕ) : ℝ) * arcsinDerivCoeff (k + 1) :=
          mul_nonneg (by positivity) (arcsinDerivCoeff_pos (k + 1)).le
        rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
        have hCH : ‖C s * H‖ ≤ ‖H‖ := calc
          ‖C s * H‖ ≤ ‖C s‖ * ‖H‖ := norm_mul_le _ _
          _ ≤ 1 * ‖H‖ := mul_le_mul_of_nonneg_right (hC_le s) (norm_nonneg H)
          _ = ‖H‖ := one_mul _
        have hpow : ‖(S s) ^ (2 * (k + 1) - 1)‖ ≤ (4 / 3 : ℝ) * q⁻¹ * (q ^ 2) ^ (k + 1) := by
          calc ‖(S s) ^ (2 * (k + 1) - 1)‖
              ≤ (4 / 3 : ℝ) * q ^ (2 * (k + 1) - 1) := hSk_U s hs _
            _ = (4 / 3 : ℝ) * q⁻¹ * (q ^ 2) ^ (k + 1) := by
                rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
                conv_rhs =>
                  rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
                have hq_cancel : q⁻¹ * (q ^ (2 * k + 1) * q) = q ^ (2 * k + 1) := by
                  rw [mul_comm (q ^ (2 * k + 1)), ← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
                rw [mul_assoc, hq_cancel]
        have hcoeff : 2 * ((k + 1 : ℕ) : ℝ) * arcsinDerivCoeff (k + 1) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
          nlinarith [arcsinDerivCoeff_le_one (k + 1)]
        calc (2 * ((k + 1 : ℕ) : ℝ) * arcsinDerivCoeff (k + 1)) *
                ‖(S s) ^ (2 * (k + 1) - 1) * (C s * H)‖
            ≤ (2 * ((k + 1 : ℕ) : ℝ)) * (‖(S s) ^ (2 * (k + 1) - 1)‖ * ‖C s * H‖) :=
              mul_le_mul hcoeff (norm_mul_le _ _) (norm_nonneg _) (by positivity)
          _ ≤ (2 * ((k + 1 : ℕ) : ℝ)) * (((4 / 3 : ℝ) * q⁻¹ * (q ^ 2) ^ (k + 1)) * ‖H‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hpow hCH (norm_nonneg _) (by positivity))
                (by positivity)
          _ = 2 * ((k + 1 : ℕ) : ℝ) * ((4 / 3 : ℝ) * q⁻¹ * ‖H‖) * (q ^ 2) ^ (k + 1) := by ring
    have hag_summ : ∀ s ∈ U, Summable (fun n => ‖ag n s‖) := fun s hs => by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        ((summable_geometric_of_lt_one hq2_nn hq2_lt1).mul_left (4 / 3 : ℝ))
      dsimp [ag]
      rw [norm_smul, Real.norm_of_nonneg (arcsinDerivCoeff_pos n).le]
      calc arcsinDerivCoeff n * ‖(S s) ^ (2 * n)‖
          ≤ 1 * ((4 / 3 : ℝ) * q ^ (2 * n)) :=
            mul_le_mul (arcsinDerivCoeff_le_one n) (hSk_U s hs (2 * n))
              (norm_nonneg _) zero_le_one
        _ = (4 / 3 : ℝ) * (q ^ 2) ^ n := by rw [one_mul, pow_mul]
    have hA_d : HasDerivAt A_op (∑' n, ag' n t₀) t₀ :=
      hasDerivAt_tsum_of_isPreconnected hua isOpen_Ioo isPreconnected_Ioo
        hag_d hag'_bd ht₀_U (hag_summ t₀ ht₀_U).of_norm ht₀_U
    set A' : X →L[ℂ] X := ∑' n, ag' n t₀
    set g' : X →L[ℂ] X := A' * C t₀ + A_op t₀ * (-(S t₀ * H))
    have hg_d : HasDerivAt g g' t₀ := hA_d.mul (hasDerivAt_opCos_smul H t₀)
    -- Step C: `g s * g s = 1` for every `s ∈ U`!
    have hg_sq_U : ∀ s ∈ U, g s * g s = 1 := by
      intro s hs
      have hs_A : Summable (fun n => ‖ag n s‖) := hag_summ s hs
      have hcomm_AC : Commute (A_op s) (C s) :=
        commute_tsum_left hs_A.of_norm fun n =>
          (((commute_opCos_opSin ((s : ℂ) • H)).symm.pow_left (2 * n)).smul_left _)
      have hC_sq : C s * C s = 1 - (S s) ^ 2 := by
        have h1 := opCos_sq_add_opSin_sq ((s : ℂ) • H)
        change C s * C s + S s * S s = 1 at h1
        rw [sq]
        exact eq_sub_of_add_eq h1
      have hA_sq : A_op s * A_op s = ∑' n : ℕ, ((S s) ^ 2) ^ n := by
        have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs_A hs_A
        change A_op s * A_op s = _ at hprod
        rw [hprod]
        refine tsum_congr fun n => ?_
        have hsum_one : ∑ ij ∈ Finset.antidiagonal n,
            arcsinDerivCoeff ij.1 * arcsinDerivCoeff ij.2 = 1 :=
          sum_antidiagonal_arcsinDerivCoeff n
        calc (∑ ij ∈ Finset.antidiagonal n,
                (arcsinDerivCoeff ij.1 • (S s) ^ (2 * ij.1)) *
                  (arcsinDerivCoeff ij.2 • (S s) ^ (2 * ij.2)))
            = ∑ ij ∈ Finset.antidiagonal n,
                (arcsinDerivCoeff ij.1 * arcsinDerivCoeff ij.2) • ((S s) ^ 2) ^ n := by
              refine Finset.sum_congr rfl fun ij hij => ?_
              have hsum_ij : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
              rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add,
                show 2 * ij.1 + 2 * ij.2 = 2 * n by omega, pow_mul]
          _ = (∑ ij ∈ Finset.antidiagonal n,
                arcsinDerivCoeff ij.1 * arcsinDerivCoeff ij.2) • ((S s) ^ 2) ^ n := by
              rw [Finset.sum_smul]
          _ = ((S s) ^ 2) ^ n := by rw [hsum_one, one_smul]
      have hs_S2 : Summable (fun n : ℕ => ((S s) ^ 2) ^ n) := by
        refine Summable.of_norm_bounded (g := fun n => (4 / 3 : ℝ) * (q ^ 2) ^ n)
          ((summable_geometric_of_lt_one hq2_nn hq2_lt1).mul_left _) fun n => ?_
        rw [← pow_mul, ← pow_mul]
        exact hSk_U s hs (2 * n)
      calc g s * g s = (A_op s * A_op s) * (C s * C s) := by
            dsimp [g]; rw [mul_assoc, ← mul_assoc (C s), hcomm_AC.symm.eq, mul_assoc, ← mul_assoc]
        _ = (∑' n : ℕ, ((S s) ^ 2) ^ n) * (1 - (S s) ^ 2) := by rw [hA_sq, hC_sq]
        _ = (∑' n : ℕ, ((S s) ^ 2) ^ n) - (∑' n : ℕ, ((S s) ^ 2) ^ n) * (S s) ^ 2 := by
            rw [mul_sub, mul_one]
        _ = (∑' n : ℕ, ((S s) ^ 2) ^ n) - ∑' n : ℕ, ((S s) ^ 2) ^ (n + 1) := by
            rw [← (hs_S2.hasSum.mul_right ((S s) ^ 2)).tsum_eq]
            exact congrArg _ (tsum_congr fun n => (pow_succ ((S s) ^ 2) n).symm)
        _ = 1 := by
            rw [hs_S2.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]
    -- Step D: Differentiate `g * g = 1` at `t₀`, use `Commute (g t₀) g'`, conclude `g' = 0`.
    have hcomm_gg' : Commute (g t₀) g' := by
      have hs_At0 : Summable (fun n => ag n t₀) := (hag_summ t₀ ht₀_U).of_norm
      have hs_A't0 : Summable (fun n => ag' n t₀) :=
        Summable.of_norm_bounded hua fun n => hag'_bd n t₀ ht₀_U
      have hcomm_SC : Commute (S t₀) (C t₀) := (commute_opCos_opSin _).symm
      have hcomm_AS : Commute (A_op t₀) (S t₀) :=
        commute_tsum_left hs_At0 fun n => ((Commute.refl (S t₀)).pow_left (2 * n)).smul_left _
      have hcomm_AC : Commute (A_op t₀) (C t₀) :=
        commute_tsum_left hs_At0 fun n => (hcomm_SC.pow_left (2 * n)).smul_left _
      have hcomm_AH : Commute (A_op t₀) H :=
        commute_tsum_left hs_At0 fun n => ((hcomm_SH t₀).pow_left (2 * n)).smul_left _
      have hcomm_A'S : Commute A' (S t₀) :=
        commute_tsum_left hs_A't0 fun n => by
          dsimp [ag']
          split_ifs
          · exact Commute.zero_left _
          · exact (((Commute.refl _).pow_left _).mul_left
              (hcomm_SC.symm.mul_left (hcomm_SH t₀).symm)).smul_left _
      have hcomm_A'C : Commute A' (C t₀) :=
        commute_tsum_left hs_A't0 fun n => by
          dsimp [ag']
          split_ifs
          · exact Commute.zero_left _
          · exact ((hcomm_SC.pow_left _).mul_left
              ((Commute.refl _).mul_left (hcomm_CH t₀).symm)).smul_left _
      have hcomm_A'A : Commute (A_op t₀) A' :=
        commute_tsum_left hs_At0 fun n => (hcomm_A'S.symm.pow_left (2 * n)).smul_left _
      have hcomm_gA' : Commute (g t₀) A' := hcomm_A'A.mul_left hcomm_A'C.symm
      have hcomm_gC : Commute (g t₀) (C t₀) := hcomm_AC.mul_left (Commute.refl _)
      have hcomm_gA : Commute (g t₀) (A_op t₀) := (Commute.refl _).mul_left hcomm_AC.symm
      have hcomm_gS : Commute (g t₀) (S t₀) := hcomm_AS.mul_left hcomm_SC.symm
      have hcomm_gH : Commute (g t₀) H := hcomm_AH.mul_left (hcomm_CH t₀)
      exact (hcomm_gA'.mul_right hcomm_gC).add_right
        (hcomm_gA.mul_right (hcomm_gS.mul_right hcomm_gH).neg_right)
    have hsq_deriv1 : HasDerivAt (fun s => g s * g s) (g' * g t₀ + g t₀ * g') t₀ :=
      hg_d.mul hg_d
    have hsq_deriv2 : HasDerivAt (fun s => g s * g s) 0 t₀ := by
      refine (hasDerivAt_const t₀ (1 : X →L[ℂ] X)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht₀_U] with s hs
      exact hg_sq_U s hs
    have hzero : g' * g t₀ + g t₀ * g' = 0 := hsq_deriv1.unique hsq_deriv2
    have h2 : (2 : ℂ) • (g t₀ * g') = 0 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      calc g t₀ * g' + g t₀ * g' = g' * g t₀ + g t₀ * g' := by rw [hcomm_gg'.eq]
        _ = 0 := hzero
    have hgg'0 : g t₀ * g' = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hg'0 : g' = 0 := by
      calc g' = (g t₀ * g t₀) * g' := by rw [hg_sq_U t₀ ht₀_U, one_mul]
        _ = g t₀ * (g t₀ * g') := mul_assoc _ _ _
        _ = 0 := by rw [hgg'0, mul_zero]
    rw [hg'0] at hg_d
    exact ⟨hf_deriv, hg_d⟩
  -- Deduce `g t = g 0 = 1` on `[0, 1]`.
  have hg0 : g 0 = 1 := by
    have hS0 : S 0 = 0 := by simp [S, opSin_zero]
    have hC0 : C 0 = 1 := by simp [C, opCos_zero]
    have hA0 : A_op 0 = 1 := by
      dsimp [A_op]
      rw [hS0, tsum_eq_single 0 fun n hn => by simp [zero_pow (by omega : 2 * n ≠ 0)]]
      simp [arcsinDerivCoeff]
    simp [g, hA0, hC0]
  have hg_eq1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = 1 := fun t ht => by
    have heq := eq_of_hasDerivAt_zero_Icc ht.1 fun s hs =>
      (hlocal s ⟨hs.1, hs.2.trans ht.2⟩).2
    rw [heq, hg0]
  -- Deduce `f 1 = H` from `HasDerivAt (fun t => f t - t • H) 0 t` on `[0, 1]`.
  have hf_sub_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => f s - s • H) 0 t := by
    intro t ht
    have h1 := (hlocal t ht).1
    rw [hg_eq1 t ht, one_mul] at h1
    have h2 : HasDerivAt (fun s : ℝ => s • H) H t := by
      simpa using (hasDerivAt_id t).smul_const H
    have hsub := h1.sub h2
    rw [sub_self] at hsub
    exact hsub
  have hf1_eq := eq_of_hasDerivAt_zero_Icc zero_le_one hf_sub_deriv
  have hf0 : f 0 = 0 := by
    have hS0 : S 0 = 0 := by simp [S, opSin_zero]
    simp [f, hS0]
  have hH_eq_f1 : H = f 1 := by
    simp only [hf0, one_smul, zero_smul, sub_self] at hf1_eq
    exact (sub_eq_zero.mp hf1_eq).symm
  -- Finally bound `‖H‖ = ‖f 1‖ ≤ ∑' n, arcsinCoeff n ≤ π / 2`.
  obtain ⟨hs_c, htsum_c⟩ := summable_and_tsum_arcsinCoeff_le
  have hterm : ∀ n : ℕ, ‖arcsinCoeff n • (S 1) ^ (2 * n + 1)‖ ≤ arcsinCoeff n := fun n => by
    rw [norm_smul, Real.norm_of_nonneg (arcsinCoeff_pos n).le]
    have hpow : ‖(S 1) ^ (2 * n + 1)‖ ≤ 1 := calc
      ‖(S 1) ^ (2 * n + 1)‖ ≤ ‖S 1‖ ^ (2 * n + 1) := norm_pow_le' _ (by omega)
      _ ≤ 1 ^ (2 * n + 1) := pow_le_pow_left₀ (norm_nonneg _) (hS_le 1) _
      _ = 1 := one_pow _
    nlinarith [arcsinCoeff_pos n]
  have hs_norm : Summable (fun n : ℕ => ‖arcsinCoeff n • (S 1) ^ (2 * n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs_c
  calc ‖H‖ = ‖f 1‖ := by rw [hH_eq_f1]
    _ ≤ ∑' n : ℕ, ‖arcsinCoeff n • (S 1) ^ (2 * n + 1)‖ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' n : ℕ, arcsinCoeff n := hs_norm.tsum_le_tsum hterm hs_c
    _ ≤ Real.pi / 2 := htsum_c

end Block4

/-! ## 6. Main Theorem: Pure-Kernel Proof of `SinclairSpectralRadius` (`C5`) -/

section MainTheorem

/-- Pure-kernel proof of Sinclair's theorem (1971, *Proc. Amer. Math. Soc.* **28**, Thm. 1):
for every Hermitian operator `H` on a complex Banach space `X` (`exp(i t H)` is an isometry
for every `t : ℝ`), `spectralRadius ℂ H = (‖H‖₊ : ENNReal)`. -/
theorem sinclairSpectralRadius_pure : SinclairSpectralRadius.{u} := by
  intro X _ _ _ H hH
  by_cases hsub : Subsingleton X
  · have hH0 : H = 0 := ContinuousLinearMap.ext fun x => Subsingleton.elim _ _
    subst hH0
    simp
  have : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
  refine le_antisymm (spectralRadius_le_nnnorm H) ?_
  by_contra hlt
  push Not at hlt
  have hne_top : spectralRadius ℂ H ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
  have hH_pos : 0 < ‖H‖ := by
    by_contra h0
    push Not at h0
    have hH0 : ‖H‖ = 0 := le_antisymm h0 (norm_nonneg H)
    have hnn0 : ‖H‖₊ = 0 := NNReal.eq hH0
    rw [hnn0, ENNReal.coe_zero] at hlt
    exact not_lt_zero hlt
  set r₀ : ℝ := (spectralRadius ℂ H).toReal
  have hr₀_lt : r₀ < ‖H‖ := by
    have h1 : ENNReal.ofReal r₀ < ENNReal.ofReal ‖H‖ := by
      rw [ENNReal.ofReal_toReal hne_top, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg H)]
      exact hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hH_pos).mp h1
  set r : ℝ := (r₀ + ‖H‖) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [ENNReal.toReal_nonneg (a := spectralRadius ℂ H)]
  have hr₀_lt_r : r₀ < r := by dsimp [r]; linarith
  have hr_lt_H : r < ‖H‖ := by dsimp [r]; linarith
  set α : ℝ := (Real.pi / 2) / r
  have hα_pos : 0 < α := div_pos (by positivity) hr_pos
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  set H₁ : X →L[ℂ] X := (α : ℂ) • H
  have hH₁ : ∀ (t : ℝ) (x : X), ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H₁) x‖ = ‖x‖ := by
    intro t x
    have hsm : ((t : ℂ) * Complex.I) • H₁ = (((t * α : ℝ) : ℂ) * Complex.I) • H := by
      change ((t : ℂ) * Complex.I) • ((α : ℂ) • H) = _
      rw [smul_smul, Complex.ofReal_mul]; congr 1; ring
    rw [hsm]
    exact hH (t * α) x
  have hrH₁ : spectralRadius ℂ H₁ < ENNReal.ofReal (Real.pi / 2) := by
    set ρ_nn : ℝ≥0 := ⟨Real.pi / 2, by positivity⟩
    have hlt_nn : spectralRadius ℂ H₁ < (ρ_nn : ENNReal) := by
      refine spectrum.spectralRadius_lt_of_forall_lt H₁ fun μ hμ => ?_
      have hmemH : (α : ℂ)⁻¹ * μ ∈ spectrum ℂ H := by
        intro hu
        apply hμ
        have hfac : algebraMap ℂ (X →L[ℂ] X) μ - H₁ =
            ((α : ℂ) • (1 : X →L[ℂ] X)) *
              (algebraMap ℂ (X →L[ℂ] X) ((α : ℂ)⁻¹ * μ) - H) := by
          change algebraMap ℂ (X →L[ℂ] X) μ - (α : ℂ) • H = _
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul, smul_sub, smul_smul, mul_inv_cancel_left₀ hα_ne]
        have hsc : IsUnit ((α : ℂ) • (1 : X →L[ℂ] X)) :=
          ⟨⟨(α : ℂ) • 1, (α : ℂ)⁻¹ • 1,
            by rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_inv_cancel₀ hα_ne, one_smul],
            by rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]⟩,
            rfl⟩
        change IsUnit (algebraMap ℂ (X →L[ℂ] X) μ - H₁)
        rw [hfac]
        exact hsc.mul hu
      have hle_r₀ : ‖(α : ℂ)⁻¹ * μ‖ ≤ r₀ := by
        have hle_enn : (‖(α : ℂ)⁻¹ * μ‖₊ : ENNReal) ≤ spectralRadius ℂ H := by
          rw [spectralRadius_eq_of_unital]
          exact le_iSup₂_of_le ((α : ℂ)⁻¹ * μ) hmemH (by simp)
        have h1 := ENNReal.toReal_mono hne_top hle_enn
        simpa [r₀] using h1
      have hμ_lt : ‖μ‖ < Real.pi / 2 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at hle_r₀
        have hμ_le : ‖μ‖ ≤ α * r₀ := by
          have := mul_le_mul_of_nonneg_left hle_r₀ hα_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] at this
        have hαr : α * r = Real.pi / 2 := div_mul_cancel₀ _ hr_pos.ne'
        have hlt_ar : α * r₀ < α * r := mul_lt_mul_of_pos_left hr₀_lt_r hα_pos
        linarith
      exact_mod_cast hμ_lt
    have hρ_eq : (ρ_nn : ENNReal) = ENNReal.ofReal (Real.pi / 2) :=
      (ENNReal.ofReal_eq_coe_nnreal (by positivity : (0 : ℝ) ≤ Real.pi / 2)).symm
    rwa [hρ_eq] at hlt_nn
  have hnormH₁ : ‖H₁‖ ≤ Real.pi / 2 := norm_le_pi_div_two_of_spectralRadius_lt hH₁ hrH₁
  have hnorm_eq : ‖H₁‖ = α * ‖H‖ := by
    dsimp [H₁]; rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
  rw [hnorm_eq] at hnormH₁
  have hαr : α * r = Real.pi / 2 := div_mul_cancel₀ _ hr_pos.ne'
  have hlt_aH : α * r < α * ‖H‖ := mul_lt_mul_of_pos_left hr_lt_H hα_pos
  linarith

end MainTheorem

end MicrotransitiveBanachSpacesAreHilbert.Problem15

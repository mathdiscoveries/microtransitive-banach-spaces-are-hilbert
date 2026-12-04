/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Tactic

/-!
# Pure-Kernel Proof of `PaleyWienerBoundedGroupIdentity` (`C11a`)

Proves `paleyWienerBoundedGroupIdentity_pure : PaleyWienerBoundedGroupIdentity.{u}` in
pure-kernel Lean 4 using zero external citations, zero Fourier-inversion library imports, and
zero distribution theory:

1. By Hahn–Banach (`exists_dual_vector`), proving `bochnerGroupConv K f x = x` reduces to
   showing `∫ t, f t * φ (exp (t • K) x) = φ x` for every `φ : StrongDual ℝ W`.
2. Define the entire exponential-type extension
   `G(z) := ∑' n, ((n! : ℂ)⁻¹ * z^n) * (φ ((K^n) x) : ℂ)`.
   A direct triangle-vs-square double-sum identity gives the shift formula
   `G(z + w) = ∑' k, ((k! : ℂ)⁻¹ * w^k) * ∑' j, ((j! : ℂ)⁻¹ * z^j) * (φ ((K^(j+k)) x) : ℂ)`,
   which simultaneously proves:
   - `Differentiable ℂ G`,
   - `G (t : ℂ) = (φ (exp (t • K) x) : ℂ)` on `ℝ`, and
   - `‖G (t + y * I)‖ ≤ (‖φ‖ * ‖x‖) * Real.exp (‖K‖ * |y|)` uniformly in `t, y : ℝ` (using
     `IsExpSkewHermitian K`).
3. A single Gaussian-decay contour-shift lemma (via `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`
   on `[-A, A] × [0, y]` as `A → ∞`) yields both:
   - the Gaussian Fourier transform `∫ ω, exp(-σ ω² + i u ω) = √(π / σ) * exp(-u² / (4 σ))`, and
   - for `h_ε(s) := G(s) * exp(-ε s²)` and `ĥ_ε(ω) := ∫ s, exp(-i ω s) * h_ε(s)`, the exponential
     tail bound `‖ĥ_ε(ω)‖ ≤ C * √(π / ε) * exp(-(|ω| - ‖K‖)² / (4 ε))` for `|ω| > ‖K‖`.
4. For fixed `ε > 0`, Gaussian mollification `σ_m = 1 / (m + 1) → 0⁺` via Fubini
   (`MeasureTheory.integral_integral_swap`) and dominated convergence establishes the exact
   Parseval identities
   `∫ t, (f t : ℂ) * h_ε(t) = (2 π)⁻¹ * ∫ ω, fourierReal f ω * ĥ_ε(ω)` and
   `G(0) = (2 π)⁻¹ * ∫ ω, ĥ_ε(ω)`.
5. Subtracting cancels `|ω| ≤ ‖K‖ + δ` (where `fourierReal f ω = 1`), leaving only the tail
   `|ω| > ‖K‖ + δ`, which vanishes as `ε_n = 1 / (n + 1) → 0⁺`. Dominated convergence on the
   left-hand side then gives `∫ t, (f t : ℂ) * G(t) = G(0)`, whose real part finishes the proof.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology MeasureTheory
open scoped Real

universe u

/-! ## 0. Small Complex-Real and Sequence Helpers -/

section Helpers

private theorem re_ofReal_add_mul_I (a b : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem re_neg_ofReal_mul_sq (r x : ℝ) :
    (-(r : ℂ) * (x : ℂ) ^ 2).re = -r * x ^ 2 := by
  have h : -(r : ℂ) * (x : ℂ) ^ 2 = ((-r * x ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.ofReal_re]

private theorem re_neg_ofReal_mul_sq_add_I (r x y : ℝ) :
    (-(r : ℂ) * (x : ℂ) ^ 2 + Complex.I * (x : ℂ) * (y : ℂ)).re = -r * x ^ 2 := by
  have h : -(r : ℂ) * (x : ℂ) ^ 2 + Complex.I * (x : ℂ) * (y : ℂ) =
      ((-r * x ^ 2 : ℝ) : ℂ) + ((x * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, re_ofReal_add_mul_I]

private theorem norm_cexp_I_mul_real (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  have h : Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem norm_cexp_neg_I_mul_real (a b : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  have h : -Complex.I * (a : ℂ) * (b : ℂ) = ((-a * b : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private noncomputable def invSucc (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹

private theorem invSucc_pos (m : ℕ) : 0 < invSucc m := by dsimp [invSucc]; positivity

private theorem invSucc_le_one (m : ℕ) : invSucc m ≤ 1 := by
  dsimp [invSucc]
  rw [inv_le_one₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem tendsto_invSucc : Tendsto invSucc atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.congr fun m => by dsimp [invSucc]; rw [one_div]

private theorem tendsto_sqrt_invSucc :
    Tendsto (fun m : ℕ => Real.sqrt (invSucc m)) atTop (nhds 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp tendsto_invSucc
  simpa only [Function.comp_def, Real.sqrt_zero] using h

private theorem tendsto_cexp_neg_invSucc_mul (c : ℂ) :
    Tendsto (fun m : ℕ => Complex.exp (-(invSucc m : ℂ) * c)) atTop (nhds 1) := by
  have h1 : Tendsto (fun m : ℕ => (invSucc m : ℂ)) atTop (nhds 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_invSucc
    simpa only [Function.comp_def, Complex.ofReal_zero] using h
  have h2 : Tendsto (fun m : ℕ => -(invSucc m : ℂ) * c) atTop (nhds 0) := by
    simpa only [neg_zero, zero_mul] using h1.neg.mul_const c
  have h3 := (Complex.continuous_exp.tendsto 0).comp h2
  simpa only [Function.comp_def, Complex.exp_zero] using h3

end Helpers

/-! ## 1. Elementary Double-Sum Identity and Entire Exponential-Type Extension -/

section EntireExtension

/-- Triangle-vs-square double-sum reordering for doubly dominated complex series. -/
private theorem tsum_antidiagonal_eq_tsum_tsum
    {F : ℕ → ℕ → ℂ} {a b : ℕ → ℝ}
    (ha_nn : ∀ j, 0 ≤ a j) (hb_nn : ∀ k, 0 ≤ b k)
    (ha : Summable a) (hb : Summable b)
    (hF : ∀ j k, ‖F j k‖ ≤ a j * b k) :
    (∑' n : ℕ, ∑ ij ∈ Finset.antidiagonal n, F ij.1 ij.2) =
      ∑' k : ℕ, ∑' j : ℕ, F j k := by
  -- Summability of each row, of row sums, and of antidiagonal sums.
  have hrow_norm : ∀ k : ℕ, Summable (fun j : ℕ => ‖F j k‖) := fun k =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hF j k) (ha.mul_right (b k))
  have hrow_le : ∀ k : ℕ, ‖∑' j : ℕ, F j k‖ ≤ (∑' j : ℕ, a j) * b k := fun k => by
    calc ‖∑' j : ℕ, F j k‖
        ≤ ∑' j : ℕ, ‖F j k‖ := norm_tsum_le_tsum_norm (hrow_norm k)
      _ ≤ ∑' j : ℕ, a j * b k := (hrow_norm k).tsum_le_tsum (fun j => hF j k) (ha.mul_right (b k))
      _ = (∑' j : ℕ, a j) * b k := tsum_mul_right
  have houter : Summable (fun k : ℕ => ∑' j : ℕ, F j k) :=
    Summable.of_norm_bounded (hb.mul_left (∑' j : ℕ, a j)) hrow_le
  have hanti_norm : Summable (fun n : ℕ => ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2) := by
    refine summable_of_sum_range_le (c := (∑' j, a j) * (∑' k, b k))
      (fun n => Finset.sum_nonneg fun (ij : ℕ × ℕ) _ => mul_nonneg (ha_nn ij.1) (hb_nn ij.2))
      fun N => ?_
    have hsub : ∑ n ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2 ≤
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
        ≤ ∑ ij ∈ Finset.range N ×ˢ Finset.range N, a ij.1 * b ij.2 := hsub
      _ = (∑ j ∈ Finset.range N, a j) * (∑ k ∈ Finset.range N, b k) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
      _ ≤ (∑' j, a j) * (∑' k, b k) :=
          mul_le_mul (ha.sum_le_tsum _ fun _ _ => ha_nn _)
            (hb.sum_le_tsum _ fun _ _ => hb_nn _)
            (Finset.sum_nonneg fun _ _ => hb_nn _) (tsum_nonneg ha_nn)
  have hanti : Summable (fun n : ℕ => ∑ ij ∈ Finset.antidiagonal n, F ij.1 ij.2) := by
    refine Summable.of_norm_bounded hanti_norm fun n => ?_
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ => hF ij.1 ij.2)
  -- Compare `S_R N = ∑ k < N, ∑' j, F j k` against `S_L (2 * N) = ∑ n < 2 * N, ∑_{j+k=n} F j k`.
  have hL_tend : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range (2 * N), ∑ ij ∈ Finset.antidiagonal n, F ij.1 ij.2)
      atTop (nhds (∑' n : ℕ, ∑ ij ∈ Finset.antidiagonal n, F ij.1 ij.2)) :=
    hanti.hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun N => by dsimp only [id]; omega) tendsto_id)
  have hR_tend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ∑' j : ℕ, F j k)
      atTop (nhds (∑' k : ℕ, ∑' j : ℕ, F j k)) :=
    houter.hasSum.tendsto_sum_nat
  -- Show the difference tends to 0 using tails of `a` and `b`.
  have ha_tail : Tendsto (fun N : ℕ => ∑' j : ℕ, a (j + N)) atTop (nhds 0) := by
    have h1 := ha.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => (∑' j : ℕ, a j) - ∑ j ∈ Finset.range N, a j)
        atTop (nhds 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∑' j : ℕ, a j)).sub h1
    refine h2.congr fun N => ?_
    have hsp := ha.sum_add_tsum_nat_add N
    linarith
  have hb_tail : Tendsto (fun N : ℕ => ∑' k : ℕ, b (k + N)) atTop (nhds 0) := by
    have h1 := hb.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => (∑' k : ℕ, b k) - ∑ k ∈ Finset.range N, b k)
        atTop (nhds 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, b k)).sub h1
    refine h2.congr fun N => ?_
    have hsp := hb.sum_add_tsum_nat_add N
    linarith
  have hdiff_bound : ∀ N : ℕ,
      ‖(∑ k ∈ Finset.range N, ∑' j : ℕ, F j k) -
        (∑ n ∈ Finset.range (2 * N), ∑ ij ∈ Finset.antidiagonal n, F ij.1 ij.2)‖ ≤
      2 * (∑' k : ℕ, b k) * (∑' j : ℕ, a (j + N)) +
        (∑' j : ℕ, a j) * (∑' k : ℕ, b (k + N)) := by
    intro N
    set SQ : ℂ := ∑ ij ∈ Finset.range N ×ˢ Finset.range N, F ij.1 ij.2
    have h1 : ‖(∑ k ∈ Finset.range N, ∑' j : ℕ, F j k) - SQ‖ ≤
        (∑' k : ℕ, b k) * (∑' j : ℕ, a (j + N)) := by
      have hSQ_eq : SQ = ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, F j k := by
        dsimp [SQ]
        rw [Finset.sum_product_right]
      rw [hSQ_eq, ← Finset.sum_sub_distrib]
      calc ‖∑ k ∈ Finset.range N, ((∑' j : ℕ, F j k) - ∑ j ∈ Finset.range N, F j k)‖
          ≤ ∑ k ∈ Finset.range N, ‖(∑' j : ℕ, F j k) - ∑ j ∈ Finset.range N, F j k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, b k * (∑' j : ℕ, a (j + N)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hsp := (hrow_norm k).of_norm.sum_add_tsum_nat_add N
            have hrem : (∑' j : ℕ, F j k) - ∑ j ∈ Finset.range N, F j k =
                ∑' j : ℕ, F (j + N) k := by
              rw [← hsp, add_sub_cancel_left]
            rw [hrem]
            have hshift_norm : Summable (fun j : ℕ => ‖F (j + N) k‖) :=
              (hrow_norm k).comp_injective (add_left_injective N)
            have ha_shift : Summable (fun j : ℕ => a (j + N)) :=
              ha.comp_injective (add_left_injective N)
            calc ‖∑' j : ℕ, F (j + N) k‖
                ≤ ∑' j : ℕ, ‖F (j + N) k‖ := norm_tsum_le_tsum_norm hshift_norm
              _ ≤ ∑' j : ℕ, a (j + N) * b k :=
                  hshift_norm.tsum_le_tsum (fun j => hF (j + N) k) (ha_shift.mul_right (b k))
              _ = b k * (∑' j : ℕ, a (j + N)) := by rw [tsum_mul_right, mul_comm]
        _ = (∑ k ∈ Finset.range N, b k) * (∑' j : ℕ, a (j + N)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑' k : ℕ, b k) * (∑' j : ℕ, a (j + N)) :=
            mul_le_mul_of_nonneg_right (hb.sum_le_tsum _ fun _ _ => hb_nn _)
              (tsum_nonneg fun _ => ha_nn _)
    have h2 : ‖SQ - ∑ n ∈ Finset.range (2 * N), ∑ ij ∈ Finset.antidiagonal n, F ij.1 ij.2‖ ≤
        (∑' k : ℕ, b k) * (∑' j : ℕ, a (j + N)) +
          (∑' j : ℕ, a j) * (∑' k : ℕ, b (k + N)) := by
      let T : Finset (ℕ × ℕ) := (Finset.range (2 * N)).biUnion Finset.antidiagonal
      let S : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range N
      have hT_sum : ∑ n ∈ Finset.range (2 * N), ∑ ij ∈ Finset.antidiagonal n, F ij.1 ij.2 =
          ∑ ij ∈ T, F ij.1 ij.2 := by
        dsimp [T]
        rw [Finset.sum_biUnion]
        intro m _ n _ hmn
        rw [Function.onFun, Finset.disjoint_left]
        intro ij hm hn
        rw [Finset.mem_antidiagonal] at hm hn
        exact hmn (hm.symm.trans hn)
      have hS_sub_T : S ⊆ T := by
        intro ij hij
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
        dsimp [T]
        rw [Finset.mem_biUnion]
        exact ⟨ij.1 + ij.2, Finset.mem_range.mpr (by omega), Finset.mem_antidiagonal.mpr rfl⟩
      have hdiff_sum : SQ - ∑ ij ∈ T, F ij.1 ij.2 = -(∑ ij ∈ T \ S, F ij.1 ij.2) := by
        have hadd := Finset.sum_sdiff hS_sub_T (f := fun ij : ℕ × ℕ => F ij.1 ij.2)
        change ∑ ij ∈ S, F ij.1 ij.2 - ∑ ij ∈ T, F ij.1 ij.2 = _
        rw [← hadd]; abel
      rw [hT_sum, hdiff_sum, norm_neg]
      have hsub_union : T \ S ⊆
          (Finset.Ico N (2 * N) ×ˢ Finset.range (2 * N)) ∪
          (Finset.range (2 * N) ×ˢ Finset.Ico N (2 * N)) := by
        intro ij hij
        rw [Finset.mem_sdiff] at hij
        obtain ⟨hTmem, hSnot⟩ := hij
        dsimp [T] at hTmem
        rw [Finset.mem_biUnion] at hTmem
        obtain ⟨n, hn, hij_anti⟩ := hTmem
        rw [Finset.mem_range] at hn
        rw [Finset.mem_antidiagonal] at hij_anti
        dsimp [S] at hSnot
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hSnot
        rw [Finset.mem_union, Finset.mem_product, Finset.mem_product,
          Finset.mem_Ico, Finset.mem_range, Finset.mem_range, Finset.mem_Ico]
        omega
      have hpiece1 : ∑ ij ∈ Finset.Ico N (2 * N) ×ˢ Finset.range (2 * N), a ij.1 * b ij.2 ≤
          (∑' k : ℕ, b k) * (∑' j : ℕ, a (j + N)) := by
        rw [Finset.sum_product]
        have heq : ∑ j ∈ Finset.Ico N (2 * N), ∑ k ∈ Finset.range (2 * N), a j * b k =
            (∑ j ∈ Finset.Ico N (2 * N), a j) * (∑ k ∈ Finset.range (2 * N), b k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        rw [heq, mul_comm]
        have ha_ico : ∑ j ∈ Finset.Ico N (2 * N), a j ≤ ∑' j : ℕ, a (j + N) := by
          have hshift : ∑ j ∈ Finset.Ico N (2 * N), a j =
              ∑ j ∈ Finset.range N, a (j + N) := by
            have h1 : Finset.Ico N (2 * N) = (Finset.range N).map ⟨(· + N), add_left_injective N⟩ := by
              ext m
              simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
                Function.Embedding.coeFn_mk]
              constructor
              · intro hm; exact ⟨m - N, by omega, by omega⟩
              · rintro ⟨j, hj, rfl⟩; omega
            rw [h1, Finset.sum_map]
            rfl
          rw [hshift]
          exact (ha.comp_injective (add_left_injective N)).sum_le_tsum _ fun _ _ => ha_nn _
        exact mul_le_mul (hb.sum_le_tsum _ fun _ _ => hb_nn _) ha_ico
          (Finset.sum_nonneg fun _ _ => ha_nn _) (tsum_nonneg hb_nn)
      have hpiece2 : ∑ ij ∈ Finset.range (2 * N) ×ˢ Finset.Ico N (2 * N), a ij.1 * b ij.2 ≤
          (∑' j : ℕ, a j) * (∑' k : ℕ, b (k + N)) := by
        rw [Finset.sum_product]
        have heq : ∑ j ∈ Finset.range (2 * N), ∑ k ∈ Finset.Ico N (2 * N), a j * b k =
            (∑ j ∈ Finset.range (2 * N), a j) * (∑ k ∈ Finset.Ico N (2 * N), b k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        rw [heq]
        have hb_ico : ∑ k ∈ Finset.Ico N (2 * N), b k ≤ ∑' k : ℕ, b (k + N) := by
          have hshift : ∑ k ∈ Finset.Ico N (2 * N), b k =
              ∑ k ∈ Finset.range N, b (k + N) := by
            have h1 : Finset.Ico N (2 * N) = (Finset.range N).map ⟨(· + N), add_left_injective N⟩ := by
              ext m
              simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range,
                Function.Embedding.coeFn_mk]
              constructor
              · intro hm; exact ⟨m - N, by omega, by omega⟩
              · rintro ⟨k, hk, rfl⟩; omega
            rw [h1, Finset.sum_map]
            rfl
          rw [hshift]
          exact (hb.comp_injective (add_left_injective N)).sum_le_tsum _ fun _ _ => hb_nn _
        exact mul_le_mul (ha.sum_le_tsum _ fun _ _ => ha_nn _) hb_ico
          (Finset.sum_nonneg fun _ _ => hb_nn _) (tsum_nonneg ha_nn)
      calc ‖∑ ij ∈ T \ S, F ij.1 ij.2‖
          ≤ ∑ ij ∈ T \ S, ‖F ij.1 ij.2‖ := norm_sum_le _ _
        _ ≤ ∑ ij ∈ T \ S, a ij.1 * b ij.2 := Finset.sum_le_sum fun ij _ => hF ij.1 ij.2
        _ ≤ ∑ ij ∈ (Finset.Ico N (2 * N) ×ˢ Finset.range (2 * N)) ∪
              (Finset.range (2 * N) ×ˢ Finset.Ico N (2 * N)), a ij.1 * b ij.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_union
              fun ij _ _ => mul_nonneg (ha_nn ij.1) (hb_nn ij.2)
        _ ≤ (∑ ij ∈ Finset.Ico N (2 * N) ×ˢ Finset.range (2 * N), a ij.1 * b ij.2) +
            (∑ ij ∈ Finset.range (2 * N) ×ˢ Finset.Ico N (2 * N), a ij.1 * b ij.2) := by
            have hu := Finset.sum_union_inter
              (s₁ := Finset.Ico N (2 * N) ×ˢ Finset.range (2 * N))
              (s₂ := Finset.range (2 * N) ×ˢ Finset.Ico N (2 * N))
              (f := fun ij : ℕ × ℕ => a ij.1 * b ij.2)
            have hnn : 0 ≤ ∑ ij ∈ (Finset.Ico N (2 * N) ×ˢ Finset.range (2 * N)) ∩
                (Finset.range (2 * N) ×ˢ Finset.Ico N (2 * N)), a ij.1 * b ij.2 :=
              Finset.sum_nonneg fun ij _ => mul_nonneg (ha_nn ij.1) (hb_nn ij.2)
            linarith
        _ ≤ (∑' k : ℕ, b k) * (∑' j : ℕ, a (j + N)) +
            (∑' j : ℕ, a j) * (∑' k : ℕ, b (k + N)) := add_le_add hpiece1 hpiece2
    have htri : (∑ k ∈ Finset.range N, ∑' j : ℕ, F j k) -
        (∑ n ∈ Finset.range (2 * N), ∑ ij ∈ Finset.antidiagonal n, F ij.1 ij.2) =
        ((∑ k ∈ Finset.range N, ∑' j : ℕ, F j k) - SQ) +
        (SQ - ∑ n ∈ Finset.range (2 * N), ∑ ij ∈ Finset.antidiagonal n, F ij.1 ij.2) := by ring
    rw [htri]
    calc ‖((∑ k ∈ Finset.range N, ∑' j : ℕ, F j k) - SQ) +
            (SQ - ∑ n ∈ Finset.range (2 * N), ∑ ij ∈ Finset.antidiagonal n, F ij.1 ij.2)‖
        ≤ ‖(∑ k ∈ Finset.range N, ∑' j : ℕ, F j k) - SQ‖ +
            ‖SQ - ∑ n ∈ Finset.range (2 * N), ∑ ij ∈ Finset.antidiagonal n, F ij.1 ij.2‖ :=
          norm_add_le _ _
      _ ≤ (∑' k : ℕ, b k) * (∑' j : ℕ, a (j + N)) +
            ((∑' k : ℕ, b k) * (∑' j : ℕ, a (j + N)) +
              (∑' j : ℕ, a j) * (∑' k : ℕ, b (k + N))) := add_le_add h1 h2
      _ = 2 * (∑' k : ℕ, b k) * (∑' j : ℕ, a (j + N)) +
            (∑' j : ℕ, a j) * (∑' k : ℕ, b (k + N)) := by ring
  have hrhs_tend : Tendsto (fun N : ℕ =>
      2 * (∑' k : ℕ, b k) * (∑' j : ℕ, a (j + N)) +
        (∑' j : ℕ, a j) * (∑' k : ℕ, b (k + N))) atTop (nhds 0) := by
    have h1 := ha_tail.const_mul (2 * ∑' k : ℕ, b k)
    have h2 := hb_tail.const_mul (∑' j : ℕ, a j)
    simpa [mul_zero, add_zero] using h1.add h2
  have hdiff_tend : Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.range N, ∑' j : ℕ, F j k) -
        (∑ n ∈ Finset.range (2 * N), ∑ ij ∈ Finset.antidiagonal n, F ij.1 ij.2))
      atTop (nhds 0) :=
    squeeze_zero_norm hdiff_bound hrhs_tend
  have hsub_tend := hR_tend.sub hL_tend
  have h0 := tendsto_nhds_unique hsub_tend hdiff_tend
  exact (sub_eq_zero.mp h0).symm

/-- Entire exponential-type extension `G(z) = ∑' n, (z^n / n!) * φ((K^n) x)`. -/
private noncomputable def groupEntire
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (K : W →L[ℝ] W) (φ : StrongDual ℝ W) (x : W) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ * z ^ n) * (φ ((K ^ n) x) : ℂ)

private theorem norm_dual_pow_le
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (K : W →L[ℝ] W) (φ : StrongDual ℝ W) (x : W) (n : ℕ) :
    ‖(φ ((K ^ n) x) : ℂ)‖ ≤ ‖φ‖ * ‖x‖ * ‖K‖ ^ n := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : |φ ((K ^ n) x)| ≤ ‖φ‖ * ‖(K ^ n) x‖ := by
    simpa [Real.norm_eq_abs] using φ.le_opNorm ((K ^ n) x)
  have h2 : ‖(K ^ n) x‖ ≤ ‖K‖ ^ n * ‖x‖ := by
    cases n with
    | zero => simp
    | succ m =>
      calc ‖(K ^ (m + 1)) x‖ ≤ ‖K ^ (m + 1)‖ * ‖x‖ := (K ^ (m + 1)).le_opNorm x
        _ ≤ ‖K‖ ^ (m + 1) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (norm_pow_le' K (Nat.succ_pos m)) (norm_nonneg x)
  calc |φ ((K ^ n) x)| ≤ ‖φ‖ * ‖(K ^ n) x‖ := h1
    _ ≤ ‖φ‖ * (‖K‖ ^ n * ‖x‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg φ)
    _ = ‖φ‖ * ‖x‖ * ‖K‖ ^ n := by ring

private theorem groupEntire_add
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (K : W →L[ℝ] W) (φ : StrongDual ℝ W) (x : W) (z w : ℂ) :
    groupEntire K φ x (z + w) =
      ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ * w ^ k) *
        (∑' j : ℕ, ((j.factorial : ℂ)⁻¹ * z ^ j) * (φ ((K ^ (j + k)) x) : ℂ)) := by
  have hbin : ∀ n : ℕ,
      ((n.factorial : ℂ)⁻¹ * (z + w) ^ n) * (φ ((K ^ n) x) : ℂ) =
      ∑ ij ∈ Finset.antidiagonal n,
        (((ij.1.factorial : ℂ)⁻¹ * z ^ ij.1) * ((ij.2.factorial : ℂ)⁻¹ * w ^ ij.2)) *
          (φ ((K ^ (ij.1 + ij.2)) x) : ℂ) := by
    intro n
    have hpow : (z + w) ^ n = ∑ ij ∈ Finset.antidiagonal n,
        ((n.choose ij.1 : ℂ) * z ^ ij.1 * w ^ ij.2) := by
      rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k =>
        (n.choose j : ℂ) * z ^ j * w ^ k)]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    rw [hsum]
    have hch : (n.choose ij.1 : ℂ) * (ij.1.factorial : ℂ) * (ij.2.factorial : ℂ) =
        (n.factorial : ℂ) := by
      have hnat : n.choose ij.1 * ij.1.factorial * ij.2.factorial = n.factorial := by
        rw [← hsum, add_comm ij.1 ij.2]
        have h1 := Nat.add_choose_mul_factorial_mul_factorial ij.2 ij.1
        linarith
      exact_mod_cast hnat
    have hne1 : (ij.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (ij.2.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnen : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcoef : (n.factorial : ℂ)⁻¹ * (n.choose ij.1 : ℂ) =
        (ij.1.factorial : ℂ)⁻¹ * (ij.2.factorial : ℂ)⁻¹ := by
      field_simp [hne1, hne2, hnen]
      linear_combination hch
    calc (n.factorial : ℂ)⁻¹ * ((n.choose ij.1 : ℂ) * z ^ ij.1 * w ^ ij.2) * (φ ((K ^ n) x) : ℂ)
        = ((n.factorial : ℂ)⁻¹ * (n.choose ij.1 : ℂ)) * (z ^ ij.1 * w ^ ij.2 * (φ ((K ^ n) x) : ℂ)) := by ring
      _ = ((ij.1.factorial : ℂ)⁻¹ * (ij.2.factorial : ℂ)⁻¹) *
            (z ^ ij.1 * w ^ ij.2 * (φ ((K ^ n) x) : ℂ)) := by rw [hcoef]
      _ = ((ij.1.factorial : ℂ)⁻¹ * z ^ ij.1) * ((ij.2.factorial : ℂ)⁻¹ * w ^ ij.2) *
            (φ ((K ^ n) x) : ℂ) := by ring
  dsimp [groupEntire]
  have h1 : (∑' n : ℕ, ((n.factorial : ℂ)⁻¹ * (z + w) ^ n) * (φ ((K ^ n) x) : ℂ)) =
      ∑' n : ℕ, ∑ ij ∈ Finset.antidiagonal n,
        (((ij.1.factorial : ℂ)⁻¹ * z ^ ij.1) * ((ij.2.factorial : ℂ)⁻¹ * w ^ ij.2)) *
          (φ ((K ^ (ij.1 + ij.2)) x) : ℂ) :=
    tsum_congr hbin
  rw [h1]
  have ha : Summable (fun j : ℕ => (‖φ‖ * ‖x‖) * ((‖K‖ * ‖z‖) ^ j / (j.factorial : ℝ))) :=
    (NormedSpace.expSeries_div_hasSum_exp (‖K‖ * ‖z‖)).summable.mul_left (‖φ‖ * ‖x‖)
  have hb : Summable (fun k : ℕ => (‖K‖ * ‖w‖) ^ k / (k.factorial : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp (‖K‖ * ‖w‖)).summable
  have hreord := tsum_antidiagonal_eq_tsum_tsum
    (F := fun j k => (((j.factorial : ℂ)⁻¹ * z ^ j) * ((k.factorial : ℂ)⁻¹ * w ^ k)) *
      (φ ((K ^ (j + k)) x) : ℂ))
    (fun j => by positivity) (fun k => by positivity) ha hb fun j k => by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv,
      Complex.norm_natCast, Complex.norm_natCast, norm_pow, norm_pow]
    calc (j.factorial : ℝ)⁻¹ * ‖z‖ ^ j * ((k.factorial : ℝ)⁻¹ * ‖w‖ ^ k) * ‖(φ ((K ^ (j + k)) x) : ℂ)‖
        ≤ (j.factorial : ℝ)⁻¹ * ‖z‖ ^ j * ((k.factorial : ℝ)⁻¹ * ‖w‖ ^ k) *
            (‖φ‖ * ‖x‖ * ‖K‖ ^ (j + k)) :=
          mul_le_mul_of_nonneg_left (norm_dual_pow_le K φ x (j + k)) (by positivity)
      _ = (‖φ‖ * ‖x‖) * ((‖K‖ * ‖z‖) ^ j / (j.factorial : ℝ)) *
            ((‖K‖ * ‖w‖) ^ k / (k.factorial : ℝ)) := by
          rw [pow_add, mul_pow, mul_pow, div_eq_inv_mul, div_eq_inv_mul]; ring
  rw [hreord]
  refine tsum_congr fun k => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun j => by ring

private theorem differentiable_groupEntire
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (K : W →L[ℝ] W) (φ : StrongDual ℝ W) (x : W) :
    Differentiable ℂ (groupEntire K φ x) := by
  intro z
  let c : ℕ → ℂ := fun k =>
    ∑' j : ℕ, ((j.factorial : ℂ)⁻¹ * z ^ j) * (φ ((K ^ (j + k)) x) : ℂ)
  have hc_bound : ∀ k : ℕ, ‖c k‖ ≤ ‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖) * ‖K‖ ^ k := by
    intro k
    have hreal : HasSum (fun j : ℕ => (‖φ‖ * ‖x‖ * ‖K‖ ^ k) * ((‖K‖ * ‖z‖) ^ j / (j.factorial : ℝ)))
        (‖φ‖ * ‖x‖ * ‖K‖ ^ k * Real.exp (‖K‖ * ‖z‖)) := by
      have h0 : HasSum (fun j : ℕ => (‖K‖ * ‖z‖) ^ j / (j.factorial : ℝ)) (Real.exp (‖K‖ * ‖z‖)) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (‖K‖ * ‖z‖)
      exact h0.mul_left _
    have hterm : ∀ j : ℕ, ‖((j.factorial : ℂ)⁻¹ * z ^ j) * (φ ((K ^ (j + k)) x) : ℂ)‖ ≤
        (‖φ‖ * ‖x‖ * ‖K‖ ^ k) * ((‖K‖ * ‖z‖) ^ j / (j.factorial : ℝ)) := fun j => by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      calc (j.factorial : ℝ)⁻¹ * ‖z‖ ^ j * ‖(φ ((K ^ (j + k)) x) : ℂ)‖
          ≤ (j.factorial : ℝ)⁻¹ * ‖z‖ ^ j * (‖φ‖ * ‖x‖ * ‖K‖ ^ (j + k)) :=
            mul_le_mul_of_nonneg_left (norm_dual_pow_le K φ x (j + k)) (by positivity)
        _ = (‖φ‖ * ‖x‖ * ‖K‖ ^ k) * ((‖K‖ * ‖z‖) ^ j / (j.factorial : ℝ)) := by
            rw [pow_add, mul_pow, div_eq_inv_mul]; ring
    have hs_norm : Summable (fun j : ℕ => ‖((j.factorial : ℂ)⁻¹ * z ^ j) * (φ ((K ^ (j + k)) x) : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hreal.summable
    calc ‖c k‖ ≤ ∑' j : ℕ, ‖((j.factorial : ℂ)⁻¹ * z ^ j) * (φ ((K ^ (j + k)) x) : ℂ)‖ :=
          norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' j : ℕ, (‖φ‖ * ‖x‖ * ‖K‖ ^ k) * ((‖K‖ * ‖z‖) ^ j / (j.factorial : ℝ)) :=
          hs_norm.tsum_le_tsum hterm hreal.summable
      _ = ‖φ‖ * ‖x‖ * ‖K‖ ^ k * Real.exp (‖K‖ * ‖z‖) := hreal.tsum_eq
      _ = ‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖) * ‖K‖ ^ k := by ring
  have hderiv : HasDerivAt (groupEntire K φ x) (c 1) z := by
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
    set M : ℝ := ‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖) * ‖K‖ ^ 2 * Real.exp ‖K‖ + 1
    have hM_pos : 0 < M := by positivity
    refine Metric.eventually_nhds_iff.mpr ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos),
      fun w hw => ?_⟩
    rw [dist_eq_norm] at hw
    set h : ℂ := w - z
    have hh1 : ‖h‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hw (min_le_left _ _))
    have hhε : ‖h‖ < ε / M := lt_of_lt_of_le hw (min_le_right _ _)
    have hw_eq : w = z + h := by dsimp [h]; ring
    have hsum_h : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹ * h ^ k) * c k) := by
      have hreal : Summable (fun k : ℕ =>
          (‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖)) * ((‖K‖ * ‖h‖) ^ k / (k.factorial : ℝ))) :=
        (NormedSpace.expSeries_div_hasSum_exp (‖K‖ * ‖h‖)).summable.mul_left _
      refine Summable.of_norm_bounded hreal fun k => ?_
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      calc (k.factorial : ℝ)⁻¹ * ‖h‖ ^ k * ‖c k‖
          ≤ (k.factorial : ℝ)⁻¹ * ‖h‖ ^ k * (‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖) * ‖K‖ ^ k) :=
            mul_le_mul_of_nonneg_left (hc_bound k) (by positivity)
        _ = (‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖)) * ((‖K‖ * ‖h‖) ^ k / (k.factorial : ℝ)) := by
            rw [mul_pow, div_eq_inv_mul]; ring
    have hsplit := hsum_h.sum_add_tsum_nat_add 2
    have hGw : groupEntire K φ x w = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ * h ^ k) * c k := by
      rw [hw_eq]; exact groupEntire_add K φ x z h
    have hc0 : c 0 = groupEntire K φ x z := rfl
    have hrem_eq : groupEntire K φ x w - groupEntire K φ x z - h • c 1 =
        ∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹ * h ^ (k + 2)) * c (k + 2) := by
      rw [hGw, ← hsplit]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, one_mul, hc0, smul_eq_mul]
      ring
    rw [hrem_eq]
    have htail_real : HasSum (fun k : ℕ =>
        (‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖) * ‖K‖ ^ 2 * ‖h‖ ^ 2) *
          (‖K‖ ^ k / (k.factorial : ℝ)))
        (‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖) * ‖K‖ ^ 2 * ‖h‖ ^ 2 * Real.exp ‖K‖) := by
      have h0 : HasSum (fun k : ℕ => ‖K‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖K‖) := by
        rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ‖K‖
      exact h0.mul_left _
    have htail_term : ∀ k : ℕ,
        ‖(((k + 2).factorial : ℂ)⁻¹ * h ^ (k + 2)) * c (k + 2)‖ ≤
        (‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖) * ‖K‖ ^ 2 * ‖h‖ ^ 2) *
          (‖K‖ ^ k / (k.factorial : ℝ)) := fun k => by
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      have hfac_le : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
      have hinv_le : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
        inv_anti₀ (by positivity) hfac_le
      have hhk : ‖h‖ ^ (k + 2) ≤ ‖h‖ ^ 2 := by
        rw [pow_add]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg h) hh1)
      calc ((k + 2).factorial : ℝ)⁻¹ * ‖h‖ ^ (k + 2) * ‖c (k + 2)‖
          ≤ ((k + 2).factorial : ℝ)⁻¹ * ‖h‖ ^ (k + 2) *
              (‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖) * ‖K‖ ^ (k + 2)) :=
            mul_le_mul_of_nonneg_left (hc_bound (k + 2)) (by positivity)
        _ ≤ (k.factorial : ℝ)⁻¹ * ‖h‖ ^ 2 *
              (‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖) * ‖K‖ ^ (k + 2)) := by
            have h1 := mul_le_mul hinv_le hhk (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖) * ‖K‖ ^ 2 * ‖h‖ ^ 2) *
              (‖K‖ ^ k / (k.factorial : ℝ)) := by
            rw [pow_add, div_eq_inv_mul]; ring
    have htail_norm : Summable (fun k : ℕ =>
        ‖(((k + 2).factorial : ℂ)⁻¹ * h ^ (k + 2)) * c (k + 2)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail_term htail_real.summable
    calc ‖∑' k : ℕ, (((k + 2).factorial : ℂ)⁻¹ * h ^ (k + 2)) * c (k + 2)‖
        ≤ ∑' k : ℕ, ‖(((k + 2).factorial : ℂ)⁻¹ * h ^ (k + 2)) * c (k + 2)‖ :=
          norm_tsum_le_tsum_norm htail_norm
      _ ≤ ∑' k : ℕ, (‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖) * ‖K‖ ^ 2 * ‖h‖ ^ 2) *
            (‖K‖ ^ k / (k.factorial : ℝ)) :=
          htail_norm.tsum_le_tsum htail_term htail_real.summable
      _ = ‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖) * ‖K‖ ^ 2 * ‖h‖ ^ 2 * Real.exp ‖K‖ := htail_real.tsum_eq
      _ ≤ (M * ‖h‖) * ‖h‖ := by
          have : ‖φ‖ * ‖x‖ * Real.exp (‖K‖ * ‖z‖) * ‖K‖ ^ 2 * Real.exp ‖K‖ ≤ M := by
            dsimp [M]; linarith
          nlinarith [sq_nonneg ‖h‖]
      _ ≤ ε * ‖h‖ := by
          have hMh : M * ‖h‖ ≤ ε := le_of_lt ((lt_div_iff₀' hM_pos).mp hhε)
          exact mul_le_mul_of_nonneg_right hMh (norm_nonneg h)
  exact hderiv.differentiableAt

private theorem groupEntire_inner_real
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (K : W →L[ℝ] W) (φ : StrongDual ℝ W) (v : W) (t : ℝ) :
    (∑' j : ℕ, ((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j) * (φ ((K ^ j) v) : ℂ)) =
      (φ (NormedSpace.exp (t • K) v) : ℂ) := by
  have h1 : HasSum (fun j : ℕ => ((j.factorial : ℝ)⁻¹ * t ^ j) • (K ^ j))
      (NormedSpace.exp (t • K)) := by
    have h0 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • K)
    refine h0.congr_fun fun j => ?_
    rw [NormedSpace.expSeries_apply_eq, smul_pow, smul_smul]
  have h2 : HasSum (fun j : ℕ => (((j.factorial : ℝ)⁻¹ * t ^ j) • (K ^ j)) v)
      (NormedSpace.exp (t • K) v) :=
    h1.map (ContinuousLinearMap.apply ℝ W v) (ContinuousLinearMap.apply ℝ W v).continuous
  have h3 : HasSum (fun j : ℕ => φ ((((j.factorial : ℝ)⁻¹ * t ^ j) • (K ^ j)) v))
      (φ (NormedSpace.exp (t • K) v)) :=
    h2.map φ φ.continuous
  have h4 : HasSum (fun j : ℕ => (φ ((((j.factorial : ℝ)⁻¹ * t ^ j) • (K ^ j)) v) : ℂ))
      (φ (NormedSpace.exp (t • K) v) : ℂ) :=
    h3.map Complex.ofRealCLM Complex.ofRealCLM.continuous
  have hterm : (fun j : ℕ => (φ ((((j.factorial : ℝ)⁻¹ * t ^ j) • (K ^ j)) v) : ℂ)) =
      fun j : ℕ => ((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j) * (φ ((K ^ j) v) : ℂ) := by
    ext j
    simp only [smul_apply, map_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_pow]
  rw [hterm] at h4
  exact h4.tsum_eq

private theorem groupEntire_real
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (K : W →L[ℝ] W) (φ : StrongDual ℝ W) (x : W) (t : ℝ) :
    groupEntire K φ x (t : ℂ) = (φ (NormedSpace.exp (t • K) x) : ℂ) :=
  groupEntire_inner_real K φ x t

private theorem norm_groupEntire_le
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (K : W →L[ℝ] W) (hK : IsExpSkewHermitian K) (φ : StrongDual ℝ W) (x : W) (t y : ℝ) :
    ‖groupEntire K φ x ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (‖φ‖ * ‖x‖) * Real.exp (‖K‖ * |y|) := by
  rw [groupEntire_add]
  have hinner : ∀ k : ℕ,
      (∑' j : ℕ, ((j.factorial : ℂ)⁻¹ * (t : ℂ) ^ j) * (φ ((K ^ (j + k)) x) : ℂ)) =
        (φ (NormedSpace.exp (t • K) ((K ^ k) x)) : ℂ) := fun k => by
    have h := groupEntire_inner_real K φ ((K ^ k) x) t
    refine (tsum_congr fun j => ?_).trans h
    congr 2
    rw [pow_add]; rfl
  simp_rw [hinner]
  have hreal : HasSum (fun k : ℕ => (‖φ‖ * ‖x‖) * ((‖K‖ * |y|) ^ k / (k.factorial : ℝ)))
      ((‖φ‖ * ‖x‖) * Real.exp (‖K‖ * |y|)) := by
    have h0 : HasSum (fun k : ℕ => (‖K‖ * |y|) ^ k / (k.factorial : ℝ)) (Real.exp (‖K‖ * |y|)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (‖K‖ * |y|)
    exact h0.mul_left _
  have hterm : ∀ k : ℕ,
      ‖((k.factorial : ℂ)⁻¹ * ((y : ℂ) * Complex.I) ^ k) *
        (φ (NormedSpace.exp (t • K) ((K ^ k) x)) : ℂ)‖ ≤
      (‖φ‖ * ‖x‖) * ((‖K‖ * |y|) ^ k / (k.factorial : ℝ)) := fun k => by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hphi : |φ (NormedSpace.exp (t • K) ((K ^ k) x))| ≤ ‖φ‖ * ‖(K ^ k) x‖ := by
      have h1 : |φ (NormedSpace.exp (t • K) ((K ^ k) x))| ≤
          ‖φ‖ * ‖NormedSpace.exp (t • K) ((K ^ k) x)‖ := by
        simpa [Real.norm_eq_abs] using φ.le_opNorm (NormedSpace.exp (t • K) ((K ^ k) x))
      rwa [hK t ((K ^ k) x)] at h1
    have hKk : ‖(K ^ k) x‖ ≤ ‖K‖ ^ k * ‖x‖ := by
      cases k with
      | zero => simp
      | succ m =>
        calc ‖(K ^ (m + 1)) x‖ ≤ ‖K ^ (m + 1)‖ * ‖x‖ := (K ^ (m + 1)).le_opNorm x
          _ ≤ ‖K‖ ^ (m + 1) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (norm_pow_le' K (Nat.succ_pos m)) (norm_nonneg x)
    calc (k.factorial : ℝ)⁻¹ * |y| ^ k * |φ (NormedSpace.exp (t • K) ((K ^ k) x))|
        ≤ (k.factorial : ℝ)⁻¹ * |y| ^ k * (‖φ‖ * (‖K‖ ^ k * ‖x‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hphi.trans (mul_le_mul_of_nonneg_left hKk (norm_nonneg φ))
      _ = (‖φ‖ * ‖x‖) * ((‖K‖ * |y|) ^ k / (k.factorial : ℝ)) := by
          rw [mul_pow, div_eq_inv_mul]; ring
  have hs_norm : Summable (fun k : ℕ =>
      ‖((k.factorial : ℂ)⁻¹ * ((y : ℂ) * Complex.I) ^ k) *
        (φ (NormedSpace.exp (t • K) ((K ^ k) x)) : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hreal.summable
  calc ‖∑' k : ℕ, ((k.factorial : ℂ)⁻¹ * ((y : ℂ) * Complex.I) ^ k) *
          (φ (NormedSpace.exp (t • K) ((K ^ k) x)) : ℂ)‖
      ≤ ∑' k : ℕ, ‖((k.factorial : ℂ)⁻¹ * ((y : ℂ) * Complex.I) ^ k) *
          (φ (NormedSpace.exp (t • K) ((K ^ k) x)) : ℂ)‖ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' k : ℕ, (‖φ‖ * ‖x‖) * ((‖K‖ * |y|) ^ k / (k.factorial : ℝ)) :=
        hs_norm.tsum_le_tsum hterm hreal.summable
    _ = (‖φ‖ * ‖x‖) * Real.exp (‖K‖ * |y|) := hreal.tsum_eq

end EntireExtension

/-! ## 2. Gaussian-Decay Contour Shift, Gaussian Fourier Transform, and Tail Decay -/

section ContourShift

/-- Shifting a horizontal line integral of an entire function with uniform Gaussian decay in `x`
on the horizontal strip between `0` and `y`. -/
private theorem integral_contour_shift_gaussian
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) {y M a : ℝ} (ha : 0 < a)
    (hstrip : ∀ (x u : ℝ), u ∈ Set.uIcc 0 y →
      ‖F ((x : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M * Real.exp (-a * x ^ 2)) :
    (∫ x : ℝ, F (x : ℂ)) = ∫ x : ℝ, F ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hint0 : Integrable (fun x : ℝ => F (x : ℂ)) volume := by
    refine ((integrable_exp_neg_mul_sq ha).const_mul M).mono'
      (hF.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have h := hstrip x 0 Set.left_mem_uIcc
    simpa only [Complex.ofReal_zero, zero_mul, add_zero] using h
  have hinty : Integrable (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I)) volume := by
    have hc : Continuous (fun x : ℝ => F ((x : ℂ) + (y : ℂ) * Complex.I)) :=
      hF.continuous.comp (Complex.continuous_ofReal.add continuous_const)
    refine ((integrable_exp_neg_mul_sq ha).const_mul M).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => hstrip x y Set.right_mem_uIcc)
  have hrect : ∀ A : ℝ,
      (∫ x in (-A)..A, F (x : ℂ)) - (∫ x in (-A)..A, F ((x : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.I * (∫ u in (0 : ℝ)..y, F ((-A : ℂ) + (u : ℂ) * Complex.I)) -
        Complex.I * (∫ u in (0 : ℝ)..y, F ((A : ℂ) + (u : ℂ) * Complex.I)) := by
    intro A
    have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      F (-A : ℂ) ((A : ℂ) + (y : ℂ) * Complex.I) hF.differentiableOn
    have hre1 : (-A : ℂ).re = -A := by simp
    have him1 : (-A : ℂ).im = 0 := by simp
    have hre2 : ((A : ℂ) + (y : ℂ) * Complex.I).re = A := by simp
    have him2 : ((A : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [hre1, him1, hre2, him2] at h0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul, Complex.ofReal_neg] at h0
    linear_combination h0
  have hL_tend : Tendsto (fun n : ℕ =>
      (∫ x in (-(n : ℝ))..(n : ℝ), F (x : ℂ)) -
      (∫ x in (-(n : ℝ))..(n : ℝ), F ((x : ℂ) + (y : ℂ) * Complex.I)))
      atTop (nhds ((∫ x : ℝ, F (x : ℂ)) - ∫ x : ℝ, F ((x : ℂ) + (y : ℂ) * Complex.I))) := by
    have hneg : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    have hpos : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact (intervalIntegral_tendsto_integral hint0 hneg hpos).sub
      (intervalIntegral_tendsto_integral hinty hneg hpos)
  have hside_tend : Tendsto (fun n : ℕ =>
      Complex.I * (∫ u in (0 : ℝ)..y, F ((-(n : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
        Complex.I * (∫ u in (0 : ℝ)..y, F (((n : ℝ) : ℂ) + (u : ℂ) * Complex.I)))
      atTop (nhds 0) := by
    have hbound : ∀ n : ℕ,
        ‖Complex.I * (∫ u in (0 : ℝ)..y, F ((-(n : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
          Complex.I * (∫ u in (0 : ℝ)..y, F (((n : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ≤
        2 * (M * |y|) * Real.exp (-a * (n : ℝ) ^ 2) := fun n => by
      have hb1 : ‖∫ u in (0 : ℝ)..y, F ((-(n : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          M * Real.exp (-a * (n : ℝ) ^ 2) * |y - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
        have h := hstrip (-(n : ℝ)) u (Set.uIoc_subset_uIcc hu)
        simpa only [Complex.ofReal_neg, neg_sq] using h
      have hb2 : ‖∫ u in (0 : ℝ)..y, F (((n : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          M * Real.exp (-a * (n : ℝ) ^ 2) * |y - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u hu =>
          hstrip (n : ℝ) u (Set.uIoc_subset_uIcc hu)
      calc _ ≤ ‖Complex.I * ∫ u in (0 : ℝ)..y, F ((-(n : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ +
              ‖Complex.I * ∫ u in (0 : ℝ)..y, F (((n : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ :=
            norm_sub_le _ _
        _ = ‖∫ u in (0 : ℝ)..y, F ((-(n : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ +
              ‖∫ u in (0 : ℝ)..y, F (((n : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
        _ ≤ M * Real.exp (-a * (n : ℝ) ^ 2) * |y - 0| +
              M * Real.exp (-a * (n : ℝ) ^ 2) * |y - 0| := add_le_add hb1 hb2
        _ = 2 * (M * |y|) * Real.exp (-a * (n : ℝ) ^ 2) := by rw [sub_zero]; ring
    have hexp0 : Tendsto (fun n : ℕ => 2 * (M * |y|) * Real.exp (-a * (n : ℝ) ^ 2))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => -a * (n : ℝ) ^ 2) atTop atBot := by
        have hsq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
        exact hsq.const_mul_atTop_of_neg (by linarith : -a < 0)
      have h2 := Real.tendsto_exp_atBot.comp h1
      simpa [mul_zero] using h2.const_mul (2 * (M * |y|))
    exact squeeze_zero_norm hbound hexp0
  have hEq : (fun n : ℕ =>
      (∫ x in (-(n : ℝ))..(n : ℝ), F (x : ℂ)) -
      (∫ x in (-(n : ℝ))..(n : ℝ), F ((x : ℂ) + (y : ℂ) * Complex.I))) =
      fun n : ℕ =>
        Complex.I * (∫ u in (0 : ℝ)..y, F ((-(n : ℝ) : ℂ) + (u : ℂ) * Complex.I)) -
          Complex.I * (∫ u in (0 : ℝ)..y, F (((n : ℝ) : ℂ) + (u : ℂ) * Complex.I)) :=
    funext fun n => hrect (n : ℝ)
  rw [hEq] at hL_tend
  exact sub_eq_zero.mp (tendsto_nhds_unique hL_tend hside_tend)

/-- Complex Gaussian Fourier transform `∫ ω, exp(-σ ω² + i u ω) = √(π / σ) * exp(-u² / (4 σ))`,
derived directly from real `integral_gaussian` + `integral_contour_shift_gaussian`. -/
private theorem integral_cexp_gaussian_fourier {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    (∫ ω : ℝ, Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2 + Complex.I * (u : ℂ) * (ω : ℂ))) =
      ((Real.sqrt (π / σ) * Real.exp (-u ^ 2 / (4 * σ)) : ℝ) : ℂ) := by
  let F : ℂ → ℂ := fun z => Complex.exp (-(σ : ℂ) * z ^ 2 + Complex.I * (u : ℂ) * z)
  have hF_diff : Differentiable ℂ F := by
    dsimp [F]
    fun_prop
  set y : ℝ := u / (2 * σ)
  have hre_eval : ∀ x v : ℝ,
      (-(σ : ℂ) * ((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 +
        Complex.I * (u : ℂ) * ((x : ℂ) + (v : ℂ) * Complex.I)).re =
      -σ * x ^ 2 + σ * v ^ 2 - u * v := by
    intro x v
    have hexp : -(σ : ℂ) * ((x : ℂ) + (v : ℂ) * Complex.I) ^ 2 +
        Complex.I * (u : ℂ) * ((x : ℂ) + (v : ℂ) * Complex.I) =
        ((-σ * x ^ 2 + σ * v ^ 2 - u * v : ℝ) : ℂ) +
        ((-2 * σ * x * v + u * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hexp, re_ofReal_add_mul_I]
  have hstrip : ∀ (x v : ℝ), v ∈ Set.uIcc 0 y →
      ‖F ((x : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        Real.exp (σ * y ^ 2 + |u| * |y|) * Real.exp (-σ * x ^ 2) := by
    intro x v hv
    dsimp [F]
    rw [Complex.norm_exp, hre_eval, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hv_abs : |v| ≤ |y| := by
      rcases le_total 0 y with hy | hy
      · rw [Set.uIcc_of_le hy] at hv
        rw [abs_of_nonneg hv.1, abs_of_nonneg hy]; exact hv.2
      · rw [Set.uIcc_of_ge hy] at hv
        rw [abs_of_nonpos hv.2, abs_of_nonpos hy]; linarith [hv.1]
    have hv2 : v ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs v, ← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg v) hv_abs 2
    have huv : -u * v ≤ |u| * |y| := by
      calc -u * v ≤ |(-u) * v| := le_abs_self _
        _ = |u| * |v| := by rw [abs_mul, abs_neg]
        _ ≤ |u| * |y| := mul_le_mul_of_nonneg_left hv_abs (abs_nonneg u)
    nlinarith
  have hshift := integral_contour_shift_gaussian hF_diff hσ hstrip
  have hshifted_eval : ∀ ω : ℝ,
      F ((ω : ℂ) + (y : ℂ) * Complex.I) =
      Complex.exp ((-u ^ 2 / (4 * σ) : ℝ) : ℂ) * Complex.exp ((-σ * ω ^ 2 : ℝ) : ℂ) := by
    intro ω
    dsimp [F]
    rw [← Complex.exp_add]
    congr 1
    dsimp [y]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    push_cast
    field_simp [hσc]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hreal_int : (∫ ω : ℝ, Complex.exp ((-σ * ω ^ 2 : ℝ) : ℂ)) = ((Real.sqrt (π / σ) : ℝ) : ℂ) := by
    have h1 : (fun ω : ℝ => Complex.exp ((-σ * ω ^ 2 : ℝ) : ℂ)) =
        fun ω : ℝ => Complex.ofRealCLM (Real.exp (-σ * ω ^ 2)) :=
      funext fun ω => (Complex.ofReal_exp (-σ * ω ^ 2)).symm
    rw [h1, Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_sq hσ)]
    change ((∫ ω : ℝ, Real.exp (-σ * ω ^ 2) : ℝ) : ℂ) = _
    rw [integral_gaussian σ]
  calc (∫ ω : ℝ, F (ω : ℂ))
      = ∫ ω : ℝ, F ((ω : ℂ) + (y : ℂ) * Complex.I) := hshift
    _ = ∫ ω : ℝ, Complex.exp ((-u ^ 2 / (4 * σ) : ℝ) : ℂ) * Complex.exp ((-σ * ω ^ 2 : ℝ) : ℂ) :=
        integral_congr_ae (Eventually.of_forall hshifted_eval)
    _ = Complex.exp ((-u ^ 2 / (4 * σ) : ℝ) : ℂ) * ∫ ω : ℝ, Complex.exp ((-σ * ω ^ 2 : ℝ) : ℂ) :=
        MeasureTheory.integral_const_mul _ _
    _ = Complex.exp ((-u ^ 2 / (4 * σ) : ℝ) : ℂ) * ((Real.sqrt (π / σ) : ℝ) : ℂ) := by
        rw [hreal_int]
    _ = ((Real.sqrt (π / σ) * Real.exp (-u ^ 2 / (4 * σ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, mul_comm]

/-- Exponential-type Fourier decay bound on the Gaussian-damped entire function
`ĥ_ε(ω) = ∫ s, exp(-i ω s) * G(s) * exp(-ε s²)`. -/
private theorem norm_dampedFourier_le
    {G : ℂ → ℂ} (hG_diff : Differentiable ℂ G) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hG_bd : ∀ t y : ℝ, ‖G ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (R * |y|))
    {ε : ℝ} (hε : 0 < ε) (ω y : ℝ) :
    ‖∫ s : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * G (s : ℂ) *
        Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2)‖ ≤
      C * Real.sqrt (π / ε) * Real.exp (ω * y + R * |y| + ε * y ^ 2) := by
  let F : ℂ → ℂ := fun z =>
    Complex.exp (-Complex.I * (ω : ℂ) * z) * G z * Complex.exp (-(ε : ℂ) * z ^ 2)
  have hF_diff : Differentiable ℂ F := by
    dsimp [F]
    exact ((Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)).mul hG_diff).mul
      (Complex.differentiable_exp.comp (differentiable_const _ |>.mul (differentiable_id.pow 2)))
  have hF_norm : ∀ x u : ℝ,
      ‖F ((x : ℂ) + (u : ℂ) * Complex.I)‖ ≤
        (C * Real.exp (ω * u + R * |u| + ε * u ^ 2)) * Real.exp (-ε * x ^ 2) := by
    intro x u
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-Complex.I * (ω : ℂ) * ((x : ℂ) + (u : ℂ) * Complex.I)).re = ω * u := by
      have : -Complex.I * (ω : ℂ) * ((x : ℂ) + (u : ℂ) * Complex.I) =
          ((ω * u : ℝ) : ℂ) + ((-ω * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [this, re_ofReal_add_mul_I]
    have hre2 : (-(ε : ℂ) * ((x : ℂ) + (u : ℂ) * Complex.I) ^ 2).re = -ε * x ^ 2 + ε * u ^ 2 := by
      have : -(ε : ℂ) * ((x : ℂ) + (u : ℂ) * Complex.I) ^ 2 =
          ((-ε * x ^ 2 + ε * u ^ 2 : ℝ) : ℂ) + ((-2 * ε * x * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [this, re_ofReal_add_mul_I]
    rw [hre1, hre2]
    have hG := hG_bd x u
    calc Real.exp (ω * u) * ‖G ((x : ℂ) + (u : ℂ) * Complex.I)‖ * Real.exp (-ε * x ^ 2 + ε * u ^ 2)
        ≤ Real.exp (ω * u) * (C * Real.exp (R * |u|)) * Real.exp (-ε * x ^ 2 + ε * u ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le
      _ = (C * Real.exp (ω * u + R * |u| + ε * u ^ 2)) * Real.exp (-ε * x ^ 2) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
  set M_strip : ℝ := C * Real.exp (|ω| * |y| + R * |y| + ε * y ^ 2)
  have hstrip : ∀ (x u : ℝ), u ∈ Set.uIcc 0 y →
      ‖F ((x : ℂ) + (u : ℂ) * Complex.I)‖ ≤ M_strip * Real.exp (-ε * x ^ 2) := by
    intro x u hu
    refine (hF_norm x u).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    have hu_abs : |u| ≤ |y| := by
      rcases le_total 0 y with hy | hy
      · rw [Set.uIcc_of_le hy] at hu
        rw [abs_of_nonneg hu.1, abs_of_nonneg hy]; exact hu.2
      · rw [Set.uIcc_of_ge hy] at hu
        rw [abs_of_nonpos hu.2, abs_of_nonpos hy]; linarith [hu.1]
    have hu2 : u ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs u, ← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg u) hu_abs 2
    have hωu : ω * u ≤ |ω| * |y| := by
      calc ω * u ≤ |ω * u| := le_abs_self _
        _ = |ω| * |u| := abs_mul _ _
        _ ≤ |ω| * |y| := mul_le_mul_of_nonneg_left hu_abs (abs_nonneg ω)
    nlinarith
  have hshift : (∫ s : ℝ, F (s : ℂ)) = ∫ s : ℝ, F ((s : ℂ) + (y : ℂ) * Complex.I) :=
    integral_contour_shift_gaussian hF_diff hε hstrip
  have hint_shift : Integrable (fun s : ℝ => F ((s : ℂ) + (y : ℂ) * Complex.I)) volume := by
    have hc : Continuous (fun s : ℝ => F ((s : ℂ) + (y : ℂ) * Complex.I)) :=
      hF_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)
    exact ((integrable_exp_neg_mul_sq hε).const_mul _).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun s => hF_norm s y)
  calc ‖∫ s : ℝ, F (s : ℂ)‖
      = ‖∫ s : ℝ, F ((s : ℂ) + (y : ℂ) * Complex.I)‖ := by rw [hshift]
    _ ≤ ∫ s : ℝ, ‖F ((s : ℂ) + (y : ℂ) * Complex.I)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ s : ℝ, (C * Real.exp (ω * y + R * |y| + ε * y ^ 2)) * Real.exp (-ε * s ^ 2) :=
        MeasureTheory.integral_mono hint_shift.norm
          ((integrable_exp_neg_mul_sq hε).const_mul _) fun s => hF_norm s y
    _ = (C * Real.exp (ω * y + R * |y| + ε * y ^ 2)) * ∫ s : ℝ, Real.exp (-ε * s ^ 2) :=
        MeasureTheory.integral_const_mul _ _
    _ = C * Real.sqrt (π / ε) * Real.exp (ω * y + R * |y| + ε * y ^ 2) := by
        rw [integral_gaussian ε]; ring

/-- Optimizing `y = -sign(ω) * (|ω| - R) / (2 ε)` gives super-exponential decay outside `[-R, R]`. -/
private theorem norm_dampedFourier_decay
    {G : ℂ → ℂ} (hG_diff : Differentiable ℂ G) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hG_bd : ∀ t y : ℝ, ‖G ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (R * |y|))
    {ε : ℝ} (hε : 0 < ε) {ω : ℝ} (hω : R < |ω|) :
    ‖∫ s : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * G (s : ℂ) *
        Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2)‖ ≤
      C * Real.sqrt (π / ε) * Real.exp (-(|ω| - R) ^ 2 / (4 * ε)) := by
  by_cases hpos : 0 ≤ ω
  · set y : ℝ := -((ω - R) / (2 * ε))
    have hy_nonpos : y ≤ 0 := by
      have h1 : |ω| = ω := abs_of_nonneg hpos
      dsimp [y]; rw [h1] at hω
      have : 0 < (ω - R) / (2 * ε) := div_pos (by linarith) (by positivity)
      linarith
    have h1 := norm_dampedFourier_le hG_diff hC hR hG_bd hε ω y
    have hexp : ω * y + R * |y| + ε * y ^ 2 = -(|ω| - R) ^ 2 / (4 * ε) := by
      rw [abs_of_nonpos hy_nonpos, abs_of_nonneg hpos]
      dsimp [y]; field_simp [hε.ne']; ring
    rwa [hexp] at h1
  · push Not at hpos
    set y : ℝ := (-ω - R) / (2 * ε)
    have hy_nonneg : 0 ≤ y := by
      have h1 : |ω| = -ω := abs_of_neg hpos
      dsimp [y]; rw [h1] at hω
      exact div_nonneg (by linarith) (by positivity)
    have h1 := norm_dampedFourier_le hG_diff hC hR hG_bd hε ω y
    have hexp : ω * y + R * |y| + ε * y ^ 2 = -(|ω| - R) ^ 2 / (4 * ε) := by
      rw [abs_of_nonneg hy_nonneg, abs_of_neg hpos]
      dsimp [y]; field_simp [hε.ne']; ring
    rwa [hexp] at h1

end ContourShift

/-! ## 3. Gaussian-Mollifier Parseval Identities -/

section Parseval

private theorem integrable_dampedFourier
    {G : ℂ → ℂ} (hG_diff : Differentiable ℂ G) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hG_bd : ∀ t y : ℝ, ‖G ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (R * |y|))
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ω : ℝ =>
      ∫ s : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * G (s : ℂ) *
        Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2)) volume := by
  let hhat : ℝ → ℂ := fun ω =>
    ∫ s : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * G (s : ℂ) *
      Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2)
  have hcont : Continuous hhat := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun s => C * Real.exp (-ε * s ^ 2)) ?_ ?_
      ((integrable_exp_neg_mul_sq hε).const_mul C) ?_
    · intro ω
      have hc : Continuous (fun s : ℝ =>
          Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * G (s : ℂ) *
            Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2)) := by
        have h1 : Continuous (fun s : ℝ => Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))) := by fun_prop
        have h2 : Continuous (fun s : ℝ => G (s : ℂ)) := hG_diff.continuous.comp Complex.continuous_ofReal
        have h3 : Continuous (fun s : ℝ => Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2)) := by fun_prop
        exact (h1.mul h2).mul h3
      exact hc.aestronglyMeasurable
    · intro ω
      refine Eventually.of_forall fun s => ?_
      rw [norm_mul, norm_mul, norm_cexp_neg_I_mul_real, one_mul, Complex.norm_exp,
        re_neg_ofReal_mul_sq]
      have hGs : ‖G (s : ℂ)‖ ≤ C := by
        simpa only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, mul_zero,
          Real.exp_zero, mul_one] using hG_bd s 0
      exact mul_le_mul_of_nonneg_right hGs (Real.exp_pos _).le
    · refine Eventually.of_forall fun s => ?_
      have h1 : Continuous (fun ω : ℝ => Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))) := by fun_prop
      exact (h1.mul continuous_const).mul continuous_const
  -- Dominate `‖hhat ω‖` by a shifted-Gaussian sum `K₁ * (exp(-(ω-R)²/(4ε)) + exp(-(ω+R)²/(4ε)))`.
  set K₀ : ℝ := C * Real.sqrt (π / ε) * Real.exp (R ^ 2 / ε)
  have hK₀_nn : 0 ≤ K₀ := by positivity
  have hdom_int : Integrable (fun ω : ℝ =>
      K₀ * (Real.exp (-(1 / (4 * ε)) * (ω - R) ^ 2) +
            Real.exp (-(1 / (4 * ε)) * (ω + R) ^ 2))) volume := by
    have hbase : Integrable (fun x : ℝ => Real.exp (-(1 / (4 * ε)) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    exact ((hbase.comp_sub_right R).add (hbase.comp_add_right R)).const_mul K₀
  refine hdom_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  by_cases hω : R < |ω|
  · have hdec := norm_dampedFourier_decay hG_diff hC hR hG_bd hε hω
    have hle1 : C * Real.sqrt (π / ε) ≤ K₀ := by
      dsimp [K₀]
      have hge1 : 1 ≤ Real.exp (R ^ 2 / ε) := Real.one_le_exp (by positivity)
      nlinarith [mul_nonneg hC (Real.sqrt_nonneg (π / ε))]
    have hcase : Real.exp (-(|ω| - R) ^ 2 / (4 * ε)) ≤
        Real.exp (-(1 / (4 * ε)) * (ω - R) ^ 2) + Real.exp (-(1 / (4 * ε)) * (ω + R) ^ 2) := by
      rcases le_total 0 ω with h0 | h0
      · have heq : -(|ω| - R) ^ 2 / (4 * ε) = -(1 / (4 * ε)) * (ω - R) ^ 2 := by
          rw [abs_of_nonneg h0]; ring
        rw [heq]; linarith [Real.exp_pos (-(1 / (4 * ε)) * (ω + R) ^ 2)]
      · have heq : -(|ω| - R) ^ 2 / (4 * ε) = -(1 / (4 * ε)) * (ω + R) ^ 2 := by
          rw [abs_of_nonpos h0]; ring
        rw [heq]; linarith [Real.exp_pos (-(1 / (4 * ε)) * (ω - R) ^ 2)]
    calc ‖hhat ω‖ ≤ C * Real.sqrt (π / ε) * Real.exp (-(|ω| - R) ^ 2 / (4 * ε)) := hdec
      _ ≤ K₀ * (Real.exp (-(1 / (4 * ε)) * (ω - R) ^ 2) +
            Real.exp (-(1 / (4 * ε)) * (ω + R) ^ 2)) :=
          mul_le_mul hle1 hcase (Real.exp_pos _).le hK₀_nn
  · push Not at hω
    have h0 := norm_dampedFourier_le hG_diff hC hR hG_bd hε ω 0
    simp only [mul_zero, abs_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.exp_zero,
      mul_one] at h0
    have hsq_le : (ω - R) ^ 2 / (4 * ε) ≤ R ^ 2 / ε := by
      have h1 : |ω - R| ≤ 2 * R := by
        calc |ω - R| ≤ |ω| + |R| := abs_sub _ _
          _ ≤ R + R := add_le_add hω (by rw [abs_of_nonneg hR])
          _ = 2 * R := by ring
      have h2 : (ω - R) ^ 2 ≤ (2 * R) ^ 2 := by
        rw [← sq_abs (ω - R)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : (ω - R) ^ 2 / (4 * ε) ≤ (2 * R) ^ 2 / (4 * ε) :=
        div_le_div_of_nonneg_right h2 (by positivity)
      have h4 : (2 * R) ^ 2 / (4 * ε) = R ^ 2 / ε := by field_simp [hε.ne']; ring
      linarith
    have hexp_ge : 1 ≤ Real.exp (R ^ 2 / ε) * Real.exp (-(1 / (4 * ε)) * (ω - R) ^ 2) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : -(1 / (4 * ε)) * (ω - R) ^ 2 = -((ω - R) ^ 2 / (4 * ε)) := by ring
      linarith
    calc ‖hhat ω‖ ≤ C * Real.sqrt (π / ε) := h0
      _ ≤ (C * Real.sqrt (π / ε)) * (Real.exp (R ^ 2 / ε) *
            Real.exp (-(1 / (4 * ε)) * (ω - R) ^ 2)) :=
          le_mul_of_one_le_right (by positivity) hexp_ge
      _ = K₀ * Real.exp (-(1 / (4 * ε)) * (ω - R) ^ 2) := by dsimp [K₀]; ring
      _ ≤ K₀ * (Real.exp (-(1 / (4 * ε)) * (ω - R) ^ 2) +
            Real.exp (-(1 / (4 * ε)) * (ω + R) ^ 2)) := by
          have : 0 ≤ K₀ * Real.exp (-(1 / (4 * ε)) * (ω + R) ^ 2) := by positivity
          linarith

/-- Gaussian-mollified Fourier inversion for `h_ε(t) = G(t) * exp(-ε t²)` at fixed `ε > 0`:
for every `t : ℝ`, `(2 π)⁻¹ * ∫ ω, exp(-σ ω² + i ω t) * ĥ_ε(ω) → h_ε(t)` as `σ = 1/(m+1) → 0⁺`,
with uniform norm bound `≤ C`. -/
private theorem gaussian_mollifier_eval_and_tendsto
    {G : ℂ → ℂ} (hG_diff : Differentiable ℂ G) {C R : ℝ} (hC : 0 ≤ C) (_hR : 0 ≤ R)
    (hG_bd : ∀ t y : ℝ, ‖G ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (R * |y|))
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    let h : ℝ → ℂ := fun s => G (s : ℂ) * Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2)
    let hhat : ℝ → ℂ := fun ω => ∫ s : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * h s
    (∀ σ : ℝ, 0 < σ →
      ‖(((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ ω : ℝ, Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2 + Complex.I * (ω : ℂ) * (t : ℂ)) * hhat ω‖ ≤ C) ∧
    Tendsto (fun m : ℕ =>
      (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ ω : ℝ, Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2 +
          Complex.I * (ω : ℂ) * (t : ℂ)) * hhat ω)
      atTop (nhds (h t)) := by
  intro h hhat
  have hh_norm : ∀ s : ℝ, ‖h s‖ ≤ C * Real.exp (-ε * s ^ 2) := fun s => by
    dsimp [h]
    rw [norm_mul, Complex.norm_exp, re_neg_ofReal_mul_sq]
    have hGs : ‖G (s : ℂ)‖ ≤ C := by
      simpa only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, mul_zero,
        Real.exp_zero, mul_one] using hG_bd s 0
    exact mul_le_mul_of_nonneg_right hGs (Real.exp_pos _).le
  have hh_cont : Continuous h := by
    dsimp [h]
    have h1 : Continuous (fun s : ℝ => G (s : ℂ)) := hG_diff.continuous.comp Complex.continuous_ofReal
    have h2 : Continuous (fun s : ℝ => Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2)) := by fun_prop
    exact h1.mul h2
  -- Key Fubini identity for any `σ > 0`:
  -- `(2 π)⁻¹ * ∫ ω, exp(-σ ω² + i ω t) * hhat ω = (√π)⁻¹ * ∫ v, h(t - 2 √σ v) * exp(-v²)`.
  have hkernel : ∀ σ : ℝ, 0 < σ →
      (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
        (∫ ω : ℝ, Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2 + Complex.I * (ω : ℂ) * (t : ℂ)) * hhat ω) =
      (((Real.sqrt π)⁻¹ : ℝ) : ℂ) *
        ∫ v : ℝ, h (t - (2 * Real.sqrt σ) * v) * ((Real.exp (-v ^ 2) : ℝ) : ℂ) := by
    intro σ hσ
    -- Integrability of the joint `(ω, s)` function on `volume.prod volume`.
    have hjoint_cont : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-(σ : ℂ) * (p.1 : ℂ) ^ 2 + Complex.I * (p.1 : ℂ) * ((t - p.2 : ℝ) : ℂ)) *
          h p.2) := by
      have h1 : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-(σ : ℂ) * (p.1 : ℂ) ^ 2 + Complex.I * (p.1 : ℂ) * ((t - p.2 : ℝ) : ℂ))) := by
        fun_prop
      exact h1.mul (hh_cont.comp continuous_snd)
    have hjoint_int : Integrable (fun p : ℝ × ℝ =>
        Complex.exp (-(σ : ℂ) * (p.1 : ℂ) ^ 2 + Complex.I * (p.1 : ℂ) * ((t - p.2 : ℝ) : ℂ)) *
          h p.2) (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ =>
          Real.exp (-σ * p.1 ^ 2) * (C * Real.exp (-ε * p.2 ^ 2))) (volume.prod volume) :=
        (integrable_exp_neg_mul_sq hσ).mul_prod ((integrable_exp_neg_mul_sq hε).const_mul C)
      refine hdom.mono' hjoint_cont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [norm_mul, Complex.norm_exp, re_neg_ofReal_mul_sq_add_I]
      exact mul_le_mul_of_nonneg_left (hh_norm p.2) (Real.exp_pos _).le
    have hpull : ∀ ω : ℝ,
        Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2 + Complex.I * (ω : ℂ) * (t : ℂ)) * hhat ω =
        ∫ s : ℝ, Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2 + Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) *
          h s := fun ω => by
      dsimp [hhat]
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hswap := MeasureTheory.integral_integral_swap
      (f := fun ω s : ℝ =>
        Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2 + Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) * h s)
      hjoint_int
    have hgauss : ∀ s : ℝ,
        (∫ ω : ℝ, Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2 +
          Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) * h s) =
        h s * ((Real.sqrt (π / σ) * Real.exp (-(t - s) ^ 2 / (4 * σ)) : ℝ) : ℂ) := fun s => by
      rw [MeasureTheory.integral_mul_const]
      have hrew : (fun ω : ℝ =>
          Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2 + Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ))) =
          fun ω : ℝ => Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2 +
            Complex.I * ((t - s : ℝ) : ℂ) * (ω : ℂ)) :=
        funext fun ω => by congr 1; ring
      rw [hrew, integral_cexp_gaussian_fourier hσ (t - s), mul_comm]
    -- Translate `s ↦ t - s` and scale `u = (2 * √σ) * v`.
    have htrans : (∫ s : ℝ, h s * ((Real.sqrt (π / σ) * Real.exp (-(t - s) ^ 2 / (4 * σ)) : ℝ) : ℂ)) =
        ∫ u : ℝ, h (t - u) * ((Real.sqrt (π / σ) * Real.exp (-u ^ 2 / (4 * σ)) : ℝ) : ℂ) := by
      simpa only [sub_sub_cancel] using MeasureTheory.integral_sub_left_eq_self
        (fun u : ℝ => h (t - u) * ((Real.sqrt (π / σ) * Real.exp (-u ^ 2 / (4 * σ)) : ℝ) : ℂ))
        volume t
    set a : ℝ := 2 * Real.sqrt σ
    have ha_pos : 0 < a := by positivity
    have hscale := Measure.integral_comp_mul_left
      (fun u : ℝ => h (t - u) * ((Real.exp (-u ^ 2 / (4 * σ)) : ℝ) : ℂ)) a
    have hscale_simp : (∫ v : ℝ, h (t - a * v) * ((Real.exp (-v ^ 2) : ℝ) : ℂ)) =
        ((a⁻¹ : ℝ) : ℂ) * ∫ u : ℝ, h (t - u) * ((Real.exp (-u ^ 2 / (4 * σ)) : ℝ) : ℂ) := by
      have harg : (fun v : ℝ => h (t - a * v) * ((Real.exp (-(a * v) ^ 2 / (4 * σ)) : ℝ) : ℂ)) =
          fun v : ℝ => h (t - a * v) * ((Real.exp (-v ^ 2) : ℝ) : ℂ) := by
        ext v
        congr 3
        have ha2 : a ^ 2 = 4 * σ := by
          dsimp [a]; rw [mul_pow, Real.sq_sqrt hσ.le]; ring
        have : -(a * v) ^ 2 / (4 * σ) = -(a ^ 2 * v ^ 2) / (4 * σ) := by ring
        rw [this, ha2]; field_simp [hσ.ne']
      rw [← harg, hscale, abs_of_pos (inv_pos.mpr ha_pos), Complex.real_smul]
    have hcoef_eq : (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (π / σ) : ℝ) : ℂ) * ((a : ℝ) : ℂ) =
        (((Real.sqrt π)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hpi : 0 < π := Real.pi_pos
      have hsqrt_div : Real.sqrt (π / σ) = Real.sqrt π / Real.sqrt σ := Real.sqrt_div hpi.le σ
      have hpi_sq : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt hpi.le
      dsimp [a]
      rw [hsqrt_div]
      have hsq_pi_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      have hsq_s_ne : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.mpr hσ).ne'
      field_simp [hpi.ne', hsq_pi_ne, hsq_s_ne]
      linarith
    have hfactor : (∫ u : ℝ, h (t - u) * ((Real.sqrt (π / σ) * Real.exp (-u ^ 2 / (4 * σ)) : ℝ) : ℂ)) =
        ((Real.sqrt (π / σ) : ℝ) : ℂ) *
          ∫ u : ℝ, h (t - u) * ((Real.exp (-u ^ 2 / (4 * σ)) : ℝ) : ℂ) := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [Complex.ofReal_mul]; ring
    have ha_ne : ((a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have hscale_inv : (∫ u : ℝ, h (t - u) * ((Real.exp (-u ^ 2 / (4 * σ)) : ℝ) : ℂ)) =
        ((a : ℝ) : ℂ) * ∫ v : ℝ, h (t - a * v) * ((Real.exp (-v ^ 2) : ℝ) : ℂ) := by
      rw [hscale_simp, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha_pos.ne',
        Complex.ofReal_one, one_mul]
    calc (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
            ∫ ω : ℝ, Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2 + Complex.I * (ω : ℂ) * (t : ℂ)) * hhat ω
        = (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
            ∫ ω : ℝ, ∫ s : ℝ, Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2 +
              Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) * h s := by
          rw [integral_congr_ae (Eventually.of_forall hpull)]
      _ = (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
            ∫ s : ℝ, ∫ ω : ℝ, Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2 +
              Complex.I * (ω : ℂ) * ((t - s : ℝ) : ℂ)) * h s := by rw [hswap]
      _ = (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
            ∫ s : ℝ, h s * ((Real.sqrt (π / σ) * Real.exp (-(t - s) ^ 2 / (4 * σ)) : ℝ) : ℂ) := by
          rw [integral_congr_ae (Eventually.of_forall hgauss)]
      _ = (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (π / σ) : ℝ) : ℂ) *
              (((a : ℝ) : ℂ) * ∫ v : ℝ, h (t - a * v) * ((Real.exp (-v ^ 2) : ℝ) : ℂ))) := by
          rw [htrans, hfactor, hscale_inv]
      _ = ((((2 * π : ℝ)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (π / σ) : ℝ) : ℂ) * ((a : ℝ) : ℂ)) *
            ∫ v : ℝ, h (t - a * v) * ((Real.exp (-v ^ 2) : ℝ) : ℂ) := by ring
      _ = (((Real.sqrt π)⁻¹ : ℝ) : ℂ) *
            ∫ v : ℝ, h (t - (2 * Real.sqrt σ) * v) * ((Real.exp (-v ^ 2) : ℝ) : ℂ) := by
          rw [hcoef_eq]
  -- Bound `‖h s‖ ≤ C` uniformly on `ℝ`.
  have hh_le_C : ∀ s : ℝ, ‖h s‖ ≤ C := fun s => by
    have h1 := hh_norm s
    have h2 : Real.exp (-ε * s ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
    exact h1.trans (mul_le_of_le_one_right hC h2)
  constructor
  · -- Uniform norm bound `≤ C` for all `σ > 0`.
    intro σ hσ
    rw [hkernel σ hσ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))]
    have hint_v : Integrable (fun v : ℝ =>
        h (t - (2 * Real.sqrt σ) * v) * ((Real.exp (-v ^ 2) : ℝ) : ℂ)) volume := by
      have hc : Continuous (fun v : ℝ =>
          h (t - (2 * Real.sqrt σ) * v) * ((Real.exp (-v ^ 2) : ℝ) : ℂ)) := by
        have h1 : Continuous (fun v : ℝ => h (t - (2 * Real.sqrt σ) * v)) :=
          hh_cont.comp (continuous_const.sub (continuous_const.mul continuous_id))
        have h2 : Continuous (fun v : ℝ => ((Real.exp (-v ^ 2) : ℝ) : ℂ)) := by fun_prop
        exact h1.mul h2
      have hdom : Integrable (fun v : ℝ => C * Real.exp (-1 * v ^ 2)) volume :=
        (integrable_exp_neg_mul_sq zero_lt_one).const_mul C
      refine hdom.mono' hc.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_one_mul]
      exact mul_le_mul_of_nonneg_right (hh_le_C _) (Real.exp_pos _).le
    have hdom_int : Integrable (fun v : ℝ => C * Real.exp (-v ^ 2)) volume := by
      simpa [neg_one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul C
    calc (Real.sqrt π)⁻¹ *
            ‖∫ v : ℝ, h (t - (2 * Real.sqrt σ) * v) * ((Real.exp (-v ^ 2) : ℝ) : ℂ)‖
        ≤ (Real.sqrt π)⁻¹ *
            ∫ v : ℝ, ‖h (t - (2 * Real.sqrt σ) * v) * ((Real.exp (-v ^ 2) : ℝ) : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (by positivity)
      _ ≤ (Real.sqrt π)⁻¹ * ∫ v : ℝ, C * Real.exp (-v ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine MeasureTheory.integral_mono hint_v.norm hdom_int fun v => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hh_le_C _) (Real.exp_pos _).le
      _ = (Real.sqrt π)⁻¹ * (C * ∫ v : ℝ, Real.exp (-1 * v ^ 2)) := by
          rw [MeasureTheory.integral_const_mul]; simp
      _ = (Real.sqrt π)⁻¹ * (C * Real.sqrt π) := by
          rw [integral_gaussian 1, div_one]
      _ = C := by
          have hne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp [hne]
  · -- Convergence to `h t` as `σ_m = invSucc m → 0⁺`.
    have heq_seq : (fun m : ℕ =>
        (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
          ∫ ω : ℝ, Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2 +
            Complex.I * (ω : ℂ) * (t : ℂ)) * hhat ω) =
        fun m : ℕ => (((Real.sqrt π)⁻¹ : ℝ) : ℂ) *
          ∫ v : ℝ, h (t - (2 * Real.sqrt (invSucc m)) * v) *
            ((Real.exp (-v ^ 2) : ℝ) : ℂ) := by
      ext m
      exact hkernel (invSucc m) (invSucc_pos m)
    rw [heq_seq]
    have hdom_int : Integrable (fun v : ℝ => C * Real.exp (-v ^ 2)) volume := by
      simpa [neg_one_mul] using (integrable_exp_neg_mul_sq zero_lt_one).const_mul C
    have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (fun v : ℝ =>
        h (t - (2 * Real.sqrt (invSucc m)) * v) * ((Real.exp (-v ^ 2) : ℝ) : ℂ)) volume := by
      intro m
      have h1 : Continuous (fun v : ℝ => h (t - (2 * Real.sqrt (invSucc m)) * v)) :=
        hh_cont.comp (continuous_const.sub (continuous_const.mul continuous_id))
      have h2 : Continuous (fun v : ℝ => ((Real.exp (-v ^ 2) : ℝ) : ℂ)) := by fun_prop
      exact (h1.mul h2).aestronglyMeasurable
    have hF_bd : ∀ m : ℕ, ∀ᵐ v ∂volume,
        ‖h (t - (2 * Real.sqrt (invSucc m)) * v) * ((Real.exp (-v ^ 2) : ℝ) : ℂ)‖ ≤
          C * Real.exp (-v ^ 2) := fun m => Eventually.of_forall fun v => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hh_le_C _) (Real.exp_pos _).le
    have hF_lim : ∀ᵐ v ∂volume,
        Tendsto (fun m : ℕ =>
          h (t - (2 * Real.sqrt (invSucc m)) * v) * ((Real.exp (-v ^ 2) : ℝ) : ℂ))
          atTop (nhds (h t * ((Real.exp (-v ^ 2) : ℝ) : ℂ))) :=
      Eventually.of_forall fun v => by
        have harg : Tendsto (fun m : ℕ => t - (2 * Real.sqrt (invSucc m)) * v)
            atTop (nhds t) := by
          simpa [mul_zero, zero_mul, sub_zero] using
            tendsto_const_nhds.sub ((tendsto_sqrt_invSucc.const_mul 2).mul_const v)
        exact ((hh_cont.tendsto t).comp harg).mul_const _
    have hint_lim := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun v : ℝ => C * Real.exp (-v ^ 2)) hF_meas hdom_int hF_bd hF_lim
    have hval : (((Real.sqrt π)⁻¹ : ℝ) : ℂ) * (∫ v : ℝ, h t * ((Real.exp (-v ^ 2) : ℝ) : ℂ)) =
        h t := by
      rw [MeasureTheory.integral_const_mul]
      have h1 : (∫ v : ℝ, ((Real.exp (-v ^ 2) : ℝ) : ℂ)) = ((Real.sqrt π : ℝ) : ℂ) := by
        have h2 : Integrable (fun v : ℝ => Real.exp (-v ^ 2)) volume := by
          simpa [neg_one_mul] using integrable_exp_neg_mul_sq zero_lt_one
        change ∫ v : ℝ, Complex.ofRealCLM (Real.exp (-v ^ 2)) = _
        rw [Complex.ofRealCLM.integral_comp_comm h2]
        change ((∫ v : ℝ, Real.exp (-v ^ 2) : ℝ) : ℂ) = _
        have h3 : (∫ v : ℝ, Real.exp (-v ^ 2)) = ∫ v : ℝ, Real.exp (-1 * v ^ 2) := by simp
        rw [h3, integral_gaussian 1, div_one]
      rw [h1, ← mul_assoc, mul_comm (((Real.sqrt π)⁻¹ : ℝ) : ℂ) (h t), mul_assoc,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne',
        Complex.ofReal_one, mul_one]
    simpa only [hval] using hint_lim.const_mul (((Real.sqrt π)⁻¹ : ℝ) : ℂ)

/-- Exact Parseval identities for `h_ε(t) = G(t) * exp(-ε t²)` paired with `f ∈ L¹(ℝ)`:
`∫ t, (f t : ℂ) * h_ε(t) = (2 π)⁻¹ * ∫ ω, fourierReal f ω * ĥ_ε(ω)` and
`G(0) = (2 π)⁻¹ * ∫ ω, ĥ_ε(ω)`. -/
private theorem parseval_damped_identities
    {G : ℂ → ℂ} (hG_diff : Differentiable ℂ G) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hG_bd : ∀ t y : ℝ, ‖G ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (R * |y|))
    {f : ℝ → ℝ} (hf : Integrable f volume) {ε : ℝ} (hε : 0 < ε) :
    let h : ℝ → ℂ := fun s => G (s : ℂ) * Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2)
    let hhat : ℝ → ℂ := fun ω => ∫ s : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * h s
    (∫ t : ℝ, (f t : ℂ) * h t) =
      (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) * ∫ ω : ℝ, fourierReal f ω * hhat ω ∧
    G 0 = (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) * ∫ ω : ℝ, hhat ω := by
  intro h hhat
  have hhhat_int : Integrable hhat volume := by
    have h0 := integrable_dampedFourier hG_diff hC hR hG_bd hε
    refine h0.congr (Eventually.of_forall fun ω => ?_)
    dsimp [hhat, h]
    refine integral_congr_ae (Eventually.of_forall fun s => by ring)
  -- Second identity: `G 0 = (2 π)⁻¹ * ∫ ω, hhat ω`.
  have hG0_id : G 0 = (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) * ∫ ω : ℝ, hhat ω := by
    have hL : Tendsto (fun m : ℕ =>
        (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
          ∫ ω : ℝ, Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2 +
            Complex.I * (ω : ℂ) * ((0 : ℝ) : ℂ)) * hhat ω)
        atTop (nhds (G 0)) := by
      have h0 := (gaussian_mollifier_eval_and_tendsto hG_diff hC hR hG_bd hε 0).2
      have h0_eq : G ((0 : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * ((0 : ℝ) : ℂ) ^ 2) = G 0 := by
        simp only [Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
          Complex.exp_zero, mul_one]
      simpa only [h0_eq] using h0
    have hR : Tendsto (fun m : ℕ =>
        (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
          ∫ ω : ℝ, Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2 +
            Complex.I * (ω : ℂ) * ((0 : ℝ) : ℂ)) * hhat ω)
        atTop (nhds ((((2 * π : ℝ)⁻¹ : ℝ) : ℂ) * ∫ ω : ℝ, hhat ω)) := by
      have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
        (F := fun (m : ℕ) (ω : ℝ) =>
          Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2 + Complex.I * (ω : ℂ) * ((0 : ℝ) : ℂ)) *
            hhat ω)
        (fun ω : ℝ => ‖hhat ω‖)
        (fun m => by
          have hc : Continuous (fun ω : ℝ =>
              Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2 +
                Complex.I * (ω : ℂ) * ((0 : ℝ) : ℂ))) := by fun_prop
          exact hc.aestronglyMeasurable.mul hhhat_int.aestronglyMeasurable)
        hhhat_int.norm
        (fun m => Eventually.of_forall fun ω => by
          rw [norm_mul, Complex.norm_exp, re_neg_ofReal_mul_sq_add_I]
          have hle1 : Real.exp (-(invSucc m) * ω ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ω, invSucc_pos m])
          exact mul_le_of_le_one_left (norm_nonneg _) hle1)
        (Eventually.of_forall fun ω => by
          have hexp1 : Tendsto (fun m : ℕ =>
              Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2 +
                Complex.I * (ω : ℂ) * ((0 : ℝ) : ℂ))) atTop (nhds 1) := by
            simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
              tendsto_cexp_neg_invSucc_mul ((ω : ℂ) ^ 2)
          simpa only [one_mul] using hexp1.mul_const (hhat ω))
      exact hdom.const_mul _
    exact tendsto_nhds_unique hL hR
  -- First identity: `∫ t, (f t : ℂ) * h t = (2 π)⁻¹ * ∫ ω, fourierReal f ω * hhat ω`.
  have hFub : ∀ m : ℕ,
      (∫ t : ℝ, (f t : ℂ) * ((((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ ω : ℝ, Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2 +
          Complex.I * (ω : ℂ) * (t : ℂ)) * hhat ω)) =
      (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ ω : ℝ, Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2) *
          fourierReal f ω * hhat ω := by
    intro m
    set σ : ℝ := invSucc m
    have hσ : 0 < σ := invSucc_pos m
    have hfc_int : Integrable (fun t : ℝ => (f t : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hf
    have hω_int : Integrable (fun ω : ℝ =>
        Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2) * hhat ω) volume := by
      have hc : Continuous (fun ω : ℝ => Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2)) := by fun_prop
      refine hhhat_int.norm.mono' (hc.aestronglyMeasurable.mul hhhat_int.aestronglyMeasurable)
        (Eventually.of_forall fun ω => ?_)
      rw [norm_mul, Complex.norm_exp, re_neg_ofReal_mul_sq]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ω]))
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        Complex.exp (Complex.I * (p.2 : ℂ) * (p.1 : ℂ)) *
          ((f p.1 : ℂ) * (Complex.exp (-(σ : ℂ) * (p.2 : ℂ) ^ 2) * hhat p.2)))
        (volume.prod volume) := by
      have hbase := hfc_int.mul_prod hω_int
      have hc_phase : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * (p.2 : ℂ) * (p.1 : ℂ))) := by fun_prop
      refine hbase.norm.mono' (hc_phase.aestronglyMeasurable.mul hbase.aestronglyMeasurable)
        (Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_cexp_I_mul_real, one_mul]
    have hswap := MeasureTheory.integral_integral_swap
      (f := fun t ω : ℝ =>
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((f t : ℂ) * (Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2) * hhat ω)))
      hprod_int
    have hLHS_rew : ∀ t : ℝ,
        (f t : ℂ) * ((((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
          ∫ ω : ℝ, Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2 + Complex.I * (ω : ℂ) * (t : ℂ)) * hhat ω) =
        (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
          ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
            ((f t : ℂ) * (Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2) * hhat ω)) := fun t => by
      rw [← mul_assoc, mul_comm (f t : ℂ), mul_assoc, ← MeasureTheory.integral_const_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [Complex.exp_add]; ring
    have hRHS_rew : ∀ ω : ℝ,
        (∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((f t : ℂ) * (Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2) * hhat ω))) =
        Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2) * fourierReal f ω * hhat ω := fun ω => by
      dsimp [fourierReal]
      have h1 : (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((f t : ℂ) * (Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2) * hhat ω))) =
          fun t : ℝ => (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f t : ℂ)) *
            (Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2) * hhat ω) := funext fun t => by ring
      rw [h1, MeasureTheory.integral_mul_const]; ring
    calc ∫ t : ℝ, (f t : ℂ) * ((((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
            ∫ ω : ℝ, Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2 +
              Complex.I * (ω : ℂ) * (t : ℂ)) * hhat ω)
        = ∫ t : ℝ, (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
            ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
              ((f t : ℂ) * (Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2) * hhat ω)) :=
          integral_congr_ae (Eventually.of_forall hLHS_rew)
      _ = (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
            ∫ t : ℝ, ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
              ((f t : ℂ) * (Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2) * hhat ω)) :=
          MeasureTheory.integral_const_mul _ _
      _ = (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
            ∫ ω : ℝ, ∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
              ((f t : ℂ) * (Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2) * hhat ω)) := by rw [hswap]
      _ = (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
            ∫ ω : ℝ, Complex.exp (-(σ : ℂ) * (ω : ℂ) ^ 2) * fourierReal f ω * hhat ω := by
          congr 1; exact integral_congr_ae (Eventually.of_forall hRHS_rew)
  -- Pass `m → ∞` on both sides via dominated convergence.
  have hLHS_lim : Tendsto (fun m : ℕ =>
      ∫ t : ℝ, (f t : ℂ) * ((((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ ω : ℝ, Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2 +
          Complex.I * (ω : ℂ) * (t : ℂ)) * hhat ω))
      atTop (nhds (∫ t : ℝ, (f t : ℂ) * h t)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t : ℝ => ‖f t‖ * C) ?_ (hf.norm.mul_const C) ?_ ?_
    · intro m
      have hfc_m : AEStronglyMeasurable (fun t : ℝ => (f t : ℂ)) volume :=
        (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable
      have hc_mol : Continuous (fun t : ℝ =>
          (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
            ∫ ω : ℝ, Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2 +
              Complex.I * (ω : ℂ) * (t : ℂ)) * hhat ω) := by
        refine continuous_const.mul ?_
        refine MeasureTheory.continuous_of_dominated (bound := fun ω => ‖hhat ω‖) ?_ ?_
          hhhat_int.norm ?_
        · intro t
          have hc : Continuous (fun ω : ℝ =>
              Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2 +
                Complex.I * (ω : ℂ) * (t : ℂ))) := by fun_prop
          exact hc.aestronglyMeasurable.mul hhhat_int.aestronglyMeasurable
        · intro t
          refine Eventually.of_forall fun ω => ?_
          rw [norm_mul, Complex.norm_exp, re_neg_ofReal_mul_sq_add_I]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ω, invSucc_pos m]))
        · exact Eventually.of_forall fun ω => by fun_prop
      exact hfc_m.mul hc_mol.aestronglyMeasurable
    · intro m
      refine Eventually.of_forall fun t => ?_
      rw [norm_mul, Complex.norm_real]
      have hbd := (gaussian_mollifier_eval_and_tendsto hG_diff hC hR hG_bd hε t).1
        (invSucc m) (invSucc_pos m)
      exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    · refine Eventually.of_forall fun t => ?_
      exact ((gaussian_mollifier_eval_and_tendsto hG_diff hC hR hG_bd hε t).2).const_mul (f t : ℂ)
  have hfhat_cont : Continuous (fourierReal f) := by
    refine MeasureTheory.continuous_of_dominated (bound := fun t => ‖f t‖) ?_ ?_ hf.norm ?_
    · intro ω
      have hc : Continuous (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by fun_prop
      exact hc.aestronglyMeasurable.mul (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable
    · intro ω
      refine Eventually.of_forall fun t => ?_
      rw [norm_mul, norm_cexp_I_mul_real, one_mul, Complex.norm_real]
    · exact Eventually.of_forall fun t => by fun_prop
  have hfhat_bd : ∀ ω : ℝ, ‖fourierReal f ω‖ ≤ ∫ t : ℝ, ‖f t‖ := fun ω => by
    dsimp [fourierReal]
    calc ‖∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f t : ℂ)‖
        ≤ ∫ t : ℝ, ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f t : ℂ)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, ‖f t‖ := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only
          rw [norm_mul, norm_cexp_I_mul_real, one_mul, Complex.norm_real]
  have hRHS_lim : Tendsto (fun m : ℕ =>
      (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ ω : ℝ, Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2) *
          fourierReal f ω * hhat ω)
      atTop (nhds ((((2 * π : ℝ)⁻¹ : ℝ) : ℂ) * ∫ ω : ℝ, fourierReal f ω * hhat ω)) := by
    set L : ℝ := ∫ t : ℝ, ‖f t‖
    have hL_nn : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun (m : ℕ) (ω : ℝ) =>
        Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2) * fourierReal f ω * hhat ω)
      (fun ω : ℝ => L * ‖hhat ω‖)
      (fun m => by
        have hc : Continuous (fun ω : ℝ =>
            Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2) * fourierReal f ω) := by
          have h1 : Continuous (fun ω : ℝ => Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2)) := by
            fun_prop
          exact h1.mul hfhat_cont
        exact hc.aestronglyMeasurable.mul hhhat_int.aestronglyMeasurable)
      (hhhat_int.norm.const_mul L)
      (fun m => Eventually.of_forall fun ω => by
        rw [norm_mul, norm_mul, Complex.norm_exp, re_neg_ofReal_mul_sq]
        have hle1 : Real.exp (-(invSucc m) * ω ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ω, invSucc_pos m])
        calc Real.exp (-(invSucc m) * ω ^ 2) * ‖fourierReal f ω‖ * ‖hhat ω‖
            ≤ 1 * L * ‖hhat ω‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              exact mul_le_mul hle1 (hfhat_bd ω) (norm_nonneg _) zero_le_one
          _ = L * ‖hhat ω‖ := by ring)
      (Eventually.of_forall fun ω => by
        have hexp1 := tendsto_cexp_neg_invSucc_mul ((ω : ℂ) ^ 2)
        simpa only [one_mul] using (hexp1.mul_const (fourierReal f ω)).mul_const (hhat ω))
    exact hdom.const_mul _
  have heq_fn : (fun m : ℕ =>
      ∫ t : ℝ, (f t : ℂ) * ((((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ ω : ℝ, Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2 +
          Complex.I * (ω : ℂ) * (t : ℂ)) * hhat ω)) =
      fun m : ℕ => (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ ω : ℝ, Complex.exp (-(invSucc m : ℂ) * (ω : ℂ) ^ 2) *
          fourierReal f ω * hhat ω := funext hFub
  rw [heq_fn] at hLHS_lim
  exact ⟨tendsto_nhds_unique hLHS_lim hRHS_lim, hG0_id⟩

end Parseval

/-! ## 4. Pure-Kernel Proof of `PaleyWienerBoundedGroupIdentity` (`C11a`) -/

section MainTheorem

/-- Pure-kernel proof of **C11a** (`PaleyWienerBoundedGroupIdentity.{u}`): for any bounded
skew-Hermitian operator `K` on a real Banach space `W` and any `f ∈ L¹(ℝ)` whose Fourier
transform equals `1` on `[-‖K‖ - δ, ‖K‖ + δ]` (`δ > 0`), `bochnerGroupConv K f x = x`. -/
theorem paleyWienerBoundedGroupIdentity_pure : PaleyWienerBoundedGroupIdentity.{u} := by
  intro W _ _ _ K hK f hf ⟨δ, hδ_pos, hf_one⟩ x
  -- Integrability of `t ↦ f t • exp(t • K) x` on `W`.
  have hcont_orb : Continuous (fun t : ℝ => NormedSpace.exp (t • K) x) := by
    have h1 : Continuous (fun t : ℝ => NormedSpace.exp (t • K)) := by
      have hrad : ∀ X : W →L[ℝ] W,
          X ∈ Metric.eball (0 : W →L[ℝ] W) (NormedSpace.expSeries ℝ (W →L[ℝ] W)).radius :=
        fun X => (NormedSpace.expSeries_radius_eq_top ℝ (W →L[ℝ] W)).symm ▸ edist_lt_top X 0
      rw [Metric.continuous_iff]
      intro t₀ ε hε
      set M : ℝ := ‖K‖ * Real.exp ‖K‖ + 1
      have hM_pos : 0 < M := by positivity
      refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun t ht => ?_⟩
      rw [Real.dist_eq] at ht
      have h1_le : |t - t₀| ≤ 1 := le_of_lt (lt_of_lt_of_le ht (min_le_left _ _))
      have hε_lt : |t - t₀| < ε / M := lt_of_lt_of_le ht (min_le_right _ _)
      have hcomm : Commute (t₀ • K) ((t - t₀) • K) := (Commute.refl K).smul_left _ |>.smul_right _
      have hsplit : NormedSpace.exp (t • K) =
          NormedSpace.exp (t₀ • K) * NormedSpace.exp ((t - t₀) • K) := by
        rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm (hrad _) (hrad _),
          ← add_smul, add_sub_cancel]
      have hnorm_t0 : ‖NormedSpace.exp (t₀ • K)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul, hK t₀ v]
      have hsub_le : ∀ X : W →L[ℝ] W, ‖NormedSpace.exp X - 1‖ ≤ ‖X‖ * Real.exp ‖X‖ := by
        intro X
        have hHas : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n) (NormedSpace.exp X) := by
          simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) X
        have hTail : HasSum (fun k : ℕ => (((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1))
            (NormedSpace.exp X - 1) := by
          have hsp := (hasSum_nat_add_iff' 1).mpr hHas
          simpa [Finset.sum_range_one, Nat.factorial_zero, pow_zero] using hsp
        have hReal : HasSum (fun k : ℕ => ‖X‖ ^ (k + 1) / ((k + 1).factorial : ℝ))
            (Real.exp ‖X‖ - 1) := by
          have h0 : HasSum (fun n : ℕ => ‖X‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖X‖) := by
            rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ‖X‖
          have hsp := (hasSum_nat_add_iff' 1).mpr h0
          simpa [Finset.sum_range_one, Nat.factorial_zero, pow_zero] using hsp
        have htm : ∀ k : ℕ, ‖(((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1)‖ ≤
            ‖X‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := fun k => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.succ_pos k)) (by positivity)
        have hns : Summable (fun k : ℕ => ‖(((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1)‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htm hReal.summable
        have hle1 : ‖NormedSpace.exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := by
          calc ‖NormedSpace.exp X - 1‖
              = ‖∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1)‖ := by rw [hTail.tsum_eq]
            _ ≤ ∑' k : ℕ, ‖(((k + 1).factorial : ℝ)⁻¹) • X ^ (k + 1)‖ := norm_tsum_le_tsum_norm hns
            _ ≤ ∑' k : ℕ, ‖X‖ ^ (k + 1) / ((k + 1).factorial : ℝ) :=
                hns.tsum_le_tsum htm hReal.summable
            _ = Real.exp ‖X‖ - 1 := hReal.tsum_eq
        have hle2 : Real.exp ‖X‖ - 1 ≤ ‖X‖ * Real.exp ‖X‖ := by
          have h1 : 1 - ‖X‖ ≤ Real.exp (-‖X‖) := by linarith [Real.add_one_le_exp (-‖X‖)]
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ‖X‖).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
          linarith
        exact hle1.trans hle2
      rw [dist_eq_norm, hsplit]
      have hfac : NormedSpace.exp (t₀ • K) * NormedSpace.exp ((t - t₀) • K) -
          NormedSpace.exp (t₀ • K) =
          NormedSpace.exp (t₀ • K) * (NormedSpace.exp ((t - t₀) • K) - 1) := by
        rw [mul_sub, mul_one]
      rw [hfac]
      have hXn : ‖(t - t₀) • K‖ = |t - t₀| * ‖K‖ := by rw [norm_smul, Real.norm_eq_abs]
      have hexp_le : Real.exp (|t - t₀| * ‖K‖) ≤ Real.exp ‖K‖ :=
        Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg K) h1_le)
      calc ‖NormedSpace.exp (t₀ • K) * (NormedSpace.exp ((t - t₀) • K) - 1)‖
          ≤ ‖NormedSpace.exp (t₀ • K)‖ * ‖NormedSpace.exp ((t - t₀) • K) - 1‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (|t - t₀| * ‖K‖ * Real.exp (|t - t₀| * ‖K‖)) := by
            refine mul_le_mul hnorm_t0 ?_ (norm_nonneg _) zero_le_one
            simpa only [hXn] using hsub_le ((t - t₀) • K)
        _ ≤ |t - t₀| * (‖K‖ * Real.exp ‖K‖) := by
            rw [one_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg K)) (abs_nonneg _)
        _ ≤ |t - t₀| * M := mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (abs_nonneg _)
        _ < ε := (lt_div_iff₀ hM_pos).mp hε_lt
    exact (ContinuousLinearMap.apply ℝ W x).continuous.comp h1
  have hint_conv : Integrable (fun t : ℝ => f t • NormedSpace.exp (t • K) x) volume := by
    refine (hf.norm.mul_const ‖x‖).mono'
      (hf.aestronglyMeasurable.smul hcont_orb.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [norm_smul, hK t x]
  -- Reduce to scalar pairing `φ (bochnerGroupConv K f x) = φ x` for all `φ : StrongDual ℝ W`.
  suffices hdual : ∀ φ : StrongDual ℝ W, φ (bochnerGroupConv K f x) = φ x by
    by_contra hne
    have hdiff_ne : bochnerGroupConv K f x - x ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨φ, _, hφ⟩ :=
      exists_dual_vector ℝ (bochnerGroupConv K f x - x) (norm_ne_zero_iff.mpr hdiff_ne)
    have h0 : φ (bochnerGroupConv K f x - x) = 0 := by rw [map_sub, hdual φ, sub_self]
    rw [h0] at hφ
    exact hdiff_ne (norm_eq_zero.mp hφ.symm)
  intro φ
  set G : ℂ → ℂ := groupEntire K φ x
  set C : ℝ := ‖φ‖ * ‖x‖
  set R : ℝ := ‖K‖
  have hC : 0 ≤ C := by positivity
  have hR : 0 ≤ R := norm_nonneg K
  have hG_diff : Differentiable ℂ G := differentiable_groupEntire K φ x
  have hG_bd : ∀ t y : ℝ, ‖G ((t : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (R * |y|) :=
    norm_groupEntire_le K hK φ x
  have hG_real : ∀ t : ℝ, G (t : ℂ) = (φ (NormedSpace.exp (t • K) x) : ℂ) :=
    groupEntire_real K φ x
  have hG0 : G 0 = (φ x : ℂ) := by
    have h := hG_real 0
    simpa [NormedSpace.exp_zero] using h
  -- Complex pairing equals `G 0` by taking `ε_n = invSucc n → 0⁺`.
  have hcomplex_eq : (∫ t : ℝ, (f t : ℂ) * G (t : ℂ)) = G 0 := by
    -- LHS limit: `∫ t, (f t : ℂ) * G t * exp(-ε_n t²) → ∫ t, (f t : ℂ) * G t`.
    have hLHS_lim : Tendsto (fun n : ℕ =>
        ∫ t : ℝ, (f t : ℂ) * (G (t : ℂ) * Complex.exp (-(invSucc n : ℂ) * (t : ℂ) ^ 2)))
        atTop (nhds (∫ t : ℝ, (f t : ℂ) * G (t : ℂ))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun t : ℝ => ‖f t‖ * C) ?_ (hf.norm.mul_const C) ?_ ?_
      · intro n
        have h1 := (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable
        have h2 : Continuous (fun t : ℝ =>
            G (t : ℂ) * Complex.exp (-(invSucc n : ℂ) * (t : ℂ) ^ 2)) := by
          have ha : Continuous (fun t : ℝ => G (t : ℂ)) :=
            hG_diff.continuous.comp Complex.continuous_ofReal
          have hb : Continuous (fun t : ℝ => Complex.exp (-(invSucc n : ℂ) * (t : ℂ) ^ 2)) := by
            fun_prop
          exact ha.mul hb
        exact h1.mul h2.aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun t => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp, re_neg_ofReal_mul_sq]
        have hGt : ‖G (t : ℂ)‖ ≤ C := by
          simpa only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, mul_zero,
            Real.exp_zero, mul_one] using hG_bd t 0
        have hexp1 : Real.exp (-(invSucc n) * t ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t, invSucc_pos n])
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC hexp1 |>.trans'
          (mul_le_mul_of_nonneg_right hGt (Real.exp_pos _).le)) (norm_nonneg _)
      · refine Eventually.of_forall fun t => ?_
        have hexp1 := tendsto_cexp_neg_invSucc_mul ((t : ℂ) ^ 2)
        simpa only [mul_one] using (hexp1.const_mul (G (t : ℂ))).const_mul (f t : ℂ)
    -- Bound the difference from `G 0` using `parseval_damped_identities` + exponential tail decay.
    set L : ℝ := (∫ t : ℝ, ‖f t‖) + 1
    have hL_def : L = (∫ t : ℝ, ‖f t‖) + 1 := rfl
    have hL_nn : 0 ≤ L := by
      have : 0 ≤ ∫ t : ℝ, ‖f t‖ := integral_nonneg fun _ => norm_nonneg _
      linarith
    have hfhat_bd : ∀ ω : ℝ, ‖fourierReal f ω‖ ≤ ∫ t : ℝ, ‖f t‖ := fun ω => by
      dsimp [fourierReal]
      calc ‖∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f t : ℂ)‖
          ≤ ∫ t : ℝ, ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f t : ℂ)‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ t : ℝ, ‖f t‖ := by
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            dsimp only
            rw [norm_mul, norm_cexp_I_mul_real, one_mul, Complex.norm_real]
    have hfhat_sub_bd : ∀ ω : ℝ, ‖fourierReal f ω - 1‖ ≤ L := fun ω => by
      have h1 := hfhat_bd ω
      calc ‖fourierReal f ω - 1‖ ≤ ‖fourierReal f ω‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ L := by rw [norm_one, hL_def]; linarith
    -- Base integrable tail kernel `g(ω) = exp(-(ω-R)²/8) + exp(-(ω+R)²/8)`.
    let g_tail : ℝ → ℝ := fun ω =>
      Real.exp (-(1 / 8 : ℝ) * (ω - R) ^ 2) + Real.exp (-(1 / 8 : ℝ) * (ω + R) ^ 2)
    have hg_tail_int : Integrable g_tail volume := by
      have hb : Integrable (fun x : ℝ => Real.exp (-(1 / 8 : ℝ) * x ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by norm_num)
      exact (hb.comp_sub_right R).add (hb.comp_add_right R)
    set I_tail : ℝ := ∫ ω : ℝ, g_tail ω
    have hI_tail_nn : 0 ≤ I_tail := integral_nonneg fun ω => by
      dsimp [g_tail]; positivity
    have hdiff_le : ∀ n : ℕ,
        ‖(∫ t : ℝ, (f t : ℂ) * (G (t : ℂ) * Complex.exp (-(invSucc n : ℂ) * (t : ℂ) ^ 2))) -
          G 0‖ ≤
        ((2 * π)⁻¹ * L * C * I_tail * (8 * Real.sqrt π / δ ^ 2)) *
          Real.sqrt (invSucc n) := by
      intro n
      set ε : ℝ := invSucc n
      have hε_pos : 0 < ε := invSucc_pos n
      have hε_le1 : ε ≤ 1 := invSucc_le_one n
      have hp := parseval_damped_identities hG_diff hC hR hG_bd hf hε_pos
      let hhat : ℝ → ℂ := fun ω =>
        ∫ s : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) *
          (G (s : ℂ) * Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2))
      have hhhat_int : Integrable hhat volume := by
        have h0 := integrable_dampedFourier hG_diff hC hR hG_bd hε_pos
        refine h0.congr (Eventually.of_forall fun ω =>
          integral_congr_ae (Eventually.of_forall fun s => by ring))
      have hfhat_cont : Continuous (fourierReal f) := by
        refine MeasureTheory.continuous_of_dominated (bound := fun t => ‖f t‖) ?_ ?_ hf.norm ?_
        · intro ω
          have hc : Continuous (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by
            fun_prop
          exact hc.aestronglyMeasurable.mul
            (Complex.ofRealCLM.integrable_comp hf).aestronglyMeasurable
        · intro ω
          refine Eventually.of_forall fun t => ?_
          rw [norm_mul, norm_cexp_I_mul_real, one_mul, Complex.norm_real]
        · exact Eventually.of_forall fun t => by fun_prop
      have hfh_int : Integrable (fun ω : ℝ => fourierReal f ω * hhat ω) volume := by
        refine (hhhat_int.norm.const_mul L).mono'
          (hfhat_cont.aestronglyMeasurable.mul hhhat_int.aestronglyMeasurable)
          (Eventually.of_forall fun ω => ?_)
        rw [norm_mul]
        have hle : ‖fourierReal f ω‖ ≤ L := by linarith [hfhat_bd ω, hL_def]
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      have hsub_eq :
          (∫ t : ℝ, (f t : ℂ) * (G (t : ℂ) * Complex.exp (-(ε : ℂ) * (t : ℂ) ^ 2))) - G 0 =
          (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) * ∫ ω : ℝ, (fourierReal f ω - 1) * hhat ω := by
        rw [hp.1, hp.2, ← mul_sub, ← MeasureTheory.integral_sub hfh_int hhhat_int]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun ω => by
          change fourierReal f ω * hhat ω - hhat ω = (fourierReal f ω - 1) * hhat ω; ring)
      rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * π))]
      -- Pointwise bound on `‖(fourierReal f ω - 1) * hhat ω‖` for every `ω : ℝ`.
      have hpt : ∀ ω : ℝ,
          ‖(fourierReal f ω - 1) * hhat ω‖ ≤
          (L * C * Real.sqrt (π / ε) * Real.exp (-δ ^ 2 / (8 * ε))) * g_tail ω := by
        intro ω
        by_cases hω : |ω| ≤ R + δ
        · rw [hf_one ω hω, sub_self, zero_mul, norm_zero]
          have hg_nn : 0 ≤ g_tail ω := by dsimp [g_tail]; positivity
          positivity
        · push Not at hω
          have hωR : R < |ω| := by linarith
          have hdec := norm_dampedFourier_decay hG_diff hC hR hG_bd hε_pos hωR
          have hhhat_eq : hhat ω =
              ∫ s : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * G (s : ℂ) *
                Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2) :=
            integral_congr_ae (Eventually.of_forall fun s => by dsimp only; ring)
          rw [norm_mul, hhhat_eq]
          have hsplit_exp : Real.exp (-(|ω| - R) ^ 2 / (4 * ε)) ≤
              Real.exp (-δ ^ 2 / (8 * ε)) * g_tail ω := by
            have h1 : δ ^ 2 / (8 * ε) + (|ω| - R) ^ 2 / 8 ≤ (|ω| - R) ^ 2 / (4 * ε) := by
              have hδ_le : δ ^ 2 ≤ (|ω| - R) ^ 2 :=
                pow_le_pow_left₀ hδ_pos.le (by linarith) 2
              have hdiv1 : δ ^ 2 / (8 * ε) ≤ (|ω| - R) ^ 2 / (8 * ε) :=
                div_le_div_of_nonneg_right hδ_le (by positivity)
              have hdiv2 : (|ω| - R) ^ 2 / 8 ≤ (|ω| - R) ^ 2 / (8 * ε) := by
                have h8ε : 8 * ε ≤ 8 := by linarith
                exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h8ε
              have hsum : (|ω| - R) ^ 2 / (8 * ε) + (|ω| - R) ^ 2 / (8 * ε) =
                  (|ω| - R) ^ 2 / (4 * ε) := by field_simp [hε_pos.ne']; ring
              linarith
            have h2 : Real.exp (-(|ω| - R) ^ 2 / (4 * ε)) ≤
                Real.exp (-δ ^ 2 / (8 * ε)) * Real.exp (-(1 / 8 : ℝ) * (|ω| - R) ^ 2) := by
              rw [← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have ha1 : -(|ω| - R) ^ 2 / (4 * ε) = -((|ω| - R) ^ 2 / (4 * ε)) := by ring
              have ha2 : -δ ^ 2 / (8 * ε) = -(δ ^ 2 / (8 * ε)) := by ring
              have ha3 : -(1 / 8 : ℝ) * (|ω| - R) ^ 2 = -((|ω| - R) ^ 2 / 8) := by ring
              linarith
            have h3 : Real.exp (-(1 / 8 : ℝ) * (|ω| - R) ^ 2) ≤ g_tail ω := by
              dsimp [g_tail]
              rcases le_total 0 ω with h0 | h0
              · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-(1 / 8 : ℝ) * (ω + R) ^ 2)]
              · have heq : (|ω| - R) ^ 2 = (ω + R) ^ 2 := by rw [abs_of_nonpos h0]; ring
                rw [heq]; linarith [Real.exp_pos (-(1 / 8 : ℝ) * (ω - R) ^ 2)]
            exact h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
          calc ‖fourierReal f ω - 1‖ * ‖∫ s : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) *
                  G (s : ℂ) * Complex.exp (-(ε : ℂ) * (s : ℂ) ^ 2)‖
              ≤ L * (C * Real.sqrt (π / ε) * Real.exp (-(|ω| - R) ^ 2 / (4 * ε))) :=
                mul_le_mul (hfhat_sub_bd ω) hdec (norm_nonneg _) hL_nn
            _ ≤ L * (C * Real.sqrt (π / ε) * (Real.exp (-δ ^ 2 / (8 * ε)) * g_tail ω)) := by
                refine mul_le_mul_of_nonneg_left ?_ hL_nn
                exact mul_le_mul_of_nonneg_left hsplit_exp (by positivity)
            _ = (L * C * Real.sqrt (π / ε) * Real.exp (-δ ^ 2 / (8 * ε))) * g_tail ω := by ring
      have hexp_inv : Real.sqrt (π / ε) * Real.exp (-δ ^ 2 / (8 * ε)) ≤
          (8 * Real.sqrt π / δ ^ 2) * Real.sqrt ε := by
        have h1 : δ ^ 2 / (8 * ε) ≤ Real.exp (δ ^ 2 / (8 * ε)) := by
          linarith [Real.add_one_le_exp (δ ^ 2 / (8 * ε))]
        have h2 : Real.exp (-δ ^ 2 / (8 * ε)) ≤ 8 * ε / δ ^ 2 := by
          have hpos_x : 0 < δ ^ 2 / (8 * ε) := by positivity
          have hinv := inv_anti₀ hpos_x h1
          have hrew : Real.exp (-δ ^ 2 / (8 * ε)) = (Real.exp (δ ^ 2 / (8 * ε)))⁻¹ := by
            rw [← Real.exp_neg]; congr 1; ring
          have hinv2 : (δ ^ 2 / (8 * ε))⁻¹ = 8 * ε / δ ^ 2 := by field_simp [hδ_pos.ne', hε_pos.ne']
          linarith
        have hsqrt_div : Real.sqrt (π / ε) = Real.sqrt π / Real.sqrt ε := Real.sqrt_div Real.pi_pos.le ε
        calc Real.sqrt (π / ε) * Real.exp (-δ ^ 2 / (8 * ε))
            ≤ Real.sqrt (π / ε) * (8 * ε / δ ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
          _ = (8 * Real.sqrt π / δ ^ 2) * Real.sqrt ε := by
              have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
              have hsq_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε_pos).ne'
              have h8 : 8 * ε = 8 * (Real.sqrt ε * Real.sqrt ε) := by rw [hsq]
              rw [hsqrt_div, h8]
              have hmul_div :
                  Real.sqrt π / Real.sqrt ε * (8 * (Real.sqrt ε * Real.sqrt ε) / δ ^ 2) =
                  (8 * Real.sqrt π / δ ^ 2) * (Real.sqrt ε * Real.sqrt ε / Real.sqrt ε) := by ring
              rw [hmul_div, mul_div_cancel_right₀ _ hsq_ne]
      have hsub_int : Integrable (fun ω : ℝ => (fourierReal f ω - 1) * hhat ω) volume := by
        have h1 := hfh_int.sub hhhat_int
        exact h1.congr (Eventually.of_forall fun ω => by
          change fourierReal f ω * hhat ω - hhat ω = (fourierReal f ω - 1) * hhat ω; ring)
      calc (2 * π)⁻¹ * ‖∫ ω : ℝ, (fourierReal f ω - 1) * hhat ω‖
          ≤ (2 * π)⁻¹ * ∫ ω : ℝ, ‖(fourierReal f ω - 1) * hhat ω‖ :=
            mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (by positivity)
        _ ≤ (2 * π)⁻¹ * ∫ ω : ℝ,
              (L * C * Real.sqrt (π / ε) * Real.exp (-δ ^ 2 / (8 * ε))) * g_tail ω := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact MeasureTheory.integral_mono hsub_int.norm (hg_tail_int.const_mul _) hpt
        _ = (2 * π)⁻¹ * ((L * C * Real.sqrt (π / ε) * Real.exp (-δ ^ 2 / (8 * ε))) * I_tail) := by
            rw [MeasureTheory.integral_const_mul]
        _ = ((2 * π)⁻¹ * L * C * I_tail) * (Real.sqrt (π / ε) * Real.exp (-δ ^ 2 / (8 * ε))) := by
            ring
        _ ≤ ((2 * π)⁻¹ * L * C * I_tail) * ((8 * Real.sqrt π / δ ^ 2) * Real.sqrt ε) :=
            mul_le_mul_of_nonneg_left hexp_inv (by positivity)
        _ = ((2 * π)⁻¹ * L * C * I_tail * (8 * Real.sqrt π / δ ^ 2)) * Real.sqrt ε := by ring
    have hrhs_tend : Tendsto (fun n : ℕ =>
        ((2 * π)⁻¹ * L * C * I_tail * (8 * Real.sqrt π / δ ^ 2)) *
          Real.sqrt (invSucc n)) atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_sqrt_invSucc.const_mul _
    have hdiff_tend : Tendsto (fun n : ℕ =>
        (∫ t : ℝ, (f t : ℂ) * (G (t : ℂ) * Complex.exp (-(invSucc n : ℂ) * (t : ℂ) ^ 2))) -
          G 0) atTop (nhds 0) :=
      squeeze_zero_norm hdiff_le hrhs_tend
    exact sub_eq_zero.mp (tendsto_nhds_unique (hLHS_lim.sub tendsto_const_nhds) hdiff_tend)
  -- Take real parts to recover `φ (bochnerGroupConv K f x) = φ x`.
  have hreal_int : Integrable (fun t : ℝ => f t * φ (NormedSpace.exp (t • K) x)) volume := by
    have h1 := φ.integrable_comp hint_conv
    refine h1.congr (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [map_smul, smul_eq_mul]
  have hre_lhs : (∫ t : ℝ, (f t : ℂ) * G (t : ℂ)) =
      ((∫ t : ℝ, f t * φ (NormedSpace.exp (t • K) x) : ℝ) : ℂ) := by
    have hrew : (fun t : ℝ => (f t : ℂ) * G (t : ℂ)) =
        fun t : ℝ => Complex.ofRealCLM (f t * φ (NormedSpace.exp (t • K) x)) := by
      ext t; rw [hG_real t]; simp [Complex.ofReal_mul]
    rw [hrew, Complex.ofRealCLM.integral_comp_comm hreal_int]
    rfl
  rw [hre_lhs, hG0] at hcomplex_eq
  have hreal_eq : (∫ t : ℝ, f t * φ (NormedSpace.exp (t • K) x)) = φ x :=
    Complex.ofReal_injective hcomplex_eq
  have hφ_pull : φ (bochnerGroupConv K f x) = ∫ t : ℝ, f t * φ (NormedSpace.exp (t • K) x) := by
    dsimp [bochnerGroupConv]
    rw [← φ.integral_comp_comm hint_conv]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [map_smul, smul_eq_mul]
  rw [hφ_pull, hreal_eq]

end MainTheorem

end MicrotransitiveBanachSpacesAreHilbert.Problem15

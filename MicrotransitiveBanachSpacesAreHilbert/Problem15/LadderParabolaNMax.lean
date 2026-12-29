/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.StatementDefs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Tactic

/-!
# Part II Theorem B3 & Theorem B5: Parabola, ODE Barrier, Ladder Rigidity, Lie Newton–Schulz, Spectral Gap & Dyadic Weights (`LadderParabolaNMax`)

Pure-kernel proofs (zero external citations):
1. `p15_ladder_parabola_and_ode_barrier`:
   - Exact parabola identity `2 p_k^{(r)} - p_{k-1}^{(r)} - p_{k+1}^{(r)} = 1`.
   - For `C₀ > 1`, `t ≥ 0` and `ε > 0`, take `c_ε = (1 + ε)c` and `c(t) = (1 - (1 - 1 / C₀) e^{-2 t})⁻¹`: derivative
     `c'(t) = 2 c(t)(1 - c(t))`, bounds `1 < c(t) ≤ C₀`, `c(t) → 1` as `t → ∞`, and
     strict barrier gap `2 c_ε(1 - c_ε) - c_ε' = -2 ε(1 + ε) c² < 0`.
   - Exact interior-block ladder rigidity contradiction (Theorem B3(2)(a)).
2. `p15_lie_newton_schulz_and_nmax_and_dyadic`:
   - Lie Newton–Schulz scalar recurrence `p(r) = (3/2) r - r^3` monotone convergence to `1 / √2`
     for every `r ∈ (0, 1 / √2]`.
   - Spin-`j` spectral gap `(2j - 1)² / 8 > 0` for `j ≥ 3/2` on `S²`.
   - For positive integer `j_max` and `k = Nat.log 2 j_max`, the integer weights of magnitude
     at most `j_max` divisible by `2^k` lie in `{-2^k, 0, 2^k}`. If the weights `2s - twoJ`
     for `s = 0, …, twoJ` are nonzero and equal in absolute value, then `twoJ = 1`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology

section ParabolaAndODE

/-- Exact parabola identity `2 p_k^{(r)} - p_{k-1}^{(r)} - p_{k+1}^{(r)} = 1` for `1 ≤ k ≤ r`. -/
theorem parabola_identity (k r : ℕ) (hk1 : 1 ≤ k) (_hkr : k ≤ r) :
    2 * parabolaWeight k r - parabolaWeight (k - 1) r - parabolaWeight (k + 1) r = 1 := by
  simp only [parabolaWeight]
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
  rw [hk_cast]
  push_cast
  ring

/-- Denominator positivity for `odeBarrier C₀ t` when `1 < C₀` and `0 ≤ t`. -/
theorem odeBarrier_denom_pos {C₀ t : ℝ} (hC : 1 < C₀) (ht : 0 ≤ t) :
    0 < 1 - (1 - 1 / C₀) * Real.exp (-2 * t) := by
  have hCpos : 0 < C₀ := by linarith
  have hfrac : 1 / C₀ < 1 := (div_lt_one hCpos).mpr hC
  have h1m_pos : 0 < 1 - 1 / C₀ := by linarith
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hmul : (1 - 1 / C₀) * Real.exp (-2 * t) ≤ 1 - 1 / C₀ := by
    nlinarith
  have hinv_pos : 0 < 1 / C₀ := div_pos one_pos hCpos
  linarith

/-- Derivative, strict lower bound `> 1`, and upper bound `≤ C₀` of `odeBarrier C₀`. -/
theorem odeBarrier_properties {C₀ t : ℝ} (hC : 1 < C₀) (ht : 0 ≤ t) :
    HasDerivAt (odeBarrier C₀) (2 * odeBarrier C₀ t * (1 - odeBarrier C₀ t)) t ∧
    1 < odeBarrier C₀ t ∧ odeBarrier C₀ t ≤ C₀ := by
  have hCpos : 0 < C₀ := by linarith
  have hden_pos : 0 < 1 - (1 - 1 / C₀) * Real.exp (-2 * t) := odeBarrier_denom_pos hC ht
  have hden_ne : 1 - (1 - 1 / C₀) * Real.exp (-2 * t) ≠ 0 := ne_of_gt hden_pos
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have h1m_pos : 0 < 1 - 1 / C₀ := by
    have : 1 / C₀ < 1 := (div_lt_one hCpos).mpr hC
    linarith
  have hden_lt1 : 1 - (1 - 1 / C₀) * Real.exp (-2 * t) < 1 := by
    have : 0 < (1 - 1 / C₀) * Real.exp (-2 * t) := mul_pos h1m_pos hexp_pos
    linarith
  have hden_ge : 1 / C₀ ≤ 1 - (1 - 1 / C₀) * Real.exp (-2 * t) := by
    have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hgt1 : 1 < odeBarrier C₀ t := by
    rw [odeBarrier, one_lt_inv₀ hden_pos]
    exact hden_lt1
  have hleC : odeBarrier C₀ t ≤ C₀ := by
    rw [odeBarrier, inv_le_comm₀ hden_pos hCpos]
    simpa [one_div] using hden_ge
  have hderiv : HasDerivAt (odeBarrier C₀) (2 * odeBarrier C₀ t * (1 - odeBarrier C₀ t)) t := by
    have h1 : HasDerivAt (fun s => -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun s => Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t :=
      h1.exp
    have h3 : HasDerivAt (fun s => (1 - 1 / C₀) * Real.exp (-2 * s))
        ((1 - 1 / C₀) * (Real.exp (-2 * t) * (-2))) t :=
      h2.const_mul (1 - 1 / C₀)
    have h4 : HasDerivAt (fun s => 1 - (1 - 1 / C₀) * Real.exp (-2 * s))
        (0 - (1 - 1 / C₀) * (Real.exp (-2 * t) * (-2))) t :=
      (hasDerivAt_const t (1 : ℝ)).sub h3
    have h5 := h4.inv hden_ne
    have h5' : HasDerivAt (odeBarrier C₀)
        (-(0 - (1 - 1 / C₀) * (Real.exp (-2 * t) * -2)) /
          (1 - (1 - 1 / C₀) * Real.exp (-2 * t)) ^ 2) t := h5
    convert h5' using 1
    set d : ℝ := 1 - (1 - 1 / C₀) * Real.exp (-2 * t) with hd_def
    change 2 * d⁻¹ * (1 - d⁻¹) = -(0 - (1 - 1 / C₀) * (Real.exp (-2 * t) * -2)) / d ^ 2
    have hd1 : -(1 - 1 / C₀) * Real.exp (-2 * t) = d - 1 := by rw [hd_def]; ring
    have hnum : -(0 - (1 - 1 / C₀) * (Real.exp (-2 * t) * -2)) = 2 * (d - 1) := by
      have : -(0 - (1 - 1 / C₀) * (Real.exp (-2 * t) * -2)) =
          2 * (-(1 - 1 / C₀) * Real.exp (-2 * t)) := by ring
      linarith
    rw [hnum]
    field_simp [hden_ne]
  exact ⟨hderiv, hgt1, hleC⟩

/-- Limit `odeBarrier C₀ t → 1` as `t → ∞`. -/
theorem odeBarrier_tendsto {C₀ : ℝ} (_hC : 1 < C₀) :
    Tendsto (odeBarrier C₀) atTop (nhds 1) := by
  have hlin : Tendsto (fun t : ℝ => -2 * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
  have hexp : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hden : Tendsto (fun t : ℝ => 1 - (1 - 1 / C₀) * Real.exp (-2 * t)) atTop (nhds 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (hexp.const_mul (1 - 1 / C₀))
    simpa using this
  have hinv := hden.inv₀ one_ne_zero
  rw [inv_one] at hinv
  exact hinv

/-- Exact interior-block ladder rigidity contradiction (Theorem B3(2)(a)). -/
theorem ladder_interior_contradiction
    (r k : ℕ) (lam δ : ℝ) (hr : 1 ≤ r) (hk1 : 1 ≤ k) (_hkr : k ≤ r - 1)
    (hlam : (r : ℝ) / 2 ≤ lam) (hδ : δ ≤ (2 / (r : ℝ)) * lam)
    (nv : ℕ → ℝ) (h0 : nv 0 = 1) (_hnn : ∀ j, 0 ≤ nv j) (hstop : nv (r - k + 1) = 0)
    (hstep : ∀ j, j ≤ r - k →
      nv (j + 1) ≥ (if j = 0 then lam else
        (nv j / nv (j - 1)) + (lam - (j : ℝ) * δ)) * nv j) :
    False := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlam_pos : 0 < lam := by linarith
  -- Strong induction on j ≤ r - k + 1: for 1 ≤ j ≤ r - k + 1,
  -- nv j > 0 and nv j ≥ (j * (r + 1 - j) / r) * lam * nv (j - 1)
  have hind : ∀ j : ℕ, 1 ≤ j → j ≤ r - k + 1 →
      0 < nv j ∧
      ((j : ℝ) * ((r : ℝ) + 1 - (j : ℝ)) / (r : ℝ)) * lam * nv (j - 1) ≤ nv j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj1 hjle
      match j with
      | 0 => omega
      | 1 =>
          have hs := hstep 0 (by omega)
          simp only [↓reduceIte, h0, mul_one, zero_add] at hs
          have hcoeff : ((1 : ℕ) : ℝ) * ((r : ℝ) + 1 - ((1 : ℕ) : ℝ)) / (r : ℝ) = 1 := by
            push_cast
            field_simp [ne_of_gt hr_pos]
            ring
          rw [hcoeff, one_mul, Nat.sub_self, h0, mul_one]
          exact ⟨lt_of_lt_of_le hlam_pos hs, hs⟩
      | m + 2 =>
          obtain ⟨hpos_prev, hratio_prev⟩ := ih (m + 1) (by omega) (by omega) (by omega)
          have hpos_pp : 0 < nv m := by
            cases m with
            | zero => rw [h0]; exact one_pos
            | succ m' => exact (ih (m' + 1) (by omega) (by omega) (by omega)).1
          have hdiv : ((m + 1 : ℕ) : ℝ) * ((r : ℝ) + 1 - ((m + 1 : ℕ) : ℝ)) / (r : ℝ) * lam ≤
              nv (m + 1) / nv m := by
            rw [le_div_iff₀ hpos_pp]
            simpa using hratio_prev
          have hs := hstep (m + 1) (by omega)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel] at hs
          have hδ_le : lam - ((m + 1 : ℕ) : ℝ) * δ ≥
              (1 - 2 * ((m + 1 : ℕ) : ℝ) / (r : ℝ)) * lam := by
            have hm_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            have hmul : ((m + 1 : ℕ) : ℝ) * δ ≤ ((m + 1 : ℕ) : ℝ) * ((2 / (r : ℝ)) * lam) :=
              mul_le_mul_of_nonneg_left hδ hm_nn
            have hrw : ((m + 1 : ℕ) : ℝ) * ((2 / (r : ℝ)) * lam) =
                (2 * ((m + 1 : ℕ) : ℝ) / (r : ℝ)) * lam := by ring
            linarith
          have halg :
              (((m + 1 : ℕ) : ℝ) * ((r : ℝ) + 1 - ((m + 1 : ℕ) : ℝ)) / (r : ℝ) +
                (1 - 2 * ((m + 1 : ℕ) : ℝ) / (r : ℝ))) =
              ((m + 2 : ℕ) : ℝ) * ((r : ℝ) + 1 - ((m + 2 : ℕ) : ℝ)) / (r : ℝ) := by
            push_cast
            field_simp [ne_of_gt hr_pos]
            ring
          have hsum_ge :
              ((m + 2 : ℕ) : ℝ) * ((r : ℝ) + 1 - ((m + 2 : ℕ) : ℝ)) / (r : ℝ) * lam ≤
                nv (m + 1) / nv m + (lam - ((m + 1 : ℕ) : ℝ) * δ) := by
            rw [← halg]
            linarith
          have hbound :
              ((m + 2 : ℕ) : ℝ) * ((r : ℝ) + 1 - ((m + 2 : ℕ) : ℝ)) / (r : ℝ) * lam *
                nv (m + 1) ≤ nv (m + 2) := by
            calc ((m + 2 : ℕ) : ℝ) * ((r : ℝ) + 1 - ((m + 2 : ℕ) : ℝ)) / (r : ℝ) * lam *
                  nv (m + 1)
                ≤ (nv (m + 1) / nv m + (lam - ((m + 1 : ℕ) : ℝ) * δ)) * nv (m + 1) :=
                  mul_le_mul_of_nonneg_right hsum_ge (le_of_lt hpos_prev)
              _ ≤ nv (m + 2) := hs
          have hfac_pos : 0 < ((m + 2 : ℕ) : ℝ) * ((r : ℝ) + 1 - ((m + 2 : ℕ) : ℝ)) / (r : ℝ) := by
            have h1 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
            have h2 : (0 : ℝ) < (r : ℝ) + 1 - ((m + 2 : ℕ) : ℝ) := by
              have hnat : m + 2 ≤ r := by omega
              have hcast : ((m + 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hnat
              linarith
            exact div_pos (mul_pos h1 h2) hr_pos
          have hpos_new : 0 < nv (m + 2) :=
            lt_of_lt_of_le (mul_pos (mul_pos hfac_pos hlam_pos) hpos_prev) hbound
          exact ⟨hpos_new, by simpa [Nat.add_sub_cancel] using hbound⟩
  have hfinal := (hind (r - k + 1) (by omega) le_rfl).1
  linarith

/-- **Part II Theorem B3(1)–(2) Algebraic & ODE Core.** -/
theorem p15_ladder_parabola_and_ode_barrier :
    (∀ (k r : ℕ), 1 ≤ k → k ≤ r →
      2 * parabolaWeight k r - parabolaWeight (k - 1) r - parabolaWeight (k + 1) r = 1) ∧
    (∀ (C₀ : ℝ), 1 < C₀ →
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt (odeBarrier C₀) (2 * odeBarrier C₀ t * (1 - odeBarrier C₀ t)) t ∧
        1 < odeBarrier C₀ t ∧ odeBarrier C₀ t ≤ C₀) ∧
      Tendsto (odeBarrier C₀) atTop (nhds 1) ∧
      ∀ (ε t : ℝ), 0 < ε → 0 ≤ t →
        let c := odeBarrier C₀ t
        let ce := (1 + ε) * c
        2 * ce * (1 - ce) - (1 + ε) * (2 * c * (1 - c)) = -2 * ε * (1 + ε) * c ^ 2 ∧
        -2 * ε * (1 + ε) * c ^ 2 < 0) ∧
    (∀ (r k : ℕ) (lam δ : ℝ), 1 ≤ r → 1 ≤ k → k ≤ r - 1 → (r : ℝ) / 2 ≤ lam →
      δ ≤ (2 / (r : ℝ)) * lam →
      ∀ (nv : ℕ → ℝ),
        nv 0 = 1 →
        (∀ j, 0 ≤ nv j) →
        nv (r - k + 1) = 0 →
        (∀ j, j ≤ r - k →
          nv (j + 1) ≥ (if j = 0 then lam else
            (nv j / nv (j - 1)) + (lam - (j : ℝ) * δ)) * nv j) →
        False) ∧
    (∀ (r j : ℕ),
      ((j : ℝ) + 1) * ((r : ℝ) / 2) - ((j : ℝ) * ((j : ℝ) + 1) / 2) =
        parabolaWeight (j + 1) r) := by
  refine ⟨parabola_identity, ?_, ladder_interior_contradiction, ?_⟩
  · intro C₀ hC
    refine ⟨fun t ht => odeBarrier_properties hC ht, odeBarrier_tendsto hC, ?_⟩
    intro ε t hε ht
    dsimp only
    have hc_pos : 0 < odeBarrier C₀ t := lt_trans zero_lt_one (odeBarrier_properties hC ht).2.1
    refine ⟨by ring, ?_⟩
    have hsq : 0 < (odeBarrier C₀ t) ^ 2 := sq_pos_of_pos hc_pos
    have hpos : 0 < 2 * ε * (1 + ε) * (odeBarrier C₀ t) ^ 2 := by positivity
    linarith
  · intro r j
    simp only [parabolaWeight]
    push_cast
    ring

end ParabolaAndODE

section LieNewtonSchulzNMaxDyadic

/-- One-step bounds for `lieNewtonSchulzStep r = (3/2) r - r^3` on `(0, 1/√2]`. -/
theorem lieNewtonSchulzStep_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / Real.sqrt 2) :
    r ≤ lieNewtonSchulzStep r ∧ lieNewtonSchulzStep r ≤ 1 / Real.sqrt 2 := by
  set s : ℝ := 1 / Real.sqrt 2 with hs_def
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 1 / 2 := by
    rw [hs_def, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hr_sq : r ^ 2 ≤ 1 / 2 := by
    have : r ^ 2 ≤ s ^ 2 := by nlinarith
    linarith
  constructor
  · simp only [lieNewtonSchulzStep]
    nlinarith
  · -- s - ((3/2) r - r^3) = (s - r) * (1/2 - s*r - r^2) + ... wait:
    -- exact factorization: s - ((3/2) r - r^3) = (s - r)^2 * (r + 2*s) since 2*s^3 = s and 3/2 = 3*s^2!
    have hfac : s - lieNewtonSchulzStep r = (s - r) ^ 2 * (r + 2 * s) := by
      simp only [lieNewtonSchulzStep]
      have hs3 : 2 * s ^ 3 = s := by
        calc 2 * s ^ 3 = 2 * s ^ 2 * s := by ring
          _ = 2 * (1 / 2) * s := by rw [hs_sq]
          _ = s := by ring
      nlinarith [hs_sq, hs3]
    have hnn : 0 ≤ (s - r) ^ 2 * (r + 2 * s) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith

/-- **Part II Theorem B3(3)–(4) & Theorem B5 Weights.** -/
theorem p15_lie_newton_schulz_and_nmax_and_dyadic :
    (∀ r : ℝ, 0 < r → r ≤ 1 / Real.sqrt 2 →
      Monotone (fun n => (lieNewtonSchulzStep^[n]) r) ∧
      (∀ n, 0 < (lieNewtonSchulzStep^[n]) r ∧ (lieNewtonSchulzStep^[n]) r ≤ 1 / Real.sqrt 2) ∧
      Tendsto (fun n => (lieNewtonSchulzStep^[n]) r) atTop (nhds (1 / Real.sqrt 2))) ∧
    (∀ (j n₁ n₂ n₃ : ℝ), (3 / 2 : ℝ) ≤ j → n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 = 1 →
      (1 / 4 : ℝ) * n₃ ^ 2 + (n₁ ^ 2 + n₂ ^ 2) * ((j * (j + 1) - 1 / 4) / 2) ≤
        j ^ 2 - (2 * j - 1) ^ 2 / 8 ∧
      0 < (2 * j - 1) ^ 2 / 8) ∧
    (∀ (jmax : ℕ), 1 ≤ jmax →
      let k := Nat.log 2 jmax
      2 ^ k ≤ jmax ∧ jmax < 2 ^ (k + 1) ∧
      ∀ m : ℤ, |m| ≤ (jmax : ℤ) → ((2 ^ k : ℕ) : ℤ) ∣ m →
        m = -((2 ^ k : ℕ) : ℤ) ∨ m = 0 ∨ m = ((2 ^ k : ℕ) : ℤ)) ∧
    (∀ (twoJ : ℕ),
      (∀ s : ℕ, s ≤ twoJ → (2 * (s : ℤ) - (twoJ : ℤ)) ≠ 0) →
      (∀ s₁ s₂ : ℕ, s₁ ≤ twoJ → s₂ ≤ twoJ →
        |2 * (s₁ : ℤ) - (twoJ : ℤ)| = |2 * (s₂ : ℤ) - (twoJ : ℤ)|) →
      twoJ = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Lie Newton–Schulz monotone convergence
    intro r hr0 hr1
    set s : ℝ := 1 / Real.sqrt 2 with hs_def
    have hs_pos : 0 < s := by positivity
    have hs_sq : s ^ 2 = 1 / 2 := by
      rw [hs_def, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hbounds : ∀ n : ℕ, 0 < (lieNewtonSchulzStep^[n]) r ∧ (lieNewtonSchulzStep^[n]) r ≤ s := by
      intro n
      induction n with
      | zero => exact ⟨hr0, hr1⟩
      | succ n ih =>
          rw [Function.iterate_succ_apply']
          have hb := lieNewtonSchulzStep_bounds ih.1 ih.2
          exact ⟨lt_of_lt_of_le ih.1 hb.1, hb.2⟩
    have hmono : Monotone (fun n => (lieNewtonSchulzStep^[n]) r) := by
      refine monotone_nat_of_le_succ fun n => ?_
      rw [Function.iterate_succ_apply']
      exact (lieNewtonSchulzStep_bounds (hbounds n).1 (hbounds n).2).1
    have hbdd : BddAbove (Set.range (fun n => (lieNewtonSchulzStep^[n]) r)) :=
      ⟨s, by rintro _ ⟨n, rfl⟩; exact (hbounds n).2⟩
    set L : ℝ := ⨆ n, (lieNewtonSchulzStep^[n]) r
    have htend : Tendsto (fun n => (lieNewtonSchulzStep^[n]) r) atTop (nhds L) :=
      tendsto_atTop_ciSup hmono hbdd
    have hL_ge : r ≤ L := le_ciSup hbdd 0
    have hL_pos : 0 < L := lt_of_lt_of_le hr0 hL_ge
    have hL_le : L ≤ s := ciSup_le fun n => (hbounds n).2
    have hcont : Continuous lieNewtonSchulzStep := by
      unfold lieNewtonSchulzStep; fun_prop
    have htend_succ : Tendsto (fun n => (lieNewtonSchulzStep^[n + 1]) r) atTop (nhds L) :=
      (tendsto_add_atTop_iff_nat 1).mpr htend
    have htend_step : Tendsto (fun n => lieNewtonSchulzStep ((lieNewtonSchulzStep^[n]) r))
        atTop (nhds (lieNewtonSchulzStep L)) :=
      (hcont.tendsto L).comp htend
    have hfix : lieNewtonSchulzStep L = L := by
      have heq : (fun n => (lieNewtonSchulzStep^[n + 1]) r) =
          (fun n => lieNewtonSchulzStep ((lieNewtonSchulzStep^[n]) r)) := by
        ext n; exact Function.iterate_succ_apply' _ _ _
      rw [heq] at htend_succ
      exact tendsto_nhds_unique htend_step htend_succ
    have hL_eq_s : L = s := by
      simp only [lieNewtonSchulzStep] at hfix
      have hsq : L ^ 2 = s ^ 2 := by nlinarith [hs_sq]
      nlinarith
    rw [hL_eq_s] at htend
    exact ⟨hmono, hbounds, htend⟩
  · -- N_max gap
    intro j n₁ n₂ n₃ hj hn
    have h3 : 0 ≤ n₃ ^ 2 := sq_nonneg n₃
    have h12 : n₁ ^ 2 + n₂ ^ 2 = 1 - n₃ ^ 2 := by linarith
    rw [h12]
    constructor
    · nlinarith
    · nlinarith
  · -- Dyadic slice collapse
    intro jmax hjmax
    dsimp only
    set k := Nat.log 2 jmax
    have hlo : 2 ^ k ≤ jmax := Nat.pow_log_le_self 2 (by omega)
    have hhi : jmax < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) jmax
    refine ⟨hlo, hhi, ?_⟩
    intro m hm hdiv
    rcases hdiv with ⟨q, rfl⟩
    have h2k_pos : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
    have hq_abs : |q| < 2 := by
      have hmul : ((2 ^ k : ℕ) : ℤ) * |q| < ((2 ^ k : ℕ) : ℤ) * 2 := by
        have habs : |((2 ^ k : ℕ) : ℤ) * q| = ((2 ^ k : ℕ) : ℤ) * |q| := by
          rw [abs_mul, abs_of_pos h2k_pos]
        have hhi_z : (jmax : ℤ) < ((2 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast hhi
        have hpow : ((2 ^ (k + 1) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) * 2 := by
          push_cast [pow_succ]; ring
        linarith
      exact lt_of_mul_lt_mul_left hmul (le_of_lt h2k_pos)
    have hq_lo : -2 < q := (abs_lt.mp hq_abs).1
    have hq_hi : q < 2 := (abs_lt.mp hq_abs).2
    have hq_cases : q = -1 ∨ q = 0 ∨ q = 1 := by omega
    rcases hq_cases with rfl | rfl | rfl
    · left; ring
    · right; left; ring
    · right; right; ring
  · -- Half-integer spin characterization: twoJ = 1
    intro twoJ hno0 hone
    have hodd : twoJ % 2 = 1 := by
      by_contra heven
      have hmod0 : twoJ % 2 = 0 := by omega
      have hle : twoJ / 2 ≤ twoJ := Nat.div_le_self twoJ 2
      have hzero : 2 * ((twoJ / 2 : ℕ) : ℤ) - (twoJ : ℤ) = 0 := by omega
      exact hno0 (twoJ / 2) hle hzero
    by_contra hne1
    have hge3 : 3 ≤ twoJ := by omega
    have hcmp := hone 0 1 (by omega) (by omega)
    have h0 : |2 * ((0 : ℕ) : ℤ) - (twoJ : ℤ)| = (twoJ : ℤ) := by
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) twoJ)]
    have h1 : |2 * ((1 : ℕ) : ℤ) - (twoJ : ℤ)| = (twoJ : ℤ) - 2 := by
      have hneg : 2 * ((1 : ℕ) : ℤ) - (twoJ : ℤ) ≤ 0 := by omega
      rw [abs_of_nonpos hneg]
      ring
    rw [h0, h1] at hcmp
    omega

end LieNewtonSchulzNMaxDyadic

end MicrotransitiveBanachSpacesAreHilbert.Problem15

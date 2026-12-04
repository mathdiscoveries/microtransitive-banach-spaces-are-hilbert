/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.StatementDefs
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic

/-!
# Part I Lemma 5: Range Inclusion and Norm-1 Isotropy Splitting (`IsotropySplit`)

Pure-kernel proof (zero external citations) of `p15_isotropy_split`:
1. Range inclusion `ran(K) ⊆ orbitClosure g x₀` for all `K ∈ isotropySet g x₀`;
2. `R ⊆ ker f` for every unit `y ∈ N` and norming functional `f` of `y`, `W = N ⊕ R`
   (using uniform convexity norm attainment + strict convexity uniqueness + Hahn–Banach separation)
   with norm-1 projection `P_N` (`range P_N = N`, `ker P_N = R`);
3. Leaf invariance (`N_y = N`, `k_y = k`, `R_y = R`) via Neumann series and connectedness of `S_N`,
   yielding microtransitivity of `N`;
4. Block structure: `P_N ∘ S|_N` is state-skew-Hermitian and `(N, N)`-block commutator identity.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology

universe u

section IsotropySplit

/-- Quantitative second-order remainder bound for `NormedSpace.exp`:
`‖exp A - 1 - A‖ ≤ ‖A‖ ^ 2 * Real.exp ‖A‖` in any complete real normed algebra. -/
theorem norm_exp_sub_one_sub_le
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A : 𝔸) :
    ‖NormedSpace.exp A - 1 - A‖ ≤ ‖A‖ ^ 2 * Real.exp ‖A‖ := by
  have hHas : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A
  have hShift : HasSum (fun n : ℕ => (((n + 2).factorial : ℝ)⁻¹) • A ^ (n + 2))
      (NormedSpace.exp A - 1 - A) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr hHas
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, inv_one, pow_zero, pow_one, one_smul, zero_add] at h1
    simpa [sub_sub] using h1
  have hReal : HasSum (fun n : ℕ => ‖A‖ ^ 2 * (‖A‖ ^ n / (n.factorial : ℝ))) (‖A‖ ^ 2 * Real.exp ‖A‖) := by
    have h0 : HasSum (fun n : ℕ => ‖A‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖A‖) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ‖A‖
    exact h0.mul_left (‖A‖ ^ 2)
  have hTerm : ∀ n : ℕ, ‖(((n + 2).factorial : ℝ)⁻¹) • A ^ (n + 2)‖ ≤
      ‖A‖ ^ 2 * (‖A‖ ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpow : ‖A ^ (n + 2)‖ ≤ ‖A‖ ^ (n + 2) := norm_pow_le' A (by omega)
    have hfac : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hinv : ((n + 2).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hfac
    calc ((n + 2).factorial : ℝ)⁻¹ * ‖A ^ (n + 2)‖
        ≤ ((n + 2).factorial : ℝ)⁻¹ * ‖A‖ ^ (n + 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (n.factorial : ℝ)⁻¹ * ‖A‖ ^ (n + 2) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = ‖A‖ ^ 2 * (‖A‖ ^ n / (n.factorial : ℝ)) := by
          rw [pow_add, div_eq_mul_inv]; ring
  have hSumm : Summable (fun n : ℕ => ‖(((n + 2).factorial : ℝ)⁻¹) • A ^ (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm hReal.summable
  calc ‖NormedSpace.exp A - 1 - A‖
      = ‖∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹) • A ^ (n + 2)‖ := by rw [hShift.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖(((n + 2).factorial : ℝ)⁻¹) • A ^ (n + 2)‖ := norm_tsum_le_tsum_norm hSumm
    _ ≤ ∑' n : ℕ, (‖A‖ ^ 2 * (‖A‖ ^ n / (n.factorial : ℝ))) :=
        hSumm.tsum_le_tsum hTerm hReal.summable
    _ = ‖A‖ ^ 2 * Real.exp ‖A‖ := hReal.tsum_eq

/-- If `S` is exponentially skew-Hermitian (`‖exp (t • S) x‖ = ‖x‖`), then `f (S y) = 0` on
every state `(y, f)` (`‖y‖ = 1`, `‖f‖ ≤ 1`, `f y = 1`). -/
theorem exp_skew_state_zero
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {S : W →L[ℝ] W} (hS : IsExpSkewHermitian S)
    {y : W} {f : StrongDual ℝ W} (hy : ‖y‖ = 1) (hf : ‖f‖ ≤ 1) (hfy : f y = 1) :
    f (S y) = 0 := by
  have hbound : ∀ t : ℝ, t * f (S y) ≤ t ^ 2 * ‖S‖ ^ 2 * Real.exp (|t| * ‖S‖) := by
    intro t
    have hle : f (NormedSpace.exp (t • S) y) ≤ 1 := by
      calc f (NormedSpace.exp (t • S) y)
          ≤ ‖f (NormedSpace.exp (t • S) y)‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖NormedSpace.exp (t • S) y‖ := f.le_opNorm _
        _ = ‖f‖ * ‖y‖ := by rw [hS t y]
        _ ≤ 1 * 1 := by rw [hy]; linarith
        _ = 1 := one_mul 1
    have hrem : ‖NormedSpace.exp (t • S) - 1 - t • S‖ ≤
        t ^ 2 * ‖S‖ ^ 2 * Real.exp (|t| * ‖S‖) := by
      have h1 := norm_exp_sub_one_sub_le (t • S)
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
      exact h1
    have hdiff : f (NormedSpace.exp (t • S) y) - 1 - t * f (S y) =
        f ((NormedSpace.exp (t • S) - 1 - t • S) y) := by
      simp [hfy, map_sub, map_smul]
    have habs : |f (NormedSpace.exp (t • S) y) - 1 - t * f (S y)| ≤
        t ^ 2 * ‖S‖ ^ 2 * Real.exp (|t| * ‖S‖) := by
      rw [hdiff]
      calc ‖f ((NormedSpace.exp (t • S) - 1 - t • S) y)‖
          ≤ ‖f‖ * ‖(NormedSpace.exp (t • S) - 1 - t • S) y‖ := f.le_opNorm _
        _ ≤ 1 * (‖NormedSpace.exp (t • S) - 1 - t • S‖ * ‖y‖) :=
            mul_le_mul hf (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
        _ = ‖NormedSpace.exp (t • S) - 1 - t • S‖ := by rw [hy, mul_one, one_mul]
        _ ≤ t ^ 2 * ‖S‖ ^ 2 * Real.exp (|t| * ‖S‖) := hrem
    have hneg := neg_abs_le (f (NormedSpace.exp (t • S) y) - 1 - t * f (S y))
    linarith
  by_contra hne
  set a := f (S y)
  have hapos : 0 < |a| := abs_pos.mpr hne
  set K := ‖S‖ ^ 2 * Real.exp ‖S‖ + 1
  have hK : 0 < K := by positivity
  set s := min (1 : ℝ) (|a| / (2 * K))
  have hs0 : 0 < s := lt_min one_pos (div_pos hapos (by positivity))
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s ≤ |a| / (2 * K) := min_le_right _ _
  have hexp_le : Real.exp (|s| * ‖S‖) ≤ Real.exp ‖S‖ := by
    apply Real.exp_le_exp.mpr
    rw [abs_of_pos hs0]
    nlinarith [norm_nonneg S]
  have hpos := hbound s
  have hneg := hbound (-s)
  rw [abs_neg] at hneg
  have hmain : s * |a| ≤ s ^ 2 * K := by
    have hK_ge : s ^ 2 * ‖S‖ ^ 2 * Real.exp (|s| * ‖S‖) ≤ s ^ 2 * K := by
      have h1 : ‖S‖ ^ 2 * Real.exp (|s| * ‖S‖) ≤ K := by
        dsimp [K]; nlinarith [sq_nonneg ‖S‖]
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
      linarith
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha]; linarith
    · rw [abs_of_neg ha]
      have hsq : (-s) ^ 2 = s ^ 2 := by ring
      rw [hsq] at hneg
      linarith
  have hdiv : |a| ≤ s * K := by
    have : s * |a| ≤ s * (s * K) := by nlinarith
    exact le_of_mul_le_mul_left this hs0
  have hsK : s * (2 * K) ≤ |a| := (le_div_iff₀ (by positivity)).mp hs2
  linarith

/-- On a complete uniformly convex real Banach space, every unit functional `f : StrongDual ℝ W`
attains `1` at a unique unit vector `u : W`. -/
private theorem uniform_convex_exists_unique_norming
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [UniformConvexSpace W]
    (f : StrongDual ℝ W) (hf : ‖f‖ = 1) :
    ∃ u : W, ‖u‖ = 1 ∧ f u = 1 ∧ ∀ v : W, ‖v‖ = 1 → f v = 1 → v = u := by
  -- For every n, pick x_n with ‖x_n‖ = 1 and 1 - 1/(n+2) < f x_n
  have hex : ∀ n : ℕ, ∃ x : W, ‖x‖ = 1 ∧ 1 - (1 : ℝ) / ((n : ℝ) + 2) < f x := by
    intro n
    have hlt : 1 - (1 : ℝ) / ((n : ℝ) + 2) < ‖f‖ := by rw [hf]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have hnn : 0 ≤ 1 - (1 : ℝ) / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    by_contra hno
    push Not at hno
    have hbound : ‖f‖ ≤ 1 - (1 : ℝ) / ((n : ℝ) + 2) := by
      refine ContinuousLinearMap.opNorm_le_bound f hnn fun x => ?_
      by_cases hx : x = 0
      · simp [hx]
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hpos_x : f (‖x‖⁻¹ • x) ≤ 1 - (1 : ℝ) / ((n : ℝ) + 2) := by
        refine hno (‖x‖⁻¹ • x) ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hxn)),
            inv_mul_cancel₀ (ne_of_gt hxn)]
      have hneg_x : f (-(‖x‖⁻¹ • x)) ≤ 1 - (1 : ℝ) / ((n : ℝ) + 2) := by
        refine hno (-(‖x‖⁻¹ • x)) ?_
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hxn)),
            inv_mul_cancel₀ (ne_of_gt hxn)]
      rw [map_smul, smul_eq_mul] at hpos_x
      rw [map_neg, map_smul, smul_eq_mul] at hneg_x
      have habs : |f x| ≤ (1 - (1 : ℝ) / ((n : ℝ) + 2)) * ‖x‖ := by
        rw [abs_le]
        constructor
        · have := mul_le_mul_of_nonneg_left hneg_x (le_of_lt hxn)
          have hsimp : ‖x‖ * -(‖x‖⁻¹ * f x) = -f x := by field_simp [ne_of_gt hxn]
          linarith
        · have := mul_le_mul_of_nonneg_left hpos_x (le_of_lt hxn)
          have hsimp : ‖x‖ * (‖x‖⁻¹ * f x) = f x := by field_simp [ne_of_gt hxn]
          linarith
      simpa [Real.norm_eq_abs] using habs
    linarith
  choose x hx_norm hx_val using hex
  -- Show (x n) is Cauchy via UniformConvexSpace
  have hCauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, huc⟩ := UniformConvexSpace.uniform_convex (E := W) hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    by_contra hge
    push Not at hge
    have hsum_le : ‖x m + x n‖ ≤ 2 - δ := huc (hx_norm m) (hx_norm n) hge
    have hfsum : f (x m) + f (x n) ≤ 2 - δ := by
      calc f (x m) + f (x n) = f (x m + x n) := (map_add f _ _).symm
        _ ≤ ‖f (x m + x n)‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖x m + x n‖ := f.le_opNorm _
        _ = ‖x m + x n‖ := by rw [hf, one_mul]
        _ ≤ 2 - δ := hsum_le
    have hm_inv : (1 : ℝ) / ((m : ℝ) + 2) < δ / 2 := by
      have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hgt : 2 / δ < (m : ℝ) + 2 := by linarith
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have := (div_lt_iff₀ hδ_pos).mp hgt
      linarith
    have hn_inv : (1 : ℝ) / ((n : ℝ) + 2) < δ / 2 := by
      have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hgt : 2 / δ < (n : ℝ) + 2 := by linarith
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have := (div_lt_iff₀ hδ_pos).mp hgt
      linarith
    linarith [hx_val m, hx_val n]
  obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hu_le : ‖u‖ ≤ 1 :=
    le_of_tendsto hu_lim.norm (Eventually.of_forall fun n => le_of_eq (hx_norm n))
  have hfu_eq : f u = 1 := by
    have hlim_f : Tendsto (fun n => f (x n)) atTop (nhds (f u)) :=
      (f.continuous.tendsto u).comp hu_lim
    have hle1 : f u ≤ 1 := by
      calc f u ≤ ‖f u‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖u‖ := f.le_opNorm u
        _ ≤ 1 * 1 := by rw [hf]; linarith
        _ = 1 := one_mul 1
    have hge1 : 1 ≤ f u := by
      have hlim_lb : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 1) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h1.congr fun n => ?_
          push_cast; ring
        simpa using tendsto_const_nhds.sub h0
      exact le_of_tendsto_of_tendsto hlim_lb hlim_f (Eventually.of_forall fun n => le_of_lt (hx_val n))
    linarith
  have hu_norm : ‖u‖ = 1 := by
    have hge : 1 ≤ ‖u‖ := by
      have h1 : 1 = f u := hfu_eq.symm
      have h2 : f u ≤ ‖f‖ * ‖u‖ := (le_abs_self _).trans (f.le_opNorm u)
      rw [hf, one_mul] at h2
      linarith
    linarith
  refine ⟨u, hu_norm, hfu_eq, ?_⟩
  intro v hv hfv
  by_contra hne
  have hpos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ_pos, huc⟩ := UniformConvexSpace.uniform_convex (E := W) hpos
  have hsum_le : ‖v + u‖ ≤ 2 - δ := huc hv hu_norm (le_refl _)
  have hsum_ge : 2 ≤ ‖v + u‖ := by
    calc (2 : ℝ) = f v + f u := by rw [hfv, hfu_eq]; ring
      _ = f (v + u) := (map_add f v u).symm
      _ ≤ ‖f (v + u)‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖v + u‖ := f.le_opNorm _
      _ = ‖v + u‖ := by rw [hf, one_mul]
  linarith

/-- Range inclusion at any unit vector `z : W`. -/
private theorem isotropy_range_inclusion
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (G : Subgroup (W ≃ₗᵢ[ℝ] W)) (hG : IsSubgroupMicrotransitive G)
    (g : Set (W →L[ℝ] W)) (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_norm : ∀ T ∈ G, ∀ S ∈ g, (T : W →L[ℝ] W) * S * (T.symm : W →L[ℝ] W) ∈ g)
    {z : W} (hz : ‖z‖ = 1) :
    ∀ K ∈ isotropySet g z, ∀ u : W, K u ∈ orbitClosure g z := by
  intro K hK u
  rw [orbitClosure, Metric.mem_closure_iff]
  intro ε hε
  by_cases hKu : K u = 0
  · refine ⟨0, ⟨0, hg_lie.2.1, rfl⟩, ?_⟩
    simpa [hKu] using hε
  have hKu_pos : 0 < ‖K u‖ := norm_pos_iff.mpr hKu
  set η : ℝ := ε / (2 * ‖K u‖)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := hG η hη
  -- Choose t > 0 with t * ‖u‖ < min (1/2) (δ / 4)
  set M := ‖u‖ + 1
  have hM_pos : 0 < M := by positivity
  set t : ℝ := min (1 / (4 * M)) (δ / (8 * M))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have htu_half : t * ‖u‖ < 1 / 2 := by
    have h1 : t ≤ 1 / (4 * M) := min_le_left _ _
    have h2 : t * M ≤ 1 / 4 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M)).mp h1
      linarith
    have h3 : t * ‖u‖ < t * M := by dsimp [M]; nlinarith
    linarith
  have htu_delta : 4 * (t * ‖u‖) < δ := by
    have h1 : t ≤ δ / (8 * M) := min_le_right _ _
    have h2 : 8 * t * M ≤ δ := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * M)).mp h1
      linarith
    have h3 : t * ‖u‖ < t * M := by dsimp [M]; nlinarith
    linarith
  set w : W := z + t • u
  have hw_lo : 1 / 2 < ‖w‖ := by
    have h1 : ‖z‖ - ‖t • u‖ ≤ ‖z + t • u‖ := by
      have htri := norm_add_le (z + t • u) (-(t • u))
      simp only [add_neg_cancel_right, norm_neg] at htri
      linarith
    rw [hz, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)] at h1
    linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  set y : W := ‖w‖⁻¹ • w
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw_pos)),
        inv_mul_cancel₀ (ne_of_gt hw_pos)]
  have hyz_dist : ‖y - z‖ < δ := by
    have hrew : y - z = ‖w‖⁻¹ • ((1 - ‖w‖) • z + t • u) := by
      dsimp [y, w]
      rw [smul_add, smul_add, smul_smul, sub_smul, one_smul, smul_sub, smul_smul,
          inv_mul_cancel₀ (ne_of_gt hw_pos), one_smul]
      abel
    have habs : |1 - ‖w‖| ≤ t * ‖u‖ := by
      have h1 : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
      have h2 : ‖z‖ - ‖w‖ ≤ ‖z - w‖ := norm_sub_norm_le z w
      have h3 : ‖w - z‖ = t * ‖u‖ := by
        simp [w, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      have h4 : ‖z - w‖ = t * ‖u‖ := by rw [norm_sub_rev, h3]
      rw [hz, h3] at h1; rw [hz, h4] at h2
      rw [abs_le]; constructor <;> linarith
    have hinv_le : ‖w‖⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (le_of_lt hw_lo)
      norm_num at this; exact this
    calc ‖y - z‖ = ‖w‖⁻¹ * ‖(1 - ‖w‖) • z + t • u‖ := by
          rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw_pos))]
      _ ≤ ‖w‖⁻¹ * (‖(1 - ‖w‖) • z‖ + ‖t • u‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr (le_of_lt hw_pos))
      _ = ‖w‖⁻¹ * (|1 - ‖w‖| + t * ‖u‖) := by
          rw [norm_smul, norm_smul, hz, mul_one, Real.norm_eq_abs,
              Real.norm_of_nonneg (le_of_lt ht_pos)]
      _ ≤ 2 * (t * ‖u‖ + t * ‖u‖) := by nlinarith [abs_nonneg (1 - ‖w‖)]
      _ = 4 * (t * ‖u‖) := by ring
      _ < δ := htu_delta
  -- Note hG asks for T y = z, so pass y, z with ‖z - y‖ = ‖y - z‖ < δ
  have hzy_dist : ‖z - y‖ < δ := by rwa [norm_sub_rev]
  obtain ⟨T, hTG, hTyz, hT_close⟩ := hδ y z hy_norm hz hzy_dist
  set S : W →L[ℝ] W := (‖w‖ / t) • ((T : W →L[ℝ] W) * K * (T.symm : W →L[ℝ] W))
  have hSg : S ∈ g := hg_lie.2.2.2.1 (‖w‖ / t) _ (hg_norm T hTG K hK.1)
  have hSz : S z = T (K u) := by
    have hTsz : T.symm z = y := by rw [← hTyz, T.symm_apply_apply]
    change (‖w‖ / t) • T (K (T.symm z)) = T (K u)
    rw [hTsz]
    dsimp [y, w]
    rw [map_smul, map_add, hK.2, zero_add, map_smul, map_smul, map_smul, smul_smul, smul_smul]
    have hcoeff : (‖w‖ / t) * ‖w‖⁻¹ * t = 1 := by
      field_simp [ne_of_gt hw_pos, ne_of_gt ht_pos]
    rw [hcoeff, one_smul]
  refine ⟨T (K u), ⟨S, hSg, hSz⟩, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hrew : T (K u) - K u = ((T : W →L[ℝ] W) - 1) (K u) := by simp
  rw [hrew]
  calc ‖((T : W →L[ℝ] W) - 1) (K u)‖
      ≤ ‖(T : W →L[ℝ] W) - 1‖ * ‖K u‖ := ContinuousLinearMap.le_opNorm _ _
    _ < η * ‖K u‖ := mul_lt_mul_of_pos_right hT_close hKu_pos
    _ = ε / 2 := by dsimp [η]; field_simp [ne_of_gt hKu_pos]
    _ < ε := by linarith

/-- Part 3 helper: leaf invariance and microtransitivity of `N = isotropyKernel g x₀`
assuming `S_N` is connected. -/
private theorem isotropy_leaf_invariance
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (G : Subgroup (W ≃ₗᵢ[ℝ] W))
    (hG : IsSubgroupMicrotransitive G)
    (g : Set (W →L[ℝ] W))
    (hg_norm : ∀ T ∈ G, ∀ S ∈ g, (T : W →L[ℝ] W) * S * (T.symm : W →L[ℝ] W) ∈ g)
    (x₀ : W) (hx₀ : ‖x₀‖ = 1)
    (hx₀_N : x₀ ∈ isotropyKernel g x₀)
    (hN_closed : IsClosed (isotropyKernel g x₀ : Set W))
    (hConn : IsConnected {y : isotropyKernel g x₀ | ‖(y : W)‖ = 1}) :
    let N := isotropyKernel g x₀
    let R := isotropyRange g x₀
    (∀ y ∈ N, ‖y‖ = 1 →
      isotropyKernel g y = N ∧ isotropySet g y = isotropySet g x₀ ∧ isotropyRange g y = R) ∧
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u v : N, ‖u‖ = 1 → ‖v‖ = 1 → ‖v - u‖ < δ →
      ∃ T : N ≃ₗᵢ[ℝ] N, T u = v ∧ ‖(T : N →L[ℝ] N) - 1‖ < ε := by
  intro N R
  have hConj_ker : ∀ (T : W ≃ₗᵢ[ℝ] W), T ∈ G → ∀ (y w : W),
      w ∈ isotropyKernel g (T y) ↔ T.symm w ∈ isotropyKernel g y := by
    intro T hTG y w
    simp only [isotropyKernel, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · intro hw L hL
      set K : W →L[ℝ] W := (T : W →L[ℝ] W) * L * (T.symm : W →L[ℝ] W)
      have hK : K ∈ isotropySet g (T y) := by
        refine ⟨hg_norm T hTG L hL.1, ?_⟩
        simp [K, hL.2]
      have hKw := hw K hK
      change T (L (T.symm w)) = 0 at hKw
      exact T.injective (by simpa using hKw)
    · intro hw K hK
      set L : W →L[ℝ] W := (T.symm : W →L[ℝ] W) * K * (T : W →L[ℝ] W)
      have hL : L ∈ isotropySet g y := by
        have hTinv : T.symm ∈ G := G.inv_mem hTG
        have h1 := hg_norm T.symm hTinv K hK.1
        have hsym : (T.symm).symm = T := rfl
        refine ⟨by simpa [L, hsym] using h1, ?_⟩
        simp [L, hK.2]
      have hLw := hw L hL
      change T.symm (K (T (T.symm w))) = 0 at hLw
      have h2 := congrArg T hLw
      simpa using h2
  have hKer_le : ∀ y ∈ N, isotropyKernel g y ≤ N := by
    intro y hy w hw
    rw [show N = ⨅ K ∈ isotropySet g x₀, LinearMap.ker (K : W →ₗ[ℝ] W) from rfl]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    intro K hK
    have hKy : K ∈ isotropySet g y := by
      refine ⟨hK.1, ?_⟩
      simp only [N, isotropyKernel, Submodule.mem_iInf, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe] at hy
      exact hy K hK
    simp only [isotropyKernel, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe] at hw
    exact hw K hKy
  obtain ⟨δ_half, hδ_half_pos, hδ_half⟩ := hG (1 / 2 : ℝ) (by norm_num)
  have hNeumann_step : ∀ (y z : N), ‖(y : W)‖ = 1 → ‖(z : W)‖ = 1 →
      ‖(z : W) - (y : W)‖ < δ_half →
      isotropyKernel g (y : W) = N → isotropyKernel g (z : W) = N := by
    intro y z hy hz hdist hyN
    obtain ⟨T, hTG, hTyz, hT_close⟩ := hδ_half (y : W) (z : W) hy hz hdist
    have hT_maps_N : ∀ v ∈ N, T v ∈ N := by
      intro v hv
      apply hKer_le (z : W) z.2
      rw [← hTyz, hConj_ker T hTG (y : W) (T v), T.symm_apply_apply, hyN]
      exact hv
    set A : W →L[ℝ] W := 1 - (T : W →L[ℝ] W)
    have hA_norm : ‖A‖ < 1 / 2 := by
      simpa [A, norm_sub_rev] using hT_close
    have hA_lt : ‖A‖ < 1 := by linarith
    have hA_maps_N : ∀ v ∈ N, A v ∈ N := fun v hv => N.sub_mem hv (hT_maps_N v hv)
    have hApow_maps_N : ∀ (k : ℕ) (v : W), v ∈ N → (A ^ k) v ∈ N := by
      intro k
      induction k with
      | zero => intro v hv; simpa using hv
      | succ k ih =>
        intro v hv
        rw [pow_succ']
        exact hA_maps_N _ (ih v hv)
    have hGeom : HasSum (fun k : ℕ => A ^ k) ((Units.oneSub A hA_lt).inv : W →L[ℝ] W) := by
      have h := hasSum_geom_series_inverse A hA_lt
      have h1 : (1 - A : W →L[ℝ] W) = ((Units.oneSub A hA_lt : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) := rfl
      rw [h1, Ring.inverse_unit] at h
      exact h
    have hUnit_eq : ((Units.oneSub A hA_lt : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) = (T : W →L[ℝ] W) := by
      simp [A]
    have hInv_eq : ((Units.oneSub A hA_lt).inv : W →L[ℝ] W) = (T.symm : W →L[ℝ] W) := by
      have hmul : (T : W →L[ℝ] W) * ((Units.oneSub A hA_lt).inv : W →L[ℝ] W) = 1 := by
        rw [← hUnit_eq]; exact (Units.oneSub A hA_lt).mul_inv
      ext v
      have h1 : T (((Units.oneSub A hA_lt).inv : W →L[ℝ] W) v) = v := by
        have := congrArg (fun L : W →L[ℝ] W => L v) hmul
        simpa using this
      have h2 := congrArg T.symm h1
      simpa using h2
    rw [hInv_eq] at hGeom
    have hTinv_maps_N : ∀ v ∈ N, T.symm v ∈ N := by
      intro v hv
      have hEv : HasSum (fun k : ℕ => (A ^ k) v) (T.symm v) :=
        hGeom.map (ContinuousLinearMap.apply ℝ W v).toLinearMap
          (ContinuousLinearMap.apply ℝ W v).continuous
      have hpart : ∀ n : ℕ, (∑ k ∈ Finset.range n, (A ^ k) v) ∈ N := fun n =>
        Submodule.sum_mem N fun k _ => hApow_maps_N k v hv
      exact hN_closed.mem_of_tendsto hEv.tendsto_sum_nat (Eventually.of_forall hpart)
    apply le_antisymm (hKer_le (z : W) z.2)
    intro v hv
    rw [← hTyz, hConj_ker T hTG (y : W) v, hyN]
    exact hTinv_maps_N v hv
  set SN : Set N := {y : N | ‖(y : W)‖ = 1}
  set U1 : Set N := {y : N | ∃ u ∈ SN, isotropyKernel g (u : W) = N ∧ dist y u < δ_half}
  set U2 : Set N := {y : N | ∃ u ∈ SN, isotropyKernel g (u : W) ≠ N ∧ dist y u < δ_half}
  have hU1_open : IsOpen U1 := by
    have hEq : U1 = ⋃ u : {u : N // u ∈ SN ∧ isotropyKernel g (u : W) = N},
        Metric.ball u.1 δ_half := by
      ext y
      constructor
      · rintro ⟨u, huSN, huN, hdist⟩
        exact Set.mem_iUnion.mpr ⟨⟨u, huSN, huN⟩, Metric.mem_ball.mpr hdist⟩
      · intro hy
        obtain ⟨⟨u, huSN, huN⟩, hdist⟩ := Set.mem_iUnion.mp hy
        exact ⟨u, huSN, huN, Metric.mem_ball.mp hdist⟩
    rw [hEq]
    exact isOpen_iUnion fun _ => Metric.isOpen_ball
  have hU2_open : IsOpen U2 := by
    have hEq : U2 = ⋃ u : {u : N // u ∈ SN ∧ isotropyKernel g (u : W) ≠ N},
        Metric.ball u.1 δ_half := by
      ext y
      constructor
      · rintro ⟨u, huSN, huN, hdist⟩
        exact Set.mem_iUnion.mpr ⟨⟨u, huSN, huN⟩, Metric.mem_ball.mpr hdist⟩
      · intro hy
        obtain ⟨⟨u, huSN, huN⟩, hdist⟩ := Set.mem_iUnion.mp hy
        exact ⟨u, huSN, huN, Metric.mem_ball.mp hdist⟩
    rw [hEq]
    exact isOpen_iUnion fun _ => Metric.isOpen_ball
  have hSN_sub : SN ⊆ U1 ∪ U2 := by
    intro y hy
    by_cases hEq : isotropyKernel g (y : W) = N
    · exact Or.inl ⟨y, hy, hEq, by simp [hδ_half_pos]⟩
    · exact Or.inr ⟨y, hy, hEq, by simp [hδ_half_pos]⟩
  have hU1_ne : (SN ∩ U1).Nonempty :=
    ⟨⟨x₀, hx₀_N⟩, hx₀, ⟨⟨x₀, hx₀_N⟩, hx₀, rfl, by simp [hδ_half_pos]⟩⟩
  have hDisj_SN : ∀ y ∈ SN, y ∈ U1 → y ∈ U2 → False := by
    intro y hy ⟨u1, hu1_SN, hu1_eq, hd1⟩ ⟨u2, hu2_SN, hu2_ne, hd2⟩
    have hy_eq : isotropyKernel g (y : W) = N :=
      hNeumann_step u1 y hu1_SN hy (by simpa [dist_eq_norm] using hd1) hu1_eq
    have hu2_eq : isotropyKernel g (u2 : W) = N :=
      hNeumann_step y u2 hy hu2_SN (by simpa [dist_eq_norm, norm_sub_rev] using hd2) hy_eq
    exact hu2_ne hu2_eq
  have hU2_empty : ¬ (SN ∩ U2).Nonempty := by
    intro hne2
    obtain ⟨y, hySN, hy1, hy2⟩ := hConn.isPreconnected U1 U2 hU1_open hU2_open hSN_sub hU1_ne hne2
    exact hDisj_SN y hySN hy1 hy2
  have hAll_ker : ∀ y ∈ N, ‖y‖ = 1 → isotropyKernel g y = N := by
    intro y hyN hy_norm
    by_contra hne
    apply hU2_empty
    exact ⟨⟨y, hyN⟩, hy_norm, ⟨⟨y, hyN⟩, hy_norm, hne, by simp [hδ_half_pos]⟩⟩
  have hAll_leaf : ∀ y ∈ N, ‖y‖ = 1 →
      isotropyKernel g y = N ∧ isotropySet g y = isotropySet g x₀ ∧ isotropyRange g y = R := by
    intro y hyN hy_norm
    have hKy_eq : isotropyKernel g y = N := hAll_ker y hyN hy_norm
    have hSet_eq : isotropySet g y = isotropySet g x₀ := by
      ext K
      constructor
      · intro hKy
        refine ⟨hKy.1, ?_⟩
        have hx0_ky : x₀ ∈ isotropyKernel g y := by rw [hKy_eq]; exact hx₀_N
        simp only [isotropyKernel, Submodule.mem_iInf, LinearMap.mem_ker,
          ContinuousLinearMap.coe_coe] at hx0_ky
        exact hx0_ky K hKy
      · intro hKx
        refine ⟨hKx.1, ?_⟩
        simp only [N, isotropyKernel, Submodule.mem_iInf, LinearMap.mem_ker,
          ContinuousLinearMap.coe_coe] at hyN
        exact hyN K hKx
    refine ⟨hKy_eq, hSet_eq, ?_⟩
    simp [isotropyRange, R, hSet_eq]
  refine ⟨hAll_leaf, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hG ε hε
  refine ⟨δ, hδ_pos, ?_⟩
  intro u v hu hv huv
  obtain ⟨T, hTG, hTuv, hT_close⟩ := hδ (u : W) (v : W) hu hv huv
  have hT_N : ∀ w ∈ N, T w ∈ N := by
    intro w hw
    have hv_ker := hAll_ker (v : W) v.2 hv
    have hu_ker := hAll_ker (u : W) u.2 hu
    rw [← hv_ker, ← hTuv, hConj_ker T hTG (u : W) (T w), T.symm_apply_apply, hu_ker]
    exact hw
  have hTinv_N : ∀ w ∈ N, T.symm w ∈ N := by
    intro w hw
    have hv_ker := hAll_ker (v : W) v.2 hv
    have hu_ker := hAll_ker (u : W) u.2 hu
    rw [← hu_ker, ← hConj_ker T hTG (u : W) w, hTuv, hv_ker]
    exact hw
  let TN : N ≃ₗᵢ[ℝ] N :=
    { toFun := fun w => ⟨T (w : W), hT_N (w : W) w.2⟩
      invFun := fun w => ⟨T.symm (w : W), hTinv_N (w : W) w.2⟩
      left_inv := fun w => by ext; exact T.symm_apply_apply (w : W)
      right_inv := fun w => by ext; exact T.apply_symm_apply (w : W)
      map_add' := fun a b => by ext; exact map_add T (a : W) (b : W)
      map_smul' := fun c a => by ext; exact map_smul T c (a : W)
      norm_map' := fun w => T.norm_map (w : W) }
  refine ⟨TN, by ext; exact hTuv, ?_⟩
  have hnorm_le : ‖(TN : N →L[ℝ] N) - 1‖ ≤ ‖(T : W →L[ℝ] W) - 1‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    change ‖T (w : W) - (w : W)‖ ≤ ‖(T : W →L[ℝ] W) - 1‖ * ‖(w : W)‖
    exact ContinuousLinearMap.le_opNorm ((T : W →L[ℝ] W) - 1) (w : W)
  linarith

/-- **Part I Lemma 5 (Range Inclusion, Norm-1 Splitting, Leaf Invariance, Block Commutator).** -/
theorem p15_isotropy_split
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [UniformConvexSpace W]
    (_hSmooth : ∀ y : W, ‖y‖ = 1 → ∀ f₁ f₂ : StrongDual ℝ W,
      (‖f₁‖ ≤ 1 ∧ f₁ y = 1) → (‖f₂‖ ≤ 1 ∧ f₂ y = 1) → f₁ = f₂)
    (G : Subgroup (W ≃ₗᵢ[ℝ] W))
    (hG : IsSubgroupMicrotransitive G)
    (g : Set (W →L[ℝ] W))
    (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_norm : ∀ T ∈ G, ∀ S ∈ g, (T : W →L[ℝ] W) * S * (T.symm : W →L[ℝ] W) ∈ g)
    (x₀ : W) (hx₀ : ‖x₀‖ = 1)
    (_hk_ne : ∃ K ∈ isotropySet g x₀, K ≠ 0) :
    let N := isotropyKernel g x₀
    let R := isotropyRange g x₀
    (∀ K ∈ isotropySet g x₀, ∀ u : W, K u ∈ orbitClosure g x₀) ∧
    (∀ y ∈ N, ‖y‖ = 1 → ∀ f : StrongDual ℝ W, ‖f‖ ≤ 1 → f y = 1 → ∀ r ∈ R, f r = 0) ∧
    (∃ PN : W →L[ℝ] W,
      PN * PN = PN ∧ ‖PN‖ = 1 ∧
      LinearMap.range (PN : W →ₗ[ℝ] W) = N ∧
      LinearMap.ker (PN : W →ₗ[ℝ] W) = R ∧
      (∀ S ∈ g, ∀ (y : N) (f : StrongDual ℝ N), ‖y‖ = 1 → ‖f‖ ≤ 1 → f y = 1 →
        ∃ hyS : PN (S (y : W)) ∈ N, f ⟨PN (S (y : W)), hyS⟩ = 0) ∧
      (∀ S₁ ∈ g, ∀ S₂ ∈ g,
        (∀ y ∈ N, PN (S₁ y) = 0) → (∀ y ∈ N, PN (S₂ y) = 0) →
        ∀ y ∈ N,
          PN (opBracket S₁ S₂ y) =
            PN (S₁ ((1 - PN) (S₂ y))) - PN (S₂ ((1 - PN) (S₁ y))))) ∧
    (IsConnected {y : N | ‖(y : W)‖ = 1} →
      (∀ y ∈ N, ‖y‖ = 1 →
        isotropyKernel g y = N ∧ isotropySet g y = isotropySet g x₀ ∧ isotropyRange g y = R) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u v : N, ‖u‖ = 1 → ‖v‖ = 1 → ‖v - u‖ < δ →
        ∃ T : N ≃ₗᵢ[ℝ] N, T u = v ∧ ‖(T : N →L[ℝ] N) - 1‖ < ε) := by
  intro N R
  -- Part 1: Range inclusion at x₀
  have hPart1 : ∀ K ∈ isotropySet g x₀, ∀ u : W, K u ∈ orbitClosure g x₀ :=
    isotropy_range_inclusion G hG g hg_lie hg_norm hx₀
  -- Helper: N and R are closed submodules
  have hN_closed : IsClosed (N : Set W) := by
    have hEq : (N : Set W) = ⋂ K ∈ isotropySet g x₀, (LinearMap.ker (K : W →ₗ[ℝ] W) : Set W) := by
      ext w
      simp [N, isotropyKernel]
    rw [hEq]
    exact isClosed_biInter fun K _ => isClosed_eq K.continuous continuous_const
  have hR_closed : IsClosed (R : Set W) := Submodule.isClosed_topologicalClosure _
  -- Part 2a: R ⊆ ker f for every unit y ∈ N and norming functional f of y
  have hR_ker : ∀ y ∈ N, ‖y‖ = 1 → ∀ f : StrongDual ℝ W, ‖f‖ ≤ 1 → f y = 1 → ∀ r ∈ R, f r = 0 := by
    intro y hyN hy_norm f hf hfy
    have hf_orbit : ∀ v ∈ orbitClosure g y, f v = 0 := by
      have hsub : {v : W | ∃ S ∈ g, S y = v} ⊆ {v : W | f v = 0} := by
        rintro _ ⟨S, hSg, rfl⟩
        exact exp_skew_state_zero (hg_skew S hSg) hy_norm hf hfy
      have hcl : IsClosed {v : W | f v = 0} := isClosed_eq f.continuous continuous_const
      exact hcl.closure_subset_iff.mpr hsub
    have hle_ker : (⨆ K ∈ isotropySet g x₀, LinearMap.range (K : W →ₗ[ℝ] W)) ≤
        LinearMap.ker (f : W →ₗ[ℝ] ℝ) := by
      rw [iSup₂_le_iff]
      intro K hK
      rintro _ ⟨u, rfl⟩
      have hKy : K ∈ isotropySet g y := by
        refine ⟨hK.1, ?_⟩
        have hmem := (Submodule.mem_iInf _).mp hyN K
        exact (Submodule.mem_iInf _).mp hmem hK
      exact hf_orbit (K u) (isotropy_range_inclusion G hG g hg_lie hg_norm hy_norm K hKy u)
    have hR_le : R ≤ LinearMap.ker (f : W →ₗ[ℝ] ℝ) := by
      have hcl : IsClosed (LinearMap.ker (f : W →ₗ[ℝ] ℝ) : Set W) :=
        isClosed_eq f.continuous continuous_const
      exact Submodule.topologicalClosure_minimal _ hle_ker hcl
    intro r hr
    exact hR_le hr
  -- Norm-1 inequality on N + R: ‖y‖ ≤ ‖y + r‖
  have hNorm_le : ∀ y ∈ N, ∀ r ∈ R, ‖y‖ ≤ ‖y + r‖ := by
    intro y hy r hr
    by_cases hy0 : y = 0
    · simp [hy0]
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    set y₀ : W := ‖y‖⁻¹ • y
    have hy₀_N : y₀ ∈ N := N.smul_mem _ hy
    have hy₀_norm : ‖y₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hyn)),
          inv_mul_cancel₀ (ne_of_gt hyn)]
    obtain ⟨f, hf_norm, hfy₀⟩ := exists_dual_vector ℝ y₀ (by rw [hy₀_norm]; exact one_ne_zero)
    rw [hy₀_norm, RCLike.ofReal_real_eq_id, id_eq] at hfy₀
    have hfr : f r = 0 := hR_ker y₀ hy₀_N hy₀_norm f (le_of_eq hf_norm) hfy₀ r hr
    have hfy : f y = ‖y‖ := by
      have h1 : y = ‖y‖ • y₀ := by simp [y₀, smul_smul, mul_inv_cancel₀ (ne_of_gt hyn)]
      conv_lhs => rw [h1]
      rw [map_smul, hfy₀, smul_eq_mul, mul_one]
    calc ‖y‖ = f y + f r := by rw [hfy, hfr, add_zero]
      _ = f (y + r) := (map_add f y r).symm
      _ ≤ ‖f (y + r)‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖y + r‖ := f.le_opNorm _
      _ = ‖y + r‖ := by rw [hf_norm, one_mul]
  -- N ⊓ R = ⊥
  have hDisj : Disjoint N R := by
    rw [Submodule.disjoint_def]
    intro w hwN hwR
    have h1 := hNorm_le w hwN (-w) (R.neg_mem hwR)
    rw [add_neg_cancel, norm_zero] at h1
    exact norm_le_zero_iff.mp h1
  -- N ⊔ R is closed
  have hSup_closed : IsClosed ((N ⊔ R : Submodule ℝ W) : Set W) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u w hu hlim
    have hdecomp : ∀ n, ∃ y ∈ N, ∃ r ∈ R, u n = y + r := fun n => by
      obtain ⟨y, hy, r, hr, h⟩ := Submodule.mem_sup.mp (hu n)
      exact ⟨y, hy, r, hr, h.symm⟩
    choose y hy r hr hur using hdecomp
    have hy_cauchy : CauchySeq y := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
      refine ⟨M, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      calc ‖y m - y n‖ ≤ ‖(y m - y n) + (r m - r n)‖ :=
            hNorm_le _ (N.sub_mem (hy m) (hy n)) _ (R.sub_mem (hr m) (hr n))
        _ = ‖(y m + r m) - (y n + r n)‖ := by congr 1; abel
        _ = dist (u m) (u n) := by rw [← hur m, ← hur n, dist_eq_norm]
        _ < ε := hM m hm n hn
    obtain ⟨y₀, hy₀_lim⟩ := cauchySeq_tendsto_of_complete hy_cauchy
    have hy₀_N : y₀ ∈ N := hN_closed.mem_of_tendsto hy₀_lim (Eventually.of_forall hy)
    have hr_lim : Tendsto r atTop (nhds (w - y₀)) := by
      have hsub : Tendsto (fun n => u n - y n) atTop (nhds (w - y₀)) := hlim.sub hy₀_lim
      have hr_eq : (fun n => u n - y n) = r := by ext n; rw [hur n]; abel
      rwa [hr_eq] at hsub
    have hr₀_R : w - y₀ ∈ R := hR_closed.mem_of_tendsto hr_lim (Eventually.of_forall hr)
    have hw_eq : w = y₀ + (w - y₀) := by abel
    rw [hw_eq]
    exact Submodule.add_mem_sup hy₀_N hr₀_R
  -- Prove N ⊔ R = ⊤ via uniform convexity norming vector + Hahn-Banach
  have hSup_top : (N ⊔ R : Submodule ℝ W) = ⊤ := by
    by_contra hne
    have hex : ∃ w₀ : W, w₀ ∉ (N ⊔ R : Submodule ℝ W) := by
      by_contra hall; push Not at hall
      exact hne (eq_top_iff.mpr fun w _ => hall w)
    obtain ⟨w₀, hw₀⟩ := hex
    -- Separate closed subspace N ⊔ R from w₀ using geometric Hahn-Banach
    obtain ⟨f, s, hfs_lt, hfs_gt⟩ := geometric_hahn_banach_closed_point
      (N ⊔ R).convex hSup_closed hw₀
    have hf_sub_zero : ∀ z ∈ (N ⊔ R : Submodule ℝ W), f z = 0 := by
      intro z hz
      by_contra hfz
      have hbig := hfs_lt (((s + 1) / f z) • z) ((N ⊔ R).smul_mem _ hz)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfz] at hbig
      linarith
    have hf_ne : f ≠ 0 := by
      intro h0
      have h1 := hfs_lt 0 (N ⊔ R).zero_mem
      have h2 := hfs_gt
      simp [h0] at h1 h2
      linarith
    have hf_norm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
    set ft : StrongDual ℝ W := ‖f‖⁻¹ • f
    have hft_norm : ‖ft‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hf_norm_pos)),
          inv_mul_cancel₀ (ne_of_gt hf_norm_pos)]
    have hft_zero : ∀ z ∈ (N ⊔ R : Submodule ℝ W), ft z = 0 := by
      intro z hz; simp [ft, hf_sub_zero z hz]
    obtain ⟨u, hu_norm, hft_u, hu_uniq⟩ := uniform_convex_exists_unique_norming ft hft_norm
    -- Show u ∈ N: for every K ∈ isotropySet g x₀, ft (exp(t K) u) = ft u = 1 ⇒ exp(t K) u = u ⇒ K u = 0
    have hu_N : u ∈ N := by
      rw [show N = ⨅ K ∈ isotropySet g x₀, LinearMap.ker (K : W →ₗ[ℝ] W) from rfl]
      rw [Submodule.mem_iInf]
      intro K
      rw [Submodule.mem_iInf]
      intro hK
      -- Show ft (K v) = 0 for all v : W
      have hft_K : ∀ v : W, ft (K v) = 0 := by
        intro v
        have hKv_R : K v ∈ R :=
          Submodule.le_topologicalClosure _
            (Submodule.mem_iSup_of_mem K (Submodule.mem_iSup_of_mem hK ⟨v, rfl⟩))
        exact hft_zero (K v) (Submodule.mem_sup_right hKv_R)
      -- Show ft (exp (t • K) u) = ft u for all t : ℝ
      have hft_exp : ∀ t : ℝ, ft (NormedSpace.exp (t • K) u) = 1 := by
        intro t
        have hHas : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (t • K) ^ n) (NormedSpace.exp (t • K)) := by
          simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • K)
        have hEval : Continuous (fun T : W →L[ℝ] W => ft (T u)) :=
          ft.continuous.comp (ContinuousLinearMap.apply ℝ W u).continuous
        have hHas_ft : HasSum (fun n : ℕ => ft ((((n.factorial : ℝ)⁻¹) • (t • K) ^ n) u))
            (ft (NormedSpace.exp (t • K) u)) :=
          hHas.map (ft.comp (ContinuousLinearMap.apply ℝ W u)).toLinearMap hEval
        have hterm : ∀ n : ℕ, n ≠ 0 → ft ((((n.factorial : ℝ)⁻¹) • (t • K) ^ n) u) = 0 := by
          intro n hn
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          simp only [smul_apply, pow_succ', mul_apply_eq_comp,
            map_smul, smul_eq_mul, hft_K, mul_zero]
        have hsum_eq : ft (NormedSpace.exp (t • K) u) = ft ((((Nat.factorial 0 : ℝ)⁻¹) • (t • K) ^ 0) u) := by
          have h0 : HasSum (fun n : ℕ => ft ((((n.factorial : ℝ)⁻¹) • (t • K) ^ n) u))
              (ft ((((Nat.factorial 0 : ℝ)⁻¹) • (t • K) ^ 0) u)) :=
            hasSum_single 0 hterm
          exact hHas_ft.unique h0
        simpa [hft_u] using hsum_eq
      -- By uniqueness of norming vector of ft, exp (t • K) u = u for all t : ℝ
      have hexp_fix : ∀ t : ℝ, NormedSpace.exp (t • K) u = u := by
        intro t
        refine hu_uniq (NormedSpace.exp (t • K) u) ?_ (hft_exp t)
        rw [hg_skew K hK.1 t u, hu_norm]
      -- Hence K u = 0 via norm_exp_sub_one_sub_le
      show K u = 0
      by_contra hKu
      have hpos : 0 < ‖K u‖ := norm_pos_iff.mpr hKu
      set C := ‖K‖ ^ 2 * Real.exp ‖K‖ + 1
      have hC : 0 < C := by positivity
      set t := min (1 : ℝ) (‖K u‖ / (2 * C))
      have ht0 : 0 < t := lt_min one_pos (div_pos hpos (by positivity))
      have ht1 : t ≤ 1 := min_le_left _ _
      have ht2 : t ≤ ‖K u‖ / (2 * C) := min_le_right _ _
      have hrem := norm_exp_sub_one_sub_le (t • K)
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht0), mul_pow] at hrem
      have hKu_le : t * ‖K u‖ ≤ t ^ 2 * ‖K‖ ^ 2 * Real.exp (t * ‖K‖) := by
        have h1 : (NormedSpace.exp (t • K) - 1 - t • K) u = -(t • K u) := by
          simp [hexp_fix t]
        calc t * ‖K u‖ = ‖-(t • K u)‖ := by
              rw [norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt ht0)]
          _ = ‖(NormedSpace.exp (t • K) - 1 - t • K) u‖ := by rw [← h1]
          _ ≤ ‖NormedSpace.exp (t • K) - 1 - t • K‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖NormedSpace.exp (t • K) - 1 - t • K‖ := by rw [hu_norm, mul_one]
          _ ≤ t ^ 2 * ‖K‖ ^ 2 * Real.exp (t * ‖K‖) := by linarith
      have hexp_le : Real.exp (t * ‖K‖) ≤ Real.exp ‖K‖ :=
        Real.exp_le_exp.mpr (by nlinarith [norm_nonneg K])
      have hleC : t * ‖K u‖ ≤ t ^ 2 * C := by
        have h1 : ‖K‖ ^ 2 * Real.exp (t * ‖K‖) ≤ C := by
          dsimp [C]; nlinarith [sq_nonneg ‖K‖]
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
        linarith
      have hdiv : ‖K u‖ ≤ t * C := le_of_mul_le_mul_left (by nlinarith) ht0
      have htC : t * (2 * C) ≤ ‖K u‖ := (le_div_iff₀ (by positivity)).mp ht2
      linarith
    have hft_u_zero : ft u = 0 := hft_zero u (Submodule.mem_sup_left hu_N)
    linarith
  -- Construct norm-1 projection PN : W →L[ℝ] W with range N and ker R
  have hUnique : ∀ w : W, ∃! p : N × R, (p.1 : W) + (p.2 : W) = w := by
    intro w
    have hw : w ∈ (N ⊔ R : Submodule ℝ W) := by rw [hSup_top]; trivial
    obtain ⟨y, hy, r, hr, hyr⟩ := Submodule.mem_sup.mp hw
    refine ⟨(⟨y, hy⟩, ⟨r, hr⟩), hyr, ?_⟩
    rintro ⟨⟨y', hy'⟩, ⟨r', hr'⟩⟩ h'
    have hdiff : y' - y = r - r' := by
      have h1 : y' + r' = y + r := h'.trans hyr.symm
      have h2 : (y' - y) + r' = r := by
        rw [sub_add_eq_add_sub, h1, add_sub_cancel_left]
      exact eq_sub_of_add_eq h2
    have hmemN : y' - y ∈ N := N.sub_mem hy' hy
    have hmemR : y' - y ∈ R := by rw [hdiff]; exact R.sub_mem hr hr'
    have h0 : y' - y = 0 := (Submodule.disjoint_def.mp hDisj) _ hmemN hmemR
    have hy_eq : y' = y := sub_eq_zero.mp h0
    have hr_eq : r' = r := by rw [hy_eq, sub_self] at hdiff; exact (sub_eq_zero.mp hdiff.symm).symm
    ext <;> assumption
  let pN_fun : W → W := fun w => ((Classical.choose (hUnique w)).1 : W)
  have hpN_mem : ∀ w, pN_fun w ∈ N := fun w => (Classical.choose (hUnique w)).1.2
  have hpN_sub_mem : ∀ w, w - pN_fun w ∈ R := by
    intro w
    have hspec := (Classical.choose_spec (hUnique w)).1
    have hEq : w - pN_fun w = ((Classical.choose (hUnique w)).2 : W) := by
      dsimp [pN_fun]; exact (eq_sub_of_add_eq' hspec).symm
    rw [hEq]
    exact (Classical.choose (hUnique w)).2.2
  have hpN_uniq : ∀ (w y : W), y ∈ N → w - y ∈ R → pN_fun w = y := by
    intro w y hy hwy
    have hspec := (Classical.choose_spec (hUnique w)).2 (⟨y, hy⟩, ⟨w - y, hwy⟩) (by simp)
    exact congrArg (fun p : N × R => (p.1 : W)) hspec.symm
  let PN_lin : W →ₗ[ℝ] W :=
    { toFun := pN_fun
      map_add' := fun u v =>
        hpN_uniq (u + v) (pN_fun u + pN_fun v) (N.add_mem (hpN_mem u) (hpN_mem v))
          (by
            have : (u + v) - (pN_fun u + pN_fun v) = (u - pN_fun u) + (v - pN_fun v) := by abel
            rw [this]; exact R.add_mem (hpN_sub_mem u) (hpN_sub_mem v))
      map_smul' := fun c u =>
        hpN_uniq (c • u) (c • pN_fun u) (N.smul_mem c (hpN_mem u))
          (by
            have : c • u - c • pN_fun u = c • (u - pN_fun u) := by rw [smul_sub]
            rw [this]; exact R.smul_mem c (hpN_sub_mem u)) }
  let PN : W →L[ℝ] W := PN_lin.mkContinuous 1 fun w => by
    have h1 := hNorm_le (pN_fun w) (hpN_mem w) (w - pN_fun w) (hpN_sub_mem w)
    simpa [PN_lin] using h1
  have hPN_apply : ∀ w, PN w = pN_fun w := fun _ => rfl
  have hPN_on_N : ∀ y ∈ N, PN y = y := fun y hy =>
    hpN_uniq y y hy (by simp [R.zero_mem])
  have hPN_on_R : ∀ r ∈ R, PN r = 0 := fun r hr =>
    hpN_uniq r 0 N.zero_mem (by simpa using hr)
  have hPN_idem : PN * PN = PN := by
    ext w; exact hPN_on_N (PN w) (hpN_mem w)
  have hx₀_N : x₀ ∈ N := by
    rw [show N = ⨅ K ∈ isotropySet g x₀, LinearMap.ker (K : W →ₗ[ℝ] W) from rfl]
    rw [Submodule.mem_iInf]; intro K; rw [Submodule.mem_iInf]; intro hK
    exact hK.2
  have hPN_norm : ‖PN‖ = 1 := by
    apply le_antisymm
    · exact LinearMap.mkContinuous_norm_le PN_lin zero_le_one _
    · have h1 : ‖PN x₀‖ ≤ ‖PN‖ * ‖x₀‖ := PN.le_opNorm x₀
      rw [hPN_on_N x₀ hx₀_N, hx₀, mul_one] at h1
      exact h1
  have hPN_range : LinearMap.range (PN : W →ₗ[ℝ] W) = N := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩; exact hpN_mem v
    · intro hw; exact ⟨w, hPN_on_N w hw⟩
  have hPN_ker : LinearMap.ker (PN : W →ₗ[ℝ] W) = R := by
    ext w
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor
    · intro h0
      have h1 := hpN_sub_mem w
      rw [show pN_fun w = 0 from h0, sub_zero] at h1
      exact h1
    · intro hr; exact hPN_on_R w hr
  -- Part 4a: A_S = P_N ∘ S|_N is state-skew-Hermitian on N
  have hBlockSkew : ∀ S ∈ g, ∀ (y : N) (f : StrongDual ℝ N), ‖y‖ = 1 → ‖f‖ ≤ 1 → f y = 1 →
      ∃ hyS : PN (S (y : W)) ∈ N, f ⟨PN (S (y : W)), hyS⟩ = 0 := by
    intro S hSg y f hy hf hfy
    refine ⟨hpN_mem (S (y : W)), ?_⟩
    -- Lift f to StrongDual ℝ W via PN
    let P_to_N : W →L[ℝ] N :=
      { toLinearMap :=
          { toFun := fun w => ⟨PN w, hpN_mem w⟩
            map_add' := fun u v => by ext; exact map_add PN u v
            map_smul' := fun c u => by ext; exact map_smul PN c u }
        cont := PN.continuous.subtype_mk _ }
    let F : StrongDual ℝ W := f.comp P_to_N
    have hF_norm : ‖F‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound F zero_le_one fun w => ?_
      calc ‖F w‖ = ‖f (P_to_N w)‖ := rfl
        _ ≤ ‖f‖ * ‖P_to_N w‖ := f.le_opNorm _
        _ ≤ 1 * ‖PN w‖ := by
            have h1 : ‖P_to_N w‖ = ‖PN w‖ := rfl
            rw [h1]; nlinarith [norm_nonneg (PN w)]
        _ ≤ 1 * (‖PN‖ * ‖w‖) := by linarith [PN.le_opNorm w]
        _ = 1 * ‖w‖ := by rw [hPN_norm, one_mul]
    have hF_y : F (y : W) = 1 := by
      change f ⟨PN (y : W), hpN_mem (y : W)⟩ = 1
      have hEq : (⟨PN (y : W), hpN_mem (y : W)⟩ : N) = y := by
        ext; exact hPN_on_N (y : W) y.2
      rw [hEq, hfy]
    have hy_W : ‖(y : W)‖ = 1 := hy
    exact exp_skew_state_zero (hg_skew S hSg) hy_W hF_norm hF_y
  -- Part 4b: (N, N)-block commutator identity
  have hBlockComm : ∀ S₁ ∈ g, ∀ S₂ ∈ g,
      (∀ y ∈ N, PN (S₁ y) = 0) → (∀ y ∈ N, PN (S₂ y) = 0) →
      ∀ y ∈ N,
        PN (opBracket S₁ S₂ y) =
          PN (S₁ ((1 - PN) (S₂ y))) - PN (S₂ ((1 - PN) (S₁ y))) := by
    intro S₁ _ S₂ _ hS₁ hS₂ y hy
    have h1 : (1 - PN) (S₂ y) = S₂ y := by simp [hS₂ y hy]
    have h2 : (1 - PN) (S₁ y) = S₁ y := by simp [hS₁ y hy]
    rw [h1, h2]
    simp [opBracket, map_sub]
  -- Part 3: Leaf invariance and microtransitivity of N (assuming S_N connected)
  have hPart3 : IsConnected {y : N | ‖(y : W)‖ = 1} →
      (∀ y ∈ N, ‖y‖ = 1 →
        isotropyKernel g y = N ∧ isotropySet g y = isotropySet g x₀ ∧ isotropyRange g y = R) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u v : N, ‖u‖ = 1 → ‖v‖ = 1 → ‖v - u‖ < δ →
        ∃ T : N ≃ₗᵢ[ℝ] N, T u = v ∧ ‖(T : N →L[ℝ] N) - 1‖ < ε :=
    fun hConn => isotropy_leaf_invariance G hG g hg_norm x₀ hx₀ hx₀_N hN_closed hConn
  exact ⟨hPart1, hR_ker, ⟨PN, hPN_idem, hPN_norm, hPN_range, hPN_ker, hBlockSkew, hBlockComm⟩, hPart3⟩

end IsotropySplit

end MicrotransitiveBanachSpacesAreHilbert.Problem15

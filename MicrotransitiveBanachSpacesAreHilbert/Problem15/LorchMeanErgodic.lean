/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.WOTCompact
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lorch's Reflexive Mean Ergodic Theorem (`C14`)

Pure-kernel proof (zero external citations) of `LorchReflexiveMeanErgodic`
(`Problem15/HeadlineDefs.lean`): on every reflexive real Banach space `E`, every
power-bounded continuous linear operator `T : E →L[ℝ] E` is mean ergodic, i.e.,
the Cesàro averages `((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), (T ^ k) x`
converge in norm for every `x : E`.

Proof outline:
1. Uniform operator-norm bound `‖A n‖ ≤ M := max C 0` for the Cesàro averages
   `A n = ((n : ℝ) + 1)⁻¹ • ∑_{k=0}^n T^k`, and telescoping identities
   `(1 - T) * A n = A n * (1 - T) = ((n : ℝ) + 1)⁻¹ • (1 - T^(n+1)) → 0`.
2. Reflexive ultrafilter limit (`WOTCompact.exists_tendsto_ultrafilter_apply`
   along `Filter.hyperfilter ℕ`) yields `P : E →L[ℝ] E` with `φ (A n x) → φ (P x)`
   for every `φ : StrongDual ℝ E`; put `y := P x`.
3. Since `(1 - T) (A n x) → 0` in norm, `φ ((1 - T) y) = 0` for all `φ`, so
   `T y = y` by `SeparatingDual.eq_iff_forall_dual_eq`, hence `A n y = y`.
4. Each `x - A n x` lies in `range (1 - T)`. Geometric Hahn–Banach separation
   (`geometric_hahn_banach_closed_point`) shows `x - y ∈ closure (range (1 - T))`.
5. Since `A n` tends pointwise to zero on `range (1 - T)` and is uniformly bounded by `M`,
   `A n x - y = A n (x - y) → 0` in norm.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology

universe u

private theorem one_sub_mul_geom_sum {R : Type*} [Ring R] (T : R) (n : ℕ) :
    (1 - T) * ∑ k ∈ Finset.range n, T ^ k = 1 - T ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ', sub_add_sub_cancel]

private theorem geom_sum_mul_one_sub {R : Type*} [Ring R] (T : R) (n : ℕ) :
    (∑ k ∈ Finset.range n, T ^ k) * (1 - T) = 1 - T ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ, sub_add_sub_cancel]

/-- Pure-kernel discharge of **C14** (`LorchReflexiveMeanErgodic`): on every reflexive
real Banach space `E`, every power-bounded operator `T : E →L[ℝ] E` has norm-convergent
Cesàro averages for every `x : E`. -/
theorem lorchReflexiveMeanErgodic_pure : LorchReflexiveMeanErgodic.{u} := by
  intro E _ _ _ hJ T hC x
  obtain ⟨C, hC⟩ := hC
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right C 0
  have hTM : ∀ k : ℕ, ‖T ^ k‖ ≤ M := fun k => (hC k).trans (le_max_left C 0)
  let A : ℕ → E →L[ℝ] E := fun n =>
    ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), T ^ k
  have hA_apply : ∀ (n : ℕ) (z : E),
      A n z = ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), (T ^ k) z := by
    intro n z
    simp only [A, smul_apply, sum_apply]
  have hA_bound : ∀ n : ℕ, ‖A n‖ ≤ M := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc
      ‖A n‖ = ‖((n : ℝ) + 1)⁻¹‖ * ‖∑ k ∈ Finset.range (n + 1), T ^ k‖ := norm_smul _ _
      _ = ((n : ℝ) + 1)⁻¹ * ‖∑ k ∈ Finset.range (n + 1), T ^ k‖ := by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), ‖T ^ k‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
      _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ _k ∈ Finset.range (n + 1), M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hTM k) (inv_nonneg.mpr hpos.le)
      _ = ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * M) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ = M := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have h_left_eq : ∀ n : ℕ, (1 - T) * A n = ((n : ℝ) + 1)⁻¹ • (1 - T ^ (n + 1)) := by
    intro n
    simp only [A, mul_smul_comm, one_sub_mul_geom_sum]
  have h_right_eq : ∀ n : ℕ, A n * (1 - T) = ((n : ℝ) + 1)⁻¹ • (1 - T ^ (n + 1)) := by
    intro n
    simp only [A, smul_mul_assoc, geom_sum_mul_one_sub]
  have h_tel_zero : ∀ w : E,
      Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ • ((1 : E →L[ℝ] E) - T ^ (n + 1))) w)
        atTop (nhds 0) := by
    intro w
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ((1 + M) * ‖w‖)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa only [zero_mul] using h1.mul_const ((1 + M) * ‖w‖)
    refine squeeze_zero_norm (fun n => ?_) hinv
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [smul_apply, sub_apply, one_apply_eq_self, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
    calc
      ‖w - (T ^ (n + 1)) w‖ ≤ ‖w‖ + ‖(T ^ (n + 1)) w‖ := norm_sub_le _ _
      _ ≤ ‖w‖ + ‖T ^ (n + 1)‖ * ‖w‖ := add_le_add le_rfl ((T ^ (n + 1)).le_opNorm w)
      _ ≤ ‖w‖ + M * ‖w‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (hTM (n + 1)) (norm_nonneg w))
      _ = (1 + M) * ‖w‖ := by ring
  have h_left_zero : ∀ w : E, Tendsto (fun n : ℕ => (1 - T) (A n w)) atTop (nhds 0) := by
    intro w
    simpa only [← mul_apply_eq_comp, h_left_eq] using h_tel_zero w
  have h_right_zero : ∀ w : E, Tendsto (fun n : ℕ => A n ((1 - T) w)) atTop (nhds 0) := by
    intro w
    simpa only [← mul_apply_eq_comp, h_right_eq] using h_tel_zero w
  -- Step 2: Reflexive ultrafilter weak limit of `A n` along `Filter.hyperfilter ℕ`
  obtain ⟨P, -, hP⟩ :=
    exists_tendsto_ultrafilter_apply hJ (Filter.hyperfilter ℕ) (Eventually.of_forall hA_bound)
  let y : E := P x
  -- Step 3: `T y = y` by Hahn-Banach separation, hence `A n y = y`
  have hTy : T y = y := by
    have hsub : (1 - T) y = 0 :=
      (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ => by
        rw [map_zero]
        have h1 : Tendsto (fun n : ℕ => φ ((1 - T) (A n x)))
            (Filter.hyperfilter ℕ : Filter ℕ) (nhds (φ ((1 - T) y))) :=
          hP x (φ.comp (1 - T))
        have h2 : Tendsto (fun n : ℕ => φ ((1 - T) (A n x)))
            (Filter.hyperfilter ℕ : Filter ℕ) (nhds 0) := by
          have h0 : Tendsto (fun n : ℕ => φ ((1 - T) (A n x))) atTop (nhds 0) := by
            simpa only [Function.comp_def, map_zero] using
              (φ.continuous.tendsto 0).comp (h_left_zero x)
          exact h0.mono_left hyperfilter_le_atTop
        exact tendsto_nhds_unique h1 h2
    have hsub' : y - T y = 0 := by
      simpa only [sub_apply, one_apply_eq_self] using hsub
    exact (sub_eq_zero.mp hsub').symm
  have hTpow_y : ∀ k : ℕ, (T ^ k) y = y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_apply_eq_comp, hTy, ih]
  have hAy : ∀ n : ℕ, A n y = y := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hA_apply]
    simp only [hTpow_y, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ hpos.ne', one_smul]
  -- Step 4: `x - y ∈ closure (range (1 - T))` via geometric Hahn-Banach
  let R0 : Submodule ℝ E := LinearMap.range (((1 : E →L[ℝ] E) - T : E →L[ℝ] E) : E →ₗ[ℝ] E)
  let R : Submodule ℝ E := R0.topologicalClosure
  have hsub_mem_R0 : ∀ n : ℕ, x - A n x ∈ R0 := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h_eq : x - A n x =
        ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), (x - (T ^ k) x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_one,
        inv_mul_cancel₀ hpos.ne', one_smul, hA_apply]
    rw [h_eq]
    refine R0.smul_mem _ (R0.sum_mem fun k _ => ?_)
    refine ⟨(∑ j ∈ Finset.range k, T ^ j) x, ?_⟩
    change ((1 : E →L[ℝ] E) - T) ((∑ j ∈ Finset.range k, T ^ j) x) = x - (T ^ k) x
    rw [← mul_apply_eq_comp, one_sub_mul_geom_sum, sub_apply, one_apply_eq_self]
  have hxy_R : x - y ∈ R := by
    by_contra hnot
    obtain ⟨φ, s, hφ_lt, hφ_gt⟩ :=
      geometric_hahn_banach_closed_point R.convex R0.isClosed_topologicalClosure hnot
    have hφ_zero : ∀ z ∈ R, φ z = 0 := by
      intro z hz
      by_contra hfz
      have hbig := hφ_lt (((s + 1) / φ z) • z) (R.smul_mem _ hz)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfz] at hbig
      linarith
    have hs_pos : 0 < s := by
      have h0 := hφ_lt 0 R.zero_mem
      rw [map_zero] at h0
      exact h0
    have hφ_const : ∀ n : ℕ, φ (A n x) = φ x := by
      intro n
      have hz : φ (x - A n x) = 0 := hφ_zero _ (Submodule.le_topologicalClosure R0 (hsub_mem_R0 n))
      rw [map_sub, sub_eq_zero] at hz
      exact hz.symm
    have hφ_eq : φ y = φ x := by
      have hlim := hP x φ
      simp_rw [hφ_const] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hφ_xy : φ (x - y) = 0 := by rw [map_sub, hφ_eq, sub_self]
    linarith
  -- Step 5: `A n x - y = A n (x - y) → 0` in norm
  refine ⟨y, ?_⟩
  have h_conv : Tendsto (fun n : ℕ => A n x) atTop (nhds y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hxy_cl : x - y ∈ closure (R0 : Set E) := by
      rwa [← Submodule.topologicalClosure_coe]
    have hδ : 0 < ε / (2 * (M + 1)) := by positivity
    obtain ⟨z, hz_R0, hz_dist⟩ := Metric.mem_closure_iff.mp hxy_cl _ hδ
    obtain ⟨w, hw⟩ := hz_R0
    change (1 - T) w = z at hw
    subst hw
    have h_ev := Metric.tendsto_atTop.mp (h_right_zero w) (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := h_ev
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have h_split : A n x - y = A n ((x - y) - (1 - T) w) + A n ((1 - T) w) := by
      have h1 : A n x - y = A n (x - y) := by rw [map_sub, hAy n]
      rw [h1, ← map_add, sub_add_cancel]
    rw [h_split]
    have h_t1 : ‖A n ((x - y) - (1 - T) w)‖ < ε / 2 := by
      have hdist_norm : ‖(x - y) - (1 - T) w‖ < ε / (2 * (M + 1)) := by
        simpa only [dist_eq_norm] using hz_dist
      calc
        ‖A n ((x - y) - (1 - T) w)‖ ≤ ‖A n‖ * ‖(x - y) - (1 - T) w‖ := (A n).le_opNorm _
        _ ≤ M * ‖(x - y) - (1 - T) w‖ :=
          mul_le_mul_of_nonneg_right (hA_bound n) (norm_nonneg _)
        _ ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hdist_norm.le hM0
        _ < (M + 1) * (ε / (2 * (M + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) hδ
        _ = ε / 2 := by
          have hM1 : M + 1 ≠ 0 := by positivity
          field_simp [hM1]
    have h_t2 : ‖A n ((1 - T) w)‖ < ε / 2 := by
      simpa only [dist_zero_right] using hN n hn
    calc
      ‖A n ((x - y) - (1 - T) w) + A n ((1 - T) w)‖
          ≤ ‖A n ((x - y) - (1 - T) w)‖ + ‖A n ((1 - T) w)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h_t1 h_t2
      _ = ε := add_halves ε
  simpa only [hA_apply] using h_conv

end MicrotransitiveBanachSpacesAreHilbert.Problem15

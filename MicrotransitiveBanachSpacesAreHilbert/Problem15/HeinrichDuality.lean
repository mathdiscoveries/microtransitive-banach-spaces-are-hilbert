/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.BanachUltrapowerProps

/-!
# Problem 1.5 — Pure-Kernel Proof of Heinrich's Ultrapower Duality Theorem (`C7`)

This module discharges **C7** (`HeinrichUltrapowerDuality.{u}`, Heinrich 1980, Prop. 7.1) from
`Problem15.HeadlineDefs` in pure-kernel Lean 4 (`0 sorry`, `0 warnings`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

## Proof Overview (Direct Norm-Attainment + Support-Functional Uniqueness)
1. By `Problem15.BanachUltrapowerProps`, the ultrapower `E^𝒰 = BanachUltrapower E 𝒰` inherits
   completeness, uniform convexity, and uniform smoothness from `E`.
2. For any nonzero `Ψ ∈ (E^𝒰)^*`, normalize `Ψ' := ‖Ψ‖⁻¹ • Ψ` (`‖Ψ'‖ = 1`). Choose unit vectors
   `u_n ∈ E^𝒰` with `Ψ'(u_n) > 1 - 1 / (n + 2)`. Uniform convexity forces `(u_n)` to be Cauchy,
   so completeness yields a unit vector `u ∈ E^𝒰` attaining `Ψ'(u) = 1`.
3. Choose a unit-norm representative `x` of `u` (`BanachUltrapower.exists_unit_rep`) and lift
   coordinatewise Hahn–Banach supporting functionals `f_n ∈ E^*` (`‖f_n‖ = 1`, `f_n(x_n) = 1`).
   Then `Φ := ultrapowerDualMap E 𝒰 (mk f)` satisfies `‖Φ‖ ≤ 1` and `Φ(u) = 1`.
4. Uniform smoothness of `E^𝒰` forces uniqueness of the supporting functional at `u`: for every
   unit `v` and `t > 0`, `t * (Ψ'(v) - Φ(v)) ≤ ‖u + t • v‖ + ‖u - t • v‖ - 2 = o(t)`, hence
   `Ψ' = Φ` and `Ψ = ultrapowerDualMap E 𝒰 (‖Ψ‖ • mk f)`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology

universe u

/-- Every norm-1 continuous linear functional on a complete uniformly convex real Banach space
attains its norm on the unit sphere (direct Cauchy argument, without Milman–Pettis). -/
private lemma exists_unit_norm_attainment
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [UniformConvexSpace W]
    (ψ : StrongDual ℝ W) (hψ : ‖ψ‖ = 1) :
    ∃ u : W, ‖u‖ = 1 ∧ ψ u = 1 := by
  have hseq : ∀ n : ℕ, ∃ w : W, ‖w‖ = 1 ∧ 1 - 1 / ((n : ℝ) + 2) < ψ w := by
    intro n
    have hε_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hlt : 1 - 1 / ((n : ℝ) + 2) < ‖ψ‖ := by rw [hψ]; linarith
    have hnot : ¬ (∀ v : W, ‖ψ v‖ ≤ (1 - 1 / ((n : ℝ) + 2)) * ‖v‖) := by
      intro hall
      have hnn : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hinv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) h2
        linarith
      have hle := ContinuousLinearMap.opNorm_le_bound ψ hnn hall
      linarith
    obtain ⟨v, hv⟩ := not_forall.mp hnot
    replace hv : (1 - 1 / ((n : ℝ) + 2)) * ‖v‖ < ‖ψ v‖ := not_le.mp hv
    have hv_pos : 0 < ‖v‖ := by
      by_contra hle
      have h0 : ‖v‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg v)
      have hv0 : v = 0 := norm_eq_zero.mp h0
      simp [hv0] at hv
    have hgt : 1 - 1 / ((n : ℝ) + 2) < |ψ v| / ‖v‖ := by
      rw [lt_div_iff₀ hv_pos]
      simpa [Real.norm_eq_abs] using hv
    by_cases hsign : 0 ≤ ψ v
    · refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
      · rw [map_smul, smul_eq_mul, ← div_eq_inv_mul, ← abs_of_nonneg hsign]
        exact hgt
    · refine ⟨-(‖v‖⁻¹ • v), ?_, ?_⟩
      · rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos,
          inv_mul_cancel₀ hv_pos.ne']
      · rw [map_neg, map_smul, smul_eq_mul, ← mul_neg, ← div_eq_inv_mul,
          ← abs_of_neg (not_le.mp hsign)]
        exact hgt
  choose u hu_norm hu_val using hseq
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, huc⟩ := UniformConvexSpace.uniform_convex (E := W) hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    refine ⟨N, fun m hm k hk => ?_⟩
    rw [dist_eq_norm]
    by_contra hge
    have hdist : ε ≤ ‖u m - u k‖ := not_lt.mp hge
    have hsum_norm : ‖u m + u k‖ ≤ 2 - δ := huc (hu_norm m) (hu_norm k) hdist
    have hψ_le : ψ (u m + u k) ≤ ‖u m + u k‖ := by
      calc ψ (u m + u k) ≤ |ψ (u m + u k)| := le_abs_self _
        _ = ‖ψ (u m + u k)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ‖ * ‖u m + u k‖ := ψ.le_opNorm _
        _ = ‖u m + u k‖ := by rw [hψ, one_mul]
    have hm_inv : 1 / ((m : ℝ) + 2) < δ / 2 := by
      have h1 : 2 / δ < (m : ℝ) + 2 := by
        have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      have h2 : 0 < (m : ℝ) + 2 := by positivity
      have h3 : 2 < ((m : ℝ) + 2) * δ := (div_lt_iff₀ hδ_pos).mp h1
      rw [div_lt_iff₀ h2]
      linarith [show δ / 2 * ((m : ℝ) + 2) = ((m : ℝ) + 2) * δ / 2 by ring]
    have hk_inv : 1 / ((k : ℝ) + 2) < δ / 2 := by
      have h1 : 2 / δ < (k : ℝ) + 2 := by
        have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have h2 : 0 < (k : ℝ) + 2 := by positivity
      have h3 : 2 < ((k : ℝ) + 2) * δ := (div_lt_iff₀ hδ_pos).mp h1
      rw [div_lt_iff₀ h2]
      linarith [show δ / 2 * ((k : ℝ) + 2) = ((k : ℝ) + 2) * δ / 2 by ring]
    have hψ_gt : 2 - δ < ψ (u m + u k) := by
      rw [map_add]
      linarith [hu_val m, hu_val k]
    linarith
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu₀_norm : ‖u₀‖ = 1 := by
    have h1 : Tendsto (fun n => ‖u n‖) atTop (nhds ‖u₀‖) := hu₀.norm
    have h2 : (fun n => ‖u n‖) = fun _ => (1 : ℝ) := funext hu_norm
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  refine ⟨u₀, hu₀_norm, ?_⟩
  have hψ_lim : Tendsto (fun n => ψ (u n)) atTop (nhds (ψ u₀)) :=
    (ψ.continuous.tendsto u₀).comp hu₀
  have hle : ψ u₀ ≤ 1 := by
    calc ψ u₀ ≤ |ψ u₀| := le_abs_self _
      _ = ‖ψ u₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ψ‖ * ‖u₀‖ := ψ.le_opNorm u₀
      _ = 1 := by rw [hψ, hu₀_norm, mul_one]
  have hge : 1 ≤ ψ u₀ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have hev : ∀ᶠ n in atTop, 1 - ε ≤ ψ (u n) := by
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have h1 : 1 / ε < (n : ℝ) + 2 := by
        have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have h2 : 0 < (n : ℝ) + 2 := by positivity
      have h3 : 1 / ((n : ℝ) + 2) < ε := by
        rw [div_lt_iff₀ h2, mul_comm]
        exact (div_lt_iff₀ hε).mp h1
      linarith [hu_val n]
    have hbound : 1 - ε ≤ ψ u₀ := ge_of_tendsto hψ_lim hev
    linarith
  exact le_antisymm hle hge

/-- In a uniformly smooth real normed space, the supporting functional at any unit vector is
unique among continuous linear functionals of norm at most `1`. -/
private lemma eq_of_support_of_isUniformlySmooth
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hUS : IsUniformlySmooth W)
    {u : W} (hu : ‖u‖ = 1)
    {ψ φ : StrongDual ℝ W}
    (hψ_norm : ‖ψ‖ ≤ 1) (hφ_norm : ‖φ‖ ≤ 1)
    (hψ_u : ψ u = 1) (hφ_u : φ u = 1) :
    ψ = φ := by
  have hle_unit : ∀ v : W, ‖v‖ = 1 → ψ v ≤ φ v := by
    intro v hv
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := hUS (ε / 2) (half_pos hε)
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ_pos
    have ht_lt : t < δ := half_lt_self hδ_pos
    have hsmooth : (‖u + t • v‖ + ‖u - t • v‖) / 2 - 1 ≤ (ε / 2) * t :=
      hδ t ht_pos ht_lt u v hu hv
    have h1 : 1 + t * ψ v ≤ ‖u + t • v‖ := by
      calc 1 + t * ψ v = ψ (u + t • v) := by rw [map_add, map_smul, smul_eq_mul, hψ_u]
        _ ≤ |ψ (u + t • v)| := le_abs_self _
        _ = ‖ψ (u + t • v)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ψ‖ * ‖u + t • v‖ := ψ.le_opNorm _
        _ ≤ 1 * ‖u + t • v‖ := mul_le_mul_of_nonneg_right hψ_norm (norm_nonneg _)
        _ = ‖u + t • v‖ := one_mul _
    have h2 : 1 - t * φ v ≤ ‖u - t • v‖ := by
      calc 1 - t * φ v = φ (u - t • v) := by rw [map_sub, map_smul, smul_eq_mul, hφ_u]
        _ ≤ |φ (u - t • v)| := le_abs_self _
        _ = ‖φ (u - t • v)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ‖ * ‖u - t • v‖ := φ.le_opNorm _
        _ ≤ 1 * ‖u - t • v‖ := mul_le_mul_of_nonneg_right hφ_norm (norm_nonneg _)
        _ = ‖u - t • v‖ := one_mul _
    have hmul : t * (ψ v - φ v) ≤ t * ε := by
      rw [mul_sub]
      linarith [show (ε / 2) * t = t * ε / 2 by ring]
    have hsub : ψ v - φ v ≤ ε := le_of_mul_le_mul_left hmul ht_pos
    linarith
  have hle : ∀ v : W, ψ v ≤ φ v := by
    intro v
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let w : W := ‖v‖⁻¹ • v
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
      have h1 : ψ w ≤ φ w := hle_unit w hw
      dsimp only [w] at h1
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, one_mul] at h2
  ext v
  have h1 := hle v
  have h2 := hle (-v)
  rw [map_neg, map_neg] at h2
  linarith

/-- Pure-kernel discharge of **C7** (`HeinrichUltrapowerDuality.{u}`): for every uniformly convex
and uniformly smooth real Banach space `E` and every ultrafilter `𝒰` on `ℕ`, the canonical map
`BanachUltrapower.ultrapowerDualMap E 𝒰 : (E^*)^𝒰 → (E^𝒰)^*` is surjective. -/
theorem heinrichUltrapowerDuality_pure : HeinrichUltrapowerDuality.{u} := by
  intro E _ _ _ _ hUS 𝒰 Ψ
  by_cases hΨ0 : Ψ = 0
  · refine ⟨0, ?_⟩
    rw [map_zero, hΨ0]
  · have hΨ_pos : 0 < ‖Ψ‖ := norm_pos_iff.mpr hΨ0
    let Ψ' : StrongDual ℝ (BanachUltrapower E 𝒰) := ‖Ψ‖⁻¹ • Ψ
    have hΨ'_norm : ‖Ψ'‖ = 1 := by
      dsimp only [Ψ']
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΨ_pos, inv_mul_cancel₀ hΨ_pos.ne']
    have : UniformConvexSpace (BanachUltrapower E 𝒰) :=
      BanachUltrapower.uniformConvexSpace_ultrapower (E := E) (𝒰 := 𝒰)
    have hUS_U : IsUniformlySmooth (BanachUltrapower E 𝒰) :=
      BanachUltrapower.isUniformlySmooth_ultrapower (E := E) (𝒰 := 𝒰) hUS
    obtain ⟨u, hu_norm, hΨ'_u⟩ := exists_unit_norm_attainment Ψ' hΨ'_norm
    obtain ⟨x, hx_mk, hx_norm⟩ := BanachUltrapower.exists_unit_rep (𝒰 := 𝒰) hu_norm
    have hf_ex : ∀ n : ℕ, ∃ g : StrongDual ℝ E, ‖g‖ = 1 ∧ g (x.seq n) = 1 := by
      intro n
      have hne : ‖x.seq n‖ ≠ 0 := by rw [hx_norm n]; exact one_ne_zero
      obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector ℝ (x.seq n) hne
      rw [hx_norm n] at hg_val
      exact ⟨g, hg_norm, hg_val⟩
    choose fseq hf_norm hf_val using hf_ex
    let f : BoundedSeq (StrongDual ℝ E) := ⟨fseq, 1, zero_le_one, fun n => (hf_norm n).le⟩
    let Φ : StrongDual ℝ (BanachUltrapower E 𝒰) :=
      BanachUltrapower.ultrapowerDualMap E 𝒰 (BanachUltrapower.mk f)
    have hΦ_norm : ‖Φ‖ ≤ 1 := by
      have hf_mk_norm : ‖(BanachUltrapower.mk f : BanachUltrapower (StrongDual ℝ E) 𝒰)‖ ≤ 1 :=
        BanachUltrapower.norm_mk_le_of_forall fun n => (hf_norm n).le
      calc ‖Φ‖ ≤ ‖BanachUltrapower.ultrapowerDualMap E 𝒰‖ *
              ‖(BanachUltrapower.mk f : BanachUltrapower (StrongDual ℝ E) 𝒰)‖ :=
            (BanachUltrapower.ultrapowerDualMap E 𝒰).le_opNorm _
        _ ≤ 1 * 1 :=
            mul_le_mul (BanachUltrapower.norm_ultrapowerDualMap_le E 𝒰) hf_mk_norm
              (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hΦ_u : Φ u = 1 := by
      rw [← hx_mk]
      change BanachUltrapower.dualPairing (𝒰 := 𝒰) f x = 1
      have h1 := BanachUltrapower.tendsto_dualPairing (𝒰 := 𝒰) f x
      have heq : (fun n : ℕ => f.seq n (x.seq n)) = fun _ => (1 : ℝ) := funext hf_val
      rw [heq] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hEq : Ψ' = Φ :=
      eq_of_support_of_isUniformlySmooth hUS_U hu_norm hΨ'_norm.le hΦ_norm hΨ'_u hΦ_u
    refine ⟨‖Ψ‖ • BanachUltrapower.mk f, ?_⟩
    rw [map_smul]
    change ‖Ψ‖ • Φ = Ψ
    rw [← hEq]
    dsimp only [Ψ']
    rw [smul_smul, mul_inv_cancel₀ hΨ_pos.ne', one_smul]

end MicrotransitiveBanachSpacesAreHilbert.Problem15

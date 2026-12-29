/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Smooth
public import MicrotransitiveBanachSpacesAreHilbert.SecondOrder
public import MicrotransitiveBanachSpacesAreHilbert.MilmanPettis
public import MicrotransitiveBanachSpacesAreHilbert.WOTCompact
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Single-point Hessian of the squared norm for Lipschitz-transitive spaces

For a complete uniformly convex real `Λ`-LT space, this module constructs the Fréchet
derivative of `‖·‖² / 2` everywhere and its second derivative at a given unit vector `x₀`.
This discharges `hG` and `hH` of `corollaryC` without a second external citation or Lie theory.

* **C1 (`hasFDerivAt_norm_of_lt`, `hasFDerivAt_half_norm_sq_of_lt`):** From B2 (`lt_norm_upper`),
  `0 ≤ ‖x + k‖ - 1 - J x k ≤ 16 Λ² ‖k‖²` for unit `x` and `‖k‖ ≤ 1 / (4 Λ)`. Hence `‖·‖` is
  Fréchet differentiable at every nonzero `z` with derivative `G_norm z = J (‖z‖⁻¹ • z)`, and
  `‖·‖² / 2` is Fréchet differentiable everywhere with derivative `G_sq z = ‖z‖ • J (‖z‖⁻¹ • z)`.
* **C2 (`norm_G_norm_sub_le`):** For unit `x₀` and `‖h‖ < 1`, `‖G_norm (x₀ + h) - J x₀‖ ≤ 2 Λ ‖h‖`.
* **C3 (`isotropy_kills_f`):** If `K : E →L[ℝ] E` has zero numerical range (`∀ z, ‖z‖ = 1 →
  J z (K z) = 0`) and `K x₀ = 0`, then `J x₀ (K h) = 0` for all `h`.
* **C5 (`exists_nr0_apply_eq`):** For unit `x₀` and `v ∈ ker (J x₀)`, Milman–Pettis reflexivity
  (`MilmanPettis.inclusionInDoubleDual_surjective`) plus ultrafilter operator limits
  (`WOTCompact.exists_tendsto_ultrafilter_apply`) and L1 (`SecondOrder.state_apply_isometry_sub_mem_Icc`)
  produce `S : E →L[ℝ] E` with `S x₀ = v`, `‖S‖ ≤ Λ ‖v‖`, and zero numerical range.
* **C4 (`hasFDerivAt_G_norm_at_unit`, `hasFDerivAt_G_sq_at_unit`):** Using C5 and C3, `G_norm` is
  Fréchet differentiable at `x₀` with `H_norm h u = - J x₀ (S_{P u} h)`. Applying `HasFDerivAt.smul`
  to `G_sq w = ‖w‖ • G_norm w` yields `HasFDerivAt G_sq H_sq x₀`.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

open Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Generic quadratic remainder criterion for Fréchet differentiability -/

/-- A quadratic error bound `‖g (x + h) - g x - L h‖ ≤ K ‖h‖²` near `0` implies
`HasFDerivAt g L x`. -/
theorem hasFDerivAt_of_quad_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {L : E →L[ℝ] F} {x : E} {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hb : ∀ h : E, ‖h‖ ≤ r → ‖g (x + h) - g x - L h‖ ≤ K * ‖h‖ ^ 2) :
    HasFDerivAt g L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set δ := min r (c / (K + 1)) with hδdef
  have hδ : 0 < δ := lt_min hr (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hhr : ‖h‖ ≤ r := hh.le.trans (min_le_left _ _)
  have hhc : ‖h‖ ≤ c / (K + 1) := hh.le.trans (min_le_right _ _)
  have h1 := hb h hhr
  have hK1 : 0 < K + 1 := by linarith
  have h2 : K * ‖h‖ ≤ c := by
    have hmul : (K + 1) * ‖h‖ ≤ c := by
      have := mul_le_mul_of_nonneg_left hhc hK1.le
      rwa [mul_div_cancel₀ _ hK1.ne'] at this
    nlinarith [norm_nonneg h]
  calc ‖g (x + h) - g x - L h‖ ≤ K * ‖h‖ ^ 2 := h1
    _ = (K * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg h)

/-! ### Step C1: Fréchet differentiability of `‖·‖` and `‖·‖² / 2` -/

/-- **C1 quadratic bound.** At a unit vector `x` in a `Λ`-LT space, for any norming functional
`f` of `x` and `‖k‖ ≤ 1 / (4 Λ)`: `0 ≤ ‖x + k‖ - 1 - f k ≤ 16 Λ² ‖k‖²`. -/
theorem norm_add_sub_one_sub_le {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) {x k : E}
    (hx : ‖x‖ = 1) {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (hfx : f x = 1)
    (hk : ‖k‖ ≤ 1 / (4 * Λ)) :
    0 ≤ ‖x + k‖ - 1 - f k ∧ ‖x + k‖ - 1 - f k ≤ 16 * Λ ^ 2 * ‖k‖ ^ 2 := by
  have hΛ1 : 1 ≤ Λ := one_le_of_isLipschitzTransitive hLT hx
  have hlo : 0 ≤ ‖x + k‖ - 1 - f k := by
    have h1 : f (x + k) ≤ ‖x + k‖ := apply_le_norm_of_norm_le_one hf (x + k)
    rw [map_add, hfx] at h1
    linarith
  refine ⟨hlo, ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hx]
  set t := ‖k‖ with htdef
  have ht : 0 < t := norm_pos_iff.2 hk0
  set h := t⁻¹ • k with hhdef
  have hh1 : ‖h‖ ≤ 1 := by
    rw [hhdef, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, ← htdef, inv_mul_cancel₀ ht.ne']
  have hth : t • h = k := by
    rw [hhdef, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hΛt : Λ * t ≤ 1 / 4 := by
    calc Λ * t ≤ Λ * (1 / (4 * Λ)) := mul_le_mul_of_nonneg_left hk (by linarith)
      _ = 1 / 4 := by field_simp
  have h4Λt : 4 * Λ ^ 2 * t ^ 2 ≤ 1 / 4 := by
    have hsq : (Λ * t) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (by positivity) hΛt 2
    have e : 4 * Λ ^ 2 * t ^ 2 = 4 * (Λ * t) ^ 2 := by ring
    rw [e]; linarith
  have htΛ : 4 * Λ ^ 2 * t ^ 2 < 1 := by linarith
  have hup := lt_norm_upper hLT hx hh1 hf hfx ht htΛ
  rw [hth] at hup
  have htfh : t * f h = f k := by
    rw [← smul_eq_mul, ← map_smul, hth]
  rw [htfh] at hup
  have hfk : f k ≤ 1 := by
    have h1 : f k ≤ ‖k‖ := apply_le_norm_of_norm_le_one hf k
    have h2 : 1 / (4 * Λ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hden : 0 < 1 - 4 * Λ ^ 2 * t ^ 2 := by linarith
  have hmul : ‖x + k‖ * (1 - 4 * Λ ^ 2 * t ^ 2) ≤ 1 + f k := (le_div_iff₀ hden).1 hup
  have h1fk : 1 + f k ≤ 2 := by linarith
  have hnum : (‖x + k‖ - (1 + f k)) * (1 - 4 * Λ ^ 2 * t ^ 2) ≤ (1 + f k) * (4 * Λ ^ 2 * t ^ 2) := by
    nlinarith
  have hrhs : (1 + f k) * (4 * Λ ^ 2 * t ^ 2) ≤ 8 * Λ ^ 2 * t ^ 2 := by
    have hpos : 0 ≤ 4 * Λ ^ 2 * t ^ 2 := by positivity
    nlinarith
  have h34 : (3 / 4 : ℝ) ≤ 1 - 4 * Λ ^ 2 * t ^ 2 := by linarith
  have hnonneg : 0 ≤ ‖x + k‖ - (1 + f k) := by linarith
  nlinarith

/-- **C1 at a unit vector.** `‖·‖` is Fréchet differentiable at unit `x` with derivative `f`. -/
theorem hasFDerivAt_norm_unit_of_lt {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) {x : E}
    (hx : ‖x‖ = 1) {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (hfx : f x = 1) :
    HasFDerivAt (fun w : E => ‖w‖) f x := by
  have hΛ1 : 1 ≤ Λ := one_le_of_isLipschitzTransitive hLT hx
  refine hasFDerivAt_of_quad_bound (r := 1 / (4 * Λ)) (K := 16 * Λ ^ 2)
    (by positivity) (by positivity) fun k hk => ?_
  have ⟨hlo, hhi⟩ := norm_add_sub_one_sub_le hLT hx hf hfx hk
  rw [hx, Real.norm_eq_abs, abs_of_nonneg hlo]
  exact hhi

/-- **C1 at any nonzero vector.** For `z ≠ 0` and any duality map `J`, `‖·‖` has Fréchet
derivative `J (‖z‖⁻¹ • z)` at `z`. -/
theorem hasFDerivAt_norm_of_lt {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    {J : E → StrongDual ℝ E} (hJ : ∀ x : E, ‖x‖ = 1 → ‖J x‖ ≤ 1 ∧ J x x = 1)
    {z : E} (hz : z ≠ 0) :
    HasFDerivAt (fun w : E => ‖w‖) (J (‖z‖⁻¹ • z)) z := by
  set r := ‖z‖ with hrdef
  have hr : 0 < r := norm_pos_iff.2 hz
  set u := r⁻¹ • z with hudef
  have hu : ‖u‖ = 1 := by
    rw [hudef, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, ← hrdef, inv_mul_cancel₀ hr.ne']
  have hunit := hasFDerivAt_norm_unit_of_lt hLT hu (hJ u hu).1 (hJ u hu).2
  have hlin : HasFDerivAt (fun w : E => r⁻¹ • w) (r⁻¹ • ContinuousLinearMap.id ℝ E) z :=
    (r⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt
  have hcomp : HasFDerivAt (fun w : E => ‖r⁻¹ • w‖)
      ((J u).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) z :=
    hunit.comp z hlin
  have hscaled := hcomp.const_smul r
  have hfun : (r • fun w : E => ‖r⁻¹ • w‖) = fun w : E => ‖w‖ := by
    funext w
    change r * ‖r⁻¹ • w‖ = ‖w‖
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
      ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hderiv : r • ((J u).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) = J u := by
    ext w
    simp [mul_inv_cancel_left₀ hr.ne']
  rw [hfun, hderiv] at hscaled
  exact hscaled

/-- **C1 for `‖·‖² / 2`.** Everywhere on `E`, `w ↦ ‖w‖² / 2` has Fréchet derivative
`z ↦ ‖z‖ • J (‖z‖⁻¹ • z)` (which vanishes at `z = 0`). -/
theorem hasFDerivAt_half_norm_sq_of_lt {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    {J : E → StrongDual ℝ E} (hJ : ∀ x : E, ‖x‖ = 1 → ‖J x‖ ≤ 1 ∧ J x x = 1) (z : E) :
    HasFDerivAt (fun w : E => ‖w‖ ^ 2 / 2) (‖z‖ • J (‖z‖⁻¹ • z)) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [norm_zero, zero_smul]
    refine hasFDerivAt_of_quad_bound (r := 1) (K := 1 / 2) one_pos (by norm_num) fun h _ => ?_
    simp only [zero_add, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero,
      zero_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    ring_nf; rfl
  · have hN := hasFDerivAt_norm_of_lt hLT hJ hz
    have hpow := (hN.pow 2).const_smul (1 / 2 : ℝ)
    have hfun : ((1 / 2 : ℝ) • fun x : E => ‖x‖ ^ 2) = fun w : E => ‖w‖ ^ 2 / 2 := by
      funext w; change (1 / 2 : ℝ) * ‖w‖ ^ 2 = ‖w‖ ^ 2 / 2; ring
    have hderiv : (1 / 2 : ℝ) • (((2 : ℕ) • ‖z‖ ^ (2 - 1)) • J (‖z‖⁻¹ • z)) =
        ‖z‖ • J (‖z‖⁻¹ • z) := by
      have h2 : ((2 : ℕ) • ‖z‖ ^ (2 - 1)) = 2 * ‖z‖ := by simp [two_smul, two_mul]
      rw [h2, smul_smul]
      congr 1
      ring
    rw [hfun, hderiv] at hpow
    exact hpow

/-! ### Step C2: `G_norm` is `2 Λ`-Lipschitz near a unit vector `x₀` -/

/-- **C2.** For unit `x₀` and `‖h‖ < 1`: `‖J (‖x₀ + h‖⁻¹ • (x₀ + h)) - J x₀‖ ≤ 2 Λ ‖h‖`. -/
theorem norm_G_norm_sub_le {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    {J : E → StrongDual ℝ E} (hJ : ∀ x : E, ‖x‖ = 1 → ‖J x‖ ≤ 1 ∧ J x x = 1)
    {x₀ h : E} (hx₀ : ‖x₀‖ = 1) (hh : ‖h‖ < 1) :
    ‖J (‖x₀ + h‖⁻¹ • (x₀ + h)) - J x₀‖ ≤ 2 * Λ * ‖h‖ := by
  have hΛ1 : 1 ≤ Λ := one_le_of_isLipschitzTransitive hLT hx₀
  set z := x₀ + h with hzdef
  have hzpos : 0 < ‖z‖ := by
    have hsub := norm_sub_norm_le x₀ (-h)
    rw [sub_neg_eq_add, norm_neg, hx₀] at hsub
    linarith
  set y := ‖z‖⁻¹ • z with hydef
  have hy1 : ‖y‖ = 1 := by
    rw [hydef, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hzpos, inv_mul_cancel₀ hzpos.ne']
  have hyz : ‖y - z‖ ≤ ‖h‖ := by
    have h1 : y - z = (‖z‖⁻¹ - 1) • z := by rw [hydef, sub_smul, one_smul]
    rw [h1, norm_smul, Real.norm_eq_abs]
    have h2 : |‖z‖⁻¹ - 1| * ‖z‖ = |1 - ‖z‖| := by
      rw [← abs_of_pos hzpos, ← abs_mul, abs_of_pos hzpos, sub_mul,
        inv_mul_cancel₀ hzpos.ne', one_mul]
    rw [h2, ← hx₀]
    have h3 := abs_norm_sub_norm_le x₀ z
    have hxz : x₀ - z = -h := by rw [hzdef]; abel
    rw [hxz, norm_neg] at h3
    exact h3
  have hyx : ‖y - x₀‖ ≤ 2 * ‖h‖ := by
    have hzx : ‖z - x₀‖ = ‖h‖ := by rw [hzdef, add_sub_cancel_left]
    calc ‖y - x₀‖ = ‖(y - z) + (z - x₀)‖ := by congr 1; abel
      _ ≤ ‖y - z‖ + ‖z - x₀‖ := norm_add_le _ _
      _ ≤ ‖h‖ + ‖h‖ := add_le_add hyz hzx.le
      _ = 2 * ‖h‖ := by ring
  have hlip := lt_norming_sub_le hLT hy1 hx₀ (hJ y hy1).1 (hJ y hy1).2 (hJ x₀ hx₀).1 (hJ x₀ hx₀).2
  calc ‖J y - J x₀‖ ≤ Λ * ‖y - x₀‖ := hlip
    _ ≤ Λ * (2 * ‖h‖) := mul_le_mul_of_nonneg_left hyx (by linarith)
    _ = 2 * Λ * ‖h‖ := by ring

/-! ### Step C3: Zero numerical range and isotropy kills `f` -/

/-- An operator `K` has zero numerical range (with respect to duality map `J`) if
`J z (K z) = 0` for every unit vector `z`. -/
def HasZeroNumericalRange (J : E → StrongDual ℝ E) (K : E →L[ℝ] E) : Prop :=
  ∀ z : E, ‖z‖ = 1 → J z (K z) = 0

/-- Scaling homogeneity of zero numerical range: `J (‖z‖⁻¹ • z) (K z) = 0` for every `z ≠ 0`. -/
theorem HasZeroNumericalRange.apply_nonzero {J : E → StrongDual ℝ E} {K : E →L[ℝ] E}
    (hK : HasZeroNumericalRange J K) {z : E} (hz : z ≠ 0) :
    J (‖z‖⁻¹ • z) (K z) = 0 := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  set y := ‖z‖⁻¹ • z with hydef
  have hy1 : ‖y‖ = 1 := by
    rw [hydef, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hzpos, inv_mul_cancel₀ hzpos.ne']
  have hzy : z = ‖z‖ • y := by rw [hydef, smul_smul, mul_inv_cancel₀ hzpos.ne', one_smul]
  rw [hzy, map_smul, map_smul, smul_eq_mul, hK y hy1, mul_zero]

/-- **C3 (isotropy kills `f`, no exponential).** If `K` has zero numerical range and `K x₀ = 0`
at a unit vector `x₀`, then `J x₀ (K h) = 0` for every `h : E`. -/
theorem isotropy_kills_f {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    {J : E → StrongDual ℝ E} (hJ : ∀ x : E, ‖x‖ = 1 → ‖J x‖ ≤ 1 ∧ J x x = 1)
    {x₀ : E} (hx₀ : ‖x₀‖ = 1) {K : E →L[ℝ] E} (hK : HasZeroNumericalRange J K)
    (hKx₀ : K x₀ = 0) (h : E) : J x₀ (K h) = 0 := by
  have hΛ1 : 1 ≤ Λ := one_le_of_isLipschitzTransitive hLT hx₀
  suffices h0 : |J x₀ (K h)| ≤ 0 by exact abs_nonpos_iff.1 h0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  set M := 2 * Λ * ‖h‖ * ‖K h‖ + 1 with hMdef
  have hM : 0 < M := by positivity
  set s := min (1 / (2 * (‖h‖ + 1))) (ε / M) with hsdef
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hs1 : s * ‖h‖ < 1 := by
    have hle : s ≤ 1 / (2 * (‖h‖ + 1)) := min_le_left _ _
    have hmul : s * ‖h‖ ≤ ‖h‖ / (2 * (‖h‖ + 1)) := by
      calc s * ‖h‖ ≤ (1 / (2 * (‖h‖ + 1))) * ‖h‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg h)
        _ = ‖h‖ / (2 * (‖h‖ + 1)) := by ring
    have hlt : ‖h‖ / (2 * (‖h‖ + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [norm_nonneg h]
    linarith
  have hsh_norm : ‖s • h‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]; exact hs1
  set z := x₀ + s • h with hzdef
  have hz : z ≠ 0 := by
    intro hz0
    have hsub := norm_sub_norm_le x₀ (-(s • h))
    rw [sub_neg_eq_add, norm_neg, hx₀, ← hzdef, hz0, norm_zero] at hsub
    linarith
  have hKz : K z = s • K h := by rw [hzdef, map_add, map_smul, hKx₀, zero_add]
  have hGz0 : J (‖z‖⁻¹ • z) (K h) = 0 := by
    have h0 := hK.apply_nonzero hz
    rw [hKz, map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left hs.ne'
  have hlip := norm_G_norm_sub_le hLT hJ hx₀ hsh_norm
  have hdiff : |J x₀ (K h)| = |(J (‖z‖⁻¹ • z) - J x₀) (K h)| := by
    rw [sub_apply, hGz0, zero_sub, abs_neg]
  rw [hdiff, ← Real.norm_eq_abs]
  calc ‖(J (‖z‖⁻¹ • z) - J x₀) (K h)‖
      ≤ ‖J (‖z‖⁻¹ • z) - J x₀‖ * ‖K h‖ := (J (‖z‖⁻¹ • z) - J x₀).le_opNorm (K h)
    _ ≤ (2 * Λ * ‖s • h‖) * ‖K h‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
    _ = s * (2 * Λ * ‖h‖ * ‖K h‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]; ring
    _ ≤ s * M := mul_le_mul_of_nonneg_left (by rw [hMdef]; linarith) hs.le
    _ ≤ (ε / M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
    _ = ε := div_mul_cancel₀ ε hM.ne'

/-! ### Step C5: X9 at one point `x₀` via Milman–Pettis and ultrafilter limits -/

/-- **C5 (X9 at one point).** In a complete uniformly convex `Λ`-LT space, for any unit `x₀`
and tangent vector `v` with `J x₀ v = 0`, there is `S : E →L[ℝ] E` satisfying `S x₀ = v`,
`‖S‖ ≤ Λ ‖v‖`, and `HasZeroNumericalRange J S`. -/
theorem exists_nr0_apply_eq [CompleteSpace E] [UniformConvexSpace E] {Λ : ℝ}
    (hLT : IsLipschitzTransitive E Λ) {J : E → StrongDual ℝ E}
    (hJ : ∀ x : E, ‖x‖ = 1 → ‖J x‖ ≤ 1 ∧ J x x = 1)
    {x₀ v : E} (hx₀ : ‖x₀‖ = 1) (hv : J x₀ v = 0) :
    ∃ S : E →L[ℝ] E, S x₀ = v ∧ ‖S‖ ≤ Λ * ‖v‖ ∧ HasZeroNumericalRange J S := by
  have hΛ1 : 1 ≤ Λ := one_le_of_isLipschitzTransitive hLT hx₀
  set t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with htdef
  have htpos : ∀ k, 0 < t k := fun k => by rw [htdef]; positivity
  have htlim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set C : ℝ := 16 * Λ ^ 2 * ‖v‖ ^ 2 with hCdef
  have hC0 : 0 ≤ C := by positivity
  -- Approximating unit vectors `y k = (x₀ + t k • v) / ‖x₀ + t k • v‖`.
  set w : ℕ → E := fun k => x₀ + t k • v with hwdef
  have hw1 : ∀ k, 1 ≤ ‖w k‖ := fun k => by
    have h1 : J x₀ (w k) ≤ ‖w k‖ := apply_le_norm_of_norm_le_one (hJ x₀ hx₀).1 (w k)
    rw [hwdef, map_add, map_smul, (hJ x₀ hx₀).2, hv, smul_zero, add_zero] at h1
    exact h1
  have hwpos : ∀ k, 0 < ‖w k‖ := fun k => by linarith [hw1 k]
  set y : ℕ → E := fun k => ‖w k‖⁻¹ • w k with hydef
  have hy1 : ∀ k, ‖y k‖ = 1 := fun k => by
    rw [hydef, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hwpos k),
      inv_mul_cancel₀ (hwpos k).ne']
  have hexT : ∀ k, ∃ T : E ≃ₗᵢ[ℝ] E, T x₀ = y k ∧
      ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ Λ * ‖x₀ - y k‖ :=
    fun k => hLT x₀ (y k) hx₀ (hy1 k)
  choose T hTx₀ hTnorm using hexT
  set S : ℕ → E →L[ℝ] E :=
    fun k => (t k)⁻¹ • ((T k : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) with hSdef
  -- For large `k`, `t k * ‖v‖ ≤ 1 / (4 Λ)`, so C1 bounds `‖y k - w k‖ ≤ C (t k)²`.
  have hev_small : ∀ᶠ k in atTop, ‖t k • v‖ ≤ 1 / (4 * Λ) := by
    have h1 : Tendsto (fun k => t k * ‖v‖) atTop (𝓝 0) := by
      simpa using htlim.mul_const ‖v‖
    filter_upwards [Filter.eventually_atTop.2 ((Metric.tendsto_atTop.1 h1) (1 / (4 * Λ)) (by positivity))] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (htpos k).le (norm_nonneg v))] at hk
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (htpos k)]
    exact hk.le
  have hyw_ev : ∀ᶠ k in atTop, ‖y k - w k‖ ≤ C * (t k) ^ 2 := by
    filter_upwards [hev_small] with k hk
    have hbd := (norm_add_sub_one_sub_le hLT hx₀ (hJ x₀ hx₀).1 (hJ x₀ hx₀).2 hk).2
    rw [map_smul, hv, smul_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (htpos k)] at hbd
    have heq : ‖y k - w k‖ = ‖w k‖ - 1 := by
      have h1 : y k - w k = (‖w k‖⁻¹ - 1) • w k := by rw [hydef, sub_smul, one_smul]
      rw [h1, norm_smul, Real.norm_eq_abs]
      have h2 : |‖w k‖⁻¹ - 1| * ‖w k‖ = |1 - ‖w k‖| := by
        rw [← abs_of_pos (hwpos k), ← abs_mul, abs_of_pos (hwpos k), sub_mul,
          inv_mul_cancel₀ (hwpos k).ne', one_mul]
      rw [h2, abs_of_nonpos (by linarith [hw1 k])]
      ring
    rw [heq]
    calc ‖w k‖ - 1 = ‖x₀ + t k • v‖ - 1 := rfl
      _ ≤ 16 * Λ ^ 2 * (t k * ‖v‖) ^ 2 := hbd
      _ = C * (t k) ^ 2 := by rw [hCdef]; ring
  have hS_norm_ev : ∀ᶠ k in atTop, ‖S k‖ ≤ Λ * (‖v‖ + C * t k) := by
    filter_upwards [hyw_ev] with k hyw
    have hxy : ‖x₀ - y k‖ ≤ t k * (‖v‖ + C * t k) := by
      have hwx : ‖w k - x₀‖ = t k * ‖v‖ := by
        rw [hwdef, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (htpos k)]
      calc ‖x₀ - y k‖ = ‖y k - x₀‖ := norm_sub_rev _ _
        _ = ‖(y k - w k) + (w k - x₀)‖ := by congr 1; abel
        _ ≤ ‖y k - w k‖ + ‖w k - x₀‖ := norm_add_le _ _
        _ ≤ C * (t k) ^ 2 + t k * ‖v‖ := add_le_add hyw hwx.le
        _ = t k * (‖v‖ + C * t k) := by ring
    rw [hSdef, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (htpos k)]
    calc (t k)⁻¹ * ‖(T k : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖
        ≤ (t k)⁻¹ * (Λ * ‖x₀ - y k‖) := mul_le_mul_of_nonneg_left (hTnorm k) (by positivity)
      _ ≤ (t k)⁻¹ * (Λ * (t k * (‖v‖ + C * t k))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy (by linarith)) (by positivity)
      _ = Λ * (‖v‖ + C * t k) := by field_simp [(htpos k).ne']
  -- Eventual uniform bound `‖S k‖ ≤ Λ ‖v‖ + 1` and `≤ Λ ‖v‖ + ε` for every `ε > 0`.
  have hS_eps : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ‖S k‖ ≤ Λ * ‖v‖ + ε := by
    intro ε hε
    have hlim : Tendsto (fun k => Λ * C * t k) atTop (𝓝 0) := by
      simpa using htlim.const_mul (Λ * C)
    filter_upwards [hS_norm_ev, Filter.eventually_atTop.2 ((Metric.tendsto_atTop.1 hlim) ε hε)] with k hk hεk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hεk
    nlinarith
  -- Pass to ultrafilter limit along `𝒰 = Filter.hyperfilter ℕ`.
  set 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := hyperfilter_le_atTop
  obtain ⟨S₀, -, hlim⟩ := exists_tendsto_ultrafilter_apply
    (inclusionInDoubleDual_surjective (Y := E)) 𝒰 (h𝒰 (hS_eps 1 one_pos))
  refine ⟨S₀, ?_, ?_, ?_⟩
  · -- `S₀ x₀ = v`: `S k x₀ → v` in norm along `atTop`, hence along `𝒰`.
    have hSx₀ : Tendsto (fun k => S k x₀) atTop (𝓝 v) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlimC : Tendsto (fun k => C * t k) atTop (𝓝 0) := by
        simpa using htlim.const_mul C
      have hev : ∀ᶠ k in atTop, dist (S k x₀) v < ε := by
        filter_upwards [hyw_ev, Filter.eventually_atTop.2 ((Metric.tendsto_atTop.1 hlimC) ε hε)] with k hyw hεk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC0 (htpos k).le)] at hεk
        have hsub : S k x₀ - v = (t k)⁻¹ • (y k - w k) := by
          have htv : (t k)⁻¹ • (t k • v) = v := by
            rw [smul_smul, inv_mul_cancel₀ (htpos k).ne', one_smul]
          calc S k x₀ - v = (t k)⁻¹ • (y k - x₀) - (t k)⁻¹ • (t k • v) := by
                rw [hSdef, smul_apply, sub_apply, LinearIsometryEquiv.coe_coe'',
                  ContinuousLinearMap.id_apply, hTx₀ k, htv]
            _ = (t k)⁻¹ • (y k - x₀ - t k • v) := (smul_sub _ _ _).symm
            _ = (t k)⁻¹ • (y k - w k) := by rw [hwdef, sub_add_eq_sub_sub]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (htpos k)]
        calc (t k)⁻¹ * ‖y k - w k‖ ≤ (t k)⁻¹ * (C * (t k) ^ 2) :=
              mul_le_mul_of_nonneg_left hyw (by positivity)
          _ = C * t k := by field_simp [(htpos k).ne']
          _ < ε := hεk
      exact Filter.eventually_atTop.1 hev
    exact apply_eq_of_tendsto_apply hlim (hSx₀.mono_left h𝒰)
  · -- `‖S₀‖ ≤ Λ ‖v‖`.
    exact norm_le_of_tendsto_apply_of_forall_pos hlim (fun ε hε => h𝒰 (hS_eps ε hε))
  · -- `HasZeroNumericalRange J S₀`: L1 gives `|J z (S k z)| ≤ ‖S k‖² * t k → 0`.
    intro z hz
    have hzero : Tendsto (fun k => J z (S k z)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlimR : Tendsto (fun k => (Λ * ‖v‖ + 1) ^ 2 * t k) atTop (𝓝 0) := by
        simpa using htlim.const_mul ((Λ * ‖v‖ + 1) ^ 2)
      have hev : ∀ᶠ k in atTop, dist (J z (S k z)) 0 < ε := by
        filter_upwards [hS_eps 1 one_pos, Filter.eventually_atTop.2 ((Metric.tendsto_atTop.1 hlimR) ε hε)] with k hSk hεk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hεk
        have hTbd : ‖(T k : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ t k * (Λ * ‖v‖ + 1) := by
          have h1 : (t k)⁻¹ * ‖(T k : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ Λ * ‖v‖ + 1 := by
            simpa only [hSdef, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (htpos k)] using hSk
          have h2 := mul_le_mul_of_nonneg_left h1 (htpos k).le
          rwa [← mul_assoc, mul_inv_cancel₀ (htpos k).ne', one_mul] at h2
        have hL1 := state_apply_isometry_sub_mem_Icc (T k) hTbd hz (hJ z hz).1 (hJ z hz).2
        have hval : J z (S k z) = (t k)⁻¹ * J z (T k z - z) := by
          rw [hSdef, smul_apply, map_smul, smul_eq_mul,
            sub_apply, LinearIsometryEquiv.coe_coe'',
            ContinuousLinearMap.id_apply]
        have habs : |J z (S k z)| ≤ (Λ * ‖v‖ + 1) ^ 2 * t k := by
          rw [hval, abs_mul, abs_of_pos (inv_pos.2 (htpos k)), abs_of_nonpos hL1.2]
          calc (t k)⁻¹ * -J z (T k z - z)
              ≤ (t k)⁻¹ * (t k * (Λ * ‖v‖ + 1)) ^ 2 :=
                mul_le_mul_of_nonneg_left (by linarith [hL1.1]) (by positivity)
            _ = (Λ * ‖v‖ + 1) ^ 2 * t k := by field_simp [(htpos k).ne']
        rw [Real.dist_eq, sub_zero]
        exact habs.trans_lt hεk
      exact Filter.eventually_atTop.1 hev
    exact tendsto_nhds_unique (hlim z (J z)) (hzero.mono_left h𝒰)

/-! ### Step C4: Fréchet differentiability of `G_norm` and `G_sq` at `x₀` -/

/-- **C4 for `G_norm`.** In a complete uniformly convex `Λ`-LT space, at any unit `x₀`, the map
`G_norm z = J (‖z‖⁻¹ • z)` is Fréchet differentiable at `x₀`. -/
theorem hasFDerivAt_G_norm_at_unit [CompleteSpace E] [UniformConvexSpace E] {Λ : ℝ}
    (hLT : IsLipschitzTransitive E Λ) {J : E → StrongDual ℝ E}
    (hJ : ∀ x : E, ‖x‖ = 1 → ‖J x‖ ≤ 1 ∧ J x x = 1) {x₀ : E} (hx₀ : ‖x₀‖ = 1) :
    ∃ H : E →L[ℝ] StrongDual ℝ E, HasFDerivAt (fun w : E => J (‖w‖⁻¹ • w)) H x₀ := by
  have hΛ1 : 1 ≤ Λ := one_le_of_isLipschitzTransitive hLT hx₀
  set f : StrongDual ℝ E := J x₀ with hfdef
  have hf1 : ‖f‖ ≤ 1 := (hJ x₀ hx₀).1
  have hfx₀ : f x₀ = 1 := (hJ x₀ hx₀).2
  set P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - f.smulRight x₀ with hPdef
  have hPa : ∀ u, P u = u - f u • x₀ := fun _ => rfl
  have hfP : ∀ u, f (P u) = 0 := fun u => by
    rw [hPa, map_sub, map_smul, hfx₀, smul_eq_mul, mul_one, sub_self]
  have hPP : ∀ u, P (P u) = P u := fun u => by
    rw [hPa (P u), hfP u, zero_smul, sub_zero]
  have hPx₀ : P x₀ = 0 := by rw [hPa, hfx₀, one_smul, sub_self]
  have hPnorm : ∀ u, ‖P u‖ ≤ 2 * ‖u‖ := fun u => by
    have hfu : |f u| ≤ ‖u‖ := by
      have := f.le_opNorm u
      rw [Real.norm_eq_abs] at this
      nlinarith [norm_nonneg u]
    calc ‖P u‖ = ‖u - f u • x₀‖ := rfl
      _ ≤ ‖u‖ + ‖f u • x₀‖ := norm_sub_le _ _
      _ = ‖u‖ + |f u| := by rw [norm_smul, Real.norm_eq_abs, hx₀, mul_one]
      _ ≤ 2 * ‖u‖ := by linarith
  -- Choose a zero-numerical-range lift `S u` for each `u` via C5 applied to `P u`.
  have hexS : ∀ u : E, ∃ S : E →L[ℝ] E,
      S x₀ = P u ∧ ‖S‖ ≤ Λ * ‖P u‖ ∧ HasZeroNumericalRange J S :=
    fun u => exists_nr0_apply_eq hLT hJ hx₀ (hfP u)
  choose S hSx₀ hSnorm hSnr0 using hexS
  -- Linearity of `u ↦ - f (S u h)` via C3.
  have hadd_u : ∀ h u₁ u₂ : E, -f (S (u₁ + u₂) h) = -f (S u₁ h) + -f (S u₂ h) := by
    intro h u₁ u₂
    let K : E →L[ℝ] E := S (u₁ + u₂) - S u₁ - S u₂
    have hKnr0 : HasZeroNumericalRange J K := fun z hz => by
      simp only [K, sub_apply, map_sub, hSnr0 _ z hz, sub_self]
    have hKx₀ : K x₀ = 0 := by
      simp only [K, sub_apply, hSx₀, map_add]
      abel
    have h0 := isotropy_kills_f hLT hJ hx₀ hKnr0 hKx₀ h
    simp only [K, sub_apply, map_sub] at h0
    linarith
  have hsmul_u : ∀ (h : E) (a : ℝ) (u : E), -f (S (a • u) h) = a * -f (S u h) := by
    intro h a u
    let K : E →L[ℝ] E := S (a • u) - a • S u
    have hKnr0 : HasZeroNumericalRange J K := fun z hz => by
      simp only [K, sub_apply, smul_apply, map_sub,
        map_smul, smul_eq_mul, hSnr0 _ z hz, mul_zero, sub_self]
    have hKx₀ : K x₀ = 0 := by
      simp only [K, sub_apply, smul_apply, hSx₀, map_smul,
        sub_self]
    have h0 := isotropy_kills_f hLT hJ hx₀ hKnr0 hKx₀ h
    simp only [K, sub_apply, smul_apply, map_sub,
      map_smul, smul_eq_mul] at h0
    linarith
  -- Package `H : E →L[ℝ] StrongDual ℝ E` via `LinearMap.mkContinuous₂`.
  let Hlin : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    { toFun := fun h =>
        { toFun := fun u => -f (S u h)
          map_add' := hadd_u h
          map_smul' := fun a u => by simpa [smul_eq_mul] using hsmul_u h a u }
      map_add' := fun h₁ h₂ => by
        ext u; change -f (S u (h₁ + h₂)) = -f (S u h₁) + -f (S u h₂)
        rw [map_add, map_add]; ring
      map_smul' := fun a h => by
        ext u; change -f (S u (a • h)) = a * -f (S u h)
        rw [map_smul, map_smul, smul_eq_mul]; ring }
  let H : E →L[ℝ] StrongDual ℝ E :=
    LinearMap.mkContinuous₂ Hlin (2 * Λ) fun h u => by
      change ‖-f (S u h)‖ ≤ 2 * Λ * ‖h‖ * ‖u‖
      rw [norm_neg]
      calc ‖f (S u h)‖ ≤ ‖f‖ * ‖S u h‖ := f.le_opNorm _
        _ ≤ 1 * (‖S u‖ * ‖h‖) := by
            refine mul_le_mul hf1 ((S u).le_opNorm h) (norm_nonneg _) zero_le_one
        _ ≤ (Λ * ‖P u‖) * ‖h‖ := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right (hSnorm u) (norm_nonneg h)
        _ ≤ (Λ * (2 * ‖u‖)) * ‖h‖ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hPnorm u) (by linarith)) (norm_nonneg h)
        _ = 2 * Λ * ‖h‖ * ‖u‖ := by ring
  have hH_apply : ∀ h u : E, H h u = -f (S u h) := fun h u => rfl
  -- Note `S x₀` kills `x₀` so `H h x₀ = 0`, and `S (P u) - S u` kills `x₀` so `H h (P u) = H h u`.
  have hHx₀ : ∀ h : E, H h x₀ = 0 := fun h => by
    rw [hH_apply]
    have h0 := isotropy_kills_f hLT hJ hx₀ (hSnr0 x₀) (by rw [hSx₀, hPx₀]) h
    linarith
  have hHP : ∀ h u : E, H h (P u) = -f (S u h) := fun h u => by
    rw [hH_apply]
    let K : E →L[ℝ] E := S (P u) - S u
    have hKnr0 : HasZeroNumericalRange J K := fun z hz => by
      simp only [K, sub_apply, map_sub, hSnr0 _ z hz, sub_self]
    have hKx₀ : K x₀ = 0 := by
      simp only [K, sub_apply, hSx₀, hPP, sub_self]
    have h0 := isotropy_kills_f hLT hJ hx₀ hKnr0 hKx₀ h
    simp only [K, sub_apply, map_sub] at h0
    linarith
  -- Quadratic error bound for `G_norm (x₀ + h) - f - H h` when `‖h‖ ≤ 1 / (4 Λ)`.
  refine ⟨H, ?_⟩
  have hGx₀ : J (‖x₀‖⁻¹ • x₀) = f := by rw [hx₀, inv_one, one_smul]
  refine hasFDerivAt_of_quad_bound (r := 1 / (4 * Λ)) (K := 20 * Λ ^ 2 + 2 * Λ)
    (by positivity) (by positivity) fun h hh => ?_
  rw [hGx₀]
  have hh1 : ‖h‖ < 1 := by
    have : 1 / (4 * Λ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  set z := x₀ + h with hzdef
  have hzpos : 0 < ‖z‖ := by
    have hsub := norm_sub_norm_le x₀ (-h)
    rw [sub_neg_eq_add, norm_neg, hx₀] at hsub
    linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 hzpos
  set y := ‖z‖⁻¹ • z with hydef
  have hy1 : ‖y‖ = 1 := by
    rw [hydef, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hzpos, inv_mul_cancel₀ hzpos.ne']
  have hGzz : J y z = ‖z‖ := by
    have hzy : z = ‖z‖ • y := by rw [hydef, smul_smul, mul_inv_cancel₀ hzpos.ne', one_smul]
    conv_lhs => rw [hzy]
    rw [map_smul, (hJ y hy1).2, smul_eq_mul, mul_one]
  have hC1 := norm_add_sub_one_sub_le hLT hx₀ hf1 hfx₀ hh
  have hC2 := norm_G_norm_sub_le hLT hJ hx₀ hh1
  -- Estimate on `x₀`: `|(J y - f - H h) x₀| ≤ (16 Λ² + 2 Λ) ‖h‖²`.
  have hpart_x₀ : ‖(J y - f - H h) x₀‖ ≤ (16 * Λ ^ 2 + 2 * Λ) * ‖h‖ ^ 2 := by
    have heq : (J y - f - H h) x₀ = (‖z‖ - 1 - f h) - (J y - f) h := by
      simp only [sub_apply, hfx₀, hHx₀ h, sub_zero]
      have hz_split : J y z = J y x₀ + J y h := by rw [hzdef, map_add]
      linarith [hGzz]
    rw [heq, Real.norm_eq_abs]
    have ha1 : |‖z‖ - 1 - f h| ≤ 16 * Λ ^ 2 * ‖h‖ ^ 2 := by
      rw [abs_of_nonneg hC1.1]; exact hC1.2
    have ha2 : |(J y - f) h| ≤ 2 * Λ * ‖h‖ ^ 2 := by
      rw [← Real.norm_eq_abs]
      calc ‖(J y - f) h‖ ≤ ‖J y - f‖ * ‖h‖ := (J y - f).le_opNorm h
        _ ≤ (2 * Λ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hC2 (norm_nonneg h)
        _ = 2 * Λ * ‖h‖ ^ 2 := by ring
    calc |(‖z‖ - 1 - f h) - (J y - f) h|
        ≤ |‖z‖ - 1 - f h| + |(J y - f) h| := abs_sub _ _
      _ ≤ 16 * Λ ^ 2 * ‖h‖ ^ 2 + 2 * Λ * ‖h‖ ^ 2 := add_le_add ha1 ha2
      _ = (16 * Λ ^ 2 + 2 * Λ) * ‖h‖ ^ 2 := by ring
  -- Estimate on `P u`: `|(J y - f - H h) (P u)| ≤ 4 Λ² ‖h‖² ‖u‖`.
  have hpart_P : ∀ u : E, ‖(J y - f - H h) (P u)‖ ≤ 4 * Λ ^ 2 * ‖h‖ ^ 2 * ‖u‖ := by
    intro u
    have hSz0 : J y (S u z) = 0 := (hSnr0 u).apply_nonzero hz0
    have hSz : S u z = P u + S u h := by rw [hzdef, map_add, hSx₀ u]
    rw [hSz, map_add] at hSz0
    have heq : (J y - f - H h) (P u) = -(J y - f) (S u h) := by
      simp only [sub_apply, hfP u, hHP h u, sub_zero]
      linarith
    rw [heq, norm_neg]
    calc ‖(J y - f) (S u h)‖ ≤ ‖J y - f‖ * ‖S u h‖ := (J y - f).le_opNorm _
      _ ≤ (2 * Λ * ‖h‖) * (‖S u‖ * ‖h‖) :=
            mul_le_mul hC2 ((S u).le_opNorm h) (norm_nonneg _) (by positivity)
      _ ≤ (2 * Λ * ‖h‖) * ((Λ * (2 * ‖u‖)) * ‖h‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              ((hSnorm u).trans (mul_le_mul_of_nonneg_left (hPnorm u) (by linarith))) (norm_nonneg h)
      _ = 4 * Λ ^ 2 * ‖h‖ ^ 2 * ‖u‖ := by ring
  -- Combine via `u = f u • x₀ + P u`.
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hdecomp : u = f u • x₀ + P u := by rw [hPa]; abel
  have hfu : |f u| ≤ ‖u‖ := by
    have := f.le_opNorm u
    rw [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg u]
  calc ‖(J y - f - H h) u‖
      = ‖f u • (J y - f - H h) x₀ + (J y - f - H h) (P u)‖ := by
          conv_lhs => rw [hdecomp]
          rw [map_add, map_smul]
    _ ≤ ‖f u • (J y - f - H h) x₀‖ + ‖(J y - f - H h) (P u)‖ := norm_add_le _ _
    _ = |f u| * ‖(J y - f - H h) x₀‖ + ‖(J y - f - H h) (P u)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖u‖ * ((16 * Λ ^ 2 + 2 * Λ) * ‖h‖ ^ 2) + 4 * Λ ^ 2 * ‖h‖ ^ 2 * ‖u‖ :=
          add_le_add (mul_le_mul hfu hpart_x₀ (norm_nonneg _) (norm_nonneg u)) (hpart_P u)
    _ = (20 * Λ ^ 2 + 2 * Λ) * ‖h‖ ^ 2 * ‖u‖ := by ring

/-- **C4 for `G_sq = ‖·‖ • G_norm`.** Discharges the single-point Hessian hypothesis `hH`
of `CorollaryC.corollaryC` via `HasFDerivAt.smul`. -/
theorem hasFDerivAt_G_sq_at_unit [CompleteSpace E] [UniformConvexSpace E] {Λ : ℝ}
    (hLT : IsLipschitzTransitive E Λ) {J : E → StrongDual ℝ E}
    (hJ : ∀ x : E, ‖x‖ = 1 → ‖J x‖ ≤ 1 ∧ J x x = 1) {x₀ : E} (hx₀ : ‖x₀‖ = 1) :
    ∃ H : E →L[ℝ] StrongDual ℝ E,
      HasFDerivAt (fun w : E => ‖w‖ • J (‖w‖⁻¹ • w)) H x₀ := by
  obtain ⟨H_norm, hH_norm⟩ := hasFDerivAt_G_norm_at_unit hLT hJ hx₀
  have hN := hasFDerivAt_norm_unit_of_lt hLT hx₀ (hJ x₀ hx₀).1 (hJ x₀ hx₀).2
  exact ⟨_, hN.smul hH_norm⟩

end MicrotransitiveBanachSpacesAreHilbert

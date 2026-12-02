/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.CorollaryB
public import MicrotransitiveBanachSpacesAreHilbert.SecondOrder
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Smoothness of Lipschitz-transitive spaces

From the second-order state bound (`SecondOrder.state_apply_isometry_sub_mem_Icc`), which holds for
every norming functional without assuming smoothness, a `Λ`-LT space has a unique norming
functional at each unit vector.

* `lt_norm_upper`: for unit `x`, `‖h‖ ≤ 1`, a norming `f` of `x`, `0 < t`, `4 Λ² t² < 1`:
  `‖x + t h‖ ≤ (1 + t f h) / (1 - 4 Λ² t²)`.
* `lt_smooth`: any two norming functionals of a unit vector coincide.
* `lt_norming_sub_le`: `‖f - g‖ ≤ Λ ‖x - y‖` for norming `f`, `g` (no `δ`).
* `lt_exists_J`: a duality map `J` exists with `hJ` and `hsmooth` as used in `TheoremA`.
* `theoremA_of_lt`: Theorem A with the smoothness hypothesis discharged, stated for all
  norming functionals `f` of `x` and `g` of `y`; `δ` remains a hypothesis.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **B2 lemma.** Upper bound on the norm along a direction, from `Λ`-LT and L1. -/
theorem lt_norm_upper {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) {x h : E} (hx : ‖x‖ = 1)
    (hh : ‖h‖ ≤ 1) {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (hfx : f x = 1) {t : ℝ}
    (ht : 0 < t) (htΛ : 4 * Λ ^ 2 * t ^ 2 < 1) :
    ‖x + t • h‖ ≤ (1 + t * f h) / (1 - 4 * Λ ^ 2 * t ^ 2) := by
  have hΛ1 : 1 ≤ Λ := one_le_of_isLipschitzTransitive hLT hx
  have hΛ2 : 1 ≤ Λ ^ 2 := by nlinarith
  have h4t : 4 * t ^ 2 < 1 := by
    have : 4 * t ^ 2 ≤ 4 * Λ ^ 2 * t ^ 2 := by nlinarith [sq_nonneg t]
    linarith
  have ht2 : t < 1 / 2 := by nlinarith
  set u := x + t • h with hu
  set N := ‖u‖ with hN
  have hth : ‖t • h‖ ≤ t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    calc t * ‖h‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hh ht.le
      _ = t := mul_one t
  have hNlo : 1 - t ≤ N := by
    have := norm_sub_norm_le x (-(t • h))
    rw [sub_neg_eq_add, norm_neg] at this
    rw [hN, hu]; linarith
  have hNhi : N ≤ 1 + t := by
    calc N ≤ ‖x‖ + ‖t • h‖ := norm_add_le _ _
      _ ≤ 1 + t := by rw [hx]; linarith
  have hN0 : 0 < N := by linarith
  set y := N⁻¹ • u with hy
  have hy1 : ‖y‖ = 1 := by
    rw [hy, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hN0, ← hN, inv_mul_cancel₀ hN0.ne']
  -- `‖x - y‖ ≤ 2 t`
  have hyu : ‖y - u‖ ≤ t := by
    have : y - u = (N⁻¹ - 1) • u := by rw [hy, sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, ← hN]
    have : |N⁻¹ - 1| * N = |1 - N| := by
      rw [← abs_of_pos hN0, ← abs_mul, abs_of_pos hN0, sub_mul, inv_mul_cancel₀ hN0.ne',
        one_mul]
    rw [this, abs_le]; constructor <;> linarith
  have hxy : ‖x - y‖ ≤ 2 * t := by
    have hux : ‖u - x‖ ≤ t := by rw [hu, add_sub_cancel_left]; exact hth
    calc ‖x - y‖ = ‖(u - x) + (y - u)‖ := by rw [norm_sub_rev]; congr 1; abel
      _ ≤ ‖u - x‖ + ‖y - u‖ := norm_add_le _ _
      _ ≤ t + t := add_le_add hux hyu
      _ = 2 * t := by ring
  obtain ⟨T, hTxy, hT⟩ := hLT x y hx hy1
  have hTε : ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ 2 * Λ * t := by
    calc _ ≤ Λ * ‖x - y‖ := hT
      _ ≤ Λ * (2 * t) := mul_le_mul_of_nonneg_left hxy (by linarith)
      _ = 2 * Λ * t := by ring
  have hL1 := (state_apply_isometry_sub_mem_Icc T hTε hx hf hfx).1
  have hfy : f (T x - x) = N⁻¹ * (1 + t * f h) - 1 := by
    rw [map_sub, hTxy, hy, map_smul, hu, map_add, map_smul, hfx, smul_eq_mul, smul_eq_mul]
  rw [hfy] at hL1
  have hden : 0 < 1 - 4 * Λ ^ 2 * t ^ 2 := by linarith
  rw [le_div_iff₀ hden]
  have : N * (N⁻¹ * (1 + t * f h)) = 1 + t * f h := by
    rw [← mul_assoc, mul_inv_cancel₀ hN0.ne', one_mul]
  nlinarith

/-- One-sided comparison: for norming `f, g` of a unit `x` and `‖h‖ ≤ 1`, `g h ≤ f h`. -/
theorem lt_norming_le {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) {x h : E} (hx : ‖x‖ = 1)
    (hh : ‖h‖ ≤ 1) {f g : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (hfx : f x = 1)
    (hg : ‖g‖ ≤ 1) (hgx : g x = 1) : g h ≤ f h := by
  have hΛ1 : 1 ≤ Λ := one_le_of_isLipschitzTransitive hLT hx
  by_contra hcon
  push Not at hcon
  set d := g h - f h with hd
  have hd0 : 0 < d := by linarith
  set t := min (1 / (4 * Λ)) (d / (16 * Λ ^ 2)) with htdef
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have ht1 : t ≤ 1 / (4 * Λ) := min_le_left _ _
  have ht2 : t ≤ d / (16 * Λ ^ 2) := min_le_right _ _
  have hΛt : Λ * t ≤ 1 / 4 := by
    calc Λ * t ≤ Λ * (1 / (4 * Λ)) := mul_le_mul_of_nonneg_left ht1 (by linarith)
      _ = 1 / 4 := by field_simp
  have htΛ : 4 * Λ ^ 2 * t ^ 2 < 1 := by
    have hΛt0 : 0 ≤ Λ * t := by positivity
    have hsq : (Λ * t) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hΛt0 hΛt 2
    have e : 4 * Λ ^ 2 * t ^ 2 = 4 * (Λ * t) ^ 2 := by ring
    rw [e]; linarith
  have hup := lt_norm_upper hLT hx hh hf hfx ht0 htΛ
  have hgu : g (x + t • h) ≤ ‖x + t • h‖ := apply_le_norm_of_norm_le_one hg _
  rw [map_add, map_smul, hgx, smul_eq_mul] at hgu
  have hden : 0 < 1 - 4 * Λ ^ 2 * t ^ 2 := by linarith
  have h1 : (1 + t * g h) * (1 - 4 * Λ ^ 2 * t ^ 2) ≤ 1 + t * f h := by
    have := hgu.trans hup
    rwa [le_div_iff₀ hden] at this
  have hgh : |g h| ≤ 1 := by
    have := g.le_opNorm h
    rw [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg g, norm_nonneg h]
  have hgh1 : g h ≤ 1 := (abs_le.1 hgh).2
  have hgh2 : -1 ≤ g h := (abs_le.1 hgh).1
  -- `d ≤ 4 Λ² t (1 + t g h) ≤ 8 Λ² t ≤ d / 2`
  have h2 : t * d ≤ 4 * Λ ^ 2 * t ^ 2 * (1 + t * g h) := by rw [hd]; nlinarith
  have h3 : d ≤ 4 * Λ ^ 2 * t * (1 + t * g h) := by
    have : t * d ≤ t * (4 * Λ ^ 2 * t * (1 + t * g h)) := by nlinarith
    exact le_of_mul_le_mul_left this ht0
  have h4 : 4 * Λ ^ 2 * t * (1 + t * g h) ≤ 8 * Λ ^ 2 * t := by
    have : 1 + t * g h ≤ 2 := by nlinarith
    have hp : 0 ≤ 4 * Λ ^ 2 * t := by positivity
    nlinarith
  have h5 : 8 * Λ ^ 2 * t ≤ d / 2 := by
    have := mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ 8 * Λ ^ 2)
    have h16 : 8 * Λ ^ 2 * (d / (16 * Λ ^ 2)) = d / 2 := by field_simp; ring
    linarith
  linarith

/-- **B2 (`Λ`-LT spaces are smooth).** Any two norming functionals of a unit vector of a
`Λ`-Lipschitz-transitive space coincide. -/
theorem lt_smooth {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) {x : E} (hx : ‖x‖ = 1)
    {f g : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (hfx : f x = 1) (hg : ‖g‖ ≤ 1) (hgx : g x = 1) :
    f = g := by
  ext h
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  have hn : (0 : ℝ) < ‖h‖ := norm_pos_iff.2 hh0
  have hk1 : ‖(‖h‖⁻¹ : ℝ) • h‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']
  have h1 := lt_norming_le hLT hx hk1 hf hfx hg hgx
  have h2 := lt_norming_le hLT hx hk1 hg hgx hf hfx
  have hkk := le_antisymm h2 h1
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hkk
  exact mul_left_cancel₀ (inv_ne_zero hn.ne') hkk

/-- A `Λ`-LT space has a duality map `J` with the hypotheses `hJ` and `hsmooth` of
`theoremA`. -/
theorem lt_exists_J {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) :
    ∃ J : E → StrongDual ℝ E, (∀ x : E, ‖x‖ = 1 → ‖J x‖ ≤ 1 ∧ J x x = 1) ∧
      (∀ x : E, ‖x‖ = 1 → ∀ f : StrongDual ℝ E, ‖f‖ ≤ 1 → f x = 1 → f = J x) := by
  have hex : ∀ x : E, ∃ g : StrongDual ℝ E, ‖x‖ = 1 → ‖g‖ ≤ 1 ∧ g x = 1 := by
    intro x
    by_cases hx : ‖x‖ = 1
    · obtain ⟨g, hg1, hgx⟩ := exists_dual_vector ℝ x (by rw [hx]; norm_num)
      refine ⟨g, fun _ => ⟨hg1.le, ?_⟩⟩
      rw [hgx, hx]; rfl
    · exact ⟨0, fun h => absurd h hx⟩
  choose J hJ using hex
  refine ⟨J, hJ, fun x hx f hf hfx => ?_⟩
  obtain ⟨hJ1, hJx⟩ := hJ x hx
  exact lt_smooth hLT hx hf hfx hJ1 hJx

/-- **Theorem A, upper half, from `Λ`-LT alone.** For unit `x, y` and any norming
functionals `f` of `x` and `g` of `y`: `‖f - g‖ ≤ Λ ‖x - y‖`. -/
theorem lt_norming_sub_le {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {f g : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (hfx : f x = 1)
    (hg : ‖g‖ ≤ 1) (hgy : g y = 1) : ‖f - g‖ ≤ Λ * ‖x - y‖ := by
  obtain ⟨T, hTxy, hT⟩ := hLT x y hx hy
  have huniq : ∀ f₁ f₂ : StrongDual ℝ E, (‖f₁‖ ≤ 1 ∧ f₁ y = 1) → (‖f₂‖ ≤ 1 ∧ f₂ y = 1) →
      f₁ = f₂ := fun f₁ f₂ h₁ h₂ => lt_smooth hLT hy h₁.1 h₁.2 h₂.1 h₂.2
  have := norm_sub_le_norm_isometry_sub T hTxy hf hfx hg hgy huniq
  rw [norm_sub_rev] at this
  exact this.trans hT

/-- **Theorem A, smoothness discharged.** In a `Λ`-LT space with modulus-of-convexity
function `δ` (monotone on `[0, 2]`), for unit `x, y` and ANY norming functionals `f` of
`x` and `g` of `y`: `δ (1 / (4Λ)) ‖x - y‖ ≤ ‖f - g‖ ≤ Λ ‖x - y‖`. -/
theorem theoremA_of_lt {δ : ℝ → ℝ} (hδm : MonotoneOn δ (Set.Icc 0 2))
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {f g : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (hfx : f x = 1) (hg : ‖g‖ ≤ 1) (hgy : g y = 1) :
    δ (1 / (4 * Λ)) * ‖x - y‖ ≤ ‖f - g‖ ∧ ‖f - g‖ ≤ Λ * ‖x - y‖ := by
  obtain ⟨J, hJ, hsmooth⟩ := lt_exists_J hLT
  rw [hsmooth x hx f hf hfx, hsmooth y hy g hg hgy]
  exact theoremA_canonical hδm hδ J hJ hsmooth hLT hx hy

/-- **Corollary B, smoothness discharged.** A complete `Λ`-LT space with
modulus-of-convexity function `δ` positive on `(0, 2]` has a
`(Λ / δ (1 / (4Λ)))`-Lipschitz-transitive dual. -/
theorem corollaryB_of_lt [CompleteSpace E] {δ : ℝ → ℝ} (hδm : MonotoneOn δ (Set.Icc 0 2))
    (hδpos : ∀ r : ℝ, 0 < r → r ≤ 2 → 0 < δ r)
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) :
    IsLipschitzTransitive (StrongDual ℝ E) (Λ / δ (1 / (4 * Λ))) := by
  obtain ⟨J, hJ, hsmooth⟩ := lt_exists_J hLT
  exact corollaryB_full hδm hδpos hδ J hJ hsmooth hLT

end MicrotransitiveBanachSpacesAreHilbert

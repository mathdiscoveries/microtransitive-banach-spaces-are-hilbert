/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Smooth
public import MicrotransitiveBanachSpacesAreHilbert.Citation

/-!
# From `UniformConvexSpace` to the modulus hypotheses; Theorem A and Corollary B under UC

* `IsLipschitzTransitive.isUMST`: `Λ`-LT (`Λ > 0`) gives uniform micro-semitransitivity
  (arXiv:1906.09279 Def. 2.2) with `β ε = ε / Λ`.
* `exists_modulus_at_scale`: Mathlib's `UniformConvexSpace` gives, at any scale `ε₀ > 0`,
  a function `δ` monotone on `[0, 2]`, with `0 < δ ε₀` and the ball inequality
  `‖(u + v) / 2‖ ≤ 1 - δ ‖u - v‖` (a step function built from Mathlib's ball form
  `exists_forall_closed_ball_dist_add_le_two_sub`).
* `exists_norming_of_uc`: in a complete uniformly convex space every unit functional
  attains its norm at a unit vector.
* `theoremA_of_uc`, `corollaryB_of_uc`: Theorem A and Corollary B for a `Λ`-LT space with
  `[UniformConvexSpace E]` (and `[CompleteSpace E]` for Corollary B).

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Λ`-LT with `Λ > 0` is uniformly micro-semitransitive, with `β ε = ε / Λ`. -/
theorem IsLipschitzTransitive.isUMST {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    (hΛ : 0 < Λ) : IsUMST E := by
  refine ⟨fun ε => ε / Λ, fun ε hε _ => div_pos hε hΛ, fun ε _ _ x y hx hy hxy => ?_⟩
  obtain ⟨T, hTxy, hT⟩ := hLT x y hx hy
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have : Nontrivial E := ⟨⟨x, 0, hx0⟩⟩
  refine ⟨(T : E →L[ℝ] E), ?_, by rw [LinearIsometryEquiv.coe_coe'', hTxy], ?_⟩
  · exact T.toLinearIsometry.norm_toContinuousLinearMap
  · calc _ ≤ Λ * ‖x - y‖ := hT
      _ < Λ * (ε / Λ) := mul_lt_mul_of_pos_left hxy hΛ
      _ = ε := by field_simp

/-- A modulus-of-convexity function at one scale, from `UniformConvexSpace`. -/
theorem exists_modulus_at_scale [UniformConvexSpace E] {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ δ : ℝ → ℝ, MonotoneOn δ (Set.Icc 0 2) ∧ 0 < δ ε₀ ∧
      ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖ := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε₀
  refine ⟨fun r => if ε₀ ≤ r then δ₀ / 2 else 0, ?_, by simp [hδ₀], ?_⟩
  · intro a _ b _ hab
    by_cases ha : ε₀ ≤ a
    · have hb : ε₀ ≤ b := ha.trans hab
      simp [ha, hb]
    · by_cases hb : ε₀ ≤ b
      · simp [ha, hb]; positivity
      · simp [ha, hb]
  · intro u v hu hv
    have hhalf : ‖(1 / 2 : ℝ) • (u + v)‖ = ‖u + v‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    rw [hhalf]
    by_cases huv : ε₀ ≤ ‖u - v‖
    · have := h hu hv huv
      simp only [huv, ↓reduceIte]
      linarith
    · simp only [huv, ↓reduceIte, sub_zero]
      have := norm_add_le u v
      linarith

/-- In a complete uniformly convex space every unit functional attains its norm. -/
theorem exists_norming_of_uc [CompleteSpace E] [UniformConvexSpace E]
    {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1) : ∃ x : E, ‖x‖ = 1 ∧ φ x = 1 := by
  have hex : ∀ n : ℕ, ∃ u : E, ‖u‖ ≤ 1 ∧ 1 - 1 / ((n : ℝ) + 1) < φ u := by
    intro n
    have hlt : 1 - 1 / ((n : ℝ) + 1) < ‖φ‖ := by
      rw [hφ]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨y, hy1, hy2⟩ := φ.exists_lt_apply_of_lt_opNorm hlt
    rw [Real.norm_eq_abs] at hy2
    rcases le_or_gt 0 (φ y) with h | h
    · exact ⟨y, hy1.le, by rwa [abs_of_nonneg h] at hy2⟩
    · refine ⟨-y, by rw [norm_neg]; exact hy1.le, ?_⟩
      rw [map_neg]
      rwa [abs_of_neg h] at hy2
  choose u hu1 hu2 using hex
  have hu2' : ∀ N n : ℕ, N ≤ n → 1 - 1 / ((N : ℝ) + 1) < φ (u n) := by
    intro N n hNn
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hNn)
    linarith [hu2 n]
  have hcs : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨δ₀, hδ₀, h⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ₀)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    by_contra hcon
    push Not at hcon
    have h1 := h (hu1 n) (hu1 N) hcon
    have h2 : φ (u n + u N) ≤ ‖u n + u N‖ := apply_le_norm_of_norm_le_one hφ.le _
    rw [map_add] at h2
    have h3 := hu2' N n hn
    have h4 := hu2 N
    linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcs
  have hxn : ‖x‖ ≤ 1 := le_of_tendsto' hx.norm hu1
  have hφx_t : Filter.Tendsto (fun n => φ (u n)) Filter.atTop (nhds (φ x)) :=
    (φ.continuous.tendsto x).comp hx
  have hge : ∀ N : ℕ, 1 - 1 / ((N : ℝ) + 1) ≤ φ x := fun N =>
    ge_of_tendsto hφx_t (Filter.eventually_atTop.2 ⟨N, fun n hn => (hu2' N n hn).le⟩)
  have hφx1 : 1 ≤ φ x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hcon)
    linarith [hge N]
  have hφxle : φ x ≤ ‖x‖ := apply_le_norm_of_norm_le_one hφ.le x
  exact ⟨x, le_antisymm hxn (hφx1.trans hφxle), le_antisymm (hφxle.trans hxn) hφx1⟩

/-- **Theorem A under UC.** A `Λ`-LT space (`1 ≤ Λ`) with `[UniformConvexSpace E]` has a
bi-Lipschitz duality map: some `c > 0` (namely a modulus value at scale `1 / (4Λ)`) with
`c ‖x - y‖ ≤ ‖f - g‖ ≤ Λ ‖x - y‖` for unit `x, y` and norming `f`, `g`. -/
theorem theoremA_of_uc [UniformConvexSpace E] {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    (hΛ : 1 ≤ Λ) :
    ∃ c > (0 : ℝ), ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∀ f g : StrongDual ℝ E,
      (‖f‖ ≤ 1 ∧ f x = 1) → (‖g‖ ≤ 1 ∧ g y = 1) →
      c * ‖x - y‖ ≤ ‖f - g‖ ∧ ‖f - g‖ ≤ Λ * ‖x - y‖ := by
  obtain ⟨δ, hδm, hδpos, hδ⟩ :=
    exists_modulus_at_scale (E := E) (by positivity : (0 : ℝ) < 1 / (4 * Λ))
  exact ⟨δ (1 / (4 * Λ)), hδpos, fun x y hx hy f g hf hg =>
    theoremA_of_lt hδm hδ hLT hx hy hf.1 hf.2 hg.1 hg.2⟩

/-- **Corollary B under UC.** The dual of a complete uniformly convex `Λ`-LT space
(`1 ≤ Λ`) is `(Λ / c)`-Lipschitz transitive for some `c > 0`. -/
theorem corollaryB_of_uc [CompleteSpace E] [UniformConvexSpace E] {Λ : ℝ}
    (hLT : IsLipschitzTransitive E Λ) (hΛ : 1 ≤ Λ) :
    ∃ c > (0 : ℝ), IsLipschitzTransitive (StrongDual ℝ E) (Λ / c) := by
  obtain ⟨δ, hδm, hδpos, hδ⟩ :=
    exists_modulus_at_scale (E := E) (by positivity : (0 : ℝ) < 1 / (4 * Λ))
  obtain ⟨J, hJ, hsmooth⟩ := lt_exists_J hLT
  refine ⟨δ (1 / (4 * Λ)), hδpos, fun φ ψ hφ hψ => ?_⟩
  obtain ⟨x, hx, hφx⟩ := exists_norming_of_uc hφ
  obtain ⟨y, hy, hψy⟩ := exists_norming_of_uc hψ
  have e1 : φ = J x := hsmooth x hx φ hφ.le hφx
  have e2 : ψ = J y := hsmooth y hy ψ hψ.le hψy
  subst e1 e2
  exact corollaryB hδm hδ J hJ hsmooth hLT hδpos hx hy

end MicrotransitiveBanachSpacesAreHilbert

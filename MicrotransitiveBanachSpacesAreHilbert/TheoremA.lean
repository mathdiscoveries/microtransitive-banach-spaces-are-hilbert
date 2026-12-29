/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Telescoping

/-!
# Lemma D and Theorem A: the duality map of a `Λ`-LT space is bi-Lipschitz

Inputs are only: a duality map `J` (a norming functional `J x` at each unit `x`),
smoothness as uniqueness of norming functionals at unit vectors, a function `δ` monotone
on `[0, 2]` satisfying the modulus-of-convexity inequality on the unit ball, and
`Λ`-Lipschitz transitivity (arXiv:2109.01906, Def. 2.1).

* Lemma D: for a contraction `T` (in particular a surjective isometry) with `‖T - I‖ ≤ ε`,
  unit `x` with `‖T x‖ = 1` and `t = ‖T x - x‖`, use the norming functionals `J x` and
  `J (T x)`. For every `n : ℕ` with `0 ≤ n t - n (n - 1) ε t / 2`,
  `2 δ (n t - n (n - 1) ε t / 2) ≤ n ‖J (T x) - J x‖`.
* Theorem A: for unit `x, y`,
  `c ‖x - y‖ ≤ ‖J x - J y‖ ≤ Λ ‖x - y‖`, `c = min (2 Λ δ (1 / (4Λ))) (δ (1 / (2Λ)))`,
  and `0 < c` when `δ` is positive on `(0, 2]`.

Scope of this module: `TheoremA.lean` proves Lemma D and Theorem A directly given a positive
modulus-of-convexity bound `δ`. The companion results are all proved unconditionally in pure-kernel
Lean 4 in the accompanying modules of this release: Corollary B (`CorollaryB.lean`), Corollary C
(Hilbert isomorphism via single-point Fréchet quadratic estimates in `CorollaryC.lean` and
`HilbertIso.lean`), and UMST uniform convexity (`Problem15/UMSTConvexSmooth.lean`,
`Problem15.umstImpliesUniformlyConvex_pure`, discharging arXiv:1906.09279 Cor. 2.13 internally).

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma D (discrete-orbit lemma).** -/
theorem lemmaD {δ : ℝ → ℝ} (hδm : MonotoneOn δ (Set.Icc 0 2))
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) {ε : ℝ} (hε : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ ε)
    {x : E} (hx : ‖x‖ = 1) {jx jTx : StrongDual ℝ E} (hjx : ‖jx‖ ≤ 1) (hjxx : jx x = 1)
    (hjTx : ‖jTx‖ ≤ 1) (hjTxx : jTx (T x) = 1)
    (huniq : ∀ f₁ f₂ : StrongDual ℝ E, (‖f₁‖ ≤ 1 ∧ f₁ x = 1) → (‖f₂‖ ≤ 1 ∧ f₂ x = 1) →
      f₁ = f₂)
    (n : ℕ) (hpos : 0 ≤ n * ‖T x - x‖ - n * (n - 1) * ε * ‖T x - x‖ / 2) :
    2 * δ (n * ‖T x - x‖ - n * (n - 1) * ε * ‖T x - x‖ / 2) ≤ n * ‖jTx - jx‖ := by
  have hb := modulus_pow_le hδ hT hx rfl hjTx hjTxx huniq hjx hjxx n
  have hc := lower_bound_norm_pow_sub hT hε x n
  have hTn : ‖(T ^ n) x‖ ≤ 1 := (norm_pow_apply_le hT n x).trans hx.le
  have hle2 : ‖(T ^ n) x - x‖ ≤ 2 := by
    calc ‖(T ^ n) x - x‖ ≤ ‖(T ^ n) x‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hTn hx.le
      _ = 2 := by norm_num
  have harg : n * ‖T x - x‖ - n * (n - 1) * ε * ‖T x - x‖ / 2 ≤ ‖(T ^ n) x - x‖ := by
    have : n * ‖T x - x‖ - n * (n - 1) * ε * ‖T x - x‖ / 2 =
        n * ‖T x - x‖ * (1 - (n - 1) * ε / 2) := by ring
    rw [this]; exact hc
  have hmono := hδm ⟨hpos, harg.trans hle2⟩ ⟨norm_nonneg _, hle2⟩ harg
  linarith

/-- `Λ`-LT with a unit vector forces `1 ≤ Λ` (move `x` to `-x`). -/
theorem one_le_of_isLipschitzTransitive {Λ : ℝ} (h : IsLipschitzTransitive E Λ) {x : E}
    (hx : ‖x‖ = 1) : 1 ≤ Λ := by
  obtain ⟨T, hTx, hT⟩ := h x (-x) hx (by rw [norm_neg, hx])
  have h1 : ‖((T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) x‖ = 2 := by
    rw [sub_apply, ContinuousLinearMap.id_apply,
      LinearIsometryEquiv.coe_coe'', hTx, ← neg_add', norm_neg, ← two_smul ℝ x,
      norm_smul, hx]
    norm_num
  have h2 := ContinuousLinearMap.le_opNorm ((T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) x
  rw [h1, hx, mul_one] at h2
  have h3 : ‖x - -x‖ = 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, hx]; norm_num
  rw [h3] at hT
  linarith

/-- (F4) `J a b ≤ 1 - 2 δ ‖a - b‖` for unit `a`, `b`. -/
theorem apply_le_one_sub_two_modulus {δ : ℝ → ℝ}
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1)
    (hfa : f a = 1) : f b ≤ 1 - 2 * δ ‖a - b‖ := by
  have h1 := hδ a b ha.le hb.le
  have h2 : f ((1 / 2 : ℝ) • (a + b)) ≤ ‖(1 / 2 : ℝ) • (a + b)‖ :=
    apply_le_norm_of_norm_le_one hf _
  rw [map_smul, map_add, hfa, smul_eq_mul] at h2
  linarith

/-- **Theorem A.** In a smooth `Λ`-Lipschitz-transitive real normed space with
modulus-of-convexity function `δ`, the duality map is bi-Lipschitz on the unit sphere:
`min (2 Λ δ (1 / (4Λ))) (δ (1 / (2Λ))) ‖x - y‖ ≤ ‖J x - J y‖ ≤ Λ ‖x - y‖`. -/
theorem theoremA {δ : ℝ → ℝ} (hδm : MonotoneOn δ (Set.Icc 0 2))
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    (J : E → StrongDual ℝ E) (hJ : ∀ x : E, ‖x‖ = 1 → ‖J x‖ ≤ 1 ∧ J x x = 1)
    (hsmooth : ∀ x : E, ‖x‖ = 1 → ∀ f : StrongDual ℝ E, ‖f‖ ≤ 1 → f x = 1 → f = J x)
    {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    min (2 * Λ * δ (1 / (4 * Λ))) (δ (1 / (2 * Λ))) * ‖x - y‖ ≤ ‖J x - J y‖ ∧
      ‖J x - J y‖ ≤ Λ * ‖x - y‖ := by
  have hΛ1 : 1 ≤ Λ := one_le_of_isLipschitzTransitive hLT hx
  have hΛ : 0 < Λ := by linarith
  have huniq : ∀ z : E, ‖z‖ = 1 → ∀ f₁ f₂ : StrongDual ℝ E,
      (‖f₁‖ ≤ 1 ∧ f₁ z = 1) → (‖f₂‖ ≤ 1 ∧ f₂ z = 1) → f₁ = f₂ :=
    fun z hz f₁ f₂ h₁ h₂ => (hsmooth z hz f₁ h₁.1 h₁.2).trans (hsmooth z hz f₂ h₂.1 h₂.2).symm
  obtain ⟨hJx, hJxx⟩ := hJ x hx
  obtain ⟨hJy, hJyy⟩ := hJ y hy
  obtain ⟨T, hTxy, hT⟩ := hLT x y hx hy
  set t := ‖x - y‖ with ht
  set c := min (2 * Λ * δ (1 / (4 * Λ))) (δ (1 / (2 * Λ))) with hc
  set η := ‖J x - J y‖ with hη
  have hη0 : 0 ≤ η := norm_nonneg _
  have ht0 : 0 ≤ t := norm_nonneg _
  -- upper bound
  have hup : η ≤ Λ * t := by
    have := norm_sub_le_norm_isometry_sub T hTxy hJx hJxx hJy hJyy (huniq y hy)
    rw [norm_sub_rev] at this
    exact this.trans hT
  refine ⟨?_, hup⟩
  -- trivial cases
  rcases le_or_gt c 0 with hc0 | hc0
  · nlinarith
  have hc1 : 0 < 2 * Λ * δ (1 / (4 * Λ)) := lt_of_lt_of_le hc0 (min_le_left _ _)
  have hc2 : 0 < δ (1 / (2 * Λ)) := lt_of_lt_of_le hc0 (min_le_right _ _)
  have hδ4 : 0 < δ (1 / (4 * Λ)) := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have ht2 : t ≤ 2 := by
    calc t ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ = 2 := by rw [hx, hy]; norm_num
  rcases le_or_gt t (1 / (2 * Λ)) with hsmall | hlarge
  · -- small case
    rcases ht0.eq_or_lt with ht00 | htpos
    · rw [← ht00, mul_zero]; exact hη0
    set ε := ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ with hεdef
    have hεΛ : ε ≤ Λ * t := hT
    set n := ⌊1 / (Λ * t)⌋₊ with hn
    have hΛt : 0 < Λ * t := mul_pos hΛ htpos
    have hΛt2 : Λ * t ≤ 1 / 2 := by
      calc Λ * t ≤ Λ * (1 / (2 * Λ)) := mul_le_mul_of_nonneg_left hsmall hΛ.le
        _ = 1 / 2 := by field_simp
    have hinv2 : 2 ≤ 1 / (Λ * t) := by rw [le_div_iff₀ hΛt]; linarith
    have hnle : (n : ℝ) ≤ 1 / (Λ * t) := Nat.floor_le (by positivity)
    have hnlt : 1 / (Λ * t) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hn2 : (2 : ℝ) ≤ n := by
      exact_mod_cast Nat.le_floor (by exact_mod_cast hinv2)
    have hnΛt : (n : ℝ) * (Λ * t) ≤ 1 := by
      calc (n : ℝ) * (Λ * t) ≤ 1 / (Λ * t) * (Λ * t) :=
            mul_le_mul_of_nonneg_right hnle hΛt.le
        _ = 1 := by field_simp
    have hnΛt' : 1 < ((n : ℝ) + 1) * (Λ * t) := by
      calc (1 : ℝ) = 1 / (Λ * t) * (Λ * t) := by field_simp
        _ < ((n : ℝ) + 1) * (Λ * t) := mul_lt_mul_of_pos_right hnlt hΛt
    -- the Lemma D argument is at least `1 / (4Λ)`
    have hTx : (T : E →L[ℝ] E) x = y := by rw [LinearIsometryEquiv.coe_coe'', hTxy]
    have htT : ‖(T : E →L[ℝ] E) x - x‖ = t := by rw [hTx, ht, norm_sub_rev]
    have hε0 : 0 ≤ ε := norm_nonneg _
    have hA : (n : ℝ) * t / 2 ≤ n * t - n * (n - 1) * ε * t / 2 := by
      have : (n : ℝ) * (n - 1) * ε * t ≤ n * t := by
        have h1 : ((n : ℝ) - 1) * ε ≤ n * (Λ * t) := by
          have : ((n : ℝ) - 1) * ε ≤ n * ε :=
            mul_le_mul_of_nonneg_right (by linarith) hε0
          exact this.trans (mul_le_mul_of_nonneg_left hεΛ (by positivity))
        have h2 : ((n : ℝ) - 1) * ε ≤ 1 := h1.trans hnΛt
        have h3 : (n : ℝ) * t * (((n : ℝ) - 1) * ε) ≤ n * t * 1 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        nlinarith
      linarith
    have hB : 1 / (4 * Λ) ≤ (n : ℝ) * t / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) - Λ * t ≤ n * (Λ * t) := by nlinarith
      nlinarith
    have hT1 : ‖(T : E →L[ℝ] E)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        rw [LinearIsometryEquiv.coe_coe'', T.norm_map, one_mul]
    have hpos : 0 ≤ (n : ℝ) * ‖(T : E →L[ℝ] E) x - x‖ -
        n * (n - 1) * ε * ‖(T : E →L[ℝ] E) x - x‖ / 2 := by
      rw [htT]; have : (0 : ℝ) ≤ n * t / 2 := by positivity
      linarith
    have hD := lemmaD hδm hδ hT1 le_rfl hx (jx := J x) (jTx := J y) hJx hJxx hJy
      (by rw [hTx]; exact hJyy) (huniq x hx) n hpos
    rw [htT] at hD
    have harg2 : n * t - n * (n - 1) * ε * t / 2 ≤ 2 := by
      have := lower_bound_norm_pow_sub hT1 (le_refl ε) x n
      have hTn : ‖(((T : E →L[ℝ] E)) ^ n) x‖ ≤ 1 := (norm_pow_apply_le hT1 n x).trans hx.le
      have hle2 : ‖(((T : E →L[ℝ] E)) ^ n) x - x‖ ≤ 2 := by
        calc ‖(((T : E →L[ℝ] E)) ^ n) x - x‖ ≤ ‖(((T : E →L[ℝ] E)) ^ n) x‖ + ‖x‖ :=
              norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add hTn hx.le
          _ = 2 := by norm_num
      rw [htT] at this
      nlinarith
    have hmono : δ (1 / (4 * Λ)) ≤ δ (n * t - n * (n - 1) * ε * t / 2) :=
      hδm ⟨by positivity, (hB.trans hA).trans harg2⟩
        ⟨(le_trans (by positivity) hB).trans hA, harg2⟩ (hB.trans hA)
    -- `2 δ (1/(4Λ)) ≤ n η` and `n Λ t ≤ 1`
    have hkey : 2 * δ (1 / (4 * Λ)) ≤ n * η := by
      rw [hη, norm_sub_rev]; linarith
    calc c * t ≤ 2 * Λ * δ (1 / (4 * Λ)) * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht0
      _ = 2 * δ (1 / (4 * Λ)) * (Λ * t) := by ring
      _ ≤ n * η * (Λ * t) := mul_le_mul_of_nonneg_right hkey hΛt.le
      _ = (n * (Λ * t)) * η := by ring
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right hnΛt hη0
      _ = η := one_mul η
  · -- large case: `(J x - J y) (x - y) ≥ 4 δ t`
    have htpos : 0 < t := lt_of_le_of_lt (by positivity) hlarge
    have hF1 := apply_le_one_sub_two_modulus hδ hx hy hJx hJxx
    have hF2 := apply_le_one_sub_two_modulus hδ hy hx hJy hJyy
    rw [norm_sub_rev] at hF2
    have hpair : (J x - J y) (x - y) = 2 - J x y - J y x := by
      rw [sub_apply, map_sub, map_sub, hJxx, hJyy]; ring
    have hmono : δ (1 / (2 * Λ)) ≤ δ t :=
      hδm ⟨by positivity, hlarge.le.trans ht2⟩ ⟨ht0, ht2⟩ hlarge.le
    have hle : (J x - J y) (x - y) ≤ η * t := by
      calc (J x - J y) (x - y) ≤ ‖(J x - J y) (x - y)‖ := le_abs_self _
        _ ≤ η * t := ContinuousLinearMap.le_opNorm _ _
    have h4 : 4 * δ (1 / (2 * Λ)) ≤ η * t := by
      rw [← ht] at hF1 hF2; linarith
    have h5 : δ (1 / (2 * Λ)) * t ≤ η := by
      by_contra hcon
      push Not at hcon
      have : η * t < δ (1 / (2 * Λ)) * t * t := mul_lt_mul_of_pos_right hcon htpos
      nlinarith
    calc c * t ≤ δ (1 / (2 * Λ)) * t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht0
      _ ≤ η := h5

/-- **Theorem A, positivity of the constant.** If `δ` is positive on `(0, 2]` and
`1 ≤ Λ`, then `0 < min (2 Λ δ (1 / (4Λ))) (δ (1 / (2Λ)))`. -/
theorem theoremA_const_pos {δ : ℝ → ℝ} (hδpos : ∀ r : ℝ, 0 < r → r ≤ 2 → 0 < δ r)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) : 0 < min (2 * Λ * δ (1 / (4 * Λ))) (δ (1 / (2 * Λ))) := by
  have hΛ0 : 0 < Λ := by linarith
  have h4 : 1 / (4 * Λ) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : 1 / (2 * Λ) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  exact lt_min (by have := hδpos _ (by positivity) h4; positivity)
    (hδpos _ (by positivity) h2)

end MicrotransitiveBanachSpacesAreHilbert

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.TheoremA

/-!
# Theorem A with the canonical constant `δ (1 / (4Λ))`; Corollary B (LT passes to the dual)

* `theoremA_canonical`: `δ (1 / (4Λ)) ‖x - y‖ ≤ ‖J x - J y‖ ≤ Λ ‖x - y‖` for unit `x, y`
  (for a smooth `Λ`-LT space with a ball modulus `δ` monotone on `[0, 2]`). When nonnegative,
  the canonical lower constant is at most the `min` constant of `theoremA`.
* `dualPrecomp T`: the surjective linear isometry `φ ↦ φ ∘ T⁻¹` of the dual, i.e.
  `(T⁻¹)*`, for a surjective linear isometry `T` of `E`.
* `corollaryB`: assume smoothness, `Λ`-LT and a ball modulus `δ` monotone on `[0, 2]`
  with `δ (1 / (4Λ)) > 0`. For unit `x, y` there is a surjective linear isometry `R` of the dual with
  `R (J x) = J y` and `‖R - I‖ ≤ (Λ / δ (1 / (4Λ))) ‖J x - J y‖`.

* `exists_eq_J_of_norm_eq_one`: in a complete smooth space with ball modulus `δ` monotone
  on `[0, 2]` and positive on `(0, 2]`, every unit functional attains its norm at a unit `x`
  and hence equals `J x`. Uniform convexity makes a maximizing sequence Cauchy.
* `corollaryB_full`: for a complete smooth `Λ`-LT space with ball modulus `δ` monotone on
  `[0, 2]` and positive on `(0, 2]`, the dual is `(Λ / δ (1 / (4Λ)))`-Lipschitz transitive.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Theorem A (canonical constant).** In a smooth `Λ`-LT space with modulus-of-convexity
function `δ` (monotone on `[0, 2]`), for unit `x, y`:
`δ (1 / (4Λ)) ‖x - y‖ ≤ ‖J x - J y‖ ≤ Λ ‖x - y‖`. -/
theorem theoremA_canonical {δ : ℝ → ℝ} (hδm : MonotoneOn δ (Set.Icc 0 2))
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    (J : E → StrongDual ℝ E) (hJ : ∀ x : E, ‖x‖ = 1 → ‖J x‖ ≤ 1 ∧ J x x = 1)
    (hsmooth : ∀ x : E, ‖x‖ = 1 → ∀ f : StrongDual ℝ E, ‖f‖ ≤ 1 → f x = 1 → f = J x)
    {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    δ (1 / (4 * Λ)) * ‖x - y‖ ≤ ‖J x - J y‖ ∧ ‖J x - J y‖ ≤ Λ * ‖x - y‖ := by
  obtain ⟨hlow, hup⟩ := theoremA hδm hδ J hJ hsmooth hLT hx hy
  refine ⟨?_, hup⟩
  have hΛ1 : 1 ≤ Λ := one_le_of_isLipschitzTransitive hLT hx
  have hΛ : 0 < Λ := by linarith
  rcases le_or_gt (δ (1 / (4 * Λ))) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonpos_of_nonneg hneg (norm_nonneg _)).trans (norm_nonneg _)
  have hle : δ (1 / (4 * Λ)) ≤ min (2 * Λ * δ (1 / (4 * Λ))) (δ (1 / (2 * Λ))) := by
    refine le_min (by nlinarith) ?_
    have h12 : 1 / (4 * Λ) ≤ 1 / (2 * Λ) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 1 / (2 * Λ) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    exact hδm ⟨by positivity, h12.trans h2⟩ ⟨by positivity, h2⟩ h12
  exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans hlow

/-- The surjective linear isometry `φ ↦ φ ∘ T⁻¹` of the dual (the adjoint of `T⁻¹`). -/
noncomputable def dualPrecomp (T : E ≃ₗᵢ[ℝ] E) : StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ E where
  toFun φ := φ.comp (T.symm : E →L[ℝ] E)
  invFun φ := φ.comp (T : E →L[ℝ] E)
  map_add' φ ψ := ContinuousLinearMap.add_comp _ _ _
  map_smul' c φ := ContinuousLinearMap.smul_comp _ _ _
  left_inv φ := by
    ext z
    simp
  right_inv φ := by
    ext z
    simp
  norm_map' φ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      calc ‖φ.comp (T.symm : E →L[ℝ] E) z‖ = ‖φ (T.symm z)‖ := rfl
        _ ≤ ‖φ‖ * ‖T.symm z‖ := φ.le_opNorm _
        _ = ‖φ‖ * ‖z‖ := by rw [T.symm.norm_map]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      calc ‖φ z‖ = ‖φ.comp (T.symm : E →L[ℝ] E) (T z)‖ := by
            simp
        _ ≤ ‖φ.comp (T.symm : E →L[ℝ] E)‖ * ‖T z‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖φ.comp (T.symm : E →L[ℝ] E)‖ * ‖z‖ := by rw [T.norm_map]

theorem dualPrecomp_apply (T : E ≃ₗᵢ[ℝ] E) (φ : StrongDual ℝ E) (z : E) :
    dualPrecomp T φ z = φ (T.symm z) := rfl

/-- `‖(T⁻¹)* - I‖ ≤ ‖T - I‖`. -/
theorem norm_dualPrecomp_sub_id_le (T : E ≃ₗᵢ[ℝ] E) :
    ‖((dualPrecomp T : StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ E) :
        StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - ContinuousLinearMap.id ℝ (StrongDual ℝ E)‖ ≤
      ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ := by
  set ε := ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have hval : (((dualPrecomp T : StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ E) :
        StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - ContinuousLinearMap.id ℝ (StrongDual ℝ E))
        φ z = -φ (((T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) (T.symm z)) := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, LinearIsometryEquiv.coe_coe'',
      dualPrecomp_apply, LinearIsometryEquiv.apply_symm_apply, map_sub]
    abel
  rw [hval, norm_neg]
  calc ‖φ (((T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) (T.symm z))‖
      ≤ ‖φ‖ * ‖((T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) (T.symm z)‖ :=
        φ.le_opNorm _
    _ ≤ ‖φ‖ * (ε * ‖T.symm z‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ε * ‖φ‖ * ‖z‖ := by rw [T.symm.norm_map]; ring

/-- `(T⁻¹)*` carries `J x` to `J (T x)` (smoothness at `T x`). -/
theorem dualPrecomp_apply_J (J : E → StrongDual ℝ E)
    (hJ : ∀ x : E, ‖x‖ = 1 → ‖J x‖ ≤ 1 ∧ J x x = 1)
    (hsmooth : ∀ x : E, ‖x‖ = 1 → ∀ f : StrongDual ℝ E, ‖f‖ ≤ 1 → f x = 1 → f = J x)
    (T : E ≃ₗᵢ[ℝ] E) {x : E} (hx : ‖x‖ = 1) : dualPrecomp T (J x) = J (T x) := by
  obtain ⟨hJx, hJxx⟩ := hJ x hx
  refine hsmooth (T x) (by rw [T.norm_map, hx]) _ ?_ ?_
  · rw [LinearIsometryEquiv.norm_map]; exact hJx
  · rw [dualPrecomp_apply, T.symm_apply_apply, hJxx]

/-- **Corollary B (LT passes to the dual, on the range of `J`).** If `E` is smooth and
`Λ`-LT with ball modulus `δ` monotone on `[0, 2]` and `0 < δ (1 / (4Λ))`, then for unit `x, y`
there is a surjective linear isometry `R` of the dual with `R (J x) = J y` and
`‖R - I‖ ≤ (Λ / δ (1 / (4Λ))) ‖J x - J y‖`. -/
theorem corollaryB {δ : ℝ → ℝ} (hδm : MonotoneOn δ (Set.Icc 0 2))
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    (J : E → StrongDual ℝ E) (hJ : ∀ x : E, ‖x‖ = 1 → ‖J x‖ ≤ 1 ∧ J x x = 1)
    (hsmooth : ∀ x : E, ‖x‖ = 1 → ∀ f : StrongDual ℝ E, ‖f‖ ≤ 1 → f x = 1 → f = J x)
    {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) (hc : 0 < δ (1 / (4 * Λ)))
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ R : StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ E, R (J x) = J y ∧
      ‖(R : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - ContinuousLinearMap.id ℝ (StrongDual ℝ E)‖
        ≤ Λ / δ (1 / (4 * Λ)) * ‖J x - J y‖ := by
  obtain ⟨T, hTxy, hT⟩ := hLT x y hx hy
  refine ⟨dualPrecomp T, by rw [dualPrecomp_apply_J J hJ hsmooth T hx, hTxy], ?_⟩
  have hlow := (theoremA_canonical hδm hδ J hJ hsmooth hLT hx hy).1
  have hΛ : 0 ≤ Λ := by linarith [one_le_of_isLipschitzTransitive hLT hx]
  have hxy : ‖x - y‖ ≤ ‖J x - J y‖ / δ (1 / (4 * Λ)) := by
    rw [le_div_iff₀ hc, mul_comm]; exact hlow
  calc _ ≤ ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ := norm_dualPrecomp_sub_id_le T
    _ ≤ Λ * ‖x - y‖ := hT
    _ ≤ Λ * (‖J x - J y‖ / δ (1 / (4 * Λ))) := mul_le_mul_of_nonneg_left hxy hΛ
    _ = Λ / δ (1 / (4 * Λ)) * ‖J x - J y‖ := by ring

/-- In a complete smooth space with ball modulus `δ` monotone on `[0, 2]` and positive on
`(0, 2]`, every unit functional attains its norm at a unit vector `x` and hence equals `J x`. -/
theorem exists_eq_J_of_norm_eq_one [CompleteSpace E] {δ : ℝ → ℝ}
    (hδm : MonotoneOn δ (Set.Icc 0 2)) (hδpos : ∀ r : ℝ, 0 < r → r ≤ 2 → 0 < δ r)
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    (J : E → StrongDual ℝ E)
    (hsmooth : ∀ x : E, ‖x‖ = 1 → ∀ f : StrongDual ℝ E, ‖f‖ ≤ 1 → f x = 1 → f = J x)
    {φ : StrongDual ℝ E} (hφ : ‖φ‖ = 1) : ∃ x : E, ‖x‖ = 1 ∧ φ = J x := by
  -- a maximizing sequence in the unit ball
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
  have hinv : ∀ N n : ℕ, N ≤ n → 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    intro N n hNn
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hNn)
  have hu2' : ∀ N n : ℕ, N ≤ n → 1 - 1 / ((N : ℝ) + 1) < φ (u n) := by
    intro N n hNn
    linarith [hu2 n, hinv N n hNn]
  -- `δ ‖u n - u N‖ < 1 / (N + 1)` for `N ≤ n`
  have hkey : ∀ N n : ℕ, N ≤ n → δ ‖u n - u N‖ < 1 / ((N : ℝ) + 1) := by
    intro N n hNn
    have h1 := hδ (u n) (u N) (hu1 n) (hu1 N)
    have h2 : φ ((1 / 2 : ℝ) • (u n + u N)) ≤ ‖(1 / 2 : ℝ) • (u n + u N)‖ :=
      apply_le_norm_of_norm_le_one hφ.le _
    rw [map_smul, map_add, smul_eq_mul] at h2
    have h3 := hu2' N n hNn
    have h4 := hu2 N
    linarith
  have hle2 : ∀ m n : ℕ, ‖u n - u m‖ ≤ 2 := by
    intro m n
    calc ‖u n - u m‖ ≤ ‖u n‖ + ‖u m‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hu1 n) (hu1 m)
      _ = 2 := by norm_num
  have hcs : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    set r := min ε 2 with hr
    have hr0 : 0 < r := lt_min hε (by norm_num)
    have hr2 : r ≤ 2 := min_le_right _ _
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (hδpos r hr0 hr2)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    by_contra hcon
    push Not at hcon
    have hrn : r ≤ ‖u n - u N‖ := (min_le_left _ _).trans hcon
    have hmono : δ r ≤ δ ‖u n - u N‖ :=
      hδm ⟨hr0.le, hr2⟩ ⟨norm_nonneg _, hle2 N n⟩ hrn
    have := hkey N n hn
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
  have hxn1 : ‖x‖ = 1 := le_antisymm hxn (hφx1.trans hφxle)
  have hφx : φ x = 1 := le_antisymm (hφxle.trans hxn) hφx1
  exact ⟨x, hxn1, hsmooth x hxn1 φ hφ.le hφx⟩

/-- **Corollary B (full).** A complete smooth `Λ`-LT space with modulus-of-convexity
function `δ` monotone on `[0, 2]` and positive on `(0, 2]` has a
`(Λ / δ (1 / (4Λ)))`-Lipschitz-transitive dual. -/
theorem corollaryB_full [CompleteSpace E] {δ : ℝ → ℝ} (hδm : MonotoneOn δ (Set.Icc 0 2))
    (hδpos : ∀ r : ℝ, 0 < r → r ≤ 2 → 0 < δ r)
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    (J : E → StrongDual ℝ E) (hJ : ∀ x : E, ‖x‖ = 1 → ‖J x‖ ≤ 1 ∧ J x x = 1)
    (hsmooth : ∀ x : E, ‖x‖ = 1 → ∀ f : StrongDual ℝ E, ‖f‖ ≤ 1 → f x = 1 → f = J x)
    {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ) :
    IsLipschitzTransitive (StrongDual ℝ E) (Λ / δ (1 / (4 * Λ))) := by
  intro φ ψ hφ hψ
  obtain ⟨x, hx, rfl⟩ := exists_eq_J_of_norm_eq_one hδm hδpos hδ J hsmooth hφ
  obtain ⟨y, hy, rfl⟩ := exists_eq_J_of_norm_eq_one hδm hδpos hδ J hsmooth hψ
  have hΛ1 : 1 ≤ Λ := one_le_of_isLipschitzTransitive hLT hx
  have hc : 0 < δ (1 / (4 * Λ)) :=
    hδpos _ (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  exact corollaryB hδm hδ J hJ hsmooth hLT hc hx hy

end MicrotransitiveBanachSpacesAreHilbert

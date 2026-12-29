/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic

/-!
# From Local to Global Transitivity on the Unit Sphere

The last sentence of the proof, Lemma A1.2: if a group `G` of linear isometries moves every
unit vector `x` to every unit vector `y` with `‖y - x‖ ≤ r₀` for some fixed `r₀ > 0` by some `T` with
`‖T - I‖ ≤ C ‖y - x‖`, then (the sphere being connected in dimension `≥ 2`) `G` is transitive
on the unit sphere and `X` is `Λ'`-Lipschitz transitive with `Λ' = max(C, 2 / r₀)`.

* `orbit_eq_univ_of_local`: `G`-orbits of the unit sphere are open, hence each is all of it.
* `lipschitz_transitive_of_local`: the global estimate with `Λ' = max(C, 2 / r₀)`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

section LocalToGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Open orbits on a connected sphere.** If `G` joins any two unit vectors at distance
`< r₀` for some fixed `r₀ > 0`, then `G` is transitive on the unit sphere (`dim E ≥ 2`). -/
theorem orbit_eq_univ_of_local (hdim : 1 < Module.rank ℝ E) (G : Subgroup (E ≃ₗᵢ[ℝ] E))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hloc : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖y - x‖ < r₀ → ∃ T ∈ G, T x = y)
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ∃ T ∈ G, T x = y := by
  have hconn : PreconnectedSpace (Metric.sphere (0 : E) 1) := by
    rw [← isPreconnected_iff_preconnectedSpace]
    exact isPreconnected_sphere hdim 0 1
  have hx' : x ∈ Metric.sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 hx
  have hy' : y ∈ Metric.sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 hy
  let U : Set (Metric.sphere (0 : E) 1) := {z | ∃ T ∈ G, T x = z}
  have hnorm : ∀ z : Metric.sphere (0 : E) 1, ‖(z : E)‖ = 1 := fun z =>
    mem_sphere_zero_iff_norm.1 z.2
  have hU : IsClopen U := by
    constructor
    · rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro z hz
      refine ⟨r₀, hr₀, fun w hw hwU => hz ?_⟩
      obtain ⟨T, hT, hTx⟩ := hwU
      have hd : ‖(z : E) - w‖ < r₀ := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hw; exact hw
      obtain ⟨T', hT', hT'w⟩ := hloc w z (hnorm w) (hnorm z) hd
      exact ⟨T' * T, G.mul_mem hT' hT, by
        change T' (T x) = z; rw [hTx, hT'w]⟩
    · rw [Metric.isOpen_iff]
      intro z hz
      refine ⟨r₀, hr₀, fun w hw => ?_⟩
      obtain ⟨T, hT, hTx⟩ := hz
      have hd : ‖(w : E) - z‖ < r₀ := by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hw; exact hw
      obtain ⟨T', hT', hT'z⟩ := hloc z w (hnorm z) (hnorm w) hd
      exact ⟨T' * T, G.mul_mem hT' hT, by
        change T' (T x) = w; rw [hTx, hT'z]⟩
  have hxU : (⟨x, hx'⟩ : Metric.sphere (0 : E) 1) ∈ U := ⟨1, G.one_mem, rfl⟩
  have huniv := hU.eq_univ ⟨_, hxU⟩
  have hyU : (⟨y, hy'⟩ : Metric.sphere (0 : E) 1) ∈ U := by rw [huniv]; trivial
  obtain ⟨T, hT, hTx⟩ := hyU
  exact ⟨T, hT, hTx⟩

/-- **Lipschitz transitivity from the local estimate** (the proof, Lemma A1.2, last sentence):
`Λ' = max(C, 2 / r₀)`. -/
theorem lipschitz_transitive_of_local (hdim : 1 < Module.rank ℝ E)
    (G : Subgroup (E ≃ₗᵢ[ℝ] E)) {r₀ C : ℝ} (hr₀ : 0 < r₀)
    (hloc : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ‖y - x‖ ≤ r₀ →
      ∃ T ∈ G, T x = y ∧ ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ C * ‖y - x‖)
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ T ∈ G, T x = y ∧
      ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ max C (2 / r₀) * ‖x - y‖ := by
  rw [norm_sub_rev x y]
  by_cases hxy : ‖y - x‖ ≤ r₀
  · obtain ⟨T, hT, hTx, hTn⟩ := hloc x y hx hy hxy
    exact ⟨T, hT, hTx, hTn.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  · push Not at hxy
    obtain ⟨T, hT, hTx⟩ := orbit_eq_univ_of_local hdim G hr₀
      (fun a b ha hb hab => (hloc a b ha hb hab.le).imp fun T hT => ⟨hT.1, hT.2.1⟩) x y hx hy
    refine ⟨T, hT, hTx, ?_⟩
    have hT1 : ‖(T : E →L[ℝ] E)‖ ≤ 1 := T.toLinearIsometry.norm_toContinuousLinearMap_le
    have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h2 : ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    have h3 : 2 ≤ 2 / r₀ * ‖y - x‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr₀]
      linarith
    exact h2.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

end LocalToGlobal

end MicrotransitiveBanachSpacesAreHilbert.Problem15

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Defs
public import MicrotransitiveBanachSpacesAreHilbert.StatementDefs
public import Mathlib.Analysis.Convex.Uniform

/-!
# The modulus of convexity

`modulusOfConvexity E ε = inf {1 - ‖(a + b) / 2‖ : ‖a‖ ≤ 1, ‖b‖ ≤ 1, ε ≤ ‖a - b‖}`
(the classical Clarkson modulus of convexity on the closed unit ball).

* `modulusOfConvexity_ineq`: `‖(a + b) / 2‖ ≤ 1 - δ_E ‖a - b‖` on the closed unit ball.
* `modulusOfConvexity_monotoneOn`: monotone on `[0, 2]` (nontrivial `E`).
* `modulusOfConvexity_pos`: positive on `(0, 2]` for a nontrivial uniformly convex space.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_half_add_le_one {a b : E} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(1 / 2 : ℝ) • (a + b)‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := norm_add_le a b
  linarith

theorem modulusOfConvexity_bddBelow (ε : ℝ) :
    BddBelow {r : ℝ | ∃ a b : E, ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ε ≤ ‖a - b‖ ∧
      r = 1 - ‖(1 / 2 : ℝ) • (a + b)‖} := by
  refine ⟨0, ?_⟩
  rintro r ⟨a, b, ha, hb, -, rfl⟩
  linarith [norm_half_add_le_one ha hb]

/-- The defining inequality: `‖(a + b) / 2‖ ≤ 1 - δ_E ‖a - b‖` on the closed unit ball. -/
theorem modulusOfConvexity_ineq (a b : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(1 / 2 : ℝ) • (a + b)‖ ≤ 1 - modulusOfConvexity E ‖a - b‖ := by
  have := csInf_le (modulusOfConvexity_bddBelow (E := E) ‖a - b‖) ⟨a, b, ha, hb, le_rfl, rfl⟩
  unfold modulusOfConvexity
  linarith

theorem modulusOfConvexity_nonempty [Nontrivial E] {ε : ℝ} (hε : ε ≤ 2) :
    {r : ℝ | ∃ a b : E, ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ε ≤ ‖a - b‖ ∧
      r = 1 - ‖(1 / 2 : ℝ) • (a + b)‖}.Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u := ‖x‖⁻¹ • x with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hxn.ne']
  have h2 : ‖u - -u‖ = 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ u, norm_smul, hu1]; norm_num
  exact ⟨_, u, -u, hu1.le, by rw [norm_neg, hu1], by rw [h2]; exact hε, rfl⟩

/-- `δ_E` is monotone on `[0, 2]` (nontrivial `E`). -/
theorem modulusOfConvexity_monotoneOn [Nontrivial E] :
    MonotoneOn (modulusOfConvexity E) (Set.Icc 0 2) := by
  intro a _ b hb hab
  refine csInf_le_csInf (modulusOfConvexity_bddBelow a) (modulusOfConvexity_nonempty hb.2) ?_
  rintro r ⟨u, v, hu, hv, huv, rfl⟩
  exact ⟨u, v, hu, hv, hab.trans huv, rfl⟩

/-- `δ_E` is positive on `(0, 2]` for a nontrivial uniformly convex space. -/
theorem modulusOfConvexity_pos [Nontrivial E] [UniformConvexSpace E] {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 2) : 0 < modulusOfConvexity E ε := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε
  have : δ₀ / 2 ≤ modulusOfConvexity E ε := by
    refine le_csInf (modulusOfConvexity_nonempty hε2) ?_
    rintro r ⟨a, b, ha, hb, hab, rfl⟩
    have h1 := h ha hb hab
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  linarith

end MicrotransitiveBanachSpacesAreHilbert

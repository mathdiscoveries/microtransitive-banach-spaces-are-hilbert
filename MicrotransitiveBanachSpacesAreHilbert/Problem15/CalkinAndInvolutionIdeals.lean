/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.IsotropySplit

/-!
# Part II: Commuting Lifts for an Isometric Involution and Involution Ideals

The case `H = {1, g}` of the proof, Lemma A2.1, for an isometric involution `g`: the invariant
mean is the two-point average, so the commuting projection is explicit,
`E(S) = (S + g S g) / 2`, and needs neither a mean nor reflexivity nor smoothness.

* `invAvg g S = (S + g S g) / 2` and `invOdd g S = (S - g S g) / 2`, with `S = E(S) + O(S)`.
* `invAvg_comm`: `g E(S) = E(S) g`; `invOdd_anticomm`: `g O(S) = -O(S) g`.
* `norm_invAvg_le`, `norm_invOdd_le`: both are contractions on `L(X)`.
* `invAvg_eq_self`: `E(S) = S` when `S` commutes with `g`.
* `invAvg_apply_of_fix`: `E(S) x = S x` when `x` and `S x` are fixed by `g`.
* `isStateSkewHermitian_invAvg`: `E` preserves zero numerical range (states are pulled back
  along the isometry `g`, so no smoothness is used).
* `isExpSkewHermitian_invAvg`: `E` maps `Z(X)` into `Z(X)`, consuming `LumerSkewHermitian`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

universe u

section InvolutionAverage

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The two-point average `E(S) = (S + g S g) / 2` for the group `{1, g}`. -/
noncomputable def invAvg (g : X ≃ₗᵢ[ℝ] X) (S : X →L[ℝ] X) : X →L[ℝ] X :=
  (1 / 2 : ℝ) • (S + (g : X →L[ℝ] X) * S * (g : X →L[ℝ] X))

/-- The odd part `O(S) = (S - g S g) / 2`. -/
noncomputable def invOdd (g : X ≃ₗᵢ[ℝ] X) (S : X →L[ℝ] X) : X →L[ℝ] X :=
  (1 / 2 : ℝ) • (S - (g : X →L[ℝ] X) * S * (g : X →L[ℝ] X))

variable {g : X ≃ₗᵢ[ℝ] X}

/-- An involution `g` (`g (g x) = x`) satisfies `g * g = 1` in `L(X)`. -/
theorem invol_mul_self (hg : ∀ x, g (g x) = x) :
    (g : X →L[ℝ] X) * (g : X →L[ℝ] X) = 1 := by
  ext x; exact hg x

theorem invAvg_add_invOdd (g : X ≃ₗᵢ[ℝ] X) (S : X →L[ℝ] X) : invAvg g S + invOdd g S = S := by
  unfold invAvg invOdd
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ S, smul_smul]
  norm_num

theorem invAvg_comm (hg : ∀ x, g (g x) = x) (S : X →L[ℝ] X) :
    (g : X →L[ℝ] X) * invAvg g S = invAvg g S * (g : X →L[ℝ] X) := by
  have hgg := invol_mul_self hg
  unfold invAvg
  have e1 : (g : X →L[ℝ] X) * (S + (g : X →L[ℝ] X) * S * (g : X →L[ℝ] X)) =
      (g : X →L[ℝ] X) * S + S * (g : X →L[ℝ] X) := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, hgg, one_mul]
  have e2 : (S + (g : X →L[ℝ] X) * S * (g : X →L[ℝ] X)) * (g : X →L[ℝ] X) =
      S * (g : X →L[ℝ] X) + (g : X →L[ℝ] X) * S := by
    rw [add_mul, mul_assoc ((g : X →L[ℝ] X) * S), hgg, mul_one]
  rw [mul_smul_comm, smul_mul_assoc, e1, e2, add_comm]

theorem invOdd_anticomm (hg : ∀ x, g (g x) = x) (S : X →L[ℝ] X) :
    (g : X →L[ℝ] X) * invOdd g S = -(invOdd g S * (g : X →L[ℝ] X)) := by
  have hgg := invol_mul_self hg
  unfold invOdd
  have e1 : (g : X →L[ℝ] X) * (S - (g : X →L[ℝ] X) * S * (g : X →L[ℝ] X)) =
      (g : X →L[ℝ] X) * S - S * (g : X →L[ℝ] X) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hgg, one_mul]
  have e2 : (S - (g : X →L[ℝ] X) * S * (g : X →L[ℝ] X)) * (g : X →L[ℝ] X) =
      S * (g : X →L[ℝ] X) - (g : X →L[ℝ] X) * S := by
    rw [sub_mul, mul_assoc ((g : X →L[ℝ] X) * S), hgg, mul_one]
  rw [mul_smul_comm, smul_mul_assoc, e1, e2, ← smul_neg, neg_sub]

theorem norm_invAvg_le (S : X →L[ℝ] X) : ‖invAvg g S‖ ≤ ‖S‖ := by
  unfold invAvg
  have hg : ‖(g : X →L[ℝ] X)‖ ≤ 1 := g.toLinearIsometry.norm_toContinuousLinearMap_le
  have h1 : ‖(g : X →L[ℝ] X) * S * (g : X →L[ℝ] X)‖ ≤ ‖S‖ :=
    calc ‖(g : X →L[ℝ] X) * S * (g : X →L[ℝ] X)‖
        ≤ ‖(g : X →L[ℝ] X)‖ * ‖S‖ * ‖(g : X →L[ℝ] X)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖S‖ * 1 := by gcongr
      _ = ‖S‖ := by ring
  rw [norm_smul]
  calc ‖(1 / 2 : ℝ)‖ * ‖S + (g : X →L[ℝ] X) * S * (g : X →L[ℝ] X)‖
      ≤ (1 / 2) * (‖S‖ + ‖S‖) := by
        rw [Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (by norm_num)
    _ = ‖S‖ := by ring

theorem norm_invOdd_le (S : X →L[ℝ] X) : ‖invOdd g S‖ ≤ ‖S‖ := by
  unfold invOdd
  have hg : ‖(g : X →L[ℝ] X)‖ ≤ 1 := g.toLinearIsometry.norm_toContinuousLinearMap_le
  have h1 : ‖(g : X →L[ℝ] X) * S * (g : X →L[ℝ] X)‖ ≤ ‖S‖ :=
    calc ‖(g : X →L[ℝ] X) * S * (g : X →L[ℝ] X)‖
        ≤ ‖(g : X →L[ℝ] X)‖ * ‖S‖ * ‖(g : X →L[ℝ] X)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖S‖ * 1 := by gcongr
      _ = ‖S‖ := by ring
  rw [norm_smul]
  calc ‖(1 / 2 : ℝ)‖ * ‖S - (g : X →L[ℝ] X) * S * (g : X →L[ℝ] X)‖
      ≤ (1 / 2) * (‖S‖ + ‖S‖) := by
        rw [Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (by norm_num)
    _ = ‖S‖ := by ring

/-- `E` is the identity on the commutant of `g`. -/
theorem invAvg_eq_self (hg : ∀ x, g (g x) = x) {S : X →L[ℝ] X}
    (hS : (g : X →L[ℝ] X) * S = S * (g : X →L[ℝ] X)) : invAvg g S = S := by
  have hgg := invol_mul_self hg
  unfold invAvg
  rw [hS, mul_assoc, hgg, mul_one, ← two_smul ℝ S, smul_smul]
  norm_num

/-- `E(S) x = S x` whenever `x` and `S x` are fixed by `g`. -/
theorem invAvg_apply_of_fix {S : X →L[ℝ] X} {x : X} (hx : g x = x) (hSx : g (S x) = S x) :
    invAvg g S x = S x := by
  unfold invAvg
  change (1 / 2 : ℝ) • (S x + g (S (g x))) = S x
  rw [hx, hSx, ← two_smul ℝ (S x), smul_smul]
  norm_num

/-- `E` preserves zero numerical range: a state `f` at `y` pulls back along the isometry `g`
to the state `f ∘ g` at `g y`. -/
theorem isStateSkewHermitian_invAvg (hg : ∀ x, g (g x) = x) {S : X →L[ℝ] X}
    (hS : IsStateSkewHermitian S) : IsStateSkewHermitian (invAvg g S) := by
  intro y f hy hf hfy
  have hgy : ‖g y‖ = 1 := by rw [g.norm_map]; exact hy
  let f' : StrongDual ℝ X := f.comp (g : X →L[ℝ] X)
  have hf' : ‖f'‖ ≤ 1 := by
    calc ‖f'‖ ≤ ‖f‖ * ‖(g : X →L[ℝ] X)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul hf g.toLinearIsometry.norm_toContinuousLinearMap_le
          (norm_nonneg _) zero_le_one
      _ = 1 := by ring
  have hf'y : f' (g y) = 1 := by
    change f (g (g y)) = 1
    rw [hg]; exact hfy
  have h1 : f (S y) = 0 := hS y f hy hf hfy
  have h2 : f' (S (g y)) = 0 := hS (g y) f' hgy hf' hf'y
  unfold invAvg
  change f ((1 / 2 : ℝ) • (S y + g (S (g y)))) = 0
  rw [map_smul, map_add, h1]
  change (1 / 2 : ℝ) • (0 + f' (S (g y))) = 0
  rw [h2, add_zero, smul_zero]

/-- `E` maps `Z(X)` into `Z(X)` (the proof, Lemma A2.1, "by Lumer's theorem"). -/
theorem isExpSkewHermitian_invAvg [CompleteSpace X] (hLumer : LumerSkewHermitian.{u})
    (hg : ∀ x, g (g x) = x) {S : X →L[ℝ] X} (hS : IsExpSkewHermitian S) :
    IsExpSkewHermitian (invAvg g S) := by
  refine hLumer X _ (isStateSkewHermitian_invAvg hg ?_)
  intro y f hy hf hfy
  exact exp_skew_state_zero hS hy hf hfy

end InvolutionAverage

end MicrotransitiveBanachSpacesAreHilbert.Problem15

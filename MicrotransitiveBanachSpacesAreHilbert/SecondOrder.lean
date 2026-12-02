/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Defs

/-!
# L1: isometries near the identity are skew-Hermitian to second order

For a surjective linear isometry `T` with `‖T - I‖ ≤ ε` and a state `(x, f)`
(`‖x‖ = 1`, `‖f‖ ≤ 1`, `f x = 1`):

  `-ε ^ 2 ≤ f (T x - x) ≤ 0`.

Proof: `f (T x) ≤ 1` and `f (T⁻¹ x) ≤ 1`, and `T + T⁻¹ - 2 = (T - I)² T⁻¹`, so
`f (T x) + f (T⁻¹ x) - 2 ≥ -‖T - I‖² ≥ -ε²`.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The identity `T + T⁻¹ - 2 = (T - I)² T⁻¹`, evaluated at `x`. -/
theorem sub_id_sq_symm_apply (T : E ≃ₗᵢ[ℝ] E) (x : E) :
    ((T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E)
        (((T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) (T.symm x)) =
      T x - (2 : ℝ) • x + T.symm x := by
  simp only [sub_apply, ContinuousLinearMap.id_apply,
    LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.apply_symm_apply, map_sub]
  rw [two_smul]
  abel

/-- A functional of norm at most one is at most one on the closed unit ball. -/
theorem apply_le_one_of_norm_le {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) {z : E}
    (hz : ‖z‖ ≤ 1) : f z ≤ 1 := by
  calc f z ≤ |f z| := le_abs_self _
    _ = ‖f z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
    _ ≤ 1 * 1 := mul_le_mul hf hz (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **L1.** A surjective linear isometry within `ε` of the identity moves every state by at
most `ε ^ 2`, and never upward: `-ε ^ 2 ≤ f (T x - x) ≤ 0`. -/
theorem state_apply_isometry_sub_mem_Icc (T : E ≃ₗᵢ[ℝ] E) {ε : ℝ}
    (hT : ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ ε)
    {x : E} (hx : ‖x‖ = 1) {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (hfx : f x = 1) :
    -ε ^ 2 ≤ f (T x - x) ∧ f (T x - x) ≤ 0 := by
  set A : E →L[ℝ] E := (T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E with hA
  have hTx : f (T x) ≤ 1 := apply_le_one_of_norm_le hf (by rw [T.norm_map, hx])
  have hTsx : f (T.symm x) ≤ 1 :=
    apply_le_one_of_norm_le hf (by rw [T.symm.norm_map, hx])
  -- `‖f (A (A (T⁻¹ x)))‖ ≤ ε ^ 2`
  have hbound : ‖f (A (A (T.symm x)))‖ ≤ ε ^ 2 := by
    have hA0 : 0 ≤ ‖A‖ := norm_nonneg _
    calc ‖f (A (A (T.symm x)))‖ ≤ ‖f‖ * ‖A (A (T.symm x))‖ := f.le_opNorm _
      _ ≤ 1 * (‖A‖ * (‖A‖ * ‖T.symm x‖)) := by
          refine mul_le_mul hf ?_ (norm_nonneg _) zero_le_one
          calc ‖A (A (T.symm x))‖ ≤ ‖A‖ * ‖A (T.symm x)‖ := A.le_opNorm _
            _ ≤ ‖A‖ * (‖A‖ * ‖T.symm x‖) :=
                mul_le_mul_of_nonneg_left (A.le_opNorm _) hA0
      _ = ‖A‖ ^ 2 := by rw [T.symm.norm_map, hx]; ring
      _ ≤ ε ^ 2 := pow_le_pow_left₀ hA0 hT 2
  have hid : f (A (A (T.symm x))) = f (T x) - 2 + f (T.symm x) := by
    rw [hA, sub_id_sq_symm_apply, map_add, map_sub, map_smul, hfx, smul_eq_mul, mul_one]
  have hlow : -ε ^ 2 ≤ f (A (A (T.symm x))) := by
    have := neg_abs_le (f (A (A (T.symm x))))
    rw [← Real.norm_eq_abs] at this
    linarith
  rw [map_sub, hfx]
  constructor <;> linarith

/-- **L1**, applied to an isometry with `‖T - I‖ < ε`: the same two-sided bound. -/
theorem state_apply_isometry_sub_mem_Icc_of_lt (T : E ≃ₗᵢ[ℝ] E) {ε : ℝ}
    (hT : ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ < ε)
    {x : E} (hx : ‖x‖ = 1) {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (hfx : f x = 1) :
    -ε ^ 2 ≤ f (T x - x) ∧ f (T x - x) ≤ 0 :=
  state_apply_isometry_sub_mem_Icc T hT.le hx hf hfx

end MicrotransitiveBanachSpacesAreHilbert

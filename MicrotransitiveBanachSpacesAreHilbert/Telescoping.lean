/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Defs
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Order.Monotone.Basic

/-!
# X1: telescoping lower bound on the duality map; X2(a) bi-Lipschitz bounds

Setting: a real normed space `E`, a contraction `T : E →L[ℝ] E` (`‖T‖ ≤ 1`), a unit vector
`x` with `y := T x` a unit vector, and norming functionals `jx`, `jy` of `x`, `y`
(`‖j‖ ≤ 1`, `j x = 1`). Smoothness at `x` enters only as uniqueness of the norming
functional at `x`. The modulus of convexity is a hypothesis, not a definition: a function
`δ : ℝ → ℝ`, monotone on `[0, 2]`, with `‖(u + v) / 2‖ ≤ 1 - δ ‖u - v‖` on the unit ball.

* X1a: `jy ∘ T = jx` and `‖jx ∘ T - jx‖ ≤ η`, where `η = ‖jy - jx‖`.
* X1b: `‖jx ∘ T ^ m - jx‖ ≤ m η`, `1 - m η ≤ jx (T ^ m x)`, `δ ‖T ^ m x - x‖ ≤ m η / 2`.
* X1c: `m d (1 - (m - 1) ε / 2) ≤ ‖T ^ m x - x‖`, `d = ‖y - x‖`, `‖T - I‖ ≤ ε`.
* X1: for `0 < ε ≤ 1`, `2 ε δ (d / (4 ε)) ≤ η`.
* X2(a) lower: if `‖T - I‖ ≤ Λ d` and `d ≤ 1 / Λ` (`Λ > 0`), then `2 δ (1 / (4Λ)) d ≤ η`.
* X2(a) upper: for a surjective isometry `T` with `T x = y` and uniqueness at `y`,
  `‖jy - jx‖ ≤ ‖T - I‖`.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Elementary bounds -/

/-- A functional of norm at most one is bounded by the norm. -/
theorem apply_le_norm_of_norm_le_one {f : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (z : E) :
    f z ≤ ‖z‖ := by
  calc f z ≤ |f z| := le_abs_self _
    _ = ‖f z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ = ‖z‖ := one_mul _

/-- Powers of a contraction are contractions, pointwise. -/
theorem norm_pow_apply_le {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) (m : ℕ) (z : E) :
    ‖(T ^ m) z‖ ≤ ‖z‖ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    calc ‖T ((T ^ k) z)‖ ≤ ‖T‖ * ‖(T ^ k) z‖ := T.le_opNorm _
      _ ≤ 1 * ‖z‖ := mul_le_mul hT ih (norm_nonneg _) zero_le_one
      _ = ‖z‖ := one_mul _

/-- `‖T ^ k z - z‖ ≤ k ε ‖z‖` for a contraction with `‖T - I‖ ≤ ε`. -/
theorem norm_pow_apply_sub_le {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) {ε : ℝ}
    (hε : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ ε) (k : ℕ) (z : E) :
    ‖(T ^ k) z - z‖ ≤ k * ε * ‖z‖ := by
  have h1 : ‖T z - z‖ ≤ ε * ‖z‖ := by
    calc ‖T z - z‖ = ‖(T - ContinuousLinearMap.id ℝ E) z‖ := rfl
      _ ≤ ‖T - ContinuousLinearMap.id ℝ E‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right hε (norm_nonneg _)
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (T ^ (k + 1)) z - z = (T ^ k) (T z - z) + ((T ^ k) z - z) := by
      rw [pow_succ, mul_apply_eq_comp, map_sub]
      abel
    rw [hsplit]
    calc ‖(T ^ k) (T z - z) + ((T ^ k) z - z)‖
        ≤ ‖(T ^ k) (T z - z)‖ + ‖(T ^ k) z - z‖ := norm_add_le _ _
      _ ≤ ε * ‖z‖ + k * ε * ‖z‖ := add_le_add ((norm_pow_apply_le hT k _).trans h1) ih
      _ = ((k + 1 : ℕ) : ℝ) * ε * ‖z‖ := by push_cast; ring

/-! ### X1a -/

/-- **X1a.** `jy ∘ T` norms `x`, hence equals `jx` by uniqueness at `x`. -/
theorem comp_eq_of_unique {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) {x y : E} (hy : T x = y)
    {jx jy : StrongDual ℝ E} (hjy : ‖jy‖ ≤ 1) (hjyy : jy y = 1)
    (huniq : ∀ f₁ f₂ : StrongDual ℝ E, (‖f₁‖ ≤ 1 ∧ f₁ x = 1) → (‖f₂‖ ≤ 1 ∧ f₂ x = 1) →
      f₁ = f₂)
    (hjx : ‖jx‖ ≤ 1) (hjxx : jx x = 1) :
    jy.comp T = jx := by
  refine huniq _ _ ⟨?_, ?_⟩ ⟨hjx, hjxx⟩
  · calc ‖jy.comp T‖ ≤ ‖jy‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul hjy hT (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · rw [ContinuousLinearMap.comp_apply, hy, hjyy]

/-- **X1a.** `‖jx ∘ T - jx‖ ≤ ‖jy - jx‖`. -/
theorem norm_comp_sub_le {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) {x y : E} (hy : T x = y)
    {jx jy : StrongDual ℝ E} (hjy : ‖jy‖ ≤ 1) (hjyy : jy y = 1)
    (huniq : ∀ f₁ f₂ : StrongDual ℝ E, (‖f₁‖ ≤ 1 ∧ f₁ x = 1) → (‖f₂‖ ≤ 1 ∧ f₂ x = 1) →
      f₁ = f₂)
    (hjx : ‖jx‖ ≤ 1) (hjxx : jx x = 1) :
    ‖jx.comp T - jx‖ ≤ ‖jy - jx‖ := by
  have hc := comp_eq_of_unique hT hy hjy hjyy huniq hjx hjxx
  have : jx.comp T - jx = (jx - jy).comp T := by
    conv_lhs => rw [← hc]
    rw [ContinuousLinearMap.sub_comp, hc]
  rw [this]
  calc ‖(jx - jy).comp T‖ ≤ ‖jx - jy‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖jx - jy‖ * 1 := mul_le_mul_of_nonneg_left hT (norm_nonneg _)
    _ = ‖jy - jx‖ := by rw [mul_one, norm_sub_rev]

/-! ### X1b -/

/-- **X1b (telescoping).** `‖jx ∘ T ^ m - jx‖ ≤ m ‖jx ∘ T - jx‖`. -/
theorem norm_comp_pow_sub_le {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) (jx : StrongDual ℝ E)
    (m : ℕ) : ‖jx.comp (T ^ m) - jx‖ ≤ m * ‖jx.comp T - jx‖ := by
  induction m with
  | zero =>
    have : jx.comp (T ^ 0) - jx = 0 := by
      rw [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, sub_self]
    rw [this, norm_zero]; simp
  | succ k ih =>
    have hsplit : jx.comp (T ^ (k + 1)) - jx =
        (jx.comp (T ^ k) - jx).comp T + (jx.comp T - jx) := by
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.comp_assoc]
      abel
    rw [hsplit]
    calc ‖(jx.comp (T ^ k) - jx).comp T + (jx.comp T - jx)‖
        ≤ ‖(jx.comp (T ^ k) - jx).comp T‖ + ‖jx.comp T - jx‖ := norm_add_le _ _
      _ ≤ ‖jx.comp (T ^ k) - jx‖ * ‖T‖ + ‖jx.comp T - jx‖ :=
          add_le_add_left (ContinuousLinearMap.opNorm_comp_le _ _) _
      _ ≤ k * ‖jx.comp T - jx‖ * 1 + ‖jx.comp T - jx‖ :=
          add_le_add_left (mul_le_mul ih hT (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))) _
      _ = ((k + 1 : ℕ) : ℝ) * ‖jx.comp T - jx‖ := by push_cast; ring

/-- **X1b.** `‖jx ∘ T ^ m - jx‖ ≤ m η`, with `η = ‖jy - jx‖`. -/
theorem norm_comp_pow_sub_le_mul {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) {x y : E} (hy : T x = y)
    {jx jy : StrongDual ℝ E} (hjy : ‖jy‖ ≤ 1) (hjyy : jy y = 1)
    (huniq : ∀ f₁ f₂ : StrongDual ℝ E, (‖f₁‖ ≤ 1 ∧ f₁ x = 1) → (‖f₂‖ ≤ 1 ∧ f₂ x = 1) →
      f₁ = f₂)
    (hjx : ‖jx‖ ≤ 1) (hjxx : jx x = 1) (m : ℕ) :
    ‖jx.comp (T ^ m) - jx‖ ≤ m * ‖jy - jx‖ :=
  (norm_comp_pow_sub_le hT jx m).trans
    (mul_le_mul_of_nonneg_left (norm_comp_sub_le hT hy hjy hjyy huniq hjx hjxx)
      (Nat.cast_nonneg _))

/-- **X1b.** `1 - m η ≤ jx (T ^ m x)`. -/
theorem one_sub_le_apply_pow {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) {x y : E} (hx : ‖x‖ = 1)
    (hy : T x = y) {jx jy : StrongDual ℝ E} (hjy : ‖jy‖ ≤ 1) (hjyy : jy y = 1)
    (huniq : ∀ f₁ f₂ : StrongDual ℝ E, (‖f₁‖ ≤ 1 ∧ f₁ x = 1) → (‖f₂‖ ≤ 1 ∧ f₂ x = 1) →
      f₁ = f₂)
    (hjx : ‖jx‖ ≤ 1) (hjxx : jx x = 1) (m : ℕ) :
    1 - m * ‖jy - jx‖ ≤ jx ((T ^ m) x) := by
  have hm := norm_comp_pow_sub_le_mul hT hy hjy hjyy huniq hjx hjxx m
  have hle : ‖(jx.comp (T ^ m) - jx) x‖ ≤ m * ‖jy - jx‖ := by
    calc ‖(jx.comp (T ^ m) - jx) x‖ ≤ ‖jx.comp (T ^ m) - jx‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖jx.comp (T ^ m) - jx‖ := by rw [hx, mul_one]
      _ ≤ m * ‖jy - jx‖ := hm
  have hval : (jx.comp (T ^ m) - jx) x = jx ((T ^ m) x) - 1 := by
    rw [sub_apply, ContinuousLinearMap.comp_apply, hjxx]
  rw [hval, Real.norm_eq_abs] at hle
  linarith [neg_abs_le (jx ((T ^ m) x) - 1)]

/-- **X1b.** `δ ‖T ^ m x - x‖ ≤ m η / 2`. -/
theorem modulus_pow_le {δ : ℝ → ℝ}
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) {x y : E} (hx : ‖x‖ = 1)
    (hy : T x = y) {jx jy : StrongDual ℝ E} (hjy : ‖jy‖ ≤ 1) (hjyy : jy y = 1)
    (huniq : ∀ f₁ f₂ : StrongDual ℝ E, (‖f₁‖ ≤ 1 ∧ f₁ x = 1) → (‖f₂‖ ≤ 1 ∧ f₂ x = 1) →
      f₁ = f₂)
    (hjx : ‖jx‖ ≤ 1) (hjxx : jx x = 1) (m : ℕ) :
    δ ‖(T ^ m) x - x‖ ≤ m * ‖jy - jx‖ / 2 := by
  have hTm : ‖(T ^ m) x‖ ≤ 1 := (norm_pow_apply_le hT m x).trans hx.le
  have hconv := hδ ((T ^ m) x) x hTm hx.le
  have hlow := one_sub_le_apply_pow hT hx hy hjy hjyy huniq hjx hjxx m
  have hmid : jx ((1 / 2 : ℝ) • ((T ^ m) x + x)) ≤ ‖(1 / 2 : ℝ) • ((T ^ m) x + x)‖ :=
    apply_le_norm_of_norm_le_one hjx _
  rw [map_smul, map_add, hjxx, smul_eq_mul] at hmid
  linarith

/-! ### X1c -/

/-- Second-order remainder: `‖T ^ m x - x - m (T x - x)‖ ≤ (m (m - 1) / 2) ε ‖T x - x‖`. -/
theorem norm_pow_sub_sub_smul_le {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) {ε : ℝ}
    (hε : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ ε) (x : E) (m : ℕ) :
    ‖(T ^ m) x - x - (m : ℝ) • (T x - x)‖ ≤ (m * (m - 1) / 2) * ε * ‖T x - x‖ := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : (T ^ (k + 1)) x - x - ((k + 1 : ℕ) : ℝ) • (T x - x) =
        ((T ^ k) x - x - (k : ℝ) • (T x - x)) + ((T ^ k) (T x - x) - (T x - x)) := by
      rw [pow_succ, mul_apply_eq_comp, map_sub, Nat.cast_succ, add_smul,
        one_smul]
      abel
    rw [hsplit]
    calc ‖((T ^ k) x - x - (k : ℝ) • (T x - x)) + ((T ^ k) (T x - x) - (T x - x))‖
        ≤ ‖(T ^ k) x - x - (k : ℝ) • (T x - x)‖ + ‖(T ^ k) (T x - x) - (T x - x)‖ :=
          norm_add_le _ _
      _ ≤ (k * (k - 1) / 2) * ε * ‖T x - x‖ + k * ε * ‖T x - x‖ :=
          add_le_add ih (norm_pow_apply_sub_le hT hε k _)
      _ = (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * ε * ‖T x - x‖ := by
          push_cast; ring

/-- **X1c.** `m d (1 - (m - 1) ε / 2) ≤ ‖T ^ m x - x‖`, where `d = ‖T x - x‖`. -/
theorem lower_bound_norm_pow_sub {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) {ε : ℝ}
    (hε : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ ε) (x : E) (m : ℕ) :
    m * ‖T x - x‖ * (1 - (m - 1) * ε / 2) ≤ ‖(T ^ m) x - x‖ := by
  have hrem := norm_pow_sub_sub_smul_le hT hε x m
  have htri : ‖(m : ℝ) • (T x - x)‖ ≤
      ‖(T ^ m) x - x‖ + ‖(T ^ m) x - x - (m : ℝ) • (T x - x)‖ := by
    have := norm_sub_le ((T ^ m) x - x) ((T ^ m) x - x - (m : ℝ) • (T x - x))
    simpa using this
  rw [norm_smul, Real.norm_natCast] at htri
  nlinarith

/-! ### X1 -/

/-- Choice of `m = ⌊1 / ε⌋₊` for `0 < ε ≤ 1`: `1 ≤ m`, `m ε ≤ 1`, `1 ≤ 2 m ε`. -/
theorem floor_inv_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ (⌊1 / ε⌋₊ : ℝ) ∧ (⌊1 / ε⌋₊ : ℝ) * ε ≤ 1 ∧ 1 ≤ 2 * (⌊1 / ε⌋₊ : ℝ) * ε := by
  have hinv : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hfl : (⌊1 / ε⌋₊ : ℝ) ≤ 1 / ε := Nat.floor_le (by positivity)
  have hlt : 1 / ε < (⌊1 / ε⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : 1 ≤ (⌊1 / ε⌋₊ : ℝ) := by
    have : (1 : ℝ) ≤ ⌊1 / ε⌋₊ := by
      exact_mod_cast Nat.le_floor (by exact_mod_cast hinv)
    exact this
  have hmε : (⌊1 / ε⌋₊ : ℝ) * ε ≤ 1 := by
    calc (⌊1 / ε⌋₊ : ℝ) * ε ≤ 1 / ε * ε := mul_le_mul_of_nonneg_right hfl hε0.le
      _ = 1 := by field_simp
  have hlt' : 1 < ((⌊1 / ε⌋₊ : ℝ) + 1) * ε := by
    calc (1 : ℝ) = 1 / ε * ε := by field_simp
      _ < ((⌊1 / ε⌋₊ : ℝ) + 1) * ε := mul_lt_mul_of_pos_right hlt hε0
  refine ⟨h1, hmε, ?_⟩
  nlinarith

/-- **X1 (master telescoping inequality).** Let `T` be a contraction with `‖T - I‖ ≤ ε`,
`0 < ε ≤ 1`, `x` a unit vector, `y = T x`, `jx`, `jy` norming functionals of
`x`, `y`, and suppose the norming functional at `x` is unique. If `δ` is monotone on
`[0, 2]` and satisfies the modulus-of-convexity inequality on the unit ball, then
`2 ε δ (‖y - x‖ / (4 ε)) ≤ ‖jy - jx‖`. -/
theorem two_mul_modulus_le_norm_sub {δ : ℝ → ℝ} (hδm : MonotoneOn δ (Set.Icc 0 2))
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hε : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ ε)
    {x y : E} (hx : ‖x‖ = 1) (hy : T x = y)
    {jx jy : StrongDual ℝ E} (hjx : ‖jx‖ ≤ 1) (hjxx : jx x = 1)
    (hjy : ‖jy‖ ≤ 1) (hjyy : jy y = 1)
    (huniq : ∀ f₁ f₂ : StrongDual ℝ E, (‖f₁‖ ≤ 1 ∧ f₁ x = 1) → (‖f₂‖ ≤ 1 ∧ f₂ x = 1) →
      f₁ = f₂) :
    2 * ε * δ (‖y - x‖ / (4 * ε)) ≤ ‖jy - jx‖ := by
  set m := ⌊1 / ε⌋₊ with hm
  obtain ⟨hm1, hmε, h2mε⟩ := floor_inv_bounds hε0 hε1
  rw [← hm] at hm1 hmε h2mε
  set d := ‖y - x‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  -- X1c with this `m`: `d / (4 ε) ≤ ‖T ^ m x - x‖`
  have hc := lower_bound_norm_pow_sub hT hε x m
  rw [hy, ← hd] at hc
  have hfac : 1 / 2 ≤ 1 - ((m : ℝ) - 1) * ε / 2 := by nlinarith
  have hstep : d / (4 * ε) ≤ ‖(T ^ m) x - x‖ := by
    have h1 : (m : ℝ) * d * (1 / 2) ≤ ‖(T ^ m) x - x‖ :=
      le_trans (mul_le_mul_of_nonneg_left hfac (mul_nonneg (by positivity) hd0)) hc
    have h2 : d / (4 * ε) ≤ (m : ℝ) * d * (1 / 2) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    exact h2.trans h1
  -- both arguments of `δ` lie in `[0, 2]`
  have hTm : ‖(T ^ m) x‖ ≤ 1 := (norm_pow_apply_le hT m x).trans hx.le
  have hle2 : ‖(T ^ m) x - x‖ ≤ 2 := by
    calc ‖(T ^ m) x - x‖ ≤ ‖(T ^ m) x‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hTm hx.le
      _ = 2 := by norm_num
  have hlo : 0 ≤ d / (4 * ε) := by positivity
  have hmono : δ (d / (4 * ε)) ≤ δ ‖(T ^ m) x - x‖ :=
    hδm ⟨hlo, hstep.trans hle2⟩ ⟨norm_nonneg _, hle2⟩ hstep
  -- X1b with this `m`
  have hb := modulus_pow_le hδ hT hx hy hjy hjyy huniq hjx hjxx m
  have hη : 0 ≤ ‖jy - jx‖ := norm_nonneg _
  have key : δ (d / (4 * ε)) ≤ m * ‖jy - jx‖ / 2 := hmono.trans hb
  calc 2 * ε * δ (d / (4 * ε)) ≤ 2 * ε * (m * ‖jy - jx‖ / 2) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = (m * ε) * ‖jy - jx‖ := by ring
    _ ≤ 1 * ‖jy - jx‖ := mul_le_mul_of_nonneg_right hmε hη
    _ = ‖jy - jx‖ := one_mul _

/-! ### X2(a) -/

/-- **X2(a), lower half.** Under the hypotheses of X1 (with `ε = ‖T - I‖`), if moreover
`‖T - I‖ ≤ Λ ‖y - x‖` and `‖y - x‖ ≤ 1 / Λ` for some `Λ > 0`, then
`2 δ (1 / (4Λ)) ‖y - x‖ ≤ ‖jy - jx‖`. -/
theorem two_mul_modulus_mul_le_norm_sub {δ : ℝ → ℝ} (hδm : MonotoneOn δ (Set.Icc 0 2))
    (hδ : ∀ u v : E, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖(1 / 2 : ℝ) • (u + v)‖ ≤ 1 - δ ‖u - v‖)
    {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) {Λ : ℝ} (hΛ : 0 < Λ)
    {x y : E} (hx : ‖x‖ = 1) (hy : T x = y)
    (hTΛ : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ Λ * ‖y - x‖) (hdΛ : ‖y - x‖ ≤ 1 / Λ)
    {jx jy : StrongDual ℝ E} (hjx : ‖jx‖ ≤ 1) (hjxx : jx x = 1)
    (hjy : ‖jy‖ ≤ 1) (hjyy : jy y = 1)
    (huniq : ∀ f₁ f₂ : StrongDual ℝ E, (‖f₁‖ ≤ 1 ∧ f₁ x = 1) → (‖f₂‖ ≤ 1 ∧ f₂ x = 1) →
      f₁ = f₂) :
    2 * δ (1 / (4 * Λ)) * ‖y - x‖ ≤ ‖jy - jx‖ := by
  set d := ‖y - x‖ with hd
  set ε := ‖T - ContinuousLinearMap.id ℝ E‖ with hεdef
  have hη : 0 ≤ ‖jy - jx‖ := norm_nonneg _
  -- `d ≤ ε`
  have hdε : d ≤ ε := by
    have : y - x = (T - ContinuousLinearMap.id ℝ E) x := by
      rw [sub_apply, ContinuousLinearMap.id_apply, hy]
    calc d = ‖(T - ContinuousLinearMap.id ℝ E) x‖ := by rw [hd, this]
      _ ≤ ε * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ε := by rw [hx, mul_one]
  rcases le_or_gt (δ (1 / (4 * Λ))) 0 with hneg | hpos
  · -- a nonpositive modulus value makes the bound trivial
    have : 2 * δ (1 / (4 * Λ)) * d ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)
    linarith
  rcases (norm_nonneg (y - x)).eq_or_lt with hd0 | hd0
  · rw [← hd] at hd0
    rw [← hd0, mul_zero]
    exact hη
  rw [← hd] at hd0
  have hε0 : 0 < ε := hd0.trans_le hdε
  have hε1 : ε ≤ 1 := by
    calc ε ≤ Λ * d := hTΛ
      _ ≤ Λ * (1 / Λ) := mul_le_mul_of_nonneg_left hdΛ hΛ.le
      _ = 1 := by field_simp
  have hX1 := two_mul_modulus_le_norm_sub hδm hδ hT hε0 hε1 le_rfl hx hy
    hjx hjxx hjy hjyy huniq
  rw [← hd] at hX1
  -- `1 / (4Λ) ≤ d / (4ε) ≤ 1 / 4`
  have hlo : 1 / (4 * Λ) ≤ d / (4 * ε) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hhi : d / (4 * ε) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hmono : δ (1 / (4 * Λ)) ≤ δ (d / (4 * ε)) :=
    hδm ⟨by positivity, hlo.trans hhi⟩ ⟨by positivity, hhi⟩ hlo
  calc 2 * δ (1 / (4 * Λ)) * d ≤ 2 * δ (1 / (4 * Λ)) * ε :=
        mul_le_mul_of_nonneg_left hdε (by linarith)
    _ = 2 * ε * δ (1 / (4 * Λ)) := by ring
    _ ≤ 2 * ε * δ (d / (4 * ε)) := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ ≤ ‖jy - jx‖ := hX1

/-- **X2(a), upper half.** For a surjective linear isometry `T` with `T x = y` and norming
functionals `jx`, `jy` of `x`, `y`, uniqueness of the norming functional at `y` gives
`jy = jx ∘ T⁻¹`, hence `‖jy - jx‖ ≤ ‖T - I‖`. -/
theorem norm_sub_le_norm_isometry_sub (T : E ≃ₗᵢ[ℝ] E) {x y : E} (hy : T x = y)
    {jx jy : StrongDual ℝ E} (hjx : ‖jx‖ ≤ 1) (hjxx : jx x = 1)
    (hjy : ‖jy‖ ≤ 1) (hjyy : jy y = 1)
    (huniq : ∀ f₁ f₂ : StrongDual ℝ E, (‖f₁‖ ≤ 1 ∧ f₁ y = 1) → (‖f₂‖ ≤ 1 ∧ f₂ y = 1) →
      f₁ = f₂) :
    ‖jy - jx‖ ≤ ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ := by
  set S : E →L[ℝ] E := (T.symm : E →L[ℝ] E) with hS
  have hSapp : ∀ z, S z = T.symm z := fun z => rfl
  have hjS : jy = jx.comp S := by
    refine huniq _ _ ⟨hjy, hjyy⟩ ⟨?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
      calc ‖jx.comp S z‖ = ‖jx (T.symm z)‖ := rfl
        _ ≤ ‖jx‖ * ‖T.symm z‖ := jx.le_opNorm _
        _ ≤ 1 * ‖z‖ := by rw [T.symm.norm_map]; exact mul_le_mul_of_nonneg_right hjx (norm_nonneg _)
    · rw [ContinuousLinearMap.comp_apply, hSapp, ← hy, T.symm_apply_apply, hjxx]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  have hval : (jy - jx) z = jx (T.symm z - T (T.symm z)) := by
    rw [hjS, sub_apply, ContinuousLinearMap.comp_apply, hSapp,
      T.apply_symm_apply, map_sub]
  rw [hval]
  have hw : T.symm z - T (T.symm z) =
      -(((T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) (T.symm z)) := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, LinearIsometryEquiv.coe_coe'']
    abel
  rw [hw, map_neg, norm_neg]
  calc ‖jx (((T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) (T.symm z))‖
      ≤ ‖jx‖ * ‖((T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) (T.symm z)‖ :=
        jx.le_opNorm _
    _ ≤ 1 * (‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ * ‖T.symm z‖) :=
        mul_le_mul hjx (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
    _ = ‖(T : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ * ‖z‖ := by
        rw [T.symm.norm_map, one_mul]

end MicrotransitiveBanachSpacesAreHilbert

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.StatementDefs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-!
# Part II Theorem B6: Casimir Projections, `su(2)` Lie Closure, Explicit BCH/Dynkin Bounds & Grid Cocycle (`CasimirDynkinBounds`)

Pure-kernel proofs (zero external citations) of all algebraic, analytic, and discrete-homotopy
cores of Part II Theorem B6:
1. `p15_casimir_and_su2_closure`:
   - Explicit Casimir projection `P_s(T) = -(1/8) ∑ [[T, j_a], j_a]` on quaternionic units
     (`j_a² = -1`, `j₁ j₂ = j₃` cyclically, `‖j_a‖ ≤ 1`): fixes `j₁, j₂, j₃`, annihilates
     centralizers, and obeys `‖P_s(T)‖ ≤ (3 / 2) ‖T‖` and `‖T - P_s(T)‖ ≤ (5 / 2) ‖T‖`.
   - Case `c = 1` `su(2)` Lie closure: `det ![u, v, u ×₃ v] = ∑ i, (u ×₃ v i)² > 0` whenever
     `u, v : Fin 3 → ℝ` are linearly independent.
2. `p15_dynkin_n5_bounds_and_cocycle`:
   - Rescaled Lie norm `2 ‖[X, Y]‖ ≤ (2 ‖X‖)(2 ‖Y‖)`.
   - Explicit BCH/Dynkin analytic and rational inequalities (`e - 5/2 < 1/3`, `e^x - 1 ≤ x + x²/2 + x³/3`
     on `[0, 1]`, `e^(1/3) - 1 ≤ 65/162 < 1/2`, `65/194 < 1/2`, `27365/56454 < 1/2`,
     `e^(2/25) - 1 ≤ 3908/46875 < 1/10`, `1/18 < 1/12`).
   - Discrete `m × n` grid cell-flip cocycle homotopy invariance.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

universe u

section CasimirAndSU2

/-- Key norm identity for any `j` with `j * j = -1` and `‖j‖ ≤ 1`:
`[[T, j], j] = -2 * T - 2 * (j * T * j)`, so `‖[[T, j], j]‖ ≤ 4 * ‖T‖`. -/
theorem double_bracket_quat_eq
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j T : E →L[ℝ] E) (hj2 : j * j = -1) :
    opBracket (opBracket T j) j = (-2 : ℝ) • T - (2 : ℝ) • (j * T * j) := by
  have h1 : opBracket (opBracket T j) j = T * (j * j) - j * T * j - j * T * j + (j * j) * T := by
    simp only [opBracket, mul_sub, sub_mul, mul_assoc]
    abel
  rw [h1, hj2, mul_neg, mul_one, neg_mul, one_mul]
  rw [neg_smul, two_smul, two_smul]
  abel

theorem norm_double_bracket_quat_le
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j T : E →L[ℝ] E) (hj2 : j * j = -1) (hjn : ‖j‖ ≤ 1) :
    ‖opBracket (opBracket T j) j‖ ≤ 4 * ‖T‖ := by
  rw [double_bracket_quat_eq j T hj2]
  have hjtj : ‖j * T * j‖ ≤ ‖T‖ := by
    calc ‖j * T * j‖ ≤ ‖j * T‖ * ‖j‖ := norm_mul_le _ _
      _ ≤ (‖j‖ * ‖T‖) * ‖j‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖T‖) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hjn (norm_nonneg T)) hjn
            (norm_nonneg _) (by positivity)
      _ = ‖T‖ := by ring
  calc ‖(-2 : ℝ) • T - (2 : ℝ) • (j * T * j)‖
      ≤ ‖(-2 : ℝ) • T‖ + ‖(2 : ℝ) • (j * T * j)‖ := norm_sub_le _ _
    _ = 2 * ‖T‖ + 2 * ‖j * T * j‖ := by
        rw [norm_smul, norm_smul]
        norm_num
    _ ≤ 2 * ‖T‖ + 2 * ‖T‖ := by linarith
    _ = 4 * ‖T‖ := by ring

/-- Exact cross-product determinant identity `det ![u, v, u ×₃ v] = ∑ i, (u ×₃ v i)^2`. -/
theorem det_crossProduct_eq_sum_sq (u v : Fin 3 → ℝ) :
    Matrix.det ![u, v, crossProduct u v] = ∑ i : Fin 3, (crossProduct u v i) ^ 2 := by
  change Matrix.det (Matrix.of ![u, v, crossProduct u v]) = _
  rw [Matrix.det_fin_three, Fin.sum_univ_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, crossProduct, LinearMap.mk₂_apply]
  ring

/-- If `u, v : Fin 3 → ℝ` are linearly independent, then `u ×₃ v ≠ 0`. -/
theorem crossProduct_ne_zero_of_linearIndependent {u v : Fin 3 → ℝ}
    (hli : LinearIndependent ℝ ![u, v]) :
    crossProduct u v ≠ 0 := by
  intro h0
  have hc0 : (crossProduct u v) 0 = 0 := congrFun h0 0
  have hc1 : (crossProduct u v) 1 = 0 := congrFun h0 1
  have hc2 : (crossProduct u v) 2 = 0 := congrFun h0 2
  simp only [crossProduct, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc0 hc1 hc2
  have hrel : ∀ (a b : ℝ), a • u + b • v = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hsum : ∑ i : Fin 2, (![a, b] i) • (![u, v] i) = 0 := by
      rw [Fin.sum_univ_two]
      simpa using hab
    have hcoeff := Fintype.linearIndependent_iff.mp hli ![a, b] hsum
    exact ⟨by simpa using hcoeff 0, by simpa using hcoeff 1⟩
  by_cases hu0 : u 0 ≠ 0
  · have hab : (v 0) • u + (-u 0) • v = 0 := by
      ext i
      fin_cases i
      · simp; ring
      · simp; linarith
      · simp; linarith
    exact hu0 (neg_eq_zero.mp (hrel _ _ hab).2)
  · push Not at hu0
    by_cases hu1 : u 1 ≠ 0
    · have hv0 : v 0 = 0 := by
        rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hc2
        exact (mul_eq_zero.mp hc2).resolve_left hu1
      have hab : (v 1) • u + (-u 1) • v = 0 := by
        ext i
        fin_cases i
        · simp [hu0, hv0]
        · simp; ring
        · simp; linarith
      exact hu1 (neg_eq_zero.mp (hrel _ _ hab).2)
    · push Not at hu1
      by_cases hu2 : u 2 ≠ 0
      · have hv0 : v 0 = 0 := by
          rw [hu0, zero_mul, sub_zero] at hc1
          exact (mul_eq_zero.mp hc1).resolve_left hu2
        have hv1 : v 1 = 0 := by
          rw [hu1, zero_mul, zero_sub, neg_eq_zero] at hc0
          exact (mul_eq_zero.mp hc0).resolve_left hu2
        have hab : (v 2) • u + (-u 2) • v = 0 := by
          ext i
          fin_cases i
          · simp [hu0, hv0]
          · simp [hu1, hv1]
          · simp; ring
        exact hu2 (neg_eq_zero.mp (hrel _ _ hab).2)
      · push Not at hu2
        have hu_zero : u = 0 := by
          ext i; fin_cases i <;> assumption
        have h1 : (1 : ℝ) • u + (0 : ℝ) • v = 0 := by simp [hu_zero]
        exact one_ne_zero (hrel 1 0 h1).1

/-- **Part II Theorem B6 (Casimir Projection & Case `c = 1` `su(2)` Lie Closure).** -/
theorem p15_casimir_and_su2_closure :
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (j₁ j₂ j₃ : E →L[ℝ] E),
      j₁ * j₁ = -1 → j₂ * j₂ = -1 → j₃ * j₃ = -1 →
      j₁ * j₂ = j₃ → j₂ * j₃ = j₁ → j₃ * j₁ = j₂ →
      j₂ * j₁ = -j₃ → j₃ * j₂ = -j₁ → j₁ * j₃ = -j₂ →
      ‖j₁‖ ≤ 1 → ‖j₂‖ ≤ 1 → ‖j₃‖ ≤ 1 →
      casimirProj j₁ j₂ j₃ j₁ = j₁ ∧
      casimirProj j₁ j₂ j₃ j₂ = j₂ ∧
      casimirProj j₁ j₂ j₃ j₃ = j₃ ∧
      (∀ T : E →L[ℝ] E, opBracket T j₁ = 0 → opBracket T j₂ = 0 → opBracket T j₃ = 0 →
        casimirProj j₁ j₂ j₃ T = 0) ∧
      (∀ T : E →L[ℝ] E, ‖casimirProj j₁ j₂ j₃ T‖ ≤ (3 / 2 : ℝ) * ‖T‖ ∧
        ‖T - casimirProj j₁ j₂ j₃ T‖ ≤ (5 / 2 : ℝ) * ‖T‖)) ∧
    (∀ (u v : Fin 3 → ℝ),
      Matrix.det ![u, v, crossProduct u v] = ∑ i : Fin 3, (crossProduct u v i) ^ 2 ∧
      (LinearIndependent ℝ ![u, v] → 0 < Matrix.det ![u, v, crossProduct u v])) := by
  constructor
  · intro E _ _ j₁ j₂ j₃ h11 h22 h33 h12 h23 h31 h21 h32 h13 hn1 hn2 hn3
    have hbr_self : ∀ j : E →L[ℝ] E, opBracket j j = 0 := fun j => sub_self _
    have hbr12 : opBracket j₁ j₂ = (2 : ℝ) • j₃ := by
      rw [opBracket, h12, h21, sub_neg_eq_add, two_smul]
    have hbr23 : opBracket j₂ j₃ = (2 : ℝ) • j₁ := by
      rw [opBracket, h23, h32, sub_neg_eq_add, two_smul]
    have hbr31 : opBracket j₃ j₁ = (2 : ℝ) • j₂ := by
      rw [opBracket, h31, h13, sub_neg_eq_add, two_smul]
    have hbr21 : opBracket j₂ j₁ = (-2 : ℝ) • j₃ := by
      rw [opBracket, h21, h12, neg_smul, two_smul]; abel
    have hbr32 : opBracket j₃ j₂ = (-2 : ℝ) • j₁ := by
      rw [opBracket, h32, h23, neg_smul, two_smul]; abel
    have hbr13 : opBracket j₁ j₃ = (-2 : ℝ) • j₂ := by
      rw [opBracket, h13, h31, neg_smul, two_smul]; abel
    have hsmul_br : ∀ (c : ℝ) (A B : E →L[ℝ] E), opBracket (c • A) B = c • opBracket A B := by
      intro c A B
      simp [opBracket, smul_sub]
    have hfix1 : casimirProj j₁ j₂ j₃ j₁ = j₁ := by
      simp only [casimirProj, hbr_self, hbr12, hbr13, hsmul_br, hbr32, hbr23]
      simp only [opBracket, zero_mul, mul_zero, sub_self, zero_add]
      rw [smul_smul, smul_smul, ← add_smul, smul_smul]
      norm_num
    have hfix2 : casimirProj j₁ j₂ j₃ j₂ = j₂ := by
      simp only [casimirProj, hbr_self, hbr21, hbr23, hsmul_br, hbr31, hbr13]
      simp only [opBracket, zero_mul, mul_zero, sub_self, add_zero]
      rw [smul_smul, smul_smul, ← add_smul, smul_smul]
      norm_num
    have hfix3 : casimirProj j₁ j₂ j₃ j₃ = j₃ := by
      simp only [casimirProj, hbr_self, hbr31, hbr32, hsmul_br, hbr21, hbr12]
      simp only [opBracket, zero_mul, mul_zero, sub_self, add_zero]
      rw [smul_smul, smul_smul, ← add_smul, smul_smul]
      norm_num
    refine ⟨hfix1, hfix2, hfix3, ?_, ?_⟩
    · intro T hT1 hT2 hT3
      simp only [casimirProj, hT1, hT2, hT3]
      simp [opBracket]
    · intro T
      have hb1 := norm_double_bracket_quat_le j₁ T h11 hn1
      have hb2 := norm_double_bracket_quat_le j₂ T h22 hn2
      have hb3 := norm_double_bracket_quat_le j₃ T h33 hn3
      have hPs : ‖casimirProj j₁ j₂ j₃ T‖ ≤ (3 / 2 : ℝ) * ‖T‖ := by
        rw [casimirProj, norm_smul]
        have hsum :
            ‖opBracket (opBracket T j₁) j₁ + opBracket (opBracket T j₂) j₂ +
              opBracket (opBracket T j₃) j₃‖ ≤ 12 * ‖T‖ := by
          have h12_tri := norm_add_le (opBracket (opBracket T j₁) j₁) (opBracket (opBracket T j₂) j₂)
          calc ‖opBracket (opBracket T j₁) j₁ + opBracket (opBracket T j₂) j₂ +
                  opBracket (opBracket T j₃) j₃‖
              ≤ ‖opBracket (opBracket T j₁) j₁ + opBracket (opBracket T j₂) j₂‖ +
                  ‖opBracket (opBracket T j₃) j₃‖ := norm_add_le _ _
            _ ≤ ‖opBracket (opBracket T j₁) j₁‖ + ‖opBracket (opBracket T j₂) j₂‖ +
                  ‖opBracket (opBracket T j₃) j₃‖ := by linarith
            _ ≤ 4 * ‖T‖ + 4 * ‖T‖ + 4 * ‖T‖ := by linarith
            _ = 12 * ‖T‖ := by ring
        have habs : ‖(-(1 / 8 : ℝ))‖ = (1 / 8 : ℝ) := by norm_num
        rw [habs]
        linarith
      refine ⟨hPs, ?_⟩
      calc ‖T - casimirProj j₁ j₂ j₃ T‖
          ≤ ‖T‖ + ‖casimirProj j₁ j₂ j₃ T‖ := norm_sub_le _ _
        _ ≤ ‖T‖ + (3 / 2 : ℝ) * ‖T‖ := by linarith
        _ = (5 / 2 : ℝ) * ‖T‖ := by ring
  · intro u v
    refine ⟨det_crossProduct_eq_sum_sq u v, ?_⟩
    intro hli
    rw [det_crossProduct_eq_sum_sq]
    have hne := crossProduct_ne_zero_of_linearIndependent hli
    have hex : ∃ i : Fin 3, crossProduct u v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    have hpos : 0 < (crossProduct u v i) ^ 2 := sq_pos_of_ne_zero hi
    have hle : (crossProduct u v i) ^ 2 ≤ ∑ j : Fin 3, (crossProduct u v j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith

end CasimirAndSU2

section DynkinN5AndCocycle

/-- Exponential cubic upper bound on `[0, 1]`: `exp x - 1 ≤ x + x²/2 + x³/3`. -/
theorem exp_sub_one_le_cubic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ x + x ^ 2 / 2 + x ^ 3 / 3 := by
  have h1 : Real.exp x ≤ ∑ i ∈ Finset.range 3, x ^ i / (i.factorial : ℝ) +
      x ^ 3 * ((3 + 1 : ℕ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ))) := by
    have hbound := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
      (n := 3) (by omega)
    have hle := (abs_sub_le_iff.mp hbound).1
    rw [abs_of_nonneg hx0] at hle
    linarith
  have hsum : ∑ i ∈ Finset.range 3, x ^ i / (i.factorial : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h1
  have hcoeff : ((3 + 1 : ℕ) : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) = 2 / 9 := by
    norm_num [Nat.factorial]
  rw [hcoeff] at h1
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  linarith

/-- Helper: `cocyclePathProd` for `n + 1` steps split at the last step is already the definition;
this helper proves `m × n` grid cell-flip cocycle invariance by induction on `m` and `n`. -/
theorem cocycle_grid_row_step {X G : Type*} [Monoid G]
    (n : ℕ) (top bot : Fin (n + 1) → X) (q : X → X → G)
    (hcell : ∀ j : Fin n,
      q (bot j.castSucc) (bot j.succ) * q (top j.castSucc) (bot j.castSucc) =
      q (top j.succ) (bot j.succ) * q (top j.castSucc) (top j.succ)) :
    cocyclePathProd q bot * q (top 0) (bot 0) =
      q (top (Fin.last n)) (bot (Fin.last n)) * cocyclePathProd q top := by
  induction n with
  | zero =>
      simp [cocyclePathProd]
  | succ n ih =>
      have ih' := ih (fun j => top j.castSucc) (fun j => bot j.castSucc)
        (fun j => hcell j.castSucc)
      have h0_eq : (Fin.castSucc (0 : Fin (n + 1))) = (0 : Fin (n + 2)) := rfl
      rw [h0_eq] at ih'
      have hlast := hcell (Fin.last n)
      simp only [cocyclePathProd]
      have hbot_cast : bot ⟨n, by omega⟩ = bot (Fin.last n).castSucc := rfl
      have hbot_succ : bot ⟨n + 1, by omega⟩ = bot (Fin.last n).succ := rfl
      have htop_cast : top ⟨n, by omega⟩ = top (Fin.last n).castSucc := rfl
      have htop_succ : top ⟨n + 1, by omega⟩ = top (Fin.last n).succ := rfl
      have hlast_eq : Fin.last (n + 1) = (Fin.last n).succ := rfl
      rw [mul_assoc, ih', ← mul_assoc, hbot_cast, hbot_succ, htop_cast, htop_succ, hlast_eq]
      rw [← mul_assoc]
      change q (bot (Fin.last n).castSucc) (bot (Fin.last n).succ) *
          q (top (Fin.last n).castSucc) (bot (Fin.last n).castSucc) *
          cocyclePathProd q (fun i : Fin (n + 1) => top i.castSucc) =
        q (top (Fin.last n).succ) (bot (Fin.last n).succ) *
          q (top (Fin.last n).castSucc) (top (Fin.last n).succ) *
          cocyclePathProd q (fun i : Fin (n + 1) => top i.castSucc)
      rw [hlast]

/-- **Part II Theorem B6 (Rescaled Lie Norm, Explicit BCH/Dynkin Inequalities & Discrete Grid Cocycle).** -/
theorem p15_dynkin_n5_bounds_and_cocycle :
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (X Y : E →L[ℝ] E),
      2 * ‖opBracket X Y‖ ≤ (2 * ‖X‖) * (2 * ‖Y‖)) ∧
    (Real.exp 1 - 5 / 2 < 1 / 3 ∧
     (∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.exp x - 1 ≤ x + x ^ 2 / 2 + x ^ 3 / 3) ∧
     Real.exp (1 / 3) - 1 ≤ 65 / 162 ∧ (65 : ℝ) / 162 < 1 / 2 ∧
     (1 / 2 : ℝ) * ((65 / 162) / (1 - 65 / 162)) = 65 / 194 ∧ (65 : ℝ) / 194 < 1 / 2 ∧
     (∀ a : ℝ, 0 ≤ a → a ≤ 65 / 97 →
       (1 / 2 : ℝ) * a + (1 / 3 : ℝ) * a ^ 2 ≤ 27365 / 56454) ∧
     (27365 : ℝ) / 56454 < 1 / 2 ∧
     Real.exp (2 / 25) - 1 ≤ 3908 / 46875 ∧ (3908 : ℝ) / 46875 < 1 / 10 ∧
     (1 / 2 : ℝ) * ((1 / 10 : ℝ) / (1 - 1 / 10)) = 1 / 18 ∧ (1 / 18 : ℝ) < 1 / 12) ∧
    (∀ {X G : Type*} [Monoid G] (m n : ℕ) (grid : Fin (m + 1) → Fin (n + 1) → X)
      (q : X → X → G),
      (∀ (i : Fin m) (j : Fin n),
        q (grid i.succ j.castSucc) (grid i.succ j.succ) *
          q (grid i.castSucc j.castSucc) (grid i.succ j.castSucc) =
        q (grid i.castSucc j.succ) (grid i.succ j.succ) *
          q (grid i.castSucc j.castSucc) (grid i.castSucc j.succ)) →
      cocyclePathProd q (fun j => grid (Fin.last m) j) *
        cocyclePathProd q (fun i => grid i 0) =
      cocyclePathProd q (fun i => grid i (Fin.last n)) *
        cocyclePathProd q (fun j => grid 0 j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ X Y
    have htri : ‖opBracket X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
      calc ‖X * Y - Y * X‖ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
        _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (norm_mul_le X Y) (norm_mul_le Y X)
        _ = 2 * ‖X‖ * ‖Y‖ := by ring
    linarith
  · have hexp1 : Real.exp 1 - 5 / 2 < 1 / 3 := by
      have h := Real.exp_one_lt_d9
      linarith
    have hcub : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.exp x - 1 ≤ x + x ^ 2 / 2 + x ^ 3 / 3 :=
      fun x hx0 hx1 => exp_sub_one_le_cubic hx0 hx1
    have h13 : Real.exp (1 / 3) - 1 ≤ 65 / 162 := by
      have h := exp_sub_one_le_cubic (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
      linarith
    have h225 : Real.exp (2 / 25) - 1 ≤ 3908 / 46875 := by
      have h := exp_sub_one_le_cubic (x := (2 / 25 : ℝ)) (by norm_num) (by norm_num)
      linarith
    have ha_bound : ∀ a : ℝ, 0 ≤ a → a ≤ 65 / 97 →
        (1 / 2 : ℝ) * a + (1 / 3 : ℝ) * a ^ 2 ≤ 27365 / 56454 := by
      intro a ha0 ha1
      have hsq : a ^ 2 ≤ (65 / 97 : ℝ) ^ 2 := by nlinarith
      nlinarith
    refine ⟨hexp1, hcub, h13, by norm_num, by norm_num, by norm_num, ha_bound,
            by norm_num, h225, by norm_num, by norm_num, by norm_num⟩
  · intro X G _ m n grid q hcell
    induction m with
    | zero =>
        simp [cocyclePathProd]
    | succ m ih =>
        have ih' := ih (fun i => grid i.castSucc) (fun i j => hcell i.castSucc j)
        have h0_eq : (Fin.castSucc (0 : Fin (m + 1))) = (0 : Fin (m + 2)) := rfl
        rw [h0_eq] at ih'
        have hrow := cocycle_grid_row_step n (grid (Fin.last m).castSucc)
          (grid (Fin.last m).succ) q (fun j => hcell (Fin.last m) j)
        simp only [cocyclePathProd]
        have hm_last : Fin.last (m + 1) = (Fin.last m).succ := rfl
        have hm_cast : (⟨m, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc := rfl
        have hm_succ : (⟨m + 1, by omega⟩ : Fin (m + 2)) = (Fin.last m).succ := rfl
        rw [hm_last, hm_cast, hm_succ]
        calc cocyclePathProd q (fun j => grid (Fin.last m).succ j) *
              (q (grid (Fin.last m).castSucc 0) (grid (Fin.last m).succ 0) *
                cocyclePathProd q (fun i : Fin (m + 1) => grid i.castSucc 0))
            = (cocyclePathProd q (fun j => grid (Fin.last m).succ j) *
                q (grid (Fin.last m).castSucc 0) (grid (Fin.last m).succ 0)) *
                cocyclePathProd q (fun i : Fin (m + 1) => grid i.castSucc 0) := by
              rw [mul_assoc]
          _ = (q (grid (Fin.last m).castSucc (Fin.last n)) (grid (Fin.last m).succ (Fin.last n)) *
                cocyclePathProd q (fun j => grid (Fin.last m).castSucc j)) *
                cocyclePathProd q (fun i : Fin (m + 1) => grid i.castSucc 0) := by
              rw [hrow]
          _ = q (grid (Fin.last m).castSucc (Fin.last n)) (grid (Fin.last m).succ (Fin.last n)) *
                (cocyclePathProd q (fun j => grid (Fin.last m).castSucc j) *
                  cocyclePathProd q (fun i : Fin (m + 1) => grid i.castSucc 0)) := by
              rw [mul_assoc]
          _ = q (grid (Fin.last m).castSucc (Fin.last n)) (grid (Fin.last m).succ (Fin.last n)) *
                (cocyclePathProd q (fun i : Fin (m + 1) => grid i.castSucc (Fin.last n)) *
                  cocyclePathProd q (fun j => grid 0 j)) := by
              rw [ih']
          _ = (q (grid (Fin.last m).castSucc (Fin.last n)) (grid (Fin.last m).succ (Fin.last n)) *
                cocyclePathProd q (fun i : Fin (m + 1) => grid i.castSucc (Fin.last n))) *
                cocyclePathProd q (fun j => grid 0 j) := by
              rw [mul_assoc]

end DynkinN5AndCocycle

end MicrotransitiveBanachSpacesAreHilbert.Problem15

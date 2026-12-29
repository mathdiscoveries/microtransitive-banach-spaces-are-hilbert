/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.RademacherWeakStar
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-!
# Pure-Kernel Proof of `LTNormAnalytic` (`C3`) from `ExistsWeakStarGateauxMultilinear`

Proves `ltNormAnalytic_of_weakStarDiff : ExistsWeakStarGateauxMultilinear.{u} → LTNormAnalytic.{u}`
following Cabello Sánchez (`arXiv:2109.01906v1`, §2.2, Thm. 2.4):

1. **Integer-power MVT & Annulus Lipschitzness (Lemma 2.5)**:
   Elementary algebraic estimate for `|a ^ m - b ^ m|` (`m = 1 - k ≤ 1`) via `geom_sum₂_mul`,
   yielding both annulus Lipschitzness and the sharp derivative bound at `‖x‖ = 1` for
   `(1 - k)`-homogeneous maps Lipschitz on the unit sphere.
2. **Separable `Λ`-LT Case (Lemma 2.6 + Cauchy estimates + 1D Taylor integral remainder)**:
   Inductively constructs directional derivatives `D_k : X → ContinuousMultilinearMap ℝ (Fin k → X) ℝ`
   away from `0` using `ExistsWeakStarGateauxMultilinear` plus `Iso(X)`-transport and scaling.
   Uniqueness of 1D derivatives (`HasDerivAt.unique`) yields `Iso(X)`-equivariance, `(1 - k)`-homogeneity,
   sphere Lipschitzness `‖D_k y - D_k x‖ ≤ k M_k Λ ‖y - x‖`, and the Cauchy recursion
   `M_{k+1} ≤ 3 k Λ M_k` for `k ≥ 1` (`M_k ≤ (k - 1)! (3 Λ) ^ (k - 1)`). Iterated 1D integration by parts
   along `[0, 1]` yields `|‖x + h‖ - ∑_{k=0}^n (k!)⁻¹ D_k x (h, …, h)| ≤ (3 Λ)^n ‖h‖^(n+1)` for
   `‖x‖ = 1` and `‖h‖ < 1 / (3 Λ + 1)`, proving `HasFPowerSeriesOnBall` without Fréchet upgrades.
3. **General (Non-Separable) `Λ`-LT Banach Spaces**:
   For any countable set `S ⊆ X`, constructs a separable closed `(2 * Λ)`-LT subspace `Z ⊇ S`
   (building surjective isometries on `Z` as norm-Cauchy infinite products of dense-orbit isometries).
   Directional derivatives `D_Z k` agree on nested subspaces by induction and `HasDerivAt.unique`,
   assembling a global `FormalMultilinearSeries` on `X` with uniform radius `1 / (6 * Λ + 1)`
   that sums to `‖x₀ + h‖` via evaluation in a separable `(2 * Λ)`-LT subspace containing `{x₀, h}`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology Metric

universe u

/-! ## Section 1: Multilinear Helpers and Lemma 2.5 (Annulus Lipschitzness) -/

section MultilinearAndLemma25

private abbrev CMMap (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => X) ℝ

/-- Constant `0`-linear map on `X` taking value `c`. -/
private def constCMMap (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (c : ℝ) :
    CMMap X 0 where
  toFun _ := c
  map_update_add' _ i _ _ := Fin.elim0 i
  map_update_smul' _ i _ _ := Fin.elim0 i
  cont := continuous_const

private theorem constCMMap_apply {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : ℝ) (w : Fin 0 → X) : constCMMap X c w = c := rfl

private theorem norm_constCMMap_le {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : ℝ) : ‖constCMMap X c‖ ≤ |c| := by
  refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg c) fun w => ?_
  simp only [constCMMap_apply, Real.norm_eq_abs, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    le_refl]

/-- Precomposition of a continuous `k`-linear form with a linear isometry equivalence. -/
private noncomputable def compIsoCMMap {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ} (A : CMMap X k) (T : X ≃ₗᵢ[ℝ] X) : CMMap X k :=
  MultilinearMap.mkContinuous
    { toFun := fun w => A (fun i => T (w i))
      map_update_add' := fun w i x y => by
        have h1 : (fun j => T (Function.update w i (x + y) j)) =
            Function.update (fun j => T (w j)) i (T x + T y) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        have h2 : (fun j => T (Function.update w i x j)) =
            Function.update (fun j => T (w j)) i (T x) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        have h3 : (fun j => T (Function.update w i y j)) =
            Function.update (fun j => T (w j)) i (T y) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        rw [h1, h2, h3, A.map_update_add]
      map_update_smul' := fun w i c x => by
        have h1 : (fun j => T (Function.update w i (c • x) j)) =
            Function.update (fun j => T (w j)) i (c • T x) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        have h2 : (fun j => T (Function.update w i x j)) =
            Function.update (fun j => T (w j)) i (T x) := by
          ext j; by_cases hj : j = i <;> simp [hj]
        rw [h1, h2, A.map_update_smul] }
    ‖A‖ fun w => by
      change ‖A (fun i => T (w i))‖ ≤ ‖A‖ * ∏ i, ‖w i‖
      have h := A.le_opNorm (fun i => T (w i))
      simpa only [T.norm_map] using h

private theorem compIsoCMMap_apply {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ} (A : CMMap X k) (T : X ≃ₗᵢ[ℝ] X) (w : Fin k → X) :
    compIsoCMMap A T w = A (fun i => T (w i)) := rfl

/-- Elementary algebraic MVT estimate for `a ^ (1 - k : ℤ) - b ^ (1 - k : ℤ)` on `(0, ∞)`. -/
private theorem abs_zpow_one_sub_sub_le (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a ^ (1 - (k : ℤ)) - b ^ (1 - (k : ℤ))| ≤
      |(1 - (k : ℝ))| * max (a ^ (-(k : ℤ))) (b ^ (-(k : ℤ))) * |a - b| := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, zpow_one, neg_zero, zpow_zero, max_self, abs_one,
      mul_one, one_mul, le_refl]
  | succ m =>
    cases m with
    | zero =>
      simp
    | succ n =>
      -- Here `k = n + 2`, `1 - k = -(n + 1 : ℤ)`, and `-k = -(n + 2 : ℤ)`
      set d : ℕ := n + 1
      have hd_pos : 0 < (d : ℝ) := by positivity
      have hexp1 : (1 - ((n + 2 : ℕ) : ℤ)) = -(d : ℤ) := by omega
      have hexp2 : (-((n + 2 : ℕ) : ℤ)) = -((d + 1 : ℕ) : ℤ) := by omega
      have habs_coeff : |(1 - ((n + 2 : ℕ) : ℝ))| = (d : ℝ) := by
        have h : (1 : ℝ) - ((n + 2 : ℕ) : ℝ) = -(d : ℝ) := by push_cast [d]; ring
        rw [h, abs_neg, abs_of_pos hd_pos]
      rw [hexp1, hexp2, habs_coeff]
      have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha
      have hb_inv : 0 < b⁻¹ := inv_pos.mpr hb
      let u : ℝ := a⁻¹
      let v : ℝ := b⁻¹
      let M : ℝ := max u v
      have hM_pos : 0 < M := lt_of_lt_of_le ha_inv (le_max_left u v)
      have hu_le : u ≤ M := le_max_left u v
      have hv_le : v ≤ M := le_max_right u v
      have hpow_diff : |a ^ (-(d : ℤ)) - b ^ (-(d : ℤ))| = |u ^ d - v ^ d| := by
        rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, inv_pow, inv_pow]
      have hgeom : u ^ d - v ^ d = (u - v) * ∑ j ∈ Finset.range d, u ^ j * v ^ (d - 1 - j) := by
        have h := geom_sum₂_mul u v d
        rw [mul_comm] at h
        exact h.symm
      have hsum_le : |∑ j ∈ Finset.range d, u ^ j * v ^ (d - 1 - j)| ≤ (d : ℝ) * M ^ (d - 1) := by
        calc |∑ j ∈ Finset.range d, u ^ j * v ^ (d - 1 - j)|
            ≤ ∑ j ∈ Finset.range d, |u ^ j * v ^ (d - 1 - j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range d, M ^ (d - 1) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_lt : j < d := Finset.mem_range.mp hj
              rw [abs_of_nonneg (by positivity)]
              calc u ^ j * v ^ (d - 1 - j)
                  ≤ M ^ j * M ^ (d - 1 - j) :=
                    mul_le_mul (pow_le_pow_left₀ ha_inv.le hu_le j)
                      (pow_le_pow_left₀ hb_inv.le hv_le _) (by positivity) (by positivity)
                _ = M ^ (j + (d - 1 - j)) := (pow_add M j (d - 1 - j)).symm
                _ = M ^ (d - 1) := by congr 1; omega
          _ = (d : ℝ) * M ^ (d - 1) := by simp
      have huv_eq : |u - v| = u * v * |a - b| := by
        have h : u - v = -(a - b) * (u * v) := by
          simp only [u, v]
          field_simp [ha.ne', hb.ne']
          ring
        rw [h, abs_mul, abs_neg, abs_of_pos (mul_pos ha_inv hb_inv), mul_comm]
      have huv_le : u * v ≤ M ^ 2 := by
        rw [sq]
        exact mul_le_mul hu_le hv_le hb_inv.le hM_pos.le
      have hM_max : M ^ (d + 1) = max (a ^ (-((d + 1 : ℕ) : ℤ))) (b ^ (-((d + 1 : ℕ) : ℤ))) := by
        rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← inv_pow]
        rcases le_total u v with hle | hle
        · have h1 : M = v := max_eq_right hle
          have h2 : u ^ (d + 1) ≤ v ^ (d + 1) := pow_le_pow_left₀ ha_inv.le hle (d + 1)
          rw [h1, max_eq_right h2]
        · have h1 : M = u := max_eq_left hle
          have h2 : v ^ (d + 1) ≤ u ^ (d + 1) := pow_le_pow_left₀ hb_inv.le hle (d + 1)
          rw [h1, max_eq_left h2]
      rw [hpow_diff, hgeom, abs_mul, huv_eq]
      calc u * v * |a - b| * |∑ j ∈ Finset.range d, u ^ j * v ^ (d - 1 - j)|
          ≤ M ^ 2 * |a - b| * ((d : ℝ) * M ^ (d - 1)) := by
            have h1 : u * v * |a - b| ≤ M ^ 2 * |a - b| :=
              mul_le_mul_of_nonneg_right huv_le (abs_nonneg _)
            exact mul_le_mul h1 hsum_le (abs_nonneg _) (by positivity)
        _ = (d : ℝ) * (M ^ 2 * M ^ (d - 1)) * |a - b| := by ring
        _ = (d : ℝ) * M ^ (d + 1) * |a - b| := by
            have hexp : 2 + (d - 1) = d + 1 := by dsimp only [d]; omega
            rw [← pow_add, hexp]
        _ = (d : ℝ) * max (a ^ (-((d + 1 : ℕ) : ℤ))) (b ^ (-((d + 1 : ℕ) : ℤ))) * |a - b| := by
            rw [hM_max]

/-- **Cabello Sánchez Lemma 2.5 (explicit two-point estimate)**:
For a `(1 - k)`-homogeneous map `g : X → Y` bounded by `M` on `S_X` and `L`-Lipschitz on `S_X`,
any two nonzero points `x, y` satisfy the sharp bound needed for both annulus Lipschitzness and
the derivative norm recursion at `‖x‖ = 1`. -/
private theorem lemma25_pointwise
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (k : ℕ) (g : X → Y) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x : X, x ≠ 0 → g (c • x) = c ^ (1 - (k : ℤ)) • g x)
    (hbdd : ∀ u : X, ‖u‖ = 1 → ‖g u‖ ≤ M)
    (hlip : ∀ u v : X, ‖u‖ = 1 → ‖v‖ = 1 → ‖g u - g v‖ ≤ L * ‖u - v‖)
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖g y - g x‖ ≤
      (2 * L * (‖x‖ ^ (1 - (k : ℤ)) / ‖y‖) +
        M * |(1 - (k : ℝ))| * max (‖x‖ ^ (-(k : ℤ))) (‖y‖ ^ (-(k : ℤ)))) * ‖y - x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let u : X := ‖x‖⁻¹ • x
  let v : X := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
  have hu_ne : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu; exact zero_ne_one hu
  have hv_ne : v ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv; exact zero_ne_one hv
  have hx_eq : x = ‖x‖ • u := by simp only [u, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  have hy_eq : y = ‖y‖ • v := by simp only [v, smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
  have hgx : g x = ‖x‖ ^ (1 - (k : ℤ)) • g u := by
    conv_lhs => rw [hx_eq]
    exact hhom ‖x‖ hx_pos u hu_ne
  have hgy : g y = ‖y‖ ^ (1 - (k : ℤ)) • g v := by
    conv_lhs => rw [hy_eq]
    exact hhom ‖y‖ hy_pos v hv_ne
  -- Split `g y - g x = ‖x‖^(1-k) • (g v - g u) + (‖y‖^(1-k) - ‖x‖^(1-k)) • g v`
  have hsplit : g y - g x =
      ‖x‖ ^ (1 - (k : ℤ)) • (g v - g u) +
        (‖y‖ ^ (1 - (k : ℤ)) - ‖x‖ ^ (1 - (k : ℤ))) • g v := by
    rw [hgy, hgx, smul_sub, sub_smul]; abel
  -- Estimate `‖v - u‖ ≤ 2 * ‖y - x‖ / ‖y‖`
  have hvu_dist : ‖v - u‖ ≤ 2 * ‖y - x‖ / ‖y‖ := by
    have heq : ‖y‖ • (v - u) = (y - x) + (‖x‖ - ‖y‖) • u := by
      have hv1 : ‖y‖ • v = y := hy_eq.symm
      rw [smul_sub, hv1, sub_smul, ← hx_eq]; abel
    have h1 : ‖‖y‖ • (v - u)‖ ≤ 2 * ‖y - x‖ := by
      rw [heq]
      calc ‖(y - x) + (‖x‖ - ‖y‖) • u‖
          ≤ ‖y - x‖ + ‖(‖x‖ - ‖y‖) • u‖ := norm_add_le _ _
        _ = ‖y - x‖ + |‖x‖ - ‖y‖| := by rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
        _ ≤ ‖y - x‖ + ‖x - y‖ := add_le_add le_rfl (abs_norm_sub_norm_le x y)
        _ = 2 * ‖y - x‖ := by rw [norm_sub_rev x y]; ring
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hy_pos] at h1
    rw [le_div_iff₀ hy_pos]
    linarith
  have hterm1 : ‖‖x‖ ^ (1 - (k : ℤ)) • (g v - g u)‖ ≤
      2 * L * (‖x‖ ^ (1 - (k : ℤ)) / ‖y‖) * ‖y - x‖ := by
    have hx_pow_pos : 0 < ‖x‖ ^ (1 - (k : ℤ)) := zpow_pos hx_pos _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pow_pos]
    calc ‖x‖ ^ (1 - (k : ℤ)) * ‖g v - g u‖
        ≤ ‖x‖ ^ (1 - (k : ℤ)) * (L * ‖v - u‖) :=
          mul_le_mul_of_nonneg_left (hlip v u hv hu) hx_pow_pos.le
      _ ≤ ‖x‖ ^ (1 - (k : ℤ)) * (L * (2 * ‖y - x‖ / ‖y‖)) := by gcongr
      _ = 2 * L * (‖x‖ ^ (1 - (k : ℤ)) / ‖y‖) * ‖y - x‖ := by ring
  have hterm2 : ‖(‖y‖ ^ (1 - (k : ℤ)) - ‖x‖ ^ (1 - (k : ℤ))) • g v‖ ≤
      M * |(1 - (k : ℝ))| * max (‖x‖ ^ (-(k : ℤ))) (‖y‖ ^ (-(k : ℤ))) * ‖y - x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hpow := abs_zpow_one_sub_sub_le k hy_pos hx_pos
    rw [max_comm, abs_sub_comm ‖y‖ ‖x‖] at hpow
    have hnorm_diff : |‖x‖ - ‖y‖| ≤ ‖y - x‖ := by
      rw [← norm_sub_rev x y]; exact abs_norm_sub_norm_le x y
    calc |‖y‖ ^ (1 - (k : ℤ)) - ‖x‖ ^ (1 - (k : ℤ))| * ‖g v‖
        ≤ (|(1 - (k : ℝ))| * max (‖x‖ ^ (-(k : ℤ))) (‖y‖ ^ (-(k : ℤ))) * |‖x‖ - ‖y‖|) * M :=
          mul_le_mul hpow (hbdd v hv) (norm_nonneg _) (by positivity)
      _ ≤ (|(1 - (k : ℝ))| * max (‖x‖ ^ (-(k : ℤ))) (‖y‖ ^ (-(k : ℤ))) * ‖y - x‖) * M := by gcongr
      _ = M * |(1 - (k : ℝ))| * max (‖x‖ ^ (-(k : ℤ))) (‖y‖ ^ (-(k : ℤ))) * ‖y - x‖ := by ring
  rw [hsplit]
  calc ‖‖x‖ ^ (1 - (k : ℤ)) • (g v - g u) +
          (‖y‖ ^ (1 - (k : ℤ)) - ‖x‖ ^ (1 - (k : ℤ))) • g v‖
      ≤ ‖‖x‖ ^ (1 - (k : ℤ)) • (g v - g u)‖ +
          ‖(‖y‖ ^ (1 - (k : ℤ)) - ‖x‖ ^ (1 - (k : ℤ))) • g v‖ := norm_add_le _ _
    _ ≤ 2 * L * (‖x‖ ^ (1 - (k : ℤ)) / ‖y‖) * ‖y - x‖ +
          M * |(1 - (k : ℝ))| * max (‖x‖ ^ (-(k : ℤ))) (‖y‖ ^ (-(k : ℤ))) * ‖y - x‖ :=
        add_le_add hterm1 hterm2
    _ = _ := by ring

/-- Local Lipschitzness on `{x | x ≠ 0}` from Lemma 2.5. -/
private theorem locally_lipschitz_of_lemma25
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (k : ℕ) (g : X → Y) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x : X, x ≠ 0 → g (c • x) = c ^ (1 - (k : ℤ)) • g x)
    (hbdd : ∀ u : X, ‖u‖ = 1 → ‖g u‖ ≤ M)
    (hlip : ∀ u v : X, ‖u‖ = 1 → ‖v‖ = 1 → ‖g u - g v‖ ≤ L * ‖u - v‖) :
    ∀ x₀ ∈ ({x : X | x ≠ 0} : Set X),
      ∃ r > 0, ∃ K : NNReal, LipschitzOnWith K g (Metric.ball x₀ r) := by
  intro x₀ hx₀
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let r : ℝ := ‖x₀‖ / 2
  have hr_pos : 0 < r := half_pos hx₀_pos
  let rmin : ℝ := ‖x₀‖ / 2
  let rmax : ℝ := 3 * ‖x₀‖ / 2
  have hrmin_pos : 0 < rmin := half_pos hx₀_pos
  have hrmax_pos : 0 < rmax := by positivity
  let C1 : ℝ := max (rmin ^ (1 - (k : ℤ))) (rmax ^ (1 - (k : ℤ)))
  let C2 : ℝ := rmin ^ (-(k : ℤ))
  have hC1_pos : 0 < C1 := lt_of_lt_of_le (zpow_pos hrmin_pos _) (le_max_left _ _)
  have hC2_pos : 0 < C2 := zpow_pos hrmin_pos _
  let K_real : ℝ := 2 * L * (C1 / rmin) + M * |(1 - (k : ℝ))| * C2
  have hK_nn : 0 ≤ K_real := by positivity
  let K : NNReal := ⟨K_real, hK_nn⟩
  refine ⟨r, hr_pos, K, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y hy x hx
  have hball_bounds : ∀ z ∈ Metric.ball x₀ r, rmin ≤ ‖z‖ ∧ ‖z‖ ≤ rmax := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : ‖x₀‖ - ‖z‖ ≤ ‖z - x₀‖ := by
      have := norm_sub_le z (z - x₀)
      rw [sub_sub_cancel] at this
      linarith
    have h2 : ‖z‖ ≤ ‖z - x₀‖ + ‖x₀‖ := by
      have := norm_add_le (z - x₀) x₀
      rw [sub_add_cancel] at this
      exact this
    constructor <;> dsimp only [rmin, rmax, r] at * <;> linarith
  obtain ⟨hx_lo, hx_hi⟩ := hball_bounds x hx
  obtain ⟨hy_lo, hy_hi⟩ := hball_bounds y hy
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hrmin_pos hx_lo)
  have hy_ne : y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hrmin_pos hy_lo)
  have hpt := lemma25_pointwise k g hM hL hhom hbdd hlip hx_ne hy_ne
  -- Bound `‖x‖ ^ (1 - k) ≤ C1`, `‖y‖⁻¹ ≤ rmin⁻¹`, and `‖z‖ ^ (-k) ≤ C2`
  have hx_pow1 : ‖x‖ ^ (1 - (k : ℤ)) ≤ C1 := by
    cases k with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, zpow_one]
      exact hx_hi.trans (by
        dsimp only [C1]
        simp only [Nat.cast_zero, sub_zero, zpow_one]
        exact le_max_right _ _)
    | succ m =>
      have hneg : (1 - ((m + 1 : ℕ) : ℤ)) = -(m : ℤ) := by omega
      rw [hneg]
      have hle : ‖x‖ ^ (-(m : ℤ)) ≤ rmin ^ (-(m : ℤ)) := by
        rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
        exact inv_anti₀ (pow_pos hrmin_pos m) (pow_le_pow_left₀ hrmin_pos.le hx_lo m)
      have hC1_eq : rmin ^ (-(m : ℤ)) ≤ C1 := by
        dsimp only [C1]; rw [hneg]; exact le_max_left _ _
      exact hle.trans hC1_eq
  have hneg_pow : ∀ z : X, rmin ≤ ‖z‖ → ‖z‖ ^ (-(k : ℤ)) ≤ C2 := fun z hz => by
    dsimp only [C2]
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos hrmin_pos k) (pow_le_pow_left₀ hrmin_pos.le hz k)
  have hmax_le : max (‖x‖ ^ (-(k : ℤ))) (‖y‖ ^ (-(k : ℤ))) ≤ C2 :=
    max_le (hneg_pow x hx_lo) (hneg_pow y hy_lo)
  have hdiv_le : ‖x‖ ^ (1 - (k : ℤ)) / ‖y‖ ≤ C1 / rmin := by
    exact div_le_div₀ hC1_pos.le hx_pow1 hrmin_pos hy_lo
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖g y - g x‖
      ≤ (2 * L * (‖x‖ ^ (1 - (k : ℤ)) / ‖y‖) +
          M * |(1 - (k : ℝ))| * max (‖x‖ ^ (-(k : ℤ))) (‖y‖ ^ (-(k : ℤ)))) * ‖y - x‖ := hpt
    _ ≤ (2 * L * (C1 / rmin) + M * |(1 - (k : ℝ))| * C2) * ‖y - x‖ := by gcongr
    _ = (K : ℝ) * ‖y - x‖ := rfl

end MultilinearAndLemma25

/-! ## Section 2: Separable `Λ`-LT Case (Inductive Derivatives, Bounds, 1D Taylor) -/

section SeparableCase

/-- Norm recursion constants `M_0 = 1`, `M_{k+1} = k! * (3 * Λ)^k`. -/
private def derivBound (Λ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (k.factorial : ℝ) * (3 * Λ) ^ k

private theorem derivBound_nonneg {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) : 0 ≤ derivBound Λ k := by
  cases k with
  | zero => norm_num [derivBound]
  | succ m => dsimp only [derivBound]; positivity

private theorem derivBound_step {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    2 * ((k : ℝ) * derivBound Λ k * Λ) + derivBound Λ k * |(1 - (k : ℝ))| ≤
      derivBound Λ (k + 1) := by
  cases k with
  | zero =>
    simp [derivBound]
  | succ m =>
    have hΛ_pos : 0 < Λ := by linarith
    have habs : |(1 - ((m + 1 : ℕ) : ℝ))| = (m : ℝ) := by
      have h : (1 : ℝ) - ((m + 1 : ℕ) : ℝ) = -(m : ℝ) := by push_cast; ring
      rw [h, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
    rw [habs]
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Λ := by
      have h1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    have hM_nn : 0 ≤ derivBound Λ (m + 1) := derivBound_nonneg hΛ (m + 1)
    calc 2 * (((m + 1 : ℕ) : ℝ) * derivBound Λ (m + 1) * Λ) + derivBound Λ (m + 1) * (m : ℝ)
        ≤ 2 * (((m + 1 : ℕ) : ℝ) * derivBound Λ (m + 1) * Λ) +
            derivBound Λ (m + 1) * (((m + 1 : ℕ) : ℝ) * Λ) := by nlinarith
      _ = 3 * ((m + 1 : ℕ) : ℝ) * Λ * derivBound Λ (m + 1) := by ring
      _ = derivBound Λ (m + 2) := by
          simp only [derivBound, Nat.factorial_succ, Nat.cast_mul, pow_succ]
          ring

/-- Sphere Lipschitz bound `(c)` from `Iso`-equivariance, unit-sphere norm bound, and `Λ`-LT. -/
private theorem sphere_lip_of_iso_equiv
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Λ M : ℝ} (hM : 0 ≤ M) (hLT : IsLipschitzTransitive X Λ)
    {k : ℕ} (D : X → CMMap X k)
    (hiso : ∀ (T : X ≃ₗᵢ[ℝ] X) (x : X), x ≠ 0 → ∀ w : Fin k → X,
      D (T x) (fun i => T (w i)) = D x w)
    (hnorm : ∀ x : X, ‖x‖ = 1 → ‖D x‖ ≤ M)
    {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖D y - D x‖ ≤ (k : ℝ) * M * Λ * ‖y - x‖ := by
  have hx_ne : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx; exact zero_ne_one hx
  obtain ⟨T, hTxy, hTid⟩ := hLT x y hx hy
  have hΛ_nn : 0 ≤ Λ * ‖x - y‖ := (norm_nonneg _).trans hTid
  have hcoeff_nn : 0 ≤ (k : ℝ) * M * Λ * ‖y - x‖ := by
    rw [norm_sub_rev y x]
    have : 0 ≤ (k : ℝ) * M := mul_nonneg (Nat.cast_nonneg k) hM
    nlinarith
  refine ContinuousMultilinearMap.opNorm_le_bound hcoeff_nn fun w => ?_
  rw [sub_apply, Real.norm_eq_abs]
  have hDx_eq : D x w = D y (fun i => T (w i)) := by
    rw [← hTxy]
    exact (hiso T x hx_ne w).symm
  rw [hDx_eq]
  -- Telescope along coordinates `0, 1, ..., k - 1`
  let u : ℕ → Fin k → X := fun j i => if (i : ℕ) < j then T (w i) else w i
  have hu0 : u 0 = w := by ext i; simp [u]
  have huk : u k = fun i => T (w i) := by
    ext i
    simp [u, i.isLt]
  have hu_norm : ∀ j i, ‖u j i‖ = ‖w i‖ := fun j i => by
    dsimp only [u]
    split_ifs
    · exact T.norm_map (w i)
    · rfl
  have htele : D y w - D y (fun i => T (w i)) =
      ∑ j ∈ Finset.range k, (D y (u j) - D y (u (j + 1))) := by
    rw [← huk, ← hu0]
    clear hu0 huk hu_norm
    induction k with
    | zero => simp
    | succ m ih =>
      -- Direct telescoping for any `f : ℕ → ℝ`
      have hgen : ∀ (f : ℕ → ℝ) (n : ℕ), f 0 - f n = ∑ j ∈ Finset.range n, (f j - f (j + 1)) := by
        intro f n
        induction n with
        | zero => simp
        | succ r ihr => rw [Finset.sum_range_succ, ← ihr]; ring
      exact hgen (fun j => D y (u j)) (m + 1)
  rw [htele]
  have hstep : ∀ j ∈ Finset.range k,
      |D y (u j) - D y (u (j + 1))| ≤ M * (Λ * ‖y - x‖) * ∏ i : Fin k, ‖w i‖ := by
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    let jf : Fin k := ⟨j, hj_lt⟩
    have hupd1 : Function.update (u j) jf (w jf) = u j := by
      ext i
      by_cases hi : i = jf
      · subst hi; simp [u, jf]
      · simp [Function.update_of_ne hi]
    have hupd2 : Function.update (u j) jf (T (w jf)) = u (j + 1) := by
      ext i
      by_cases hi : i = jf
      · subst hi; simp [u, jf]
      · simp only [Function.update_of_ne hi, u]
        have hne : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
        have hiff : (i : ℕ) < j ↔ (i : ℕ) < j + 1 := by omega
        simp [hiff]
    have hdiff : D y (u j) - D y (u (j + 1)) =
        D y (Function.update (u j) jf (w jf - T (w jf))) := by
      conv_lhs => rw [← hupd1, ← hupd2]
      rw [← (D y).map_update_sub]
    rw [hdiff, ← Real.norm_eq_abs]
    have h1 := (D y).le_opNorm (Function.update (u j) jf (w jf - T (w jf)))
    have hprod : ∏ i : Fin k, ‖Function.update (u j) jf (w jf - T (w jf)) i‖ =
        ‖w jf - T (w jf)‖ * ∏ i ∈ Finset.univ.erase jf, ‖w i‖ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jf)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), hu_norm j i]
    have hTdiff : ‖w jf - T (w jf)‖ ≤ Λ * ‖y - x‖ * ‖w jf‖ := by
      have heq : w jf - T (w jf) = -(((T : X →L[ℝ] X) - ContinuousLinearMap.id ℝ X) (w jf)) := by
        simp
      rw [heq, norm_neg]
      calc ‖((T : X →L[ℝ] X) - ContinuousLinearMap.id ℝ X) (w jf)‖
          ≤ ‖(T : X →L[ℝ] X) - ContinuousLinearMap.id ℝ X‖ * ‖w jf‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (Λ * ‖x - y‖) * ‖w jf‖ := mul_le_mul_of_nonneg_right hTid (norm_nonneg _)
        _ = Λ * ‖y - x‖ * ‖w jf‖ := by rw [norm_sub_rev x y]
    have hprod_le : ‖w jf - T (w jf)‖ * ∏ i ∈ Finset.univ.erase jf, ‖w i‖ ≤
        (Λ * ‖y - x‖) * ∏ i : Fin k, ‖w i‖ := by
      calc ‖w jf - T (w jf)‖ * ∏ i ∈ Finset.univ.erase jf, ‖w i‖
          ≤ (Λ * ‖y - x‖ * ‖w jf‖) * ∏ i ∈ Finset.univ.erase jf, ‖w i‖ :=
            mul_le_mul_of_nonneg_right hTdiff (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = (Λ * ‖y - x‖) * (‖w jf‖ * ∏ i ∈ Finset.univ.erase jf, ‖w i‖) := by ring
        _ = (Λ * ‖y - x‖) * ∏ i : Fin k, ‖w i‖ := by
            rw [Finset.mul_prod_erase Finset.univ (fun i => ‖w i‖) (Finset.mem_univ jf)]
    calc ‖D y (Function.update (u j) jf (w jf - T (w jf)))‖
        ≤ ‖D y‖ * ∏ i : Fin k, ‖Function.update (u j) jf (w jf - T (w jf)) i‖ := h1
      _ = ‖D y‖ * (‖w jf - T (w jf)‖ * ∏ i ∈ Finset.univ.erase jf, ‖w i‖) := by rw [hprod]
      _ ≤ M * ((Λ * ‖y - x‖) * ∏ i : Fin k, ‖w i‖) :=
          mul_le_mul (hnorm y hy) hprod_le (by positivity) hM
      _ = M * (Λ * ‖y - x‖) * ∏ i : Fin k, ‖w i‖ := by ring
  calc |∑ j ∈ Finset.range k, (D y (u j) - D y (u (j + 1)))|
      ≤ ∑ j ∈ Finset.range k, |D y (u j) - D y (u (j + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range k, (M * (Λ * ‖y - x‖) * ∏ i : Fin k, ‖w i‖) :=
        Finset.sum_le_sum hstep
    _ = (k : ℝ) * M * Λ * ‖y - x‖ * ∏ i : Fin k, ‖w i‖ := by simp; ring

/-- Inductive bundle for the `k`-th directional derivative of the norm on a separable `Λ`-LT space. -/
private structure SeparableDerivData (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Λ : ℝ) (k : ℕ) where
  D : X → CMMap X k
  hiso : ∀ (T : X ≃ₗᵢ[ℝ] X) (x : X), x ≠ 0 → ∀ w : Fin k → X,
    D (T x) (fun i => T (w i)) = D x w
  hhom : ∀ (c : ℝ), 0 < c → ∀ x : X, x ≠ 0 → ∀ w : Fin k → X,
    D (c • x) w = c ^ (1 - (k : ℤ)) * D x w
  hnorm : ∀ x : X, ‖x‖ = 1 → ‖D x‖ ≤ derivBound Λ k

private theorem separableDerivData_hom_eq {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Λ : ℝ} {k : ℕ} (d : SeparableDerivData X Λ k) {c : ℝ} (hc : 0 < c) {x : X} (hx : x ≠ 0) :
    d.D (c • x) = c ^ (1 - (k : ℤ)) • d.D x := by
  ext w
  simp only [smul_apply, smul_eq_mul]
  exact d.hhom c hc x hx w

private theorem separableDerivData_norm_le {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Λ : ℝ} {k : ℕ} (d : SeparableDerivData X Λ k) {x : X} (hx : x ≠ 0) :
    ‖d.D x‖ ≤ derivBound Λ k * ‖x‖ ^ (1 - (k : ℤ)) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : X := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
  have hu_ne : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu; exact zero_ne_one hu
  have hxeq : x = ‖x‖ • u := by simp only [u, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  conv_lhs => rw [hxeq]
  rw [separableDerivData_hom_eq d hx_pos hu_ne, norm_smul, Real.norm_eq_abs,
    abs_of_pos (zpow_pos hx_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (d.hnorm u hu) (zpow_pos hx_pos _).le

private def separableDerivData_zero (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Λ : ℝ) : SeparableDerivData X Λ 0 where
  D x := constCMMap X ‖x‖
  hiso T x _ _ := by simp only [constCMMap_apply, T.norm_map]
  hhom c hc x _ _ := by
    simp only [constCMMap_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      Nat.cast_zero, sub_zero, zpow_one]
  hnorm x hx := (norm_constCMMap_le ‖x‖).trans (by rw [hx, abs_one]; rfl)

/-- One induction step `k → k + 1` in Cabello Sánchez Lemma 2.6, using `hDiff` once and
transporting via `Iso(X)`-transitivity and scaling. -/
private theorem separableDerivData_step
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [Nontrivial X]
    (hDiff : ExistsWeakStarGateauxMultilinear.{u})
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive X Λ)
    {k : ℕ} (d : SeparableDerivData X Λ k) :
    ∃ d' : SeparableDerivData X Λ (k + 1),
      ∀ (x : X), x ≠ 0 → ∀ (v : X) (w : Fin k → X),
        HasDerivAt (fun t : ℝ => d.D (x + t • v) w) (d'.D x (Fin.cons v w)) 0 := by
  have hM_nn : 0 ≤ derivBound Λ k := derivBound_nonneg hΛ k
  have hL_nn : 0 ≤ (k : ℝ) * derivBound Λ k * Λ := by positivity
  have hhom' : ∀ (c : ℝ), 0 < c → ∀ x : X, x ≠ 0 →
      d.D (c • x) = c ^ (1 - (k : ℤ)) • d.D x :=
    fun c hc x hx => separableDerivData_hom_eq d hc hx
  have hlip : ∀ u v : X, ‖u‖ = 1 → ‖v‖ = 1 →
      ‖d.D u - d.D v‖ ≤ (k : ℝ) * derivBound Λ k * Λ * ‖u - v‖ :=
    fun u v hu hv => by
      rw [norm_sub_rev (d.D u) (d.D v), norm_sub_rev u v]
      exact sphere_lip_of_iso_equiv hM_nn hLT d.D d.hiso d.hnorm hu hv
  let U : Set X := {x : X | x ≠ 0}
  have hU_open : IsOpen U := isOpen_ne
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : X)
  have hU_ne : U.Nonempty := ⟨e₀, he₀⟩
  have hloc : ∀ x ∈ U, ∃ r > 0, ∃ L : NNReal, LipschitzOnWith L d.D (Metric.ball x r) :=
    locally_lipschitz_of_lemma25 k d.D hM_nn hL_nn hhom' d.hnorm hlip
  obtain ⟨xStar, hxStar, DStar, hDStar⟩ := hDiff X k U hU_open hU_ne d.D hloc
  have hxStar_ne : xStar ≠ 0 := hxStar
  have hxStar_pos : 0 < ‖xStar‖ := norm_pos_iff.mpr hxStar_ne
  -- Transport weak*-Gâteaux differentiability from `xStar` to every `x ≠ 0`
  have hex_at : ∀ x : X, x ≠ 0 →
      ∃ Dx : CMMap X (k + 1), ∀ (v : X) (w : Fin k → X),
        HasDerivAt (fun t : ℝ => d.D (x + t • v) w) (Dx (Fin.cons v w)) 0 := by
    intro x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let uStar : X := ‖xStar‖⁻¹ • xStar
    let ux : X := ‖x‖⁻¹ • x
    have huStar : ‖uStar‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxStar_pos,
        inv_mul_cancel₀ hxStar_pos.ne']
    have hux : ‖ux‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
    obtain ⟨T, hTu, _⟩ := hLT uStar ux huStar hux
    let c : ℝ := ‖x‖ / ‖xStar‖
    have hc_pos : 0 < c := div_pos hx_pos hxStar_pos
    have hTx : c • T xStar = x := by
      have h1 : T xStar = ‖xStar‖ • ux := by
        have hxStar_eq : xStar = ‖xStar‖ • uStar := by
          simp only [uStar, smul_smul, mul_inv_cancel₀ hxStar_pos.ne', one_smul]
        conv_lhs => rw [hxStar_eq]
        rw [map_smul, hTu]
      rw [h1, smul_smul, show c * ‖xStar‖ = ‖x‖ by dsimp only [c]; field_simp [hxStar_pos.ne']]
      simp only [ux, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    let Dx : CMMap X (k + 1) := c ^ (-(k : ℤ)) • compIsoCMMap DStar T.symm
    refine ⟨Dx, fun v w => ?_⟩
    -- Express `d.D (x + t • v) w` near `t = 0` via `d.D (xStar + (t / c) • T.symm v) (T.symm ∘ w)`
    have hev : (fun t : ℝ => d.D (x + t • v) w) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => c ^ (1 - (k : ℤ)) * d.D (xStar + (t * c⁻¹) • T.symm v) (fun i => T.symm (w i))) := by
      have hopen : IsOpen {t : ℝ | xStar + (t * c⁻¹) • T.symm v ≠ 0} :=
        isOpen_ne.preimage (continuous_const.add
          ((continuous_id.mul continuous_const).smul continuous_const))
      have h0mem : (0 : ℝ) ∈ {t : ℝ | xStar + (t * c⁻¹) • T.symm v ≠ 0} := by
        simpa using hxStar_ne
      filter_upwards [hopen.mem_nhds h0mem] with t ht
      have harg : x + t • v = c • T (xStar + (t * c⁻¹) • T.symm v) := by
        rw [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_add, hTx, smul_smul]
        congr 2
        field_simp [hc_pos.ne']
      have hneT : T (xStar + (t * c⁻¹) • T.symm v) ≠ 0 := fun h0 =>
        ht (T.injective (h0.trans (map_zero T).symm))
      rw [harg, d.hhom c hc_pos _ hneT w]
      congr 1
      have hw_eq : w = fun i => T (T.symm (w i)) := funext fun i => (T.apply_symm_apply (w i)).symm
      conv_lhs => rw [hw_eq]
      exact d.hiso T (xStar + (t * c⁻¹) • T.symm v) ht (fun i => T.symm (w i))
    have hinner : HasDerivAt (fun t : ℝ => t * c⁻¹) c⁻¹ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const c⁻¹
    have hcomp : HasDerivAt
        (fun t : ℝ => d.D (xStar + (t * c⁻¹) • T.symm v) (fun i => T.symm (w i)))
        (DStar (Fin.cons (T.symm v) (fun i => T.symm (w i))) * c⁻¹) 0 := by
      have hbase : HasDerivAt (fun s : ℝ => d.D (xStar + s • T.symm v) (fun i => T.symm (w i)))
          (DStar (Fin.cons (T.symm v) (fun i => T.symm (w i)))) (0 * c⁻¹) := by
        rw [zero_mul]
        exact hDStar (T.symm v) (fun i => T.symm (w i))
      exact hbase.comp (0 : ℝ) hinner
    have hmul := hcomp.const_mul (c ^ (1 - (k : ℤ)))
    have hval : c ^ (1 - (k : ℤ)) * (DStar (Fin.cons (T.symm v) (fun i => T.symm (w i))) * c⁻¹) =
        Dx (Fin.cons v w) := by
      have hcons : (fun j : Fin (k + 1) => T.symm (Fin.cons (α := fun _ => X) v w j)) =
          Fin.cons (T.symm v) (fun i => T.symm (w i)) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp
      have hexp : c ^ (1 - (k : ℤ)) * c⁻¹ = c ^ (-(k : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hc_pos.ne']
        congr 1; omega
      simp only [Dx, smul_apply, smul_eq_mul, compIsoCMMap_apply, hcons]
      calc c ^ (1 - (k : ℤ)) * (DStar (Fin.cons (T.symm v) (fun i => T.symm (w i))) * c⁻¹)
          = (c ^ (1 - (k : ℤ)) * c⁻¹) * DStar (Fin.cons (T.symm v) (fun i => T.symm (w i))) := by ring
        _ = c ^ (-(k : ℤ)) * DStar (Fin.cons (T.symm v) (fun i => T.symm (w i))) := by rw [hexp]
    rw [hval] at hmul
    exact hmul.congr_of_eventuallyEq hev
  classical
  let D' : X → CMMap X (k + 1) := fun x =>
    if hx : x ≠ 0 then Classical.choose (hex_at x hx) else 0
  have hD'_deriv : ∀ x : X, x ≠ 0 → ∀ (v : X) (w : Fin k → X),
      HasDerivAt (fun t : ℝ => d.D (x + t • v) w) (D' x (Fin.cons v w)) 0 := by
    intro x hx v w
    dsimp only [D']
    split_ifs
    exact Classical.choose_spec (hex_at x hx) v w
  -- Iso-equivariance via `HasDerivAt.unique`
  have hD'_iso : ∀ (T : X ≃ₗᵢ[ℝ] X) (x : X), x ≠ 0 → ∀ u : Fin (k + 1) → X,
      D' (T x) (fun j => T (u j)) = D' x u := by
    intro T x hx u
    let v : X := u 0
    let w : Fin k → X := Fin.tail u
    have hu : u = Fin.cons v w := (Fin.cons_self_tail u).symm
    have hTu : (fun j : Fin (k + 1) => T (u j)) = Fin.cons (T v) (fun i => T (w i)) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp [v, w, Fin.tail]
    have hTx_ne : T x ≠ 0 := fun h0 => hx (T.injective (h0.trans (map_zero T).symm))
    have h1 := hD'_deriv (T x) hTx_ne (T v) (fun i => T (w i))
    have h2 := hD'_deriv x hx v w
    have hev : (fun t : ℝ => d.D (T x + t • T v) (fun i => T (w i))) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => d.D (x + t • v) w) := by
      have hopen : IsOpen {t : ℝ | x + t • v ≠ 0} :=
        isOpen_ne.preimage (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [hopen.mem_nhds (by simpa using hx)] with t ht
      rw [← map_smul, ← map_add]
      exact d.hiso T (x + t • v) ht w
    rw [hTu, hu]
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  -- `(1 - (k + 1))`-homogeneity via `HasDerivAt.unique`
  have hD'_hom : ∀ (c : ℝ), 0 < c → ∀ x : X, x ≠ 0 → ∀ u : Fin (k + 1) → X,
      D' (c • x) u = c ^ (1 - ((k + 1 : ℕ) : ℤ)) * D' x u := by
    intro c hc x hx u
    let v : X := u 0
    let w : Fin k → X := Fin.tail u
    have hu : u = Fin.cons v w := (Fin.cons_self_tail u).symm
    have hcx_ne : c • x ≠ 0 := smul_ne_zero hc.ne' hx
    have h1 := hD'_deriv (c • x) hcx_ne v w
    have hinner : HasDerivAt (fun t : ℝ => t * c⁻¹) c⁻¹ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const c⁻¹
    have hbase : HasDerivAt (fun s : ℝ => d.D (x + s • v) w) (D' x (Fin.cons v w)) (0 * c⁻¹) := by
      rw [zero_mul]
      exact hD'_deriv x hx v w
    have h2 : HasDerivAt (fun t : ℝ => c ^ (1 - (k : ℤ)) * d.D (x + (t * c⁻¹) • v) w)
        (c ^ (1 - (k : ℤ)) * (D' x (Fin.cons v w) * c⁻¹)) 0 :=
      (hbase.comp (0 : ℝ) hinner).const_mul (c ^ (1 - (k : ℤ)))
    have hev : (fun t : ℝ => d.D (c • x + t • v) w) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => c ^ (1 - (k : ℤ)) * d.D (x + (t * c⁻¹) • v) w) := by
      have hopen : IsOpen {t : ℝ | x + (t * c⁻¹) • v ≠ 0} :=
        isOpen_ne.preimage (continuous_const.add
          ((continuous_id.mul continuous_const).smul continuous_const))
      filter_upwards [hopen.mem_nhds (by simpa using hx)] with t ht
      have harg : c • x + t • v = c • (x + (t * c⁻¹) • v) := by
        rw [smul_add, smul_smul]
        congr 2; field_simp [hc.ne']
      rw [harg]
      exact d.hhom c hc (x + (t * c⁻¹) • v) ht w
    have heq := h1.unique (h2.congr_of_eventuallyEq hev)
    have hexp : c ^ (1 - (k : ℤ)) * c⁻¹ = c ^ (1 - ((k + 1 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hc.ne']
      congr 1; omega
    rw [hu, heq]
    calc c ^ (1 - (k : ℤ)) * (D' x (Fin.cons v w) * c⁻¹)
        = (c ^ (1 - (k : ℤ)) * c⁻¹) * D' x (Fin.cons v w) := by ring
      _ = c ^ (1 - ((k + 1 : ℕ) : ℤ)) * D' x (Fin.cons v w) := by rw [hexp]
  -- Sharp derivative norm bound `‖D' x‖ ≤ derivBound Λ (k + 1)` on `S_X` via Lemma 2.5
  have hD'_norm : ∀ x : X, ‖x‖ = 1 → ‖D' x‖ ≤ derivBound Λ (k + 1) := by
    intro x hx
    have hx_ne : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx; exact zero_ne_one hx
    refine ContinuousMultilinearMap.opNorm_le_bound (derivBound_nonneg hΛ (k + 1)) fun u => ?_
    let v : X := u 0
    let w : Fin k → X := Fin.tail u
    have hu : u = Fin.cons v w := (Fin.cons_self_tail u).symm
    have hprod : ∏ j : Fin (k + 1), ‖u j‖ = ‖v‖ * ∏ i : Fin k, ‖w i‖ :=
      Fin.prod_univ_succ fun j => ‖u j‖
    rw [hprod, hu, Real.norm_eq_abs]
    let seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hseq_pos : ∀ n, 0 < seq n := fun n => by dsimp only [seq]; positivity
    have hseq_lim : Tendsto seq atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hderiv := hD'_deriv x hx_ne v w
    have hquot_lim : Tendsto (fun n => (d.D (x + seq n • v) w - d.D x w) / seq n) atTop
        (𝓝 (D' x (Fin.cons v w))) := by
      have hten := (hasDerivAt_iff_tendsto.mp hderiv).comp hseq_lim
      rw [Metric.tendsto_atTop] at hten ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hten ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hN n hn
      simp only [Function.comp_apply, sub_zero, zero_smul, add_zero, Real.dist_eq,
        Real.norm_eq_abs, smul_eq_mul, abs_of_pos (hseq_pos n)] at h1 ⊢
      have heq : (d.D (x + seq n • v) w - d.D x w) / seq n - D' x (Fin.cons v w) =
          (seq n)⁻¹ * (d.D (x + seq n • v) w - d.D x w - seq n * D' x (Fin.cons v w)) := by
        field_simp [(hseq_pos n).ne']
      rw [heq, abs_mul, abs_inv, abs_of_pos (hseq_pos n)]
      simpa only [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hseq_pos n).le) (abs_nonneg _))] using h1
    have hnorm_lim : Tendsto (fun n => ‖x + seq n • v‖) atTop (𝓝 (1 : ℝ)) := by
      have h1 : Tendsto (fun n => x + seq n • v) atTop (𝓝 x) := by
        simpa only [zero_smul, add_zero] using
          (tendsto_const_nhds (x := x)).add (hseq_lim.smul (tendsto_const_nhds (x := v)))
      simpa only [hx] using h1.norm
    let L_S : ℝ := (k : ℝ) * derivBound Λ k * Λ
    let rhs : ℕ → ℝ := fun n =>
      (2 * L_S / ‖x + seq n • v‖ +
        derivBound Λ k * |(1 - (k : ℝ))| * max 1 (‖x + seq n • v‖ ^ (-(k : ℤ)))) *
        (‖v‖ * ∏ i : Fin k, ‖w i‖)
    have hrhs_lim : Tendsto rhs atTop
        (𝓝 ((2 * L_S + derivBound Λ k * |(1 - (k : ℝ))|) * (‖v‖ * ∏ i : Fin k, ‖w i‖))) := by
      have hdiv : Tendsto (fun n => 2 * L_S / ‖x + seq n • v‖) atTop (𝓝 (2 * L_S)) := by
        have hinv : Tendsto (fun n => ‖x + seq n • v‖⁻¹) atTop (𝓝 (1 : ℝ)) := by
          simpa only [inv_one] using hnorm_lim.inv₀ one_ne_zero
        simpa only [div_eq_mul_inv, mul_one] using hinv.const_mul (2 * L_S)
      have hpow : Tendsto (fun n => ‖x + seq n • v‖ ^ (-(k : ℤ))) atTop (𝓝 (1 : ℝ)) := by
        have h1 : Tendsto (fun n => (‖x + seq n • v‖ ^ k)⁻¹) atTop (𝓝 (((1 : ℝ) ^ k)⁻¹)) :=
          (hnorm_lim.pow k).inv₀ (by simp)
        simpa only [zpow_neg, zpow_natCast, one_pow, inv_one] using h1
      have hmax : Tendsto (fun n => max (1 : ℝ) (‖x + seq n • v‖ ^ (-(k : ℤ)))) atTop (𝓝 (1 : ℝ)) := by
        simpa only [max_self] using (tendsto_const_nhds (x := (1 : ℝ))).max hpow
      have hcomb : Tendsto (fun n => 2 * L_S / ‖x + seq n • v‖ +
          derivBound Λ k * |(1 - (k : ℝ))| * max (1 : ℝ) (‖x + seq n • v‖ ^ (-(k : ℤ))))
          atTop (𝓝 (2 * L_S + derivBound Λ k * |(1 - (k : ℝ))|)) := by
        simpa only [mul_one] using hdiv.add (hmax.const_mul (derivBound Λ k * |(1 - (k : ℝ))|))
      exact hcomb.mul_const (‖v‖ * ∏ i : Fin k, ‖w i‖)
    have hev_le : ∀ᶠ n in atTop, |(d.D (x + seq n • v) w - d.D x w) / seq n| ≤ rhs n := by
      have hpos_ev : ∀ᶠ n in atTop, (0 : ℝ) < ‖x + seq n • v‖ :=
        hnorm_lim.eventually (Ioi_mem_nhds one_pos)
      filter_upwards [hpos_ev] with n hn_pos
      have hy_ne : x + seq n • v ≠ 0 := norm_pos_iff.mp hn_pos
      have hpt := lemma25_pointwise k d.D hM_nn hL_nn hhom' d.hnorm hlip hx_ne hy_ne
      rw [hx, one_zpow, one_zpow, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hseq_pos n)] at hpt
      have hdiff_w : |d.D (x + seq n • v) w - d.D x w| ≤
          ‖d.D (x + seq n • v) - d.D x‖ * ∏ i : Fin k, ‖w i‖ := by
        rw [← sub_apply, ← Real.norm_eq_abs]
        exact (d.D (x + seq n • v) - d.D x).le_opNorm w
      rw [abs_div, abs_of_pos (hseq_pos n), div_le_iff₀ (hseq_pos n)]
      calc |d.D (x + seq n • v) w - d.D x w|
          ≤ ‖d.D (x + seq n • v) - d.D x‖ * ∏ i : Fin k, ‖w i‖ := hdiff_w
        _ ≤ ((2 * L_S * (1 / ‖x + seq n • v‖) +
              derivBound Λ k * |(1 - (k : ℝ))| * max 1 (‖x + seq n • v‖ ^ (-(k : ℤ)))) *
              (seq n * ‖v‖)) * ∏ i : Fin k, ‖w i‖ :=
            mul_le_mul_of_nonneg_right hpt (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = rhs n * seq n := by dsimp only [rhs]; ring
    have hlim_le : |D' x (Fin.cons v w)| ≤
        (2 * L_S + derivBound Λ k * |(1 - (k : ℝ))|) * (‖v‖ * ∏ i : Fin k, ‖w i‖) :=
      le_of_tendsto_of_tendsto hquot_lim.abs hrhs_lim hev_le
    exact hlim_le.trans (mul_le_mul_of_nonneg_right (derivBound_step hΛ k)
      (mul_nonneg (norm_nonneg v) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
  exact ⟨⟨D', hD'_iso, hD'_hom, hD'_norm⟩, hD'_deriv⟩

/-- Full sequence of directional derivatives `D_k` of the norm on a separable `Λ`-LT space. -/
private structure SeparableDerivSeq (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Λ : ℝ) where
  data : ∀ k : ℕ, SeparableDerivData X Λ k
  hderiv : ∀ (k : ℕ) (x : X), x ≠ 0 → ∀ (v : X) (w : Fin k → X),
    HasDerivAt (fun t : ℝ => (data k).D (x + t • v) w) ((data (k + 1)).D x (Fin.cons v w)) 0
  hzero : ∀ x : X, (data 0).D x = constCMMap X ‖x‖

private theorem exists_separableDerivSeq
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [Nontrivial X]
    (hDiff : ExistsWeakStarGateauxMultilinear.{u})
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive X Λ) :
    Nonempty (SeparableDerivSeq X Λ) := by
  let stepFn : ∀ (k : ℕ) (d : SeparableDerivData X Λ k),
      {d' : SeparableDerivData X Λ (k + 1) //
        ∀ (x : X), x ≠ 0 → ∀ (v : X) (w : Fin k → X),
          HasDerivAt (fun t : ℝ => d.D (x + t • v) w) (d'.D x (Fin.cons v w)) 0} :=
    fun k d =>
      ⟨Classical.choose (separableDerivData_step hDiff hΛ hLT d),
       Classical.choose_spec (separableDerivData_step hDiff hΛ hLT d)⟩
  let seq : ∀ k : ℕ, SeparableDerivData X Λ k :=
    Nat.rec (separableDerivData_zero X Λ) (fun k prev => (stepFn k prev).1)
  refine ⟨⟨seq, fun k => (stepFn k (seq k)).2, fun _ => rfl⟩⟩

/-- 1D Taylor integral remainder and series convergence on `‖h‖ < 1 / (3 * Λ + 1)`
for any `SeparableDerivSeq X Λ`. -/
private theorem hasSum_taylor_of_separableDerivSeq
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (S : SeparableDerivSeq X Λ)
    {x h : X} (hx : ‖x‖ = 1) (hh : ‖h‖ < 1 / (3 * Λ + 1)) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (S.data k).D x (fun _ => h)) ‖x + h‖ := by
  have hΛ_pos : 0 < Λ := by linarith
  have hh_lt1 : ‖h‖ < 1 := hh.trans (by
    rw [div_lt_one (by linarith : (0 : ℝ) < 3 * Λ + 1)]; linarith)
  have hseg_lower : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 1 - t * ‖h‖ ≤ ‖x + t • h‖ := fun t ht0 _ => by
    have h1 : ‖x‖ - ‖t • h‖ ≤ ‖x + t • h‖ := by
      have := norm_sub_le (x + t • h) (t • h)
      rw [add_sub_cancel_right] at this
      linarith
    rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at h1
    exact h1
  have hseg_pos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 < ‖x + t • h‖ := fun t ht0 ht1 => by
    have h1 := hseg_lower t ht0 ht1
    have h2 : t * ‖h‖ < 1 := by nlinarith [norm_nonneg h]
    linarith
  have hseg_ne : ∀ t ∈ Set.uIcc (0 : ℝ) 1, x + t • h ≠ 0 := fun t ht => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact norm_pos_iff.mp (hseg_pos t ht.1 ht.2)
  -- Define `φ k t := (S.data k).D (x + t • h) (fun _ => h)`
  let φ : ℕ → ℝ → ℝ := fun k t => (S.data k).D (x + t • h) (fun _ => h)
  have hφ_deriv : ∀ (k : ℕ) (t : ℝ), t ∈ Set.uIcc (0 : ℝ) 1 →
      HasDerivAt (φ k) (φ (k + 1) t) t := by
    intro k t ht
    have hne : x + t • h ≠ 0 := hseg_ne t ht
    have h0 := S.hderiv k (x + t • h) hne h (fun _ => h)
    have hcons : Fin.cons h (fun _ : Fin k => h) = (fun _ : Fin (k + 1) => h) := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp
    rw [hcons] at h0
    have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have h0' : HasDerivAt (fun s : ℝ => (S.data k).D ((x + t • h) + s • h) (fun _ => h))
        ((S.data (k + 1)).D (x + t • h) (fun _ => h)) (t - t) := by
      rw [sub_self]; exact h0
    have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - t) t h0' hshift
    have heq : ((fun s : ℝ => (S.data k).D ((x + t • h) + s • h) (fun _ => h)) ∘
        fun s : ℝ => s - t) = φ k := by
      ext s
      simp only [Function.comp_apply]
      have harg : (x + t • h) + (s - t) • h = x + s • h := by
        rw [sub_smul]; abel
      rw [harg]
    rw [heq, mul_one] at hcomp
    exact hcomp
  have hφ_cont : ∀ k : ℕ, ContinuousOn (φ k) (Set.uIcc (0 : ℝ) 1) := by
    intro k t ht
    exact (hφ_deriv k t ht).continuousAt.continuousWithinAt
  -- Iterated 1D integration by parts: exact integral form of Taylor remainder
  have htaylor : ∀ n : ℕ,
      ‖x + h‖ - ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * (S.data k).D x (fun _ => h) =
        ∫ t in (0 : ℝ)..1, ((1 - t) ^ n / (n.factorial : ℝ)) * φ (n + 1) t := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
        Nat.cast_one, inv_one, one_mul, pow_zero, div_one]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hφ_deriv 0 t ht) (hφ_cont 1).intervalIntegrable
      have hφ0_1 : φ 0 1 = ‖x + h‖ := by
        simp only [φ, one_smul, S.hzero, constCMMap_apply]
      have hφ0_0 : φ 0 0 = (S.data 0).D x (fun _ => h) := by simp [φ]
      rw [hφ0_1, hφ0_0] at hftc
      exact hftc.symm
    | succ m ih =>
      rw [Finset.sum_range_succ]
      let F : ℝ → ℝ := fun t => ((1 - t) ^ (m + 1) / ((m + 1).factorial : ℝ)) * φ (m + 1) t
      let g1 : ℝ → ℝ := fun t => ((1 - t) ^ m / (m.factorial : ℝ)) * φ (m + 1) t
      let g2 : ℝ → ℝ := fun t => ((1 - t) ^ (m + 1) / ((m + 1).factorial : ℝ)) * φ (m + 2) t
      have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (-g1 t + g2 t) t := by
        intro t ht
        have hsub : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
          (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ (m + 1))
            (((m + 1 : ℕ) : ℝ) * (1 - t) ^ m * (0 - 1)) t :=
          hsub.pow (m + 1)
        have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (m + 1) / ((m + 1).factorial : ℝ))
            (-((1 - t) ^ m / (m.factorial : ℝ))) t := by
          convert h1.div_const ((m + 1).factorial : ℝ) using 1
          have hfact : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_succ m
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          rw [hfact]
          field_simp [hm1]
          ring
        have hprod : HasDerivAt F
            (-((1 - t) ^ m / (m.factorial : ℝ)) * φ (m + 1) t +
              ((1 - t) ^ (m + 1) / ((m + 1).factorial : ℝ)) * φ (m + 2) t) t :=
          h2.mul (hφ_deriv (m + 1) t ht)
        convert hprod using 1
        simp only [g1, g2]; ring
      have hg1_int : IntervalIntegrable g1 MeasureTheory.volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        exact (((continuous_const.sub continuous_id).pow m).div_const _).continuousOn.mul
          (hφ_cont (m + 1))
      have hg2_int : IntervalIntegrable g2 MeasureTheory.volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        exact (((continuous_const.sub continuous_id).pow (m + 1)).div_const _).continuousOn.mul
          (hφ_cont (m + 2))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        (hg1_int.neg.add hg2_int)
      have hadd_int : ∫ y in (0 : ℝ)..1, (-g1 y + g2 y) =
          (-∫ y in (0 : ℝ)..1, g1 y) + ∫ y in (0 : ℝ)..1, g2 y := by
        have h1 : ∫ y in (0 : ℝ)..1, ((-g1) y + g2 y) =
            (∫ y in (0 : ℝ)..1, (-g1) y) + ∫ y in (0 : ℝ)..1, g2 y :=
          intervalIntegral.integral_add hg1_int.neg hg2_int
        have h2 : ∫ y in (0 : ℝ)..1, (-g1) y = -∫ y in (0 : ℝ)..1, g1 y :=
          intervalIntegral.integral_neg
        exact h1.trans (by rw [h2])
      rw [hadd_int] at hftc
      have hF1 : F 1 = 0 := by simp [F]
      have hF0 : F 0 = ((m + 1).factorial : ℝ)⁻¹ * (S.data (m + 1)).D x (fun _ => h) := by
        simp [F, φ, div_eq_inv_mul]
      rw [hF1, hF0, zero_sub] at hftc
      have hstep_int : ∫ t in (0 : ℝ)..1, g1 t =
          ((m + 1).factorial : ℝ)⁻¹ * (S.data (m + 1)).D x (fun _ => h) +
            ∫ t in (0 : ℝ)..1, g2 t := by linarith
      have ih' : ‖x + h‖ - ∑ k ∈ Finset.range (m + 1), (k.factorial : ℝ)⁻¹ * (S.data k).D x (fun _ => h) =
          ∫ t in (0 : ℝ)..1, g1 t := ih
      linarith
  -- Remainder bound `|r_n| ≤ (3 * Λ)^n * ‖h‖^(n + 1)`
  have hrem_bound : ∀ n : ℕ,
      |‖x + h‖ - ∑ k ∈ Finset.range (n + 1), (k.factorial : ℝ)⁻¹ * (S.data k).D x (fun _ => h)| ≤
        (3 * Λ) ^ n * ‖h‖ ^ (n + 1) := by
    intro n
    rw [htaylor n, ← Real.norm_eq_abs]
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖((1 - t) ^ n / (n.factorial : ℝ)) * φ (n + 1) t‖ ≤ (3 * Λ) ^ n * ‖h‖ ^ (n + 1) := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2
      have hden_pos : 0 < 1 - t * ‖h‖ := by nlinarith [norm_nonneg h]
      have hne : x + t • h ≠ 0 := norm_pos_iff.mp (hseg_pos t ht0 ht1)
      have hD_norm := separableDerivData_norm_le (S.data (n + 1)) hne
      have hexp : (1 - ((n + 1 : ℕ) : ℤ)) = -(n : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast] at hD_norm
      have hφ_bound : |φ (n + 1) t| ≤
          ((n.factorial : ℝ) * (3 * Λ) ^ n * ((1 - t * ‖h‖) ^ n)⁻¹) * ‖h‖ ^ (n + 1) := by
        have h1 : ‖(S.data (n + 1)).D (x + t • h) (fun _ => h)‖ ≤
            ‖(S.data (n + 1)).D (x + t • h)‖ * ∏ _i : Fin (n + 1), ‖h‖ :=
          ((S.data (n + 1)).D (x + t • h)).le_opNorm _
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at h1
        have hinv_le : (‖x + t • h‖ ^ n)⁻¹ ≤ ((1 - t * ‖h‖) ^ n)⁻¹ :=
          inv_anti₀ (pow_pos hden_pos n) (pow_le_pow_left₀ hden_pos.le (hseg_lower t ht0 ht1) n)
        have hD_le : ‖(S.data (n + 1)).D (x + t • h)‖ ≤
            (n.factorial : ℝ) * (3 * Λ) ^ n * ((1 - t * ‖h‖) ^ n)⁻¹ :=
          hD_norm.trans (mul_le_mul_of_nonneg_left hinv_le (by dsimp only [derivBound]; positivity))
        exact h1.trans (mul_le_mul_of_nonneg_right hD_le (pow_nonneg (norm_nonneg h) _))
      have hfrac_le : (1 - t) ^ n * ((1 - t * ‖h‖) ^ n)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (pow_pos hden_pos n)]
        exact pow_le_pow_left₀ (by linarith) (by nlinarith [norm_nonneg h]) n
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 - t) ^ n / (n.factorial : ℝ))]
      calc ((1 - t) ^ n / (n.factorial : ℝ)) * |φ (n + 1) t|
          ≤ ((1 - t) ^ n / (n.factorial : ℝ)) *
              (((n.factorial : ℝ) * (3 * Λ) ^ n * ((1 - t * ‖h‖) ^ n)⁻¹) * ‖h‖ ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left hφ_bound (by positivity)
        _ = ((1 - t) ^ n * ((1 - t * ‖h‖) ^ n)⁻¹) * ((3 * Λ) ^ n * ‖h‖ ^ (n + 1)) := by
            have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            field_simp [hfn]
        _ ≤ 1 * ((3 * Λ) ^ n * ‖h‖ ^ (n + 1)) :=
            mul_le_mul_of_nonneg_right hfrac_le (by positivity)
        _ = (3 * Λ) ^ n * ‖h‖ ^ (n + 1) := one_mul _
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simpa only [sub_zero, abs_one, mul_one] using hle
  -- Geometric decay `(3 * Λ)^n * ‖h‖^(n + 1) → 0` gives `HasSum`
  have hgeom_lim : Tendsto (fun n : ℕ => (3 * Λ) ^ n * ‖h‖ ^ (n + 1)) atTop (𝓝 (0 : ℝ)) := by
    have hratio_lt : 3 * Λ * ‖h‖ < 1 := by
      have h1 : ‖h‖ * (3 * Λ + 1) < 1 := (lt_div_iff₀ (by linarith)).mp hh
      nlinarith [norm_nonneg h]
    have hbase := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 3 * Λ * ‖h‖) hratio_lt
    have heq : (fun n : ℕ => (3 * Λ) ^ n * ‖h‖ ^ (n + 1)) =
        fun n => (3 * Λ * ‖h‖) ^ n * ‖h‖ := by
      ext n; rw [mul_pow, pow_succ]; ring
    rw [heq]
    simpa only [zero_mul] using hbase.mul_const ‖h‖
  have hpart_lim : Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ * (S.data k).D x (fun _ => h))
      atTop (𝓝 ‖x + h‖) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hgeom_lim ε hε
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have hmN : N ≤ m := by omega
    have h1 := hrem_bound m
    have h2 := hN m hmN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    rw [Real.dist_eq, abs_sub_comm]
    exact h1.trans_lt h2
  -- Show absolute summability so `HasSum` follows from convergence of partial sums
  have hsumm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (S.data k).D x (fun _ => h)) := by
    have hratio_lt : 3 * Λ * ‖h‖ < 1 := by
      have h1 : ‖h‖ * (3 * Λ + 1) < 1 := (lt_div_iff₀ (by linarith)).mp hh
      nlinarith [norm_nonneg h]
    refine Summable.of_norm_bounded (g := fun k : ℕ => (3 * Λ * ‖h‖) ^ k)
      (summable_geometric_of_lt_one (by positivity) hratio_lt) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k.factorial : ℝ)⁻¹)]
    have hnorm_k : |(S.data k).D x (fun _ => h)| ≤ derivBound Λ k * ‖h‖ ^ k := by
      have h1 := ((S.data k).D x).le_opNorm (fun _ : Fin k => h)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right ((S.data k).hnorm x hx) (pow_nonneg (norm_nonneg h) k))
    cases k with
    | zero =>
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero]
      simpa [derivBound] using hnorm_k
    | succ m =>
      have hcoef : ((m + 1).factorial : ℝ)⁻¹ * derivBound Λ (m + 1) ≤ (3 * Λ) ^ (m + 1) := by
        simp only [derivBound, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have h1 : (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))⁻¹ * ((m.factorial : ℝ) * (3 * Λ) ^ m) =
            (3 * Λ) ^ m / ((m + 1 : ℕ) : ℝ) := by
          field_simp [hfm]
        rw [h1, div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
        have h3 : (1 : ℝ) ≤ (3 * Λ) * ((m + 1 : ℕ) : ℝ) := by
          have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 3 * Λ) m]
      calc ((m + 1).factorial : ℝ)⁻¹ * |(S.data (m + 1)).D x (fun _ => h)|
          ≤ ((m + 1).factorial : ℝ)⁻¹ * (derivBound Λ (m + 1) * ‖h‖ ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left hnorm_k (by positivity)
        _ = (((m + 1).factorial : ℝ)⁻¹ * derivBound Λ (m + 1)) * ‖h‖ ^ (m + 1) := by ring
        _ ≤ (3 * Λ) ^ (m + 1) * ‖h‖ ^ (m + 1) :=
            mul_le_mul_of_nonneg_right hcoef (pow_nonneg (norm_nonneg h) _)
        _ = (3 * Λ * ‖h‖) ^ (m + 1) := (mul_pow _ _ _).symm
  have hsum_eq := tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat hpart_lim
  rw [← hsum_eq]
  exact hsumm.hasSum

end SeparableCase

/-! ## Section 3: Separable `(2 * Λ)`-LT Subspace Closure and General `X` -/

section NonSeparableTransfer

/-- Elementary geometric Cauchy criterion: `‖f (n+1) - f n‖ ≤ C * (1/2)^(n+2)` implies `CauchySeq f`. -/
private theorem cauchySeq_of_half_pow_bound
    {E : Type*} [NormedAddCommGroup E] {C : ℝ} (hC : 0 ≤ C) {f : ℕ → E}
    (hf : ∀ n, ‖f (n + 1) - f n‖ ≤ C * (1 / 2 : ℝ) ^ (n + 2)) : CauchySeq f := by
  have hgeo_sum : ∀ m k, m ≤ k →
      ∑ j ∈ Finset.Ico m k, (1 / 2 : ℝ) ^ (j + 2) =
        (1 / 2 : ℝ) ^ (m + 1) - (1 / 2 : ℝ) ^ (k + 1) := by
    intro m k hmk
    induction k with
    | zero =>
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmk
      subst hm0; simp
    | succ r ih =>
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · simp
      · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]
        ring
  have htele_sum : ∀ m k, m ≤ k → f k - f m = ∑ j ∈ Finset.Ico m k, (f (j + 1) - f j) := by
    intro m k hmk
    induction k with
    | zero =>
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmk
      subst hm0; simp
    | succ r ih =>
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · simp
      · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ← ih (Nat.lt_succ_iff.mp hlt)]
        abel
  have htele : ∀ m k, m ≤ k → ‖f k - f m‖ ≤ C * (1 / 2 : ℝ) ^ (m + 1) := by
    intro m k hmk
    have hgeo : ∑ j ∈ Finset.Ico m k, (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      rw [hgeo_sum m k hmk]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
    rw [htele_sum m k hmk]
    calc ‖∑ j ∈ Finset.Ico m k, (f (j + 1) - f j)‖
        ≤ ∑ j ∈ Finset.Ico m k, ‖f (j + 1) - f j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico m k, (C * (1 / 2 : ℝ) ^ (j + 2)) :=
          Finset.sum_le_sum fun j _ => hf j
      _ = C * ∑ j ∈ Finset.Ico m k, (1 / 2 : ℝ) ^ (j + 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (1 / 2 : ℝ) ^ (m + 1) := mul_le_mul_of_nonneg_left hgeo hC
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hlim0 : Tendsto (fun m : ℕ => C * (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa only [mul_zero] using h1.const_mul C
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim0.eventually (Iio_mem_nhds hε))
  refine ⟨N, fun m hm k hk => ?_⟩
  rw [dist_eq_norm]
  rcases le_total m k with hmk | hkm
  · rw [norm_sub_rev]
    exact (htele m k hmk).trans_lt (hN m hm)
  · exact (htele k m hkm).trans_lt (hN k hk)

/-- Infinite-product completion on a real Banach space for `Λ ≥ 1`. Suppose every distinct
unit pair `x, y` at distance `d` admits a surjective linear isometry `S` with `‖S x - y‖ < d/4`
and `‖S - I‖ ≤ 5Λd/4`. For every `r > 0`, also assume that each unit pair at distance less
than `r` admits such a step with error `< r/2` and cost `≤ 3Λr/2`. This gives `2Λ`-LT. -/
private theorem isLipschitzTransitive_of_step_isometries
    {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hstep0_all : ∀ x y : Z, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y →
      ∃ S₀ : Z ≃ₗᵢ[ℝ] Z, ‖S₀ x - y‖ < ‖x - y‖ / 4 ∧
        ‖(S₀ : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z‖ ≤ (5 / 4) * Λ * ‖x - y‖)
    (hstep_all : ∀ (w y : Z) (r : ℝ), ‖w‖ = 1 → ‖y‖ = 1 → 0 < r → ‖w - y‖ < r →
      ∃ S : Z ≃ₗᵢ[ℝ] Z, ‖S w - y‖ < r / 2 ∧
        ‖(S : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z‖ ≤ (3 / 2) * Λ * r) :
    IsLipschitzTransitive Z (2 * Λ) := by
  classical
  intro x y hx hy
  by_cases hxy : x = y
  · subst hxy
    refine ⟨LinearIsometryEquiv.refl ℝ Z, rfl, ?_⟩
    simp
  let η : ℝ := ‖x - y‖
  have hη_pos : 0 < η := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hstep0 := hstep0_all x y hx hy hxy
  let P0 : Z ≃ₗᵢ[ℝ] Z := Classical.choose hstep0
  have hP0_close : ‖P0 x - y‖ < (1 / 2 : ℝ) ^ 2 * η := by
    have h1 := (Classical.choose_spec hstep0).1
    linarith
  have hP0_id : ‖(P0 : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z‖ ≤ (5 / 4) * Λ * η :=
    (Classical.choose_spec hstep0).2
  let stepP : ∀ (n : ℕ) (prev : {P : Z ≃ₗᵢ[ℝ] Z // ‖P x - y‖ < (1 / 2 : ℝ) ^ (n + 2) * η}),
      {P' : Z ≃ₗᵢ[ℝ] Z //
        ‖P' x - y‖ < (1 / 2 : ℝ) ^ (n + 3) * η ∧
        ∃ S : Z ≃ₗᵢ[ℝ] Z, P' = prev.1.trans S ∧
          ‖(S : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z‖ ≤
            (3 / 2) * Λ * ((1 / 2 : ℝ) ^ (n + 2) * η)} := fun n prev => by
    have hst := hstep_all (prev.1 x) y ((1 / 2 : ℝ) ^ (n + 2) * η)
      (by rw [prev.1.norm_map, hx]) hy (by positivity) prev.2
    let S := Classical.choose hst
    have hS := Classical.choose_spec hst
    refine ⟨prev.1.trans S, ?_, S, rfl, hS.2⟩
    change ‖S (prev.1 x) - y‖ < (1 / 2 : ℝ) ^ (n + 3) * η
    have hpow : (1 / 2 : ℝ) ^ (n + 2) * η / 2 = (1 / 2 : ℝ) ^ (n + 3) * η := by
      rw [pow_succ]; ring
    linarith [hS.1]
  let Psub : ∀ n : ℕ, {P : Z ≃ₗᵢ[ℝ] Z // ‖P x - y‖ < (1 / 2 : ℝ) ^ (n + 2) * η} :=
    Nat.rec ⟨P0, hP0_close⟩ fun n prev => ⟨(stepP n prev).1, (stepP n prev).2.1⟩
  let P : ℕ → Z ≃ₗᵢ[ℝ] Z := fun n => (Psub n).1
  have hP_close : ∀ n, ‖P n x - y‖ < (1 / 2 : ℝ) ^ (n + 2) * η := fun n => (Psub n).2
  have hP_step : ∀ n, ∃ S : Z ≃ₗᵢ[ℝ] Z, P (n + 1) = (P n).trans S ∧
      ‖(S : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z‖ ≤
        (3 / 2) * Λ * ((1 / 2 : ℝ) ^ (n + 2) * η) := fun n => (stepP n (Psub n)).2.2
  let Pc : ℕ → Z →L[ℝ] Z := fun n => (P n : Z →L[ℝ] Z)
  let Qc : ℕ → Z →L[ℝ] Z := fun n => ((P n).symm : Z →L[ℝ] Z)
  have hPc_step : ∀ n, ‖Pc (n + 1) - Pc n‖ ≤ (3 / 2) * Λ * η * (1 / 2 : ℝ) ^ (n + 2) := by
    intro n
    obtain ⟨S, hPS, hSid⟩ := hP_step n
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    have heq : (Pc (n + 1) - Pc n) z = ((S : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z) (P n z) := by
      simp only [Pc, sub_apply, LinearIsometryEquiv.coe_coe'',
        ContinuousLinearMap.id_apply, hPS, LinearIsometryEquiv.trans_apply]
    rw [heq]
    calc ‖((S : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z) (P n z)‖
        ≤ ‖(S : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z‖ * ‖P n z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(S : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z‖ * ‖z‖ := by rw [(P n).norm_map]
      _ ≤ ((3 / 2) * Λ * ((1 / 2 : ℝ) ^ (n + 2) * η)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right hSid (norm_nonneg z)
      _ = (3 / 2) * Λ * η * (1 / 2 : ℝ) ^ (n + 2) * ‖z‖ := by ring
  have hQc_step : ∀ n, ‖Qc (n + 1) - Qc n‖ ≤ (3 / 2) * Λ * η * (1 / 2 : ℝ) ^ (n + 2) := by
    intro n
    obtain ⟨S, hPS, hSid⟩ := hP_step n
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    have hsymm : ((P n).trans S).symm z = (P n).symm (S.symm z) := rfl
    have heq : (Qc (n + 1) - Qc n) z = (P n).symm (S.symm z - z) := by
      simp only [Qc, sub_apply, LinearIsometryEquiv.coe_coe'', hPS, hsymm, map_sub]
    have hnorm_symm : ‖S.symm z - z‖ = ‖((S : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z) z‖ := by
      have h1 : ‖S (S.symm z - z)‖ = ‖S.symm z - z‖ := S.norm_map _
      rw [← h1, map_sub, S.apply_symm_apply, norm_sub_rev]
      simp
    rw [heq, (P n).symm.norm_map, hnorm_symm]
    calc ‖((S : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z) z‖
        ≤ ‖(S : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z‖ * ‖z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((3 / 2) * Λ * ((1 / 2 : ℝ) ^ (n + 2) * η)) * ‖z‖ :=
          mul_le_mul_of_nonneg_right hSid (norm_nonneg z)
      _ = (3 / 2) * Λ * η * (1 / 2 : ℝ) ^ (n + 2) * ‖z‖ := by ring
  obtain ⟨Plim, hPlim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_half_pow_bound (by positivity) hPc_step)
  obtain ⟨Qlim, hQlim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_half_pow_bound (by positivity) hQc_step)
  have hP_eval : ∀ z : Z, Tendsto (fun n => Pc n z) atTop (𝓝 (Plim z)) := fun z => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hPlim (ε / (‖z‖ + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [dist_eq_norm] at h1 ⊢
    have h2 : ‖Pc n z - Plim z‖ ≤ ‖Pc n - Plim‖ * ‖z‖ := by
      rw [← sub_apply]; exact (Pc n - Plim).le_opNorm z
    calc ‖Pc n z - Plim z‖ ≤ ‖Pc n - Plim‖ * ‖z‖ := h2
      _ ≤ (ε / (‖z‖ + 1)) * ‖z‖ := mul_le_mul_of_nonneg_right h1.le (norm_nonneg z)
      _ < (ε / (‖z‖ + 1)) * (‖z‖ + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := by field_simp [show ‖z‖ + 1 ≠ 0 by positivity]
  have hQ_eval : ∀ z : Z, Tendsto (fun n => Qc n z) atTop (𝓝 (Qlim z)) := fun z => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hQlim (ε / (‖z‖ + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [dist_eq_norm] at h1 ⊢
    have h2 : ‖Qc n z - Qlim z‖ ≤ ‖Qc n - Qlim‖ * ‖z‖ := by
      rw [← sub_apply]; exact (Qc n - Qlim).le_opNorm z
    calc ‖Qc n z - Qlim z‖ ≤ ‖Qc n - Qlim‖ * ‖z‖ := h2
      _ ≤ (ε / (‖z‖ + 1)) * ‖z‖ := mul_le_mul_of_nonneg_right h1.le (norm_nonneg z)
      _ < (ε / (‖z‖ + 1)) * (‖z‖ + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := by field_simp [show ‖z‖ + 1 ≠ 0 by positivity]
  have hPlim_norm : ∀ z : Z, ‖Plim z‖ = ‖z‖ := fun z => by
    have h1 := (hP_eval z).norm
    have hconst : (fun n => ‖Pc n z‖) = fun _ => ‖z‖ := funext fun n => (P n).norm_map z
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hPQ : ∀ z : Z, Plim (Qlim z) = z := fun z => by
    have hzero : ‖Plim (Qlim z) - z‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hP_eval (Qlim z)) (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hQ_eval z) (ε / 2) (half_pos hε)
      let n := max N₁ N₂
      have h1 : ‖Pc n (Qlim z) - Plim (Qlim z)‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₁ n (le_max_left _ _)
      have h2 : ‖Qc n z - Qlim z‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₂ n (le_max_right _ _)
      have h3 : Pc n (Qc n z) = z := (P n).apply_symm_apply z
      have hsplit : Plim (Qlim z) - z =
          (Plim (Qlim z) - Pc n (Qlim z)) + Pc n (Qlim z - Qc n z) := by
        rw [map_sub, h3]; abel
      rw [hsplit]
      have h4 : ‖Pc n (Qlim z - Qc n z)‖ = ‖Qlim z - Qc n z‖ := (P n).norm_map _
      refine le_of_lt ?_
      calc ‖(Plim (Qlim z) - Pc n (Qlim z)) + Pc n (Qlim z - Qc n z)‖
          ≤ ‖Plim (Qlim z) - Pc n (Qlim z)‖ + ‖Pc n (Qlim z - Qc n z)‖ := norm_add_le _ _
        _ = ‖Pc n (Qlim z) - Plim (Qlim z)‖ + ‖Qc n z - Qlim z‖ := by
            rw [h4, norm_sub_rev (Plim (Qlim z)), norm_sub_rev (Qlim z)]
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hQP : ∀ z : Z, Qlim (Plim z) = z := fun z => by
    have hzero : ‖Qlim (Plim z) - z‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hQ_eval (Plim z)) (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hP_eval z) (ε / 2) (half_pos hε)
      let n := max N₁ N₂
      have h1 : ‖Qc n (Plim z) - Qlim (Plim z)‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₁ n (le_max_left _ _)
      have h2 : ‖Pc n z - Plim z‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₂ n (le_max_right _ _)
      have h3 : Qc n (Pc n z) = z := (P n).symm_apply_apply z
      have hsplit : Qlim (Plim z) - z =
          (Qlim (Plim z) - Qc n (Plim z)) + Qc n (Plim z - Pc n z) := by
        rw [map_sub, h3]; abel
      rw [hsplit]
      have h4 : ‖Qc n (Plim z - Pc n z)‖ = ‖Plim z - Pc n z‖ := (P n).symm.norm_map _
      refine le_of_lt ?_
      calc ‖(Qlim (Plim z) - Qc n (Plim z)) + Qc n (Plim z - Pc n z)‖
          ≤ ‖Qlim (Plim z) - Qc n (Plim z)‖ + ‖Qc n (Plim z - Pc n z)‖ := norm_add_le _ _
        _ = ‖Qc n (Plim z) - Qlim (Plim z)‖ + ‖Pc n z - Plim z‖ := by
            rw [h4, norm_sub_rev (Qlim (Plim z)), norm_sub_rev (Plim z)]
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  let Tlim : Z ≃ₗᵢ[ℝ] Z :=
    { toFun := Plim
      invFun := Qlim
      left_inv := hQP
      right_inv := hPQ
      map_add' := Plim.map_add
      map_smul' := Plim.map_smul
      norm_map' := hPlim_norm }
  have hTlim_xy : Tlim x = y := by
    have hzero : ‖Plim x - y‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hP_eval x) (ε / 2) (half_pos hε)
      have hlim0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2) * η) atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) atTop (𝓝 (0 : ℝ)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 2)
        simpa only [zero_mul] using h1.mul_const η
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hlim0.eventually (Iio_mem_nhds (half_pos hε)))
      let n := max N₁ N₂
      have h1 : ‖Pc n x - Plim x‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₁ n (le_max_left _ _)
      have h2 : ‖Pc n x - y‖ < ε / 2 := (hP_close n).trans (hN₂ n (le_max_right _ _))
      refine le_of_lt ?_
      calc ‖Plim x - y‖ = ‖(Plim x - Pc n x) + (Pc n x - y)‖ := by congr 1; abel
        _ ≤ ‖Plim x - Pc n x‖ + ‖Pc n x - y‖ := norm_add_le _ _
        _ = ‖Pc n x - Plim x‖ + ‖Pc n x - y‖ := by rw [norm_sub_rev (Plim x)]
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hPc_id : ∀ n, ‖Pc n - ContinuousLinearMap.id ℝ Z‖ ≤ 2 * Λ * η := by
    have hbound : ∀ n, ‖Pc n - ContinuousLinearMap.id ℝ Z‖ ≤
        (5 / 4) * Λ * η + (3 / 2) * Λ * η * (1 / 2 - (1 / 2 : ℝ) ^ (n + 1)) := by
      intro n
      induction n with
      | zero =>
        have h0 : Pc 0 = (P0 : Z →L[ℝ] Z) := rfl
        rw [h0]
        have hsub : (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (0 + 1) = 0 := by norm_num
        rw [hsub, mul_zero, add_zero]
        exact hP0_id
      | succ m ih =>
        have hstep := hPc_step m
        calc ‖Pc (m + 1) - ContinuousLinearMap.id ℝ Z‖
            = ‖(Pc (m + 1) - Pc m) + (Pc m - ContinuousLinearMap.id ℝ Z)‖ := by congr 1; abel
          _ ≤ ‖Pc (m + 1) - Pc m‖ + ‖Pc m - ContinuousLinearMap.id ℝ Z‖ := norm_add_le _ _
          _ ≤ (3 / 2) * Λ * η * (1 / 2 : ℝ) ^ (m + 2) +
                ((5 / 4) * Λ * η + (3 / 2) * Λ * η * (1 / 2 - (1 / 2 : ℝ) ^ (m + 1))) :=
              add_le_add hstep ih
          _ = (5 / 4) * Λ * η + (3 / 2) * Λ * η * (1 / 2 - (1 / 2 : ℝ) ^ (m + 2)) := by
              rw [pow_succ]; ring
    intro n
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_nonneg (by norm_num) _
    have h1 := hbound n
    have hΛη : 0 ≤ Λ * η := by positivity
    nlinarith
  have hTlim_id : ‖(Tlim : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z‖ ≤ 2 * Λ * ‖x - y‖ := by
    have heq : (Tlim : Z →L[ℝ] Z) = Plim := by ext z; rfl
    rw [heq]
    have hlim_sub : Tendsto (fun n => ‖Pc n - ContinuousLinearMap.id ℝ Z‖) atTop
        (𝓝 ‖Plim - ContinuousLinearMap.id ℝ Z‖) :=
      (hPlim.sub_const (ContinuousLinearMap.id ℝ Z)).norm
    exact le_of_tendsto hlim_sub (Eventually.of_forall hPc_id)
  exact ⟨Tlim, hTlim_xy, hTlim_id⟩

/-- Every countable subset `S₀` of a `Λ`-LT Banach space `X` (`1 ≤ Λ`) is contained in a
separable closed `(2 * Λ)`-LT subspace `Z : Submodule ℝ X`. -/
private theorem exists_separable_lt_subspace
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive X Λ)
    (S₀ : Set X) (hS₀ : S₀.Countable) :
    ∃ Z : Submodule ℝ X,
      S₀ ⊆ (Z : Set X) ∧
      IsClosed (Z : Set X) ∧
      TopologicalSpace.SeparableSpace Z ∧
      IsLipschitzTransitive Z (2 * Λ) := by
  classical
  -- Fixed witness isometry `isoPair u v : X ≃ₗᵢ[ℝ] X` for any pair of unit vectors `u, v`
  let isoPair : X → X → (X ≃ₗᵢ[ℝ] X) := fun u v =>
    if h : ‖u‖ = 1 ∧ ‖v‖ = 1 then Classical.choose (hLT u v h.1 h.2)
    else LinearIsometryEquiv.refl ℝ X
  have hisoPair_spec : ∀ {u v : X}, ‖u‖ = 1 → ‖v‖ = 1 →
      isoPair u v u = v ∧
        ‖((isoPair u v : X ≃ₗᵢ[ℝ] X) : X →L[ℝ] X) - ContinuousLinearMap.id ℝ X‖ ≤ Λ * ‖u - v‖ := by
    intro u v hu hv
    dsimp only [isoPair]
    split_ifs with h
    · exact Classical.choose_spec (hLT u v hu hv)
    · exact absurd ⟨hu, hv⟩ h
  -- One countability-preserving closure step
  let nextSet : Set X → Set X := fun B =>
    B ∪
    (⋃ q : ℚ, ⋃ r : ℚ, (fun p : X × X => (q : ℝ) • p.1 + (r : ℝ) • p.2) '' (B ×ˢ B)) ∪
    ((fun a : X => ‖a‖⁻¹ • a) '' B) ∪
    (⋃ p : ↥(B ×ˢ B), (fun a : X => isoPair p.1.1 p.1.2 a) '' B) ∪
    (⋃ p : ↥(B ×ˢ B), (fun a : X => (isoPair p.1.1 p.1.2).symm a) '' B)
  have hnext_count : ∀ B : Set X, B.Countable → (nextSet B).Countable := by
    intro B hB
    have hB2 : (B ×ˢ B).Countable := hB.prod hB
    have : Countable ↥(B ×ˢ B) := hB2.to_subtype
    refine ((((hB.union ?_).union ?_).union ?_).union ?_)
    · exact Set.countable_iUnion fun q => Set.countable_iUnion fun r => hB2.image _
    · exact hB.image _
    · exact Set.countable_iUnion fun p => hB.image _
    · exact Set.countable_iUnion fun p => hB.image _
  have hnext_sub : ∀ B : Set X, B ⊆ nextSet B := fun B a ha =>
    Or.inl (Or.inl (Or.inl (Or.inl ha)))
  let Aseq : ℕ → Set X := Nat.rec (insert (0 : X) S₀) (fun _ prev => nextSet prev)
  have hAseq_count : ∀ n, (Aseq n).Countable := fun n => by
    induction n with
    | zero => exact hS₀.insert 0
    | succ n ih => exact hnext_count (Aseq n) ih
  have hAseq_mono : Monotone Aseq := monotone_nat_of_le_succ fun n => hnext_sub (Aseq n)
  let A : Set X := ⋃ n : ℕ, Aseq n
  have hA_count : A.Countable := Set.countable_iUnion hAseq_count
  have hS₀_sub_A : S₀ ⊆ A := fun x hx => Set.mem_iUnion.mpr ⟨0, Set.mem_insert_of_mem 0 hx⟩
  have h0_mem_A : (0 : X) ∈ A := Set.mem_iUnion.mpr ⟨0, Set.mem_insert 0 S₀⟩
  -- Closure properties of `A`
  have hA_qcomb : ∀ (q r : ℚ) {a b : X}, a ∈ A → b ∈ A → (q : ℝ) • a + (r : ℝ) • b ∈ A := by
    intro q r a b ha hb
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hb
    let k := max m n
    have hak : a ∈ Aseq k := hAseq_mono (le_max_left m n) hm
    have hbk : b ∈ Aseq k := hAseq_mono (le_max_right m n) hn
    refine Set.mem_iUnion.mpr ⟨k + 1, ?_⟩
    exact Or.inl (Or.inl (Or.inl (Or.inr
      (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨r, ⟨(a, b), ⟨hak, hbk⟩, rfl⟩⟩⟩))))
  have hA_norm : ∀ {a : X}, a ∈ A → ‖a‖⁻¹ • a ∈ A := by
    intro a ha
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨m + 1, Or.inl (Or.inl (Or.inr ⟨a, hm, rfl⟩))⟩
  have hA_iso : ∀ {u v a : X}, u ∈ A → v ∈ A → a ∈ A →
      isoPair u v a ∈ A ∧ (isoPair u v).symm a ∈ A := by
    intro u v a hu hv ha
    obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp hu
    obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp hv
    obtain ⟨m₃, hm₃⟩ := Set.mem_iUnion.mp ha
    let k := max m₁ (max m₂ m₃)
    have huk : u ∈ Aseq k := hAseq_mono (le_max_left _ _) hm₁
    have hvk : v ∈ Aseq k := hAseq_mono ((le_max_left _ _).trans (le_max_right _ _)) hm₂
    have hak : a ∈ Aseq k := hAseq_mono ((le_max_right _ _).trans (le_max_right _ _)) hm₃
    constructor
    · refine Set.mem_iUnion.mpr ⟨k + 1, Or.inl (Or.inr ?_)⟩
      exact Set.mem_iUnion.mpr ⟨⟨(u, v), ⟨huk, hvk⟩⟩, ⟨a, hak, rfl⟩⟩
    · refine Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩
      exact Set.mem_iUnion.mpr ⟨⟨(u, v), ⟨huk, hvk⟩⟩, ⟨a, hak, rfl⟩⟩
  -- `closure A` is a closed `ℝ`-submodule of `X`
  have hcl_add : ∀ {x y : X}, x ∈ closure A → y ∈ closure A → x + y ∈ closure A := by
    intro x y hx hy
    rw [Metric.mem_closure_iff] at hx hy ⊢
    intro ε hε
    obtain ⟨a, ha, hax⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨b, hb, hby⟩ := hy (ε / 2) (half_pos hε)
    have hab : a + b ∈ A := by simpa using hA_qcomb 1 1 ha hb
    refine ⟨a + b, hab, ?_⟩
    rw [dist_eq_norm] at hax hby ⊢
    calc ‖(x + y) - (a + b)‖ = ‖(x - a) + (y - b)‖ := by congr 1; abel
      _ ≤ ‖x - a‖ + ‖y - b‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hax hby
      _ = ε := add_halves ε
  have hcl_smul : ∀ (c : ℝ) {x : X}, x ∈ closure A → c • x ∈ closure A := by
    intro c x hx
    rw [Metric.mem_closure_iff] at hx ⊢
    intro ε hε
    have hδ : 0 < ε / (2 * (‖x‖ + 1)) := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c - ε / (2 * (‖x‖ + 1)) < c + ε / (2 * (‖x‖ + 1)) by linarith)
    have hqc : |c - (q : ℝ)| < ε / (2 * (‖x‖ + 1)) := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hη : 0 < ε / (2 * (|(q : ℝ)| + 1)) := by positivity
    obtain ⟨a, ha, hax⟩ := hx _ hη
    have hqa : (q : ℝ) • a ∈ A := by simpa using hA_qcomb q 0 ha h0_mem_A
    refine ⟨(q : ℝ) • a, hqa, ?_⟩
    rw [dist_eq_norm] at hax ⊢
    have hsplit : c • x - (q : ℝ) • a = (c - (q : ℝ)) • x + (q : ℝ) • (x - a) := by
      rw [sub_smul, smul_sub]; abel
    rw [hsplit]
    have h1 : ‖(c - (q : ℝ)) • x‖ < ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |c - (q : ℝ)| * ‖x‖ ≤ (ε / (2 * (‖x‖ + 1))) * ‖x‖ :=
            mul_le_mul_of_nonneg_right hqc.le (norm_nonneg x)
        _ < (ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [show ‖x‖ + 1 ≠ 0 by positivity]
    have h2 : ‖(q : ℝ) • (x - a)‖ < ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |(q : ℝ)| * ‖x - a‖ ≤ |(q : ℝ)| * (ε / (2 * (|(q : ℝ)| + 1))) :=
            mul_le_mul_of_nonneg_left hax.le (abs_nonneg _)
        _ < (|(q : ℝ)| + 1) * (ε / (2 * (|(q : ℝ)| + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [show |(q : ℝ)| + 1 ≠ 0 by positivity]
    calc ‖(c - (q : ℝ)) • x + (q : ℝ) • (x - a)‖
        ≤ ‖(c - (q : ℝ)) • x‖ + ‖(q : ℝ) • (x - a)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  let Z : Submodule ℝ X :=
    { carrier := closure A
      add_mem' := fun hx hy => hcl_add hx hy
      zero_mem' := subset_closure h0_mem_A
      smul_mem' := fun c _ hx => hcl_smul c hx }
  have hZ_closed : IsClosed (Z : Set X) := isClosed_closure
  have hZ_complete : CompleteSpace Z := hZ_closed.completeSpace_coe
  have hZ_sep : TopologicalSpace.SeparableSpace Z := by
    let D : Set Z := Subtype.val ⁻¹' A
    refine ⟨⟨D, hA_count.preimage Subtype.val_injective, ?_⟩⟩
    rw [Metric.dense_iff]
    intro z r hr
    obtain ⟨a, ha, hdist⟩ := Metric.mem_closure_iff.mp z.2 r hr
    rw [dist_comm] at hdist
    exact ⟨⟨a, subset_closure ha⟩, hdist, ha⟩
  -- Every `isoPair u v` (`u, v ∈ A`) restricts to a surjective linear isometry `Z ≃ₗᵢ[ℝ] Z`
  have hrestrict_iso : ∀ {u v : X}, u ∈ A → v ∈ A →
      ∃ S : Z ≃ₗᵢ[ℝ] Z,
        (∀ z : Z, (S z : X) = isoPair u v (z : X)) ∧
        (‖u‖ = 1 → ‖v‖ = 1 →
          ‖(S : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z‖ ≤ Λ * ‖u - v‖) := by
    intro u v hu hv
    let T := isoPair u v
    have hTZ : ∀ z : Z, T (z : X) ∈ Z := fun z => by
      have hsub : T '' A ⊆ A := by rintro _ ⟨a, ha, rfl⟩; exact (hA_iso hu hv ha).1
      exact closure_mono hsub (image_closure_subset_closure_image T.continuous ⟨z.1, z.2, rfl⟩)
    have hTinvZ : ∀ z : Z, T.symm (z : X) ∈ Z := fun z => by
      have hsub : T.symm '' A ⊆ A := by rintro _ ⟨a, ha, rfl⟩; exact (hA_iso hu hv ha).2
      exact closure_mono hsub (image_closure_subset_closure_image T.symm.continuous ⟨z.1, z.2, rfl⟩)
    let S : Z ≃ₗᵢ[ℝ] Z :=
      { toFun := fun z => ⟨T z.1, hTZ z⟩
        invFun := fun z => ⟨T.symm z.1, hTinvZ z⟩
        left_inv := fun z => Subtype.ext (T.symm_apply_apply z.1)
        right_inv := fun z => Subtype.ext (T.apply_symm_apply z.1)
        map_add' := fun z₁ z₂ => Subtype.ext (map_add T z₁.1 z₂.1)
        map_smul' := fun c z => Subtype.ext (map_smul T c z.1)
        norm_map' := fun z => T.norm_map z.1 }
    refine ⟨S, fun _ => rfl, fun hu1 hv1 => ?_⟩
    have hΛ_nn : 0 ≤ Λ * ‖u - v‖ := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hΛ_nn fun z => ?_
    have heq : ((S : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z) z =
        ⟨((T : X →L[ℝ] X) - ContinuousLinearMap.id ℝ X) z.1,
          Z.sub_mem (hTZ z) z.2⟩ := by
      apply Subtype.ext
      rfl
    change ‖(((S : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z) z : X)‖ ≤ _
    rw [heq]
    exact (((T : X →L[ℝ] X) - ContinuousLinearMap.id ℝ X).le_opNorm z.1).trans
      (mul_le_mul_of_nonneg_right (hisoPair_spec hu1 hv1).2 (norm_nonneg z))
  -- Approximate any unit vector `z ∈ Z` within any `ε > 0` by a unit vector `u ∈ A`
  have happrox_unit : ∀ (z : Z), ‖z‖ = 1 → ∀ ε > 0, ∃ u ∈ A, ‖u‖ = 1 ∧ ‖u - (z : X)‖ < ε := by
    intro z hz ε hε
    let δ : ℝ := min (1 / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
    obtain ⟨a, ha, hdist⟩ := Metric.mem_closure_iff.mp z.2 δ hδ_pos
    rw [dist_eq_norm] at hdist
    have hza : ‖(z : X) - a‖ < δ := hdist
    have ha_pos : 0 < ‖a‖ := by
      have h1 : ‖(z : X)‖ - ‖a‖ ≤ ‖(z : X) - a‖ := by
        have := norm_sub_le a ((z : X) - a)
        -- reverse triangle
        have h2 := norm_add_le ((z : X) - a) a
        rw [sub_add_cancel] at h2
        linarith
      have hzn : ‖(z : X)‖ = 1 := hz
      have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
      linarith
    let u : X := ‖a‖⁻¹ • a
    have huA : u ∈ A := hA_norm ha
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha_pos, inv_mul_cancel₀ ha_pos.ne']
    have hua : ‖u - a‖ = |1 - ‖a‖| := by
      have heq : u - a = (‖a‖⁻¹ - 1) • a := by simp only [u, sub_smul, one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs]
      calc |‖a‖⁻¹ - 1| * ‖a‖ = |‖a‖⁻¹ - 1| * |‖a‖| := by rw [abs_of_pos ha_pos]
        _ = |(‖a‖⁻¹ - 1) * ‖a‖| := (abs_mul _ _).symm
        _ = |1 - ‖a‖| := by rw [sub_mul, inv_mul_cancel₀ ha_pos.ne', one_mul]
    have habs_le : |1 - ‖a‖| ≤ ‖(z : X) - a‖ := by
      have hzn : ‖(z : X)‖ = 1 := hz
      rw [← hzn]
      exact abs_norm_sub_norm_le (z : X) a
    have huz : ‖u - (z : X)‖ < ε := by
      calc ‖u - (z : X)‖ = ‖(u - a) + (a - (z : X))‖ := by congr 1; abel
        _ ≤ ‖u - a‖ + ‖a - (z : X)‖ := norm_add_le _ _
        _ = |1 - ‖a‖| + ‖(z : X) - a‖ := by rw [hua, norm_sub_rev a (z : X)]
        _ ≤ ‖(z : X) - a‖ + ‖(z : X) - a‖ := add_le_add habs_le le_rfl
        _ < δ + δ := add_lt_add hza hza
        _ ≤ ε := by have := min_le_right (1 / 2 : ℝ) (ε / 2); linarith
    exact ⟨u, huA, hu_norm, huz⟩
  -- Prove `IsLipschitzTransitive Z (2 * Λ)` via `isLipschitzTransitive_of_step_isometries`
  have hZ_LT : IsLipschitzTransitive Z (2 * Λ) := by
    refine isLipschitzTransitive_of_step_isometries hΛ ?_ ?_
    · intro x y hx hy hxy
      let η : ℝ := ‖x - y‖
      have hη_pos : 0 < η := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      obtain ⟨u₀, hu₀A, hu₀1, hu₀x⟩ := happrox_unit x hx (η / 8) (by positivity)
      obtain ⟨v₀, hv₀A, hv₀1, hv₀y⟩ := happrox_unit y hy (η / 8) (by positivity)
      obtain ⟨S₀, hS₀_eq, hS₀_id⟩ := hrestrict_iso hu₀A hv₀A
      have hS₀u : S₀ ⟨u₀, subset_closure hu₀A⟩ = ⟨v₀, subset_closure hv₀A⟩ := by
        apply Subtype.ext; rw [hS₀_eq]; exact (hisoPair_spec hu₀1 hv₀1).1
      have huv_le : ‖u₀ - v₀‖ ≤ (5 / 4) * η := by
        have hxy_eq : ‖(x : X) - (y : X)‖ = η := rfl
        calc ‖u₀ - v₀‖ = ‖(u₀ - (x : X)) + ((x : X) - (y : X)) + ((y : X) - v₀)‖ := by congr 1; abel
          _ ≤ ‖(u₀ - (x : X)) + ((x : X) - (y : X))‖ + ‖(y : X) - v₀‖ := norm_add_le _ _
          _ ≤ ‖u₀ - (x : X)‖ + ‖(x : X) - (y : X)‖ + ‖v₀ - (y : X)‖ := by
              rw [norm_sub_rev (y : X) v₀]; linarith [norm_add_le (u₀ - (x : X)) ((x : X) - (y : X))]
          _ ≤ (5 / 4) * η := by rw [hxy_eq]; linarith
      have hclose : ‖S₀ x - y‖ < η / 4 := by
        let u₀Z : Z := ⟨u₀, subset_closure hu₀A⟩
        let v₀Z : Z := ⟨v₀, subset_closure hv₀A⟩
        have heq : S₀ x - y = S₀ (x - u₀Z) + (v₀Z - y) := by
          rw [map_sub, hS₀u]; abel
        rw [heq]
        calc ‖S₀ (x - u₀Z) + (v₀Z - y)‖
            ≤ ‖S₀ (x - u₀Z)‖ + ‖v₀Z - y‖ := norm_add_le _ _
          _ = ‖x - u₀Z‖ + ‖v₀Z - y‖ := by rw [S₀.norm_map]
          _ = ‖u₀ - (x : X)‖ + ‖v₀ - (y : X)‖ := by
              change ‖(x : X) - u₀‖ + ‖v₀ - (y : X)‖ = _
              rw [norm_sub_rev (x : X) u₀]
          _ < η / 8 + η / 8 := add_lt_add hu₀x hv₀y
          _ = η / 4 := by ring
      have hid : ‖(S₀ : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z‖ ≤ (5 / 4) * Λ * η :=
        (hS₀_id hu₀1 hv₀1).trans (by nlinarith)
      exact ⟨S₀, hclose, hid⟩
    · intro w y r hw hy hr hwy
      obtain ⟨u, huA, hu1, huw⟩ := happrox_unit w hw (r / 4) (by positivity)
      obtain ⟨v, hvA, hv1, hvy⟩ := happrox_unit y hy (r / 4) (by positivity)
      obtain ⟨S, hS_eq, hS_id⟩ := hrestrict_iso huA hvA
      have hSu : S ⟨u, subset_closure huA⟩ = ⟨v, subset_closure hvA⟩ := by
        apply Subtype.ext; rw [hS_eq]; exact (hisoPair_spec hu1 hv1).1
      have huv_le : ‖u - v‖ ≤ (3 / 2) * r := by
        have hwy' : ‖(w : X) - (y : X)‖ < r := hwy
        calc ‖u - v‖ = ‖(u - (w : X)) + ((w : X) - (y : X)) + ((y : X) - v)‖ := by congr 1; abel
          _ ≤ ‖(u - (w : X)) + ((w : X) - (y : X))‖ + ‖(y : X) - v‖ := norm_add_le _ _
          _ ≤ ‖u - (w : X)‖ + ‖(w : X) - (y : X)‖ + ‖v - (y : X)‖ := by
              rw [norm_sub_rev (y : X) v]; linarith [norm_add_le (u - (w : X)) ((w : X) - (y : X))]
          _ ≤ (3 / 2) * r := by linarith
      have hclose : ‖S w - y‖ < r / 2 := by
        let uZ : Z := ⟨u, subset_closure huA⟩
        let vZ : Z := ⟨v, subset_closure hvA⟩
        have heq : S w - y = S (w - uZ) + (vZ - y) := by
          rw [map_sub, hSu]; abel
        rw [heq]
        calc ‖S (w - uZ) + (vZ - y)‖
            ≤ ‖S (w - uZ)‖ + ‖vZ - y‖ := norm_add_le _ _
          _ = ‖w - uZ‖ + ‖vZ - y‖ := by rw [S.norm_map]
          _ = ‖u - (w : X)‖ + ‖v - (y : X)‖ := by
              change ‖(w : X) - u‖ + ‖v - (y : X)‖ = _
              rw [norm_sub_rev (w : X) u]
          _ < r / 4 + r / 4 := add_lt_add huw hvy
          _ = r / 2 := by ring
      have hid : ‖(S : Z →L[ℝ] Z) - ContinuousLinearMap.id ℝ Z‖ ≤ (3 / 2) * Λ * r :=
        (hS_id hu1 hv1).trans (by nlinarith)
      exact ⟨S, hclose, hid⟩
  exact ⟨Z, hS₀_sub_A.trans subset_closure, hZ_closed, hZ_sep, hZ_LT⟩

/-- Directional derivatives of the norm agree on nested subspaces (`Z₁ ≤ Z₂`). -/
private theorem separableDerivSeq_congr_of_le
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Λ : ℝ} {Z₁ Z₂ : Submodule ℝ X} (h12 : Z₁ ≤ Z₂)
    (S₁ : SeparableDerivSeq Z₁ Λ) (S₂ : SeparableDerivSeq Z₂ Λ) :
    ∀ (k : ℕ) (z : Z₁), z ≠ 0 → ∀ (w : Fin k → Z₁),
      (S₁.data k).D z w =
        (S₂.data k).D ⟨z.1, h12 z.2⟩ (fun i => ⟨(w i).1, h12 (w i).2⟩) := by
  intro k
  induction k with
  | zero =>
    intro z _ w
    rw [S₁.hzero, S₂.hzero]
    rfl
  | succ m ih =>
    intro z hz u
    let v : Z₁ := u 0
    let w : Fin m → Z₁ := Fin.tail u
    have hu : u = Fin.cons v w := (Fin.cons_self_tail u).symm
    let z₂ : Z₂ := ⟨z.1, h12 z.2⟩
    let v₂ : Z₂ := ⟨v.1, h12 v.2⟩
    let w₂ : Fin m → Z₂ := fun i => ⟨(w i).1, h12 (w i).2⟩
    have hz₂ : z₂ ≠ 0 := fun h0 => hz (Subtype.ext (show z.1 = 0 from congrArg (Subtype.val : Z₂ → X) h0))
    have hu₂ : (fun j : Fin (m + 1) => (⟨(u j).1, h12 (u j).2⟩ : Z₂)) = Fin.cons v₂ w₂ := by
      ext j; refine Fin.cases ?_ ?_ j <;> simp [v, w, v₂, w₂, Fin.tail]
    have h1 := S₁.hderiv m z hz v w
    have h2 := S₂.hderiv m z₂ hz₂ v₂ w₂
    have hev : (fun t : ℝ => (S₁.data m).D (z + t • v) w) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => (S₂.data m).D (z₂ + t • v₂) w₂) := by
      have hopen : IsOpen {t : ℝ | z + t • v ≠ 0} :=
        isOpen_ne.preimage (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [hopen.mem_nhds (by simpa using hz)] with t ht
      exact ih (z + t • v) ht w
    rw [hu₂, hu]
    exact h1.unique (h2.congr_of_eventuallyEq hev)

/-- Analyticity of the norm at a unit vector `u₀` of an arbitrary `Λ`-LT real Banach space `X`. -/
private theorem analyticAt_norm_of_unit
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hDiff : ExistsWeakStarGateauxMultilinear.{u})
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive X Λ)
    {u₀ : X} (hu₀ : ‖u₀‖ = 1) :
    ∃ p : FormalMultilinearSeries ℝ X ℝ,
      (∀ k : ℕ, ‖p k‖ * (1 / (6 * Λ + 1)) ^ k ≤ 1) ∧
      HasFPowerSeriesOnBall (fun z : X => ‖z‖) p u₀ (ENNReal.ofReal (1 / (6 * Λ + 1))) := by
  classical
  have hΛ' : 1 ≤ 2 * Λ := by linarith
  have hu₀_ne : u₀ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu₀; exact zero_ne_one hu₀
  -- Packaged separable closed `(2 * Λ)`-LT subspace together with its derivative sequence
  let GoodSub (Z : Submodule ℝ X) : Prop :=
    u₀ ∈ Z ∧ IsClosed (Z : Set X) ∧ TopologicalSpace.SeparableSpace Z ∧
      IsLipschitzTransitive Z (2 * Λ)
  have hex_good : ∀ S₀ : Set X, S₀.Countable →
      ∃ Z : Submodule ℝ X, S₀ ⊆ (Z : Set X) ∧ GoodSub Z ∧ Nonempty (SeparableDerivSeq Z (2 * Λ)) := by
    intro S₀ hS₀
    obtain ⟨Z, hsub, hcl, hsep, hZLT⟩ :=
      exists_separable_lt_subspace hΛ hLT (insert u₀ S₀) (hS₀.insert u₀)
    have hu₀Z : u₀ ∈ Z := hsub (Set.mem_insert u₀ S₀)
    have hZ_comp : CompleteSpace Z := hcl.completeSpace_coe
    have hZ_nontriv : Nontrivial Z := ⟨⟨⟨u₀, hu₀Z⟩, 0, fun h0 =>
      hu₀_ne (congrArg Subtype.val h0)⟩⟩
    obtain ⟨S⟩ := exists_separableDerivSeq hDiff hΛ' hZLT
    exact ⟨Z, (Set.subset_insert u₀ S₀).trans hsub, ⟨hu₀Z, hcl, hsep, hZLT⟩, ⟨S⟩⟩
  -- Any two `GoodSub` subspaces lie inside a common `GoodSub` superspace
  have hex_join : ∀ {Z₁ Z₂ : Submodule ℝ X}, GoodSub Z₁ → GoodSub Z₂ →
      ∃ Z₃ : Submodule ℝ X, Z₁ ≤ Z₃ ∧ Z₂ ≤ Z₃ ∧ GoodSub Z₃ ∧
        Nonempty (SeparableDerivSeq Z₃ (2 * Λ)) := by
    intro Z₁ Z₂ h₁ h₂
    obtain ⟨D₁, hD₁_count, hD₁_dense⟩ := h₁.2.2.1.exists_countable_dense
    obtain ⟨D₂, hD₂_count, hD₂_dense⟩ := h₂.2.2.1.exists_countable_dense
    let S₀ : Set X := (Subtype.val '' D₁) ∪ (Subtype.val '' D₂)
    have hS₀_count : S₀.Countable := (hD₁_count.image _).union (hD₂_count.image _)
    obtain ⟨Z₃, hsub₃, hgood₃, hseq₃⟩ := hex_good S₀ hS₀_count
    have h13 : Z₁ ≤ Z₃ := by
      intro x hx
      have hmem : (⟨x, hx⟩ : Z₁) ∈ closure D₁ := hD₁_dense ⟨x, hx⟩
      have hcl : x ∈ closure (Subtype.val '' D₁) := by
        rw [Metric.mem_closure_iff] at hmem ⊢
        intro ε hε
        obtain ⟨d, hd, hdist⟩ := hmem ε hε
        exact ⟨d.1, ⟨d, hd, rfl⟩, hdist⟩
      have hsub1 : Subtype.val '' D₁ ⊆ (Z₃ : Set X) := Set.subset_union_left.trans hsub₃
      exact hgood₃.2.1.closure_subset_iff.mpr hsub1 hcl
    have h23 : Z₂ ≤ Z₃ := by
      intro x hx
      have hmem : (⟨x, hx⟩ : Z₂) ∈ closure D₂ := hD₂_dense ⟨x, hx⟩
      have hcl : x ∈ closure (Subtype.val '' D₂) := by
        rw [Metric.mem_closure_iff] at hmem ⊢
        intro ε hε
        obtain ⟨d, hd, hdist⟩ := hmem ε hε
        exact ⟨d.1, ⟨d, hd, rfl⟩, hdist⟩
      have hsub2 : Subtype.val '' D₂ ⊆ (Z₃ : Set X) := Set.subset_union_right.trans hsub₃
      exact hgood₃.2.1.closure_subset_iff.mpr hsub2 hcl
    exact ⟨Z₃, h13, h23, hgood₃, hseq₃⟩
  -- Agreement of `(S₁.data k).D u₀ w` and `(S₂.data k).D u₀ w` for ANY two `GoodSub`s containing `w`
  have hagree : ∀ (k : ℕ) {Z₁ Z₂ : Submodule ℝ X} (h₁ : GoodSub Z₁) (h₂ : GoodSub Z₂)
      (S₁ : SeparableDerivSeq Z₁ (2 * Λ)) (S₂ : SeparableDerivSeq Z₂ (2 * Λ))
      (w : Fin k → X) (hw₁ : ∀ i, w i ∈ Z₁) (hw₂ : ∀ i, w i ∈ Z₂),
      (S₁.data k).D ⟨u₀, h₁.1⟩ (fun i => ⟨w i, hw₁ i⟩) =
        (S₂.data k).D ⟨u₀, h₂.1⟩ (fun i => ⟨w i, hw₂ i⟩) := by
    intro k Z₁ Z₂ h₁ h₂ S₁ S₂ w hw₁ hw₂
    obtain ⟨Z₃, h13, h23, h₃, ⟨S₃⟩⟩ := hex_join h₁ h₂
    have hu₁ : (⟨u₀, h₁.1⟩ : Z₁) ≠ 0 := fun h0 => hu₀_ne (congrArg Subtype.val h0)
    have hu₂ : (⟨u₀, h₂.1⟩ : Z₂) ≠ 0 := fun h0 => hu₀_ne (congrArg Subtype.val h0)
    have e1 := separableDerivSeq_congr_of_le h13 S₁ S₃ k ⟨u₀, h₁.1⟩ hu₁ (fun i => ⟨w i, hw₁ i⟩)
    have e2 := separableDerivSeq_congr_of_le h23 S₂ S₃ k ⟨u₀, h₂.1⟩ hu₂ (fun i => ⟨w i, hw₂ i⟩)
    exact e1.trans e2.symm
  -- Build global continuous `k`-linear form `P k : CMMap X k`
  have hPk_ex : ∀ k : ℕ, ∃ Pk : CMMap X k,
      ‖Pk‖ ≤ derivBound (2 * Λ) k ∧
      ∀ (Z : Submodule ℝ X) (hZ : GoodSub Z) (S : SeparableDerivSeq Z (2 * Λ))
        (w : Fin k → X) (hw : ∀ i, w i ∈ Z),
        Pk w = (S.data k).D ⟨u₀, hZ.1⟩ (fun i => ⟨w i, hw i⟩) := by
    intro k
    have hex_w : ∀ w : Fin k → X,
        ∃ Z : Submodule ℝ X, (∀ i, w i ∈ Z) ∧ GoodSub Z ∧ Nonempty (SeparableDerivSeq Z (2 * Λ)) :=
      fun w => by
        obtain ⟨Z, hsub, hgood, hseq⟩ := hex_good (Set.range w) (Set.countable_range w)
        exact ⟨Z, fun i => hsub ⟨i, rfl⟩, hgood, hseq⟩
    let evalFun : (Fin k → X) → ℝ := fun w =>
      let Z := Classical.choose (hex_w w)
      let hspec := Classical.choose_spec (hex_w w)
      let S := Classical.choice hspec.2.2
      (S.data k).D ⟨u₀, hspec.2.1.1⟩ (fun i => ⟨w i, hspec.1 i⟩)
    have heval_eq : ∀ (Z : Submodule ℝ X) (hZ : GoodSub Z) (S : SeparableDerivSeq Z (2 * Λ))
        (w : Fin k → X) (hw : ∀ i, w i ∈ Z),
        evalFun w = (S.data k).D ⟨u₀, hZ.1⟩ (fun i => ⟨w i, hw i⟩) := by
      intro Z hZ S w hw
      let Z' := Classical.choose (hex_w w)
      let hspec := Classical.choose_spec (hex_w w)
      let S' := Classical.choice hspec.2.2
      exact hagree k hspec.2.1 hZ S' S w hspec.1 hw
    let P_lin : MultilinearMap ℝ (fun _ : Fin k => X) ℝ :=
      { toFun := evalFun
        map_update_add' := fun w i a b => by
          let S₀ : Set X := {a, b} ∪ Set.range w
          have hS₀ : S₀.Countable := ((Set.countable_singleton b).insert a).union (Set.countable_range w)
          obtain ⟨Z, hsub, hZ, ⟨S⟩⟩ := hex_good S₀ hS₀
          have haZ : a ∈ Z := hsub (Or.inl (Or.inl rfl))
          have hbZ : b ∈ Z := hsub (Or.inl (Or.inr rfl))
          have hwZ : ∀ j, w j ∈ Z := fun j => hsub (Or.inr ⟨j, rfl⟩)
          have h1 : ∀ j, Function.update w i (a + b) j ∈ Z := fun j => by
            by_cases hj : j = i
            · subst hj; simpa using Z.add_mem haZ hbZ
            · simp [Function.update_of_ne hj, hwZ j]
          have h2 : ∀ j, Function.update w i a j ∈ Z := fun j => by
            by_cases hj : j = i
            · subst hj; simpa using haZ
            · simp [Function.update_of_ne hj, hwZ j]
          have h3 : ∀ j, Function.update w i b j ∈ Z := fun j => by
            by_cases hj : j = i
            · subst hj; simpa using hbZ
            · simp [Function.update_of_ne hj, hwZ j]
          rw [heval_eq Z hZ S _ h1, heval_eq Z hZ S _ h2, heval_eq Z hZ S _ h3]
          let wZ : Fin k → Z := fun j => ⟨w j, hwZ j⟩
          have heq1 : (fun j => (⟨Function.update w i (a + b) j, h1 j⟩ : Z)) =
              Function.update wZ i (⟨a, haZ⟩ + ⟨b, hbZ⟩) := by
            ext j; by_cases hj : j = i <;> simp [hj, wZ]
          have heq2 : (fun j => (⟨Function.update w i a j, h2 j⟩ : Z)) =
              Function.update wZ i ⟨a, haZ⟩ := by
            ext j; by_cases hj : j = i <;> simp [hj, wZ]
          have heq3 : (fun j => (⟨Function.update w i b j, h3 j⟩ : Z)) =
              Function.update wZ i ⟨b, hbZ⟩ := by
            ext j; by_cases hj : j = i <;> simp [hj, wZ]
          rw [heq1, heq2, heq3, ((S.data k).D ⟨u₀, hZ.1⟩).map_update_add]
        map_update_smul' := fun w i c a => by
          let S₀ : Set X := insert a (Set.range w)
          have hS₀ : S₀.Countable := (Set.countable_range w).insert a
          obtain ⟨Z, hsub, hZ, ⟨S⟩⟩ := hex_good S₀ hS₀
          have haZ : a ∈ Z := hsub (Set.mem_insert a _)
          have hwZ : ∀ j, w j ∈ Z := fun j => hsub (Set.mem_insert_of_mem a ⟨j, rfl⟩)
          have h1 : ∀ j, Function.update w i (c • a) j ∈ Z := fun j => by
            by_cases hj : j = i
            · subst hj; simpa using Z.smul_mem c haZ
            · simp [Function.update_of_ne hj, hwZ j]
          have h2 : ∀ j, Function.update w i a j ∈ Z := fun j => by
            by_cases hj : j = i
            · subst hj; simpa using haZ
            · simp [Function.update_of_ne hj, hwZ j]
          rw [heval_eq Z hZ S _ h1, heval_eq Z hZ S _ h2]
          let wZ : Fin k → Z := fun j => ⟨w j, hwZ j⟩
          have heq1 : (fun j => (⟨Function.update w i (c • a) j, h1 j⟩ : Z)) =
              Function.update wZ i (c • ⟨a, haZ⟩) := by
            ext j; by_cases hj : j = i <;> simp [hj, wZ]
          have heq2 : (fun j => (⟨Function.update w i a j, h2 j⟩ : Z)) =
              Function.update wZ i ⟨a, haZ⟩ := by
            ext j; by_cases hj : j = i <;> simp [hj, wZ]
          rw [heq1, heq2, ((S.data k).D ⟨u₀, hZ.1⟩).map_update_smul] }
    have hP_bdd : ∀ w : Fin k → X, ‖P_lin w‖ ≤ derivBound (2 * Λ) k * ∏ i : Fin k, ‖w i‖ := by
      intro w
      obtain ⟨Z, hwZ, hZ, ⟨S⟩⟩ := hex_w w
      change ‖evalFun w‖ ≤ _
      rw [heval_eq Z hZ S w hwZ]
      have h1 := ((S.data k).D ⟨u₀, hZ.1⟩).le_opNorm (fun i => ⟨w i, hwZ i⟩)
      have huZ : ‖(⟨u₀, hZ.1⟩ : Z)‖ = 1 := hu₀
      have h2 : ‖(S.data k).D ⟨u₀, hZ.1⟩‖ ≤ derivBound (2 * Λ) k := (S.data k).hnorm _ huZ
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    let Pk : CMMap X k := MultilinearMap.mkContinuous P_lin (derivBound (2 * Λ) k) hP_bdd
    have hPk_norm : ‖Pk‖ ≤ derivBound (2 * Λ) k :=
      MultilinearMap.mkContinuous_norm_le P_lin (derivBound_nonneg hΛ' k) hP_bdd
    exact ⟨Pk, hPk_norm, heval_eq⟩
  choose P hP_norm hP_eq using hPk_ex
  let p : FormalMultilinearSeries ℝ X ℝ := fun k => (k.factorial : ℝ)⁻¹ • P k
  let r₀ : ℝ := 1 / (6 * Λ + 1)
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hp_bound : ∀ k : ℕ, ‖p k‖ * r₀ ^ k ≤ 1 := fun k => by
    have hpk_le : ‖p k‖ ≤ (6 * Λ) ^ k := by
      have h1 : ‖p k‖ = (k.factorial : ℝ)⁻¹ * ‖P k‖ := by
        simp only [p, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (k.factorial : ℝ)⁻¹)]
      rw [h1]
      cases k with
      | zero =>
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero]
        simpa [derivBound] using hP_norm 0
      | succ m =>
        have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have h2 := hP_norm (m + 1)
        simp only [derivBound, show 3 * (2 * Λ) = 6 * Λ by ring] at h2
        calc ((m + 1).factorial : ℝ)⁻¹ * ‖P (m + 1)‖
            ≤ ((m + 1).factorial : ℝ)⁻¹ * ((m.factorial : ℝ) * (6 * Λ) ^ m) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (6 * Λ) ^ m / ((m + 1 : ℕ) : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hfm]
          _ ≤ (6 * Λ) ^ (m + 1) := by
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)), pow_succ]
              have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
              have h6 : (1 : ℝ) ≤ 6 * Λ := by linarith
              have hprod : (1 : ℝ) ≤ (6 * Λ) * ((m + 1 : ℕ) : ℝ) := by nlinarith
              nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 6 * Λ) m]
    have hratio : 6 * Λ * r₀ ≤ 1 := by
      dsimp only [r₀]
      rw [mul_one_div, div_le_one (by linarith)]
      linarith
    calc ‖p k‖ * r₀ ^ k ≤ (6 * Λ) ^ k * r₀ ^ k := mul_le_mul_of_nonneg_right hpk_le (pow_nonneg hr₀_pos.le k)
      _ = (6 * Λ * r₀) ^ k := (mul_pow _ _ _).symm
      _ ≤ 1 ^ k := pow_le_pow_left₀ (by positivity) hratio k
      _ = 1 := one_pow k
  have hr_le : ENNReal.ofReal r₀ ≤ p.radius := by
    refine p.le_radius_of_bound 1 fun k => ?_
    rw [Real.coe_toNNReal r₀ hr₀_pos.le]
    exact hp_bound k
  refine ⟨p, hp_bound, hr_le, ENNReal.ofReal_pos.mpr hr₀_pos, fun {y} hy => ?_⟩
  have hy_lt : ‖y‖ < r₀ := by
    have h1 : edist y 0 < ENNReal.ofReal r₀ := hy
    rw [edist_dist, dist_eq_norm, sub_zero, ENNReal.ofReal_lt_ofReal_iff hr₀_pos] at h1
    exact h1
  obtain ⟨Z, hsubZ, hZ, ⟨S⟩⟩ := hex_good {y} (Set.countable_singleton y)
  have hyZ : y ∈ Z := hsubZ (Set.mem_singleton y)
  have hterm : (fun k : ℕ => p k (fun _ : Fin k => y)) =
      fun k : ℕ => (k.factorial : ℝ)⁻¹ * (S.data k).D ⟨u₀, hZ.1⟩ (fun _ => ⟨y, hyZ⟩) := by
    ext k
    simp only [p, smul_apply, smul_eq_mul]
    congr 1
    exact hP_eq k Z hZ S (fun _ => y) (fun _ => hyZ)
  rw [hterm]
  have hy_lt' : ‖(⟨y, hyZ⟩ : Z)‖ < 1 / (3 * (2 * Λ) + 1) := by
    change ‖y‖ < 1 / (3 * (2 * Λ) + 1)
    have : 3 * (2 * Λ) + 1 = 6 * Λ + 1 := by ring
    rwa [this]
  have hsumZ := hasSum_taylor_of_separableDerivSeq hΛ' S (x := ⟨u₀, hZ.1⟩) (h := ⟨y, hyZ⟩)
    hu₀ hy_lt'
  exact hsumZ

/-- **Pure-kernel proof of `LTNormAnalytic` (`C3`) from `ExistsWeakStarGateauxMultilinear`**
(Cabello Sánchez, `arXiv:2109.01906v1` Thm. 2.4):
Every `Λ`-Lipschitz-transitive real Banach space (`1 ≤ Λ`) has real-analytic norm off zero. -/
theorem ltNormAnalytic_of_weakStarDiff
    (hDiff : ExistsWeakStarGateauxMultilinear.{u}) :
    LTNormAnalytic.{u} := by
  intro X _ _ _ Λ hΛ hLT x₀ hx₀
  have hx₀_ne : x₀ ≠ 0 := hx₀
  have hc_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  let c : ℝ := ‖x₀‖
  let u₀ : X := c⁻¹ • x₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc_pos, inv_mul_cancel₀ hc_pos.ne']
  obtain ⟨p, hp_bound, hp⟩ := analyticAt_norm_of_unit hDiff hΛ hLT hu₀
  let r₀ : ℝ := 1 / (6 * Λ + 1)
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  -- Scale the power series from `u₀` to `x₀ = c • u₀`
  let q : FormalMultilinearSeries ℝ X ℝ := fun k => (c * (c⁻¹) ^ k) • p k
  have hq_rad : ENNReal.ofReal (c * r₀) ≤ q.radius := by
    refine q.le_radius_of_bound c fun k => ?_
    rw [Real.coe_toNNReal (c * r₀) (mul_pos hc_pos hr₀_pos).le]
    have hqk : ‖q k‖ = c * (c⁻¹) ^ k * ‖p k‖ := by
      simp only [q, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < c * (c⁻¹) ^ k)]
    rw [hqk, mul_pow]
    have hcancel : (c⁻¹) ^ k * c ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hc_pos.ne', one_pow]
    calc c * (c⁻¹) ^ k * ‖p k‖ * (c ^ k * r₀ ^ k)
        = c * ((c⁻¹) ^ k * c ^ k) * (‖p k‖ * r₀ ^ k) := by ring
      _ = c * (‖p k‖ * r₀ ^ k) := by rw [hcancel, mul_one]
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left (hp_bound k) hc_pos.le
      _ = c := mul_one c
  have hq_series : HasFPowerSeriesOnBall (fun z : X => ‖z‖) q x₀ (ENNReal.ofReal (c * r₀)) := by
    refine ⟨hq_rad, ENNReal.ofReal_pos.mpr (mul_pos hc_pos hr₀_pos), fun {y} hy => ?_⟩
    have hy_lt : ‖y‖ < c * r₀ := by
      have h1 : edist y 0 < ENNReal.ofReal (c * r₀) := hy
      rw [edist_dist, dist_eq_norm, sub_zero,
        ENNReal.ofReal_lt_ofReal_iff (mul_pos hc_pos hr₀_pos)] at h1
      exact h1
    have hcy_mem : edist (c⁻¹ • y) 0 < ENNReal.ofReal r₀ := by
      rw [edist_dist, dist_eq_norm, sub_zero, ENNReal.ofReal_lt_ofReal_iff hr₀_pos,
        norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc_pos, inv_mul_lt_iff₀ hc_pos]
      exact hy_lt
    have hsum_u := (hp.hasSum hcy_mem).mul_left c
    have hterm : (fun k : ℕ => c * p k (fun _ : Fin k => c⁻¹ • y)) =
        fun k : ℕ => q k (fun _ : Fin k => y) := by
      ext k
      simp only [q, smul_apply, smul_eq_mul]
      rw [(p k).map_smul_univ (fun _ => c⁻¹) (fun _ => y)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hval : c * ‖u₀ + c⁻¹ • y‖ = ‖x₀ + y‖ := by
      have hc_pos' : 0 < c := hc_pos
      have hvec : c • (u₀ + c⁻¹ • y) = x₀ + y := by
        rw [smul_add]
        simp only [u₀, smul_smul, mul_inv_cancel₀ hc_pos'.ne', one_smul]
      calc c * ‖u₀ + c⁻¹ • y‖ = ‖c‖ * ‖u₀ + c⁻¹ • y‖ := by
            rw [Real.norm_eq_abs, abs_of_pos hc_pos']
        _ = ‖c • (u₀ + c⁻¹ • y)‖ := (norm_smul c _).symm
        _ = ‖x₀ + y‖ := by rw [hvec]
    rwa [hterm, hval] at hsum_u
  exact hq_series.analyticAt

/-- **C3 (`LTNormAnalytic.{u}`, unconditional pure-kernel proof):**
discharges `arXiv:2109.01906v1` Thm. 2.4 by combining
`RademacherWeakStar.existsWeakStarGateauxMultilinear_pure` with
`ltNormAnalytic_of_weakStarDiff`. -/
theorem ltNormAnalytic_pure : LTNormAnalytic.{u} :=
  ltNormAnalytic_of_weakStarDiff existsWeakStarGateauxMultilinear_pure

end NonSeparableTransfer

end MicrotransitiveBanachSpacesAreHilbert.Problem15

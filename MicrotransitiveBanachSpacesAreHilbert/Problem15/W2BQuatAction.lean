/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic

/-!
# Quaternionic Units on a Banach Space, the Straight Homotopy and the Line Set

Operator-level facts of the proof, Section B6, that use no citation: the action of `Sp(1)`
through exact quaternionic units `j₁, j₂, j₃`, the straight homotopy
`H(t, q) = ((1 - t) q y + t z) / ‖(1 - t) q y + t z‖`, and the set
`l(z) = {J ∈ s : J z ∈ h · z}` with its bracket closure (case `c = 1`).

* `IsQuatUnits j₁ j₂ j₃`: `j₁² = j₂² = j₃² = -1` and `j₁ j₂ = j₃`.
* `IsQuatUnits.rep`: the algebra map `ℍ → L(Y)`, `a₀ + a₁ i + a₂ j + a₃ k ↦ a₀ + Σ aₐ jₐ`.
* `IsQuatUnits.rep_apply_ne_zero`: `q y ≠ 0` for `q ≠ 0` and `y ≠ 0`, since `q̄ q = |q|²`.
* `straightHomotopy`: well defined and continuous on `[0, 1] × Sp(1)` when
  `z ∉ ℍ y` and `y ≠ 0`.
* `lineSet`, `lineSet_cross_mem`: `l(z)` (in the coordinates `a ↦ a₁ j₁ + a₂ j₂ + a₃ j₃`) is
  closed under the cross product when `h` is a Lie subalgebra commuting with `s`.
* `quatAvg`, `quatAvg_comm`, `sub_quatAvg_mem_span`: the average
  `C(T) = (T - Σ jₐ T jₐ) / 4` commutes with `s` for every `T`, and `T - C(T)` (which is the
  Casimir formula `-(1/8) Σ [[T, jₐ], jₐ]`) lies in `span {1, j₁, j₂, j₃}` when `[T, s] ⊆ s`:
  the splitting `g₋ = s ⊕ h₋` without the classification of derivations of `su(2)`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Quaternion unitInterval

section Units

variable {A : Type*} [Ring A]

/-- In a ring, `j₁² = j₂² = j₃² = -1` and `j₁ j₂ = j₃` force `j₂ j₁ = -j₃`. -/
theorem quat_units_anticomm {j₁ j₂ j₃ : A} (h1 : j₁ * j₁ = -1) (h2 : j₂ * j₂ = -1)
    (h3 : j₃ * j₃ = -1) (h12 : j₁ * j₂ = j₃) : j₂ * j₁ = -j₃ := by
  have e0 : j₁ * (j₁ * j₂ * (j₁ * j₂)) = -j₁ := by rw [h12, h3, mul_neg, mul_one]
  have e1 : j₂ * j₁ * j₂ = j₁ := by
    have : j₁ * (j₁ * j₂ * (j₁ * j₂)) = (j₁ * j₁) * (j₂ * j₁ * j₂) := by noncomm_ring
    rw [this, h1] at e0
    simpa using e0
  calc j₂ * j₁ = -(j₂ * j₁ * j₂ * j₂) := by rw [mul_assoc (j₂ * j₁), h2]; simp
    _ = -(j₁ * j₂) := by rw [e1]
    _ = -j₃ := by rw [h12]

end Units

section Rep

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Exact quaternionic units on `Y`: `j₁² = j₂² = j₃² = -1` and `j₁ j₂ = j₃`. -/
structure IsQuatUnits (j₁ j₂ j₃ : Y →L[ℝ] Y) : Prop where
  sq₁ : j₁ * j₁ = -1
  sq₂ : j₂ * j₂ = -1
  sq₃ : j₃ * j₃ = -1
  mul₁₂ : j₁ * j₂ = j₃

variable {j₁ j₂ j₃ : Y →L[ℝ] Y}

/-- The quaternion basis `(j₁, j₂, j₃)` of `L(Y)`. -/
def IsQuatUnits.basis (hJ : IsQuatUnits j₁ j₂ j₃) :
    QuaternionAlgebra.Basis (Y →L[ℝ] Y) (-1 : ℝ) 0 (-1) where
  i := j₁
  j := j₂
  k := j₃
  i_mul_i := by rw [hJ.sq₁]; simp
  j_mul_j := by rw [hJ.sq₂]; simp
  i_mul_j := hJ.mul₁₂
  j_mul_i := by rw [quat_units_anticomm hJ.sq₁ hJ.sq₂ hJ.sq₃ hJ.mul₁₂]; simp

/-- The action of the quaternions through `j₁, j₂, j₃`. -/
noncomputable def IsQuatUnits.rep (hJ : IsQuatUnits j₁ j₂ j₃) : ℍ[ℝ] →ₐ[ℝ] (Y →L[ℝ] Y) :=
  hJ.basis.liftHom

theorem IsQuatUnits.rep_apply (hJ : IsQuatUnits j₁ j₂ j₃) (a : ℍ[ℝ]) :
    hJ.rep a = a.re • (1 : Y →L[ℝ] Y) + a.imI • j₁ + a.imJ • j₂ + a.imK • j₃ := by
  simp [IsQuatUnits.rep, QuaternionAlgebra.Basis.lift, IsQuatUnits.basis,
    Algebra.algebraMap_eq_smul_one]

theorem IsQuatUnits.rep_star_mul (hJ : IsQuatUnits j₁ j₂ j₃) (a : ℍ[ℝ]) :
    hJ.rep (star a) * hJ.rep a = normSq a • (1 : Y →L[ℝ] Y) := by
  rw [← map_mul, star_mul_self, ← Algebra.algebraMap_eq_smul_one]
  exact hJ.rep.commutes (normSq a)

/-- A nonzero quaternion moves no nonzero vector to `0`. -/
theorem IsQuatUnits.rep_apply_ne_zero (hJ : IsQuatUnits j₁ j₂ j₃) {a : ℍ[ℝ]} (ha : a ≠ 0)
    {y : Y} (hy : y ≠ 0) : hJ.rep a y ≠ 0 := by
  intro h
  have h2 : hJ.rep (star a) (hJ.rep a y) = normSq a • y :=
    congrArg (fun T : Y →L[ℝ] Y => T y) (hJ.rep_star_mul a)
  rw [h, map_zero] at h2
  exact hy ((smul_eq_zero.1 h2.symm).resolve_left (normSq_ne_zero.2 ha))

theorem IsQuatUnits.continuous_rep_apply (hJ : IsQuatUnits j₁ j₂ j₃) (y : Y) :
    Continuous fun a : ℍ[ℝ] => hJ.rep a y := by
  have h : Continuous (hJ.rep.toLinearMap : ℍ[ℝ] → (Y →L[ℝ] Y)) :=
    hJ.rep.toLinearMap.continuous_of_finiteDimensional
  exact (ContinuousLinearMap.apply ℝ Y y).continuous.comp h

end Rep

section StraightHomotopy

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {j₁ j₂ j₃ : Y →L[ℝ] Y}

/-- The unnormalized straight homotopy `(1 - t) q y + t z`. -/
noncomputable def straightVec (hJ : IsQuatUnits j₁ j₂ j₃) (y z : Y) (p : I × ℍ[ℝ]) : Y :=
  (1 - (p.1 : ℝ)) • hJ.rep p.2 y + (p.1 : ℝ) • z

/-- If `y ≠ 0` and `z ∉ ℍ y`, then `(1 - t) q y + t z ≠ 0` for every `t ∈ [0, 1]` and every
`q ≠ 0`. -/
theorem straightVec_ne_zero (hJ : IsQuatUnits j₁ j₂ j₃) {y z : Y} (hy : y ≠ 0)
    (hz : ∀ a : ℍ[ℝ], hJ.rep a y ≠ z) (t : I) {q : ℍ[ℝ]} (hq : q ≠ 0) :
    straightVec hJ y z (t, q) ≠ 0 := by
  intro h
  unfold straightVec at h
  by_cases ht : (t : ℝ) = 0
  · rw [ht, sub_zero, one_smul, zero_smul, add_zero] at h
    exact hJ.rep_apply_ne_zero hq hy h
  · apply hz ((-(1 - (t : ℝ)) / t) • q)
    apply smul_right_injective Y ht
    change (t : ℝ) • hJ.rep ((-(1 - (t : ℝ)) / t) • q) y = (t : ℝ) • z
    rw [map_smul, smul_apply, smul_smul, mul_div_cancel₀ _ ht, neg_smul,
      eq_neg_of_add_eq_zero_right h]

theorem continuous_straightVec (hJ : IsQuatUnits j₁ j₂ j₃) (y z : Y) :
    Continuous (straightVec hJ y z) := by
  unfold straightVec
  refine Continuous.add ?_ ?_
  · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((hJ.continuous_rep_apply y).comp continuous_snd)
  · exact (continuous_subtype_val.comp continuous_fst).smul continuous_const

/-- **The straight homotopy** `H : [0, 1] × Sp(1) → S_Y`,
`H(t, q) = ((1 - t) q y + t z) / ‖(1 - t) q y + t z‖`. -/
noncomputable def straightHomotopy (hJ : IsQuatUnits j₁ j₂ j₃) {y z : Y} (hy : y ≠ 0)
    (hz : ∀ a : ℍ[ℝ], hJ.rep a y ≠ z) :
    I × Metric.sphere (0 : ℍ[ℝ]) 1 → Metric.sphere (0 : Y) 1 := fun p =>
  ⟨‖straightVec hJ y z (p.1, p.2)‖⁻¹ • straightVec hJ y z (p.1, p.2), by
    have hne : straightVec hJ y z (p.1, p.2) ≠ 0 :=
      straightVec_ne_zero hJ hy hz p.1 (ne_zero_of_mem_unit_sphere p.2)
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]⟩

theorem continuous_straightHomotopy (hJ : IsQuatUnits j₁ j₂ j₃) {y z : Y} (hy : y ≠ 0)
    (hz : ∀ a : ℍ[ℝ], hJ.rep a y ≠ z) : Continuous (straightHomotopy hJ hy hz) := by
  refine Continuous.subtype_mk ?_ _
  have hv : Continuous fun p : I × Metric.sphere (0 : ℍ[ℝ]) 1 =>
      straightVec hJ y z (p.1, p.2) :=
    (continuous_straightVec hJ y z).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  refine Continuous.smul ?_ hv
  exact (continuous_norm.comp hv).inv₀ fun p =>
    norm_ne_zero_iff.2 (straightVec_ne_zero hJ hy hz p.1 (ne_zero_of_mem_unit_sphere p.2))

theorem straightHomotopy_zero (hJ : IsQuatUnits j₁ j₂ j₃) {y z : Y} (hy : y ≠ 0)
    (hz : ∀ a : ℍ[ℝ], hJ.rep a y ≠ z) (q : Metric.sphere (0 : ℍ[ℝ]) 1) :
    ((straightHomotopy hJ hy hz (0, q) : Metric.sphere (0 : Y) 1) : Y) =
      ‖hJ.rep q y‖⁻¹ • hJ.rep q y := by
  simp [straightHomotopy, straightVec]

/-- At time `0`, `H(0, q) = q y` when `q` acts isometrically on `y`. -/
theorem straightHomotopy_zero_of_norm (hJ : IsQuatUnits j₁ j₂ j₃) {y z : Y} (hy : y ≠ 0)
    (hz : ∀ a : ℍ[ℝ], hJ.rep a y ≠ z) (q : Metric.sphere (0 : ℍ[ℝ]) 1)
    (hq : ‖hJ.rep q y‖ = 1) :
    ((straightHomotopy hJ hy hz (0, q) : Metric.sphere (0 : Y) 1) : Y) = hJ.rep q y := by
  rw [straightHomotopy_zero, hq, inv_one, one_smul]

/-- At time `1`, `H(1, q) = z / ‖z‖` for every `q`. -/
theorem straightHomotopy_one (hJ : IsQuatUnits j₁ j₂ j₃) {y z : Y} (hy : y ≠ 0)
    (hz : ∀ a : ℍ[ℝ], hJ.rep a y ≠ z) (q : Metric.sphere (0 : ℍ[ℝ]) 1) :
    ((straightHomotopy hJ hy hz (1, q) : Metric.sphere (0 : Y) 1) : Y) = ‖z‖⁻¹ • z := by
  simp [straightHomotopy, straightVec]

end StraightHomotopy

section LineSet

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {j₁ j₂ j₃ : Y →L[ℝ] Y}

/-- The pure quaternion `a₀ i + a₁ j + a₂ k` of `a : Fin 3 → ℝ`, as a linear map. -/
noncomputable def pureQuatL : (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ] where
  toFun a := ⟨0, a 0, a 1, a 2⟩
  map_add' a b := by ext <;> simp
  map_smul' c a := by ext <;> simp

@[simp] theorem pureQuatL_apply (a : Fin 3 → ℝ) : pureQuatL a = ⟨0, a 0, a 1, a 2⟩ := rfl

/-- The commutator of pure quaternions is twice the cross product. -/
theorem pureQuatL_commutator (a b : Fin 3 → ℝ) :
    pureQuatL a * pureQuatL b - pureQuatL b * pureQuatL a = (2 : ℝ) • pureQuatL (crossProduct a b) := by
  ext <;> simp [cross_apply] <;> ring

/-- A pure quaternion `a` acts as the operator `a₀ j₁ + a₁ j₂ + a₂ j₃`. -/
theorem IsQuatUnits.rep_pureQuatL (hJ : IsQuatUnits j₁ j₂ j₃) (a : Fin 3 → ℝ) :
    hJ.rep (pureQuatL a) = a 0 • j₁ + a 1 • j₂ + a 2 • j₃ := by
  rw [hJ.rep_apply]; simp

/-- `J ↦ J z` is injective on `s = span {j₁, j₂, j₃}` for `z ≠ 0`. -/
theorem IsQuatUnits.pure_apply_eq_zero (hJ : IsQuatUnits j₁ j₂ j₃) {z : Y} (hz : z ≠ 0)
    {a : Fin 3 → ℝ} (h : hJ.rep (pureQuatL a) z = 0) : a = 0 := by
  by_contra ha
  refine hJ.rep_apply_ne_zero ?_ hz h
  intro h0
  apply ha
  have h1 := congrArg QuaternionAlgebra.imI h0
  have h2 := congrArg QuaternionAlgebra.imJ h0
  have h3 := congrArg QuaternionAlgebra.imK h0
  simp at h1 h2 h3
  ext i; fin_cases i <;> simp [h1, h2, h3]

/-- The evaluation `T ↦ T z` as a linear map. -/
noncomputable def evalAt (z : Y) : (Y →L[ℝ] Y) →ₗ[ℝ] Y :=
  (ContinuousLinearMap.apply ℝ Y z).toLinearMap

@[simp] theorem evalAt_apply (z : Y) (T : Y →L[ℝ] Y) : evalAt z T = T z := rfl

/-- **The line set** `l(z) = {J ∈ s : J z ∈ h · z}`, in the coordinates
`a ↦ a₀ j₁ + a₁ j₂ + a₂ j₃` of `s = span {j₁, j₂, j₃}`. -/
noncomputable def lineSet (hJ : IsQuatUnits j₁ j₂ j₃) (h : Submodule ℝ (Y →L[ℝ] Y)) (z : Y) :
    Submodule ℝ (Fin 3 → ℝ) :=
  (h.map (evalAt z)).comap (evalAt z ∘ₗ hJ.rep.toLinearMap ∘ₗ pureQuatL)

theorem mem_lineSet (hJ : IsQuatUnits j₁ j₂ j₃) (h : Submodule ℝ (Y →L[ℝ] Y)) (z : Y)
    (a : Fin 3 → ℝ) : a ∈ lineSet hJ h z ↔ ∃ S ∈ h, S z = hJ.rep (pureQuatL a) z := by
  simp [lineSet]

/-- **Case `c = 1` closure.** If `h` is closed under commutators and commutes with `s`, the
line set `l(z)` is closed under the cross product (that is, under the bracket of `s`). -/
theorem lineSet_cross_mem (hJ : IsQuatUnits j₁ j₂ j₃) (h : Submodule ℝ (Y →L[ℝ] Y))
    (hbr : ∀ S ∈ h, ∀ S' ∈ h, S * S' - S' * S ∈ h)
    (hcomm : ∀ S ∈ h, ∀ a : Fin 3 → ℝ, S * hJ.rep (pureQuatL a) = hJ.rep (pureQuatL a) * S)
    (z : Y) {a b : Fin 3 → ℝ} (ha : a ∈ lineSet hJ h z) (hb : b ∈ lineSet hJ h z) :
    crossProduct a b ∈ lineSet hJ h z := by
  rw [mem_lineSet] at ha hb ⊢
  obtain ⟨S, hS, hSz⟩ := ha
  obtain ⟨S', hS', hS'z⟩ := hb
  refine ⟨(1 / 2 : ℝ) • (S' * S - S * S'), h.smul_mem _ (hbr S' hS' S hS), ?_⟩
  have hc : hJ.rep (pureQuatL (crossProduct a b)) =
      (1 / 2 : ℝ) • (hJ.rep (pureQuatL a) * hJ.rep (pureQuatL b) -
        hJ.rep (pureQuatL b) * hJ.rep (pureQuatL a)) := by
    rw [← map_mul hJ.rep, ← map_mul hJ.rep, ← map_sub hJ.rep, pureQuatL_commutator, map_smul,
      smul_smul]
    norm_num
  rw [hc]
  change (1 / 2 : ℝ) • (S' (S z) - S (S' z)) =
    (1 / 2 : ℝ) • (hJ.rep (pureQuatL a) (hJ.rep (pureQuatL b) z) -
      hJ.rep (pureQuatL b) (hJ.rep (pureQuatL a) z))
  have e1 : hJ.rep (pureQuatL a) (hJ.rep (pureQuatL b) z) = S' (S z) := by
    rw [← hS'z, hSz]
    exact (congrArg (fun T : Y →L[ℝ] Y => T z) (hcomm S' hS' a)).symm
  have e2 : hJ.rep (pureQuatL b) (hJ.rep (pureQuatL a) z) = S (S' z) := by
    rw [← hSz, hS'z]
    exact (congrArg (fun T : Y →L[ℝ] Y => T z) (hcomm S hS b)).symm
  rw [e1, e2]

end LineSet

section Su2Splitting

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {j₁ j₂ j₃ : Y →L[ℝ] Y}

/-- All nine products of quaternionic units, in the form `jₐ * (j_b * X)`. -/
theorem IsQuatUnits.mul_mul (hJ : IsQuatUnits j₁ j₂ j₃) (X : Y →L[ℝ] Y) :
    j₁ * (j₁ * X) = -X ∧ j₂ * (j₂ * X) = -X ∧ j₃ * (j₃ * X) = -X ∧
    j₁ * (j₂ * X) = j₃ * X ∧ j₂ * (j₁ * X) = -(j₃ * X) ∧
    j₂ * (j₃ * X) = j₁ * X ∧ j₃ * (j₂ * X) = -(j₁ * X) ∧
    j₃ * (j₁ * X) = j₂ * X ∧ j₁ * (j₃ * X) = -(j₂ * X) := by
  have h11 := hJ.sq₁
  have h22 := hJ.sq₂
  have h33 := hJ.sq₃
  have h12 := hJ.mul₁₂
  have h21 := quat_units_anticomm hJ.sq₁ hJ.sq₂ hJ.sq₃ hJ.mul₁₂
  have h13 : j₁ * j₃ = -j₂ := by rw [← h12, ← mul_assoc, h11, neg_one_mul]
  have h31 : j₃ * j₁ = j₂ := by
    rw [← h12, mul_assoc, h21, mul_neg, h13, neg_neg]
  have h32 : j₃ * j₂ = -j₁ := by rw [← h12, mul_assoc, h22, mul_neg_one]
  have h23 : j₂ * j₃ = j₁ := by
    rw [← h12, ← mul_assoc, h21, neg_mul, h32, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [← mul_assoc, h11, h22, h33, h12, h21, h13, h31, h32, h23, neg_mul, one_mul]

/-- The average of `T` over the quaternion group `{±1, ±j₁, ±j₂, ±j₃}`,
`C(T) = (T - j₁ T j₁ - j₂ T j₂ - j₃ T j₃) / 4`: a projection onto the commutant of `s`. -/
noncomputable def quatAvg (j₁ j₂ j₃ T : Y →L[ℝ] Y) : Y →L[ℝ] Y :=
  (1 / 4 : ℝ) • (T - (j₁ * T * j₁ + j₂ * T * j₂ + j₃ * T * j₃))

/-- **`C(T)` commutes with `j₁, j₂, j₃` for every `T`.** -/
theorem quatAvg_comm (hJ : IsQuatUnits j₁ j₂ j₃) (T : Y →L[ℝ] Y) :
    j₁ * quatAvg j₁ j₂ j₃ T = quatAvg j₁ j₂ j₃ T * j₁ ∧
    j₂ * quatAvg j₁ j₂ j₃ T = quatAvg j₁ j₂ j₃ T * j₂ ∧
    j₃ * quatAvg j₁ j₂ j₃ T = quatAvg j₁ j₂ j₃ T * j₃ := by
  have e11 : ∀ X, j₁ * (j₁ * X) = -X := fun X => (hJ.mul_mul X).1
  have e22 : ∀ X, j₂ * (j₂ * X) = -X := fun X => (hJ.mul_mul X).2.1
  have e33 : ∀ X, j₃ * (j₃ * X) = -X := fun X => (hJ.mul_mul X).2.2.1
  have e12 : ∀ X, j₁ * (j₂ * X) = j₃ * X := fun X => (hJ.mul_mul X).2.2.2.1
  have e21 : ∀ X, j₂ * (j₁ * X) = -(j₃ * X) := fun X => (hJ.mul_mul X).2.2.2.2.1
  have e23 : ∀ X, j₂ * (j₃ * X) = j₁ * X := fun X => (hJ.mul_mul X).2.2.2.2.2.1
  have e32 : ∀ X, j₃ * (j₂ * X) = -(j₁ * X) := fun X => (hJ.mul_mul X).2.2.2.2.2.2.1
  have e31 : ∀ X, j₃ * (j₁ * X) = j₂ * X := fun X => (hJ.mul_mul X).2.2.2.2.2.2.2.1
  have e13 : ∀ X, j₁ * (j₃ * X) = -(j₂ * X) := fun X => (hJ.mul_mul X).2.2.2.2.2.2.2.2
  have t11 := (hJ.mul_mul 1).1
  have t22 := (hJ.mul_mul 1).2.1
  have t33 := (hJ.mul_mul 1).2.2.1
  have t12 := (hJ.mul_mul 1).2.2.2.1
  have t21 := (hJ.mul_mul 1).2.2.2.2.1
  have t23 := (hJ.mul_mul 1).2.2.2.2.2.1
  have t32 := (hJ.mul_mul 1).2.2.2.2.2.2.1
  have t31 := (hJ.mul_mul 1).2.2.2.2.2.2.2.1
  have t13 := (hJ.mul_mul 1).2.2.2.2.2.2.2.2
  simp only [mul_one] at t11 t22 t33 t12 t21 t23 t32 t31 t13
  unfold quatAvg
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, e11, e22, e33, e12, e21, e23, e32,
      e31, e13, t11, t22, t33, t12, t21, t23, t32, t31, t13, mul_neg, mul_one]
    abel

/-- `T - C(T) = -(1/4) Σ [T, jₐ] jₐ`. -/
theorem sub_quatAvg (hJ : IsQuatUnits j₁ j₂ j₃) (T : Y →L[ℝ] Y) :
    T - quatAvg j₁ j₂ j₃ T =
      -((1 / 4 : ℝ) • ((T * j₁ - j₁ * T) * j₁ + (T * j₂ - j₂ * T) * j₂ +
        (T * j₃ - j₃ * T) * j₃)) := by
  unfold quatAvg
  have e1 : T * j₁ * j₁ = -T := by rw [mul_assoc, hJ.sq₁, mul_neg_one]
  have e2 : T * j₂ * j₂ = -T := by rw [mul_assoc, hJ.sq₂, mul_neg_one]
  have e3 : T * j₃ * j₃ = -T := by rw [mul_assoc, hJ.sq₃, mul_neg_one]
  simp only [sub_mul, e1, e2, e3]
  module

/-- **The `su(2)` splitting.** If `[T, jₐ] ∈ s = span {j₁, j₂, j₃}` for each `a` (for instance
when `s` is an ideal containing the brackets with `T`), then `T = (T - C(T)) + C(T)` with
`T - C(T) ∈ span {1, j₁, j₂, j₃}` and `C(T)` commuting with `s`. -/
theorem sub_quatAvg_mem_span (hJ : IsQuatUnits j₁ j₂ j₃) (T : Y →L[ℝ] Y)
    (hT : ∀ j ∈ ({j₁, j₂, j₃} : Set (Y →L[ℝ] Y)),
      T * j - j * T ∈ Submodule.span ℝ ({j₁, j₂, j₃} : Set (Y →L[ℝ] Y))) :
    T - quatAvg j₁ j₂ j₃ T ∈ Submodule.span ℝ ({1, j₁, j₂, j₃} : Set (Y →L[ℝ] Y)) := by
  set V := Submodule.span ℝ ({1, j₁, j₂, j₃} : Set (Y →L[ℝ] Y))
  obtain ⟨e11, e22, e33, e12, e21, e23, e32, e31, e13⟩ := hJ.mul_mul 1
  simp only [mul_one] at e11 e22 e33 e12 e21 e23 e32 e31 e13
  have hmem : ∀ j ∈ ({j₁, j₂, j₃} : Set (Y →L[ℝ] Y)),
      ∀ X ∈ Submodule.span ℝ ({j₁, j₂, j₃} : Set (Y →L[ℝ] Y)), X * j ∈ V := by
    intro j hj X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hj
        rcases hx with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
          simp only [e11, e22, e33, e12, e21, e23, e32, e31, e13, Submodule.neg_mem_iff] <;>
          exact Submodule.subset_span (by simp)
    | zero => rw [zero_mul]; exact V.zero_mem
    | add x y _ _ hx hy => rw [add_mul]; exact V.add_mem hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact V.smul_mem c hx
  rw [sub_quatAvg hJ]
  refine V.neg_mem (V.smul_mem _ (V.add_mem (V.add_mem ?_ ?_) ?_))
  · exact hmem j₁ (by simp) _ (hT j₁ (by simp))
  · exact hmem j₂ (by simp) _ (hT j₂ (by simp))
  · exact hmem j₃ (by simp) _ (hT j₃ (by simp))

/-- `C(T) = T` when `T` commutes with `s`. -/
theorem quatAvg_eq_self (hJ : IsQuatUnits j₁ j₂ j₃) {T : Y →L[ℝ] Y}
    (h1 : T * j₁ = j₁ * T) (h2 : T * j₂ = j₂ * T) (h3 : T * j₃ = j₃ * T) :
    quatAvg j₁ j₂ j₃ T = T := by
  have := sub_quatAvg hJ T
  simp only [h1, h2, h3, sub_self, zero_mul, add_zero, smul_zero, neg_zero,
    sub_eq_zero] at this
  exact this.symm

end Su2Splitting

end MicrotransitiveBanachSpacesAreHilbert.Problem15

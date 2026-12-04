/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic

/-!
# Unit Quaternions, the 3-Sphere and the Hopf Map

Quaternion facts used in the proof, Section B6 (the `Sp(1)` parametrization and the formula
for the Hopf map in the case `c = 2`).

* `sp1Equiv`: the unit quaternions `Sp(1)` are homeomorphic to the unit sphere of
  `EuclideanSpace ℝ (Fin 4)`, by `x₀ + x₁ i + x₂ j + x₃ k ↦ (x₀, x₁, x₂, x₃)`.
* `hopfFormula`: the map `S³ → S²`,
  `(x₀, x₁, x₂, x₃) ↦ (2(x₀ x₂ + x₁ x₃), 2(x₁ x₂ - x₀ x₃), x₀² + x₁² - x₂² - x₃²)`.
* `hopfFormula_eq_conj` (the formula check): for `q = x₀ + x₁ i + x₂ j + x₃ k`, the value
  `hopfFormula x` is the `(k, j, i)`-coordinate vector of `q⁻¹ i q`.
* `hopfFormula_ne_perm_conj_k`: the map `q ↦ q k q⁻¹` written in the proof, Section B6, is not
  `hopfFormula` under any permutation of coordinates (the two differ at `q = i`).
* `hopf_nullHomotopic_of_conj_nullHomotopic`: if `q ↦ q e q⁻¹` is null-homotopic for some unit
  pure quaternion `e`, then so is `hopfFormula`. The two differ by `q ↦ q⁻¹ r⁻¹` on `S³`
  (with `r i r⁻¹ = e`) and by reversing the coordinates of `S²`, both homeomorphisms.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Quaternion unitInterval

/-- The unit sphere `S³` of `EuclideanSpace ℝ (Fin 4)`. -/
abbrev Sph3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The unit sphere `S²` of `EuclideanSpace ℝ (Fin 3)`. -/
abbrev Sph2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

section Coordinates

/-- The quaternion `x₀ + x₁ i + x₂ j + x₃ k` of a point of `ℝ⁴`. -/
noncomputable def quatOf (x : EuclideanSpace ℝ (Fin 4)) : ℍ[ℝ] :=
  linearIsometryEquivTuple.symm x

/-- The point `(a₀, a₁, a₂, a₃)` of `ℝ⁴` of a quaternion. -/
noncomputable def toE4 (a : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 4) :=
  linearIsometryEquivTuple a

@[simp] theorem quatOf_toE4 (a : ℍ[ℝ]) : quatOf (toE4 a) = a :=
  linearIsometryEquivTuple.symm_apply_apply a

@[simp] theorem toE4_quatOf (x : EuclideanSpace ℝ (Fin 4)) : toE4 (quatOf x) = x :=
  linearIsometryEquivTuple.apply_symm_apply x

@[simp] theorem norm_quatOf (x : EuclideanSpace ℝ (Fin 4)) : ‖quatOf x‖ = ‖x‖ :=
  linearIsometryEquivTuple.symm.norm_map x

@[simp] theorem norm_toE4 (a : ℍ[ℝ]) : ‖toE4 a‖ = ‖a‖ :=
  linearIsometryEquivTuple.norm_map a

theorem continuous_quatOf : Continuous quatOf :=
  linearIsometryEquivTuple.symm.continuous

theorem continuous_toE4 : Continuous toE4 :=
  linearIsometryEquivTuple.continuous

@[simp] theorem quatOf_re (x : EuclideanSpace ℝ (Fin 4)) : (quatOf x).re = x 0 := rfl
@[simp] theorem quatOf_imI (x : EuclideanSpace ℝ (Fin 4)) : (quatOf x).imI = x 1 := rfl
@[simp] theorem quatOf_imJ (x : EuclideanSpace ℝ (Fin 4)) : (quatOf x).imJ = x 2 := rfl
@[simp] theorem quatOf_imK (x : EuclideanSpace ℝ (Fin 4)) : (quatOf x).imK = x 3 := rfl

/-- The coordinates `(a₁, a₂, a₃)` of the imaginary part of a quaternion. -/
noncomputable def pureCoords (a : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a.imI, a.imJ, a.imK]

/-- The reversed coordinates `(a₃, a₂, a₁)` of the imaginary part of a quaternion. -/
noncomputable def revCoords (a : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a.imK, a.imJ, a.imI]

/-- The pure quaternion `v₀ i + v₁ j + v₂ k` of a point of `ℝ³`. -/
noncomputable def pureQuat (v : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] := ⟨0, v 0, v 1, v 2⟩

theorem continuous_pureCoords : Continuous pureCoords := by
  unfold pureCoords
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_imI
  · exact continuous_imJ
  · exact continuous_imK

theorem norm_sq_pureCoords (a : ℍ[ℝ]) :
    ‖pureCoords a‖ ^ 2 = a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [pureCoords]

theorem norm_eq_one_of_sq {E : Type*} [SeminormedAddCommGroup E] {x : E} (h : ‖x‖ ^ 2 = 1) :
    ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 h

theorem norm_sq_eq_sum (a : ℍ[ℝ]) :
    ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  rw [sq, ← normSq_eq_norm_mul_self, normSq_def']

theorem norm_sq_E4 (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [← norm_quatOf, norm_sq_eq_sum]
  rfl

theorem norm_sq_E3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

end Coordinates

section Sp1

theorem toE4_mem_sph3 (a : Metric.sphere (0 : ℍ[ℝ]) 1) : toE4 a ∈ Sph3 := by
  rw [mem_sphere_zero_iff_norm, norm_toE4]; exact mem_sphere_zero_iff_norm.1 a.2

theorem quatOf_mem_sphere (x : Sph3) : quatOf x ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_quatOf]; exact mem_sphere_zero_iff_norm.1 x.2

/-- **`Sp(1) ≅ S³`.** The unit quaternions are homeomorphic to the unit sphere of `ℝ⁴`. -/
noncomputable def sp1Equiv : Metric.sphere (0 : ℍ[ℝ]) 1 ≃ₜ Sph3 where
  toFun a := ⟨toE4 a, toE4_mem_sph3 a⟩
  invFun x := ⟨quatOf x, quatOf_mem_sphere x⟩
  left_inv a := Subtype.ext (quatOf_toE4 a)
  right_inv x := Subtype.ext (toE4_quatOf x)
  continuous_toFun := (continuous_toE4.comp continuous_subtype_val).subtype_mk toE4_mem_sph3
  continuous_invFun :=
    (continuous_quatOf.comp continuous_subtype_val).subtype_mk quatOf_mem_sphere

@[simp] theorem sp1Equiv_apply (a : Metric.sphere (0 : ℍ[ℝ]) 1) :
    ((sp1Equiv a : Sph3) : EuclideanSpace ℝ (Fin 4)) = toE4 a := rfl

@[simp] theorem sp1Equiv_symm_apply (x : Sph3) :
    ((sp1Equiv.symm x : Metric.sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = quatOf x := rfl

theorem norm_quatOf_sph3 (x : Sph3) : ‖quatOf x‖ = 1 := by
  rw [norm_quatOf]; exact mem_sphere_zero_iff_norm.1 x.2

end Sp1

section Hopf

/-- The Hopf map `S³ → S²`,
`(x₀, x₁, x₂, x₃) ↦ (2(x₀ x₂ + x₁ x₃), 2(x₁ x₂ - x₀ x₃), x₀² + x₁² - x₂² - x₃²)`. -/
noncomputable def hopfFormula :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x =>
  let x₀ := x.1.ofLp 0
  let x₁ := x.1.ofLp 1
  let x₂ := x.1.ofLp 2
  let x₃ := x.1.ofLp 3
  ⟨WithLp.toLp 2 ![2 * (x₀ * x₂ + x₁ * x₃), 2 * (x₁ * x₂ - x₀ * x₃),
      x₀ ^ 2 + x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hx : ‖x.1‖ = 1 := by
      have h := x.2
      simp only [Metric.mem_sphere, dist_zero_right] at h
      exact h
    have hx_sq : x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq x.1
      rw [hx, one_pow, Fin.sum_univ_four] at h1
      simpa [Real.norm_eq_abs, sq_abs, x₀, x₁, x₂, x₃] using h1.symm
    have hsq : ‖(WithLp.toLp 2 ![2 * (x₀ * x₂ + x₁ * x₃), 2 * (x₁ * x₂ - x₀ * x₃),
        x₀ ^ 2 + x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      have hpoly :
          (2 * (x₀ * x₂ + x₁ * x₃)) ^ 2 + (2 * (x₁ * x₂ - x₀ * x₃)) ^ 2 +
            (x₀ ^ 2 + x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2) ^ 2 =
          (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) ^ 2 := by ring
      rw [hpoly, hx_sq, one_pow]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![2 * (x₀ * x₂ + x₁ * x₃), 2 * (x₁ * x₂ - x₀ * x₃),
        x₀ ^ 2 + x₁ ^ 2 - x₂ ^ 2 - x₃ ^ 2] : EuclideanSpace ℝ (Fin 3))]⟩

/-- The quaternion unit `i`. -/
def qI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion unit `j`. -/
def qJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- The quaternion unit `k`. -/
def qK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- **Formula check for the Hopf map.** For `q = x₀ + x₁ i + x₂ j + x₃ k`, `hopfFormula x` is
the `(k, j, i)`-coordinate vector of `q̄ i q` (which is `q⁻¹ i q` for a unit `q`). -/
theorem hopfFormula_eq_conj (x : Sph3) :
    ((hopfFormula x : Sph2) : EuclideanSpace ℝ (Fin 3)) =
      revCoords (star (quatOf x) * qI * quatOf x) := by
  ext i
  fin_cases i <;> simp [hopfFormula, revCoords, qI] <;> ring

/-- The map `q ↦ q k q⁻¹` written in the proof, Section B6, in `(i, j, k)`-coordinates. -/
theorem conj_k_coords (a : ℍ[ℝ]) :
    pureCoords (a * qK * star a) =
      WithLp.toLp 2 ![2 * (a.re * a.imJ + a.imI * a.imK), 2 * (a.imJ * a.imK - a.re * a.imI),
        a.re ^ 2 - a.imI ^ 2 - a.imJ ^ 2 + a.imK ^ 2] := by
  ext i
  fin_cases i <;> simp [pureCoords, qK] <;> ring

/-- The point `(0, 1, 0, 0) ∈ S³`, that is, the quaternion `i`. -/
noncomputable def sph3I : Sph3 :=
  ⟨toE4 qI, by
    rw [mem_sphere_zero_iff_norm, norm_toE4]
    exact norm_eq_one_of_sq (by rw [norm_sq_eq_sum]; simp [qI])⟩

/-- **The printed conjugation is not the Hopf map in any coordinate order.** For every
permutation of the three coordinates, `q ↦ q k q⁻¹` differs from `hopfFormula` at
`q = i`: the coordinates of `hopfFormula i` sum to `1`, those of `i k i⁻¹ = -k` to `-1`. -/
theorem hopfFormula_ne_perm_conj_k (perm : Equiv.Perm (Fin 3)) :
    ∃ x : Sph3, (fun m => (hopfFormula x : EuclideanSpace ℝ (Fin 3)) m) ≠
      fun m => pureCoords (quatOf x * qK * star (quatOf x)) (perm m) := by
  refine ⟨sph3I, fun h => ?_⟩
  have hsum := congrArg (fun f : Fin 3 → ℝ => ∑ m, f m) h
  simp only at hsum
  rw [Equiv.sum_comp perm (fun m => pureCoords (quatOf sph3I * qK * star (quatOf sph3I)) m)] at hsum
  simp [Fin.sum_univ_three, hopfFormula, pureCoords, sph3I, qI, qK, toE4] at hsum
  norm_num at hsum

end Hopf

section ConjugationMap

theorem pureQuat_re (v : EuclideanSpace ℝ (Fin 3)) : (pureQuat v).re = 0 := rfl

theorem norm_pureQuat (v : EuclideanSpace ℝ (Fin 3)) : ‖pureQuat v‖ = ‖v‖ := by
  have h1 : ‖pureQuat v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_E3]; simp [pureQuat]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- `‖pureCoords (q e q̄)‖² = ‖q‖⁴ ‖e‖²` for a pure quaternion `e`. -/
theorem norm_sq_pureCoords_conj (a e : ℍ[ℝ]) (he : e.re = 0) :
    ‖pureCoords (a * e * star a)‖ ^ 2 = (‖a‖ ^ 2) ^ 2 * ‖e‖ ^ 2 := by
  rw [norm_sq_pureCoords, norm_sq_eq_sum, norm_sq_eq_sum, he]
  simp only [imI_mul, imJ_mul, imK_mul, re_mul, re_star, imI_star, imJ_star, imK_star, he]
  ring

theorem mem_sph2_pureCoords_conj {a e : ℍ[ℝ]} (ha : ‖a‖ = 1) (he : e.re = 0) (he1 : ‖e‖ = 1) :
    pureCoords (a * e * star a) ∈ Sph2 := by
  rw [mem_sphere_zero_iff_norm]
  have h := norm_sq_pureCoords_conj a e he
  rw [ha, he1, one_pow, one_pow, one_mul] at h
  exact norm_eq_one_of_sq h

/-- The conjugation map `S³ → S²`, `q ↦ q e q⁻¹` in `(i, j, k)`-coordinates, for the unit pure
quaternion `e` of `v ∈ S²`. -/
noncomputable def conjSph (v : Sph2) (x : Sph3) : Sph2 :=
  ⟨pureCoords (quatOf x * pureQuat v * star (quatOf x)),
    mem_sph2_pureCoords_conj (norm_quatOf_sph3 x) (pureQuat_re v)
      (by rw [norm_pureQuat]; exact mem_sphere_zero_iff_norm.1 v.2)⟩

theorem continuous_conjSph (v : Sph2) : Continuous (conjSph v) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pureCoords.comp ?_
  have hq : Continuous fun x : Sph3 => quatOf x := continuous_quatOf.comp continuous_subtype_val
  exact (hq.mul continuous_const).mul (continuous_star.comp hq)

/-- Every unit pure quaternion `e` is conjugate to `i`: there is a unit `r` with `r i = e r`. -/
theorem exists_unit_mul_qI_eq (e : ℍ[ℝ]) (hre : e.re = 0) (he1 : ‖e‖ = 1) :
    ∃ r : ℍ[ℝ], ‖r‖ = 1 ∧ r * qI = e * r := by
  have hII : qI * qI = -1 := by ext <;> simp [qI]
  have hee : e * e = -1 := by
    have h2 := norm_sq_eq_sum e
    rw [he1, hre] at h2
    ext <;> simp [hre] <;> nlinarith
  by_cases hneg : e = -qI
  · refine ⟨qJ, ?_, ?_⟩
    · exact norm_eq_one_of_sq (by rw [norm_sq_eq_sum]; simp [qJ])
    · subst hneg; ext <;> simp [qI, qJ]
  · set r₀ := 1 - e * qI with hr₀
    have hcomm : r₀ * qI = e * r₀ := by
      rw [hr₀, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hII, ← mul_assoc, hee]
      simp only [mul_neg, mul_one, neg_mul, one_mul, sub_neg_eq_add]
      abel
    have hr₀ne : r₀ ≠ 0 := by
      intro h0
      apply hneg
      have h1 : e * qI = 1 := (sub_eq_zero.1 h0).symm
      calc e = e * (qI * -qI) := by rw [mul_neg, hII, neg_neg, mul_one]
        _ = (e * qI) * -qI := by rw [mul_assoc]
        _ = -qI := by rw [h1, one_mul]
    refine ⟨‖r₀‖⁻¹ • r₀, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hr₀ne)]
    · rw [smul_mul_assoc, hcomm, mul_smul_comm]

theorem norm_sq_of_norm_one {a : ℍ[ℝ]} (ha : ‖a‖ = 1) : star a * a = 1 := by
  rw [star_mul_self, normSq_eq_norm_mul_self, ha, mul_one]; rfl

/-- **Hopf map from a conjugation map.** If `q ↦ q e q⁻¹ : S³ → S²` is null-homotopic for the
unit pure quaternion `e` of some `v ∈ S²`, then `hopfFormula` is null-homotopic. -/
theorem hopf_nullHomotopic_of_conj_nullHomotopic (v : Sph2)
    (hnull : ∃ (H : I × Sph3 → Sph2) (c : Sph2),
      Continuous H ∧ (∀ x, H (0, x) = conjSph v x) ∧ (∀ x, H (1, x) = c)) :
    ∃ (H : I × Sph3 → Sph2) (c : Sph2),
      Continuous H ∧ (∀ x, H (0, x) = hopfFormula x) ∧ (∀ x, H (1, x) = c) := by
  obtain ⟨H, c, hH, hH0, hH1⟩ := hnull
  obtain ⟨r, hr1, hr⟩ := exists_unit_mul_qI_eq (pureQuat v) (pureQuat_re v)
    (by rw [norm_pureQuat]; exact mem_sphere_zero_iff_norm.1 v.2)
  -- the reparametrization `x ↦ q̄ r̄` of `S³`
  let ψ : Sph3 → Sph3 := fun x => ⟨toE4 (star (quatOf x) * star r), by
    rw [mem_sphere_zero_iff_norm, norm_toE4, norm_mul, norm_star, norm_star,
      norm_quatOf_sph3, hr1, one_mul]⟩
  have hψ : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_toE4.comp ?_
    exact (continuous_star.comp (continuous_quatOf.comp continuous_subtype_val)).mul
      continuous_const
  -- the coordinate reversal of `S²`
  let ρ : Sph2 → Sph2 := fun w => ⟨WithLp.toLp 2 ![w.1 2, w.1 1, w.1 0], by
    rw [mem_sphere_zero_iff_norm]
    have h := norm_sq_E3 w.1
    rw [mem_sphere_zero_iff_norm.1 w.2] at h
    have h2 : ‖(WithLp.toLp 2 ![w.1 2, w.1 1, w.1 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [norm_sq_E3]; simp; linarith
    exact norm_eq_one_of_sq h2⟩
  have hρ : Continuous ρ := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i <;> exact (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val
  refine ⟨fun p => ρ (H (p.1, ψ p.2)), ρ c, ?_, fun x => ?_, fun x => ?_⟩
  · exact hρ.comp (hH.comp (continuous_fst.prodMk (hψ.comp continuous_snd)))
  · change ρ (H (0, ψ x)) = hopfFormula x
    rw [hH0]
    have hstar : star r * pureQuat v * r = qI := by
      calc star r * pureQuat v * r = star r * (pureQuat v * r) := by rw [mul_assoc]
        _ = star r * (r * qI) := by rw [hr]
        _ = (star r * r) * qI := by rw [mul_assoc]
        _ = qI := by rw [norm_sq_of_norm_one hr1, one_mul]
    have hkey : quatOf (ψ x) * pureQuat v * star (quatOf (ψ x)) =
        star (quatOf x) * qI * quatOf x := by
      change quatOf (toE4 (star (quatOf x) * star r)) * pureQuat v *
          star (quatOf (toE4 (star (quatOf x) * star r))) = _
      rw [quatOf_toE4, star_mul, star_star, star_star]
      calc star (quatOf x) * star r * pureQuat v * (r * quatOf x)
          = star (quatOf x) * (star r * pureQuat v * r) * quatOf x := by
            simp only [mul_assoc]
        _ = star (quatOf x) * qI * quatOf x := by rw [hstar]
    apply Subtype.ext
    rw [hopfFormula_eq_conj]
    change WithLp.toLp 2 ![(pureCoords (quatOf (ψ x) * pureQuat v * star (quatOf (ψ x)))) 2,
      (pureCoords (quatOf (ψ x) * pureQuat v * star (quatOf (ψ x)))) 1,
      (pureCoords (quatOf (ψ x) * pureQuat v * star (quatOf (ψ x)))) 0] = _
    rw [hkey]
    rfl
  · change ρ (H (1, ψ x)) = ρ c
    rw [hH1]

end ConjugationMap

end MicrotransitiveBanachSpacesAreHilbert.Problem15

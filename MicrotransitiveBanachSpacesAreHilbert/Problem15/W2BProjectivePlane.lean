/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Tactic

/-!
# The Projective Plane as a Quotient of `S²` and its Double Covering

The case `c = 2` of the proof, Section B6, sends a unit vector `w` to the line `l(w)` in the
projective plane `P(s)`, and lifts through the `2 : 1` covering `S² → P(s)`, `J ↦ ℝ J`. This file
builds that covering for `S² ⊆ ℝ³`: the quotient of the unit sphere by the antipodal action of
`{±1}` (the unit sphere of `ℝ`), which is free and finite, hence a covering map.

* `projPlane`: the quotient `S² / {±1}`.
* `isCoveringMap_toProjPlane`: the quotient map `S² → projPlane` is a covering map.
* `toProjPlane_eq_iff`: two unit vectors have the same image iff they are equal or opposite.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Metric

section ProjectivePlane

/-- The unit sphere of `ℝ` is `{1, -1}`. -/
theorem mem_sphere_real_iff (a : ℝ) : a ∈ sphere (0 : ℝ) 1 ↔ a = 1 ∨ a = -1 := by
  rw [mem_sphere_zero_iff_norm, Real.norm_eq_abs]
  exact abs_eq zero_le_one

instance finite_sphere_real : Finite (sphere (0 : ℝ) 1) := by
  have : (sphere (0 : ℝ) 1) ⊆ ({1, -1} : Set ℝ) := fun a ha => by
    rcases (mem_sphere_real_iff a).1 ha with h | h <;> simp [h]
  exact ((Set.toFinite _).subset this).to_subtype

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The antipodal action of `{±1}` on the unit sphere is free. -/
instance isCancelSMul_sphere_real : IsCancelSMul (sphere (0 : ℝ) 1) (sphere (0 : E) 1) where
  left_cancel' a b c h := by
    have h' := congrArg Subtype.val h
    change (a : ℝ) • (b : E) = (a : ℝ) • (c : E) at h'
    have ha : (a : ℝ) ≠ 0 := ne_zero_of_mem_unit_sphere a
    exact Subtype.ext (smul_right_injective E ha h')
  right_cancel' a b c h := by
    have h' := congrArg Subtype.val h
    change (a : ℝ) • (c : E) = (b : ℝ) • (c : E) at h'
    have hc : (c : E) ≠ 0 := ne_zero_of_mem_unit_sphere c
    exact Subtype.ext (smul_left_injective ℝ hc h')

/-- The projective plane `P(ℝ³) = S² / {±1}`. -/
abbrev projPlane :=
  Quotient (MulAction.orbitRel (sphere (0 : ℝ) 1) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- The quotient map `S² → P(ℝ³)`, `J ↦ ℝ J`. -/
noncomputable def toProjPlane : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → projPlane :=
  Quotient.mk _

/-- **The double covering `S² → P(ℝ³)`.** -/
theorem isCoveringMap_toProjPlane : IsCoveringMap toProjPlane :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := sphere (0 : ℝ) 1) (E := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).isCoveringMap

/-- Two unit vectors span the same line iff they are equal or opposite. -/
theorem toProjPlane_eq_iff (u v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    toProjPlane u = toProjPlane v ↔ (u : EuclideanSpace ℝ (Fin 3)) = v ∨
      (u : EuclideanSpace ℝ (Fin 3)) = -v := by
  unfold toProjPlane
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨a, ha⟩
    have h := congrArg Subtype.val ha
    change (a : ℝ) • (v : EuclideanSpace ℝ (Fin 3)) = u at h
    rcases (mem_sphere_real_iff a).1 a.2 with h1 | h1 <;> rw [h1] at h
    · left; rw [← h, one_smul]
    · right; rw [← h, neg_one_smul]
  · rintro (h | h)
    · exact ⟨1, Subtype.ext (by change (1 : ℝ) • (v : EuclideanSpace ℝ (Fin 3)) = u; simp [h])⟩
    · refine ⟨⟨-1, (mem_sphere_real_iff _).2 (Or.inr rfl)⟩, Subtype.ext ?_⟩
      change (-1 : ℝ) • (v : EuclideanSpace ℝ (Fin 3)) = u
      rw [neg_one_smul, h]

end ProjectivePlane

end MicrotransitiveBanachSpacesAreHilbert.Problem15

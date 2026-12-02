/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.CorollaryC
public import MicrotransitiveBanachSpacesAreHilbert.HessianAtPoint
public import MicrotransitiveBanachSpacesAreHilbert.Modulus
public import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# From an equivalent inner product to a Hilbert-space isomorphism (`Corollary C`)

* `HilbertRenorm E`: a thin carrier structure around `E` so the inner-product norm induced by
  a coercive symmetric continuous bilinear form `B` never creates a `NormedAddCommGroup` diamond
  with `E`'s original norm.
* `exists_hilbert_equiv_of_bilinear`: given a real Banach space `E` and symmetric `B` with
  `m ‖a‖² ≤ B a a ≤ M ‖a‖²` (`m > 0`), produces a complete real inner product space `H`
  (`HilbertRenorm E`) and a continuous linear equivalence `E ≃L[ℝ] H`.
* `corollaryC_of_uniformConvex`: discharges `hG` and `hH` in `CorollaryC.corollaryC` via
  `HessianAtPoint`, handles both nontrivial and trivial (`Subsingleton E`) real Banach spaces,
  and concludes that every uniformly convex `Λ`-LT real Banach space is linearly homeomorphic
  to a real Hilbert space.

Attribution: Generated and checked by AI systems.
-/

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert

open Filter Topology

universe u

/-- Thin wrapper around `E` used to carry the Hilbert norm induced by an equivalent symmetric
bilinear form without colliding with `E`'s existing `NormedAddCommGroup` instance. -/
structure HilbertRenorm (E : Type u) where
  val : E

namespace HilbertRenorm

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

instance : Zero (HilbertRenorm E) := ⟨⟨0⟩⟩
instance : Add (HilbertRenorm E) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (HilbertRenorm E) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (HilbertRenorm E) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℝ (HilbertRenorm E) := ⟨fun r x => ⟨r • x.val⟩⟩

omit [AddCommGroup E] [Module ℝ E] in
@[ext]
theorem ext {x y : HilbertRenorm E} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup (HilbertRenorm E) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.val)
  add_comm a b := ext (add_comm a.val b.val)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)

instance : Module ℝ (HilbertRenorm E) where
  one_smul a := ext (one_smul ℝ a.val)
  mul_smul r s a := ext (mul_smul r s a.val)
  smul_zero r := ext (smul_zero r)
  smul_add r a b := ext (smul_add r a.val b.val)
  add_smul r s a := ext (add_smul r s a.val)
  zero_smul a := ext (zero_smul ℝ a.val)

end HilbertRenorm

/-- Given a real Banach space `E` and a symmetric continuous bilinear form `B` satisfying
`m ‖a‖² ≤ B a a ≤ M ‖a‖²` with `m > 0`, `E` is linearly homeomorphic to a real Hilbert space
in the same universe. -/
theorem exists_hilbert_equiv_of_bilinear {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {B : E →L[ℝ] E →L[ℝ] ℝ} (hsymm : ∀ a b, B a b = B b a)
    {m M : ℝ} (hm : 0 < m) (hB : ∀ a, m * ‖a‖ ^ 2 ≤ B a a ∧ B a a ≤ M * ‖a‖ ^ 2) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      Nonempty (E ≃L[ℝ] H) := by
  let cd : InnerProductSpace.Core ℝ (HilbertRenorm E) :=
    { inner := fun x y => B x.val y.val
      conj_inner_symm := fun x y => by simpa using hsymm y.val x.val
      re_inner_nonneg := fun x => by
        change 0 ≤ B x.val x.val
        linarith [(hB x.val).1, mul_nonneg hm.le (sq_nonneg ‖x.val‖)]
      add_left := fun x y z => by
        change B (x.val + y.val) z.val = B x.val z.val + B y.val z.val
        simp
      smul_left := fun x y r => by
        change B (r • x.val) y.val = r * B x.val y.val
        simp
      definite := fun x hx => by
        change B x.val x.val = 0 at hx
        have h1 : m * ‖x.val‖ ^ 2 ≤ 0 := by linarith [(hB x.val).1]
        have h2 : ‖x.val‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hm
        have h3 : ‖x.val‖ = 0 := by nlinarith [sq_nonneg ‖x.val‖, norm_nonneg x.val]
        exact HilbertRenorm.ext (norm_eq_zero.1 h3) }
  let : NormedAddCommGroup (HilbertRenorm E) := cd.toNormedAddCommGroup
  let : NormedSpace ℝ (HilbertRenorm E) :=
    { norm_smul_le := fun r x => by
        change Real.sqrt (B (r • x.val) (r • x.val)) ≤ ‖r‖ * Real.sqrt (B x.val x.val)
        have hBsmul : B (r • x.val) (r • x.val) = r ^ 2 * B x.val x.val := by
          rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; ring
        rw [hBsmul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs] }
  let : InnerProductSpace ℝ (HilbertRenorm E) :=
    { toNormedSpace := inferInstance
      inner := fun x y => B x.val y.val
      norm_sq_eq_re_inner := fun x => by
        change (Real.sqrt (B x.val x.val)) ^ 2 = B x.val x.val
        exact Real.sq_sqrt (cd.re_inner_nonneg x)
      conj_inner_symm := cd.conj_inner_symm
      add_left := cd.add_left
      smul_left := cd.smul_left }
  set M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  let eLin : E ≃ₗ[ℝ] HilbertRenorm E :=
    { toFun := HilbertRenorm.mk
      invFun := HilbertRenorm.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcont_to : Continuous eLin := by
    let hclm := LinearMap.mkContinuous eLin.toLinearMap (Real.sqrt M') fun a => by
      change Real.sqrt (B a a) ≤ Real.sqrt M' * ‖a‖
      have h1 : B a a ≤ M' * ‖a‖ ^ 2 := (hB a).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left M 0) (sq_nonneg ‖a‖))
      calc Real.sqrt (B a a) ≤ Real.sqrt (M' * ‖a‖ ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt M' * Real.sqrt (‖a‖ ^ 2) := Real.sqrt_mul hM'0 (‖a‖ ^ 2)
        _ = Real.sqrt M' * ‖a‖ := by rw [Real.sqrt_sq (norm_nonneg a)]
    exact hclm.continuous.congr fun _ => rfl
  have hcont_inv : Continuous eLin.symm := by
    let hclm := LinearMap.mkContinuous eLin.symm.toLinearMap (Real.sqrt m)⁻¹ fun b => by
      change ‖b.val‖ ≤ (Real.sqrt m)⁻¹ * Real.sqrt (B b.val b.val)
      have hsm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
      have h1 : Real.sqrt m * ‖b.val‖ ≤ Real.sqrt (B b.val b.val) := by
        calc Real.sqrt m * ‖b.val‖ = Real.sqrt m * Real.sqrt (‖b.val‖ ^ 2) := by
              rw [Real.sqrt_sq (norm_nonneg b.val)]
          _ = Real.sqrt (m * ‖b.val‖ ^ 2) := (Real.sqrt_mul hm.le (‖b.val‖ ^ 2)).symm
          _ ≤ Real.sqrt (B b.val b.val) := Real.sqrt_le_sqrt (hB b.val).1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hsm.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hsm.ne', one_mul] at h2
    exact hclm.continuous.congr fun _ => rfl
  let eCL : E ≃L[ℝ] HilbertRenorm E :=
    { eLin with
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }
  have : CompleteSpace (HilbertRenorm E) :=
    UniformSpace.complete_of_cauchySeq_tendsto fun u hu => by
      have hv : CauchySeq (fun n => eCL.symm (u n)) :=
        eCL.symm.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hv
      refine ⟨eCL x, ?_⟩
      simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
        (eCL.continuous.tendsto x).comp hx
  exact ⟨HilbertRenorm E, inferInstance, inferInstance, inferInstance, ⟨eCL⟩⟩

/-- **Corollary C under uniform convexity (no citation needed).** Every complete uniformly convex
`Λ`-LT real Banach space (`Λ ≥ 1`), nontrivial or trivial, is linearly homeomorphic to a real
Hilbert space. -/
theorem corollaryC_of_uniformConvex {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [UniformConvexSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      Nonempty (E ≃L[ℝ] H) := by
  by_cases hnt : Nontrivial E
  · obtain ⟨w, hw0⟩ := exists_ne (0 : E)
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    set x₀ : E := ‖w‖⁻¹ • w with hx₀def
    have hx₀ : ‖x₀‖ = 1 := by
      rw [hx₀def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwpos,
        inv_mul_cancel₀ hwpos.ne']
    obtain ⟨J, hJ, -⟩ := lt_exists_J hLT
    have hG := hasFDerivAt_half_norm_sq_of_lt hLT hJ
    obtain ⟨H_sq, hH_sq⟩ := hasFDerivAt_G_sq_at_unit hLT hJ hx₀
    have hc : 0 < modulusOfConvexity E (1 / (4 * Λ)) :=
      modulusOfConvexity_pos (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
    obtain ⟨B, hsymm, m, hm, M, hB⟩ :=
      corollaryC hLT modulusOfConvexity_monotoneOn modulusOfConvexity_ineq hc hG hx₀ hH_sq
    exact exists_hilbert_equiv_of_bilinear hsymm hm hB
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    let : InnerProductSpace ℝ E :=
      { toNormedSpace := inferInstance
        inner := fun _ _ => 0
        norm_sq_eq_re_inner := fun x => by simp [Subsingleton.elim x 0]
        conj_inner_symm := fun _ _ => rfl
        add_left := fun _ _ _ => by simp
        smul_left := fun _ _ _ => by simp }
    exact ⟨E, inferInstance, inferInstance, inferInstance, ⟨ContinuousLinearEquiv.refl ℝ E⟩⟩

end MicrotransitiveBanachSpacesAreHilbert

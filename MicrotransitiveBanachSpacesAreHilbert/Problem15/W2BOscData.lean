/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.CorollaryC
public import MicrotransitiveBanachSpacesAreHilbert.WOTCompact
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BOsculatingJets

/-!
# Osculating Hilbert Structure, Block Decomposition, Fourth-Order Curvature Identity, and WOT Closure

This module builds Proposition A1.1(3), Proposition A5.1(1)–(2), and WOT-closedness of `Z(E)`
and its isotropy subalgebras on a complete uniformly convex `Λ`-LT real Banach space (`Λ ≥ 1`):

* `d2F_coercive_bounds`: `m ‖a‖² ≤ D²F(x₀)[a, a] ≤ M ‖a‖²` with `m > 0` (from baseline
  `CorollaryC.hess_coercive`).
* `exists_hilbert_equiv_with_inner`: given a symmetric continuous bilinear form `B`
  with `m ‖a‖² ≤ B a a ≤ M ‖a‖²` for all `a` and `m > 0`, produces a real Hilbert space
  `H` and `e : E ≃L[ℝ] H` satisfying `⟪e a, e b⟫_ℝ = B a b` identically.
* `OscData` bundles the Hilbert spaces and identifications for `E` and `ker DF(x₀)`
  and the symmetric cubic family `C`. The module defines `Wform` separately and
  defines `projV` given `DF(x₀)[x₀] = 1`.
* `OscData.skewPart`: assume `F` is smooth off zero, `x₀ ≠ 0` and `DF(x₀)[x₀] = 1`.
  For `S ∈ Z(E)`, the block decomposition on `ℝ x₀ ⊕ V_{x₀}` gives
  `A_S = B_S - (1/2) C_{v}` with `B_S† = -B_S` (`skewPart_isSkewAdjoint`), `isotropy_skewAdjoint`,
  Proposition A5.1(1) (`derivAction3_skewPart_eq_W`, `Wform_sym12` for the first two slots of W), and
  Proposition A5.1(2) (`curvature_identity`).
* `IsWOTClosed`, `isWOTClosed_ZSet`, `isWOTClosed_isotropySet`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 2048

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace InnerProduct

universe u

section OscRenorm

/-- Wrapper type carrying the Hilbert inner product induced by a coercive symmetric bilinear
form `B`. -/
structure OscRenorm (E : Type u) where
  val : E

namespace OscRenorm

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

instance : Zero (OscRenorm E) := ⟨⟨0⟩⟩
instance : Add (OscRenorm E) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (OscRenorm E) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (OscRenorm E) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℝ (OscRenorm E) := ⟨fun r x => ⟨r • x.val⟩⟩

omit [AddCommGroup E] [Module ℝ E] in
@[ext]
theorem ext {x y : OscRenorm E} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup (OscRenorm E) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.val)
  add_comm a b := ext (add_comm a.val b.val)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)

instance : Module ℝ (OscRenorm E) where
  one_smul a := ext (one_smul ℝ a.val)
  mul_smul r s a := ext (mul_smul r s a.val)
  smul_zero r := ext (smul_zero r)
  smul_add r a b := ext (smul_add r a.val b.val)
  add_smul r s a := ext (add_smul r s a.val)
  zero_smul a := ext (zero_smul ℝ a.val)

end OscRenorm

/-- Given a complete real Banach space `E` and a symmetric continuous bilinear form `B` with
`m ‖a‖² ≤ B a a ≤ M ‖a‖²` (`m > 0`), there is a complete real Hilbert space `H` in the same
universe and `e : E ≃L[ℝ] H` with `⟪e a, e b⟫_ℝ = B a b` for all `a, b`. -/
theorem exists_hilbert_equiv_with_inner {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {B : E →L[ℝ] E →L[ℝ] ℝ} (hsymm : ∀ a b, B a b = B b a)
    {m M : ℝ} (hm : 0 < m) (hB : ∀ a, m * ‖a‖ ^ 2 ≤ B a a ∧ B a a ≤ M * ‖a‖ ^ 2) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (e : E ≃L[ℝ] H), ∀ a b : E, ⟪e a, e b⟫_ℝ = B a b := by
  let cd : InnerProductSpace.Core ℝ (OscRenorm E) :=
    { inner := fun x y => B x.val y.val
      conj_inner_symm := fun x y => by simpa using hsymm y.val x.val
      re_inner_nonneg := fun x => by
        change 0 ≤ B x.val x.val
        linarith [(hB x.val).1, mul_nonneg hm.le (sq_nonneg ‖x.val‖)]
      add_left := fun x y z => by
        change B (x.val + y.val) z.val = B x.val z.val + B y.val z.val; simp
      smul_left := fun x y r => by
        change B (r • x.val) y.val = r * B x.val y.val; simp
      definite := fun x hx => by
        change B x.val x.val = 0 at hx
        have h1 : m * ‖x.val‖ ^ 2 ≤ 0 := by linarith [(hB x.val).1]
        have h2 : ‖x.val‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hm
        have h3 : ‖x.val‖ = 0 := by nlinarith [sq_nonneg ‖x.val‖, norm_nonneg x.val]
        exact OscRenorm.ext (norm_eq_zero.1 h3) }
  let : NormedAddCommGroup (OscRenorm E) := cd.toNormedAddCommGroup
  let : NormedSpace ℝ (OscRenorm E) :=
    { norm_smul_le := fun r x => by
        change Real.sqrt (B (r • x.val) (r • x.val)) ≤ ‖r‖ * Real.sqrt (B x.val x.val)
        have hBsmul : B (r • x.val) (r • x.val) = r ^ 2 * B x.val x.val := by
          rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; ring
        rw [hBsmul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs] }
  let : InnerProductSpace ℝ (OscRenorm E) :=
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
  let eLin : E ≃ₗ[ℝ] OscRenorm E :=
    { toFun := OscRenorm.mk, invFun := OscRenorm.val, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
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
  let eCL : E ≃L[ℝ] OscRenorm E :=
    { eLin with continuous_toFun := hcont_to, continuous_invFun := hcont_inv }
  let instC : CompleteSpace (OscRenorm E) :=
    UniformSpace.complete_of_cauchySeq_tendsto fun u hu => by
      have hv : CauchySeq (fun n => eCL.symm (u n)) :=
        eCL.symm.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
      obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hv
      refine ⟨eCL x, ?_⟩
      simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
        (eCL.continuous.tendsto x).comp hx
  exact ⟨OscRenorm E, inferInstance, inferInstance, instC, eCL, fun _ _ => rfl⟩

/-- `D²F(x₀)` is equivalent to the square of the norm on any complete uniformly convex `Λ`-LT
real Banach space (`Λ ≥ 1`). -/
theorem d2F_coercive_bounds {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [UniformConvexSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {x₀ : E} (hx₀ : ‖x₀‖ = 1) :
    ∃ m > (0 : ℝ), ∃ M : ℝ, ∀ a : E,
      m * ‖a‖ ^ 2 ≤ d2F E x₀ a a ∧ d2F E x₀ a a ≤ M * ‖a‖ ^ 2 := by
  classical
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  obtain ⟨J, hJ, -⟩ := lt_exists_J hLT
  have hG : ∀ z : E, HasFDerivAt (fun w : E => ‖w‖ ^ 2 / 2)
      (if z = 0 then 0 else ‖z‖ • J (‖z‖⁻¹ • z)) z := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp only [↓reduceIte]
      refine hasFDerivAt_of_quad_bound (r := 1) (K := 1 / 2) one_pos (by norm_num) fun k _ => ?_
      simp [div_eq_inv_mul]
    · simp only [hz, ↓reduceIte]
      have h := hasFDerivAt_half_norm_sq_of_lt hLT hJ z
      exact h
  have hG_eq : (fun w : E => if w = 0 then 0 else ‖w‖ • J (‖w‖⁻¹ • w)) =ᶠ[𝓝 x₀] d1F E := by
    filter_upwards [isOpen_ne.mem_nhds hx₀0] with z hz
    simp only [hz, ↓reduceIte]
    exact (d1F_eq_norm_smul_J hLT hJ hz).symm
  have hH : HasFDerivAt (fun w : E => if w = 0 then 0 else ‖w‖ • J (‖w‖⁻¹ • w)) (d2F E x₀) x₀ :=
    (hasFDerivAt_d1F hF hx₀0).congr_of_eventuallyEq hG_eq
  obtain ⟨δ, hδm, hδpos, hδ⟩ := exists_modulus_at_scale (E := E) (ε₀ := 1 / (4 * Λ)) (by positivity)
  set f := d1F E x₀
  have hfx₀ : f x₀ = 1 := by
    rw [show f = ‖x₀‖ • J (‖x₀‖⁻¹ • x₀) from d1F_eq_norm_smul_J hLT hJ hx₀0,
      hx₀, inv_one, one_smul, one_smul]
    exact (hJ x₀ hx₀).2
  have hH_eq_B : ∀ a b : E,
      d2F E x₀ a b = f a * f b + d2F E x₀ (a - f a • x₀) (b - f b • x₀) := by
    intro a b
    have h1 : ∀ u : E, d2F E x₀ x₀ u = f u := d2F_self_left hF hx₀0
    have h2 : ∀ u : E, d2F E x₀ u x₀ = f u := fun u => by
      rw [d2F_symm hF hx₀0]; exact h1 u
    have hpa : f (a - f a • x₀) = 0 := by simp [map_sub, map_smul, hfx₀]
    have hpb : f (b - f b • x₀) = 0 := by simp [map_sub, map_smul, hfx₀]
    have ha : a = f a • x₀ + (a - f a • x₀) := by abel
    have hb : b = f b • x₀ + (b - f b • x₀) := by abel
    conv_lhs => rw [ha, hb]
    simp only [map_add, map_smul, add_apply, smul_apply,
      h1, h2, hfx₀, hpa, hpb, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    ring
  have hpsd : ∀ a : E, 0 ≤ d2F E x₀ a a := hess_nonneg hG hH
  have hcoerc : ∀ v : E, f v = 0 → δ (1 / (4 * Λ)) * ‖v‖ ≤ ‖d2F E x₀ v‖ := by
    intro v hv
    have hGv : (if x₀ = 0 then (0 : StrongDual ℝ E) else ‖x₀‖ • J (‖x₀‖⁻¹ • x₀)) v = 0 := by
      simp only [hx₀0, ↓reduceIte]
      rw [← d1F_eq_norm_smul_J hLT hJ hx₀0]; exact hv
    exact hess_coercive hG hH hLT hδm hδ hδpos.le hx₀ hGv
  have hH_norm_pos : 0 < ‖d2F E x₀‖ := by
    have h1 : (1 : ℝ) ≤ ‖d2F E x₀‖ := by
      calc (1 : ℝ) = f x₀ := hfx₀.symm
        _ = d2F E x₀ x₀ x₀ := (d2F_self_left hF hx₀0 x₀).symm
        _ ≤ ‖d2F E x₀ x₀ x₀‖ := le_abs_self _
        _ ≤ ‖d2F E x₀ x₀‖ * ‖x₀‖ := (d2F E x₀ x₀).le_opNorm x₀
        _ ≤ ‖d2F E x₀‖ * ‖x₀‖ * ‖x₀‖ :=
            mul_le_mul_of_nonneg_right ((d2F E x₀).le_opNorm x₀) (norm_nonneg _)
        _ = ‖d2F E x₀‖ := by rw [hx₀]; ring
    linarith
  have hf_norm : ‖f‖ ≤ 1 := by
    rw [show f = ‖x₀‖ • J (‖x₀‖⁻¹ • x₀) from d1F_eq_norm_smul_J hLT hJ hx₀0,
      hx₀, inv_one, one_smul, one_smul]
    exact (hJ x₀ hx₀).1
  set c := δ (1 / (4 * Λ))
  set k := c ^ 2 / ‖d2F E x₀‖
  have hk : 0 < k := by positivity
  refine ⟨min (1 / 2) (k / 2), lt_min (by norm_num) (half_pos hk), ‖d2F E x₀‖, fun a => ?_⟩
  constructor
  · set v := a - f a • x₀
    have hfv : f v = 0 := by simp [v, map_sub, map_smul, hfx₀]
    have hna : ‖a‖ ≤ |f a| + ‖v‖ := by
      have ha : a = f a • x₀ + v := by simp [v]
      calc ‖a‖ = ‖f a • x₀ + v‖ := by rw [← ha]
        _ ≤ ‖f a • x₀‖ + ‖v‖ := norm_add_le _ _
        _ = |f a| + ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, hx₀, mul_one]
    have hna_sq : ‖a‖ ^ 2 ≤ 2 * (f a ^ 2 + ‖v‖ ^ 2) := by
      have h1 : ‖a‖ ^ 2 ≤ (|f a| + ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hna 2
      have h2 : (|f a| + ‖v‖) ^ 2 ≤ 2 * (|f a| ^ 2 + ‖v‖ ^ 2) := by
        nlinarith [sq_nonneg (|f a| - ‖v‖)]
      rw [sq_abs] at h2
      linarith
    have hkv : k * ‖v‖ ^ 2 ≤ d2F E x₀ v v := by
      have h1 := hcoerc v hfv
      have h2 : c ^ 2 * ‖v‖ ^ 2 ≤ ‖d2F E x₀ v‖ ^ 2 := by
        have := pow_le_pow_left₀ (mul_nonneg hδpos.le (norm_nonneg v)) h1 2
        simpa [mul_pow] using this
      have h3 : ‖d2F E x₀ v‖ ^ 2 ≤ ‖d2F E x₀‖ * d2F E x₀ v v :=
        norm_apply_sq_le (d2F_symm hF hx₀0) hpsd v
      have h4 : c ^ 2 * ‖v‖ ^ 2 ≤ ‖d2F E x₀‖ * d2F E x₀ v v := h2.trans h3
      rw [show k * ‖v‖ ^ 2 = (c ^ 2 * ‖v‖ ^ 2) / ‖d2F E x₀‖ by simp only [k]; ring]
      exact (div_le_iff₀ hH_norm_pos).2 (by linarith)
    have hmin1 : min (1 / 2) (k / 2) * (2 * f a ^ 2) ≤ f a ^ 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_left (1 / 2) (k / 2)) (by positivity : 0 ≤ 2 * f a ^ 2)
      linarith
    have hmin2 : min (1 / 2) (k / 2) * (2 * ‖v‖ ^ 2) ≤ k * ‖v‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (k / 2)) (by positivity : 0 ≤ 2 * ‖v‖ ^ 2)
      linarith
    have hmin_pos : 0 ≤ min (1 / 2) (k / 2) := (lt_min (by norm_num) (half_pos hk)).le
    have hmul := mul_le_mul_of_nonneg_left hna_sq hmin_pos
    rw [hH_eq_B a a]
    linarith
  · calc d2F E x₀ a a ≤ ‖d2F E x₀ a a‖ := le_abs_self _
      _ ≤ ‖d2F E x₀ a‖ * ‖a‖ := (d2F E x₀ a).le_opNorm a
      _ ≤ (‖d2F E x₀‖ * ‖a‖) * ‖a‖ :=
          mul_le_mul_of_nonneg_right ((d2F E x₀).le_opNorm a) (norm_nonneg a)
      _ = ‖d2F E x₀‖ * ‖a‖ ^ 2 := by ring

end OscRenorm

section OsculatingData

/-- Bundled osculating Hilbert structure `(HE, eX)` on `E` and `(HV, eV)` on `V_{x₀} = ker DF(x₀)`
at `x₀`, together with the symmetric cubic family `C`. The form `Wform` and the tangent
projection `projV` (given `DF(x₀)[x₀] = 1`) are defined separately. -/
structure OscData {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : E) where
  HE : Type u
  [instNE : NormedAddCommGroup HE]
  [instIPE : InnerProductSpace ℝ HE]
  [instCE : CompleteSpace HE]
  eX : E ≃L[ℝ] HE
  inner_eX : ∀ a b : E, ⟪eX a, eX b⟫_ℝ = d2F E x₀ a b
  HV : Type u
  [instNV : NormedAddCommGroup HV]
  [instIPV : InnerProductSpace ℝ HV]
  [instCV : CompleteSpace HV]
  eV : LinearMap.ker (d1F E x₀ : E →ₗ[ℝ] ℝ) ≃L[ℝ] HV
  inner_eV : ∀ a b : LinearMap.ker (d1F E x₀ : E →ₗ[ℝ] ℝ), ⟪eV a, eV b⟫_ℝ = d2F E x₀ a.1 b.1
  C : HV → HV →L[ℝ] HV
  hC : IsSymmetricCubicFamily C
  inner_C : ∀ a b c : HV, ⟪C a b, c⟫_ℝ = d3F E x₀ (eV.symm a).1 (eV.symm b).1 (eV.symm c).1

attribute [instance] OscData.instNE OscData.instIPE OscData.instCE
  OscData.instNV OscData.instIPV OscData.instCV

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Existence of `OscData x₀` at any unit vector `x₀` of a complete uniformly convex `Λ`-LT
real Banach space (`Λ ≥ 1`) with smooth `halfSq E`. -/
theorem exists_oscData [CompleteSpace E] [UniformConvexSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {x₀ : E} (hx₀ : ‖x₀‖ = 1) : Nonempty (OscData x₀) := by
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  obtain ⟨m, hm, M, hB⟩ := d2F_coercive_bounds hΛ hLT hF hx₀
  obtain ⟨HE, _, _, _, eX, hinnerX⟩ :=
    exists_hilbert_equiv_with_inner (d2F_symm hF hx₀0) hm hB
  let V := LinearMap.ker (d1F E x₀ : E →ₗ[ℝ] ℝ)
  have hV_closed : IsClosed (V : Set E) := by
    change IsClosed ((d1F E x₀) ⁻¹' {0})
    exact isClosed_singleton.preimage (d1F E x₀).continuous
  have : CompleteSpace V := hV_closed.completeSpace_coe
  let BV : V →L[ℝ] V →L[ℝ] ℝ := (d2F E x₀).bilinearComp V.subtypeL V.subtypeL
  have hBV_symm : ∀ a b : V, BV a b = BV b a := fun a b => d2F_symm hF hx₀0 a.1 b.1
  have hBV_bounds : ∀ a : V, m * ‖a‖ ^ 2 ≤ BV a a ∧ BV a a ≤ M * ‖a‖ ^ 2 := fun a => hB a.1
  obtain ⟨HV, _, _, _, eV, hinnerV⟩ :=
    exists_hilbert_equiv_with_inner hBV_symm hm hBV_bounds
  -- Build the symmetric cubic family `C : HV → HV →L[ℝ] HV` via Riesz representation.
  let φ : HV → HV → HV →L[ℝ] ℝ := fun a b =>
    (d3F E x₀ (eV.symm a).1 (eV.symm b).1).comp (V.subtypeL.comp eV.symm.toContinuousLinearMap)
  have hφ_norm : ∀ a b : HV, ‖φ a b‖ ≤
      ‖d3F E x₀‖ * ‖eV.symm.toContinuousLinearMap‖ ^ 3 * ‖a‖ * ‖b‖ := by
    intro a b
    have hsub : ‖V.subtypeL‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp
    set K := ‖eV.symm.toContinuousLinearMap‖
    have hK0 : 0 ≤ K := norm_nonneg _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c => ?_
    change ‖d3F E x₀ (eV.symm a).1 (eV.symm b).1 (eV.symm c).1‖ ≤ _
    have ha : ‖(eV.symm a).1‖ ≤ K * ‖a‖ := eV.symm.toContinuousLinearMap.le_opNorm a
    have hb : ‖(eV.symm b).1‖ ≤ K * ‖b‖ := eV.symm.toContinuousLinearMap.le_opNorm b
    have hc : ‖(eV.symm c).1‖ ≤ K * ‖c‖ := eV.symm.toContinuousLinearMap.le_opNorm c
    calc ‖d3F E x₀ (eV.symm a).1 (eV.symm b).1 (eV.symm c).1‖
        ≤ ‖d3F E x₀ (eV.symm a).1 (eV.symm b).1‖ * ‖(eV.symm c).1‖ :=
          (d3F E x₀ (eV.symm a).1 (eV.symm b).1).le_opNorm _
      _ ≤ ‖d3F E x₀ (eV.symm a).1‖ * ‖(eV.symm b).1‖ * ‖(eV.symm c).1‖ :=
          mul_le_mul_of_nonneg_right ((d3F E x₀ (eV.symm a).1).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖d3F E x₀‖ * ‖(eV.symm a).1‖ * ‖(eV.symm b).1‖ * ‖(eV.symm c).1‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((d3F E x₀).le_opNorm _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ‖d3F E x₀‖ * (K * ‖a‖) * (K * ‖b‖) * (K * ‖c‖) := by gcongr
      _ = ‖d3F E x₀‖ * K ^ 3 * ‖a‖ * ‖b‖ * ‖c‖ := by ring
  let C : HV → HV →L[ℝ] HV := fun a =>
    LinearMap.mkContinuous
      { toFun := fun b => (InnerProductSpace.toDual ℝ HV).symm (φ a b)
        map_add' := fun b₁ b₂ => by
          apply (InnerProductSpace.toDual ℝ HV).injective
          rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
            LinearIsometryEquiv.apply_symm_apply]
          ext c; simp [φ, map_add]
        map_smul' := fun r b => by
          apply (InnerProductSpace.toDual ℝ HV).injective
          rw [map_smul, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
          ext c; simp [φ, map_smul] }
      (‖d3F E x₀‖ * ‖eV.symm.toContinuousLinearMap‖ ^ 3 * ‖a‖) fun b => by
        change ‖(InnerProductSpace.toDual ℝ HV).symm (φ a b)‖ ≤ _
        rw [(InnerProductSpace.toDual ℝ HV).symm.norm_map]
        exact hφ_norm a b
  have hinnerC : ∀ a b c : HV,
      ⟪C a b, c⟫_ℝ = d3F E x₀ (eV.symm a).1 (eV.symm b).1 (eV.symm c).1 := fun a b c => by
    change (InnerProductSpace.toDual ℝ HV) ((InnerProductSpace.toDual ℝ HV).symm (φ a b)) c = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hC : IsSymmetricCubicFamily C := by
    refine ⟨fun u v => ?_, fun r v => ?_, fun u v w => ?_, fun u v w => ?_⟩
    · ext b
      apply ext_inner_right ℝ
      intro c
      rw [add_apply, inner_add_left, hinnerC, hinnerC, hinnerC]
      simp [map_add]
    · ext b
      apply ext_inner_right ℝ
      intro c
      rw [smul_apply, inner_smul_left, hinnerC, hinnerC]
      simp [map_smul]
    · rw [hinnerC, hinnerC]; exact d3F_symm12 hF hx₀0 _ _ _
    · rw [hinnerC, real_inner_comm, hinnerC]; exact d3F_symm23 hF hx₀0 _ _ _
  exact ⟨⟨HE, eX, hinnerX, HV, eV, hinnerV, C, hC, hinnerC⟩⟩

namespace OscData

variable {x₀ : E} (O : OscData x₀)

/-- Tangent projection `E →L[ℝ] HV` sending `w ↦ eV (w - DF(x₀)[w] • x₀)` (valid when
`DF(x₀)[x₀] = 1`). -/
noncomputable def projV (hd1 : d1F E x₀ x₀ = 1) : E →L[ℝ] O.HV :=
  O.eV.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ E - (d1F E x₀).smulRight x₀).codRestrict
      (LinearMap.ker (d1F E x₀ : E →ₗ[ℝ] ℝ)) fun w => by
        change d1F E x₀ (w - d1F E x₀ w • x₀) = 0
        simp [map_sub, map_smul, hd1])

theorem coe_symm_projV (hd1 : d1F E x₀ x₀ = 1) (w : E) :
    (O.eV.symm (O.projV hd1 w)).1 = w - d1F E x₀ w • x₀ := by
  change (O.eV.symm (O.eV ⟨w - d1F E x₀ w • x₀, _⟩)).1 = _
  rw [O.eV.symm_apply_apply]

theorem projV_symm (hd1 : d1F E x₀ x₀ = 1) (a : O.HV) :
    O.projV hd1 (O.eV.symm a).1 = a := by
  apply O.eV.symm.injective
  ext
  rw [O.coe_symm_projV hd1]
  have h0 : d1F E x₀ (O.eV.symm a).1 = 0 := (O.eV.symm a).2
  simp [h0]

/-- The `(V, V)`-block `A_S = projV ∘ S ∘ eV⁻¹` of an operator `S : E →L[ℝ] E`. -/
noncomputable def blockA (hd1 : d1F E x₀ x₀ = 1) (S : E →L[ℝ] E) : O.HV →L[ℝ] O.HV :=
  (O.projV hd1).comp (S.comp ((LinearMap.ker (d1F E x₀ : E →ₗ[ℝ] ℝ)).subtypeL.comp
    O.eV.symm.toContinuousLinearMap))

theorem blockA_apply (hd1 : d1F E x₀ x₀ = 1) (S : E →L[ℝ] E) (a : O.HV) :
    O.blockA hd1 S a = O.projV hd1 (S (O.eV.symm a).1) := rfl

/-- The skew-adjoint part `B_S = A_S + (1/2) C_{projV (S x₀)}` of `S ∈ Z(E)` (Prop A1.1(3)). -/
noncomputable def skewPart (hd1 : d1F E x₀ x₀ = 1) (S : E →L[ℝ] E) : O.HV →L[ℝ] O.HV :=
  O.blockA hd1 S + (1 / 2 : ℝ) • O.C (O.projV hd1 (S x₀))

theorem blockA_eq_skewPart_sub (hd1 : d1F E x₀ x₀ = 1) (S : E →L[ℝ] E) :
    O.blockA hd1 S = O.skewPart hd1 S - (1 / 2 : ℝ) • O.C (O.projV hd1 (S x₀)) := by
  simp [skewPart]

/-- Action of `S ∈ Z(E)` on `a ∈ V_{x₀}` decomposes as
`S a = -⟪v, a⟫ x₀ + (B_S - (1/2) C_v) a`. -/
theorem apply_skew_decomp [CompleteSpace E] {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0}) (hx₀ : x₀ ≠ 0) (hd1 : d1F E x₀ x₀ = 1)
    {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) (a : O.HV) :
    S (O.eV.symm a).1 =
      (-⟪O.projV hd1 (S x₀), a⟫_ℝ) • x₀ + (O.eV.symm (O.blockA hd1 S a)).1 := by
  have hSxV : d1F E x₀ (S x₀) = 0 := d1F_skew hLT hS hx₀
  have hSv : (O.eV.symm (O.projV hd1 (S x₀))).1 = S x₀ := by
    rw [O.coe_symm_projV hd1, hSxV, zero_smul, sub_zero]
  have hd1Sa : d1F E x₀ (S (O.eV.symm a).1) = -⟪O.projV hd1 (S x₀), a⟫_ℝ := by
    have h2 := d2F_skew hLT hF hS hx₀ (O.eV.symm a).1
    have hinner : ⟪O.projV hd1 (S x₀), a⟫_ℝ = d2F E x₀ (O.eV.symm a).1 (S x₀) := by
      have := O.inner_eV (O.eV.symm (O.projV hd1 (S x₀))) (O.eV.symm a)
      rw [O.eV.apply_symm_apply, O.eV.apply_symm_apply, hSv] at this
      rw [this, d2F_symm hF hx₀]
    linarith
  have hba : (O.eV.symm (O.blockA hd1 S a)).1 =
      S (O.eV.symm a).1 - d1F E x₀ (S (O.eV.symm a).1) • x₀ :=
    O.coe_symm_projV hd1 (S (O.eV.symm a).1)
  rw [hba, hd1Sa]
  abel

/-- **Proposition A1.1(3) (skew-adjointness of `B_S`).** For every `S ∈ Z(E)`,
`B_S = A_S + (1/2) C_{S x₀}` is skew-adjoint on `(HV, β_{x₀})`. -/
theorem skewPart_isSkewAdjoint [CompleteSpace E] {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0}) (hx₀ : x₀ ≠ 0) (hd1 : d1F E x₀ x₀ = 1)
    {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) :
    (O.skewPart hd1 S)† = -O.skewPart hd1 S := by
  have hSxV : d1F E x₀ (S x₀) = 0 := d1F_skew hLT hS hx₀
  have hSv : (O.eV.symm (O.projV hd1 (S x₀))).1 = S x₀ := by
    rw [O.coe_symm_projV hd1, hSxV, zero_smul, sub_zero]
  apply ContinuousLinearMap.ext
  intro a
  apply ext_inner_right ℝ
  intro b
  rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
  -- Goal: `⟪a, B_S b⟫ = -⟪B_S a, b⟫`, i.e. `⟪B_S a, b⟫ + ⟪a, B_S b⟫ = 0`.
  suffices hsum : ⟪O.skewPart hd1 S a, b⟫_ℝ + ⟪a, O.skewPart hd1 S b⟫_ℝ = 0 by linarith
  have hBa : ⟪O.blockA hd1 S a, b⟫_ℝ = d2F E x₀ (S (O.eV.symm a).1) (O.eV.symm b).1 := by
    have h1 := O.inner_eV (O.eV.symm (O.blockA hd1 S a)) (O.eV.symm b)
    rw [O.eV.apply_symm_apply, O.eV.apply_symm_apply, O.blockA_apply, O.coe_symm_projV hd1] at h1
    have hb0 : d1F E x₀ (O.eV.symm b).1 = 0 := (O.eV.symm b).2
    rw [O.blockA_apply, h1, map_sub, map_smul, sub_apply,
      smul_apply, d2F_self_left hF hx₀, hb0, smul_zero, sub_zero]
  have hBb : ⟪a, O.blockA hd1 S b⟫_ℝ = d2F E x₀ (O.eV.symm a).1 (S (O.eV.symm b).1) := by
    have h1 := O.inner_eV (O.eV.symm a) (O.eV.symm (O.blockA hd1 S b))
    rw [O.eV.apply_symm_apply, O.eV.apply_symm_apply, O.blockA_apply, O.coe_symm_projV hd1] at h1
    have ha0 : d1F E x₀ (O.eV.symm a).1 = 0 := (O.eV.symm a).2
    rw [O.blockA_apply, h1, map_sub, map_smul, d2F_symm hF hx₀ _ x₀, d2F_self_left hF hx₀,
      ha0, smul_zero, sub_zero]
  have h3 := d3F_skew hLT hF hS hx₀ (O.eV.symm a).1 (O.eV.symm b).1
  have hCab : ⟪O.C (O.projV hd1 (S x₀)) a, b⟫_ℝ =
      d3F E x₀ (O.eV.symm b).1 (O.eV.symm a).1 (S x₀) := by
    rw [O.inner_C, hSv, d3F_symm12 hF hx₀, d3F_symm23 hF hx₀, d3F_symm12 hF hx₀]
  have hCba : ⟪a, O.C (O.projV hd1 (S x₀)) b⟫_ℝ =
      d3F E x₀ (O.eV.symm b).1 (O.eV.symm a).1 (S x₀) := by
    rw [real_inner_comm, O.inner_C, hSv, d3F_symm12 hF hx₀, d3F_symm23 hF hx₀]
  simp only [skewPart, add_apply, smul_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [hBa, hBb, hCab, hCba, d2F_symm hF hx₀ (S (O.eV.symm a).1)]
  linarith

/-- Isotropy operators `K ∈ Z(E)` with `K x₀ = 0` act as skew-adjoint operators `blockA K`
on `(HV, β_{x₀})`. -/
theorem isotropy_skewAdjoint [CompleteSpace E] {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0}) (hx₀ : x₀ ≠ 0) (hd1 : d1F E x₀ x₀ = 1)
    {K : E →L[ℝ] E} (hK : IsExpSkewHermitian K) (hKx₀ : K x₀ = 0) :
    (O.blockA hd1 K)† = -O.blockA hd1 K := by
  have h := O.skewPart_isSkewAdjoint hLT hF hx₀ hd1 hK
  have hv0 : O.projV hd1 (K x₀) = 0 := by rw [hKx₀, map_zero]
  have hC0 : O.C 0 = 0 := by
    have := O.hC.2.1 0 0; simpa using this
  simpa [skewPart, hv0, hC0] using h

/-- Fourth-order symmetric tensor `W(v, a, b, c)` of Proposition A5.1(1). -/
noncomputable def Wform (v a b c : O.HV) : ℝ :=
  -d4F E x₀ (O.eV.symm v).1 (O.eV.symm a).1 (O.eV.symm b).1 (O.eV.symm c).1 +
    (1 / 2 : ℝ) * (⟪O.C v a, O.C b c⟫_ℝ + ⟪O.C v b, O.C a c⟫_ℝ + ⟪O.C v c, O.C a b⟫_ℝ)

/-- **Proposition A5.1(1) (derivation formula for `W`).** For any `S ∈ Z(E)` with
`v = projV (S x₀)` and `B = skewPart S`, `(B · C)(a, b, c) = W(v, a, b, c)`. -/
theorem derivAction3_skewPart_eq_W [CompleteSpace E] {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0}) (hx₀ : x₀ ≠ 0) (hd1 : d1F E x₀ x₀ = 1)
    {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) (a b c : O.HV) :
    derivAction3 (O.skewPart hd1 S) (fun u w z => ⟪O.C u w, z⟫_ℝ) a b c =
      O.Wform (O.projV hd1 (S x₀)) a b c := by
  set v := O.projV hd1 (S x₀)
  have hSxV : d1F E x₀ (S x₀) = 0 := d1F_skew hLT hS hx₀
  have hSv : (O.eV.symm v).1 = S x₀ := by
    rw [O.coe_symm_projV hd1, hSxV, zero_smul, sub_zero]
  have h3x₀ : ∀ u w : E, d3F E x₀ x₀ u w = 0 := d3F_self_left hF hx₀
  have hS3 : ∀ p q r : O.HV,
      d3F E x₀ (O.eV.symm p).1 (O.eV.symm q).1 (S (O.eV.symm r).1) =
        ⟪O.C (O.blockA hd1 S r) p, q⟫_ℝ := by
    intro p q r
    rw [O.apply_skew_decomp hLT hF hx₀ hd1 hS r, map_add, map_smul]
    have hx3 : d3F E x₀ (O.eV.symm p).1 (O.eV.symm q).1 x₀ = 0 := by
      rw [d3F_symm23 hF hx₀, d3F_symm12 hF hx₀]; exact h3x₀ _ _
    rw [hx3, smul_zero, zero_add, O.inner_C, d3F_symm23 hF hx₀, d3F_symm12 hF hx₀]
  have h4 := d4F_skew hLT hF hS hx₀ (O.eV.symm a).1 (O.eV.symm b).1 (O.eV.symm c).1
  rw [hS3 b a c, hS3 c a b, hS3 c b a] at h4
  have h4sym : d4F E x₀ (O.eV.symm c).1 (O.eV.symm b).1 (O.eV.symm a).1 (S x₀) =
      d4F E x₀ (O.eV.symm v).1 (O.eV.symm a).1 (O.eV.symm b).1 (O.eV.symm c).1 := by
    rw [← hSv]
    calc d4F E x₀ (O.eV.symm c).1 (O.eV.symm b).1 (O.eV.symm a).1 (O.eV.symm v).1
        = d4F E x₀ (O.eV.symm c).1 (O.eV.symm b).1 (O.eV.symm v).1 (O.eV.symm a).1 :=
          d4F_symm34 hF hx₀ _ _ _ _
      _ = d4F E x₀ (O.eV.symm c).1 (O.eV.symm v).1 (O.eV.symm b).1 (O.eV.symm a).1 :=
          d4F_symm23 hF hx₀ _ _ _ _
      _ = d4F E x₀ (O.eV.symm v).1 (O.eV.symm c).1 (O.eV.symm b).1 (O.eV.symm a).1 :=
          d4F_symm12 hF hx₀ _ _ _ _
      _ = d4F E x₀ (O.eV.symm v).1 (O.eV.symm c).1 (O.eV.symm a).1 (O.eV.symm b).1 :=
          d4F_symm34 hF hx₀ _ _ _ _
      _ = d4F E x₀ (O.eV.symm v).1 (O.eV.symm a).1 (O.eV.symm c).1 (O.eV.symm b).1 :=
          d4F_symm23 hF hx₀ _ _ _ _
      _ = d4F E x₀ (O.eV.symm v).1 (O.eV.symm a).1 (O.eV.symm b).1 (O.eV.symm c).1 :=
          d4F_symm34 hF hx₀ _ _ _ _
  rw [h4sym] at h4
  -- Rewrite `blockA = skewPart - (1/2) C v` in `h4` and use symmetry of `C`.
  have hCsym : ∀ x y z : O.HV, ⟪O.C x y, z⟫_ℝ = ⟪O.C y x, z⟫_ℝ := O.hC.2.2.1
  have hCsa : ∀ x y z : O.HV, ⟪O.C x y, z⟫_ℝ = ⟪y, O.C x z⟫_ℝ := O.hC.2.2.2
  have h1 : ⟪O.C (O.blockA hd1 S c) b, a⟫_ℝ =
      ⟪O.C a b, O.skewPart hd1 S c⟫_ℝ - (1 / 2 : ℝ) * ⟪O.C v c, O.C a b⟫_ℝ := by
    rw [O.blockA_eq_skewPart_sub hd1 S, sub_apply,
      smul_apply]
    have hadd := O.hC.1 (O.skewPart hd1 S c) (-((1 / 2 : ℝ) • O.C v c))
    have hneg : O.C (-((1 / 2 : ℝ) • O.C v c)) = -((1 / 2 : ℝ) • O.C (O.C v c)) := by
      have hsm := O.hC.2.1 (-(1 / 2 : ℝ)) (O.C v c)
      simpa [neg_smul] using hsm
    rw [sub_eq_add_neg, hadd, hneg, add_apply, neg_apply,
      smul_apply, inner_add_left, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real]
    have e1 : ⟪O.C (O.skewPart hd1 S c) b, a⟫_ℝ = ⟪O.C a b, O.skewPart hd1 S c⟫_ℝ := by
      rw [hCsym _ b, hCsa b _ a, real_inner_comm, hCsym b a]
    have e2 : ⟪O.C (O.C v c) b, a⟫_ℝ = ⟪O.C v c, O.C a b⟫_ℝ := by
      rw [hCsym _ b, hCsa b _ a, real_inner_comm, hCsym b a, real_inner_comm]
    rw [e1, e2]; ring
  have h2 : ⟪O.C (O.blockA hd1 S b) c, a⟫_ℝ =
      ⟪O.C a (O.skewPart hd1 S b), c⟫_ℝ - (1 / 2 : ℝ) * ⟪O.C v b, O.C a c⟫_ℝ := by
    rw [O.blockA_eq_skewPart_sub hd1 S, sub_apply,
      smul_apply]
    have hadd := O.hC.1 (O.skewPart hd1 S b) (-((1 / 2 : ℝ) • O.C v b))
    have hneg : O.C (-((1 / 2 : ℝ) • O.C v b)) = -((1 / 2 : ℝ) • O.C (O.C v b)) := by
      have hsm := O.hC.2.1 (-(1 / 2 : ℝ)) (O.C v b)
      simpa [neg_smul] using hsm
    rw [sub_eq_add_neg, hadd, hneg, add_apply, neg_apply,
      smul_apply, inner_add_left, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real]
    have e1 : ⟪O.C (O.skewPart hd1 S b) c, a⟫_ℝ = ⟪O.C a (O.skewPart hd1 S b), c⟫_ℝ := by
      rw [hCsa _ c a, real_inner_comm, hCsym _ a, hCsym a]
    have e2 : ⟪O.C (O.C v b) c, a⟫_ℝ = ⟪O.C v b, O.C a c⟫_ℝ := by
      rw [hCsym _ c, hCsa c _ a, real_inner_comm, hCsym c a, real_inner_comm]
    rw [e1, e2]; ring
  have h3 : ⟪O.C (O.blockA hd1 S a) c, b⟫_ℝ =
      ⟪O.C (O.skewPart hd1 S a) b, c⟫_ℝ - (1 / 2 : ℝ) * ⟪O.C v a, O.C b c⟫_ℝ := by
    rw [O.blockA_eq_skewPart_sub hd1 S, sub_apply,
      smul_apply]
    have hadd := O.hC.1 (O.skewPart hd1 S a) (-((1 / 2 : ℝ) • O.C v a))
    have hneg : O.C (-((1 / 2 : ℝ) • O.C v a)) = -((1 / 2 : ℝ) • O.C (O.C v a)) := by
      have hsm := O.hC.2.1 (-(1 / 2 : ℝ)) (O.C v a)
      simpa [neg_smul] using hsm
    rw [sub_eq_add_neg, hadd, hneg, add_apply, neg_apply,
      smul_apply, inner_add_left, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real]
    have e1 : ⟪O.C (O.skewPart hd1 S a) c, b⟫_ℝ = ⟪O.C (O.skewPart hd1 S a) b, c⟫_ℝ := by
      rw [hCsa _ c b, real_inner_comm]
    have e2 : ⟪O.C (O.C v a) c, b⟫_ℝ = ⟪O.C v a, O.C b c⟫_ℝ := by
      rw [hCsym _ c, hCsa c _ b, real_inner_comm, hCsym c b, real_inner_comm]
    rw [e1, e2]; ring
  rw [h1, h2, h3] at h4
  unfold derivAction3 Wform
  linarith

/-- Total symmetry of `Wform` in slots 1 and 2 (`W_sym12`). -/
theorem Wform_sym12 (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0}) (hx₀ : x₀ ≠ 0)
    (v a b c : O.HV) : O.Wform v a b c = O.Wform a v b c := by
  unfold Wform
  rw [d4F_symm12 hF hx₀]
  have h1 : ⟪O.C v a, O.C b c⟫_ℝ = ⟪O.C a v, O.C b c⟫_ℝ := O.hC.2.2.1 v a _
  have h2 : ⟪O.C v b, O.C a c⟫_ℝ = ⟪O.C a c, O.C v b⟫_ℝ := real_inner_comm _ _
  have h3 : ⟪O.C v c, O.C a b⟫_ℝ = ⟪O.C a b, O.C v c⟫_ℝ := real_inner_comm _ _
  rw [h1, h2, h3]
  ring

/-- Block commutator formula for `S₁, S₂ ∈ Z(E)`:
`projV ([S₁, S₂] x₀) = B₁ v₂ - B₂ v₁` and
`skewPart [S₁, S₂] = [B₁, B₂] + (1/4) [C_{v₁}, C_{v₂}] + R(v₁, v₂)`. -/
theorem commutator_block [CompleteSpace E] {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0}) (hx₀ : x₀ ≠ 0) (hd1 : d1F E x₀ x₀ = 1)
    (hLumer : LumerSkewHermitian.{u})
    {S₁ S₂ : E →L[ℝ] E} (hS₁ : IsExpSkewHermitian S₁) (hS₂ : IsExpSkewHermitian S₂) :
    let v₁ := O.projV hd1 (S₁ x₀)
    let v₂ := O.projV hd1 (S₂ x₀)
    let B₁ := O.skewPart hd1 S₁
    let B₂ := O.skewPart hd1 S₂
    O.projV hd1 (opBracket S₁ S₂ x₀) = B₁ v₂ - B₂ v₁ ∧
    O.skewPart hd1 (opBracket S₁ S₂) =
      opBracket B₁ B₂ + (1 / 4 : ℝ) • opBracket (O.C v₁) (O.C v₂) + curvatureR v₁ v₂ := by
  intro v₁ v₂ B₁ B₂
  have hS12 : IsExpSkewHermitian (opBracket S₁ S₂) :=
    hLumer E _ (isStateSkewHermitian_opBracket hS₁ hS₂)
  have hv₁_eq : (O.eV.symm v₁).1 = S₁ x₀ := by
    rw [O.coe_symm_projV hd1, d1F_skew hLT hS₁ hx₀, zero_smul, sub_zero]
  have hv₂_eq : (O.eV.symm v₂).1 = S₂ x₀ := by
    rw [O.coe_symm_projV hd1, d1F_skew hLT hS₂ hx₀, zero_smul, sub_zero]
  have hCv : O.C v₁ v₂ = O.C v₂ v₁ := by
    apply ext_inner_right ℝ; intro w; exact O.hC.2.2.1 v₁ v₂ w
  have hv12 : O.projV hd1 (opBracket S₁ S₂ x₀) = B₁ v₂ - B₂ v₁ := by
    have h1 : O.projV hd1 (S₁ (S₂ x₀)) = O.blockA hd1 S₁ v₂ := by
      change O.projV hd1 (S₁ (S₂ x₀)) = O.projV hd1 (S₁ (O.eV.symm v₂).1)
      rw [hv₂_eq]
    have h2 : O.projV hd1 (S₂ (S₁ x₀)) = O.blockA hd1 S₂ v₁ := by
      change O.projV hd1 (S₂ (S₁ x₀)) = O.projV hd1 (S₂ (O.eV.symm v₁).1)
      rw [hv₁_eq]
    change O.projV hd1 (S₁ (S₂ x₀) - S₂ (S₁ x₀)) = B₁ v₂ - B₂ v₁
    rw [map_sub, h1, h2, O.blockA_eq_skewPart_sub hd1 S₁, O.blockA_eq_skewPart_sub hd1 S₂]
    simp only [B₁, B₂, v₁, v₂, sub_apply, smul_apply]
    rw [hCv]; abel
  refine ⟨hv12, ?_⟩
  -- Compute `blockA [S₁, S₂]` on any `w : O.HV` and take its skew-adjoint part `(X - X†) / 2`.
  have hA12 : O.blockA hd1 (opBracket S₁ S₂) =
      opBracket (O.blockA hd1 S₁) (O.blockA hd1 S₂) + curvatureR v₁ v₂ := by
    ext w
    have hterm : ∀ {T₁ T₂ : E →L[ℝ] E} (_ : IsExpSkewHermitian T₁) (hT₂ : IsExpSkewHermitian T₂),
        O.projV hd1 (T₁ (T₂ (O.eV.symm w).1)) =
          (-⟪O.projV hd1 (T₂ x₀), w⟫_ℝ) • O.projV hd1 (T₁ x₀) +
            O.blockA hd1 T₁ (O.blockA hd1 T₂ w) := by
      intro T₁ T₂ _ hT₂
      rw [O.apply_skew_decomp hLT hF hx₀ hd1 hT₂ w, map_add, map_smul, map_add, map_smul]
      rfl
    change O.projV hd1 (S₁ (S₂ (O.eV.symm w).1) - S₂ (S₁ (O.eV.symm w).1)) = _
    rw [map_sub, hterm hS₁ hS₂, hterm hS₂ hS₁]
    simp only [opBracket, curvatureR, add_apply, sub_apply,
      mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      v₁, v₂, neg_smul]
    abel
  -- Take skew-adjoint parts: for any `X : HV →L[ℝ] HV`, `skewPart [S₁, S₂]` is skew-adjoint while
  -- `C_{v12}` is self-adjoint, so `skewPart [S₁, S₂] = (1/2) (blockA [S₁, S₂] - (blockA [S₁, S₂])†)`.
  have hB1_sk := O.skewPart_isSkewAdjoint hLT hF hx₀ hd1 hS₁
  have hB2_sk := O.skewPart_isSkewAdjoint hLT hF hx₀ hd1 hS₂
  have hB12_sk := O.skewPart_isSkewAdjoint hLT hF hx₀ hd1 hS12
  have hC_sa : ∀ u : O.HV, (O.C u)† = O.C u := fun u => by
    ext w; apply ext_inner_right ℝ; intro z
    rw [ContinuousLinearMap.adjoint_inner_left, O.hC.2.2.2]
  have hR_sk : (curvatureR v₁ v₂)† = -curvatureR v₁ v₂ := by
    ext w; apply ext_inner_right ℝ; intro z
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    simp only [curvatureR, sub_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [real_inner_comm w v₂, real_inner_comm w v₁]
    ring
  have hA12_adj : (O.blockA hd1 (opBracket S₁ S₂))† =
      -O.skewPart hd1 (opBracket S₁ S₂) - (1 / 2 : ℝ) • O.C (O.projV hd1 (opBracket S₁ S₂ x₀)) := by
    rw [O.blockA_eq_skewPart_sub hd1 (opBracket S₁ S₂), map_sub, map_smul, hB12_sk, hC_sa]
  have hB12_from_A : (2 : ℝ) • O.skewPart hd1 (opBracket S₁ S₂) =
      O.blockA hd1 (opBracket S₁ S₂) - (O.blockA hd1 (opBracket S₁ S₂))† := by
    rw [hA12_adj, O.blockA_eq_skewPart_sub hd1 (opBracket S₁ S₂)]
    ext w
    simp only [smul_apply, sub_apply,
      neg_apply]
    module
  have hA1_adj : (O.blockA hd1 S₁)† = -B₁ - (1 / 2 : ℝ) • O.C v₁ := by
    rw [O.blockA_eq_skewPart_sub hd1 S₁, map_sub, map_smul, hB1_sk, hC_sa]
  have hA2_adj : (O.blockA hd1 S₂)† = -B₂ - (1 / 2 : ℝ) • O.C v₂ := by
    rw [O.blockA_eq_skewPart_sub hd1 S₂, map_sub, map_smul, hB2_sk, hC_sa]
  have hbr_adj : ∀ X Y : O.HV →L[ℝ] O.HV, (opBracket X Y)† = -opBracket (X†) (Y†) := by
    intro X Y
    ext w
    apply ext_inner_right ℝ
    intro z
    simp only [opBracket, ContinuousLinearMap.adjoint_inner_left, neg_apply,
      sub_apply, mul_apply_eq_comp, inner_neg_left,
      inner_sub_left, inner_sub_right]
    ring
  have hRHS_eq : O.blockA hd1 (opBracket S₁ S₂) - (O.blockA hd1 (opBracket S₁ S₂))† =
      (2 : ℝ) • (opBracket B₁ B₂ + (1 / 4 : ℝ) • opBracket (O.C v₁) (O.C v₂) + curvatureR v₁ v₂) := by
    rw [hA12, map_add, hbr_adj, hR_sk, hA1_adj, hA2_adj,
      O.blockA_eq_skewPart_sub hd1 S₁, O.blockA_eq_skewPart_sub hd1 S₂]
    ext w
    simp only [opBracket, add_apply, sub_apply,
      neg_apply, smul_apply, mul_apply_eq_comp,
      map_sub, map_neg, map_smul, smul_add, smul_sub, smul_neg, smul_smul]
    module
  have h2eq : (2 : ℝ) • O.skewPart hd1 (opBracket S₁ S₂) =
      (2 : ℝ) • (opBracket B₁ B₂ + (1 / 4 : ℝ) • opBracket (O.C v₁) (O.C v₂) + curvatureR v₁ v₂) :=
    hB12_from_A.trans hRHS_eq
  exact smul_right_injective (O.HV →L[ℝ] O.HV) (by norm_num : (2 : ℝ) ≠ 0) h2eq

/-- **Proposition A5.1(2) (fourth-order curvature identity).** -/
theorem curvature_identity [CompleteSpace E] {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0}) (hx₀ : x₀ ≠ 0) (hd1 : d1F E x₀ x₀ = 1)
    (hLumer : LumerSkewHermitian.{u})
    {S₁ S₂ : E →L[ℝ] E} (hS₁ : IsExpSkewHermitian S₁) (hS₂ : IsExpSkewHermitian S₂)
    (v₃ a b : O.HV) :
    let v₁ := O.projV hd1 (S₁ x₀)
    let v₂ := O.projV hd1 (S₂ x₀)
    let B₁ := O.skewPart hd1 S₁
    let B₂ := O.skewPart hd1 S₂
    let T := fun u w z : O.HV => ⟪O.C u w, z⟫_ℝ
    derivAction4 B₁ O.Wform v₂ v₃ a b - derivAction4 B₂ O.Wform v₁ v₃ a b =
      (1 / 4 : ℝ) * derivAction3 (opBracket (O.C v₁) (O.C v₂)) T v₃ a b +
        derivAction3 (curvatureR v₁ v₂) T v₃ a b := by
  intro v₁ v₂ B₁ B₂ T
  have hS12 : IsExpSkewHermitian (opBracket S₁ S₂) :=
    hLumer E _ (isStateSkewHermitian_opBracket hS₁ hS₂)
  obtain ⟨hv12, hB12⟩ := O.commutator_block hLT hF hx₀ hd1 hLumer hS₁ hS₂
  have hW12 : derivAction3 (O.skewPart hd1 (opBracket S₁ S₂)) T v₃ a b =
      O.Wform (B₁ v₂ - B₂ v₁) v₃ a b := by
    rw [O.derivAction3_skewPart_eq_W hLT hF hx₀ hd1 hS12 v₃ a b, hv12]
  have hWlin : O.Wform (B₁ v₂ - B₂ v₁) v₃ a b =
      O.Wform (B₁ v₂) v₃ a b - O.Wform (B₂ v₁) v₃ a b := by
    unfold Wform
    have hsub : (O.eV.symm (B₁ v₂ - B₂ v₁)).1 = (O.eV.symm (B₁ v₂)).1 - (O.eV.symm (B₂ v₁)).1 := by
      simp [map_sub]
    have hCsub : O.C (B₁ v₂ - B₂ v₁) = O.C (B₁ v₂) - O.C (B₂ v₁) := by
      rw [sub_eq_add_neg, O.hC.1, show -B₂ v₁ = (-1 : ℝ) • B₂ v₁ by simp, O.hC.2.1]; ext; simp; abel
    rw [hsub, hCsub]
    simp only [map_sub, sub_apply, inner_sub_left]
    ring
  -- Expand `derivAction3 (opBracket B₁ B₂) T` directly against `derivAction4 B₁ W - derivAction4 B₂ W`.
  have hW1 : ∀ x y z : O.HV, O.Wform v₁ x y z = derivAction3 B₁ T x y z :=
    fun x y z => (O.derivAction3_skewPart_eq_W hLT hF hx₀ hd1 hS₁ x y z).symm
  have hW2 : ∀ x y z : O.HV, O.Wform v₂ x y z = derivAction3 B₂ T x y z :=
    fun x y z => (O.derivAction3_skewPart_eq_W hLT hF hx₀ hd1 hS₂ x y z).symm
  have hbr_lin : derivAction3 (O.skewPart hd1 (opBracket S₁ S₂)) T v₃ a b =
      derivAction3 (opBracket B₁ B₂) T v₃ a b +
      (1 / 4 : ℝ) * derivAction3 (opBracket (O.C v₁) (O.C v₂)) T v₃ a b +
      derivAction3 (curvatureR v₁ v₂) T v₃ a b := by
    rw [hB12]
    unfold derivAction3 T
    simp only [add_apply, smul_apply,
      O.hC.1, O.hC.2.1, map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hcomm_deriv :
      derivAction3 (opBracket B₁ B₂) T v₃ a b =
        (derivAction4 B₂ O.Wform v₁ v₃ a b - O.Wform (B₂ v₁) v₃ a b) -
        (derivAction4 B₁ O.Wform v₂ v₃ a b - O.Wform (B₁ v₂) v₃ a b) := by
    unfold derivAction4 derivAction3 opBracket
    rw [hW1 (B₂ v₃) a b, hW1 v₃ (B₂ a) b, hW1 v₃ a (B₂ b),
      hW2 (B₁ v₃) a b, hW2 v₃ (B₁ a) b, hW2 v₃ a (B₁ b)]
    unfold derivAction3 T
    simp only [sub_apply, mul_apply_eq_comp]
    have hTsub1 : ∀ p q r s : O.HV, ⟪O.C (p - q) r, s⟫_ℝ = ⟪O.C p r, s⟫_ℝ - ⟪O.C q r, s⟫_ℝ := by
      intro p q r s
      have hc : O.C (p - q) = O.C p - O.C q := by
        rw [sub_eq_add_neg, O.hC.1, show -q = (-1 : ℝ) • q by simp, O.hC.2.1]; ext; simp; abel
      rw [hc, sub_apply, inner_sub_left]
    rw [hTsub1, map_sub, inner_sub_left, inner_sub_right]
    ring
  linarith

end OscData

end OsculatingData

section WOTClosure

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set of bounded operators is WOT-closed if its image in `E →WOT[ℝ] E` is closed. -/
def IsWOTClosed (S : Set (E →L[ℝ] E)) : Prop :=
  IsClosed (ContinuousLinearMapWOT.ofCLM '' S : Set (E →WOT[ℝ] E))

/-- `Z(E)` is WOT-closed (Proposition A1.1(2), consuming `LumerSkewHermitian`). -/
theorem isWOTClosed_ZSet [CompleteSpace E] (hLumer : LumerSkewHermitian.{u}) :
    IsWOTClosed (ZSet E) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' ZSet E : Set (E →WOT[ℝ] E)) =
      ⋂ (x : E) (_ : ‖x‖ = 1) (f : StrongDual ℝ E) (_ : ‖f‖ ≤ 1) (_ : f x = 1),
        {T : E →WOT[ℝ] E | f (T.toCLM x) = 0} := by
    ext T
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_ofPred_eq, ZSet]
    constructor
    · rintro ⟨S, hS, rfl⟩ x hx f hf hfx
      exact exp_skew_state_zero hS hx hf hfx
    · intro h
      refine ⟨T.toCLM, hLumer E T.toCLM (fun x f hx hf hfx => h x hx f hf hfx), rfl⟩
  unfold IsWOTClosed
  rw [heq]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun f =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  exact ContinuousLinearMapWOT.continuous_dual_apply x f

/-- Isotropy subalgebra `isotropySet g x₀` is WOT-closed whenever `g` is WOT-closed. -/
theorem isWOTClosed_isotropySet {g : Set (E →L[ℝ] E)} (hg : IsWOTClosed g) (x₀ : E) :
    IsWOTClosed (isotropySet g x₀) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' isotropySet g x₀ : Set (E →WOT[ℝ] E)) =
      (ContinuousLinearMapWOT.ofCLM '' g) ∩
        ⋂ (f : StrongDual ℝ E), {T : E →WOT[ℝ] E | f (T.toCLM x₀) = 0} := by
    ext T
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, isotropySet]
    constructor
    · rintro ⟨S, ⟨hSg, hSx⟩, rfl⟩
      exact ⟨⟨S, hSg, rfl⟩, fun f => by simp [hSx]⟩
    · rintro ⟨⟨S, hSg, hST⟩, h0⟩
      refine ⟨S, ⟨hSg, ?_⟩, hST⟩
      apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
      intro f
      have hf := h0 f
      rw [← hST] at hf
      simpa using hf
  unfold IsWOTClosed
  rw [heq]
  exact hg.inter (isClosed_iInter fun f =>
    isClosed_eq (ContinuousLinearMapWOT.continuous_dual_apply x₀ f) continuous_const)

end WOTClosure

end MicrotransitiveBanachSpacesAreHilbert.Problem15

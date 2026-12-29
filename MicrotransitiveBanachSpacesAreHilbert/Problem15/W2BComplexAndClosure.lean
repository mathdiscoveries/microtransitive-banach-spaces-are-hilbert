/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.BandFilterAndUniversalSU2
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.NonHermitianLaw

/-!
# Sections B2, B4, and B5: Non-Hermitian Law, Hermitian-Projection Kill, Complex T1, and Dyadic Reduction

This module covers Sections B2 and B4(A) of Part II. The entries for B4(B) and B5 below
refer to the continuation in `W2BDyadicAndComplexT1.lean`.

* `ComplexStruct U J`: equips any complete real Banach space `U` carrying an isometric complex
  structure `J ∈ Z(U)` (`J² = -I`) with a `NormedSpace ℂ` structure preserving the norm.
* `non_hermitian_law_of_complex_structure` (**Theorem B2**): on any infinite-dimensional
  non-Euclidean real `Λ`-LT space `Y` with an isometric complex structure `J ∈ Z(Y)` commuting
  with a norm-closed `Λ₀`-UIT Lie subalgebra `g ⊆ Z(Y)`, the osculating cubic satisfies
  `C_{J y}|_{(J y)^⊥} ≠ 0` at every `y ∈ S_Y`.
* `isIsometricToHilbert_of_hermitian_proj` (**Theorem B4 Part A**): no infinite-dimensional
  non-Euclidean real `Λ`-LT space with an isometric complex structure `J ∈ Z(U)` and `J`-commuting
  `Λ₀`-UIT `g ⊆ Z(U)` admits a nontrivial Hermitian projection `P_+` (`P_+² = P_+`,
  `[P_+, J] = 0`, `J P_+ ∈ Z(U)`).
* `isIsometricToHilbert_of_complex_structure` (**Theorem B4 Part B**): every infinite-dimensional
  real `Λ`-LT space admitting an isometric complex structure `J ∈ Z(W)` commuting with a
  norm-closed `Λ₀`-UIT Lie subalgebra `g ⊆ Z(W)` is isometric to a Hilbert space.
* `exists_quaternionic_involution_of_nonEuclidean` (**Theorem B5**): given the thirteen
  auxiliary results, every infinite-dimensional non-Euclidean real `Λ`-LT Banach space
  (`Λ ≥ 1`) reduces via a finite ultrapower chain and dyadic involution
  slices to an infinite-dimensional non-Euclidean `Λ_*`-LT space `Y_*` with a nontrivial
  involution `g_*` whose negative ideal contains three operators. Their doubled restrictions
  satisfy `q_a² = -1` and `q₁ q₂ = q₃` cyclically on `invNegSubspace g_*`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology Metric
open scoped InnerProductSpace InnerProduct

universe u

/-! ## Section 1: Complex Structure Wrapper (`ComplexStruct U J`) -/

section ComplexStructure

/-- Typeclass bundling an isometric complex structure `J ∈ Z(U)` with `J² = -1`. -/
class ComplexIsoStruct (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (J : U →L[ℝ] U) : Prop where
  skew : IsExpSkewHermitian J
  sq : J * J = -1

/-- Euler's formula `exp(θ J) = cos θ • 1 + sin θ • J` for any bounded operator with `J² = -1`. -/
theorem exp_smul_eq_cos_add_sin
    {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {J : U →L[ℝ] U} (hJ_sq : J * J = -1) (θ : ℝ) :
    NormedSpace.exp (θ • J) = Real.cos θ • (1 : U →L[ℝ] U) + Real.sin θ • J := by
  let g : ℝ → U →L[ℝ] U := fun t => Real.cos t • (1 : U →L[ℝ] U) + Real.sin t • J
  let f : ℝ → U →L[ℝ] U := fun t => NormedSpace.exp ((-t) • J) * g t
  have hderiv_exp : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • J))
        (NormedSpace.exp ((-t) • J) * (-J)) t := by
    intro t
    have h0 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-J))) (-J) 0 :=
      hasDerivAt_exp_smul_zero (-J)
    have hshift : (fun s : ℝ => NormedSpace.exp ((-s) • J)) =
        fun s => NormedSpace.exp ((-t) • J) * NormedSpace.exp ((s - t) • (-J)) := by
      ext s
      rw [← exp_add_of_commute_clm (by
        rw [smul_neg, ← neg_smul]
        exact ((Commute.refl J).smul_left (-t)).smul_right (-(s - t)))]
      congr 1; simp only [smul_neg, ← neg_smul, ← add_smul]; congr 1; ring
    rw [hshift]
    have hc : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s - t) • (-J))) ((1 : ℝ) • (-J)) t :=
      h0.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
    rw [one_smul] at hc
    simpa [mul_one] using hc.const_mul (NormedSpace.exp ((-t) • J))
  have hderiv_g : ∀ t : ℝ, HasDerivAt g (J * g t) t := fun t => by
    have h1 := ((Real.hasDerivAt_cos t).smul_const (1 : U →L[ℝ] U)).add
      ((Real.hasDerivAt_sin t).smul_const J)
    convert h1 using 1
    dsimp [g]
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, hJ_sq, smul_neg, neg_smul, add_comm]
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := fun t => by
    have hm := (hderiv_exp t).mul (hderiv_g t)
    convert hm using 1
    simp only [mul_neg, neg_mul, mul_assoc, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun t => (hf_deriv t).differentiableAt)
    (fun t => (hf_deriv t).deriv) θ 0
  have hf0 : f 0 = 1 := by simp [f, g, NormedSpace.exp_zero]
  rw [hf0] at hconst
  calc NormedSpace.exp (θ • J)
      = NormedSpace.exp (θ • J) * 1 := (mul_one _).symm
    _ = NormedSpace.exp (θ • J) * (NormedSpace.exp ((-θ) • J) * g θ) := by rw [← hconst]
    _ = (NormedSpace.exp (θ • J) * NormedSpace.exp ((-θ) • J)) * g θ := by rw [mul_assoc]
    _ = g θ := by
        rw [← exp_add_of_commute_clm (((Commute.refl J).smul_left _).smul_right _),
          ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_mul]

/-- Norm identity `‖a • u + b • J u‖ = √(a² + b²) * ‖u‖` for any isometric `J ∈ Z(U)` with `J² = -1`. -/
theorem norm_complex_linear_comb
    {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {J : U →L[ℝ] U} (hJ_skew : IsExpSkewHermitian J) (hJ_sq : J * J = -1)
    (c : ℂ) (u : U) :
    ‖c.re • u + c.im • J u‖ = ‖c‖ * ‖u‖ := by
  by_cases hc : c = 0
  · subst hc; simp
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  set φ : ℝ := Complex.arg c
  have hcre : c.re = ‖c‖ * Real.cos φ := (Complex.norm_mul_cos_arg c).symm
  have hcim : c.im = ‖c‖ * Real.sin φ := (Complex.norm_mul_sin_arg c).symm
  have h1 : c.re • u + c.im • J u = ‖c‖ • (NormedSpace.exp (φ • J) u) := by
    rw [exp_smul_eq_cos_add_sin hJ_sq φ]
    change c.re • u + c.im • J u = ‖c‖ • (Real.cos φ • u + Real.sin φ • J u)
    rw [smul_add, smul_smul, smul_smul, hcre, hcim]
  rw [h1, norm_smul, Real.norm_of_nonneg hcpos.le, hJ_skew φ u]

/-- Wrapper equipping a real Banach space `U` with an isometric complex structure `J` as a
complex Banach space `ComplexStruct U J`. -/
structure ComplexStruct (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] (J : U →L[ℝ] U) where
  val : U

namespace ComplexStruct

variable {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
variable {J : U →L[ℝ] U}

omit [CompleteSpace U] in
@[ext] theorem ext {x y : ComplexStruct U J} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

omit [CompleteSpace U] in
instance : Zero (ComplexStruct U J) := ⟨⟨0⟩⟩
omit [CompleteSpace U] in
instance : Add (ComplexStruct U J) := ⟨fun x y => ⟨x.val + y.val⟩⟩
omit [CompleteSpace U] in
instance : Neg (ComplexStruct U J) := ⟨fun x => ⟨-x.val⟩⟩
omit [CompleteSpace U] in
instance : Sub (ComplexStruct U J) := ⟨fun x y => ⟨x.val - y.val⟩⟩

omit [CompleteSpace U] in
instance : AddCommGroup (ComplexStruct U J) where
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)

omit [CompleteSpace U] in
instance : Norm (ComplexStruct U J) := ⟨fun x => ‖x.val‖⟩

omit [CompleteSpace U] in
instance : NormedAddCommGroup (ComplexStruct U J) where
  dist x y := ‖x.val - y.val‖
  dist_self x := by simp
  dist_comm x y := norm_sub_rev _ _
  dist_triangle x y z := norm_sub_le_norm_sub_add_norm_sub x.val y.val z.val
  eq_of_dist_eq_zero h := ext (sub_eq_zero.1 (norm_eq_zero.1 h))
  dist_eq x y := by
    change ‖x.val - y.val‖ = ‖-x.val + y.val‖
    rw [show -x.val + y.val = -(x.val - y.val) by abel, norm_neg]

instance : CompleteSpace (ComplexStruct U J) :=
  Metric.complete_of_cauchySeq_tendsto fun (u : ℕ → ComplexStruct U J) hu => by
    have hval : CauchySeq fun n => (u n).val := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      simp only [dist_eq_norm] at hu ⊢
      exact hu
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hval
    refine ⟨⟨l⟩, ?_⟩
    rw [Metric.tendsto_atTop] at hl ⊢
    simp only [dist_eq_norm] at hl ⊢
    exact hl

instance [Nontrivial U] : Nontrivial (ComplexStruct U J) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne U
  exact ⟨⟨a⟩, ⟨b⟩, fun h => hab (congrArg ComplexStruct.val h)⟩

instance : SMul ℂ (ComplexStruct U J) :=
  ⟨fun c x => ⟨c.re • x.val + c.im • J x.val⟩⟩

instance [hJ : ComplexIsoStruct U J] : NormedSpace ℂ (ComplexStruct U J) where
  one_smul x := ext (by change (1 : ℝ) • x.val + (0 : ℝ) • J x.val = x.val; simp)
  mul_smul a b x := ext (by
    change (a * b).re • x.val + (a * b).im • J x.val =
      a.re • (b.re • x.val + b.im • J x.val) +
        a.im • J (b.re • x.val + b.im • J x.val)
    have hJJ : J (J x.val) = -x.val := by
      have := DFunLike.congr_fun hJ.sq x.val
      simpa using this
    rw [Complex.mul_re, Complex.mul_im, map_add, map_smul, map_smul, hJJ]
    simp only [sub_smul, add_smul, smul_add, smul_smul, smul_neg]
    module)
  smul_zero c := ext (by change c.re • (0 : U) + c.im • J 0 = 0; simp)
  smul_add c x y := ext (by
    change c.re • (x.val + y.val) + c.im • J (x.val + y.val) =
      (c.re • x.val + c.im • J x.val) + (c.re • y.val + c.im • J y.val)
    rw [map_add, smul_add, smul_add]; abel)
  add_smul a b x := ext (by
    change (a.re + b.re) • x.val + (a.im + b.im) • J x.val =
      (a.re • x.val + a.im • J x.val) + (b.re • x.val + b.im • J x.val)
    rw [add_smul, add_smul]; abel)
  zero_smul x := ext (by change (0 : ℝ) • x.val + (0 : ℝ) • J x.val = 0; simp)
  norm_smul_le c x := by
    change ‖c.re • x.val + c.im • J x.val‖ ≤ ‖c‖ * ‖x.val‖
    exact (norm_complex_linear_comb hJ.skew hJ.sq c x.val).le

/-- Lift any real bounded operator `T : U →L[ℝ] U` commuting with `J` to a complex bounded
operator `ComplexStruct U J →L[ℂ] ComplexStruct U J`. -/
noncomputable def liftCLM [hJ : ComplexIsoStruct U J] (T : U →L[ℝ] U)
    (hcomm : opBracket T J = 0) : ComplexStruct U J →L[ℂ] ComplexStruct U J :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨T x.val⟩
      map_add' := fun x y => ext (map_add T _ _)
      map_smul' := fun c x => ext (by
        change T (c.re • x.val + c.im • J x.val) =
          c.re • T x.val + c.im • J (T x.val)
        have hTJ : T (J x.val) = J (T x.val) := by
          have := DFunLike.congr_fun (sub_eq_zero.1 hcomm) x.val
          exact this
        rw [map_add, map_smul, map_smul, hTJ]) }
    ‖T‖ fun x => T.le_opNorm x.val

end ComplexStruct

end ComplexStructure

/-! ## Section 2: Theorem B2 (Strict Non-Hermitianity of Osculating Inner Products) -/

section NonHermitianLawB2

/-- Helper: on a non-Euclidean `Λ`-LT space `Y`, the osculating cubic `⟪O.C w w, w⟫_ℝ` has
strictly positive supremum `M > 0` on the unit sphere of `O.HV`. -/
theorem exists_pos_cubic_sup_of_not_hilbert
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hdim : 1 < Module.rank ℝ Y) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive Y Λ) (hNonEuc : ¬ IsIsometricToHilbert ℝ Y)
    {y : Y} (hy : ‖y‖ = 1) (O : OscData y)
    (hLTAnalytic : LTNormAnalytic.{u}) :
    let S : Set ℝ := {r : ℝ | ∃ w : O.HV, ‖w‖ = 1 ∧ r = ⟪O.C w w, w⟫_ℝ}
    BddAbove S ∧ 0 < sSup S := by
  have hF : ContDiffOn ℝ ⊤ (halfSq Y) {z : Y | z ≠ 0} := contDiffOn_halfSq hΛ hLT hLTAnalytic
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  intro S
  have hbdd : BddAbove S := by
    refine ⟨‖d3F Y y‖ * ‖O.eV.symm.toContinuousLinearMap‖ ^ 3, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [O.inner_C]
    set K := ‖O.eV.symm.toContinuousLinearMap‖
    have hK0 : 0 ≤ K := norm_nonneg O.eV.symm.toContinuousLinearMap
    have hw_val : ‖(O.eV.symm w).1‖ ≤ K := by
      have := O.eV.symm.toContinuousLinearMap.le_opNorm w
      rwa [hw, mul_one] at this
    calc d3F Y y (O.eV.symm w).1 (O.eV.symm w).1 (O.eV.symm w).1
        ≤ ‖d3F Y y (O.eV.symm w).1 (O.eV.symm w).1 (O.eV.symm w).1‖ := le_abs_self _
      _ ≤ ‖d3F Y y (O.eV.symm w).1 (O.eV.symm w).1‖ * ‖(O.eV.symm w).1‖ :=
            (d3F Y y _ _).le_opNorm _
      _ ≤ (‖d3F Y y (O.eV.symm w).1‖ * ‖(O.eV.symm w).1‖) * ‖(O.eV.symm w).1‖ := by
            gcongr; exact (d3F Y y _).le_opNorm _
      _ ≤ ((‖d3F Y y‖ * ‖(O.eV.symm w).1‖) * ‖(O.eV.symm w).1‖) * ‖(O.eV.symm w).1‖ := by
            gcongr; exact (d3F Y y).le_opNorm _
      _ ≤ ((‖d3F Y y‖ * K) * K) * K := by gcongr
      _ = ‖d3F Y y‖ * K ^ 3 := by ring
  refine ⟨hbdd, ?_⟩
  -- Since `¬ IsIsometricToHilbert ℝ Y`, `d3F Y y` is nonzero on `V_y^3`, so by polarization
  -- `⟪O.C w w, w⟫_ℝ ≠ 0` for some unit `w : O.HV`!
  have hnot0 : ∃ a b c : Y, d1F Y y a = 0 ∧ d1F Y y b = 0 ∧ d1F Y y c = 0 ∧
      d3F Y y a b c ≠ 0 := by
    by_contra hall; push Not at hall
    exact hNonEuc (isIsometricToHilbert_of_d3F_zero hdim hLT hF hy hall)
  obtain ⟨a, b, c, ha, hb, hc, habc⟩ := hnot0
  have hex_diag : ∃ w : O.HV, ⟪O.C w w, w⟫_ℝ ≠ 0 := by
    by_contra hall; push Not at hall
    apply habc
    set p : O.HV := O.eV ⟨a, ha⟩
    set q : O.HV := O.eV ⟨b, hb⟩
    set r : O.HV := O.eV ⟨c, hc⟩
    have hpol : ∀ u v w : O.HV,
        (6 : ℝ) * ⟪O.C u v, w⟫_ℝ =
          ⟪O.C (u + v + w) (u + v + w), u + v + w⟫_ℝ -
          ⟪O.C (u + v) (u + v), u + v⟫_ℝ -
          ⟪O.C (u + w) (u + w), u + w⟫_ℝ -
          ⟪O.C (v + w) (v + w), v + w⟫_ℝ +
          ⟪O.C u u, u⟫_ℝ + ⟪O.C v v, v⟫_ℝ + ⟪O.C w w, w⟫_ℝ := fun u v w => by
      have s1 := O.hC.2.2.1
      have s2 := O.hC.2.2.2
      have hsym : ∀ x₁ x₂ x₃ : O.HV,
          ⟪O.C x₁ x₂, x₃⟫_ℝ = ⟪O.C x₂ x₁, x₃⟫_ℝ ∧
          ⟪O.C x₁ x₂, x₃⟫_ℝ = ⟪O.C x₁ x₃, x₂⟫_ℝ := fun x₁ x₂ x₃ =>
        ⟨s1 x₁ x₂ x₃, by rw [s2, real_inner_comm]⟩
      simp only [O.hC.1, map_add, add_apply, inner_add_left, inner_add_right]
      have h1 : ⟪O.C u w, v⟫_ℝ = ⟪O.C u v, w⟫_ℝ := (hsym u v w).2.symm
      have h2 : ⟪O.C v u, w⟫_ℝ = ⟪O.C u v, w⟫_ℝ := (hsym u v w).1.symm
      have h3 : ⟪O.C v w, u⟫_ℝ = ⟪O.C u v, w⟫_ℝ := by
        rw [(hsym v w u).2, (hsym v u w).1]
      have h4 : ⟪O.C w u, v⟫_ℝ = ⟪O.C u v, w⟫_ℝ := by
        rw [(hsym w u v).1, (hsym u w v).2]
      have h5 : ⟪O.C w v, u⟫_ℝ = ⟪O.C u v, w⟫_ℝ := by
        rw [(hsym w v u).1, h3]
      have h_uuv : ⟪O.C u v, u⟫_ℝ = ⟪O.C u u, v⟫_ℝ := (hsym u u v).2.symm
      have h_vuu : ⟪O.C v u, u⟫_ℝ = ⟪O.C u u, v⟫_ℝ := by rw [(hsym v u u).1, h_uuv]
      have h_uuw : ⟪O.C u w, u⟫_ℝ = ⟪O.C u u, w⟫_ℝ := (hsym u u w).2.symm
      have h_wuu : ⟪O.C w u, u⟫_ℝ = ⟪O.C u u, w⟫_ℝ := by rw [(hsym w u u).1, h_uuw]
      have h_vvu : ⟪O.C v u, v⟫_ℝ = ⟪O.C v v, u⟫_ℝ := (hsym v v u).2.symm
      have h_uvv : ⟪O.C u v, v⟫_ℝ = ⟪O.C v v, u⟫_ℝ := by rw [(hsym u v v).1, h_vvu]
      have h_vvw : ⟪O.C v w, v⟫_ℝ = ⟪O.C v v, w⟫_ℝ := (hsym v v w).2.symm
      have h_wvv : ⟪O.C w v, v⟫_ℝ = ⟪O.C v v, w⟫_ℝ := by rw [(hsym w v v).1, h_vvw]
      have h_wwu : ⟪O.C w u, w⟫_ℝ = ⟪O.C w w, u⟫_ℝ := (hsym w w u).2.symm
      have h_uww : ⟪O.C u w, w⟫_ℝ = ⟪O.C w w, u⟫_ℝ := by rw [(hsym u w w).1, h_wwu]
      have h_wwv : ⟪O.C w v, w⟫_ℝ = ⟪O.C w w, v⟫_ℝ := (hsym w w v).2.symm
      have h_vww : ⟪O.C v w, w⟫_ℝ = ⟪O.C w w, v⟫_ℝ := by rw [(hsym v w w).1, h_wwv]
      linarith
    have h6 := hpol p q r
    simp only [hall] at h6
    have h0 : ⟪O.C p q, r⟫_ℝ = 0 := by linarith
    have heq := O.inner_C p q r
    rw [O.eV.symm_apply_apply, O.eV.symm_apply_apply, O.eV.symm_apply_apply] at heq
    exact heq.symm.trans h0
  obtain ⟨w, hw⟩ := hex_diag
  have hw0 : w ≠ 0 := by
    intro h; subst h
    have h0 : O.C 0 = 0 := by simpa using O.hC.2.1 0 0
    simp [h0] at hw
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set u : O.HV := ‖w‖⁻¹ • w
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwn, inv_mul_cancel₀ hwn.ne']
  have hu_ne : ⟪O.C u u, u⟫_ℝ ≠ 0 := by
    have hcalc : ⟪O.C u u, u⟫_ℝ = ‖w‖⁻¹ ^ 3 * ⟪O.C w w, w⟫_ℝ := by
      simp only [u, O.hC.2.1, map_smul, smul_apply, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]; ring
    rw [hcalc]
    exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hwn.ne')) hw
  rcases lt_or_gt_of_ne hu_ne with hlt | hgt
  · have hneg1 : ‖-u‖ = 1 := by rw [norm_neg, hu1]
    have hneg_pos : 0 < ⟪O.C (-u) (-u), -u⟫_ℝ := by
      have hCn : O.C (-u) = -O.C u := by
        simpa using O.hC.2.1 (-1 : ℝ) u
      simp only [hCn, map_neg, neg_apply, inner_neg_right,
        neg_neg]; linarith
    exact hneg_pos.trans_le (le_csSup hbdd ⟨-u, hneg1, rfl⟩)
  · exact hgt.trans_le (le_csSup hbdd ⟨u, hu1, rfl⟩)

set_option maxHeartbeats 800000 in
/-- **Theorem B2 (Strict Non-Hermitianity of Osculating Inner Products).**
Let `Y` be an infinite-dimensional non-Euclidean real `Λ`-LT Banach space admitting an isometric
complex structure `J ∈ Z(Y)` (`J² = -1`) commuting with a norm-closed real Lie subalgebra
`g ⊆ Z(Y)` acting `Λ₀`-uniformly infinitesimally transitively on `S_Y`. Then at every unit vector
`y ∈ S_Y` with osculating data `O : OscData y`, letting `e₁ := O.projV hd1 (J y)` and
`B₁ := O.skewPart hd1 J`:
1. `J y ∈ V_y`, `‖e₁‖ = 1`, `B₁† = -B₁`, `B₁ e₁ = 0`, `O.C e₁ e₁ = 0`, and on `e₁^⊥`,
   `(B₁ - (1/2) O.C e₁)² = -I`.
2. `C_{J y}|_{(J y)^⊥} ≠ 0`: there exists `z ∈ O.HV` with `⟪e₁, z⟫_ℝ = 0` and `O.C e₁ z ≠ 0`. -/
theorem non_hermitian_law_of_complex_structure
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hInf : ¬ Module.Finite ℝ Y)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive Y Λ)
    (hNonEuc : ¬ IsIsometricToHilbert ℝ Y)
    {J : Y →L[ℝ] Y} (hJ_skew : IsExpSkewHermitian J) (hJ_sq : J * J = -1)
    {g : Set (Y →L[ℝ] Y)} (hg_sub : g ⊆ ZSet Y)
    (hg_comm : ∀ S ∈ g, opBracket S J = 0)
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀) (hg_uit : IsUniformInfTransitive g Λ₀)
    {y : Y} (hy : ‖y‖ = 1) (hd1 : d1F Y y y = 1) (O : OscData y)
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u}) :
    let e₁ : O.HV := O.projV hd1 (J y)
    let B₁ : O.HV →L[ℝ] O.HV := O.skewPart hd1 J
    d1F Y y (J y) = 0 ∧
    ‖e₁‖ = 1 ∧
    B₁† = -B₁ ∧
    B₁ e₁ = 0 ∧
    O.C e₁ e₁ = 0 ∧
    (∀ w : O.HV, ⟪e₁, w⟫_ℝ = 0 →
      (B₁ - (1 / 2 : ℝ) • O.C e₁) ((B₁ - (1 / 2 : ℝ) • O.C e₁) w) = -w) ∧
    (∃ z : O.HV, ⟪e₁, z⟫_ℝ = 0 ∧ O.C e₁ z ≠ 0) := by
  have _ := hLumer
  have : UniformConvexSpace Y := uniformConvexSpace_of_lt hΛ hLT hUC
  have hF : ContDiffOn ℝ ⊤ (halfSq Y) {z : Y | z ≠ 0} := contDiffOn_halfSq hΛ hLT hLTAnalytic
  have hy0 : y ≠ 0 := by intro h; simp [h] at hy
  have hdim : 1 < Module.rank ℝ Y := by
    by_contra hle; push Not at hle
    have : Module.Finite ℝ Y := finite_of_rank_le_one hle
    exact hInf this
  -- Part 1 helper (works for any `(Y, J, y, O)` without needing `g`!).
  have hpart1 : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [UniformConvexSpace E]
      (hLTE : IsLipschitzTransitive E Λ) (hFE : ContDiffOn ℝ ⊤ (halfSq E) {z : E | z ≠ 0})
      {JE : E →L[ℝ] E} (hJE_skew : IsExpSkewHermitian JE) (hJE_sq : JE * JE = -1)
      {x : E} (hx : ‖x‖ = 1) (hd1x : d1F E x x = 1) (OE : OscData x),
      let e₁ := OE.projV hd1x (JE x)
      let B₁ := OE.skewPart hd1x JE
      d1F E x (JE x) = 0 ∧ ‖e₁‖ = 1 ∧ B₁† = -B₁ ∧ B₁ e₁ = 0 ∧ OE.C e₁ e₁ = 0 ∧
      (∀ w : OE.HV, ⟪e₁, w⟫_ℝ = 0 →
        (B₁ - (1 / 2 : ℝ) • OE.C e₁) ((B₁ - (1 / 2 : ℝ) • OE.C e₁) w) = -w) := by
    intro E _ _ _ _ hLTE hFE JE hJE_skew hJE_sq x hx hd1x OE
    set e₁ : OE.HV := OE.projV hd1x (JE x)
    set B₁ : OE.HV →L[ℝ] OE.HV := OE.skewPart hd1x JE
    have hx0 : x ≠ 0 := by intro h; simp [h] at hx
    -- `f(t) = halfSq E (cos t • x + sin t • JE x) = 1/2` identically!
    have hconst_F : ∀ t : ℝ, halfSq E (Real.cos t • x + Real.sin t • JE x) = 1 / 2 := fun t => by
      have h1 : Real.cos t • x + Real.sin t • JE x = NormedSpace.exp (t • JE) x := by
        rw [exp_smul_eq_cos_add_sin hJE_sq t]; rfl
      rw [h1, halfSq, hJE_skew t x, hx]; norm_num
    -- `d1F E x (JE x) = 0` from skew-Hermitianity of `JE`!
    obtain ⟨fJ, hfJ, -⟩ := lt_exists_J hLTE
    have hd1_JE : d1F E x (JE x) = 0 := by
      rw [d1F_eq_norm_smul_J hLTE hfJ hx0, hx, inv_one, one_smul, one_smul]
      exact exp_skew_state_zero hJE_skew hx (hfJ x hx).1 (hfJ x hx).2
    have he₁_val : (OE.eV.symm e₁).1 = JE x := by
      have h := OE.coe_symm_projV hd1x (JE x)
      rw [hd1_JE, zero_smul, sub_zero] at h; exact h
    -- Compute `d2F E x (JE x) (JE x) = 1` and `d3F E x (JE x) (JE x) (JE x) = 0`
    -- by differentiating `γ(t) = exp(t JE) x` or directly using `apply_skew_decomp`!
    have hJE_decomp : ∀ w : OE.HV, JE (OE.eV.symm w).1 =
        -⟪e₁, w⟫_ℝ • x + (OE.eV.symm ((B₁ - (1 / 2 : ℝ) • OE.C e₁) w)).1 := fun w => by
      have h := OE.apply_skew_decomp hLTE hFE hx0 hd1x hJE_skew w
      rw [OE.blockA_eq_skewPart_sub hd1x JE] at h
      exact h
    have hJE_e1_eq : JE (JE x) = -x := by
      have := DFunLike.congr_fun hJE_sq x; simpa using this
    have hdecomp_e1 := hJE_decomp e₁
    rw [he₁_val, hJE_e1_eq] at hdecomp_e1
    -- Comparing `x`-component and `V_x`-component of `-x = -⟪e₁, e₁⟫ x + (B₁ - (1/2) C e₁) e₁`:
    have he₁_norm_sq : ⟪e₁, e₁⟫_ℝ = 1 := by
      have h1 := congrArg (d1F E x) hdecomp_e1
      have hk0 : d1F E x (OE.eV.symm ((B₁ - (1 / 2 : ℝ) • OE.C e₁) e₁)).1 = 0 := (OE.eV.symm _).2
      rw [map_neg, hd1x, map_add, map_smul, hd1x, hk0, add_zero, smul_eq_mul, mul_one] at h1
      linarith
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at he₁_norm_sq
      nlinarith [norm_nonneg e₁]
    have hJ_e1_zero : (B₁ - (1 / 2 : ℝ) • OE.C e₁) e₁ = 0 := by
      rw [he₁_norm_sq, neg_one_smul] at hdecomp_e1
      have h0 : (OE.eV.symm ((B₁ - (1 / 2 : ℝ) • OE.C e₁) e₁)).1 = 0 := by
        have := congrArg (fun v : E => v + x) hdecomp_e1
        simpa [add_assoc, neg_add_cancel, add_neg_cancel] using this.symm
      exact OE.eV.symm.injective (Subtype.ext (by simpa only [map_zero, ZeroMemClass.coe_zero] using h0))
    have hB₁_skew : B₁† = -B₁ := OE.skewPart_isSkewAdjoint hLTE hFE hx0 hd1x hJE_skew
    -- For every `w ∈ e₁^⊥`: `JE (OE.eV.symm w) = OE.eV.symm ((B₁ - (1/2) C e₁) w)`!
    have hJE_orth : ∀ w : OE.HV, ⟪e₁, w⟫_ℝ = 0 →
        JE (OE.eV.symm w).1 = (OE.eV.symm ((B₁ - (1 / 2 : ℝ) • OE.C e₁) w)).1 := fun w hw => by
      have h := hJE_decomp w
      rw [hw, neg_zero, zero_smul, zero_add] at h
      exact h
    -- Also for `w ∈ e₁^⊥`, applying `JE` again shows `⟪e₁, (B₁ - (1/2) C e₁) w⟫ = 0` and `(B₁ - (1/2) C e₁)² w = -w`!
    have hpres_orth : ∀ w : OE.HV, ⟪e₁, w⟫_ℝ = 0 →
        ⟪e₁, (B₁ - (1 / 2 : ℝ) • OE.C e₁) w⟫_ℝ = 0 ∧
        (B₁ - (1 / 2 : ℝ) • OE.C e₁) ((B₁ - (1 / 2 : ℝ) • OE.C e₁) w) = -w := by
      intro w hw
      have h1 := hJE_decomp ((B₁ - (1 / 2 : ℝ) • OE.C e₁) w)
      rw [← hJE_orth w hw] at h1
      have hsqw : JE (JE (OE.eV.symm w).1) = -(OE.eV.symm w).1 := by
        have := DFunLike.congr_fun hJE_sq (OE.eV.symm w).1; simpa using this
      rw [hsqw] at h1
      have hinner0 : ⟪e₁, (B₁ - (1 / 2 : ℝ) • OE.C e₁) w⟫_ℝ = 0 := by
        have h2 := congrArg (d1F E x) h1
        have hkw : d1F E x (OE.eV.symm w).1 = 0 := (OE.eV.symm w).2
        have hkw2 : d1F E x (OE.eV.symm ((B₁ - (1 / 2 : ℝ) • OE.C e₁) ((B₁ - (1 / 2 : ℝ) • OE.C e₁) w))).1 = 0 :=
          (OE.eV.symm _).2
        rw [map_neg, hkw, neg_zero, map_add, map_smul, hd1x, hkw2, add_zero, smul_eq_mul, mul_one] at h2
        linarith
      rw [hinner0, neg_zero, zero_smul, zero_add] at h1
      have hneg : (OE.eV.symm ((B₁ - (1 / 2 : ℝ) • OE.C e₁) ((B₁ - (1 / 2 : ℝ) • OE.C e₁) w))).1 =
          (OE.eV.symm (-w)).1 := by
        rw [map_neg, Submodule.coe_neg]; exact h1.symm
      exact ⟨hinner0, OE.eV.symm.injective (Subtype.ext hneg)⟩
    -- Now prove `B₁ e₁ = 0` and `OE.C e₁ e₁ = 0`!
    -- Since `(B₁ - (1/2) C e₁) e₁ = 0`: `⟪(1/2) C e₁ e₁, e₁⟫ = ⟪B₁ e₁, e₁⟫ = 0`!
    have hB1_diag : ⟪B₁ e₁, e₁⟫_ℝ = 0 := by
      have h := ContinuousLinearMap.adjoint_inner_right B₁ e₁ e₁
      rw [hB₁_skew, neg_apply, inner_neg_right, real_inner_comm] at h; linarith
    have hC1_diag : ⟪OE.C e₁ e₁, e₁⟫_ℝ = 0 := by
      have h := congrArg (fun v => ⟪v, e₁⟫_ℝ) hJ_e1_zero
      simp only [sub_apply, smul_apply, inner_sub_left,
        inner_smul_left, RCLike.conj_to_real, inner_zero_left, hB1_diag] at h
      linarith
    -- For every `v : OE.HV`, write `v = ⟪e₁, v⟫ e₁ + w` with `w ∈ e₁^⊥`, and show `⟪(B₁ + (1/2) C e₁) e₁, v⟫ = 0`!
    have hJ_adj_e1 : (B₁ + (1 / 2 : ℝ) • OE.C e₁) e₁ = 0 := by
      apply ext_inner_right ℝ; intro v
      rw [inner_zero_left]
      set w : OE.HV := v - ⟪e₁, v⟫_ℝ • e₁
      have hw : ⟪e₁, w⟫_ℝ = 0 := by
        simp only [w, inner_sub_right, inner_smul_right, he₁_norm_sq, mul_one, sub_self]
      have hv_eq : v = ⟪e₁, v⟫_ℝ • e₁ + w := by simp [w]
      have hC_sa : (OE.C e₁)† = OE.C e₁ := cubic_isSelfAdjoint OE.C OE.hC e₁
      have horth_w : ⟪(B₁ + (1 / 2 : ℝ) • OE.C e₁) e₁, w⟫_ℝ = 0 := by
        have h1 : ⟪(B₁ + (1 / 2 : ℝ) • OE.C e₁) e₁, w⟫_ℝ =
            -⟪e₁, (B₁ - (1 / 2 : ℝ) • OE.C e₁) w⟫_ℝ := by
          simp only [add_apply, sub_apply,
            smul_apply, inner_add_left, inner_sub_right,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          have hb : ⟪B₁ e₁, w⟫_ℝ = -⟪e₁, B₁ w⟫_ℝ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, hB₁_skew, neg_apply,
              inner_neg_right]
          have hc : ⟪OE.C e₁ e₁, w⟫_ℝ = ⟪e₁, OE.C e₁ w⟫_ℝ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, hC_sa]
          rw [hb, hc]; ring
        rw [h1, (hpres_orth w hw).1, neg_zero]
      rw [hv_eq, inner_add_right, inner_smul_right, horth_w, add_zero]
      simp only [add_apply, smul_apply, inner_add_left,
        inner_smul_left, RCLike.conj_to_real, hB1_diag, hC1_diag, mul_zero, add_zero]
    have hB₁_e₁ : B₁ e₁ = 0 := by
      have h := congrArg (fun v : OE.HV => (1 / 2 : ℝ) • v) (congrArg₂ (· + ·) hJ_e1_zero hJ_adj_e1)
      simp only [sub_apply, add_apply,
        smul_apply, add_zero, smul_zero] at h
      have h2 : (1 / 2 : ℝ) • (B₁ e₁ - (1 / 2 : ℝ) • OE.C e₁ e₁ + (B₁ e₁ + (1 / 2 : ℝ) • OE.C e₁ e₁)) =
          B₁ e₁ := by module
      exact h2.symm.trans h
    have hC₁_e₁ : OE.C e₁ e₁ = 0 := by
      rw [sub_apply, smul_apply, hB₁_e₁, zero_sub,
        neg_eq_zero] at hJ_e1_zero
      exact (smul_eq_zero.1 hJ_e1_zero).resolve_left (by norm_num)
    exact ⟨hd1_JE, he₁_norm, hB₁_skew, hB₁_e₁, hC₁_e₁, fun w hw => (hpres_orth w hw).2⟩
  obtain ⟨hd1_Jy, he₁_norm, hB₁_skew, hB₁_e₁, hC₁_e₁, hJ_sq_orth⟩ :=
    hpart1 hLT hF hJ_skew hJ_sq hy hd1 O
  refine ⟨hd1_Jy, he₁_norm, hB₁_skew, hB₁_e₁, hC₁_e₁, hJ_sq_orth, ?_⟩
  -- Part 2: Prove `∃ z, ⟪e₁, z⟫ = 0 ∧ O.C e₁ z ≠ 0` by passing to a nonprincipal ultrapower!
  by_contra hC1_zero
  push Not at hC1_zero
  set e₁ : O.HV := O.projV hd1 (J y)
  have hC1_all : ∀ w : O.HV, O.C e₁ w = 0 := fun w => by
    have he1_sq : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
    set u : O.HV := w - ⟪e₁, w⟫_ℝ • e₁
    have hu : ⟪e₁, u⟫_ℝ = 0 := by
      simp only [u, inner_sub_right, inner_smul_right, he1_sq, mul_one, sub_self]
    have hw_eq : w = ⟪e₁, w⟫_ℝ • e₁ + u := by simp [u]
    rw [hw_eq, map_add, map_smul, hC₁_e₁, smul_zero, zero_add, hC1_zero u hu]
  have hd3_Jy : ∀ a b : Y, d1F Y y a = 0 → d1F Y y b = 0 → d3F Y y (J y) a b = 0 := by
    intro a b ha hb
    have h1 := O.inner_C e₁ (O.eV ⟨a, ha⟩) (O.eV ⟨b, hb⟩)
    have he1_val : (O.eV.symm e₁).1 = J y := by
      have h := O.coe_symm_projV hd1 (J y)
      rw [hd1_Jy, zero_smul, sub_zero] at h; exact h
    rw [he1_val, O.eV.symm_apply_apply, O.eV.symm_apply_apply, hC1_all, inner_zero_left] at h1
    exact h1.symm
  -- Attain `M = sSup {⟪O.C w w, w⟫ | ‖w‖ = 1} > 0` in a nonprincipal ultrapower `Y^𝒰`!
  obtain ⟨hbdd_S, hM_pos⟩ := exists_pos_cubic_sup_of_not_hilbert hdim hΛ hLT hNonEuc hy O hLTAnalytic
  set M : ℝ := sSup {r : ℝ | ∃ w : O.HV, ‖w‖ = 1 ∧ r = ⟪O.C w w, w⟫_ℝ}
  have hM_le : ∀ w : O.HV, ‖w‖ = 1 → ⟪O.C w w, w⟫_ℝ ≤ M := fun w hw =>
    le_csSup hbdd_S ⟨w, hw, rfl⟩
  have hM_hom : ∀ w : O.HV, ⟪O.C w w, w⟫_ℝ ≤ M * ‖w‖ ^ 3 := fun w => by
    by_cases hw : w = 0
    · subst hw; simp
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hu1 : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have h1 := hM_le (‖w‖⁻¹ • w) hu1
    rw [O.hC.2.1, smul_apply, map_smul, inner_smul_left, inner_smul_right,
      inner_smul_left, RCLike.conj_to_real] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg hpos.le 3)
    have hlhs : ‖w‖⁻¹ * (‖w‖⁻¹ * (‖w‖⁻¹ * ⟪O.C w w, w⟫_ℝ)) * ‖w‖ ^ 3 = ⟪O.C w w, w⟫_ℝ := by
      field_simp [hpos.ne']
    linarith
  have hseq : ∀ n : ℕ, ∃ w : O.HV, ‖w‖ = 1 ∧ M - 1 / ((n : ℝ) + 1) < ⟪O.C w w, w⟫_ℝ := by
    intro n
    have hlt : M - 1 / ((n : ℝ) + 1) < M := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hne : ({r : ℝ | ∃ w : O.HV, ‖w‖ = 1 ∧ r = ⟪O.C w w, w⟫_ℝ}).Nonempty :=
      ⟨⟪O.C e₁ e₁, e₁⟫_ℝ, ⟨e₁, he₁_norm, rfl⟩⟩
    obtain ⟨r, ⟨w, hw1, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨w, hw1, hr⟩
  choose w_seq hw_norm hw_val using hseq
  -- Lift each `u_seq n = (O.eV.symm (w_seq n)).1` via `hg_uit` to `S_seq n ∈ g`!
  obtain ⟨fJ, hfJ, -⟩ := lt_exists_J hLT
  have hu_lift : ∀ n : ℕ, ∃ S ∈ g, S y = (O.eV.symm (w_seq n)).1 ∧
      ‖S‖ ≤ Λ₀ * ‖(O.eV.symm (w_seq n)).1‖ := fun n => by
    have hfy : fJ y (O.eV.symm (w_seq n)).1 = 0 := by
      have h1 : d1F Y y (O.eV.symm (w_seq n)).1 = 0 := (O.eV.symm (w_seq n)).2
      have hEq := d1F_eq_norm_smul_J hLT hfJ hy0
      rw [hy, inv_one, one_smul, one_smul] at hEq
      exact (DFunLike.congr_fun hEq (O.eV.symm (w_seq n)).1).symm.trans h1
    exact hg_uit y (fJ y) hy (hfJ y hy).1 (hfJ y hy).2 (O.eV.symm (w_seq n)).1 hfy
  choose S_seq hS_mem hS_y hS_norm using hu_lift
  -- Pass to a nonprincipal ultrapower `YU := BanachUltrapower Y 𝒰`.
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let YU := BanachUltrapower Y 𝒰
  have hLTU : IsLipschitzTransitive YU Λ :=
    BanachUltrapower.isLipschitzTransitive_ultrapower (by linarith) hLT
  have : UniformConvexSpace YU := uniformConvexSpace_of_lt hΛ hLTU hUC
  have hFU : ContDiffOn ℝ ⊤ (halfSq YU) {z : YU | z ≠ 0} := contDiffOn_halfSq hΛ hLTU hLTAnalytic
  let y_bseq : BoundedSeq Y := ⟨fun _ => y, 1, zero_le_one, fun _ => hy.le⟩
  let y_hat : YU := BanachUltrapower.mk y_bseq
  have hy_hat : ‖y_hat‖ = 1 := by
    have h := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) y_bseq
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun _ => hy.symm)
  have hy_hat0 : y_hat ≠ 0 := by intro h; simp [h] at hy_hat
  obtain ⟨fJU, hfJU, -⟩ := lt_exists_J hLTU
  have hd1_hat : d1F YU y_hat y_hat = 1 := by
    rw [d1F_eq_norm_smul_J hLTU hfJU hy_hat0, hy_hat, inv_one, one_smul, one_smul]
    exact (hfJU y_hat hy_hat).2
  obtain ⟨O_hat⟩ := exists_oscData hΛ hLTU hFU hy_hat
  let hJ_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ _ : ℕ, ‖J‖ ≤ C := ⟨‖J‖, norm_nonneg J, fun _ => le_rfl⟩
  let J_hat : YU →L[ℝ] YU := BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => J) hJ_bdd
  have hJ_hat_skew : IsExpSkewHermitian J_hat :=
    BanachUltrapower.isExpSkewHermitian_ultraCLM (𝒰 := 𝒰) (fun _ => J) hJ_bdd (fun _ => hJ_skew)
  have hJ_hat_sq : J_hat * J_hat = -1 := by
    ext x
    induction x using BanachUltrapower.ind with | _ a =>
    change J_hat (J_hat (BanachUltrapower.mk a)) = -(BanachUltrapower.mk a)
    rw [BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk, ← BanachUltrapower.mk_neg]
    congr 1; ext n
    change J (J (a.seq n)) = -(a.seq n)
    have := DFunLike.congr_fun hJ_sq (a.seq n); simpa using this
  have hS_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖S_seq n‖ ≤ C := by
    refine ⟨Λ₀ * ‖O.eV.symm.toContinuousLinearMap‖,
      mul_nonneg (by linarith) (norm_nonneg O.eV.symm.toContinuousLinearMap), fun n => ?_⟩
    calc ‖S_seq n‖ ≤ Λ₀ * ‖(O.eV.symm (w_seq n)).1‖ := hS_norm n
      _ ≤ Λ₀ * (‖O.eV.symm.toContinuousLinearMap‖ * ‖w_seq n‖) := by
          gcongr; exact O.eV.symm.toContinuousLinearMap.le_opNorm (w_seq n)
      _ = Λ₀ * ‖O.eV.symm.toContinuousLinearMap‖ := by rw [hw_norm n, mul_one]
  let S_hat : YU →L[ℝ] YU := BanachUltrapower.ultraCLM (𝒰 := 𝒰) S_seq hS_bdd
  have hS_hat_skew : IsExpSkewHermitian S_hat :=
    BanachUltrapower.isExpSkewHermitian_ultraCLM (𝒰 := 𝒰) S_seq hS_bdd fun n =>
      hg_sub (hS_mem n)
  have hS_hat_comm : opBracket S_hat J_hat = 0 := by
    ext x
    induction x using BanachUltrapower.ind with | _ a =>
    change S_hat (J_hat (BanachUltrapower.mk a)) - J_hat (S_hat (BanachUltrapower.mk a)) = 0
    rw [BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk,
      BanachUltrapower.ultraCLM_mk, ← BanachUltrapower.mk_sub, ← BanachUltrapower.mk_zero]
    congr 1; ext n
    change S_seq n (J (a.seq n)) - J (S_seq n (a.seq n)) = 0
    exact DFunLike.congr_fun (hg_comm (S_seq n) (hS_mem n)) (a.seq n)
  -- Define `u_bseq := fun n => (O.eV.symm (w_seq n)).1` and `u_hat : O_hat.HV`.
  let u_bseq : BoundedSeq Y :=
    { seq := fun n => (O.eV.symm (w_seq n)).1
      bdd := ⟨‖O.eV.symm.toContinuousLinearMap‖, norm_nonneg O.eV.symm.toContinuousLinearMap, fun n => by
        calc ‖(O.eV.symm (w_seq n)).1‖
            ≤ ‖O.eV.symm.toContinuousLinearMap‖ * ‖w_seq n‖ := O.eV.symm.toContinuousLinearMap.le_opNorm _
          _ = ‖O.eV.symm.toContinuousLinearMap‖ := by rw [hw_norm n, mul_one]⟩ }
  have hS_hat_y : S_hat y_hat = BanachUltrapower.mk u_bseq := by
    change BanachUltrapower.ultraCLM (𝒰 := 𝒰) S_seq hS_bdd (BanachUltrapower.mk y_bseq) = _
    rw [BanachUltrapower.ultraCLM_mk]
    congr 1; ext n; exact hS_y n
  let u_hat : O_hat.HV := O_hat.projV hd1_hat (BanachUltrapower.mk u_bseq)
  have hd1_u_hat : d1F YU y_hat (BanachUltrapower.mk u_bseq) = 0 := by
    have h := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 y_bseq (fun _ => hy) u_bseq).1
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => ((O.eV.symm (w_seq n)).2).symm)
  have hu_hat_val : (O_hat.eV.symm u_hat).1 = BanachUltrapower.mk u_bseq := by
    have h := O_hat.coe_symm_projV hd1_hat (BanachUltrapower.mk u_bseq)
    rw [hd1_u_hat, zero_smul, sub_zero] at h; exact h
  have hu_hat_norm : ‖u_hat‖ = 1 := by
    have h2 := tendsto_d2F_ultrapower hΛ hLT hLTAnalytic 𝒰 y_bseq (fun _ => hy) u_bseq u_bseq
    have hconst : Tendsto (fun n => d2F Y y (u_bseq.seq n) (u_bseq.seq n)) (𝒰 : Filter ℕ) (𝓝 1) := by
      refine tendsto_const_nhds.congr fun n => ?_
      have h := O.inner_eV (O.eV.symm (w_seq n)) (O.eV.symm (w_seq n))
      rw [O.eV.apply_symm_apply, real_inner_self_eq_norm_sq, hw_norm n, one_pow] at h
      exact h
    have heq : d2F YU y_hat (BanachUltrapower.mk u_bseq) (BanachUltrapower.mk u_bseq) = 1 :=
      tendsto_nhds_unique h2 hconst
    have hin := O_hat.inner_eV (O_hat.eV.symm u_hat) (O_hat.eV.symm u_hat)
    rw [O_hat.eV.apply_symm_apply, real_inner_self_eq_norm_sq, hu_hat_val, heq] at hin
    nlinarith [norm_nonneg u_hat]
  have hu_hat_cubic : ⟪O_hat.C u_hat u_hat, u_hat⟫_ℝ = M := by
    have h3 := tendsto_d3F_ultrapower hΛ hLT hLTAnalytic 𝒰 y_bseq (fun _ => hy) u_bseq u_bseq u_bseq
    have hlim : Tendsto (fun n => d3F Y y (u_bseq.seq n) (u_bseq.seq n) (u_bseq.seq n))
        (𝒰 : Filter ℕ) (𝓝 M) := by
      have hle_atTop : Tendsto (fun n : ℕ => ⟪O.C (w_seq n) (w_seq n), w_seq n⟫_ℝ) atTop (𝓝 M) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun n : ℕ => M - 1 / ((n : ℝ) + 1)) (h := fun _ => M) ?_ tendsto_const_nhds
          (fun n => (hw_val n).le) (fun n => hM_le (w_seq n) (hw_norm n))
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub hinv
      refine (hle_atTop.mono_left h𝒰).congr fun n => ?_
      have h := O.inner_C (w_seq n) (w_seq n) (w_seq n)
      exact h
    have heq := tendsto_nhds_unique h3 hlim
    have hc := O_hat.inner_C u_hat u_hat u_hat
    rw [hu_hat_val, heq] at hc
    exact hc
  -- Every unit `w : O_hat.HV` satisfies `⟪O_hat.C w w, w⟫_ℝ ≤ M`!
  have hM_max_hat : ∀ w : O_hat.HV, ‖w‖ = 1 → ⟪O_hat.C w w, w⟫_ℝ ≤ M := by
    intro w hw1
    obtain ⟨a, ha⟩ : ∃ a : BoundedSeq Y, BanachUltrapower.mk a = (O_hat.eV.symm w).1 :=
      Quotient.exists_rep (O_hat.eV.symm w).1
    let v_seq : BoundedSeq Y :=
      { seq := fun n => a.seq n - d1F Y y (a.seq n) • y
        bdd := by
          obtain ⟨Ca, hCa0, hCa⟩ := a.bdd
          refine ⟨Ca + ‖d1F Y y‖ * Ca, by positivity, fun n => ?_⟩
          calc ‖a.seq n - d1F Y y (a.seq n) • y‖
              ≤ ‖a.seq n‖ + ‖d1F Y y (a.seq n) • y‖ := norm_sub_le _ _
            _ ≤ Ca + ‖d1F Y y‖ * Ca := by
                gcongr
                · exact hCa n
                · rw [norm_smul, hy, mul_one, Real.norm_eq_abs]
                  exact ((d1F Y y).le_opNorm (a.seq n)).trans
                    (mul_le_mul_of_nonneg_left (hCa n) (norm_nonneg _)) }
    have hv_d1 : ∀ n, d1F Y y (v_seq.seq n) = 0 := fun n => by
      simp [v_seq, map_sub, map_smul, hd1]
    have hv_eq_a : (BanachUltrapower.mk v_seq : YU) = BanachUltrapower.mk a := by
      have hd1_a : Tendsto (fun n => d1F Y y (a.seq n)) (𝒰 : Filter ℕ) (𝓝 0) := by
        have h := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 y_bseq (fun _ => hy) a).1
        rw [ha] at h
        change Tendsto (fun n => d1F Y y (a.seq n)) (𝒰 : Filter ℕ) (𝓝 (d1F YU y_hat (O_hat.eV.symm w).1)) at h
        have hw0 : d1F YU y_hat (O_hat.eV.symm w).1 = 0 := (O_hat.eV.symm w).2
        rwa [hw0] at h
      have hdiff0 : Tendsto (fun n => ‖v_seq.seq n - a.seq n‖) (𝒰 : Filter ℕ) (𝓝 0) := by
        have habs : Tendsto (fun n => |d1F Y y (a.seq n)|) (𝒰 : Filter ℕ) (𝓝 0) := by
          simpa only [abs_zero] using hd1_a.abs
        refine habs.congr fun n => ?_
        have : v_seq.seq n - a.seq n = -(d1F Y y (a.seq n) • y) := by simp [v_seq]
        rw [this, norm_neg, norm_smul, hy, mul_one, Real.norm_eq_abs]
      have hsub : (BanachUltrapower.mk v_seq : YU) - BanachUltrapower.mk a = 0 := by
        rw [← BanachUltrapower.mk_sub, ← norm_eq_zero]
        exact tendsto_nhds_unique (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (v_seq - a)) hdiff0
      exact sub_eq_zero.1 hsub
    have h2 := tendsto_d2F_ultrapower hΛ hLT hLTAnalytic 𝒰 y_bseq (fun _ => hy) v_seq v_seq
    have h3 := tendsto_d3F_ultrapower hΛ hLT hLTAnalytic 𝒰 y_bseq (fun _ => hy) v_seq v_seq v_seq
    rw [hv_eq_a, ha] at h2 h3
    have hd2_eq : d2F YU y_hat (O_hat.eV.symm w).1 (O_hat.eV.symm w).1 = 1 := by
      have h := O_hat.inner_eV (O_hat.eV.symm w) (O_hat.eV.symm w)
      rw [O_hat.eV.apply_symm_apply, real_inner_self_eq_norm_sq, hw1, one_pow] at h
      exact h.symm
    have hd3_eq : d3F YU y_hat (O_hat.eV.symm w).1 (O_hat.eV.symm w).1 (O_hat.eV.symm w).1 =
        ⟪O_hat.C w w, w⟫_ℝ := (O_hat.inner_C w w w).symm
    rw [hd2_eq] at h2; rw [hd3_eq] at h3
    have hle_n : ∀ n : ℕ, d3F Y y (v_seq.seq n) (v_seq.seq n) (v_seq.seq n) ≤
        M * (Real.sqrt (d2F Y y (v_seq.seq n) (v_seq.seq n))) ^ 3 := fun n => by
      let vn : O.HV := O.eV ⟨v_seq.seq n, hv_d1 n⟩
      have hnorm_vn : ‖vn‖ = Real.sqrt (d2F Y y (v_seq.seq n) (v_seq.seq n)) := by
        have h := O.inner_eV ⟨v_seq.seq n, hv_d1 n⟩ ⟨v_seq.seq n, hv_d1 n⟩
        rw [real_inner_self_eq_norm_sq] at h
        rw [← h, Real.sqrt_sq (norm_nonneg vn)]
      have hcub_vn : d3F Y y (v_seq.seq n) (v_seq.seq n) (v_seq.seq n) = ⟪O.C vn vn, vn⟫_ℝ := by
        have h := O.inner_C vn vn vn
        rw [O.eV.symm_apply_apply] at h; exact h.symm
      rw [hcub_vn, ← hnorm_vn]
      exact hM_hom vn
    have hrhs_lim : Tendsto (fun n => M * (Real.sqrt (d2F Y y (v_seq.seq n) (v_seq.seq n))) ^ 3)
        (𝒰 : Filter ℕ) (𝓝 M) := by
      have hsq : Tendsto (fun n => Real.sqrt (d2F Y y (v_seq.seq n) (v_seq.seq n)))
          (𝒰 : Filter ℕ) (𝓝 (Real.sqrt 1)) := (Real.continuous_sqrt.tendsto 1).comp h2
      simpa using (hsq.pow 3).const_mul M
    exact le_of_tendsto_of_tendsto h3 hrhs_lim (Eventually.of_forall hle_n)
  -- Also `O_hat.C e₁_hat w = 0` for all `w : O_hat.HV`!
  set e₁_hat : O_hat.HV := O_hat.projV hd1_hat (J_hat y_hat)
  set B₁_hat : O_hat.HV →L[ℝ] O_hat.HV := O_hat.skewPart hd1_hat J_hat
  obtain ⟨hd1_Jy_hat, he₁_hat_norm, hB₁_hat_skew, hB₁_hat_e₁, hC₁_hat_e₁, hJ_hat_sq_orth⟩ :=
    hpart1 hLTU hFU hJ_hat_skew hJ_hat_sq hy_hat hd1_hat O_hat
  have he₁_hat_val : (O_hat.eV.symm e₁_hat).1 = J_hat y_hat := by
    have h := O_hat.coe_symm_projV hd1_hat (J_hat y_hat)
    rw [hd1_Jy_hat, zero_smul, sub_zero] at h; exact h
  have hC1_hat_zero : ∀ w : O_hat.HV, ⟪e₁_hat, w⟫_ℝ = 0 → O_hat.C e₁_hat w = 0 := by
    intro w _
    apply ext_inner_right ℝ; intro w'
    rw [inner_zero_left]
    obtain ⟨a, ha⟩ : ∃ a : BoundedSeq Y, BanachUltrapower.mk a = (O_hat.eV.symm w).1 :=
      Quotient.exists_rep _
    obtain ⟨b, hb⟩ : ∃ b : BoundedSeq Y, BanachUltrapower.mk b = (O_hat.eV.symm w').1 :=
      Quotient.exists_rep _
    let va : BoundedSeq Y :=
      { seq := fun n => a.seq n - d1F Y y (a.seq n) • y
        bdd := by
          obtain ⟨Ca, hCa0, hCa⟩ := a.bdd
          refine ⟨Ca + ‖d1F Y y‖ * Ca, by positivity, fun n => ?_⟩
          calc ‖a.seq n - d1F Y y (a.seq n) • y‖ ≤ ‖a.seq n‖ + ‖d1F Y y (a.seq n) • y‖ := norm_sub_le _ _
            _ ≤ Ca + ‖d1F Y y‖ * Ca := by
                gcongr
                · exact hCa n
                · rw [norm_smul, hy, mul_one, Real.norm_eq_abs]
                  exact ((d1F Y y).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCa n) (norm_nonneg _)) }
    let vb : BoundedSeq Y :=
      { seq := fun n => b.seq n - d1F Y y (b.seq n) • y
        bdd := by
          obtain ⟨Cb, hCb0, hCb⟩ := b.bdd
          refine ⟨Cb + ‖d1F Y y‖ * Cb, by positivity, fun n => ?_⟩
          calc ‖b.seq n - d1F Y y (b.seq n) • y‖ ≤ ‖b.seq n‖ + ‖d1F Y y (b.seq n) • y‖ := norm_sub_le _ _
            _ ≤ Cb + ‖d1F Y y‖ * Cb := by
                gcongr
                · exact hCb n
                · rw [norm_smul, hy, mul_one, Real.norm_eq_abs]
                  exact ((d1F Y y).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCb n) (norm_nonneg _)) }
    have hva_eq : (BanachUltrapower.mk va : YU) = BanachUltrapower.mk a := by
      have hd1_a : Tendsto (fun n => d1F Y y (a.seq n)) (𝒰 : Filter ℕ) (𝓝 0) := by
        have h := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 y_bseq (fun _ => hy) a).1
        rw [ha] at h
        change Tendsto (fun n => d1F Y y (a.seq n)) (𝒰 : Filter ℕ) (𝓝 (d1F YU y_hat (O_hat.eV.symm w).1)) at h
        have hw0 : d1F YU y_hat (O_hat.eV.symm w).1 = 0 := (O_hat.eV.symm w).2
        rwa [hw0] at h
      have hdiff0 : Tendsto (fun n => ‖(va - a).seq n‖) (𝒰 : Filter ℕ) (𝓝 0) := by
        have habs : Tendsto (fun n => |d1F Y y (a.seq n)|) (𝒰 : Filter ℕ) (𝓝 0) := by
          simpa only [abs_zero] using hd1_a.abs
        refine habs.congr fun n => ?_
        change |d1F Y y (a.seq n)| = ‖va.seq n - a.seq n‖
        have : va.seq n - a.seq n = -(d1F Y y (a.seq n) • y) := by simp [va]
        rw [this, norm_neg, norm_smul, hy, mul_one, Real.norm_eq_abs]
      have hsub : (BanachUltrapower.mk va : YU) - BanachUltrapower.mk a = 0 := by
        rw [← BanachUltrapower.mk_sub, ← norm_eq_zero]
        exact tendsto_nhds_unique (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (va - a)) hdiff0
      exact sub_eq_zero.1 hsub
    have hvb_eq : (BanachUltrapower.mk vb : YU) = BanachUltrapower.mk b := by
      have hd1_b : Tendsto (fun n => d1F Y y (b.seq n)) (𝒰 : Filter ℕ) (𝓝 0) := by
        have h := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 y_bseq (fun _ => hy) b).1
        rw [hb] at h
        change Tendsto (fun n => d1F Y y (b.seq n)) (𝒰 : Filter ℕ) (𝓝 (d1F YU y_hat (O_hat.eV.symm w').1)) at h
        have hw'0 : d1F YU y_hat (O_hat.eV.symm w').1 = 0 := (O_hat.eV.symm w').2
        rwa [hw'0] at h
      have hdiff0 : Tendsto (fun n => ‖(vb - b).seq n‖) (𝒰 : Filter ℕ) (𝓝 0) := by
        have habs : Tendsto (fun n => |d1F Y y (b.seq n)|) (𝒰 : Filter ℕ) (𝓝 0) := by
          simpa only [abs_zero] using hd1_b.abs
        refine habs.congr fun n => ?_
        change |d1F Y y (b.seq n)| = ‖vb.seq n - b.seq n‖
        have : vb.seq n - b.seq n = -(d1F Y y (b.seq n) • y) := by simp [vb]
        rw [this, norm_neg, norm_smul, hy, mul_one, Real.norm_eq_abs]
      have hsub : (BanachUltrapower.mk vb : YU) - BanachUltrapower.mk b = 0 := by
        rw [← BanachUltrapower.mk_sub, ← norm_eq_zero]
        exact tendsto_nhds_unique (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (vb - b)) hdiff0
      exact sub_eq_zero.1 hsub
    let Jy_bseq : BoundedSeq Y := ⟨fun _ => J y, ‖J y‖, norm_nonneg _, fun _ => le_rfl⟩
    have hJy_eq : (BanachUltrapower.mk Jy_bseq : YU) = J_hat y_hat := by
      change BanachUltrapower.mk Jy_bseq = BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => J) hJ_bdd (BanachUltrapower.mk y_bseq)
      rw [BanachUltrapower.ultraCLM_mk]
    have h3 := tendsto_d3F_ultrapower hΛ hLT hLTAnalytic 𝒰 y_bseq (fun _ => hy) Jy_bseq va vb
    rw [hJy_eq, hva_eq, hvb_eq, ha, hb, ← he₁_hat_val] at h3
    have hconst0 : Tendsto (fun n => d3F Y y (Jy_bseq.seq n) (va.seq n) (vb.seq n))
        (𝒰 : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.congr fun n =>
        (hd3_Jy (va.seq n) (vb.seq n) (by simp [va, map_sub, map_smul, hd1])
          (by simp [vb, map_sub, map_smul, hd1])).symm
    have h0 := tendsto_nhds_unique h3 hconst0
    exact (O_hat.inner_C e₁_hat w w').trans h0
  -- Verify the commutator-block identity for `S_hat` and `J_hat` and invoke `p15_non_hermitian_law`!
  set Bu_hat : O_hat.HV →L[ℝ] O_hat.HV := O_hat.skewPart hd1_hat S_hat
  have hBu_skew : Bu_hat† = -Bu_hat :=
    O_hat.skewPart_isSkewAdjoint hLTU hFU hy_hat0 hd1_hat hS_hat_skew
  have hblock_comm : opBracket (Bu_hat - (1 / 2 : ℝ) • O_hat.C u_hat)
      (B₁_hat - (1 / 2 : ℝ) • O_hat.C e₁_hat) + curvatureR u_hat e₁_hat = 0 := by
    have hu_eq : O_hat.projV hd1_hat (S_hat y_hat) = u_hat := by rw [hS_hat_y]
    have hA_Su : O_hat.blockA hd1_hat S_hat = Bu_hat - (1 / 2 : ℝ) • O_hat.C u_hat := by
      rw [O_hat.blockA_eq_skewPart_sub hd1_hat S_hat, hu_eq]
    have hA_J : O_hat.blockA hd1_hat J_hat = B₁_hat - (1 / 2 : ℝ) • O_hat.C e₁_hat :=
      O_hat.blockA_eq_skewPart_sub hd1_hat J_hat
    rw [← hA_Su, ← hA_J]
    ext w
    have h0 : O_hat.projV hd1_hat (opBracket S_hat J_hat (O_hat.eV.symm w).1) = 0 := by
      rw [hS_hat_comm]; simp
    have hterm : ∀ {T₁ T₂ : YU →L[ℝ] YU} (_ : IsExpSkewHermitian T₁) (hT₂ : IsExpSkewHermitian T₂),
        O_hat.projV hd1_hat (T₁ (T₂ (O_hat.eV.symm w).1)) =
          (-⟪O_hat.projV hd1_hat (T₂ y_hat), w⟫_ℝ) • O_hat.projV hd1_hat (T₁ y_hat) +
            O_hat.blockA hd1_hat T₁ (O_hat.blockA hd1_hat T₂ w) := fun _ hT₂ => by
      rw [O_hat.apply_skew_decomp hLTU hFU hy_hat0 hd1_hat hT₂ w, map_add, map_smul,
        map_add, map_smul]
      rfl
    have h1 := hterm hS_hat_skew hJ_hat_skew
    have h2 := hterm hJ_hat_skew hS_hat_skew
    have hsub : O_hat.projV hd1_hat (opBracket S_hat J_hat (O_hat.eV.symm w).1) =
        O_hat.projV hd1_hat (S_hat (J_hat (O_hat.eV.symm w).1)) -
        O_hat.projV hd1_hat (J_hat (S_hat (O_hat.eV.symm w).1)) := by
      change O_hat.projV hd1_hat (S_hat (J_hat _) - J_hat (S_hat _)) = _; rw [map_sub]
    rw [hsub, h1, h2, hu_eq] at h0
    change (O_hat.blockA hd1_hat S_hat (O_hat.blockA hd1_hat J_hat w) -
      O_hat.blockA hd1_hat J_hat (O_hat.blockA hd1_hat S_hat w)) +
      (⟪u_hat, w⟫_ℝ • e₁_hat - ⟪e₁_hat, w⟫_ℝ • u_hat) = 0
    rw [← h0]; simp only [neg_smul]; abel
  exact (p15_non_hermitian_law O_hat.C O_hat.hC e₁_hat he₁_hat_norm B₁_hat hB₁_hat_skew
    hB₁_hat_e₁ hC₁_hat_e₁ hJ_hat_sq_orth).2.2.2 u_hat M Bu_hat hu_hat_norm hM_pos hu_hat_cubic
    hM_max_hat hBu_skew (fun _ => hblock_comm) hC1_hat_zero

end NonHermitianLawB2

/-! ## Section 3: Theorem B4 Part A (No Nontrivial Hermitian Projections) -/

section HermitianProjKillB4A

/-- Exponential formula for a commuting idempotent-complex-structure product `J * P`:
`exp(t • (J * P)) = (1 - P) + cos t • P + sin t • (J * P)`. -/
theorem exp_smul_idem_skew {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    {J P : U →L[ℝ] U} (hJ_sq : J * J = -1) (hP_idem : P * P = P)
    (hPJ : opBracket P J = 0) (t : ℝ) :
    NormedSpace.exp (t • (J * P)) =
      ((1 : U →L[ℝ] U) - P) + Real.cos t • P + Real.sin t • (J * P) := by
  have hcomm : P * J = J * P := sub_eq_zero.1 hPJ
  have hJP_sq : (J * P) * (J * P) = -P := by
    calc (J * P) * (J * P) = J * (P * J) * P := by simp [mul_assoc]
      _ = J * (J * P) * P := by rw [hcomm]
      _ = (J * J) * (P * P) := by simp [mul_assoc]
      _ = (-1) * P := by rw [hJ_sq, hP_idem]
      _ = -P := by simp
  have hQ_JP : ((1 : U →L[ℝ] U) - P) * (J * P) = 0 := by
    rw [sub_mul, one_mul, ← mul_assoc, hcomm, mul_assoc, hP_idem, sub_self]
  have hP_JP : P * (J * P) = J * P := by
    rw [← mul_assoc, hcomm, mul_assoc, hP_idem]
  set A : U →L[ℝ] U := J * P
  let φ : ℝ → U →L[ℝ] U := fun s =>
    (((1 : U →L[ℝ] U) - P) + Real.cos s • P + Real.sin s • A) * NormedSpace.exp ((-s) • A)
  have hderiv : ∀ s : ℝ, HasDerivAt φ 0 s := fun s => by
    have hf : HasDerivAt (fun r : ℝ => ((1 : U →L[ℝ] U) - P) + Real.cos r • P + Real.sin r • A)
        ((-Real.sin s) • P + Real.cos s • A) s := by
      have h1 : HasDerivAt (fun r : ℝ => Real.cos r • P) ((-Real.sin s) • P) s :=
        (Real.hasDerivAt_cos s).smul_const P
      have h2 : HasDerivAt (fun r : ℝ => Real.sin r • A) (Real.cos s • A) s :=
        (Real.hasDerivAt_sin s).smul_const A
      convert ((hasDerivAt_const s ((1 : U →L[ℝ] U) - P)).add h1).add h2 using 1
      rw [zero_add]
    have hg : HasDerivAt (fun r : ℝ => NormedSpace.exp ((-r) • A))
        (-(A * NormedSpace.exp ((-s) • A))) s := by
      have h0 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • (-A))) (-A) 0 :=
        hasDerivAt_exp_smul_zero (-A)
      have hshift : (fun r : ℝ => NormedSpace.exp ((-r) • A)) =
          fun r => NormedSpace.exp ((r - s) • (-A)) * NormedSpace.exp ((-s) • A) := by
        funext r
        rw [← exp_add_of_commute_clm (by
          rw [smul_neg, ← neg_smul]
          exact ((Commute.refl A).smul_left (-(r - s))).smul_right (-s))]
        congr 1; simp only [smul_neg, ← neg_smul, ← add_smul]; congr 1; ring
      rw [hshift]
      have hc : HasDerivAt (fun r : ℝ => NormedSpace.exp ((r - s) • (-A))) ((1 : ℝ) • (-A)) s :=
        h0.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
      rw [one_smul] at hc
      simpa [neg_mul] using hc.mul_const (NormedSpace.exp ((-s) • A))
    have hprod := hf.mul hg
    convert hprod using 1
    have hzero :
        ((-Real.sin s) • P + Real.cos s • A) * NormedSpace.exp ((-s) • A) +
        (((1 : U →L[ℝ] U) - P) + Real.cos s • P + Real.sin s • A) *
          (-(A * NormedSpace.exp ((-s) • A))) = 0 := by
      have hmulA : (((1 : U →L[ℝ] U) - P) + Real.cos s • P + Real.sin s • A) * A =
          Real.cos s • A - Real.sin s • P := by
        rw [add_mul, add_mul, hQ_JP, zero_add, smul_mul_assoc, hP_JP, smul_mul_assoc, hJP_sq,
          smul_neg, ← sub_eq_add_neg]
      rw [mul_neg, ← mul_assoc, hmulA, ← sub_eq_add_neg, ← sub_mul]
      have : (-Real.sin s) • P + Real.cos s • A - (Real.cos s • A - Real.sin s • P) = 0 := by
        simp only [neg_smul]; abel
      rw [this, zero_mul]
    exact hzero.symm
  have hconst : φ t = φ 0 := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  have hφ0 : φ 0 = 1 := by
    simp only [φ, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, neg_zero,
      NormedSpace.exp_zero, mul_one, sub_add_cancel]
  rw [hφ0] at hconst
  have hmul := congrArg (fun X : U →L[ℝ] U => X * NormedSpace.exp (t • A)) hconst
  simp only [φ, one_mul, mul_assoc] at hmul
  rw [← exp_add_of_commute_clm ((Commute.refl A).smul_left (-t) |>.smul_right t),
    ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero, mul_one] at hmul
  exact hmul.symm

private theorem exp_intertwine_clm
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ι : X →L[ℝ] Y) {T : X →L[ℝ] X} {S : Y →L[ℝ] Y}
    (hact : ∀ x : X, ι (T x) = S (ι x)) (x : X) :
    ι (NormedSpace.exp T x) = NormedSpace.exp S (ι x) := by
  have hpow : ∀ n : ℕ, ι ((T ^ n) x) = (S ^ n) (ι x) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hact, ih]
  have hHas1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T).map
    (ContinuousLinearMap.apply ℝ X x).toAddMonoidHom
    (ContinuousLinearMap.apply ℝ X x).continuous).map
    ι.toAddMonoidHom ι.continuous
  have hHas2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) S).map
    (ContinuousLinearMap.apply ℝ Y (ι x)).toAddMonoidHom
    (ContinuousLinearMap.apply ℝ Y (ι x)).continuous
  refine hHas1.unique (hHas2.congr_fun fun n => ?_)
  change ι (((n.factorial : ℝ)⁻¹ • (T ^ n)) x) = ((n.factorial : ℝ)⁻¹ • (S ^ n)) (ι x)
  rw [smul_apply, smul_apply, map_smul, hpow n]

private theorem isExpSkewHermitian_of_intertwine
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ι : X →ₗᵢ[ℝ] Y) {T : X →L[ℝ] X} {S : Y →L[ℝ] Y}
    (hS : IsExpSkewHermitian S) (hact : ∀ x : X, ι (T x) = S (ι x)) :
    IsExpSkewHermitian T := fun t x => by
  rw [← ι.norm_map, ← ι.norm_map]
  have h := exp_intertwine_clm ι.toContinuousLinearMap (T := t • T) (S := t • S)
    (fun y => by simp [hact]) x
  change ‖ι.toContinuousLinearMap (NormedSpace.exp (t • T) x)‖ = ‖ι x‖
  rw [h]; exact hS t (ι x)

/-- Reusable package: for any nontrivial isometric involution `g` on an infinite-dimensional
non-Euclidean `Λ`-LT space `Y`, BOTH eigenspaces `invPosSubspace g` and `invNegSubspace g` are
infinite-dimensional, strictly non-Euclidean, and `Λ'`-LT for some `1 ≤ Λ'`. -/
theorem involution_eigenspace_lt_nonEuc {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (hInf : ¬ Module.Finite ℝ Y)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive Y Λ)
    (hNonEuc : ¬ IsIsometricToHilbert ℝ Y)
    (g : Y ≃ₗᵢ[ℝ] Y) (hg2 : ∀ y, g (g y) = y)
    (hg_ne_id : g ≠ 1) (hg_ne_neg : (g : Y →L[ℝ] Y) ≠ -1)
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u}) :
    (¬ Module.Finite ℝ (invPosSubspace g) ∧ ¬ IsIsometricToHilbert ℝ (invPosSubspace g) ∧
      ∃ Λp : ℝ, 1 ≤ Λp ∧ IsLipschitzTransitive (invPosSubspace g) Λp) ∧
    (¬ Module.Finite ℝ (invNegSubspace g) ∧ ¬ IsIsometricToHilbert ℝ (invNegSubspace g) ∧
      ∃ Λm : ℝ, 1 ≤ Λm ∧ IsLipschitzTransitive (invNegSubspace g) Λm) := by
  have hdim : 1 < Module.rank ℝ Y := by
    by_contra hle; push Not at hle
    exact hInf (finite_of_rank_le_one hle)
  have : CompleteSpace (invPosSubspace g) := (isClosed_invPosSubspace g).completeSpace_coe
  have : CompleteSpace (invNegSubspace g) := (isClosed_invNegSubspace g).completeSpace_coe
  obtain ⟨hInfPos, hInfNeg⟩ := involution_eigenspaces_infinite hdim hΛ hLT hNonEuc g hg2
    hg_ne_id hg_ne_neg hUC hLTAnalytic hLumer hBCH hAuerbach
  have hNonEucPos : ¬ IsIsometricToHilbert ℝ (invPosSubspace g) := fun hH =>
    hNonEuc (euclidean_of_involution_euclidean_summand hdim hΛ hLT g hg2 hg_ne_id hg_ne_neg
      hUC hLTAnalytic hLumer hBCH hAuerbach hSpecProj (Or.inl hH))
  have hNonEucNeg : ¬ IsIsometricToHilbert ℝ (invNegSubspace g) := fun hH =>
    hNonEuc (euclidean_of_involution_euclidean_summand hdim hΛ hLT g hg2 hg_ne_id hg_ne_neg
      hUC hLTAnalytic hLumer hBCH hAuerbach hSpecProj (Or.inr hH))
  have hdimPos : 1 < Module.rank ℝ (invPosSubspace g) := by
    by_contra hle; push Not at hle; exact hInfPos (finite_of_rank_le_one hle)
  have hdimNeg : 1 < Module.rank ℝ (invNegSubspace g) := by
    by_contra hle; push Not at hle; exact hInfNeg (finite_of_rank_le_one hle)
  have hrange_pos : LinearMap.range (invProjPos g : Y →ₗ[ℝ] Y) = invPosSubspace g := by
    ext y; simp [invProjPos, mem_invPosSubspace_iff, LinearMap.mem_range]; constructor
    · rintro ⟨w, rfl⟩; simp only [map_smul, map_add, hg2]; rw [add_comm]
    · intro hy; refine ⟨y, ?_⟩; rw [hy, ← two_smul ℝ, smul_smul]; norm_num
  have hrange_neg : LinearMap.range (invProjNeg g : Y →ₗ[ℝ] Y) = invNegSubspace g := by
    ext y; simp [invProjNeg, mem_invNegSubspace_iff, LinearMap.mem_range]; constructor
    · rintro ⟨w, rfl⟩; simp only [map_smul, map_sub, hg2]; rw [← smul_neg, neg_sub]
    · intro hy; refine ⟨y, ?_⟩; rw [hy, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  have hLTPos : ∃ Λp : ℝ, 1 ≤ Λp ∧ IsLipschitzTransitive (invPosSubspace g) Λp := by
    obtain ⟨Λ', hΛ', hLT'⟩ := lt_range_of_norm_one_proj hΛ hLT (invProjPos_idem hg2)
      (norm_invProjPos_le g) (hrange_pos.symm ▸ hdimPos) hUC hLumer hBCH
    let eR : invPosSubspace g ≃ₗᵢ[ℝ] LinearMap.range (invProjPos g : Y →ₗ[ℝ] Y) :=
      { toFun := fun v => ⟨v.1, hrange_pos.symm ▸ v.2⟩
        invFun := fun v => ⟨v.1, hrange_pos ▸ v.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, norm_map' := fun _ => rfl }
    refine ⟨Λ', hΛ', fun x y hx hy => ?_⟩
    obtain ⟨T, hTx, hTn⟩ := hLT' (eR x) (eR y) hx hy
    refine ⟨eR.trans (T.trans eR.symm), by ext; exact congrArg (fun v => v.1) hTx, ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    change ‖(T (eR z)).1 - z.1‖ ≤ Λ' * ‖x - y‖ * ‖z‖
    have h1 := ((T : LinearMap.range (invProjPos g : Y →ₗ[ℝ] Y) →L[ℝ]
      LinearMap.range (invProjPos g : Y →ₗ[ℝ] Y)) - 1).le_opNorm (eR z)
    exact h1.trans (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
  have hLTNeg : ∃ Λm : ℝ, 1 ≤ Λm ∧ IsLipschitzTransitive (invNegSubspace g) Λm := by
    obtain ⟨Λ', hΛ', hLT'⟩ := lt_range_of_norm_one_proj hΛ hLT (invProjNeg_idem hg2)
      (norm_invProjNeg_le g) (hrange_neg.symm ▸ hdimNeg) hUC hLumer hBCH
    let eR : invNegSubspace g ≃ₗᵢ[ℝ] LinearMap.range (invProjNeg g : Y →ₗ[ℝ] Y) :=
      { toFun := fun v => ⟨v.1, hrange_neg.symm ▸ v.2⟩
        invFun := fun v => ⟨v.1, hrange_neg ▸ v.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, norm_map' := fun _ => rfl }
    refine ⟨Λ', hΛ', fun x y hx hy => ?_⟩
    obtain ⟨T, hTx, hTn⟩ := hLT' (eR x) (eR y) hx hy
    refine ⟨eR.trans (T.trans eR.symm), by ext; exact congrArg (fun v => v.1) hTx, ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    change ‖(T (eR z)).1 - z.1‖ ≤ Λ' * ‖x - y‖ * ‖z‖
    have h1 := ((T : LinearMap.range (invProjNeg g : Y →ₗ[ℝ] Y) →L[ℝ]
      LinearMap.range (invProjNeg g : Y →ₗ[ℝ] Y)) - 1).le_opNorm (eR z)
    exact h1.trans (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
  exact ⟨⟨hInfPos, hNonEucPos, hLTPos⟩, ⟨hInfNeg, hNonEucNeg, hLTNeg⟩⟩

/-- `g`-even averaging preserves `J`-commuting `Λ₀`-uniform infinitesimal transitivity onto
both eigenspaces `invPosSubspace g_inv` and `invNegSubspace g_inv`. -/
theorem uit_commuting_of_involution {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [CompleteSpace U] {J : U →L[ℝ] U}
    {g : Set (U →L[ℝ] U)} (hg_sub : g ⊆ ZSet U) (hg_comm : ∀ S ∈ g, opBracket S J = 0)
    {Λ₀ : ℝ} (hg_uit : IsUniformInfTransitive g Λ₀)
    (g_inv : U ≃ₗᵢ[ℝ] U) (hg2 : ∀ u, g_inv (g_inv u) = u)
    (hgJ : (g_inv : U →L[ℝ] U) * J = J * (g_inv : U →L[ℝ] U))
    (hLumer : LumerSkewHermitian.{u}) :
    let Jpos := invRestrictPos g_inv hg2 J
    let Jneg := invRestrictNeg g_inv hg2 J
    IsUniformInfTransitive {T : invPosSubspace g_inv →L[ℝ] invPosSubspace g_inv |
      IsExpSkewHermitian T ∧ opBracket T Jpos = 0} Λ₀ ∧
    IsUniformInfTransitive {T : invNegSubspace g_inv →L[ℝ] invNegSubspace g_inv |
      IsExpSkewHermitian T ∧ opBracket T Jneg = 0} Λ₀ := by
  intro Jpos Jneg
  have hZ_lie := isNormClosedLieSubalgebra_ZSet (E := U) hLumer
  have hpos_lift : ∀ (x : invPosSubspace g_inv) (f : StrongDual ℝ (invPosSubspace g_inv)),
      ‖x‖ = 1 → ‖f‖ ≤ 1 → f x = 1 → ∀ v : invPosSubspace g_inv, f v = 0 →
      ∃ T : invPosSubspace g_inv →L[ℝ] invPosSubspace g_inv,
        (IsExpSkewHermitian T ∧ opBracket T Jpos = 0) ∧ T x = v ∧ ‖T‖ ≤ Λ₀ * ‖v‖ := by
    intro x f hx hf hfx v hfv
    let PposCod : U →L[ℝ] invPosSubspace g_inv := (invProjPos g_inv).codRestrict (invPosSubspace g_inv)
      fun w => (mem_invPosSubspace_iff g_inv _).2 (by
        change g_inv ((1 / 2 : ℝ) • (w + g_inv w)) = (1 / 2 : ℝ) • (w + g_inv w)
        rw [map_smul, map_add, hg2, add_comm])
    let fU : StrongDual ℝ U := f.comp PposCod
    have hfU1 : ‖fU‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      rw [one_mul]
      calc ‖fU w‖ ≤ ‖f‖ * ‖invProjPos g_inv w‖ := f.le_opNorm _
        _ ≤ 1 * (‖invProjPos g_inv‖ * ‖w‖) :=
            mul_le_mul hf ((invProjPos g_inv).le_opNorm w) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * ‖w‖) := by gcongr; exact norm_invProjPos_le g_inv
        _ = ‖w‖ := by ring
    have hpx : invProjPos g_inv x.1 = x.1 := by
      have hx_eq : g_inv x.1 = x.1 := (mem_invPosSubspace_iff g_inv _).1 x.2
      change (1 / 2 : ℝ) • (x.1 + g_inv x.1) = x.1
      rw [hx_eq, ← two_smul ℝ, smul_smul]; norm_num
    have hpv : invProjPos g_inv v.1 = v.1 := by
      have hv_eq : g_inv v.1 = v.1 := (mem_invPosSubspace_iff g_inv _).1 v.2
      change (1 / 2 : ℝ) • (v.1 + g_inv v.1) = v.1
      rw [hv_eq, ← two_smul ℝ, smul_smul]; norm_num
    have hfUx : fU x.1 = 1 := by
      change f (PposCod x.1) = 1
      have : PposCod x.1 = x := Subtype.ext hpx
      rw [this]; exact hfx
    have hfUv : fU v.1 = 0 := by
      change f (PposCod v.1) = 0
      have : PposCod v.1 = v := Subtype.ext hpv
      rw [this]; exact hfv
    obtain ⟨S, hSg, hSx, hSn⟩ := hg_uit x.1 fU hx hfU1 hfUx v.1 hfUv
    have hS_skew : IsExpSkewHermitian S := hg_sub hSg
    have hS_comm : S * J = J * S := sub_eq_zero.1 (hg_comm S hSg)
    let gS : U →L[ℝ] U := (g_inv : U →L[ℝ] U) * S * (g_inv : U →L[ℝ] U)
    have hgS_skew : IsExpSkewHermitian gS := by
      have hsymm : g_inv.symm = g_inv := by ext u; exact g_inv.injective (by simp [hg2])
      simpa [gS, hsymm] using isExpSkewHermitian_conj g_inv hS_skew
    let S_even : U →L[ℝ] U := (1 / 2 : ℝ) • (S + gS)
    have hSe_skew : IsExpSkewHermitian S_even :=
      hZ_lie.2.2.2.1 (1 / 2) _ (hZ_lie.2.2.1 _ hS_skew _ hgS_skew)
    have hSe_g : (g_inv : U →L[ℝ] U) * S_even = S_even * (g_inv : U →L[ℝ] U) := by
      ext u
      change g_inv ((1 / 2 : ℝ) • (S u + g_inv (S (g_inv u)))) =
        (1 / 2 : ℝ) • (S (g_inv u) + g_inv (S (g_inv (g_inv u))))
      rw [map_smul, map_add, hg2, hg2, add_comm]
    have hSe_J : S_even * J = J * S_even := by
      have hgS_J : gS * J = J * gS := by
        ext u
        have h2 : g_inv (J u) = J (g_inv u) := DFunLike.congr_fun hgJ u
        have h3 : S (J (g_inv u)) = J (S (g_inv u)) := DFunLike.congr_fun hS_comm (g_inv u)
        have h4 : g_inv (J (S (g_inv u))) = J (g_inv (S (g_inv u))) := DFunLike.congr_fun hgJ (S (g_inv u))
        change g_inv (S (g_inv (J u))) = J (g_inv (S (g_inv u)))
        rw [h2, h3, h4]
      simp only [S_even, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hS_comm, hgS_J]
    let T : invPosSubspace g_inv →L[ℝ] invPosSubspace g_inv := invRestrictPos g_inv hg2 S_even
    have : CompleteSpace (invPosSubspace g_inv) := (isClosed_invPosSubspace g_inv).completeSpace_coe
    have hT_skew : IsExpSkewHermitian T :=
      isExpSkewHermitian_of_intertwine (invPosSubspace g_inv).subtypeₗᵢ hSe_skew
        (invRestrictPos_apply_of_comm hg2 hSe_g)
    have hT_comm : opBracket T Jpos = 0 := by
      apply sub_eq_zero.2; ext u
      change (invRestrictPos g_inv hg2 S_even (invRestrictPos g_inv hg2 J u)).1 =
        (invRestrictPos g_inv hg2 J (invRestrictPos g_inv hg2 S_even u)).1
      rw [invRestrictPos_apply_of_comm hg2 hSe_g, invRestrictPos_apply_of_comm hg2 hgJ,
        invRestrictPos_apply_of_comm hg2 hgJ, invRestrictPos_apply_of_comm hg2 hSe_g]
      exact DFunLike.congr_fun hSe_J u.1
    have hT_x : T x = v := by
      apply Subtype.ext
      rw [invRestrictPos_apply_of_comm hg2 hSe_g]
      have hx_g : g_inv x.1 = x.1 := (mem_invPosSubspace_iff g_inv _).1 x.2
      have hv_g : g_inv v.1 = v.1 := (mem_invPosSubspace_iff g_inv _).1 v.2
      change (1 / 2 : ℝ) • (S x.1 + g_inv (S (g_inv x.1))) = v.1
      rw [hx_g, hSx, hv_g, ← two_smul ℝ, smul_smul]; norm_num
    have hT_norm : ‖T‖ ≤ Λ₀ * ‖v‖ := by
      have hgS_norm : ‖gS‖ ≤ ‖S‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun w => ?_
        change ‖g_inv (S (g_inv w))‖ ≤ ‖S‖ * ‖w‖
        rw [g_inv.norm_map]; exact (S.le_opNorm _).trans (by rw [g_inv.norm_map])
      have hSe_norm : ‖S_even‖ ≤ ‖S‖ := by
        calc ‖S_even‖ = (1 / 2 : ℝ) * ‖S + gS‖ := by
              dsimp [S_even]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          _ ≤ (1 / 2 : ℝ) * (‖S‖ + ‖gS‖) := by gcongr; exact norm_add_le _ _
          _ ≤ (1 / 2 : ℝ) * (‖S‖ + ‖S‖) := by gcongr
          _ = ‖S‖ := by ring
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S_even) fun u => ?_).trans
        (hSe_norm.trans hSn)
      change ‖(invRestrictPos g_inv hg2 S_even u).1‖ ≤ ‖S_even‖ * ‖u.1‖
      rw [invRestrictPos_apply_of_comm hg2 hSe_g]
      exact S_even.le_opNorm u.1
    exact ⟨T, ⟨hT_skew, hT_comm⟩, hT_x, hT_norm⟩
  -- For `invNegSubspace g_inv`, apply the exact same proof with `-g_inv`!
  have hneg_lift : ∀ (x : invNegSubspace g_inv) (f : StrongDual ℝ (invNegSubspace g_inv)),
      ‖x‖ = 1 → ‖f‖ ≤ 1 → f x = 1 → ∀ v : invNegSubspace g_inv, f v = 0 →
      ∃ T : invNegSubspace g_inv →L[ℝ] invNegSubspace g_inv,
        (IsExpSkewHermitian T ∧ opBracket T Jneg = 0) ∧ T x = v ∧ ‖T‖ ≤ Λ₀ * ‖v‖ := by
    intro x f hx hf hfx v hfv
    let PnegCod : U →L[ℝ] invNegSubspace g_inv := (invProjNeg g_inv).codRestrict (invNegSubspace g_inv)
      fun w => (mem_invNegSubspace_iff g_inv _).2 (by
        change g_inv ((1 / 2 : ℝ) • (w - g_inv w)) = -((1 / 2 : ℝ) • (w - g_inv w))
        rw [map_smul, map_sub, hg2, ← smul_neg, neg_sub])
    let fU : StrongDual ℝ U := f.comp PnegCod
    have hfU1 : ‖fU‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      rw [one_mul]
      calc ‖fU w‖ ≤ ‖f‖ * ‖invProjNeg g_inv w‖ := f.le_opNorm _
        _ ≤ 1 * (‖invProjNeg g_inv‖ * ‖w‖) :=
            mul_le_mul hf ((invProjNeg g_inv).le_opNorm w) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (1 * ‖w‖) := by gcongr; exact norm_invProjNeg_le g_inv
        _ = ‖w‖ := by ring
    have hpx : invProjNeg g_inv x.1 = x.1 := by
      have hx_eq : g_inv x.1 = -x.1 := (mem_invNegSubspace_iff g_inv _).1 x.2
      change (1 / 2 : ℝ) • (x.1 - g_inv x.1) = x.1
      rw [hx_eq, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
    have hpv : invProjNeg g_inv v.1 = v.1 := by
      have hv_eq : g_inv v.1 = -v.1 := (mem_invNegSubspace_iff g_inv _).1 v.2
      change (1 / 2 : ℝ) • (v.1 - g_inv v.1) = v.1
      rw [hv_eq, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
    have hfUx : fU x.1 = 1 := by
      change f (PnegCod x.1) = 1
      have : PnegCod x.1 = x := Subtype.ext hpx
      rw [this]; exact hfx
    have hfUv : fU v.1 = 0 := by
      change f (PnegCod v.1) = 0
      have : PnegCod v.1 = v := Subtype.ext hpv
      rw [this]; exact hfv
    obtain ⟨S, hSg, hSx, hSn⟩ := hg_uit x.1 fU hx hfU1 hfUx v.1 hfUv
    have hS_skew : IsExpSkewHermitian S := hg_sub hSg
    have hS_comm : S * J = J * S := sub_eq_zero.1 (hg_comm S hSg)
    let gS : U →L[ℝ] U := (g_inv : U →L[ℝ] U) * S * (g_inv : U →L[ℝ] U)
    have hgS_skew : IsExpSkewHermitian gS := by
      have hsymm : g_inv.symm = g_inv := by ext u; exact g_inv.injective (by simp [hg2])
      simpa [gS, hsymm] using isExpSkewHermitian_conj g_inv hS_skew
    let S_even : U →L[ℝ] U := (1 / 2 : ℝ) • (S + gS)
    have hSe_skew : IsExpSkewHermitian S_even :=
      hZ_lie.2.2.2.1 (1 / 2) _ (hZ_lie.2.2.1 _ hS_skew _ hgS_skew)
    have hSe_g : (g_inv : U →L[ℝ] U) * S_even = S_even * (g_inv : U →L[ℝ] U) := by
      ext u
      change g_inv ((1 / 2 : ℝ) • (S u + g_inv (S (g_inv u)))) =
        (1 / 2 : ℝ) • (S (g_inv u) + g_inv (S (g_inv (g_inv u))))
      rw [map_smul, map_add, hg2, hg2, add_comm]
    have hSe_J : S_even * J = J * S_even := by
      have hgS_J : gS * J = J * gS := by
        ext u
        have h2 : g_inv (J u) = J (g_inv u) := DFunLike.congr_fun hgJ u
        have h3 : S (J (g_inv u)) = J (S (g_inv u)) := DFunLike.congr_fun hS_comm (g_inv u)
        have h4 : g_inv (J (S (g_inv u))) = J (g_inv (S (g_inv u))) := DFunLike.congr_fun hgJ (S (g_inv u))
        change g_inv (S (g_inv (J u))) = J (g_inv (S (g_inv u)))
        rw [h2, h3, h4]
      simp only [S_even, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hS_comm, hgS_J]
    let T : invNegSubspace g_inv →L[ℝ] invNegSubspace g_inv := invRestrictNeg g_inv hg2 S_even
    have : CompleteSpace (invNegSubspace g_inv) := (isClosed_invNegSubspace g_inv).completeSpace_coe
    have hT_skew : IsExpSkewHermitian T :=
      isExpSkewHermitian_of_intertwine (invNegSubspace g_inv).subtypeₗᵢ hSe_skew
        (invRestrictNeg_apply_of_comm hg2 hSe_g)
    have hT_comm : opBracket T Jneg = 0 := by
      apply sub_eq_zero.2; ext u
      change (invRestrictNeg g_inv hg2 S_even (invRestrictNeg g_inv hg2 J u)).1 =
        (invRestrictNeg g_inv hg2 J (invRestrictNeg g_inv hg2 S_even u)).1
      rw [invRestrictNeg_apply_of_comm hg2 hSe_g, invRestrictNeg_apply_of_comm hg2 hgJ,
        invRestrictNeg_apply_of_comm hg2 hgJ, invRestrictNeg_apply_of_comm hg2 hSe_g]
      exact DFunLike.congr_fun hSe_J u.1
    have hT_x : T x = v := by
      apply Subtype.ext
      rw [invRestrictNeg_apply_of_comm hg2 hSe_g]
      have hx_g : g_inv x.1 = -x.1 := (mem_invNegSubspace_iff g_inv _).1 x.2
      have hv_g : g_inv v.1 = -v.1 := (mem_invNegSubspace_iff g_inv _).1 v.2
      change (1 / 2 : ℝ) • (S x.1 + g_inv (S (g_inv x.1))) = v.1
      rw [hx_g, map_neg, hSx, map_neg, hv_g, neg_neg, ← two_smul ℝ, smul_smul]; norm_num
    have hT_norm : ‖T‖ ≤ Λ₀ * ‖v‖ := by
      have hgS_norm : ‖gS‖ ≤ ‖S‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun w => ?_
        change ‖g_inv (S (g_inv w))‖ ≤ ‖S‖ * ‖w‖
        rw [g_inv.norm_map]; exact (S.le_opNorm _).trans (by rw [g_inv.norm_map])
      have hSe_norm : ‖S_even‖ ≤ ‖S‖ := by
        calc ‖S_even‖ = (1 / 2 : ℝ) * ‖S + gS‖ := by
              dsimp [S_even]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          _ ≤ (1 / 2 : ℝ) * (‖S‖ + ‖gS‖) := by gcongr; exact norm_add_le _ _
          _ ≤ (1 / 2 : ℝ) * (‖S‖ + ‖S‖) := by gcongr
          _ = ‖S‖ := by ring
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S_even) fun u => ?_).trans
        (hSe_norm.trans hSn)
      change ‖(invRestrictNeg g_inv hg2 S_even u).1‖ ≤ ‖S_even‖ * ‖u.1‖
      rw [invRestrictNeg_apply_of_comm hg2 hSe_g]
      exact S_even.le_opNorm u.1
    exact ⟨T, ⟨hT_skew, hT_comm⟩, hT_x, hT_norm⟩
  exact ⟨hpos_lift, hneg_lift⟩

/-- Helper: every bounded operator `M` on a nontrivial complex Banach space has a point in the
topological frontier of its spectrum (`frontier (spectrum ℂ M)`). -/
theorem exists_mem_frontier_spectrum {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] (M : X →L[ℂ] X) :
    ∃ lam : ℂ, lam ∈ frontier (spectrum ℂ M) := by
  have hne : (spectrum ℂ M).Nonempty := spectrum.nonempty M
  obtain ⟨lam, hlam_mem, hlam_rad⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty hne
  refine ⟨lam, subset_closure hlam_mem, ?_⟩
  intro hint
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hmem : ((ε / 2 : ℝ) : ℂ) ∈ spectrum ℂ M := hball (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; linarith)
    exact hmem (spectrum.mem_resolventSet_of_spectralRadius_lt (by
      rw [← hlam_rad]; simp only [nnnorm_zero, ENNReal.coe_zero]
      exact ENNReal.coe_pos.2 (nnnorm_pos.2 (Complex.ofReal_ne_zero.2 (by positivity)))))
  · have hpos : 0 < ‖lam‖ := norm_pos_iff.2 hlam0
    set δ : ℝ := ε / (2 * ‖lam‖)
    have hδ : 0 < δ := by positivity
    set μ : ℂ := ((1 + δ : ℝ) : ℂ) * lam
    have hmem : μ ∈ spectrum ℂ M := hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : μ - lam = (δ : ℂ) * lam := by simp only [μ]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      have : δ * ‖lam‖ = ε / 2 := by dsimp [δ]; field_simp [hpos.ne']
      linarith)
    exact hmem (spectrum.mem_resolventSet_of_spectralRadius_lt (by
      rw [← hlam_rad]
      refine ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 ?_)
      show ‖lam‖ < ‖μ‖
      have hμ_norm : ‖μ‖ = (1 + δ) * ‖lam‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith))

private theorem jets_eq_of_isometry
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : E →ₗᵢ[ℝ] F)
    (hFE : ContDiffOn ℝ ⊤ (halfSq E) {z : E | z ≠ 0})
    (hFF : ContDiffOn ℝ ⊤ (halfSq F) {z : F | z ≠ 0})
    {x : E} (hx : x ≠ 0) :
    (∀ a : E, d1F E x a = d1F F (ι x) (ι a)) ∧
    (∀ a b : E, d2F E x a b = d2F F (ι x) (ι a) (ι b)) ∧
    (∀ a b c : E, d3F E x a b c = d3F F (ι x) (ι a) (ι b) (ι c)) := by
  have hhalf : halfSq E = halfSq F ∘ (ι : E → F) := by
    ext z; simp [halfSq, ι.norm_map]
  have hd1 : ∀ w : E, w ≠ 0 → ∀ a : E, d1F E w a = d1F F (ι w) (ι a) := fun w hw a => by
    have hιw : ι w ≠ 0 := fun h => hw (ι.injective (h.trans (map_zero ι).symm))
    have h1 := (hasFDerivAt_halfSq hFF hιw).comp w ι.toContinuousLinearMap.hasFDerivAt
    rw [← hhalf] at h1
    exact congrArg (fun L : E →L[ℝ] ℝ => L a) ((hasFDerivAt_halfSq hFE hw).unique h1)
  have hd2 : ∀ w : E, w ≠ 0 → ∀ a b : E, d2F E w a b = d2F F (ι w) (ι a) (ι b) := fun w hw a b => by
    have hιw : ι w ≠ 0 := fun h => hw (ι.injective (h.trans (map_zero ι).symm))
    let evbE : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
    let evbF : (F →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (ι b)
    have h1 := evbE.hasFDerivAt.comp w (hasFDerivAt_d1F hFE hw)
    have h2 := (evbF.hasFDerivAt.comp (ι w) (hasFDerivAt_d1F hFF hιw)).comp w
      ι.toContinuousLinearMap.hasFDerivAt
    have hev : (evbE ∘ d1F E) =ᶠ[𝓝 w] ((evbF ∘ d1F F) ∘ ι.toContinuousLinearMap) := by
      filter_upwards [isOpen_ne.mem_nhds hw] with z hz; exact hd1 z hz b
    exact congrArg (fun L : E →L[ℝ] ℝ => L a) ((h1.congr_of_eventuallyEq hev.symm).unique h2)
  have hd3 : ∀ a b c : E, d3F E x a b c = d3F F (ι x) (ι a) (ι b) (ι c) := fun a b c => by
    have hιx : ι x ≠ 0 := fun h => hx (ι.injective (h.trans (map_zero ι).symm))
    let evbcE : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ c).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) b)
    let evbcF : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (ι c)).comp (ContinuousLinearMap.apply ℝ (F →L[ℝ] ℝ) (ι b))
    have h1 := evbcE.hasFDerivAt.comp x (hasFDerivAt_d2F hFE hx)
    have h2 := (evbcF.hasFDerivAt.comp (ι x) (hasFDerivAt_d2F hFF hιx)).comp x
      ι.toContinuousLinearMap.hasFDerivAt
    have hev : (evbcE ∘ d2F E) =ᶠ[𝓝 x] ((evbcF ∘ d2F F) ∘ ι.toContinuousLinearMap) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with z hz; exact hd2 z hz b c
    exact congrArg (fun L : E →L[ℝ] ℝ => L a) ((h1.congr_of_eventuallyEq hev.symm).unique h2)
  exact ⟨hd1 x hx, hd2 x hx, hd3⟩

set_option maxHeartbeats 1600000 in
/-- **Theorem B4 Part A (No Nontrivial Hermitian Projections).**
Let `U` be an infinite-dimensional real `Λ`-LT Banach space (`1 ≤ Λ`) equipped with an isometric
complex structure `J ∈ Z(U)` (`J² = -1`) commuting with a norm-closed real Lie subalgebra
`g ⊆ Z(U)` acting `Λ₀`-uniformly infinitesimally transitively on `S_U`. If `U` admits a nontrivial
Hermitian projection `Ppos` (`Ppos² = Ppos`, `Ppos ≠ 0`, `Ppos ≠ 1`, `[Ppos, J] = 0`,
`J * Ppos ∈ Z(U)`), then `U` is isometric to a Hilbert space. -/
theorem isIsometricToHilbert_of_hermitian_proj
    {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (hInf : ¬ Module.Finite ℝ U)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive U Λ)
    {J : U →L[ℝ] U} (hJ_skew : IsExpSkewHermitian J) (hJ_sq : J * J = -1)
    {g : Set (U →L[ℝ] U)} (_hg_lie : IsNormClosedLieSubalgebra g)
    (hg_sub : g ⊆ ZSet U) (hg_comm : ∀ S ∈ g, opBracket S J = 0)
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀) (hg_uit : IsUniformInfTransitive g Λ₀)
    {Ppos : U →L[ℝ] U} (hP_idem : Ppos * Ppos = Ppos)
    (hP_ne0 : Ppos ≠ 0) (hP_ne1 : Ppos ≠ 1)
    (hP_comm : opBracket Ppos J = 0)
    (hJP_skew : IsExpSkewHermitian (J * Ppos))
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u}) :
    IsIsometricToHilbert ℝ U := by
  by_contra hNonEuc
  have hZ_lie := isNormClosedLieSubalgebra_ZSet (E := U) hLumer
  have : UniformConvexSpace U := uniformConvexSpace_of_lt hΛ hLT hUC
  have hF : ContDiffOn ℝ ⊤ (halfSq U) {y : U | y ≠ 0} := contDiffOn_halfSq hΛ hLT hLTAnalytic
  set Pneg : U →L[ℝ] U := (1 : U →L[ℝ] U) - Ppos
  have hPneg_idem : Pneg * Pneg = Pneg := by
    simp only [Pneg, sub_mul, mul_sub, one_mul, mul_one, hP_idem, sub_self, sub_zero]
  have hPneg_comm : opBracket Pneg J = 0 := by
    change ((1 : U →L[ℝ] U) - Ppos) * J - J * ((1 : U →L[ℝ] U) - Ppos) = 0
    rw [sub_mul, mul_sub, one_mul, mul_one]
    have hPJ : Ppos * J = J * Ppos := sub_eq_zero.1 hP_comm
    rw [hPJ]; abel
  have hJPneg_eq : J * Pneg = J - J * Ppos := by
    simp only [Pneg, mul_sub, mul_one]
  have hJPneg_skew : IsExpSkewHermitian (J * Pneg) := by
    rw [hJPneg_eq, sub_eq_add_neg]
    exact hZ_lie.2.2.1 J hJ_skew (-(J * Ppos)) (by
      simpa using hZ_lie.2.2.2.1 (-1 : ℝ) (J * Ppos) hJP_skew)
  -- Build the nontrivial isometric involution `g_inv := exp(π (J * Pneg)) = Ppos - Pneg`.
  let g_inv : U ≃ₗᵢ[ℝ] U := expIso (isExpSkewHermitian_smul Real.pi hJPneg_skew)
  have hg_formula : (g_inv : U →L[ℝ] U) = Ppos - Pneg := by
    change NormedSpace.exp (Real.pi • (J * Pneg)) = Ppos - Pneg
    rw [exp_smul_idem_skew hJ_sq hPneg_idem hPneg_comm Real.pi, Real.cos_pi, Real.sin_pi]
    have h1Pneg : (1 : U →L[ℝ] U) - Pneg = Ppos := by simp [Pneg]
    rw [h1Pneg, neg_one_smul, zero_smul, add_zero, sub_eq_add_neg]
  have hg_apply : ∀ u : U, g_inv u = Ppos u - Pneg u := fun u => by
    exact DFunLike.congr_fun hg_formula u
  have hg2 : ∀ u : U, g_inv (g_inv u) = u := fun u => by
    have hPpos_neg : Ppos * Pneg = 0 := by simp [Pneg, mul_sub, hP_idem]
    have hPneg_pos : Pneg * Ppos = 0 := by simp [Pneg, sub_mul, hP_idem]
    have hsq : (Ppos - Pneg) * (Ppos - Pneg) = 1 := by
      rw [sub_mul, mul_sub Ppos, mul_sub Pneg, hP_idem, hPpos_neg, hPneg_pos, hPneg_idem,
        sub_zero, zero_sub, sub_neg_eq_add]
      simp [Pneg]
    have h1 := DFunLike.congr_fun hsq u
    simpa [hg_apply] using h1
  have hg_ne_id : g_inv ≠ 1 := by
    intro h
    have h1 : Ppos - Pneg = 1 := by
      rw [← hg_formula]; ext u; exact DFunLike.congr_fun h u
    apply hP_ne1
    have h2 : (2 : ℝ) • Ppos = (2 : ℝ) • (1 : U →L[ℝ] U) := by
      rw [two_smul, two_smul]; ext u
      have hu := DFunLike.congr_fun h1 u
      change Ppos u - (u - Ppos u) = u at hu
      change Ppos u + Ppos u = u + u
      have h' : Ppos u + Ppos u - u = u := by
        calc Ppos u + Ppos u - u = Ppos u - (u - Ppos u) := by abel
          _ = u := hu
      exact eq_add_of_sub_eq h'
    exact smul_right_injective (U →L[ℝ] U) (by norm_num : (2 : ℝ) ≠ 0) h2
  have hg_ne_neg : (g_inv : U →L[ℝ] U) ≠ -1 := by
    intro h
    rw [hg_formula] at h
    apply hP_ne0
    have h2 : (2 : ℝ) • Ppos = 0 := by
      rw [two_smul]; ext u
      have := DFunLike.congr_fun h u
      simp only [Pneg, sub_apply, one_apply_eq_self,
        neg_apply, add_apply,
        zero_apply] at this ⊢
      have h3 : Ppos u - (u - Ppos u) + u = 0 := by rw [this]; abel
      calc Ppos u + Ppos u = Ppos u - (u - Ppos u) + u := by abel
        _ = 0 := h3
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  have hgJ : (g_inv : U →L[ℝ] U) * J = J * (g_inv : U →L[ℝ] U) := by
    rw [hg_formula, sub_mul, mul_sub, sub_eq_zero.1 hP_comm, sub_eq_zero.1 hPneg_comm]
  -- Eigenspaces `Upos := invPosSubspace g_inv` and `UnegU := invNegSubspace g_inv` are both
  -- infinite-dimensional, non-Euclidean, and `Λ'`-LT!
  obtain ⟨⟨hInfPos, hNonEucPos, ⟨Λp, hΛp, hLTPos⟩⟩,
    ⟨hInfNeg, hNonEucNeg, ⟨Λm, hΛm, hLTNeg⟩⟩⟩ :=
    involution_eigenspace_lt_nonEuc hInf hΛ hLT hNonEuc g_inv hg2 hg_ne_id hg_ne_neg
      hUC hLTAnalytic hLumer hBCH hAuerbach hSpecProj
  have : CompleteSpace (invPosSubspace g_inv) := (isClosed_invPosSubspace g_inv).completeSpace_coe
  have : CompleteSpace (invNegSubspace g_inv) := (isClosed_invNegSubspace g_inv).completeSpace_coe
  have : UniformConvexSpace (invPosSubspace g_inv) := uniformConvexSpace_of_lt hΛp hLTPos hUC
  have hFpos : ContDiffOn ℝ ⊤ (halfSq (invPosSubspace g_inv)) {y | y ≠ 0} :=
    contDiffOn_halfSq hΛp hLTPos hLTAnalytic
  -- Restrictions `Jpos`, `Jneg` are isometric complex structures on `U_+`, `U_-`.
  let Jpos : invPosSubspace g_inv →L[ℝ] invPosSubspace g_inv := invRestrictPos g_inv hg2 J
  let Jneg : invNegSubspace g_inv →L[ℝ] invNegSubspace g_inv := invRestrictNeg g_inv hg2 J
  have hJpos_skew : IsExpSkewHermitian Jpos :=
    isExpSkewHermitian_of_intertwine (invPosSubspace g_inv).subtypeₗᵢ hJ_skew
      (invRestrictPos_apply_of_comm hg2 hgJ)
  have hJpos_sq : Jpos * Jpos = -1 := by
    ext u
    change (invRestrictPos g_inv hg2 J (invRestrictPos g_inv hg2 J u)).1 = -u.1
    rw [invRestrictPos_apply_of_comm hg2 hgJ, invRestrictPos_apply_of_comm hg2 hgJ]
    exact DFunLike.congr_fun hJ_sq u.1
  have hJneg_skew : IsExpSkewHermitian Jneg :=
    isExpSkewHermitian_of_intertwine (invNegSubspace g_inv).subtypeₗᵢ hJ_skew
      (invRestrictNeg_apply_of_comm hg2 hgJ)
  have hJneg_sq : Jneg * Jneg = -1 := by
    ext u
    change (invRestrictNeg g_inv hg2 J (invRestrictNeg g_inv hg2 J u)).1 = -u.1
    rw [invRestrictNeg_apply_of_comm hg2 hgJ, invRestrictNeg_apply_of_comm hg2 hgJ]
    exact DFunLike.congr_fun hJ_sq u.1
  obtain ⟨hgPos_uit, _⟩ := uit_commuting_of_involution hg_sub hg_comm hg_uit g_inv hg2 hgJ hLumer
  let gPos : Set (invPosSubspace g_inv →L[ℝ] invPosSubspace g_inv) :=
    {T | IsExpSkewHermitian T ∧ opBracket T Jpos = 0}
  have hgPos_lie : IsNormClosedLieSubalgebra gPos := by
    have hZp := isNormClosedLieSubalgebra_ZSet (E := invPosSubspace g_inv) hLumer
    have hcomm_closed : IsClosed {T : invPosSubspace g_inv →L[ℝ] invPosSubspace g_inv | opBracket T Jpos = 0} := by
      have hc1 : Continuous (fun T : invPosSubspace g_inv →L[ℝ] invPosSubspace g_inv => T.comp Jpos) :=
        ((ContinuousLinearMap.compL ℝ (invPosSubspace g_inv) (invPosSubspace g_inv) (invPosSubspace g_inv)).flip Jpos).continuous
      have hc2 : Continuous (fun T : invPosSubspace g_inv →L[ℝ] invPosSubspace g_inv => Jpos.comp T) :=
        (ContinuousLinearMap.compL ℝ (invPosSubspace g_inv) (invPosSubspace g_inv) (invPosSubspace g_inv) Jpos).continuous
      exact isClosed_eq (hc1.sub hc2) continuous_const
    refine ⟨hZp.1.inter hcomm_closed, ⟨hZp.2.1, by simp [opBracket]⟩,
      fun A hA B hB => ⟨hZp.2.2.1 A hA.1 B hB.1, by
        simp only [opBracket, add_mul, mul_add]
        have := sub_eq_zero.1 hA.2; have := sub_eq_zero.1 hB.2
        rw [‹A * Jpos = Jpos * A›, ‹B * Jpos = Jpos * B›, sub_self]⟩,
      fun c A hA => ⟨hZp.2.2.2.1 c A hA.1, by
        simp only [opBracket, smul_mul_assoc, mul_smul_comm]
        rw [sub_eq_zero.1 hA.2, sub_self]⟩,
      fun A hA B hB => ⟨hZp.2.2.2.2 A hA.1 B hB.1, by
        have hAJ : A * Jpos = Jpos * A := sub_eq_zero.1 hA.2
        have hBJ : B * Jpos = Jpos * B := sub_eq_zero.1 hB.2
        apply sub_eq_zero.2
        calc (A * B - B * A) * Jpos = A * (B * Jpos) - B * (A * Jpos) := by
              rw [sub_mul, mul_assoc, mul_assoc]
          _ = A * (Jpos * B) - B * (Jpos * A) := by rw [hBJ, hAJ]
          _ = (A * Jpos) * B - (B * Jpos) * A := by rw [← mul_assoc, ← mul_assoc]
          _ = Jpos * (A * B - B * A) := by rw [hAJ, hBJ, mul_sub, mul_assoc, mul_assoc]⟩⟩
  -- Pick unit vector `xPos ∈ S_{U_+}` and set `x := xPos.1 ∈ S_U`.
  have : Nontrivial (invPosSubspace g_inv) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hInfPos (Module.Finite.iff_fg.2 ⟨∅, by
      rw [Finset.coe_empty, Submodule.span_empty]; ext v
      simp only [Submodule.mem_bot]
      exact ⟨fun hv => hv.symm ▸ Submodule.zero_mem _, fun hv =>
        congrArg (fun u : invPosSubspace g_inv => u.1) (Subsingleton.elim ⟨v, hv⟩ 0)⟩⟩)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : invPosSubspace g_inv)
  set xPos : invPosSubspace g_inv := ‖u₀‖⁻¹ • u₀
  have hxPos : ‖xPos‖ = 1 := by
    have hpos : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  set x : U := xPos.1
  have hx : ‖x‖ = 1 := hxPos
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hxPos0 : xPos ≠ 0 := by intro h; simp [h] at hxPos
  have hgx : g_inv x = x := (mem_invPosSubspace_iff g_inv _).1 xPos.2
  have hPneg_x : Pneg x = 0 := by
    have h1 : x - Pneg x - Pneg x = x := by
      have := hg_apply x; rw [hgx] at this
      simpa [Pneg] using this.symm
    have h2 : (2 : ℝ) • Pneg x = 0 := by
      rw [two_smul]; have : Pneg x + Pneg x = x - (x - Pneg x - Pneg x) := by abel
      rw [this, h1, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  have hPpos_x : Ppos x = x := by
    have : Ppos x + Pneg x = x := by simp [Pneg]
    rw [hPneg_x, add_zero] at this; exact this
  -- Build `OscData` at `xPos` on `U_+` and at `x` on `U`.
  obtain ⟨fJU, hfJU, -⟩ := lt_exists_J hLT
  have hd1U : d1F U x x = 1 := by
    rw [d1F_eq_norm_smul_J hLT hfJU hx0, hx, inv_one, one_smul, one_smul]
    exact (hfJU x hx).2
  obtain ⟨fJP, hfJP, -⟩ := lt_exists_J hLTPos
  have hd1P : d1F (invPosSubspace g_inv) xPos xPos = 1 := by
    rw [d1F_eq_norm_smul_J hLTPos hfJP hxPos0, hxPos, inv_one, one_smul, one_smul]
    exact (hfJP xPos hxPos).2
  obtain ⟨OU⟩ := exists_oscData hΛ hLT hF hx
  obtain ⟨OP⟩ := exists_oscData hΛp hLTPos hFpos hxPos
  -- Jets of `U_+` agree with jets of `U` along the isometric inclusion `U_+ ↪ U`!
  have hjets := jets_eq_of_isometry (invPosSubspace g_inv).subtypeₗᵢ hFpos hF hxPos0
  have hd1_sub : ∀ a : invPosSubspace g_inv, d1F (invPosSubspace g_inv) xPos a = d1F U x a.1 :=
    hjets.1
  have hd2_sub : ∀ a b : invPosSubspace g_inv, d2F (invPosSubspace g_inv) xPos a b = d2F U x a.1 b.1 :=
    hjets.2.1
  have hd3_sub : ∀ a b c : invPosSubspace g_inv, d3F (invPosSubspace g_inv) xPos a b c = d3F U x a.1 b.1 c.1 :=
    hjets.2.2
  -- Apply **Theorem B2** on `U_+` to obtain `zP ∈ OP.HV` with `⟪e₁P, zP⟫ = 0` and `OP.C e₁P zP ≠ 0`!
  have hB2 := non_hermitian_law_of_complex_structure hInfPos hΛp hLTPos hNonEucPos
    hJpos_skew hJpos_sq (fun _ h => h.1) (fun _ h => h.2) hΛ₀ hgPos_uit
    hxPos hd1P OP hUC hLTAnalytic hLumer
  obtain ⟨_, _, _, _, _, _, ⟨zP, hzP_orth, hzP_ne⟩⟩ := hB2
  -- Also apply Part 1 of Theorem B2 on `U` for `J` at `x`!
  have hB2U := non_hermitian_law_of_complex_structure hInf hΛ hLT hNonEuc
    hJ_skew hJ_sq hg_sub hg_comm hΛ₀ hg_uit hx hd1U OU hUC hLTAnalytic hLumer
  obtain ⟨hd1_Jx, he₁U_norm, hB₁U_skew, hB₁U_e₁, hC₁U_e₁, hJU_sq_orth, _⟩ := hB2U
  set e₁U : OU.HV := OU.projV hd1U (J x)
  have he₁U_val : (OU.eV.symm e₁U).1 = J x := by
    have h := OU.coe_symm_projV hd1U (J x); rw [hd1_Jx, zero_smul, sub_zero] at h; exact h
  -- Orthogonal involution `G` on `OU.HV` induced by `g_inv` (since `g_inv x = x`).
  have hg_d1 : ∀ u : U, d1F U x (g_inv u) = d1F U x u := fun u => by
    have h := d1F_iso hF g_inv hx0 u; rwa [hgx] at h
  have hg_d2 : ∀ a b : U, d2F U x (g_inv a) (g_inv b) = d2F U x a b := fun a b => by
    have h := d2F_iso hF g_inv hx0 a b; rwa [hgx] at h
  have hg_d3 : ∀ a b c : U, d3F U x (g_inv a) (g_inv b) (g_inv c) = d3F U x a b c := fun a b c => by
    have h := d3F_iso hF g_inv hx0 a b c; rwa [hgx] at h
  have hd1_neg0 : ∀ u : U, g_inv u = -u → d1F U x u = 0 := fun u hu => by
    have h := hg_d1 u; rw [hu, map_neg] at h; linarith
  let G : OU.HV →L[ℝ] OU.HV :=
    (OU.projV hd1U).comp ((g_inv : U →L[ℝ] U).comp
      ((LinearMap.ker (d1F U x : U →ₗ[ℝ] ℝ)).subtypeL.comp OU.eV.symm.toContinuousLinearMap))
  have hG_val : ∀ a : OU.HV, (OU.eV.symm (G a)).1 = g_inv (OU.eV.symm a).1 := fun a => by
    change (OU.eV.symm (OU.projV hd1U (g_inv (OU.eV.symm a).1))).1 = _
    have ha0 : d1F U x (OU.eV.symm a).1 = 0 := (OU.eV.symm a).2
    rw [OU.coe_symm_projV hd1U, hg_d1, ha0, zero_smul, sub_zero]
  have hG_sq : ∀ a : OU.HV, G (G a) = a := fun a => by
    apply OU.eV.symm.injective; apply Subtype.ext; rw [hG_val, hG_val, hg2]
  have hG_inner : ∀ a b : OU.HV, ⟪G a, G b⟫_ℝ = ⟪a, b⟫_ℝ := fun a b => by
    have h1 := OU.inner_eV (OU.eV.symm (G a)) (OU.eV.symm (G b))
    have h2 := OU.inner_eV (OU.eV.symm a) (OU.eV.symm b)
    rw [OU.eV.apply_symm_apply, OU.eV.apply_symm_apply, hG_val, hG_val, hg_d2] at h1
    rw [OU.eV.apply_symm_apply, OU.eV.apply_symm_apply] at h2
    exact h1.trans h2.symm
  have hG_sa : G† = G := by
    ext a; apply ext_inner_right ℝ; intro b
    rw [ContinuousLinearMap.adjoint_inner_left, ← hG_inner a (G b), hG_sq]
  have hGe₁ : G e₁U = e₁U := by
    apply OU.eV.symm.injective; apply Subtype.ext
    rw [hG_val, he₁U_val]
    have := DFunLike.congr_fun hgJ x; change g_inv (J x) = J (g_inv x) at this
    rw [this, hgx]
  -- Closed orthogonal subspaces `Hpos := {u ∈ OU.HV | G u = u ∧ ⟪e₁U, u⟫ = 0}` and `Uneg := ker(G + 1)`.
  let Vpos : Submodule ℝ OU.HV := LinearMap.ker ((G - 1 : OU.HV →L[ℝ] OU.HV) : OU.HV →ₗ[ℝ] OU.HV)
  let Uneg : Submodule ℝ OU.HV := LinearMap.ker ((G + 1 : OU.HV →L[ℝ] OU.HV) : OU.HV →ₗ[ℝ] OU.HV)
  let Hpos : Submodule ℝ OU.HV := Vpos ⊓ LinearMap.ker ((innerSL ℝ e₁U : OU.HV →L[ℝ] ℝ) : OU.HV →ₗ[ℝ] ℝ)
  have : CompleteSpace Vpos := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
  have : CompleteSpace Uneg := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
  have : CompleteSpace Hpos :=
    ((ContinuousLinearMap.isClosed_ker _).inter (ContinuousLinearMap.isClosed_ker _)).completeSpace_coe
  have hVpos_orth_Uneg : ∀ a : OU.HV, G a = a → ∀ b : OU.HV, G b = -b → ⟪a, b⟫_ℝ = 0 := by
    intro a ha b hb
    have h := hG_inner a b; rw [ha, hb, inner_neg_right] at h; linarith
  -- Symmetry of `OU.C` under `G`: `G (OU.C a b) = OU.C (G a) (G b)`.
  have hC_G : ∀ a b : OU.HV, G (OU.C a b) = OU.C (G a) (G b) := fun a b => by
    apply ext_inner_right ℝ; intro c
    rw [← hG_inner _ c, hG_sq, OU.inner_C, OU.inner_C, hG_val, hG_val, hG_val,
      ← hg_d3 _ _ (g_inv (OU.eV.symm c).1), hg2]
  -- Embed `OP.HV` into `OU.HV` (`Vpos`) as an isometry preserving `e₁` and `C`!
  let ι : OP.HV → OU.HV := fun a =>
    OU.eV ⟨(OP.eV.symm a).1.1, by show d1F U x (OP.eV.symm a).1.1 = 0; rw [← hd1_sub]; exact (OP.eV.symm a).2⟩
  have hι_val : ∀ a : OP.HV, (OU.eV.symm (ι a)).1 = (OP.eV.symm a).1.1 := fun a => by
    simp [ι]
  have hι_G : ∀ a : OP.HV, G (ι a) = ι a := fun a => by
    apply OU.eV.symm.injective; apply Subtype.ext
    rw [hG_val, hι_val]; exact (mem_invPosSubspace_iff g_inv _).1 (OP.eV.symm a).1.2
  have hι_inner : ∀ a b : OP.HV, ⟪ι a, ι b⟫_ℝ = ⟪a, b⟫_ℝ := fun a b => by
    have h1 := OU.inner_eV (OU.eV.symm (ι a)) (OU.eV.symm (ι b))
    have h2 := OP.inner_eV (OP.eV.symm a) (OP.eV.symm b)
    rw [OU.eV.apply_symm_apply, OU.eV.apply_symm_apply, hι_val, hι_val] at h1
    rw [OP.eV.apply_symm_apply, OP.eV.apply_symm_apply] at h2
    rw [h1, ← hd2_sub, h2]
  have hι_e₁ : ι (OP.projV hd1P (Jpos xPos)) = e₁U := by
    apply OU.eV.symm.injective; apply Subtype.ext
    rw [hι_val, he₁U_val]
    have h1 := OP.coe_symm_projV hd1P (Jpos xPos)
    have hd1_Jp : d1F (invPosSubspace g_inv) xPos (Jpos xPos) = 0 := by
      rw [hd1_sub, invRestrictPos_apply_of_comm hg2 hgJ]; exact hd1_Jx
    rw [hd1_Jp, zero_smul, sub_zero] at h1
    have h2 := congrArg (fun v : invPosSubspace g_inv => v.1) h1
    rw [h2]; exact invRestrictPos_apply_of_comm hg2 hgJ xPos
  have hι_C : ∀ a b : OP.HV, ι (OP.C a b) = OU.C (ι a) (ι b) := fun a b => by
    apply ext_inner_right ℝ; intro c
    -- Split `c = (1/2)(c + G c) + (1/2)(c - G c)` into `Vpos ⊕ Uneg`.
    let cp : OU.HV := (1 / 2 : ℝ) • (c + G c)
    let cm : OU.HV := (1 / 2 : ℝ) • (c - G c)
    have hc_split : c = cp + cm := by
      simp only [cp, cm, smul_add, smul_sub]
      have : (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • c = c := by rw [← add_smul]; norm_num
      calc c = (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • c := this.symm
        _ = (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • G c + ((1 / 2 : ℝ) • c - (1 / 2 : ℝ) • G c) := by abel
    have hGcp : G cp = cp := by
      simp only [cp, map_smul, map_add, hG_sq, add_comm]
    have hGcm : G cm = -cm := by
      simp only [cm, map_smul, map_sub, hG_sq, ← smul_neg, neg_sub]
    have hG_Cab : G (OU.C (ι a) (ι b)) = OU.C (ι a) (ι b) := by
      rw [hC_G, hι_G, hι_G]
    rw [hc_split, inner_add_right, inner_add_right,
      hVpos_orth_Uneg _ (hι_G _) _ hGcm, hVpos_orth_Uneg _ hG_Cab _ hGcm, add_zero, add_zero]
    -- `cp ∈ Vpos` lies in the range of `ι`!
    have hcp_mem : (OU.eV.symm cp).1 ∈ invPosSubspace g_inv := by
      rw [mem_invPosSubspace_iff, ← hG_val, hGcp]
    let cpP : OP.HV := OP.eV ⟨⟨(OU.eV.symm cp).1, hcp_mem⟩,
      by show d1F (invPosSubspace g_inv) xPos ⟨(OU.eV.symm cp).1, hcp_mem⟩ = 0; rw [hd1_sub]; exact (OU.eV.symm cp).2⟩
    have hι_cpP : ι cpP = cp := by
      apply OU.eV.symm.injective; apply Subtype.ext
      rw [hι_val]; simp [cpP]
    rw [← hι_cpP, hι_inner, OP.inner_C, OU.inner_C, hι_val, hι_val, hι_val, hd3_sub]
  -- Define `z : Hpos` and prove `C₁ z ≠ 0`!
  have hz_G : G (ι zP) = ι zP := hι_G zP
  have hz_orth : ⟪e₁U, ι zP⟫_ℝ = 0 := by rw [← hι_e₁, hι_inner]; exact hzP_orth
  let z : Hpos := ⟨ι zP, ⟨sub_eq_zero.2 hz_G, hz_orth⟩⟩
  have hC1_z_ne0 : OU.C e₁U z.1 ≠ 0 := by
    intro h0
    have h1 : ι (OP.C (OP.projV hd1P (Jpos xPos)) zP) = 0 := by
      rw [hι_C, hι_e₁]; exact h0
    have h2 : ‖OP.C (OP.projV hd1P (Jpos xPos)) zP‖ = 0 := by
      have hsq : ⟪OP.C (OP.projV hd1P (Jpos xPos)) zP, OP.C (OP.projV hd1P (Jpos xPos)) zP⟫_ℝ = 0 := by
        rw [← hι_inner, h1, inner_zero_left]
      rw [real_inner_self_eq_norm_sq] at hsq
      nlinarith [norm_nonneg (OP.C (OP.projV hd1P (Jpos xPos)) zP)]
    exact hzP_ne (norm_eq_zero.1 h2)
  -- Build `B₁, C₁ : Hpos →L[ℝ] Hpos` and `Ineg : Uneg →L[ℝ] Uneg`.
  have hC₁U_G : ∀ a : OU.HV, G (OU.C e₁U a) = OU.C e₁U (G a) := fun a => by
    rw [hC_G, hGe₁]
  have hC₁U_Hpos : ∀ a : Hpos, OU.C e₁U a.1 ∈ Hpos := fun a => by
    have haG : G a.1 = a.1 := sub_eq_zero.1 a.2.1
    refine ⟨sub_eq_zero.2 (show G (OU.C e₁U a.1) = OU.C e₁U a.1 by rw [hC₁U_G, haG]), ?_⟩
    change ⟪e₁U, OU.C e₁U a.1⟫_ℝ = 0
    rw [real_inner_comm, OU.hC.2.2.2, hC₁U_e₁, inner_zero_right]
  have hB₁U_G : ∀ a : OU.HV, G (OU.skewPart hd1U J a) = OU.skewPart hd1U J (G a) := fun a => by
    have hA_G : G (OU.blockA hd1U J a) = OU.blockA hd1U J (G a) := by
      apply OU.eV.symm.injective; apply Subtype.ext
      rw [hG_val, OU.blockA_apply, OU.coe_symm_projV hd1U, OU.blockA_apply, OU.coe_symm_projV hd1U,
        hG_val, map_sub, map_smul, hgx]
      have h1 := DFunLike.congr_fun hgJ (OU.eV.symm a).1
      change g_inv (J (OU.eV.symm a).1) = J (g_inv (OU.eV.symm a).1) at h1
      rw [h1, ← hg_d1 (J (OU.eV.symm a).1), h1]
    have hsp : OU.skewPart hd1U J = OU.blockA hd1U J + (1 / 2 : ℝ) • OU.C e₁U := rfl
    rw [hsp, add_apply, smul_apply, map_add, map_smul,
      hA_G, hC₁U_G]; rfl
  have hB₁U_Hpos : ∀ a : Hpos, OU.skewPart hd1U J a.1 ∈ Hpos := fun a => by
    have haG : G a.1 = a.1 := sub_eq_zero.1 a.2.1
    refine ⟨sub_eq_zero.2 (show G (OU.skewPart hd1U J a.1) = OU.skewPart hd1U J a.1 by rw [hB₁U_G, haG]), ?_⟩
    change ⟪e₁U, OU.skewPart hd1U J a.1⟫_ℝ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, hB₁U_skew, neg_apply,
      hB₁U_e₁, neg_zero, inner_zero_left]
  let B₁ : Hpos →L[ℝ] Hpos :=
    ((OU.skewPart hd1U J).comp Hpos.subtypeL).codRestrict Hpos hB₁U_Hpos
  let C₁ : Hpos →L[ℝ] Hpos :=
    ((OU.C e₁U).comp Hpos.subtypeL).codRestrict Hpos hC₁U_Hpos
  have hB₁_skew : B₁† = -B₁ := by
    apply ContinuousLinearMap.ext; intro a; apply ext_inner_right ℝ; intro b
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪a.1, OU.skewPart hd1U J b.1⟫_ℝ = ⟪-(OU.skewPart hd1U J a.1), b.1⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_left, hB₁U_skew]; rfl
  have hC₁_sa : C₁† = C₁ := by
    apply ContinuousLinearMap.ext; intro a; apply ext_inner_right ℝ; intro b
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪a.1, OU.C e₁U b.1⟫_ℝ = ⟪OU.C e₁U a.1, b.1⟫_ℝ
    exact (OU.hC.2.2.2 e₁U a.1 b.1).symm
  -- `J * Pneg` annihilates `x` (so it is an isotropy operator!) and restricts to skew-adjoint `Ineg` on `Uneg`!
  have hJPneg_x : (J * Pneg) x = 0 := by
    change J (Pneg x) = 0; rw [hPneg_x, map_zero]
  have hJPneg_skewAdj : (OU.blockA hd1U (J * Pneg))† = -OU.blockA hd1U (J * Pneg) :=
    OU.isotropy_skewAdjoint hLT hF hx0 hd1U hJPneg_skew hJPneg_x
  have hJPneg_on_Uneg : ∀ u : Uneg, OU.blockA hd1U (J * Pneg) u.1 ∈ Uneg ∧
      (OU.eV.symm (OU.blockA hd1U (J * Pneg) u.1)).1 = J (OU.eV.symm u.1).1 := fun u => by
    have hu_g : g_inv (OU.eV.symm u.1).1 = -(OU.eV.symm u.1).1 := by
      have hGu : G u.1 = -u.1 := eq_neg_of_add_eq_zero_left u.2
      rw [← hG_val, hGu, map_neg, Submodule.coe_neg]
    have hPneg_u : Pneg (OU.eV.symm u.1).1 = (OU.eV.symm u.1).1 := by
      have h1 := hg_apply (OU.eV.symm u.1).1
      rw [hu_g] at h1
      have h2 : Ppos (OU.eV.symm u.1).1 + Pneg (OU.eV.symm u.1).1 = (OU.eV.symm u.1).1 := by simp [Pneg]
      have h3 : (2 : ℝ) • Pneg (OU.eV.symm u.1).1 = (2 : ℝ) • (OU.eV.symm u.1).1 := by
        rw [two_smul, two_smul]
        have : (Ppos (OU.eV.symm u.1).1 + Pneg (OU.eV.symm u.1).1) -
            (Ppos (OU.eV.symm u.1).1 - Pneg (OU.eV.symm u.1).1) =
            (OU.eV.symm u.1).1 - -(OU.eV.symm u.1).1 := by rw [h2, ← h1]
        simpa [sub_neg_eq_add] using this
      exact smul_right_injective U (by norm_num : (2 : ℝ) ≠ 0) h3
    have hJ_u_g : g_inv (J (OU.eV.symm u.1).1) = -J (OU.eV.symm u.1).1 := by
      have := DFunLike.congr_fun hgJ (OU.eV.symm u.1).1
      change g_inv (J (OU.eV.symm u.1).1) = J (g_inv (OU.eV.symm u.1).1) at this
      rw [this, hu_g, map_neg]
    have hval : (OU.eV.symm (OU.blockA hd1U (J * Pneg) u.1)).1 = J (OU.eV.symm u.1).1 := by
      rw [OU.blockA_apply, OU.coe_symm_projV hd1U]
      change J (Pneg (OU.eV.symm u.1).1) - d1F U x (J (Pneg (OU.eV.symm u.1).1)) • x = _
      rw [hPneg_u, hd1_neg0 _ hJ_u_g, zero_smul, sub_zero]
    refine ⟨?_, hval⟩
    change G (OU.blockA hd1U (J * Pneg) u.1) + OU.blockA hd1U (J * Pneg) u.1 = 0
    apply OU.eV.symm.injective; apply Subtype.ext
    rw [map_add, Submodule.coe_add, hG_val, hval, hJ_u_g, neg_add_cancel]; simp
  let Ineg : Uneg →L[ℝ] Uneg :=
    ((OU.blockA hd1U (J * Pneg)).comp Uneg.subtypeL).codRestrict Uneg (fun u => (hJPneg_on_Uneg u).1)
  have hIneg_skew : Ineg† = -Ineg := by
    apply ContinuousLinearMap.ext; intro a; apply ext_inner_right ℝ; intro b
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪a.1, OU.blockA hd1U (J * Pneg) b.1⟫_ℝ = ⟪-(OU.blockA hd1U (J * Pneg) a.1), b.1⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_left, hJPneg_skewAdj]; rfl
  -- For every `u_+ ∈ Vpos`, `OU.C u_+` preserves `Uneg` AND commutes with `Ineg`!
  have hC_pos_Uneg : ∀ u : OU.HV, G u = u → ∀ a : Uneg, OU.C u a.1 ∈ Uneg := by
    intro u hu a
    have ha : G a.1 = -a.1 := eq_neg_of_add_eq_zero_left a.2
    change G (OU.C u a.1) + OU.C u a.1 = 0
    rw [hC_G, hu, ha, map_neg, neg_add_cancel]
  have hC_pos_comm_Ineg : ∀ (u : OU.HV) (hu : G u = u) (a : Uneg),
      (Ineg ⟨OU.C u a.1, hC_pos_Uneg u hu a⟩).1 = OU.C u (Ineg a).1 := by
    intro u hu a
    -- Use `derivAction3_skewPart_eq_W` for `J * Pneg` (whose `v = 0`, so `Wform 0 = 0`)!
    have hJPneg_u : OU.blockA hd1U (J * Pneg) u = 0 := by
      apply OU.eV.symm.injective; apply Subtype.ext
      rw [OU.blockA_apply, OU.coe_symm_projV hd1U]
      have hu_g : g_inv (OU.eV.symm u).1 = (OU.eV.symm u).1 := by rw [← hG_val, hu]
      have hPneg_u : Pneg (OU.eV.symm u).1 = 0 := by
        have h1 := hg_apply (OU.eV.symm u).1; rw [hu_g] at h1
        have h2 : Ppos (OU.eV.symm u).1 + Pneg (OU.eV.symm u).1 = (OU.eV.symm u).1 := by simp [Pneg]
        have h3 : (2 : ℝ) • Pneg (OU.eV.symm u).1 = 0 := by
          rw [two_smul]
          have : (Ppos (OU.eV.symm u).1 + Pneg (OU.eV.symm u).1) -
              (Ppos (OU.eV.symm u).1 - Pneg (OU.eV.symm u).1) =
              (OU.eV.symm u).1 - (OU.eV.symm u).1 := by rw [h2, ← h1]
          simpa using this
        exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
      change J (Pneg (OU.eV.symm u).1) - d1F U x (J (Pneg (OU.eV.symm u).1)) • x = (OU.eV.symm 0).1
      rw [hPneg_u, map_zero, map_zero, zero_smul, sub_zero, map_zero, ZeroMemClass.coe_zero]
    have hderiv0 : ∀ b : OU.HV,
        ⟪OU.C u (OU.blockA hd1U (J * Pneg) a.1), b⟫_ℝ +
          ⟪OU.C u a.1, OU.blockA hd1U (J * Pneg) b⟫_ℝ = 0 := fun b => by
      have hW := OU.derivAction3_skewPart_eq_W hLT hF hx0 hd1U hJPneg_skew u a.1 b
      have hC0 : OU.C 0 = 0 := by have h := OU.hC.2.1 0 (0 : OU.HV); simpa using h
      have hsk : OU.skewPart hd1U (J * Pneg) = OU.blockA hd1U (J * Pneg) := by
        dsimp [OscData.skewPart]; rw [hJPneg_x, map_zero, hC0, smul_zero, add_zero]
      have hW0 : OU.Wform (OU.projV hd1U ((J * Pneg) x)) u a.1 b = 0 := by
        rw [hJPneg_x, map_zero]
        unfold OscData.Wform
        have he0 : (OU.eV.symm (0 : OU.HV)).1 = 0 := by simp
        rw [he0, map_zero, zero_apply, zero_apply,
          zero_apply, hC0]
        simp
      rw [hsk, hW0] at hW
      dsimp only [derivAction3] at hW
      rw [hJPneg_u, hC0, zero_apply, inner_zero_left, zero_add] at hW
      exact hW
    apply ext_inner_right ℝ; intro b
    have h1 := hderiv0 b
    have h2 : ⟪OU.C u a.1, OU.blockA hd1U (J * Pneg) b⟫_ℝ =
        -⟪OU.blockA hd1U (J * Pneg) (OU.C u a.1), b⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hJPneg_skewAdj,
        neg_apply, inner_neg_left]
    change ⟪OU.blockA hd1U (J * Pneg) (OU.C u a.1), b⟫_ℝ =
      ⟪OU.C u (OU.blockA hd1U (J * Pneg) a.1), b⟫_ℝ
    linarith
  -- Define the fixed bounded operator `Mz : invNegSubspace g_inv →L[ℝ] invNegSubspace g_inv`!
  let wU : U := (OU.eV.symm (C₁ z).1).1
  have hwU_ne0 : wU ≠ 0 := fun h0 => hC1_z_ne0 (by
    have h0' : (OU.eV.symm (C₁ z).1).1 = (OU.eV.symm 0).1 := by
      simpa only [wU, map_zero, ZeroMemClass.coe_zero] using h0
    exact OU.eV.symm.injective (Subtype.ext h0'))
  have hwU_mem : wU ∈ invPosSubspace g_inv := by
    have hGcz : G (C₁ z).1 = (C₁ z).1 := sub_eq_zero.1 (C₁ z).2.1
    rw [mem_invPosSubspace_iff]
    show g_inv (OU.eV.symm (C₁ z).1).1 = (OU.eV.symm (C₁ z).1).1
    rw [← hG_val, hGcz]
  -- Canonical continuous linear equivalence `eNeg : invNegSubspace g_inv ≃L[ℝ] Uneg`.
  let toUneg : invNegSubspace g_inv →L[ℝ] Uneg :=
    ((OU.projV hd1U).comp (invNegSubspace g_inv).subtypeL).codRestrict Uneg fun y => by
      change G (OU.projV hd1U y.1) + OU.projV hd1U y.1 = 0
      apply OU.eV.symm.injective; apply Subtype.ext
      have hy_g : g_inv y.1 = -y.1 := (mem_invNegSubspace_iff g_inv _).1 y.2
      rw [map_add, Submodule.coe_add, hG_val, OU.coe_symm_projV hd1U, hd1_neg0 y.1 hy_g,
        zero_smul, sub_zero, hy_g, neg_add_cancel]; simp
  let fromUneg : Uneg →L[ℝ] invNegSubspace g_inv :=
    (((LinearMap.ker (d1F U x : U →ₗ[ℝ] ℝ)).subtypeL.comp OU.eV.symm.toContinuousLinearMap).comp
      Uneg.subtypeL).codRestrict (invNegSubspace g_inv) fun a => by
      rw [mem_invNegSubspace_iff]
      change g_inv (OU.eV.symm a.1).1 = -(OU.eV.symm a.1).1
      have haG : G a.1 = -a.1 := eq_neg_of_add_eq_zero_left a.2
      rw [← hG_val, haG, map_neg, Submodule.coe_neg]
  have htoFrom : ∀ a : Uneg, toUneg (fromUneg a) = a := fun a => by
    apply Subtype.ext; exact OU.projV_symm hd1U a.1
  have hfromTo : ∀ y : invNegSubspace g_inv, fromUneg (toUneg y) = y := fun y => by
    apply Subtype.ext
    have hy_g : g_inv y.1 = -y.1 := (mem_invNegSubspace_iff g_inv _).1 y.2
    change (OU.eV.symm (OU.projV hd1U y.1)).1 = y.1
    rw [OU.coe_symm_projV hd1U, hd1_neg0 y.1 hy_g, zero_smul, sub_zero]
  set z' : Hpos := B₁ z + (1 / 2 : ℝ) • C₁ z
  let Cz_neg : Uneg →L[ℝ] Uneg :=
    ((OU.C z.1).comp Uneg.subtypeL).codRestrict Uneg (hC_pos_Uneg z.1 (sub_eq_zero.1 z.2.1))
  let Cz'_neg : Uneg →L[ℝ] Uneg :=
    ((OU.C z'.1).comp Uneg.subtypeL).codRestrict Uneg (hC_pos_Uneg z'.1 (sub_eq_zero.1 z'.2.1))
  let Mz_H : Uneg →L[ℝ] Uneg := Ineg.comp Cz_neg - Cz'_neg
  let Mz : invNegSubspace g_inv →L[ℝ] invNegSubspace g_inv := (fromUneg.comp Mz_H).comp toUneg
  -- Verify `opBracket Mz Jneg = 0`!
  have hMz_comm : opBracket Mz Jneg = 0 := by
    apply sub_eq_zero.2; ext y
    have hJ_to : ∀ u : invNegSubspace g_inv, toUneg (Jneg u) = Ineg (toUneg u) := fun u => by
      apply Subtype.ext; apply OU.eV.symm.injective; apply Subtype.ext
      have h1 := (hJPneg_on_Uneg (toUneg u)).2
      have h2 : (OU.eV.symm (toUneg u).1).1 = u.1 := congrArg (fun v : invNegSubspace g_inv => v.1) (hfromTo u)
      have h3 : (OU.eV.symm (toUneg (Jneg u)).1).1 = (Jneg u).1 :=
        congrArg (fun v : invNegSubspace g_inv => v.1) (hfromTo (Jneg u))
      rw [h3, invRestrictNeg_apply_of_comm hg2 hgJ u, ← h2]; exact h1.symm
    have hI_from : ∀ a : Uneg, fromUneg (Ineg a) = Jneg (fromUneg a) := fun a => by
      apply Subtype.ext
      change (OU.eV.symm (Ineg a).1).1 = (Jneg (fromUneg a)).1
      rw [invRestrictNeg_apply_of_comm hg2 hgJ]
      exact (hJPneg_on_Uneg a).2
    have hMzH_I : ∀ a : Uneg, Mz_H (Ineg a) = Ineg (Mz_H a) := fun a => by
      apply Subtype.ext
      change (Ineg (Cz_neg (Ineg a))).1 - (Cz'_neg (Ineg a)).1 =
        (Ineg (Ineg (Cz_neg a) - Cz'_neg a)).1
      rw [map_sub]
      have h1 : (Cz_neg (Ineg a)).1 = (Ineg (Cz_neg a)).1 :=
        (hC_pos_comm_Ineg z.1 (sub_eq_zero.1 z.2.1) a).symm
      have h2 : (Cz'_neg (Ineg a)).1 = (Ineg (Cz'_neg a)).1 :=
        (hC_pos_comm_Ineg z'.1 (sub_eq_zero.1 z'.2.1) a).symm
      have h1' : Cz_neg (Ineg a) = Ineg (Cz_neg a) := Subtype.ext h1
      have h2' : Cz'_neg (Ineg a) = Ineg (Cz'_neg a) := Subtype.ext h2
      rw [h1', h2']; rfl
    change (fromUneg (Mz_H (toUneg (Jneg y)))).1 = (Jneg (fromUneg (Mz_H (toUneg y)))).1
    rw [hJ_to y, hMzH_I, hI_from]
  -- Core Step 3 identity: for every `S ∈ invOddZ g_inv` with `opBracket S J = 0`,
  -- `S wU = (Mz ⟨S x, ...⟩).1`!
  have hSw_eq : ∀ S : U →L[ℝ] U, S ∈ invOddZ g_inv → opBracket S J = 0 →
      ∃ hSx : S x ∈ invNegSubspace g_inv, S wU = (Mz ⟨S x, hSx⟩).1 := by
    intro S hS hSJ
    have hSg : (g_inv : U →L[ℝ] U) * S = -(S * (g_inv : U →L[ℝ] U)) := hS.2
    have hSJ' : S * J = J * S := sub_eq_zero.1 hSJ
    have hSx_mem : S x ∈ invNegSubspace g_inv := by
      rw [mem_invNegSubspace_iff]
      have := DFunLike.congr_fun hSg x
      change g_inv (S x) = -S (g_inv x) at this
      rwa [hgx] at this
    refine ⟨hSx_mem, ?_⟩
    set v : OU.HV := OU.projV hd1U (S x)
    have hv_neg : G v = -v := by
      have hv_in : v = (toUneg ⟨S x, hSx_mem⟩).1 := rfl
      rw [hv_in]; exact eq_neg_of_add_eq_zero_left (toUneg ⟨S x, hSx_mem⟩).2
    -- `blockA S`, `skewPart S`, and `OU.C v` all anti-commute with `G`!
    have hA_anti : ∀ a : OU.HV, G (OU.blockA hd1U S a) = -OU.blockA hd1U S (G a) := fun a => by
      apply OU.eV.symm.injective; apply Subtype.ext
      rw [hG_val, OU.blockA_apply, OU.coe_symm_projV hd1U, map_neg, Submodule.coe_neg,
        OU.blockA_apply, OU.coe_symm_projV hd1U, hG_val, map_sub, map_smul, hgx]
      have h1 := DFunLike.congr_fun hSg (OU.eV.symm a).1
      change g_inv (S (OU.eV.symm a).1) = -S (g_inv (OU.eV.symm a).1) at h1
      have h2 : d1F U x (S (g_inv (OU.eV.symm a).1)) = -d1F U x (S (OU.eV.symm a).1) := by
        have := hg_d1 (S (OU.eV.symm a).1); rw [h1, map_neg] at this; linarith
      rw [h1, h2]; simp only [neg_smul]; abel
    have hCv_anti : ∀ a : OU.HV, G (OU.C v a) = -OU.C v (G a) := fun a => by
      rw [hC_G, hv_neg]
      have hCn : OU.C (-v) = -OU.C v := by simpa using OU.hC.2.1 (-1 : ℝ) v
      rw [hCn, neg_apply]
    have hBS_anti : ∀ a : OU.HV, G (OU.skewPart hd1U S a) = -OU.skewPart hd1U S (G a) := fun a => by
      have hsp : OU.skewPart hd1U S = OU.blockA hd1U S + (1 / 2 : ℝ) • OU.C v := rfl
      rw [hsp, add_apply, smul_apply, map_add, map_smul,
        hA_anti, hCv_anti, smul_neg, ← neg_add]; rfl
    have hBS_to_Uneg : ∀ a : Hpos, OU.skewPart hd1U S a.1 ∈ Uneg := fun a => by
      have haG : G a.1 = a.1 := sub_eq_zero.1 a.2.1
      change G (OU.skewPart hd1U S a.1) + OU.skewPart hd1U S a.1 = 0
      rw [hBS_anti, haG, neg_add_cancel]
    have hL_to_Uneg : ∀ a : Hpos, ((1 / 2 : ℝ) • OU.C v) a.1 ∈ Uneg := fun a => by
      have haG : G a.1 = a.1 := sub_eq_zero.1 a.2.1
      change G ((1 / 2 : ℝ) • OU.C v a.1) + (1 / 2 : ℝ) • OU.C v a.1 = 0
      rw [map_smul, hCv_anti, haG, smul_neg, neg_add_cancel]
    let Btilde : Hpos →L[ℝ] Uneg :=
      ((OU.skewPart hd1U S).comp Hpos.subtypeL).codRestrict Uneg hBS_to_Uneg
    let Ltilde : Hpos →L[ℝ] Uneg :=
      (((1 / 2 : ℝ) • OU.C v).comp Hpos.subtypeL).codRestrict Uneg hL_to_Uneg
    -- First hypothesis of `p15_hermitian_projection_kill.1`:
    -- `Ineg ∘ (Btilde - Ltilde) = (Btilde - Ltilde) ∘ (B₁ - (1/2) C₁)`.
    have hSub : Ineg.comp (Btilde - Ltilde) = (Btilde - Ltilde).comp (B₁ - (1 / 2 : ℝ) • C₁) := by
      ext a
      have ha_orth : ⟪e₁U, a.1⟫_ℝ = 0 := a.2.2
      have hJa : J (OU.eV.symm a.1).1 = (OU.eV.symm ((B₁ - (1 / 2 : ℝ) • C₁) a).1).1 := by
        have hdec := OU.apply_skew_decomp hLT hF hx0 hd1U hJ_skew a.1
        rw [ha_orth, neg_zero, zero_smul, zero_add, OU.blockA_eq_skewPart_sub hd1U J] at hdec
        exact hdec
      have hSa : S (OU.eV.symm a.1).1 = (OU.eV.symm ((Btilde - Ltilde) a).1).1 := by
        have hdec := OU.apply_skew_decomp hLT hF hx0 hd1U hS.1 a.1
        have hva : ⟪v, a.1⟫_ℝ = 0 := by
          rw [real_inner_comm]; exact hVpos_orth_Uneg a.1 (sub_eq_zero.1 a.2.1) v hv_neg
        rw [hva, neg_zero, zero_smul, zero_add, OU.blockA_eq_skewPart_sub hd1U S] at hdec
        exact hdec
      have hSJa : S (OU.eV.symm ((B₁ - (1 / 2 : ℝ) • C₁) a).1).1 =
          (OU.eV.symm ((Btilde - Ltilde) ((B₁ - (1 / 2 : ℝ) • C₁) a)).1).1 := by
        have hdec := OU.apply_skew_decomp hLT hF hx0 hd1U hS.1 ((B₁ - (1 / 2 : ℝ) • C₁) a).1
        have hva : ⟪v, ((B₁ - (1 / 2 : ℝ) • C₁) a).1⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact hVpos_orth_Uneg _ (sub_eq_zero.1 ((B₁ - (1 / 2 : ℝ) • C₁) a).2.1) v hv_neg
        rw [hva, neg_zero, zero_smul, zero_add, OU.blockA_eq_skewPart_sub hd1U S] at hdec
        exact hdec
      apply OU.eV.symm.injective; apply Subtype.ext
      change (OU.eV.symm (OU.blockA hd1U (J * Pneg) ((Btilde - Ltilde) a).1)).1 =
        (OU.eV.symm ((Btilde - Ltilde) ((B₁ - (1 / 2 : ℝ) • C₁) a)).1).1
      rw [(hJPneg_on_Uneg ((Btilde - Ltilde) a)).2, ← hSa, ← hSJa, ← hJa]
      exact (DFunLike.congr_fun hSJ' (OU.eV.symm a.1).1).symm
    -- Second hypothesis: `Ineg ∘ (Btilde + Ltilde) = (Btilde + Ltilde) ∘ (B₁ + (1/2) C₁)`,
    -- obtained by taking the adjoint of `(Btilde† + Ltilde†) ∘ Ineg = (B₁ - (1/2) C₁) ∘ (Btilde† + Ltilde†)`!
    have hBS_skew : (OU.skewPart hd1U S)† = -OU.skewPart hd1U S :=
      OU.skewPart_isSkewAdjoint hLT hF hx0 hd1U hS.1
    have hCv_sa : (OU.C v)† = OU.C v := by
      ext p; apply ext_inner_right ℝ; intro q
      rw [ContinuousLinearMap.adjoint_inner_left]; exact (OU.hC.2.2.2 v p q).symm
    have hAdj_rel : (Btilde† + Ltilde†).comp Ineg = (B₁ - (1 / 2 : ℝ) • C₁).comp (Btilde† + Ltilde†) := by
      apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro a
      -- Compute `⟪(Btilde† + Ltilde†) w, a⟫ = -⟪OU.blockA hd1U S w.1, a.1⟫` for any `w : Uneg`, `a : Hpos`!
      have hBL_adj : ∀ (w : Uneg) (p : Hpos),
          ⟪(Btilde† + Ltilde†) w, p⟫_ℝ = -⟪OU.blockA hd1U S w.1, p.1⟫_ℝ := fun w p => by
        rw [add_apply, inner_add_left,
          ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
        change ⟪w.1, OU.skewPart hd1U S p.1⟫_ℝ + ⟪w.1, (1 / 2 : ℝ) • OU.C v p.1⟫_ℝ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, hBS_skew,
          inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, hCv_sa,
          OU.blockA_eq_skewPart_sub hd1U S, sub_apply,
          smul_apply, neg_apply,
          inner_neg_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        ring
      have hLHS : ⟪(Btilde† + Ltilde†) (Ineg u), a⟫_ℝ = -⟪OU.blockA hd1U S (Ineg u).1, a.1⟫_ℝ :=
        hBL_adj (Ineg u) a
      have hRHS : ⟪(B₁ - (1 / 2 : ℝ) • C₁) ((Btilde† + Ltilde†) u), a⟫_ℝ =
          ⟪(Btilde† + Ltilde†) u, (-B₁ - (1 / 2 : ℝ) • C₁) a⟫_ℝ := by
        have h1 : (B₁ - (1 / 2 : ℝ) • C₁)† = -B₁ - (1 / 2 : ℝ) • C₁ := by
          rw [map_sub, map_smul, hB₁_skew, hC₁_sa]
        rw [← ContinuousLinearMap.adjoint_inner_right, h1]
      change ⟪(Btilde† + Ltilde†) (Ineg u), a⟫_ℝ = ⟪(B₁ - (1 / 2 : ℝ) • C₁) ((Btilde† + Ltilde†) u), a⟫_ℝ
      rw [hLHS, hRHS, hBL_adj u ((-B₁ - (1 / 2 : ℝ) • C₁) a)]
      -- Now show `⟪OU.blockA hd1U S (Ineg u).1, a.1⟫ = ⟪OU.blockA hd1U S u.1, ((-B₁ - (1/2) C₁) a).1⟫`
      -- directly from `S (J u) = J (S u)`!
      have hSu_J : OU.projV hd1U (J (S (OU.eV.symm u.1).1)) =
          OU.projV hd1U (S (J (OU.eV.symm u.1).1)) := by
        have h1 : S (J (OU.eV.symm u.1).1) = J (S (OU.eV.symm u.1).1) :=
          DFunLike.congr_fun hSJ' (OU.eV.symm u.1).1
        rw [h1]
      have hSJ_u : OU.projV hd1U (S (J (OU.eV.symm u.1).1)) = OU.blockA hd1U S (Ineg u).1 := by
        rw [← (hJPneg_on_Uneg u).2]; rfl
      have hJS_u : ⟪OU.projV hd1U (J (S (OU.eV.symm u.1).1)), a.1⟫_ℝ =
          ⟪OU.blockA hd1U S u.1, ((-B₁ - (1 / 2 : ℝ) • C₁) a).1⟫_ℝ := by
        have hdecS := OU.apply_skew_decomp hLT hF hx0 hd1U hS.1 u.1
        rw [hdecS, map_add, map_smul, map_add, map_smul]
        have hJe : ⟪OU.projV hd1U (J x), a.1⟫_ℝ = 0 := a.2.2
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hJe, mul_zero, zero_add]
        have h1 : OU.projV hd1U (J (OU.eV.symm (OU.blockA hd1U S u.1)).1) =
            OU.blockA hd1U J (OU.blockA hd1U S u.1) := rfl
        rw [h1, OU.blockA_eq_skewPart_sub hd1U J, ← ContinuousLinearMap.adjoint_inner_right,
          map_sub, map_smul, hB₁U_skew]
        have hC₁U_sa : (OU.C e₁U)† = OU.C e₁U := by
          ext p; apply ext_inner_right ℝ; intro q
          rw [ContinuousLinearMap.adjoint_inner_left]; exact (OU.hC.2.2.2 e₁U p q).symm
        rw [hC₁U_sa]; rfl
      rw [← hSJ_u, ← hSu_J, hJS_u]
    have hAdd : Ineg.comp (Btilde + Ltilde) = (Btilde + Ltilde).comp (B₁ + (1 / 2 : ℝ) • C₁) := by
      -- Take Hilbert adjoint of `hAdj_rel`!
      have hadj := congrArg ContinuousLinearMap.adjoint hAdj_rel
      have hcomp_adj : ∀ {H₁ H₂ H₃ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
          [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
          [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
          (A : H₂ →L[ℝ] H₃) (B : H₁ →L[ℝ] H₂), (A.comp B)† = (B†).comp (A†) := by
        intro H₁ H₂ H₃ _ _ _ _ _ _ _ _ _ A B
        ext p; apply ext_inner_right ℝ; intro q
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearMap.adjoint_inner_left]
      rw [hcomp_adj, hcomp_adj, map_add, ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.adjoint_adjoint, hIneg_skew, map_sub, map_smul, hB₁_skew, hC₁_sa] at hadj
      have hneg := congrArg Neg.neg hadj
      ext p
      have hp := DFunLike.congr_fun hneg p
      simp only [ContinuousLinearMap.comp_apply, neg_apply,
        add_apply,
        smul_apply, neg_neg, sub_eq_add_neg] at hp ⊢
      have harg : -B₁ p + -((1 / 2 : ℝ) • C₁ p) = -(B₁ p + (1 / 2 : ℝ) • C₁ p) := by abel
      rw [harg, map_neg, map_neg, ← neg_add, neg_neg] at hp
      exact congrArg (fun v : Uneg => v.1) hp
    -- Fire `p15_hermitian_projection_kill.1`!
    have hkill := (p15_hermitian_projection_kill.1 B₁ C₁ Ineg Btilde Ltilde hSub hAdd).2 z
    -- Evaluate `S wU` using `hkill` and symmetry `OU.hC.2.2.1`!
    have hSw_dec : S wU = (OU.eV.symm ((Btilde - Ltilde) (C₁ z)).1).1 := by
      have hdec := OU.apply_skew_decomp hLT hF hx0 hd1U hS.1 (C₁ z).1
      have hvw : ⟪v, (C₁ z).1⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hVpos_orth_Uneg _ (sub_eq_zero.1 (C₁ z).2.1) v hv_neg
      rw [hvw, neg_zero, zero_smul, zero_add, OU.blockA_eq_skewPart_sub hd1U S] at hdec
      exact hdec
    have h2L : ∀ p : Hpos, (2 : ℝ) • (Ltilde p).1 = OU.C p.1 v := fun p => by
      change (2 : ℝ) • ((1 / 2 : ℝ) • OU.C v p.1) = OU.C p.1 v
      rw [smul_smul]; norm_num
      apply ext_inner_right ℝ; intro q; exact OU.hC.2.2.1 v p.1 q
    have hRHS_eq : ((2 : ℝ) • Ineg (Ltilde z) - (2 : ℝ) • Ltilde ((B₁ + (1 / 2 : ℝ) • C₁) z)) =
        Mz_H (toUneg ⟨S x, hSx_mem⟩) := by
      apply Subtype.ext
      change (2 : ℝ) • (Ineg (Ltilde z)).1 - (2 : ℝ) • (Ltilde z').1 =
        (Ineg (Cz_neg (toUneg ⟨S x, hSx_mem⟩))).1 - (Cz'_neg (toUneg ⟨S x, hSx_mem⟩)).1
      have h1 : (2 : ℝ) • (Ineg (Ltilde z)).1 = (Ineg (Cz_neg (toUneg ⟨S x, hSx_mem⟩))).1 := by
        have harg : (2 : ℝ) • Ltilde z = Cz_neg (toUneg ⟨S x, hSx_mem⟩) := Subtype.ext (h2L z)
        rw [← Submodule.coe_smul_of_tower, ← map_smul, harg]
      have h2 : (2 : ℝ) • (Ltilde z').1 = (Cz'_neg (toUneg ⟨S x, hSx_mem⟩)).1 := h2L z'
      rw [h1, h2]
    rw [hSw_dec, hkill, hRHS_eq]; rfl
  -- Lift `Mz` to `MzC` on `ComplexStruct (invNegSubspace g_inv) Jneg` and contradict `p15_hermitian_projection_kill.2`!
  let : ComplexIsoStruct (invNegSubspace g_inv) Jneg := ⟨hJneg_skew, hJneg_sq⟩
  have : Nontrivial (invNegSubspace g_inv) := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact hInfNeg (Module.Finite.iff_fg.2 ⟨∅, by
      rw [Finset.coe_empty, Submodule.span_empty]; ext v
      simp only [Submodule.mem_bot]
      exact ⟨fun hv => hv.symm ▸ Submodule.zero_mem _, fun hv =>
        congrArg (fun u : invNegSubspace g_inv => u.1) (Subsingleton.elim ⟨v, hv⟩ 0)⟩⟩)
  let MzC : ComplexStruct (invNegSubspace g_inv) Jneg →L[ℂ]
      ComplexStruct (invNegSubspace g_inv) Jneg :=
    ComplexStruct.liftCLM Mz hMz_comm
  obtain ⟨lam, hlam⟩ := exists_mem_frontier_spectrum MzC
  apply p15_hermitian_projection_kill.2 MzC lam hlam
  -- Prove `Function.Surjective (MzC - lam • 1)` via `u_lam := wU - (lam.re • x + lam.im • J x)`!
  intro yC
  set y : invNegSubspace g_inv := yC.val
  set u_lam : U := wU - (lam.re • x + lam.im • J x)
  have hu_lam_g : g_inv u_lam = u_lam := by
    have hJw : g_inv (J x) = J x := by
      have := DFunLike.congr_fun hgJ x
      change g_inv (J x) = J (g_inv x) at this; rwa [hgx] at this
    simp only [u_lam, map_sub, map_add, map_smul, (mem_invPosSubspace_iff g_inv _).1 hwU_mem,
      hgx, hJw]
  have hu_lam_ne0 : u_lam ≠ 0 := by
    intro h0
    have hw_eq : wU = lam.re • x + lam.im • J x := sub_eq_zero.1 h0
    have hd1_w : d1F U x wU = 0 := (OU.eV.symm (C₁ z).1).2
    have hre0 : lam.re = 0 := by
      have h1 := congrArg (d1F U x) hw_eq
      rw [hd1_w, map_add, map_smul, map_smul, hd1U, hd1_Jx, smul_eq_mul, smul_eq_mul] at h1; linarith
    rw [hre0, zero_smul, zero_add] at hw_eq
    have hw_e1 : (C₁ z).1 = lam.im • e₁U := by
      apply OU.eV.symm.injective; apply Subtype.ext
      rw [map_smul, Submodule.coe_smul_of_tower, he₁U_val]; exact hw_eq
    have horth : ⟪e₁U, (C₁ z).1⟫_ℝ = 0 := (C₁ z).2.2
    rw [hw_e1, inner_smul_right, real_inner_self_eq_norm_sq, he₁U_norm, one_pow, mul_one] at horth
    rw [horth, zero_smul] at hw_eq
    exact hwU_ne0 hw_eq
  have hu_pos : 0 < ‖u_lam‖ := norm_pos_iff.2 hu_lam_ne0
  set u_hat : U := ‖u_lam‖⁻¹ • u_lam
  have hu_hat1 : ‖u_hat‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hu_hat_g : g_inv u_hat = u_hat := by
    simp only [u_hat, map_smul, hu_lam_g]
  have hf_hat_y : (fJU u_hat) (‖u_lam‖⁻¹ • y.1) = 0 := by
    have hu_hat0 : u_hat ≠ 0 := by intro h; simp [h] at hu_hat1
    have h1 := d1F_iso hF g_inv hu_hat0 y.1
    rw [hu_hat_g, (mem_invNegSubspace_iff g_inv _).1 y.2, map_neg] at h1
    have hd1_0 : d1F U u_hat y.1 = 0 := by linarith
    rw [d1F_eq_norm_smul_J hLT hfJU hu_hat0, hu_hat1, inv_one, one_smul, one_smul] at hd1_0
    rw [map_smul, hd1_0, smul_zero]
  obtain ⟨S, hSg, hSu_hat, _⟩ := hg_uit u_hat (fJU u_hat) hu_hat1 (hfJU u_hat hu_hat1).1
    (hfJU u_hat hu_hat1).2 (‖u_lam‖⁻¹ • y.1) hf_hat_y
  have hS_skew : IsExpSkewHermitian S := hg_sub hSg
  have hS_comm : S * J = J * S := sub_eq_zero.1 (hg_comm S hSg)
  let gS : U →L[ℝ] U := (g_inv : U →L[ℝ] U) * S * (g_inv : U →L[ℝ] U)
  have hgS_skew : IsExpSkewHermitian gS := by
    have hsymm : g_inv.symm = g_inv := by ext u; exact g_inv.injective (by simp [hg2])
    simpa [gS, hsymm] using isExpSkewHermitian_conj g_inv hS_skew
  let S_odd : U →L[ℝ] U := (1 / 2 : ℝ) • (S - gS)
  have hSodd_skew : IsExpSkewHermitian S_odd :=
    hZ_lie.2.2.2.1 (1 / 2) _ (by
      rw [sub_eq_add_neg]; exact hZ_lie.2.2.1 _ hS_skew _ (by simpa using hZ_lie.2.2.2.1 (-1 : ℝ) _ hgS_skew))
  have hSodd_g : (g_inv : U →L[ℝ] U) * S_odd = -(S_odd * (g_inv : U →L[ℝ] U)) := by
    ext u
    change g_inv ((1 / 2 : ℝ) • (S u - g_inv (S (g_inv u)))) =
      -((1 / 2 : ℝ) • (S (g_inv u) - g_inv (S (g_inv (g_inv u)))))
    rw [map_smul, map_sub, hg2, hg2, ← smul_neg, neg_sub]
  have hSodd_J : opBracket S_odd J = 0 := by
    have hgS_J : gS * J = J * gS := by
      ext u
      have h2 : g_inv (J u) = J (g_inv u) := DFunLike.congr_fun hgJ u
      have h3 : S (J (g_inv u)) = J (S (g_inv u)) := DFunLike.congr_fun hS_comm (g_inv u)
      have h4 : g_inv (J (S (g_inv u))) = J (g_inv (S (g_inv u))) := DFunLike.congr_fun hgJ (S (g_inv u))
      change g_inv (S (g_inv (J u))) = J (g_inv (S (g_inv u)))
      rw [h2, h3, h4]
    apply sub_eq_zero.2
    simp only [S_odd, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hS_comm, hgS_J]
  have hSodd_u : S_odd u_lam = y.1 := by
    have hS_u : S u_lam = y.1 := by
      have h1 := congrArg (fun v : U => ‖u_lam‖ • v) hSu_hat
      simp only [u_hat, map_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul] at h1
      exact h1
    change (1 / 2 : ℝ) • (S u_lam - g_inv (S (g_inv u_lam))) = y.1
    rw [hu_lam_g, hS_u, (mem_invNegSubspace_iff g_inv _).1 y.2, sub_neg_eq_add,
      ← two_smul ℝ, smul_smul]; norm_num
  obtain ⟨hSx_mem, hSw_eq'⟩ := hSw_eq S_odd ⟨hSodd_skew, hSodd_g⟩ hSodd_J
  refine ⟨⟨⟨S_odd x, hSx_mem⟩⟩, ?_⟩
  apply ComplexStruct.ext; apply Subtype.ext
  change (Mz ⟨S_odd x, hSx_mem⟩).1 - (lam.re • S_odd x + lam.im • (Jneg ⟨S_odd x, hSx_mem⟩).1) = y.1
  rw [← hSw_eq', invRestrictNeg_apply_of_comm hg2 hgJ]
  have hSodd_Jx : S_odd (J x) = J (S_odd x) := DFunLike.congr_fun (sub_eq_zero.1 hSodd_J) x
  calc S_odd wU - (lam.re • S_odd x + lam.im • J (S_odd x))
      = S_odd (wU - (lam.re • x + lam.im • J x)) := by
        rw [map_sub, map_add, map_smul, map_smul, hSodd_Jx]
    _ = y.1 := hSodd_u

end HermitianProjKillB4A

end MicrotransitiveBanachSpacesAreHilbert.Problem15


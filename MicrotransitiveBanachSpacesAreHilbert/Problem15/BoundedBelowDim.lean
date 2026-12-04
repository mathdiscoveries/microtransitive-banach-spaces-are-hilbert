/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.BanachUltrapowerProps
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.ComplexHilbertIso
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Part I Lemma 6 (and Part II A1.5(1)): Bounded-Below Skew-Hermitian Lie Subalgebras

Pure-kernel formalization of Part I Lemma 6 using ONLY `SinclairSpectralRadius` (`C5`) —
avoiding Gelfand theory, Haar measure, Bochner integrals, and Peter–Weyl:

1. `TaylorComplex E`: Taylor complexification `E ⊕ i E` with norm
   `‖x + i y‖ = sup_θ ‖cos θ • x + sin θ • y‖`, exact norm preservation `‖T_ℂ‖ = ‖T‖`,
   exact lower-bound preservation, and conjugation symmetry (also shared with the involution-ideal analysis).
2. Integral-free spectral localization: `IsExpSkewHermitian S → spectrum ℂ (complexifyCLM S) ⊆ i ℝ`
   via the algebraic identity `(S_ℂ - lam) * Q_t = exp(t(S_ℂ - lam)) - 1` + Neumann series, and
   `frontier (spectrum ℂ T) ⊆ σ_ap(T)`.
3. Step 1: Every nonzero `S ∈ g` (and in `g^𝒰`) has `S_ℂ` invertible.
4. Step 2: One-dimensional centralizers `ker(ad A|_{g^𝒰}) = ℝ A` via eigenspace restriction in a
   second ultrapower (zero Gelfand theory).
5. Step 3: `SinclairSpectralRadius` (`C5`) extracts an `su(2)` triple `e₁, e₂, e₃ ∈ g^𝒰`
   whenever `dim_ℝ g ≥ 2`.
6. Step 4: Pure-algebra `sl_2` highest-weight ladder on the quotient `g^𝒰 / s` + the Lie
   automorphism `τ = exp(2π ad(e₁))` kills all integer spins and half-integer spins (`j ≥ 3/2`
   by rank-nullity, `j = 1/2` by a 3-term Jacobi identity giving `(3/2) r v₁ = 0`), forcing
   `dim_ℝ g ∈ {1, 3}` (and yielding `e₁, e₂, e₃ ∈ g` itself when `dim_ℝ g = 3`).
7. Exports `BoundedBelowDimSpanStatement` and
   `p15_boundedBelowDim : SinclairSpectralRadius → BoundedBelowDimSpanStatement`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology

universe u

/-! ## 1. `NormedWrap` and Taylor Complexification of a Real Banach Space -/

/-- Thin wrapper around a real normed space `E` carrying ONLY the metric-induced
`NormedAddCommGroup` / `NormedSpace ℝ` / `CompleteSpace` instances. This eliminates
`ContinuousLinearMap.instTopologicalSpace`, `instTopologicalSpaceSubtype`, and
`QuotientModule.instTopologicalSpace` diamonds in Lean 4.35 `module` mode when taking
operator algebras `NormedWrap E →L[ℝ] NormedWrap E` and `NormedSpace.exp`. -/
@[ext]
structure NormedWrap (E : Type u) where
  val : E

namespace NormedWrap

section Basic
variable {E : Type u} [NormedAddCommGroup E]

instance : Zero (NormedWrap E) := ⟨⟨0⟩⟩
instance : Add (NormedWrap E) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (NormedWrap E) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (NormedWrap E) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : Norm (NormedWrap E) := ⟨fun x => ‖x.val‖⟩

@[simp] theorem zero_val : (0 : NormedWrap E).val = 0 := rfl
@[simp] theorem add_val (x y : NormedWrap E) : (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val (x : NormedWrap E) : (-x).val = -x.val := rfl
@[simp] theorem sub_val (x y : NormedWrap E) : (x - y).val = x.val - y.val := rfl
@[simp] theorem norm_def (x : NormedWrap E) : ‖x‖ = ‖x.val‖ := rfl

instance : AddCommGroup (NormedWrap E) where
  add_assoc a b c := by ext; exact add_assoc a.val b.val c.val
  zero_add a := by ext; exact zero_add a.val
  add_zero a := by ext; exact add_zero a.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext; exact neg_add_cancel a.val
  add_comm a b := by ext; exact add_comm a.val b.val
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg a.val b.val

instance : NormedAddCommGroup (NormedWrap E) where
  dist x y := ‖x - y‖
  dist_self x := by change ‖x.val - x.val‖ = 0; rw [sub_self, norm_zero]
  dist_comm x y := by change ‖x.val - y.val‖ = ‖y.val - x.val‖; exact norm_sub_rev x.val y.val
  dist_triangle x y z := by
    change ‖x.val - z.val‖ ≤ ‖x.val - y.val‖ + ‖y.val - z.val‖
    exact norm_sub_le_norm_sub_add_norm_sub x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by
    ext; exact sub_eq_zero.mp (norm_eq_zero.mp h)
  dist_eq x y := by
    change ‖x.val - y.val‖ = ‖-x.val + y.val‖
    rw [show -x.val + y.val = -(x.val - y.val) by abel, norm_neg]

instance [CompleteSpace E] : CompleteSpace (NormedWrap E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hval : CauchySeq (fun n => (u n).val) :=
    Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have h := hN m hm n hn
      rw [dist_eq_norm] at h ⊢
      exact h
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hval
  refine ⟨⟨x⟩, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [dist_eq_norm] at h ⊢
  exact h

end Basic

section RealSpace
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : SMul ℝ (NormedWrap E) := ⟨fun r x => ⟨r • x.val⟩⟩

@[simp] theorem smul_val (r : ℝ) (x : NormedWrap E) : (r • x).val = r • x.val := rfl

instance : NormedSpace ℝ (NormedWrap E) where
  one_smul x := by ext; exact one_smul ℝ x.val
  mul_smul r s x := by ext; exact mul_smul r s x.val
  smul_zero r := by ext; exact smul_zero r
  smul_add r x y := by ext; exact smul_add r x.val y.val
  add_smul r s x := by ext; exact add_smul r s x.val
  zero_smul x := by ext; exact zero_smul ℝ x.val
  norm_smul_le r x := by
    change ‖r • x.val‖ ≤ ‖r‖ * ‖x.val‖
    exact norm_smul_le r x.val

/-- Continuous linear map unpacking `NormedWrap E →L[ℝ] E`. -/
noncomputable def unpackL : NormedWrap E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := NormedWrap.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by rw [one_mul]; exact le_rfl)

/-- Continuous linear map packing `E →L[ℝ] NormedWrap E`. -/
noncomputable def packL : E →L[ℝ] NormedWrap E :=
  LinearMap.mkContinuous
    { toFun := NormedWrap.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by rw [one_mul]; exact le_rfl)

@[simp] theorem unpackL_apply (x : NormedWrap E) : unpackL x = x.val := rfl
@[simp] theorem packL_apply (x : E) : packL x = ⟨x⟩ := rfl

end RealSpace

end NormedWrap

/-- Diamond-free wrapper for a closed real linear subspace `S ⊆ E` (avoiding `Submodule`/`Subtype`
`NormedAddCommGroup` typeclass diamonds in Lean 4.35 `module` mode). -/
@[ext]
structure ClosedSubWrap {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (hS_cl : IsClosed S) (hS_0 : (0 : E) ∈ S)
    (hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hS_smul : ∀ (r : ℝ), ∀ x ∈ S, r • x ∈ S) where
  val : E
  mem : val ∈ S

namespace ClosedSubWrap

section Instances
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : Set E} {hS_cl : IsClosed S} {hS_0 : (0 : E) ∈ S}
variable {hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S}
variable {hS_smul : ∀ (r : ℝ), ∀ x ∈ S, r • x ∈ S}

instance : Zero (ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) := ⟨⟨0, hS_0⟩⟩
instance : Add (ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) :=
  ⟨fun x y => ⟨x.val + y.val, hS_add x.val x.mem y.val y.mem⟩⟩
instance : Neg (ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) :=
  ⟨fun x => ⟨-x.val, by simpa [neg_one_smul] using hS_smul (-1) x.val x.mem⟩⟩
instance : Sub (ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) :=
  ⟨fun x y => ⟨x.val - y.val, by
    rw [sub_eq_add_neg]
    exact hS_add x.val x.mem (-y.val) (by simpa [neg_one_smul] using hS_smul (-1) y.val y.mem)⟩⟩
instance : SMul ℝ (ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) :=
  ⟨fun r x => ⟨r • x.val, hS_smul r x.val x.mem⟩⟩
instance : Norm (ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) := ⟨fun x => ‖x.val‖⟩

@[simp] theorem zero_val : (0 : ClosedSubWrap S hS_cl hS_0 hS_add hS_smul).val = 0 := rfl
@[simp] theorem add_val (x y : ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) :
    (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val (x : ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) :
    (-x).val = -x.val := rfl
@[simp] theorem sub_val (x y : ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) :
    (x - y).val = x.val - y.val := rfl
@[simp] theorem smul_val (r : ℝ) (x : ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) :
    (r • x).val = r • x.val := rfl
@[simp] theorem norm_def (x : ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) : ‖x‖ = ‖x.val‖ := rfl

instance : AddCommGroup (ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) where
  add_assoc a b c := ClosedSubWrap.ext (add_assoc a.val b.val c.val)
  zero_add a := ClosedSubWrap.ext (zero_add a.val)
  add_zero a := ClosedSubWrap.ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ClosedSubWrap.ext (neg_add_cancel a.val)
  add_comm a b := ClosedSubWrap.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := ClosedSubWrap.ext (sub_eq_add_neg a.val b.val)

instance : NormedAddCommGroup (ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) where
  dist x y := ‖x - y‖
  dist_self x := by change ‖x.val - x.val‖ = 0; rw [sub_self, norm_zero]
  dist_comm x y := by change ‖x.val - y.val‖ = ‖y.val - x.val‖; exact norm_sub_rev x.val y.val
  dist_triangle x y z := by
    change ‖x.val - z.val‖ ≤ ‖x.val - y.val‖ + ‖y.val - z.val‖
    exact norm_sub_le_norm_sub_add_norm_sub x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := ClosedSubWrap.ext (sub_eq_zero.mp (norm_eq_zero.mp h))
  dist_eq x y := by
    change ‖x.val - y.val‖ = ‖-x.val + y.val‖
    rw [show -x.val + y.val = -(x.val - y.val) by abel, norm_neg]

instance : NormedSpace ℝ (ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) where
  one_smul x := ClosedSubWrap.ext (one_smul ℝ x.val)
  mul_smul r s x := ClosedSubWrap.ext (mul_smul r s x.val)
  smul_zero r := ClosedSubWrap.ext (smul_zero r)
  smul_add r x y := ClosedSubWrap.ext (smul_add r x.val y.val)
  add_smul r s x := ClosedSubWrap.ext (add_smul r s x.val)
  zero_smul x := ClosedSubWrap.ext (zero_smul ℝ x.val)
  norm_smul_le r x := norm_smul_le r x.val

instance [CompleteSpace E] : CompleteSpace (ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hval : CauchySeq (fun n => (u n).val) :=
    Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have h := hN m hm n hn
      rw [dist_eq_norm] at h ⊢
      exact h
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hval
  have hxS : x ∈ S := hS_cl.mem_of_tendsto hx (Eventually.of_forall fun n => (u n).mem)
  refine ⟨⟨x, hxS⟩, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [dist_eq_norm] at h ⊢
  exact h

noncomputable def unpackL : ClosedSubWrap S hS_cl hS_0 hS_add hS_smul →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := ClosedSubWrap.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by rw [one_mul]; rfl)

@[simp] theorem unpackL_apply (x : ClosedSubWrap S hS_cl hS_0 hS_add hS_smul) :
    unpackL x = x.val := rfl

end Instances

end ClosedSubWrap

/-- Complex version of `ClosedSubWrap`: a diamond-free wrapper for a closed complex linear
subspace `S ⊆ E`, so that `NormedSpace.exp` on its operator algebra synthesizes
`IsTopologicalRing` from the single normed structure. -/
@[ext]
structure ClosedSubWrapC {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Set E) (hS_cl : IsClosed S) (hS_0 : (0 : E) ∈ S)
    (hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hS_smul : ∀ (r : ℂ), ∀ x ∈ S, r • x ∈ S) where
  val : E
  mem : val ∈ S

namespace ClosedSubWrapC

section Instances
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S : Set E} {hS_cl : IsClosed S} {hS_0 : (0 : E) ∈ S}
variable {hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S}
variable {hS_smul : ∀ (r : ℂ), ∀ x ∈ S, r • x ∈ S}

instance : Zero (ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) := ⟨⟨0, hS_0⟩⟩
instance : Add (ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) :=
  ⟨fun x y => ⟨x.val + y.val, hS_add x.val x.mem y.val y.mem⟩⟩
instance : Neg (ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) :=
  ⟨fun x => ⟨-x.val, by simpa [neg_one_smul] using hS_smul (-1) x.val x.mem⟩⟩
instance : Sub (ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) :=
  ⟨fun x y => ⟨x.val - y.val, by
    rw [sub_eq_add_neg]
    exact hS_add x.val x.mem (-y.val) (by simpa [neg_one_smul] using hS_smul (-1) y.val y.mem)⟩⟩
instance : SMul ℂ (ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) :=
  ⟨fun r x => ⟨r • x.val, hS_smul r x.val x.mem⟩⟩
instance : Norm (ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) := ⟨fun x => ‖x.val‖⟩

@[simp] theorem zero_val : (0 : ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul).val = 0 := rfl
@[simp] theorem add_val (x y : ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) :
    (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val (x : ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) :
    (-x).val = -x.val := rfl
@[simp] theorem sub_val (x y : ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) :
    (x - y).val = x.val - y.val := rfl
@[simp] theorem smul_val (r : ℂ) (x : ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) :
    (r • x).val = r • x.val := rfl
@[simp] theorem norm_def (x : ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) : ‖x‖ = ‖x.val‖ := rfl

instance : AddCommGroup (ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) where
  add_assoc a b c := ClosedSubWrapC.ext (add_assoc a.val b.val c.val)
  zero_add a := ClosedSubWrapC.ext (zero_add a.val)
  add_zero a := ClosedSubWrapC.ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ClosedSubWrapC.ext (neg_add_cancel a.val)
  add_comm a b := ClosedSubWrapC.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := ClosedSubWrapC.ext (sub_eq_add_neg a.val b.val)

instance : NormedAddCommGroup (ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) where
  dist x y := ‖x - y‖
  dist_self x := by change ‖x.val - x.val‖ = 0; rw [sub_self, norm_zero]
  dist_comm x y := by change ‖x.val - y.val‖ = ‖y.val - x.val‖; exact norm_sub_rev x.val y.val
  dist_triangle x y z := by
    change ‖x.val - z.val‖ ≤ ‖x.val - y.val‖ + ‖y.val - z.val‖
    exact norm_sub_le_norm_sub_add_norm_sub x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := ClosedSubWrapC.ext (sub_eq_zero.mp (norm_eq_zero.mp h))
  dist_eq x y := by
    change ‖x.val - y.val‖ = ‖-x.val + y.val‖
    rw [show -x.val + y.val = -(x.val - y.val) by abel, norm_neg]

instance : NormedSpace ℂ (ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) where
  one_smul x := ClosedSubWrapC.ext (one_smul ℂ x.val)
  mul_smul r s x := ClosedSubWrapC.ext (mul_smul r s x.val)
  smul_zero r := ClosedSubWrapC.ext (smul_zero r)
  smul_add r x y := ClosedSubWrapC.ext (smul_add r x.val y.val)
  add_smul r s x := ClosedSubWrapC.ext (add_smul r s x.val)
  zero_smul x := ClosedSubWrapC.ext (zero_smul ℂ x.val)
  norm_smul_le r x := norm_smul_le r x.val

instance [CompleteSpace E] : CompleteSpace (ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hval : CauchySeq (fun n => (u n).val) :=
    Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have h := hN m hm n hn
      rw [dist_eq_norm] at h ⊢
      exact h
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hval
  have hxS : x ∈ S := hS_cl.mem_of_tendsto hx (Eventually.of_forall fun n => (u n).mem)
  refine ⟨⟨x, hxS⟩, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [dist_eq_norm] at h ⊢
  exact h

noncomputable def unpackL : ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := ClosedSubWrapC.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by rw [one_mul]; rfl)

@[simp] theorem unpackL_apply (x : ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul) :
    unpackL x = x.val := rfl

end Instances

end ClosedSubWrapC

/-- Pure-kernel continuity of `NormedSpace.exp` on any real Banach algebra (no `NormedAlgebra ℚ`). -/
private theorem bbd_continuous_exp_real {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] :
    Continuous (NormedSpace.exp : A → A) := by
  rw [Metric.continuous_iff]
  intro X ε hε
  let M : ℝ := ‖X‖ + 1
  have hM_nn : 0 ≤ M := by positivity
  let L : ℝ := Real.exp M
  have hL_pos : 0 < L := Real.exp_pos M
  refine ⟨min 1 (ε / (L + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), fun Y hYX => ?_⟩
  rw [dist_eq_norm] at hYX ⊢
  have hYX1 : ‖Y - X‖ < 1 := lt_of_lt_of_le hYX (min_le_left _ _)
  have hYX2 : ‖Y - X‖ < ε / (L + 1) := lt_of_lt_of_le hYX (min_le_right _ _)
  have hXM : ‖X‖ ≤ M := by linarith
  have hYM : ‖Y‖ ≤ M := by
    have h1 : ‖Y‖ ≤ ‖X‖ + ‖Y - X‖ := by
      have : Y = X + (Y - X) := by abel
      calc ‖Y‖ = ‖X + (Y - X)‖ := congrArg norm this
        _ ≤ ‖X‖ + ‖Y - X‖ := norm_add_le _ _
    linarith
  have hpow_diff : ∀ k : ℕ, 1 ≤ k → ‖Y ^ k - X ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖Y - X‖ := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => simp
    | succ m ih =>
        have hsplit : Y ^ (m + 1 + 1) - X ^ (m + 1 + 1) =
            Y * (Y ^ (m + 1) - X ^ (m + 1)) + (Y - X) * X ^ (m + 1) := by
          rw [pow_succ' Y (m + 1), pow_succ' X (m + 1), mul_sub, sub_mul, sub_add_sub_cancel]
        rw [hsplit]
        have h1 : ‖Y * (Y ^ (m + 1) - X ^ (m + 1))‖ ≤ ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖Y - X‖ := by
          calc ‖Y * (Y ^ (m + 1) - X ^ (m + 1))‖
              ≤ ‖Y‖ * ‖Y ^ (m + 1) - X ^ (m + 1)‖ := norm_mul_le _ _
            _ ≤ M * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖Y - X‖) :=
                mul_le_mul hYM (ih (Nat.succ_pos m)) (norm_nonneg _) hM_nn
            _ = ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖Y - X‖ := by rw [pow_succ']; ring
        have h2 : ‖(Y - X) * X ^ (m + 1)‖ ≤ M ^ (m + 1) * ‖Y - X‖ := by
          calc ‖(Y - X) * X ^ (m + 1)‖
              ≤ ‖Y - X‖ * ‖X ^ (m + 1)‖ := norm_mul_le _ _
            _ ≤ ‖Y - X‖ * ‖X‖ ^ (m + 1) :=
                mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.succ_pos m)) (norm_nonneg _)
            _ ≤ ‖Y - X‖ * M ^ (m + 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg X) hXM _) (norm_nonneg _)
            _ = M ^ (m + 1) * ‖Y - X‖ := mul_comm _ _
        have hadd := norm_add_le (Y * (Y ^ (m + 1) - X ^ (m + 1))) ((Y - X) * X ^ (m + 1))
        simp only [Nat.add_sub_cancel] at h1 ⊢
        push_cast at h1 ⊢
        linarith
  have hsumm : ∀ Z : A, Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • Z ^ k) := fun Z => by
    refine Summable.of_norm_bounded_eventually_nat
      (g := fun k : ℕ => ‖Z‖ ^ k / (k.factorial : ℝ)) (Real.summable_pow_div_factorial ‖Z‖) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' Z hk) (by positivity)
  have hsub : NormedSpace.exp Y - NormedSpace.exp X =
      ∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (Y ^ k - X ^ k) := by
    rw [BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) Y,
      BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) X, ← (hsumm Y).tsum_sub (hsumm X)]
    refine tsum_congr fun k => by rw [smul_sub]
  let g : ℕ → ℝ := fun k => if k = 0 then 0 else (M ^ (k - 1) / ((k - 1).factorial : ℝ)) * ‖Y - X‖
  have hg_summ : Summable g := by
    have h1 : Summable (fun m : ℕ => (M ^ m / (m.factorial : ℝ)) * ‖Y - X‖) :=
      (Real.summable_pow_div_factorial M).mul_right ‖Y - X‖
    rw [← summable_nat_add_iff 1]
    simpa [g] using h1
  have hg_tsum : ∑' k : ℕ, g k = L * ‖Y - X‖ := by
    rw [hg_summ.tsum_eq_zero_add]
    have h0 : g 0 = 0 := rfl
    rw [h0, zero_add]
    have h1 : (fun m : ℕ => g (m + 1)) = fun m : ℕ => (M ^ m / (m.factorial : ℝ)) * ‖Y - X‖ := by
      ext m; simp [g]
    rw [h1, tsum_mul_right, ← BanachUltrapower.real_exp_eq_tsum_div M]
  have hterm : ∀ k : ℕ, ‖(k.factorial : ℝ)⁻¹ • (Y ^ k - X ^ k)‖ ≤ g k := fun k => by
    cases k with
    | zero => simp [g]
    | succ m =>
        simp only [g, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 := hpow_diff (m + 1) (Nat.succ_pos m)
        simp only [Nat.add_sub_cancel] at h1
        calc ((m + 1).factorial : ℝ)⁻¹ * ‖Y ^ (m + 1) - X ^ (m + 1)‖
            ≤ ((m + 1).factorial : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖Y - X‖) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (M ^ m / (m.factorial : ℝ)) * ‖Y - X‖ := by
              rw [Nat.factorial_succ, Nat.cast_mul]
              have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
              field_simp [hm1, hmf]
  have hle : ‖NormedSpace.exp Y - NormedSpace.exp X‖ ≤ L * ‖Y - X‖ := by
    rw [hsub, ← hg_tsum]
    exact (norm_tsum_le_tsum_norm (hg_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hterm)).trans
      (Summable.tsum_le_tsum hterm (hg_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hterm) hg_summ)
  have hlt : L * ‖Y - X‖ < ε := by
    have h1 : ‖Y - X‖ * (L + 1) < ε := (lt_div_iff₀ (by linarith)).mp hYX2
    nlinarith [norm_nonneg (Y - X)]
  exact hle.trans_lt hlt

/-- Pure-kernel nonemptiness of the complex spectrum via Liouville's theorem
(`Differentiable.apply_eq_apply_of_bounded`), avoiding `GelfandFormula` import dependencies. -/
theorem spectrum_nonempty_complex {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [Nontrivial A] (a : A) : (spectrum ℂ a).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hunit : ∀ z : ℂ, IsUnit (z • (1 : A) - a) := fun z => by
    have hnot : z ∉ spectrum ℂ a := by rw [hempty]; exact Set.notMem_empty z
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not] at hnot
    exact hnot
  choose u hu using hunit
  let R : ℂ → A := fun z => (u z).inv
  have hmulL : ∀ z : ℂ, (z • (1 : A) - a) * R z = 1 := fun z => by
    rw [← hu z]; exact (u z).val_inv
  have hmulR : ∀ z : ℂ, R z * (z • (1 : A) - a) = 1 := fun z => by
    rw [← hu z]; exact (u z).inv_val
  have hres : ∀ w z : ℂ, R w - R z = -((w - z) • (R w * R z)) := fun w z => by
    have h1 : R w - R z = R w * ((z • (1 : A) - a) - (w • (1 : A) - a)) * R z := by
      rw [mul_sub, sub_mul, mul_assoc (R w), hmulL z, mul_one, hmulR w, one_mul]
    have h2 : (z • (1 : A) - a) - (w • (1 : A) - a) = -((w - z) • (1 : A)) := by
      rw [sub_smul]; abel
    rw [h1, h2, mul_neg, neg_mul, mul_smul_comm, mul_one, smul_mul_assoc]
  have hcont : Continuous R := by
    rw [Metric.continuous_iff]
    intro z ε hε
    let K : ℝ := ‖R z‖ + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨min (1 / (2 * K)) (ε / (2 * K ^ 2)), lt_min (by positivity) (by positivity), fun w hwz => ?_⟩
    rw [dist_eq_norm] at hwz ⊢
    have h1 : ‖w - z‖ < 1 / (2 * K) := lt_of_lt_of_le hwz (min_le_left _ _)
    have h2 : ‖w - z‖ < ε / (2 * K ^ 2) := lt_of_lt_of_le hwz (min_le_right _ _)
    have hprod : ‖w - z‖ * ‖R z‖ ≤ 1 / 2 := by
      have hlt : ‖w - z‖ * (2 * K) < 1 := (lt_div_iff₀ (by positivity)).mp h1
      nlinarith [norm_nonneg (w - z), norm_nonneg (R z)]
    have hRw_le : ‖R w‖ ≤ 2 * ‖R z‖ := by
      have htri : ‖R w‖ ≤ ‖R z‖ + ‖R w - R z‖ := by
        have : R w = R z + (R w - R z) := by abel
        calc ‖R w‖ = ‖R z + (R w - R z)‖ := congrArg norm this
          _ ≤ ‖R z‖ + ‖R w - R z‖ := norm_add_le _ _
      have hdiff : ‖R w - R z‖ ≤ ‖w - z‖ * ‖R w‖ * ‖R z‖ := by
        rw [hres w z, norm_neg, norm_smul]
        calc ‖w - z‖ * ‖R w * R z‖ ≤ ‖w - z‖ * (‖R w‖ * ‖R z‖) :=
              mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
          _ = ‖w - z‖ * ‖R w‖ * ‖R z‖ := by ring
      have : ‖w - z‖ * ‖R w‖ * ‖R z‖ ≤ (1 / 2) * ‖R w‖ := by
        calc ‖w - z‖ * ‖R w‖ * ‖R z‖ = (‖w - z‖ * ‖R z‖) * ‖R w‖ := by ring
          _ ≤ (1 / 2) * ‖R w‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      linarith
    have hdiff : ‖R w - R z‖ ≤ 2 * K ^ 2 * ‖w - z‖ := by
      rw [hres w z, norm_neg, norm_smul]
      have h3 : ‖R w * R z‖ ≤ ‖R w‖ * ‖R z‖ := norm_mul_le _ _
      have h4 : ‖R w‖ * ‖R z‖ ≤ 2 * K ^ 2 := by nlinarith [norm_nonneg (R z), norm_nonneg (R w)]
      calc ‖w - z‖ * ‖R w * R z‖ ≤ ‖w - z‖ * (2 * K ^ 2) :=
            mul_le_mul_of_nonneg_left (h3.trans h4) (norm_nonneg _)
        _ = 2 * K ^ 2 * ‖w - z‖ := mul_comm _ _
    have hlt : 2 * K ^ 2 * ‖w - z‖ < ε := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K ^ 2)).mp h2
      linarith
    exact hdiff.trans_lt hlt
  have hdiff : Differentiable ℂ R := fun z => by
    refine HasDerivAt.differentiableAt (f' := -(R z * R z)) ?_
    rw [hasDerivAt_iff_tendsto_slope]
    have ht : Tendsto (fun w : ℂ => -(R w * R z)) (nhdsWithin z {z}ᶜ) (nhds (-(R z * R z))) :=
      (((hcont.mul continuous_const).neg).tendsto z).mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hw
    have hwz : w - z ≠ 0 := sub_ne_zero.mpr hw
    simp only [slope_def_module]
    rw [hres w z, smul_neg, smul_smul, inv_mul_cancel₀ hwz, one_smul]
  have hfar : ∀ z : ℂ, 2 * ‖a‖ + 1 ≤ ‖z‖ → ‖R z‖ ≤ 2 * ‖(1 : A)‖ / ‖z‖ := fun z hz => by
    have hz_pos : 0 < ‖z‖ := by linarith [norm_nonneg a]
    have heq : z • R z = 1 + a * R z := by
      have h := hmulL z
      rw [sub_mul, smul_mul_assoc, one_mul] at h
      exact eq_add_of_sub_eq h
    have hnorm : ‖z‖ * ‖R z‖ ≤ ‖(1 : A)‖ + ‖a‖ * ‖R z‖ := by
      calc ‖z‖ * ‖R z‖ = ‖z • R z‖ := (norm_smul z (R z)).symm
        _ = ‖(1 : A) + a * R z‖ := by rw [heq]
        _ ≤ ‖(1 : A)‖ + ‖a * R z‖ := norm_add_le _ _
        _ ≤ ‖(1 : A)‖ + ‖a‖ * ‖R z‖ := by linarith [norm_mul_le a (R z)]
    have hhalf : (1 / 2 : ℝ) * ‖z‖ * ‖R z‖ ≤ ‖(1 : A)‖ := by nlinarith [norm_nonneg (R z)]
    rw [le_div_iff₀ hz_pos]
    linarith
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (2 * ‖a‖ + 1)) := isCompact_closedBall 0 _
  obtain ⟨z₀, _, hz₀_max⟩ := hcomp.exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩ (continuous_norm.comp hcont).continuousOn
  have hbdd : Bornology.IsBounded (Set.range R) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max ‖R z₀‖ (2 * ‖(1 : A)‖), ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hle : ‖z‖ ≤ 2 * ‖a‖ + 1
    · have hmem : z ∈ Metric.closedBall (0 : ℂ) (2 * ‖a‖ + 1) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hle
      exact (hz₀_max hmem).trans (le_max_left _ _)
    · push Not at hle
      have h1 : 1 ≤ ‖z‖ := by linarith [norm_nonneg a]
      have h2 := hfar z hle.le
      have h3 : 2 * ‖(1 : A)‖ / ‖z‖ ≤ 2 * ‖(1 : A)‖ :=
        div_le_self (by positivity) h1
      exact (h2.trans h3).trans (le_max_right _ _)
  have hconst : ∀ z : ℂ, R z = R 0 := fun z => hdiff.apply_eq_apply_of_bounded hbdd z 0
  have hR0_zero : ‖R 0‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let r : ℝ := max (2 * ‖a‖ + 1) (2 * ‖(1 : A)‖ / ε + 1)
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * ‖a‖ + 1) (le_max_left _ _)
    let z : ℂ := (r : ℂ)
    have hzn : ‖z‖ = r := by simp [z, Complex.norm_real, abs_of_pos hr_pos]
    rw [← hconst z]
    refine (hfar z (by rw [hzn]; exact le_max_left _ _)).trans ?_
    rw [hzn, div_le_iff₀ hr_pos]
    have hge : 2 * ‖(1 : A)‖ / ε < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hge2 : 2 * ‖(1 : A)‖ < ε * r := by
      have := (div_lt_iff₀ hε).mp hge; linarith
    linarith
  have hR0 : R 0 = 0 := norm_eq_zero.mp hR0_zero
  have h10 : (1 : A) = 0 := by
    have h := hmulL 0
    rw [hR0, mul_zero] at h
    exact h.symm
  exact one_ne_zero h10

section TaylorComplexification

/-- The Taylor complexification `E ⊕ i E` of a real normed space `E`, equipped with
the projective/Taylor norm `‖x + i y‖ = sup_θ ‖cos θ • x + sin θ • y‖`. -/
@[ext]
structure TaylorComplex (E : Type u) where
  re : E
  im : E

namespace TaylorComplex

variable {E : Type u} [NormedAddCommGroup E]

instance : Zero (TaylorComplex E) := ⟨⟨0, 0⟩⟩
instance : Add (TaylorComplex E) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg (TaylorComplex E) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub (TaylorComplex E) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩

@[simp] theorem zero_re : (0 : TaylorComplex E).re = 0 := rfl
@[simp] theorem zero_im : (0 : TaylorComplex E).im = 0 := rfl
@[simp] theorem add_re (z w : TaylorComplex E) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : TaylorComplex E) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : TaylorComplex E) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : TaylorComplex E) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : TaylorComplex E) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : TaylorComplex E) : (z - w).im = z.im - w.im := rfl

instance : AddCommGroup (TaylorComplex E) where
  add_assoc a b c := TaylorComplex.ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)
  zero_add a := TaylorComplex.ext (zero_add a.re) (zero_add a.im)
  add_zero a := TaylorComplex.ext (add_zero a.re) (add_zero a.im)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := TaylorComplex.ext (neg_add_cancel a.re) (neg_add_cancel a.im)
  add_comm a b := TaylorComplex.ext (add_comm a.re b.re) (add_comm a.im b.im)
  sub_eq_add_neg a b := TaylorComplex.ext (sub_eq_add_neg a.re b.re) (sub_eq_add_neg a.im b.im)

/-- Complex conjugation on `TaylorComplex E`. -/
def conj (z : TaylorComplex E) : TaylorComplex E := ⟨z.re, -z.im⟩

@[simp] theorem conj_re (z : TaylorComplex E) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : TaylorComplex E) : (conj z).im = -z.im := rfl
@[simp] theorem conj_conj (z : TaylorComplex E) : conj (conj z) = z :=
  TaylorComplex.ext rfl (neg_neg z.im)
@[simp] theorem conj_add (z w : TaylorComplex E) : conj (z + w) = conj z + conj w :=
  TaylorComplex.ext rfl (neg_add z.im w.im)
@[simp] theorem conj_neg (z : TaylorComplex E) : conj (-z) = -conj z :=
  TaylorComplex.ext rfl rfl
@[simp] theorem conj_sub (z w : TaylorComplex E) : conj (z - w) = conj z - conj w :=
  TaylorComplex.ext rfl (by simp [sub_eq_add_neg, add_comm])

variable [NormedSpace ℝ E]

instance : SMul ℝ (TaylorComplex E) := ⟨fun r z => ⟨r • z.re, r • z.im⟩⟩

instance : SMul ℂ (TaylorComplex E) :=
  ⟨fun c z => ⟨c.re • z.re - c.im • z.im, c.im • z.re + c.re • z.im⟩⟩

@[simp] theorem smul_real_re (r : ℝ) (z : TaylorComplex E) : (r • z).re = r • z.re := rfl
@[simp] theorem smul_real_im (r : ℝ) (z : TaylorComplex E) : (r • z).im = r • z.im := rfl
@[simp] theorem smul_re (c : ℂ) (z : TaylorComplex E) :
    (c • z).re = c.re • z.re - c.im • z.im := rfl
@[simp] theorem smul_im (c : ℂ) (z : TaylorComplex E) :
    (c • z).im = c.im • z.re + c.re • z.im := rfl

@[simp] theorem conj_smul (c : ℂ) (z : TaylorComplex E) :
    conj (c • z) = starRingEnd ℂ c • conj z := by
  apply TaylorComplex.ext <;> simp [sub_eq_add_neg, add_comm]

instance : Module ℂ (TaylorComplex E) where
  one_smul z := by apply TaylorComplex.ext <;> simp
  mul_smul c d z := by
    apply TaylorComplex.ext
    · simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im, smul_sub, smul_add,
        sub_smul, add_smul, smul_smul]
      abel
    · simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im, smul_sub, smul_add,
        sub_smul, add_smul, smul_smul]
      abel
  smul_zero c := by apply TaylorComplex.ext <;> simp
  smul_add c z w := by
    apply TaylorComplex.ext <;> simp only [add_re, add_im, smul_re, smul_im, smul_add] <;> abel
  add_smul c d z := by
    apply TaylorComplex.ext <;> simp only [add_re, add_im, smul_re, smul_im, Complex.add_re,
      Complex.add_im, add_smul] <;> abel
  zero_smul z := by apply TaylorComplex.ext <;> simp

instance : Module ℝ (TaylorComplex E) where
  one_smul z := TaylorComplex.ext (one_smul ℝ z.re) (one_smul ℝ z.im)
  mul_smul r s z := TaylorComplex.ext (mul_smul r s z.re) (mul_smul r s z.im)
  smul_zero r := TaylorComplex.ext (smul_zero r) (smul_zero r)
  smul_add r z w := TaylorComplex.ext (smul_add r z.re w.re) (smul_add r z.im w.im)
  add_smul r s z := TaylorComplex.ext (add_smul r s z.re) (add_smul r s z.im)
  zero_smul z := TaylorComplex.ext (zero_smul ℝ z.re) (zero_smul ℝ z.im)

/-! Componentwise module identities on `TaylorComplex E`, for rewriting. -/

private theorem tc_neg_smul (c : ℂ) (z : TaylorComplex E) : (-c) • z = -(c • z) :=
  neg_smul c z

private theorem tc_neg_one_smul (z : TaylorComplex E) : (-1 : ℂ) • z = -z := by
  rw [tc_neg_smul, one_smul]

private theorem tc_smul_zero (c : ℂ) : c • (0 : TaylorComplex E) = 0 :=
  smul_zero c

private theorem tc_zero_smul (z : TaylorComplex E) : (0 : ℂ) • z = 0 :=
  zero_smul ℂ z

private theorem tc_add_smul (c d : ℂ) (z : TaylorComplex E) :
    (c + d) • z = c • z + d • z :=
  add_smul c d z

private theorem tc_sub_smul (c d : ℂ) (z : TaylorComplex E) :
    (c - d) • z = c • z - d • z :=
  sub_smul c d z

private theorem tc_smul_neg (c : ℂ) (z : TaylorComplex E) : c • -z = -(c • z) :=
  smul_neg c z

omit [NormedSpace ℝ E] in
private theorem tc_neg_neg (z : TaylorComplex E) : -(-z) = z :=
  TaylorComplex.ext (neg_neg z.re) (neg_neg z.im)

omit [NormedSpace ℝ E] in
private theorem tc_add_neg_cancel (z : TaylorComplex E) : z + -z = 0 :=
  TaylorComplex.ext (add_neg_cancel z.re) (add_neg_cancel z.im)

omit [NormedSpace ℝ E] in
private theorem tc_add_zero (z : TaylorComplex E) : z + 0 = z :=
  TaylorComplex.ext (add_zero z.re) (add_zero z.im)

omit [NormedSpace ℝ E] in
private theorem tc_zero_add (z : TaylorComplex E) : 0 + z = z :=
  TaylorComplex.ext (zero_add z.re) (zero_add z.im)

omit [NormedSpace ℝ E] in
private theorem tc_sub_self (z : TaylorComplex E) : z - z = 0 :=
  TaylorComplex.ext (sub_self z.re) (sub_self z.im)

omit [NormedSpace ℝ E] in
private theorem tc_conj_zero : TaylorComplex.conj (0 : TaylorComplex E) = 0 :=
  TaylorComplex.ext rfl neg_zero

private theorem tc_smul_add (c : ℂ) (z w : TaylorComplex E) :
    c • (z + w) = c • z + c • w :=
  smul_add c z w

/-- Real slice `cos θ • z.re + sin θ • z.im`. -/
noncomputable def slice (z : TaylorComplex E) (θ : ℝ) : E :=
  Real.cos θ • z.re + Real.sin θ • z.im

theorem norm_slice_le (z : TaylorComplex E) (θ : ℝ) :
    ‖slice z θ‖ ≤ ‖z.re‖ + ‖z.im‖ := by
  calc ‖Real.cos θ • z.re + Real.sin θ • z.im‖
      ≤ ‖Real.cos θ • z.re‖ + ‖Real.sin θ • z.im‖ := norm_add_le _ _
    _ = |Real.cos θ| * ‖z.re‖ + |Real.sin θ| * ‖z.im‖ := by simp [norm_smul]
    _ ≤ 1 * ‖z.re‖ + 1 * ‖z.im‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg _))
    _ = ‖z.re‖ + ‖z.im‖ := by ring

theorem bddAbove_slice_norms (z : TaylorComplex E) :
    BddAbove (Set.range fun θ : ℝ => ‖slice z θ‖) :=
  ⟨‖z.re‖ + ‖z.im‖, by rintro _ ⟨θ, rfl⟩; exact norm_slice_le z θ⟩

/-- The Taylor complexification norm `‖z‖ = sup_{θ : ℝ} ‖cos θ • z.re + sin θ • z.im‖`. -/
noncomputable instance : Norm (TaylorComplex E) :=
  ⟨fun z => sSup (Set.range fun θ : ℝ => ‖slice z θ‖)⟩

theorem norm_def (z : TaylorComplex E) :
    ‖z‖ = sSup (Set.range fun θ : ℝ => ‖slice z θ‖) := rfl

theorem norm_slice_le_norm (z : TaylorComplex E) (θ : ℝ) :
    ‖slice z θ‖ ≤ ‖z‖ :=
  le_csSup (bddAbove_slice_norms z) ⟨θ, rfl⟩

theorem norm_le_iff {z : TaylorComplex E} {C : ℝ} (_hC : 0 ≤ C) :
    ‖z‖ ≤ C ↔ ∀ θ : ℝ, ‖slice z θ‖ ≤ C := by
  constructor
  · intro h θ; exact (norm_slice_le_norm z θ).trans h
  · intro h
    exact csSup_le ⟨‖slice z 0‖, 0, rfl⟩ (by rintro _ ⟨θ, rfl⟩; exact h θ)

theorem norm_re_le (z : TaylorComplex E) : ‖z.re‖ ≤ ‖z‖ := by
  have h := norm_slice_le_norm z 0
  simpa [slice] using h

theorem norm_im_le (z : TaylorComplex E) : ‖z.im‖ ≤ ‖z‖ := by
  have h := norm_slice_le_norm z (Real.pi / 2)
  simpa [slice] using h

theorem norm_le_re_add_im (z : TaylorComplex E) : ‖z‖ ≤ ‖z.re‖ + ‖z.im‖ :=
  (norm_le_iff (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 (norm_slice_le z)

theorem norm_nonneg' (z : TaylorComplex E) : 0 ≤ ‖z‖ :=
  (norm_nonneg z.re).trans (norm_re_le z)

theorem norm_of_im_zero (x : E) : ‖(⟨x, 0⟩ : TaylorComplex E)‖ = ‖x‖ := by
  apply le_antisymm
  · exact (norm_le_re_add_im ⟨x, 0⟩).trans_eq (by simp)
  · exact norm_re_le ⟨x, 0⟩

theorem norm_conj (z : TaylorComplex E) : ‖conj z‖ = ‖z‖ := by
  apply le_antisymm
  · refine (norm_le_iff (norm_nonneg' z)).2 fun θ => ?_
    have h : slice (conj z) θ = slice z (-θ) := by
      simp [slice, Real.cos_neg, Real.sin_neg]
    rw [h]
    exact norm_slice_le_norm z (-θ)
  · refine (norm_le_iff (norm_nonneg' (conj z))).2 fun θ => ?_
    have h : slice z θ = slice (conj z) (-θ) := by
      simp [slice, Real.cos_neg, Real.sin_neg]
    rw [h]
    exact norm_slice_le_norm (conj z) (-θ)

theorem norm_zero' : ‖(0 : TaylorComplex E)‖ = 0 :=
  le_antisymm ((norm_le_re_add_im 0).trans_eq (by simp)) (norm_nonneg' 0)

theorem norm_add_le' (z w : TaylorComplex E) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := by
  refine (norm_le_iff (add_nonneg (norm_nonneg' z) (norm_nonneg' w))).2 fun θ => ?_
  have h : slice (z + w) θ = slice z θ + slice w θ := by
    simp only [slice, add_re, add_im, smul_add]; abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_slice_le_norm z θ) (norm_slice_le_norm w θ))

theorem norm_neg' (z : TaylorComplex E) : ‖-z‖ = ‖z‖ := by
  apply le_antisymm
  · refine (norm_le_iff (norm_nonneg' z)).2 fun θ => ?_
    have h : slice (-z) θ = -slice z θ := by simp only [slice, neg_re, neg_im, smul_neg]; abel
    rw [h, norm_neg]
    exact norm_slice_le_norm z θ
  · refine (norm_le_iff (norm_nonneg' (-z))).2 fun θ => ?_
    have h : slice z θ = -slice (-z) θ := by simp only [slice, neg_re, neg_im, smul_neg]; abel
    rw [h, norm_neg]
    exact norm_slice_le_norm (-z) θ

theorem eq_zero_of_norm_eq_zero' {z : TaylorComplex E} (h : ‖z‖ = 0) : z = 0 := by
  have hre : ‖z.re‖ = 0 := le_antisymm ((norm_re_le z).trans_eq h) (norm_nonneg _)
  have him : ‖z.im‖ = 0 := le_antisymm ((norm_im_le z).trans_eq h) (norm_nonneg _)
  ext
  · exact norm_eq_zero.mp hre
  · exact norm_eq_zero.mp him

noncomputable instance : NormedAddCommGroup (TaylorComplex E) where
  dist z w := ‖z - w‖
  dist_self z := by rw [sub_self]; exact norm_zero'
  dist_comm z w := by rw [← neg_sub]; exact norm_neg' (w - z)
  dist_triangle x y z := by
    have : x - z = (x - y) + (y - z) := by abel
    rw [this]; exact norm_add_le' _ _
  eq_of_dist_eq_zero {z w} h := sub_eq_zero.mp (eq_zero_of_norm_eq_zero' h)
  dist_eq z w := by
    have : -z + w = -(z - w) := by abel
    rw [this]; exact (norm_neg' _).symm

theorem norm_smul_eq (c : ℂ) (z : TaylorComplex E) : ‖c • z‖ = ‖c‖ * ‖z‖ := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (0 : ℂ) • z = 0 := by ext <;> simp
    rw [h0, norm_zero, norm_zero, zero_mul]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let φ : ℝ := Complex.arg c
    have hre : c.re = ‖c‖ * Real.cos φ := (Complex.norm_mul_cos_arg c).symm
    have him : c.im = ‖c‖ * Real.sin φ := (Complex.norm_mul_sin_arg c).symm
    have hslice : ∀ θ : ℝ, slice (c • z) θ = ‖c‖ • slice z (θ - φ) := fun θ => by
      simp only [slice, smul_re, smul_im, hre, him, smul_sub, smul_add, smul_smul,
        Real.cos_sub, Real.sin_sub, add_smul, sub_smul]
      have h1 : Real.cos θ * (‖c‖ * Real.cos φ) = ‖c‖ * (Real.cos θ * Real.cos φ) := by ring
      have h2 : Real.cos θ * (‖c‖ * Real.sin φ) = ‖c‖ * (Real.cos θ * Real.sin φ) := by ring
      have h3 : Real.sin θ * (‖c‖ * Real.sin φ) = ‖c‖ * (Real.sin θ * Real.sin φ) := by ring
      have h4 : Real.sin θ * (‖c‖ * Real.cos φ) = ‖c‖ * (Real.sin θ * Real.cos φ) := by ring
      rw [h1, h2, h3, h4]
      abel
    apply le_antisymm
    · refine (norm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg z))).2 fun θ => ?_
      rw [hslice θ, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left (norm_slice_le_norm z (θ - φ)) hpos.le
    · rw [← le_div_iff₀' hpos]
      refine (norm_le_iff (div_nonneg (norm_nonneg _) hpos.le)).2 fun θ => ?_
      rw [le_div_iff₀' hpos]
      have h := norm_slice_le_norm (c • z) (θ + φ)
      rw [hslice (θ + φ), add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hpos] at h
      exact h

noncomputable instance : NormedSpace ℂ (TaylorComplex E) where
  norm_smul_le c z := (norm_smul_eq c z).le

noncomputable instance : NormedSpace ℝ (TaylorComplex E) where
  norm_smul_le r z := by
    have h : r • z = ((r : ℂ) • z) := by
      apply TaylorComplex.ext
      · change r • z.re = (r : ℂ).re • z.re - (r : ℂ).im • z.im; simp
      · change r • z.im = (r : ℂ).im • z.re + (r : ℂ).re • z.im; simp
    rw [h, norm_smul_eq, Complex.norm_real]

instance : IsScalarTower ℝ ℂ (TaylorComplex E) where
  smul_assoc r c z := by
    ext <;> simp [smul_sub, smul_add, smul_smul]

instance [CompleteSpace E] : CompleteSpace (TaylorComplex E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hre : CauchySeq (fun n => (u n).re) :=
    Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := hN m hm n hn
      rw [dist_eq_norm] at h1 ⊢
      exact (norm_re_le (u m - u n)).trans_lt h1
  have him : CauchySeq (fun n => (u n).im) :=
    Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := hN m hm n hn
      rw [dist_eq_norm] at h1 ⊢
      exact (norm_im_le (u m - u n)).trans_lt h1
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hre
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete him
  refine ⟨⟨x, y⟩, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hx (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hy (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have h1 := hN₁ n (le_of_max_le_left hn)
  have h2 := hN₂ n (le_of_max_le_right hn)
  rw [dist_eq_norm] at h1 h2
  calc ‖u n - ⟨x, y⟩‖ ≤ ‖(u n).re - x‖ + ‖(u n).im - y‖ := norm_le_re_add_im _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Complexification of a bounded real-linear operator `T : E →L[ℝ] E`. -/
noncomputable def complexifyCLM (T : E →L[ℝ] E) : TaylorComplex E →L[ℂ] TaylorComplex E :=
  let L : TaylorComplex E →ₗ[ℂ] TaylorComplex E :=
    { toFun := fun z => ⟨T z.re, T z.im⟩
      map_add' := fun z w => by ext <;> simp
      map_smul' := fun c z => by ext <;> simp }
  L.mkContinuous ‖T‖ fun z => by
    refine (norm_le_iff (mul_nonneg (norm_nonneg T) (norm_nonneg z))).2 fun θ => ?_
    have hs : slice (L z) θ = T (slice z θ) := by simp [L, slice, map_add, map_smul]
    rw [hs]
    exact (T.le_opNorm (slice z θ)).trans
      (mul_le_mul_of_nonneg_left (norm_slice_le_norm z θ) (norm_nonneg T))

@[simp] theorem complexifyCLM_re (T : E →L[ℝ] E) (z : TaylorComplex E) :
    (complexifyCLM T z).re = T z.re := rfl
@[simp] theorem complexifyCLM_im (T : E →L[ℝ] E) (z : TaylorComplex E) :
    (complexifyCLM T z).im = T z.im := rfl

theorem norm_complexifyCLM (T : E →L[ℝ] E) : ‖complexifyCLM T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun z => ?_
    refine (norm_le_iff (mul_nonneg (norm_nonneg T) (norm_nonneg z))).2 fun θ => ?_
    have hs : slice (complexifyCLM T z) θ = T (slice z θ) := by simp [slice, map_add, map_smul]
    rw [hs]
    exact (T.le_opNorm (slice z θ)).trans
      (mul_le_mul_of_nonneg_left (norm_slice_le_norm z θ) (norm_nonneg T))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h := (complexifyCLM T).le_opNorm ⟨x, 0⟩
    have h1 : complexifyCLM T ⟨x, 0⟩ = ⟨T x, 0⟩ := by ext <;> simp
    rw [h1, norm_of_im_zero, norm_of_im_zero] at h
    exact h

theorem complexifyCLM_lower_bound (T : E →L[ℝ] E) {c : ℝ} (hc : 0 ≤ c)
    (hT : ∀ x : E, c * ‖x‖ ≤ ‖T x‖) (z : TaylorComplex E) :
    c * ‖z‖ ≤ ‖complexifyCLM T z‖ := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  · have hpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    rw [← le_div_iff₀' hpos]
    refine (norm_le_iff (div_nonneg (norm_nonneg _) hpos.le)).2 fun θ => ?_
    rw [le_div_iff₀' hpos]
    have h1 := hT (slice z θ)
    have hs : T (slice z θ) = slice (complexifyCLM T z) θ := by simp [slice, map_add, map_smul]
    rw [hs] at h1
    exact h1.trans (norm_slice_le_norm (complexifyCLM T z) θ)

theorem complexifyCLM_norm_map (T : E →L[ℝ] E) (hT : ∀ x : E, ‖T x‖ = ‖x‖)
    (z : TaylorComplex E) : ‖complexifyCLM T z‖ = ‖z‖ := by
  apply le_antisymm
  · refine (norm_le_iff (norm_nonneg z)).2 fun θ => ?_
    have hs : slice (complexifyCLM T z) θ = T (slice z θ) := by simp [slice, map_add, map_smul]
    rw [hs, hT]
    exact norm_slice_le_norm z θ
  · simpa using complexifyCLM_lower_bound T zero_le_one (fun x => by rw [one_mul, hT]) z

theorem complexifyCLM_conj (T : E →L[ℝ] E) (z : TaylorComplex E) :
    complexifyCLM T (conj z) = conj (complexifyCLM T z) := by
  ext <;> simp

theorem complexifyCLM_add (S T : E →L[ℝ] E) :
    complexifyCLM (S + T) = complexifyCLM S + complexifyCLM T := by
  ext z <;> simp

theorem complexifyCLM_sub (S T : E →L[ℝ] E) :
    complexifyCLM (S - T) = complexifyCLM S - complexifyCLM T := by
  ext z <;> simp

theorem complexifyCLM_smul (r : ℝ) (T : E →L[ℝ] E) :
    complexifyCLM (r • T) = (r : ℂ) • complexifyCLM T := by
  apply ContinuousLinearMap.ext; intro z; apply TaylorComplex.ext
  · change r • T z.re = (r : ℂ).re • T z.re - (r : ℂ).im • T z.im; simp
  · change r • T z.im = (r : ℂ).im • T z.re + (r : ℂ).re • T z.im; simp

theorem complexifyCLM_mul (S T : E →L[ℝ] E) :
    complexifyCLM (S * T) = complexifyCLM S * complexifyCLM T := by
  ext z <;> simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

theorem complexifyCLM_one :
    complexifyCLM (1 : E →L[ℝ] E) = 1 := by
  ext z <;> simp

theorem complexifyCLM_pow (T : E →L[ℝ] E) (n : ℕ) :
    complexifyCLM (T ^ n) = (complexifyCLM T) ^ n := by
  induction n with
  | zero => exact complexifyCLM_one
  | succ n ih => rw [pow_succ, pow_succ, complexifyCLM_mul, ih]

/-- `complexifyCLM` as a continuous `ℝ`-linear map `(E →L[ℝ] E) →L[ℝ] (E_ℂ →L[ℂ] E_ℂ)`. -/
noncomputable def complexifyOpCLM (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E →L[ℝ] E) →L[ℝ] (TaylorComplex E →L[ℂ] TaylorComplex E) :=
  LinearMap.mkContinuous
    { toFun := complexifyCLM
      map_add' := complexifyCLM_add
      map_smul' := fun r T => by
        rw [complexifyCLM_smul]
        apply ContinuousLinearMap.ext; intro z; apply TaylorComplex.ext
        · change (r : ℂ).re • T z.re - (r : ℂ).im • T z.im = r • T z.re; simp
        · change (r : ℂ).im • T z.re + (r : ℂ).re • T z.im = r • T z.im; simp }
    1 (fun T => by change ‖complexifyCLM T‖ ≤ 1 * ‖T‖; rw [one_mul, norm_complexifyCLM])

theorem complexifyCLM_exp [CompleteSpace E] (T : E →L[ℝ] E) :
    complexifyCLM (NormedSpace.exp T) = NormedSpace.exp (complexifyCLM T) := by
  have hsummR : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • T ^ m)) :=
    Summable.of_norm_bounded (g := fun m : ℕ => ‖T‖ ^ m / (m.factorial : ℝ))
      (Real.summable_pow_div_factorial ‖T‖) fun m => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (BanachUltrapower.norm_clm_pow_le T (norm_nonneg T) le_rfl m) (by positivity)
  have hsummC : Summable (fun m : ℕ => (((m.factorial : ℂ)⁻¹) • (complexifyCLM T) ^ m)) :=
    Summable.of_norm_bounded (g := fun m : ℕ => ‖complexifyCLM T‖ ^ m / (m.factorial : ℝ))
      (Real.summable_pow_div_factorial ‖complexifyCLM T‖) fun m => by
        rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        induction m with
        | zero =>
            simpa only [pow_zero] using
              (ContinuousLinearMap.opNorm_le_bound (1 : TaylorComplex E →L[ℂ] TaylorComplex E)
                zero_le_one fun _ => by simp)
        | succ m ih =>
            rw [pow_succ, pow_succ]
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have hsumR : HasSum (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • T ^ m)) (NormedSpace.exp T) := by
    rw [BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) T]
    exact hsummR.hasSum
  have hsumC : HasSum (fun m : ℕ => (((m.factorial : ℂ)⁻¹) • (complexifyCLM T) ^ m))
      (NormedSpace.exp (complexifyCLM T)) := by
    rw [BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) (complexifyCLM T)]
    exact hsummC.hasSum
  have hmap := hsumR.map (complexifyOpCLM E) (complexifyOpCLM E).continuous
  dsimp only [Function.comp_def] at hmap
  have hfun : (fun m : ℕ => complexifyOpCLM E ((m.factorial : ℝ)⁻¹ • T ^ m)) =
      (fun m : ℕ => (((m.factorial : ℂ)⁻¹) • (complexifyCLM T) ^ m)) := by
    funext m
    dsimp only [complexifyOpCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [complexifyCLM_smul, complexifyCLM_pow]
    simp
  rw [hfun] at hmap
  exact hmap.unique hsumC

theorem isHermitian_I_mul_complexify [CompleteSpace E] {S : E →L[ℝ] E}
    (hS : IsExpSkewHermitian S) (t : ℝ) (z : TaylorComplex E) :
    ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (Complex.I • complexifyCLM S)) z‖ = ‖z‖ := by
  have hsmul : ((t : ℂ) * Complex.I) • (Complex.I • complexifyCLM S) =
      complexifyCLM ((-t) • S) := by
    rw [smul_smul, complexifyCLM_smul]
    congr 1
    calc (t : ℂ) * Complex.I * Complex.I = (t : ℂ) * (Complex.I * Complex.I) := mul_assoc _ _ _
      _ = (t : ℂ) * (-1) := by rw [Complex.I_mul_I]
      _ = ((-t : ℝ) : ℂ) := by push_cast; ring
  rw [hsmul, ← complexifyCLM_exp]
  exact complexifyCLM_norm_map _ (hS (-t)) z

end TaylorComplex

end TaylorComplexification

/-! ## 2. Integral-Free Spectral Localization and Boundary Approximate Eigenvalues -/

section SpectralMachinery

/-- Integral-free proof that if `‖exp(t S)‖ = 1` for all `t : ℝ` on a complex Banach space `F`,
then every `lam ∈ spectrum ℂ S` is purely imaginary (`lam.re = 0`). -/
theorem re_eq_zero_of_mem_spectrum_of_exp_iso {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (S : F →L[ℂ] F)
    (hS : ∀ (t : ℝ) (z : F), ‖NormedSpace.exp ((t : ℂ) • S) z‖ = ‖z‖)
    {lam : ℂ} (hlam : lam ∈ spectrum ℂ S) : lam.re = 0 := by
  by_contra hre
  let t : ℝ := 1 / lam.re
  have ht_mul : t * lam.re = 1 := by
    simp only [t, one_div, inv_mul_cancel₀ hre]
  let T : F →L[ℂ] F := S - lam • 1
  have hcomm : Commute ((t : ℂ) • S) (((-(t : ℂ) * lam) : ℂ) • (1 : F →L[ℂ] F)) :=
    ((Commute.one_right S).smul_left (t : ℂ)).smul_right (-(t : ℂ) * lam)
  have hexp_smul_one : ∀ c : ℂ,
      NormedSpace.exp (c • (1 : F →L[ℂ] F)) = Complex.exp c • (1 : F →L[ℂ] F) := fun c => by
    have h1 : NormedSpace.exp (c • (1 : F →L[ℂ] F)) =
        ∑' m : ℕ, ((m.factorial : ℂ)⁻¹ • (c • (1 : F →L[ℂ] F)) ^ m) :=
      BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) _
    have h2 : ∀ m : ℕ, (m.factorial : ℂ)⁻¹ • (c • (1 : F →L[ℂ] F)) ^ m =
        ((m.factorial : ℂ)⁻¹ * c ^ m) • (1 : F →L[ℂ] F) := fun m => by
      rw [smul_pow, one_pow, smul_smul]
    rw [h1]
    simp_rw [h2]
    have hsumm : Summable (fun m : ℕ => (m.factorial : ℂ)⁻¹ * c ^ m) :=
      Summable.of_norm_bounded (g := fun m : ℕ => ‖c‖ ^ m / (m.factorial : ℝ))
        (Real.summable_pow_div_factorial ‖c‖) fun m => by
          rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, div_eq_inv_mul]
    have hs1 : HasSum (fun m : ℕ => ((m.factorial : ℂ)⁻¹ * c ^ m) • (1 : F →L[ℂ] F))
        ((∑' m : ℕ, (m.factorial : ℂ)⁻¹ * c ^ m) • (1 : F →L[ℂ] F)) :=
      hsumm.hasSum.smul_const (1 : F →L[ℂ] F)
    have hcexp : (∑' m : ℕ, (m.factorial : ℂ)⁻¹ * c ^ m) = Complex.exp c := by
      rw [Complex.exp_eq_exp_ℂ, BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) c]
      simp only [smul_eq_mul]
    rw [hcexp] at hs1
    exact hs1.tsum_eq
  have hexp_eq : NormedSpace.exp ((t : ℂ) • T) =
      Complex.exp (-(t : ℂ) * lam) • NormedSpace.exp ((t : ℂ) • S) := by
    have hsplit : (t : ℂ) • T = (t : ℂ) • S + ((-(t : ℂ) * lam) : ℂ) • (1 : F →L[ℂ] F) := by
      simp only [T, smul_sub, smul_smul, neg_mul, neg_smul]; abel
    rw [hsplit, exp_add_of_commute_alg (𝕂 := ℂ) hcomm, hexp_smul_one, mul_smul_comm, mul_one]
  have hexp_norm : ‖NormedSpace.exp ((t : ℂ) • T)‖ < 1 := by
    have hle : ‖NormedSpace.exp ((t : ℂ) • T)‖ ≤ Real.exp (-1) := by
      rw [hexp_eq]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun z => ?_
      rw [smul_apply, norm_smul, hS t z, Complex.norm_exp]
      have hre_eq : (-(t : ℂ) * lam).re = -1 := by
        simp [Complex.mul_re, ht_mul]
      rw [hre_eq]
    exact hle.trans_lt (by rw [Real.exp_lt_one_iff]; norm_num)
  have hpow_le : ∀ n : ℕ, ‖((t : ℂ) • T) ^ n‖ ≤ ‖(t : ℂ) • T‖ ^ n := fun n => by
    induction n with
    | zero => simpa only [pow_zero] using (ContinuousLinearMap.opNorm_le_bound (1 : _ →L[_] _) zero_le_one fun _ => by simp)
    | succ n ih =>
        rw [pow_succ, pow_succ]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have hsumm_Q : Summable (fun n : ℕ => (((n + 1).factorial : ℂ)⁻¹) • ((t : ℂ) • T) ^ n) := by
    refine Summable.of_norm_bounded
      (g := fun n : ℕ => ‖(t : ℂ) • T‖ ^ n / (n.factorial : ℝ))
      (Real.summable_pow_div_factorial _) fun n => ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    refine mul_le_mul ?_ (hpow_le n) (norm_nonneg _) (by positivity)
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
  let Q : F →L[ℂ] F := (t : ℂ) • ∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹) • ((t : ℂ) • T) ^ n
  have hsumm_exp : Summable (fun m : ℕ => ((m.factorial : ℂ)⁻¹) • ((t : ℂ) • T) ^ m) :=
    Summable.of_norm_bounded (g := fun m : ℕ => ‖(t : ℂ) • T‖ ^ m / (m.factorial : ℝ))
      (Real.summable_pow_div_factorial _) fun m => by
        rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hpow_le m) (by positivity)
  have hTQ : T * Q = NormedSpace.exp ((t : ℂ) • T) - 1 := by
    have hmul : HasSum (fun n : ℕ => ((t : ℂ) • T) * ((((n + 1).factorial : ℂ)⁻¹) • ((t : ℂ) • T) ^ n))
        (((t : ℂ) • T) * ∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹) • ((t : ℂ) • T) ^ n) :=
      hsumm_Q.hasSum.mul_left ((t : ℂ) • T)
    have hterm : (fun n : ℕ => ((t : ℂ) • T) * ((((n + 1).factorial : ℂ)⁻¹) • ((t : ℂ) • T) ^ n)) =
        (fun n : ℕ => (((n + 1).factorial : ℂ)⁻¹) • ((t : ℂ) • T) ^ (n + 1)) := by
      ext n; rw [mul_smul_comm, pow_succ']
    rw [hterm] at hmul
    have hexp_shift : HasSum (fun n : ℕ => (((n + 1).factorial : ℂ)⁻¹) • ((t : ℂ) • T) ^ (n + 1))
        (NormedSpace.exp ((t : ℂ) • T) - 1) := by
      have h0 := hsumm_exp.hasSum
      rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) ((t : ℂ) • T)] at h0
      have hsplit := (hasSum_nat_add_iff' 1).mpr h0
      simpa [Finset.sum_range_one] using hsplit
    have heq := hmul.unique hexp_shift
    simpa [Q, smul_mul_assoc, mul_smul_comm] using heq
  have hQT : Q * T = NormedSpace.exp ((t : ℂ) • T) - 1 := by
    have hmul : HasSum (fun n : ℕ => ((((n + 1).factorial : ℂ)⁻¹) • ((t : ℂ) • T) ^ n) * ((t : ℂ) • T))
        ((∑' n : ℕ, (((n + 1).factorial : ℂ)⁻¹) • ((t : ℂ) • T) ^ n) * ((t : ℂ) • T)) :=
      hsumm_Q.hasSum.mul_right ((t : ℂ) • T)
    have hterm : (fun n : ℕ => ((((n + 1).factorial : ℂ)⁻¹) • ((t : ℂ) • T) ^ n) * ((t : ℂ) • T)) =
        (fun n : ℕ => (((n + 1).factorial : ℂ)⁻¹) • ((t : ℂ) • T) ^ (n + 1)) := by
      ext n; rw [smul_mul_assoc, ← pow_succ]
    rw [hterm] at hmul
    have hexp_shift : HasSum (fun n : ℕ => (((n + 1).factorial : ℂ)⁻¹) • ((t : ℂ) • T) ^ (n + 1))
        (NormedSpace.exp ((t : ℂ) • T) - 1) := by
      have h0 := hsumm_exp.hasSum
      rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) ((t : ℂ) • T)] at h0
      have hsplit := (hasSum_nat_add_iff' 1).mpr h0
      simpa [Finset.sum_range_one] using hsplit
    have heq := hmul.unique hexp_shift
    simpa [Q, smul_mul_assoc, mul_smul_comm] using heq
  let U : (F →L[ℂ] F)ˣ := Units.oneSub (NormedSpace.exp ((t : ℂ) • T)) hexp_norm
  have hU_val : U.val = 1 - NormedSpace.exp ((t : ℂ) • T) := rfl
  have hT_comm_U : T * U.inv = U.inv * T := by
    have hTU : T * U.val = U.val * T := by
      have h1 : T * (1 - NormedSpace.exp ((t : ℂ) • T)) = T - T * NormedSpace.exp ((t : ℂ) • T) := by
        rw [mul_sub, mul_one]
      have h2 : (1 - NormedSpace.exp ((t : ℂ) • T)) * T = T - NormedSpace.exp ((t : ℂ) • T) * T := by
        rw [sub_mul, one_mul]
      rw [hU_val, h1, h2]
      have : T * NormedSpace.exp ((t : ℂ) • T) = NormedSpace.exp ((t : ℂ) • T) * T := by
        have h1' : T * (NormedSpace.exp ((t : ℂ) • T) - 1) = (NormedSpace.exp ((t : ℂ) • T) - 1) * T :=
          calc T * (NormedSpace.exp ((t : ℂ) • T) - 1) = T * (Q * T) := by rw [hQT]
            _ = (T * Q) * T := (mul_assoc _ _ _).symm
            _ = (NormedSpace.exp ((t : ℂ) • T) - 1) * T := by rw [hTQ]
        have key : ∀ a b : F →L[ℂ] F, a * (b - 1) = (b - 1) * a → a * b = b * a :=
          fun a b h => by
            calc a * b = a * (b - 1) + a := by rw [mul_sub, mul_one, sub_add_cancel]
              _ = (b - 1) * a + a := by rw [h]
              _ = b * a := by rw [sub_mul, one_mul, sub_add_cancel]
        exact key T _ h1'
      rw [this]
    calc T * U.inv = U.inv * (U.val * T) * U.inv := by
            rw [← mul_assoc, U.inv_val, one_mul]
      _ = U.inv * (T * U.val) * U.inv := by rw [hTU]
      _ = U.inv * T := by rw [mul_assoc, mul_assoc, U.val_inv, mul_one]
  have hT_unit : IsUnit (lam • (1 : F →L[ℂ] F) - S) := by
    refine ⟨⟨lam • 1 - S, Q * U.inv, ?_, ?_⟩, rfl⟩
    · have : lam • (1 : F →L[ℂ] F) - S = -T := by simp [T]
      rw [this, neg_mul, ← mul_assoc, hTQ, ← neg_sub, neg_mul, neg_neg]
      exact U.val_inv
    · have : lam • (1 : F →L[ℂ] F) - S = -T := by simp [T]
      rw [this]
      calc Q * U.inv * (-T) = -(Q * (U.inv * T)) := by
            rw [mul_neg, mul_assoc]
        _ = -(Q * (T * U.inv)) := by rw [hT_comm_U]
        _ = -((Q * T) * U.inv) := by rw [mul_assoc]
        _ = (1 - NormedSpace.exp ((t : ℂ) • T)) * U.inv := by
            rw [hQT, ← neg_mul, neg_sub]
        _ = 1 := U.val_inv
  exact hlam (by rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one]; exact hT_unit)

/-- Every boundary point of `spectrum ℂ T` is an approximate eigenvalue of `T`. -/
theorem approx_eigenvector_of_mem_frontier_spectrum {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] [Nontrivial F] (T : F →L[ℂ] F)
    {lam : ℂ} (hlam : lam ∈ frontier (spectrum ℂ T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : F, ‖z‖ = 1 ∧ ‖(T - lam • 1) z‖ < ε := by
  have hmem : lam ∈ spectrum ℂ T := (spectrum.isClosed T).frontier_subset hlam
  -- For every `M > 0` and `δ > 0`, find `μ ∉ spectrum ℂ T` with `‖μ - lam‖ < δ` and `‖(μ • 1 - T)⁻¹‖ > M`.
  have hunbdd : ∃ μ : ℂ, ∃ R : (F →L[ℂ] F)ˣ, R.val = μ • 1 - T ∧
      ‖μ - lam‖ < ε / 2 ∧ 2 / ε < ‖R.inv‖ := by
    by_contra h
    push Not at h
    -- Then for all `μ ∈ (spectrum ℂ T)ᶜ` with `‖μ - lam‖ < ε / 2`, `‖(μ • 1 - T)⁻¹‖ ≤ 2 / ε`.
    -- Pick `μ ∉ spectrum ℂ T` with `‖μ - lam‖ < min (ε / 2) (ε / 4)` -> Neumann series gives `lam ∉ spectrum ℂ T`!
    have hrad : 0 < min (ε / 2) (ε / 4) := lt_min (half_pos hε) (by positivity)
    have hcl : lam ∈ closure (spectrum ℂ T)ᶜ := by rw [closure_compl]; exact hlam.2
    obtain ⟨μ, hμ_not, hμ_dist⟩ := Metric.mem_closure_iff.mp hcl (min (ε / 2) (ε / 4)) hrad
    rw [dist_comm, dist_eq_norm] at hμ_dist
    have hμ_unit : IsUnit (μ • (1 : F →L[ℂ] F) - T) := by
      have hnot : μ ∉ spectrum ℂ T := hμ_not
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not] at hnot
      exact hnot
    obtain ⟨R, hR⟩ := hμ_unit
    have hR_le : ‖R.inv‖ ≤ 2 / ε :=
      h μ R hR (lt_of_lt_of_le hμ_dist (min_le_left _ _))
    have hsmall : ‖((μ - lam) • (1 : F →L[ℂ] F)) * R.inv‖ < 1 := by
      calc ‖((μ - lam) • (1 : F →L[ℂ] F)) * R.inv‖
          = ‖(μ - lam) • R.inv‖ := by rw [smul_mul_assoc, one_mul]
        _ = ‖μ - lam‖ * ‖R.inv‖ := norm_smul _ _
        _ < (ε / 4) * (2 / ε) := by
            have hlt : ‖μ - lam‖ < ε / 4 := lt_of_lt_of_le hμ_dist (min_le_right _ _)
            calc ‖μ - lam‖ * ‖R.inv‖
                ≤ ‖μ - lam‖ * (2 / ε) := mul_le_mul_of_nonneg_left hR_le (norm_nonneg _)
              _ < (ε / 4) * (2 / ε) := mul_lt_mul_of_pos_right hlt (by positivity)
        _ = 1 / 2 := by field_simp; ring
        _ < 1 := by norm_num
    let V : (F →L[ℂ] F)ˣ := Units.oneSub (((μ - lam) • (1 : F →L[ℂ] F)) * R.inv) hsmall
    have hfact : lam • (1 : F →L[ℂ] F) - T = V.val * R.val := by
      change lam • (1 : F →L[ℂ] F) - T =
        (1 - ((μ - lam) • (1 : F →L[ℂ] F)) * R.inv) * R.val
      rw [sub_mul, one_mul, mul_assoc, R.inv_val, mul_one, hR, sub_smul]
      abel
    have hlam_unit : IsUnit (lam • (1 : F →L[ℂ] F) - T) := by
      rw [hfact]; exact (V * R).isUnit
    exact hmem (by rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one]; exact hlam_unit)
  obtain ⟨μ, R, hR, hμ_lt, hR_gt⟩ := hunbdd
  have hR_pos : 0 < ‖R.inv‖ := (by positivity : (0 : ℝ) < 2 / ε).trans hR_gt
  obtain ⟨w, hw_le, hw_gt⟩ :=
    ContinuousLinearMap.exists_lt_apply_of_lt_opNorm R.inv hR_gt
  have hRw_pos : 0 < ‖R.inv w‖ := (by positivity : (0 : ℝ) < 2 / ε).trans hw_gt
  let z : F := (‖R.inv w‖⁻¹ : ℝ) • (R.inv w)
  have hz1 : ‖z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hRw_pos, inv_mul_cancel₀ hRw_pos.ne']
  refine ⟨z, hz1, ?_⟩
  have hRz : (μ • (1 : F →L[ℂ] F) - T) z = (‖R.inv w‖⁻¹ : ℝ) • w := by
    rw [← hR]
    change (R.val.restrictScalars ℝ) ((‖R.inv w‖⁻¹ : ℝ) • R.inv w) = (‖R.inv w‖⁻¹ : ℝ) • w
    rw [map_smul]
    have h1 : R.val (R.inv w) = w := by
      have := congrArg (fun A : F →L[ℂ] F => A w) R.val_inv
      exact this
    change (‖R.inv w‖⁻¹ : ℝ) • R.val (R.inv w) = _
    rw [h1]
  have hdiff : (T - lam • (1 : F →L[ℂ] F)) z =
      -((μ • (1 : F →L[ℂ] F) - T) z) + ((μ - lam) • z) := by
    simp only [sub_apply, smul_apply, one_apply_eq_self, sub_smul]
    abel
  rw [hdiff]
  calc ‖-((μ • (1 : F →L[ℂ] F) - T) z) + (μ - lam) • z‖
      ≤ ‖-((μ • (1 : F →L[ℂ] F) - T) z)‖ + ‖(μ - lam) • z‖ := norm_add_le _ _
    _ = ‖R.inv w‖⁻¹ * ‖w‖ + ‖μ - lam‖ := by
        rw [norm_neg, hRz, norm_smul, norm_smul, hz1, mul_one, Real.norm_eq_abs, abs_inv,
          abs_of_pos hRw_pos]
    _ ≤ ‖R.inv w‖⁻¹ * 1 + ‖μ - lam‖ := by
        have := mul_le_mul_of_nonneg_left hw_le.le (by positivity : (0 : ℝ) ≤ ‖R.inv w‖⁻¹)
        linarith
    _ < ε / 2 + ε / 2 := by
        rw [mul_one]
        have hinv : ‖R.inv w‖⁻¹ < ε / 2 := by
          rw [inv_lt_comm₀ hRw_pos (half_pos hε)]
          simpa [div_eq_mul_inv] using hw_gt
        exact add_lt_add hinv hμ_lt
    _ = ε := add_halves ε

/-- Every point of `spectrum ℂ S` is an approximate eigenvalue whenever `spectrum ℂ S ⊆ i ℝ`. -/
theorem approx_eigenvector_of_mem_spectrum_of_exp_iso {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] [Nontrivial F] (S : F →L[ℂ] F)
    (hS : ∀ (t : ℝ) (z : F), ‖NormedSpace.exp ((t : ℂ) • S) z‖ = ‖z‖)
    {lam : ℂ} (hlam : lam ∈ spectrum ℂ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : F, ‖z‖ = 1 ∧ ‖(S - lam • 1) z‖ < ε := by
  refine approx_eigenvector_of_mem_frontier_spectrum S ⟨subset_closure hlam, ?_⟩ hε
  rw [← Set.mem_compl_iff, ← closure_compl, Metric.mem_closure_iff]
  intro δ hδ
  refine ⟨lam + ((δ / 2 : ℝ) : ℂ), ?_, ?_⟩
  · intro hmem
    have h0 := re_eq_zero_of_mem_spectrum_of_exp_iso S hS hmem
    have h1 := re_eq_zero_of_mem_spectrum_of_exp_iso S hS hlam
    simp only [Complex.add_re, Complex.ofReal_re, h1, zero_add] at h0
    linarith
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]
    linarith

/-- Step 1 of Lemma 6: if `S ∈ Z(X)` satisfies `c ‖x‖ ≤ ‖S x‖` (`c > 0`), then `S_ℂ` is invertible. -/
theorem isUnit_complexifyCLM_of_bounded_below {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S : X →L[ℝ] X}
    (hS_skew : IsExpSkewHermitian S) {c : ℝ} (hc : 0 < c)
    (hS_low : ∀ x : X, c * ‖x‖ ≤ ‖S x‖) :
    IsUnit (TaylorComplex.complexifyCLM S) := by
  by_cases hnt : Nontrivial (TaylorComplex X)
  · have hnot0 : (0 : ℂ) ∉ spectrum ℂ (TaylorComplex.complexifyCLM S) := by
      intro h0
      have hexp : ∀ (t : ℝ) (z : TaylorComplex X),
          ‖NormedSpace.exp ((t : ℂ) • TaylorComplex.complexifyCLM S) z‖ = ‖z‖ := fun t z => by
        rw [← TaylorComplex.complexifyCLM_smul, ← TaylorComplex.complexifyCLM_exp]
        exact TaylorComplex.complexifyCLM_norm_map _ (hS_skew t) z
      obtain ⟨z, hz1, hz_lt⟩ :=
        approx_eigenvector_of_mem_spectrum_of_exp_iso (TaylorComplex.complexifyCLM S) hexp h0 hc
      simp only [zero_smul, sub_zero] at hz_lt
      have hlow := TaylorComplex.complexifyCLM_lower_bound S hc.le hS_low z
      rw [hz1, mul_one] at hlow
      linarith
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, not_not] at hnot0
    obtain ⟨U, hU⟩ := hnot0
    exact ⟨⟨-U.val, -U.inv, by simp, by simp⟩, by simp [hU]⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton X :=
      ⟨fun x y => congrArg TaylorComplex.re (Subsingleton.elim (⟨x, 0⟩ : TaylorComplex X) ⟨y, 0⟩)⟩
    refine ⟨⟨TaylorComplex.complexifyCLM S, 1, ?_, ?_⟩, rfl⟩ <;>
      · ext z
        · exact congrArg TaylorComplex.re (Subsingleton.elim _ _)
        · exact congrArg TaylorComplex.im (Subsingleton.elim _ _)

end SpectralMachinery

/-! ## 3. Ultrapower Lie Closure and Step 2 (One-Dimensional Centralizers) -/

section UltrapowerLieAndCentralizers

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Submodule associated to a norm-closed real Lie subalgebra `g`. -/
def bbdLieSubmodule {g : Set (X →L[ℝ] X)} (hg : IsNormClosedLieSubalgebra g) :
    Submodule ℝ (X →L[ℝ] X) where
  carrier := g
  add_mem' := fun {a b} ha hb => hg.2.2.1 a ha b hb
  zero_mem' := hg.2.1
  smul_mem' := fun r {a} ha => hg.2.2.2.1 r a ha

omit [CompleteSpace X] in
theorem span_eq_bbdLieSubmodule {g : Set (X →L[ℝ] X)} (hg : IsNormClosedLieSubalgebra g) :
    Submodule.span ℝ g = bbdLieSubmodule hg :=
  Submodule.span_eq (bbdLieSubmodule hg)

omit [CompleteSpace X] in
theorem mem_span_iff_of_bbdLieSubalgebra {g : Set (X →L[ℝ] X)} (hg : IsNormClosedLieSubalgebra g)
    {S : X →L[ℝ] X} : S ∈ Submodule.span ℝ g ↔ S ∈ g := by
  rw [span_eq_bbdLieSubmodule hg]; rfl

/-- Raw ultrapower operator set `g^𝒰 ⊆ (X^𝒰 →L[ℝ] X^𝒰)` before taking norm closure. -/
def ultraLieRaw (g : Set (X →L[ℝ] X)) (𝒰 : Ultrafilter ℕ) :
    Set (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰) :=
  {STld | ∃ (seq : ℕ → X →L[ℝ] X) (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖seq n‖ ≤ C),
    (∀ n, seq n ∈ g) ∧ STld = BanachUltrapower.ultraCLM (𝒰 := 𝒰) seq hbdd}

/-- Norm-closed ultrapower Lie subalgebra `overline{g^𝒰} ⊆ (X^𝒰 →L[ℝ] X^𝒰)`. -/
def ultraLieClosure (g : Set (X →L[ℝ] X)) (𝒰 : Ultrafilter ℕ) :
    Set (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰) :=
  closure (ultraLieRaw g 𝒰)

omit [CompleteSpace X] in
theorem diag_mem_ultraLieClosure {g : Set (X →L[ℝ] X)} {𝒰 : Ultrafilter ℕ} {S : X →L[ℝ] X}
    (hS : S ∈ g) :
    BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => S) ⟨‖S‖, norm_nonneg S, fun _ => le_rfl⟩ ∈
      ultraLieClosure g 𝒰 :=
  subset_closure ⟨fun _ => S, ⟨‖S‖, norm_nonneg S, fun _ => le_rfl⟩, fun _ => hS, rfl⟩

omit [CompleteSpace X] in
theorem isNormClosedLieSubalgebra_ultraLieClosure {g : Set (X →L[ℝ] X)}
    (hg : IsNormClosedLieSubalgebra g) (𝒰 : Ultrafilter ℕ) :
    IsNormClosedLieSubalgebra (ultraLieClosure g 𝒰) := by
  have hraw0 : (0 : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰) ∈ ultraLieRaw g 𝒰 := by
    refine ⟨fun _ => 0, ⟨0, le_rfl, fun _ => by simp⟩, fun _ => hg.2.1, ?_⟩
    ext a
    obtain ⟨x, rfl⟩ : ∃ x : BoundedSeq X, BanachUltrapower.mk x = a := Quotient.exists_rep a
    change 0 = BanachUltrapower.mk ⟨fun _ => 0, _⟩
    rw [← BanachUltrapower.mk_zero]; congr 1
  have hraw_add : ∀ S T, S ∈ ultraLieRaw g 𝒰 → T ∈ ultraLieRaw g 𝒰 → S + T ∈ ultraLieRaw g 𝒰 := by
    rintro _ _ ⟨s₁, ⟨C₁, hC₁, hs₁b⟩, hs₁g, rfl⟩ ⟨s₂, ⟨C₂, hC₂, hs₂b⟩, hs₂g, rfl⟩
    refine ⟨fun n => s₁ n + s₂ n,
      ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun n => (norm_add_le _ _).trans (add_le_add (hs₁b n) (hs₂b n))⟩,
      fun n => hg.2.2.1 (s₁ n) (hs₁g n) (s₂ n) (hs₂g n), (BanachUltrapower.ultraCLM_add _ _ _ _).symm⟩
  have hraw_smul : ∀ (r : ℝ) S, S ∈ ultraLieRaw g 𝒰 → r • S ∈ ultraLieRaw g 𝒰 := by
    rintro r _ ⟨s, ⟨C, hC, hsb⟩, hsg, rfl⟩
    refine ⟨fun n => r • s n,
      ⟨|r| * C, mul_nonneg (abs_nonneg r) hC, fun n => by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hsb n) (abs_nonneg r)⟩,
      fun n => hg.2.2.2.1 r (s n) (hsg n), (BanachUltrapower.ultraCLM_smul r _ _).symm⟩
  have hraw_br : ∀ S T, S ∈ ultraLieRaw g 𝒰 → T ∈ ultraLieRaw g 𝒰 →
      opBracket S T ∈ ultraLieRaw g 𝒰 := by
    rintro _ _ ⟨s₁, ⟨C₁, hC₁, hs₁b⟩, hs₁g, rfl⟩ ⟨s₂, ⟨C₂, hC₂, hs₂b⟩, hs₂g, rfl⟩
    refine ⟨fun n => opBracket (s₁ n) (s₂ n),
      ⟨2 * (C₁ * C₂), by positivity, fun n => by
        calc ‖s₁ n * s₂ n - s₂ n * s₁ n‖
            ≤ ‖s₁ n * s₂ n‖ + ‖s₂ n * s₁ n‖ := norm_sub_le _ _
          _ ≤ ‖s₁ n‖ * ‖s₂ n‖ + ‖s₂ n‖ * ‖s₁ n‖ :=
              add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
                (ContinuousLinearMap.opNorm_comp_le _ _)
          _ ≤ C₁ * C₂ + C₂ * C₁ :=
              add_le_add (mul_le_mul (hs₁b n) (hs₂b n) (norm_nonneg _) hC₁)
                (mul_le_mul (hs₂b n) (hs₁b n) (norm_nonneg _) hC₂)
          _ = 2 * (C₁ * C₂) := by ring⟩,
      fun n => hg.2.2.2.2 (s₁ n) (hs₁g n) (s₂ n) (hs₂g n), ?_⟩
    simp only [opBracket]
    rw [← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_mul,
      ← BanachUltrapower.ultraCLM_sub]
  refine ⟨isClosed_closure, subset_closure hraw0, ?_, ?_, ?_⟩
  · intro S hS T hT
    have hcont : Continuous (fun p : (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰) ×
        (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰) => p.1 + p.2) := continuous_add
    have hmem : (S, T) ∈ closure (ultraLieRaw g 𝒰 ×ˢ ultraLieRaw g 𝒰) := by
      rw [closure_prod_eq]; exact ⟨hS, hT⟩
    exact (closure_mono (by
      rintro _ ⟨p, hp, rfl⟩; exact hraw_add p.1 p.2 hp.1 hp.2))
      (image_closure_subset_closure_image hcont ⟨(S, T), hmem, rfl⟩)
  · intro r S hS
    exact (closure_mono (by
      rintro _ ⟨A, hA, rfl⟩; exact hraw_smul r A hA))
      (image_closure_subset_closure_image (continuous_const_smul r) ⟨S, hS, rfl⟩)
  · intro S hS T hT
    have hcont : Continuous (fun p : (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰) ×
        (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰) => opBracket p.1 p.2) :=
      (continuous_fst.mul continuous_snd).sub (continuous_snd.mul continuous_fst)
    have hmem : (S, T) ∈ closure (ultraLieRaw g 𝒰 ×ˢ ultraLieRaw g 𝒰) := by
      rw [closure_prod_eq]; exact ⟨hS, hT⟩
    exact (closure_mono (by
      rintro _ ⟨p, hp, rfl⟩; exact hraw_br p.1 p.2 hp.1 hp.2))
      (image_closure_subset_closure_image hcont ⟨(S, T), hmem, rfl⟩)

theorem ultraLieClosure_isExpSkewHermitian {g : Set (X →L[ℝ] X)}
    (hskew : ∀ S ∈ g, IsExpSkewHermitian S) (𝒰 : Ultrafilter ℕ) :
    ∀ STld ∈ ultraLieClosure g 𝒰, IsExpSkewHermitian STld := by
  intro STld hSTld t a
  have hraw : ∀ A ∈ ultraLieRaw g 𝒰, ‖NormedSpace.exp (t • A) a‖ = ‖a‖ := by
    rintro _ ⟨s, ⟨C, hC, hsb⟩, hsg, rfl⟩
    rw [← BanachUltrapower.ultraCLM_smul, BanachUltrapower.exp_ultraCLM]
    obtain ⟨x, rfl⟩ : ∃ x : BoundedSeq X, BanachUltrapower.mk x = a := Quotient.exists_rep a
    rw [BanachUltrapower.ultraCLM_mk]
    have h1 := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰)
      ⟨fun n => NormedSpace.exp (t • s n) (x.seq n),
        ⟨x.bdd.choose, x.bdd.choose_spec.1, fun n => by
          rw [hskew (s n) (hsg n) t]; exact x.bdd.choose_spec.2 n⟩⟩
    have h2 := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) x
    have heq : (fun n => ‖NormedSpace.exp (t • s n) (x.seq n)‖) = fun n => ‖x.seq n‖ :=
      funext fun n => hskew (s n) (hsg n) t (x.seq n)
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hcl : IsClosed {A : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰 |
      ‖NormedSpace.exp (t • A) a‖ = ‖a‖} :=
    isClosed_eq
      (continuous_norm.comp
        (((ContinuousLinearMap.apply ℝ (BanachUltrapower X 𝒰) a).continuous).comp
          (bbd_continuous_exp_real.comp (continuous_const_smul t))))
      continuous_const
  exact closure_minimal hraw hcl hSTld

omit [CompleteSpace X] in
theorem ultraLieClosure_bounded_below {g : Set (X →L[ℝ] X)} {c : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ S ∈ g, ∀ x : X, c * ‖S‖ * ‖x‖ ≤ ‖S x‖) (𝒰 : Ultrafilter ℕ) :
    ∀ STld ∈ ultraLieClosure g 𝒰, ∀ a : BanachUltrapower X 𝒰, c * ‖STld‖ * ‖a‖ ≤ ‖STld a‖ := by
  intro STld hSTld a
  have hraw : ∀ A ∈ ultraLieRaw g 𝒰, c * ‖A‖ * ‖a‖ ≤ ‖A a‖ := by
    rintro _ ⟨s, ⟨C, hC, hsb⟩, hsg, rfl⟩
    obtain ⟨x, rfl⟩ : ∃ x : BoundedSeq X, BanachUltrapower.mk x = a := Quotient.exists_rep a
    let L : ℝ := limUnder (𝒰 : Filter ℕ) (fun n => ‖s n‖)
    have hL_tend : Tendsto (fun n => ‖s n‖) (𝒰 : Filter ℕ) (nhds L) := by
      have hle : (𝒰.map (fun n => ‖s n‖) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 C) := by
        rw [Filter.le_principal_iff]
        exact Filter.eventually_map.mpr (Eventually.of_forall fun n => ⟨norm_nonneg _, hsb n⟩)
      obtain ⟨L', _, hL'⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map (fun n => ‖s n‖)) hle
      have hT : Tendsto (fun n => ‖s n‖) (𝒰 : Filter ℕ) (nhds L') := hL'
      change Tendsto (fun n => ‖s n‖) (𝒰 : Filter ℕ) (nhds (limUnder (𝒰 : Filter ℕ) (fun n => ‖s n‖)))
      rwa [hT.limUnder_eq]
    have hL_nn : 0 ≤ L := ge_of_tendsto hL_tend (Eventually.of_forall fun n => norm_nonneg _)
    have hnorm_le_L : ‖BanachUltrapower.ultraCLM (𝒰 := 𝒰) s ⟨C, hC, hsb⟩‖ ≤ L := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      exact BanachUltrapower.norm_ultraCLM_le_of_eventually s ⟨C, hC, hsb⟩ (by linarith)
        ((hL_tend.eventually (Iio_mem_nhds (by linarith : L < L + ε))).mono fun _ h => h.le)
    rw [BanachUltrapower.ultraCLM_mk]
    have hbdd_sx : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ‖s n (x.seq n)‖ ≤ K :=
      ⟨C * x.bdd.choose, mul_nonneg hC x.bdd.choose_spec.1, fun n =>
        ((s n).le_opNorm _).trans (mul_le_mul (hsb n) (x.bdd.choose_spec.2 n) (norm_nonneg _) hC)⟩
    have h1 := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) ⟨fun n => s n (x.seq n), hbdd_sx⟩
    have h2 := ((hL_tend.const_mul c).mul (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) x))
    have hle_L : c * L * ‖(BanachUltrapower.mk x : BanachUltrapower X 𝒰)‖ ≤
        ‖(BanachUltrapower.mk ⟨fun n => s n (x.seq n), hbdd_sx⟩ : BanachUltrapower X 𝒰)‖ :=
      le_of_tendsto_of_tendsto h2 h1 (Eventually.of_forall fun n => hlow (s n) (hsg n) (x.seq n))
    calc c * ‖BanachUltrapower.ultraCLM (𝒰 := 𝒰) s ⟨C, hC, hsb⟩‖ *
            ‖(BanachUltrapower.mk x : BanachUltrapower X 𝒰)‖
        ≤ c * L * ‖(BanachUltrapower.mk x : BanachUltrapower X 𝒰)‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_le_L hc) (norm_nonneg _)
      _ ≤ _ := hle_L
  have hcl : IsClosed {A : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰 |
      c * ‖A‖ * ‖a‖ ≤ ‖A a‖} :=
    isClosed_le
      ((continuous_const.mul continuous_norm).mul continuous_const)
      (continuous_norm.comp (ContinuousLinearMap.apply ℝ (BanachUltrapower X 𝒰) a).continuous)
  exact closure_minimal hraw hcl hSTld

/-- Step 2 of Lemma 6: in any bounded-below norm-closed Lie subalgebra `g ⊆ Z(X)`, commuting
elements are collinear (`[A, B] = 0`, `A ≠ 0` implies `∃ r : ℝ, B = r • A`).
Proved directly via eigenspace restriction in one ultrapower, with zero Gelfand theory. -/
theorem commuting_skew_collinear {g : Set (X →L[ℝ] X)} (hg : IsNormClosedLieSubalgebra g)
    (hskew : ∀ S ∈ g, IsExpSkewHermitian S) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ S ∈ g, ∀ x : X, c * ‖S‖ * ‖x‖ ≤ ‖S x‖)
    {A B : X →L[ℝ] X} (hA : A ∈ g) (hB : B ∈ g) (hA0 : A ≠ 0) (hcomm : opBracket A B = 0) :
    ∃ r : ℝ, B = r • A := by
  have hAB : A * B = B * A := sub_eq_zero.mp hcomm
  have hntX : Nontrivial X := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hA0 (by ext x; exact Subsingleton.elim _ _)
  have hntC : Nontrivial (TaylorComplex X) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    exact ⟨⟨⟨x, 0⟩, 0, fun h => hx (congrArg TaylorComplex.re h)⟩⟩
  let Aℂ : TaylorComplex X →L[ℂ] TaylorComplex X := TaylorComplex.complexifyCLM A
  let Bℂ : TaylorComplex X →L[ℂ] TaylorComplex X := TaylorComplex.complexifyCLM B
  have hAℂ_exp : ∀ (t : ℝ) (z : TaylorComplex X),
      ‖NormedSpace.exp ((t : ℂ) • Aℂ) z‖ = ‖z‖ := fun t z => by
    rw [← TaylorComplex.complexifyCLM_smul, ← TaylorComplex.complexifyCLM_exp]
    exact TaylorComplex.complexifyCLM_norm_map _ (hskew A hA t) z
  have hBℂ_exp : ∀ (t : ℝ) (z : TaylorComplex X),
      ‖NormedSpace.exp ((t : ℂ) • Bℂ) z‖ = ‖z‖ := fun t z => by
    rw [← TaylorComplex.complexifyCLM_smul, ← TaylorComplex.complexifyCLM_exp]
    exact TaylorComplex.complexifyCLM_norm_map _ (hskew B hB t) z
  -- Pick `μ ∈ spectrum ℂ Aℂ`; then `μ = i α` with `α ≠ 0`.
  have hspec_ne : (spectrum ℂ Aℂ).Nonempty := spectrum_nonempty_complex Aℂ
  obtain ⟨μ, hμ⟩ := hspec_ne
  have hμ_re : μ.re = 0 := re_eq_zero_of_mem_spectrum_of_exp_iso Aℂ hAℂ_exp hμ
  have hμ_ne : μ ≠ 0 := by
    intro h0
    subst h0
    have hunit := isUnit_complexifyCLM_of_bounded_below (hskew A hA)
      (mul_pos hc (norm_pos_iff.mpr hA0)) (hlow A hA)
    obtain ⟨U, hU⟩ := hunit
    exact hμ (by
      rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub]
      exact ⟨⟨-U.val, -U.inv, by simp, by simp⟩, congrArg Neg.neg hU⟩)
  have hα_ne : μ.im ≠ 0 := by
    intro h0
    exact hμ_ne (Complex.ext hμ_re h0)
  -- Approximate eigenvector sequence for `(Aℂ, μ)` lifted to `F := BanachUltrapower (TaylorComplex X) 𝒲`.
  have happrox : ∀ n : ℕ, ∃ z : TaylorComplex X,
      ‖z‖ = 1 ∧ ‖(Aℂ - μ • 1) z‖ < (1 : ℝ) / (n + 1 : ℕ) := fun n =>
    approx_eigenvector_of_mem_spectrum_of_exp_iso Aℂ hAℂ_exp hμ (by positivity)
  choose zseq hz1 hz_lt using happrox
  let 𝒲 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let F := BanachUltrapower (TaylorComplex X) 𝒲
  let ATld : F →L[ℂ] F := BanachUltrapower.ultraCLMOver (𝕜 := ℂ) (𝒰 := 𝒲) (fun _ => Aℂ)
    ⟨‖Aℂ‖, norm_nonneg _, fun _ => le_rfl⟩
  let BTld : F →L[ℂ] F := BanachUltrapower.ultraCLMOver (𝕜 := ℂ) (𝒰 := 𝒲) (fun _ => Bℂ)
    ⟨‖Bℂ‖, norm_nonneg _, fun _ => le_rfl⟩
  let zTld : F := BanachUltrapower.mk ⟨zseq, 1, zero_le_one, fun n => (hz1 n).le⟩
  have hzTld1 : ‖zTld‖ = 1 :=
    tendsto_nhds_unique (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒲) _)
      (by simp [hz1])
  have hATldzTld : (ATld - μ • 1) zTld = 0 := by
    rw [← norm_eq_zero]
    apply le_antisymm _ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hmk : (ATld - μ • 1) zTld =
        BanachUltrapower.mk ⟨fun n => (Aℂ - μ • 1) (zseq n),
          ‖Aℂ - μ • 1‖, norm_nonneg _, fun n => by
            simpa [hz1 n] using (Aℂ - μ • 1).le_opNorm (zseq n)⟩ := by
      rw [sub_apply, smul_apply, one_apply_eq_self]
      change BanachUltrapower.mk ⟨fun n => Aℂ (zseq n), _⟩ -
          μ • BanachUltrapower.mk ⟨zseq, _⟩ = _
      rw [← BanachUltrapower.mk_smul_over, ← BanachUltrapower.mk_sub]
      congr 1
    rw [hmk]
    refine BanachUltrapower.norm_mk_le_of_eventually ?_
    have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact ((ht.mono_left hyperfilter_le_atTop).eventually (Iio_mem_nhds hε)).mono
      fun n hn => by
        have hlt := hz_lt n
        push_cast at hlt
        exact hlt.le.trans hn.le
  -- Restrict `BTld` to the closed nonzero `ℂ`-subspace `E := ker (ATld - μ • 1) ⊆ F`.
  let S : Set F := {u | (ATld - μ • 1) u = 0}
  have hS_cl : IsClosed S := isClosed_eq (ATld - μ • 1).continuous continuous_const
  have hS_0 : (0 : F) ∈ S := map_zero (ATld - μ • 1)
  have hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := fun x hx y hy => by
    change (ATld - μ • 1) (x + y) = 0
    rw [map_add, (hx : (ATld - μ • 1) x = 0), (hy : (ATld - μ • 1) y = 0), add_zero]
  have hS_smul : ∀ (r : ℂ), ∀ x ∈ S, r • x ∈ S := fun r x hx => by
    change (ATld - μ • 1) (r • x) = 0
    rw [map_smul, (hx : (ATld - μ • 1) x = 0), smul_zero]
  let E := ClosedSubWrapC S hS_cl hS_0 hS_add hS_smul
  have hzTld_mem : zTld ∈ S := hATldzTld
  have : Nontrivial E := ⟨⟨⟨zTld, hzTld_mem⟩, 0, fun h => by
    have h' : zTld = 0 := congrArg ClosedSubWrapC.val h
    rw [h', norm_zero] at hzTld1
    exact zero_ne_one hzTld1⟩⟩
  have hATldBTld_comm : ∀ u : F, ATld (BTld u) = BTld (ATld u) := fun u => by
    obtain ⟨x, rfl⟩ : ∃ x : BoundedSeq (TaylorComplex X), BanachUltrapower.mk x = u :=
      Quotient.exists_rep u
    change BanachUltrapower.mk ⟨fun n => Aℂ (Bℂ (x.seq n)), _⟩ =
      BanachUltrapower.mk ⟨fun n => Bℂ (Aℂ (x.seq n)), _⟩
    have h1 : Aℂ * Bℂ = Bℂ * Aℂ := by
      simp only [Aℂ, Bℂ, ← TaylorComplex.complexifyCLM_mul, hAB]
    congr 1
    exact BoundedSeq.ext (funext fun n =>
      congrArg (fun T : TaylorComplex X →L[ℂ] TaylorComplex X => T (x.seq n)) h1)
  have hBTld_inv : ∀ u ∈ S, BTld u ∈ S := fun u hu => by
    change (ATld - μ • 1) (BTld u) = 0
    have hu' : ATld u = μ • u := sub_eq_zero.mp (show (ATld - μ • 1) u = 0 from hu)
    simp only [sub_apply, smul_apply, one_apply_eq_self, hATldBTld_comm, hu', map_smul,
      sub_self]
  let B_E : E →L[ℂ] E :=
    (LinearMap.mkContinuous
      { toFun := fun u => (⟨BTld u.val, hBTld_inv u.val u.mem⟩ : E)
        map_add' := fun u v => ClosedSubWrapC.ext (BTld.map_add u.val v.val)
        map_smul' := fun s u => ClosedSubWrapC.ext (BTld.map_smul s u.val) }
      ‖BTld‖ fun u => BTld.le_opNorm u.val)
  have hB_E_exp : ∀ (t : ℝ) (u : E), ‖NormedSpace.exp ((t : ℂ) • B_E) u‖ = ‖u‖ := by
    intro t u
    -- `((NormedSpace.exp ((t : ℂ) • B_E) u) : F) = NormedSpace.exp ((t : ℂ) • BTld) u.1`
    have hpow : ∀ m : ℕ, ((((t : ℂ) • B_E) ^ m) u).val = (((t : ℂ) • BTld) ^ m) u.val :=
        fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
          rw [pow_succ' ((t : ℂ) • B_E) m, pow_succ' ((t : ℂ) • BTld) m]
          change (t : ℂ) • BTld (((((t : ℂ) • B_E) ^ m) u).val) =
            (t : ℂ) • BTld ((((t : ℂ) • BTld) ^ m) u.val)
          rw [ih]
    have hcoe_exp : (NormedSpace.exp ((t : ℂ) • B_E) u).val =
        NormedSpace.exp ((t : ℂ) • BTld) u.val := by
      have hsummE : Summable (fun m : ℕ => ((m.factorial : ℂ)⁻¹) • ((t : ℂ) • B_E) ^ m) :=
        Summable.of_norm_bounded (g := fun m : ℕ => ‖(t : ℂ) • B_E‖ ^ m / (m.factorial : ℝ))
          (Real.summable_pow_div_factorial _) fun m => by
            rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            induction m with
            | zero => simpa only [pow_zero] using (ContinuousLinearMap.opNorm_le_bound (1 : _ →L[_] _) zero_le_one fun _ => by simp)
            | succ m ih =>
                rw [pow_succ, pow_succ]
                exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
      have hsummF : Summable (fun m : ℕ => ((m.factorial : ℂ)⁻¹) • ((t : ℂ) • BTld) ^ m) :=
        Summable.of_norm_bounded (g := fun m : ℕ => ‖(t : ℂ) • BTld‖ ^ m / (m.factorial : ℝ))
          (Real.summable_pow_div_factorial _) fun m => by
            rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            induction m with
            | zero => simpa only [pow_zero] using (ContinuousLinearMap.opNorm_le_bound (1 : _ →L[_] _) zero_le_one fun _ => by simp)
            | succ m ih =>
                rw [pow_succ, pow_succ]
                exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
      have h1 : HasSum (fun m : ℕ => (((m.factorial : ℂ)⁻¹) • ((t : ℂ) • B_E) ^ m) u)
          (NormedSpace.exp ((t : ℂ) • B_E) u) := by
        have hs := hsummE.hasSum
        rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) ((t : ℂ) • B_E)] at hs
        exact hs.map (ContinuousLinearMap.apply ℂ E u) (ContinuousLinearMap.apply ℂ E u).continuous
      have h2 : HasSum (fun m : ℕ => (((m.factorial : ℂ)⁻¹) • ((t : ℂ) • BTld) ^ m) u.1)
          (NormedSpace.exp ((t : ℂ) • BTld) u.1) := by
        have hs := hsummF.hasSum
        rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) ((t : ℂ) • BTld)] at hs
        exact hs.map (ContinuousLinearMap.apply ℂ F u.1) (ContinuousLinearMap.apply ℂ F u.1).continuous
      let ι : E →L[ℂ] F := ClosedSubWrapC.unpackL
      have h1F := h1.map ι ι.continuous
      have hfun : (⇑ι ∘ fun m : ℕ => (((m.factorial : ℂ)⁻¹) • ((t : ℂ) • B_E) ^ m) u) =
          (fun m : ℕ => (((m.factorial : ℂ)⁻¹) • ((t : ℂ) • BTld) ^ m) u.val) := by
        funext m
        change ((m.factorial : ℂ)⁻¹) • ((((t : ℂ) • B_E) ^ m) u).val =
          ((m.factorial : ℂ)⁻¹) • ((((t : ℂ) • BTld) ^ m) u.val)
        rw [hpow m]
      rw [hfun] at h1F
      exact h1F.unique h2
    change ‖(NormedSpace.exp ((t : ℂ) • B_E) u).val‖ = ‖u.val‖
    rw [hcoe_exp]
    -- Show `‖NormedSpace.exp ((t : ℂ) • BTld) a‖ = ‖a‖` via `exp_ultraCLM` on the real restriction!
    have hBTld_real : ((t : ℂ) • BTld).restrictScalars ℝ =
        BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun _ => ((t : ℂ) • Bℂ).restrictScalars ℝ)
          ⟨‖((t : ℂ) • Bℂ).restrictScalars ℝ‖, norm_nonneg _, fun _ => le_rfl⟩ := by
      ext a
      obtain ⟨x, rfl⟩ : ∃ x : BoundedSeq (TaylorComplex X), BanachUltrapower.mk x = a :=
        Quotient.exists_rep a
      change (t : ℂ) • BanachUltrapower.mk ⟨fun n => Bℂ (x.seq n), _⟩ =
        BanachUltrapower.mk ⟨fun n => (t : ℂ) • Bℂ (x.seq n), _⟩
      rw [← BanachUltrapower.mk_smul_over]; rfl
    have hexp_restr : (NormedSpace.exp ((t : ℂ) • BTld)).restrictScalars ℝ =
        NormedSpace.exp (((t : ℂ) • BTld).restrictScalars ℝ) := by
      have hsummC : Summable (fun m : ℕ => ((m.factorial : ℂ)⁻¹) • ((t : ℂ) • BTld) ^ m) :=
        Summable.of_norm_bounded (g := fun m : ℕ => ‖(t : ℂ) • BTld‖ ^ m / (m.factorial : ℝ))
          (Real.summable_pow_div_factorial _) fun m => by
            rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            induction m with
            | zero => simpa only [pow_zero] using (ContinuousLinearMap.opNorm_le_bound (1 : _ →L[_] _) zero_le_one fun _ => by simp)
            | succ m ih =>
                rw [pow_succ, pow_succ]
                exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
      have hsummR : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹) •
          (((t : ℂ) • BTld).restrictScalars ℝ) ^ m) :=
        Summable.of_norm_bounded (g := fun m : ℕ => ‖((t : ℂ) • BTld).restrictScalars ℝ‖ ^ m / (m.factorial : ℝ))
          (Real.summable_pow_div_factorial _) fun m => by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left
              (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
      have h1 := hsummC.hasSum
      rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) ((t : ℂ) • BTld)] at h1
      have h2 := hsummR.hasSum
      rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (((t : ℂ) • BTld).restrictScalars ℝ)] at h2
      let resL : (F →L[ℂ] F) →L[ℝ] (F →L[ℝ] F) :=
        LinearMap.mkContinuous
          { toFun := ContinuousLinearMap.restrictScalars ℝ
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          1 (fun T => by
            rw [one_mul]
            exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun z => T.le_opNorm z)
      have h1R := h1.map resL resL.continuous
      have hfun : (⇑resL ∘ fun m : ℕ => ((m.factorial : ℂ)⁻¹) • ((t : ℂ) • BTld) ^ m) =
          (fun m : ℕ => ((m.factorial : ℝ)⁻¹) • (((t : ℂ) • BTld).restrictScalars ℝ) ^ m) := by
        ext m a
        have hpowR : ∀ k : ℕ, (((t : ℂ) • BTld) ^ k).restrictScalars ℝ =
            (((t : ℂ) • BTld).restrictScalars ℝ) ^ k := fun k => by
          induction k with
          | zero => rfl
          | succ k _ => ext z; simp [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        change ((m.factorial : ℂ)⁻¹) • ((((t : ℂ) • BTld) ^ m) a) =
          ((m.factorial : ℝ)⁻¹) • (((((t : ℂ) • BTld).restrictScalars ℝ) ^ m) a)
        rw [← hpowR m]
        have : ((m.factorial : ℂ)⁻¹) = (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [this]
        exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
      rw [hfun] at h1R
      exact h1R.unique h2
    have happly : NormedSpace.exp ((t : ℂ) • BTld) u.1 =
        NormedSpace.exp (((t : ℂ) • BTld).restrictScalars ℝ) u.1 := by
      have := congrArg (fun T : F →L[ℝ] F => T u.1) hexp_restr
      exact this
    rw [happly, hBTld_real, BanachUltrapower.exp_ultraCLM]
    obtain ⟨x, hx⟩ : ∃ x : BoundedSeq (TaylorComplex X), BanachUltrapower.mk x = u.1 :=
      Quotient.exists_rep u.1
    rw [← hx, BanachUltrapower.ultraCLM_mk]
    have hBℂ_restr : ∀ z : TaylorComplex X,
        ‖NormedSpace.exp (((t : ℂ) • Bℂ).restrictScalars ℝ) z‖ = ‖z‖ := fun z => by
      -- Use `hBℂ_exp t z` via identical series
      have hsame : NormedSpace.exp (((t : ℂ) • Bℂ).restrictScalars ℝ) z =
          NormedSpace.exp ((t : ℂ) • Bℂ) z := by
        let res0 : (TaylorComplex X →L[ℂ] TaylorComplex X) →L[ℝ]
            (TaylorComplex X →L[ℝ] TaylorComplex X) :=
          LinearMap.mkContinuous
            { toFun := ContinuousLinearMap.restrictScalars ℝ
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
            1 (fun T => by
              rw [one_mul]
              exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun w => T.le_opNorm w)
        have hsummC : Summable (fun m : ℕ => ((m.factorial : ℂ)⁻¹) • ((t : ℂ) • Bℂ) ^ m) :=
          Summable.of_norm_bounded (g := fun m : ℕ => ‖(t : ℂ) • Bℂ‖ ^ m / (m.factorial : ℝ))
            (Real.summable_pow_div_factorial _) fun m => by
              rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              induction m with
              | zero => simpa only [pow_zero] using (ContinuousLinearMap.opNorm_le_bound (1 : _ →L[_] _) zero_le_one fun _ => by simp)
              | succ m ih =>
                  rw [pow_succ, pow_succ]
                  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                    (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
        have hsummR : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹) •
            (((t : ℂ) • Bℂ).restrictScalars ℝ) ^ m) :=
          Summable.of_norm_bounded
            (g := fun m : ℕ => ‖((t : ℂ) • Bℂ).restrictScalars ℝ‖ ^ m / (m.factorial : ℝ))
            (Real.summable_pow_div_factorial _) fun m => by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_left
                (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
        have h1 := hsummC.hasSum
        rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) ((t : ℂ) • Bℂ)] at h1
        have h2 := hsummR.hasSum
        rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ)
          (((t : ℂ) • Bℂ).restrictScalars ℝ)] at h2
        have h1R := h1.map res0 res0.continuous
        have hfun : (⇑res0 ∘ fun m : ℕ => ((m.factorial : ℂ)⁻¹) • ((t : ℂ) • Bℂ) ^ m) =
            (fun m : ℕ => ((m.factorial : ℝ)⁻¹) • (((t : ℂ) • Bℂ).restrictScalars ℝ) ^ m) := by
          funext m
          refine ContinuousLinearMap.ext fun w => ?_
          have hpowR : ∀ k : ℕ, (((t : ℂ) • Bℂ) ^ k).restrictScalars ℝ =
              (((t : ℂ) • Bℂ).restrictScalars ℝ) ^ k := fun k => by
            induction k with
            | zero => rfl
            | succ k ih =>
                rw [pow_succ, pow_succ, ← ih]
                exact ContinuousLinearMap.ext fun _ => rfl
          change ((m.factorial : ℂ)⁻¹) • ((((t : ℂ) • Bℂ) ^ m) w) =
            ((m.factorial : ℝ)⁻¹) • (((((t : ℂ) • Bℂ).restrictScalars ℝ) ^ m) w)
          rw [← hpowR m]
          have : ((m.factorial : ℂ)⁻¹) = (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          rw [this]
          exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
        rw [hfun] at h1R
        exact congrArg (fun T : TaylorComplex X →L[ℝ] TaylorComplex X => T z) (h1R.unique h2).symm
      rw [hsame]
      exact hBℂ_exp t z
    refine tendsto_nhds_unique (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒲) _) ?_
    exact (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒲) x).congr fun n =>
      (hBℂ_restr (x.seq n)).symm
  -- Pick `ν ∈ spectrum ℂ B_E`; then `ν = i β` (`ν.re = 0`), set `r := ν.im / μ.im`.
  obtain ⟨ν, hν⟩ := spectrum_nonempty_complex B_E
  have hν_re : ν.re = 0 := re_eq_zero_of_mem_spectrum_of_exp_iso B_E hB_E_exp hν
  let r : ℝ := ν.im / μ.im
  have hν_eq : ν = (r : ℂ) * μ := by
    apply Complex.ext
    · simp [hν_re, hμ_re]
    · simp [r, hμ_re, div_mul_cancel₀ _ hα_ne]
  refine ⟨r, ?_⟩
  -- Show `‖B - r • A‖ = 0` using approximate eigenvectors of `(B_E, ν)`!
  have hBr_mem : B - r • A ∈ g := by
    have : B - r • A = B + (-r) • A := by rw [sub_eq_add_neg, neg_smul]
    rw [this]
    exact hg.2.2.1 B hB ((-r) • A) (hg.2.2.2.1 (-r) A hA)
  have hnorm0 : ‖B - r • A‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra hpos
    push Not at hpos
    have hε : 0 < c * ‖B - r • A‖ := mul_pos hc hpos
    obtain ⟨w, hw1, hw_lt⟩ :=
      approx_eigenvector_of_mem_spectrum_of_exp_iso B_E hB_E_exp hν hε
    have hwA : ATld w.1 = μ • w.1 := sub_eq_zero.mp (show (ATld - μ • 1) w.val = 0 from w.mem)
    have hdiff_eq : (BTld - (r : ℂ) • ATld) w.1 = ((B_E - ν • 1) w).1 := by
      simp only [sub_apply, smul_apply, one_apply_eq_self, hwA, smul_smul, ← hν_eq]
      rfl
    have hlow_F : c * ‖B - r • A‖ * ‖w.1‖ ≤ ‖(BTld - (r : ℂ) • ATld) w.1‖ := by
      obtain ⟨x, hx⟩ : ∃ x : BoundedSeq (TaylorComplex X), BanachUltrapower.mk x = w.1 :=
        Quotient.exists_rep w.1
      rw [← hx]
      have hmk : (BTld - (r : ℂ) • ATld) (BanachUltrapower.mk x) =
          BanachUltrapower.mk ⟨fun n => TaylorComplex.complexifyCLM (B - r • A) (x.seq n),
            ‖B - r • A‖ * (Classical.choose x.bdd),
            mul_nonneg (norm_nonneg _) (Classical.choose_spec x.bdd).1, fun n => by
              have h1 := (TaylorComplex.complexifyCLM (B - r • A)).le_opNorm (x.seq n)
              rw [TaylorComplex.norm_complexifyCLM] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left ((Classical.choose_spec x.bdd).2 n)
                (norm_nonneg _))⟩ := by
        rw [sub_apply, smul_apply]
        change BanachUltrapower.mk ⟨fun n => Bℂ (x.seq n), _⟩ -
            (r : ℂ) • BanachUltrapower.mk ⟨fun n => Aℂ (x.seq n), _⟩ = _
        rw [← BanachUltrapower.mk_smul_over, ← BanachUltrapower.mk_sub]
        congr 1
        refine BoundedSeq.ext (funext fun n => ?_)
        have hBA : TaylorComplex.complexifyCLM (B - r • A) = Bℂ - (r : ℂ) • Aℂ := by
          simp only [Bℂ, Aℂ, TaylorComplex.complexifyCLM_sub, TaylorComplex.complexifyCLM_smul]
        exact (congrArg (fun T : TaylorComplex X →L[ℂ] TaylorComplex X => T (x.seq n)) hBA).symm
      rw [hmk]
      have h2 := (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒲) x).const_mul (c * ‖B - r • A‖)
      refine le_of_tendsto_of_tendsto h2 (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒲) _) ?_
      exact (Eventually.of_forall fun n =>
        TaylorComplex.complexifyCLM_lower_bound (B - r • A) (mul_nonneg hc.le (norm_nonneg _))
          (hlow (B - r • A) hBr_mem) (x.seq n))
    rw [hdiff_eq] at hlow_F
    change ‖w.1‖ = 1 at hw1
    rw [hw1, mul_one] at hlow_F
    change ‖((B_E - ν • 1) w).1‖ < c * ‖B - r • A‖ at hw_lt
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end UltrapowerLieAndCentralizers

/-! ## 4. Adjoint Action, `exp(t ad(A))`, and Step 3 (`su(2)` Extraction via Sinclair) -/

section AdjointAndSU2Extraction

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Left multiplication `B ↦ A * B` on `X →L[ℝ] X`. -/
noncomputable def mulLeftCLM (A : X →L[ℝ] X) : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
  LinearMap.mkContinuous
    { toFun := fun B => A * B
      map_add' := fun B₁ B₂ => mul_add A B₁ B₂
      map_smul' := fun r B => by simp }
    ‖A‖ (fun B => ContinuousLinearMap.opNorm_comp_le A B)

/-- Right multiplication `B ↦ B * A` on `X →L[ℝ] X`. -/
noncomputable def mulRightCLM (A : X →L[ℝ] X) : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
  LinearMap.mkContinuous
    { toFun := fun B => B * A
      map_add' := fun B₁ B₂ => add_mul B₁ B₂ A
      map_smul' := fun r B => by simp }
    ‖A‖ (fun B => (ContinuousLinearMap.opNorm_comp_le B A).trans_eq (mul_comm _ _))

/-- Full adjoint operator `B ↦ [A, B]` on `X →L[ℝ] X`. -/
noncomputable def adFullCLM (A : X →L[ℝ] X) : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
  mulLeftCLM A - mulRightCLM A

omit [CompleteSpace X] in
@[simp] theorem adFullCLM_apply (A B : X →L[ℝ] X) : adFullCLM A B = opBracket A B := rfl

/-- Direct conjugation operator `B ↦ exp(t A) * B * exp(-t A)` on `X →L[ℝ] X`. -/
noncomputable def conjCLM (A : X →L[ℝ] X) (t : ℝ) : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
  LinearMap.mkContinuous
    { toFun := fun B => NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A)
      map_add' := fun B₁ B₂ => by simp only [mul_add, add_mul]
      map_smul' := fun r B => by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
    (‖NormedSpace.exp (t • A)‖ * ‖NormedSpace.exp ((-t) • A)‖) (fun B => by
      calc ‖NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A)‖
          ≤ ‖NormedSpace.exp (t • A) * B‖ * ‖NormedSpace.exp ((-t) • A)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖NormedSpace.exp (t • A)‖ * ‖B‖) * ‖NormedSpace.exp ((-t) • A)‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = ‖NormedSpace.exp (t • A)‖ * ‖NormedSpace.exp ((-t) • A)‖ * ‖B‖ := by ring)

omit [CompleteSpace X] in
@[simp] theorem conjCLM_apply (A B : X →L[ℝ] X) (t : ℝ) :
    conjCLM A t B = NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A) := rfl

/-- Left multiplication on `NormedWrap (X →L[ℝ] X)` (diamond-free for `NormedSpace.exp`). -/
noncomputable def mulLeftWrap (A : X →L[ℝ] X) :
    NormedWrap (X →L[ℝ] X) →L[ℝ] NormedWrap (X →L[ℝ] X) :=
  LinearMap.mkContinuous
    { toFun := fun B => ⟨A * B.val⟩
      map_add' := fun B₁ B₂ => NormedWrap.ext (mul_add A B₁.val B₂.val)
      map_smul' := fun r B => NormedWrap.ext (by simp) }
    ‖A‖ (fun B => ContinuousLinearMap.opNorm_comp_le A B.val)

/-- Right multiplication on `NormedWrap (X →L[ℝ] X)` (diamond-free for `NormedSpace.exp`). -/
noncomputable def mulRightWrap (A : X →L[ℝ] X) :
    NormedWrap (X →L[ℝ] X) →L[ℝ] NormedWrap (X →L[ℝ] X) :=
  LinearMap.mkContinuous
    { toFun := fun B => ⟨B.val * A⟩
      map_add' := fun B₁ B₂ => NormedWrap.ext (add_mul B₁.val B₂.val A)
      map_smul' := fun r B => NormedWrap.ext (by simp) }
    ‖A‖ (fun B => (ContinuousLinearMap.opNorm_comp_le B.val A).trans_eq (mul_comm _ _))

/-- Diamond-free adjoint operator `B ↦ [A, B]` on `NormedWrap (X →L[ℝ] X)`. -/
noncomputable def adFullWrap (A : X →L[ℝ] X) :
    NormedWrap (X →L[ℝ] X) →L[ℝ] NormedWrap (X →L[ℝ] X) :=
  mulLeftWrap A - mulRightWrap A

omit [CompleteSpace X] in
@[simp] theorem adFullWrap_apply (A : X →L[ℝ] X) (B : NormedWrap (X →L[ℝ] X)) :
    (adFullWrap A B).val = opBracket A B.val := rfl

theorem exp_adFullWrap_val (A B : X →L[ℝ] X) (t : ℝ) :
    (NormedSpace.exp (t • adFullWrap A) ⟨B⟩).val =
      NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A) := by
  have hcomm : Commute (t • mulLeftWrap A) ((-t) • mulRightWrap A) := by
    ext C x
    change (t • (A * ((-t) • (C.val * A)))) x = ((-t) • ((t • (A * C.val)) * A)) x
    simp [mul_assoc]
  have hsplit : t • adFullWrap A = t • mulLeftWrap A + (-t) • mulRightWrap A := by
    rw [adFullWrap, smul_sub, sub_eq_add_neg, ← neg_smul]
  rw [hsplit, exp_add_of_commute_alg (𝕂 := ℝ) hcomm, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hL : ∀ C : X →L[ℝ] X, (NormedSpace.exp (t • mulLeftWrap A) ⟨C⟩).val =
      NormedSpace.exp (t • A) * C := by
    intro C
    have hpow : ∀ m : ℕ, (((t • mulLeftWrap A) ^ m) ⟨C⟩).val = (t • A) ^ m * C := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          change t • (A * ((((t • mulLeftWrap A) ^ m) ⟨C⟩).val)) = (t • A) * ((t • A) ^ m) * C
          rw [ih]
          simp [mul_assoc]
    have hsummL : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (t • mulLeftWrap A) ^ m)) :=
      Summable.of_norm_bounded (g := fun m : ℕ => ‖t • mulLeftWrap A‖ ^ m / (m.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun m => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
    have hsummA : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (t • A) ^ m)) :=
      Summable.of_norm_bounded (g := fun m : ℕ => ‖t • A‖ ^ m / (m.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun m => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
    have h1 := hsummL.hasSum
    rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • mulLeftWrap A)] at h1
    have h1C := (h1.map (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨C⟩ : NormedWrap (X →L[ℝ] X)))
      (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨C⟩ : NormedWrap (X →L[ℝ] X))).continuous).map
        NormedWrap.unpackL NormedWrap.unpackL.continuous
    have h2 := hsummA.hasSum
    rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • A)] at h2
    have h2C := h2.mul_right C
    have hfun : (fun m : ℕ => NormedWrap.unpackL (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨C⟩ : NormedWrap (X →L[ℝ] X))
        ((m.factorial : ℝ)⁻¹ • (t • mulLeftWrap A) ^ m))) =
        (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (t • A) ^ m) * C) := by
      funext m
      change (m.factorial : ℝ)⁻¹ • ((((t • mulLeftWrap A) ^ m) ⟨C⟩).val) = _
      rw [hpow m, smul_mul_assoc]
    dsimp only [Function.comp_def] at h1C
    rw [hfun] at h1C
    exact h1C.unique h2C
  have hR : ∀ C : X →L[ℝ] X, (NormedSpace.exp ((-t) • mulRightWrap A) ⟨C⟩).val =
      C * NormedSpace.exp ((-t) • A) := by
    intro C
    have hpow : ∀ m : ℕ, ((((-t) • mulRightWrap A) ^ m) ⟨C⟩).val = C * ((-t) • A) ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ', pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          change (-t) • (((((-t) • mulRightWrap A) ^ m) ⟨C⟩).val * A) = C * (((-t) • A) ^ m * ((-t) • A))
          rw [ih]
          simp [mul_assoc]
    have hsummR : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • ((-t) • mulRightWrap A) ^ m)) :=
      Summable.of_norm_bounded (g := fun m : ℕ => ‖(-t) • mulRightWrap A‖ ^ m / (m.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun m => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
    have hsummA : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • ((-t) • A) ^ m)) :=
      Summable.of_norm_bounded (g := fun m : ℕ => ‖(-t) • A‖ ^ m / (m.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun m => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
    have h1 := hsummR.hasSum
    rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) ((-t) • mulRightWrap A)] at h1
    have h1C := (h1.map (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨C⟩ : NormedWrap (X →L[ℝ] X)))
      (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨C⟩ : NormedWrap (X →L[ℝ] X))).continuous).map
        NormedWrap.unpackL NormedWrap.unpackL.continuous
    have h2 := hsummA.hasSum
    rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) ((-t) • A)] at h2
    have h2C := h2.mul_left C
    have hfun : (fun m : ℕ => NormedWrap.unpackL (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨C⟩ : NormedWrap (X →L[ℝ] X))
        ((m.factorial : ℝ)⁻¹ • ((-t) • mulRightWrap A) ^ m))) =
        (fun m : ℕ => C * ((m.factorial : ℝ)⁻¹ • ((-t) • A) ^ m)) := by
      funext m
      change (m.factorial : ℝ)⁻¹ • (((((-t) • mulRightWrap A) ^ m) ⟨C⟩).val) = _
      rw [hpow m, mul_smul_comm]
    dsimp only [Function.comp_def] at h1C
    rw [hfun] at h1C
    exact h1C.unique h2C
  have hR_mk : NormedSpace.exp ((-t) • mulRightWrap A) ⟨B⟩ = ⟨B * NormedSpace.exp ((-t) • A)⟩ :=
    NormedWrap.ext (hR B)
  rw [hR_mk, hL (B * NormedSpace.exp ((-t) • A)), mul_assoc]

theorem complexifyCLM_conjCLM (A : X →L[ℝ] X) (t : ℝ) :
    TaylorComplex.complexifyCLM (conjCLM A t) =
      NormedSpace.exp (TaylorComplex.complexifyCLM (t • adFullCLM A)) := by
  apply ContinuousLinearMap.ext; intro z; apply TaylorComplex.ext
  · have hsummW : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (t • adFullWrap A) ^ m)) :=
      Summable.of_norm_bounded (g := fun m : ℕ => ‖t • adFullWrap A‖ ^ m / (m.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun m => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
    have hsummC : Summable (fun m : ℕ =>
        (((m.factorial : ℂ)⁻¹) • (TaylorComplex.complexifyCLM (t • adFullCLM A)) ^ m)) :=
      Summable.of_norm_bounded
        (g := fun m : ℕ => ‖TaylorComplex.complexifyCLM (t • adFullCLM A)‖ ^ m / (m.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun m => by
          rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          induction m with
          | zero =>
              simpa only [pow_zero] using
                (ContinuousLinearMap.opNorm_le_bound
                  (1 : TaylorComplex (X →L[ℝ] X) →L[ℂ] TaylorComplex (X →L[ℝ] X))
                  zero_le_one fun _ => by simp)
          | succ m ih =>
              rw [pow_succ, pow_succ]
              exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    have hpow : ∀ m : ℕ, (((TaylorComplex.complexifyCLM (t • adFullCLM A)) ^ m) z).re =
        (((t • adFullWrap A) ^ m) ⟨z.re⟩).val := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
          rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          change t • opBracket A ((((TaylorComplex.complexifyCLM (t • adFullCLM A)) ^ m) z).re) =
            t • opBracket A ((((t • adFullWrap A) ^ m) ⟨z.re⟩).val)
          rw [ih]
    have h1 := hsummW.hasSum
    rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • adFullWrap A)] at h1
    have h1z := (h1.map (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) ⟨z.re⟩)
      (ContinuousLinearMap.apply ℝ _ _).continuous).map NormedWrap.unpackL NormedWrap.unpackL.continuous
    have h2 := hsummC.hasSum
    rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) (TaylorComplex.complexifyCLM (t • adFullCLM A))] at h2
    let reCLM : TaylorComplex (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
      LinearMap.mkContinuous
        { toFun := TaylorComplex.re
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1 (fun w => by rw [one_mul]; exact TaylorComplex.norm_re_le w)
    have h2z := (h2.map (ContinuousLinearMap.apply ℂ (TaylorComplex (X →L[ℝ] X)) z)
      (ContinuousLinearMap.apply ℂ _ _).continuous).map reCLM reCLM.continuous
    have hfun : (fun m : ℕ => NormedWrap.unpackL (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨z.re⟩ : NormedWrap (X →L[ℝ] X))
        ((m.factorial : ℝ)⁻¹ • (t • adFullWrap A) ^ m))) =
        (fun m : ℕ => reCLM (ContinuousLinearMap.apply ℂ (TaylorComplex (X →L[ℝ] X)) z
          ((m.factorial : ℂ)⁻¹ • (TaylorComplex.complexifyCLM (t • adFullCLM A)) ^ m))) := by
      funext m
      change (m.factorial : ℝ)⁻¹ • ((((t • adFullWrap A) ^ m) ⟨z.re⟩).val) =
        (((m.factorial : ℂ)⁻¹ • (((TaylorComplex.complexifyCLM (t • adFullCLM A)) ^ m) z)).re)
      rw [← hpow m, TaylorComplex.smul_re]
      simp
    dsimp only [Function.comp_def] at h1z h2z
    rw [hfun] at h1z
    change conjCLM A t z.re = (NormedSpace.exp (TaylorComplex.complexifyCLM (t • adFullCLM A)) z).re
    rw [conjCLM_apply, ← exp_adFullWrap_val]
    exact h1z.unique h2z
  · have hsummW : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (t • adFullWrap A) ^ m)) :=
      Summable.of_norm_bounded (g := fun m : ℕ => ‖t • adFullWrap A‖ ^ m / (m.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun m => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
    have hsummC : Summable (fun m : ℕ =>
        (((m.factorial : ℂ)⁻¹) • (TaylorComplex.complexifyCLM (t • adFullCLM A)) ^ m)) :=
      Summable.of_norm_bounded
        (g := fun m : ℕ => ‖TaylorComplex.complexifyCLM (t • adFullCLM A)‖ ^ m / (m.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun m => by
          rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          induction m with
          | zero =>
              simpa only [pow_zero] using
                (ContinuousLinearMap.opNorm_le_bound
                  (1 : TaylorComplex (X →L[ℝ] X) →L[ℂ] TaylorComplex (X →L[ℝ] X))
                  zero_le_one fun _ => by simp)
          | succ m ih =>
              rw [pow_succ, pow_succ]
              exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    have hpow : ∀ m : ℕ, (((TaylorComplex.complexifyCLM (t • adFullCLM A)) ^ m) z).im =
        (((t • adFullWrap A) ^ m) ⟨z.im⟩).val := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
          rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          change t • opBracket A ((((TaylorComplex.complexifyCLM (t • adFullCLM A)) ^ m) z).im) =
            t • opBracket A ((((t • adFullWrap A) ^ m) ⟨z.im⟩).val)
          rw [ih]
    have h1 := hsummW.hasSum
    rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • adFullWrap A)] at h1
    have h1z := (h1.map (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) ⟨z.im⟩)
      (ContinuousLinearMap.apply ℝ _ _).continuous).map NormedWrap.unpackL NormedWrap.unpackL.continuous
    have h2 := hsummC.hasSum
    rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) (TaylorComplex.complexifyCLM (t • adFullCLM A))] at h2
    let imCLM : TaylorComplex (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X) :=
      LinearMap.mkContinuous
        { toFun := TaylorComplex.im
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1 (fun w => by rw [one_mul]; exact TaylorComplex.norm_im_le w)
    have h2z := (h2.map (ContinuousLinearMap.apply ℂ (TaylorComplex (X →L[ℝ] X)) z)
      (ContinuousLinearMap.apply ℂ _ _).continuous).map imCLM imCLM.continuous
    have hfun : (fun m : ℕ => NormedWrap.unpackL (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨z.im⟩ : NormedWrap (X →L[ℝ] X))
        ((m.factorial : ℝ)⁻¹ • (t • adFullWrap A) ^ m))) =
        (fun m : ℕ => imCLM (ContinuousLinearMap.apply ℂ (TaylorComplex (X →L[ℝ] X)) z
          ((m.factorial : ℂ)⁻¹ • (TaylorComplex.complexifyCLM (t • adFullCLM A)) ^ m))) := by
      funext m
      change (m.factorial : ℝ)⁻¹ • ((((t • adFullWrap A) ^ m) ⟨z.im⟩).val) =
        (((m.factorial : ℂ)⁻¹ • (((TaylorComplex.complexifyCLM (t • adFullCLM A)) ^ m) z)).im)
      rw [← hpow m, TaylorComplex.smul_im]
      simp
    dsimp only [Function.comp_def] at h1z h2z
    rw [hfun] at h1z
    change conjCLM A t z.im = (NormedSpace.exp (TaylorComplex.complexifyCLM (t • adFullCLM A)) z).im
    rw [conjCLM_apply, ← exp_adFullWrap_val]
    exact h1z.unique h2z

theorem norm_conj_exp_eq {A : X →L[ℝ] X} (hA : IsExpSkewHermitian A) (B : X →L[ℝ] X) (t : ℝ) :
    ‖NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A)‖ = ‖B‖ := by
  have hcancel : NormedSpace.exp ((-t) • A) * NormedSpace.exp (t • A) = 1 := by
    rw [← exp_add_of_commute_alg (𝕂 := ℝ) (((Commute.refl A).smul_left (-t)).smul_right t)]
    rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x => ?_
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [hA t _]
    calc ‖B (NormedSpace.exp ((-t) • A) x)‖ ≤ ‖B‖ * ‖NormedSpace.exp ((-t) • A) x‖ := B.le_opNorm _
      _ = ‖B‖ * ‖x‖ := by rw [hA (-t) x]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h1 := (NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A)).le_opNorm (NormedSpace.exp (t • A) x)
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at h1
    have h2 : NormedSpace.exp ((-t) • A) (NormedSpace.exp (t • A) x) = x := by
      have := congrArg (fun T : X →L[ℝ] X => T x) hcancel
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this
    rw [h2, hA t _, hA t x] at h1
    exact h1

/-- Restricted adjoint operator `ad(A) : bbdLieSubmodule hg →L[ℝ] bbdLieSubmodule hg`. -/
noncomputable def adSubCLM {g : Set (X →L[ℝ] X)} (hg : IsNormClosedLieSubalgebra g)
    (A : X →L[ℝ] X) (hA : A ∈ g) : bbdLieSubmodule hg →L[ℝ] bbdLieSubmodule hg :=
  LinearMap.mkContinuous
    { toFun := fun B => ⟨opBracket A B.1, hg.2.2.2.2 A hA B.1 B.2⟩
      map_add' := fun B₁ B₂ => Subtype.ext (by simp [opBracket, mul_add, add_mul]; abel)
      map_smul' := fun r B => Subtype.ext (by simp [opBracket, smul_sub]) }
    (2 * ‖A‖) (fun B => by
      change ‖A * B.1 - B.1 * A‖ ≤ 2 * ‖A‖ * ‖B.1‖
      calc ‖A * B.1 - B.1 * A‖ ≤ ‖A * B.1‖ + ‖B.1 * A‖ := norm_sub_le _ _
        _ ≤ ‖A‖ * ‖B.1‖ + ‖B.1‖ * ‖A‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
        _ = 2 * ‖A‖ * ‖B.1‖ := by ring)

/-- Diamond-free wrapper for a norm-closed real Lie subalgebra `g ⊆ X →L[ℝ] X`. -/
abbrev LieSubWrap {g : Set (X →L[ℝ] X)} (hg : IsNormClosedLieSubalgebra g) : Type u :=
  ClosedSubWrap g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1

/-- Diamond-free restricted adjoint operator on `LieSubWrap hg`. -/
noncomputable def adSubWrap {g : Set (X →L[ℝ] X)} (hg : IsNormClosedLieSubalgebra g)
    (A : X →L[ℝ] X) (hA : A ∈ g) :
    LieSubWrap hg →L[ℝ] LieSubWrap hg :=
  LinearMap.mkContinuous
    { toFun := fun B => ⟨opBracket A B.val, hg.2.2.2.2 A hA B.val B.mem⟩
      map_add' := fun B₁ B₂ => ClosedSubWrap.ext (by simp [opBracket, mul_add, add_mul]; abel)
      map_smul' := fun r B => ClosedSubWrap.ext (by simp [opBracket, smul_sub]) }
    (2 * ‖A‖) (fun B => by
      change ‖A * B.val - B.val * A‖ ≤ 2 * ‖A‖ * ‖B.val‖
      calc ‖A * B.val - B.val * A‖ ≤ ‖A * B.val‖ + ‖B.val * A‖ := norm_sub_le _ _
        _ ≤ ‖A‖ * ‖B.val‖ + ‖B.val‖ * ‖A‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
        _ = 2 * ‖A‖ * ‖B.val‖ := by ring)

theorem exp_adSubWrap_val {g : Set (X →L[ℝ] X)} (hg : IsNormClosedLieSubalgebra g)
    {A : X →L[ℝ] X} (hA : A ∈ g) (t : ℝ) (B : LieSubWrap hg) :
    (NormedSpace.exp (t • adSubWrap hg A hA) B).val =
      NormedSpace.exp (t • A) * B.val * NormedSpace.exp ((-t) • A) := by
  have hpow : ∀ m : ℕ, (((t • adSubWrap hg A hA) ^ m) B).val =
      (((t • adFullWrap A) ^ m) ⟨B.val⟩).val := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        change t • opBracket A ((((t • adSubWrap hg A hA) ^ m) B).val) =
          t • opBracket A ((((t • adFullWrap A) ^ m) ⟨B.val⟩).val)
        rw [ih]
  have hsumm1 : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (t • adSubWrap hg A hA) ^ m)) :=
    Summable.of_norm_bounded (g := fun m : ℕ => ‖t • adSubWrap hg A hA‖ ^ m / (m.factorial : ℝ))
      (Real.summable_pow_div_factorial _) fun m => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
  have hsumm2 : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (t • adFullWrap A) ^ m)) :=
    Summable.of_norm_bounded (g := fun m : ℕ => ‖t • adFullWrap A‖ ^ m / (m.factorial : ℝ))
      (Real.summable_pow_div_factorial _) fun m => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
  have h1 := hsumm1.hasSum
  rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • adSubWrap hg A hA)] at h1
  let toOp : LieSubWrap hg →L[ℝ] (X →L[ℝ] X) := ClosedSubWrap.unpackL
  have h1B := (h1.map (ContinuousLinearMap.apply ℝ (LieSubWrap hg) B)
    (ContinuousLinearMap.apply ℝ _ _).continuous).map toOp toOp.continuous
  have h2 := hsumm2.hasSum
  rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • adFullWrap A)] at h2
  have h2B := (h2.map (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨B.val⟩ : NormedWrap (X →L[ℝ] X)))
    (ContinuousLinearMap.apply ℝ _ _).continuous).map NormedWrap.unpackL NormedWrap.unpackL.continuous
  have hfun : (fun m : ℕ => toOp (ContinuousLinearMap.apply ℝ (LieSubWrap hg) B
      ((m.factorial : ℝ)⁻¹ • (t • adSubWrap hg A hA) ^ m))) =
      (fun m : ℕ => NormedWrap.unpackL (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨B.val⟩ : NormedWrap (X →L[ℝ] X))
        ((m.factorial : ℝ)⁻¹ • (t • adFullWrap A) ^ m))) := by
    funext m
    change (m.factorial : ℝ)⁻¹ • ((((t • adSubWrap hg A hA) ^ m) B).val) =
      (m.factorial : ℝ)⁻¹ • ((((t • adFullWrap A) ^ m) ⟨B.val⟩).val)
    rw [hpow m]
  dsimp only [Function.comp_def] at h1B h2B
  rw [hfun] at h1B
  exact (h1B.unique h2B).trans (exp_adFullWrap_val A B.val t)

theorem isExpSkewHermitian_adSubWrap {g : Set (X →L[ℝ] X)} (hg : IsNormClosedLieSubalgebra g)
    {A : X →L[ℝ] X} (hA : A ∈ g) (hA_skew : IsExpSkewHermitian A) :
    IsExpSkewHermitian (adSubWrap hg A hA) := by
  intro t B
  change ‖(NormedSpace.exp (t • adSubWrap hg A hA) B).val‖ = ‖B.val‖
  rw [exp_adSubWrap_val hg hA t B]
  exact norm_conj_exp_eq hA_skew B.val t

/-- A norm-closed real Lie subalgebra `g` is closed under `conjCLM A t` for `A ∈ g`. -/
theorem conjCLM_mem_of_lieSubalgebra {g : Set (X →L[ℝ] X)} (hg : IsNormClosedLieSubalgebra g)
    {A B : X →L[ℝ] X} (hA : A ∈ g) (hB : B ∈ g) (t : ℝ) :
    conjCLM A t B ∈ g := by
  rw [conjCLM_apply, ← exp_adSubWrap_val hg hA t ⟨B, hB⟩]
  exact (NormedSpace.exp (t • adSubWrap hg A hA) ⟨B, hB⟩).mem

omit [CompleteSpace X] in
/-- Jacobi identity for `opBracket` on `X →L[ℝ] X`. -/
theorem opBracket_jacobi (A B C : X →L[ℝ] X) :
    opBracket A (opBracket B C) = opBracket (opBracket A B) C + opBracket B (opBracket A C) := by
  simp only [opBracket, mul_sub, sub_mul, mul_assoc]
  abel

omit [CompleteSpace X] in
/-- Skew-symmetry of `opBracket`. -/
theorem opBracket_anticomm (A B : X →L[ℝ] X) : opBracket B A = -opBracket A B := by
  simp only [opBracket]; abel

omit [CompleteSpace X] in
@[simp] theorem opBracket_zero_left (B : X →L[ℝ] X) : opBracket 0 B = 0 := by
  simp [opBracket]

omit [CompleteSpace X] in
@[simp] theorem opBracket_zero_right (A : X →L[ℝ] X) : opBracket A 0 = 0 := by
  simp [opBracket]

omit [CompleteSpace X] in
@[simp] theorem opBracket_neg_left (A B : X →L[ℝ] X) : opBracket (-A) B = -opBracket A B := by
  simp only [opBracket, neg_mul, mul_neg]; abel

omit [CompleteSpace X] in
@[simp] theorem opBracket_neg_right (A B : X →L[ℝ] X) : opBracket A (-B) = -opBracket A B := by
  simp only [opBracket, neg_mul, mul_neg]; abel

omit [CompleteSpace X] in
theorem opBracket_smul_smul (a b : ℝ) (A B : X →L[ℝ] X) :
    opBracket (a • A) (b • B) = (a * b) • opBracket A B := by
  simp only [opBracket, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, mul_comm b a]

set_option maxHeartbeats 400000 in
/-- Step 3, spectral part: by `SinclairSpectralRadius`, a nonzero exp-skew-Hermitian `D` has
unit approximate eigenvectors of its complexification for the eigenvalue `i ‖D‖`. -/
private theorem exists_approx_eigen_I_norm (hSinclair : SinclairSpectralRadius.{u})
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (D : V →L[ℝ] V) (hD_skew : IsExpSkewHermitian D) (hD_ne0 : D ≠ 0) :
    ∀ n : ℕ, ∃ z : TaylorComplex V,
      ‖z‖ = 1 ∧ ‖(TaylorComplex.complexifyCLM D - (Complex.I * ((‖D‖ : ℝ) : ℂ)) • 1) z‖ <
        (1 : ℝ) / (n + 1 : ℕ) := by
  let Dℂ : TaylorComplex (V) →L[ℂ] TaylorComplex (V) :=
    TaylorComplex.complexifyCLM D
  let H : TaylorComplex (V) →L[ℂ] TaylorComplex (V) :=
    Complex.I • Dℂ
  have hH_norm : ‖H‖ = ‖D‖ := by
    rw [norm_smul, Complex.norm_I, one_mul, TaylorComplex.norm_complexifyCLM]
  have hω_pos : 0 < ‖D‖ := norm_pos_iff.mpr hD_ne0
  have hntV : Nontrivial V := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton] at hcon
    exact hD_ne0 (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hntC : Nontrivial (TaylorComplex V) :=
    ⟨⟨⟨v₀, 0⟩, 0, fun h => hv₀ (congrArg (fun z : TaylorComplex V => z.re) h)⟩⟩
  have hSin := hSinclair (TaylorComplex (V)) H
    (TaylorComplex.isHermitian_I_mul_complexify hD_skew)
  -- Extract `μ ∈ spectrum ℂ H` achieving `‖μ‖ = ‖D‖ =: ω > 0`.
  obtain ⟨μ, hμ_mem, hμ_eq⟩ :=
    spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty (spectrum_nonempty_complex H)
  have hμ_norm : ‖μ‖ = ‖D‖ := by
    have hnn : ‖μ‖₊ = ‖H‖₊ := ENNReal.coe_injective (hμ_eq.trans hSin)
    have h1 : ‖μ‖ = ‖H‖ := congrArg NNReal.toReal hnn
    exact h1.trans hH_norm
  -- Map `μ ∈ spectrum ℂ H` to `ν := -i μ ∈ spectrum ℂ Dℂ` (`ν = ± i ω`), hence `i ω ∈ spectrum ℂ Dℂ` by conjugation.
  let ν : ℂ := -Complex.I * μ
  have hν_mem : ν ∈ spectrum ℂ Dℂ := by
    intro hunit
    have hfact : μ • (1 : TaylorComplex (V) →L[ℂ] TaylorComplex (V)) - H =
        Complex.I • (ν • 1 - Dℂ) := by
      simp only [H, ν, smul_sub, smul_smul]
      have h1 : Complex.I * (-Complex.I * μ) = μ := by
        calc Complex.I * (-Complex.I * μ) = -(Complex.I * Complex.I) * μ := by ring
          _ = -(-1) * μ := by rw [Complex.I_mul_I]
          _ = μ := by ring
      rw [h1]
    have hunit' : IsUnit (ν • (1 : TaylorComplex V →L[ℂ] TaylorComplex V) - Dℂ) := by
      have h := spectrum.mem_resolventSet_iff.mp hunit
      rwa [Algebra.algebraMap_eq_smul_one] at h
    have hH_unit : IsUnit (μ • (1 : TaylorComplex V →L[ℂ] TaylorComplex V) - H) := by
      rw [hfact, Algebra.smul_def]
      exact ((isUnit_iff_ne_zero.mpr Complex.I_ne_zero).map
        (algebraMap ℂ (TaylorComplex V →L[ℂ] TaylorComplex V))).mul hunit'
    exact hμ_mem (by rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one]; exact hH_unit)
  have hDℂ_exp : ∀ (t : ℝ) (z : TaylorComplex (V)),
      ‖NormedSpace.exp ((t : ℂ) • Dℂ) z‖ = ‖z‖ := fun t z => by
    rw [← TaylorComplex.complexifyCLM_smul, ← TaylorComplex.complexifyCLM_exp]
    exact TaylorComplex.complexifyCLM_norm_map _ (hD_skew t) z
  have hν_re : ν.re = 0 := re_eq_zero_of_mem_spectrum_of_exp_iso Dℂ hDℂ_exp hν_mem
  have hν_abs_im : |ν.im| = ‖D‖ := by
    have h1 : ‖ν‖ = ‖D‖ := by
      simp only [ν, norm_mul, norm_neg, Complex.norm_I, one_mul, hμ_norm]
    rw [← h1, Complex.norm_eq_sqrt_sq_add_sq, hν_re]
    simp [Real.sqrt_sq_eq_abs]
  let ω : ℝ := ‖D‖
  -- Get approximate eigenvectors for `(Dℂ, i ω)` using conjugation if `ν.im = -ω`.
  have happrox : ∀ n : ℕ, ∃ z : TaylorComplex (V),
      ‖z‖ = 1 ∧ ‖(Dℂ - (Complex.I * (ω : ℂ)) • 1) z‖ < (1 : ℝ) / (n + 1 : ℕ) := by
    intro n
    obtain ⟨w, hw1, hw_lt⟩ :=
      approx_eigenvector_of_mem_spectrum_of_exp_iso Dℂ hDℂ_exp hν_mem (by positivity : (0 : ℝ) < 1 / (n + 1 : ℕ))
    rcases eq_or_eq_neg_of_abs_eq hν_abs_im with hpos | hneg
    · have hν_eq : ν = Complex.I * (ω : ℂ) := by
        apply Complex.ext <;> simp [hν_re, hpos, ω]
      rw [hν_eq] at hw_lt
      exact ⟨w, hw1, hw_lt⟩
    · have hν_eq : ν = -(Complex.I * (ω : ℂ)) := by
        apply Complex.ext <;> simp [hν_re, hneg, ω]
      refine ⟨TaylorComplex.conj w, by rw [TaylorComplex.norm_conj, hw1], ?_⟩
      have hconj_eq : (Dℂ - (Complex.I * (ω : ℂ)) • 1) (TaylorComplex.conj w) =
          TaylorComplex.conj ((Dℂ - ν • 1) w) := by
        rw [hν_eq]
        simp only [sub_apply, smul_apply, one_apply_eq_self, TaylorComplex.conj_sub,
          TaylorComplex.conj_smul, Dℂ, TaylorComplex.complexifyCLM_conj, map_neg, map_mul,
          Complex.conj_I, Complex.conj_ofReal]
        simp
      rw [hconj_eq, TaylorComplex.norm_conj]
      exact hw_lt
  exact happrox

set_option maxHeartbeats 400000 in
/-- Step 3, algebraic part: brackets `[A, B] = -ω C`, `[A, C] = ω B` (`ω > 0`) between nonzero
elements of `ultraLieClosure g 𝒰` rescale to an exact `su(2)` triple. -/
private theorem su2_of_bracket_pair
    {g : Set (X →L[ℝ] X)} (hg : IsNormClosedLieSubalgebra g)
    (hskew : ∀ S ∈ g, IsExpSkewHermitian S) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ S ∈ g, ∀ x : X, c * ‖S‖ * ‖x‖ ≤ ‖S x‖) (𝒰 : Ultrafilter ℕ)
    {AHat BHat Ĉ : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰}
    (hAHat_mem : AHat ∈ ultraLieClosure g 𝒰) (hBHat_mem : BHat ∈ ultraLieClosure g 𝒰)
    (hĈ_mem : Ĉ ∈ ultraLieClosure g 𝒰)
    (hAHat0 : AHat ≠ 0) (hBHat0 : BHat ≠ 0) (hĈ0 : Ĉ ≠ 0) {ω : ℝ} (hω_pos : 0 < ω)
    (hbr_AB : opBracket AHat BHat = (-ω) • Ĉ) (hbr_AC : opBracket AHat Ĉ = ω • BHat) :
    ∃ e₁ e₂ e₃ : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰,
      e₁ ∈ ultraLieClosure g 𝒰 ∧ e₂ ∈ ultraLieClosure g 𝒰 ∧ e₃ ∈ ultraLieClosure g 𝒰 ∧
      e₁ ≠ 0 ∧
      opBracket e₁ e₂ = e₃ ∧ opBracket e₂ e₃ = e₁ ∧ opBracket e₃ e₁ = e₂ := by
  -- Jacobi gives `[AHat, [BHat, Ĉ]] = 0`, so Step 2 on `ultraLieClosure g 𝒰` gives `[BHat, Ĉ] = κ • AHat`.
  have _ := hĈ0
  have hgU := isNormClosedLieSubalgebra_ultraLieClosure hg 𝒰
  have hskewU := ultraLieClosure_isExpSkewHermitian hskew 𝒰
  have hlowU := ultraLieClosure_bounded_below hc.le hlow 𝒰
  have hjac : opBracket AHat (opBracket BHat Ĉ) = 0 := by
    rw [opBracket_jacobi, hbr_AB, hbr_AC]
    simp only [opBracket, smul_mul_assoc, mul_smul_comm, sub_self, add_zero]
  obtain ⟨κ, hκ⟩ := commuting_skew_collinear hgU hskewU hc hlowU hAHat_mem
    (hgU.2.2.2.2 BHat hBHat_mem Ĉ hĈ_mem) hAHat0 hjac
  -- Show `κ < 0`: `κ = 0` contradicts Step 2 on `(BHat, Ĉ)`; `κ > 0` gives real eigenvalue of `ad(BHat)`.
  have hκ_neg : κ < 0 := by
    rcases lt_trichotomy κ 0 with hlt | rfl | hgt
    · exact hlt
    · rw [zero_smul] at hκ
      obtain ⟨r, hr⟩ := commuting_skew_collinear hgU hskewU hc hlowU hBHat_mem hĈ_mem hBHat0 hκ
      rw [hr] at hbr_AC
      have h1 : opBracket AHat (r • BHat) = r • opBracket AHat BHat := by
        simp only [opBracket, mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [h1, hbr_AB, hr, smul_smul, smul_smul] at hbr_AC
      have h2 : (r * (-ω) * r - ω) • BHat = 0 := by
        rw [sub_smul, hbr_AC, sub_self]
      have hcoef : r * (-ω) * r - ω ≠ 0 := by
        have : r * (-ω) * r - ω = -(ω * (r ^ 2 + 1)) := by ring
        rw [this, neg_ne_zero]
        exact (mul_pos hω_pos (by positivity)).ne'
      exact absurd (smul_eq_zero.mp h2 |>.resolve_left hcoef) hBHat0
    · exfalso
      -- `v := √κ • AHat + √ω • Ĉ ≠ 0` satisfies `ad(BHat) v = √(ω κ) • v`, impossible for `IsExpSkewHermitian (ad BHat)`!
      let α : ℝ := Real.sqrt (ω * κ)
      have hα_pos : 0 < α := Real.sqrt_pos.mpr (mul_pos hω_pos hgt)
      let v : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰 := Real.sqrt κ • AHat + Real.sqrt ω • Ĉ
      have hv0 : v ≠ 0 := by
        intro hv
        have h1 : Real.sqrt ω • Ĉ = -(Real.sqrt κ • AHat) := eq_neg_of_add_eq_zero_right hv
        have hbr : opBracket AHat (Real.sqrt ω • Ĉ) = 0 := by
          rw [h1]; simp [opBracket]
        have hbr' : Real.sqrt ω • opBracket AHat Ĉ = 0 := by
          simpa [opBracket, mul_smul_comm, smul_mul_assoc, smul_sub] using hbr
        rw [hbr_AC, smul_smul] at hbr'
        have hpos : Real.sqrt ω * ω ≠ 0 := (mul_pos (Real.sqrt_pos.mpr hω_pos) hω_pos).ne'
        exact hBHat0 ((smul_eq_zero.mp hbr').resolve_left hpos)
      have heig : opBracket BHat v = α • v := by
        have hBA : opBracket BHat AHat = ω • Ĉ := by rw [opBracket_anticomm, hbr_AB, neg_smul, neg_neg]
        have h1 : opBracket BHat v = Real.sqrt κ • opBracket BHat AHat + Real.sqrt ω • opBracket BHat Ĉ := by
          simp only [v, opBracket, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
          abel
        rw [h1, hBA, hκ, smul_smul, smul_smul]
        have hsq1 : Real.sqrt κ * ω = α * Real.sqrt ω := by
          have : α = Real.sqrt ω * Real.sqrt κ := Real.sqrt_mul hω_pos.le κ
          have hw : Real.sqrt ω * Real.sqrt ω = ω := Real.mul_self_sqrt hω_pos.le
          rw [this]
          calc Real.sqrt κ * ω = Real.sqrt κ * (Real.sqrt ω * Real.sqrt ω) := by rw [hw]
            _ = Real.sqrt ω * Real.sqrt κ * Real.sqrt ω := by ring
        have hsq2 : Real.sqrt ω * κ = α * Real.sqrt κ := by
          have : α = Real.sqrt ω * Real.sqrt κ := Real.sqrt_mul hω_pos.le κ
          rw [this, mul_assoc, Real.mul_self_sqrt hgt.le]
        rw [hsq1, hsq2, ← smul_smul, ← smul_smul, ← smul_add, add_comm]
      have hpow : ∀ m : ℕ, (((adFullWrap BHat) ^ m) ⟨v⟩).val = α ^ m • v := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
            rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
            change opBracket BHat ((((adFullWrap BHat) ^ m) ⟨v⟩).val) = α ^ (m + 1) • v
            rw [ih]
            change adFullCLM BHat (α ^ m • v) = α ^ (m + 1) • v
            rw [map_smul, adFullCLM_apply, heig, smul_smul, pow_succ]
      have hexp_v : (NormedSpace.exp ((1 : ℝ) • adFullWrap BHat) ⟨v⟩).val = Real.exp α • v := by
        have hsumm : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (adFullWrap BHat) ^ m)) :=
          Summable.of_norm_bounded (g := fun m : ℕ => ‖adFullWrap BHat‖ ^ m / (m.factorial : ℝ))
            (Real.summable_pow_div_factorial _) fun m => by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_left
                (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
        have h1 := hsumm.hasSum
        rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (adFullWrap BHat)] at h1
        let vW : NormedWrap (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰) := ⟨v⟩
        let evW : (NormedWrap (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰) →L[ℝ]
            NormedWrap (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰)) →L[ℝ]
            (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰) :=
          NormedWrap.unpackL.comp (ContinuousLinearMap.apply ℝ
            (NormedWrap (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰)) vW)
        have h1v := h1.map evW evW.continuous
        have hfun : (⇑evW ∘ fun m : ℕ => (m.factorial : ℝ)⁻¹ • (adFullWrap BHat) ^ m) =
            (fun m : ℕ => (α ^ m / (m.factorial : ℝ)) • v) := by
          funext m
          change (m.factorial : ℝ)⁻¹ • ((((adFullWrap BHat) ^ m) ⟨v⟩).val) =
            (α ^ m / (m.factorial : ℝ)) • v
          rw [hpow m, smul_smul, div_eq_inv_mul]
        rw [hfun] at h1v
        have h2 : HasSum (fun m : ℕ => (α ^ m / (m.factorial : ℝ)) • v) (Real.exp α • v) := by
          have hs := (Real.summable_pow_div_factorial α).hasSum
          rw [← BanachUltrapower.real_exp_eq_tsum_div α] at hs
          exact hs.smul_const v
        rw [one_smul]
        exact h1v.unique h2
      have hnorm_eq : ‖(NormedSpace.exp ((1 : ℝ) • adFullWrap BHat) ⟨v⟩).val‖ = ‖v‖ := by
        rw [exp_adFullWrap_val]
        exact norm_conj_exp_eq (hskewU BHat hBHat_mem) v 1
      rw [hexp_v, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos α)] at hnorm_eq
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hexp1 : Real.exp α = 1 := mul_right_cancel₀ hv_pos.ne' (by simpa using hnorm_eq)
      have : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα_pos
      linarith
  -- Rescale `(AHat, BHat, Ĉ)` to an exact `su(2)` triple `(e₁, e₂, e₃)`!
  let μ' : ℝ := -κ
  have hμ'_pos : 0 < μ' := neg_pos.mpr hκ_neg
  let s : ℝ := Real.sqrt (ω * μ')
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hω_pos hμ'_pos)
  let e₁ := ω⁻¹ • AHat
  let e₂ := s⁻¹ • BHat
  let e₃ := (-s⁻¹) • Ĉ
  refine ⟨e₁, e₂, e₃,
    hgU.2.2.2.1 _ _ hAHat_mem, hgU.2.2.2.1 _ _ hBHat_mem, hgU.2.2.2.1 _ _ hĈ_mem,
    smul_ne_zero (inv_ne_zero hω_pos.ne') hAHat0, ?_, ?_, ?_⟩
  · show opBracket (ω⁻¹ • AHat) (s⁻¹ • BHat) = (-s⁻¹) • Ĉ
    have hco : ω⁻¹ * s⁻¹ * -ω = -s⁻¹ := by
      rw [mul_neg, mul_comm ω⁻¹ s⁻¹, mul_assoc, inv_mul_cancel₀ hω_pos.ne', mul_one]
    rw [opBracket_smul_smul, hbr_AB, smul_smul, hco]
  · show opBracket (s⁻¹ • BHat) ((-s⁻¹) • Ĉ) = ω⁻¹ • AHat
    have hco : s⁻¹ * -s⁻¹ * κ = ω⁻¹ := by
      have hκeq : κ = -μ' := (neg_neg κ).symm
      have hs2 : s * s = ω * μ' := Real.mul_self_sqrt (mul_pos hω_pos hμ'_pos).le
      calc s⁻¹ * -s⁻¹ * κ = μ' / (s * s) := by rw [hκeq]; ring
        _ = μ' / (ω * μ') := by rw [hs2]
        _ = ω⁻¹ := div_mul_cancel_right₀ hμ'_pos.ne' ω
    rw [opBracket_smul_smul, hκ, smul_smul, hco]
  · show opBracket ((-s⁻¹) • Ĉ) (ω⁻¹ • AHat) = s⁻¹ • BHat
    have hco : -((-s⁻¹) * ω⁻¹ * ω) = s⁻¹ := by
      rw [mul_assoc, inv_mul_cancel₀ hω_pos.ne', mul_one, neg_neg]
    rw [opBracket_smul_smul, opBracket_anticomm, hbr_AC, smul_neg, smul_smul, ← neg_smul, hco]

set_option maxHeartbeats 400000 in
/-- Step 3 of Lemma 6: if `g` has two linearly independent elements, `SinclairSpectralRadius`
extracts an `su(2)` triple `e₁, e₂, e₃` in `ultraLieClosure g (Filter.hyperfilter ℕ)`. -/
theorem exists_su2_in_ultraLie
    (hSinclair : SinclairSpectralRadius.{u})
    {g : Set (X →L[ℝ] X)} (hg : IsNormClosedLieSubalgebra g)
    (hskew : ∀ S ∈ g, IsExpSkewHermitian S) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ S ∈ g, ∀ x : X, c * ‖S‖ * ‖x‖ ≤ ‖S x‖)
    {A₁ A₂ : X →L[ℝ] X} (hA₁ : A₁ ∈ g) (hA₂ : A₂ ∈ g) (hA₁0 : A₁ ≠ 0)
    (hIndep : ∀ r : ℝ, A₂ ≠ r • A₁) :
    let 𝒰 := Filter.hyperfilter ℕ
    ∃ e₁ e₂ e₃ : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰,
      e₁ ∈ ultraLieClosure g 𝒰 ∧ e₂ ∈ ultraLieClosure g 𝒰 ∧ e₃ ∈ ultraLieClosure g 𝒰 ∧
      e₁ ≠ 0 ∧
      opBracket e₁ e₂ = e₃ ∧ opBracket e₂ e₃ = e₁ ∧ opBracket e₃ e₁ = e₂ := by
  let 𝒰 := Filter.hyperfilter ℕ
  let D : LieSubWrap hg →L[ℝ] LieSubWrap hg := adSubWrap hg A₁ hA₁
  have hD_skew : IsExpSkewHermitian D := isExpSkewHermitian_adSubWrap hg hA₁ (hskew A₁ hA₁)
  have hD_ne0 : D ≠ 0 := by
    intro h0
    have hcomm : opBracket A₁ A₂ = 0 := congrArg (fun w : LieSubWrap hg => w.val)
      (congrArg (fun T : LieSubWrap hg →L[ℝ] LieSubWrap hg => T ⟨A₂, hA₂⟩) h0)
    obtain ⟨r, hr⟩ := commuting_skew_collinear hg hskew hc hlow hA₁ hA₂ hA₁0 hcomm
    exact hIndep r hr
  let Dℂ : TaylorComplex (LieSubWrap hg) →L[ℂ] TaylorComplex (LieSubWrap hg) :=
    TaylorComplex.complexifyCLM D
  have hω_pos : 0 < ‖D‖ := norm_pos_iff.mpr hD_ne0
  let ω : ℝ := ‖D‖
  have happrox : ∀ n : ℕ, ∃ z : TaylorComplex (LieSubWrap hg),
      ‖z‖ = 1 ∧ ‖(Dℂ - (Complex.I * (ω : ℂ)) • 1) z‖ < (1 : ℝ) / (n + 1 : ℕ) :=
    exists_approx_eigen_I_norm hSinclair D hD_skew hD_ne0
  choose zseq hz1 hz_lt using happrox
  let Bseq : ℕ → X →L[ℝ] X := fun n => (zseq n).re.val
  let Cseq : ℕ → X →L[ℝ] X := fun n => (zseq n).im.val
  have hB_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Bseq n‖ ≤ C :=
    ⟨1, zero_le_one, fun n => (TaylorComplex.norm_re_le (zseq n)).trans_eq (hz1 n)⟩
  have hC_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Cseq n‖ ≤ C :=
    ⟨1, zero_le_one, fun n => (TaylorComplex.norm_im_le (zseq n)).trans_eq (hz1 n)⟩
  let AHat : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰 :=
    BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => A₁) ⟨‖A₁‖, norm_nonneg A₁, fun _ => le_rfl⟩
  let BHat : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰 :=
    BanachUltrapower.ultraCLM (𝒰 := 𝒰) Bseq hB_bdd
  let Ĉ : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰 :=
    BanachUltrapower.ultraCLM (𝒰 := 𝒰) Cseq hC_bdd
  have hAHat_mem : AHat ∈ ultraLieClosure g 𝒰 := diag_mem_ultraLieClosure hA₁
  have hBHat_mem : BHat ∈ ultraLieClosure g 𝒰 := subset_closure ⟨Bseq, hB_bdd, fun n => (zseq n).re.mem, rfl⟩
  have hĈ_mem : Ĉ ∈ ultraLieClosure g 𝒰 := subset_closure ⟨Cseq, hC_bdd, fun n => (zseq n).im.mem, rfl⟩
  -- `[AHat, BHat] = -ω • Ĉ` and `[AHat, Ĉ] = ω • BHat`
  have hbr_AB : opBracket AHat BHat = (-ω) • Ĉ := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    apply le_antisymm _ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hrepr : opBracket AHat BHat - (-ω) • Ĉ =
        BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opBracket A₁ (Bseq n) + ω • Cseq n)
          ⟨2 * ‖A₁‖ + ω, by positivity, fun n => by
            calc ‖opBracket A₁ (Bseq n) + ω • Cseq n‖
                ≤ ‖opBracket A₁ (Bseq n)‖ + ‖ω • Cseq n‖ := norm_add_le _ _
              _ ≤ 2 * ‖A₁‖ * ‖Bseq n‖ + ω * ‖Cseq n‖ := by
                  refine add_le_add ?_ (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hω_pos])
                  calc ‖A₁ * Bseq n - Bseq n * A₁‖ ≤ ‖A₁ * Bseq n‖ + ‖Bseq n * A₁‖ := norm_sub_le _ _
                    _ ≤ ‖A₁‖ * ‖Bseq n‖ + ‖Bseq n‖ * ‖A₁‖ :=
                        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
                          (ContinuousLinearMap.opNorm_comp_le _ _)
                    _ = 2 * ‖A₁‖ * ‖Bseq n‖ := by ring
              _ ≤ 2 * ‖A₁‖ * 1 + ω * 1 := by
                  have h1 := (TaylorComplex.norm_re_le (zseq n)).trans_eq (hz1 n)
                  have h2 := (TaylorComplex.norm_im_le (zseq n)).trans_eq (hz1 n)
                  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
                    (mul_le_mul_of_nonneg_left h2 hω_pos.le)
              _ = 2 * ‖A₁‖ + ω := by ring⟩ := by
      simp only [opBracket, neg_smul, sub_neg_eq_add]
      rw [← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_mul,
        ← BanachUltrapower.ultraCLM_sub, ← BanachUltrapower.ultraCLM_smul,
        ← BanachUltrapower.ultraCLM_add]
    rw [hrepr]
    refine BanachUltrapower.norm_ultraCLM_le_of_eventually _ _ hε.le ?_
    have ht : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℕ)) atTop (nhds 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [(ht.mono_left hyperfilter_le_atTop).eventually (Iio_mem_nhds hε)] with n hn
    have hre_eq : ((Dℂ - (Complex.I * (ω : ℂ)) • 1) (zseq n)).re.val.1 = opBracket A₁ (Bseq n) + ω • Cseq n := by
      simp [Dℂ, D, adSubWrap, Bseq, Cseq, sub_eq_add_neg]
    have hre_eq' : ((Dℂ - (Complex.I * (ω : ℂ)) • 1) (zseq n)).re.val = opBracket A₁ (Bseq n) + ω • Cseq n :=
      ContinuousLinearMap.coe_injective (by
        rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul]; exact hre_eq)
    calc ‖opBracket A₁ (Bseq n) + ω • Cseq n‖
        = ‖((Dℂ - (Complex.I * (ω : ℂ)) • 1) (zseq n)).re‖ := by
          rw [← hre_eq']; rfl
      _ ≤ ‖(Dℂ - (Complex.I * (ω : ℂ)) • 1) (zseq n)‖ := TaylorComplex.norm_re_le _
      _ ≤ ε := (hz_lt n).le.trans hn.le
  have hbr_AC : opBracket AHat Ĉ = ω • BHat := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    apply le_antisymm _ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hrepr : opBracket AHat Ĉ - ω • BHat =
        BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun n => opBracket A₁ (Cseq n) - ω • Bseq n)
          ⟨2 * ‖A₁‖ + ω, by positivity, fun n => by
            calc ‖opBracket A₁ (Cseq n) - ω • Bseq n‖
                ≤ ‖opBracket A₁ (Cseq n)‖ + ‖ω • Bseq n‖ := norm_sub_le _ _
              _ ≤ 2 * ‖A₁‖ * ‖Cseq n‖ + ω * ‖Bseq n‖ := by
                  refine add_le_add ?_ (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hω_pos])
                  calc ‖A₁ * Cseq n - Cseq n * A₁‖ ≤ ‖A₁ * Cseq n‖ + ‖Cseq n * A₁‖ := norm_sub_le _ _
                    _ ≤ ‖A₁‖ * ‖Cseq n‖ + ‖Cseq n‖ * ‖A₁‖ :=
                        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
                          (ContinuousLinearMap.opNorm_comp_le _ _)
                    _ = 2 * ‖A₁‖ * ‖Cseq n‖ := by ring
              _ ≤ 2 * ‖A₁‖ * 1 + ω * 1 := by
                  have h1 := (TaylorComplex.norm_im_le (zseq n)).trans_eq (hz1 n)
                  have h2 := (TaylorComplex.norm_re_le (zseq n)).trans_eq (hz1 n)
                  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
                    (mul_le_mul_of_nonneg_left h2 hω_pos.le)
              _ = 2 * ‖A₁‖ + ω := by ring⟩ := by
      simp only [opBracket]
      rw [← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_mul,
        ← BanachUltrapower.ultraCLM_sub, ← BanachUltrapower.ultraCLM_smul,
        ← BanachUltrapower.ultraCLM_sub]
    rw [hrepr]
    refine BanachUltrapower.norm_ultraCLM_le_of_eventually _ _ hε.le ?_
    have ht : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℕ)) atTop (nhds 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [(ht.mono_left hyperfilter_le_atTop).eventually (Iio_mem_nhds hε)] with n hn
    have him_eq : ((Dℂ - (Complex.I * (ω : ℂ)) • 1) (zseq n)).im.val.1 = opBracket A₁ (Cseq n) - ω • Bseq n := by
      simp [Dℂ, D, adSubWrap, Bseq, Cseq]
    have him_eq' : ((Dℂ - (Complex.I * (ω : ℂ)) • 1) (zseq n)).im.val = opBracket A₁ (Cseq n) - ω • Bseq n :=
      ContinuousLinearMap.coe_injective (by
        rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul]; exact him_eq)
    calc ‖opBracket A₁ (Cseq n) - ω • Bseq n‖
        = ‖((Dℂ - (Complex.I * (ω : ℂ)) • 1) (zseq n)).im‖ := by
          rw [← him_eq']; rfl
      _ ≤ ‖(Dℂ - (Complex.I * (ω : ℂ)) • 1) (zseq n)‖ := TaylorComplex.norm_im_le _
      _ ≤ ε := (hz_lt n).le.trans hn.le
  -- `AHat ≠ 0`, `BHat ≠ 0`, `Ĉ ≠ 0`.
  have hAHat0 : AHat ≠ 0 := by
    intro h0
    apply hA₁0
    ext x
    have h1 := congrArg (fun T : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰 =>
      T (BanachUltrapower.diagEmbed X 𝒰 x)) h0
    change BanachUltrapower.diagEmbed X 𝒰 (A₁ x) = BanachUltrapower.diagEmbed X 𝒰 0 at h1
    exact (BanachUltrapower.diagEmbed X 𝒰).injective h1
  have hBHat_or_Ĉ_ne0 : BHat ≠ 0 ∨ Ĉ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hB0, hC0⟩
    -- Since `‖Bseq n‖ + ‖Cseq n‖ ≥ ‖zseq n‖ = 1`, for every `n` either `‖Bseq n‖ ≥ 1/2` or `‖Cseq n‖ ≥ 1/2`.
    have hntX : Nontrivial X := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hA₁0 (by ext x; exact Subsingleton.elim _ _)
    obtain ⟨u0, hu0⟩ := exists_ne (0 : X)
    let u : X := ‖u0‖⁻¹ • u0
    have hu1 : ‖u‖ = 1 := by
      have hp : 0 < ‖u0‖ := norm_pos_iff.mpr hu0
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
    have hsum_ge : ∀ n : ℕ, c / 2 ≤ ‖Bseq n u‖ + ‖Cseq n u‖ := fun n => by
      have h1 : (1 : ℝ) ≤ ‖Bseq n‖ + ‖Cseq n‖ := by
        rw [← hz1 n]; exact TaylorComplex.norm_le_re_add_im (zseq n)
      have hB_low := hlow (Bseq n) (zseq n).re.mem u
      have hC_low := hlow (Cseq n) (zseq n).im.mem u
      rw [hu1, mul_one] at hB_low hC_low
      nlinarith
    have hBu0 : BHat (BanachUltrapower.diagEmbed X 𝒰 u) = 0 := by rw [hB0]; rfl
    have hCu0 : Ĉ (BanachUltrapower.diagEmbed X 𝒰 u) = 0 := by rw [hC0]; rfl
    have hB_tend : Tendsto (fun n => ‖Bseq n u‖) (𝒰 : Filter ℕ) (nhds 0) := by
      have h1 := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) ⟨fun n => Bseq n u, ⟨‖u‖, norm_nonneg u, fun n =>
        (((Bseq n)).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u)
          (show ‖Bseq n‖ ≤ 1 from (TaylorComplex.norm_re_le (zseq n)).trans_eq (hz1 n)))⟩⟩
      change Tendsto (fun n => ‖Bseq n u‖) (𝒰 : Filter ℕ) (nhds ‖BHat (BanachUltrapower.diagEmbed X 𝒰 u)‖) at h1
      rwa [hBu0, norm_zero] at h1
    have hC_tend : Tendsto (fun n => ‖Cseq n u‖) (𝒰 : Filter ℕ) (nhds 0) := by
      have h1 := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) ⟨fun n => Cseq n u, ⟨‖u‖, norm_nonneg u, fun n =>
        (((Cseq n)).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u)
          (show ‖Cseq n‖ ≤ 1 from (TaylorComplex.norm_im_le (zseq n)).trans_eq (hz1 n)))⟩⟩
      change Tendsto (fun n => ‖Cseq n u‖) (𝒰 : Filter ℕ) (nhds ‖Ĉ (BanachUltrapower.diagEmbed X 𝒰 u)‖) at h1
      rwa [hCu0, norm_zero] at h1
    have hle0 : c / 2 ≤ 0 :=
      ge_of_tendsto (by simpa using hB_tend.add hC_tend) (Eventually.of_forall hsum_ge)
    linarith
  have hBHat0 : BHat ≠ 0 := by
    rcases hBHat_or_Ĉ_ne0 with h | hC
    · exact h
    · intro hB0
      rw [hB0, smul_zero] at hbr_AC
      have h1 : opBracket AHat BHat = 0 := by rw [hB0]; simp [opBracket]
      rw [h1] at hbr_AB
      have : Ĉ = 0 := by
        have := congrArg (fun T => (-ω)⁻¹ • T) hbr_AB.symm
        have h3 : ω = 0 ∨ Ĉ = 0 := by
          simpa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hω_pos.ne')] using this
        exact h3.resolve_left hω_pos.ne'
      exact hC this
  have hĈ0 : Ĉ ≠ 0 := by
    intro hC0
    have h1 : opBracket AHat Ĉ = 0 := by rw [hC0]; simp [opBracket]
    rw [h1] at hbr_AC
    have : BHat = 0 := by
      have := congrArg (fun T => ω⁻¹ • T) hbr_AC.symm
      have h3 : ω = 0 ∨ BHat = 0 := by
        simpa [smul_smul, inv_mul_cancel₀ hω_pos.ne'] using this
      exact h3.resolve_left hω_pos.ne'
    exact hBHat0 this
  exact su2_of_bracket_pair hg hskew hc hlow 𝒰 hAHat_mem hBHat_mem hĈ_mem hAHat0 hBHat0 hĈ0
    (ω := ω) hω_pos hbr_AB hbr_AC

end AdjointAndSU2Extraction

/-! ## 5. Step 4 (`sl_2` Ladder Kill of `dim ≥ 4`) and Exported Lemma 6 Interface -/

section DimensionObstruction

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- Any nonzero cyclic `su(2)` triple `e₁, e₂, e₃` (`[e₁, e₂] = e₃`, `[e₂, e₃] = e₁`, `[e₃, e₁] = e₂`)
is linearly independent over `ℝ`. -/
theorem su2_triple_linear_eq_zero {e₁ e₂ e₃ : X →L[ℝ] X} (he₁ : e₁ ≠ 0)
    (h12 : opBracket e₁ e₂ = e₃) (h23 : opBracket e₂ e₃ = e₁) (h31 : opBracket e₃ e₁ = e₂)
    {a b c : ℝ} (hsum : a • e₁ + b • e₂ + c • e₃ = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h13 : opBracket e₁ e₃ = -e₂ := by rw [opBracket_anticomm, h31]
  have h11 : opBracket e₁ e₁ = 0 := by simp [opBracket]
  have he₂ : e₂ ≠ 0 := by
    intro h0; rw [h0] at h23; simp [opBracket] at h23; exact he₁ h23.symm
  have hbr1 : b • e₃ - c • e₂ = 0 := by
    have h := congrArg (opBracket e₁) hsum
    have hlhs : opBracket e₁ (a • e₁ + b • e₂ + c • e₃) = b • e₃ - c • e₂ := by
      simp only [opBracket, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      have : a • (e₁ * e₁) + b • (e₁ * e₂) + c • (e₁ * e₃) -
          (a • (e₁ * e₁) + b • (e₂ * e₁) + c • (e₃ * e₁)) =
          b • opBracket e₁ e₂ + c • opBracket e₁ e₃ := by
        simp only [opBracket, smul_sub]; abel
      rw [this, h12, h13, smul_neg, sub_eq_add_neg]
    have hrhs : opBracket e₁ 0 = 0 := by simp [opBracket]
    rw [hlhs, hrhs] at h; exact h
  have hbr2 : -(b • e₂) - c • e₃ = 0 := by
    have h := congrArg (opBracket e₁) hbr1
    have hlhs : opBracket e₁ (b • e₃ - c • e₂) = -(b • e₂) - c • e₃ := by
      simp only [opBracket, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
      have : b • (e₁ * e₃) - c • (e₁ * e₂) - (b • (e₃ * e₁) - c • (e₂ * e₁)) =
          b • opBracket e₁ e₃ - c • opBracket e₁ e₂ := by
        simp only [opBracket, smul_sub]; abel
      rw [this, h12, h13, smul_neg]
    have hrhs : opBracket e₁ 0 = 0 := by simp [opBracket]
    rw [hlhs, hrhs] at h; exact h
  have hb2c2 : (b ^ 2 + c ^ 2) • e₂ = 0 := by
    have h1 := congrArg (fun T => c • T) hbr1
    have h2 := congrArg (fun T => b • T) hbr2
    simp only [smul_sub, smul_neg, smul_smul, smul_zero] at h1 h2
    have hcomb : (b * b + c * c) • e₂ = -(b • (-(b • e₂) - c • e₃)) - c • (b • e₃ - c • e₂) := by
      simp only [smul_sub, smul_neg, smul_smul, add_smul]
      have : b * c = c * b := mul_comm b c
      rw [this]; abel
    rw [hbr1, hbr2, smul_zero, neg_zero, smul_zero, sub_zero] at hcomb
    simpa [sq] using hcomb
  have hbc : b = 0 ∧ c = 0 := by
    have h0 : b ^ 2 + c ^ 2 = 0 := (smul_eq_zero.mp hb2c2).resolve_right he₂
    exact ⟨by nlinarith, by nlinarith⟩
  rcases hbc with ⟨rfl, rfl⟩
  simp only [zero_smul, add_zero] at hsum
  exact ⟨(smul_eq_zero.mp hsum).resolve_right he₁, rfl, rfl⟩

/-- No element outside `s = span_ℝ {e₁, e₂, e₃}` can have `[e₁, v] ∈ s`. -/
theorem mem_su2_span_of_bracket_e1_mem
    {g : Set (X →L[ℝ] X)} (hg : IsNormClosedLieSubalgebra g)
    (hskew : ∀ S ∈ g, IsExpSkewHermitian S) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ S ∈ g, ∀ x : X, c * ‖S‖ * ‖x‖ ≤ ‖S x‖)
    {e₁ e₂ e₃ : X →L[ℝ] X} (he₁g : e₁ ∈ g) (he₂g : e₂ ∈ g) (he₃g : e₃ ∈ g) (he₁0 : e₁ ≠ 0)
    (h12 : opBracket e₁ e₂ = e₃) (h23 : opBracket e₂ e₃ = e₁) (h31 : opBracket e₃ e₁ = e₂)
    {v : X →L[ℝ] X} (hv : v ∈ g)
    (hbr : opBracket e₁ v ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (X →L[ℝ] X))) :
    v ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (X →L[ℝ] X)) := by
  -- Decompose `[e₁, v] = α • e₁ + β • e₂ + γ • e₃`.
  have _ := h23
  have hmem_iff : ∀ w : X →L[ℝ] X,
      w ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (X →L[ℝ] X)) ↔
        ∃ α β γ : ℝ, w = α • e₁ + β • e₂ + γ • e₃ := by
    intro w
    rw [Submodule.mem_span_insert]
    simp_rw [Submodule.mem_span_insert, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨α, _, ⟨β, _, ⟨γ, rfl⟩, rfl⟩, rfl⟩
      exact ⟨α, β, γ, by abel⟩
    · rintro ⟨α, β, γ, rfl⟩
      exact ⟨α, β • e₂ + γ • e₃, ⟨β, γ • e₃, ⟨γ, rfl⟩, rfl⟩, by abel⟩
  obtain ⟨α, β, γ, hαβγ⟩ := (hmem_iff _).mp hbr
  have h13 : opBracket e₁ e₃ = -e₂ := by rw [opBracket_anticomm, h31]
  let v' : X →L[ℝ] X := v + β • e₃ - γ • e₂
  have hv'_g : v' ∈ g := by
    have : v' = v + β • e₃ + (-γ) • e₂ := by simp [v', sub_eq_add_neg, neg_smul]
    rw [this]
    exact hg.2.2.1 _ (hg.2.2.1 v hv _ (hg.2.2.2.1 β e₃ he₃g)) _ (hg.2.2.2.1 (-γ) e₂ he₂g)
  have hbr_v' : opBracket e₁ v' = α • e₁ := by
    have hlin : opBracket e₁ v' = opBracket e₁ v + β • opBracket e₁ e₃ - γ • opBracket e₁ e₂ := by
      simp only [v', opBracket, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        smul_sub]
      abel
    rw [hlin, hαβγ, h13, h12, smul_neg]
    abel
  -- `(adFullWrap e₁) ^ 2 ⟨v'⟩ = 0`, so `exp(t ad e₁) ⟨v'⟩ = ⟨v' + (t * α) • e₁⟩` for all `t : ℝ`, forcing `α = 0`!
  have hpow0 : ∀ m : ℕ, 2 ≤ m → (((adFullWrap e₁) ^ m) ⟨v'⟩).val = 0 := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction k with
    | zero =>
        change opBracket e₁ (opBracket e₁ v') = 0
        rw [hbr_v']
        simp [opBracket]
    | succ k ih =>
        rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ', ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply]
        change opBracket e₁ ((((adFullWrap e₁) ^ (2 + k)) ⟨v'⟩).val) = 0
        rw [ih (by omega)]
        simp [opBracket]
  have hα0 : α = 0 := by
    by_contra hα
    have hnorm_t : ∀ t : ℝ, ‖v' + (t * α) • e₁‖ = ‖v'‖ := by
      intro t
      have hexp_eq : (NormedSpace.exp (t • adFullWrap e₁) ⟨v'⟩).val = v' + (t * α) • e₁ := by
        have hsumm : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (t • adFullWrap e₁) ^ m)) :=
          Summable.of_norm_bounded (g := fun m : ℕ => ‖t • adFullWrap e₁‖ ^ m / (m.factorial : ℝ))
            (Real.summable_pow_div_factorial _) fun m => by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_left
                (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
        have h1 := hsumm.hasSum
        rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • adFullWrap e₁)] at h1
        have h1v := (h1.map (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨v'⟩ : NormedWrap (X →L[ℝ] X)))
          (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨v'⟩ : NormedWrap (X →L[ℝ] X))).continuous).map
            NormedWrap.unpackL NormedWrap.unpackL.continuous
        dsimp only [Function.comp_def] at h1v
        have hfin : HasSum (fun m : ℕ => NormedWrap.unpackL
            (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨v'⟩ : NormedWrap (X →L[ℝ] X))
              ((m.factorial : ℝ)⁻¹ • (t • adFullWrap e₁) ^ m))) (v' + (t * α) • e₁) := by
          have hzero : ∀ m ∉ Finset.range 2, NormedWrap.unpackL
              (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨v'⟩ : NormedWrap (X →L[ℝ] X))
                ((m.factorial : ℝ)⁻¹ • (t • adFullWrap e₁) ^ m)) = 0 := by
            intro m hm
            simp only [Finset.mem_range, not_lt] at hm
            change (m.factorial : ℝ)⁻¹ • ((((t • adFullWrap e₁) ^ m) ⟨v'⟩).val) = 0
            rw [smul_pow, smul_apply, NormedWrap.smul_val, hpow0 m hm, smul_zero, smul_zero]
          have hsum := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hzero
          have hval : ∑ m ∈ Finset.range 2, NormedWrap.unpackL
              (ContinuousLinearMap.apply ℝ (NormedWrap (X →L[ℝ] X)) (⟨v'⟩ : NormedWrap (X →L[ℝ] X))
                ((m.factorial : ℝ)⁻¹ • (t • adFullWrap e₁) ^ m)) = v' + (t * α) • e₁ := by
            rw [Finset.sum_range_succ, Finset.sum_range_one]
            change ((0 : ℕ).factorial : ℝ)⁻¹ • ((((t • adFullWrap e₁) ^ 0) ⟨v'⟩).val) +
              ((1 : ℕ).factorial : ℝ)⁻¹ • ((((t • adFullWrap e₁) ^ 1) ⟨v'⟩).val) = v' + (t * α) • e₁
            simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
              pow_zero, pow_one, one_apply_eq_self, smul_apply, NormedWrap.smul_val,
              adFullWrap_apply, hbr_v', smul_smul, one_mul]
          rwa [hval] at hsum
        exact h1v.unique hfin
      have hiso : ‖(NormedSpace.exp (t • adFullWrap e₁) ⟨v'⟩).val‖ = ‖v'‖ := by
        rw [exp_adFullWrap_val]
        exact norm_conj_exp_eq (hskew e₁ he₁g) v' t
      rwa [hexp_eq] at hiso
    -- Choose `t` so `|t * α| * ‖e₁‖ > 2 * ‖v'‖ + 1`, contradicting `‖v' + (t * α) • e₁‖ = ‖v'‖`.
    have he1_pos : 0 < ‖e₁‖ := norm_pos_iff.mpr he₁0
    let t : ℝ := (2 * ‖v'‖ + 1) / (|α| * ‖e₁‖)
    have htri : ‖(t * α) • e₁‖ ≤ ‖v' + (t * α) • e₁‖ + ‖v'‖ := by
      have hrew : (t * α) • e₁ = (v' + (t * α) • e₁) - v' := by abel
      exact (congrArg norm hrew).le.trans (norm_sub_le _ _)
    rw [hnorm_t t, norm_smul, Real.norm_eq_abs, abs_mul] at htri
    have ht_nn : 0 ≤ t := by positivity
    rw [abs_of_nonneg ht_nn] at htri
    have hval : t * |α| * ‖e₁‖ = 2 * ‖v'‖ + 1 := by
      simp only [t]; field_simp [(abs_pos.mpr hα).ne', he1_pos.ne']
    linarith
  rw [hα0, zero_smul] at hbr_v'
  obtain ⟨r, hr⟩ := commuting_skew_collinear hg hskew hc hlow he₁g hv'_g he₁0 hbr_v'
  rw [hmem_iff]
  refine ⟨r, γ, -β, ?_⟩
  have : v = v' + γ • e₂ - β • e₃ := by simp [v']
  rw [this, hr, neg_smul, sub_eq_add_neg]

/-- Sub-step: `h⁻¹ • (a - b) - c = h⁻¹ • (a - b - h • c)` for `h ≠ 0`. -/
private theorem inv_smul_sub_sub_aux {V : Type*} [AddCommGroup V] [Module ℝ V]
    {h : ℝ} (hh0 : h ≠ 0) (a b c : V) :
    h⁻¹ • (a - b) - c = h⁻¹ • (a - b - h • c) := by
  rw [smul_sub h⁻¹ (a - b) (h • c), smul_smul, inv_mul_cancel₀ hh0, one_smul]

/-- `s ↦ exp(s • A) v` has derivative `A (exp(t • A) v)` at `t`. -/
private theorem hasDerivAt_exp_smul_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (A : V →L[ℝ] V) (v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) v)
      (A (NormedSpace.exp (t • A) v)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcomm : ∀ h : ℝ, NormedSpace.exp ((t + h) • A) =
      NormedSpace.exp (h • A) * NormedSpace.exp (t • A) := fun h => by
    rw [add_smul, add_comm, exp_add_of_commute_alg (𝕂 := ℝ) (((Commute.refl A).smul_left h).smul_right t)]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hC : 0 < ‖A‖ ^ 2 * Real.exp ‖A‖ * ‖NormedSpace.exp (t • A) v‖ + 1 := by positivity
  refine Filter.eventually_iff_exists_mem.2
    ⟨Metric.ball (0 : ℝ) (min 1 (ε / (‖A‖ ^ 2 * Real.exp ‖A‖ * ‖NormedSpace.exp (t • A) v‖ + 1))) ∩ ({0} : Set ℝ)ᶜ,
     inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (lt_min zero_lt_one (div_pos hε hC))))
       self_mem_nhdsWithin, fun h hh => ?_⟩
  rcases hh with ⟨hhball, hh0⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hh0
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hhball
  have hh1 : |h| < 1 := lt_of_lt_of_le hhball (min_le_left _ _)
  have hh2 : |h| < ε / (‖A‖ ^ 2 * Real.exp ‖A‖ * ‖NormedSpace.exp (t • A) v‖ + 1) :=
    lt_of_lt_of_le hhball (min_le_right _ _)
  rw [dist_eq_norm, hcomm h]
  have hdiff : h⁻¹ • ((NormedSpace.exp (h • A) * NormedSpace.exp (t • A)) v - NormedSpace.exp (t • A) v) -
      A (NormedSpace.exp (t • A) v) =
      h⁻¹ • ((NormedSpace.exp (h • A) - 1 - h • A) (NormedSpace.exp (t • A) v)) := by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_apply,
      one_apply_eq_self, smul_apply]
    exact inv_smul_sub_sub_aux hh0 _ _ _
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv]
  have htail := norm_exp_sub_one_sub_le_alg (h • A)
  rw [norm_smul, Real.norm_eq_abs] at htail
  have hexp_le : Real.exp (|h| * ‖A‖) ≤ Real.exp ‖A‖ :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg A) hh1.le)
  have hbound : |h|⁻¹ * ‖(NormedSpace.exp (h • A) - 1 - h • A) (NormedSpace.exp (t • A) v)‖ ≤
      |h| * (‖A‖ ^ 2 * Real.exp ‖A‖ * ‖NormedSpace.exp (t • A) v‖) := by
    have h1 := (NormedSpace.exp (h • A) - 1 - h • A).le_opNorm (NormedSpace.exp (t • A) v)
    calc |h|⁻¹ * ‖(NormedSpace.exp (h • A) - 1 - h • A) (NormedSpace.exp (t • A) v)‖
        ≤ |h|⁻¹ * ((|h| * ‖A‖) ^ 2 * Real.exp (|h| * ‖A‖) * ‖NormedSpace.exp (t • A) v‖) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right htail (norm_nonneg _)
      _ ≤ |h|⁻¹ * ((|h| * ‖A‖) ^ 2 * Real.exp ‖A‖ * ‖NormedSpace.exp (t • A) v‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (norm_nonneg _)
      _ = |h| * (‖A‖ ^ 2 * Real.exp ‖A‖ * ‖NormedSpace.exp (t • A) v‖) := by
            have habs : |h| ≠ 0 := abs_ne_zero.mpr hh0
            field_simp [habs]
  have hlt : |h| * (‖A‖ ^ 2 * Real.exp ‖A‖ * ‖NormedSpace.exp (t • A) v‖) < ε := by
    have h3 : |h| * (‖A‖ ^ 2 * Real.exp ‖A‖ * ‖NormedSpace.exp (t • A) v‖ + 1) < ε :=
      (lt_div_iff₀ hC).mp hh2
    nlinarith [abs_nonneg h]
  exact hbound.trans_lt hlt

set_option maxHeartbeats 400000 in
/-- `conjCLM e₁ (2π)` (`exp(2π ad(e₁))`) fixes `e₁`, `e₂`, and `e₃` for any cyclic `su(2)` triple. -/
theorem conjCLM_two_pi_su2 {e₁ e₂ e₃ : X →L[ℝ] X}
    (h12 : opBracket e₁ e₂ = e₃) (h23 : opBracket e₂ e₃ = e₁) (h31 : opBracket e₃ e₁ = e₂) :
    conjCLM e₁ (2 * Real.pi) e₁ = e₁ ∧
    conjCLM e₁ (2 * Real.pi) e₂ = e₂ ∧
    conjCLM e₁ (2 * Real.pi) e₃ = e₃ := by
  have _ := h23
  have h13 : opBracket e₁ e₃ = -e₂ := by rw [opBracket_anticomm, h31]
  have h11 : opBracket e₁ e₁ = 0 := by simp [opBracket]
  let W := NormedWrap (X →L[ℝ] X)
  let A₀ : W →L[ℝ] W := adFullWrap e₁
  have hderiv_exp : ∀ (A : W →L[ℝ] W) (v : W) (t : ℝ),
      HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) v) (A (NormedSpace.exp (t • A) v)) t :=
    fun A v t => hasDerivAt_exp_smul_apply A v t
  have hcancel : ∀ t : ℝ, NormedSpace.exp (t • A₀) * NormedSpace.exp ((-t) • A₀) = 1 :=
    fun t => by
      rw [← exp_add_of_commute_alg (𝕂 := ℝ) (((Commute.refl A₀).smul_left t).smul_right (-t))]
      rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hcomm_ad : ∀ (s : ℝ) (v : W),
      A₀ (NormedSpace.exp (s • A₀) v) = NormedSpace.exp (s • A₀) (A₀ v) := fun s v => by
    have hpow : ∀ m : ℕ, A₀ * (s • A₀) ^ m = (s • A₀) ^ m * A₀ := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ, ← mul_assoc, ih, mul_assoc, mul_smul_comm, ← smul_mul_assoc, ← mul_assoc]
    have hsumm : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (s • A₀) ^ m)) :=
      Summable.of_norm_bounded (g := fun m : ℕ => ‖s • A₀‖ ^ m / (m.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun m => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
    have hA := hsumm.hasSum
    rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (s • A₀)] at hA
    have hL := hA.mul_left A₀
    have hR := hA.mul_right A₀
    have hfun : (fun m : ℕ => A₀ * ((m.factorial : ℝ)⁻¹ • (s • A₀) ^ m)) =
        (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (s • A₀) ^ m) * A₀) := by
      funext m; rw [mul_smul_comm, smul_mul_assoc, hpow m]
    rw [hfun] at hL
    exact congrArg (fun T : W →L[ℝ] W => T v) (hL.unique hR)
  have hfix1 : ∀ t : ℝ, NormedSpace.exp (t • A₀) ⟨e₁⟩ = ⟨e₁⟩ := fun t => by
    have hderiv0 : ∀ s : ℝ, HasDerivAt (fun r => NormedSpace.exp (r • A₀) ⟨e₁⟩) 0 s := fun s => by
      have h1 := hderiv_exp A₀ ⟨e₁⟩ s
      have hcomm : A₀ (NormedSpace.exp (s • A₀) ⟨e₁⟩) = 0 := by
        rw [hcomm_ad s ⟨e₁⟩]
        have he10 : A₀ ⟨e₁⟩ = 0 := NormedWrap.ext h11
        rw [he10, map_zero]
      rwa [hcomm] at h1
    have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv0 s).differentiableAt)
      (fun s => (hderiv0 s).deriv) t 0
    simpa [zero_smul, NormedSpace.exp_zero] using hconst
  have hrot : ∀ t : ℝ,
      NormedSpace.exp (t • A₀) ⟨e₂⟩ = Real.cos t • ⟨e₂⟩ + Real.sin t • ⟨e₃⟩ ∧
      NormedSpace.exp (t • A₀) ⟨e₃⟩ = (-Real.sin t) • ⟨e₂⟩ + Real.cos t • ⟨e₃⟩ := by
    have hdiff_neg : ∀ (v : W) (s : ℝ),
        HasDerivAt (fun r => NormedSpace.exp ((-r) • A₀) v)
          (-(A₀ (NormedSpace.exp ((-s) • A₀) v))) s := fun v s => by
      have h1 := (hderiv_exp A₀ v (-s)).scomp s (hasDerivAt_neg s)
      dsimp only [Function.comp_def] at h1
      simpa [neg_smul, neg_one_smul] using h1
    have hderiv_f : ∀ (u w : ℝ → ℝ) (u' w' : ℝ → ℝ),
        (∀ s, HasDerivAt u (u' s) s) → (∀ s, HasDerivAt w (w' s) s) →
        (∀ s, u' s = -w s ∧ w' s = u s) →
        ∀ t : ℝ, NormedSpace.exp ((-t) • A₀) (u t • ⟨e₂⟩ + w t • ⟨e₃⟩) = u 0 • ⟨e₂⟩ + w 0 • ⟨e₃⟩ := by
      intro u w u' w' hu hw hode t
      let f : ℝ → W := fun s =>
        u s • NormedSpace.exp ((-s) • A₀) ⟨e₂⟩ +
        w s • NormedSpace.exp ((-s) • A₀) ⟨e₃⟩
      have hf_eq : ∀ s, f s = NormedSpace.exp ((-s) • A₀) (u s • ⟨e₂⟩ + w s • ⟨e₃⟩) := fun s => by
        simp [f, map_add, map_smul]
      have hf_deriv : ∀ s, HasDerivAt f 0 s := fun s => by
        have h1 := (hu s).smul (hdiff_neg ⟨e₂⟩ s)
        have h2 := (hw s).smul (hdiff_neg ⟨e₃⟩ s)
        have hsum := h1.add h2
        refine hsum.congr_deriv ?_
        have ha2 : A₀ ⟨e₂⟩ = ⟨e₃⟩ := NormedWrap.ext h12
        have ha3 : A₀ ⟨e₃⟩ = -⟨e₂⟩ := NormedWrap.ext h13
        rw [hcomm_ad (-s) ⟨e₂⟩, hcomm_ad (-s) ⟨e₃⟩, ha2, ha3, map_neg,
          (hode s).1, (hode s).2]
        simp only [neg_smul, smul_neg]
        abel
      have hconst := is_const_of_deriv_eq_zero (fun s => (hf_deriv s).differentiableAt)
        (fun s => (hf_deriv s).deriv) t 0
      rw [hf_eq t, hf_eq 0, neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hconst
      exact hconst
    intro t
    constructor
    · have h := hderiv_f Real.cos Real.sin (fun s => -Real.sin s) Real.cos
        Real.hasDerivAt_cos Real.hasDerivAt_sin (fun _ => ⟨rfl, rfl⟩) t
      have h' : NormedSpace.exp ((-t) • A₀) (Real.cos t • ⟨e₂⟩ + Real.sin t • ⟨e₃⟩) =
          (⟨e₂⟩ : W) :=
        h.trans (NormedWrap.ext (show Real.cos 0 • e₂ + Real.sin 0 • e₃ = e₂ by
          rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]))
      have h2 := congrArg (fun x : W => NormedSpace.exp (t • A₀) x) h'
      have hl : NormedSpace.exp (t • A₀) (NormedSpace.exp ((-t) • A₀)
          (Real.cos t • ⟨e₂⟩ + Real.sin t • ⟨e₃⟩)) = Real.cos t • ⟨e₂⟩ + Real.sin t • ⟨e₃⟩ := by
        have := congrArg (fun T : W →L[ℝ] W => T (Real.cos t • ⟨e₂⟩ + Real.sin t • ⟨e₃⟩))
          (hcancel t)
        simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this
      rw [hl] at h2
      exact h2.symm
    · have h := hderiv_f (fun s => -Real.sin s) Real.cos (fun s => -Real.cos s) (fun s => -Real.sin s)
        (fun s => (Real.hasDerivAt_sin s).neg) Real.hasDerivAt_cos (fun _ => ⟨rfl, rfl⟩) t
      have h' : NormedSpace.exp ((-t) • A₀) ((-Real.sin t) • ⟨e₂⟩ + Real.cos t • ⟨e₃⟩) =
          (⟨e₃⟩ : W) :=
        h.trans (NormedWrap.ext (show (-Real.sin 0) • e₂ + Real.cos 0 • e₃ = e₃ by
          rw [Real.cos_zero, Real.sin_zero, neg_zero, zero_smul, one_smul, zero_add]))
      have h2 := congrArg (fun x : W => NormedSpace.exp (t • A₀) x) h'
      have hl : NormedSpace.exp (t • A₀) (NormedSpace.exp ((-t) • A₀)
          ((-Real.sin t) • ⟨e₂⟩ + Real.cos t • ⟨e₃⟩)) = (-Real.sin t) • ⟨e₂⟩ + Real.cos t • ⟨e₃⟩ := by
        have := congrArg (fun T : W →L[ℝ] W => T ((-Real.sin t) • ⟨e₂⟩ + Real.cos t • ⟨e₃⟩))
          (hcancel t)
        simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using this
      rw [hl] at h2
      exact h2.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [conjCLM_apply, ← exp_adFullWrap_val]
    exact congrArg NormedWrap.val (hfix1 (2 * Real.pi))
  · rw [conjCLM_apply, ← exp_adFullWrap_val]
    exact (congrArg NormedWrap.val (hrot (2 * Real.pi)).1).trans
      (show Real.cos (2 * Real.pi) • e₂ + Real.sin (2 * Real.pi) • e₃ = e₂ by
        rw [Real.cos_two_pi, Real.sin_two_pi, one_smul, zero_smul, add_zero])
  · rw [conjCLM_apply, ← exp_adFullWrap_val]
    exact (congrArg NormedWrap.val (hrot (2 * Real.pi)).2).trans
      (show (-Real.sin (2 * Real.pi)) • e₂ + Real.cos (2 * Real.pi) • e₃ = e₃ by
        rw [Real.cos_two_pi, Real.sin_two_pi, neg_zero, zero_smul, one_smul, zero_add])

set_option maxHeartbeats 1000000 in
/-- Pure-algebra contradiction for `j = 1/2`: a complex spin-1/2 highest-weight pair `(v₀, v₁)`
in the `(-1)`-eigenspace of `τ` whose brackets lie in `s_ℂ` forces `[v₀.re, v₀.im] = 0`,
contradicting Step 2 (`commuting_skew_collinear`). -/
theorem contradiction_of_spin_half
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {h : Set (Y →L[ℝ] Y)} (hh : IsNormClosedLieSubalgebra h)
    (hskew : ∀ S ∈ h, IsExpSkewHermitian S) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ S ∈ h, ∀ y : Y, c * ‖S‖ * ‖y‖ ≤ ‖S y‖)
    {e₁ e₂ e₃ : Y →L[ℝ] Y} (he₁h : e₁ ∈ h) (he₂h : e₂ ∈ h) (he₃h : e₃ ∈ h) (he₁0 : e₁ ≠ 0)
    (h12 : opBracket e₁ e₂ = e₃) (h23 : opBracket e₂ e₃ = e₁) (h31 : opBracket e₃ e₁ = e₂)
    {v₀ v₁ : TaylorComplex (Y →L[ℝ] Y)}
    (hv₀_mem : v₀.re ∈ h ∧ v₀.im ∈ h) (hv₁_mem : v₁.re ∈ h ∧ v₁.im ∈ h)
    (hv₀_ne0 : v₀ ≠ 0)
    -- `H v₀ = (1/2) v₀`, `H v₁ = -(1/2) v₁`, `E₊ v₀ = 0`, `E₋ v₀ = v₁`, `E₋ v₁ = 0`, `E₊ v₁ = v₀`
    (hH0 : Complex.I • TaylorComplex.complexifyCLM (adFullCLM e₁) v₀ = ((1 / 2 : ℝ) : ℂ) • v₀)
    (hH1 : Complex.I • TaylorComplex.complexifyCLM (adFullCLM e₁) v₁ = ((-(1 / 2 : ℝ)) : ℂ) • v₁)
    (hEp0 : (Complex.I • TaylorComplex.complexifyCLM (adFullCLM e₂) -
        TaylorComplex.complexifyCLM (adFullCLM e₃)) v₀ = 0)
    (hEm0 : (Complex.I • TaylorComplex.complexifyCLM (adFullCLM e₂) +
        TaylorComplex.complexifyCLM (adFullCLM e₃)) v₀ = v₁)
    (hEp1 : (Complex.I • TaylorComplex.complexifyCLM (adFullCLM e₂) -
        TaylorComplex.complexifyCLM (adFullCLM e₃)) v₁ = v₀)
    -- Brackets of real/imag parts of `v₀, v₁` land in `s = span_ℝ {e₁, e₂, e₃}`!
    (hbr_in_s : ∀ a b : Y →L[ℝ] Y,
      (a = v₀.re ∨ a = v₀.im ∨ a = v₁.re ∨ a = v₁.im) →
      (b = v₀.re ∨ b = v₀.im ∨ b = v₁.re ∨ b = v₁.im) →
      opBracket a b ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y))) :
    False := by
  -- Define `ℂ`-bilinear bracket `[z, w]_ℂ` on `TaylorComplex (Y →L[ℝ] Y)`!
  have _ := And.intro he₁h (And.intro he₂h (And.intro he₃h hv₁_mem))
  let brC : TaylorComplex (Y →L[ℝ] Y) → TaylorComplex (Y →L[ℝ] Y) → TaylorComplex (Y →L[ℝ] Y) :=
    fun z w => ⟨opBracket z.re w.re - opBracket z.im w.im,
      opBracket z.re w.im + opBracket z.im w.re⟩
  have hbrC_anti : ∀ z w, brC w z = -brC z w := fun z w => by
    apply TaylorComplex.ext <;>
      simp only [brC, TaylorComplex.neg_re, TaylorComplex.neg_im, opBracket] <;> abel
  have hbrC_self : ∀ z, brC z z = 0 := fun z => by
    apply TaylorComplex.ext <;> simp [brC, opBracket]
  have hbrC_add_l : ∀ z₁ z₂ w, brC (z₁ + z₂) w = brC z₁ w + brC z₂ w := fun z₁ z₂ w => by
    apply TaylorComplex.ext <;> simp [brC, opBracket, add_mul, mul_add] <;> abel
  have hbrC_add_r : ∀ z w₁ w₂, brC z (w₁ + w₂) = brC z w₁ + brC z w₂ := fun z w₁ w₂ => by
    apply TaylorComplex.ext <;> simp [brC, opBracket, add_mul, mul_add] <;> abel
  have hbrC_smul_l : ∀ (s : ℂ) z w, brC (s • z) w = s • brC z w := fun s z w => by
    apply TaylorComplex.ext <;>
      simp only [brC, TaylorComplex.smul_re, TaylorComplex.smul_im, opBracket,
        sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add] <;>
      abel
  have hbrC_smul_r : ∀ (s : ℂ) z w, brC z (s • w) = s • brC z w := fun s z w => by
    apply TaylorComplex.ext <;>
      simp only [brC, TaylorComplex.smul_re, TaylorComplex.smul_im, opBracket,
        sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add] <;>
      abel
  have hbrC_conj : ∀ z w, TaylorComplex.conj (brC z w) = brC (TaylorComplex.conj z) (TaylorComplex.conj w) :=
    fun z w => by
      apply TaylorComplex.ext <;> simp [brC, opBracket, mul_neg, neg_mul]
      abel
  have hbrC_jac : ∀ x y z, brC x (brC y z) = brC (brC x y) z + brC y (brC x z) := fun x y z => by
    apply TaylorComplex.ext <;>
      simp only [brC, TaylorComplex.add_re, TaylorComplex.add_im, opBracket,
        sub_mul, mul_sub, add_mul, mul_add, mul_assoc] <;>
      abel
  -- Complexified generators `E1, fP, fM`
  let E1 : TaylorComplex (Y →L[ℝ] Y) := ⟨e₁, 0⟩
  let E2 : TaylorComplex (Y →L[ℝ] Y) := ⟨e₂, 0⟩
  let E3 : TaylorComplex (Y →L[ℝ] Y) := ⟨e₃, 0⟩
  let fP : TaylorComplex (Y →L[ℝ] Y) := Complex.I • E2 - E3
  let fM : TaylorComplex (Y →L[ℝ] Y) := Complex.I • E2 + E3
  have had_E1 : ∀ z, TaylorComplex.complexifyCLM (adFullCLM e₁) z = brC E1 z := fun z => by
    apply TaylorComplex.ext <;> simp [brC, E1, opBracket]
  have had_fP : ∀ z, (Complex.I • TaylorComplex.complexifyCLM (adFullCLM e₂) -
      TaylorComplex.complexifyCLM (adFullCLM e₃)) z = brC fP z := fun z => by
    apply TaylorComplex.ext <;> simp [brC, fP, E2, E3, opBracket] <;> abel
  have had_fM : ∀ z, (Complex.I • TaylorComplex.complexifyCLM (adFullCLM e₂) +
      TaylorComplex.complexifyCLM (adFullCLM e₃)) z = brC fM z := fun z => by
    apply TaylorComplex.ext <;> simp [brC, fM, E2, E3, opBracket] <;> abel
  -- Exact complex bracket identities for `E1, fP, fM`:
  have hbr_E1_fP : brC E1 fP = (-Complex.I) • fP := by
    have h13 : opBracket e₁ e₃ = -e₂ := by rw [opBracket_anticomm, h31]
    apply TaylorComplex.ext <;>
      simp only [brC, E1, E2, E3, fP, TaylorComplex.sub_re, TaylorComplex.sub_im,
        TaylorComplex.smul_re, TaylorComplex.smul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, zero_smul, one_smul, sub_zero, zero_sub, add_zero,
        neg_zero, neg_smul, opBracket_neg_right, opBracket_zero_left,
        h12, h13]
    abel
  have hbr_E1_fM : brC E1 fM = Complex.I • fM := by
    have h13 : opBracket e₁ e₃ = -e₂ := by rw [opBracket_anticomm, h31]
    apply TaylorComplex.ext <;>
      simp only [brC, E1, E2, E3, fM, TaylorComplex.add_re, TaylorComplex.add_im,
        TaylorComplex.smul_re, TaylorComplex.smul_im, Complex.I_re, Complex.I_im,
        zero_smul, one_smul, sub_zero, zero_sub, add_zero, zero_add,
        opBracket_zero_left, h12, h13]
  have hbr_fP_E1 : brC fP E1 = Complex.I • fP := by
    rw [hbrC_anti, hbr_E1_fP, TaylorComplex.tc_neg_smul, TaylorComplex.tc_neg_neg]
  have hbr_fP_fM : brC fP fM = (2 * Complex.I) • E1 := by
    have h32 : opBracket e₃ e₂ = -e₁ := by rw [opBracket_anticomm, h23]
    have h22 : opBracket e₂ e₂ = 0 := by simp [opBracket]
    have h33 : opBracket e₃ e₃ = 0 := by simp [opBracket]
    apply TaylorComplex.ext <;>
      simp only [brC, E1, E2, E3, fP, fM, TaylorComplex.sub_re, TaylorComplex.sub_im,
        TaylorComplex.add_re, TaylorComplex.add_im, TaylorComplex.smul_re, TaylorComplex.smul_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
        Complex.im_ofNat, mul_zero, mul_one, sub_zero, zero_sub, add_zero, zero_add,
        zero_smul, one_smul, two_smul, opBracket_neg_left,
        h23, h32, h22, h33] <;>
      abel
  have hconj_E1 : TaylorComplex.conj E1 = E1 := by apply TaylorComplex.ext <;> simp [E1]
  have hconj_fP : TaylorComplex.conj fP = -fM := by apply TaylorComplex.ext <;> simp [fP, fM, E2, E3]
  have hconj_fM : TaylorComplex.conj fM = -fP := by apply TaylorComplex.ext <;> simp [fP, fM, E2, E3]
  -- Translate `hH0, hH1, hEp0, hEm0, hEp1` into `brC` identities:
  have hE1_v0 : brC E1 v₀ = (-(Complex.I / 2)) • v₀ := by
    have h := congrArg (fun z => (-Complex.I) • z) hH0
    rw [had_E1, smul_smul, smul_smul] at h
    have h1 : -Complex.I * Complex.I = 1 := by
      calc -Complex.I * Complex.I = -(Complex.I * Complex.I) := by ring
        _ = 1 := by rw [Complex.I_mul_I]; norm_num
    rw [h1, one_smul] at h
    convert h using 2; push_cast; ring
  have hE1_v1 : brC E1 v₁ = (Complex.I / 2) • v₁ := by
    have h := congrArg (fun z => (-Complex.I) • z) hH1
    rw [had_E1, smul_smul, smul_smul] at h
    have h1 : -Complex.I * Complex.I = 1 := by
      calc -Complex.I * Complex.I = -(Complex.I * Complex.I) := by ring
        _ = 1 := by rw [Complex.I_mul_I]; norm_num
    rw [h1, one_smul] at h
    convert h using 2; push_cast; ring
  have hfP_v0 : brC fP v₀ = 0 := by rwa [← had_fP]
  have hfM_v0 : brC fM v₀ = v₁ := by rwa [← had_fM]
  have hfP_v1 : brC fP v₁ = v₀ := by rwa [← had_fP]
  have hv₁_ne0 : v₁ ≠ 0 := by
    intro h0; rw [h0] at hfP_v1; simp [brC, opBracket] at hfP_v1; exact hv₀_ne0 hfP_v1.symm
  -- Conjugated weight/ladder identities on `conj v₀, conj v₁`:
  have hE1_cv0 : brC E1 (TaylorComplex.conj v₀) = (Complex.I / 2) • TaylorComplex.conj v₀ := by
    have h := congrArg TaylorComplex.conj hE1_v0
    rw [hbrC_conj, hconj_E1, TaylorComplex.conj_smul] at h
    convert h using 2; simp [map_div₀, Complex.conj_I, neg_div, map_ofNat]
  have hE1_cv1 : brC E1 (TaylorComplex.conj v₁) = (-(Complex.I / 2)) • TaylorComplex.conj v₁ := by
    have h := congrArg TaylorComplex.conj hE1_v1
    rw [hbrC_conj, hconj_E1, TaylorComplex.conj_smul] at h
    convert h using 2; simp [map_div₀, Complex.conj_I, neg_div, map_ofNat]
  have hfP_cv0 : brC fP (TaylorComplex.conj v₀) = -TaylorComplex.conj v₁ := by
    have h := congrArg TaylorComplex.conj hfM_v0
    rw [hbrC_conj, hconj_fM] at h
    have hneg : brC (-fP) (TaylorComplex.conj v₀) = -brC fP (TaylorComplex.conj v₀) := by
      simpa only [TaylorComplex.tc_neg_one_smul] using hbrC_smul_l (-1 : ℂ) fP (TaylorComplex.conj v₀)
    rw [hneg] at h
    have h2 := congrArg Neg.neg h
    simpa using h2
  -- Every `brC z w` for `z, w ∈ {v₀, v₁, conj v₀, conj v₁}` decomposes uniquely as `α • E1 + β • fP + γ • fM`!
  have hdecomp_sC : ∀ z : TaylorComplex (Y →L[ℝ] Y),
      z.re ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y)) →
      z.im ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y)) →
      ∃ α β γ : ℂ, z = α • E1 + β • fP + γ • fM := by
    intro z hre him
    have hmem : ∀ w : Y →L[ℝ] Y, w ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y)) →
        ∃ a b c : ℝ, w = a • e₁ + b • e₂ + c • e₃ := by
      intro w hw
      rw [Submodule.mem_span_insert] at hw; simp_rw [Submodule.mem_span_insert, Submodule.mem_span_singleton] at hw
      rcases hw with ⟨a, _, ⟨b, _, ⟨c, rfl⟩, rfl⟩, rfl⟩
      exact ⟨a, b, c, by abel⟩
    obtain ⟨a₁, b₁, c₁, h1⟩ := hmem z.re hre
    obtain ⟨a₂, b₂, c₂, h2⟩ := hmem z.im him
    -- Express `⟨a₁ e₁ + b₁ e₂ + c₁ e₃, a₂ e₁ + b₂ e₂ + c₂ e₃⟩` in `{E1, fP, fM}`:
    -- `E2 = (-i/2)(fP + fM)`, `E3 = (1/2)(fM - fP)`!
    let α : ℂ := ⟨a₁, a₂⟩
    let β : ℂ := ⟨(b₂ - c₁) / 2, (-b₁ - c₂) / 2⟩
    let γ : ℂ := ⟨(b₂ + c₁) / 2, (-b₁ + c₂) / 2⟩
    refine ⟨α, β, γ, ?_⟩
    apply TaylorComplex.ext
    · rw [h1]
      simp only [α, β, γ, E1, E2, E3, fP, fM, TaylorComplex.add_re, TaylorComplex.sub_re,
        TaylorComplex.add_im, TaylorComplex.sub_im,
        TaylorComplex.smul_re, TaylorComplex.smul_im, Complex.I_re, Complex.I_im,
        zero_smul, smul_zero, one_smul, sub_zero, zero_sub, add_zero, zero_add]
      have hb : b₁ = -((-b₁ - c₂) / 2) + -((-b₁ + c₂) / 2) := by ring
      have hc : c₁ = -((b₂ - c₁) / 2) + (b₂ + c₁) / 2 := by ring
      calc a₁ • e₁ + b₁ • e₂ + c₁ • e₃
          = a₁ • e₁ + (-((-b₁ - c₂) / 2) + -((-b₁ + c₂) / 2)) • e₂ +
            (-((b₂ - c₁) / 2) + (b₂ + c₁) / 2) • e₃ := by rw [← hb, ← hc]
        _ = _ := by simp only [add_smul, neg_smul, smul_neg]; abel
    · rw [h2]
      simp only [α, β, γ, E1, E2, E3, fP, fM, TaylorComplex.add_re, TaylorComplex.sub_re,
        TaylorComplex.add_im, TaylorComplex.sub_im,
        TaylorComplex.smul_re, TaylorComplex.smul_im, Complex.I_re, Complex.I_im,
        zero_smul, smul_zero, one_smul, sub_zero, zero_sub, add_zero, zero_add]
      have hb : b₂ = (b₂ - c₁) / 2 + (b₂ + c₁) / 2 := by ring
      have hc : c₂ = -((-b₁ - c₂) / 2) + (-b₁ + c₂) / 2 := by ring
      calc a₂ • e₁ + b₂ • e₂ + c₂ • e₃
          = a₂ • e₁ + ((b₂ - c₁) / 2 + (b₂ + c₁) / 2) • e₂ +
            (-((-b₁ - c₂) / 2) + (-b₁ + c₂) / 2) • e₃ := by rw [← hb, ← hc]
        _ = _ := by simp only [add_smul, neg_smul, smul_neg]; abel
  have hlinind_sC : ∀ α β γ : ℂ, α • E1 + β • fP + γ • fM = 0 → α = 0 ∧ β = 0 ∧ γ = 0 := by
    intro α β γ h0
    have hre0 : α.re • e₁ + (-β.im - γ.im) • e₂ + (-β.re + γ.re) • e₃ = 0 := by
      have h := congrArg TaylorComplex.re h0
      simp only [E1, E2, E3, fP, fM, TaylorComplex.zero_re, TaylorComplex.add_re,
        TaylorComplex.sub_re, TaylorComplex.add_im, TaylorComplex.sub_im,
        TaylorComplex.smul_re, TaylorComplex.smul_im,
        Complex.I_re, Complex.I_im, zero_smul, smul_zero, one_smul, sub_zero, zero_sub, add_zero,
        zero_add] at h
      convert h using 1; simp only [add_smul, sub_smul, neg_smul, smul_neg]; abel
    have him0 : α.im • e₁ + (β.re + γ.re) • e₂ + (-β.im + γ.im) • e₃ = 0 := by
      have h := congrArg TaylorComplex.im h0
      simp only [E1, E2, E3, fP, fM, TaylorComplex.zero_im, TaylorComplex.add_re,
        TaylorComplex.sub_re, TaylorComplex.add_im, TaylorComplex.sub_im,
        TaylorComplex.smul_re, TaylorComplex.smul_im,
        Complex.I_re, Complex.I_im, zero_smul, smul_zero, one_smul, sub_zero, zero_sub, add_zero,
        zero_add] at h
      convert h using 1; simp only [add_smul, neg_smul, smul_neg]; abel
    obtain ⟨h1, h2, h3⟩ := su2_triple_linear_eq_zero he₁0 h12 h23 h31 hre0
    obtain ⟨h4, h5, h6⟩ := su2_triple_linear_eq_zero he₁0 h12 h23 h31 him0
    exact ⟨Complex.ext h1 h4,
      Complex.ext (by simp only [Complex.zero_re]; linarith) (by simp only [Complex.zero_im]; linarith),
      Complex.ext (by simp only [Complex.zero_re]; linarith) (by simp only [Complex.zero_im]; linarith)⟩
  -- Helper: any `w = α E1 + β fP + γ fM` with `brC E1 w = 0` has `β = γ = 0`.
  have hwt0 : ∀ w : TaylorComplex (Y →L[ℝ] Y),
      w.re ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y)) →
      w.im ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y)) →
      brC E1 w = 0 → ∃ α : ℂ, w = α • E1 := by
    intro w hre him h0
    obtain ⟨α, β, γ, rfl⟩ := hdecomp_sC w hre him
    have hbr : brC E1 (α • E1 + β • fP + γ • fM) = (0 : ℂ) • E1 + (β * (-Complex.I)) • fP + (γ * Complex.I) • fM := by
      rw [hbrC_add_r, hbrC_add_r, hbrC_smul_r, hbrC_smul_r, hbrC_smul_r, hbrC_self,
        hbr_E1_fP, hbr_E1_fM, TaylorComplex.tc_smul_zero, ← TaylorComplex.tc_zero_smul E1, smul_smul,
        smul_smul]
    rw [hbr] at h0
    obtain ⟨_, hβ, hγ⟩ := hlinind_sC 0 (β * (-Complex.I)) (γ * Complex.I) h0
    have hβ0 : β = 0 := (mul_eq_zero.mp hβ).resolve_right (neg_ne_zero.mpr Complex.I_ne_zero)
    have hγ0 : γ = 0 := (mul_eq_zero.mp hγ).resolve_right Complex.I_ne_zero
    exact ⟨α, by
      rw [hβ0, hγ0, TaylorComplex.tc_zero_smul, TaylorComplex.tc_zero_smul, TaylorComplex.tc_add_zero,
        TaylorComplex.tc_add_zero]⟩
  -- 1. `[v₀, v₁] = 0`
  have hbr_v0v1_s : (brC v₀ v₁).re ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y)) ∧
      (brC v₀ v₁).im ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y)) :=
    ⟨Submodule.sub_mem _ (hbr_in_s _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))
        (hbr_in_s _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl)))),
     Submodule.add_mem _ (hbr_in_s _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))))
        (hbr_in_s _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))))⟩
  have hE1_v0v1 : brC E1 (brC v₀ v₁) = 0 := by
    rw [hbrC_jac, hE1_v0, hE1_v1, hbrC_smul_l, hbrC_smul_r, ← TaylorComplex.tc_add_smul, neg_add_cancel,
      TaylorComplex.tc_zero_smul]
  obtain ⟨β0, hβ0⟩ := hwt0 (brC v₀ v₁) hbr_v0v1_s.1 hbr_v0v1_s.2 hE1_v0v1
  have hbr_v0v1 : brC v₀ v₁ = 0 := by
    have hfp : brC fP (brC v₀ v₁) = 0 := by
      rw [hbrC_jac, hfP_v0, hfP_v1, hbrC_self, add_zero]
      apply TaylorComplex.ext <;> simp [brC, opBracket]
    rw [hβ0, hbrC_smul_r, hbr_fP_E1, smul_smul] at hfp
    have hlin := hlinind_sC 0 (β0 * Complex.I) 0 (by
      rw [TaylorComplex.tc_zero_smul, TaylorComplex.tc_zero_add, TaylorComplex.tc_zero_smul, TaylorComplex.tc_add_zero]
      exact hfp)
    have hβ0_eq : β0 = 0 := (mul_eq_zero.mp hlin.2.1).resolve_right Complex.I_ne_zero
    rw [hβ0, hβ0_eq, TaylorComplex.tc_zero_smul]
  -- 2. `[v₀, conj v₀] = (i * r) • E1` (`r : ℝ`)
  have hbr_v0cv0_s : (brC v₀ (TaylorComplex.conj v₀)).re ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y)) ∧
      (brC v₀ (TaylorComplex.conj v₀)).im ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y)) := by
    constructor
    · change opBracket v₀.re v₀.re - opBracket v₀.im (-v₀.im) ∈ _
      have : opBracket v₀.re v₀.re - opBracket v₀.im (-v₀.im) = 0 := by simp [opBracket]
      rw [this]; exact Submodule.zero_mem _
    · change opBracket v₀.re (-v₀.im) + opBracket v₀.im v₀.re ∈ _
      have : opBracket v₀.re (-v₀.im) + opBracket v₀.im v₀.re = (-2 : ℝ) • opBracket v₀.re v₀.im := by
        simp only [opBracket, mul_neg, neg_mul, neg_smul, two_smul]; abel
      rw [this]
      exact Submodule.smul_mem _ _ (hbr_in_s _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)))
  have hE1_v0cv0 : brC E1 (brC v₀ (TaylorComplex.conj v₀)) = 0 := by
    rw [hbrC_jac, hE1_v0, hE1_cv0, hbrC_smul_l, hbrC_smul_r, ← TaylorComplex.tc_add_smul, neg_add_cancel,
      TaylorComplex.tc_zero_smul]
  obtain ⟨α0, hα0⟩ := hwt0 (brC v₀ (TaylorComplex.conj v₀)) hbr_v0cv0_s.1 hbr_v0cv0_s.2 hE1_v0cv0
  have hα0_re : α0.re = 0 := by
    have hconj := congrArg TaylorComplex.conj hα0
    rw [hbrC_conj, TaylorComplex.conj_conj, hbrC_anti, hα0, TaylorComplex.conj_smul, hconj_E1] at hconj
    have hsum : (α0 + starRingEnd ℂ α0) • E1 = 0 := by
      rw [TaylorComplex.tc_add_smul, ← hconj, TaylorComplex.tc_add_neg_cancel]
    have hlin := hlinind_sC (α0 + starRingEnd ℂ α0) 0 0 (by
      rw [TaylorComplex.tc_zero_smul, TaylorComplex.tc_add_zero, TaylorComplex.tc_zero_smul, TaylorComplex.tc_add_zero]
      exact hsum)
    have h1 := congrArg Complex.re hlin.1
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h1
    linarith
  let r : ℝ := α0.im
  have hα0_eq : α0 = Complex.I * (r : ℂ) := Complex.ext (by simp [hα0_re]) (by simp [r])
  rw [hα0_eq] at hα0
  -- 3. `[v₀, conj v₁] = r • fP`, hence `[v₁, conj v₀] = r • fM`
  have hbr_v0cv1 : brC v₀ (TaylorComplex.conj v₁) = (r : ℂ) • fP := by
    have hfp := congrArg (brC fP) hα0
    rw [hbrC_jac, hfP_v0, hfP_cv0, hbrC_smul_r, hbr_fP_E1, smul_smul] at hfp
    have h0l : brC 0 (TaylorComplex.conj v₀) = 0 := by apply TaylorComplex.ext <;> simp [brC, opBracket]
    have hneg : brC v₀ (-TaylorComplex.conj v₁) = -brC v₀ (TaylorComplex.conj v₁) := by
      simpa only [TaylorComplex.tc_neg_one_smul] using hbrC_smul_r (-1 : ℂ) v₀ (TaylorComplex.conj v₁)
    rw [h0l, zero_add, hneg] at hfp
    have hcoef : Complex.I * (r : ℂ) * Complex.I = -(r : ℂ) := by
      calc Complex.I * (r : ℂ) * Complex.I = (r : ℂ) * (Complex.I * Complex.I) := by ring
        _ = (r : ℂ) * (-1) := by rw [Complex.I_mul_I]
        _ = -(r : ℂ) := by ring
    rw [hcoef, neg_smul] at hfp
    exact neg_inj.mp hfp
  have hbr_v1cv0 : brC v₁ (TaylorComplex.conj v₀) = (r : ℂ) • fM := by
    have hc1 := congrArg TaylorComplex.conj hbr_v0cv1
    rw [hbrC_conj, TaylorComplex.conj_conj, hbrC_anti, TaylorComplex.conj_smul,
      Complex.conj_ofReal, hconj_fP, TaylorComplex.tc_smul_neg] at hc1
    exact neg_inj.mp hc1
  -- 4. Jacobi on `(v₀, v₁, conj v₀)` gives `0 = (3/2 * r) • v₁`, forcing `r = 0`!
  have hjac := hbrC_jac v₀ v₁ (TaylorComplex.conj v₀)
  -- `brC v₀ (brC v₁ (conj v₀)) = brC (brC v₀ v₁) (conj v₀) + brC v₁ (brC v₀ (conj v₀))`
  -- Wait: rewrite `brC v₀ (brC v₁ (conj v₀)) = -(r • v₁)` and `brC v₁ (brC v₀ (conj v₀)) = (r/2) • v₁`!
  have hlhs : brC v₀ (brC v₁ (TaylorComplex.conj v₀)) = (-(r : ℂ)) • v₁ := by
    rw [hbr_v1cv0, hbrC_smul_r, hbrC_anti, hfM_v0, TaylorComplex.tc_smul_neg, TaylorComplex.tc_neg_smul]
  have hrhs1 : brC (brC v₀ v₁) (TaylorComplex.conj v₀) = 0 := by
    rw [hbr_v0v1]; apply TaylorComplex.ext <;> simp [brC, opBracket]
  have hrhs2 : brC v₁ (brC v₀ (TaylorComplex.conj v₀)) = ((r : ℂ) / 2) • v₁ := by
    rw [hα0, hbrC_smul_r, hbrC_anti, hE1_v1, TaylorComplex.tc_smul_neg, smul_smul,
      ← TaylorComplex.tc_neg_smul]
    congr 1
    calc -(Complex.I * (r : ℂ) * (Complex.I / 2))
        = -((Complex.I * Complex.I) * ((r : ℂ) / 2)) := by ring
      _ = -((-1) * ((r : ℂ) / 2)) := by rw [Complex.I_mul_I]
      _ = (r : ℂ) / 2 := by ring
  rw [hlhs, hrhs1, hrhs2, zero_add] at hjac
  have hr32 : ((3 / 2 : ℂ) * (r : ℂ)) • v₁ = 0 := by
    have h1 : ((r : ℂ) / 2 - (-(r : ℂ))) • v₁ = 0 := by
      rw [TaylorComplex.tc_sub_smul, ← hjac, TaylorComplex.tc_sub_self]
    convert h1 using 2; ring
  have hr0 : r = 0 := by
    have h1 : (3 / 2 : ℂ) * (r : ℂ) = 0 := (smul_eq_zero.mp hr32).resolve_right hv₁_ne0
    have h2 : (r : ℂ) = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
    exact Complex.ofReal_eq_zero.mp h2
  -- Therefore `[v₀, conj v₀] = 0`, which gives `opBracket v₀.re v₀.im = 0`, contradicting Step 2!
  rw [hr0, Complex.ofReal_zero, mul_zero, TaylorComplex.tc_zero_smul] at hα0
  have hcomm_re_im : opBracket v₀.re v₀.im = 0 := by
    have him0 := congrArg TaylorComplex.im hα0
    change opBracket v₀.re (-v₀.im) + opBracket v₀.im v₀.re = 0 at him0
    have heq : opBracket v₀.re (-v₀.im) + opBracket v₀.im v₀.re = (-2 : ℝ) • opBracket v₀.re v₀.im := by
      simp only [opBracket, mul_neg, neg_mul, neg_smul, two_smul]; abel
    rw [heq] at him0
    exact (smul_eq_zero.mp him0).resolve_left (by norm_num)
  -- Check `v₀.re ≠ 0` and `v₀.im` is not a real multiple of `v₀.re` (from `brC E1 v₀ = (-i/2) v₀`!)
  have hv0_re_ne0 : v₀.re ≠ 0 := by
    intro hre0
    have h1 := congrArg TaylorComplex.re hE1_v0
    simp only [brC, E1, hre0, TaylorComplex.smul_re, Complex.neg_re, Complex.neg_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
      zero_div, neg_zero, zero_smul, zero_sub] at h1
    have hl : opBracket e₁ (0 : Y →L[ℝ] Y) - opBracket (0 : Y →L[ℝ] Y) v₀.im = 0 := by
      simp [opBracket]
    rw [hl] at h1
    have him0 : v₀.im = 0 := by
      have h1' : (1 / 2 : ℝ) • v₀.im = 0 := by
        rw [neg_smul, neg_neg] at h1; exact h1.symm
      exact (smul_eq_zero.mp h1').resolve_left (by norm_num)
    exact hv₀_ne0 (TaylorComplex.ext hre0 him0)
  obtain ⟨k, hk⟩ := commuting_skew_collinear hh hskew hc hlow hv₀_mem.1 hv₀_mem.2 hv0_re_ne0 hcomm_re_im
  -- Substitute `v₀.im = k • v₀.re` into `brC E1 v₀ = (-i/2) • v₀`:
  have hre_eq := congrArg TaylorComplex.re hE1_v0
  have him_eq := congrArg TaylorComplex.im hE1_v0
  simp only [brC, E1, TaylorComplex.smul_re, TaylorComplex.smul_im,
    Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.I_re, Complex.I_im, zero_div, neg_zero, zero_smul, zero_sub,
    add_zero] at hre_eq him_eq
  have h1 : opBracket e₁ v₀.re = (1 / 2 : ℝ) • v₀.im := by
    have : opBracket (0 : Y →L[ℝ] Y) v₀.im = 0 := by simp [opBracket]
    simpa [this] using hre_eq
  have h2 : opBracket e₁ v₀.im = (-(1 / 2 : ℝ)) • v₀.re := by
    have : opBracket (0 : Y →L[ℝ] Y) v₀.re = 0 := by simp [opBracket]
    simpa [this, neg_smul] using him_eq
  rw [hk] at h1 h2
  have h3 : opBracket e₁ (k • v₀.re) = k • opBracket e₁ v₀.re := by
    simp [opBracket, smul_sub]
  rw [h3, h1, smul_smul, smul_smul] at h2
  have hcontra : (k * (1 / 2) * k + 1 / 2) • v₀.re = 0 := by
    rw [add_smul, h2, neg_smul, neg_add_cancel]
  have hpos : k * (1 / 2) * k + 1 / 2 ≠ 0 := by
    have hk2 : 0 < k * (1 / 2) * k + 1 / 2 := by
      have h := mul_self_nonneg k
      have he : k * (1 / 2) * k = k * k / 2 := by ring
      rw [he]; linarith
    exact hk2.ne'
  exact hv0_re_ne0 ((smul_eq_zero.mp hcontra).resolve_left hpos)

set_option maxHeartbeats 400000 in
/-- Pure-algebra contradiction for any half-integer spin `j = n + 1/2` with `n ≥ 1` (`j ≥ 3/2`):
the five vectors `v₀, v₁, conj v₁, conj v₀, v_{2n+1}` are `ℂ`-linearly independent (4 distinct
`H`-weights, with `conj v₀` and `v_{2n+1}` linearly independent in weight `-j` by the
`(-1)^(2n+1) = -1` conjugation sign), forcing `finrank ℝ W ≥ 5 > 3 = finrank ℝ s`, whence
rank-nullity on `ad(v₀.re)|_W : W → s` contradicts Step 2 (`commuting_skew_collinear`). -/
theorem contradiction_of_spin_ge_three_halves
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {h : Set (Y →L[ℝ] Y)} (hh : IsNormClosedLieSubalgebra h)
    (hskew : ∀ S ∈ h, IsExpSkewHermitian S) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ S ∈ h, ∀ y : Y, c * ‖S‖ * ‖y‖ ≤ ‖S y‖)
    {e₁ e₂ e₃ : Y →L[ℝ] Y} (he₁h : e₁ ∈ h) (he₂h : e₂ ∈ h) (he₃h : e₃ ∈ h) (he₁0 : e₁ ≠ 0)
    (h12 : opBracket e₁ e₂ = e₃) (h23 : opBracket e₂ e₃ = e₁) (h31 : opBracket e₃ e₁ = e₂)
    {n : ℕ} (hn : 1 ≤ n)
    (v : ℕ → TaylorComplex (Y →L[ℝ] Y))
    (hv_mem : ∀ k, (v k).re ∈ h ∧ (v k).im ∈ h)
    (hv_ne0 : ∀ k ≤ 2 * n + 1, v k ≠ 0)
    (hH : ∀ k, Complex.I • TaylorComplex.complexifyCLM (adFullCLM e₁) (v k) =
        (((n : ℝ) + 1 / 2 - (k : ℝ)) : ℂ) • v k)
    (hEm : ∀ k, (Complex.I • TaylorComplex.complexifyCLM (adFullCLM e₂) +
        TaylorComplex.complexifyCLM (adFullCLM e₃)) (v k) = v (k + 1))
    (hEp : ∀ k, (Complex.I • TaylorComplex.complexifyCLM (adFullCLM e₂) -
        TaylorComplex.complexifyCLM (adFullCLM e₃)) (v (k + 1)) =
        ((((k + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) - (k : ℝ))) : ℂ) • v k)
    (hbr_in_s : ∀ a b : Y →L[ℝ] Y,
      (a = (v 0).re ∨ a = (v 0).im ∨ a = (v 1).re ∨ a = (v 1).im ∨
        a = (v (2 * n + 1)).re ∨ a = (v (2 * n + 1)).im) →
      (b = (v 0).re ∨ b = (v 0).im ∨ b = (v 1).re ∨ b = (v 1).im ∨
        b = (v (2 * n + 1)).re ∨ b = (v (2 * n + 1)).im) →
      opBracket a b ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y))) :
    False := by
  have _ := And.intro he₁h (And.intro he₂h (And.intro he₃h (And.intro he₁0 (And.intro h12 (And.intro h23 h31)))))
  let H_op : TaylorComplex (Y →L[ℝ] Y) →L[ℂ] TaylorComplex (Y →L[ℝ] Y) :=
    Complex.I • TaylorComplex.complexifyCLM (adFullCLM e₁)
  let Ep : TaylorComplex (Y →L[ℝ] Y) →L[ℂ] TaylorComplex (Y →L[ℝ] Y) :=
    Complex.I • TaylorComplex.complexifyCLM (adFullCLM e₂) - TaylorComplex.complexifyCLM (adFullCLM e₃)
  let Em : TaylorComplex (Y →L[ℝ] Y) →L[ℂ] TaylorComplex (Y →L[ℝ] Y) :=
    Complex.I • TaylorComplex.complexifyCLM (adFullCLM e₂) + TaylorComplex.complexifyCLM (adFullCLM e₃)
  have hH_conj : ∀ z, H_op (TaylorComplex.conj z) = -TaylorComplex.conj (H_op z) := fun z => by
    simp only [H_op, smul_apply, TaylorComplex.complexifyCLM_conj, TaylorComplex.conj_smul,
      Complex.conj_I, neg_neg, TaylorComplex.tc_neg_smul]
  have hEp_conj : ∀ z, Ep (TaylorComplex.conj z) = -TaylorComplex.conj (Em z) := fun z => by
    simp only [Ep, Em, sub_apply, add_apply, smul_apply, TaylorComplex.complexifyCLM_conj,
      TaylorComplex.conj_add, TaylorComplex.conj_smul, Complex.conj_I,
      TaylorComplex.tc_neg_smul]
    abel
  have hEp_pow_conj : ∀ m z, (Ep ^ m) (TaylorComplex.conj z) =
      ((-1 : ℂ) ^ m) • TaylorComplex.conj ((Em ^ m) z) := fun m z => by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ' Ep m, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          pow_succ' Em m, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ih, map_smul, hEp_conj, TaylorComplex.tc_smul_neg, ← TaylorComplex.tc_neg_smul,
          pow_succ' (-1 : ℂ) m, neg_one_mul]
  have hEm_pow : ∀ m, (Em ^ m) (v 0) = v m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, hEm m]
  -- Compute `Ep ^ (2n + 1) (v (2n + 1)) = C_n • v 0` with `C_n > 0`!
  have hEp_pow_v : ∀ m ≤ 2 * n + 1, ∃ C : ℝ, 0 < C ∧
      (Ep ^ m) (v (2 * n + 1)) = (C : ℂ) • v (2 * n + 1 - m) := by
    intro m hm
    induction m with
    | zero => exact ⟨1, zero_lt_one, by simp⟩
    | succ m ih =>
        obtain ⟨C, hCpos, hCeq⟩ := ih (Nat.le_of_succ_le hm)
        have hstep_idx : 2 * n + 1 - m = (2 * n + 1 - (m + 1)) + 1 := by omega
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hCeq, map_smul, hstep_idx, hEp, smul_smul]
        generalize hk : 2 * n + 1 - (m + 1) = k
        have hk_lt : k < 2 * n + 1 := by omega
        have hfac_pos : 0 < ((k + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) - (k : ℝ)) := by
          have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have h2 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) - (k : ℝ) := by
            have : (k : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast hk_lt
            linarith
          exact mul_pos h1 h2
        refine ⟨C * (((k + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) - (k : ℝ))),
          mul_pos hCpos hfac_pos, ?_⟩
        congr 1; push_cast; ring
  obtain ⟨Cn, hCn_pos, hCn_eq⟩ := hEp_pow_v (2 * n + 1) le_rfl
  rw [Nat.sub_self] at hCn_eq
  -- Show `conj (v 0)` and `v (2n + 1)` are `ℂ`-linearly independent!
  have hpair_indep : ∀ α β : ℂ, α • TaylorComplex.conj (v 0) + β • v (2 * n + 1) = 0 →
      α = 0 ∧ β = 0 := by
    intro α β hsum
    by_cases hβ : β = 0
    · subst hβ; rw [TaylorComplex.tc_zero_smul, TaylorComplex.tc_add_zero] at hsum
      have hcv0 : TaylorComplex.conj (v 0) ≠ 0 := fun h0 =>
        hv_ne0 0 (Nat.zero_le _) (by have h2 := congrArg TaylorComplex.conj h0; rwa [TaylorComplex.conj_conj, TaylorComplex.tc_conj_zero] at h2)
      exact ⟨(smul_eq_zero.mp hsum).resolve_right hcv0, rfl⟩
    · exfalso
      -- `v (2n + 1) = (-α / β) • conj (v 0)` -> apply `Ep ^ (2n + 1)` -> `(Cn + |α/β|^2) • v 0 = 0`, impossible!
      let γ : ℂ := -α / β
      have hrel : v (2 * n + 1) = γ • TaylorComplex.conj (v 0) := by
        have h1 : β • v (2 * n + 1) = (-α) • TaylorComplex.conj (v 0) := by
          rw [TaylorComplex.tc_neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
        have h2 := congrArg (fun z => β⁻¹ • z) h1
        rw [smul_smul, smul_smul, inv_mul_cancel₀ hβ, one_smul] at h2
        exact h2.trans (congrArg (fun c : ℂ => c • TaylorComplex.conj (v 0))
          (show β⁻¹ * -α = γ by show β⁻¹ * -α = -α / β; ring))
      have happ := congrArg (Ep ^ (2 * n + 1)) hrel
      rw [hCn_eq, map_smul, hEp_pow_conj, hEm_pow] at happ
      have hodd : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hodd, smul_smul, mul_neg_one, neg_smul] at happ
      -- Now `(Cn : ℂ) • v 0 = -(γ • conj (v (2n+1)))`; substitute `conj (v (2n+1)) = (star γ) • v 0`!
      have hconj_rel : TaylorComplex.conj (v (2 * n + 1)) = starRingEnd ℂ γ • v 0 := by
        have := congrArg TaylorComplex.conj hrel
        simpa [TaylorComplex.conj_smul] using this
      rw [hconj_rel, smul_smul, ← neg_smul] at happ
      have hzero : ((Cn : ℂ) + γ * starRingEnd ℂ γ) • v 0 = 0 := by
        rw [TaylorComplex.tc_add_smul, happ, ← TaylorComplex.tc_add_smul, neg_add_cancel,
          TaylorComplex.tc_zero_smul]
      have hcoef0 : (Cn : ℂ) + γ * starRingEnd ℂ γ = 0 :=
        (smul_eq_zero.mp hzero).resolve_right (hv_ne0 0 (Nat.zero_le _))
      have hre0 := congrArg Complex.re hcoef0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, mul_neg, sub_neg_eq_add, Complex.zero_re] at hre0
      nlinarith
  -- Show the 5 vectors `v 0, v 1, conj (v 1), conj (v 0), v (2n + 1)` are `ℂ`-linearly independent!
  let u5 : Fin 5 → TaylorComplex (Y →L[ℝ] Y) :=
    ![v 0, v 1, TaylorComplex.conj (v 1), TaylorComplex.conj (v 0), v (2 * n + 1)]
  have hu5_indep : LinearIndependent ℂ u5 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- Expand `∑ i : Fin 5, g i • u5 i = 0` into the 4 distinct `H_op`-eigenspaces:
    -- `w₀ := j`, `w₁ := j - 1`, `w₂ := -(j - 1)`, `w₃ := -j`!
    let j : ℝ := (n : ℝ) + 1 / 2
    have hj_gt : (1 : ℝ) < j := by
      show (1 : ℝ) < (n : ℝ) + 1 / 2
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    let lam0 : ℂ := (j : ℂ)
    let lam1 : ℂ := ((j - 1 : ℝ) : ℂ)
    let lam2 : ℂ := ((-(j - 1) : ℝ) : ℂ)
    let lam3 : ℂ := ((-j : ℝ) : ℂ)
    have hH_u0 : H_op (u5 0) = lam0 • u5 0 := by simpa [u5, H_op, lam0, j] using hH 0
    have hH_u1 : H_op (u5 1) = lam1 • u5 1 := by simpa [u5, H_op, lam1, j] using hH 1
    have hH_u2 : H_op (u5 2) = lam2 • u5 2 := by
      change H_op (TaylorComplex.conj (v 1)) = lam2 • TaylorComplex.conj (v 1)
      rw [hH_conj]
      have h1 : H_op (v 1) = lam1 • v 1 := by simpa [H_op, lam1, j] using hH 1
      rw [h1, TaylorComplex.conj_smul, ← TaylorComplex.tc_neg_smul]
      congr 1; simp [lam1, lam2]
    have hH_u3 : H_op (u5 3) = lam3 • u5 3 := by
      change H_op (TaylorComplex.conj (v 0)) = lam3 • TaylorComplex.conj (v 0)
      rw [hH_conj]
      have h0 : H_op (v 0) = lam0 • v 0 := by simpa [H_op, lam0, j] using hH 0
      rw [h0, TaylorComplex.conj_smul, ← TaylorComplex.tc_neg_smul]
      congr 1; simp [lam0, lam3]
    have hH_u4 : H_op (u5 4) = lam3 • u5 4 := by
      have h := hH (2 * n + 1)
      change H_op (v (2 * n + 1)) = _ at h
      change H_op (v (2 * n + 1)) = lam3 • v (2 * n + 1)
      rw [h]; congr 1
      simp only [lam3, j]; push_cast; ring
    -- Apply `(H_op - lam1) (H_op - lam2) (H_op - lam3)` to isolate `g 0 • u5 0`!
    let a0 : TaylorComplex (Y →L[ℝ] Y) := g 0 • u5 0
    let a1 : TaylorComplex (Y →L[ℝ] Y) := g 1 • u5 1
    let a2 : TaylorComplex (Y →L[ℝ] Y) := g 2 • u5 2
    let a3 : TaylorComplex (Y →L[ℝ] Y) := g 3 • u5 3 + g 4 • u5 4
    have hsum4 : a0 + a1 + a2 + a3 = 0 := by
      simpa [Fin.sum_univ_five, a0, a1, a2, a3, add_assoc] using hg
    have hsc : ∀ (c lam : ℂ) (x : TaylorComplex (Y →L[ℝ] Y)), H_op x = lam • x →
        H_op (c • x) = lam • (c • x) := fun c lam x hx => by
      rw [map_smul, hx, smul_smul, smul_smul, mul_comm c lam]
    have hHa0 : H_op a0 = lam0 • a0 := by
      show H_op (g 0 • u5 0) = lam0 • (g 0 • u5 0); exact hsc _ _ _ hH_u0
    have hHa1 : H_op a1 = lam1 • a1 := by
      show H_op (g 1 • u5 1) = lam1 • (g 1 • u5 1); exact hsc _ _ _ hH_u1
    have hHa2 : H_op a2 = lam2 • a2 := by
      show H_op (g 2 • u5 2) = lam2 • (g 2 • u5 2); exact hsc _ _ _ hH_u2
    have hHa3 : H_op a3 = lam3 • a3 := by
      show H_op (g 3 • u5 3 + g 4 • u5 4) = lam3 • (g 3 • u5 3 + g 4 • u5 4)
      rw [map_add, hsc _ _ _ hH_u3, hsc _ _ _ hH_u4, TaylorComplex.tc_smul_add]
    -- General 4-eigenspace killer: `(H_op - μ • 1) x = (lam - μ) • x`!
    have hshift : ∀ (μ lam' : ℂ) (x : TaylorComplex (Y →L[ℝ] Y)),
        H_op x = lam' • x → (H_op - μ • 1) x = (lam' - μ) • x := fun μ lam' x hx => by
      simp [sub_apply, smul_apply, hx, TaylorComplex.tc_sub_smul]
    have hne01 : lam0 - lam1 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [lam0, lam1] at this
    have hne02 : lam0 - lam2 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [lam0, lam2] at this; linarith
    have hne03 : lam0 - lam3 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [lam0, lam3] at this; linarith
    have hne12 : lam1 - lam2 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [lam1, lam2] at this; linarith
    have hne13 : lam1 - lam3 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [lam1, lam3] at this; linarith
    have hne23 : lam2 - lam3 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp [lam2, lam3] at this
    have hne10 : lam1 - lam0 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hne01))
    have hne20 : lam2 - lam0 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hne02))
    have hne21 : lam2 - lam1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hne12))
    have ha0_zero : a0 = 0 := by
      have h1 := congrArg (fun z => (H_op - lam1 • 1) ((H_op - lam2 • 1) ((H_op - lam3 • 1) z))) hsum4
      simp only [map_add, map_zero, hshift _ _ _ hHa0, hshift _ _ _ hHa1,
        hshift _ _ _ hHa2, hshift _ _ _ hHa3, sub_self, add_zero, map_smul,
        smul_smul, TaylorComplex.tc_zero_smul, TaylorComplex.tc_smul_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero hne03 hne02) hne01)
    have ha1_zero : a1 = 0 := by
      have h1 := congrArg (fun z => (H_op - lam0 • 1) ((H_op - lam2 • 1) ((H_op - lam3 • 1) z))) hsum4
      simp only [map_add, map_zero, hshift _ _ _ hHa0, hshift _ _ _ hHa1,
        hshift _ _ _ hHa2, hshift _ _ _ hHa3, sub_self, zero_add, add_zero, map_smul,
        smul_smul, TaylorComplex.tc_zero_smul, TaylorComplex.tc_smul_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero hne13 hne12) hne10)
    have ha2_zero : a2 = 0 := by
      have h1 := congrArg (fun z => (H_op - lam0 • 1) ((H_op - lam1 • 1) ((H_op - lam3 • 1) z))) hsum4
      simp only [map_add, map_zero, hshift _ _ _ hHa0, hshift _ _ _ hHa1,
        hshift _ _ _ hHa2, hshift _ _ _ hHa3, sub_self, zero_add, add_zero, map_smul,
        smul_smul, TaylorComplex.tc_zero_smul, TaylorComplex.tc_smul_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero hne23 hne21) hne20)
    have ha3_zero : a3 = 0 := by
      rw [ha0_zero, ha1_zero, ha2_zero, zero_add, zero_add, zero_add] at hsum4; exact hsum4
    have hg0 : g 0 = 0 := (smul_eq_zero.mp ha0_zero).resolve_right (hv_ne0 0 (Nat.zero_le _))
    have hg1 : g 1 = 0 := (smul_eq_zero.mp ha1_zero).resolve_right (hv_ne0 1 (by omega))
    have hg2 : g 2 = 0 := by
      have hcv1 : TaylorComplex.conj (v 1) ≠ 0 := fun h0 =>
        hv_ne0 1 (by omega) (by have h2 := congrArg TaylorComplex.conj h0; rwa [TaylorComplex.conj_conj, TaylorComplex.tc_conj_zero] at h2)
      exact (smul_eq_zero.mp ha2_zero).resolve_right hcv1
    obtain ⟨hg3, hg4⟩ := hpair_indep (g 3) (g 4) ha3_zero
    intro i; fin_cases i <;> assumption
  -- Real span `W := span_ℝ {v 0.re, v 0.im, v 1.re, v 1.im, v (2n+1).re, v (2n+1).im}` has `finrank ℝ W ≥ 5`!
  let gens : Set (Y →L[ℝ] Y) :=
    {(v 0).re, (v 0).im, (v 1).re, (v 1).im, (v (2 * n + 1)).re, (v (2 * n + 1)).im}
  let W : Submodule ℝ (Y →L[ℝ] Y) := Submodule.span ℝ gens
  have hW_fin : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (by simp [gens])
  have hW_sub_h : ∀ w ∈ W, w ∈ h := by
    intro w hw
    have hle : W ≤ bbdLieSubmodule hh := Submodule.span_le.mpr (by
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact (hv_mem 0).1
      · exact (hv_mem 0).2
      · exact (hv_mem 1).1
      · exact (hv_mem 1).2
      · exact (hv_mem (2 * n + 1)).1
      · exact (hv_mem (2 * n + 1)).2)
    exact hle hw
  -- `finrank ℝ W ≥ 5` because `u5 : Fin 5 → TaylorComplex W` is `ℂ`-linearly independent,
  -- hence `5 ≤ finrank ℂ (TaylorComplex W) = finrank ℝ W`!
  have hW_dim : 5 ≤ Module.finrank ℝ W := by
    -- Build `u5W : Fin 5 → TaylorComplex W` and show `finrank ℂ (TaylorComplex W) ≤ finrank ℝ W`!
    have hmem_W : ∀ i : Fin 5, (u5 i).re ∈ W ∧ (u5 i).im ∈ W := by
      intro i
      fin_cases i
      · exact ⟨Submodule.subset_span (by simp [gens, u5]), Submodule.subset_span (by simp [gens, u5])⟩
      · exact ⟨Submodule.subset_span (by simp [gens, u5]), Submodule.subset_span (by simp [gens, u5])⟩
      · exact ⟨Submodule.subset_span (by simp [gens, u5]),
          Submodule.neg_mem W (Submodule.subset_span (by simp [gens]))⟩
      · exact ⟨Submodule.subset_span (by simp [gens, u5]),
          Submodule.neg_mem W (Submodule.subset_span (by simp [gens]))⟩
      · exact ⟨Submodule.subset_span (by simp [gens, u5]), Submodule.subset_span (by simp [gens, u5])⟩
    let u5W : Fin 5 → TaylorComplex W := fun i => ⟨⟨(u5 i).re, (hmem_W i).1⟩, ⟨(u5 i).im, (hmem_W i).2⟩⟩
    have hu5W_indep : LinearIndependent ℂ u5W := by
      let ι : TaylorComplex W →ₗ[ℂ] TaylorComplex (Y →L[ℝ] Y) :=
        { toFun := fun z => ⟨z.re.1, z.im.1⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      apply LinearIndependent.of_comp ι
      exact hu5_indep
    -- Every `ℝ`-basis of `W` of size `d` is a `ℂ`-spanning set of `TaylorComplex W` of size `d`!
    let b := Module.finBasis ℝ W
    have hspanC : ⊤ ≤ Submodule.span ℂ (Set.range fun j : Fin (Module.finrank ℝ W) =>
        (⟨b j, 0⟩ : TaylorComplex W)) := by
      intro z _
      have hre : z.re = ∑ j, b.repr z.re j • b j := (b.sum_repr z.re).symm
      have him : z.im = ∑ j, b.repr z.im j • b j := (b.sum_repr z.im).symm
      have hz : z = ∑ j : Fin (Module.finrank ℝ W),
          (⟨b.repr z.re j, b.repr z.im j⟩ : ℂ) • (⟨b j, 0⟩ : TaylorComplex W) := by
        apply TaylorComplex.ext
        · have : (∑ j, (⟨b.repr z.re j, b.repr z.im j⟩ : ℂ) • (⟨b j, 0⟩ : TaylorComplex W)).re =
              ∑ j, b.repr z.re j • b j := by
            induction (Finset.univ : Finset (Fin (Module.finrank ℝ W)))
                using Finset.induction with
            | empty => simp
            | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
          exact hre.trans this.symm
        · have : (∑ j, (⟨b.repr z.re j, b.repr z.im j⟩ : ℂ) • (⟨b j, 0⟩ : TaylorComplex W)).im =
              ∑ j, b.repr z.im j • b j := by
            induction (Finset.univ : Finset (Fin (Module.finrank ℝ W)))
                using Finset.induction with
            | empty => simp
            | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
          exact him.trans this.symm
      rw [hz]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hfinC : Module.Finite ℂ (TaylorComplex W) :=
      Module.Finite.of_fg_top
        (Submodule.fg_def.mpr ⟨_, Set.finite_range _, eq_top_iff.mpr hspanC⟩)
    have hle1 : 5 ≤ Module.finrank ℂ (TaylorComplex W) := by
      simpa using hu5W_indep.fintype_card_le_finrank
    have hle2 : Module.finrank ℂ (TaylorComplex W) ≤ Module.finrank ℝ W := by
      have h1 : Module.finrank ℂ (Submodule.span ℂ (Set.range fun j : Fin (Module.finrank ℝ W) =>
          (⟨b j, 0⟩ : TaylorComplex W))) ≤ Module.finrank ℝ W := by
        have h := finrank_range_le_card (R := ℂ) (fun j : Fin (Module.finrank ℝ W) =>
          (⟨b j, 0⟩ : TaylorComplex W))
        rw [Fintype.card_fin] at h
        exact h
      rw [eq_top_iff.mpr hspanC, finrank_top] at h1
      exact h1
    exact hle1.trans hle2
  -- Show `(v 0).re ≠ 0` (from `H (v 0) = j • v 0` with `j > 0`)!
  have hv0_re_ne0 : (v 0).re ≠ 0 := by
    intro h0
    have hH0 := hH 0
    have hre := congrArg TaylorComplex.re hH0
    simp only [TaylorComplex.smul_re, TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im,
      Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_sub,
      h0, smul_zero] at hre
    have him := congrArg TaylorComplex.im hH0
    simp only [TaylorComplex.smul_im, TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im,
      Complex.I_re, Complex.I_im, zero_smul, add_zero,
      h0, map_zero, zero_add, smul_zero] at him
    have him0 : (v 0).im = 0 := by
      rcases smul_eq_zero.mp him.symm with hc0 | hc0
      · exfalso
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        norm_num at hc0; linarith
      · exact hc0
    exact hv_ne0 0 (Nat.zero_le _) (TaylorComplex.ext h0 him0)
  -- Linear map `ad((v 0).re)|_W : W → s` has `finrank ker ≥ 5 - 3 = 2`, contradicting Step 2!
  let s : Submodule ℝ (Y →L[ℝ] Y) := Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y))
  have hs_fin : Module.Finite ℝ s := Module.Finite.span_of_finite ℝ (by simp)
  have hs_dim : Module.finrank ℝ s ≤ 3 := by
    classical
    have h1 := finrank_span_finset_le_card (R := ℝ) ({e₁, e₂, e₃} : Finset (Y →L[ℝ] Y))
    simp only [Finset.coe_insert, Finset.coe_singleton] at h1
    exact h1.trans Finset.card_le_three
  have hbrW_s : ∀ w : W, opBracket (v 0).re w.1 ∈ s := by
    intro ⟨w, hw⟩
    refine Submodule.span_induction (p := fun x _ => opBracket (v 0).re x ∈ s) ?_ ?_ ?_ ?_ hw
    · rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hbr_in_s _ _ (Or.inl rfl) (Or.inl rfl)
      · exact hbr_in_s _ _ (Or.inl rfl) (Or.inr (Or.inl rfl))
      · exact hbr_in_s _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))
      · exact hbr_in_s _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact hbr_in_s _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact hbr_in_s _ _ (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · simp [opBracket]
    · intro x y _ _ hx hy
      have : opBracket (v 0).re (x + y) = opBracket (v 0).re x + opBracket (v 0).re y := by
        simp [opBracket, mul_add, add_mul]; abel
      rw [this]; exact Submodule.add_mem s hx hy
    · intro r x _ hx
      have : opBracket (v 0).re (r • x) = r • opBracket (v 0).re x := by
        simp [opBracket, smul_sub]
      rw [this]; exact Submodule.smul_mem s r hx
  let φ : W →ₗ[ℝ] s :=
    { toFun := fun w => ⟨opBracket (v 0).re w.1, hbrW_s w⟩
      map_add' := fun w₁ w₂ => Subtype.ext (by simp [opBracket, mul_add, add_mul]; abel)
      map_smul' := fun r w => Subtype.ext (by simp [opBracket, smul_sub]) }
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrange_le : Module.finrank ℝ (LinearMap.range φ) ≤ 3 :=
    (Submodule.finrank_le (LinearMap.range φ)).trans hs_dim
  have hker_ge : 2 ≤ Module.finrank ℝ (LinearMap.ker φ) := by omega
  -- Yet by Step 2 (`commuting_skew_collinear`), `LinearMap.ker φ ≤ span ℝ {⟨(v 0).re, _⟩}` has `finrank ≤ 1`!
  have hv0_W : (v 0).re ∈ W := Submodule.subset_span (by simp [gens])
  have hker_le1 : Module.finrank ℝ (LinearMap.ker φ) ≤ 1 := by
    have hsub : LinearMap.ker φ ≤ Submodule.span ℝ ({⟨(v 0).re, hv0_W⟩} : Set W) := by
      intro w hw
      have hcomm : opBracket (v 0).re w.1 = 0 := congrArg Subtype.val hw
      obtain ⟨r, hr⟩ := commuting_skew_collinear hh hskew hc hlow (hv_mem 0).1 (hW_sub_h w.1 w.2)
        hv0_re_ne0 hcomm
      rw [Submodule.mem_span_singleton]
      exact ⟨r, Subtype.ext hr.symm⟩
    exact (Submodule.finrank_mono hsub).trans
      ((finrank_span_le_card _).trans (by simp))
  omega

omit [CompleteSpace X] in
/-- Helper: every bounded sequence in a finite-dimensional real submodule `s ⊆ X →L[ℝ] X`
converges along an ultrafilter `𝒰` to an element of `s`, so its `ultraCLM` equals `diag s₀`. -/
theorem ultraCLM_eq_diag_of_finite_dim
    {s : Submodule ℝ (X →L[ℝ] X)} [Module.Finite ℝ s]
    (𝒰 : Ultrafilter ℕ) (seq : ℕ → X →L[ℝ] X)
    (hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖seq n‖ ≤ C)
    (hmem : ∀ n, seq n ∈ s) :
    ∃ B : X →L[ℝ] X, B ∈ s ∧
      BanachUltrapower.ultraCLM (𝒰 := 𝒰) seq hbdd =
        BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => B) ⟨‖B‖, norm_nonneg B, fun _ => le_rfl⟩ := by
  obtain ⟨C, hC, hsb⟩ := hbdd
  have hcomp : IsCompact (Metric.closedBall (0 : s) C) := isCompact_closedBall (0 : s) C
  let sseq : ℕ → s := fun n => ⟨seq n, hmem n⟩
  have hle : (𝒰.map sseq : Filter s) ≤ 𝓟 (Metric.closedBall (0 : s) C) := by
    rw [Filter.le_principal_iff]
    exact Filter.eventually_map.mpr (Eventually.of_forall fun n => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hsb n)
  obtain ⟨B, _, hB_tend⟩ := hcomp.ultrafilter_le_nhds (𝒰.map sseq) hle
  have hT : Tendsto sseq (𝒰 : Filter ℕ) (nhds B) := hB_tend
  have hnorm_tend : Tendsto (fun n => ‖seq n - B.1‖) (𝒰 : Filter ℕ) (nhds 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hT
    exact h1
  refine ⟨B.1, B.2, ?_⟩
  rw [← sub_eq_zero, ← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add, ← BanachUltrapower.ultraCLM_sub]
  exact BanachUltrapower.norm_ultraCLM_le_of_eventually _ _ hε.le
    ((hnorm_tend.eventually (Iio_mem_nhds hε)).mono fun _ h => h.le)

/-- A class with norm `< r` in a quotient by a submodule has a representative
of norm `< r`. -/
private theorem quot_exists_norm_lt {R E : Type*} [Ring R] [SeminormedAddCommGroup E]
    [Module R E] {S : Submodule R E} (x : E ⧸ S) {r : ℝ} (h : ‖x‖ < r) :
    ∃ m : E, Submodule.Quotient.mk m = x ∧ ‖m‖ < r := by
  obtain ⟨m, hm, hlt⟩ := Submodule.Quotient.norm_mk_lt x (sub_pos.mpr h)
  exact ⟨m, hm, by linarith⟩

/-- An operator preserving `S` kills `S` after the quotient map. -/
private theorem quot_liftQ_ker {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (T : E →L[ℝ] E) (hT : ∀ w ∈ S, T w ∈ S) :
    S ≤ LinearMap.ker (S.mkQ.comp T.toLinearMap) := fun w hw => by
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact hT w hw

/-- The operator induced on `E ⧸ S` keeps the bound `‖T w‖ ≤ C * ‖w‖`. -/
private theorem quot_liftQ_bound {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (T : E →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (hTC : ∀ w, ‖T w‖ ≤ C * ‖w‖) (hker : S ≤ LinearMap.ker (S.mkQ.comp T.toLinearMap))
    (q : E ⧸ S) : ‖S.liftQ (S.mkQ.comp T.toLinearMap) hker q‖ ≤ C * ‖q‖ := by
  refine _root_.le_of_forall_pos_le_add fun ε hε => ?_
  have hC1 : 0 < C + 1 := by linarith
  have hpos : 0 < ε / (C + 1) := div_pos hε hC1
  obtain ⟨w, rfl, hw_lt⟩ := quot_exists_norm_lt q (lt_add_of_pos_right ‖q‖ hpos)
  have h1 : ‖(Submodule.Quotient.mk (T w) : E ⧸ S)‖ ≤ ‖T w‖ :=
    Submodule.Quotient.norm_mk_le (S := S) (T w)
  have h2 : ‖T w‖ ≤ C * ‖w‖ := hTC w
  have h3 : C * (ε / (C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hC1]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left hw_lt.le hC
  rw [mul_add] at h4
  change ‖(Submodule.Quotient.mk (T w) : E ⧸ S)‖ ≤ C * ‖(Submodule.Quotient.mk w : E ⧸ S)‖ + ε
  linarith

set_option maxHeartbeats 2000000 in
/-- Step 4a (highest-weight extraction on any closed `ad(s)`-invariant submodule `M ⊆ bbdLieSubmodule hh`
strictly containing `s`): proves the supremal `H`-eigenvalue `j` on `Q = M / s` satisfies
`2 * j = 2 * n + 1` (odd integer — all integer spins killed by `mem_su2_span_of_bracket_e1_mem`!),
and lifts an exact `sl_2` ladder mod `s₂` into `h₂ := ultraLieClosure h 𝒲`. Moreover, if
`exp((2π) • ad e₁)` fixes every element of `M`, then `j` would be an integer — contradiction! -/
theorem highest_weight_on_invariant_submodule
    (hSinclair : SinclairSpectralRadius.{u})
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {h : Set (Y →L[ℝ] Y)} (hh : IsNormClosedLieSubalgebra h)
    (hskew : ∀ S ∈ h, IsExpSkewHermitian S) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ S ∈ h, ∀ y : Y, c * ‖S‖ * ‖y‖ ≤ ‖S y‖)
    {e₁ e₂ e₃ : Y →L[ℝ] Y} (he₁h : e₁ ∈ h) (he₂h : e₂ ∈ h) (he₃h : e₃ ∈ h) (he₁0 : e₁ ≠ 0)
    (h12 : opBracket e₁ e₂ = e₃) (h23 : opBracket e₂ e₃ = e₁) (h31 : opBracket e₃ e₁ = e₂)
    (M : Submodule ℝ (Y →L[ℝ] Y)) (hM_closed : IsClosed (M : Set (Y →L[ℝ] Y)))
    (hM_le : M ≤ bbdLieSubmodule hh)
    (hM_su2 : e₁ ∈ M ∧ e₂ ∈ M ∧ e₃ ∈ M)
    (hM_inv : ∀ w ∈ M, opBracket e₁ w ∈ M ∧ opBracket e₂ w ∈ M ∧ opBracket e₃ w ∈ M)
    (hM_strict : ∃ w ∈ M, w ∉ Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y))) :
    let 𝒲 := Filter.hyperfilter ℕ
    let h₂ := ultraLieClosure h 𝒲
    let eHat₁ := BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun _ => e₁) ⟨‖e₁‖, norm_nonneg e₁, fun _ => le_rfl⟩
    let eHat₂ := BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun _ => e₂) ⟨‖e₂‖, norm_nonneg e₂, fun _ => le_rfl⟩
    let eHat₃ := BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun _ => e₃) ⟨‖e₃‖, norm_nonneg e₃, fun _ => le_rfl⟩
    let s₂ := Submodule.span ℝ ({eHat₁, eHat₂, eHat₃} : Set (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲))
    (¬ ∀ w ∈ M, conjCLM e₁ (2 * Real.pi) w = w) ∧
    ∃ (n : ℕ) (z : ℕ → TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲)),
      (∀ k, (z k).re ∈ h₂ ∧ (z k).im ∈ h₂) ∧
      (∀ k ≤ 2 * n + 1, ¬ ((z k).re ∈ s₂ ∧ (z k).im ∈ s₂)) ∧
      ((z (2 * n + 2)).re ∈ s₂ ∧ (z (2 * n + 2)).im ∈ s₂) ∧
      (∀ k : ℕ, ((Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₁) -
          (((n : ℝ) + 1 / 2 - (k : ℝ)) : ℂ) • 1) (z k)).re ∈ s₂ ∧
        ((Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₁) -
          (((n : ℝ) + 1 / 2 - (k : ℝ)) : ℂ) • 1) (z k)).im ∈ s₂) ∧
      (∀ k, z (k + 1) = (Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₂) +
          TaylorComplex.complexifyCLM (adFullCLM eHat₃)) (z k)) ∧
      ((Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₂) -
          TaylorComplex.complexifyCLM (adFullCLM eHat₃)) (z 0)).re ∈ s₂ ∧
      ((Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₂) -
          TaylorComplex.complexifyCLM (adFullCLM eHat₃)) (z 0)).im ∈ s₂ ∧
      (∀ k, ((Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₂) -
          TaylorComplex.complexifyCLM (adFullCLM eHat₃)) (z (k + 1)) -
          ((((k + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) - (k : ℝ))) : ℂ) • z k).re ∈ s₂ ∧
        ((Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₂) -
          TaylorComplex.complexifyCLM (adFullCLM eHat₃)) (z (k + 1)) -
          ((((k + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) - (k : ℝ))) : ℂ) • z k).im ∈ s₂) := by
  intro 𝒲 h₂ eHat₁ eHat₂ eHat₃ s₂
  let : SeminormedAddCommGroup Y := (inferInstance : NormedAddCommGroup Y).toSeminormedAddCommGroup
  let : Module ℝ Y := (inferInstance : NormedSpace ℝ Y).toModule
  let hNAC_op : NormedAddCommGroup (Y →L[ℝ] Y) := inferInstance
  let : SeminormedAddCommGroup (Y →L[ℝ] Y) := hNAC_op.toSeminormedAddCommGroup
  let hNS_op : NormedSpace ℝ (Y →L[ℝ] Y) := inferInstance
  let : Module ℝ (Y →L[ℝ] Y) := hNS_op.toModule
  let hNAC_U : NormedAddCommGroup (BanachUltrapower Y 𝒲) := inferInstance
  let : SeminormedAddCommGroup (BanachUltrapower Y 𝒲) := hNAC_U.toSeminormedAddCommGroup
  let hNS_U : NormedSpace ℝ (BanachUltrapower Y 𝒲) := inferInstance
  let : Module ℝ (BanachUltrapower Y 𝒲) := hNS_U.toModule
  let hNAC_op2 : NormedAddCommGroup (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) :=
    inferInstance
  let : SeminormedAddCommGroup (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) :=
    hNAC_op2.toSeminormedAddCommGroup
  let hNS_op2 : NormedSpace ℝ (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) :=
    inferInstance
  let : Module ℝ (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) := hNS_op2.toModule
  have hh₂ := isNormClosedLieSubalgebra_ultraLieClosure hh 𝒲
  have hskew₂ := ultraLieClosure_isExpSkewHermitian hskew 𝒲
  have hlow₂ := ultraLieClosure_bounded_below hc.le hlow 𝒲
  have heHat₁h : eHat₁ ∈ h₂ := diag_mem_ultraLieClosure he₁h
  have heHat₂h : eHat₂ ∈ h₂ := diag_mem_ultraLieClosure he₂h
  have heHat₃h : eHat₃ ∈ h₂ := diag_mem_ultraLieClosure he₃h
  have heHat₁0 : eHat₁ ≠ 0 := by
    intro h0; apply he₁0; ext y
    have h1 : eHat₁ (BanachUltrapower.diagEmbed Y 𝒲 y) = 0 := by
      rw [h0, zero_apply]
    have h2 : eHat₁ (BanachUltrapower.diagEmbed Y 𝒲 y) =
        BanachUltrapower.diagEmbed Y 𝒲 (e₁ y) := rfl
    rw [zero_apply]
    exact (BanachUltrapower.diagEmbed Y 𝒲).injective (by rw [← h2, h1, map_zero])
  have h12Hat : opBracket eHat₁ eHat₂ = eHat₃ := by
    simp only [opBracket, eHat₁, eHat₂, eHat₃]
    rw [← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_mul,
      ← BanachUltrapower.ultraCLM_sub]
    congr 1; funext n; exact h12
  have h23Hat : opBracket eHat₂ eHat₃ = eHat₁ := by
    simp only [opBracket, eHat₁, eHat₂, eHat₃]
    rw [← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_mul,
      ← BanachUltrapower.ultraCLM_sub]
    congr 1; funext n; exact h23
  have h31Hat : opBracket eHat₃ eHat₁ = eHat₂ := by
    simp only [opBracket, eHat₁, eHat₂, eHat₃]
    rw [← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_mul,
      ← BanachUltrapower.ultraCLM_sub]
    congr 1; funext n; exact h31
  let s : Submodule ℝ (Y →L[ℝ] Y) := Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y))
  have hs_fin : Module.Finite ℝ s := Module.Finite.span_of_finite ℝ (by simp)
  let hNAC_M : NormedAddCommGroup M := inferInstance
  let : SeminormedAddCommGroup M := hNAC_M.toSeminormedAddCommGroup
  let hNS_M : NormedSpace ℝ M := inferInstance
  let : Module ℝ M := hNS_M.toModule
  have : CompleteSpace M := hM_closed.completeSpace_coe
  let sM : Submodule ℝ M :=
    Submodule.span ℝ ({⟨e₁, hM_su2.1⟩, ⟨e₂, hM_su2.2.1⟩, ⟨e₃, hM_su2.2.2⟩} : Set M)
  have hsM_fin : Module.Finite ℝ sM := Module.Finite.span_of_finite ℝ (by simp)
  have : IsClosed (sM : Set M) := Submodule.closed_of_finiteDimensional sM
  have hsM_mem : ∀ w : M, w ∈ sM ↔ w.1 ∈ s := fun w => by
    have hmap : Submodule.map M.subtype sM = s := by
      rw [Submodule.map_span]; simp [s]
    constructor
    · intro hw; rw [← hmap]; exact ⟨w, hw, rfl⟩
    · intro hw; rw [← hmap] at hw; rcases hw with ⟨u, hu, heq⟩
      have : u = w := Subtype.ext heq; rwa [← this]
  -- Quotient Banach space `Q0 := M ⧸ sM` wrapped in `Q := NormedWrap Q0` (diamond-free for `exp`)!
  let Q0 := M ⧸ sM
  let hNAC_Q0 : NormedAddCommGroup Q0 := inferInstance
  let : SeminormedAddCommGroup Q0 := hNAC_Q0.toSeminormedAddCommGroup
  let hNS_Q0 : NormedSpace ℝ Q0 := inferInstance
  let : Module ℝ Q0 := hNS_Q0.toModule
  have : CompleteSpace Q0 := inferInstance
  let Q := NormedWrap Q0
  let hNAC_Q : NormedAddCommGroup Q := inferInstance
  let : SeminormedAddCommGroup Q := hNAC_Q.toSeminormedAddCommGroup
  let hNS_Q : NormedSpace ℝ Q := inferInstance
  let : Module ℝ Q := hNS_Q.toModule
  have : CompleteSpace Q := inferInstance
  let : NormedRing (Q →L[ℝ] Q) := inferInstance
  let : NormedAlgebra ℝ (Q →L[ℝ] Q) := inferInstance
  have : IsTopologicalRing (Q →L[ℝ] Q) := inferInstance
  obtain ⟨w_str, hw_str_M, hw_str_not⟩ := hM_strict
  have : Nontrivial Q :=
    ⟨⟨⟨Submodule.Quotient.mk ⟨w_str, hw_str_M⟩⟩, 0, fun h0 => by
      have h0' : (Submodule.Quotient.mk ⟨w_str, hw_str_M⟩ : Q0) = 0 := congrArg NormedWrap.val h0
      rw [Submodule.Quotient.mk_eq_zero, hsM_mem] at h0'
      exact hw_str_not h0'⟩⟩
  -- Induced operators `D₁, D₂, D₃ : Q →L[ℝ] Q` from `ad(e₁), ad(e₂), ad(e₃)` on `M`!
  have h13 : opBracket e₁ e₃ = -e₂ := by rw [opBracket_anticomm, h31]
  have h21 : opBracket e₂ e₁ = -e₃ := by rw [opBracket_anticomm, h12]
  have h32 : opBracket e₃ e₂ = -e₁ := by rw [opBracket_anticomm, h23]
  let had_M : ∀ (a : Y →L[ℝ] Y), (∀ w ∈ M, opBracket a w ∈ M) → (M →L[ℝ] M) := fun a ha =>
    LinearMap.mkContinuous
      { toFun := fun w => ⟨opBracket a w.1, ha w.1 w.2⟩
        map_add' := fun w₁ w₂ => Subtype.ext (by simp [opBracket, mul_add, add_mul]; abel)
        map_smul' := fun r w => Subtype.ext (by simp [opBracket, smul_sub]) }
      (2 * ‖a‖) fun w => by
        change ‖a * w.1 - w.1 * a‖ ≤ 2 * ‖a‖ * ‖w.1‖
        calc ‖a * w.1 - w.1 * a‖ ≤ ‖a * w.1‖ + ‖w.1 * a‖ := norm_sub_le _ _
          _ ≤ ‖a‖ * ‖w.1‖ + ‖w.1‖ * ‖a‖ :=
              add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
          _ = 2 * ‖a‖ * ‖w.1‖ := by ring
  have had_M_bd : ∀ (a : Y →L[ℝ] Y) (ha : ∀ w ∈ M, opBracket a w ∈ M) (w : M),
      ‖had_M a ha w‖ ≤ 2 * ‖a‖ * ‖w‖ := fun a ha w => by
    change ‖a * w.1 - w.1 * a‖ ≤ 2 * ‖a‖ * ‖w.1‖
    calc ‖a * w.1 - w.1 * a‖ ≤ ‖a * w.1‖ + ‖w.1 * a‖ := norm_sub_le _ _
      _ ≤ ‖a‖ * ‖w.1‖ + ‖w.1‖ * ‖a‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
      _ = 2 * ‖a‖ * ‖w.1‖ := by ring
  let adM₁ := had_M e₁ (fun w hw => (hM_inv w hw).1)
  let adM₂ := had_M e₂ (fun w hw => (hM_inv w hw).2.1)
  let adM₃ := had_M e₃ (fun w hw => (hM_inv w hw).2.2)
  let MW := ClosedSubWrap (M : Set (Y →L[ℝ] Y)) hM_closed M.zero_mem
    (fun _ hx _ hy => M.add_mem hx hy) (fun r _ hx => M.smul_mem r hx)
  let hNAC_MW : NormedAddCommGroup MW := inferInstance
  let : SeminormedAddCommGroup MW := hNAC_MW.toSeminormedAddCommGroup
  let hNS_MW : NormedSpace ℝ MW := inferInstance
  let : Module ℝ MW := hNS_MW.toModule
  let adM₁W : MW →L[ℝ] MW :=
    LinearMap.mkContinuous
      { toFun := fun w => ⟨opBracket e₁ w.val, (hM_inv w.val w.mem).1⟩
        map_add' := fun w₁ w₂ => ClosedSubWrap.ext (show
            opBracket e₁ (w₁.val + w₂.val) = opBracket e₁ w₁.val + opBracket e₁ w₂.val by
          simp only [opBracket, mul_add, add_mul]; abel)
        map_smul' := fun r w => ClosedSubWrap.ext (show
            opBracket e₁ (r • w.val) = r • opBracket e₁ w.val by
          simp only [opBracket, mul_smul_comm, smul_mul_assoc, smul_sub]) }
      (2 * ‖e₁‖) fun w => by
        change ‖e₁ * w.val - w.val * e₁‖ ≤ 2 * ‖e₁‖ * ‖w.val‖
        calc ‖e₁ * w.val - w.val * e₁‖ ≤ ‖e₁ * w.val‖ + ‖w.val * e₁‖ := norm_sub_le _ _
          _ ≤ ‖e₁‖ * ‖w.val‖ + ‖w.val‖ * ‖e₁‖ :=
              add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
          _ = 2 * ‖e₁‖ * ‖w.val‖ := by ring
  have hs_inv : ∀ (a : Y →L[ℝ] Y), (a = e₁ ∨ a = e₂ ∨ a = e₃) → ∀ w ∈ s, opBracket a w ∈ s := by
    intro a ha w hw
    refine Submodule.span_induction (p := fun x _ => opBracket a x ∈ s) ?_ ?_ ?_ ?_ hw
    · intro x hx
      have hx' : x = e₁ ∨ x = e₂ ∨ x = e₃ := by simpa using hx
      have h1s : e₁ ∈ s := Submodule.subset_span (by simp)
      have h2s : e₂ ∈ s := Submodule.subset_span (by simp)
      have h3s : e₃ ∈ s := Submodule.subset_span (by simp)
      have hself : ∀ b : Y →L[ℝ] Y, opBracket b b = 0 := fun b => sub_self _
      rcases ha with ha | ha | ha <;> rcases hx' with hx' | hx' | hx' <;> rw [ha, hx'] <;>
        first
        | (rw [hself]; exact s.zero_mem)
        | (rw [h12]; exact h3s) | (rw [h23]; exact h1s) | (rw [h31]; exact h2s)
        | (rw [h13]; exact s.neg_mem h2s) | (rw [h21]; exact s.neg_mem h3s)
        | (rw [h32]; exact s.neg_mem h1s)
    · simp [opBracket]
    · intro x y _ _ hx hy
      have : opBracket a (x + y) = opBracket a x + opBracket a y := by
        simp [opBracket, mul_add, add_mul]; abel
      rw [this]; exact Submodule.add_mem s hx hy
    · intro r x _ hx
      have : opBracket a (r • x) = r • opBracket a x := by
        simp [opBracket, smul_sub]
      rw [this]; exact Submodule.smul_mem s r hx
  let hliftQ0 : ∀ (T : M →L[ℝ] M) (C : ℝ), 0 ≤ C → (∀ w : M, ‖T w‖ ≤ C * ‖w‖) →
      (∀ w ∈ sM, T w ∈ sM) → (Q0 →L[ℝ] Q0) := fun T _ _ _ hT =>
    let L := sM.liftQ (sM.mkQ.comp T.toLinearMap) (fun w hw => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hT w hw)
    { toLinearMap := L
      cont := continuous_quot_lift _
        (show Continuous ⇑(sM.mkQ.comp T.toLinearMap) from
          (Submodule.continuous_mkQ sM).comp T.continuous) }
  let packQ : Q0 →L[ℝ] Q := NormedWrap.packL (E := Q0)
  let unpackQ : Q →L[ℝ] Q0 := NormedWrap.unpackL (E := Q0)
  let D₁ : Q →L[ℝ] Q :=
    (packQ.comp (hliftQ0 adM₁ (2 * ‖e₁‖) (by positivity) (had_M_bd e₁ (fun w hw => (hM_inv w hw).1)) (fun w hw => (hsM_mem _).2 (hs_inv e₁ (Or.inl rfl) w.1 ((hsM_mem w).1 hw))))).comp
      unpackQ
  let D₂ : Q →L[ℝ] Q :=
    (packQ.comp (hliftQ0 adM₂ (2 * ‖e₂‖) (by positivity) (had_M_bd e₂ (fun w hw => (hM_inv w hw).2.1)) (fun w hw => (hsM_mem _).2 (hs_inv e₂ (Or.inr (Or.inl rfl)) w.1 ((hsM_mem w).1 hw))))).comp
      unpackQ
  let D₃ : Q →L[ℝ] Q :=
    (packQ.comp (hliftQ0 adM₃ (2 * ‖e₃‖) (by positivity) (had_M_bd e₃ (fun w hw => (hM_inv w hw).2.2)) (fun w hw => (hsM_mem _).2 (hs_inv e₃ (Or.inr (Or.inr rfl)) w.1 ((hsM_mem w).1 hw))))).comp
      unpackQ
  have hD₁_mk : ∀ w : M, D₁ ⟨Submodule.Quotient.mk w⟩ = ⟨Submodule.Quotient.mk (adM₁ w)⟩ := fun _ => rfl
  have hD₂_mk : ∀ w : M, D₂ ⟨Submodule.Quotient.mk w⟩ = ⟨Submodule.Quotient.mk (adM₂ w)⟩ := fun _ => rfl
  have hD₃_mk : ∀ w : M, D₃ ⟨Submodule.Quotient.mk w⟩ = ⟨Submodule.Quotient.mk (adM₃ w)⟩ := fun _ => rfl
  -- `exp(t • D₁)` is an isometry on `Q` (since `exp(t • adM₁W)` is an isometry on `MW` preserving `sM`)!
  have hexp_adM₁_coe : ∀ (t : ℝ) (w : M),
      (NormedSpace.exp (t • adM₁W) ⟨w.1, w.2⟩).val = conjCLM e₁ t w.1 := by
    intro t w
    have hpow : ∀ m : ℕ, (((t • adM₁W) ^ m) ⟨w.1, w.2⟩).val = (((t • adFullWrap e₁) ^ m) ⟨w.1⟩).val := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
          rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          change t • opBracket e₁ ((((t • adM₁W) ^ m) ⟨w.1, w.2⟩).val) =
            t • opBracket e₁ ((((t • adFullWrap e₁) ^ m) ⟨w.1⟩).val)
          rw [ih]
    have hsumm1 : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (t • adM₁W) ^ m)) :=
      Summable.of_norm_bounded (g := fun m : ℕ => ‖t • adM₁W‖ ^ m / (m.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun m => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
    have hsumm2 : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (t • adFullWrap e₁) ^ m)) :=
      Summable.of_norm_bounded (g := fun m : ℕ => ‖t • adFullWrap e₁‖ ^ m / (m.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun m => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
    have h1 := hsumm1.hasSum
    rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • adM₁W)] at h1
    let toOpM : MW →L[ℝ] (Y →L[ℝ] Y) := ClosedSubWrap.unpackL
    have h1w := (h1.map (ContinuousLinearMap.apply ℝ MW (⟨w.1, w.2⟩ : MW))
      (ContinuousLinearMap.apply ℝ _ _).continuous).map toOpM toOpM.continuous
    have h2 := hsumm2.hasSum
    rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • adFullWrap e₁)] at h2
    have h2w := (h2.map (ContinuousLinearMap.apply ℝ (NormedWrap (Y →L[ℝ] Y)) (⟨w.1⟩ : NormedWrap (Y →L[ℝ] Y)))
      (ContinuousLinearMap.apply ℝ _ _).continuous).map NormedWrap.unpackL NormedWrap.unpackL.continuous
    have hfun : (fun m : ℕ => toOpM (ContinuousLinearMap.apply ℝ MW (⟨w.1, w.2⟩ : MW)
        ((m.factorial : ℝ)⁻¹ • (t • adM₁W) ^ m))) =
        (fun m : ℕ => NormedWrap.unpackL (ContinuousLinearMap.apply ℝ (NormedWrap (Y →L[ℝ] Y)) (⟨w.1⟩ : NormedWrap (Y →L[ℝ] Y))
          ((m.factorial : ℝ)⁻¹ • (t • adFullWrap e₁) ^ m))) := by
      funext m
      change (m.factorial : ℝ)⁻¹ • ((((t • adM₁W) ^ m) ⟨w.1, w.2⟩).val) =
        (m.factorial : ℝ)⁻¹ • ((((t • adFullWrap e₁) ^ m) ⟨w.1⟩).val)
      rw [hpow m]
    dsimp only [Function.comp_def] at h1w h2w
    rw [hfun] at h1w
    exact (h1w.unique h2w).trans (exp_adFullWrap_val e₁ w.1 t)
  have hexp_D₁_mk : ∀ (t : ℝ) (w : M),
      NormedSpace.exp (t • D₁) ⟨Submodule.Quotient.mk w⟩ =
        ⟨Submodule.Quotient.mk
          (⟨(NormedSpace.exp (t • adM₁W) ⟨w.1, w.2⟩).val,
            (NormedSpace.exp (t • adM₁W) ⟨w.1, w.2⟩).mem⟩ : M)⟩ := by
    intro t w
    have hpow : ∀ m : ℕ, ((t • D₁) ^ m) ⟨Submodule.Quotient.mk w⟩ =
        ⟨Submodule.Quotient.mk
          (⟨(((t • adM₁W) ^ m) ⟨w.1, w.2⟩).val, (((t • adM₁W) ^ m) ⟨w.1, w.2⟩).mem⟩ : M)⟩ := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
          rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih]
          simp [smul_apply, hD₁_mk, adM₁W, adM₁, had_M]
          rfl
    have hsummQ : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (t • D₁) ^ m)) :=
      Summable.of_norm_bounded (g := fun m : ℕ => ‖t • D₁‖ ^ m / (m.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun m => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
    have hsummM : Summable (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • (t • adM₁W) ^ m)) :=
      Summable.of_norm_bounded (g := fun m : ℕ => ‖t • adM₁W‖ ^ m / (m.factorial : ℝ))
        (Real.summable_pow_div_factorial _) fun m => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl m) (by positivity)
    have h1 := hsummQ.hasSum
    rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • D₁)] at h1
    have h1q := h1.map (ContinuousLinearMap.apply ℝ Q ⟨Submodule.Quotient.mk w⟩)
      (ContinuousLinearMap.apply ℝ Q _).continuous
    have h2 := hsummM.hasSum
    rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) (t • adM₁W)] at h2
    let mkQL : MW →L[ℝ] Q :=
      LinearMap.mkContinuous
        { toFun := fun x => ⟨Submodule.Quotient.mk (⟨x.val, x.mem⟩ : M)⟩
          map_add' := fun _ _ => NormedWrap.ext rfl
          map_smul' := fun _ _ => NormedWrap.ext rfl }
        1 fun x => by
          rw [one_mul]
          exact Submodule.Quotient.norm_mk_le sM (⟨x.val, x.mem⟩ : M)
    have h2w := (h2.map (ContinuousLinearMap.apply ℝ MW (⟨w.1, w.2⟩ : MW))
      (ContinuousLinearMap.apply ℝ _ _).continuous).map mkQL mkQL.continuous
    have hfun : (fun m : ℕ => mkQL (ContinuousLinearMap.apply ℝ MW (⟨w.1, w.2⟩ : MW)
        ((m.factorial : ℝ)⁻¹ • (t • adM₁W) ^ m))) =
        (fun m : ℕ => ContinuousLinearMap.apply ℝ Q (⟨Submodule.Quotient.mk w⟩ : Q)
          ((m.factorial : ℝ)⁻¹ • (t • D₁) ^ m)) := by
      funext m
      change (⟨Submodule.Quotient.mk
        (⟨(m.factorial : ℝ)⁻¹ • ((((t • adM₁W) ^ m) ⟨w.1, w.2⟩).val), _⟩ : M)⟩ : Q) =
        (m.factorial : ℝ)⁻¹ • (((t • D₁) ^ m) ⟨Submodule.Quotient.mk w⟩)
      rw [hpow m]; rfl
    dsimp only [Function.comp_def] at h1q h2w
    rw [hfun] at h2w
    exact h1q.unique h2w
  have hD₁_skew : IsExpSkewHermitian D₁ := by
    intro t q
    have hle : ∀ (s : ℝ) (q' : Q), ‖NormedSpace.exp (s • D₁) q'‖ ≤ ‖q'‖ := by
      intro s q'
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨w, hw_mk, hw_lt⟩ := quot_exists_norm_lt q'.val (by linarith : ‖q'.val‖ < ‖q'.val‖ + ε)
      have hq'_eq : q' = ⟨Submodule.Quotient.mk w⟩ := NormedWrap.ext hw_mk.symm
      rw [hq'_eq, hexp_D₁_mk s w]
      calc ‖(⟨Submodule.Quotient.mk
            (⟨(NormedSpace.exp (s • adM₁W) ⟨w.1, w.2⟩).val,
              (NormedSpace.exp (s • adM₁W) ⟨w.1, w.2⟩).mem⟩ : M)⟩ : Q)‖
          ≤ ‖(⟨(NormedSpace.exp (s • adM₁W) ⟨w.1, w.2⟩).val,
              (NormedSpace.exp (s • adM₁W) ⟨w.1, w.2⟩).mem⟩ : M)‖ := Submodule.Quotient.norm_mk_le sM _
        _ = ‖conjCLM e₁ s w.1‖ := by
            change ‖(NormedSpace.exp (s • adM₁W) ⟨w.1, w.2⟩).val‖ = _
            rw [hexp_adM₁_coe]
        _ = ‖w.1‖ := norm_conj_exp_eq (hskew e₁ he₁h) w.1 s
        _ ≤ ‖(⟨Submodule.Quotient.mk w⟩ : Q)‖ + ε := by rw [← hq'_eq]; exact hw_lt.le
    apply le_antisymm (hle t q)
    have hcan : NormedSpace.exp ((-t) • D₁) (NormedSpace.exp (t • D₁) q) = q := by
      have hmul : NormedSpace.exp ((-t) • D₁) * NormedSpace.exp (t • D₁) = 1 := by
        rw [← exp_add_of_commute_alg (𝕂 := ℝ) (((Commute.refl D₁).smul_left (-t)).smul_right t)]
        rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using congrArg (fun T => T q) hmul
    have hback := hle (-t) (NormedSpace.exp (t • D₁) q)
    rwa [hcan] at hback
  -- `D₁ ≠ 0` by `mem_su2_span_of_bracket_e1_mem`!
  have hD₁_ne0 : D₁ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun T : Q →L[ℝ] Q => (T ⟨Submodule.Quotient.mk ⟨w_str, hw_str_M⟩⟩).val) h0
    rw [hD₁_mk] at h1
    change (Submodule.Quotient.mk (adM₁ ⟨w_str, hw_str_M⟩) : Q0) = 0 at h1
    rw [Submodule.Quotient.mk_eq_zero, hsM_mem] at h1
    exact hw_str_not (mem_su2_span_of_bracket_e1_mem hh hskew hc hlow he₁h he₂h he₃h he₁0 h12 h23 h31
      (hM_le hw_str_M) h1)
  -- Apply `SinclairSpectralRadius` to `H := Complex.I • complexifyCLM D₁` on `TaylorComplex Q`!
  let hNAC_TCQ : NormedAddCommGroup (TaylorComplex Q) := inferInstance
  let : SeminormedAddCommGroup (TaylorComplex Q) := hNAC_TCQ.toSeminormedAddCommGroup
  let hNS_TCQ : NormedSpace ℂ (TaylorComplex Q) := inferInstance
  let : Module ℂ (TaylorComplex Q) := hNS_TCQ.toModule
  have : CompleteSpace (TaylorComplex Q) := inferInstance
  let : NormedRing (TaylorComplex Q →L[ℂ] TaylorComplex Q) := inferInstance
  let : NormedAlgebra ℂ (TaylorComplex Q →L[ℂ] TaylorComplex Q) := inferInstance
  have : IsTopologicalRing (TaylorComplex Q →L[ℂ] TaylorComplex Q) := inferInstance
  have : Nontrivial (TaylorComplex Q) := by
    obtain ⟨q1, q2, hne⟩ := exists_pair_ne Q
    exact ⟨⟨⟨q1, 0⟩, ⟨q2, 0⟩, fun h => hne (congrArg TaylorComplex.re h)⟩⟩
  have : Nontrivial (TaylorComplex Q →L[ℂ] TaylorComplex Q) := by
    obtain ⟨z, hz⟩ := exists_ne (0 : TaylorComplex Q)
    exact ⟨⟨1, 0, fun h => hz (by simpa using congrArg (fun T : TaylorComplex Q →L[ℂ] TaylorComplex Q => T z) h)⟩⟩
  let D₁ℂ := TaylorComplex.complexifyCLM D₁
  let D₂ℂ := TaylorComplex.complexifyCLM D₂
  let D₃ℂ := TaylorComplex.complexifyCLM D₃
  let H := Complex.I • D₁ℂ
  let Ep := Complex.I • D₂ℂ - D₃ℂ
  let Em := Complex.I • D₂ℂ + D₃ℂ
  have hH_norm : ‖H‖ = ‖D₁‖ := by
    rw [norm_smul, Complex.norm_I, one_mul, TaylorComplex.norm_complexifyCLM]
  have hSin := hSinclair (TaylorComplex Q) H (TaylorComplex.isHermitian_I_mul_complexify hD₁_skew)
  have hD₁ℂ_exp : ∀ (t : ℝ) (z : TaylorComplex Q), ‖NormedSpace.exp ((t : ℂ) • D₁ℂ) z‖ = ‖z‖ := fun t z => by
    rw [← TaylorComplex.complexifyCLM_smul, ← TaylorComplex.complexifyCLM_exp]
    exact TaylorComplex.complexifyCLM_norm_map _ (hD₁_skew t) z
  -- Every `lam ∈ spectrum ℂ H` is real (`lam.im = 0`) and `|lam.re| ≤ ‖D₁‖`, with `j := ‖D₁‖ ∈ spectrum ℂ H`!
  have hH_spec_real : ∀ lam ∈ spectrum ℂ H, lam.im = 0 := by
    intro lam hlam
    have hν : (-Complex.I * lam) ∈ spectrum ℂ D₁ℂ := by
      intro hunit
      have hfact : lam • (1 : TaylorComplex Q →L[ℂ] TaylorComplex Q) - H =
          Complex.I • ((-Complex.I * lam) • 1 - D₁ℂ) := by
        simp only [H, smul_sub, smul_smul]
        have : Complex.I * (-Complex.I * lam) = lam := by
          calc Complex.I * (-Complex.I * lam) = -(Complex.I * Complex.I) * lam := by ring
            _ = lam := by rw [Complex.I_mul_I]; ring
        rw [this]
      obtain ⟨U, hU⟩ := hunit
      have hHu : IsUnit (lam • (1 : TaylorComplex Q →L[ℂ] TaylorComplex Q) - H) := by
        rw [hfact]
        refine ⟨⟨Complex.I • U.val, (-Complex.I) • U.inv, ?_, ?_⟩, ?_⟩
        · rw [smul_mul_assoc, mul_smul_comm, smul_smul]
          have : Complex.I * -Complex.I = 1 := by
            calc Complex.I * -Complex.I = -(Complex.I * Complex.I) := by ring
              _ = 1 := by rw [Complex.I_mul_I]; norm_num
          rw [this, one_smul, U.val_inv]
        · rw [smul_mul_assoc, mul_smul_comm, smul_smul]
          have : -Complex.I * Complex.I = 1 := by
            calc -Complex.I * Complex.I = -(Complex.I * Complex.I) := by ring
              _ = 1 := by rw [Complex.I_mul_I]; norm_num
          rw [this, one_smul, U.inv_val]
        · dsimp only
          rw [hU, Algebra.algebraMap_eq_smul_one]
      exact hlam (by rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one]; exact hHu)
    have hre := re_eq_zero_of_mem_spectrum_of_exp_iso D₁ℂ hD₁ℂ_exp hν
    simpa [Complex.mul_re] using hre
  let j : ℝ := ‖D₁‖
  have hj_pos : 0 < j := norm_pos_iff.mpr hD₁_ne0
  have hj_mem_H : (j : ℂ) ∈ spectrum ℂ H := by
    obtain ⟨μ, hμ_mem, hμ_eq_sr⟩ :=
      spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty (spectrum_nonempty_complex H)
    have hμ_norm : ‖μ‖ = j := by
      have hnn : ‖μ‖₊ = ‖H‖₊ := ENNReal.coe_injective (hμ_eq_sr.trans hSin)
      exact (congrArg NNReal.toReal hnn).trans hH_norm
    have hμ_im : μ.im = 0 := hH_spec_real μ hμ_mem
    have habs : |μ.re| = j := by
      rw [← hμ_norm, Complex.norm_eq_sqrt_sq_add_sq, hμ_im]; simp [Real.sqrt_sq_eq_abs]
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · have : μ = (j : ℂ) := Complex.ext hpos hμ_im
      rwa [← this]
    · -- Conjugation flips `spectrum ℂ H`: `-μ ∈ spectrum ℂ H`!
      have hμ_eq : μ = ((-j : ℝ) : ℂ) := Complex.ext hneg hμ_im
      intro hunit
      obtain ⟨U, hU⟩ := hunit
      rw [Algebra.algebraMap_eq_smul_one] at hU
      -- Build conjugate operator `conjOp T z := conj (T (conj z))`!
      let conjOp : (TaylorComplex Q →L[ℂ] TaylorComplex Q) → (TaylorComplex Q →L[ℂ] TaylorComplex Q) :=
        fun T =>
          LinearMap.mkContinuous
            { toFun := fun z => TaylorComplex.conj (T (TaylorComplex.conj z))
              map_add' := fun z w => by simp
              map_smul' := fun s z => by simp [TaylorComplex.conj_smul] }
            ‖T‖ fun z => by
              change ‖TaylorComplex.conj (T (TaylorComplex.conj z))‖ ≤ ‖T‖ * ‖z‖
              rw [TaylorComplex.norm_conj]
              simpa [TaylorComplex.norm_conj] using T.le_opNorm (TaylorComplex.conj z)
      have hconj_H : conjOp H = -H := by
        ext z <;> simp [conjOp, H, D₁ℂ, TaylorComplex.complexifyCLM_conj]
      have hconj_mul : ∀ A B, conjOp (A * B) = conjOp A * conjOp B := fun A B => by
        apply ContinuousLinearMap.ext; intro z
        simp [conjOp, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      have hconj_one : conjOp 1 = 1 := by
        apply ContinuousLinearMap.ext; intro z; simp [conjOp]
      have hconj_sub : conjOp ((j : ℂ) • 1 - H) = -(((-j : ℝ) : ℂ) • 1 - H) := by
        apply ContinuousLinearMap.ext; intro z
        simp only [conjOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          sub_apply, smul_apply, one_apply_eq_self, TaylorComplex.conj_sub,
          TaylorComplex.conj_smul, Complex.conj_ofReal, TaylorComplex.conj_conj, neg_apply,
          Complex.ofReal_neg, neg_smul]
        have hHz : TaylorComplex.conj (H (TaylorComplex.conj z)) = -H z :=
          congrArg (fun T => T z) hconj_H
        rw [hHz]; abel
      have hneg_unit : IsUnit (((-j : ℝ) : ℂ) • (1 : TaylorComplex Q →L[ℂ] TaylorComplex Q) - H) := by
        have hconj_u : IsUnit (conjOp ((j : ℂ) • 1 - H)) := by
          refine ⟨⟨conjOp ((j : ℂ) • 1 - H), conjOp U.inv, ?_, ?_⟩, rfl⟩
          · rw [← hconj_mul, ← hU, U.val_inv, hconj_one]
          · rw [← hconj_mul, ← hU, U.inv_val, hconj_one]
        obtain ⟨W, hW⟩ := hconj_u
        rw [hconj_sub] at hW
        refine ⟨⟨-W.val, -W.inv, by simp, by simp⟩, ?_⟩
        change -W.val = _
        rw [hW, neg_neg]
      rw [← hμ_eq] at hneg_unit
      exact hμ_mem (by rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one]; exact hneg_unit)
  -- Moreover `j + 1 ∉ spectrum ℂ H` (since `‖(j + 1 : ℂ)‖ = j + 1 > j = ‖H‖`)!
  have hj1_not : ((j + 1 : ℝ) : ℂ) ∉ spectrum ℂ H := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not]
    have hlt : ‖(((j + 1 : ℝ) : ℂ)⁻¹ • H)‖ < 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        hH_norm, inv_mul_lt_iff₀ (by linarith)]
      change j < (j + 1) * 1; linarith
    let V := Units.oneSub (((j + 1 : ℝ) : ℂ)⁻¹ • H) hlt
    have hne : ((j + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    refine ⟨⟨((j + 1 : ℝ) : ℂ) • V.val, ((j + 1 : ℝ) : ℂ)⁻¹ • V.inv, ?_, ?_⟩, ?_⟩
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hne, one_smul, V.val_inv]
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hne, one_smul, V.inv_val]
    · dsimp only
      change ((j + 1 : ℝ) : ℂ) • (1 - ((j + 1 : ℝ) : ℂ)⁻¹ • H) = _
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hne, one_smul]
  -- Approximate eigenvector sequence `q_m ∈ TaylorComplex Q` for `(H, j)`!
  have happrox : ∀ m : ℕ, ∃ q : TaylorComplex Q,
      ‖q‖ = 1 ∧ ‖(H - (j : ℂ) • 1) q‖ < (1 : ℝ) / (m + 1 : ℕ) := by
    intro m
    have hν : ((-Complex.I * (j : ℂ)) : ℂ) ∈ spectrum ℂ D₁ℂ := by
      intro hunit
      have hfact : (j : ℂ) • (1 : TaylorComplex Q →L[ℂ] TaylorComplex Q) - H =
          Complex.I • ((-Complex.I * (j : ℂ)) • 1 - D₁ℂ) := by
        simp only [H, smul_sub, smul_smul]
        have : Complex.I * (-Complex.I * (j : ℂ)) = (j : ℂ) := by
          calc Complex.I * (-Complex.I * (j : ℂ)) = -(Complex.I * Complex.I) * (j : ℂ) := by ring
            _ = (j : ℂ) := by rw [Complex.I_mul_I]; ring
        rw [this]
      obtain ⟨U, hU⟩ := hunit
      have hHu : IsUnit ((j : ℂ) • (1 : TaylorComplex Q →L[ℂ] TaylorComplex Q) - H) := by
        rw [hfact]
        refine ⟨⟨Complex.I • U.val, (-Complex.I) • U.inv, ?_, ?_⟩, ?_⟩
        · rw [smul_mul_assoc, mul_smul_comm, smul_smul]
          have : Complex.I * -Complex.I = 1 := by
            calc Complex.I * -Complex.I = -(Complex.I * Complex.I) := by ring
              _ = 1 := by rw [Complex.I_mul_I]; norm_num
          rw [this, one_smul, U.val_inv]
        · rw [smul_mul_assoc, mul_smul_comm, smul_smul]
          have : -Complex.I * Complex.I = 1 := by
            calc -Complex.I * Complex.I = -(Complex.I * Complex.I) := by ring
              _ = 1 := by rw [Complex.I_mul_I]; norm_num
          rw [this, one_smul, U.inv_val]
        · dsimp only
          rw [hU, Algebra.algebraMap_eq_smul_one]
      exact hj_mem_H (by rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one]; exact hHu)
    obtain ⟨q, hq1, hq_lt⟩ := approx_eigenvector_of_mem_spectrum_of_exp_iso D₁ℂ hD₁ℂ_exp hν
      (by positivity : (0 : ℝ) < (1 : ℝ) / (m + 1 : ℕ))
    refine ⟨q, hq1, ?_⟩
    have heq : (H - (j : ℂ) • 1) q = Complex.I • ((D₁ℂ - (-Complex.I * (j : ℂ)) • 1) q) := by
      simp only [H, sub_apply, smul_apply, one_apply_eq_self, smul_sub, smul_smul]
      have : Complex.I * (-Complex.I * (j : ℂ)) = (j : ℂ) := by
        calc Complex.I * (-Complex.I * (j : ℂ)) = -(Complex.I * Complex.I) * (j : ℂ) := by ring
          _ = (j : ℂ) := by rw [Complex.I_mul_I]; ring
      rw [this]
    rw [heq, norm_smul, Complex.norm_I, one_mul]
    exact hq_lt
  choose qseq hq1 hq_lt using happrox
  -- Note `[H, Ep] = Ep` on `TaylorComplex Q`, so `(H - (j + 1)) (Ep q_m) = Ep (H - j) q_m → 0`,
  -- hence `Ep q_m → 0` because `H - (j + 1)` is invertible!
  have hHEp_Q : ∀ q : TaylorComplex Q, H (Ep q) - Ep (H q) = Ep q := by
    intro q
    have hD12 : ∀ a : Q, D₁ (D₂ a) - D₂ (D₁ a) = D₃ a := by
      rintro ⟨a⟩; obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective sM a
      simp only [hD₁_mk, hD₂_mk, hD₃_mk]
      apply NormedWrap.ext
      change (Submodule.Quotient.mk (adM₁ (adM₂ w)) : Q0) - Submodule.Quotient.mk (adM₂ (adM₁ w)) =
        Submodule.Quotient.mk (adM₃ w)
      rw [← Submodule.Quotient.mk_sub]
      congr 1; apply Subtype.ext
      change opBracket e₁ (opBracket e₂ w.1) - opBracket e₂ (opBracket e₁ w.1) = opBracket e₃ w.1
      rw [opBracket_jacobi, h12, add_sub_cancel_right]
    have hD13 : ∀ a : Q, D₁ (D₃ a) - D₃ (D₁ a) = -D₂ a := by
      rintro ⟨a⟩; obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective sM a
      simp only [hD₁_mk, hD₂_mk, hD₃_mk]
      apply NormedWrap.ext
      change (Submodule.Quotient.mk (adM₁ (adM₃ w)) : Q0) - Submodule.Quotient.mk (adM₃ (adM₁ w)) =
        -Submodule.Quotient.mk (adM₂ w)
      rw [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_neg]
      congr 1; apply Subtype.ext
      change opBracket e₁ (opBracket e₃ w.1) - opBracket e₃ (opBracket e₁ w.1) = -opBracket e₂ w.1
      rw [opBracket_jacobi, h13]
      simp [opBracket, neg_mul, mul_neg]; abel
    apply TaylorComplex.ext
    · simp only [H, Ep, D₁ℂ, D₂ℂ, D₃ℂ, sub_apply, smul_apply, TaylorComplex.sub_re,
        TaylorComplex.smul_re, TaylorComplex.smul_im,
        TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im, Complex.I_re, Complex.I_im,
        zero_smul, one_smul, zero_sub, add_zero, map_sub, map_neg]
      rw [eq_add_of_sub_eq (hD12 q.re), eq_add_of_sub_eq (hD13 q.im)]; abel
    · simp only [H, Ep, D₁ℂ, D₂ℂ, D₃ℂ, sub_apply, smul_apply,
        TaylorComplex.sub_im, TaylorComplex.smul_re, TaylorComplex.smul_im,
        TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im, Complex.I_re, Complex.I_im,
        zero_smul, one_smul, zero_sub, add_zero, map_sub, map_neg]
      rw [eq_add_of_sub_eq (hD12 q.im), eq_add_of_sub_eq (hD13 q.re)]; abel
  have hEp_q_zero : Tendsto (fun m => ‖Ep (qseq m)‖) atTop (nhds 0) := by
    have hunit : IsUnit (((j + 1 : ℝ) : ℂ) • (1 : TaylorComplex Q →L[ℂ] TaylorComplex Q) - H) := by
      have h := hj1_not; rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not] at h; exact h
    obtain ⟨U, hU⟩ := hunit
    have hlim : Tendsto (fun m : ℕ => (‖U.inv‖ * ‖Ep‖) * ((1 : ℝ) / (m + 1 : ℕ)))
        atTop (nhds 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (‖U.inv‖ * ‖Ep‖)
      rw [mul_zero] at h
      refine h.congr fun m => ?_
      push_cast; ring
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hlim
    have hEq : Ep (qseq m) = -U.inv (Ep ((H - (j : ℂ) • 1) (qseq m))) := by
      have h1 : U.val (Ep (qseq m)) =
          -(Ep ((H - (j : ℂ) • 1) (qseq m))) := by
        rw [hU]
        simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
          Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
        have hcomm := hHEp_Q (qseq m)
        -- `((j + 1) Ep q - H (Ep q)) = -(Ep (H q) - j Ep q)` since `H (Ep q) - Ep (H q) = Ep q`!
        have : (j : ℂ) • Ep (qseq m) + Ep (qseq m) - H (Ep (qseq m)) =
            -(Ep (H (qseq m)) - (j : ℂ) • Ep (qseq m)) := by
          rw [eq_add_of_sub_eq hcomm]; abel
        exact this
      have h2 := congrArg (fun z => U.inv z) h1
      have h3 : U.inv (U.val (Ep (qseq m))) = Ep (qseq m) := by
        change (U.inv * U.val) (Ep (qseq m)) = Ep (qseq m)
        rw [U.inv_val]; rfl
      rw [h3, map_neg] at h2; exact h2
    rw [hEq, norm_neg]
    calc ‖U.inv (Ep ((H - (j : ℂ) • 1) (qseq m)))‖
        ≤ ‖U.inv‖ * ‖Ep ((H - (j : ℂ) • 1) (qseq m))‖ :=
          U.inv.le_opNorm _
      _ ≤ ‖U.inv‖ * (‖Ep‖ * ‖(H - (j : ℂ) • 1) (qseq m)‖) :=
          mul_le_mul_of_nonneg_left (Ep.le_opNorm _) (norm_nonneg _)
      _ ≤ (‖U.inv‖ * ‖Ep‖) * ((1 : ℝ) / (m + 1 : ℕ)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hq_lt m).le (norm_nonneg _)) (norm_nonneg _)
  -- Lift `qseq m = ⟨u_m, w_m⟩` to bounded representatives `ũ_m, wTld_m ∈ M` with `‖ũ_m‖, ‖wTld_m‖ ≤ 2`!
  have hlift_rep : ∀ m : ℕ, ∃ u w : M,
      (⟨Submodule.Quotient.mk u⟩ : Q) = (qseq m).re ∧ (⟨Submodule.Quotient.mk w⟩ : Q) = (qseq m).im ∧
      ‖u‖ ≤ 2 ∧ ‖w‖ ≤ 2 := fun m => by
    have hre_le : ‖(qseq m).re.val‖ ≤ 1 := (TaylorComplex.norm_re_le (qseq m)).trans_eq (hq1 m)
    have him_le : ‖(qseq m).im.val‖ ≤ 1 := (TaylorComplex.norm_im_le (qseq m)).trans_eq (hq1 m)
    obtain ⟨u, hu1, hu2⟩ := quot_exists_norm_lt (qseq m).re.val (by linarith : ‖(qseq m).re.val‖ < 2)
    obtain ⟨w, hw1, hw2⟩ := quot_exists_norm_lt (qseq m).im.val (by linarith : ‖(qseq m).im.val‖ < 2)
    exact ⟨u, w, NormedWrap.ext hu1, NormedWrap.ext hw1, hu2.le, hw2.le⟩
  choose useq wseq hu_mk hw_mk hu_le hw_le using hlift_rep
  -- Build `z₀ = ⟨uHat, wHat⟩ ∈ TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲)`!
  let uHat : BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲 :=
    BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun m => (useq m).1) ⟨2, by norm_num, hu_le⟩
  let wHat : BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲 :=
    BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun m => (wseq m).1) ⟨2, by norm_num, hw_le⟩
  have huHat_h₂ : uHat ∈ h₂ := subset_closure ⟨fun m => (useq m).1, ⟨2, by norm_num, hu_le⟩,
    fun m => hM_le (useq m).2, rfl⟩
  have hwHat_h₂ : wHat ∈ h₂ := subset_closure ⟨fun m => (wseq m).1, ⟨2, by norm_num, hw_le⟩,
    fun m => hM_le (wseq m).2, rfl⟩
  let z₀ : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) := ⟨uHat, wHat⟩
  -- Check `z₀ ∉ s₂_ℂ` using the uniform lower bound `c * ‖S‖ * ‖y‖ ≤ ‖S y‖`!
  have hz₀_not_s₂ : ¬ (z₀.re ∈ s₂ ∧ z₀.im ∈ s₂) := by
    rintro ⟨hu_s, hw_s⟩
    have hdecomp_s₂ : ∀ A ∈ s₂, ∃ x : Y →L[ℝ] Y, x ∈ s ∧
        A = BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun _ => x) ⟨‖x‖, norm_nonneg x, fun _ => le_rfl⟩ := by
      intro A hA
      rw [Submodule.mem_span_insert] at hA; simp_rw [Submodule.mem_span_insert, Submodule.mem_span_singleton] at hA
      rcases hA with ⟨a₁, _, ⟨a₂, _, ⟨a₃, rfl⟩, rfl⟩, rfl⟩
      refine ⟨a₁ • e₁ + a₂ • e₂ + a₃ • e₃,
        Submodule.add_mem s (Submodule.add_mem s (Submodule.smul_mem s a₁ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem s a₂ (Submodule.subset_span (by simp))))
          (Submodule.smul_mem s a₃ (Submodule.subset_span (by simp))), ?_⟩
      simp only [eHat₁, eHat₂, eHat₃]
      rw [← BanachUltrapower.ultraCLM_smul, ← BanachUltrapower.ultraCLM_smul,
        ← BanachUltrapower.ultraCLM_smul, ← BanachUltrapower.ultraCLM_add,
        ← BanachUltrapower.ultraCLM_add]
      congr 1; funext m; abel
    obtain ⟨xu, hxu_s, hxu_eq⟩ := hdecomp_s₂ uHat hu_s
    obtain ⟨xw, hxw_s, hxw_eq⟩ := hdecomp_s₂ wHat hw_s
    -- Fix a unit vector `y₀ ∈ S_Y`: `c * ‖(useq m).1 - xu‖ ≤ ‖((useq m).1 - xu) y₀‖ → 0` along `𝒲`!
    have hntY : Nontrivial Y := by
      by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
      exact he₁0 (by ext y; exact Subsingleton.elim _ _)
    obtain ⟨y1, hy1⟩ := exists_ne (0 : Y)
    let y₀ : Y := ‖y1‖⁻¹ • y1
    have hy₀1 : ‖y₀‖ = 1 := by
      have hp : 0 < ‖y1‖ := norm_pos_iff.mpr hy1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
    have hs_le_h : ∀ x ∈ s, x ∈ h := fun x hx =>
      (Submodule.span_le.mpr (by rintro a (rfl | rfl | rfl) <;> assumption) : s ≤ bbdLieSubmodule hh) hx
    have hzero_tend : ∀ (seq : ℕ → M) (hb : ∃ C, 0 ≤ C ∧ ∀ m, ‖(seq m).1‖ ≤ C) (x : Y →L[ℝ] Y),
        x ∈ s →
        BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun m => (seq m).1) hb =
          BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun _ => x) ⟨‖x‖, norm_nonneg x, fun _ => le_rfl⟩ →
        Tendsto (fun m => ‖(seq m).1 - x‖) (𝒲 : Filter ℕ) (nhds 0) := by
      intro seq hb x hx heq
      obtain ⟨Cseq, hCseq, hseq_le⟩ := hb
      have hb' : ∃ C, 0 ≤ C ∧ ∀ m, ‖(seq m).1‖ ≤ C := ⟨Cseq, hCseq, hseq_le⟩
      have hdiff0 : (BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun m => (seq m).1) hb' -
          BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun _ => x) ⟨‖x‖, norm_nonneg x, fun _ => le_rfl⟩)
          (BanachUltrapower.diagEmbed Y 𝒲 y₀) = 0 := by rw [heq, sub_self]; rfl
      rw [← BanachUltrapower.ultraCLM_sub] at hdiff0
      have hbdd_y : ∃ M : ℝ, 0 ≤ M ∧ ∀ m, ‖((seq m).1 - x) y₀‖ ≤ M :=
        ⟨(Cseq + ‖x‖) * ‖y₀‖, by positivity, fun m =>
          (((seq m).1 - x).le_opNorm y₀).trans
            (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hseq_le m) le_rfl)) (norm_nonneg _))⟩
      have ht := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒲) ⟨fun m => ((seq m).1 - x) y₀, hbdd_y⟩
      rw [show ‖BanachUltrapower.mk (𝒰 := 𝒲) ⟨fun m => ((seq m).1 - x) y₀, hbdd_y⟩‖ = 0 by
        rw [show BanachUltrapower.mk (𝒰 := 𝒲) ⟨fun m => ((seq m).1 - x) y₀, hbdd_y⟩ = 0 from hdiff0, norm_zero]] at ht
      have hbound : ∀ m, ‖(seq m).1 - x‖ ≤ c⁻¹ * ‖((seq m).1 - x) y₀‖ := fun m => by
        have hmem_h : (seq m).1 - x ∈ h := by
          have : (seq m).1 - x = (seq m).1 + (-1 : ℝ) • x := by rw [sub_eq_add_neg, neg_one_smul]
          rw [this]; exact hh.2.2.1 _ (hM_le (seq m).2) _ (hh.2.2.2.1 (-1) x (hs_le_h x hx))
        have h1 := hlow _ hmem_h y₀
        rw [hy₀1, mul_one] at h1
        rw [← mul_le_mul_iff_right₀ hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
        exact h1
      exact squeeze_zero (fun _ => norm_nonneg _) hbound (by simpa using ht.const_mul c⁻¹)
    have htu := hzero_tend useq ⟨2, by norm_num, hu_le⟩ xu hxu_s hxu_eq
    have htw := hzero_tend wseq ⟨2, by norm_num, hw_le⟩ xw hxw_s hxw_eq
    have hq_le : ∀ m, ‖qseq m‖ ≤ ‖(useq m).1 - xu‖ + ‖(wseq m).1 - xw‖ := fun m => by
      have hre : ‖(qseq m).re‖ ≤ ‖(useq m).1 - xu‖ := by
        rw [← hu_mk m, NormedWrap.norm_def]
        have hxuM : xu ∈ M := (Submodule.span_le.mpr (by
          rintro a (rfl | rfl | rfl); exact hM_su2.1; exact hM_su2.2.1; exact hM_su2.2.2) : s ≤ M) hxu_s
        let du : M := ⟨(useq m).1 - xu, M.sub_mem (useq m).2 hxuM⟩
        have hmk_eq : (Submodule.Quotient.mk (useq m) : Q0) = Submodule.Quotient.mk du := by
          rw [Submodule.Quotient.eq, hsM_mem]
          change ((useq m - du : M) : Y →L[ℝ] Y) ∈ s
          rw [Submodule.coe_sub]
          show (useq m).1 - ((useq m).1 - xu) ∈ s
          simpa [sub_sub_cancel] using hxu_s
        rw [hmk_eq]
        exact Submodule.Quotient.norm_mk_le sM du
      have him : ‖(qseq m).im‖ ≤ ‖(wseq m).1 - xw‖ := by
        rw [← hw_mk m, NormedWrap.norm_def]
        have hxwM : xw ∈ M := (Submodule.span_le.mpr (by
          rintro a (rfl | rfl | rfl); exact hM_su2.1; exact hM_su2.2.1; exact hM_su2.2.2) : s ≤ M) hxw_s
        let dw : M := ⟨(wseq m).1 - xw, M.sub_mem (wseq m).2 hxwM⟩
        have hmk_eq : (Submodule.Quotient.mk (wseq m) : Q0) = Submodule.Quotient.mk dw := by
          rw [Submodule.Quotient.eq, hsM_mem]
          change ((wseq m - dw : M) : Y →L[ℝ] Y) ∈ s
          rw [Submodule.coe_sub]
          show (wseq m).1 - ((wseq m).1 - xw) ∈ s
          simpa [sub_sub_cancel] using hxw_s
        rw [hmk_eq]
        exact Submodule.Quotient.norm_mk_le sM dw
      exact (TaylorComplex.norm_le_re_add_im (qseq m)).trans (add_le_add hre him)
    have h1_tend : Tendsto (fun m => ‖qseq m‖) (𝒲 : Filter ℕ) (nhds (1 : ℝ)) := by
      simp_rw [hq1]; exact tendsto_const_nhds
    have h0_tend : Tendsto (fun m => ‖(useq m).1 - xu‖ + ‖(wseq m).1 - xw‖) (𝒲 : Filter ℕ) (nhds (0 : ℝ)) := by
      simpa using htu.add htw
    have h1_le_0 : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto h1_tend h0_tend (Eventually.of_forall hq_le)
    linarith
  -- Helper: any bounded sequence `seq : ℕ → M` whose quotient image `mk (seq m) → 0` in `Q`
  -- has `ultraCLM (fun m => (seq m).1) ∈ s₂` (by compactness of closed balls in 3-dim `s`)!
  have hquot_zero_to_s₂ : ∀ (seq : ℕ → M) (hb : ∃ C, 0 ≤ C ∧ ∀ m, ‖(seq m).1‖ ≤ C),
      Tendsto (fun m => ‖(⟨Submodule.Quotient.mk (seq m)⟩ : Q)‖) atTop (nhds 0) →
      BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun m => (seq m).1) hb ∈ s₂ := by
    intro seq hb htend
    obtain ⟨C, hC, hsb⟩ := hb
    have hpick : ∀ m : ℕ, ∃ p : Y →L[ℝ] Y, p ∈ s ∧
        ‖(seq m).1 - p‖ < ‖(⟨Submodule.Quotient.mk (seq m)⟩ : Q)‖ + (1 : ℝ) / (m + 1 : ℕ) := by
      intro m
      obtain ⟨w, hw_mk, hw_lt⟩ := quot_exists_norm_lt (Submodule.Quotient.mk (seq m) : Q0)
        (by linarith [show (0 : ℝ) < 1 / (m + 1 : ℕ) by positivity] :
          ‖(Submodule.Quotient.mk (seq m) : Q0)‖ < ‖(Submodule.Quotient.mk (seq m) : Q0)‖ + 1 / (m + 1 : ℕ))
      have hdiff_sM : seq m - w ∈ sM := by
        rw [← Submodule.Quotient.eq]; exact hw_mk.symm
      refine ⟨(seq m - w).1, (hsM_mem _).1 hdiff_sM, ?_⟩
      have heq : (seq m).1 - (seq m - w).1 = w.1 := by rw [Submodule.coe_sub]; abel
      rw [heq]; exact hw_lt
    choose pseq hp_s hp_lt using hpick
    have hp_bdd : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ m, ‖pseq m‖ ≤ C' := by
      refine ⟨2 * C + 1, by positivity, fun m => ?_⟩
      have h1 : ‖(⟨Submodule.Quotient.mk (seq m)⟩ : Q)‖ ≤ C := by
        rw [NormedWrap.norm_def]
        exact (Submodule.Quotient.norm_mk_le sM (seq m)).trans (hsb m)
      have h2 : (1 : ℝ) / (m + 1 : ℕ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos m
      have htri : ‖pseq m‖ ≤ ‖(seq m).1‖ + ‖(seq m).1 - pseq m‖ := by
        calc ‖pseq m‖ = ‖(seq m).1 - ((seq m).1 - pseq m)‖ := by congr 1; abel
          _ ≤ ‖(seq m).1‖ + ‖(seq m).1 - pseq m‖ := norm_sub_le _ _
      linarith [hsb m, hp_lt m]
    obtain ⟨B, hB_s, hB_eq⟩ := ultraCLM_eq_diag_of_finite_dim (s := s) 𝒲 pseq hp_bdd hp_s
    have hdiff0 : BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun m => (seq m).1) ⟨C, hC, hsb⟩ =
        BanachUltrapower.ultraCLM (𝒰 := 𝒲) pseq hp_bdd := by
      rw [← sub_eq_zero, ← norm_eq_zero]
      apply le_antisymm _ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add, ← BanachUltrapower.ultraCLM_sub]
      refine BanachUltrapower.norm_ultraCLM_le_of_eventually _ _ hε.le ?_
      have ht_sum : Tendsto (fun m => ‖(⟨Submodule.Quotient.mk (seq m)⟩ : Q)‖ + (1 : ℝ) / (m + 1 : ℕ))
          atTop (nhds 0) := by
        simpa using htend.add tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [(ht_sum.mono_left hyperfilter_le_atTop).eventually (Iio_mem_nhds hε)] with m hm
      exact (hp_lt m).le.trans hm.le
    rw [hdiff0, hB_eq]
    rw [Submodule.mem_span_insert] at hB_s; simp_rw [Submodule.mem_span_insert, Submodule.mem_span_singleton] at hB_s
    rcases hB_s with ⟨a₁, _, ⟨a₂, _, ⟨a₃, rfl⟩, rfl⟩, rfl⟩
    have heq_diag : BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun _ => a₁ • e₁ + (a₂ • e₂ + a₃ • e₃))
        ⟨‖a₁ • e₁ + (a₂ • e₂ + a₃ • e₃)‖, norm_nonneg _, fun _ => le_rfl⟩ =
        a₁ • eHat₁ + a₂ • eHat₂ + a₃ • eHat₃ := by
      simp only [eHat₁, eHat₂, eHat₃]
      rw [← BanachUltrapower.ultraCLM_smul, ← BanachUltrapower.ultraCLM_smul,
        ← BanachUltrapower.ultraCLM_smul, ← BanachUltrapower.ultraCLM_add,
        ← BanachUltrapower.ultraCLM_add]
      congr 1; funext m; abel
    rw [heq_diag]
    exact Submodule.add_mem s₂ (Submodule.add_mem s₂ (Submodule.smul_mem s₂ a₁ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem s₂ a₂ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem s₂ a₃ (Submodule.subset_span (by simp)))
  -- Deduce `(H_full - j) z₀ ∈ s₂_ℂ` and `Ep_full z₀ ∈ s₂_ℂ`!
  let H_f := Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₁)
  let Ep_f := Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₂) -
    TaylorComplex.complexifyCLM (adFullCLM eHat₃)
  let Em_f := Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₂) +
    TaylorComplex.complexifyCLM (adFullCLM eHat₃)
  have hHz₀_s₂ : ((H_f - (j : ℂ) • 1) z₀).re ∈ s₂ ∧ ((H_f - (j : ℂ) • 1) z₀).im ∈ s₂ := by
    constructor
    · -- Real part is `-opBracket eHat₁ wHat - j • uHat = ultraCLM (fun m => -(adM₁ (wseq m)) - j • useq m)`
      have hrepr : ((H_f - (j : ℂ) • 1) z₀).re =
          BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun m => (-(adM₁ (wseq m)) - j • useq m).1)
            ⟨2 * ‖e₁‖ * 2 + j * 2, by positivity, fun m => by
              change ‖-(opBracket e₁ (wseq m).1) - j • (useq m).1‖ ≤ _
              calc ‖-(opBracket e₁ (wseq m).1) - j • (useq m).1‖
                  ≤ ‖opBracket e₁ (wseq m).1‖ + ‖j • (useq m).1‖ := by
                    rw [← norm_neg (opBracket e₁ (wseq m).1)]; exact norm_sub_le _ _
                _ ≤ 2 * ‖e₁‖ * ‖(wseq m).1‖ + j * ‖(useq m).1‖ := by
                    refine add_le_add ?_ (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hj_pos])
                    calc ‖e₁ * (wseq m).1 - (wseq m).1 * e₁‖ ≤ ‖e₁ * (wseq m).1‖ + ‖(wseq m).1 * e₁‖ := norm_sub_le _ _
                      _ ≤ ‖e₁‖ * ‖(wseq m).1‖ + ‖(wseq m).1‖ * ‖e₁‖ :=
                          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
                      _ = 2 * ‖e₁‖ * ‖(wseq m).1‖ := by ring
                _ ≤ 2 * ‖e₁‖ * 2 + j * 2 :=
                    add_le_add (mul_le_mul_of_nonneg_left (hw_le m) (by positivity))
                      (mul_le_mul_of_nonneg_left (hu_le m) hj_pos.le)⟩ := by
        simp only [H_f, z₀, sub_apply, smul_apply, one_apply_eq_self,
          TaylorComplex.sub_re, TaylorComplex.smul_re, TaylorComplex.complexifyCLM_re,
          TaylorComplex.complexifyCLM_im, Complex.I_re, Complex.I_im, zero_smul, one_smul,
          zero_sub, Complex.ofReal_re, Complex.ofReal_im, sub_zero, adFullCLM_apply, opBracket]
        simp only [eHat₁, uHat, wHat]
        rw [← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_mul,
          ← BanachUltrapower.ultraCLM_sub, ← BanachUltrapower.ultraCLM_smul]
        rw [show -(BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun n => e₁ * (wseq n).1 - (wseq n).1 * e₁) _) =
            (-1 : ℝ) • BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun n => e₁ * (wseq n).1 - (wseq n).1 * e₁) _
            from (neg_one_smul ℝ _).symm]
        rw [← BanachUltrapower.ultraCLM_smul, ← BanachUltrapower.ultraCLM_sub]
        congr 1; funext m
        rw [Submodule.coe_sub, Submodule.coe_neg, Submodule.coe_smul]
        simp [adM₁, had_M, opBracket]
      rw [hrepr]
      refine hquot_zero_to_s₂ (fun m => -(adM₁ (wseq m)) - j • useq m) _ ?_
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hmk : (⟨Submodule.Quotient.mk (-(adM₁ (wseq m)) - j • useq m)⟩ : Q) =
          ((H - (j : ℂ) • 1) (qseq m)).re := by
        simp only [H, D₁ℂ, sub_apply, smul_apply, one_apply_eq_self, TaylorComplex.sub_re,
          TaylorComplex.smul_re, TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_smul, one_smul,
          zero_sub, sub_zero, ← hu_mk m, ← hw_mk m, hD₁_mk]
        apply NormedWrap.ext
        simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_neg, Submodule.Quotient.mk_smul]
        rfl
      rw [hmk]
      exact ((TaylorComplex.norm_re_le _).trans (hq_lt m).le).trans_eq (by push_cast; rfl)
    · -- Imag part is `opBracket eHat₁ uHat - j • wHat = ultraCLM (fun m => adM₁ (useq m) - j • wseq m)`
      have hrepr : ((H_f - (j : ℂ) • 1) z₀).im =
          BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun m => (adM₁ (useq m) - j • wseq m).1)
            ⟨2 * ‖e₁‖ * 2 + j * 2, by positivity, fun m => by
              change ‖opBracket e₁ (useq m).1 - j • (wseq m).1‖ ≤ _
              calc ‖opBracket e₁ (useq m).1 - j • (wseq m).1‖
                  ≤ ‖opBracket e₁ (useq m).1‖ + ‖j • (wseq m).1‖ := norm_sub_le _ _
                _ ≤ 2 * ‖e₁‖ * ‖(useq m).1‖ + j * ‖(wseq m).1‖ := by
                    refine add_le_add ?_ (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hj_pos])
                    calc ‖e₁ * (useq m).1 - (useq m).1 * e₁‖ ≤ ‖e₁ * (useq m).1‖ + ‖(useq m).1 * e₁‖ := norm_sub_le _ _
                      _ ≤ ‖e₁‖ * ‖(useq m).1‖ + ‖(useq m).1‖ * ‖e₁‖ :=
                          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
                      _ = 2 * ‖e₁‖ * ‖(useq m).1‖ := by ring
                _ ≤ 2 * ‖e₁‖ * 2 + j * 2 :=
                    add_le_add (mul_le_mul_of_nonneg_left (hu_le m) (by positivity))
                      (mul_le_mul_of_nonneg_left (hw_le m) hj_pos.le)⟩ := by
        simp only [H_f, z₀, sub_apply, smul_apply, one_apply_eq_self,
          TaylorComplex.sub_im, TaylorComplex.smul_im, TaylorComplex.complexifyCLM_re,
          TaylorComplex.complexifyCLM_im, Complex.I_re, Complex.I_im, zero_smul, one_smul,
          add_zero, Complex.ofReal_re, Complex.ofReal_im, zero_add, adFullCLM_apply, opBracket]
        simp only [eHat₁, uHat, wHat]
        rw [← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_mul,
          ← BanachUltrapower.ultraCLM_sub, ← BanachUltrapower.ultraCLM_smul,
          ← BanachUltrapower.ultraCLM_sub]
        congr 1
      rw [hrepr]
      refine hquot_zero_to_s₂ (fun m => adM₁ (useq m) - j • wseq m) _ ?_
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hmk : (⟨Submodule.Quotient.mk (adM₁ (useq m) - j • wseq m)⟩ : Q) =
          ((H - (j : ℂ) • 1) (qseq m)).im := by
        simp only [H, D₁ℂ, sub_apply, smul_apply, one_apply_eq_self, TaylorComplex.sub_im,
          TaylorComplex.smul_im, TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_smul, one_smul,
          zero_add, add_zero, ← hu_mk m, ← hw_mk m, hD₁_mk]
        apply NormedWrap.ext
        simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
        rfl
      rw [hmk]
      exact ((TaylorComplex.norm_im_le _).trans (hq_lt m).le).trans_eq (by push_cast; rfl)
  have hEpz₀_s₂ : (Ep_f z₀).re ∈ s₂ ∧ (Ep_f z₀).im ∈ s₂ := by
    constructor
    · have hrepr : (Ep_f z₀).re =
          BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun m => (-(adM₂ (wseq m)) - adM₃ (useq m)).1)
            ⟨2 * ‖e₂‖ * 2 + 2 * ‖e₃‖ * 2, by positivity, fun m => by
              change ‖-(opBracket e₂ (wseq m).1) - opBracket e₃ (useq m).1‖ ≤ _
              calc ‖-(opBracket e₂ (wseq m).1) - opBracket e₃ (useq m).1‖
                  ≤ ‖opBracket e₂ (wseq m).1‖ + ‖opBracket e₃ (useq m).1‖ := by
                    rw [← norm_neg (opBracket e₂ (wseq m).1)]; exact norm_sub_le _ _
                _ ≤ 2 * ‖e₂‖ * ‖(wseq m).1‖ + 2 * ‖e₃‖ * ‖(useq m).1‖ := by
                    refine add_le_add ?_ ?_
                    · calc ‖e₂ * (wseq m).1 - (wseq m).1 * e₂‖ ≤ ‖e₂ * (wseq m).1‖ + ‖(wseq m).1 * e₂‖ := norm_sub_le _ _
                        _ ≤ ‖e₂‖ * ‖(wseq m).1‖ + ‖(wseq m).1‖ * ‖e₂‖ :=
                            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
                        _ = 2 * ‖e₂‖ * ‖(wseq m).1‖ := by ring
                    · calc ‖e₃ * (useq m).1 - (useq m).1 * e₃‖ ≤ ‖e₃ * (useq m).1‖ + ‖(useq m).1 * e₃‖ := norm_sub_le _ _
                        _ ≤ ‖e₃‖ * ‖(useq m).1‖ + ‖(useq m).1‖ * ‖e₃‖ :=
                            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
                        _ = 2 * ‖e₃‖ * ‖(useq m).1‖ := by ring
                _ ≤ 2 * ‖e₂‖ * 2 + 2 * ‖e₃‖ * 2 :=
                    add_le_add (mul_le_mul_of_nonneg_left (hw_le m) (by positivity))
                      (mul_le_mul_of_nonneg_left (hu_le m) (by positivity))⟩ := by
        simp only [Ep_f, z₀, sub_apply, smul_apply, TaylorComplex.sub_re, TaylorComplex.smul_re,
          TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im, Complex.I_re,
          Complex.I_im, zero_smul, one_smul, zero_sub, adFullCLM_apply, opBracket]
        simp only [eHat₂, eHat₃, uHat, wHat]
        rw [← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_mul,
          ← BanachUltrapower.ultraCLM_sub, ← BanachUltrapower.ultraCLM_mul,
          ← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_sub]
        rw [show -(BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun n => e₂ * (wseq n).1 - (wseq n).1 * e₂) _) =
            (-1 : ℝ) • BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun n => e₂ * (wseq n).1 - (wseq n).1 * e₂) _
            from (neg_one_smul ℝ _).symm]
        rw [← BanachUltrapower.ultraCLM_smul, ← BanachUltrapower.ultraCLM_sub]
        congr 1; funext m
        rw [Submodule.coe_sub, Submodule.coe_neg]
        simp [adM₂, adM₃, had_M, opBracket]
      rw [hrepr]
      refine hquot_zero_to_s₂ (fun m => -(adM₂ (wseq m)) - adM₃ (useq m)) _ ?_
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hEp_q_zero
      have hmk : (⟨Submodule.Quotient.mk (-(adM₂ (wseq m)) - adM₃ (useq m))⟩ : Q) = (Ep (qseq m)).re := by
        simp only [Ep, D₂ℂ, D₃ℂ, sub_apply, smul_apply, TaylorComplex.sub_re, TaylorComplex.smul_re,
          TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im, Complex.I_re, Complex.I_im,
          zero_smul, one_smul, zero_sub, ← hu_mk m, ← hw_mk m, hD₂_mk, hD₃_mk]
        apply NormedWrap.ext
        simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_neg]
        rfl
      rw [hmk]; exact TaylorComplex.norm_re_le _
    · have hrepr : (Ep_f z₀).im =
          BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun m => (adM₂ (useq m) - adM₃ (wseq m)).1)
            ⟨2 * ‖e₂‖ * 2 + 2 * ‖e₃‖ * 2, by positivity, fun m => by
              change ‖opBracket e₂ (useq m).1 - opBracket e₃ (wseq m).1‖ ≤ _
              calc ‖opBracket e₂ (useq m).1 - opBracket e₃ (wseq m).1‖
                  ≤ ‖opBracket e₂ (useq m).1‖ + ‖opBracket e₃ (wseq m).1‖ := norm_sub_le _ _
                _ ≤ 2 * ‖e₂‖ * ‖(useq m).1‖ + 2 * ‖e₃‖ * ‖(wseq m).1‖ := by
                    refine add_le_add ?_ ?_
                    · calc ‖e₂ * (useq m).1 - (useq m).1 * e₂‖ ≤ ‖e₂ * (useq m).1‖ + ‖(useq m).1 * e₂‖ := norm_sub_le _ _
                        _ ≤ ‖e₂‖ * ‖(useq m).1‖ + ‖(useq m).1‖ * ‖e₂‖ :=
                            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
                        _ = 2 * ‖e₂‖ * ‖(useq m).1‖ := by ring
                    · calc ‖e₃ * (wseq m).1 - (wseq m).1 * e₃‖ ≤ ‖e₃ * (wseq m).1‖ + ‖(wseq m).1 * e₃‖ := norm_sub_le _ _
                        _ ≤ ‖e₃‖ * ‖(wseq m).1‖ + ‖(wseq m).1‖ * ‖e₃‖ :=
                            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
                        _ = 2 * ‖e₃‖ * ‖(wseq m).1‖ := by ring
                _ ≤ 2 * ‖e₂‖ * 2 + 2 * ‖e₃‖ * 2 :=
                    add_le_add (mul_le_mul_of_nonneg_left (hu_le m) (by positivity))
                      (mul_le_mul_of_nonneg_left (hw_le m) (by positivity))⟩ := by
        simp only [Ep_f, z₀, sub_apply, smul_apply, TaylorComplex.sub_im, TaylorComplex.smul_im,
          TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im, Complex.I_re,
          Complex.I_im, zero_smul, one_smul, add_zero, adFullCLM_apply, opBracket]
        simp only [eHat₂, eHat₃, uHat, wHat]
        rw [← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_mul,
          ← BanachUltrapower.ultraCLM_sub, ← BanachUltrapower.ultraCLM_mul,
          ← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_sub,
          ← BanachUltrapower.ultraCLM_sub]
        congr 1
      rw [hrepr]
      refine hquot_zero_to_s₂ (fun m => adM₂ (useq m) - adM₃ (wseq m)) _ ?_
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hEp_q_zero
      have hmk : (⟨Submodule.Quotient.mk (adM₂ (useq m) - adM₃ (wseq m))⟩ : Q) = (Ep (qseq m)).im := by
        simp only [Ep, D₂ℂ, D₃ℂ, sub_apply, smul_apply, TaylorComplex.sub_im, TaylorComplex.smul_im,
          TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im, Complex.I_re, Complex.I_im,
          zero_smul, one_smul, add_zero, ← hu_mk m, ← hw_mk m, hD₂_mk, hD₃_mk]
        apply NormedWrap.ext
        simp only [Submodule.Quotient.mk_sub]
        rfl
      rw [hmk]; exact TaylorComplex.norm_im_le _
  -- Define ladder `z k := Em_f ^ k z₀`, prove `sl_2` commutation relations mod `s₂_ℂ`!
  let z : ℕ → TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) := fun k => (Em_f ^ k) z₀
  have hz_step : ∀ k, z (k + 1) = Em_f (z k) := fun k => by
    simp only [z, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hz_mem_h₂ : ∀ k, (z k).re ∈ h₂ ∧ (z k).im ∈ h₂ := by
    intro k; induction k with
    | zero => exact ⟨huHat_h₂, hwHat_h₂⟩
    | succ k ih =>
        rw [hz_step k]
        refine ⟨?_, ?_⟩
        · simp only [Em_f, add_apply, smul_apply, TaylorComplex.add_re, TaylorComplex.smul_re,
            TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im, Complex.I_re,
            Complex.I_im, zero_smul, one_smul, zero_sub, adFullCLM_apply]
          have : -(opBracket eHat₂ (z k).im) + opBracket eHat₃ (z k).re =
              (-1 : ℝ) • opBracket eHat₂ (z k).im + opBracket eHat₃ (z k).re := by rw [neg_one_smul]
          rw [this]
          exact hh₂.2.2.1 _ (hh₂.2.2.2.1 (-1) _ (hh₂.2.2.2.2 eHat₂ heHat₂h _ ih.2))
            _ (hh₂.2.2.2.2 eHat₃ heHat₃h _ ih.1)
        · simp only [Em_f, add_apply, smul_apply, TaylorComplex.add_im, TaylorComplex.smul_im,
            TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im, Complex.I_re,
            Complex.I_im, zero_smul, one_smul, add_zero, adFullCLM_apply]
          exact hh₂.2.2.1 _ (hh₂.2.2.2.2 eHat₂ heHat₂h _ ih.1) _ (hh₂.2.2.2.2 eHat₃ heHat₃h _ ih.2)
  have hs₂_inv : ∀ (a : BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲),
      (a = eHat₁ ∨ a = eHat₂ ∨ a = eHat₃) → ∀ w ∈ s₂, opBracket a w ∈ s₂ := by
    have h13Hat : opBracket eHat₁ eHat₃ = -eHat₂ := by rw [opBracket_anticomm, h31Hat]
    have h21Hat : opBracket eHat₂ eHat₁ = -eHat₃ := by rw [opBracket_anticomm, h12Hat]
    have h32Hat : opBracket eHat₃ eHat₂ = -eHat₁ := by rw [opBracket_anticomm, h23Hat]
    intro a ha w hw
    refine Submodule.span_induction (p := fun x _ => opBracket a x ∈ s₂) ?_ ?_ ?_ ?_ hw
    · intro x hx
      have hx' : x = eHat₁ ∨ x = eHat₂ ∨ x = eHat₃ := by simpa using hx
      have h1s : eHat₁ ∈ s₂ := Submodule.subset_span (by simp)
      have h2s : eHat₂ ∈ s₂ := Submodule.subset_span (by simp)
      have h3s : eHat₃ ∈ s₂ := Submodule.subset_span (by simp)
      have hself : ∀ b : BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲, opBracket b b = 0 := fun b => sub_self _
      rcases ha with ha | ha | ha <;> rcases hx' with hx' | hx' | hx' <;> rw [ha, hx'] <;>
        first
        | (rw [hself]; exact s₂.zero_mem)
        | (rw [h12Hat]; exact h3s) | (rw [h23Hat]; exact h1s) | (rw [h31Hat]; exact h2s)
        | (rw [h13Hat]; exact s₂.neg_mem h2s) | (rw [h21Hat]; exact s₂.neg_mem h3s)
        | (rw [h32Hat]; exact s₂.neg_mem h1s)
    · simp [opBracket]
    · intro x y _ _ hx hy
      have : opBracket a (x + y) = opBracket a x + opBracket a y := by
        simp [opBracket, mul_add, add_mul]; abel
      rw [this]; exact Submodule.add_mem s₂ hx hy
    · intro r x _ hx
      have : opBracket a (r • x) = r • opBracket a x := by
        simp [opBracket, smul_sub]
      rw [this]; exact Submodule.smul_mem s₂ r hx
  have hs₂C_closed_ops : ∀ w : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲),
      (w.re ∈ s₂ ∧ w.im ∈ s₂) →
      ((H_f w).re ∈ s₂ ∧ (H_f w).im ∈ s₂) ∧
      ((Ep_f w).re ∈ s₂ ∧ (Ep_f w).im ∈ s₂) ∧
      ((Em_f w).re ∈ s₂ ∧ (Em_f w).im ∈ s₂) := by
    intro w ⟨hre, him⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [H_f, smul_apply, TaylorComplex.smul_re, TaylorComplex.complexifyCLM_re,
        TaylorComplex.complexifyCLM_im, Complex.I_re, Complex.I_im, zero_smul, one_smul,
        zero_sub, adFullCLM_apply]
      exact Submodule.neg_mem s₂ (hs₂_inv eHat₁ (Or.inl rfl) _ him)
    · simp only [H_f, smul_apply, TaylorComplex.smul_im, TaylorComplex.complexifyCLM_re,
        TaylorComplex.complexifyCLM_im, Complex.I_re, Complex.I_im, zero_smul, one_smul,
        add_zero, adFullCLM_apply]
      exact hs₂_inv eHat₁ (Or.inl rfl) _ hre
    · simp only [Ep_f, sub_apply, smul_apply, TaylorComplex.sub_re, TaylorComplex.smul_re,
        TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im, Complex.I_re,
        Complex.I_im, zero_smul, one_smul, zero_sub, adFullCLM_apply]
      exact Submodule.sub_mem s₂ (Submodule.neg_mem s₂ (hs₂_inv eHat₂ (Or.inr (Or.inl rfl)) _ him))
        (hs₂_inv eHat₃ (Or.inr (Or.inr rfl)) _ hre)
    · simp only [Ep_f, sub_apply, smul_apply, TaylorComplex.sub_im, TaylorComplex.smul_im,
        TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im, Complex.I_re,
        Complex.I_im, zero_smul, one_smul, add_zero, adFullCLM_apply]
      exact Submodule.sub_mem s₂ (hs₂_inv eHat₂ (Or.inr (Or.inl rfl)) _ hre)
        (hs₂_inv eHat₃ (Or.inr (Or.inr rfl)) _ him)
    · simp only [Em_f, add_apply, smul_apply, TaylorComplex.add_re, TaylorComplex.smul_re,
        TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im, Complex.I_re,
        Complex.I_im, zero_smul, one_smul, zero_sub, adFullCLM_apply]
      exact Submodule.add_mem s₂ (Submodule.neg_mem s₂ (hs₂_inv eHat₂ (Or.inr (Or.inl rfl)) _ him))
        (hs₂_inv eHat₃ (Or.inr (Or.inr rfl)) _ hre)
    · simp only [Em_f, add_apply, smul_apply, TaylorComplex.add_im, TaylorComplex.smul_im,
        TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im, Complex.I_re,
        Complex.I_im, zero_smul, one_smul, add_zero, adFullCLM_apply]
      exact Submodule.add_mem s₂ (hs₂_inv eHat₂ (Or.inr (Or.inl rfl)) _ hre)
        (hs₂_inv eHat₃ (Or.inr (Or.inr rfl)) _ him)
  -- Exact operator commutators `[H_f, Em_f] = -Em_f` and `[Ep_f, Em_f] = 2 • H_f`!
  have h13Hat : opBracket eHat₁ eHat₃ = -eHat₂ := by rw [opBracket_anticomm, h31Hat]
  have h32Hat : opBracket eHat₃ eHat₂ = -eHat₁ := by rw [opBracket_anticomm, h23Hat]
  have hbr_add : ∀ a b c : BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲,
      opBracket a (b + c) = opBracket a b + opBracket a c := fun a b c => by
    simp only [opBracket, mul_add, add_mul]; abel
  have hbr_sub : ∀ a b c : BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲,
      opBracket a (b - c) = opBracket a b - opBracket a c := fun a b c => by
    simp only [opBracket, mul_sub, sub_mul]; abel
  have hbr_neg : ∀ a b : BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲,
      opBracket a (-b) = -opBracket a b := fun a b => by
    simp only [opBracket, mul_neg, neg_mul]; abel
  have hHEm_f : ∀ w, H_f (Em_f w) - Em_f (H_f w) = -Em_f w := fun w => by
    have h1 : ∀ a, opBracket eHat₁ (opBracket eHat₂ a) - opBracket eHat₂ (opBracket eHat₁ a) = opBracket eHat₃ a := fun a => by
      rw [opBracket_jacobi, h12Hat, add_sub_cancel_right]
    have h2 : ∀ a, opBracket eHat₁ (opBracket eHat₃ a) - opBracket eHat₃ (opBracket eHat₁ a) = -opBracket eHat₂ a := fun a => by
      rw [opBracket_jacobi, h13Hat]; simp [opBracket, neg_mul, mul_neg]; abel
    apply TaylorComplex.ext
    · simp only [H_f, Em_f, add_apply, smul_apply, TaylorComplex.sub_re,
        TaylorComplex.add_re, TaylorComplex.add_im, TaylorComplex.neg_re,
        TaylorComplex.smul_re, TaylorComplex.smul_im,
        TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im, Complex.I_re, Complex.I_im,
        zero_smul, one_smul, zero_sub, add_zero, adFullCLM_apply, hbr_add, hbr_neg]
      rw [eq_add_of_sub_eq (h1 w.re), eq_add_of_sub_eq (h2 w.im)]; abel
    · simp only [H_f, Em_f, add_apply, smul_apply,
        TaylorComplex.sub_im, TaylorComplex.add_re, TaylorComplex.add_im,
        TaylorComplex.neg_im, TaylorComplex.smul_re, TaylorComplex.smul_im,
        TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im, Complex.I_re, Complex.I_im,
        zero_smul, one_smul, zero_sub, add_zero, adFullCLM_apply, hbr_add, hbr_neg]
      rw [eq_add_of_sub_eq (h1 w.im), eq_add_of_sub_eq (h2 w.re)]; abel
  have hEpEm_f : ∀ w, Ep_f (Em_f w) - Em_f (Ep_f w) = (2 : ℂ) • H_f w := fun w => by
    have h23a : ∀ a, opBracket eHat₂ (opBracket eHat₃ a) - opBracket eHat₃ (opBracket eHat₂ a) = opBracket eHat₁ a := fun a => by
      rw [opBracket_jacobi, h23Hat, add_sub_cancel_right]
    apply TaylorComplex.ext
    · simp only [H_f, Ep_f, Em_f, sub_apply, add_apply, smul_apply, TaylorComplex.sub_re,
        TaylorComplex.sub_im, TaylorComplex.add_re, TaylorComplex.add_im, TaylorComplex.smul_re,
        TaylorComplex.smul_im, TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im,
        Complex.I_re, Complex.I_im, zero_smul, one_smul,
        zero_sub, add_zero, adFullCLM_apply, hbr_add, hbr_sub, hbr_neg, two_smul]
      rw [eq_add_of_sub_eq (h23a w.im)]; abel
    · simp only [H_f, Ep_f, Em_f, sub_apply, add_apply, smul_apply, TaylorComplex.sub_re,
        TaylorComplex.sub_im, TaylorComplex.add_re, TaylorComplex.add_im, TaylorComplex.smul_re,
        TaylorComplex.smul_im, TaylorComplex.complexifyCLM_re, TaylorComplex.complexifyCLM_im,
        Complex.I_re, Complex.I_im, zero_smul, one_smul,
        zero_sub, add_zero, adFullCLM_apply, hbr_add, hbr_sub, hbr_neg, two_smul]
      rw [eq_add_of_sub_eq (h23a w.re)]; abel
  -- Induction: `H_f (z k) - (j - k) • z k ∈ s₂_ℂ` and `Ep_f (z (k+1)) - (k+1)(2j - k) • z k ∈ s₂_ℂ`!
  have hs₂C_add : ∀ {a b : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲)},
      (a.re ∈ s₂ ∧ a.im ∈ s₂) → (b.re ∈ s₂ ∧ b.im ∈ s₂) → (a + b).re ∈ s₂ ∧ (a + b).im ∈ s₂ :=
    fun ha hb => ⟨Submodule.add_mem s₂ ha.1 hb.1, Submodule.add_mem s₂ ha.2 hb.2⟩
  have hs₂C_smul : ∀ (r : ℂ) {a : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲)},
      (a.re ∈ s₂ ∧ a.im ∈ s₂) → (r • a).re ∈ s₂ ∧ (r • a).im ∈ s₂ := fun r _ ha =>
    ⟨Submodule.sub_mem s₂ (Submodule.smul_mem s₂ r.re ha.1) (Submodule.smul_mem s₂ r.im ha.2),
     Submodule.add_mem s₂ (Submodule.smul_mem s₂ r.im ha.1) (Submodule.smul_mem s₂ r.re ha.2)⟩
  have hHz_k : ∀ k : ℕ, ((H_f - ((j - (k : ℝ) : ℝ) : ℂ) • 1) (z k)).re ∈ s₂ ∧
      ((H_f - ((j - (k : ℝ) : ℝ) : ℂ) • 1) (z k)).im ∈ s₂ := by
    intro k
    induction k with
    | zero => simpa [z] using hHz₀_s₂
    | succ k ih =>
        have hid : (H_f - ((j - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) • 1) (z (k + 1)) =
            Em_f ((H_f - ((j - (k : ℝ) : ℝ) : ℂ) • 1) (z k)) := by
          rw [hz_step k]
          simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]
          have h1 := hHEm_f (z k)
          have h2 : (((j - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) = ((j - (k : ℝ) : ℝ) : ℂ) - 1 := by
            push_cast; ring
          rw [h2, sub_smul, one_smul]
          -- `H_f (Em_f w) - ((j - k) Em_f w - Em_f w) = Em_f (H_f w) - (j - k) Em_f w`
          calc H_f (Em_f (z k)) - (((j - (k : ℝ) : ℝ) : ℂ) • Em_f (z k) - Em_f (z k))
              = (H_f (Em_f (z k)) + Em_f (z k)) - ((j - (k : ℝ) : ℝ) : ℂ) • Em_f (z k) := by abel
            _ = Em_f (H_f (z k)) - ((j - (k : ℝ) : ℝ) : ℂ) • Em_f (z k) := by
                  have : H_f (Em_f (z k)) + Em_f (z k) = Em_f (H_f (z k)) := by
                    have := congrArg (fun u => u + Em_f (H_f (z k)) + Em_f (z k)) h1
                    simpa using this
                  rw [this]
        rw [hid]
        exact (hs₂C_closed_ops _ ih).2.2
  have hEpz_k : ∀ k : ℕ, (Ep_f (z (k + 1)) - ((((k + 1 : ℕ) : ℝ) * (2 * j - (k : ℝ))) : ℂ) • z k).re ∈ s₂ ∧
      (Ep_f (z (k + 1)) - ((((k + 1 : ℕ) : ℝ) * (2 * j - (k : ℝ))) : ℂ) • z k).im ∈ s₂ := by
    intro k
    induction k with
    | zero =>
        have hid : Ep_f (z (0 + 1)) - ((((0 + 1 : ℕ) : ℝ) * (2 * j - ((0 : ℕ) : ℝ))) : ℂ) • z 0 =
            Em_f (Ep_f z₀) + (2 : ℂ) • ((H_f - (j : ℂ) • 1) z₀) := by
          rw [hz_step 0]
          have hcoef : ((((0 + 1 : ℕ) : ℝ) * (2 * j - ((0 : ℕ) : ℝ))) : ℂ) = (2 : ℂ) * (j : ℂ) := by
            push_cast; ring
          rw [hcoef]
          simp only [z, pow_zero, one_apply_eq_self, sub_apply, smul_apply, smul_sub, smul_smul]
          have h1 := hEpEm_f z₀
          calc Ep_f (Em_f z₀) - ((2 : ℂ) * (j : ℂ)) • z₀
              = (Ep_f (Em_f z₀) - Em_f (Ep_f z₀)) + Em_f (Ep_f z₀) - ((2 : ℂ) * (j : ℂ)) • z₀ := by abel
            _ = (2 : ℂ) • H_f z₀ + Em_f (Ep_f z₀) - ((2 : ℂ) * (j : ℂ)) • z₀ := by rw [h1]
            _ = _ := by abel
        rw [hid]
        exact hs₂C_add (hs₂C_closed_ops _ hEpz₀_s₂).2.2 (hs₂C_smul 2 hHz₀_s₂)
    | succ k ih =>
        have hid : Ep_f (z (k + 2)) - ((((k + 2 : ℕ) : ℝ) * (2 * j - ((k + 1 : ℕ) : ℝ))) : ℂ) • z (k + 1) =
            Em_f (Ep_f (z (k + 1)) - ((((k + 1 : ℕ) : ℝ) * (2 * j - (k : ℝ))) : ℂ) • z k) +
            (2 : ℂ) • ((H_f - ((j - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) • 1) (z (k + 1))) := by
          rw [hz_step (k + 1)]
          simp only [map_sub, map_smul, sub_apply, smul_apply, one_apply_eq_self,
            smul_sub, smul_smul, ← hz_step k]
          have h1 := hEpEm_f (z (k + 1))
          have hcoef : ((((k + 1 : ℕ) : ℝ) * (2 * j - (k : ℝ))) : ℂ) +
              (2 : ℂ) * ((j - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
              ((((k + 2 : ℕ) : ℝ) * (2 * j - ((k + 1 : ℕ) : ℝ))) : ℂ) := by
            push_cast; ring
          calc Ep_f (Em_f (z (k + 1))) -
                  ((((k + 2 : ℕ) : ℝ) * (2 * j - ((k + 1 : ℕ) : ℝ))) : ℂ) • z (k + 1)
              = (Ep_f (Em_f (z (k + 1))) - Em_f (Ep_f (z (k + 1)))) + Em_f (Ep_f (z (k + 1))) -
                  ((((k + 1 : ℕ) : ℝ) * (2 * j - (k : ℝ))) : ℂ) • z (k + 1) -
                  ((2 : ℂ) * ((j - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) • z (k + 1) := by
                    rw [← hcoef, add_smul]; abel
            _ = _ := by rw [h1]; abel
        rw [hid]
        exact hs₂C_add (hs₂C_closed_ops _ ih).2.2 (hs₂C_smul 2 (hHz_k (k + 1)))
  -- Wait: if `z k ∉ s₂_ℂ`, then `|j - k| ≤ ‖H_f‖`? Even easier: `j - k` is an eigenvalue of `H` on
  -- the quotient `Q₂ := h₂ / s₂`, so `|j - k| ≤ 2 * ‖eHat₁‖`! Hence `∃ m, z m ∉ s₂_ℂ ∧ z (m + 1) ∈ s₂_ℂ`!
  have hbound_k : ∀ k : ℕ, ¬ ((z k).re ∈ s₂ ∧ (z k).im ∈ s₂) → |j - (k : ℝ)| ≤ 2 * ‖eHat₁‖ := by
    intro k hnot
    -- On `Q₂ := (bbdLieSubmodule hh₂) ⧸ s₂M`, `[z k] ≠ 0` and `H_{Q₂} [z k] = (j - k) • [z k]`,
    -- with `‖H_{Q₂}‖ ≤ 2 * ‖eHat₁‖`!
    let hNAC_h2 : NormedAddCommGroup (bbdLieSubmodule hh₂) := inferInstance
    let : SeminormedAddCommGroup (bbdLieSubmodule hh₂) := hNAC_h2.toSeminormedAddCommGroup
    let hNS_h2 : NormedSpace ℝ (bbdLieSubmodule hh₂) := inferInstance
    let : Module ℝ (bbdLieSubmodule hh₂) := hNS_h2.toModule
    have : CompleteSpace (bbdLieSubmodule hh₂) := hh₂.1.completeSpace_coe
    let s₂M : Submodule ℝ (bbdLieSubmodule hh₂) :=
      Submodule.span ℝ ({⟨eHat₁, heHat₁h⟩, ⟨eHat₂, heHat₂h⟩, ⟨eHat₃, heHat₃h⟩} : Set (bbdLieSubmodule hh₂))
    have : Module.Finite ℝ s₂M := Module.Finite.span_of_finite ℝ (by simp)
    have : IsClosed (s₂M : Set (bbdLieSubmodule hh₂)) := Submodule.closed_of_finiteDimensional s₂M
    have hs₂M_mem : ∀ w : bbdLieSubmodule hh₂, w ∈ s₂M ↔ w.1 ∈ s₂ := fun w => by
      have hmap : Submodule.map (bbdLieSubmodule hh₂).subtype s₂M = s₂ := by
        rw [Submodule.map_span]; simp [s₂]
      constructor
      · intro hw; rw [← hmap]; exact ⟨w, hw, rfl⟩
      · intro hw; rw [← hmap] at hw; rcases hw with ⟨u, hu, heq⟩
        have : u = w := Subtype.ext heq; rwa [← this]
    let Q₂ := bbdLieSubmodule hh₂ ⧸ s₂M
    let hNAC_Q2 : NormedAddCommGroup Q₂ := inferInstance
    let : SeminormedAddCommGroup Q₂ := hNAC_Q2.toSeminormedAddCommGroup
    let hNS_Q2 : NormedSpace ℝ Q₂ := inferInstance
    let : Module ℝ Q₂ := hNS_Q2.toModule
    let D₁₂ : Q₂ →L[ℝ] Q₂ :=
      s₂M.liftQ (s₂M.mkQ.comp (adSubCLM hh₂ eHat₁ heHat₁h).toLinearMap) (fun w hw => by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, hs₂M_mem]
        exact hs₂_inv eHat₁ (Or.inl rfl) w.1 ((hs₂M_mem w).1 hw)) |>.mkContinuous (2 * ‖eHat₁‖) fun q => by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨w, rfl, hw_lt⟩ := quot_exists_norm_lt q
          (by linarith [show (0 : ℝ) < ε / (2 * ‖eHat₁‖ + 1) by positivity] :
            ‖q‖ < ‖q‖ + ε / (2 * ‖eHat₁‖ + 1))
        have h1 : ‖(Submodule.Quotient.mk (adSubCLM hh₂ eHat₁ heHat₁h w) : Q₂)‖ ≤ ‖adSubCLM hh₂ eHat₁ heHat₁h w‖ :=
          Submodule.Quotient.norm_mk_le s₂M _
        have h2 : ‖adSubCLM hh₂ eHat₁ heHat₁h w‖ ≤ 2 * ‖eHat₁‖ * ‖w‖ := by
          change ‖eHat₁ * w.1 - w.1 * eHat₁‖ ≤ 2 * ‖eHat₁‖ * ‖w.1‖
          calc ‖eHat₁ * w.1 - w.1 * eHat₁‖ ≤ ‖eHat₁ * w.1‖ + ‖w.1 * eHat₁‖ := norm_sub_le _ _
            _ ≤ ‖eHat₁‖ * ‖w.1‖ + ‖w.1‖ * ‖eHat₁‖ :=
                add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
            _ = 2 * ‖eHat₁‖ * ‖w.1‖ := by ring
        have h3 : (2 * ‖eHat₁‖) * (ε / (2 * ‖eHat₁‖ + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg eHat₁]
        change ‖(Submodule.Quotient.mk (adSubCLM hh₂ eHat₁ heHat₁h w) : Q₂)‖ ≤ _
        nlinarith [norm_nonneg eHat₁]
    have hD₁₂_norm : ‖D₁₂‖ ≤ 2 * ‖eHat₁‖ :=
      LinearMap.mkContinuous_norm_le _ (by positivity) _
    have hD₁₂_mk : ∀ u : bbdLieSubmodule hh₂,
        D₁₂ (Submodule.Quotient.mk u) = Submodule.Quotient.mk (adSubCLM hh₂ eHat₁ heHat₁h u) := fun _ => rfl
    let qu : Q₂ := Submodule.Quotient.mk ⟨(z k).re, (hz_mem_h₂ k).1⟩
    let qv : Q₂ := Submodule.Quotient.mk ⟨(z k).im, (hz_mem_h₂ k).2⟩
    have hpos : 0 < ‖qu‖ + ‖qv‖ := by
      by_contra hle
      push Not at hle
      have hu0 : ‖qu‖ = 0 := le_antisymm (by linarith [norm_nonneg qv]) (norm_nonneg qu)
      have hv0 : ‖qv‖ = 0 := le_antisymm (by linarith [norm_nonneg qu]) (norm_nonneg qv)
      have hqu0 : qu = 0 := norm_eq_zero.mp hu0
      have hqv0 : qv = 0 := norm_eq_zero.mp hv0
      rw [Submodule.Quotient.mk_eq_zero, hs₂M_mem] at hqu0 hqv0
      exact hnot ⟨hqu0, hqv0⟩
    have h1 := hHz_k k
    have heq_u : -(D₁₂ qv) = (j - (k : ℝ)) • qu := by
      apply sub_eq_zero.mp
      have hmk : -(D₁₂ qv) - (j - (k : ℝ)) • qu =
          Submodule.Quotient.mk (-(adSubCLM hh₂ eHat₁ heHat₁h ⟨(z k).im, (hz_mem_h₂ k).2⟩) -
            (j - (k : ℝ)) • ⟨(z k).re, (hz_mem_h₂ k).1⟩) := by
        simp only [qu, qv, hD₁₂_mk, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_neg,
          Submodule.Quotient.mk_smul]
      rw [hmk, Submodule.Quotient.mk_eq_zero, hs₂M_mem]
      simpa [H_f, adSubCLM] using h1.1
    have heq_v : D₁₂ qu = (j - (k : ℝ)) • qv := by
      apply sub_eq_zero.mp
      have hmk : D₁₂ qu - (j - (k : ℝ)) • qv =
          Submodule.Quotient.mk (adSubCLM hh₂ eHat₁ heHat₁h ⟨(z k).re, (hz_mem_h₂ k).1⟩ -
            (j - (k : ℝ)) • ⟨(z k).im, (hz_mem_h₂ k).2⟩) := by
        simp only [qu, qv, hD₁₂_mk, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
      rw [hmk, Submodule.Quotient.mk_eq_zero, hs₂M_mem]
      simpa [H_f, adSubCLM] using h1.2
    have hbu : |j - (k : ℝ)| * ‖qu‖ ≤ (2 * ‖eHat₁‖) * ‖qv‖ := by
      calc |j - (k : ℝ)| * ‖qu‖ = ‖(j - (k : ℝ)) • qu‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖-(D₁₂ qv)‖ := by rw [← heq_u]
        _ = ‖D₁₂ qv‖ := norm_neg _
        _ ≤ ‖D₁₂‖ * ‖qv‖ := D₁₂.le_opNorm qv
        _ ≤ (2 * ‖eHat₁‖) * ‖qv‖ := mul_le_mul_of_nonneg_right hD₁₂_norm (norm_nonneg qv)
    have hbv : |j - (k : ℝ)| * ‖qv‖ ≤ (2 * ‖eHat₁‖) * ‖qu‖ := by
      calc |j - (k : ℝ)| * ‖qv‖ = ‖(j - (k : ℝ)) • qv‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖D₁₂ qu‖ := by rw [← heq_v]
        _ ≤ ‖D₁₂‖ * ‖qu‖ := D₁₂.le_opNorm qu
        _ ≤ (2 * ‖eHat₁‖) * ‖qu‖ := mul_le_mul_of_nonneg_right hD₁₂_norm (norm_nonneg qu)
    have hsum : |j - (k : ℝ)| * (‖qu‖ + ‖qv‖) ≤ (2 * ‖eHat₁‖) * (‖qu‖ + ‖qv‖) := by linarith
    exact le_of_mul_le_mul_right hsum hpos
  -- Find the FIRST `m : ℕ` with `z (m + 1) ∈ s₂_ℂ` (`z m ∉ s₂_ℂ`)!
  have hex_vanish : ∃ k : ℕ, (z k).re ∈ s₂ ∧ (z k).im ∈ s₂ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (j + 2 * ‖eHat₁‖ + 1)
    refine ⟨N, ?_⟩
    by_contra hnot
    have hle := hbound_k N hnot
    have habs : (N : ℝ) - j ≤ |j - (N : ℝ)| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  classical
  let m₁ := Nat.find hex_vanish
  have hm₁_spec : (z m₁).re ∈ s₂ ∧ (z m₁).im ∈ s₂ := Nat.find_spec hex_vanish
  have hm₁_pos : 0 < m₁ := by
    by_contra h0
    have hm0 : m₁ = 0 := by omega
    rw [hm0] at hm₁_spec
    exact hz₀_not_s₂ hm₁_spec
  let m := m₁ - 1
  have hm_eq : m + 1 = m₁ := Nat.sub_add_cancel hm₁_pos
  have hm_not_all : ∀ k ≤ m, ¬ ((z k).re ∈ s₂ ∧ (z k).im ∈ s₂) := fun k hk =>
    Nat.find_min hex_vanish (by omega : k < Nat.find hex_vanish)
  -- `Ep_f (z (m + 1)) ∈ s₂_ℂ` forces `(m + 1) * (2 * j - m) = 0`, hence **`2 * j = m`**!
  have h2j_eq : 2 * j = (m : ℝ) := by
    have h1 := (hs₂C_closed_ops _ (hm_eq.symm ▸ hm₁_spec)).2.1
    have h2 := hEpz_k m
    have hdiff : ((((m + 1 : ℕ) : ℝ) * (2 * j - (m : ℝ))) : ℂ) • z m =
        Ep_f (z (m + 1)) - (Ep_f (z (m + 1)) - ((((m + 1 : ℕ) : ℝ) * (2 * j - (m : ℝ))) : ℂ) • z m) := by
      abel
    have hsmul_s₂ : (((((m + 1 : ℕ) : ℝ) * (2 * j - (m : ℝ))) : ℂ) • z m).re ∈ s₂ ∧
        (((((m + 1 : ℕ) : ℝ) * (2 * j - (m : ℝ))) : ℂ) • z m).im ∈ s₂ := by
      rw [hdiff]
      exact ⟨Submodule.sub_mem s₂ h1.1 h2.1, Submodule.sub_mem s₂ h1.2 h2.2⟩
    by_contra hne
    have hc_ne : ((m + 1 : ℕ) : ℝ) * (2 * j - (m : ℝ)) ≠ 0 :=
      mul_ne_zero (by positivity) (sub_ne_zero.mpr hne)
    have hinv := hs₂C_smul ((((m + 1 : ℕ) : ℝ) * (2 * j - (m : ℝ)) : ℝ) : ℂ)⁻¹ hsmul_s₂
    have hprod1 : ((((m + 1 : ℕ) : ℝ) * (2 * j - (m : ℝ)) : ℝ) : ℂ)⁻¹ *
        ((((m + 1 : ℕ) : ℝ) * (2 * j - (m : ℝ))) : ℂ) = 1 := by
      have hcast : ((((m + 1 : ℕ) : ℝ) * (2 * j - (m : ℝ))) : ℂ) =
          ((((m + 1 : ℕ) : ℝ) * (2 * j - (m : ℝ)) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc_ne)]
    rw [smul_smul, hprod1, one_smul] at hinv
    exact hm_not_all m le_rfl hinv
  -- `m` CANNOT be even! If `m = 2 * k`, then `j = k`, so `H_f (z k) ∈ s₂_ℂ` with `z k ∉ s₂_ℂ`,
  -- contradicting `mem_su2_span_of_bracket_e1_mem` on `h₂`!
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
    · exfalso
      have hjk : j = (k : ℝ) := by
        have hm_r : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : m = 2 * k)
        linarith
      have hzk_H := hHz_k k
      rw [hjk, sub_self, Complex.ofReal_zero, zero_smul, sub_zero] at hzk_H
      have hre_br : opBracket eHat₁ (z k).re ∈ s₂ := by simpa [H_f] using hzk_H.2
      have him_br : opBracket eHat₁ (z k).im ∈ s₂ := by
        have hneg : -(opBracket eHat₁ (z k).im) ∈ s₂ := by simpa [H_f] using hzk_H.1
        simpa using Submodule.neg_mem s₂ hneg
      have hre_s : (z k).re ∈ s₂ := mem_su2_span_of_bracket_e1_mem hh₂ hskew₂ hc hlow₂
        heHat₁h heHat₂h heHat₃h heHat₁0 h12Hat h23Hat h31Hat (hz_mem_h₂ k).1 hre_br
      have him_s : (z k).im ∈ s₂ := mem_su2_span_of_bracket_e1_mem hh₂ hskew₂ hc hlow₂
        heHat₁h heHat₂h heHat₃h heHat₁0 h12Hat h23Hat h31Hat (hz_mem_h₂ k).2 him_br
      exact hm_not_all k (by omega) ⟨hre_s, him_s⟩
    · exact hodd
  obtain ⟨n, hn_eq⟩ := hm_odd
  have hj_half : j = (n : ℝ) + 1 / 2 := by
    have hm_r : (m : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast hn_eq
    linarith
  have hz0 : z 0 = z₀ := by
    simp only [z, pow_zero, one_apply_eq_self]
  have hEpz0 : (Ep_f (z 0)).re ∈ s₂ ∧ (Ep_f (z 0)).im ∈ s₂ := by
    rw [hz0]; exact hEpz₀_s₂
  constructor
  · -- First part: `exp(2π ad e₁)` CANNOT fix all of `M` (else `exp(2π D₁) = 1` forces `e^{-2πi j} = 1`,
    -- contradicting `j = n + 1/2`!)
    intro hfix
    have hexpQ1 : NormedSpace.exp ((2 * Real.pi) • D₁) = 1 := by
      apply ContinuousLinearMap.ext; intro q
      rcases q with ⟨q0⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective sM q0
      rw [hexp_D₁_mk, one_apply_eq_self]
      apply NormedWrap.ext; dsimp only
      congr 1; apply Subtype.ext; dsimp only
      rw [hexp_adM₁_coe]
      exact hfix w.1 w.2
    -- Complexify: `NormedSpace.exp (((2 * Real.pi : ℝ) : ℂ) • D₁ℂ) = 1`, while
    -- `D₁ℂ = (-i) • H`, so on `qseq m` (`(H - j) qseq m → 0`), `exp((-2πi) • H) qseq m - e^{-2πi j} qseq m → 0`!
    have hexpC1 : NormedSpace.exp (((2 * Real.pi : ℝ) : ℂ) • D₁ℂ) = 1 := by
      rw [← TaylorComplex.complexifyCLM_smul, ← TaylorComplex.complexifyCLM_exp, hexpQ1,
        TaylorComplex.complexifyCLM_one]
    have hD1_H : (((2 * Real.pi : ℝ) : ℂ) • D₁ℂ) = (-(2 * Real.pi : ℝ) * Complex.I) • H := by
      simp only [H, smul_smul]
      congr 1
      calc ((2 * Real.pi : ℝ) : ℂ)
          = -((2 * Real.pi : ℝ) : ℂ) * (Complex.I * Complex.I) := by rw [Complex.I_mul_I]; ring
        _ = -((2 * Real.pi : ℝ) : ℂ) * Complex.I * Complex.I := by ring
    -- Apply `exp(a • (H - j)) - 1 = (H - j) * ...` to `qseq m`!
    let α : ℂ := -(2 * Real.pi : ℝ) * Complex.I
    have hcomm : Commute (α • H) ((-(α * (j : ℂ))) • (1 : TaylorComplex Q →L[ℂ] TaylorComplex Q)) :=
      (Commute.one_right _).smul_right _
    have hexp_shift : NormedSpace.exp (α • (H - (j : ℂ) • 1)) =
        Complex.exp (-(α * (j : ℂ))) • (1 : TaylorComplex Q →L[ℂ] TaylorComplex Q) := by
      have hsplit : α • (H - (j : ℂ) • 1) = α • H + (-(α * (j : ℂ))) • 1 := by
        rw [smul_sub, sub_eq_add_neg]
        congr 1
        rw [smul_smul, neg_smul]
      rw [hsplit, exp_add_of_commute_alg (𝕂 := ℂ) hcomm, ← hD1_H, hexpC1, one_mul]
      -- `exp(c • 1) = Complex.exp c • 1`
      have h1 : NormedSpace.exp ((-(α * (j : ℂ))) • (1 : TaylorComplex Q →L[ℂ] TaylorComplex Q)) =
          ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • ((-(α * (j : ℂ))) • (1 : TaylorComplex Q →L[ℂ] TaylorComplex Q)) ^ k) :=
        BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) _
      rw [h1]
      have h2 : ∀ k : ℕ, (k.factorial : ℂ)⁻¹ • ((-(α * (j : ℂ))) • (1 : TaylorComplex Q →L[ℂ] TaylorComplex Q)) ^ k =
          ((k.factorial : ℂ)⁻¹ * (-(α * (j : ℂ))) ^ k) • (1 : TaylorComplex Q →L[ℂ] TaylorComplex Q) := fun k => by
        rw [smul_pow, one_pow, smul_smul]
      simp_rw [h2]
      have hsumm : Summable (fun k : ℕ => (k.factorial : ℂ)⁻¹ * (-(α * (j : ℂ))) ^ k) :=
        Summable.of_norm_bounded (g := fun k : ℕ => ‖-(α * (j : ℂ))‖ ^ k / (k.factorial : ℝ))
          (Real.summable_pow_div_factorial _) fun k => by
            rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, div_eq_inv_mul]
      have hs := hsumm.hasSum.smul_const (1 : TaylorComplex Q →L[ℂ] TaylorComplex Q)
      have hcexp : (∑' k : ℕ, (k.factorial : ℂ)⁻¹ * (-(α * (j : ℂ))) ^ k) = Complex.exp (-(α * (j : ℂ))) := by
        rw [Complex.exp_eq_exp_ℂ, BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ)]
        congr 1
      rw [hcexp] at hs
      exact hs.tsum_eq
    -- Meanwhile `Complex.exp (-(α * j)) = Complex.exp (2πi * (n + 1/2)) = -1`, so `exp(α (H - j)) = -1`!
    have hexp_val : Complex.exp (-(α * (j : ℂ))) = -1 := by
      have harg : -(α * (j : ℂ)) = ((2 * n + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
        simp only [α, hj_half]; push_cast; ring
      rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I, pow_succ, pow_mul]
      norm_num
    rw [hexp_val, neg_one_smul] at hexp_shift
    -- Yet `‖(exp(α • (H - j)) - 1) (qseq m)‖ ≤ C * ‖(H - j) (qseq m)‖ → 0`, contradicting `‖(-1 - 1) (qseq m)‖ = 2`!
    have hQ_bound : ∀ m, (2 : ℝ) ≤ (‖α‖ * Real.exp (‖α‖ * ‖H - (j : ℂ) • 1‖)) * ‖(H - (j : ℂ) • 1) (qseq m)‖ := by
      intro m
      have h2 : ‖(NormedSpace.exp (α • (H - (j : ℂ) • 1)) - 1) (qseq m)‖ = 2 := by
        rw [hexp_shift]
        change ‖-qseq m - qseq m‖ = 2
        have : -qseq m - qseq m = (-2 : ℂ) • qseq m := by rw [neg_smul, two_smul]; abel
        rw [this, norm_smul, norm_neg, Complex.norm_ofNat]; norm_num [hq1 m]
      rw [← h2]
      -- Expand `exp(α T) - 1 = (∑_{k≥1} (k!)⁻¹ α^k T^{k-1}) * T` applied to `qseq m`!
      let T := H - (j : ℂ) • 1
      have hpow_le : ∀ k : ℕ, ‖(α • T) ^ k‖ ≤ (‖α‖ * ‖T‖) ^ k := fun k => by
        induction k with
        | zero => simpa only [pow_zero] using (ContinuousLinearMap.opNorm_le_bound (1 : _ →L[_] _) zero_le_one fun _ => by simp)
        | succ k ih =>
            rw [pow_succ, pow_succ]
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul ih (by rw [norm_smul]) (norm_nonneg _) (by positivity))
      have hsumm : Summable (fun k : ℕ => ((k + 1).factorial : ℂ)⁻¹ • (α • T) ^ (k + 1)) :=
        Summable.of_norm_bounded (g := fun k : ℕ => (‖α‖ * ‖T‖) ^ (k + 1) / ((k + 1).factorial : ℝ))
          ((Real.summable_pow_div_factorial _).comp_injective (add_left_injective 1)) fun k => by
            rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left (hpow_le (k + 1)) (by positivity)
      have hsub_sum : NormedSpace.exp (α • T) - 1 =
          ∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ • (α • T) ^ (k + 1) := by
        have hsumm0 : Summable (fun k : ℕ => (k.factorial : ℂ)⁻¹ • (α • T) ^ k) :=
          Summable.of_norm_bounded (g := fun k : ℕ => (‖α‖ * ‖T‖) ^ k / (k.factorial : ℝ))
            (Real.summable_pow_div_factorial _) fun k => by
              rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_left (hpow_le k) (by positivity)
        have h0 := hsumm0.hasSum
        rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) (α • T)] at h0
        have hsplit := (hasSum_nat_add_iff' 1).mpr h0
        simpa [Finset.sum_range_one] using hsplit.tsum_eq.symm
      have heval : (∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ • (α • T) ^ (k + 1)) (qseq m) =
          ∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹ • (α • T) ^ (k + 1)) (qseq m) :=
        (ContinuousLinearMap.apply ℂ _ (qseq m)).map_tsum hsumm
      rw [hsub_sum, heval]
      have hsumm_rhs : Summable (fun k : ℕ =>
          (‖α‖ * ((‖α‖ * ‖T‖) ^ k / (k.factorial : ℝ))) * ‖T (qseq m)‖) :=
        ((Real.summable_pow_div_factorial _).mul_left ‖α‖).mul_right ‖T (qseq m)‖
      have hterm_le : ∀ k : ℕ, ‖(((k + 1).factorial : ℂ)⁻¹ • (α • T) ^ (k + 1)) (qseq m)‖ ≤
          (‖α‖ * ((‖α‖ * ‖T‖) ^ k / (k.factorial : ℝ))) * ‖T (qseq m)‖ := fun k => by
        rw [smul_apply, pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply, norm_smul, norm_inv,
          Complex.norm_natCast]
        have hfac : ((k + 1).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))
        have h1 := ((α • T) ^ k).le_opNorm (α • T (qseq m))
        rw [norm_smul] at h1
        calc ((k + 1).factorial : ℝ)⁻¹ * ‖((α • T) ^ k) (α • T (qseq m))‖
            ≤ (k.factorial : ℝ)⁻¹ * ((‖α‖ * ‖T‖) ^ k * (‖α‖ * ‖T (qseq m)‖)) :=
              mul_le_mul hfac (h1.trans (mul_le_mul_of_nonneg_right (hpow_le k) (by positivity)))
                (norm_nonneg _) (by positivity)
          _ = ‖α‖ * ((‖α‖ * ‖T‖) ^ k / (k.factorial : ℝ)) * ‖T (qseq m)‖ := by ring
      have hsumm_pt_norm : Summable (fun k : ℕ =>
          ‖(((k + 1).factorial : ℂ)⁻¹ • (α • T) ^ (k + 1)) (qseq m)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsumm_rhs
      refine (norm_tsum_le_tsum_norm hsumm_pt_norm).trans ?_
      refine (Summable.tsum_le_tsum hterm_le hsumm_pt_norm hsumm_rhs).trans ?_
      rw [tsum_mul_right, tsum_mul_left, ← BanachUltrapower.real_exp_eq_tsum_div]
    have hcontra : (2 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
              (‖α‖ * Real.exp (‖α‖ * ‖H - (j : ℂ) • 1‖)))
        (Eventually.of_forall fun m => (hQ_bound m).trans
          (mul_le_mul_of_nonneg_left (hq_lt m).le (by positivity)))
    linarith
  · -- Second part: return `(n, z)` with all properties!
    refine ⟨n, z, hz_mem_h₂, fun k hk => hm_not_all k (by omega), ?_, ?_, hz_step,
      hEpz0.1, hEpz0.2, ?_⟩
    · have : 2 * n + 2 = m₁ := by omega
      rw [this]; exact hm₁_spec
    · intro k
      have h := hHz_k k
      have hcast : ((j - (k : ℝ) : ℝ) : ℂ) = (((n : ℝ) + 1 / 2 - (k : ℝ)) : ℂ) := by
        rw [hj_half]; push_cast; ring
      rwa [hcast] at h
    · intro k
      have h := hEpz_k k
      have hcast : ((((k + 1 : ℕ) : ℝ) * (2 * j - (k : ℝ))) : ℂ) =
          ((((k + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) - (k : ℝ))) : ℂ) := by
        rw [hj_half]; push_cast; ring
      rwa [hcast] at h

set_option maxHeartbeats 1000000 in
/-- Step 4b: In any bounded-below skew Lie subalgebra `h` containing a cyclic `su(2)` triple
`e₁, e₂, e₃`, there is NO element outside `s = span_ℝ {e₁, e₂, e₃}`! -/
theorem eq_su2_span_of_contains_su2
    (hSinclair : SinclairSpectralRadius.{u})
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {h : Set (Y →L[ℝ] Y)} (hh : IsNormClosedLieSubalgebra h)
    (hskew : ∀ S ∈ h, IsExpSkewHermitian S) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ S ∈ h, ∀ y : Y, c * ‖S‖ * ‖y‖ ≤ ‖S y‖)
    {e₁ e₂ e₃ : Y →L[ℝ] Y} (he₁h : e₁ ∈ h) (he₂h : e₂ ∈ h) (he₃h : e₃ ∈ h) (he₁0 : e₁ ≠ 0)
    (h12 : opBracket e₁ e₂ = e₃) (h23 : opBracket e₂ e₃ = e₁) (h31 : opBracket e₃ e₁ = e₂) :
    ∀ v ∈ h, v ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (Y →L[ℝ] Y)) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨v_out, hv_out_h, hv_out_not⟩ := hnot
  -- Apply `highest_weight_on_invariant_submodule` to `M = bbdLieSubmodule hh`!
  obtain ⟨_, n, z, hz_h₂, hz_not, hz_end, hHz, hz_step, hEp0_re, hEp0_im, hEp_step⟩ :=
    highest_weight_on_invariant_submodule hSinclair hh hskew hc hlow he₁h he₂h he₃h he₁0 h12 h23 h31
      (bbdLieSubmodule hh) hh.1 le_rfl ⟨he₁h, he₂h, he₃h⟩
      (fun w hw => ⟨hh.2.2.2.2 e₁ he₁h w hw, hh.2.2.2.2 e₂ he₂h w hw, hh.2.2.2.2 e₃ he₃h w hw⟩)
      ⟨v_out, hv_out_h, hv_out_not⟩
  let 𝒲 := Filter.hyperfilter ℕ
  let h₂ := ultraLieClosure h 𝒲
  have hh₂ := isNormClosedLieSubalgebra_ultraLieClosure hh 𝒲
  have hskew₂ := ultraLieClosure_isExpSkewHermitian hskew 𝒲
  have hlow₂ := ultraLieClosure_bounded_below hc.le hlow 𝒲
  let eHat₁ := BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun _ => e₁) ⟨‖e₁‖, norm_nonneg e₁, fun _ => le_rfl⟩
  let eHat₂ := BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun _ => e₂) ⟨‖e₂‖, norm_nonneg e₂, fun _ => le_rfl⟩
  let eHat₃ := BanachUltrapower.ultraCLM (𝒰 := 𝒲) (fun _ => e₃) ⟨‖e₃‖, norm_nonneg e₃, fun _ => le_rfl⟩
  have heHat₁h : eHat₁ ∈ h₂ := diag_mem_ultraLieClosure he₁h
  have heHat₂h : eHat₂ ∈ h₂ := diag_mem_ultraLieClosure he₂h
  have heHat₃h : eHat₃ ∈ h₂ := diag_mem_ultraLieClosure he₃h
  have heHat₁0 : eHat₁ ≠ 0 := by
    intro h0; apply he₁0; ext y
    have h1 : eHat₁ (BanachUltrapower.diagEmbed Y 𝒲 y) = 0 := by
      rw [h0, zero_apply]
    have h2 : eHat₁ (BanachUltrapower.diagEmbed Y 𝒲 y) =
        BanachUltrapower.diagEmbed Y 𝒲 (e₁ y) := rfl
    rw [zero_apply]
    exact (BanachUltrapower.diagEmbed Y 𝒲).injective (by rw [← h2, h1, map_zero])
  have h12Hat : opBracket eHat₁ eHat₂ = eHat₃ := by
    simp only [opBracket, eHat₁, eHat₂, eHat₃]
    rw [← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_mul,
      ← BanachUltrapower.ultraCLM_sub]
    congr 1; funext m; exact h12
  have h23Hat : opBracket eHat₂ eHat₃ = eHat₁ := by
    simp only [opBracket, eHat₁, eHat₂, eHat₃]
    rw [← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_mul,
      ← BanachUltrapower.ultraCLM_sub]
    congr 1; funext m; exact h23
  have h31Hat : opBracket eHat₃ eHat₁ = eHat₂ := by
    simp only [opBracket, eHat₁, eHat₂, eHat₃]
    rw [← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_mul,
      ← BanachUltrapower.ultraCLM_sub]
    congr 1; funext m; exact h31
  let s₂ := Submodule.span ℝ ({eHat₁, eHat₂, eHat₃} : Set (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲))
  -- Define `τ := conjCLM eHat₁ (2 * Real.pi)`.
  let τ := conjCLM eHat₁ (2 * Real.pi)
  have hτ_fix_su2 := conjCLM_two_pi_su2 h12Hat h23Hat h31Hat
  have hτ_fix_s₂ : ∀ w ∈ s₂, τ w = w := fun w hw => by
    refine Submodule.span_induction (p := fun x _ => τ x = x) ?_ ?_ ?_ ?_ hw
    · rintro x (rfl | rfl | rfl); exact hτ_fix_su2.1; exact hτ_fix_su2.2.1; exact hτ_fix_su2.2.2
    · exact map_zero τ
    · intro x y _ _ hx hy; rw [map_add, hx, hy]
    · intro r x _ hx; rw [map_smul, hx]
  have hτ_bracket : ∀ A B : BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲,
      opBracket (τ A) (τ B) = τ (opBracket A B) := by
    intro A B
    have hcancel : NormedSpace.exp ((-(2 * Real.pi)) • eHat₁) * NormedSpace.exp ((2 * Real.pi) • eHat₁) = 1 := by
      rw [← exp_add_of_commute_alg (𝕂 := ℝ) (((Commute.refl eHat₁).smul_left (-(2 * Real.pi))).smul_right (2 * Real.pi))]
      rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    simp only [τ, conjCLM_apply, opBracket, mul_sub, sub_mul]
    have h1 : (NormedSpace.exp ((2 * Real.pi) • eHat₁) * A * NormedSpace.exp ((-(2 * Real.pi)) • eHat₁)) *
        (NormedSpace.exp ((2 * Real.pi) • eHat₁) * B * NormedSpace.exp ((-(2 * Real.pi)) • eHat₁)) =
        NormedSpace.exp ((2 * Real.pi) • eHat₁) * (A * B) * NormedSpace.exp ((-(2 * Real.pi)) • eHat₁) := by
      calc _ = NormedSpace.exp ((2 * Real.pi) • eHat₁) * A *
              (NormedSpace.exp ((-(2 * Real.pi)) • eHat₁) * NormedSpace.exp ((2 * Real.pi) • eHat₁)) *
              B * NormedSpace.exp ((-(2 * Real.pi)) • eHat₁) := by simp only [mul_assoc]
        _ = _ := by rw [hcancel, mul_one]; simp only [mul_assoc]
    have h2 : (NormedSpace.exp ((2 * Real.pi) • eHat₁) * B * NormedSpace.exp ((-(2 * Real.pi)) • eHat₁)) *
        (NormedSpace.exp ((2 * Real.pi) • eHat₁) * A * NormedSpace.exp ((-(2 * Real.pi)) • eHat₁)) =
        NormedSpace.exp ((2 * Real.pi) • eHat₁) * (B * A) * NormedSpace.exp ((-(2 * Real.pi)) • eHat₁) := by
      calc _ = NormedSpace.exp ((2 * Real.pi) • eHat₁) * B *
              (NormedSpace.exp ((-(2 * Real.pi)) • eHat₁) * NormedSpace.exp ((2 * Real.pi) • eHat₁)) *
              A * NormedSpace.exp ((-(2 * Real.pi)) • eHat₁) := by simp only [mul_assoc]
        _ = _ := by rw [hcancel, mul_one]; simp only [mul_assoc]
    rw [h1, h2]
  have hτ_h₂ : ∀ w ∈ h₂, τ w ∈ h₂ := fun w hw =>
    conjCLM_mem_of_lieSubalgebra hh₂ heHat₁h hw (2 * Real.pi)
  -- Subclaim: `M_+ := {w ∈ h₂ | τ w = w}` EQUALS `s₂` (by `highest_weight_on_invariant_submodule`!)
  have hM_plus_eq_s₂ : ∀ w ∈ h₂, τ w = w → w ∈ s₂ := by
    intro w hw hτw
    by_contra hw_not
    let Mplus : Submodule ℝ (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) :=
      (bbdLieSubmodule hh₂) ⊓ LinearMap.ker (τ - 1 : _ →L[ℝ] _).toLinearMap
    have hMp_closed :
        IsClosed (Mplus : Set (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲)) :=
      hh₂.1.inter (τ - 1).isClosed_ker
    have hMp_le : Mplus ≤ bbdLieSubmodule hh₂ := inf_le_left
    have hMp_su2 : eHat₁ ∈ Mplus ∧ eHat₂ ∈ Mplus ∧ eHat₃ ∈ Mplus :=
      ⟨⟨heHat₁h, sub_eq_zero.mpr hτ_fix_su2.1⟩, ⟨heHat₂h, sub_eq_zero.mpr hτ_fix_su2.2.1⟩,
       ⟨heHat₃h, sub_eq_zero.mpr hτ_fix_su2.2.2⟩⟩
    have hMp_inv : ∀ u ∈ Mplus, opBracket eHat₁ u ∈ Mplus ∧ opBracket eHat₂ u ∈ Mplus ∧ opBracket eHat₃ u ∈ Mplus := by
      rintro u ⟨huh, huτ⟩
      have hu_fix : τ u = u := sub_eq_zero.mp huτ
      refine ⟨⟨hh₂.2.2.2.2 eHat₁ heHat₁h u huh, sub_eq_zero.mpr (by
          show τ (opBracket eHat₁ u) = opBracket eHat₁ u; rw [← hτ_bracket, hτ_fix_su2.1, hu_fix])⟩,
        ⟨hh₂.2.2.2.2 eHat₂ heHat₂h u huh, sub_eq_zero.mpr (by
          show τ (opBracket eHat₂ u) = opBracket eHat₂ u; rw [← hτ_bracket, hτ_fix_su2.2.1, hu_fix])⟩,
        ⟨hh₂.2.2.2.2 eHat₃ heHat₃h u huh, sub_eq_zero.mpr (by
          show τ (opBracket eHat₃ u) = opBracket eHat₃ u; rw [← hτ_bracket, hτ_fix_su2.2.2, hu_fix])⟩⟩
    have hno := (highest_weight_on_invariant_submodule hSinclair hh₂ hskew₂ hc hlow₂
      heHat₁h heHat₂h heHat₃h heHat₁0 h12Hat h23Hat h31Hat Mplus hMp_closed hMp_le hMp_su2 hMp_inv
      ⟨w, ⟨hw, sub_eq_zero.mpr hτw⟩, hw_not⟩).1
    exact hno (fun u hu => sub_eq_zero.mp hu.2)
  -- Project `z k` onto `(-1)`-eigenspace of `τ_ℂ`: `v k := (1/2 : ℂ) • (z k - τ_ℂ (z k))`!
  let τℂ := TaylorComplex.complexifyCLM τ
  let v : ℕ → TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) :=
    fun k => ((1 / 2 : ℝ) : ℂ) • (z k - τℂ (z k))
  have hhalf_re : ∀ w : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲),
      (((1 / 2 : ℝ) : ℂ) • w).re = (1 / 2 : ℝ) • w.re := fun w => by
    rw [TaylorComplex.smul_re, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
  have hhalf_im : ∀ w : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲),
      (((1 / 2 : ℝ) : ℂ) • w).im = (1 / 2 : ℝ) • w.im := fun w => by
    rw [TaylorComplex.smul_im, Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add]
  have hv_re : ∀ k, (v k).re = (1 / 2 : ℝ) • ((z k).re - τ (z k).re) := fun k =>
    hhalf_re (z k - τℂ (z k))
  have hv_im : ∀ k, (v k).im = (1 / 2 : ℝ) • ((z k).im - τ (z k).im) := fun k =>
    hhalf_im (z k - τℂ (z k))
  -- First show `τℂ (z k) + z k ∈ s₂_ℂ` (so `v k ≡ z k (mod s₂_ℂ)` and `τℂ (v k) = -v k`!).
  have hτℂ_zk : ∀ k : ℕ, (τℂ (z k) + z k).re ∈ s₂ ∧ (τℂ (z k) + z k).im ∈ s₂ := by
    intro k
    let H_f := Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₁)
    let lamk : ℝ := (n : ℝ) + 1 / 2 - (k : ℝ)
    -- `τℂ = NormedSpace.exp ((-(2 * π * I)) • H_f)`!
    let α : ℂ := -(2 * Real.pi : ℝ) * Complex.I
    have hτ_exp : τℂ = NormedSpace.exp (α • H_f) := by
      have h1 : α • H_f = TaylorComplex.complexifyCLM ((2 * Real.pi) • adFullCLM eHat₁) := by
        rw [TaylorComplex.complexifyCLM_smul]
        simp only [α, H_f, smul_smul]
        congr 1
        calc -((2 * Real.pi : ℝ) : ℂ) * Complex.I * Complex.I
            = -((2 * Real.pi : ℝ) : ℂ) * (Complex.I * Complex.I) := by ring
          _ = ((2 * Real.pi : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
      rw [h1, ← complexifyCLM_conjCLM]
    -- `exp(α H_f) = exp(α lamk) • exp(α (H_f - lamk)) = -exp(α (H_f - lamk))`!
    have hexp_lam : Complex.exp (α * (lamk : ℂ)) = -1 := by
      -- `α * lamk = -i * π * (2n + 1 - 2k)`
      have harg : α * (lamk : ℂ) = (((2 * n + 1 : ℤ) - 2 * (k : ℤ) : ℤ) : ℂ) * (-(Real.pi * Complex.I)) := by
        simp only [α, lamk]; push_cast; ring
      rw [harg, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
      have hodd_z : Odd ((2 * n + 1 : ℤ) - 2 * (k : ℤ)) := ⟨(n : ℤ) - (k : ℤ), by ring⟩
      have : (-1 : ℂ)⁻¹ = -1 := by norm_num
      rw [this, Odd.neg_one_zpow hodd_z]
    have hcomm : Commute (α • (H_f - (lamk : ℂ) • 1)) ((α * (lamk : ℂ)) •
        (1 : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) →L[ℂ]
          TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲))) :=
      (Commute.one_right _).smul_right _
    have hsplit : τℂ + 1 = -(NormedSpace.exp (α • (H_f - (lamk : ℂ) • 1)) - 1) := by
      rw [hτ_exp]
      have ha : α • H_f = α • (H_f - (lamk : ℂ) • 1) + (α * (lamk : ℂ)) • 1 := by
        simp only [smul_sub, smul_smul]; abel
      rw [ha, exp_add_of_commute_alg (𝕂 := ℂ) hcomm]
      have hexp1 : NormedSpace.exp ((α * (lamk : ℂ)) •
          (1 : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) →L[ℂ]
            TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲))) =
          (-1 : ℂ) • 1 := by
        rw [← hexp_lam]
        have h1 : NormedSpace.exp ((α * (lamk : ℂ)) •
            (1 : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) →L[ℂ]
              TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲))) =
            ∑' m : ℕ, ((m.factorial : ℂ)⁻¹ • ((α * (lamk : ℂ)) • (1 : _)) ^ m) :=
          BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) _
        rw [h1]
        have h2 : ∀ m : ℕ, (m.factorial : ℂ)⁻¹ • ((α * (lamk : ℂ)) • (1 : _)) ^ m =
            ((m.factorial : ℂ)⁻¹ * (α * (lamk : ℂ)) ^ m) •
              (1 : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) →L[ℂ]
                TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲)) := fun m => by
          rw [smul_pow, one_pow, smul_smul]
        simp_rw [h2]
        have hsumm : Summable (fun m : ℕ => (m.factorial : ℂ)⁻¹ * (α * (lamk : ℂ)) ^ m) :=
          Summable.of_norm_bounded (g := fun m : ℕ => ‖α * (lamk : ℂ)‖ ^ m / (m.factorial : ℝ))
            (Real.summable_pow_div_factorial _) fun m => by
              rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, div_eq_inv_mul]
        have hs := hsumm.hasSum.smul_const
          (1 : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) →L[ℂ]
            TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲))
        have hcexp : (∑' m : ℕ, (m.factorial : ℂ)⁻¹ * (α * (lamk : ℂ)) ^ m) = Complex.exp (α * (lamk : ℂ)) := by
          rw [Complex.exp_eq_exp_ℂ, BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ)]
          congr 1
        rw [hcexp] at hs; exact hs.tsum_eq
      rw [hexp1, mul_smul_comm, mul_one, neg_one_smul]; abel
    -- Now `(exp(α • (H_f - lamk)) - 1) (z k) = ∑_{m ≥ 1} (m!)⁻¹ α^m (H_f - lamk)^m (z k) ∈ s₂_ℂ`
    -- because `(H_f - lamk) (z k) ∈ s₂_ℂ` and `s₂_ℂ` is CLOSED and `H_f`-invariant!
    have hs₂_cl : IsClosed (s₂ : Set (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲)) := by
      have : Module.Finite ℝ s₂ := Module.Finite.span_of_finite ℝ (by simp)
      exact Submodule.closed_of_finiteDimensional s₂
    let T := H_f - (lamk : ℂ) • 1
    have hT_inv : ∀ w : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲),
        (w.re ∈ s₂ ∧ w.im ∈ s₂) → (T w).re ∈ s₂ ∧ (T w).im ∈ s₂ := by
      intro w ⟨hre, him⟩
      have hH_w : (H_f w).re ∈ s₂ ∧ (H_f w).im ∈ s₂ := by
        have h13Hat : opBracket eHat₁ eHat₃ = -eHat₂ := by rw [opBracket_anticomm, h31Hat]
        have hs₂_e1 : ∀ a ∈ s₂, opBracket eHat₁ a ∈ s₂ := fun a ha => by
          refine Submodule.span_induction (p := fun x _ => opBracket eHat₁ x ∈ s₂) ?_ ?_ ?_ ?_ ha
          · rintro x (rfl | rfl | rfl)
            · simp [opBracket]
            · rw [h12Hat]; exact Submodule.subset_span (by simp)
            · rw [h13Hat]; exact Submodule.neg_mem s₂ (Submodule.subset_span (by simp))
          · simp [opBracket]
          · intro x y _ _ hx hy
            have : opBracket eHat₁ (x + y) = opBracket eHat₁ x + opBracket eHat₁ y := by
              simp [opBracket, mul_add, add_mul]; abel
            rw [this]; exact Submodule.add_mem s₂ hx hy
          · intro r x _ hx
            have : opBracket eHat₁ (r • x) = r • opBracket eHat₁ x := by
              simp [opBracket, smul_sub]
            rw [this]; exact Submodule.smul_mem s₂ r hx
        have e1 := hs₂_e1 _ hre
        have e2 := hs₂_e1 _ him
        exact ⟨(Submodule.sub_mem s₂ (Submodule.smul_mem s₂ Complex.I.re e1)
            (Submodule.smul_mem s₂ Complex.I.im e2) :
            Complex.I.re • opBracket eHat₁ w.re - Complex.I.im • opBracket eHat₁ w.im ∈ s₂),
          (Submodule.add_mem s₂ (Submodule.smul_mem s₂ Complex.I.im e1)
            (Submodule.smul_mem s₂ Complex.I.re e2) :
            Complex.I.im • opBracket eHat₁ w.re + Complex.I.re • opBracket eHat₁ w.im ∈ s₂)⟩
      exact ⟨Submodule.sub_mem s₂ hH_w.1
          (Submodule.sub_mem s₂ (Submodule.smul_mem s₂ (lamk : ℂ).re hre)
            (Submodule.smul_mem s₂ (lamk : ℂ).im him) :
            (lamk : ℂ).re • w.re - (lamk : ℂ).im • w.im ∈ s₂),
        Submodule.sub_mem s₂ hH_w.2
          (Submodule.add_mem s₂ (Submodule.smul_mem s₂ (lamk : ℂ).im hre)
            (Submodule.smul_mem s₂ (lamk : ℂ).re him) :
            (lamk : ℂ).im • w.re + (lamk : ℂ).re • w.im ∈ s₂)⟩
    have hlam : ((lamk : ℝ) : ℂ) = (((n : ℝ) + 1 / 2 - (k : ℝ)) : ℂ) := by
      simp only [lamk]; push_cast; ring
    have hTz : (T (z k)).re ∈ s₂ ∧ (T (z k)).im ∈ s₂ := by
      have hT_eq : T = H_f - (((n : ℝ) + 1 / 2 - (k : ℝ)) : ℂ) • 1 := by
        show H_f - (lamk : ℂ) • 1 = _; rw [hlam]
      rw [hT_eq]
      exact hHz k
    have hT_pow : ∀ m : ℕ, (((α • T) ^ (m + 1)) (z k)).re ∈ s₂ ∧ (((α • T) ^ (m + 1)) (z k)).im ∈ s₂ := by
      intro m
      induction m with
      | zero =>
          rw [pow_one, smul_apply]
          have h0 := hTz
          exact ⟨Submodule.sub_mem s₂ (Submodule.smul_mem s₂ α.re h0.1) (Submodule.smul_mem s₂ α.im h0.2),
            Submodule.add_mem s₂ (Submodule.smul_mem s₂ α.im h0.1) (Submodule.smul_mem s₂ α.re h0.2)⟩
      | succ m ih =>
          rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply]
          have h1 := hT_inv _ ih
          exact ⟨Submodule.sub_mem s₂ (Submodule.smul_mem s₂ α.re h1.1) (Submodule.smul_mem s₂ α.im h1.2),
            Submodule.add_mem s₂ (Submodule.smul_mem s₂ α.im h1.1) (Submodule.smul_mem s₂ α.re h1.2)⟩
    have hpow_le : ∀ m : ℕ, ‖(α • T) ^ m‖ ≤ (‖α‖ * ‖T‖) ^ m := fun m => by
      induction m with
      | zero => simpa only [pow_zero] using (ContinuousLinearMap.opNorm_le_bound (1 : _ →L[_] _) zero_le_one fun _ => by simp)
      | succ m ih =>
          rw [pow_succ, pow_succ]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul ih (by rw [norm_smul]) (norm_nonneg _) (by positivity))
    have hsumm : Summable (fun m : ℕ => ((m + 1).factorial : ℂ)⁻¹ • (α • T) ^ (m + 1)) :=
      Summable.of_norm_bounded (g := fun m : ℕ => (‖α‖ * ‖T‖) ^ (m + 1) / ((m + 1).factorial : ℝ))
        ((Real.summable_pow_div_factorial _).comp_injective (add_left_injective 1)) fun m => by
          rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (hpow_le (m + 1)) (by positivity)
    have hsub_sum : NormedSpace.exp (α • T) - 1 =
        ∑' m : ℕ, ((m + 1).factorial : ℂ)⁻¹ • (α • T) ^ (m + 1) := by
      have hsumm0 : Summable (fun m : ℕ => (m.factorial : ℂ)⁻¹ • (α • T) ^ m) :=
        Summable.of_norm_bounded (g := fun m : ℕ => (‖α‖ * ‖T‖) ^ m / (m.factorial : ℝ))
          (Real.summable_pow_div_factorial _) fun m => by
            rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left (hpow_le m) (by positivity)
      have h0 := hsumm0.hasSum
      rw [← BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℂ) (α • T)] at h0
      have hsplit := (hasSum_nat_add_iff' 1).mpr h0
      simpa [Finset.sum_range_one] using hsplit.tsum_eq.symm
    have heval : τℂ (z k) + z k = -((NormedSpace.exp (α • T) - 1) (z k)) :=
      congrArg (fun S => S (z k)) hsplit
    rw [heval, hsub_sum]
    rw [show (∑' m : ℕ, ((m + 1).factorial : ℂ)⁻¹ • (α • T) ^ (m + 1)) (z k) =
        ContinuousLinearMap.apply ℂ _ (z k) (∑' m : ℕ, ((m + 1).factorial : ℂ)⁻¹ • (α • T) ^ (m + 1))
        from rfl, (ContinuousLinearMap.apply ℂ _ (z k)).map_tsum hsumm]
    have hsumm_pt := hsumm.map (ContinuousLinearMap.apply ℂ _ (z k))
      (ContinuousLinearMap.apply ℂ _ (z k)).continuous
    have hlim := hsumm_pt.hasSum.tendsto_sum_nat
    let reCLM : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) →L[ℝ]
        (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) :=
      LinearMap.mkContinuous { toFun := TaylorComplex.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        1 (fun w => by rw [one_mul]; exact TaylorComplex.norm_re_le w)
    let imCLM : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) →L[ℝ]
        (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) :=
      LinearMap.mkContinuous { toFun := TaylorComplex.im, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        1 (fun w => by rw [one_mul]; exact TaylorComplex.norm_im_le w)
    have hre_in : (∑' m : ℕ, (((m + 1).factorial : ℂ)⁻¹ • (α • T) ^ (m + 1)) (z k)).re ∈ s₂ :=
      hs₂_cl.mem_of_tendsto ((reCLM.continuous.tendsto _).comp hlim)
        (Eventually.of_forall fun N => by
          change reCLM (∑ m ∈ Finset.range N, (((m + 1).factorial : ℂ)⁻¹ • (α • T) ^ (m + 1)) (z k)) ∈ s₂
          rw [map_sum]
          refine Submodule.sum_mem s₂ fun m _ => ?_
          have h1 := hT_pow m
          change (((m + 1).factorial : ℝ)⁻¹ : ℂ).re • (((α • T) ^ (m + 1)) (z k)).re -
            (((m + 1).factorial : ℝ)⁻¹ : ℂ).im • (((α • T) ^ (m + 1)) (z k)).im ∈ s₂
          exact Submodule.sub_mem s₂ (Submodule.smul_mem s₂ _ h1.1) (Submodule.smul_mem s₂ _ h1.2))
    have him_in : (∑' m : ℕ, (((m + 1).factorial : ℂ)⁻¹ • (α • T) ^ (m + 1)) (z k)).im ∈ s₂ :=
      hs₂_cl.mem_of_tendsto ((imCLM.continuous.tendsto _).comp hlim)
        (Eventually.of_forall fun N => by
          change imCLM (∑ m ∈ Finset.range N, (((m + 1).factorial : ℂ)⁻¹ • (α • T) ^ (m + 1)) (z k)) ∈ s₂
          rw [map_sum]
          refine Submodule.sum_mem s₂ fun m _ => ?_
          have h1 := hT_pow m
          change (((m + 1).factorial : ℝ)⁻¹ : ℂ).im • (((α • T) ^ (m + 1)) (z k)).re +
            (((m + 1).factorial : ℝ)⁻¹ : ℂ).re • (((α • T) ^ (m + 1)) (z k)).im ∈ s₂
          exact Submodule.add_mem s₂ (Submodule.smul_mem s₂ _ h1.1) (Submodule.smul_mem s₂ _ h1.2))
    exact ⟨Submodule.neg_mem s₂ hre_in, Submodule.neg_mem s₂ him_in⟩
  -- Deduce ALL EXACT properties of `v k = (1/2) • (z k - τℂ (z k))`:
  have hτ_vk : ∀ k, τ (v k).re = -(v k).re ∧ τ (v k).im = -(v k).im := by
    intro k
    have hτ2 : ∀ w : BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲,
        τ w + w ∈ s₂ → τ ((1 / 2 : ℝ) • (w - τ w)) = -((1 / 2 : ℝ) • (w - τ w)) := fun w hw => by
      have h1 : τ (τ w + w) = τ w + w := hτ_fix_s₂ _ hw
      rw [map_add] at h1
      have hττ : τ (τ w) = w := by
        have := congrArg (fun u => u - τ w) h1
        simpa using this
      rw [map_smul, map_sub, hττ, ← smul_neg, neg_sub]
    rw [hv_re k, hv_im k]
    exact ⟨hτ2 (z k).re (hτℂ_zk k).1, hτ2 (z k).im (hτℂ_zk k).2⟩
  have hv_mem : ∀ k, (v k).re ∈ h₂ ∧ (v k).im ∈ h₂ := fun k => by
    have hsub : ∀ w ∈ h₂, (1 / 2 : ℝ) • (w - τ w) ∈ h₂ := fun w hw => by
      have : w - τ w = w + (-1 : ℝ) • τ w := by rw [sub_eq_add_neg, neg_one_smul]
      rw [this]
      exact hh₂.2.2.2.1 _ _ (hh₂.2.2.1 _ hw _ (hh₂.2.2.2.1 (-1) _ (hτ_h₂ w hw)))
    rw [hv_re k, hv_im k]
    exact ⟨hsub (z k).re (hz_h₂ k).1, hsub (z k).im (hz_h₂ k).2⟩
  have hv_ne0 : ∀ k ≤ 2 * n + 1, v k ≠ 0 := by
    intro k hk hv0
    have hdiff : z k - v k = ((1 / 2 : ℝ) : ℂ) • (τℂ (z k) + z k) := by
      apply TaylorComplex.ext
      · rw [TaylorComplex.sub_re, hv_re k, hhalf_re, TaylorComplex.add_re]
        show (z k).re - (1 / 2 : ℝ) • ((z k).re - τ (z k).re) = (1 / 2 : ℝ) • (τ (z k).re + (z k).re)
        rw [smul_sub, smul_add]
        nth_rewrite 1 [show (z k).re = (1 / 2 : ℝ) • (z k).re + (1 / 2 : ℝ) • (z k).re by
          rw [← add_smul]; norm_num]
        abel
      · rw [TaylorComplex.sub_im, hv_im k, hhalf_im, TaylorComplex.add_im]
        show (z k).im - (1 / 2 : ℝ) • ((z k).im - τ (z k).im) = (1 / 2 : ℝ) • (τ (z k).im + (z k).im)
        rw [smul_sub, smul_add]
        nth_rewrite 1 [show (z k).im = (1 / 2 : ℝ) • (z k).im + (1 / 2 : ℝ) • (z k).im by
          rw [← add_smul]; norm_num]
        abel
    rw [hv0, sub_zero] at hdiff
    have hzk_s : (z k).re ∈ s₂ ∧ (z k).im ∈ s₂ := by
      rw [hdiff, hhalf_re, hhalf_im]
      exact ⟨Submodule.smul_mem s₂ (1 / 2 : ℝ) (hτℂ_zk k).1,
        Submodule.smul_mem s₂ (1 / 2 : ℝ) (hτℂ_zk k).2⟩
    exact hz_not k hk hzk_s
  -- Projection `Pminus w := (1/2) • (w - τℂ w)` kills `s₂_ℂ` and commutes with `ad(eHat_a)`!
  let Pminus : TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) →L[ℂ]
      TaylorComplex (BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲) :=
    ((1 / 2 : ℝ) : ℂ) • (1 - τℂ)
  have hPm_kills_s₂ : ∀ w, (w.re ∈ s₂ ∧ w.im ∈ s₂) → Pminus w = 0 := fun w hw => by
    have hfix : τℂ w = w := TaylorComplex.ext (hτ_fix_s₂ w.re hw.1) (hτ_fix_s₂ w.im hw.2)
    show ((1 / 2 : ℝ) : ℂ) • (w - τℂ w) = 0
    rw [hfix, TaylorComplex.tc_sub_self, TaylorComplex.tc_smul_zero]
  have hτ_comm_ad : ∀ (a : BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲),
      τ a = a → ∀ w, τℂ (TaylorComplex.complexifyCLM (adFullCLM a) w) =
        TaylorComplex.complexifyCLM (adFullCLM a) (τℂ w) := fun a ha w => by
    ext <;> simp [τℂ, ← hτ_bracket, ha]
  have hPm_comm_H : ∀ w, Pminus (Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₁) w) =
      Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₁) (Pminus w) := fun w => by
    simp only [Pminus, smul_apply, sub_apply, one_apply_eq_self, map_smul, map_sub,
      hτ_comm_ad eHat₁ hτ_fix_su2.1, smul_sub]
  have hPm_comm_Ep : ∀ w, Pminus ((Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₂) -
        TaylorComplex.complexifyCLM (adFullCLM eHat₃)) w) =
      (Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₂) -
        TaylorComplex.complexifyCLM (adFullCLM eHat₃)) (Pminus w) := fun w => by
    simp only [Pminus, smul_apply, sub_apply, one_apply_eq_self, map_smul, map_sub,
      hτ_comm_ad eHat₂ hτ_fix_su2.2.1, hτ_comm_ad eHat₃ hτ_fix_su2.2.2]
    apply TaylorComplex.ext <;>
      simp only [TaylorComplex.sub_re, TaylorComplex.sub_im, TaylorComplex.smul_re,
        TaylorComplex.smul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_smul, one_smul, sub_zero, zero_sub, add_zero, zero_add, smul_sub, smul_neg] <;> abel
  have hPm_comm_Em : ∀ w, Pminus ((Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₂) +
        TaylorComplex.complexifyCLM (adFullCLM eHat₃)) w) =
      (Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₂) +
        TaylorComplex.complexifyCLM (adFullCLM eHat₃)) (Pminus w) := fun w => by
    simp only [Pminus, smul_apply, sub_apply, add_apply, one_apply_eq_self, map_smul,
      map_sub, map_add, hτ_comm_ad eHat₂ hτ_fix_su2.2.1,
      hτ_comm_ad eHat₃ hτ_fix_su2.2.2]
    apply TaylorComplex.ext <;>
      simp only [TaylorComplex.sub_re, TaylorComplex.sub_im, TaylorComplex.add_re,
        TaylorComplex.add_im, TaylorComplex.smul_re,
        TaylorComplex.smul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_smul, one_smul, sub_zero, zero_sub, add_zero, zero_add, smul_sub, smul_add, smul_neg] <;> abel
  have hv_H : ∀ k, Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₁) (v k) =
      (((n : ℝ) + 1 / 2 - (k : ℝ)) : ℂ) • v k := fun k => by
    have h0 := hPm_kills_s₂ _ (hHz k)
    change Pminus (Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₁) (z k) -
      (((n : ℝ) + 1 / 2 - (k : ℝ)) : ℂ) • z k) = 0 at h0
    rw [map_sub, hPm_comm_H, map_smul] at h0
    exact sub_eq_zero.mp h0
  have hv_Em : ∀ k, (Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₂) +
      TaylorComplex.complexifyCLM (adFullCLM eHat₃)) (v k) = v (k + 1) := fun k => by
    change _ = Pminus (z (k + 1))
    rw [hz_step k, hPm_comm_Em]; rfl
  have hv_Ep0 : (Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₂) -
      TaylorComplex.complexifyCLM (adFullCLM eHat₃)) (v 0) = 0 := by
    have h0 := hPm_kills_s₂ _ ⟨hEp0_re, hEp0_im⟩
    rwa [hPm_comm_Ep] at h0
  have hv_Ep : ∀ k, (Complex.I • TaylorComplex.complexifyCLM (adFullCLM eHat₂) -
      TaylorComplex.complexifyCLM (adFullCLM eHat₃)) (v (k + 1)) =
      ((((k + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) - (k : ℝ))) : ℂ) • v k := fun k => by
    have h0 := hPm_kills_s₂ _ (hEp_step k)
    rw [map_sub, map_smul, hPm_comm_Ep] at h0
    exact sub_eq_zero.mp h0
  -- Brackets of ANY two `(-1)`-eigenvectors of `τ` in `h₂` lie in `M_+ = s₂`!
  have hbr_minus_in_s₂ : ∀ a b : BanachUltrapower Y 𝒲 →L[ℝ] BanachUltrapower Y 𝒲,
      a ∈ h₂ → b ∈ h₂ → τ a = -a → τ b = -b → opBracket a b ∈ s₂ := fun a b ha hb hτa hτb => by
    refine hM_plus_eq_s₂ (opBracket a b) (hh₂.2.2.2.2 a ha b hb) ?_
    rw [← hτ_bracket, hτa, hτb]
    simp [opBracket, neg_mul, mul_neg]
  -- Dispatch `n = 0` (`j = 1/2`) vs `n ≥ 1` (`j ≥ 3/2`)!
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact contradiction_of_spin_half hh₂ hskew₂ hc hlow₂ heHat₁h heHat₂h heHat₃h heHat₁0 h12Hat h23Hat h31Hat
      (hv_mem 0) (hv_mem 1) (hv_ne0 0 (by omega))
      (by refine (hv_H 0).trans ?_; congr 1; push_cast; ring)
      (by refine (hv_H 1).trans ?_; congr 1; push_cast; ring) hv_Ep0 (hv_Em 0)
      (by refine (hv_Ep 0).trans ?_; conv_rhs => rw [← one_smul ℂ (v 0)]
          congr 1; push_cast; ring) fun a b ha hb => by
        have ha_p : a ∈ h₂ ∧ τ a = -a := by
          rcases ha with rfl | rfl | rfl | rfl
          · exact ⟨(hv_mem 0).1, (hτ_vk 0).1⟩
          · exact ⟨(hv_mem 0).2, (hτ_vk 0).2⟩
          · exact ⟨(hv_mem 1).1, (hτ_vk 1).1⟩
          · exact ⟨(hv_mem 1).2, (hτ_vk 1).2⟩
        have hb_p : b ∈ h₂ ∧ τ b = -b := by
          rcases hb with rfl | rfl | rfl | rfl
          · exact ⟨(hv_mem 0).1, (hτ_vk 0).1⟩
          · exact ⟨(hv_mem 0).2, (hτ_vk 0).2⟩
          · exact ⟨(hv_mem 1).1, (hτ_vk 1).1⟩
          · exact ⟨(hv_mem 1).2, (hτ_vk 1).2⟩
        exact hbr_minus_in_s₂ a b ha_p.1 hb_p.1 ha_p.2 hb_p.2
  · exact contradiction_of_spin_ge_three_halves hh₂ hskew₂ hc hlow₂ heHat₁h heHat₂h heHat₃h heHat₁0
      h12Hat h23Hat h31Hat hn_pos v hv_mem hv_ne0 hv_H hv_Em hv_Ep fun a b ha hb => by
        have ha_p : a ∈ h₂ ∧ τ a = -a := by
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨(hv_mem 0).1, (hτ_vk 0).1⟩
          · exact ⟨(hv_mem 0).2, (hτ_vk 0).2⟩
          · exact ⟨(hv_mem 1).1, (hτ_vk 1).1⟩
          · exact ⟨(hv_mem 1).2, (hτ_vk 1).2⟩
          · exact ⟨(hv_mem (2 * n + 1)).1, (hτ_vk (2 * n + 1)).1⟩
          · exact ⟨(hv_mem (2 * n + 1)).2, (hτ_vk (2 * n + 1)).2⟩
        have hb_p : b ∈ h₂ ∧ τ b = -b := by
          rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨(hv_mem 0).1, (hτ_vk 0).1⟩
          · exact ⟨(hv_mem 0).2, (hτ_vk 0).2⟩
          · exact ⟨(hv_mem 1).1, (hτ_vk 1).1⟩
          · exact ⟨(hv_mem 1).2, (hτ_vk 1).2⟩
          · exact ⟨(hv_mem (2 * n + 1)).1, (hτ_vk (2 * n + 1)).1⟩
          · exact ⟨(hv_mem (2 * n + 1)).2, (hτ_vk (2 * n + 1)).2⟩
        exact hbr_minus_in_s₂ a b ha_p.1 hb_p.1 ha_p.2 hb_p.2

/-! ## 6. Exported Span-Form Interface (`BoundedBelowDimSpanStatement`) and Main Theorem -/

/-- Span-form interface for Part I Lemma 6 / Part II Proposition A1.5(1). -/
def BoundedBelowDimSpanStatement : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (g : Set (X →L[ℝ] X)),
    IsNormClosedLieSubalgebra g →
    (∀ S ∈ g, IsExpSkewHermitian S) →
    (∃ S ∈ g, S ≠ 0) →
    (∃ c : ℝ, 0 < c ∧ ∀ S ∈ g, ∀ y : X, c * ‖S‖ * ‖y‖ ≤ ‖S y‖) →
    Module.Finite ℝ (Submodule.span ℝ g) ∧
    (Module.finrank ℝ (Submodule.span ℝ g) = 1 ∨
      (Module.finrank ℝ (Submodule.span ℝ g) = 3 ∧
        ∃ e₁ e₂ e₃ : X →L[ℝ] X, e₁ ∈ g ∧ e₂ ∈ g ∧ e₃ ∈ g ∧
          Submodule.span ℝ ({e₁, e₂, e₃} : Set (X →L[ℝ] X)) = Submodule.span ℝ g ∧
          opBracket e₁ e₂ = e₃ ∧ opBracket e₂ e₃ = e₁ ∧ opBracket e₃ e₁ = e₂))

/-- **Part I Lemma 6 (and Part II A1.5(1))**: Pure-kernel proof of `BoundedBelowDimSpanStatement`
from `SinclairSpectralRadius` (`C5`) alone (zero `C8c`, zero Haar measure, zero Gelfand theory). -/
theorem p15_boundedBelowDim (hSinclair : SinclairSpectralRadius.{u}) :
    BoundedBelowDimSpanStatement.{u} := by
  intro X _ _ _ g hg hskew ⟨A₁, hA₁g, hA₁0⟩ ⟨c, hc, hlow⟩
  by_cases h1dim : ∀ B ∈ g, ∃ r : ℝ, B = r • A₁
  · -- Dimension 1 case: `Submodule.span ℝ g = Submodule.span ℝ {A₁}`!
    have hspan : Submodule.span ℝ g = Submodule.span ℝ ({A₁} : Set (X →L[ℝ] X)) := by
      apply le_antisymm
      · refine Submodule.span_le.mpr fun B hBg => ?_
        obtain ⟨r, rfl⟩ := h1dim B hBg
        exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩
      · exact Submodule.span_mono (Set.singleton_subset_iff.mpr hA₁g)
    rw [hspan]
    refine ⟨Module.Finite.span_of_finite ℝ (Set.finite_singleton A₁), Or.inl ?_⟩
    exact finrank_span_singleton hA₁0
  · -- Dimension ≥ 2 case: extract `e₁, e₂, e₃ ∈ ultraLieClosure g 𝒰`, prove `ultraLieClosure g 𝒰 = span {e₁, e₂, e₃}`,
    -- conclude `Module.Finite ℝ g`, then pull `(e₁, e₂, e₃)` back into `g` via finite-dim compactness!
    push Not at h1dim
    obtain ⟨A₂, hA₂g, hIndep⟩ := h1dim
    let 𝒰 := Filter.hyperfilter ℕ
    obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, he₁0, h12, h23, h31⟩ :=
      exists_su2_in_ultraLie hSinclair hg hskew hc hlow hA₁g hA₂g hA₁0 hIndep
    have hgU := isNormClosedLieSubalgebra_ultraLieClosure hg 𝒰
    have hskewU := ultraLieClosure_isExpSkewHermitian hskew 𝒰
    have hlowU := ultraLieClosure_bounded_below hc.le hlow 𝒰
    have hU_eq_s : ∀ v ∈ ultraLieClosure g 𝒰,
        v ∈ Submodule.span ℝ ({e₁, e₂, e₃} : Set (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰)) :=
      eq_su2_span_of_contains_su2 hSinclair hgU hskewU hc hlowU he₁ he₂ he₃ he₁0 h12 h23 h31
    have hspanU : Submodule.span ℝ (ultraLieClosure g 𝒰) =
        Submodule.span ℝ ({e₁, e₂, e₃} : Set (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰)) := by
      apply le_antisymm
      · exact Submodule.span_le.mpr hU_eq_s
      · exact Submodule.span_mono (by rintro x (rfl | rfl | rfl); exact he₁; exact he₂; exact he₃)
    -- `diag : Submodule.span ℝ g →ₗ[ℝ] Submodule.span ℝ (ultraLieClosure g 𝒰)` is injective!
    let diagL : Submodule.span ℝ g →ₗ[ℝ] Submodule.span ℝ (ultraLieClosure g 𝒰) :=
      { toFun := fun B =>
          ⟨BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => B.1) ⟨‖B.1‖, norm_nonneg _, fun _ => le_rfl⟩,
           Submodule.subset_span (diag_mem_ultraLieClosure ((mem_span_iff_of_bbdLieSubalgebra hg).1 B.2))⟩
        map_add' := fun A B =>
          Subtype.ext (BanachUltrapower.ultraCLM_add (fun _ => A.1) (fun _ => B.1)
            ⟨‖A.1‖, norm_nonneg _, fun _ => le_rfl⟩ ⟨‖B.1‖, norm_nonneg _, fun _ => le_rfl⟩)
        map_smul' := fun r B =>
          Subtype.ext (BanachUltrapower.ultraCLM_smul r (fun _ => B.1)
            ⟨‖B.1‖, norm_nonneg _, fun _ => le_rfl⟩) }
    have hdiag_inj : Function.Injective diagL := fun A B h => by
      have h1 : BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => A.1)
            ⟨‖A.1‖, norm_nonneg _, fun _ => le_rfl⟩ =
          BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => B.1)
            ⟨‖B.1‖, norm_nonneg _, fun _ => le_rfl⟩ := congrArg Subtype.val h
      apply Subtype.ext; ext x
      have h2 := congrArg (fun T => T (BanachUltrapower.diagEmbed X 𝒰 x)) h1
      exact (BanachUltrapower.diagEmbed X 𝒰).injective
        (show BanachUltrapower.diagEmbed X 𝒰 (A.1 x) = BanachUltrapower.diagEmbed X 𝒰 (B.1 x)
          from h2)
    have hfinU : Module.Finite ℝ (Submodule.span ℝ (ultraLieClosure g 𝒰)) := by
      rw [hspanU]; exact Module.Finite.span_of_finite ℝ (by simp)
    have hfinG : Module.Finite ℝ (Submodule.span ℝ g) := Module.Finite.of_injective diagL hdiag_inj
    -- Because `Submodule.span ℝ g` is finite-dimensional, `diagL` is SURJECTIVE onto `ultraLieClosure g 𝒰`!
    have hdiag_surj : Function.Surjective diagL := by
      intro ⟨STld, hSTld⟩
      have hSTld_cl : STld ∈ ultraLieClosure g 𝒰 := (mem_span_iff_of_bbdLieSubalgebra hgU).1 hSTld
      -- Every element of `ultraLieRaw g 𝒰` is in `range diagL`, and `range diagL` is finite-dim hence CLOSED!
      let imgSub : Submodule ℝ (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰) :=
        Submodule.map ((Submodule.span ℝ (ultraLieClosure g 𝒰)).subtype.comp diagL) ⊤
      have : Module.Finite ℝ imgSub := Module.Finite.map _ _
      have himg_cl : IsClosed (imgSub : Set (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰)) :=
        Submodule.closed_of_finiteDimensional imgSub
      have hraw_sub : ultraLieRaw g 𝒰 ⊆ (imgSub : Set _) := by
        rintro _ ⟨seq, hbdd, hseq_g, rfl⟩
        obtain ⟨B, hB_s, hB_eq⟩ := ultraCLM_eq_diag_of_finite_dim (s := Submodule.span ℝ g)
          𝒰 seq hbdd (fun n => (mem_span_iff_of_bbdLieSubalgebra hg).2 (hseq_g n))
        refine ⟨⟨B, hB_s⟩, Submodule.mem_top, hB_eq.symm⟩
      have hSTld_img : STld ∈ imgSub := closure_minimal hraw_sub himg_cl hSTld_cl
      rcases hSTld_img with ⟨B, _, hB_eq⟩
      exact ⟨B, Subtype.ext hB_eq⟩
    -- Pull `e₁, e₂, e₃` back via `diagL`!
    obtain ⟨f₁, hf₁⟩ := hdiag_surj ⟨e₁, Submodule.subset_span he₁⟩
    obtain ⟨f₂, hf₂⟩ := hdiag_surj ⟨e₂, Submodule.subset_span he₂⟩
    obtain ⟨f₃, hf₃⟩ := hdiag_surj ⟨e₃, Submodule.subset_span he₃⟩
    have hf₁g : f₁.1 ∈ g := (mem_span_iff_of_bbdLieSubalgebra hg).1 f₁.2
    have hf₂g : f₂.1 ∈ g := (mem_span_iff_of_bbdLieSubalgebra hg).1 f₂.2
    have hf₃g : f₃.1 ∈ g := (mem_span_iff_of_bbdLieSubalgebra hg).1 f₃.2
    have hdiag_br : ∀ A B : Submodule.span ℝ g,
        diagL ⟨opBracket A.1 B.1, (mem_span_iff_of_bbdLieSubalgebra hg).2
          (hg.2.2.2.2 A.1 ((mem_span_iff_of_bbdLieSubalgebra hg).1 A.2)
            B.1 ((mem_span_iff_of_bbdLieSubalgebra hg).1 B.2))⟩ =
        ⟨opBracket (diagL A).1 (diagL B).1, (mem_span_iff_of_bbdLieSubalgebra hgU).2
          (hgU.2.2.2.2 (diagL A).1 ((mem_span_iff_of_bbdLieSubalgebra hgU).1 (diagL A).2)
            (diagL B).1 ((mem_span_iff_of_bbdLieSubalgebra hgU).1 (diagL B).2))⟩ := fun A B => by
      apply Subtype.ext
      have hAB := BanachUltrapower.ultraCLM_mul (𝒰 := 𝒰) (fun _ => A.1) (fun _ => B.1)
        ⟨‖A.1‖, norm_nonneg _, fun _ => le_rfl⟩ ⟨‖B.1‖, norm_nonneg _, fun _ => le_rfl⟩
      have hBA := BanachUltrapower.ultraCLM_mul (𝒰 := 𝒰) (fun _ => B.1) (fun _ => A.1)
        ⟨‖B.1‖, norm_nonneg _, fun _ => le_rfl⟩ ⟨‖A.1‖, norm_nonneg _, fun _ => le_rfl⟩
      have hsub := BanachUltrapower.ultraCLM_sub (𝒰 := 𝒰) (fun _ => A.1 * B.1) (fun _ => B.1 * A.1)
        ⟨‖A.1 * B.1‖, norm_nonneg _, fun _ => le_rfl⟩ ⟨‖B.1 * A.1‖, norm_nonneg _, fun _ => le_rfl⟩
      exact hsub.trans (congrArg₂ (fun x y => x - y) hAB hBA)
    have hf12 : opBracket f₁.1 f₂.1 = f₃.1 := by
      have h1 : (diagL f₁).1 = e₁ := congrArg Subtype.val hf₁
      have h2 : (diagL f₂).1 = e₂ := congrArg Subtype.val hf₂
      have h3 : (diagL f₃).1 = e₃ := congrArg Subtype.val hf₃
      have hb : diagL ⟨opBracket f₁.1 f₂.1, (mem_span_iff_of_bbdLieSubalgebra hg).2
          (hg.2.2.2.2 f₁.1 hf₁g f₂.1 hf₂g)⟩ = diagL f₃ := by
        apply Subtype.ext
        refine (congrArg Subtype.val (hdiag_br f₁ f₂)).trans ?_
        show opBracket (diagL f₁).1 (diagL f₂).1 = (diagL f₃).1
        rw [h1, h2, h3]; exact h12
      exact congrArg Subtype.val (hdiag_inj hb)
    have hf23 : opBracket f₂.1 f₃.1 = f₁.1 := by
      have h1 : (diagL f₂).1 = e₂ := congrArg Subtype.val hf₂
      have h2 : (diagL f₃).1 = e₃ := congrArg Subtype.val hf₃
      have h3 : (diagL f₁).1 = e₁ := congrArg Subtype.val hf₁
      have hb : diagL ⟨opBracket f₂.1 f₃.1, (mem_span_iff_of_bbdLieSubalgebra hg).2
          (hg.2.2.2.2 f₂.1 hf₂g f₃.1 hf₃g)⟩ = diagL f₁ := by
        apply Subtype.ext
        refine (congrArg Subtype.val (hdiag_br f₂ f₃)).trans ?_
        show opBracket (diagL f₂).1 (diagL f₃).1 = (diagL f₁).1
        rw [h1, h2, h3]; exact h23
      exact congrArg Subtype.val (hdiag_inj hb)
    have hf31 : opBracket f₃.1 f₁.1 = f₂.1 := by
      have h1 : (diagL f₃).1 = e₃ := congrArg Subtype.val hf₃
      have h2 : (diagL f₁).1 = e₁ := congrArg Subtype.val hf₁
      have h3 : (diagL f₂).1 = e₂ := congrArg Subtype.val hf₂
      have hb : diagL ⟨opBracket f₃.1 f₁.1, (mem_span_iff_of_bbdLieSubalgebra hg).2
          (hg.2.2.2.2 f₃.1 hf₃g f₁.1 hf₁g)⟩ = diagL f₂ := by
        apply Subtype.ext
        refine (congrArg Subtype.val (hdiag_br f₃ f₁)).trans ?_
        show opBracket (diagL f₃).1 (diagL f₁).1 = (diagL f₂).1
        rw [h1, h2, h3]; exact h31
      exact congrArg Subtype.val (hdiag_inj hb)
    have hf₁0 : f₁.1 ≠ 0 := by
      intro h0
      have : e₁ = 0 := by
        have hval : (diagL f₁).1 = e₁ := congrArg Subtype.val hf₁
        rw [← hval]; change BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => f₁.1)
          ⟨‖f₁.1‖, norm_nonneg _, fun _ => le_rfl⟩ = 0
        rw [h0]; ext a
        obtain ⟨x, rfl⟩ : ∃ x : BoundedSeq X, BanachUltrapower.mk x = a := Quotient.exists_rep a
        change BanachUltrapower.mk ⟨fun _ => 0, _⟩ = 0
        rw [← BanachUltrapower.mk_zero]; congr 1
      exact he₁0 this
    have hf_span : Submodule.span ℝ ({f₁.1, f₂.1, f₃.1} : Set (X →L[ℝ] X)) = Submodule.span ℝ g := by
      apply le_antisymm
      · exact Submodule.span_mono (by rintro x (rfl | rfl | rfl); exact hf₁g; exact hf₂g; exact hf₃g)
      · refine Submodule.span_le.mpr fun B hBg => ?_
        have hB_U : (diagL ⟨B, Submodule.subset_span hBg⟩).1 ∈
            Submodule.span ℝ ({e₁, e₂, e₃} : Set (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰)) :=
          hU_eq_s _ (diag_mem_ultraLieClosure hBg)
        rw [Submodule.mem_span_insert] at hB_U; simp_rw [Submodule.mem_span_insert, Submodule.mem_span_singleton] at hB_U
        rcases hB_U with ⟨a₁, _, ⟨a₂, _, ⟨a₃, rfl⟩, rfl⟩, hBeq⟩
        have hcomb : diagL ⟨B, Submodule.subset_span hBg⟩ = diagL (a₁ • f₁ + a₂ • f₂ + a₃ • f₃) := by
          apply Subtype.ext
          rw [map_add, map_add, map_smul, map_smul, map_smul, hf₁, hf₂, hf₃]
          simpa [add_assoc] using hBeq
        have hBeq_g : B = a₁ • f₁.1 + a₂ • f₂.1 + a₃ • f₃.1 := congrArg Subtype.val (hdiag_inj hcomb)
        rw [hBeq_g]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ a₁ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ a₂ (Submodule.subset_span (by simp))))
          (Submodule.smul_mem _ a₃ (Submodule.subset_span (by simp)))
    -- Compute `finrank ℝ (Submodule.span ℝ g) = 3` via `su2_triple_linear_eq_zero`!
    have hdim3 : Module.finrank ℝ (Submodule.span ℝ g) = 3 := by
      let b3 : Fin 3 → Submodule.span ℝ g := ![f₁, f₂, f₃]
      have hb3_indep : LinearIndependent ℝ b3 := by
        rw [Fintype.linearIndependent_iff]
        intro coef hcoef
        have hval : coef 0 • f₁.1 + coef 1 • f₂.1 + coef 2 • f₃.1 = 0 := by
          have h := congrArg Subtype.val hcoef
          simpa [Fin.sum_univ_three, b3, add_assoc] using h
        obtain ⟨h0, h1, h2⟩ := su2_triple_linear_eq_zero hf₁0 hf12 hf23 hf31 hval
        intro i; fin_cases i <;> assumption
      have hb3_span : ⊤ ≤ Submodule.span ℝ (Set.range b3) := by
        intro B _
        have hB : B.1 ∈ Submodule.span ℝ ({f₁.1, f₂.1, f₃.1} : Set (X →L[ℝ] X)) := by
          rw [hf_span]; exact B.2
        rw [Submodule.mem_span_insert] at hB; simp_rw [Submodule.mem_span_insert, Submodule.mem_span_singleton] at hB
        rcases hB with ⟨a₁, _, ⟨a₂, _, ⟨a₃, rfl⟩, rfl⟩, hBeq⟩
        have hBsub : B = a₁ • b3 0 + a₂ • b3 1 + a₃ • b3 2 :=
          Subtype.ext (by simpa [b3, add_assoc] using hBeq)
        rw [hBsub]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ a₁ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ a₂ (Submodule.subset_span ⟨1, rfl⟩)))
          (Submodule.smul_mem _ a₃ (Submodule.subset_span ⟨2, rfl⟩))
      let bas := Module.Basis.mk hb3_indep hb3_span
      simpa using Module.finrank_eq_card_basis bas
    exact ⟨hfinG, Or.inr ⟨hdim3, f₁.1, f₂.1, f₃.1, hf₁g, hf₂g, hf₃g, hf_span, hf12, hf23, hf31⟩⟩

end DimensionObstruction

end MicrotransitiveBanachSpacesAreHilbert.Problem15

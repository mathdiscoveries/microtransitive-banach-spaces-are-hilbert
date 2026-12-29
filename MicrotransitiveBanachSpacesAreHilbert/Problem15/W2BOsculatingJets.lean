/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Connected
public import MicrotransitiveBanachSpacesAreHilbert.HessianAtPoint
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BExpGroupAndProj

/-!
# Analytic Norm Jets `D^k F` (`k = 1, 2, 3, 4`) on `Λ`-LT Banach Spaces

For `F(y) = (1/2) ‖y‖²` on a complete `Λ`-Lipschitz-transitive real Banach space (`Λ ≥ 1`),
consuming `LTNormAnalytic` through the single touchpoint `contDiffOn_halfSq`:

* `halfSq`, `d1F`, `d2F`, `d3F`, `d4F`: nested Fréchet derivatives of `F` on `E \ {0}`.
* Full symmetry of `d2F`, `d3F`, `d4F` (`S₂`, `S₃`, `S₄`).
* Isometry invariance (`d1F_iso`..`d4F_iso`), positive homogeneity (`d1F_smul`..`d4F_smul`),
  and Euler's identities (`d2F_self_left`, `d3F_self_left`).
* Skew-Hermitian derivative identities (`d1F_skew`..`d4F_skew`) for every `S ∈ Z(E)`.
* `isIsometricToHilbert_of_d3F_zero`: `D³F(x) = 0` at one unit vector `x` implies `E` is
  isometric to a Hilbert space (`dim E ≥ 2`).

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 2048

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology

universe u

section JetInstances

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compact named instances on iterated duals `E →L[ℝ] ... →L[ℝ] ℝ` to prevent exponential
AST growth in `sizeWithoutSharing` during depth-3/4 typeclass synthesis. -/
@[instance_reducible] noncomputable def jet1NormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet1NormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet1TopologicalSpace : TopologicalSpace (E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet1AddCommMonoid : AddCommMonoid (E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet1AddCommGroup : AddCommGroup (E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet1Module : Module ℝ (E →L[ℝ] ℝ) := inferInstance

attribute [instance 2000] jet1NormedAddCommGroup jet1NormedSpace jet1TopologicalSpace
  jet1AddCommMonoid jet1AddCommGroup jet1Module

@[instance_reducible] noncomputable def jet2NormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet2NormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet2TopologicalSpace : TopologicalSpace (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet2AddCommMonoid : AddCommMonoid (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet2AddCommGroup : AddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet2Module : Module ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

attribute [instance 2000] jet2NormedAddCommGroup jet2NormedSpace jet2TopologicalSpace
  jet2AddCommMonoid jet2AddCommGroup jet2Module

@[instance_reducible] noncomputable def jet3NormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet3NormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet3TopologicalSpace : TopologicalSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet3AddCommMonoid : AddCommMonoid (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet3AddCommGroup : AddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
@[instance_reducible] noncomputable def jet3Module : Module ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

attribute [instance 2000] jet3NormedAddCommGroup jet3NormedSpace jet3TopologicalSpace
  jet3AddCommMonoid jet3AddCommGroup jet3Module

end JetInstances

section JetDefs

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Half squared norm `F(y) = (1/2) ‖y‖²`. -/
noncomputable def halfSq (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (y : E) : ℝ :=
  (1 / 2 : ℝ) * ‖y‖ ^ 2

/-- First Fréchet derivative `DF(y) : E →L[ℝ] ℝ`. -/
noncomputable def d1F (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E → E →L[ℝ] ℝ :=
  fderiv ℝ (halfSq E)

/-- Second Fréchet derivative `D²F(y) : E →L[ℝ] E →L[ℝ] ℝ`. -/
noncomputable def d2F (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E → E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (d1F E)

/-- Third Fréchet derivative `D³F(y) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ`. -/
noncomputable def d3F (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (d2F E)

/-- Fourth Fréchet derivative `D⁴F(y) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ`. -/
noncomputable def d4F (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (d3F E)

end JetDefs

section RegularityAndSymmetry

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single touchpoint of `LTNormAnalytic`: `halfSq E` is `C^∞` on `E \ {0}`. -/
theorem contDiffOn_halfSq [CompleteSpace E] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive E Λ) (hLTAnalytic : LTNormAnalytic.{u}) :
    ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0} := by
  have han : AnalyticOnNhd ℝ (fun y : E => ‖y‖) {y : E | y ≠ 0} := hLTAnalytic E hΛ hLT
  have hopen : IsOpen {y : E | y ≠ 0} := isOpen_ne
  have hcd : ContDiffOn ℝ ⊤ (fun y : E => ‖y‖) {y : E | y ≠ 0} :=
    (han.contDiffOn hopen.uniqueDiffOn).of_le le_top
  exact contDiffOn_const.mul (hcd.pow 2)

theorem contDiffAt_halfSq (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) : ContDiffAt ℝ ⊤ (halfSq E) y :=
  hF.contDiffAt (isOpen_ne.mem_nhds hy)

theorem contDiffAt_d1F (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) : ContDiffAt ℝ ⊤ (d1F E) y :=
  (contDiffAt_halfSq hF hy).fderiv_right (m := ⊤) (by simp)

theorem contDiffAt_d2F (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) : ContDiffAt ℝ ⊤ (d2F E) y :=
  (contDiffAt_d1F hF hy).fderiv_right (m := ⊤) (by simp)

theorem contDiffAt_d3F (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) : ContDiffAt ℝ ⊤ (d3F E) y :=
  (contDiffAt_d2F hF hy).fderiv_right (m := ⊤) (by simp)

theorem contDiffAt_d4F (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) : ContDiffAt ℝ ⊤ (d4F E) y :=
  (contDiffAt_d3F hF hy).fderiv_right (m := ⊤) (by simp)

theorem hasFDerivAt_halfSq (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) : HasFDerivAt (halfSq E) (d1F E y) y :=
  ((contDiffAt_halfSq hF hy).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_d1F (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) : HasFDerivAt (d1F E) (d2F E y) y :=
  ((contDiffAt_d1F hF hy).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_d2F (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) : HasFDerivAt (d2F E) (d3F E y) y :=
  ((contDiffAt_d2F hF hy).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_d3F (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) : HasFDerivAt (d3F E) (d4F E y) y :=
  ((contDiffAt_d3F hF hy).differentiableAt (by simp)).hasFDerivAt

/-- Evaluating a differentiable operator-valued map `f : E → (E →L[ℝ] F)` at a fixed vector `b`. -/
private theorem hasFDerivAt_clm_eval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → E →L[ℝ] F} {f' : E →L[ℝ] E →L[ℝ] F} {y : E}
    (hf : HasFDerivAt f f' y) (b : E) :
    HasFDerivAt (fun z => f z b) (f'.flip b) y := by
  simpa using hf.clm_apply (hasFDerivAt_const b y)

/-- `D²F(y)` is symmetric. -/
theorem d2F_symm (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) (a b : E) : d2F E y a b = d2F E y b a :=
  (contDiffAt_halfSq hF hy).isSymmSndFDerivAt (by simp) a b

/-- `D³F(y)` is symmetric in slots 1 and 2. -/
theorem d3F_symm12 (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) (a b c : E) : d3F E y a b c = d3F E y b a c :=
  congrArg (fun L : E →L[ℝ] ℝ => L c)
    ((contDiffAt_d1F hF hy).isSymmSndFDerivAt (by simp) a b)

/-- `D³F(y)` is symmetric in slots 2 and 3. -/
theorem d3F_symm23 (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) (a b c : E) : d3F E y a b c = d3F E y a c b := by
  have hd1 := hasFDerivAt_clm_eval (hasFDerivAt_clm_eval (hasFDerivAt_d2F hF hy) b) c
  have hd2 := hasFDerivAt_clm_eval (hasFDerivAt_clm_eval (hasFDerivAt_d2F hF hy) c) b
  have heq : (fun z => d2F E z b c) =ᶠ[𝓝 y] fun z => d2F E z c b := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact d2F_symm hF hz b c
  exact congrArg (fun L : E →L[ℝ] ℝ => L a) ((hd1.congr_of_eventuallyEq heq.symm).unique hd2)

/-- `D⁴F(y)` is symmetric in slots 1 and 2. -/
theorem d4F_symm12 (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) (a b c d : E) : d4F E y a b c d = d4F E y b a c d :=
  congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L c d)
    ((contDiffAt_d2F hF hy).isSymmSndFDerivAt (by simp) a b)

/-- `D⁴F(y)` is symmetric in slots 2 and 3. -/
theorem d4F_symm23 (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) (a b c d : E) : d4F E y a b c d = d4F E y a c b d := by
  have hd1 := hasFDerivAt_clm_eval
    (hasFDerivAt_clm_eval (hasFDerivAt_clm_eval (hasFDerivAt_d3F hF hy) b) c) d
  have hd2 := hasFDerivAt_clm_eval
    (hasFDerivAt_clm_eval (hasFDerivAt_clm_eval (hasFDerivAt_d3F hF hy) c) b) d
  have heq : (fun z => d3F E z b c d) =ᶠ[𝓝 y] fun z => d3F E z c b d := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact d3F_symm12 hF hz b c d
  exact congrArg (fun L : E →L[ℝ] ℝ => L a) ((hd1.congr_of_eventuallyEq heq.symm).unique hd2)

/-- `D⁴F(y)` is symmetric in slots 3 and 4. -/
theorem d4F_symm34 (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) (a b c d : E) : d4F E y a b c d = d4F E y a b d c := by
  have hd1 := hasFDerivAt_clm_eval
    (hasFDerivAt_clm_eval (hasFDerivAt_clm_eval (hasFDerivAt_d3F hF hy) b) c) d
  have hd2 := hasFDerivAt_clm_eval
    (hasFDerivAt_clm_eval (hasFDerivAt_clm_eval (hasFDerivAt_d3F hF hy) b) d) c
  have heq : (fun z => d3F E z b c d) =ᶠ[𝓝 y] fun z => d3F E z b d c := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact d3F_symm23 hF hz b c d
  exact congrArg (fun L : E →L[ℝ] ℝ => L a) ((hd1.congr_of_eventuallyEq heq.symm).unique hd2)

end RegularityAndSymmetry

section InvarianceAndHomogeneity

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem d1F_iso (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    (T : E ≃ₗᵢ[ℝ] E) {y : E} (hy : y ≠ 0) (a : E) :
    d1F E (T y) (T a) = d1F E y a := by
  have hTy : T y ≠ 0 := fun h => hy (T.injective (by simpa using h))
  have hcomp : HasFDerivAt (fun z => halfSq E (T z))
      ((d1F E (T y)).comp (T : E →L[ℝ] E)) y :=
    (hasFDerivAt_halfSq hF hTy).comp y (T : E →L[ℝ] E).hasFDerivAt
  have heq : (fun z => halfSq E (T z)) = halfSq E := by
    ext z; simp [halfSq, T.norm_map]
  rw [heq] at hcomp
  exact congrArg (fun L : E →L[ℝ] ℝ => L a) (hcomp.unique (hasFDerivAt_halfSq hF hy))

theorem d2F_iso (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    (T : E ≃ₗᵢ[ℝ] E) {y : E} (hy : y ≠ 0) (a b : E) :
    d2F E (T y) (T a) (T b) = d2F E y a b := by
  have hTy : T y ≠ 0 := fun h => hy (T.injective (by simpa using h))
  let ev1 : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (T b)
  let ev2 : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
  have h1 : HasFDerivAt (fun z => d1F E (T z) (T b))
      ((ev1.comp (d2F E (T y))).comp (T : E →L[ℝ] E)) y :=
    (ev1.hasFDerivAt.comp (T y) (hasFDerivAt_d1F hF hTy)).comp y (T : E →L[ℝ] E).hasFDerivAt
  have h2 : HasFDerivAt (fun z => d1F E z b) (ev2.comp (d2F E y)) y :=
    ev2.hasFDerivAt.comp y (hasFDerivAt_d1F hF hy)
  have heq : (fun z => d1F E (T z) (T b)) =ᶠ[𝓝 y] fun z => d1F E z b := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact d1F_iso hF T hz b
  exact congrArg (fun L : E →L[ℝ] ℝ => L a) ((h1.congr_of_eventuallyEq heq.symm).unique h2)

theorem d3F_iso (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    (T : E ≃ₗᵢ[ℝ] E) {y : E} (hy : y ≠ 0) (a b c : E) :
    d3F E (T y) (T a) (T b) (T c) = d3F E y a b c := by
  have hTy : T y ≠ 0 := fun h => hy (T.injective (by simpa using h))
  have h1 := (hasFDerivAt_clm_eval
    (hasFDerivAt_clm_eval (hasFDerivAt_d2F hF hTy) (T b)) (T c)).comp y (T : E →L[ℝ] E).hasFDerivAt
  have h2 := hasFDerivAt_clm_eval (hasFDerivAt_clm_eval (hasFDerivAt_d2F hF hy) b) c
  have heq : (fun z => d2F E (T z) (T b) (T c)) =ᶠ[𝓝 y] fun z => d2F E z b c := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact d2F_iso hF T hz b c
  exact congrArg (fun L : E →L[ℝ] ℝ => L a) ((h1.congr_of_eventuallyEq heq.symm).unique h2)

theorem d4F_iso (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    (T : E ≃ₗᵢ[ℝ] E) {y : E} (hy : y ≠ 0) (a b c d : E) :
    d4F E (T y) (T a) (T b) (T c) (T d) = d4F E y a b c d := by
  have hTy : T y ≠ 0 := fun h => hy (T.injective (by simpa using h))
  have h1 := (hasFDerivAt_clm_eval
    (hasFDerivAt_clm_eval
      (hasFDerivAt_clm_eval (hasFDerivAt_d3F hF hTy) (T b)) (T c)) (T d)).comp y
    (T : E →L[ℝ] E).hasFDerivAt
  have h2 := hasFDerivAt_clm_eval
    (hasFDerivAt_clm_eval (hasFDerivAt_clm_eval (hasFDerivAt_d3F hF hy) b) c) d
  have heq : (fun z => d3F E (T z) (T b) (T c) (T d)) =ᶠ[𝓝 y] fun z => d3F E z b c d := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact d3F_iso hF T hz b c d
  exact congrArg (fun L : E →L[ℝ] ℝ => L a) ((h1.congr_of_eventuallyEq heq.symm).unique h2)

theorem d1F_smul (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {r : ℝ} (hr : 0 < r) {y : E} (hy : y ≠ 0) (a : E) :
    d1F E (r • y) a = r * d1F E y a := by
  have hry : r • y ≠ 0 := smul_ne_zero hr.ne' hy
  have h1 : HasFDerivAt (fun z => halfSq E (r • z))
      ((d1F E (r • y)).comp (r • ContinuousLinearMap.id ℝ E)) y :=
    (hasFDerivAt_halfSq hF hry).comp y (r • ContinuousLinearMap.id ℝ E).hasFDerivAt
  have h2 : HasFDerivAt (fun z => r ^ 2 * halfSq E z) ((r ^ 2) • d1F E y) y :=
    (hasFDerivAt_halfSq hF hy).const_mul (r ^ 2)
  have heq : (fun z => halfSq E (r • z)) = fun z => r ^ 2 * halfSq E z := by
    ext z
    simp only [halfSq, norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
    ring
  rw [heq] at h1
  have hu := congrArg (fun L : E →L[ℝ] ℝ => L a) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at hu
  nlinarith

theorem d2F_smul (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {r : ℝ} (hr : 0 < r) {y : E} (hy : y ≠ 0) (a b : E) :
    d2F E (r • y) a b = d2F E y a b := by
  have hry : r • y ≠ 0 := smul_ne_zero hr.ne' hy
  have h1 := (hasFDerivAt_clm_eval (hasFDerivAt_d1F hF hry) b).comp y
    (r • ContinuousLinearMap.id ℝ E).hasFDerivAt
  have h2 := (hasFDerivAt_clm_eval (hasFDerivAt_d1F hF hy) b).const_mul r
  have heq : (fun z => d1F E (r • z) b) =ᶠ[𝓝 y] fun z => r * d1F E z b := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact d1F_smul hF hr hz b
  have hu := congrArg (fun L : E →L[ℝ] ℝ => L a) ((h1.congr_of_eventuallyEq heq.symm).unique h2)
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, map_smul, smul_eq_mul] at hu
  exact mul_left_cancel₀ hr.ne' hu

theorem d3F_smul (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {r : ℝ} (hr : 0 < r) {y : E} (hy : y ≠ 0) (a b c : E) :
    d3F E (r • y) a b c = r⁻¹ * d3F E y a b c := by
  have hry : r • y ≠ 0 := smul_ne_zero hr.ne' hy
  have h1 := (hasFDerivAt_clm_eval
    (hasFDerivAt_clm_eval (hasFDerivAt_d2F hF hry) b) c).comp y
    (r • ContinuousLinearMap.id ℝ E).hasFDerivAt
  have h2 := hasFDerivAt_clm_eval (hasFDerivAt_clm_eval (hasFDerivAt_d2F hF hy) b) c
  have heq : (fun z => d2F E (r • z) b c) =ᶠ[𝓝 y] fun z => d2F E z b c := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact d2F_smul hF hr hz b c
  have hu := congrArg (fun L : E →L[ℝ] ℝ => L a) ((h1.congr_of_eventuallyEq heq.symm).unique h2)
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, map_smul, smul_eq_mul] at hu
  exact (eq_inv_mul_iff_mul_eq₀ hr.ne').2 hu

/-- Euler's identity for 1-homogeneous `DF`: `D²F(y)[y, a] = DF(y)[a]`. -/
theorem d2F_self_left (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) (a : E) : d2F E y y a = d1F E y a := by
  have hray : HasDerivAt (fun r : ℝ => r • y) y (1 : ℝ) := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  have h1 : HasDerivAt (fun r : ℝ => d1F E (r • y) a) (d2F E y y a) (1 : ℝ) := by
    have h1' : HasFDerivAt (fun z => d1F E z a) ((d2F E y).flip a) ((1 : ℝ) • y) := by
      rw [one_smul]; exact hasFDerivAt_clm_eval (hasFDerivAt_d1F hF hy) a
    have hcomp := h1'.comp_hasDerivAt (1 : ℝ) hray
    change HasDerivAt (fun r : ℝ => d1F E (r • y) a) (((d2F E y).flip a) y) (1 : ℝ) at hcomp
    rw [ContinuousLinearMap.flip_apply] at hcomp
    exact hcomp
  have h2 : HasDerivAt (fun r : ℝ => r * d1F E y a) (d1F E y a) (1 : ℝ) := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (d1F E y a)
  have heq : (fun r : ℝ => d1F E (r • y) a) =ᶠ[𝓝 (1 : ℝ)] fun r => r * d1F E y a := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with r hr
    exact d1F_smul hF hr hy a
  exact (h1.congr_of_eventuallyEq heq.symm).unique h2

/-- Euler's identity for 0-homogeneous `D²F`: `D³F(y)[y, a, b] = 0`. -/
theorem d3F_self_left (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {y : E} (hy : y ≠ 0) (a b : E) : d3F E y y a b = 0 := by
  have hray : HasDerivAt (fun r : ℝ => r • y) y (1 : ℝ) := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  have h1 : HasDerivAt (fun r : ℝ => d2F E (r • y) a b) (d3F E y y a b) (1 : ℝ) := by
    have h1' : HasFDerivAt (fun z => d2F E z a b) (((d3F E y).flip a).flip b) ((1 : ℝ) • y) := by
      rw [one_smul]
      exact hasFDerivAt_clm_eval (hasFDerivAt_clm_eval (hasFDerivAt_d2F hF hy) a) b
    have hcomp := h1'.comp_hasDerivAt (1 : ℝ) hray
    change HasDerivAt (fun r : ℝ => d2F E (r • y) a b) ((((d3F E y).flip a).flip b) y) (1 : ℝ) at hcomp
    rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply] at hcomp
    exact hcomp
  have h2 : HasDerivAt (fun _ : ℝ => d2F E y a b) 0 (1 : ℝ) := hasDerivAt_const (1 : ℝ) _
  have heq : (fun r : ℝ => d2F E (r • y) a b) =ᶠ[𝓝 (1 : ℝ)] fun _ => d2F E y a b := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with r hr
    exact d2F_smul hF hr hy a b
  exact (h1.congr_of_eventuallyEq heq.symm).unique h2

/-- Identification of `d1F E y` with the norming functional `‖y‖ • J (‖y‖⁻¹ • y)`. -/
theorem d1F_eq_norm_smul_J {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    {J : E → StrongDual ℝ E} (hJ : ∀ x : E, ‖x‖ = 1 → ‖J x‖ ≤ 1 ∧ J x x = 1)
    {y : E} (_hy : y ≠ 0) : d1F E y = ‖y‖ • J (‖y‖⁻¹ • y) := by
  have h := hasFDerivAt_half_norm_sq_of_lt hLT hJ y
  have heq : halfSq E = fun w => ‖w‖ ^ 2 / 2 := by ext w; simp [halfSq]; ring
  rw [d1F, heq]
  exact h.fderiv

/-- `DF(y)[S y] = 0` for every skew-Hermitian operator `S ∈ Z(E)` and `y ≠ 0`. -/
theorem d1F_skew [CompleteSpace E] {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) {y : E} (hy : y ≠ 0) :
    d1F E y (S y) = 0 := by
  obtain ⟨J, hJ, -⟩ := lt_exists_J hLT
  rw [d1F_eq_norm_smul_J hLT hJ hy]
  have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy
  set u : E := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos, inv_mul_cancel₀ hypos.ne']
  have hyu : y = ‖y‖ • u := by rw [smul_smul, mul_inv_cancel₀ hypos.ne', one_smul]
  change ‖y‖ * J u (S y) = 0
  rw [hyu, map_smul, map_smul, smul_eq_mul,
    exp_skew_state_zero hS hu (hJ u hu).1 (hJ u hu).2, mul_zero, mul_zero]

/-- First derivative of `DF(y)[S y] = 0`: `D²F(y)[a, S y] + DF(y)[S a] = 0`. -/
theorem d2F_skew [CompleteSpace E] {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) {y : E} (hy : y ≠ 0) (a : E) :
    d2F E y a (S y) + d1F E y (S a) = 0 := by
  have hd := (hasFDerivAt_d1F hF hy).clm_apply S.hasFDerivAt
  have hzero : HasFDerivAt (fun z => d1F E z (S z)) (0 : E →L[ℝ] ℝ) y := by
    refine (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact d1F_skew hLT hS hz
  have hu := congrArg (fun L : E →L[ℝ] ℝ => L a) (hd.unique hzero)
  simpa [add_comm] using hu

/-- Second derivative of `DF(y)[S y] = 0`:
`D³F(y)[b, a, S y] + D²F(y)[a, S b] + D²F(y)[b, S a] = 0`. -/
theorem d3F_skew [CompleteSpace E] {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) {y : E} (hy : y ≠ 0) (a b : E) :
    d3F E y b a (S y) + d2F E y a (S b) + d2F E y b (S a) = 0 := by
  have hd1 := (hasFDerivAt_clm_eval (hasFDerivAt_d2F hF hy) a).clm_apply S.hasFDerivAt
  have hd2 := hasFDerivAt_clm_eval (hasFDerivAt_d1F hF hy) (S a)
  have hd := hd1.add hd2
  have hzero : HasFDerivAt (fun z => d2F E z a (S z) + d1F E z (S a)) (0 : E →L[ℝ] ℝ) y := by
    refine (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact d2F_skew hLT hF hS hz a
  have hu := congrArg (fun L : E →L[ℝ] ℝ => L b) (hd.unique hzero)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply] at hu
  linarith

/-- Third derivative of `DF(y)[S y] = 0`:
`D⁴F(y)[c, b, a, S y] + D³F(y)[b, a, S c] + D³F(y)[c, a, S b] + D³F(y)[c, b, S a] = 0`. -/
theorem d4F_skew [CompleteSpace E] {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {S : E →L[ℝ] E} (hS : IsExpSkewHermitian S) {y : E} (hy : y ≠ 0) (a b c : E) :
    d4F E y c b a (S y) + d3F E y b a (S c) + d3F E y c a (S b) + d3F E y c b (S a) = 0 := by
  have hd1 := (hasFDerivAt_clm_eval
    (hasFDerivAt_clm_eval (hasFDerivAt_d3F hF hy) b) a).clm_apply S.hasFDerivAt
  have hd2 := hasFDerivAt_clm_eval (hasFDerivAt_clm_eval (hasFDerivAt_d2F hF hy) a) (S b)
  have hd3 := hasFDerivAt_clm_eval (hasFDerivAt_clm_eval (hasFDerivAt_d2F hF hy) b) (S a)
  have hd := (hd1.add hd2).add hd3
  have hzero : HasFDerivAt (fun z => d3F E z b a (S z) + d2F E z a (S b) + d2F E z b (S a))
      (0 : E →L[ℝ] ℝ) y := by
    refine (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact d3F_skew hLT hF hS hz a b
  have hu := congrArg (fun L : E →L[ℝ] ℝ => L c) (hd.unique hzero)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply] at hu
  linarith

/-- Any function with zero Fréchet derivative on `E \ {0}` (`dim E ≥ 2`) is constant on `E \ {0}`. -/
private theorem const_on_ne_zero_of_fderiv_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hdim : 1 < Module.rank ℝ E) {x₀ : E} (hx₀0 : x₀ ≠ 0)
    (g : E → F) (hg : ∀ z : E, z ≠ 0 → HasFDerivAt g (0 : E →L[ℝ] F) z) :
    ∀ y : E, y ≠ 0 → g y = g x₀ := by
  have hseg : ∀ a b : E, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ≠ 0) → g b = g a := by
    intro a b hne
    let γ : ℝ → E := fun t => (1 - t) • a + t • b
    have hγ : ∀ t : ℝ, HasDerivAt γ (b - a) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) • a) ((-1 : ℝ) • a) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const a
      have h2 : HasDerivAt (fun s : ℝ => s • b) ((1 : ℝ) • b) t := by
        simpa using (hasDerivAt_id t).smul_const b
      have h12 : HasDerivAt (fun s : ℝ => (1 - s) • a + s • b) ((-1 : ℝ) • a + (1 : ℝ) • b) t :=
        h1.add h2
      have hd : (-1 : ℝ) • a + (1 : ℝ) • b = b - a := by
        rw [neg_one_smul, one_smul, sub_eq_add_neg, add_comm]
      rwa [hd] at h12
    have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (g ∘ γ) 0 t := fun t ht => by
      simpa using (hg (γ t) (hne t ht)).comp_hasDerivAt t (hγ t)
    have hnorm0 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := 0)
      (fun t ht => (hd t ht).differentiableAt)
      (fun t ht => by rw [(hd t ht).deriv, norm_zero])
      (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      (⟨by norm_num, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
    rw [zero_mul] at hnorm0
    have h0 : (g ∘ γ) 1 - (g ∘ γ) 0 = 0 := norm_eq_zero.1 (le_antisymm hnorm0 (norm_nonneg _))
    simpa [γ, sub_eq_zero] using h0
  have hnot_span : ∀ a b : E, a ≠ 0 → b ∉ Submodule.span ℝ ({a} : Set E) → g b = g a := by
    intro a b ha hb
    refine hseg a b fun t ht h0 => ?_
    by_cases ht0 : t = 0
    · subst ht0; simp at h0; exact ha h0
    · apply hb
      rw [Submodule.mem_span_singleton]
      refine ⟨-((1 - t) / t), ?_⟩
      have htb : t • b = -(1 - t) • a := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
      have := congrArg (fun v => t⁻¹ • v) htb
      simp only [smul_smul, inv_mul_cancel₀ ht0, one_smul] at this
      rw [this]; congr 1; ring
  have hex_w : ∃ w : E, w ∉ Submodule.span ℝ ({x₀} : Set E) := by
    by_contra h; push Not at h
    classical
    let b := Module.Basis.ofVectorSpace ℝ E
    have hrank : 1 < Cardinal.mk (Module.Basis.ofVectorSpaceIndex ℝ E) := by
      rwa [b.mk_eq_rank'']
    have : Nontrivial (Module.Basis.ofVectorSpaceIndex ℝ E) :=
      Cardinal.one_lt_iff_nontrivial.1 hrank
    obtain ⟨i, j, hij⟩ := exists_pair_ne (Module.Basis.ofVectorSpaceIndex ℝ E)
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.1 (h (b i))
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.1 (h (b j))
    have hcomb : c₂ • b i + (-c₁) • b j = 0 := by
      rw [← hc₁, ← hc₂, smul_smul, smul_smul, neg_mul, mul_comm c₁ c₂, neg_smul, add_neg_cancel]
    have hsum : ∑ k ∈ ({i, j} : Finset _), (if k = i then c₂ else -c₁) • b k = 0 := by
      rw [Finset.sum_pair hij]
      simp only [ite_true, hij.symm, ite_false]
      exact hcomb
    have hlin := linearIndependent_iff'.1 b.linearIndependent ({i, j} : Finset _)
      (fun k => if k = i then c₂ else -c₁) hsum
    have hc₂0 : c₂ = 0 := by
      have := hlin i (Finset.mem_insert_self i {j}); simpa using this
    have hbj0 : b j = 0 := by rw [← hc₂, hc₂0, zero_smul]
    exact b.ne_zero j hbj0
  obtain ⟨w, hw⟩ := hex_w
  intro y hy
  by_cases hyS : y ∈ Submodule.span ℝ ({x₀} : Set E)
  · rw [Submodule.mem_span_singleton] at hyS
    obtain ⟨c, rfl⟩ := hyS
    have hc : c ≠ 0 := fun h => hy (by simp [h])
    have hw_y : w ∉ Submodule.span ℝ ({c • x₀} : Set E) := by
      intro hmem; apply hw
      rw [Submodule.mem_span_singleton] at hmem ⊢
      obtain ⟨d, hd⟩ := hmem
      exact ⟨d * c, by rwa [mul_smul]⟩
    exact (hnot_span (c • x₀) w hy hw_y).symm.trans (hnot_span x₀ w hx₀0 hw)
  · exact hnot_span x₀ y hx₀0 hyS

/-- **Proposition A1.1(3).** Let `E` be a real `Λ`-LT Banach space of dimension `≥ 2`
with `F = halfSq E` smooth off zero. If `D³F(x₀)` vanishes on `(ker DF(x₀))³` at a
single unit vector `x₀`, then `E` is isometric to a Hilbert space. -/
theorem isIsometricToHilbert_of_d3F_zero [CompleteSpace E]
    (hdim : 1 < Module.rank ℝ E) {Λ : ℝ} (hLT : IsLipschitzTransitive E Λ)
    (hF : ContDiffOn ℝ ⊤ (halfSq E) {y : E | y ≠ 0})
    {x₀ : E} (hx₀ : ‖x₀‖ = 1)
    (hC0 : ∀ a b c : E, d1F E x₀ a = 0 → d1F E x₀ b = 0 → d1F E x₀ c = 0 →
      d3F E x₀ a b c = 0) :
    IsIsometricToHilbert ℝ E := by
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  obtain ⟨J, hJ, -⟩ := lt_exists_J hLT
  have hd1_x₀ : d1F E x₀ x₀ = 1 := by
    rw [d1F_eq_norm_smul_J hLT hJ hx₀0, hx₀, inv_one, one_smul, one_smul]
    exact (hJ x₀ hx₀).2
  -- Step 1: `d3F E x₀ = 0` on all of `E³` via decomposition `u = d1F x₀ u • x₀ + (u - d1F x₀ u • x₀)`.
  have hd3_x₀ : d3F E x₀ = 0 := by
    ext a b c
    let pa : E := a - d1F E x₀ a • x₀
    let pb : E := b - d1F E x₀ b • x₀
    let pc : E := c - d1F E x₀ c • x₀
    have hpa : d1F E x₀ pa = 0 := by simp [pa, map_sub, map_smul, hd1_x₀]
    have hpb : d1F E x₀ pb = 0 := by simp [pb, map_sub, map_smul, hd1_x₀]
    have hpc : d1F E x₀ pc = 0 := by simp [pc, map_sub, map_smul, hd1_x₀]
    have ha : a = d1F E x₀ a • x₀ + pa := by simp [pa]
    have hb : b = d1F E x₀ b • x₀ + pb := by simp [pb]
    have hc : c = d1F E x₀ c • x₀ + pc := by simp [pc]
    have h1 : ∀ u v, d3F E x₀ x₀ u v = 0 := d3F_self_left hF hx₀0
    have h2 : ∀ u v, d3F E x₀ u x₀ v = 0 := fun u v => by
      rw [d3F_symm12 hF hx₀0]; exact h1 u v
    have h3 : ∀ u v, d3F E x₀ u v x₀ = 0 := fun u v => by
      rw [d3F_symm23 hF hx₀0]; exact h2 u v
    rw [ha, map_add, map_smul, add_apply, smul_apply, add_apply, smul_apply, h1, smul_zero, zero_add]
    rw [hb, map_add, map_smul, add_apply, smul_apply, h2, smul_zero, zero_add]
    rw [hc, map_add, map_smul, h3, smul_zero, zero_add]
    exact hC0 pa pb pc hpa hpb hpc
  -- Step 2: `d3F E y = 0` for every `y ≠ 0` by homogeneity and `Iso(E)`-transitivity.
  have hd3_all : ∀ y : E, y ≠ 0 → d3F E y = 0 := by
    intro y hy
    have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy
    set u : E := ‖y‖⁻¹ • y
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos, inv_mul_cancel₀ hypos.ne']
    have hyu : y = ‖y‖ • u := by rw [smul_smul, mul_inv_cancel₀ hypos.ne', one_smul]
    obtain ⟨T, hTx, -⟩ := hLT x₀ u hx₀ hu
    ext a b c
    rw [hyu, d3F_smul hF hypos (by intro h; simp [h] at hu), ← hTx]
    have hT := d3F_iso hF T hx₀0 (T.symm a) (T.symm b) (T.symm c)
    simp only [T.apply_symm_apply, hd3_x₀, zero_apply] at hT
    rw [hT, mul_zero]
    rfl
  -- Step 3: `D²F` is constant on `E \ {0}`.
  have hd2_const : ∀ y : E, y ≠ 0 → d2F E y = d2F E x₀ :=
    const_on_ne_zero_of_fderiv_zero hdim hx₀0 (d2F E) fun z hz => by
      have h := hasFDerivAt_d2F hF hz
      rwa [hd3_all z hz] at h
  -- Step 4: `F(y) - (1/2) D²F(x₀)[y, y]` has zero derivative on `E \ {0}`, hence is `0`.
  let Q : E → ℝ := fun y => halfSq E y - (1 / 2 : ℝ) * d2F E x₀ y y
  have hQ_deriv : ∀ y : E, y ≠ 0 → HasFDerivAt Q (0 : E →L[ℝ] ℝ) y := by
    intro y hy
    have h1 : HasFDerivAt (halfSq E) (d1F E y) y := hasFDerivAt_halfSq hF hy
    have h2 : HasFDerivAt (fun z => d2F E x₀ z z)
        (d2F E x₀ y + (d2F E x₀).flip y) y := by
      simpa using (d2F E x₀).hasFDerivAt.clm_apply (hasFDerivAt_id y)
    have h2' : HasFDerivAt (fun z => (1 / 2 : ℝ) * d2F E x₀ z z)
        ((1 / 2 : ℝ) • (d2F E x₀ y + (d2F E x₀).flip y)) y := h2.const_mul (1 / 2)
    have hsub := h1.sub h2'
    convert hsub using 1
    ext a
    simp only [zero_apply, sub_apply, smul_apply, add_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [d2F_symm hF hx₀0 a y, ← hd2_const y hy, d2F_self_left hF hy a]
    ring
  have hQx₀ : Q x₀ = 0 := by
    simp only [Q, halfSq, hx₀, one_pow, mul_one, d2F_self_left hF hx₀0 x₀, hd1_x₀, sub_self]
  have hQ_zero : ∀ y : E, y ≠ 0 → Q y = 0 := fun y hy => by
    rw [← hQx₀]
    exact const_on_ne_zero_of_fderiv_zero hdim hx₀0 Q hQ_deriv y hy
  have hnorm_sq : ∀ y : E, ‖y‖ * ‖y‖ = d2F E x₀ y y := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp
    · have h0 := hQ_zero y hy
      simp only [Q, halfSq, sq] at h0
      linarith
  have hpar : ∀ a b : E,
      ‖a + b‖ * ‖a + b‖ + ‖a - b‖ * ‖a - b‖ = 2 * (‖a‖ * ‖a‖ + ‖b‖ * ‖b‖) := by
    intro a b
    rw [hnorm_sq, hnorm_sq, hnorm_sq, hnorm_sq]
    simp only [map_add, map_sub, add_apply, sub_apply]
    ring
  let inst : InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ hpar
  exact ⟨E, inferInstance, inst, inferInstance, ⟨LinearIsometryEquiv.refl ℝ E⟩⟩

end InvarianceAndHomogeneity

end MicrotransitiveBanachSpacesAreHilbert.Problem15

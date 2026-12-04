/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BInfiniteIsotropy

/-!
# Proposition A1.5(2): Infinite-Dimensional Isotropy (Main Proof)

Proves `isotropy_infinite_dim`: if `X` is an infinite-dimensional uniformly smooth real Banach
space and `g ⊆ Z(X)` is a norm-closed real Lie subalgebra acting `Λ₀`-uniformly infinitesimally
transitively on `S_X`, then `k_{x₀}(g) = {K ∈ g | K x₀ = 0}` is infinite-dimensional for every
unit vector `x₀ ∈ S_X`.

The proof proceeds by strong induction on `d = dim_ℝ k_{x₀}(g)`:
1. `d = 0` is impossible by `BoundedBelowDimStatement` (Lemma 6).
2. Ultrapowers preserve `d` (`k_{x̂₀}(g_𝒰) = diag(k_{x₀})`) and `g_𝒰` is Hilbertian, hence
   reflexive; `LorchReflexiveMeanErgodic` rules out `0 ∈ σ_ess(K|_{V_{x₀}})` for every
   nonzero `K ∈ k_{x₀}` via descent to `ker(K^𝒰)` with isotropy dimension `≤ d - 1`.
3. `exists_joint_ess_approx_eigvec` forces 1-dimensional centralizers inside `k_{x₀}`, so
   `finiteDim_lie_one_or_su2_of_1d_centralizer` leaves only `k_{x₀} ≅ su(2)` or `k_{x₀} = ℝ K₀`.
4. `k_{x₀} ≅ su(2)` is killed via `su2_exp_pi_fix_finite_of_ker_finite` and simplicity of `su(2)`.
5. `k_{x₀} = ℝ K₀` is killed via essential spectral radius `ω > 0`, 3 commuting elements in
   `g_𝒰`, `DixmierAbelianUnitarization`, and `exists_joint_approx_eigvec` in `(X^𝒰)^𝒱`.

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

section Helpers

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Apply a continuous linear map termwise to a bounded sequence. -/
private noncomputable def BoundedSeq.mapCLM {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (y : BoundedSeq E) : BoundedSeq F :=
  ⟨fun n => T (y.seq n),
    ⟨‖T‖ * Classical.choose y.bdd,
      mul_nonneg (norm_nonneg T) (Classical.choose_spec y.bdd).1,
      fun n => (T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((Classical.choose_spec y.bdd).2 n) (norm_nonneg T))⟩⟩

/-- Any real-linear map from a finite-dimensional normed space is bounded. -/
private theorem exists_bound_of_finiteDim
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, ‖f x‖ ≤ C * ‖x‖ := by
  let g := f.toContinuousLinearMap
  refine ⟨‖g‖ + 1, by positivity, fun x => ?_⟩
  have h : ‖f x‖ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
  nlinarith [norm_nonneg x]

/-- The image of a finite-dimensional real submodule under a linear map is finite-dimensional. -/
private theorem finite_submodule_map {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (S : Submodule ℝ E) [Module.Finite ℝ S] :
    Module.Finite ℝ (S.map f) := by
  let g : S →ₗ[ℝ] S.map f :=
    { toFun := fun x => ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (map_add f a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul f c a.1) }
  exact Module.Finite.of_surjective g fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩

private theorem hc_norm_re_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (z : Hc H) : ‖z.re‖ ≤ ‖z‖ := by
  have := Hc.norm_sq_eq z
  nlinarith [norm_nonneg z, norm_nonneg z.re, sq_nonneg ‖z.im‖]

private theorem hc_norm_im_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (z : Hc H) : ‖z.im‖ ≤ ‖z‖ := by
  have := Hc.norm_sq_eq z
  nlinarith [norm_nonneg z, norm_nonneg z.im, sq_nonneg ‖z.re‖]

private theorem complex_linind_of_not_mem_span
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    {z₁ z₂ z₃ : M} (hz₁ : z₁ ≠ 0)
    (hz₂ : z₂ ∉ Submodule.span ℂ ({z₁} : Set M))
    (hz₃ : z₃ ∉ Submodule.span ℂ ({z₁, z₂} : Set M))
    {c : Fin 3 → ℝ}
    (hZ0 : (c 0 : ℂ) • z₁ + (c 1 : ℂ) • z₂ + (c 2 : ℂ) • z₃ = 0) :
    ∀ i : Fin 3, c i = 0 := by
  have hc2 : c 2 = 0 := by
    by_contra h2
    have h2C : (c 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
    apply hz₃
    have h1 : (c 2 : ℂ) • z₃ = -((c 0 : ℂ) • z₁ + (c 1 : ℂ) • z₂) :=
      eq_neg_of_add_eq_zero_right hZ0
    have h2' := congrArg (fun q => (c 2 : ℂ)⁻¹ • q) h1
    simp only [smul_smul, inv_mul_cancel₀ h2C, one_smul, smul_add, neg_add, ← neg_smul] at h2'
    rw [h2']
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hc1 : c 1 = 0 := by
    by_contra h1
    have h1C : (c 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
    apply hz₂
    rw [hc2, Complex.ofReal_zero, zero_smul, add_zero] at hZ0
    have h1' := congrArg (fun q => (c 1 : ℂ)⁻¹ • q) (eq_neg_of_add_eq_zero_right hZ0)
    simp only [smul_smul, inv_mul_cancel₀ h1C, one_smul, ← neg_smul] at h1'
    rw [h1']
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hc0 : c 0 = 0 := by
    simp only [hc1, hc2, Complex.ofReal_zero, zero_smul, add_zero] at hZ0
    exact Complex.ofReal_eq_zero.1 ((smul_eq_zero.1 hZ0).resolve_right hz₁)
  intro ⟨i, _⟩
  match i with
  | 0 => exact hc0
  | 1 => exact hc1
  | 2 => exact hc2

private theorem banach_bounded_inverse
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ (c : ℝ) x, f (c • x) = c • f x)
    (C : ℝ) (hf_le : ∀ x, ‖f x‖ ≤ C * ‖x‖)
    (hf_bij : Function.Bijective f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : E, ‖x‖ ≤ M * ‖f x‖ := by
  let fLin : E →ₗ[ℝ] F :=
    { toFun := f, map_add' := hf_add, map_smul' := hf_smul }
  let fCLM := LinearMap.mkContinuous fLin C hf_le
  let e : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective fLin hf_bij).toContinuousLinearEquivOfContinuous
      (by exact fCLM.continuous)
  refine ⟨‖e.symm.toContinuousLinearMap‖ + 1, by positivity, fun x => ?_⟩
  have h : ‖e.symm (f x)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖f x‖ :=
    e.symm.toContinuousLinearMap.le_opNorm (f x)
  have heq : e.symm (f x) = x := e.symm_apply_apply x
  rw [heq] at h
  nlinarith [norm_nonneg (f x)]

omit [CompleteSpace X] in
/-- The isotropy set `{K ∈ g | K x₀ = 0}` of a norm-closed real Lie subalgebra is again a
norm-closed real Lie subalgebra. -/
theorem isNormClosedLieSubalgebra_isotropySet {g : Set (X →L[ℝ] X)}
    (hg_lie : IsNormClosedLieSubalgebra g) {x₀ : X} :
    IsNormClosedLieSubalgebra (isotropySet g x₀) := by
  refine ⟨?_, ⟨hg_lie.2.1, rfl⟩,
    fun A hA B hB => ⟨hg_lie.2.2.1 A hA.1 B hB.1, by simp [hA.2, hB.2]⟩,
    fun c A hA => ⟨hg_lie.2.2.2.1 c A hA.1, by simp [hA.2]⟩,
    fun A hA B hB => ⟨hg_lie.2.2.2.2 A hA.1 B hB.1, by
      change A (B x₀) - B (A x₀) = 0
      rw [hA.2, hB.2, map_zero, map_zero, sub_self]⟩⟩
  have hEq : isotropySet g x₀ = g ∩ (ContinuousLinearMap.apply ℝ X x₀) ⁻¹' {0} := by
    ext K; rfl
  rw [hEq]
  exact hg_lie.1.inter (isClosed_singleton.preimage (ContinuousLinearMap.apply ℝ X x₀).continuous)

/-- Given a norm-closed real Lie subalgebra `g ⊆ Z(X)` acting `Λ`-UIT on `S_X`, a unit vector
`x₀` with norming functional `f₀` (`‖f₀‖ ≤ 1`, `f₀ x₀ = 1`), and finite-dimensional isotropy
`k_{x₀}(g)`, produces a bounded idempotent `PK` on `X →L[ℝ] X` with range `isotropySet g x₀`
and a bounded linear right-inverse `lift : ker f₀ →ₗ[ℝ] (X →L[ℝ] X)` of `S ↦ S x₀` landing in
`g ∩ ker PK` with `‖S - PK S‖ ≤ M * ‖S x₀‖` for all `S ∈ g`. -/
private theorem exists_isotropy_split
    {g : Set (X →L[ℝ] X)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    {Λ : ℝ} (hg_uit : IsUniformInfTransitive g Λ)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1)
    (hKfin : Module.Finite ℝ (lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)))
    (f₀ : StrongDual ℝ X) (hf₀1 : ‖f₀‖ ≤ 1) (hf₀x : f₀ x₀ = 1) :
    ∃ (PK : (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X))
      (lift : LinearMap.ker (f₀ : X →ₗ[ℝ] ℝ) →ₗ[ℝ] (X →L[ℝ] X)) (M : ℝ),
      0 < M ∧
      PK * PK = PK ∧
      LinearMap.range (PK : (X →L[ℝ] X) →ₗ[ℝ] (X →L[ℝ] X)) =
        lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie) ∧
      (∀ v, lift v ∈ g ∧ PK (lift v) = 0 ∧ lift v x₀ = v.1 ∧ ‖lift v‖ ≤ M * ‖v‖) ∧
      (∀ S (hSg : S ∈ g),
        lift ⟨S x₀, exp_skew_state_zero (hg_skew S hSg) hx₀ hf₀1 hf₀x⟩ = S - PK S) ∧
      (∀ S ∈ g, ‖S - PK S‖ ≤ M * ‖S x₀‖) := by
  let Kiso := lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)
  have : Module.Finite ℝ Kiso := hKfin
  obtain ⟨PK, hPK_id, hPK_ran⟩ := exists_closed_proj_of_finiteDimensional Kiso
  have hPK_mem : ∀ S : X →L[ℝ] X, PK S ∈ isotropySet g x₀ := fun S => by
    have hmem : PK S ∈ Kiso := hPK_ran ▸ ⟨S, rfl⟩
    exact hmem
  let W : Submodule ℝ (X →L[ℝ] X) :=
    lieSubmodule g hg_lie ⊓ LinearMap.ker (PK : (X →L[ℝ] X) →ₗ[ℝ] (X →L[ℝ] X))
  have hW_closed : IsClosed (W : Set (X →L[ℝ] X)) :=
    hg_lie.1.inter (ContinuousLinearMap.isClosed_ker PK)
  have : CompleteSpace W := hW_closed.completeSpace_coe
  let V : Submodule ℝ X := LinearMap.ker (f₀ : X →ₗ[ℝ] ℝ)
  have hV_closed : IsClosed (V : Set X) := ContinuousLinearMap.isClosed_ker f₀
  have : CompleteSpace V := hV_closed.completeSpace_coe
  let evW_lin : W →ₗ[ℝ] V :=
    { toFun := fun w => ⟨w.1 x₀, exp_skew_state_zero (hg_skew w.1 w.2.1) hx₀ hf₀1 hf₀x⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hevW_le : ∀ w : W, ‖evW_lin w‖ ≤ 1 * ‖w‖ := fun w => by
    change ‖w.1 x₀‖ ≤ 1 * ‖w.1‖
    rw [one_mul]
    simpa [hx₀] using w.1.le_opNorm x₀
  have hevW_bij : Function.Bijective evW_lin := by
    constructor
    · intro w₁ w₂ h
      have hdiff_g : w₁.1 - w₂.1 ∈ g := by
        rw [sub_eq_add_neg]
        exact hg_lie.2.2.1 _ w₁.2.1 _ (by simpa [neg_smul] using hg_lie.2.2.2.1 (-1) _ w₂.2.1)
      have hdiff_x0 : (w₁.1 - w₂.1) x₀ = 0 := sub_eq_zero.2 (congrArg Subtype.val h)
      have hdiff_K : w₁.1 - w₂.1 ∈ Kiso := ⟨hdiff_g, hdiff_x0⟩
      have hPK_eq : PK (w₁.1 - w₂.1) = w₁.1 - w₂.1 := by
        rw [← hPK_ran] at hdiff_K; obtain ⟨u, hu⟩ := hdiff_K
        rw [← hu]; exact DFunLike.congr_fun hPK_id u
      have hPK_0 : PK (w₁.1 - w₂.1) = 0 := by
        rw [map_sub, show PK w₁.1 = 0 from w₁.2.2, show PK w₂.1 = 0 from w₂.2.2, sub_zero]
      exact Subtype.ext (sub_eq_zero.1 (hPK_eq.symm.trans hPK_0))
    · intro v
      obtain ⟨S, hSg, hSx, -⟩ := hg_uit x₀ f₀ hx₀ hf₀1 hf₀x v.1 v.2
      have hSPK_g : S - PK S ∈ g := by
        rw [sub_eq_add_neg]
        exact hg_lie.2.2.1 S hSg _ (by simpa [neg_smul] using hg_lie.2.2.2.1 (-1) _ (hPK_mem S).1)
      have hSPK_ker : PK (S - PK S) = 0 := by
        rw [map_sub, show PK (PK S) = PK S from DFunLike.congr_fun hPK_id S, sub_self]
      refine ⟨⟨S - PK S, ⟨hSPK_g, hSPK_ker⟩⟩, Subtype.ext ?_⟩
      change (S - PK S) x₀ = v.1
      rw [sub_apply, hSx, (hPK_mem S).2, sub_zero]
  let evWeq : W ≃ₗ[ℝ] V := LinearEquiv.ofBijective evW_lin hevW_bij
  obtain ⟨M, hM_pos, hM_le⟩ := banach_bounded_inverse (fun w : W => evW_lin w)
    (fun a b => evW_lin.map_add a b) (fun c a => evW_lin.map_smul c a) 1 hevW_le hevW_bij
  let lift : V →ₗ[ℝ] (X →L[ℝ] X) :=
    { toFun := fun v => (evWeq.symm v).1
      map_add' := fun a b => congrArg Subtype.val (evWeq.symm.map_add a b)
      map_smul' := fun c a => congrArg Subtype.val (evWeq.symm.map_smul c a) }
  have hlift_spec : ∀ v : V, lift v ∈ g ∧ PK (lift v) = 0 ∧ lift v x₀ = v.1 ∧ ‖lift v‖ ≤ M * ‖v‖ := fun v =>
    ⟨(evWeq.symm v).2.1, (evWeq.symm v).2.2,
     congrArg Subtype.val (evWeq.apply_symm_apply v),
     by
       have h := hM_le (evWeq.symm v)
       have heq : evW_lin (evWeq.symm v) = v := evWeq.apply_symm_apply v
       rw [heq] at h; exact h⟩
  have hlift_eq : ∀ S (hSg : S ∈ g),
      lift ⟨S x₀, exp_skew_state_zero (hg_skew S hSg) hx₀ hf₀1 hf₀x⟩ = S - PK S := fun S hSg => by
    have hSPK_g : S - PK S ∈ g := by
      rw [sub_eq_add_neg]
      exact hg_lie.2.2.1 S hSg _ (by simpa [neg_smul] using hg_lie.2.2.2.1 (-1) _ (hPK_mem S).1)
    have hSPK_ker : PK (S - PK S) = 0 := by
      rw [map_sub, show PK (PK S) = PK S from DFunLike.congr_fun hPK_id S, sub_self]
    let w : W := ⟨S - PK S, ⟨hSPK_g, hSPK_ker⟩⟩
    have hev : evW_lin w = ⟨S x₀, exp_skew_state_zero (hg_skew S hSg) hx₀ hf₀1 hf₀x⟩ := by
      apply Subtype.ext; change (S - PK S) x₀ = S x₀; rw [sub_apply, (hPK_mem S).2, sub_zero]
    change (evWeq.symm ⟨S x₀, _⟩).1 = w.1
    rw [← hev]
    exact congrArg Subtype.val (evWeq.symm_apply_apply w)
  refine ⟨PK, lift, M, hM_pos, hPK_id, hPK_ran, hlift_spec, hlift_eq, fun S hSg => ?_⟩
  rw [← hlift_eq S hSg]
  exact (hlift_spec _).2.2.2

/-- If `g ⊆ Z(X)` is norm-closed, `Λ`-UIT, has finite-dimensional isotropy at `x₀`, and `X` is
isomorphic to a real Hilbert space `H`, then `lieSubmodule g hg_lie` is isomorphic to a real
Hilbert space, hence reflexive. -/
private theorem lieSubmodule_reflexive_of_finite_isotropy
    {g : Set (X →L[ℝ] X)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    {Λ : ℝ} (hg_uit : IsUniformInfTransitive g Λ)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1)
    (hKfin : Module.Finite ℝ (lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)))
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : X ≃L[ℝ] H) (f : StrongDual ℝ X) (hf1 : ‖f‖ ≤ 1) (hfx : f x₀ = 1) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lieSubmodule g hg_lie)) := by
  let LU := lieSubmodule g hg_lie
  let Kiso := lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)
  have : Module.Finite ℝ Kiso := hKfin
  obtain ⟨PK, lift, M, hM_pos, hPK_id, hPK_ran, hlift, hlift_eq, -⟩ :=
    exists_isotropy_split hg_lie hg_skew hg_uit hx₀ hKfin f hf1 hfx
  let V := LinearMap.ker (f : X →ₗ[ℝ] ℝ)
  let HV : Submodule ℝ H := V.map e.toLinearMap
  have hHV_closed : IsClosed (HV : Set H) := by
    have heq : (HV : Set H) = e.symm ⁻¹' (V : Set X) := by
      ext h; constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hx; exact ⟨e.symm h, hx, e.apply_symm_apply h⟩
    rw [heq]; exact (ContinuousLinearMap.isClosed_ker f).preimage e.symm.continuous
  have : CompleteSpace HV := hHV_closed.completeSpace_coe
  let bK := Module.finBasis ℝ Kiso
  let FK : PosDefForm Kiso :=
    { form :=
        { toFun := fun u =>
            { toFun := fun v => ∑ i, bK.repr u i * bK.repr v i
              map_add' := fun v₁ v₂ => by simp [map_add, mul_add, Finset.sum_add_distrib]
              map_smul' := fun c v => by
                simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                  RingHom.id_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring }
          map_add' := fun u₁ u₂ => by
            ext v; change ∑ i, bK.repr (u₁ + u₂) i * bK.repr v i = _
            simp [map_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            ext v; change ∑ i, bK.repr (c • u) i * bK.repr v i = c * ∑ i, bK.repr u i * bK.repr v i
            simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring }
      symm := fun u v => by
        change ∑ i, bK.repr u i * bK.repr v i = ∑ i, bK.repr v i * bK.repr u i
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      pos := fun u hu => by
        change 0 < ∑ i, bK.repr u i * bK.repr u i
        have hex : ∃ i, bK.repr u i ≠ 0 := by
          by_contra hall; push Not at hall
          exact hu (bK.repr.injective (by rw [map_zero]; exact Finsupp.ext fun i => hall i))
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i₀, Finset.mem_univ i₀,
          mul_self_pos.2 hi₀⟩ }
  let eKH : Kiso ≃L[ℝ] FormHilb FK := (FormHilb.toLinearEquiv FK).symm.toContinuousLinearEquiv
  have hHV_V : ∀ v : HV, e.symm v.1 ∈ V := fun v => by
    obtain ⟨y, hy, heq⟩ := v.2
    have heq' : e y = v.1 := heq
    rw [← heq', e.symm_apply_apply]; exact hy
  let liftH_lin : HV →ₗ[ℝ] (X →L[ℝ] X) :=
    { toFun := fun v => lift ⟨e.symm v.1, hHV_V v⟩
      map_add' := fun a b => by
        have h1 : (⟨e.symm (a + b).1, hHV_V (a + b)⟩ : V) =
            ⟨e.symm a.1, hHV_V a⟩ + ⟨e.symm b.1, hHV_V b⟩ := Subtype.ext (e.symm.map_add a.1 b.1)
        rw [h1, lift.map_add]
      map_smul' := fun c a => by
        have h1 : (⟨e.symm (c • a).1, hHV_V (c • a)⟩ : V) =
            c • ⟨e.symm a.1, hHV_V a⟩ := Subtype.ext (e.symm.map_smul c a.1)
        rw [h1, lift.map_smul]; rfl }
  let liftH_clm := LinearMap.mkContinuous liftH_lin (M * ‖(e.symm : H →L[ℝ] X)‖) fun v =>
    ((hlift ⟨e.symm v.1, hHV_V v⟩).2.2.2).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((e.symm : H →L[ℝ] X).le_opNorm v.1) hM_pos.le)
  let splitLU : LU ≃L[ℝ] (Kiso × HV) :=
    { toFun := fun S => (⟨PK S.1, by dsimp only [Kiso]; rw [← hPK_ran]; exact ⟨S.1, rfl⟩⟩,
        ⟨e (S.1 x₀), ⟨S.1 x₀, exp_skew_state_zero (hg_skew S.1 S.2) hx₀ hf1 hfx, rfl⟩⟩)
      invFun := fun p => ⟨p.1.1 + liftH_lin p.2, hg_lie.2.2.1 _ p.1.2.1 _ (hlift _).1⟩
      left_inv := fun S => Subtype.ext (by
        change PK S.1 + lift ⟨e.symm (e (S.1 x₀)), _⟩ = S.1
        have h1 : (⟨e.symm (e (S.1 x₀)), hHV_V ⟨e (S.1 x₀), ⟨S.1 x₀,
            exp_skew_state_zero (hg_skew S.1 S.2) hx₀ hf1 hfx, rfl⟩⟩⟩ : V) =
            ⟨S.1 x₀, exp_skew_state_zero (hg_skew S.1 S.2) hx₀ hf1 hfx⟩ :=
          Subtype.ext (e.symm_apply_apply _)
        rw [h1, hlift_eq S.1 S.2]; abel)
      right_inv := fun ⟨k, v⟩ => Prod.ext
        (Subtype.ext (by
          change PK (k.1 + lift ⟨e.symm v.1, hHV_V v⟩) = k.1
          have hk_fix : PK k.1 = k.1 := by
            have hk : k.1 ∈ LinearMap.range (PK : (X →L[ℝ] X) →ₗ[ℝ] (X →L[ℝ] X)) := hPK_ran.symm ▸ k.2
            obtain ⟨u, hu⟩ := hk; rw [← hu]; exact DFunLike.congr_fun hPK_id u
          rw [map_add, hk_fix, (hlift _).2.1, add_zero]))
        (Subtype.ext (by
          change e ((k.1 + lift ⟨e.symm v.1, hHV_V v⟩) x₀) = v.1
          rw [add_apply, k.2.2, zero_add, (hlift _).2.2.1, e.apply_symm_apply]))
      map_add' := fun a b => Prod.ext (Subtype.ext (map_add PK a.1 b.1))
        (Subtype.ext (by change e ((a.1 + b.1) x₀) = e (a.1 x₀) + e (b.1 x₀); simp [map_add]))
      map_smul' := fun c a => Prod.ext (Subtype.ext (map_smul PK c a.1))
        (Subtype.ext (by change e ((c • a.1) x₀) = c • e (a.1 x₀); simp [map_smul]))
      continuous_toFun := Continuous.prodMk
        ((PK.continuous.comp continuous_subtype_val).subtype_mk (fun S => by
          change PK S.1 ∈ Kiso; dsimp only [Kiso]; rw [← hPK_ran]; exact ⟨S.1, rfl⟩))
        ((e.continuous.comp ((ContinuousLinearMap.apply ℝ X x₀).continuous.comp
          continuous_subtype_val)).subtype_mk (fun S =>
            ⟨S.1 x₀, exp_skew_state_zero (hg_skew S.1 S.2) hx₀ hf1 hfx, rfl⟩))
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_fst).add
          (liftH_clm.continuous.comp continuous_snd)).subtype_mk (fun p =>
            hg_lie.2.2.1 _ p.1.2.1 _ (hlift _).1) }
  let eProd : (Kiso × HV) ≃L[ℝ] WithLp 2 (FormHilb FK × HV) :=
    (eKH.prodCongr (ContinuousLinearEquiv.refl ℝ HV)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (FormHilb FK) HV).symm
  have : CompleteSpace LU := hg_lie.1.completeSpace_coe
  exact reflexive_of_equiv_hilbert (splitLU.trans eProd)

/-- In an infinite-dimensional real Hilbert space, if an orthogonal projection `P` has
infinite-dimensional range, one can recursively extract an orthonormal sequence inside `ran P`. -/
theorem exists_orthonormal_seq_of_inf_range
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : ℕ → H →L[ℝ] H) (hP_inf : ∀ n, ¬ Module.Finite ℝ (LinearMap.range (P n : H →ₗ[ℝ] H))) :
    ∃ e : ℕ → H, (∀ n, e n ∈ LinearMap.range (P n : H →ₗ[ℝ] H)) ∧ Orthonormal ℝ e := by
  have hstep : ∀ (n : ℕ) (prev : Fin n → H),
      ∃ v : H, v ∈ LinearMap.range (P n : H →ₗ[ℝ] H) ∧ ‖v‖ = 1 ∧
        ∀ i : Fin n, ⟪v, prev i⟫_ℝ = 0 := by
    intro n prev
    let S : Submodule ℝ H := Submodule.span ℝ (Set.range prev)
    have hS_fin : Module.Finite ℝ S := Module.Finite.span_of_finite ℝ (Set.finite_range prev)
    have : Module.Finite ℝ S := hS_fin
    have : CompleteSpace S := (Submodule.closed_of_finiteDimensional S).completeSpace_coe
    let Q := LinearMap.range (P n : H →ₗ[ℝ] H)
    let projS : Q →ₗ[ℝ] S :=
      { toFun := fun x => S.orthogonalProjectionOnto x.1
        map_add' := fun a b => map_add S.orthogonalProjectionOnto a.1 b.1
        map_smul' := fun c a => map_smul S.orthogonalProjectionOnto c a.1 }
    have hker_ne : LinearMap.ker projS ≠ ⊥ := by
      intro hbot
      apply hP_inf n
      exact Module.Finite.of_injective projS (LinearMap.ker_eq_bot.1 hbot)
    rw [Submodule.ne_bot_iff] at hker_ne
    obtain ⟨w, hw_ker, hw_ne⟩ := hker_ne
    have hw1_ne : w.1 ≠ 0 := fun h => hw_ne (Subtype.ext h)
    have hw_pos : 0 < ‖w.1‖ := norm_pos_iff.2 hw1_ne
    refine ⟨‖w.1‖⁻¹ • w.1, Submodule.smul_mem Q _ w.2,
      by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne'],
      fun i => ?_⟩
    rw [inner_smul_left, RCLike.conj_to_real]
    have horth : w.1 ∈ Sᗮ := by
      have h0 : (S.orthogonalProjectionOnto w.1 : H) = 0 := congrArg Subtype.val hw_ker
      have hsub : w.1 - (S.orthogonalProjectionOnto w.1 : H) ∈ Sᗮ :=
        Submodule.sub_starProjection_mem_orthogonal (K := S) w.1
      rwa [h0, sub_zero] at hsub
    have hmem : prev i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    rw [real_inner_comm, horth (prev i) hmem, mul_zero]
  -- Build the sequence by strong recursion on `ℕ`.
  let build : ∀ n : ℕ, { f : Fin n → H // (∀ i : Fin n, f i ∈ LinearMap.range (P i.1 : H →ₗ[ℝ] H)) ∧
      Orthonormal ℝ f } :=
    Nat.rec ⟨Fin.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩ fun n ih =>
      let ex := hstep n ih.1
      let v := Classical.choose ex
      let hv := Classical.choose_spec ex
      ⟨Fin.snoc ih.1 v,
        fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_last]; exact hv.1
          · rw [Fin.snoc_castSucc]; exact ih.2.1 j,
        ⟨fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_last]; exact hv.2.1
          · rw [Fin.snoc_castSucc]; exact ih.2.2.1 j,
         fun i₁ i₂ hne => by
          revert hne
          refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
          · refine Fin.lastCases ?_ (fun j₂ => ?_) i₂
            · intro hne; exact absurd rfl hne
            · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hv.2.2 j₂
          · refine Fin.lastCases ?_ (fun j₂ => ?_) i₂
            · intro _; rw [Fin.snoc_castSucc, Fin.snoc_last, real_inner_comm]; exact hv.2.2 j₁
            · intro hne
              have hjne : j₁ ≠ j₂ := fun h => hne (congrArg Fin.castSucc h)
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact ih.2.2.2 hjne⟩⟩
  have hcompat : ∀ (m n : ℕ) (hmn : m ≤ n) (i : Fin m),
      (build n).1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ = (build m).1 i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      change Fin.snoc (α := fun _ => H) (build k).1 (Classical.choose (hstep k (build k).1))
        (Fin.castSucc ⟨i.1, Nat.lt_of_lt_of_le i.2 hmk⟩) = _
      rw [Fin.snoc_castSucc]
      exact ih i
  let e : ℕ → H := fun n => (build (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩
  refine ⟨e, fun n => (build (n + 1)).2.1 ⟨n, Nat.lt_succ_self n⟩,
    ⟨fun n => (build (n + 1)).2.2.1 ⟨n, Nat.lt_succ_self n⟩, fun m n hmn => ?_⟩⟩
  wlog hlt : m < n generalizing m n
  · rw [real_inner_comm]; exact this n m hmn.symm (lt_of_le_of_ne (le_of_not_gt hlt) hmn.symm)
  have hm_eq : e m = (build (n + 1)).1 ⟨m, Nat.lt_succ_of_lt hlt⟩ :=
    (hcompat (m + 1) (n + 1) (Nat.succ_le_succ hlt.le) ⟨m, Nat.lt_succ_self m⟩).symm
  rw [hm_eq]
  exact (build (n + 1)).2.2.2 (fun h => hlt.ne (congrArg Fin.val h))

/-- A normed space containing an infinite `c`-separated sequence (`c > 0`) is infinite-dimensional. -/
theorem not_finite_of_separated_seq
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) {c R : ℝ} (hc : 0 < c) (hR : ∀ n, ‖u n‖ ≤ R)
    (hsep : ∀ m n : ℕ, m ≠ n → c ≤ ‖u m - u n‖) : ¬ Module.Finite ℝ E := by
  intro hfin
  have : Module.Finite ℝ E := hfin
  have hcomp : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  obtain ⟨x, -, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq fun n => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hR n
  have hcauchy : CauchySeq (fun n => u (φ n)) := hφ_lim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy c hc
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at hlt
  have hne : φ N ≠ φ (N + 1) := (hφ_mono (Nat.lt_succ_self N)).ne
  linarith [hsep (φ N) (φ (N + 1)) hne]

/-- For a finite-dimensional real subspace `F` and a closed subspace `C` of a Banach space `E`,
`C ⊔ F` is closed. -/
theorem isClosed_sup_finiteDimensional
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C F : Submodule ℝ E) (hC : IsClosed (C : Set E)) [Module.Finite ℝ F] :
    IsClosed ((C ⊔ F : Submodule ℝ E) : Set E) := by
  -- Induct on `finrank ℝ F` (using `Submodule.closed_of_finiteDimensional` and 1D step:
  -- if `C` is closed and `v ∉ C`, `C ⊔ ℝ v` is closed because `x ↦ (c, t)` has `|t| dist(v, C) ≤ ‖c + t v‖`!).
  suffices haux : ∀ (n : ℕ) (K : Submodule ℝ E) [Module.Finite ℝ K],
      Module.finrank ℝ K = n → IsClosed ((C ⊔ K : Submodule ℝ E) : Set E) from
    haux (Module.finrank ℝ F) F rfl
  intro n
  induction n with
  | zero =>
    intro K _ h0
    have hbot : K = ⊥ := Submodule.finrank_eq_zero.1 h0
    rw [hbot, sup_bot_eq]; exact hC
  | succ n ih =>
    intro K _ hSn
    have hK_ne : K ≠ ⊥ := fun h => by rw [h, finrank_bot] at hSn; omega
    let b := Module.finBasis ℝ K
    let v : E := (b ⟨n, by omega⟩).1
    let K' : Submodule ℝ E := Submodule.span ℝ (Set.range fun i : Fin n => (b ⟨i.1, by omega⟩).1)
    have hK'_fin : Module.Finite ℝ K' := Module.Finite.span_of_finite ℝ (Set.finite_range _)
    have hK_eq : K = K' ⊔ Submodule.span ℝ ({v} : Set E) := by
      apply le_antisymm
      · intro x hx
        have hsum := (b.sum_repr ⟨x, hx⟩).symm
        have hval : x = ∑ i : Fin (Module.finrank ℝ K), (b.repr ⟨x, hx⟩ i) • (b i).1 := by
          have := congrArg Subtype.val hsum
          simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this
        rw [hval]
        refine Submodule.sum_mem _ fun i _ => ?_
        by_cases hi : i.1 < n
        · exact Submodule.mem_sup_left (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩))
        · have hi_lt : i.1 < n + 1 := hSn ▸ i.2
          have hi_eq : i = ⟨n, by omega⟩ := Fin.ext (show i.1 = n by omega)
          rw [hi_eq]
          exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      · refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
        · rintro _ ⟨i, rfl⟩; exact (b ⟨i.1, by omega⟩).2
        · rintro _ rfl; exact (b ⟨n, by omega⟩).2
    have hCK'_closed : IsClosed ((C ⊔ K' : Submodule ℝ E) : Set E) := by
      have hli : LinearIndependent ℝ (fun i : Fin n => (b ⟨i.1, by omega⟩).1) := by
        have h1 := b.linearIndependent.comp (fun i : Fin n => (⟨i.1, by omega⟩ : Fin (Module.finrank ℝ K)))
          (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))
        exact h1.map' K.subtype (LinearMap.ker_eq_bot.2 Subtype.val_injective)
      have hdim_eq : Module.finrank ℝ K' = n := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      exact ih K' hdim_eq
    rw [hK_eq, ← sup_assoc]
    -- Now prove `(M ⊔ ℝ v)` is closed for any closed `M`!
    set M := C ⊔ K'
    by_cases hv : v ∈ M
    · have : M ⊔ Submodule.span ℝ ({v} : Set E) = M := sup_eq_left.2 (Submodule.span_le.2 (by simpa))
      rw [this]; exact hCK'_closed
    · -- `v ∉ M` and `M` is closed ⇒ `d := infDist v M > 0`!
      have hopen : IsOpen (M : Set E)ᶜ := hCK'_closed.isOpen_compl
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 hopen v hv
      have hdist_ge : ∀ m ∈ M, r ≤ ‖v - m‖ := by
        intro m hm
        by_contra hlt; push Not at hlt
        have hmem : m ∈ Metric.ball v r := by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hlt
        exact (hr_ball hmem) hm
      have ht_bound : ∀ (m : E), m ∈ M → ∀ t : ℝ, |t| * r ≤ ‖m + t • v‖ := by
        intro m hm t
        by_cases ht : t = 0
        · simp [ht]
        have hmt : -(t⁻¹ • m) ∈ M := Submodule.neg_mem M (Submodule.smul_mem M _ hm)
        have h1 := hdist_ge (-(t⁻¹ • m)) hmt
        have h2 : v - (-(t⁻¹ • m)) = t⁻¹ • (m + t • v) := by
          rw [sub_neg_eq_add, smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul, add_comm]
        rw [h2, norm_smul, Real.norm_eq_abs, abs_inv] at h1
        have hpos : 0 < |t| := abs_pos.2 ht
        have := mul_le_mul_of_nonneg_left h1 hpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
      rw [← isSeqClosed_iff_isClosed]
      intro u x hu hlim
      have hdecomp : ∀ k : ℕ, ∃ m ∈ M, ∃ t : ℝ, u k = m + t • v := by
        intro k
        have hk : u k ∈ M ⊔ Submodule.span ℝ ({v} : Set E) := hu k
        rw [Submodule.mem_sup] at hk
        obtain ⟨m, hm, w, hw, heq⟩ := hk
        rw [Submodule.mem_span_singleton] at hw
        obtain ⟨t, rfl⟩ := hw
        exact ⟨m, hm, t, heq.symm⟩
      choose m hm t ht using hdecomp
      have ht_cauchy : CauchySeq t := by
        rw [Metric.cauchySeq_iff]
        have hcu := hlim.cauchySeq
        rw [Metric.cauchySeq_iff] at hcu
        intro ε hε
        obtain ⟨N, hN⟩ := hcu (ε * r) (mul_pos hε hr_pos)
        refine ⟨N, fun i hi j hj => ?_⟩
        rw [Real.dist_eq]
        have hdiff : u i - u j = (m i - m j) + (t i - t j) • v := by
          rw [ht i, ht j, sub_smul]; abel
        have hbd := ht_bound (m i - m j) (Submodule.sub_mem M (hm i) (hm j)) (t i - t j)
        rw [← hdiff] at hbd
        have hlt := hN i hi j hj
        rw [dist_eq_norm] at hlt
        nlinarith
      obtain ⟨t₀, ht₀⟩ := cauchySeq_tendsto_of_complete ht_cauchy
      have hm_lim : Tendsto m atTop (𝓝 (x - t₀ • v)) := by
        have heq : m = fun k => u k - t k • v := funext fun k => by rw [ht k]; abel
        rw [heq]
        exact hlim.sub (ht₀.smul_const v)
      have hx_sub : x - t₀ • v ∈ M := hCK'_closed.mem_of_tendsto hm_lim (Eventually.of_forall hm)
      have hx_eq : x = (x - t₀ • v) + t₀ • v := by abel
      rw [hx_eq]
      exact Submodule.add_mem_sup hx_sub (Submodule.smul_mem _ t₀ (Submodule.subset_span rfl))

omit [CompleteSpace X] in
/-- Simplicity of `su(2)`: any nonzero ideal of `span{j₁, j₂, j₃}` (`[j₁, j₂] = 2 j₃` cyclically)
contains `j₁, j₂, j₃`. -/
theorem su2_ideal_contains_all
    {j₁ j₂ j₃ : X →L[ℝ] X}
    (hbr12 : opBracket j₁ j₂ = (2 : ℝ) • j₃)
    (hbr23 : opBracket j₂ j₃ = (2 : ℝ) • j₁)
    (hbr31 : opBracket j₃ j₁ = (2 : ℝ) • j₂)
    (I : Submodule ℝ (X →L[ℝ] X))
    (hI_ideal : ∀ A ∈ ({j₁, j₂, j₃} : Set (X →L[ℝ] X)), ∀ B ∈ I, opBracket A B ∈ I)
    {a₁ a₂ a₃ : ℝ} (hne : a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ a₃ ≠ 0)
    (hmem : a₁ • j₁ + a₂ • j₂ + a₃ • j₃ ∈ I) :
    j₁ ∈ I ∧ j₂ ∈ I ∧ j₃ ∈ I := by
  have hanti : ∀ A B : X →L[ℝ] X, opBracket A B = -(opBracket B A) := fun A B => by
    simp [opBracket]
  have hself : ∀ A : X →L[ℝ] X, opBracket A A = 0 := fun A => by simp [opBracket]
  have hlin : ∀ (A B C : X →L[ℝ] X) (r s : ℝ),
      opBracket A (r • B + s • C) = r • opBracket A B + s • opBracket A C := by
    intro A B C r s; ext x; simp [opBracket, map_add, map_smul, smul_sub]; abel
  -- Helper: once one generator `j_a ∈ I`, brackets give all three!
  have hall_of_1 : j₁ ∈ I → j₁ ∈ I ∧ j₂ ∈ I ∧ j₃ ∈ I := fun h1 => by
    have h2 : j₂ ∈ I := by
      have := hI_ideal j₃ (by simp) j₁ h1
      rw [hbr31] at this
      have := Submodule.smul_mem I (1 / 2 : ℝ) this
      rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
    have h3 : j₃ ∈ I := by
      have := hI_ideal j₁ (by simp) j₂ h2
      rw [hbr12] at this
      have := Submodule.smul_mem I (1 / 2 : ℝ) this
      rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
    exact ⟨h1, h2, h3⟩
  have hall_of_2 : j₂ ∈ I → j₁ ∈ I ∧ j₂ ∈ I ∧ j₃ ∈ I := fun h2 => by
    have h1 : j₁ ∈ I := by
      have := hI_ideal j₃ (by simp) j₂ h2
      rw [hanti j₃ j₂, hbr23, ← neg_smul] at this
      have := Submodule.smul_mem I (-1 / 2 : ℝ) this
      rwa [smul_smul, show (-1 / 2 : ℝ) * (-2) = 1 by norm_num, one_smul] at this
    exact hall_of_1 h1
  have hall_of_3 : j₃ ∈ I → j₁ ∈ I ∧ j₂ ∈ I ∧ j₃ ∈ I := fun h3 => by
    have h1 : j₁ ∈ I := by
      have := hI_ideal j₂ (by simp) j₃ h3
      rw [hbr23] at this
      have := Submodule.smul_mem I (1 / 2 : ℝ) this
      rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
    exact hall_of_1 h1
  -- Compute `X₁ := [j₁, v] = 2 a₂ j₃ - 2 a₃ j₂ ∈ I`, then `[j₁, X₁] = -4 a₂ j₂ - 4 a₃ j₃ ∈ I`,
  -- so `4 v + [j₁, [j₁, v]] = 4 a₁ j₁ ∈ I`!
  have h1mem : (4 * a₁) • j₁ ∈ I := by
    let v := a₁ • j₁ + a₂ • j₂ + a₃ • j₃
    have hv1 : opBracket j₁ v ∈ I := hI_ideal j₁ (by simp) v hmem
    have hv1_eq : opBracket j₁ v = (2 * a₂) • j₃ + (-2 * a₃) • j₂ := by
      change opBracket j₁ ((a₁ • j₁ + a₂ • j₂) + a₃ • j₃) = _
      have h1 : opBracket j₁ (a₁ • j₁ + a₂ • j₂) = a₁ • opBracket j₁ j₁ + a₂ • opBracket j₁ j₂ :=
        hlin j₁ j₁ j₂ a₁ a₂
      have h2 : opBracket j₁ ((a₁ • j₁ + a₂ • j₂) + a₃ • j₃) =
          (1 : ℝ) • opBracket j₁ (a₁ • j₁ + a₂ • j₂) + a₃ • opBracket j₁ j₃ := by
        simpa only [one_smul] using hlin j₁ (a₁ • j₁ + a₂ • j₂) j₃ 1 a₃
      rw [h2, one_smul, h1, hself, smul_zero, zero_add, hbr12, hanti j₁ j₃, hbr31,
        smul_neg, smul_smul, smul_smul, ← neg_smul]
      congr 1; ring_nf; congr 1; ring
    have hv2 : opBracket j₁ (opBracket j₁ v) ∈ I := hI_ideal j₁ (by simp) _ hv1
    rw [hv1_eq] at hv2
    have hv2_eq : opBracket j₁ ((2 * a₂) • j₃ + (-2 * a₃) • j₂) = (-4 * a₂) • j₂ + (-4 * a₃) • j₃ := by
      rw [hlin, hanti j₁ j₃, hbr31, hbr12, smul_neg, smul_smul, smul_smul, ← neg_smul]
      congr 1 <;> (congr 1; ring)
    rw [hv2_eq] at hv2
    have hcomb : (4 : ℝ) • v + ((-4 * a₂) • j₂ + (-4 * a₃) • j₃) ∈ I :=
      Submodule.add_mem I (Submodule.smul_mem I 4 hmem) hv2
    have hsimp : (4 : ℝ) • v + ((-4 * a₂) • j₂ + (-4 * a₃) • j₃) = (4 * a₁) • j₁ := by
      simp only [v, smul_add, smul_smul]; module
    rwa [hsimp] at hcomb
  rcases hne with ha1 | ha2 | ha3
  · have h1 : j₁ ∈ I := by
      have := Submodule.smul_mem I (4 * a₁)⁻¹ h1mem
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) ha1), one_smul] at this
    exact hall_of_1 h1
  · -- Same calculation with `j₂` gives `(4 * a₂) • j₂ ∈ I`!
    have h2mem : (4 * a₂) • j₂ ∈ I := by
      let v := a₁ • j₁ + a₂ • j₂ + a₃ • j₃
      have hv1 : opBracket j₂ v ∈ I := hI_ideal j₂ (by simp) v hmem
      have hv1_eq : opBracket j₂ v = (-2 * a₁) • j₃ + (2 * a₃) • j₁ := by
        have h2 : opBracket j₂ ((a₁ • j₁ + a₂ • j₂) + a₃ • j₃) =
            (1 : ℝ) • opBracket j₂ (a₁ • j₁ + a₂ • j₂) + a₃ • opBracket j₂ j₃ := by
          simpa only [one_smul] using hlin j₂ (a₁ • j₁ + a₂ • j₂) j₃ 1 a₃
        have h1 : opBracket j₂ (a₁ • j₁ + a₂ • j₂) = a₁ • opBracket j₂ j₁ + a₂ • opBracket j₂ j₂ :=
          hlin j₂ j₁ j₂ a₁ a₂
        change opBracket j₂ ((a₁ • j₁ + a₂ • j₂) + a₃ • j₃) = _
        rw [h2, one_smul, h1, hself, smul_zero, add_zero, hanti j₂ j₁, hbr12, hbr23,
          smul_neg, smul_smul, smul_smul, ← neg_smul]
        congr 1 <;> (congr 1; ring)
      have hv2 : opBracket j₂ (opBracket j₂ v) ∈ I := hI_ideal j₂ (by simp) _ hv1
      rw [hv1_eq] at hv2
      have hv2_eq : opBracket j₂ ((-2 * a₁) • j₃ + (2 * a₃) • j₁) = (-4 * a₁) • j₁ + (-4 * a₃) • j₃ := by
        rw [hlin, hbr23, hanti j₂ j₁, hbr12, smul_neg, smul_smul, smul_smul, ← neg_smul]
        congr 1 <;> (congr 1; ring)
      rw [hv2_eq] at hv2
      have hcomb : (4 : ℝ) • v + ((-4 * a₁) • j₁ + (-4 * a₃) • j₃) ∈ I :=
        Submodule.add_mem I (Submodule.smul_mem I 4 hmem) hv2
      have hsimp : (4 : ℝ) • v + ((-4 * a₁) • j₁ + (-4 * a₃) • j₃) = (4 * a₂) • j₂ := by
        simp only [v, smul_add, smul_smul]; module
      rwa [hsimp] at hcomb
    have h2 : j₂ ∈ I := by
      have := Submodule.smul_mem I (4 * a₂)⁻¹ h2mem
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) ha2), one_smul] at this
    exact hall_of_2 h2
  · have h3mem : (4 * a₃) • j₃ ∈ I := by
      let v := a₁ • j₁ + a₂ • j₂ + a₃ • j₃
      have hv1 : opBracket j₃ v ∈ I := hI_ideal j₃ (by simp) v hmem
      have hv1_eq : opBracket j₃ v = (2 * a₁) • j₂ + (-2 * a₂) • j₁ := by
        have h2 : opBracket j₃ ((a₁ • j₁ + a₂ • j₂) + a₃ • j₃) =
            (1 : ℝ) • opBracket j₃ (a₁ • j₁ + a₂ • j₂) + a₃ • opBracket j₃ j₃ := by
          simpa only [one_smul] using hlin j₃ (a₁ • j₁ + a₂ • j₂) j₃ 1 a₃
        have h1 : opBracket j₃ (a₁ • j₁ + a₂ • j₂) = a₁ • opBracket j₃ j₁ + a₂ • opBracket j₃ j₂ :=
          hlin j₃ j₁ j₂ a₁ a₂
        change opBracket j₃ ((a₁ • j₁ + a₂ • j₂) + a₃ • j₃) = _
        rw [h2, one_smul, h1, hself, smul_zero, add_zero, hbr31, hanti j₃ j₂, hbr23,
          smul_neg, smul_smul, smul_smul, ← neg_smul]
        congr 1 <;> (congr 1; ring)
      have hv2 : opBracket j₃ (opBracket j₃ v) ∈ I := hI_ideal j₃ (by simp) _ hv1
      rw [hv1_eq] at hv2
      have hv2_eq : opBracket j₃ ((2 * a₁) • j₂ + (-2 * a₂) • j₁) = (-4 * a₁) • j₁ + (-4 * a₂) • j₂ := by
        rw [hlin, hanti j₃ j₂, hbr23, hbr31, smul_neg, smul_smul, smul_smul, ← neg_smul]
        congr 1 <;> (congr 1; ring)
      rw [hv2_eq] at hv2
      have hcomb : (4 : ℝ) • v + ((-4 * a₁) • j₁ + (-4 * a₂) • j₂) ∈ I :=
        Submodule.add_mem I (Submodule.smul_mem I 4 hmem) hv2
      have hsimp : (4 : ℝ) • v + ((-4 * a₁) • j₁ + (-4 * a₂) • j₂) = (4 * a₃) • j₃ := by
        simp only [v, smul_add, smul_smul]; module
      rwa [hsimp] at hcomb
    have h3 : j₃ ∈ I := by
      have := Submodule.smul_mem I (4 * a₃)⁻¹ h3mem
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) ha3), one_smul] at this
    exact hall_of_3 h3

end Helpers

section UltrapowerIsotropy

open BanachUltrapower

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- Every `Λ'`-LT Banach space has unique norming functionals (smoothness). -/
theorem smooth_norming_of_lt [UniformConvexSpace X] {Λ' : ℝ} (hLT : IsLipschitzTransitive X Λ') :
    ∀ z : X, ‖z‖ = 1 → ∀ f₁ f₂ : StrongDual ℝ X,
      (‖f₁‖ ≤ 1 ∧ f₁ z = 1) → (‖f₂‖ ≤ 1 ∧ f₂ z = 1) → f₁ = f₂ := by
  obtain ⟨J, -, hsm⟩ := lt_exists_J hLT
  intro z hz f₁ f₂ hf₁ hf₂
  rw [hsm z hz f₁ hf₁.1 hf₁.2, hsm z hz f₂ hf₂.1 hf₂.2]

set_option maxHeartbeats 600000 in
/-- Ultrapower permanence of UIT, finite isotropy dimension, and reflexivity of `g_𝒰 = closure (ultraSet g)`. -/
theorem ultrapower_uit_isotropy_data
    (hInf : ¬ Module.Finite ℝ X)
    (hUS : IsUniformlySmooth X)
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀)
    {g : Set (X →L[ℝ] X)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_uit : IsUniformInfTransitive g Λ₀)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1)
    (hKfin : Module.Finite ℝ (lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)))
    (𝒰 : Ultrafilter ℕ)
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (_hLumer : LumerSkewHermitian.{u})
    (hBCH : DynkinBCHClosure.{u}) :
    let gU := closure (ultraSet (𝒰 := 𝒰) g)
    let x₀U : BanachUltrapower X 𝒰 := diagEmbed X 𝒰 x₀
    ∃ (hgU_lie : IsNormClosedLieSubalgebra gU),
      (∀ S ∈ gU, IsExpSkewHermitian S) ∧
      IsUniformInfTransitive gU Λ₀ ∧
      (∀ S ∈ isotropySet gU x₀U, ∃ K ∈ isotropySet g x₀,
        S = ultraCLM (𝒰 := 𝒰) (fun _ => K) ⟨‖K‖, norm_nonneg K, fun _ => le_rfl⟩) ∧
      Module.Finite ℝ (lieSubmodule (isotropySet gU x₀U) (isNormClosedLieSubalgebra_isotropySet hgU_lie)) ∧
      Module.finrank ℝ (lieSubmodule (isotropySet gU x₀U) (isNormClosedLieSubalgebra_isotropySet hgU_lie)) =
        Module.finrank ℝ (lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lieSubmodule gU hgU_lie)) := by
  intro gU x₀U
  have hdim1 : 1 < Module.rank ℝ X := by
    by_contra hle; push Not at hle
    exact hInf (Module.finite_of_rank_eq_nat (n := if Module.rank ℝ X = 0 then 0 else 1) (by
      have h01 : Module.rank ℝ X = 0 ∨ Module.rank ℝ X = 1 := by
        rcases eq_or_lt_of_le (zero_le (a := Module.rank ℝ X)) with h0 | hpos
        · exact Or.inl h0.symm
        · right; exact le_antisymm hle (Cardinal.one_le_iff_pos.2 hpos)
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]))
  obtain ⟨Λ', hΛ', hLT⟩ := isLipschitzTransitive_of_uit hdim1 hUS hΛ₀ hg_lie hg_skew hg_uit hBCH
  have hLTU : IsLipschitzTransitive (BanachUltrapower X 𝒰) Λ' :=
    isLipschitzTransitive_ultrapower (by linarith) hLT
  have : UniformConvexSpace (BanachUltrapower X 𝒰) := uniformConvexSpace_of_lt hΛ' hLTU hUC
  have : UniformConvexSpace X := uniformConvexSpace_of_lt hΛ' hLT hUC
  have hgU_lie : IsNormClosedLieSubalgebra gU := isNormClosedLieSubalgebra_closure_ultraSet hg_lie
  have hgU_skew : ∀ S ∈ gU, IsExpSkewHermitian S := fun _ hS => closure_ultraSet_subset_skew hg_skew hS
  have hgU_uit : IsUniformInfTransitive gU Λ₀ := by
    have h1 := isUniformInfTransitive_ultrapower (𝒰 := 𝒰) (by linarith) hg_uit
      (smooth_norming_of_lt hLTU)
    intro a f ha hf hfa v hfv
    obtain ⟨S, hS, hSa, hSn⟩ := h1 a f ha hf hfa v hfv
    exact ⟨S, subset_closure hS, hSa, hSn⟩
  -- Split `g` along finite-dimensional isotropy `Kiso := lieSubmodule (isotropySet g x₀)`!
  obtain ⟨f₀, hf₀1, hf₀x⟩ := exists_dual_vector ℝ x₀ (by rw [hx₀]; norm_num)
  have hf₀x1 : f₀ x₀ = 1 := by rw [hf₀x, hx₀]; rfl
  obtain ⟨PK, -, M, hM_pos, -, hPK_ran, -, -, hW_bound⟩ :=
    exists_isotropy_split hg_lie hg_skew hg_uit hx₀ hKfin f₀ hf₀1.le hf₀x1
  let Kiso := lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)
  have : Module.Finite ℝ Kiso := hKfin
  -- Characterize `isotropySet gU x₀U` as `diag(isotropySet g x₀)`!
  let diagK : Kiso →ₗ[ℝ] (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰) :=
    { toFun := fun K => ultraCLM (𝒰 := 𝒰) (fun _ => K.1) ⟨‖K.1‖, norm_nonneg _, fun _ => le_rfl⟩
      map_add' := fun A B => ultraCLM_add _ _ _ _
      map_smul' := fun c A => ultraCLM_smul c _ _ }
  have hdiagK_range_closed : IsClosed (LinearMap.range diagK : Set (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰)) := by
    have : Module.Finite ℝ (LinearMap.range diagK) :=
      Module.Finite.of_surjective (LinearMap.rangeRestrict diagK) (LinearMap.surjective_rangeRestrict diagK)
    exact Submodule.closed_of_finiteDimensional _
  have hiso_char : ∀ S ∈ isotropySet gU x₀U, ∃ K ∈ isotropySet g x₀,
      S = ultraCLM (𝒰 := 𝒰) (fun _ => K) ⟨‖K‖, norm_nonneg K, fun _ => le_rfl⟩ := by
    intro S ⟨hSgU, hSx0⟩
    suffices hmem : S ∈ LinearMap.range diagK by
      obtain ⟨K, hK⟩ := hmem; exact ⟨K.1, K.2, hK.symm⟩
    change S ∈ (LinearMap.range diagK : Set (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰))
    rw [← hdiagK_range_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    rw [Metric.mem_closure_iff] at hSgU
    set δ : ℝ := ε / (2 * M + 2)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨Uop, hU_mem, hSU⟩ := hSgU δ hδ_pos
    rw [dist_eq_norm] at hSU
    obtain ⟨Tn, hTn_bdd, hTn_g, rfl⟩ := hU_mem
    obtain ⟨C, hC0, hC⟩ := hTn_bdd
    have hx₀U_norm : ‖x₀U‖ = 1 := by
      change ‖diagEmbed X 𝒰 x₀‖ = 1
      rw [(diagEmbed X 𝒰).norm_map]; exact hx₀
    have hUx0 : ‖ultraCLM (𝒰 := 𝒰) Tn ⟨C, hC0, hC⟩ x₀U‖ < δ := by
      have h1 : ultraCLM (𝒰 := 𝒰) Tn ⟨C, hC0, hC⟩ x₀U =
          (ultraCLM (𝒰 := 𝒰) Tn ⟨C, hC0, hC⟩ - S) x₀U := by
        rw [sub_apply, hSx0, sub_zero]
      rw [h1]
      calc ‖(ultraCLM (𝒰 := 𝒰) Tn ⟨C, hC0, hC⟩ - S) x₀U‖
          ≤ ‖ultraCLM (𝒰 := 𝒰) Tn ⟨C, hC0, hC⟩ - S‖ * ‖x₀U‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖S - ultraCLM (𝒰 := 𝒰) Tn ⟨C, hC0, hC⟩‖ := by rw [hx₀U_norm, mul_one, norm_sub_rev]
        _ < δ := hSU
    let Kn : ℕ → Kiso := fun n => ⟨PK (Tn n), by dsimp only [Kiso]; rw [← hPK_ran]; exact ⟨Tn n, rfl⟩⟩
    have hKn_bdd : ∀ n, ‖Kn n‖ ≤ ‖PK‖ * C := fun n =>
      (PK.le_opNorm (Tn n)).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg PK))
    have hcomp_K : IsCompact (Metric.closedBall (0 : Kiso) (‖PK‖ * C)) := isCompact_closedBall 0 _
    obtain ⟨Klim, -, hKlim⟩ := hcomp_K.ultrafilter_le_nhds (𝒰.map Kn) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      exact Eventually.of_forall fun n => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hKn_bdd n)
    have hKlim' : Tendsto Kn (𝒰 : Filter ℕ) (𝓝 Klim) := by
      rw [Tendsto, ← Ultrafilter.coe_map]; exact hKlim
    let Kdiag := diagK Klim
    refine ⟨Kdiag, ⟨Klim, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hev_x0 : ∀ᶠ n in (𝒰 : Filter ℕ), ‖Tn n x₀‖ < δ := by
      have ht := tendsto_norm_mk (𝒰 := 𝒰)
        ⟨fun n => Tn n x₀, ⟨C * ‖x₀‖, mul_nonneg hC0 (norm_nonneg _), fun n =>
          ((Tn n).le_opNorm x₀).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))⟩⟩
      exact ht.eventually (Iio_mem_nhds hUx0)
    have hev_K : ∀ᶠ n in (𝒰 : Filter ℕ), ‖(Kn n).1 - Klim.1‖ < δ :=
      (hKlim'.eventually (Metric.ball_mem_nhds Klim hδ_pos)).mono fun n hn => by
        rw [dist_eq_norm] at hn; exact hn
    have hdiff_le : ‖ultraCLM (𝒰 := 𝒰) Tn ⟨C, hC0, hC⟩ - Kdiag‖ ≤ (M + 1) * δ := by
      have hsub_eq : ultraCLM (𝒰 := 𝒰) Tn ⟨C, hC0, hC⟩ - Kdiag =
          ultraCLM (𝒰 := 𝒰) (fun n => Tn n - Klim.1)
            ⟨C + ‖Klim.1‖, add_nonneg hC0 (norm_nonneg _), fun n =>
              (norm_sub_le _ _).trans (add_le_add (hC n) le_rfl)⟩ :=
        (ultraCLM_sub Tn (fun _ => Klim.1) ⟨C, hC0, hC⟩ ⟨‖Klim.1‖, norm_nonneg _, fun _ => le_rfl⟩).symm
      rw [hsub_eq]
      refine norm_ultraCLM_le_of_eventually _ _ (by positivity) ?_
      filter_upwards [hev_x0, hev_K] with n hnx hnk
      have htri : Tn n - Klim.1 = (Tn n - PK (Tn n)) + ((Kn n).1 - Klim.1) := by
        change Tn n - Klim.1 = (Tn n - PK (Tn n)) + (PK (Tn n) - Klim.1); abel
      rw [htri]
      calc ‖(Tn n - PK (Tn n)) + ((Kn n).1 - Klim.1)‖
          ≤ ‖Tn n - PK (Tn n)‖ + ‖(Kn n).1 - Klim.1‖ := norm_add_le _ _
        _ ≤ M * ‖Tn n x₀‖ + δ := add_le_add (hW_bound (Tn n) (hTn_g n)) hnk.le
        _ ≤ M * δ + δ := by gcongr
        _ = (M + 1) * δ := by ring
    calc ‖S - Kdiag‖ = ‖(S - ultraCLM (𝒰 := 𝒰) Tn ⟨C, hC0, hC⟩) +
            (ultraCLM (𝒰 := 𝒰) Tn ⟨C, hC0, hC⟩ - Kdiag)‖ := by congr 1; abel
      _ ≤ ‖S - ultraCLM (𝒰 := 𝒰) Tn ⟨C, hC0, hC⟩‖ + ‖ultraCLM (𝒰 := 𝒰) Tn ⟨C, hC0, hC⟩ - Kdiag‖ :=
          norm_add_le _ _
      _ < δ + (M + 1) * δ := add_lt_add_of_lt_of_le hSU hdiff_le
      _ = (M + 2) * δ := by ring
      _ < (2 * M + 2) * δ := by nlinarith
      _ = ε := mul_div_cancel₀ ε (by positivity)
  -- Linear equivalence `isotropySet g x₀ ≃ₗ[ℝ] isotropySet gU x₀U`!
  let diagMap :
      Kiso →ₗ[ℝ]
      lieSubmodule (isotropySet gU x₀U) (isNormClosedLieSubalgebra_isotropySet hgU_lie) :=
    { toFun := fun K => ⟨diagK K,
        ⟨subset_closure ⟨fun _ => K.1, ⟨‖K.1‖, norm_nonneg _, fun _ => le_rfl⟩, fun _ => K.2.1, rfl⟩,
         by
           change ultraCLM (𝒰 := 𝒰) (fun _ => K.1) ⟨‖K.1‖, norm_nonneg _, fun _ => le_rfl⟩
             (BanachUltrapower.mk ⟨fun _ => x₀, 1, zero_le_one, fun _ => hx₀.le⟩) =
             BanachUltrapower.mk 0
           rw [ultraCLM_mk, mk_eq_iff]
           exact tendsto_const_nhds.congr fun _ => by change 0 = ‖K.1 x₀ - 0‖; simp [K.2.2]⟩⟩
      map_add' := fun A B => Subtype.ext (map_add diagK A B)
      map_smul' := fun c A => Subtype.ext (map_smul diagK c A) }
  let diagEquiv :
      Kiso ≃ₗ[ℝ]
      lieSubmodule (isotropySet gU x₀U) (isNormClosedLieSubalgebra_isotropySet hgU_lie) :=
    LinearEquiv.ofBijective diagMap
      ⟨fun A B hab => by
          apply Subtype.ext; ext y
          have h1 : diagK A (diagEmbed X 𝒰 y) = diagK B (diagEmbed X 𝒰 y) :=
            DFunLike.congr_fun (congrArg Subtype.val hab) (diagEmbed X 𝒰 y)
          have h2 : diagEmbed X 𝒰 (A.1 y) = diagEmbed X 𝒰 (B.1 y) := h1
          exact (diagEmbed X 𝒰).injective h2,
       fun S => by
          obtain ⟨K, hK, hSK⟩ := hiso_char S.1 S.2
          exact ⟨⟨K, hK⟩, Subtype.ext hSK.symm⟩⟩
  have hKU_fin : Module.Finite ℝ
      (lieSubmodule (isotropySet gU x₀U) (isNormClosedLieSubalgebra_isotropySet hgU_lie)) :=
    Module.Finite.equiv diagEquiv
  have hKU_rank : Module.finrank ℝ
      (lieSubmodule (isotropySet gU x₀U) (isNormClosedLieSubalgebra_isotropySet hgU_lie)) =
      Module.finrank ℝ (lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)) :=
    diagEquiv.finrank_eq.symm
  -- Finally, show `lieSubmodule gU hgU_lie` is Hilbertian, hence reflexive!
  have hx₀U_norm : ‖x₀U‖ = 1 := by
    change ‖diagEmbed X 𝒰 x₀‖ = 1
    rw [(diagEmbed X 𝒰).norm_map]; exact hx₀
  have hFU : ContDiffOn ℝ ⊤ (halfSq (BanachUltrapower X 𝒰)) {y | y ≠ 0} :=
    contDiffOn_halfSq hΛ' hLTU hLTAnalytic
  obtain ⟨OU⟩ := exists_oscData hΛ' hLTU hFU hx₀U_norm
  let := OU.instNE; let := OU.instIPE; let := OU.instCE
  obtain ⟨fU, hfU1, hfUx⟩ := exists_dual_vector ℝ x₀U (by rw [hx₀U_norm]; norm_num)
  have hfUx1 : fU x₀U = 1 := by rw [hfUx, hx₀U_norm]; rfl
  have hLU_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lieSubmodule gU hgU_lie)) :=
    lieSubmodule_reflexive_of_finite_isotropy hgU_lie hgU_skew hgU_uit hx₀U_norm hKU_fin OU.eX fU hfU1.le hfUx1
  exact ⟨hgU_lie, hgU_skew, hgU_uit, hiso_char, hKU_fin, hKU_rank, hLU_refl⟩

end UltrapowerIsotropy

section MainA15

open BanachUltrapower

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Complex version of orthonormal sequence extraction from infinite-dimensional spectral projections. -/
theorem exists_orthonormal_seq_complex_of_inf_range
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : ℕ → H →L[ℂ] H) (hP_inf : ∀ n, ¬ Module.Finite ℂ (LinearMap.range (P n : H →ₗ[ℂ] H))) :
    ∃ e : ℕ → H, (∀ n, e n ∈ LinearMap.range (P n : H →ₗ[ℂ] H)) ∧ Orthonormal ℂ e := by
  have hstep : ∀ (n : ℕ) (prev : Fin n → H),
      ∃ v : H, v ∈ LinearMap.range (P n : H →ₗ[ℂ] H) ∧ ‖v‖ = 1 ∧
        ∀ i : Fin n, ⟪v, prev i⟫_ℂ = 0 := by
    intro n prev
    let S : Submodule ℂ H := Submodule.span ℂ (Set.range prev)
    have hS_fin : Module.Finite ℂ S := Module.Finite.span_of_finite ℂ (Set.finite_range prev)
    have : Module.Finite ℂ S := hS_fin
    have : CompleteSpace S := (Submodule.closed_of_finiteDimensional S).completeSpace_coe
    let Q := LinearMap.range (P n : H →ₗ[ℂ] H)
    let projS : Q →ₗ[ℂ] S :=
      { toFun := fun x => S.orthogonalProjectionOnto x.1
        map_add' := fun a b => map_add S.orthogonalProjectionOnto a.1 b.1
        map_smul' := fun c a => map_smul S.orthogonalProjectionOnto c a.1 }
    have hker_ne : LinearMap.ker projS ≠ ⊥ := by
      intro hbot
      apply hP_inf n
      exact Module.Finite.of_injective projS (LinearMap.ker_eq_bot.1 hbot)
    rw [Submodule.ne_bot_iff] at hker_ne
    obtain ⟨w, hw_ker, hw_ne⟩ := hker_ne
    have hw1_ne : w.1 ≠ 0 := fun h => hw_ne (Subtype.ext h)
    have hw_pos : 0 < ‖w.1‖ := norm_pos_iff.2 hw1_ne
    refine ⟨((‖w.1‖⁻¹ : ℝ) : ℂ) • w.1, Submodule.smul_mem Q _ w.2,
      by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos,
          inv_mul_cancel₀ hw_pos.ne'],
      fun i => ?_⟩
    rw [inner_smul_left, Complex.conj_ofReal]
    have horth : w.1 ∈ Sᗮ := by
      have h0 : (S.orthogonalProjectionOnto w.1 : H) = 0 := congrArg Subtype.val hw_ker
      have hsub : w.1 - (S.orthogonalProjectionOnto w.1 : H) ∈ Sᗮ :=
        Submodule.sub_starProjection_mem_orthogonal (K := S) w.1
      rwa [h0, sub_zero] at hsub
    have hmem : prev i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hinner0 : ⟪prev i, w.1⟫_ℂ = 0 := horth (prev i) hmem
    have hsym : ⟪w.1, prev i⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hinner0, map_zero]
    rw [hsym, mul_zero]
  let build : ∀ n : ℕ, { f : Fin n → H // (∀ i : Fin n, f i ∈ LinearMap.range (P i.1 : H →ₗ[ℂ] H)) ∧
      Orthonormal ℂ f } :=
    Nat.rec ⟨Fin.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩⟩ fun n ih =>
      let ex := hstep n ih.1
      let v := Classical.choose ex
      let hv := Classical.choose_spec ex
      ⟨Fin.snoc ih.1 v,
        fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_last]; exact hv.1
          · rw [Fin.snoc_castSucc]; exact ih.2.1 j,
        ⟨fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_last]; exact hv.2.1
          · rw [Fin.snoc_castSucc]; exact ih.2.2.1 j,
         fun i₁ i₂ hne => by
          revert hne
          refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
          · refine Fin.lastCases ?_ (fun j₂ => ?_) i₂
            · intro hne; exact absurd rfl hne
            · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hv.2.2 j₂
          · refine Fin.lastCases ?_ (fun j₂ => ?_) i₂
            · intro _
              have h0 := hv.2.2 j₁
              have hsym : ⟪ih.1 j₁, v⟫_ℂ = 0 := by rw [← inner_conj_symm, h0, map_zero]
              rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hsym
            · intro hne
              have hjne : j₁ ≠ j₂ := fun h => hne (congrArg Fin.castSucc h)
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact ih.2.2.2 hjne⟩⟩
  have hcompat : ∀ (m n : ℕ) (hmn : m ≤ n) (i : Fin m),
      (build n).1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ = (build m).1 i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      change Fin.snoc (α := fun _ => H) (build k).1 (Classical.choose (hstep k (build k).1))
        (Fin.castSucc ⟨i.1, Nat.lt_of_lt_of_le i.2 hmk⟩) = _
      rw [Fin.snoc_castSucc]; exact ih i
  let e : ℕ → H := fun n => (build (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩
  refine ⟨e, fun n => (build (n + 1)).2.1 ⟨n, Nat.lt_succ_self n⟩,
    ⟨fun n => (build (n + 1)).2.2.1 ⟨n, Nat.lt_succ_self n⟩, fun m n hmn => ?_⟩⟩
  wlog hlt : m < n generalizing m n
  · have h0 := this n m hmn.symm (lt_of_le_of_ne (le_of_not_gt hlt) hmn.symm)
    rw [← inner_conj_symm, h0, map_zero]
  have hm_eq : e m = (build (n + 1)).1 ⟨m, Nat.lt_succ_of_lt hlt⟩ :=
    (hcompat (m + 1) (n + 1) (Nat.succ_le_succ hlt.le) ⟨m, Nat.lt_succ_self m⟩).symm
  rw [hm_eq]
  exact (build (n + 1)).2.2.2 (fun h => hlt.ne (congrArg Fin.val h))

/-- In an infinite-dimensional complex vector space `E`, if a real-linear map `F : E →ₗ[ℝ] W` has
finite-dimensional codomain `W`, its kernel is infinite-dimensional over `ℂ` (in particular
contains a vector outside any finite-dimensional `ℂ`-subspace). -/
theorem exists_not_mem_span_ker_realLinear
    {E W : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    (hInf : ¬ Module.Finite ℂ E) (F : E →ₗ[ℝ] W) (S : Submodule ℂ E) [Module.Finite ℂ S] :
    ∃ z : E, F z = 0 ∧ z ∉ S := by
  by_contra hall; push Not at hall
  have hker_le : (LinearMap.ker F : Set E) ⊆ (S : Set E) := fun z hz => hall z hz
  -- `ker F` is an `ℝ`-submodule of finite-dim `S`, hence `ℝ`-finite; and `E / ker F ↪ W` is `ℝ`-finite!
  have : Module.Finite ℝ S := Module.Finite.trans ℂ S
  have hker_fin : Module.Finite ℝ (LinearMap.ker F) := by
    let f : LinearMap.ker F →ₗ[ℝ] S :=
      { toFun := fun z => ⟨z.1, hker_le z.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective f fun a b h => Subtype.ext (by simpa [f] using congrArg Subtype.val h)
  have hrange_fin : Module.Finite ℝ (LinearMap.range F) := inferInstance
  have hquot_fin : Module.Finite ℝ (E ⧸ LinearMap.ker F) :=
    Module.Finite.equiv F.quotKerEquivRange.symm
  have hE_finR : Module.Finite ℝ E := Module.Finite.of_submodule_quotient (LinearMap.ker F)
  exact hInf (Module.Finite.of_restrictScalars_finite ℝ ℂ E)

/-- Lightweight osculating Hilbert data at a unit vector `x₀` needed for isotropy analysis. -/
structure IsotropyOscData (X H : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x₀ : X) where
  e : X ≃L[ℝ] H
  f : X →L[ℝ] ℝ
  hf1 : ‖f‖ ≤ 1
  hfx : f x₀ = 1
  hK_inv : ∀ K : X →L[ℝ] X, IsExpSkewHermitian K → K x₀ = 0 → ∀ y : X, f y = 0 → f (K y) = 0
  hK_skew : ∀ K : X →L[ℝ] X, IsExpSkewHermitian K → K x₀ = 0 →
    ∀ u v : X, ⟪e (K u), e v⟫_ℝ + ⟪e u, e (K v)⟫_ℝ = 0

set_option maxHeartbeats 800000 in
/-- **Block 4 of Step 7:** three commuting `ℝ`-linearly independent operators in `g_𝒰` on the
ultrapower `X^𝒰` (with 1-dimensional isotropy) yield `2 ≤ finrank (isotropySet gUU wunit) = 1`,
contradiction. -/
private theorem a15_kill_three_commuting
    (hInf : ¬ Module.Finite ℝ X)
    (hdim1 : 1 < Module.rank ℝ X)
    (hUS : IsUniformlySmooth X)
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀)
    {g : Set (X →L[ℝ] X)} (hg_lie : IsNormClosedLieSubalgebra g)
    (_hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (_hg_uit : IsUniformInfTransitive g Λ₀)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1)
    (hKdim1 : Module.finrank ℝ (lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)) = 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (osc : IsotropyOscData X H x₀)
    (𝒰 : Ultrafilter ℕ) (h𝒰_le : (𝒰 : Filter ℕ) ≤ cofinite)
    (hgU_lie : IsNormClosedLieSubalgebra (closure (ultraSet (𝒰 := 𝒰) g)))
    (hgU_skew : ∀ S ∈ closure (ultraSet (𝒰 := 𝒰) g), IsExpSkewHermitian S)
    (hgU_uit : IsUniformInfTransitive (closure (ultraSet (𝒰 := 𝒰) g)) Λ₀)
    (hKU_fin : Module.Finite ℝ (lieSubmodule (isotropySet (closure (ultraSet (𝒰 := 𝒰) g)) (diagEmbed X 𝒰 x₀))
      (isNormClosedLieSubalgebra_isotropySet hgU_lie)))
    (hKU_rank : Module.finrank ℝ (lieSubmodule (isotropySet (closure (ultraSet (𝒰 := 𝒰) g)) (diagEmbed X 𝒰 x₀))
      (isNormClosedLieSubalgebra_isotropySet hgU_lie)) =
      Module.finrank ℝ (lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)))
    (Bs : Fin 3 → (BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰))
    (hBs_mem : ∀ i : Fin 3, Bs i ∈ closure (ultraSet (𝒰 := 𝒰) g))
    (hBs_comm : ∀ i j : Fin 3, opBracket (Bs i) (Bs j) = 0)
    (hBs_li : LinearIndependent ℝ Bs)
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hDixmier : DixmierAbelianUnitarization.{u}) : False := by
  let XU := BanachUltrapower X 𝒰
  let gU := closure (ultraSet (𝒰 := 𝒰) g)
  let x₀U : XU := diagEmbed X 𝒰 x₀
  -- Block 4: Hilbert renorm of `XU`, `DixmierAbelianUnitarization`, `exists_joint_approx_eigvec` (`d = 3`),
  -- and second ultrapower `XUU := BanachUltrapower XU 𝒰` giving `2 ≤ finrank (isotropySet gUU ŵ') = 1`!
  -- First build a real Hilbert space `(HU, eU : XU ≃L[ℝ] HU)` from `osc.e : X ≃L[ℝ] H`.
  have hXU_hilb : ∃ (HU : Type u) (_ : NormedAddCommGroup HU) (_ : InnerProductSpace ℝ HU)
      (_ : CompleteSpace HU) (eU : XU ≃L[ℝ] HU), True := by
    let eH_lim (x y : BoundedSeq X) : ℝ :=
      limUnder (𝒰 : Filter ℕ) fun n => ⟪osc.e (x.seq n), osc.e (y.seq n)⟫_ℝ
    have heH_tendsto : ∀ x y : BoundedSeq X,
        Tendsto (fun n => ⟪osc.e (x.seq n), osc.e (y.seq n)⟫_ℝ) (𝒰 : Filter ℕ) (𝓝 (eH_lim x y)) := by
      intro x y
      obtain ⟨Cx, hCx0, hCx⟩ := x.bdd
      obtain ⟨Cy, hCy0, hCy⟩ := y.bdd
      set Mxy := (‖(osc.e : X →L[ℝ] H)‖ * Cx) * (‖(osc.e : X →L[ℝ] H)‖ * Cy)
      have hbdd : ∀ n, ⟪osc.e (x.seq n), osc.e (y.seq n)⟫_ℝ ∈ Set.Icc (-Mxy) Mxy := fun n => by
        have habs : |⟪osc.e (x.seq n), osc.e (y.seq n)⟫_ℝ| ≤ Mxy := by
          calc |⟪osc.e (x.seq n), osc.e (y.seq n)⟫_ℝ|
              ≤ ‖osc.e (x.seq n)‖ * ‖osc.e (y.seq n)‖ := abs_real_inner_le_norm _ _
            _ ≤ (‖(osc.e : X →L[ℝ] H)‖ * Cx) * (‖(osc.e : X →L[ℝ] H)‖ * Cy) := by
                gcongr
                · exact ((osc.e : X →L[ℝ] H).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_left (hCx n) (norm_nonneg _))
                · exact ((osc.e : X →L[ℝ] H).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_left (hCy n) (norm_nonneg _))
        exact abs_le.1 habs
      obtain ⟨L, -, hL⟩ := (isCompact_Icc (a := -Mxy) (b := Mxy)).ultrafilter_le_nhds
        (𝒰.map fun n => ⟪osc.e (x.seq n), osc.e (y.seq n)⟫_ℝ) (by
          rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
          exact Eventually.of_forall hbdd)
      have hL' : Tendsto (fun n => ⟪osc.e (x.seq n), osc.e (y.seq n)⟫_ℝ) (𝒰 : Filter ℕ) (𝓝 L) := by
        rw [Tendsto, ← Ultrafilter.coe_map]; exact hL
      have : eH_lim x y = L := hL'.limUnder_eq
      rwa [this]
    have heH_bound : ∀ x y : BoundedSeq X,
        |eH_lim x y| ≤ ‖(osc.e : X →L[ℝ] H)‖ ^ 2 * ‖(BanachUltrapower.mk x : XU)‖ *
          ‖(BanachUltrapower.mk y : XU)‖ := fun x y => by
      have ht := (heH_tendsto x y).abs
      have ht_rhs := ((tendsto_norm_mk (𝒰 := 𝒰) x).mul (tendsto_norm_mk (𝒰 := 𝒰) y)).const_mul
        (‖(osc.e : X →L[ℝ] H)‖ ^ 2)
      have hle := le_of_tendsto_of_tendsto ht ht_rhs (Eventually.of_forall fun n => by
        calc |⟪osc.e (x.seq n), osc.e (y.seq n)⟫_ℝ|
            ≤ ‖osc.e (x.seq n)‖ * ‖osc.e (y.seq n)‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖(osc.e : X →L[ℝ] H)‖ * ‖x.seq n‖) * (‖(osc.e : X →L[ℝ] H)‖ * ‖y.seq n‖) := by
              gcongr <;> exact (osc.e : X →L[ℝ] H).le_opNorm _
          _ = ‖(osc.e : X →L[ℝ] H)‖ ^ 2 * (‖x.seq n‖ * ‖y.seq n‖) := by ring)
      linarith
    have heH_congr : ∀ x₁ y₁ x₂ y₂ : BoundedSeq X,
        (BoundedSeq.ultraSetoid X 𝒰).r x₁ x₂ → (BoundedSeq.ultraSetoid X 𝒰).r y₁ y₂ →
        eH_lim x₁ y₁ = eH_lim x₂ y₂ := by
      intro x₁ y₁ x₂ y₂ hx hy
      have hsub1 : eH_lim x₁ y₁ - eH_lim x₂ y₁ = eH_lim (x₁ - x₂) y₁ := by
        refine tendsto_nhds_unique ((heH_tendsto x₁ y₁).sub (heH_tendsto x₂ y₁)) ?_
        exact (heH_tendsto (x₁ - x₂) y₁).congr fun n => by
          change ⟪osc.e (x₁.seq n - x₂.seq n), osc.e (y₁.seq n)⟫_ℝ = _
          rw [map_sub, inner_sub_left]
      have hsub2 : eH_lim x₂ y₁ - eH_lim x₂ y₂ = eH_lim x₂ (y₁ - y₂) := by
        refine tendsto_nhds_unique ((heH_tendsto x₂ y₁).sub (heH_tendsto x₂ y₂)) ?_
        exact (heH_tendsto x₂ (y₁ - y₂)).congr fun n => by
          change ⟪osc.e (x₂.seq n), osc.e (y₁.seq n - y₂.seq n)⟫_ℝ = _
          rw [map_sub, inner_sub_right]
      have h01 : eH_lim (x₁ - x₂) y₁ = 0 := by
        have h := heH_bound (x₁ - x₂) y₁
        have hn : ‖(BanachUltrapower.mk (x₁ - x₂) : XU)‖ = 0 := hx
        rw [hn, mul_zero, zero_mul] at h; exact abs_nonpos_iff.1 h
      have h02 : eH_lim x₂ (y₁ - y₂) = 0 := by
        have h := heH_bound x₂ (y₁ - y₂)
        have hn : ‖(BanachUltrapower.mk (y₁ - y₂) : XU)‖ = 0 := hy
        rw [hn, mul_zero] at h; exact abs_nonpos_iff.1 h
      linarith
    let Bfun : XU → XU → ℝ := Quotient.lift₂ eH_lim heH_congr
    let B_clm : XU →L[ℝ] XU →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun a =>
            LinearMap.mkContinuous
              { toFun := fun b => Bfun a b
                map_add' := fun b₁ b₂ => by
                  induction a using BanachUltrapower.ind with
                  | h x => induction b₁ using BanachUltrapower.ind with
                    | h y₁ => induction b₂ using BanachUltrapower.ind with
                      | h y₂ =>
                        exact tendsto_nhds_unique (heH_tendsto x (y₁ + y₂))
                          (((heH_tendsto x y₁).add (heH_tendsto x y₂)).congr fun n => by
                            change _ = ⟪osc.e (x.seq n), osc.e (y₁.seq n + y₂.seq n)⟫_ℝ
                            rw [map_add, inner_add_right])
                map_smul' := fun c b => by
                  induction a using BanachUltrapower.ind with
                  | h x => induction b using BanachUltrapower.ind with
                    | h y =>
                      exact tendsto_nhds_unique (heH_tendsto x (c • y))
                        (((heH_tendsto x y).const_mul c).congr fun n => by
                          change _ = ⟪osc.e (x.seq n), osc.e (c • y.seq n)⟫_ℝ
                          rw [map_smul, real_inner_smul_right]) }
              (‖(osc.e : X →L[ℝ] H)‖ ^ 2 * ‖a‖) fun b => by
                induction a using BanachUltrapower.ind with
                | h x => induction b using BanachUltrapower.ind with
                  | h y => exact heH_bound x y
          map_add' := fun a₁ a₂ => by
            ext b
            induction a₁ using BanachUltrapower.ind with
            | h x₁ => induction a₂ using BanachUltrapower.ind with
              | h x₂ => induction b using BanachUltrapower.ind with
                | h y =>
                  exact tendsto_nhds_unique (heH_tendsto (x₁ + x₂) y)
                    (((heH_tendsto x₁ y).add (heH_tendsto x₂ y)).congr fun n => by
                      change _ = ⟪osc.e (x₁.seq n + x₂.seq n), osc.e (y.seq n)⟫_ℝ
                      rw [map_add, inner_add_left])
          map_smul' := fun c a => by
            ext b
            induction a using BanachUltrapower.ind with
            | h x => induction b using BanachUltrapower.ind with
              | h y =>
                exact tendsto_nhds_unique (heH_tendsto (c • x) y)
                  (((heH_tendsto x y).const_mul c).congr fun n => by
                    change _ = ⟪osc.e (c • x.seq n), osc.e (y.seq n)⟫_ℝ
                    rw [map_smul, real_inner_smul_left]) }
        (‖(osc.e : X →L[ℝ] H)‖ ^ 2) fun a => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          exact LinearMap.mkContinuous_norm_le _ (by positivity) _
    have hB_symm : ∀ a b : XU, B_clm a b = B_clm b a := fun a b => by
      induction a using BanachUltrapower.ind with
      | h x => induction b using BanachUltrapower.ind with
        | h y =>
          exact tendsto_nhds_unique (heH_tendsto x y)
            ((heH_tendsto y x).congr fun n => real_inner_comm _ _)
    set mB : ℝ := 1 / (‖(osc.e.symm : H →L[ℝ] X)‖ + 1) ^ 2
    have hB_coerc : ∀ a : XU, mB * ‖a‖ ^ 2 ≤ B_clm a a ∧ B_clm a a ≤ ‖(osc.e : X →L[ℝ] H)‖ ^ 2 * ‖a‖ ^ 2 := by
      intro a
      induction a using BanachUltrapower.ind with
      | h x =>
        refine ⟨?_, ?_⟩
        · have ht_l := ((tendsto_norm_mk (𝒰 := 𝒰) x).pow 2).const_mul mB
          have ht_r := heH_tendsto x x
          refine le_of_tendsto_of_tendsto ht_l ht_r (Eventually.of_forall fun n => ?_)
          dsimp only
          rw [real_inner_self_eq_norm_sq]
          have h1 : ‖x.seq n‖ ≤ (‖(osc.e.symm : H →L[ℝ] X)‖ + 1) * ‖osc.e (x.seq n)‖ := by
            have := (osc.e.symm : H →L[ℝ] X).le_opNorm (osc.e (x.seq n))
            change ‖osc.e.symm (osc.e (x.seq n))‖ ≤ _ at this
            rw [osc.e.symm_apply_apply] at this
            nlinarith [norm_nonneg (osc.e (x.seq n))]
          have hsq : ‖x.seq n‖ ^ 2 ≤ (‖(osc.e.symm : H →L[ℝ] X)‖ + 1) ^ 2 * ‖osc.e (x.seq n)‖ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) h1 2; rwa [mul_pow] at this
          dsimp [mB]; rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
        · have h := heH_bound x x
          have hsq : ‖(osc.e : X →L[ℝ] H)‖ ^ 2 * ‖(BanachUltrapower.mk x : XU)‖ *
              ‖(BanachUltrapower.mk x : XU)‖ =
              ‖(osc.e : X →L[ℝ] H)‖ ^ 2 * ‖(BanachUltrapower.mk x : XU)‖ ^ 2 := by ring
          change eH_lim x x ≤ _
          exact (le_abs_self _).trans (by linarith)
    obtain ⟨HU, instNHU, instIPHU, instCHU, eU, -⟩ :=
      exists_hilbert_equiv_with_inner hB_symm (by positivity : 0 < mB) hB_coerc
    exact ⟨HU, instNHU, instIPHU, instCHU, eU, trivial⟩
  obtain ⟨HU, instNHU, instIPHU, instCHU, eU, -⟩ := hXU_hilb
  let := instNHU; let := instIPHU; let := instCHU
  -- Unitarize the abelian group `G := Multiplicative (Fin 3 → ℝ)` acting via `t ↦ exp(∑ t_j B_j)`!
  let Bsum (t : Fin 3 → ℝ) : XU →L[ℝ] XU := ∑ i : Fin 3, t i • Bs i
  have hBsum_gU : ∀ t, Bsum t ∈ gU := fun t => by
    have hsum : Bsum t = t 0 • Bs 0 + t 1 • Bs 1 + t 2 • Bs 2 := by
      simp [Bsum, Fin.sum_univ_three]
    rw [hsum]
    exact hgU_lie.2.2.1 _ (hgU_lie.2.2.1 _ (hgU_lie.2.2.2.1 _ _ (hBs_mem 0)) _
      (hgU_lie.2.2.2.1 _ _ (hBs_mem 1))) _ (hgU_lie.2.2.2.1 _ _ (hBs_mem 2))
  have hBsum_comm : ∀ s t, Commute (Bsum s) (Bsum t) := fun s t => by
    change Bsum s * Bsum t = Bsum t * Bsum s
    have h0 : opBracket (Bsum s) (Bsum t) = 0 := by
      simp only [Bsum, opBracket]
      have hcomm : ∀ i j : Fin 3, Bs i * Bs j = Bs j * Bs i := fun i j => sub_eq_zero.1 (hBs_comm i j)
      simp only [Fin.sum_univ_three, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
      simp only [hcomm 0 1, hcomm 0 2, hcomm 1 2]; module
    exact sub_eq_zero.1 h0
  let π : ULift.{u} (Multiplicative (Fin 3 → ℝ)) →* (HU ≃L[ℝ] HU) :=
    { toFun := fun g =>
        let t : Fin 3 → ℝ := Multiplicative.toAdd g.down
        eU.symm.trans ((expIso (hgU_skew (Bsum t) (hBsum_gU t))).toContinuousLinearEquiv.trans eU)
      map_one' := by
        ext u
        change eU (NormedSpace.exp (Bsum 0) (eU.symm u)) = u
        have h0 : Bsum 0 = 0 := by simp [Bsum]
        rw [h0, NormedSpace.exp_zero]; exact eU.apply_symm_apply u
      map_mul' := fun g₁ g₂ => by
        ext u
        set t₁ : Fin 3 → ℝ := Multiplicative.toAdd g₁.down
        set t₂ : Fin 3 → ℝ := Multiplicative.toAdd g₂.down
        have hadd : Bsum (t₁ + t₂) = Bsum t₁ + Bsum t₂ := by
          simp only [Bsum, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        change eU (NormedSpace.exp (Bsum (t₁ + t₂)) (eU.symm u)) =
          eU (NormedSpace.exp (Bsum t₁) (eU.symm (eU (NormedSpace.exp (Bsum t₂) (eU.symm u)))))
        rw [hadd, exp_add_of_commute_clm (hBsum_comm t₁ t₂), eU.symm_apply_apply]; rfl }
  have hπ_bdd : ∃ C : ℝ, 0 < C ∧ ∀ g : ULift.{u} (Multiplicative (Fin 3 → ℝ)), ‖(π g : HU →L[ℝ] HU)‖ ≤ C := by
    refine ⟨‖(eU : XU →L[ℝ] HU)‖ * ‖(eU.symm : HU →L[ℝ] XU)‖ + 1, by positivity, fun g => ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    set t : Fin 3 → ℝ := Multiplicative.toAdd g.down
    change ‖eU (NormedSpace.exp (Bsum t) (eU.symm u))‖ ≤ _
    have hiso : ‖NormedSpace.exp (Bsum t) (eU.symm u)‖ = ‖eU.symm u‖ := by
      have := hgU_skew (Bsum t) (hBsum_gU t) 1 (eU.symm u)
      simpa using this
    calc ‖eU (NormedSpace.exp (Bsum t) (eU.symm u))‖
        ≤ ‖(eU : XU →L[ℝ] HU)‖ * ‖NormedSpace.exp (Bsum t) (eU.symm u)‖ := (eU : XU →L[ℝ] HU).le_opNorm _
      _ = ‖(eU : XU →L[ℝ] HU)‖ * ‖eU.symm u‖ := by rw [hiso]
      _ ≤ ‖(eU : XU →L[ℝ] HU)‖ * (‖(eU.symm : HU →L[ℝ] XU)‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left ((eU.symm : HU →L[ℝ] XU).le_opNorm u) (norm_nonneg _)
      _ ≤ (‖(eU : XU →L[ℝ] HU)‖ * ‖(eU.symm : HU →L[ℝ] XU)‖ + 1) * ‖u‖ := by
          nlinarith [norm_nonneg u]
  obtain ⟨eD, heD⟩ := hDixmier HU (ULift.{u} (Multiplicative (Fin 3 → ℝ))) π hπ_bdd
  let φ : XU ≃L[ℝ] HU := eU.trans eD
  let As : Fin 3 → (HU →L[ℝ] HU) := fun i =>
    φ.toContinuousLinearMap.comp ((Bs i).comp φ.symm.toContinuousLinearMap)
  have hAs_skew : ∀ i : Fin 3, (As i)† = -As i := fun i => by
    ext u; apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    -- Differentiate `t ↦ ⟪φ (exp(t Bs i) (φ.symm u)), φ (exp(t Bs i) (φ.symm v))⟫ = ⟪u, v⟫` at `0`!
    let γ : ℝ → HU := fun s => φ (NormedSpace.exp (s • Bs i) (φ.symm u))
    let η : ℝ → HU := fun s => φ (NormedSpace.exp (s • Bs i) (φ.symm v))
    have hγ : HasDerivAt γ (As i u) 0 := by
      have h1 := ((φ.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ XU (φ.symm u))).hasFDerivAt).comp_hasDerivAt 0
        (hasDerivAt_exp_smul_zero (Bs i))
      exact h1
    have hη : HasDerivAt η (As i v) 0 := by
      have h1 := ((φ.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ XU (φ.symm v))).hasFDerivAt).comp_hasDerivAt 0
        (hasDerivAt_exp_smul_zero (Bs i))
      exact h1
    have hconst : ∀ s : ℝ, ⟪γ s, η s⟫_ℝ = ⟪u, v⟫_ℝ := fun s => by
      let t : Fin 3 → ℝ := Pi.single i s
      have hB_eq : Bsum t = s • Bs i := by
        simp [Bsum, t]
      have h1 := heD (ULift.up (Multiplicative.ofAdd t)) (eD.symm u) (eD.symm v)
      simp only [π, MonoidHom.coe_mk, OneHom.coe_mk, ContinuousLinearEquiv.trans_apply,
        toAdd_ofAdd, hB_eq, eD.apply_symm_apply] at h1
      exact h1
    have h0 : HasDerivAt (fun s => ⟪γ s, η s⟫_ℝ) 0 0 := by
      simpa [hconst] using hasDerivAt_const (0 : ℝ) ⟪u, v⟫_ℝ
    have hd := hγ.inner ℝ hη
    have heq := hd.unique h0
    have hγ0 : γ 0 = u := by simp [γ, NormedSpace.exp_zero]
    have hη0 : η 0 = v := by simp [η, NormedSpace.exp_zero]
    rw [hγ0, hη0] at heq
    rw [neg_apply, inner_neg_left]; linarith
  have hAs_comm : ∀ i j : Fin 3, As i * As j = As j * As i := fun i j => by
    ext u
    change φ (Bs i (φ.symm (φ (Bs j (φ.symm u))))) = φ (Bs j (φ.symm (φ (Bs i (φ.symm u)))))
    rw [φ.symm_apply_apply, φ.symm_apply_apply]
    have h := DFunLike.congr_fun (sub_eq_zero.1 (hBs_comm i j)) (φ.symm u)
    exact congrArg φ h
  let Hs : Fin 3 → (Hc HU →L[ℂ] Hc HU) := fun i => (-Complex.I) • Hc.opC (As i)
  have hHs_adj : ∀ i : Fin 3, (Hs i)† = Hs i := fun i => Hc.selfAdjoint_neg_I_smul_opC (hAs_skew i)
  have hHs_comm : ∀ i j : Fin 3, Hs i * Hs j = Hs j * Hs i := fun i j => by
    simp only [Hs, smul_mul_assoc, mul_smul_comm, ← Hc.opC_mul, hAs_comm i j]
  have : Nontrivial (Hc HU) := ⟨⟨⟨φ x₀U, 0⟩, 0, fun h => by
    have h1 := congrArg Hc.re h
    have h2 : x₀U = 0 := φ.injective (by simpa using h1)
    have : (1 : ℝ) = 0 := by rw [← hx₀, ← (diagEmbed X 𝒰).norm_map x₀, show diagEmbed X 𝒰 x₀ = x₀U from rfl, h2, norm_zero]
    norm_num at this⟩⟩
  obtain ⟨μ, hμ⟩ := exists_joint_approx_eigvec hSpecProj Hs hHs_adj hHs_comm
  choose zn hzn1 hzn_app using fun n : ℕ => hμ (1 / ((n : ℝ) + 1)) (by positivity)
  -- Pass to the second ultrapower `XUU := BanachUltrapower XU 𝒰`!
  let XUU := BanachUltrapower XU 𝒰
  let gUU := closure (ultraSet (𝒰 := 𝒰) gU)
  have hXU_inf : ¬ Module.Finite ℝ XU := fun hfin =>
    hInf (Module.Finite.of_injective (diagEmbed X 𝒰).toLinearMap (diagEmbed X 𝒰).injective)
  have hXU_US : IsUniformlySmooth XU := isUniformlySmooth_ultrapower hUS
  have hx₀U1 : ‖x₀U‖ = 1 := by
    change ‖diagEmbed X 𝒰 x₀‖ = 1
    rw [(diagEmbed X 𝒰).norm_map]; exact hx₀
  obtain ⟨hgUU_lie, hgUU_skew, hgUU_uit, -, hKUU_fin, hKUU_rank, -⟩ :=
    ultrapower_uit_isotropy_data hXU_inf hXU_US hΛ₀ hgU_lie hgU_skew hgU_uit hx₀U1 hKU_fin 𝒰
      hUC hLTAnalytic hLumer hBCH
  let pseq : BoundedSeq XU :=
    ⟨fun n => φ.symm (zn n).re, ‖(φ.symm : HU →L[ℝ] XU)‖, ContinuousLinearMap.opNorm_nonneg _, fun n => by
      refine ((φ.symm : HU →L[ℝ] XU).le_opNorm _).trans ?_
      have hre : ‖(zn n).re‖ ≤ 1 := by
        have h := Hc.norm_sq_eq (zn n); rw [hzn1 n, one_pow] at h
        nlinarith [norm_nonneg (zn n).re, sq_nonneg ‖(zn n).im‖]
      exact mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hre⟩
  let qseq : BoundedSeq XU :=
    ⟨fun n => φ.symm (zn n).im, ‖(φ.symm : HU →L[ℝ] XU)‖, ContinuousLinearMap.opNorm_nonneg _, fun n => by
      refine ((φ.symm : HU →L[ℝ] XU).le_opNorm _).trans ?_
      have him : ‖(zn n).im‖ ≤ 1 := by
        have h := Hc.norm_sq_eq (zn n); rw [hzn1 n, one_pow] at h
        nlinarith [norm_nonneg (zn n).im, sq_nonneg ‖(zn n).re‖]
      exact mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) him⟩
  let phat : XUU := BanachUltrapower.mk pseq
  let qhat : XUU := BanachUltrapower.mk qseq
  have hpq_ne : phat ≠ 0 ∨ qhat ≠ 0 := by
    by_contra h; push Not at h
    have h1 : ∀ n : ℕ, 1 ≤ (‖(φ : XU →L[ℝ] HU)‖ + 1) * (‖pseq.seq n‖ + ‖qseq.seq n‖) := fun n => by
      have hsq := Hc.norm_sq_eq (zn n); rw [hzn1 n, one_pow] at hsq
      have hsum : 1 ≤ ‖(zn n).re‖ + ‖(zn n).im‖ := by
        nlinarith [norm_nonneg (zn n).re, norm_nonneg (zn n).im]
      have hr : ‖(zn n).re‖ ≤ ‖(φ : XU →L[ℝ] HU)‖ * ‖pseq.seq n‖ := by
        have := (φ : XU →L[ℝ] HU).le_opNorm (pseq.seq n)
        simpa [pseq] using this
      have hi : ‖(zn n).im‖ ≤ ‖(φ : XU →L[ℝ] HU)‖ * ‖qseq.seq n‖ := by
        have := (φ : XU →L[ℝ] HU).le_opNorm (qseq.seq n)
        simpa [qseq] using this
      nlinarith [norm_nonneg (pseq.seq n), norm_nonneg (qseq.seq n)]
    have hge := ge_of_tendsto (((tendsto_norm_mk (𝒰 := 𝒰) pseq).add (tendsto_norm_mk (𝒰 := 𝒰) qseq)).const_mul
      (‖(φ : XU →L[ℝ] HU)‖ + 1)) (Eventually.of_forall h1)
    change 1 ≤ (‖(φ : XU →L[ℝ] HU)‖ + 1) * (‖phat‖ + ‖qhat‖) at hge
    rw [h.1, h.2, norm_zero, add_zero, mul_zero] at hge
    norm_num at hge
  let Bshat : Fin 3 → (XUU →L[ℝ] XUU) := fun i =>
    ultraCLM (𝒰 := 𝒰) (fun _ => Bs i) ⟨‖Bs i‖, norm_nonneg _, fun _ => le_rfl⟩
  have hBshat_mem : ∀ i : Fin 3, Bshat i ∈ gUU := fun i =>
    subset_closure ⟨fun _ => Bs i, ⟨‖Bs i‖, norm_nonneg _, fun _ => le_rfl⟩, fun _ => hBs_mem i, rfl⟩
  have hBshat_p : ∀ i : Fin 3, Bshat i phat = (-μ i) • qhat := fun i => by
    rw [← sub_eq_zero, ← norm_eq_zero]
    have ht := tendsto_norm_mk (𝒰 := 𝒰) (BoundedSeq.mapCLM (Bs i) pseq - (-μ i) • qseq)
    have hmk : BanachUltrapower.mk (𝒰 := 𝒰) (BoundedSeq.mapCLM (Bs i) pseq - (-μ i) • qseq) =
        Bshat i phat - (-μ i) • qhat := rfl
    rw [hmk] at ht
    refine tendsto_nhds_unique ht (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
        (Nat.cofinite_eq_atTop ▸ h𝒰_le)).const_mul ‖(φ.symm : HU →L[ℝ] XU)‖)))
    have him : ((Hs i - (μ i : ℂ) • (1 : Hc HU →L[ℂ] Hc HU)) (zn n)).im =
        -(As i (zn n).re + μ i • (zn n).im) := by
      change ((-Complex.I).im • As i (zn n).re + (-Complex.I).re • As i (zn n).im) -
          ((μ i : ℂ).im • (zn n).re + (μ i : ℂ).re • (zn n).im) = _
      simp; abel
    have hle_im : ‖As i (zn n).re + μ i • (zn n).im‖ ≤ 1 / ((n : ℝ) + 1) := by
      have h1 := hzn_app n i
      have hsq := Hc.norm_sq_eq ((Hs i - (μ i : ℂ) • (1 : Hc HU →L[ℂ] Hc HU)) (zn n))
      have h2 : ‖((Hs i - (μ i : ℂ) • (1 : Hc HU →L[ℂ] Hc HU)) (zn n)).im‖ ≤
          ‖(Hs i - (μ i : ℂ) • (1 : Hc HU →L[ℂ] Hc HU)) (zn n)‖ := by
        nlinarith [norm_nonneg ((Hs i - (μ i : ℂ) • (1 : Hc HU →L[ℂ] Hc HU)) (zn n)),
          norm_nonneg ((Hs i - (μ i : ℂ) • (1 : Hc HU →L[ℂ] Hc HU)) (zn n)).im,
          sq_nonneg ‖((Hs i - (μ i : ℂ) • (1 : Hc HU →L[ℂ] Hc HU)) (zn n)).re‖]
      rw [him, norm_neg] at h2; exact h2.trans h1
    have hEq : Bs i (pseq.seq n) - (-μ i) • qseq.seq n = φ.symm (As i (zn n).re + μ i • (zn n).im) := by
      change Bs i (φ.symm (zn n).re) - (-μ i) • φ.symm (zn n).im =
        φ.symm (φ (Bs i (φ.symm (zn n).re)) + μ i • (zn n).im)
      rw [map_add, φ.symm_apply_apply, map_smul, neg_smul, sub_neg_eq_add]
    change ‖Bs i (pseq.seq n) - (-μ i) • qseq.seq n‖ ≤ _
    rw [hEq]
    simpa [one_div] using ((φ.symm : HU →L[ℝ] XU).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hle_im (ContinuousLinearMap.opNorm_nonneg _))
  have hBshat_q : ∀ i : Fin 3, Bshat i qhat = μ i • phat := fun i => by
    rw [← sub_eq_zero, ← norm_eq_zero]
    have ht := tendsto_norm_mk (𝒰 := 𝒰) (BoundedSeq.mapCLM (Bs i) qseq - μ i • pseq)
    have hmk : BanachUltrapower.mk (𝒰 := 𝒰) (BoundedSeq.mapCLM (Bs i) qseq - μ i • pseq) =
        Bshat i qhat - μ i • phat := rfl
    rw [hmk] at ht
    refine tendsto_nhds_unique ht (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
        (Nat.cofinite_eq_atTop ▸ h𝒰_le)).const_mul ‖(φ.symm : HU →L[ℝ] XU)‖)))
    have hre : ((Hs i - (μ i : ℂ) • (1 : Hc HU →L[ℂ] Hc HU)) (zn n)).re =
        As i (zn n).im - μ i • (zn n).re := by
      change ((-Complex.I).re • As i (zn n).re - (-Complex.I).im • As i (zn n).im) -
          ((μ i : ℂ).re • (zn n).re - (μ i : ℂ).im • (zn n).im) = _
      simp
    have hle_re : ‖As i (zn n).im - μ i • (zn n).re‖ ≤ 1 / ((n : ℝ) + 1) := by
      have h1 := hzn_app n i
      have hsq := Hc.norm_sq_eq ((Hs i - (μ i : ℂ) • (1 : Hc HU →L[ℂ] Hc HU)) (zn n))
      have h2 : ‖((Hs i - (μ i : ℂ) • (1 : Hc HU →L[ℂ] Hc HU)) (zn n)).re‖ ≤
          ‖(Hs i - (μ i : ℂ) • (1 : Hc HU →L[ℂ] Hc HU)) (zn n)‖ := by
        nlinarith [norm_nonneg ((Hs i - (μ i : ℂ) • (1 : Hc HU →L[ℂ] Hc HU)) (zn n)),
          norm_nonneg ((Hs i - (μ i : ℂ) • (1 : Hc HU →L[ℂ] Hc HU)) (zn n)).re,
          sq_nonneg ‖((Hs i - (μ i : ℂ) • (1 : Hc HU →L[ℂ] Hc HU)) (zn n)).im‖]
      rw [hre] at h2; exact h2.trans h1
    have hEq : Bs i (qseq.seq n) - μ i • pseq.seq n = φ.symm (As i (zn n).im - μ i • (zn n).re) := by
      change Bs i (φ.symm (zn n).im) - μ i • φ.symm (zn n).re =
        φ.symm (φ (Bs i (φ.symm (zn n).im)) - μ i • (zn n).re)
      rw [map_sub, φ.symm_apply_apply, map_smul]
    change ‖Bs i (qseq.seq n) - μ i • pseq.seq n‖ ≤ _
    rw [hEq]
    simpa [one_div] using ((φ.symm : HU →L[ℝ] XU).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hle_re (ContinuousLinearMap.opNorm_nonneg _))
  -- Pick nonzero `what ∈ {phat, qhat}` and normalize to unit vector `wunit ∈ XUU`.
  classical
  let what : XUU := if phat = 0 then qhat else phat
  have hwhat_ne : what ≠ 0 := by
    dsimp [what]; split_ifs with h
    · exact hpq_ne.resolve_left (not_not.2 h)
    · exact h
  have hwhat_pos : 0 < ‖what‖ := norm_pos_iff.2 hwhat_ne
  let wunit : XUU := ‖what‖⁻¹ • what
  have hwunit1 : ‖wunit‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwhat_pos, inv_mul_cancel₀ hwhat_pos.ne']
  -- The kernel of `ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ`, `c ↦ ∑ i, c i * μ i`, has `finrank ≥ 2` and injects into `isotropySet gUU wunit`!
  let ℓ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun c => ∑ i : Fin 3, c i * μ i
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [mul_assoc, Finset.mul_sum] }
  have hkerℓ_ge2 : 2 ≤ Module.finrank ℝ (LinearMap.ker ℓ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
    have hdom : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    have hran : Module.finrank ℝ (LinearMap.range ℓ) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range ℓ)
      simpa using this
    omega
  let toIso : LinearMap.ker ℓ →ₗ[ℝ]
      lieSubmodule (isotropySet gUU wunit) (isNormClosedLieSubalgebra_isotropySet hgUU_lie) :=
    { toFun := fun c =>
        ⟨∑ i : Fin 3, c.1 i • Bshat i,
          ⟨by
            rw [Fin.sum_univ_three]
            exact hgUU_lie.2.2.1 _ (hgUU_lie.2.2.1 _ (hgUU_lie.2.2.2.1 _ _ (hBshat_mem 0)) _
              (hgUU_lie.2.2.2.1 _ _ (hBshat_mem 1))) _ (hgUU_lie.2.2.2.1 _ _ (hBshat_mem 2)),
           by
            have hℓ0 : ∑ i : Fin 3, c.1 i * μ i = 0 := c.2
            have hp0 : (∑ i : Fin 3, c.1 i • Bshat i) phat = 0 := by
              rw [Fin.sum_univ_three]
              simp only [add_apply, smul_apply, hBshat_p, smul_smul, ← add_smul]
              have hℓ' : c.1 0 * μ 0 + c.1 1 * μ 1 + c.1 2 * μ 2 = 0 := by
                simpa [Fin.sum_univ_three] using hℓ0
              have : c.1 0 * -μ 0 + c.1 1 * -μ 1 + c.1 2 * -μ 2 = 0 := by linarith
              rw [this, zero_smul]
            have hq0 : (∑ i : Fin 3, c.1 i • Bshat i) qhat = 0 := by
              rw [Fin.sum_univ_three]
              simp only [add_apply, smul_apply, hBshat_q, smul_smul, ← add_smul]
              have hℓ' : c.1 0 * μ 0 + c.1 1 * μ 1 + c.1 2 * μ 2 = 0 := by
                simpa [Fin.sum_univ_three] using hℓ0
              rw [hℓ', zero_smul]
            have hw0 : (∑ i : Fin 3, c.1 i • Bshat i) what = 0 := by
              dsimp [what]; split_ifs <;> assumption
            change (∑ i : Fin 3, c.1 i • Bshat i) (‖what‖⁻¹ • what) = 0
            rw [map_smul, hw0, smul_zero]⟩⟩
      map_add' := fun a b => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun r a => Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
  have htoIso_inj : Function.Injective toIso := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    apply Subtype.ext
    have h0 : (∑ i : Fin 3, c.1 i • Bshat i) = 0 := congrArg Subtype.val hc
    have hdiag0 : ultraCLM (𝒰 := 𝒰) (fun _ => ∑ i : Fin 3, c.1 i • Bs i)
        ⟨‖∑ i : Fin 3, c.1 i • Bs i‖, norm_nonneg _, fun _ => le_rfl⟩ = 0 := by
      have heq : ultraCLM (𝒰 := 𝒰) (fun _ => ∑ i : Fin 3, c.1 i • Bs i)
          ⟨‖∑ i : Fin 3, c.1 i • Bs i‖, norm_nonneg _, fun _ => le_rfl⟩ =
          ∑ i : Fin 3, c.1 i • Bshat i := by
        have hrhs : ∑ i : Fin 3, c.1 i • Bshat i =
            c.1 0 • Bshat 0 + c.1 1 • Bshat 1 + c.1 2 • Bshat 2 := Fin.sum_univ_three _
        rw [hrhs]
        have hs0 := ultraCLM_smul (𝒰 := 𝒰) (c.1 0) (fun _ => Bs 0) ⟨‖Bs 0‖, norm_nonneg _, fun _ => le_rfl⟩
        have hs1 := ultraCLM_smul (𝒰 := 𝒰) (c.1 1) (fun _ => Bs 1) ⟨‖Bs 1‖, norm_nonneg _, fun _ => le_rfl⟩
        have hs2 := ultraCLM_smul (𝒰 := 𝒰) (c.1 2) (fun _ => Bs 2) ⟨‖Bs 2‖, norm_nonneg _, fun _ => le_rfl⟩
        have h12 := ultraCLM_add (𝒰 := 𝒰) (fun _ => c.1 0 • Bs 0) (fun _ => c.1 1 • Bs 1)
          ⟨‖c.1 0 • Bs 0‖, norm_nonneg _, fun _ => le_rfl⟩
          ⟨‖c.1 1 • Bs 1‖, norm_nonneg _, fun _ => le_rfl⟩
        have h123 := ultraCLM_add (𝒰 := 𝒰) (fun _ => c.1 0 • Bs 0 + c.1 1 • Bs 1) (fun _ => c.1 2 • Bs 2)
          ⟨‖c.1 0 • Bs 0 + c.1 1 • Bs 1‖, norm_nonneg _, fun _ => le_rfl⟩
          ⟨‖c.1 2 • Bs 2‖, norm_nonneg _, fun _ => le_rfl⟩
        dsimp only [Bshat]
        rw [← hs0, ← hs1, ← hs2, ← h12, ← h123]
        exact ContinuousLinearMap.ext fun y => by
          induction y using BanachUltrapower.ind with
          | h s =>
            rw [ultraCLM_mk, ultraCLM_mk]; congr 1; ext n
            change (∑ i : Fin 3, c.1 i • Bs i) (s.seq n) = _
            simp [Fin.sum_univ_three]
      rw [heq, h0]
    have hsum0 : ∑ i : Fin 3, c.1 i • Bs i = 0 := by
      ext y
      have h1 : diagEmbed XU 𝒰 ((∑ i : Fin 3, c.1 i • Bs i) y) = 0 := by
        have := DFunLike.congr_fun hdiag0 (diagEmbed XU 𝒰 y)
        exact this
      exact (diagEmbed XU 𝒰).injective (h1.trans (map_zero (diagEmbed XU 𝒰)).symm)
    exact funext (Fintype.linearIndependent_iff.1 hBs_li c.1 hsum0)
  -- Compare with `finrank (isotropySet gUU wunit) = finrank (isotropySet gUU (diagEmbed XU 𝒰 x₀U)) = 1`!
  have hXUU_dim : 1 < Module.rank ℝ XUU := by
    have hXU_dim : 1 < Module.rank ℝ XU := lt_of_lt_of_le hdim1 (LinearMap.rank_le_of_injective _ (diagEmbed X 𝒰).injective)
    exact lt_of_lt_of_le hXU_dim (LinearMap.rank_le_of_injective _ (diagEmbed XU 𝒰).injective)
  have hXUU_US : IsUniformlySmooth XUU := isUniformlySmooth_ultrapower hXU_US
  have hx₀UU1 : ‖diagEmbed XU 𝒰 x₀U‖ = 1 := by
    rw [(diagEmbed XU 𝒰).norm_map]; exact hx₀U1
  obtain ⟨T, hT_exp, hT_map⟩ := expGroup_transitive hXUU_dim hXUU_US hΛ₀ hgUU_lie hgUU_skew hgUU_uit hBCH
    (diagEmbed XU 𝒰 x₀U) wunit hx₀UU1 hwunit1
  let eIso : lieSubmodule (isotropySet gUU (diagEmbed XU 𝒰 x₀U)) (isNormClosedLieSubalgebra_isotropySet hgUU_lie) ≃ₗ[ℝ]
      lieSubmodule (isotropySet gUU wunit) (isNormClosedLieSubalgebra_isotropySet hgUU_lie) :=
    { toFun := fun K =>
        ⟨(T : XUU →L[ℝ] XUU) * K.1 * (T.symm : XUU →L[ℝ] XUU),
          ⟨expGroup_conj_mem hgUU_lie hgUU_skew hT_exp K.2.1, by
            change T (K.1 (T.symm wunit)) = 0
            have : T.symm wunit = diagEmbed XU 𝒰 x₀U := by rw [← hT_map, T.symm_apply_apply]
            rw [this, K.2.2, map_zero]⟩⟩
      invFun := fun K =>
        ⟨(T.symm : XUU →L[ℝ] XUU) * K.1 * (T : XUU →L[ℝ] XUU),
          ⟨expGroup_conj_mem hgUU_lie hgUU_skew ((expGroup gUU hgUU_skew).inv_mem hT_exp) K.2.1, by
            change T.symm (K.1 (T (diagEmbed XU 𝒰 x₀U))) = 0
            rw [hT_map, K.2.2, map_zero]⟩⟩
      left_inv := fun K => Subtype.ext (by ext y; change T.symm (T (K.1 (T.symm (T y)))) = K.1 y; simp)
      right_inv := fun K => Subtype.ext (by ext y; change T (T.symm (K.1 (T (T.symm y)))) = K.1 y; simp)
      map_add' := fun A B => Subtype.ext (by ext y; simp [map_add])
      map_smul' := fun c A => Subtype.ext (by ext y; simp) }
  have := hKUU_fin
  have : Module.Finite ℝ (lieSubmodule (isotropySet gUU wunit) (isNormClosedLieSubalgebra_isotropySet hgUU_lie)) :=
    Module.Finite.equiv eIso
  have hrank1 : Module.finrank ℝ (lieSubmodule (isotropySet gUU wunit) (isNormClosedLieSubalgebra_isotropySet hgUU_lie)) = 1 := by
    rw [← eIso.finrank_eq, hKUU_rank, hKU_rank, hKdim1]
  have hge2 : 2 ≤ Module.finrank ℝ (lieSubmodule (isotropySet gUU wunit) (isNormClosedLieSubalgebra_isotropySet hgUU_lie)) :=
    hkerℓ_ge2.trans (LinearMap.finrank_le_finrank_of_injective htoIso_inj)
  omega


omit [CompleteSpace X] in
private theorem mem_diagEmbed_map_of_approx
    (𝒰 : Ultrafilter ℕ) (F : Submodule ℝ X) [Module.Finite ℝ F] (y : BoundedSeq X)
    (fn : ℕ → F) (C : ℝ) (hC : ∀ n, ‖fn n‖ ≤ C)
    (hdist : Tendsto (fun n => ‖y.seq n - (fn n).1‖) (𝒰 : Filter ℕ) (𝓝 0)) :
    BanachUltrapower.mk (𝒰 := 𝒰) y ∈ F.map (diagEmbed X 𝒰).toLinearMap := by
  have hcomp : IsCompact (Metric.closedBall (0 : F) C) := isCompact_closedBall 0 C
  obtain ⟨w, -, hw⟩ := hcomp.ultrafilter_le_nhds (𝒰.map fn) (by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    exact Eventually.of_forall fun n => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hC n)
  have hw' : Tendsto fn (𝒰 : Filter ℕ) (𝓝 w) := by
    rw [Tendsto, ← Ultrafilter.coe_map]; exact hw
  have hw_norm : Tendsto (fun n => ‖(fn n).1 - w.1‖) (𝒰 : Filter ℕ) (𝓝 0) := by
    have h1 := (hw'.sub_const w).norm
    simpa using h1
  have hyw : Tendsto (fun n => ‖y.seq n - w.1‖) (𝒰 : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hdist.add hw_norm)
    have : y.seq n - w.1 = (y.seq n - (fn n).1) + ((fn n).1 - w.1) := by abel
    rw [this]; exact norm_add_le _ _
  have heq : BanachUltrapower.mk (𝒰 := 𝒰) y = diagEmbed X 𝒰 w.1 := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    have ht := tendsto_norm_mk (𝒰 := 𝒰) (y - ⟨fun _ => w.1, ‖w.1‖, norm_nonneg _, fun _ => le_rfl⟩)
    exact tendsto_nhds_unique ht hyw
  exact ⟨w.1, w.2, heq.symm⟩

omit [CompleteSpace X] in
set_option maxHeartbeats 600000 in
/-- **Fact C subspace bound:** builds the finite-dimensional real subspace `F₂ ≤ X` capturing
evaluations at `x₀U` of all weight-`2ω` operators for `ad(K₀U)`. -/
private theorem a15_one_dim_E2ω_subspace
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) (osc : IsotropyOscData X H x₀)
    {K₀ : X →L[ℝ] X} (hK₀_x0 : K₀ x₀ = 0) (hK0_f : ∀ y : X, osc.f (K₀ y) = 0)
    {HV : Submodule ℝ H} [CompleteSpace HV]
    (eVH : LinearMap.ker (osc.f : X →ₗ[ℝ] ℝ) ≃L[ℝ] HV)
    (heVH_val : ∀ v : LinearMap.ker (osc.f : X →ₗ[ℝ] ℝ), (eVH v).1 = osc.e v.1)
    (K0V : HV →L[ℝ] HV) (hK0V_val : ∀ v : HV, (K0V v).1 = osc.e (K₀ (osc.e.symm v.1)))
    (PH : ℝ → Hc HV →L[ℂ] Hc HV)
    (hH₀_adj : ((-Complex.I) • Hc.opC K0V)† = (-Complex.I) • Hc.opC K0V)
    (hPH_proj : ∀ t, IsOrthProj (PH t))
    (hPH_comm : ∀ t (S : Hc HV →L[ℂ] Hc HV),
      S * ((-Complex.I) • Hc.opC K0V) = ((-Complex.I) • Hc.opC K0V) * S → S * PH t = PH t * S)
    (hPH_le : ∀ t z, RCLike.re ⟪((-Complex.I) • Hc.opC K0V) (PH t z), PH t z⟫_ℂ ≤ t * ‖PH t z‖ ^ 2)
    (hPH_ge : ∀ t z, t * ‖((1 : Hc HV →L[ℂ] Hc HV) - PH t) z‖ ^ 2 ≤
      RCLike.re ⟪((-Complex.I) • Hc.opC K0V) (((1 : Hc HV →L[ℂ] Hc HV) - PH t) z),
        ((1 : Hc HV →L[ℂ] Hc HV) - PH t) z⟫_ℂ)
    {ω : ℝ} (hω_pos : 0 < ω)
    (hgt_ω_fin : ∀ t > ω, Module.Finite ℂ
      (LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH t : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV)))
    (hlt_neg_ω_fin : ∀ t > ω, Module.Finite ℂ (LinearMap.range (PH (-t) : Hc HV →ₗ[ℂ] Hc HV)))
    (𝒰 : Ultrafilter ℕ) :
    ∃ F₂ : Submodule ℝ X, Module.Finite ℝ F₂ ∧
      ∀ B C : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰,
        opBracket (ultraCLM (𝒰 := 𝒰) (fun _ => K₀) ⟨‖K₀‖, norm_nonneg K₀, fun _ => le_rfl⟩) B =
          (-(2 * ω)) • C →
        opBracket (ultraCLM (𝒰 := 𝒰) (fun _ => K₀) ⟨‖K₀‖, norm_nonneg K₀, fun _ => le_rfl⟩) C =
          (2 * ω) • B →
        B (diagEmbed X 𝒰 x₀) ∈ F₂.map (diagEmbed X 𝒰).toLinearMap ∧
        C (diagEmbed X 𝒰 x₀) ∈ F₂.map (diagEmbed X 𝒰).toLinearMap := by
  let V : Submodule ℝ X := LinearMap.ker (osc.f : X →ₗ[ℝ] ℝ)
  let H₀ : Hc HV →L[ℂ] Hc HV := (-Complex.I) • Hc.opC K0V
  let x₀U : BanachUltrapower X 𝒰 := diagEmbed X 𝒰 x₀
  let K₀U : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰 :=
    ultraCLM (𝒰 := 𝒰) (fun _ => K₀) ⟨‖K₀‖, norm_nonneg K₀, fun _ => le_rfl⟩
  have hfin_pos := hgt_ω_fin (3 * ω / 2) (by linarith)
  have hfin_neg := hlt_neg_ω_fin (3 * ω / 2) (by linarith)
  let Rfin : Hc HV →L[ℂ] Hc HV := PH (-(3 * ω / 2)) + ((1 : Hc HV →L[ℂ] Hc HV) - PH (3 * ω / 2))
  have hRfin_finC : Module.Finite ℂ (LinearMap.range (Rfin : Hc HV →ₗ[ℂ] Hc HV)) := by
    have := hfin_neg; have := hfin_pos
    have hle : LinearMap.range (Rfin : Hc HV →ₗ[ℂ] Hc HV) ≤
        LinearMap.range (PH (-(3 * ω / 2)) : Hc HV →ₗ[ℂ] Hc HV) ⊔
        LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH (3 * ω / 2) : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV) := by
      rintro _ ⟨z, rfl⟩
      exact Submodule.add_mem_sup ⟨z, rfl⟩ ⟨z, rfl⟩
    let addR : (LinearMap.range (PH (-(3 * ω / 2)) : Hc HV →ₗ[ℂ] Hc HV) ×
        LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH (3 * ω / 2) : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV)) →ₗ[ℂ]
        ↥(LinearMap.range (PH (-(3 * ω / 2)) : Hc HV →ₗ[ℂ] Hc HV) ⊔
          LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH (3 * ω / 2) : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV)) :=
      { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
        map_add' := fun a b => Subtype.ext (by
          change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) = (a.1.1 + a.2.1) + (b.1.1 + b.2.1); abel)
        map_smul' := fun c a => Subtype.ext (Hc.ext
          (by change (c.re • a.1.1.re - c.im • a.1.1.im) + (c.re • a.2.1.re - c.im • a.2.1.im) =
                c.re • (a.1.1.re + a.2.1.re) - c.im • (a.1.1.im + a.2.1.im)
              simp only [smul_add]; abel)
          (by change (c.im • a.1.1.re + c.re • a.1.1.im) + (c.im • a.2.1.re + c.re • a.2.1.im) =
                c.im • (a.1.1.re + a.2.1.re) + c.re • (a.1.1.im + a.2.1.im)
              simp only [smul_add]; abel)) }
    have : Module.Finite ℂ
        ↥(LinearMap.range (PH (-(3 * ω / 2)) : Hc HV →ₗ[ℂ] Hc HV) ⊔
          LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH (3 * ω / 2) : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV)) :=
      Module.Finite.of_surjective addR (by
        rintro ⟨z, hz⟩; rw [Submodule.mem_sup] at hz; obtain ⟨a, ha, b, hb, rfl⟩ := hz
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have : Module.Finite ℂ (LinearMap.range (Rfin : Hc HV →ₗ[ℂ] Hc HV)) := hRfin_finC
  have : Module.Finite ℝ (LinearMap.range (Rfin : Hc HV →ₗ[ℂ] Hc HV)) := Module.Finite.trans ℂ _
  let reH : Hc HV →ₗ[ℝ] X :=
    { toFun := fun q => (eVH.symm q.re).1
      map_add' := fun a b => by change (eVH.symm (a.re + b.re)).1 = _; rw [map_add]; rfl
      map_smul' := fun c a => by
        change (eVH.symm ((c : ℂ).re • a.re - (c : ℂ).im • a.im)).1 = c • (eVH.symm a.re).1
        simp [map_smul] }
  let imH : Hc HV →ₗ[ℝ] X :=
    { toFun := fun q => (eVH.symm q.im).1
      map_add' := fun a b => by change (eVH.symm (a.im + b.im)).1 = _; rw [map_add]; rfl
      map_smul' := fun c a => by
        change (eVH.symm ((c : ℂ).im • a.re + (c : ℂ).re • a.im)).1 = c • (eVH.symm a.im).1
        simp [map_smul] }
  let RanR := (LinearMap.range (Rfin : Hc HV →ₗ[ℂ] Hc HV)).restrictScalars ℝ
  have : Module.Finite ℝ RanR := ‹Module.Finite ℝ (LinearMap.range (Rfin : Hc HV →ₗ[ℂ] Hc HV))›
  let F₂ : Submodule ℝ X := RanR.map reH ⊔ RanR.map imH
  have : Module.Finite ℝ (RanR.map reH) := finite_submodule_map reH RanR
  have : Module.Finite ℝ (RanR.map imH) := finite_submodule_map imH RanR
  have hF₂_fin : Module.Finite ℝ F₂ := by
    let addF : (↥(RanR.map reH) × ↥(RanR.map imH)) →ₗ[ℝ] F₂ :=
      { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
        map_add' := fun a b => Subtype.ext (by
          change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) = (a.1.1 + a.2.1) + (b.1.1 + b.2.1); abel)
        map_smul' := fun c a => Subtype.ext (by
          change c • a.1.1 + c • a.2.1 = c • (a.1.1 + a.2.1); rw [smul_add]) }
    refine Module.Finite.of_surjective addF ?_
    rintro ⟨z, hz⟩; rw [Submodule.mem_sup] at hz; obtain ⟨a, ha, b, hb, rfl⟩ := hz
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have : Module.Finite ℝ F₂ := hF₂_fin
  -- Spectral bound on `Qmid := 1 - Rfin = PH (3ω/2) - PH (-3ω/2)`: `‖H₀ (Qmid q)‖ ≤ (3ω/2) ‖Qmid q‖`.
  let Qmid : Hc HV →L[ℂ] Hc HV := PH (3 * ω / 2) - PH (-(3 * ω / 2))
  have h1R_eq : (1 : Hc HV →L[ℂ] Hc HV) - Rfin = Qmid := by
    apply ContinuousLinearMap.ext; intro z
    change z - (PH (-(3 * ω / 2)) z + (z - PH (3 * ω / 2) z)) =
      PH (3 * ω / 2) z - PH (-(3 * ω / 2)) z; abel
  have hlt32 : -(3 * ω / 2) < 3 * ω / 2 := by linarith
  have hcomm32 := hPH_comm (3 * ω / 2) (PH (-(3 * ω / 2))) (hPH_comm _ H₀ rfl).symm
  have hmul32 := spectralProj_mul_eq_of_lt hlt32 (hPH_proj _) (hPH_proj _) hcomm32 (hPH_le _) (hPH_ge _)
  have hQmid_proj : IsOrthProj Qmid := isOrthProj_sub_of_mul_eq (hPH_proj _) (hPH_proj _) hmul32
  have hQmid_comm : Qmid * H₀ = H₀ * Qmid := by
    simp [Qmid, sub_mul, mul_sub, (hPH_comm _ H₀ rfl).symm]
  have hQmid_norm : ∀ q : Hc HV, ‖H₀ (Qmid q)‖ ≤ (3 * ω / 2) * ‖Qmid q‖ := fun q => by
    have hloc : ∀ z : Hc HV, (-(3 * ω / 2)) * ‖Qmid z‖ ^ 2 ≤ RCLike.re ⟪H₀ (Qmid z), Qmid z⟫_ℂ ∧
        RCLike.re ⟪H₀ (Qmid z), Qmid z⟫_ℂ ≤ (3 * ω / 2) * ‖Qmid z‖ ^ 2 := fun z => by
      have hPb : PH (3 * ω / 2) (Qmid z) = Qmid z := by
        have : PH (3 * ω / 2) * Qmid = Qmid := by simp [Qmid, mul_sub, (hPH_proj _).1, hmul32]
        exact DFunLike.congr_fun this z
      have h1Pa : ((1 : Hc HV →L[ℂ] Hc HV) - PH (-(3 * ω / 2))) (Qmid z) = Qmid z := by
        have hPaQ : PH (-(3 * ω / 2)) * Qmid = 0 := by
          calc PH (-(3 * ω / 2)) * (PH (3 * ω / 2) - PH (-(3 * ω / 2)))
              = PH (-(3 * ω / 2)) * PH (3 * ω / 2) - PH (-(3 * ω / 2)) * PH (-(3 * ω / 2)) := by noncomm_ring
            _ = PH (3 * ω / 2) * PH (-(3 * ω / 2)) - PH (-(3 * ω / 2)) := by rw [hcomm32, (hPH_proj _).1]
            _ = 0 := by rw [hmul32, sub_self]
        have : ((1 : Hc HV →L[ℂ] Hc HV) - PH (-(3 * ω / 2))) * Qmid = Qmid := by simp [sub_mul, hPaQ]
        exact DFunLike.congr_fun this z
      exact ⟨by have := hPH_ge (-(3 * ω / 2)) (Qmid z); rwa [h1Pa] at this,
        by have := hPH_le (3 * ω / 2) (Qmid z); rwa [hPb] at this⟩
    have h := norm_sub_mid_orthProj_le hH₀_adj hQmid_proj hQmid_comm hlt32.le hloc q
    have hmid0 : (-(3 * ω / 2) + 3 * ω / 2) / 2 = (0 : ℝ) := by ring
    have hrad : (3 * ω / 2 - -(3 * ω / 2)) / 2 = 3 * ω / 2 := by ring
    rw [hmid0, hrad] at h
    have hsub0 : (-Complex.I • Hc.opC K0V - ((0 : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (Qmid q) = H₀ (Qmid q) := by
      change H₀ (Qmid q) - ((0 : ℝ) : ℂ) • Qmid q = H₀ (Qmid q)
      rw [Complex.ofReal_zero]
      exact sub_eq_self.2 (Hc.ext
        (by change (0 : ℝ) • _ - (0 : ℝ) • _ = 0; simp)
        (by change (0 : ℝ) • _ + (0 : ℝ) • _ = 0; simp))
    rw [← hsub0]; exact h
  have hQmid_est : ∀ q : Hc HV, (ω / 2) * ‖Qmid q‖ ≤
      ‖(H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) q‖ := fun q => by
    have hcomm_sub : Qmid ((H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) q) =
        (H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (Qmid q) := by
      have : Qmid * (H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) =
          (H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) * Qmid := by
        simp only [mul_sub, sub_mul, hQmid_comm]
        congr 1; apply ContinuousLinearMap.ext; intro z
        simp [map_smul]
      exact DFunLike.congr_fun this q
    have h1 : ‖(H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (Qmid q)‖ ≤
        ‖(H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) q‖ := by
      rw [← hcomm_sub]; exact norm_orthProj_apply_le hQmid_proj _
    have h2 : (2 * ω) * ‖Qmid q‖ - ‖H₀ (Qmid q)‖ ≤
        ‖(H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (Qmid q)‖ := by
      have htri : ((2 * ω : ℝ) : ℂ) • Qmid q = H₀ (Qmid q) -
          (H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (Qmid q) := by
        simp [sub_apply, smul_apply, one_apply_eq_self]
      have hle := norm_sub_le (H₀ (Qmid q)) ((H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (Qmid q))
      rw [← htri, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
      linarith
    linarith [hQmid_norm q]
  refine ⟨F₂, hF₂_fin, ?_⟩
  intro B C hB_eig hC_eig
  have hKx0 : K₀U x₀U = 0 := by
    rw [← BanachUltrapower.mk_zero, show x₀U = BanachUltrapower.mk ⟨fun _ => x₀, 1, zero_le_one, fun _ => hx₀.le⟩ from rfl]
    rw [ultraCLM_mk, mk_eq_iff]
    exact tendsto_const_nhds.congr fun _ => by change 0 = ‖K₀ x₀ - 0‖; simp [hK₀_x0]
  have h1 : K₀U (B x₀U) + (2 * ω) • (C x₀U) = 0 := by
    have hbr := DFunLike.congr_fun hB_eig x₀U
    change K₀U (B x₀U) - B (K₀U x₀U) = (-(2 * ω)) • C x₀U at hbr
    rw [hKx0, map_zero, sub_zero] at hbr
    rw [hbr, neg_smul, neg_add_cancel]
  have h2 : K₀U (C x₀U) - (2 * ω) • (B x₀U) = 0 := by
    have hbr := DFunLike.congr_fun hC_eig x₀U
    change K₀U (C x₀U) - C (K₀U x₀U) = (2 * ω) • B x₀U at hbr
    rw [hKx0, map_zero, sub_zero] at hbr
    rw [hbr, sub_self]
  obtain ⟨y₁, hy₁⟩ := Quotient.exists_rep (B x₀U)
  obtain ⟨y₂, hy₂⟩ := Quotient.exists_rep (C x₀U)
  change BanachUltrapower.mk (𝒰 := 𝒰) y₁ = B x₀U at hy₁
  change BanachUltrapower.mk (𝒰 := 𝒰) y₂ = C x₀U at hy₂
  rw [← hy₁, ← hy₂] at h1 h2 ⊢
  have ht1 : Tendsto (fun n => ‖K₀ (y₁.seq n) + (2 * ω) • y₂.seq n‖) (𝒰 : Filter ℕ) (𝓝 0) := by
    have ht := tendsto_norm_mk (𝒰 := 𝒰) (BoundedSeq.mapCLM K₀ y₁ + (2 * ω) • y₂)
    have hmk : BanachUltrapower.mk (𝒰 := 𝒰) (BoundedSeq.mapCLM K₀ y₁ + (2 * ω) • y₂) =
        K₀U (BanachUltrapower.mk y₁) + (2 * ω) • BanachUltrapower.mk y₂ := rfl
    rw [hmk, h1, norm_zero] at ht; exact ht
  have ht2 : Tendsto (fun n => ‖K₀ (y₂.seq n) - (2 * ω) • y₁.seq n‖) (𝒰 : Filter ℕ) (𝓝 0) := by
    have ht := tendsto_norm_mk (𝒰 := 𝒰) (BoundedSeq.mapCLM K₀ y₂ - (2 * ω) • y₁)
    have hmk : BanachUltrapower.mk (𝒰 := 𝒰) (BoundedSeq.mapCLM K₀ y₂ - (2 * ω) • y₁) =
        K₀U (BanachUltrapower.mk y₂) - (2 * ω) • BanachUltrapower.mk y₁ := rfl
    rw [hmk, h2, norm_zero] at ht; exact ht
  have hf1 : Tendsto (fun n => |osc.f (y₁.seq n)|) (𝒰 : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_)
      (by simpa using ht2.const_mul (‖osc.f‖ / (2 * ω)))
    have hfeq : |osc.f (K₀ (y₂.seq n) - (2 * ω) • y₁.seq n)| = (2 * ω) * |osc.f (y₁.seq n)| := by
      rw [map_sub, map_smul, hK0_f, zero_sub, abs_neg, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
    have hle := osc.f.le_opNorm (K₀ (y₂.seq n) - (2 * ω) • y₁.seq n)
    rw [Real.norm_eq_abs, hfeq] at hle
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hf2 : Tendsto (fun n => |osc.f (y₂.seq n)|) (𝒰 : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_)
      (by simpa using ht1.const_mul (‖osc.f‖ / (2 * ω)))
    have hfeq : |osc.f (K₀ (y₁.seq n) + (2 * ω) • y₂.seq n)| = (2 * ω) * |osc.f (y₂.seq n)| := by
      rw [map_add, map_smul, hK0_f, zero_add, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
    have hle := osc.f.le_opNorm (K₀ (y₁.seq n) + (2 * ω) • y₂.seq n)
    rw [Real.norm_eq_abs, hfeq] at hle
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  let projV : X → V := fun x => ⟨x - osc.f x • x₀, by change osc.f (x - osc.f x • x₀) = 0; simp [osc.hfx]⟩
  let qn : ℕ → Hc HV := fun n => ⟨eVH (projV (y₁.seq n)), eVH (projV (y₂.seq n))⟩
  have hQmid_0 : Tendsto (fun n => ‖Qmid (qn n)‖) (𝒰 : Filter ℕ) (𝓝 0) := by
    have hH0_0 : Tendsto (fun n => ‖(H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)‖)
        (𝒰 : Filter ℕ) (𝓝 0) := by
      set Cq := ‖(eVH : V →L[ℝ] HV)‖
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (by simpa using (((ht2.add ht1).add (hf1.const_mul (2 * ω))).add (hf2.const_mul (2 * ω))).const_mul Cq)
      have hre_eq : ((H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).re =
          eVH ⟨K₀ (y₂.seq n) - (2 * ω) • y₁.seq n + (2 * ω * osc.f (y₁.seq n)) • x₀, by
            change osc.f _ = 0
            simp only [map_add, map_sub, map_smul, hK0_f, osc.hfx, smul_eq_mul]; ring⟩ := by
        apply Subtype.ext
        change ((-Complex.I).re • (K0V (qn n).re).1 - (-Complex.I).im • (K0V (qn n).im).1) -
            (((2 * ω : ℝ) : ℂ).re • (qn n).re.1 - ((2 * ω : ℝ) : ℂ).im • (qn n).im.1) = _
        simp only [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_smul, neg_zero, neg_smul, one_smul,
          sub_neg_eq_add, zero_add, sub_zero]
        change (K0V (eVH (projV (y₂.seq n)))).1 - (2 * ω) • (eVH (projV (y₁.seq n))).1 = (eVH _).1
        rw [hK0V_val, heVH_val, heVH_val, heVH_val]
        rw [osc.e.symm_apply_apply, map_sub, map_smul, hK₀_x0, smul_zero, sub_zero,
          ← map_smul, ← map_sub]
        congr 1; dsimp only [projV]; simp only [smul_sub, smul_smul]; abel
      have him_eq : ((H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).im =
          -(eVH ⟨K₀ (y₁.seq n) + (2 * ω) • y₂.seq n - (2 * ω * osc.f (y₂.seq n)) • x₀, by
            change osc.f _ = 0
            simp only [map_add, map_sub, map_smul, hK0_f, osc.hfx, smul_eq_mul]; ring⟩) := by
        apply Subtype.ext
        change ((-Complex.I).im • (K0V (qn n).re).1 + (-Complex.I).re • (K0V (qn n).im).1) -
            (((2 * ω : ℝ) : ℂ).im • (qn n).re.1 + ((2 * ω : ℝ) : ℂ).re • (qn n).im.1) = _
        simp only [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_smul, neg_zero, neg_smul, one_smul,
          add_zero, zero_add]
        change -(K0V (eVH (projV (y₁.seq n)))).1 - (2 * ω) • (eVH (projV (y₂.seq n))).1 = -(eVH _).1
        rw [hK0V_val, heVH_val, heVH_val, heVH_val]
        change -(osc.e (K₀ (osc.e.symm (osc.e (y₁.seq n - osc.f (y₁.seq n) • x₀))))) -
            (2 * ω) • osc.e (y₂.seq n - osc.f (y₂.seq n) • x₀) =
            -(osc.e (K₀ (y₁.seq n) + (2 * ω) • y₂.seq n - (2 * ω * osc.f (y₂.seq n)) • x₀))
        rw [osc.e.symm_apply_apply]
        simp only [map_add, map_sub, map_smul, hK₀_x0, smul_zero, sub_zero, smul_sub, smul_smul]
        module
      have hnorm_sum : ‖(H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)‖ ≤
          ‖((H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).re‖ +
          ‖((H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).im‖ := by
        have h := Hc.norm_sq_eq ((H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n))
        nlinarith [norm_nonneg ((H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)),
          norm_nonneg ((H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).re,
          norm_nonneg ((H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).im]
      have hre_b : ‖((H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).re‖ ≤
          Cq * (‖K₀ (y₂.seq n) - (2 * ω) • y₁.seq n‖ + 2 * ω * |osc.f (y₁.seq n)|) := by
        rw [hre_eq]
        refine ((eVH : V →L[ℝ] HV).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        change ‖K₀ (y₂.seq n) - (2 * ω) • y₁.seq n + (2 * ω * osc.f (y₁.seq n)) • x₀‖ ≤ _
        calc _ ≤ ‖K₀ (y₂.seq n) - (2 * ω) • y₁.seq n‖ + ‖(2 * ω * osc.f (y₁.seq n)) • x₀‖ := norm_add_le _ _
          _ = ‖K₀ (y₂.seq n) - (2 * ω) • y₁.seq n‖ + 2 * ω * |osc.f (y₁.seq n)| := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), hx₀, mul_one]
      have him_b : ‖((H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).im‖ ≤
          Cq * (‖K₀ (y₁.seq n) + (2 * ω) • y₂.seq n‖ + 2 * ω * |osc.f (y₂.seq n)|) := by
        rw [him_eq, norm_neg]
        refine ((eVH : V →L[ℝ] HV).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        change ‖K₀ (y₁.seq n) + (2 * ω) • y₂.seq n - (2 * ω * osc.f (y₂.seq n)) • x₀‖ ≤ _
        calc _ ≤ ‖K₀ (y₁.seq n) + (2 * ω) • y₂.seq n‖ + ‖(2 * ω * osc.f (y₂.seq n)) • x₀‖ := norm_sub_le _ _
          _ = ‖K₀ (y₁.seq n) + (2 * ω) • y₂.seq n‖ + 2 * ω * |osc.f (y₂.seq n)| := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), hx₀, mul_one]
      linarith
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using hH0_0.const_mul (2 / ω))
    have h1 : ‖Qmid (qn n)‖ ≤ (2 / ω) * ‖(H₀ - ((2 * ω : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hω_pos]
      nlinarith [hQmid_est (qn n)]
    simpa [div_eq_mul_inv, mul_assoc] using h1
  -- Bounded approximations in `F₂` for `y₁` and `y₂`!
  let fn1 : ℕ → F₂ := fun n => ⟨reH (Rfin (qn n)), Submodule.mem_sup_left ⟨Rfin (qn n), ⟨qn n, rfl⟩, rfl⟩⟩
  let fn2 : ℕ → F₂ := fun n => ⟨imH (Rfin (qn n)), Submodule.mem_sup_right ⟨Rfin (qn n), ⟨qn n, rfl⟩, rfl⟩⟩
  have hqn_bdd : ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ n, ‖qn n‖ ≤ Cq := by
    obtain ⟨Cy1, hCy10, hCy1⟩ := y₁.bdd
    obtain ⟨Cy2, hCy20, hCy2⟩ := y₂.bdd
    set C1 := (1 + ‖osc.f‖) * (Cy1 + Cy2)
    refine ⟨2 * ‖(eVH : V →L[ℝ] HV)‖ * C1, by positivity, fun n => ?_⟩
    have hsq := Hc.norm_sq_eq (qn n)
    have hle1 : ‖(qn n).re‖ ≤ ‖(eVH : V →L[ℝ] HV)‖ * C1 := by
      refine ((eVH : V →L[ℝ] HV).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      change ‖y₁.seq n - osc.f (y₁.seq n) • x₀‖ ≤ C1
      calc _ ≤ ‖y₁.seq n‖ + ‖osc.f (y₁.seq n) • x₀‖ := norm_sub_le _ _
        _ ≤ Cy1 + ‖osc.f‖ * Cy1 := by
            rw [norm_smul, Real.norm_eq_abs, hx₀, mul_one]
            gcongr
            · exact hCy1 n
            · exact (osc.f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCy1 n) (norm_nonneg _))
        _ ≤ C1 := by dsimp [C1]; nlinarith [hCy20, norm_nonneg osc.f]
    have hle2 : ‖(qn n).im‖ ≤ ‖(eVH : V →L[ℝ] HV)‖ * C1 := by
      refine ((eVH : V →L[ℝ] HV).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      change ‖y₂.seq n - osc.f (y₂.seq n) • x₀‖ ≤ C1
      calc _ ≤ ‖y₂.seq n‖ + ‖osc.f (y₂.seq n) • x₀‖ := norm_sub_le _ _
        _ ≤ Cy2 + ‖osc.f‖ * Cy2 := by
            rw [norm_smul, Real.norm_eq_abs, hx₀, mul_one]
            gcongr
            · exact hCy2 n
            · exact (osc.f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCy2 n) (norm_nonneg _))
        _ ≤ C1 := by dsimp [C1]; nlinarith [hCy10, norm_nonneg osc.f]
    nlinarith [norm_nonneg (qn n), norm_nonneg (qn n).re, norm_nonneg (qn n).im]
  obtain ⟨Cq, hCq0, hCq⟩ := hqn_bdd
  have hfn1_bdd : ∀ n, ‖fn1 n‖ ≤ ‖(eVH.symm : HV →L[ℝ] V)‖ * (‖Rfin‖ * Cq) := fun n => by
    change ‖eVH.symm (Rfin (qn n)).re‖ ≤ _
    exact ((eVH.symm : HV →L[ℝ] V).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hc_norm_re_le (Rfin (qn n))).trans ((Rfin.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hCq n) (norm_nonneg _)))) (norm_nonneg _))
  have hfn2_bdd : ∀ n, ‖fn2 n‖ ≤ ‖(eVH.symm : HV →L[ℝ] V)‖ * (‖Rfin‖ * Cq) := fun n => by
    change ‖eVH.symm (Rfin (qn n)).im‖ ≤ _
    exact ((eVH.symm : HV →L[ℝ] V).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hc_norm_im_le (Rfin (qn n))).trans ((Rfin.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hCq n) (norm_nonneg _)))) (norm_nonneg _))
  refine ⟨mem_diagEmbed_map_of_approx 𝒰 F₂ y₁ fn1 _ hfn1_bdd ?_, mem_diagEmbed_map_of_approx 𝒰 F₂ y₂ fn2 _ hfn2_bdd ?_⟩
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using hf1.add (hQmid_0.const_mul ‖(eVH.symm : HV →L[ℝ] V)‖))
    have hdiff : y₁.seq n - (fn1 n).1 = osc.f (y₁.seq n) • x₀ + (eVH.symm (Qmid (qn n)).re).1 := by
      have hq : Qmid (qn n) = qn n - Rfin (qn n) := by
        rw [← h1R_eq]; rfl
      have hre_q : (Qmid (qn n)).re = (qn n).re - (Rfin (qn n)).re := congrArg Hc.re hq
      rw [hre_q, map_sub]
      have hv : (eVH.symm (qn n).re).1 = y₁.seq n - osc.f (y₁.seq n) • x₀ :=
        congrArg Subtype.val (eVH.symm_apply_apply (projV (y₁.seq n)))
      change y₁.seq n - (eVH.symm (Rfin (qn n)).re).1 =
        osc.f (y₁.seq n) • x₀ + ((eVH.symm (qn n).re).1 - (eVH.symm (Rfin (qn n)).re).1)
      rw [hv]; abel
    rw [hdiff]
    calc ‖osc.f (y₁.seq n) • x₀ + (eVH.symm (Qmid (qn n)).re).1‖
        ≤ ‖osc.f (y₁.seq n) • x₀‖ + ‖eVH.symm (Qmid (qn n)).re‖ := norm_add_le _ _
      _ ≤ |osc.f (y₁.seq n)| + ‖(eVH.symm : HV →L[ℝ] V)‖ * ‖Qmid (qn n)‖ := by
          rw [norm_smul, Real.norm_eq_abs, hx₀, mul_one]
          gcongr
          exact ((eVH.symm : HV →L[ℝ] V).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hc_norm_re_le (Qmid (qn n))) (norm_nonneg _))
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using hf2.add (hQmid_0.const_mul ‖(eVH.symm : HV →L[ℝ] V)‖))
    have hdiff : y₂.seq n - (fn2 n).1 = osc.f (y₂.seq n) • x₀ + (eVH.symm (Qmid (qn n)).im).1 := by
      have hq : Qmid (qn n) = qn n - Rfin (qn n) := by
        rw [← h1R_eq]; rfl
      have him_q : (Qmid (qn n)).im = (qn n).im - (Rfin (qn n)).im := congrArg Hc.im hq
      rw [him_q, map_sub]
      have hv : (eVH.symm (qn n).im).1 = y₂.seq n - osc.f (y₂.seq n) • x₀ :=
        congrArg Subtype.val (eVH.symm_apply_apply (projV (y₂.seq n)))
      change y₂.seq n - (eVH.symm (Rfin (qn n)).im).1 =
        osc.f (y₂.seq n) • x₀ + ((eVH.symm (qn n).im).1 - (eVH.symm (Rfin (qn n)).im).1)
      rw [hv]; abel
    rw [hdiff]
    calc ‖osc.f (y₂.seq n) • x₀ + (eVH.symm (Qmid (qn n)).im).1‖
        ≤ ‖osc.f (y₂.seq n) • x₀‖ + ‖eVH.symm (Qmid (qn n)).im‖ := norm_add_le _ _
      _ ≤ |osc.f (y₂.seq n)| + ‖(eVH.symm : HV →L[ℝ] V)‖ * ‖Qmid (qn n)‖ := by
          rw [norm_smul, Real.norm_eq_abs, hx₀, mul_one]
          gcongr
          exact ((eVH.symm : HV →L[ℝ] V).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hc_norm_im_le (Qmid (qn n))) (norm_nonneg _))

omit [CompleteSpace X] in
set_option maxHeartbeats 600000 in
/-- **Fact B subspace bound:** builds the finite-dimensional real subspace `F₀ ≤ X` capturing
`ker(K₀U)` inside `F₀.map (diagEmbed X 𝒰)`. -/
private theorem a15_one_dim_kerK0U_subspace
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) (osc : IsotropyOscData X H x₀)
    {K₀ : X →L[ℝ] X} (hK₀_x0 : K₀ x₀ = 0) (hK0_f : ∀ y : X, osc.f (K₀ y) = 0)
    {HV : Submodule ℝ H} [CompleteSpace HV]
    (eVH : LinearMap.ker (osc.f : X →ₗ[ℝ] ℝ) ≃L[ℝ] HV)
    (heVH_val : ∀ v : LinearMap.ker (osc.f : X →ₗ[ℝ] ℝ), (eVH v).1 = osc.e v.1)
    (K0V : HV →L[ℝ] HV) (hK0V_val : ∀ v : HV, (K0V v).1 = osc.e (K₀ (osc.e.symm v.1)))
    (hK0V_skew : K0V† = -K0V)
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀)
    (P₀ : HV →L[ℝ] HV) (hP₀_proj : IsOrthProj P₀)
    (hP₀_comm : ∀ S : HV →L[ℝ] HV, S * (-(K0V * K0V)) = (-(K0V * K0V)) * S → S * P₀ = P₀ * S)
    (hP₀_ge : ∀ v : HV, ε₀ ^ 2 * ‖((1 : HV →L[ℝ] HV) - P₀) v‖ ^ 2 ≤
      ⟪(-(K0V * K0V)) (((1 : HV →L[ℝ] HV) - P₀) v), ((1 : HV →L[ℝ] HV) - P₀) v⟫_ℝ)
    (hP₀_fin : Module.Finite ℝ (LinearMap.range (P₀ : HV →ₗ[ℝ] HV)))
    (𝒰 : Ultrafilter ℕ) :
    ∃ F₀ : Submodule ℝ X, Module.Finite ℝ F₀ ∧
      ∀ z : BanachUltrapower X 𝒰,
        ultraCLM (𝒰 := 𝒰) (fun _ => K₀) ⟨‖K₀‖, norm_nonneg K₀, fun _ => le_rfl⟩ z = 0 →
        z ∈ F₀.map (diagEmbed X 𝒰).toLinearMap := by
  let V : Submodule ℝ X := LinearMap.ker (osc.f : X →ₗ[ℝ] ℝ)
  let XU := BanachUltrapower X 𝒰
  let K₀U : XU →L[ℝ] XU :=
    ultraCLM (𝒰 := 𝒰) (fun _ => K₀) ⟨‖K₀‖, norm_nonneg K₀, fun _ => le_rfl⟩
  have : Module.Finite ℝ (LinearMap.range (P₀ : HV →ₗ[ℝ] HV)) := hP₀_fin
  let F₀ : Submodule ℝ X :=
    Submodule.span ℝ ({x₀} : Set X) ⊔
      (LinearMap.range (P₀ : HV →ₗ[ℝ] HV)).map (V.subtype.comp eVH.symm.toLinearMap)
  have hF₀_fin : Module.Finite ℝ F₀ := by
    have : Module.Finite ℝ (Submodule.span ℝ ({x₀} : Set X)) := Module.Finite.span_singleton ℝ x₀
    have : Module.Finite ℝ
        ((LinearMap.range (P₀ : HV →ₗ[ℝ] HV)).map (V.subtype.comp eVH.symm.toLinearMap)) :=
      finite_submodule_map (V.subtype.comp eVH.symm.toLinearMap) (LinearMap.range (P₀ : HV →ₗ[ℝ] HV))
    let addF : (Submodule.span ℝ ({x₀} : Set X) ×
        ↥((LinearMap.range (P₀ : HV →ₗ[ℝ] HV)).map (V.subtype.comp eVH.symm.toLinearMap))) →ₗ[ℝ] F₀ :=
      { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
        map_add' := fun a b => Subtype.ext (by
          change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) = (a.1.1 + a.2.1) + (b.1.1 + b.2.1); abel)
        map_smul' := fun c a => Subtype.ext (by
          change c • a.1.1 + c • a.2.1 = c • (a.1.1 + a.2.1); rw [smul_add]) }
    refine Module.Finite.of_surjective addF ?_
    rintro ⟨z, hz⟩
    rw [Submodule.mem_sup] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have : Module.Finite ℝ F₀ := hF₀_fin
  -- `K0V` commutes with `P₀` (since `K0V` commutes with `-(K0V * K0V)`).
  have hK0V_P₀ : K0V * P₀ = P₀ * K0V := by
    refine hP₀_comm K0V ?_
    apply ContinuousLinearMap.ext; intro v
    change K0V (-(K0V (K0V v))) = -(K0V (K0V (K0V v)))
    rw [map_neg]
  -- Every `z ∈ ker K₀U` lies in `F₀.map (diagEmbed X 𝒰).toLinearMap`!
  have hkerK0U_le : ∀ z : XU, K₀U z = 0 → z ∈ F₀.map (diagEmbed X 𝒰).toLinearMap := by
    intro z hz
    induction z using BanachUltrapower.ind with
    | h y =>
      let projV : X → V := fun x => ⟨x - osc.f x • x₀, by change osc.f (x - osc.f x • x₀) = 0; simp [osc.hfx]⟩
      let fn : ℕ → F₀ := fun n =>
        ⟨osc.f (y.seq n) • x₀ + (eVH.symm (P₀ (eVH (projV (y.seq n))))).1,
          Submodule.add_mem_sup
            (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
            ⟨P₀ (eVH (projV (y.seq n))), ⟨_, rfl⟩, rfl⟩⟩
      have hfn_bdd : ∃ C : ℝ, ∀ n, ‖fn n‖ ≤ C := by
        obtain ⟨Cy, -, hCy⟩ := y.bdd
        refine ⟨(‖osc.f‖ + ‖(eVH.symm : HV →L[ℝ] V)‖ * ‖P₀‖ * ‖(eVH : V →L[ℝ] HV)‖ *
          (1 + ‖osc.f‖)) * Cy, fun n => ?_⟩
        have hpv : ‖projV (y.seq n)‖ ≤ (1 + ‖osc.f‖) * Cy := by
          change ‖y.seq n - osc.f (y.seq n) • x₀‖ ≤ _
          calc ‖y.seq n - osc.f (y.seq n) • x₀‖
              ≤ ‖y.seq n‖ + ‖osc.f (y.seq n) • x₀‖ := norm_sub_le _ _
            _ ≤ Cy + ‖osc.f‖ * Cy := by
                rw [norm_smul, Real.norm_eq_abs, hx₀, mul_one]
                gcongr
                · exact hCy n
                · exact (osc.f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCy n) (norm_nonneg _))
            _ = (1 + ‖osc.f‖) * Cy := by ring
        change ‖osc.f (y.seq n) • x₀ + (eVH.symm (P₀ (eVH (projV (y.seq n))))).1‖ ≤ _
        calc ‖osc.f (y.seq n) • x₀ + (eVH.symm (P₀ (eVH (projV (y.seq n))))).1‖
            ≤ ‖osc.f (y.seq n) • x₀‖ + ‖(eVH.symm (P₀ (eVH (projV (y.seq n))))).1‖ := norm_add_le _ _
          _ ≤ ‖osc.f‖ * Cy + ‖(eVH.symm : HV →L[ℝ] V)‖ * (‖P₀‖ * (‖(eVH : V →L[ℝ] HV)‖ * ((1 + ‖osc.f‖) * Cy))) := by
              gcongr
              · rw [norm_smul, Real.norm_eq_abs, hx₀, mul_one]
                exact (osc.f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCy n) (norm_nonneg _))
              · change ‖eVH.symm (P₀ (eVH (projV (y.seq n))))‖ ≤ _
                exact ((eVH.symm : HV →L[ℝ] V).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left ((P₀.le_opNorm _).trans
                    (mul_le_mul_of_nonneg_left (((eVH : V →L[ℝ] HV).le_opNorm _).trans
                      (mul_le_mul_of_nonneg_left hpv (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))
          _ = _ := by ring
      obtain ⟨Cfn, hCfn⟩ := hfn_bdd
      refine mem_diagEmbed_map_of_approx 𝒰 F₀ y fn Cfn hCfn ?_
      have hK0y0 : Tendsto (fun n => ‖K₀ (y.seq n)‖) (𝒰 : Filter ℕ) (𝓝 0) := by
        have ht := tendsto_norm_mk (𝒰 := 𝒰) (BoundedSeq.mapCLM K₀ y)
        have hmk : BanachUltrapower.mk (𝒰 := 𝒰) (BoundedSeq.mapCLM K₀ y) = K₀U (BanachUltrapower.mk y) := rfl
        rw [hmk, hz, norm_zero] at ht
        exact ht
      set C0 : ℝ := (‖(eVH.symm : HV →L[ℝ] V)‖ / ε₀) * ‖(eVH : V →L[ℝ] HV)‖
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hK0y0.const_mul C0)
      set v : HV := eVH (projV (y.seq n))
      have hdiff : y.seq n - (fn n).1 = (eVH.symm (((1 : HV →L[ℝ] HV) - P₀) v)).1 := by
        change y.seq n - (osc.f (y.seq n) • x₀ + (eVH.symm (P₀ v)).1) =
          (eVH.symm (v - P₀ v)).1
        rw [map_sub]
        have hv : (eVH.symm v).1 = y.seq n - osc.f (y.seq n) • x₀ :=
          congrArg Subtype.val (eVH.symm_apply_apply (projV (y.seq n)))
        change y.seq n - (osc.f (y.seq n) • x₀ + (eVH.symm (P₀ v)).1) = (eVH.symm v).1 - (eVH.symm (P₀ v)).1
        rw [hv]; abel
      rw [hdiff]
      have h1P_le : ε₀ * ‖((1 : HV →L[ℝ] HV) - P₀) v‖ ≤ ‖K0V v‖ := by
        have hge := hP₀_ge v
        have hA_sq : ⟪(-(K0V * K0V)) (((1 : HV →L[ℝ] HV) - P₀) v), ((1 : HV →L[ℝ] HV) - P₀) v⟫_ℝ =
            ‖K0V (((1 : HV →L[ℝ] HV) - P₀) v)‖ ^ 2 := by
          change ⟪-(K0V (K0V _)), _⟫_ℝ = _
          rw [inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right, hK0V_skew,
            neg_apply, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
        rw [hA_sq] at hge
        have hcomm1 : K0V (((1 : HV →L[ℝ] HV) - P₀) v) = ((1 : HV →L[ℝ] HV) - P₀) (K0V v) := by
          have : K0V * ((1 : HV →L[ℝ] HV) - P₀) = ((1 : HV →L[ℝ] HV) - P₀) * K0V := by
            simp [mul_sub, sub_mul, hK0V_P₀]
          exact DFunLike.congr_fun this v
        have hnorm1 : ‖K0V (((1 : HV →L[ℝ] HV) - P₀) v)‖ ≤ ‖K0V v‖ := by
          rw [hcomm1]; exact norm_orthProj_apply_le (isOrthProj_one_sub hP₀_proj) (K0V v)
        have hsq_le : (ε₀ * ‖((1 : HV →L[ℝ] HV) - P₀) v‖) ^ 2 ≤ ‖K0V v‖ ^ 2 := by
          rw [mul_pow]
          exact hge.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm1 2)
        exact (sq_le_sq₀ (mul_nonneg hε₀_pos.le (norm_nonneg _)) (norm_nonneg _)).1 hsq_le
      have hK0V_v : ‖K0V v‖ ≤ ‖(eVH : V →L[ℝ] HV)‖ * ‖K₀ (y.seq n)‖ := by
        have hKv_eq : K0V v = eVH ⟨K₀ (y.seq n), hK0_f (y.seq n)⟩ := by
          apply Subtype.ext
          rw [hK0V_val, heVH_val, heVH_val]
          change osc.e (K₀ (osc.e.symm (osc.e (y.seq n - osc.f (y.seq n) • x₀)))) = osc.e (K₀ (y.seq n))
          rw [osc.e.symm_apply_apply, map_sub, map_smul, hK₀_x0, smul_zero, sub_zero]
        rw [hKv_eq]
        exact (eVH : V →L[ℝ] HV).le_opNorm ⟨K₀ (y.seq n), hK0_f (y.seq n)⟩
      change ‖eVH.symm (((1 : HV →L[ℝ] HV) - P₀) v)‖ ≤ C0 * ‖K₀ (y.seq n)‖
      calc ‖eVH.symm (((1 : HV →L[ℝ] HV) - P₀) v)‖
          ≤ ‖(eVH.symm : HV →L[ℝ] V)‖ * ‖((1 : HV →L[ℝ] HV) - P₀) v‖ := (eVH.symm : HV →L[ℝ] V).le_opNorm _
        _ ≤ ‖(eVH.symm : HV →L[ℝ] V)‖ * (‖K0V v‖ / ε₀) := by
            gcongr; exact (le_div_iff₀ hε₀_pos).2 (by linarith)
        _ ≤ ‖(eVH.symm : HV →L[ℝ] V)‖ * ((‖(eVH : V →L[ℝ] HV)‖ * ‖K₀ (y.seq n)‖) / ε₀) := by gcongr
        _ = C0 * ‖K₀ (y.seq n)‖ := by dsimp [C0]; ring
  exact ⟨F₀, hF₀_fin, hkerK0U_le⟩

set_option maxHeartbeats 1000000 in
/-- **Step 7 of Proposition A1.5(2):** rules out 1-dimensional isotropy `k_{x₀}(g) = ℝ K₀`
when `0` is isolated from the essential spectrum of `K₀|_{V_{x₀}}`. -/
theorem a15_kill_one_dim_isotropy
    (hInf : ¬ Module.Finite ℝ X)
    (hUS : IsUniformlySmooth X)
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀)
    {g : Set (X →L[ℝ] X)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_uit : IsUniformInfTransitive g Λ₀)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1)
    (hKfin : Module.Finite ℝ (lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)))
    (hKdim1 : Module.finrank ℝ (lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)) = 1)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (osc : IsotropyOscData X H x₀)
    {K₀ : X →L[ℝ] X} (hK₀_mem : K₀ ∈ isotropySet g x₀) (hK₀_ne : K₀ ≠ 0)
    (hno0 : ∃ ε₀ > (0 : ℝ),
      let HV : Submodule ℝ H := (LinearMap.ker (osc.f : X →ₗ[ℝ] ℝ)).map osc.e.toLinearMap
      letI : CompleteSpace HV := by
        have hV_cl : IsClosed ((LinearMap.ker (osc.f : X →ₗ[ℝ] ℝ) : Submodule ℝ X) : Set X) :=
          ContinuousLinearMap.isClosed_ker osc.f
        have heq : (HV : Set H) = osc.e.symm ⁻¹' ((LinearMap.ker (osc.f : X →ₗ[ℝ] ℝ) : Submodule ℝ X) : Set X) := by
          ext h; constructor
          · rintro ⟨x, hx, rfl⟩; simpa using hx
          · intro hx; exact ⟨osc.e.symm h, hx, osc.e.apply_symm_apply h⟩
        exact (heq ▸ hV_cl.preimage osc.e.symm.continuous).completeSpace_coe
      let K0V : HV →L[ℝ] HV :=
        ((osc.e.toContinuousLinearMap.comp (K₀.comp osc.e.symm.toContinuousLinearMap)).comp
          HV.subtypeL).codRestrict HV (by
            intro v
            obtain ⟨y, hy, hy_eq⟩ := v.2
            refine ⟨K₀ y, ?_, by
              change osc.e (K₀ y) = osc.e (K₀ (osc.e.symm v.1))
              have hy_eq' : osc.e y = v.1 := hy_eq
              rw [← hy_eq', osc.e.symm_apply_apply]⟩
            have h1 := osc.hK_inv K₀ (hg_skew K₀ hK₀_mem.1) hK₀_mem.2 y hy
            exact h1)
      ∃ P₀ : HV →L[ℝ] HV, IsOrthProj P₀ ∧
        (∀ S : HV →L[ℝ] HV, S * (-(K0V * K0V)) = (-(K0V * K0V)) * S → S * P₀ = P₀ * S) ∧
        (∀ v : HV, ⟪(-(K0V * K0V)) (P₀ v), P₀ v⟫_ℝ ≤ ε₀ ^ 2 * ‖P₀ v‖ ^ 2) ∧
        (∀ v : HV, ε₀ ^ 2 * ‖((1 : HV →L[ℝ] HV) - P₀) v‖ ^ 2 ≤
          ⟪(-(K0V * K0V)) (((1 : HV →L[ℝ] HV) - P₀) v), ((1 : HV →L[ℝ] HV) - P₀) v⟫_ℝ) ∧
        Module.Finite ℝ (LinearMap.range (P₀ : HV →ₗ[ℝ] HV)))
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hDixmier : DixmierAbelianUnitarization.{u}) :
    False := by
  have hdim1 : 1 < Module.rank ℝ X := by
    by_contra hle; push Not at hle
    exact hInf (Module.finite_of_rank_eq_nat (n := if Module.rank ℝ X = 0 then 0 else 1) (by
      rcases eq_or_lt_of_le (zero_le (a := Module.rank ℝ X)) with h0 | hpos
      · have h0' : Module.rank ℝ X = 0 := h0.symm; simp [h0']
      · simp [le_antisymm hle (Cardinal.one_le_iff_pos.2 hpos)]))
  obtain ⟨Λ', hΛ', hLT⟩ := isLipschitzTransitive_of_uit hdim1 hUS hΛ₀ hg_lie hg_skew hg_uit hBCH
  let V : Submodule ℝ X := LinearMap.ker (osc.f : X →ₗ[ℝ] ℝ)
  have hV_closed : IsClosed (V : Set X) := ContinuousLinearMap.isClosed_ker osc.f
  have : CompleteSpace V := hV_closed.completeSpace_coe
  have hV_inf : ¬ Module.Finite ℝ V := by
    intro hfin; apply hInf
    let split : (ℝ × V) →ₗ[ℝ] X :=
      { toFun := fun p => p.1 • x₀ + p.2.1
        map_add' := fun a b => by simp [add_smul]; abel
        map_smul' := fun c a => by simp [smul_add, smul_smul] }
    have hsurj : Function.Surjective split := fun y =>
      ⟨(osc.f y, ⟨y - osc.f y • x₀, by change osc.f (y - osc.f y • x₀) = 0; simp [osc.hfx]⟩),
        by simp [split]⟩
    exact Module.Finite.of_surjective split hsurj
  let HV : Submodule ℝ H := V.map osc.e.toLinearMap
  have hHV_closed : IsClosed (HV : Set H) := by
    have heq : (HV : Set H) = osc.e.symm ⁻¹' (V : Set X) := by
      ext h; constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hx; exact ⟨osc.e.symm h, hx, osc.e.apply_symm_apply h⟩
    rw [heq]; exact hV_closed.preimage osc.e.symm.continuous
  have : CompleteSpace HV := hHV_closed.completeSpace_coe
  let eVH : V ≃L[ℝ] HV :=
    { toFun := fun v => ⟨osc.e v.1, ⟨v.1, v.2, rfl⟩⟩
      invFun := fun h => ⟨osc.e.symm h.1, by
        obtain ⟨v, hv, heq⟩ := h.2
        have heq' : osc.e v = h.1 := heq
        rw [← heq', osc.e.symm_apply_apply]; exact hv⟩
      left_inv := fun v => Subtype.ext (osc.e.symm_apply_apply v.1)
      right_inv := fun h => Subtype.ext (osc.e.apply_symm_apply h.1)
      map_add' := fun a b => Subtype.ext (map_add osc.e a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul osc.e c a.1)
      continuous_toFun := Continuous.subtype_mk (osc.e.continuous.comp continuous_subtype_val)
        (fun v => ⟨v.1, v.2, rfl⟩)
      continuous_invFun := Continuous.subtype_mk (osc.e.symm.continuous.comp continuous_subtype_val)
        (fun h => by
          obtain ⟨v, hv, heq⟩ := h.2
          have heq' : osc.e v = h.1 := heq
          change osc.e.symm h.1 ∈ V
          rw [← heq', osc.e.symm_apply_apply]; exact hv) }
  have hHV_inf : ¬ Module.Finite ℝ HV := fun hfin => hV_inf (Module.Finite.equiv eVH.symm.toLinearEquiv)
  -- `K0V : HV →L[ℝ] HV` is skew-adjoint on `HV`.
  let K0V : HV →L[ℝ] HV :=
    ((osc.e.toContinuousLinearMap.comp (K₀.comp osc.e.symm.toContinuousLinearMap)).comp
      HV.subtypeL).codRestrict HV (by
        intro v; obtain ⟨y, hy, hy_eq⟩ := v.2
        refine ⟨K₀ y, osc.hK_inv K₀ (hg_skew K₀ hK₀_mem.1) hK₀_mem.2 y hy, by
          change osc.e (K₀ y) = osc.e (K₀ (osc.e.symm v.1))
          have hy_eq' : osc.e y = v.1 := hy_eq
          rw [← hy_eq', osc.e.symm_apply_apply]⟩)
  have hK0V_skew : K0V† = -K0V := by
    apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hsk := osc.hK_skew K₀ (hg_skew K₀ hK₀_mem.1) hK₀_mem.2
    change ⟪u.1, osc.e (K₀ (osc.e.symm v.1))⟫_ℝ = ⟪-(osc.e (K₀ (osc.e.symm u.1))), v.1⟫_ℝ
    have h1 := hsk (osc.e.symm u.1) (osc.e.symm v.1)
    rw [osc.e.apply_symm_apply, osc.e.apply_symm_apply] at h1
    rw [inner_neg_left]; linarith
  -- Work directly with the self-adjoint operator `H₀ := (-i) • opC K0V` on `Hc HV`!
  let H₀ : Hc HV →L[ℂ] Hc HV := (-Complex.I) • Hc.opC K0V
  have hH₀_adj : H₀† = H₀ := Hc.selfAdjoint_neg_I_smul_opC hK0V_skew
  obtain ⟨ε₀, hε₀_pos, P₀, hP₀_proj, hP₀_comm, hP₀_le, hP₀_ge, hP₀_fin⟩ := hno0
  -- Choose spectral cuts `PH : ℝ → (Hc HV →L[ℂ] Hc HV)` of `H₀`.
  have hcutH : ∀ a : ℝ, ∃ P : Hc HV →L[ℂ] Hc HV,
      IsOrthProj P ∧ (∀ S : Hc HV →L[ℂ] Hc HV, S * H₀ = H₀ * S → S * P = P * S) ∧
      (∀ z : Hc HV, RCLike.re ⟪H₀ (P z), P z⟫_ℂ ≤ a * ‖P z‖ ^ 2) ∧
      (∀ z : Hc HV, a * ‖((1 : Hc HV →L[ℂ] Hc HV) - P) z‖ ^ 2 ≤
        RCLike.re ⟪H₀ (((1 : Hc HV →L[ℂ] Hc HV) - P) z), ((1 : Hc HV →L[ℂ] Hc HV) - P) z⟫_ℂ) := fun a => by
    obtain ⟨P, h1, h2, h3, h4, h5⟩ := hSpecProj ℂ (Hc HV) H₀ hH₀_adj a
    exact ⟨P, ⟨h1, h2⟩, h3, h4, h5⟩
  choose PH hPH_proj hPH_comm hPH_le hPH_ge using hcutH
  -- `conjHc` anti-commutes with `H₀` (`H₀ (conjHc z) = -conjHc (H₀ z)`), so `ran(1 - PH r)` is
  -- infinite-dim iff `ran(PH (-r))` is infinite-dim (for any `r > 0`)!
  have hHc_inf : ¬ Module.Finite ℂ (Hc HV) := by
    intro hfin; apply hHV_inf
    have : Module.Finite ℂ (Hc HV) := hfin
    have : Module.Finite ℝ (Hc HV) := Module.Finite.trans ℂ (Hc HV)
    let emb : HV →ₗ[ℝ] Hc HV :=
      { toFun := fun v => ⟨v, 0⟩
        map_add' := fun _ _ => Hc.ext rfl (by simp)
        map_smul' := fun c v => Hc.ext
          (by change c • v = (c : ℂ).re • v - (c : ℂ).im • 0; simp)
          (by change (0 : HV) = (c : ℂ).im • v + (c : ℂ).re • 0; simp) }
    exact Module.Finite.of_injective emb fun a b h => congrArg Hc.re h
  -- On `ran(PH (ε₀ / 2) - PH (-(ε₀ / 2)))`, `‖H₀ z‖ ≤ (ε₀ / 2) ‖z‖`, so its range is FINITE-DIM!
  have hmid_fin : Module.Finite ℂ
      (LinearMap.range ((PH (ε₀ / 2) - PH (-(ε₀ / 2)) : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV)) := by
    have hlt : -(ε₀ / 2) < ε₀ / 2 := by linarith
    have hcomm := hPH_comm (ε₀ / 2) (PH (-(ε₀ / 2))) (hPH_comm _ H₀ rfl).symm
    have hmul := spectralProj_mul_eq_of_lt hlt (hPH_proj _) (hPH_proj _) hcomm (hPH_le _) (hPH_ge _)
    let Q := PH (ε₀ / 2) - PH (-(ε₀ / 2))
    have hQ_proj : IsOrthProj Q := isOrthProj_sub_of_mul_eq (hPH_proj _) (hPH_proj _) hmul
    have hQ_comm : Q * H₀ = H₀ * Q := by
      simp [Q, sub_mul, mul_sub, (hPH_comm _ H₀ rfl).symm]
    have hQ_loc : ∀ z : Hc HV, (-(ε₀ / 2)) * ‖Q z‖ ^ 2 ≤ RCLike.re ⟪H₀ (Q z), Q z⟫_ℂ ∧
        RCLike.re ⟪H₀ (Q z), Q z⟫_ℂ ≤ (ε₀ / 2) * ‖Q z‖ ^ 2 := by
      intro z
      have hPbQ : PH (ε₀ / 2) (Q z) = Q z := by
        have : PH (ε₀ / 2) * Q = Q := by simp [Q, mul_sub, (hPH_proj _).1, hmul]
        exact DFunLike.congr_fun this z
      have h1PaQ : ((1 : Hc HV →L[ℂ] Hc HV) - PH (-(ε₀ / 2))) (Q z) = Q z := by
        have hPaQ : PH (-(ε₀ / 2)) * Q = 0 := by
          calc PH (-(ε₀ / 2)) * (PH (ε₀ / 2) - PH (-(ε₀ / 2)))
              = PH (-(ε₀ / 2)) * PH (ε₀ / 2) - PH (-(ε₀ / 2)) * PH (-(ε₀ / 2)) := by noncomm_ring
            _ = PH (ε₀ / 2) * PH (-(ε₀ / 2)) - PH (-(ε₀ / 2)) := by rw [hcomm, (hPH_proj _).1]
            _ = 0 := by rw [hmul, sub_self]
        have : ((1 : Hc HV →L[ℂ] Hc HV) - PH (-(ε₀ / 2))) * Q = Q := by simp [sub_mul, hPaQ]
        exact DFunLike.congr_fun this z
      exact ⟨by have := hPH_ge (-(ε₀ / 2)) (Q z); rwa [h1PaQ] at this,
        by have := hPH_le (ε₀ / 2) (Q z); rwa [hPbQ] at this⟩
    have hQ_norm : ∀ z : Hc HV, ‖H₀ (Q z)‖ ≤ (ε₀ / 2) * ‖Q z‖ := fun z => by
      have h := norm_sub_mid_orthProj_le hH₀_adj hQ_proj hQ_comm hlt.le hQ_loc z
      rw [show (-(ε₀ / 2) + ε₀ / 2) / 2 = 0 by ring, show (ε₀ / 2 - -(ε₀ / 2)) / 2 = ε₀ / 2 by ring] at h
      have h0eq : (H₀ - ((0 : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (Q z) = H₀ (Q z) := by
        apply Hc.ext
        · change (H₀ (Q z)).re - ((0 : ℝ) • (Q z).re - (0 : ℝ) • (Q z).im) = (H₀ (Q z)).re; simp
        · change (H₀ (Q z)).im - ((0 : ℝ) • (Q z).re + (0 : ℝ) • (Q z).im) = (H₀ (Q z)).im; simp
      change ‖(H₀ - ((0 : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (Q z)‖ ≤ ε₀ / 2 * ‖Q z‖ at h
      rwa [h0eq] at h
    -- Embed `ran Q` injectively into `ran (Hc.opC P₀)` (which is `ℂ`-finite since `ran P₀` is `ℝ`-finite)!
    have hinj : Function.Injective ((Hc.opC P₀).toLinearMap.comp (LinearMap.range (Q : Hc HV →ₗ[ℂ] Hc HV)).subtype) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨z, ⟨w, rfl⟩⟩ hz
      apply Subtype.ext
      have hP0z : Hc.opC P₀ (Q w) = 0 := hz
      have hre0 : P₀ (Q w).re = 0 := congrArg Hc.re hP0z
      have him0 : P₀ (Q w).im = 0 := congrArg Hc.im hP0z
      have h1re : ((1 : HV →L[ℝ] HV) - P₀) (Q w).re = (Q w).re := by simp [hre0]
      have h1im : ((1 : HV →L[ℝ] HV) - P₀) (Q w).im = (Q w).im := by simp [him0]
      have hge_re := hP₀_ge (Q w).re; rw [h1re] at hge_re
      have hge_im := hP₀_ge (Q w).im; rw [h1im] at hge_im
      have hA_norm : ∀ v : HV, ⟪(-(K0V * K0V)) v, v⟫_ℝ = ‖K0V v‖ ^ 2 := fun v => by
        change ⟪-(K0V (K0V v)), v⟫_ℝ = _
        rw [inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right, hK0V_skew,
          neg_apply, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
      rw [hA_norm] at hge_re hge_im
      have hH0_sq : ‖H₀ (Q w)‖ ^ 2 = ‖K0V (Q w).re‖ ^ 2 + ‖K0V (Q w).im‖ ^ 2 := by
        have h1 : ‖H₀ (Q w)‖ = ‖Hc.opC K0V (Q w)‖ := by
          simp [H₀, norm_smul]
        rw [h1, Hc.norm_sq_eq]; rfl
      have hQw_sq : ‖Q w‖ ^ 2 = ‖(Q w).re‖ ^ 2 + ‖(Q w).im‖ ^ 2 := Hc.norm_sq_eq (Q w)
      have hle_sq : ‖H₀ (Q w)‖ ^ 2 ≤ (ε₀ / 2) ^ 2 * ‖Q w‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hQ_norm w) 2; rwa [mul_pow] at this
      have hsq0 : ‖Q w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Q w‖, sq_pos_of_pos hε₀_pos]
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
    have hP0C_fin : Module.Finite ℂ (LinearMap.range (Hc.opC P₀ : Hc HV →ₗ[ℂ] Hc HV)) := by
      have : Module.Finite ℝ (LinearMap.range (P₀ : HV →ₗ[ℝ] HV)) := hP₀_fin
      let f : (LinearMap.range (P₀ : HV →ₗ[ℝ] HV) × LinearMap.range (P₀ : HV →ₗ[ℝ] HV)) →ₗ[ℝ]
          LinearMap.range (Hc.opC P₀ : Hc HV →ₗ[ℂ] Hc HV) :=
        { toFun := fun p => ⟨⟨p.1.1, p.2.1⟩, by
            obtain ⟨a, ha⟩ := p.1.2; obtain ⟨b, hb⟩ := p.2.2
            exact ⟨⟨a, b⟩, Hc.ext ha hb⟩⟩
          map_add' := fun _ _ => Subtype.ext (Hc.ext rfl rfl)
          map_smul' := fun c p => Subtype.ext (Hc.ext
            (by change c • p.1.1 = (c : ℂ).re • p.1.1 - (c : ℂ).im • p.2.1; simp)
            (by change c • p.2.1 = (c : ℂ).im • p.1.1 + (c : ℂ).re • p.2.1; simp)) }
      have hsurj : Function.Surjective f := by
        rintro ⟨_, ⟨z, rfl⟩⟩
        exact ⟨(⟨P₀ z.re, ⟨z.re, rfl⟩⟩, ⟨P₀ z.im, ⟨z.im, rfl⟩⟩), Subtype.ext (Hc.ext rfl rfl)⟩
      have hfinR : Module.Finite ℝ (LinearMap.range (Hc.opC P₀ : Hc HV →ₗ[ℂ] Hc HV)) :=
        Module.Finite.of_surjective f hsurj
      exact Module.Finite.of_restrictScalars_finite ℝ ℂ _
    have : Module.Finite ℂ (LinearMap.range (Hc.opC P₀ : Hc HV →ₗ[ℂ] Hc HV)) := hP0C_fin
    let emb : LinearMap.range (Q : Hc HV →ₗ[ℂ] Hc HV) →ₗ[ℂ]
        LinearMap.range (Hc.opC P₀ : Hc HV →ₗ[ℂ] Hc HV) :=
      { toFun := fun z => ⟨Hc.opC P₀ z.1, ⟨z.1, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (map_add (Hc.opC P₀) a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul (Hc.opC P₀) c a.1) }
    exact Module.Finite.of_injective emb fun a b h => hinj (congrArg Subtype.val h)
  -- Conjugation symmetry: if `ran(PH (-r))` is infinite-dim, then `ran(1 - PH (r / 2))` is too!
  -- Define `Sess := { r ≥ 0 | ¬ Module.Finite ℂ (ran (1 - PH r)) ∨ ¬ Module.Finite ℂ (ran (PH (-r))) }`!
  -- Wait: even cleaner! By `conjHc`, for any `r > 0`, `¬ Finite (ran (PH (-r))) → ¬ Finite (ran (1 - PH (r / 2)))`
  -- (actually `¬ Finite (ran (1 - PH r))` itself, since `conjHc` maps `ran(PH (-r))` into `ker(PH (r/2))`?
  -- Wait: `H₀ (conjHc z) = -conjHc (H₀ z)`, so `re ⟪H₀ (conjHc z), conjHc z⟫ = -re ⟪H₀ z, z⟫`!
  -- Hence for ANY `a < b`: if `z ∈ ran(PH (-b))`, `re ⟪H₀ (conjHc z), conjHc z⟫ ≥ b ‖z‖²`, so
  -- `conjHc` maps `ran(PH (-b))` injectively (`ℝ`-linearly) into `ran(1 - PH a)` whenever `a < b`!
  -- Therefore `Sess_pos := { r ≥ 0 | ¬ Module.Finite ℂ (ran (1 - PH r)) }` ALREADY has `sSup Sess_pos ≥ ε₀ / 2 > 0`!)
  have hconj_sym : ∀ {a b : ℝ}, a < b →
      ¬ Module.Finite ℂ (LinearMap.range (PH (-b) : Hc HV →ₗ[ℂ] Hc HV)) →
      ¬ Module.Finite ℂ (LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH a : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV)) := by
    intro a b hab hinf_neg hfin_pos
    apply hinf_neg
    have : Module.Finite ℂ (LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH a : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV)) := hfin_pos
    have : Module.Finite ℝ (LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH a : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV)) :=
      Module.Finite.trans ℂ _
    let mapR : LinearMap.range (PH (-b) : Hc HV →ₗ[ℂ] Hc HV) →ₗ[ℝ]
        LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH a : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV) :=
      { toFun := fun z => ⟨((1 : Hc HV →L[ℂ] Hc HV) - PH a) (Hc.conjHc z.1), ⟨Hc.conjHc z.1, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (by
          change ((1 : Hc HV →L[ℂ] Hc HV) - PH a) (Hc.conjHc (x.1 + y.1)) =
            ((1 : Hc HV →L[ℂ] Hc HV) - PH a) (Hc.conjHc x.1) +
            ((1 : Hc HV →L[ℂ] Hc HV) - PH a) (Hc.conjHc y.1)
          have : Hc.conjHc (x.1 + y.1) = Hc.conjHc x.1 + Hc.conjHc y.1 := Hc.ext rfl (neg_add _ _)
          rw [this, map_add])
        map_smul' := fun c x => Subtype.ext (by
          change ((1 : Hc HV →L[ℂ] Hc HV) - PH a) (Hc.conjHc (c • x.1)) =
            c • ((1 : Hc HV →L[ℂ] Hc HV) - PH a) (Hc.conjHc x.1)
          have hconj_smul : Hc.conjHc (c • x.1) = (c : ℂ) • Hc.conjHc x.1 := by
            apply Hc.ext
            · change (c : ℂ).re • x.1.re - (c : ℂ).im • x.1.im =
                (c : ℂ).re • x.1.re - (c : ℂ).im • (-x.1.im); simp
            · change -((c : ℂ).im • x.1.re + (c : ℂ).re • x.1.im) =
                (c : ℂ).im • x.1.re + (c : ℂ).re • (-x.1.im); simp [smul_neg]
          rw [hconj_smul, map_smul]; rfl) }
    have hinj : Function.Injective mapR := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨z, ⟨w, rfl⟩⟩ hz
      apply Subtype.ext
      have hPa_fix : PH a (Hc.conjHc (PH (-b) w)) = Hc.conjHc (PH (-b) w) := by
        have h0 : Hc.conjHc (PH (-b) w) - PH a (Hc.conjHc (PH (-b) w)) = 0 := congrArg Subtype.val hz
        exact (sub_eq_zero.1 h0).symm
      have hle_a := hPH_le a (Hc.conjHc (PH (-b) w))
      rw [hPa_fix, Hc.norm_conjHc] at hle_a
      have hconj_H0 : RCLike.re ⟪H₀ (Hc.conjHc (PH (-b) w)), Hc.conjHc (PH (-b) w)⟫_ℂ =
          -RCLike.re ⟪H₀ (PH (-b) w), PH (-b) w⟫_ℂ := by
        set q := PH (-b) w
        have hH0_conj : H₀ (Hc.conjHc q) = -(Hc.conjHc (H₀ q)) := by
          apply Hc.ext
          · change (-Complex.I).re • K0V q.re - (-Complex.I).im • K0V (-q.im) =
              -((-Complex.I).re • K0V q.re - (-Complex.I).im • K0V q.im)
            simp [map_neg]
          · change (-Complex.I).im • K0V q.re + (-Complex.I).re • K0V (-q.im) =
              -(-((-Complex.I).im • K0V q.re + (-Complex.I).re • K0V q.im))
            simp
        rw [hH0_conj, inner_neg_left, map_neg]
        congr 1
        change ⟪(H₀ q).re, q.re⟫_ℝ + ⟪-(H₀ q).im, -q.im⟫_ℝ = ⟪(H₀ q).re, q.re⟫_ℝ + ⟪(H₀ q).im, q.im⟫_ℝ
        simp
      rw [hconj_H0] at hle_a
      have hle_b := hPH_le (-b) w
      have hsq0 : ‖PH (-b) w‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
    have hfinR : Module.Finite ℝ (LinearMap.range (PH (-b) : Hc HV →ₗ[ℂ] Hc HV)) :=
      Module.Finite.of_injective mapR hinj
    exact Module.Finite.of_restrictScalars_finite ℝ ℂ _
  -- Define `Sess := { r : ℝ | 0 ≤ r ∧ ¬ Module.Finite ℂ (ran (1 - PH r)) }` and `ω := sSup Sess`!
  let Sess : Set ℝ := { r : ℝ | 0 ≤ r ∧
    ¬ Module.Finite ℂ (LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH r : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV)) }
  have hε4_mem : ε₀ / 4 ∈ Sess := by
    refine ⟨by positivity, fun hfin_pos => ?_⟩
    -- Since `ran(1 - PH (ε₀ / 4))` is finite, by `hconj_sym`, `ran(PH (-(ε₀ / 2)))` is finite too!
    have hfin_neg : Module.Finite ℂ (LinearMap.range (PH (-(ε₀ / 2)) : Hc HV →ₗ[ℂ] Hc HV)) := by
      by_contra hinf_neg
      exact hconj_sym (by linarith : ε₀ / 4 < ε₀ / 2) hinf_neg hfin_pos
    -- Also `ran(1 - PH (ε₀ / 2))` is finite (since `1 - PH (ε₀ / 2) ≤ 1 - PH (ε₀ / 4)`)!
    have hfin_hi : Module.Finite ℂ
        (LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH (ε₀ / 2) : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV)) := by
      have hcomm := hPH_comm (ε₀ / 2) (PH (ε₀ / 4)) (hPH_comm _ H₀ rfl).symm
      have hmul := spectralProj_mul_eq_of_lt (by linarith : ε₀ / 4 < ε₀ / 2)
        (hPH_proj _) (hPH_proj _) hcomm (hPH_le _) (hPH_ge _)
      have hle : LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH (ε₀ / 2) : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV) ≤
          LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH (ε₀ / 4) : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV) := by
        rintro _ ⟨z, rfl⟩
        refine ⟨((1 : Hc HV →L[ℂ] Hc HV) - PH (ε₀ / 2)) z, ?_⟩
        have hprod : ((1 : Hc HV →L[ℂ] Hc HV) - PH (ε₀ / 4)) * ((1 : Hc HV →L[ℂ] Hc HV) - PH (ε₀ / 2)) =
            (1 : Hc HV →L[ℂ] Hc HV) - PH (ε₀ / 2) := by
          calc ((1 : Hc HV →L[ℂ] Hc HV) - PH (ε₀ / 4)) * ((1 : Hc HV →L[ℂ] Hc HV) - PH (ε₀ / 2))
              = 1 - PH (ε₀ / 2) - PH (ε₀ / 4) + PH (ε₀ / 4) * PH (ε₀ / 2) := by noncomm_ring
            _ = 1 - PH (ε₀ / 2) - PH (ε₀ / 4) + PH (ε₀ / 2) * PH (ε₀ / 4) := by rw [hcomm]
            _ = 1 - PH (ε₀ / 2) := by rw [hmul]; abel
        exact DFunLike.congr_fun hprod z
      have := hfin_pos
      exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    -- Now `1 = PH (-(ε₀ / 2)) + (PH (ε₀ / 2) - PH (-(ε₀ / 2))) + (1 - PH (ε₀ / 2))` forces `Hc HV` finite!
    apply hHc_inf
    have := hfin_neg; have := hmid_fin; have := hfin_hi
    let sumM : (LinearMap.range (PH (-(ε₀ / 2)) : Hc HV →ₗ[ℂ] Hc HV) ×
        LinearMap.range ((PH (ε₀ / 2) - PH (-(ε₀ / 2)) : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV) ×
        LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH (ε₀ / 2) : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV)) →ₗ[ℂ]
        Hc HV :=
      { toFun := fun p => p.1.1 + p.2.1.1 + p.2.2.1
        map_add' := fun a b => by
          change (a.1.1 + b.1.1) + (a.2.1.1 + b.2.1.1) + (a.2.2.1 + b.2.2.1) =
            (a.1.1 + a.2.1.1 + a.2.2.1) + (b.1.1 + b.2.1.1 + b.2.2.1)
          abel
        map_smul' := fun c a => by
          apply Hc.ext
          · change (c.re • a.1.1.re - c.im • a.1.1.im) + (c.re • a.2.1.1.re - c.im • a.2.1.1.im) +
              (c.re • a.2.2.1.re - c.im • a.2.2.1.im) =
              c.re • (a.1.1.re + a.2.1.1.re + a.2.2.1.re) - c.im • (a.1.1.im + a.2.1.1.im + a.2.2.1.im)
            simp only [smul_add]; abel
          · change (c.im • a.1.1.re + c.re • a.1.1.im) + (c.im • a.2.1.1.re + c.re • a.2.1.1.im) +
              (c.im • a.2.2.1.re + c.re • a.2.2.1.im) =
              c.im • (a.1.1.re + a.2.1.1.re + a.2.2.1.re) + c.re • (a.1.1.im + a.2.1.1.im + a.2.2.1.im)
            simp only [smul_add]; abel }
    have hsurj : Function.Surjective sumM := fun z =>
      ⟨(⟨PH (-(ε₀ / 2)) z, ⟨z, rfl⟩⟩, ⟨(PH (ε₀ / 2) - PH (-(ε₀ / 2))) z, ⟨z, rfl⟩⟩,
        ⟨((1 : Hc HV →L[ℂ] Hc HV) - PH (ε₀ / 2)) z, ⟨z, rfl⟩⟩), by
          change PH (-(ε₀ / 2)) z + (PH (ε₀ / 2) z - PH (-(ε₀ / 2)) z) + (z - PH (ε₀ / 2) z) = z
          abel⟩
    exact Module.Finite.of_surjective sumM hsurj
  have hSess_bdd : BddAbove Sess := by
    refine ⟨‖H₀‖ + 1, fun r hr => ?_⟩
    by_contra hgt; push Not at hgt
    have h1 : PH r = 1 := spectralProj_eq_one_of_norm_lt (by linarith) (hPH_ge r)
    apply hr.2
    rw [h1, sub_self]
    have : LinearMap.range ((0 : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV) = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro _ ⟨z, rfl⟩; rfl
    rw [this]; infer_instance
  set ω : ℝ := sSup Sess
  have hω_pos : 0 < ω := lt_of_lt_of_le (by positivity : (0 : ℝ) < ε₀ / 4) (le_csSup hSess_bdd hε4_mem)
  -- For every `r > ω`, `ran(1 - PH r)` AND `ran(PH (-r))` are FINITE-DIM!
  have hgt_ω_fin : ∀ r : ℝ, ω < r →
      Module.Finite ℂ (LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH r : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV)) := by
    intro r hr
    by_contra hinf
    have hmem : r ∈ Sess := ⟨by linarith, hinf⟩
    linarith [le_csSup hSess_bdd hmem]
  have hlt_neg_ω_fin : ∀ r : ℝ, ω < r →
      Module.Finite ℂ (LinearMap.range (PH (-r) : Hc HV →ₗ[ℂ] Hc HV)) := by
    intro r hr
    by_contra hinf
    have hmid : ω < (ω + r) / 2 := by linarith
    have hlt : (ω + r) / 2 < r := by linarith
    exact hconj_sym hlt hinf (hgt_ω_fin _ hmid)
  -- For every `n : ℕ`, `Q n := PH (ω + 1/(n+1)) - PH (ω - 1/(n+1))` has INFINITE-DIM range!
  let Qseq : ℕ → Hc HV →L[ℂ] Hc HV := fun n =>
    PH (ω + 1 / ((n : ℝ) + 1)) - PH (ω - 1 / ((n : ℝ) + 1))
  have hQseq_inf : ∀ n : ℕ, ¬ Module.Finite ℂ (LinearMap.range (Qseq n : Hc HV →ₗ[ℂ] Hc HV)) := by
    intro n hfin_Q
    set a := ω - 1 / ((n : ℝ) + 1)
    set b := ω + 1 / ((n : ℝ) + 1)
    have hfin_b := hgt_ω_fin b (by dsimp [b]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    -- Pick `r ∈ Sess` with `a < r ≤ ω`!
    obtain ⟨r, hr_mem, har⟩ := exists_lt_of_lt_csSup ⟨ε₀ / 4, hε4_mem⟩
      (show a < ω by dsimp [a]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    apply hr_mem.2
    -- `1 - PH r ≤ 1 - PH a = (1 - PH b) + Qseq n`!
    have hcomm := hPH_comm r (PH a) (hPH_comm a H₀ rfl).symm
    have hmul := spectralProj_mul_eq_of_lt har (hPH_proj a) (hPH_proj r) hcomm (hPH_le a) (hPH_ge r)
    have hle_ra : LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH r : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV) ≤
        LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH a : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV) := by
      rintro _ ⟨z, rfl⟩
      refine ⟨((1 : Hc HV →L[ℂ] Hc HV) - PH r) z, ?_⟩
      have hprod : ((1 : Hc HV →L[ℂ] Hc HV) - PH a) * ((1 : Hc HV →L[ℂ] Hc HV) - PH r) =
          (1 : Hc HV →L[ℂ] Hc HV) - PH r := by
        calc ((1 : Hc HV →L[ℂ] Hc HV) - PH a) * ((1 : Hc HV →L[ℂ] Hc HV) - PH r)
            = 1 - PH r - PH a + PH a * PH r := by noncomm_ring
          _ = 1 - PH r - PH a + PH r * PH a := by rw [hcomm]
          _ = 1 - PH r := by rw [hmul]; abel
      exact DFunLike.congr_fun hprod z
    have := hfin_b; have := hfin_Q
    let sumM : (LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH b : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV) ×
        LinearMap.range (Qseq n : Hc HV →ₗ[ℂ] Hc HV)) →ₗ[ℂ]
        LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH a : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV) :=
      { toFun := fun p => ⟨p.1.1 + p.2.1, by
          -- Both lie in `ran (1 - PH a)`!
          obtain ⟨z₁, hz₁⟩ := p.1.2; obtain ⟨z₂, hz₂⟩ := p.2.2
          have hcomm_ab := hPH_comm b (PH a) (hPH_comm a H₀ rfl).symm
          have hmul_ab := spectralProj_mul_eq_of_lt (by dsimp [a, b]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
            (hPH_proj a) (hPH_proj b) hcomm_ab (hPH_le a) (hPH_ge b)
          have h1 : ((1 : Hc HV →L[ℂ] Hc HV) - PH a) p.1.1 = p.1.1 := by
            rw [← hz₁]
            have hp : ((1 : Hc HV →L[ℂ] Hc HV) - PH a) * ((1 : Hc HV →L[ℂ] Hc HV) - PH b) =
                (1 : Hc HV →L[ℂ] Hc HV) - PH b := by
              calc _ = 1 - PH b - PH a + PH a * PH b := by noncomm_ring
                _ = 1 - PH b - PH a + PH b * PH a := by rw [hcomm_ab]
                _ = 1 - PH b := by rw [hmul_ab]; abel
            exact DFunLike.congr_fun hp z₁
          have h2 : ((1 : Hc HV →L[ℂ] Hc HV) - PH a) p.2.1 = p.2.1 := by
            rw [← hz₂]
            have hp : ((1 : Hc HV →L[ℂ] Hc HV) - PH a) * Qseq n = Qseq n := by
              have hPaQ : PH a * Qseq n = 0 := by
                change PH a * (PH b - PH a) = 0
                calc PH a * (PH b - PH a) = PH a * PH b - PH a * PH a := by noncomm_ring
                  _ = PH b * PH a - PH a := by rw [hcomm_ab, (hPH_proj a).1]
                  _ = 0 := by rw [hmul_ab, sub_self]
              simp [sub_mul, hPaQ]
            exact DFunLike.congr_fun hp z₂
          exact ⟨p.1.1 + p.2.1, by
            change ((1 : Hc HV →L[ℂ] Hc HV) - PH a) (p.1.1 + p.2.1) = p.1.1 + p.2.1
            rw [map_add, h1, h2]⟩⟩
        map_add' := fun x y => Subtype.ext (by
          change (x.1.1 + y.1.1) + (x.2.1 + y.2.1) = (x.1.1 + x.2.1) + (y.1.1 + y.2.1)
          abel)
        map_smul' := fun c x => Subtype.ext (by
          apply Hc.ext
          · change (c.re • x.1.1.re - c.im • x.1.1.im) + (c.re • x.2.1.re - c.im • x.2.1.im) =
              c.re • (x.1.1.re + x.2.1.re) - c.im • (x.1.1.im + x.2.1.im)
            simp only [smul_add]; abel
          · change (c.im • x.1.1.re + c.re • x.1.1.im) + (c.im • x.2.1.re + c.re • x.2.1.im) =
              c.im • (x.1.1.re + x.2.1.re) + c.re • (x.1.1.im + x.2.1.im)
            simp only [smul_add]; abel) }
    have hsurj : Function.Surjective sumM := by
      rintro ⟨_, ⟨z, rfl⟩⟩
      refine ⟨(⟨((1 : Hc HV →L[ℂ] Hc HV) - PH b) z, ⟨z, rfl⟩⟩, ⟨Qseq n z, ⟨z, rfl⟩⟩), Subtype.ext ?_⟩
      change (z - PH b z) + (PH b z - PH a z) = z - PH a z; abel
    have : Module.Finite ℂ
        (LinearMap.range (((1 : Hc HV →L[ℂ] Hc HV) - PH a : Hc HV →L[ℂ] Hc HV) : Hc HV →ₗ[ℂ] Hc HV)) :=
      Module.Finite.of_surjective sumM hsurj
    exact Module.Finite.of_injective (Submodule.inclusion hle_ra) (Submodule.inclusion_injective hle_ra)
  -- Extract a `ℂ`-orthonormal sequence `(u n)` in `Hc HV` with `u n ∈ ran(Qseq n)`!
  obtain ⟨useq, hu_ran, hu_orth⟩ := exists_orthonormal_seq_complex_of_inf_range Qseq hQseq_inf
  have hu_approx : ∀ n : ℕ, ‖(H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n)‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    set a := ω - 1 / ((n : ℝ) + 1)
    set b := ω + 1 / ((n : ℝ) + 1)
    have hab : a < b := by dsimp [a, b]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hcomm := hPH_comm b (PH a) (hPH_comm a H₀ rfl).symm
    have hmul := spectralProj_mul_eq_of_lt hab (hPH_proj a) (hPH_proj b) hcomm (hPH_le a) (hPH_ge b)
    have hQ_proj : IsOrthProj (Qseq n) := isOrthProj_sub_of_mul_eq (hPH_proj b) (hPH_proj a) hmul
    have hQ_comm : Qseq n * H₀ = H₀ * Qseq n := by
      simp [Qseq, sub_mul, mul_sub, (hPH_comm _ H₀ rfl).symm]
    have hQ_loc : ∀ z : Hc HV, a * ‖Qseq n z‖ ^ 2 ≤ RCLike.re ⟪H₀ (Qseq n z), Qseq n z⟫_ℂ ∧
        RCLike.re ⟪H₀ (Qseq n z), Qseq n z⟫_ℂ ≤ b * ‖Qseq n z‖ ^ 2 := by
      intro z
      have hPbQ : PH b (Qseq n z) = Qseq n z := by
        have : PH b * Qseq n = Qseq n := by
          change PH b * (PH b - PH a) = PH b - PH a
          rw [mul_sub, (hPH_proj b).1, hmul]
        exact DFunLike.congr_fun this z
      have h1PaQ : ((1 : Hc HV →L[ℂ] Hc HV) - PH a) (Qseq n z) = Qseq n z := by
        have hPaQ : PH a * Qseq n = 0 := by
          change PH a * (PH b - PH a) = 0
          calc PH a * (PH b - PH a) = PH a * PH b - PH a * PH a := by noncomm_ring
            _ = PH b * PH a - PH a := by rw [hcomm, (hPH_proj a).1]
            _ = 0 := by rw [hmul, sub_self]
        have : ((1 : Hc HV →L[ℂ] Hc HV) - PH a) * Qseq n = Qseq n := by simp [sub_mul, hPaQ]
        exact DFunLike.congr_fun this z
      exact ⟨by have := hPH_ge a (Qseq n z); rwa [h1PaQ] at this,
        by have := hPH_le b (Qseq n z); rwa [hPbQ] at this⟩
    obtain ⟨w, hw⟩ := hu_ran n
    have hw' : Qseq n w = useq n := hw
    have hmid := norm_sub_mid_orthProj_le hH₀_adj hQ_proj hQ_comm hab.le hQ_loc w
    rw [hw', hu_orth.1 n, mul_one] at hmid
    simpa [a, b, show ((ω - 1 / ((n : ℝ) + 1)) + (ω + 1 / ((n : ℝ) + 1))) / 2 = ω by ring,
      show ((ω + 1 / ((n : ℝ) + 1)) - (ω - 1 / ((n : ℝ) + 1))) / 2 = 1 / ((n : ℝ) + 1) by ring] using hmid
  -- Split `g = ℝ K₀ ⊕ W` via `exists_isotropy_split`, and lift `useq n` to `(Bn n, Cn n) ∈ g × g`!
  let L := lieSubmodule g hg_lie
  let Kiso := lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)
  have hKiso_eq : Kiso = Submodule.span ℝ ({K₀} : Set (X →L[ℝ] X)) := by
    have hle : Submodule.span ℝ ({K₀} : Set (X →L[ℝ] X)) ≤ Kiso :=
      Submodule.span_le.2 (by rintro _ rfl; exact hK₀_mem)
    have : Module.Finite ℝ Kiso := hKfin
    have hfinK : Module.finrank ℝ Kiso = 1 := hKdim1
    have hfinS : Module.finrank ℝ (Submodule.span ℝ ({K₀} : Set (X →L[ℝ] X))) = 1 :=
      finrank_span_singleton hK₀_ne
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  obtain ⟨PK, lift, M_lift, hM_lift_pos, -, hPK_ran, hlift, hlift_eq, -⟩ :=
    exists_isotropy_split hg_lie hg_skew hg_uit hx₀ hKfin osc.f osc.hf1 osc.hfx
  -- Coordinate functional `coordK : L → ℝ` such that `PK S.1 = coordK S • K₀`!
  have hcoord : ∀ S : L, ∃ c : ℝ, PK S.1 = c • K₀ := fun S => by
    have hmem : PK S.1 ∈ Kiso := by dsimp only [Kiso]; rw [← hPK_ran]; exact ⟨S.1, rfl⟩
    rw [hKiso_eq, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem; exact ⟨c, hc.symm⟩
  choose coordK hcoordK using hcoord
  set CPK : ℝ := ‖PK‖
  have hCPK_nn : 0 ≤ CPK := norm_nonneg PK
  have hcoordK_bdd : ∀ S : L, |coordK S| ≤ (CPK / ‖K₀‖) * ‖S‖ := fun S => by
    have h1 := PK.le_opNorm S.1
    rw [hcoordK S, norm_smul, Real.norm_eq_abs] at h1
    have hK0pos : 0 < ‖K₀‖ := norm_pos_iff.2 hK₀_ne
    change |coordK S| ≤ (CPK / ‖K₀‖) * ‖S.1‖
    rw [div_mul_eq_mul_div, le_div_iff₀ hK0pos]
    linarith
  -- Lift each `u n = (u_re n, u_im n)` to `Bn n, Cn n ∈ g` so `[K₀, Bn n] + ω Cn n → 0` and `[K₀, Cn n] - ω Bn n → 0`!
  let liftV (v : HV) : L := ⟨lift (eVH.symm v), (hlift (eVH.symm v)).1⟩
  have hliftV_x0 : ∀ v : HV, (liftV v).1 x₀ = (eVH.symm v).1 := fun v =>
    (hlift (eVH.symm v)).2.2.1
  have hliftV_ad : ∀ v : HV,
      opBracket K₀ (liftV v).1 = (liftV (K0V v)).1 +
        coordK ⟨opBracket K₀ (liftV v).1, hg_lie.2.2.2.2 K₀ hK₀_mem.1 _ (liftV v).2⟩ • K₀ := by
    intro v
    set br : L := ⟨opBracket K₀ (liftV v).1, hg_lie.2.2.2.2 K₀ hK₀_mem.1 _ (liftV v).2⟩
    have hbr_x0 : (⟨br.1 x₀, exp_skew_state_zero (hg_skew br.1 br.2) hx₀ osc.hf1 osc.hfx⟩ : V) =
        eVH.symm (K0V v) := by
      apply Subtype.ext
      change K₀ ((liftV v).1 x₀) - (liftV v).1 (K₀ x₀) = osc.e.symm (osc.e (K₀ (osc.e.symm v.1)))
      rw [hK₀_mem.2, map_zero, sub_zero, hliftV_x0 v, osc.e.symm_apply_apply]; rfl
    have h1 : (liftV (K0V v)).1 = br.1 - PK br.1 := by
      change lift (eVH.symm (K0V v)) = br.1 - PK br.1
      rw [← hbr_x0]
      exact hlift_eq br.1 br.2
    rw [hcoordK br] at h1
    exact eq_add_of_sub_eq h1.symm
  -- Adjust by `c_im / ω • K₀` and `-c_re / ω • K₀`!
  let cRe (n : ℕ) : ℝ := coordK ⟨opBracket K₀ (liftV (useq n).re).1,
    hg_lie.2.2.2.2 K₀ hK₀_mem.1 _ (liftV (useq n).re).2⟩
  let cIm (n : ℕ) : ℝ := coordK ⟨opBracket K₀ (liftV (useq n).im).1,
    hg_lie.2.2.2.2 K₀ hK₀_mem.1 _ (liftV (useq n).im).2⟩
  let Bn (n : ℕ) : X →L[ℝ] X := (liftV (useq n).re).1 + (cIm n / ω) • K₀
  let Cn (n : ℕ) : X →L[ℝ] X := (liftV (useq n).im).1 - (cRe n / ω) • K₀
  have hBn_g : ∀ n, Bn n ∈ g := fun n =>
    hg_lie.2.2.1 _ (liftV (useq n).re).2 _ (hg_lie.2.2.2.1 _ K₀ hK₀_mem.1)
  have hCn_g : ∀ n, Cn n ∈ g := fun n => by
    change (liftV (useq n).im).1 - (cRe n / ω) • K₀ ∈ g
    rw [sub_eq_add_neg]
    exact hg_lie.2.2.1 _ (liftV (useq n).im).2 _ (by simpa [neg_smul] using hg_lie.2.2.2.1 (-(cRe n / ω)) K₀ hK₀_mem.1)
  have hselfK : opBracket K₀ K₀ = 0 := by simp [opBracket]
  have hbr_Bn : ∀ n, opBracket K₀ (Bn n) + ω • Cn n =
      (liftV (K0V (useq n).re + ω • (useq n).im)).1 := fun n => by
    have h1 : opBracket K₀ (Bn n) = opBracket K₀ (liftV (useq n).re).1 := by
      ext y; simp [Bn, opBracket, map_add, map_smul]
    rw [h1, hliftV_ad (useq n).re]
    have hlin : (liftV (K0V (useq n).re + ω • (useq n).im)).1 =
        (liftV (K0V (useq n).re)).1 + ω • (liftV (useq n).im).1 := by
      change lift (eVH.symm (K0V (useq n).re + ω • (useq n).im)) = _
      rw [eVH.symm.map_add, eVH.symm.map_smul, lift.map_add, lift.map_smul]
    rw [hlin]
    simp only [Cn, cRe, smul_sub, smul_smul, mul_div_cancel₀ _ hω_pos.ne']
    abel
  have hbr_Cn : ∀ n, opBracket K₀ (Cn n) - ω • Bn n =
      (liftV (K0V (useq n).im - ω • (useq n).re)).1 := fun n => by
    have h1 : opBracket K₀ (Cn n) = opBracket K₀ (liftV (useq n).im).1 := by
      ext y; simp [Cn, opBracket, map_sub, map_smul]
    rw [h1, hliftV_ad (useq n).im]
    have hlin : (liftV (K0V (useq n).im - ω • (useq n).re)).1 =
        (liftV (K0V (useq n).im)).1 - ω • (liftV (useq n).re).1 := by
      change lift (eVH.symm (K0V (useq n).im - ω • (useq n).re)) = _
      rw [eVH.symm.map_sub, eVH.symm.map_smul, lift.map_sub, lift.map_smul]
    rw [hlin]
    simp only [Bn, cIm, smul_add, smul_smul, mul_div_cancel₀ _ hω_pos.ne']
    abel
  -- Notice `H₀ u - ω u = (K0V u.im - ω u.re, -(K0V u.re + ω u.im))`!
  have hH0_u_re : ∀ n, ‖K0V (useq n).im - ω • (useq n).re‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have h1 := hu_approx n
    have hre : ((H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n)).re =
        K0V (useq n).im - ω • (useq n).re := by
      change ((-Complex.I).re • K0V (useq n).re - (-Complex.I).im • K0V (useq n).im) -
          ((ω : ℂ).re • (useq n).re - (ω : ℂ).im • (useq n).im) = _
      simp
    have hle : ‖((H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n)).re‖ ≤
        ‖(H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n)‖ := by
      have hsq := Hc.norm_sq_eq ((H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n))
      nlinarith [norm_nonneg ((H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n)),
        norm_nonneg ((H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n)).re,
        sq_nonneg ‖((H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n)).im‖]
    rw [hre] at hle; exact hle.trans h1
  have hH0_u_im : ∀ n, ‖K0V (useq n).re + ω • (useq n).im‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have h1 := hu_approx n
    have him : ((H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n)).im =
        -(K0V (useq n).re + ω • (useq n).im) := by
      change ((-Complex.I).im • K0V (useq n).re + (-Complex.I).re • K0V (useq n).im) -
          ((ω : ℂ).im • (useq n).re + (ω : ℂ).re • (useq n).im) = _
      simp; abel
    have hle : ‖((H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n)).im‖ ≤
        ‖(H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n)‖ := by
      have hsq := Hc.norm_sq_eq ((H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n))
      nlinarith [norm_nonneg ((H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n)),
        norm_nonneg ((H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n)).im,
        sq_nonneg ‖((H₀ - (ω : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (useq n)).re‖]
    rw [him, norm_neg] at hle; exact hle.trans h1
  -- Uniform bounds on `Bn n` and `Cn n`!
  set Clift : ℝ := M_lift * ‖(eVH.symm : HV →L[ℝ] V)‖ + 1
  have hClift_pos : 0 < Clift := by positivity
  have hlift_norm : ∀ v : HV, ‖(liftV v).1‖ ≤ Clift * ‖v‖ := fun v => by
    have h1 : ‖lift (eVH.symm v)‖ ≤ M_lift * ‖eVH.symm v‖ := (hlift (eVH.symm v)).2.2.2
    have h2 : ‖eVH.symm v‖ ≤ ‖(eVH.symm : HV →L[ℝ] V)‖ * ‖v‖ :=
      (eVH.symm : HV →L[ℝ] V).le_opNorm v
    change ‖lift (eVH.symm v)‖ ≤ Clift * ‖v‖
    nlinarith [hM_lift_pos, norm_nonneg v]
  have hu_re_le1 : ∀ n, ‖(useq n).re‖ ≤ 1 := fun n => by
    have h := Hc.norm_sq_eq (useq n); rw [hu_orth.1 n, one_pow] at h
    nlinarith [norm_nonneg (useq n).re, sq_nonneg ‖(useq n).im‖]
  have hu_im_le1 : ∀ n, ‖(useq n).im‖ ≤ 1 := fun n => by
    have h := Hc.norm_sq_eq (useq n); rw [hu_orth.1 n, one_pow] at h
    nlinarith [norm_nonneg (useq n).im, sq_nonneg ‖(useq n).re‖]
  set M_op : ℝ := Clift + (CPK / ‖K₀‖) * (2 * ‖K₀‖ * Clift) / ω * ‖K₀‖ + 1
  have hM_op_pos : 0 < M_op := by positivity
  have hBn_le : ∀ n, ‖Bn n‖ ≤ M_op := fun n => by
    have hbr_le : ‖opBracket K₀ (liftV (useq n).im).1‖ ≤ 2 * ‖K₀‖ * Clift := by
      calc ‖K₀ * (liftV (useq n).im).1 - (liftV (useq n).im).1 * K₀‖
          ≤ ‖K₀ * (liftV (useq n).im).1‖ + ‖(liftV (useq n).im).1 * K₀‖ := norm_sub_le _ _
        _ ≤ ‖K₀‖ * ‖(liftV (useq n).im).1‖ + ‖(liftV (useq n).im).1‖ * ‖K₀‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖K₀‖ * ‖(liftV (useq n).im).1‖ := by ring
        _ ≤ 2 * ‖K₀‖ * (Clift * 1) := by
            have := (hlift_norm (useq n).im).trans (mul_le_mul_of_nonneg_left (hu_im_le1 n) (by positivity))
            gcongr
        _ = 2 * ‖K₀‖ * Clift := by ring
    have hc_le : |cIm n| ≤ (CPK / ‖K₀‖) * (2 * ‖K₀‖ * Clift) :=
      (hcoordK_bdd _).trans (mul_le_mul_of_nonneg_left hbr_le (by positivity))
    calc ‖Bn n‖ ≤ ‖(liftV (useq n).re).1‖ + ‖(cIm n / ω) • K₀‖ := norm_add_le _ _
      _ ≤ Clift * 1 + (|cIm n| / ω) * ‖K₀‖ := by
          gcongr
          · exact (hlift_norm _).trans (mul_le_mul_of_nonneg_left (hu_re_le1 n) (by positivity))
          · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hω_pos]
      _ ≤ M_op := by
          have : |cIm n| / ω * ‖K₀‖ ≤ (CPK / ‖K₀‖) * (2 * ‖K₀‖ * Clift) / ω * ‖K₀‖ := by gcongr
          dsimp only [M_op]; linarith
  have hBn_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Bn n‖ ≤ C := ⟨M_op, by positivity, hBn_le⟩
  have hCn_le : ∀ n, ‖Cn n‖ ≤ M_op := fun n => by
    have hbr_le : ‖opBracket K₀ (liftV (useq n).re).1‖ ≤ 2 * ‖K₀‖ * Clift := by
      calc ‖K₀ * (liftV (useq n).re).1 - (liftV (useq n).re).1 * K₀‖
          ≤ ‖K₀ * (liftV (useq n).re).1‖ + ‖(liftV (useq n).re).1 * K₀‖ := norm_sub_le _ _
        _ ≤ ‖K₀‖ * ‖(liftV (useq n).re).1‖ + ‖(liftV (useq n).re).1‖ * ‖K₀‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖K₀‖ * ‖(liftV (useq n).re).1‖ := by ring
        _ ≤ 2 * ‖K₀‖ * (Clift * 1) := by
            have := (hlift_norm (useq n).re).trans (mul_le_mul_of_nonneg_left (hu_re_le1 n) (by positivity))
            gcongr
        _ = 2 * ‖K₀‖ * Clift := by ring
    have hc_le : |cRe n| ≤ (CPK / ‖K₀‖) * (2 * ‖K₀‖ * Clift) :=
      (hcoordK_bdd _).trans (mul_le_mul_of_nonneg_left hbr_le (by positivity))
    calc ‖Cn n‖ ≤ ‖(liftV (useq n).im).1‖ + ‖(cRe n / ω) • K₀‖ := norm_sub_le _ _
      _ ≤ Clift * 1 + (|cRe n| / ω) * ‖K₀‖ := by
          gcongr
          · exact (hlift_norm _).trans (mul_le_mul_of_nonneg_left (hu_im_le1 n) (by positivity))
          · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hω_pos]
      _ ≤ M_op := by
          have : |cRe n| / ω * ‖K₀‖ ≤ (CPK / ‖K₀‖) * (2 * ‖K₀‖ * Clift) / ω * ‖K₀‖ := by gcongr
          dsimp only [M_op]; linarith
  have hCn_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Cn n‖ ≤ C := ⟨M_op, by positivity, hCn_le⟩
  -- Pass to a nonprincipal ultrafilter `𝒰 := Ultrafilter.of cofinite`!
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of cofinite
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ cofinite := Ultrafilter.of_le cofinite
  obtain ⟨hgU_lie, hgU_skew, hgU_uit, hisoU_char, hKU_fin, hKU_rank, _⟩ :=
    ultrapower_uit_isotropy_data hInf hUS hΛ₀ hg_lie hg_skew hg_uit hx₀ hKfin 𝒰
      hUC hLTAnalytic hLumer hBCH
  let gU := closure (ultraSet (𝒰 := 𝒰) g)
  let x₀U : BanachUltrapower X 𝒰 := diagEmbed X 𝒰 x₀
  let K₀U : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰 :=
    ultraCLM (𝒰 := 𝒰) (fun _ => K₀) ⟨‖K₀‖, norm_nonneg K₀, fun _ => le_rfl⟩
  have hK₀U_mem : K₀U ∈ gU :=
    subset_closure ⟨fun _ => K₀, ⟨‖K₀‖, norm_nonneg K₀, fun _ => le_rfl⟩, fun _ => hK₀_mem.1, rfl⟩
  -- Define the complex weight spaces `E_lam := {(B, C) ∈ gU × gU | [K₀U, B] = -lam • C ∧ [K₀U, C] = lam • B}`!
  -- Wait: for `r : ℕ`, define shifted ultraproducts `Br r := (Bn (n + r))_𝒰` and `Cr r := (Cn (n + r))_𝒰`!
  let Br (r : ℕ) : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰 :=
    ultraCLM (𝒰 := 𝒰) (fun n => Bn (n + r)) (by obtain ⟨C, hC0, hC⟩ := hBn_bdd; exact ⟨C, hC0, fun n => hC (n + r)⟩)
  let Cr (r : ℕ) : BanachUltrapower X 𝒰 →L[ℝ] BanachUltrapower X 𝒰 :=
    ultraCLM (𝒰 := 𝒰) (fun n => Cn (n + r)) (by obtain ⟨C, hC0, hC⟩ := hCn_bdd; exact ⟨C, hC0, fun n => hC (n + r)⟩)
  have hBr_mem : ∀ r, Br r ∈ gU := fun r =>
    subset_closure ⟨fun n => Bn (n + r), (by obtain ⟨C, hC0, hC⟩ := hBn_bdd; exact ⟨C, hC0, fun n => hC (n + r)⟩),
      fun n => hBn_g (n + r), rfl⟩
  have hCr_mem : ∀ r, Cr r ∈ gU := fun r =>
    subset_closure ⟨fun n => Cn (n + r), (by obtain ⟨C, hC0, hC⟩ := hCn_bdd; exact ⟨C, hC0, fun n => hC (n + r)⟩),
      fun n => hCn_g (n + r), rfl⟩
  have hBr_eig : ∀ r, opBracket K₀U (Br r) = (-ω) • Cr r := by
    intro r
    have hzero : opBracket K₀U (Br r) + ω • Cr r = 0 := by
      rw [← norm_eq_zero]
      apply le_antisymm _ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      have hsub_eq : opBracket K₀U (Br r) + ω • Cr r =
          ultraCLM (𝒰 := 𝒰) (fun n => opBracket K₀ (Bn (n + r)) + ω • Cn (n + r)) (by
            obtain ⟨C1, hC10, hC1⟩ := hBn_bdd; obtain ⟨C2, hC20, hC2⟩ := hCn_bdd
            exact ⟨2 * ‖K₀‖ * C1 + ω * C2, by positivity, fun n => by
              calc ‖(K₀ * Bn (n + r) - Bn (n + r) * K₀) + ω • Cn (n + r)‖
                  ≤ ‖K₀ * Bn (n + r) - Bn (n + r) * K₀‖ + ‖ω • Cn (n + r)‖ := norm_add_le _ _
                _ ≤ (‖K₀‖ * C1 + C1 * ‖K₀‖) + ω * C2 := by
                    gcongr
                    · exact (norm_sub_le _ _).trans (add_le_add
                        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC1 _) (norm_nonneg _)))
                        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hC1 _) (norm_nonneg _))))
                    · rw [norm_smul, Real.norm_of_nonneg hω_pos.le]; exact mul_le_mul_of_nonneg_left (hC2 _) hω_pos.le
                _ = 2 * ‖K₀‖ * C1 + ω * C2 := by ring⟩) := by
        simp only [opBracket, K₀U, Br, Cr, ← ultraCLM_mul, ← ultraCLM_sub, ← ultraCLM_smul, ← ultraCLM_add]
      rw [hsub_eq]
      refine norm_ultraCLM_le_of_eventually _ _ hε.le ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (Clift / ε)
      have hcof : {n : ℕ | N ≤ n} ∈ cofinite := by
        rw [Filter.mem_cofinite]
        exact (Set.finite_lt_nat N).subset fun n hn => by simpa using hn
      refine Filter.mem_of_superset (h𝒰_le hcof) fun n hn => ?_
      change ‖opBracket K₀ (Bn (n + r)) + ω • Cn (n + r)‖ ≤ ε
      rw [hbr_Bn (n + r)]
      calc ‖(liftV (K0V (useq (n + r)).re + ω • (useq (n + r)).im)).1‖
          ≤ Clift * ‖K0V (useq (n + r)).re + ω • (useq (n + r)).im‖ := hlift_norm _
        _ ≤ Clift * (1 / (((n + r : ℕ) : ℝ) + 1)) := mul_le_mul_of_nonneg_left (hH0_u_im (n + r)) (by positivity)
        _ ≤ ε := by
            have hn' : (N : ℝ) ≤ ((n + r : ℕ) : ℝ) := by exact_mod_cast le_trans hn (Nat.le_add_right n r)
            have hden : Clift / ε < ((n + r : ℕ) : ℝ) + 1 := by linarith
            rw [mul_one_div, div_le_iff₀ (by positivity)]
            have := (div_lt_iff₀ hε).1 hden; linarith
    have := eq_neg_of_add_eq_zero_left hzero; rwa [← neg_smul] at this
  have hCr_eig : ∀ r, opBracket K₀U (Cr r) = ω • Br r := by
    intro r
    have hzero : opBracket K₀U (Cr r) - ω • Br r = 0 := by
      rw [← norm_eq_zero]
      apply le_antisymm _ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      have hsub_eq : opBracket K₀U (Cr r) - ω • Br r =
          ultraCLM (𝒰 := 𝒰) (fun n => opBracket K₀ (Cn (n + r)) - ω • Bn (n + r)) (by
            obtain ⟨C1, hC10, hC1⟩ := hBn_bdd; obtain ⟨C2, hC20, hC2⟩ := hCn_bdd
            exact ⟨2 * ‖K₀‖ * C2 + ω * C1, by positivity, fun n => by
              calc ‖(K₀ * Cn (n + r) - Cn (n + r) * K₀) - ω • Bn (n + r)‖
                  ≤ ‖K₀ * Cn (n + r) - Cn (n + r) * K₀‖ + ‖ω • Bn (n + r)‖ := norm_sub_le _ _
                _ ≤ (‖K₀‖ * C2 + C2 * ‖K₀‖) + ω * C1 := by
                    gcongr
                    · exact (norm_sub_le _ _).trans (add_le_add
                        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC2 _) (norm_nonneg _)))
                        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hC2 _) (norm_nonneg _))))
                    · rw [norm_smul, Real.norm_of_nonneg hω_pos.le]; exact mul_le_mul_of_nonneg_left (hC1 _) hω_pos.le
                _ = 2 * ‖K₀‖ * C2 + ω * C1 := by ring⟩) := by
        simp only [opBracket, K₀U, Br, Cr, ← ultraCLM_mul, ← ultraCLM_sub, ← ultraCLM_smul]
      rw [hsub_eq]
      refine norm_ultraCLM_le_of_eventually _ _ hε.le ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (Clift / ε)
      have hcof : {n : ℕ | N ≤ n} ∈ cofinite := by
        rw [Filter.mem_cofinite]
        exact (Set.finite_lt_nat N).subset fun n hn => by simpa using hn
      refine Filter.mem_of_superset (h𝒰_le hcof) fun n hn => ?_
      change ‖opBracket K₀ (Cn (n + r)) - ω • Bn (n + r)‖ ≤ ε
      rw [hbr_Cn (n + r)]
      calc ‖(liftV (K0V (useq (n + r)).im - ω • (useq (n + r)).re)).1‖
          ≤ Clift * ‖K0V (useq (n + r)).im - ω • (useq (n + r)).re‖ := hlift_norm _
        _ ≤ Clift * (1 / (((n + r : ℕ) : ℝ) + 1)) := mul_le_mul_of_nonneg_left (hH0_u_re (n + r)) (by positivity)
        _ ≤ ε := by
            have hn' : (N : ℝ) ≤ ((n + r : ℕ) : ℝ) := by exact_mod_cast le_trans hn (Nat.le_add_right n r)
            have hden : Clift / ε < ((n + r : ℕ) : ℝ) + 1 := by linarith
            rw [mul_one_div, div_le_iff₀ (by positivity)]
            have := (div_lt_iff₀ hε).1 hden; linarith
    exact sub_eq_zero.1 hzero
  -- Define `gUL := lieSubmodule gU hgU_lie`, complex weight spaces `Elam`, and `kerAd`.
  let XU := BanachUltrapower X 𝒰
  let gUL := lieSubmodule gU hgU_lie
  let : NormedAddCommGroup gUL := inferInstance
  let : NormedSpace ℝ gUL := inferInstance
  let : NormedSpace ℂ (TaylorC gUL) := inferInstance
  let : Module ℂ (TaylorC gUL) := NormedSpace.toModule
  let Elam (lam : ℝ) : Submodule ℂ (TaylorC gUL) :=
    { carrier := {z | opBracket K₀U z.re.1 = (-lam) • z.im.1 ∧ opBracket K₀U z.im.1 = lam • z.re.1}
      add_mem' := fun {z w} hz hw => by
        refine ⟨?_, ?_⟩
        · change opBracket K₀U (z.re.1 + w.re.1) = (-lam) • (z.im.1 + w.im.1)
          have hadd : opBracket K₀U (z.re.1 + w.re.1) = opBracket K₀U z.re.1 + opBracket K₀U w.re.1 := by
            ext y; simp [opBracket, map_add]; abel
          rw [hadd, hz.1, hw.1, smul_add]
        · change opBracket K₀U (z.im.1 + w.im.1) = lam • (z.re.1 + w.re.1)
          have hadd : opBracket K₀U (z.im.1 + w.im.1) = opBracket K₀U z.im.1 + opBracket K₀U w.im.1 := by
            ext y; simp [opBracket, map_add]; abel
          rw [hadd, hz.2, hw.2, smul_add]
      zero_mem' := ⟨by change opBracket K₀U 0 = (-lam) • 0; simp [opBracket],
                    by change opBracket K₀U 0 = lam • 0; simp [opBracket]⟩
      smul_mem' := fun c z hz => by
        have hlin : ∀ (a b : ℝ) (A B : XU →L[ℝ] XU),
            opBracket K₀U (a • A + b • B) = a • opBracket K₀U A + b • opBracket K₀U B := by
          intro a b A B; ext y; simp [opBracket, map_add, map_smul]; module
        have hsub : ∀ (a b : ℝ) (A B : XU →L[ℝ] XU),
            opBracket K₀U (a • A - b • B) = a • opBracket K₀U A - b • opBracket K₀U B := by
          intro a b A B; ext y; simp [opBracket, map_sub, map_smul, smul_sub]; abel
        refine ⟨?_, ?_⟩
        · change opBracket K₀U (c.re • z.re.1 - c.im • z.im.1) =
            (-lam) • (c.im • z.re.1 + c.re • z.im.1)
          rw [hsub, hz.1, hz.2, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
            sub_eq_add_neg, ← neg_smul, add_comm]
          congr 1 <;> [congr 1; congr 1] <;> ring
        · change opBracket K₀U (c.im • z.re.1 + c.re • z.im.1) =
            lam • (c.re • z.re.1 - c.im • z.im.1)
          rw [hlin, hz.1, hz.2, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
            sub_eq_add_neg, ← neg_smul, add_comm]
          congr 1 <;> [congr 1; congr 1] <;> ring }
  let kerAd : Submodule ℝ gUL :=
    { carrier := {T | opBracket K₀U T.1 = 0}
      add_mem' := fun {A B} hA hB => by
        change opBracket K₀U (A.1 + B.1) = 0
        have : opBracket K₀U (A.1 + B.1) = opBracket K₀U A.1 + opBracket K₀U B.1 := by
          ext y; simp [opBracket, map_add]; abel
        rw [this, hA, hB, add_zero]
      zero_mem' := by change opBracket K₀U 0 = 0; simp [opBracket]
      smul_mem' := fun c A hA => by
        change opBracket K₀U (c • A.1) = 0
        have : opBracket K₀U (c • A.1) = c • opBracket K₀U A.1 := by
          ext y; simp [opBracket, smul_sub]
        rw [this, hA, smul_zero] }
  -- Fact A: `Elam ω` is infinite-dimensional over `ℂ`.
  have hEω_inf : ¬ Module.Finite ℂ (Elam ω) := by
    intro hfinC
    have : Module.Finite ℂ (Elam ω) := hfinC
    have hfinR : Module.Finite ℝ (Elam ω) := Module.Finite.trans ℂ (Elam ω)
    let zr : ℕ → Elam ω := fun r => ⟨⟨⟨Br r, hBr_mem r⟩, ⟨Cr r, hCr_mem r⟩⟩, hBr_eig r, hCr_eig r⟩
    have hx₀U1 : ‖x₀U‖ = 1 := by
      change ‖diagEmbed X 𝒰 x₀‖ = 1
      rw [(diagEmbed X 𝒰).norm_map]; exact hx₀
    have hzr_bdd : ∀ r, ‖zr r‖ ≤ 2 * M_op := fun r => by
      change ‖(zr r : TaylorC gUL)‖ ≤ 2 * M_op
      have h1 := TaylorC.norm_le_add (zr r : TaylorC gUL)
      have hBr_le : ‖Br r‖ ≤ M_op := norm_ultraCLM_le_of_eventually _ _ (by positivity)
        (Eventually.of_forall fun n => hBn_le (n + r))
      have hCr_le : ‖Cr r‖ ≤ M_op := norm_ultraCLM_le_of_eventually _ _ (by positivity)
        (Eventually.of_forall fun n => hCn_le (n + r))
      have hre : ‖(zr r : TaylorC gUL).re‖ ≤ M_op := hBr_le
      have him : ‖(zr r : TaylorC gUL).im‖ ≤ M_op := hCr_le
      linarith
    have hzr_sep : ∀ r s, r ≠ s → 1 / (2 * (‖(osc.e : X →L[ℝ] H)‖ + 1)) ≤ ‖zr r - zr s‖ := by
      intro r s hrs
      have h1 : ∀ n : ℕ, 1 ≤ (‖(osc.e : X →L[ℝ] H)‖ + 1) *
          (‖(Bn (n + r) - Bn (n + s)) x₀‖ + ‖(Cn (n + r) - Cn (n + s)) x₀‖) := by
        intro n
        have hne : n + r ≠ n + s := fun h => hrs (Nat.add_left_cancel h)
        have hsq2 : ‖useq (n + r) - useq (n + s)‖ ^ 2 = 2 := by
          have hinner : RCLike.re ⟪useq (n + r) - useq (n + s), useq (n + r) - useq (n + s)⟫_ℂ = 2 := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right, hu_orth.2 hne, hu_orth.2 hne.symm]
            simp only [sub_zero, zero_sub, sub_neg_eq_add, map_add,
              inner_self_eq_norm_sq (𝕜 := ℂ), hu_orth.1]
            norm_num
          have hnorm := inner_self_eq_norm_sq (𝕜 := ℂ) (useq (n + r) - useq (n + s))
          rw [sq] at hnorm; linarith
        have hsum_sq : ‖(useq (n + r)).re - (useq (n + s)).re‖ ^ 2 +
            ‖(useq (n + r)).im - (useq (n + s)).im‖ ^ 2 = 2 := by
          have h := Hc.norm_sq_eq (useq (n + r) - useq (n + s))
          rw [hsq2] at h; exact h.symm
        have hsum_ge1 : (1 : ℝ) ≤ ‖(useq (n + r)).re - (useq (n + s)).re‖ +
            ‖(useq (n + r)).im - (useq (n + s)).im‖ := by
          nlinarith [norm_nonneg ((useq (n + r)).re - (useq (n + s)).re),
            norm_nonneg ((useq (n + r)).im - (useq (n + s)).im)]
        have hBx0 : (Bn (n + r) - Bn (n + s)) x₀ =
            (eVH.symm ((useq (n + r)).re - (useq (n + s)).re)).1 := by
          simp only [sub_apply, Bn, add_apply, smul_apply, hK₀_mem.2, smul_zero, add_zero,
            hliftV_x0, map_sub]; rfl
        have hCx0 : (Cn (n + r) - Cn (n + s)) x₀ =
            (eVH.symm ((useq (n + r)).im - (useq (n + s)).im)).1 := by
          simp only [sub_apply, Cn, sub_apply, smul_apply, hK₀_mem.2, smul_zero, sub_zero,
            hliftV_x0, map_sub]; rfl
        have hre_le : ‖(useq (n + r)).re - (useq (n + s)).re‖ ≤
            ‖(osc.e : X →L[ℝ] H)‖ * ‖(Bn (n + r) - Bn (n + s)) x₀‖ := by
          rw [hBx0]
          have hosc : osc.e (eVH.symm ((useq (n + r)).re - (useq (n + s)).re)).1 =
              ((useq (n + r)).re - (useq (n + s)).re).1 :=
            osc.e.apply_symm_apply _
          change ‖((useq (n + r)).re - (useq (n + s)).re).1‖ ≤ _
          rw [← hosc]
          exact (osc.e : X →L[ℝ] H).le_opNorm _
        have him_le : ‖(useq (n + r)).im - (useq (n + s)).im‖ ≤
            ‖(osc.e : X →L[ℝ] H)‖ * ‖(Cn (n + r) - Cn (n + s)) x₀‖ := by
          rw [hCx0]
          have hosc : osc.e (eVH.symm ((useq (n + r)).im - (useq (n + s)).im)).1 =
              ((useq (n + r)).im - (useq (n + s)).im).1 :=
            osc.e.apply_symm_apply _
          change ‖((useq (n + r)).im - (useq (n + s)).im).1‖ ≤ _
          rw [← hosc]
          exact (osc.e : X →L[ℝ] H).le_opNorm _
        nlinarith [norm_nonneg ((Bn (n + r) - Bn (n + s)) x₀),
          norm_nonneg ((Cn (n + r) - Cn (n + s)) x₀)]
      have hB_lim : Tendsto (fun n => ‖(Bn (n + r) - Bn (n + s)) x₀‖) (𝒰 : Filter ℕ)
          (𝓝 ‖(Br r - Br s) x₀U‖) := by
        have hsub : Br r - Br s = ultraCLM (𝒰 := 𝒰) (fun n => Bn (n + r) - Bn (n + s))
            ⟨2 * M_op, by positivity, fun n =>
              (norm_sub_le _ _).trans (by linarith [hBn_le (n + r), hBn_le (n + s)])⟩ := by
          simp only [Br, ← ultraCLM_sub]
        rw [hsub]
        exact tendsto_norm_mk (𝒰 := 𝒰) _
      have hC_lim : Tendsto (fun n => ‖(Cn (n + r) - Cn (n + s)) x₀‖) (𝒰 : Filter ℕ)
          (𝓝 ‖(Cr r - Cr s) x₀U‖) := by
        have hsub : Cr r - Cr s = ultraCLM (𝒰 := 𝒰) (fun n => Cn (n + r) - Cn (n + s))
            ⟨2 * M_op, by positivity, fun n =>
              (norm_sub_le _ _).trans (by linarith [hCn_le (n + r), hCn_le (n + s)])⟩ := by
          simp only [Cr, ← ultraCLM_sub]
        rw [hsub]
        exact tendsto_norm_mk (𝒰 := 𝒰) _
      have hge1 : 1 ≤ (‖(osc.e : X →L[ℝ] H)‖ + 1) * (‖(Br r - Br s) x₀U‖ + ‖(Cr r - Cr s) x₀U‖) :=
        ge_of_tendsto ((hB_lim.add hC_lim).const_mul (‖(osc.e : X →L[ℝ] H)‖ + 1))
          (Eventually.of_forall h1)
      have hB_op : ‖(Br r - Br s) x₀U‖ ≤ ‖zr r - zr s‖ := by
        have h1 : ‖(Br r - Br s) x₀U‖ ≤ ‖Br r - Br s‖ := by
          simpa [hx₀U1] using (Br r - Br s).le_opNorm x₀U
        exact h1.trans (TaylorC.norm_re_le ((zr r - zr s : Elam ω) : TaylorC gUL))
      have hC_op : ‖(Cr r - Cr s) x₀U‖ ≤ ‖zr r - zr s‖ := by
        have h1 : ‖(Cr r - Cr s) x₀U‖ ≤ ‖Cr r - Cr s‖ := by
          simpa [hx₀U1] using (Cr r - Cr s).le_opNorm x₀U
        exact h1.trans (TaylorC.norm_im_le ((zr r - zr s : Elam ω) : TaylorC gUL))
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (osc.e : X →L[ℝ] H)]
    exact not_finite_of_separated_seq zr (by positivity) hzr_bdd hzr_sep hfinR
  -- Fact B: `kerAd` is finite-dimensional over `ℝ`.
  have hK0_f : ∀ y : X, osc.f (K₀ y) = 0 := fun y => by
    have hy : y = osc.f y • x₀ + (y - osc.f y • x₀) := by abel
    rw [hy, map_add, map_smul, hK₀_mem.2, smul_zero, zero_add]
    exact osc.hK_inv K₀ (hg_skew K₀ hK₀_mem.1) hK₀_mem.2 _ (by simp [osc.hfx])
  have hkerAd_fin : Module.Finite ℝ kerAd := by
    obtain ⟨F₀, hF₀_fin, hkerK0U_le⟩ := a15_one_dim_kerK0U_subspace hx₀ osc hK₀_mem.2 hK0_f eVH
      (fun _ => rfl) K0V (fun _ => rfl) hK0V_skew hε₀_pos P₀ hP₀_proj hP₀_comm hP₀_ge hP₀_fin 𝒰
    have : Module.Finite ℝ F₀ := hF₀_fin
    -- `ev0 : kerAd →ₗ[ℝ] F₀.map (diagEmbed X 𝒰)` has finite-dim kernel `⊆ isotropySet gU x₀U` and finite-dim codomain!
    let ev0 : kerAd →ₗ[ℝ] F₀.map (diagEmbed X 𝒰).toLinearMap :=
      { toFun := fun T => ⟨T.1.1 x₀U, hkerK0U_le (T.1.1 x₀U) (by
          have h0 : (K₀U * T.1.1 - T.1.1 * K₀U) x₀U = 0 := by
            change opBracket K₀U T.1.1 x₀U = 0; rw [T.2]; rfl
          have hKx0 : K₀U x₀U = 0 := by
            rw [← BanachUltrapower.mk_zero, show x₀U = BanachUltrapower.mk ⟨fun _ => x₀, 1, zero_le_one, fun _ => hx₀.le⟩ from rfl]
            rw [ultraCLM_mk, mk_eq_iff]
            exact tendsto_const_nhds.congr fun _ => by change 0 = ‖K₀ x₀ - 0‖; simp [hK₀_mem.2]
          simpa [hKx0] using h0)⟩
        map_add' := fun A B => Subtype.ext (by change (A.1.1 + B.1.1) x₀U = A.1.1 x₀U + B.1.1 x₀U; rfl)
        map_smul' := fun c A => Subtype.ext (by change (c • A.1.1) x₀U = c • A.1.1 x₀U; rfl) }
    have : Module.Finite ℝ (F₀.map (diagEmbed X 𝒰).toLinearMap) :=
      finite_submodule_map (diagEmbed X 𝒰).toLinearMap F₀
    have : Module.Finite ℝ (LinearMap.range ev0) := inferInstance
    have hquot_fin : Module.Finite ℝ (kerAd ⧸ LinearMap.ker ev0) :=
      Module.Finite.equiv ev0.quotKerEquivRange.symm
    have hker_fin : Module.Finite ℝ (LinearMap.ker ev0) := by
      have := hKU_fin
      let emb : LinearMap.ker ev0 →ₗ[ℝ]
          lieSubmodule (isotropySet gU x₀U) (isNormClosedLieSubalgebra_isotropySet hgU_lie) :=
        { toFun := fun T => ⟨T.1.1.1, ⟨T.1.1.2, congrArg Subtype.val T.2⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact Module.Finite.of_injective emb fun a b h => by
        have hval : (emb a).1 = (emb b).1 := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext (Subtype.ext hval))
    exact Module.Finite.of_submodule_quotient (LinearMap.ker ev0)
  -- Fact C: `Elam (2 * ω)` is finite-dimensional over `ℝ`.
  have hE2ω_fin : Module.Finite ℝ (Elam (2 * ω)) := by
    obtain ⟨F₂, hF₂_fin, hE2ω_sub⟩ := a15_one_dim_E2ω_subspace hx₀ osc hK₀_mem.2 hK0_f eVH
      (fun _ => rfl) K0V (fun _ => rfl) PH hH₀_adj hPH_proj hPH_comm hPH_le hPH_ge
      hω_pos hgt_ω_fin hlt_neg_ω_fin 𝒰
    have : Module.Finite ℝ F₂ := hF₂_fin
    have hE2ω_ev : ∀ z : Elam (2 * ω),
        z.1.re.1 x₀U ∈ F₂.map (diagEmbed X 𝒰).toLinearMap ∧
        z.1.im.1 x₀U ∈ F₂.map (diagEmbed X 𝒰).toLinearMap := fun z =>
      hE2ω_sub z.1.re.1 z.1.im.1 z.2.1 z.2.2
    let ev2 : Elam (2 * ω) →ₗ[ℝ]
        (↥(F₂.map (diagEmbed X 𝒰).toLinearMap) × ↥(F₂.map (diagEmbed X 𝒰).toLinearMap)) :=
      { toFun := fun z => (⟨z.1.re.1 x₀U, (hE2ω_ev z).1⟩, ⟨z.1.im.1 x₀U, (hE2ω_ev z).2⟩)
        map_add' := fun a b => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
        map_smul' := fun c a => Prod.ext
          (Subtype.ext (by change (c • a.1.re.1 - (0 : ℝ) • a.1.im.1) x₀U = c • a.1.re.1 x₀U; simp))
          (Subtype.ext (by change ((0 : ℝ) • a.1.re.1 + c • a.1.im.1) x₀U = c • a.1.im.1 x₀U; simp)) }
    have : Module.Finite ℝ (F₂.map (diagEmbed X 𝒰).toLinearMap) :=
      finite_submodule_map (diagEmbed X 𝒰).toLinearMap F₂
    have : Module.Finite ℝ (LinearMap.range ev2) := inferInstance
    have hquot2 : Module.Finite ℝ (Elam (2 * ω) ⧸ LinearMap.ker ev2) :=
      Module.Finite.equiv ev2.quotKerEquivRange.symm
    have hker2 : Module.Finite ℝ (LinearMap.ker ev2) := by
      have := hKU_fin
      let emb : LinearMap.ker ev2 →ₗ[ℝ]
          (lieSubmodule (isotropySet gU x₀U) (isNormClosedLieSubalgebra_isotropySet hgU_lie) ×
            lieSubmodule (isotropySet gU x₀U) (isNormClosedLieSubalgebra_isotropySet hgU_lie)) :=
        { toFun := fun z =>
            (⟨z.1.1.re.1, ⟨z.1.1.re.2, congrArg Subtype.val (congrArg Prod.fst z.2)⟩⟩,
             ⟨z.1.1.im.1, ⟨z.1.1.im.2, congrArg Subtype.val (congrArg Prod.snd z.2)⟩⟩)
          map_add' := fun _ _ => rfl
          map_smul' := fun c z => Prod.ext
            (Subtype.ext (by change c • z.1.1.re.1 - (0 : ℝ) • z.1.1.im.1 = c • z.1.1.re.1; simp))
            (Subtype.ext (by change (0 : ℝ) • z.1.1.re.1 + c • z.1.1.im.1 = c • z.1.1.im.1; simp)) }
      refine Module.Finite.of_injective emb fun a b h => ?_
      have h1 : (emb a).1.1 = (emb b).1.1 := congrArg (fun p => p.1.1) h
      have h2 : (emb a).2.1 = (emb b).2.1 := congrArg (fun p => p.2.1) h
      apply Subtype.ext; apply Subtype.ext; apply TaylorC.ext
      · exact Subtype.ext h1
      · exact Subtype.ext h2
    exact Module.Finite.of_submodule_quotient (LinearMap.ker ev2)
  -- Fact D: Extract 3 commuting `ℝ`-linearly independent elements `B₁, B₂, B₃ ∈ gU`.
  have : Module.Finite ℝ kerAd := hkerAd_fin
  have : Module.Finite ℝ (Elam (2 * ω)) := hE2ω_fin
  have hjacobi : ∀ A B C : XU →L[ℝ] XU,
      opBracket A (opBracket B C) = opBracket (opBracket A B) C + opBracket B (opBracket A C) := by
    intro A B C; ext y; simp only [opBracket, sub_apply, add_apply, mul_apply_eq_comp,
      map_sub]; abel
  let pairMap (z : Elam ω) : Elam ω →ₗ[ℝ] (Elam (2 * ω) × kerAd) :=
    { toFun := fun w =>
        (⟨⟨⟨opBracket z.1.re.1 w.1.re.1 - opBracket z.1.im.1 w.1.im.1,
              by
                rw [sub_eq_add_neg]
                exact hgU_lie.2.2.1 _ (hgU_lie.2.2.2.2 _ z.1.re.2 _ w.1.re.2) _
                  (by simpa [neg_smul] using hgU_lie.2.2.2.1 (-1) _ (hgU_lie.2.2.2.2 _ z.1.im.2 _ w.1.im.2))⟩,
            ⟨opBracket z.1.re.1 w.1.im.1 + opBracket z.1.im.1 w.1.re.1,
              hgU_lie.2.2.1 _ (hgU_lie.2.2.2.2 _ z.1.re.2 _ w.1.im.2) _
                (hgU_lie.2.2.2.2 _ z.1.im.2 _ w.1.re.2)⟩⟩,
          by
            refine ⟨?_, ?_⟩
            · change opBracket K₀U (opBracket z.1.re.1 w.1.re.1 - opBracket z.1.im.1 w.1.im.1) =
                (-(2 * ω)) • (opBracket z.1.re.1 w.1.im.1 + opBracket z.1.im.1 w.1.re.1)
              have hsub : opBracket K₀U (opBracket z.1.re.1 w.1.re.1 - opBracket z.1.im.1 w.1.im.1) =
                  opBracket K₀U (opBracket z.1.re.1 w.1.re.1) - opBracket K₀U (opBracket z.1.im.1 w.1.im.1) := by
                ext y; simp [opBracket, map_sub]; abel
              rw [hsub, hjacobi K₀U z.1.re.1 w.1.re.1, hjacobi K₀U z.1.im.1 w.1.im.1,
                z.2.1, w.2.1, z.2.2, w.2.2]
              ext y; simp only [opBracket, sub_apply, add_apply, smul_apply, neg_apply,
                mul_apply_eq_comp, map_smul, map_neg, smul_sub, smul_add, neg_smul]; module
            · change opBracket K₀U (opBracket z.1.re.1 w.1.im.1 + opBracket z.1.im.1 w.1.re.1) =
                (2 * ω) • (opBracket z.1.re.1 w.1.re.1 - opBracket z.1.im.1 w.1.im.1)
              have hadd : opBracket K₀U (opBracket z.1.re.1 w.1.im.1 + opBracket z.1.im.1 w.1.re.1) =
                  opBracket K₀U (opBracket z.1.re.1 w.1.im.1) + opBracket K₀U (opBracket z.1.im.1 w.1.re.1) := by
                ext y; simp [opBracket, map_add]; abel
              rw [hadd, hjacobi K₀U z.1.re.1 w.1.im.1, hjacobi K₀U z.1.im.1 w.1.re.1,
                z.2.1, w.2.1, z.2.2, w.2.2]
              ext y; simp only [opBracket, sub_apply, add_apply, smul_apply, neg_apply,
                mul_apply_eq_comp, map_smul, map_neg, smul_sub, neg_smul]; module⟩,
         ⟨⟨opBracket z.1.re.1 w.1.re.1 + opBracket z.1.im.1 w.1.im.1,
            hgU_lie.2.2.1 _ (hgU_lie.2.2.2.2 _ z.1.re.2 _ w.1.re.2) _
              (hgU_lie.2.2.2.2 _ z.1.im.2 _ w.1.im.2)⟩,
          by
            change opBracket K₀U (opBracket z.1.re.1 w.1.re.1 + opBracket z.1.im.1 w.1.im.1) = 0
            have hadd : opBracket K₀U (opBracket z.1.re.1 w.1.re.1 + opBracket z.1.im.1 w.1.im.1) =
                opBracket K₀U (opBracket z.1.re.1 w.1.re.1) + opBracket K₀U (opBracket z.1.im.1 w.1.im.1) := by
              ext y; simp [opBracket, map_add]; abel
            rw [hadd, hjacobi K₀U z.1.re.1 w.1.re.1, hjacobi K₀U z.1.im.1 w.1.im.1,
              z.2.1, w.2.1, z.2.2, w.2.2]
            ext y; simp only [opBracket, sub_apply, add_apply, smul_apply, neg_apply, zero_apply,
              mul_apply_eq_comp, map_smul, map_neg, neg_smul]; module⟩)
      map_add' := fun a b => Prod.ext
        (Subtype.ext (TaylorC.ext
          (Subtype.ext (by
            ext y
            change (opBracket z.1.re.1 (a.1.re.1 + b.1.re.1) - opBracket z.1.im.1 (a.1.im.1 + b.1.im.1)) y =
              ((opBracket z.1.re.1 a.1.re.1 - opBracket z.1.im.1 a.1.im.1) +
                (opBracket z.1.re.1 b.1.re.1 - opBracket z.1.im.1 b.1.im.1)) y
            simp [opBracket, map_add]; abel))
          (Subtype.ext (by
            ext y
            change (opBracket z.1.re.1 (a.1.im.1 + b.1.im.1) + opBracket z.1.im.1 (a.1.re.1 + b.1.re.1)) y =
              ((opBracket z.1.re.1 a.1.im.1 + opBracket z.1.im.1 a.1.re.1) +
                (opBracket z.1.re.1 b.1.im.1 + opBracket z.1.im.1 b.1.re.1)) y
            simp [opBracket, map_add]; abel))))
        (Subtype.ext (Subtype.ext (by
          ext y
          change (opBracket z.1.re.1 (a.1.re.1 + b.1.re.1) + opBracket z.1.im.1 (a.1.im.1 + b.1.im.1)) y =
            ((opBracket z.1.re.1 a.1.re.1 + opBracket z.1.im.1 a.1.im.1) +
              (opBracket z.1.re.1 b.1.re.1 + opBracket z.1.im.1 b.1.im.1)) y
          simp [opBracket, map_add]; abel)))
      map_smul' := fun c a => Prod.ext
        (Subtype.ext (TaylorC.ext
          (Subtype.ext (by
            ext y
            change (opBracket z.1.re.1 (c • a.1.re.1 - (0 : ℝ) • a.1.im.1) -
              opBracket z.1.im.1 ((0 : ℝ) • a.1.re.1 + c • a.1.im.1)) y =
              (c • (opBracket z.1.re.1 a.1.re.1 - opBracket z.1.im.1 a.1.im.1) -
                (0 : ℝ) • (opBracket z.1.re.1 a.1.im.1 + opBracket z.1.im.1 a.1.re.1)) y
            simp [opBracket, smul_sub]))
          (Subtype.ext (by
            ext y
            change (opBracket z.1.re.1 ((0 : ℝ) • a.1.re.1 + c • a.1.im.1) +
              opBracket z.1.im.1 (c • a.1.re.1 - (0 : ℝ) • a.1.im.1)) y =
              ((0 : ℝ) • (opBracket z.1.re.1 a.1.re.1 - opBracket z.1.im.1 a.1.im.1) +
                c • (opBracket z.1.re.1 a.1.im.1 + opBracket z.1.im.1 a.1.re.1)) y
            simp [opBracket, smul_add, smul_sub]))))
        (Subtype.ext (Subtype.ext (by
          ext y
          change (opBracket z.1.re.1 (c • a.1.re.1 - (0 : ℝ) • a.1.im.1) +
            opBracket z.1.im.1 ((0 : ℝ) • a.1.re.1 + c • a.1.im.1)) y =
            c • (opBracket z.1.re.1 a.1.re.1 + opBracket z.1.im.1 a.1.im.1) y
          simp [opBracket, smul_add, smul_sub]))) }
  have hcomm_of_pair : ∀ z w : Elam ω, pairMap z w = 0 → opBracket z.1.re.1 w.1.re.1 = 0 := by
    intro z w h0
    have hsub : opBracket z.1.re.1 w.1.re.1 - opBracket z.1.im.1 w.1.im.1 = 0 :=
      congrArg Subtype.val (congrArg TaylorC.re (congrArg Subtype.val (congrArg Prod.fst h0)))
    have hadd : opBracket z.1.re.1 w.1.re.1 + opBracket z.1.im.1 w.1.im.1 = 0 :=
      congrArg Subtype.val (congrArg Subtype.val (congrArg Prod.snd h0))
    have h2 : (2 : ℝ) • opBracket z.1.re.1 w.1.re.1 = 0 := by
      have : (2 : ℝ) • opBracket z.1.re.1 w.1.re.1 =
          (opBracket z.1.re.1 w.1.re.1 - opBracket z.1.im.1 w.1.im.1) +
            (opBracket z.1.re.1 w.1.re.1 + opBracket z.1.im.1 w.1.im.1) := by
        rw [two_smul]; abel
      rw [this, hsub, hadd, add_zero]
    exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
  obtain ⟨z₁, -, hz₁_ne⟩ := exists_not_mem_span_ker_realLinear hEω_inf
    (0 : Elam ω →ₗ[ℝ] ℝ) (⊥ : Submodule ℂ (Elam ω))
  have hz₁0 : z₁ ≠ 0 := fun h => hz₁_ne (by simp [h])
  have : Module.Finite ℂ (Submodule.span ℂ ({z₁} : Set (Elam ω))) := Module.Finite.span_singleton ℂ z₁
  obtain ⟨z₂, hz₂_ker, hz₂_ns⟩ := exists_not_mem_span_ker_realLinear hEω_inf
    (pairMap z₁) (Submodule.span ℂ ({z₁} : Set (Elam ω)))
  have : Module.Finite ℂ (Submodule.span ℂ ({z₁, z₂} : Set (Elam ω))) :=
    Module.Finite.span_of_finite ℂ (Set.toFinite _)
  obtain ⟨z₃, hz₃_ker, hz₃_ns⟩ := exists_not_mem_span_ker_realLinear hEω_inf
    ((pairMap z₁).prod (pairMap z₂)) (Submodule.span ℂ ({z₁, z₂} : Set (Elam ω)))
  let Bs : Fin 3 → (XU →L[ℝ] XU) := fun i =>
    match i.1 with
    | 0 => z₁.1.re.1
    | 1 => z₂.1.re.1
    | _ => z₃.1.re.1
  have hBs_mem : ∀ i : Fin 3, Bs i ∈ gU := fun ⟨i, _⟩ =>
    match i with
    | 0 => z₁.1.re.2
    | 1 => z₂.1.re.2
    | _ + 2 => z₃.1.re.2
  have hBs_comm : ∀ i j : Fin 3, opBracket (Bs i) (Bs j) = 0 := by
    have h12 : opBracket z₁.1.re.1 z₂.1.re.1 = 0 := hcomm_of_pair z₁ z₂ hz₂_ker
    have h13 : opBracket z₁.1.re.1 z₃.1.re.1 = 0 := hcomm_of_pair z₁ z₃ (congrArg Prod.fst hz₃_ker)
    have h23 : opBracket z₂.1.re.1 z₃.1.re.1 = 0 := hcomm_of_pair z₂ z₃ (congrArg Prod.snd hz₃_ker)
    have hanti : ∀ A B : XU →L[ℝ] XU, opBracket A B = 0 → opBracket B A = 0 := fun A B h => by
      have : opBracket B A = -opBracket A B := by simp [opBracket]
      rw [this, h, neg_zero]
    have hself : ∀ A : XU →L[ℝ] XU, opBracket A A = 0 := fun A => sub_self _
    intro ⟨i, _⟩ ⟨j, _⟩
    match i, j with
    | 0, 0 => exact hself _
    | 0, 1 => exact h12
    | 0, _ + 2 => exact h13
    | 1, 0 => exact hanti _ _ h12
    | 1, 1 => exact hself _
    | 1, _ + 2 => exact h23
    | _ + 2, 0 => exact hanti _ _ h13
    | _ + 2, 1 => exact hanti _ _ h23
    | _ + 2, _ + 2 => exact hself _
  have hBs_li : LinearIndependent ℝ Bs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hC0 : c 0 • z₁.1.im.1 + c 1 • z₂.1.im.1 + c 2 • z₃.1.im.1 = 0 := by
      have hbr : opBracket K₀U (∑ i : Fin 3, c i • Bs i) = 0 := by rw [hc]; simp [opBracket]
      have hcalc : opBracket K₀U (∑ i : Fin 3, c i • Bs i) =
          (-ω) • (c 0 • z₁.1.im.1 + c 1 • z₂.1.im.1 + c 2 • z₃.1.im.1) := by
        rw [Fin.sum_univ_three]
        change opBracket K₀U (c 0 • z₁.1.re.1 + c 1 • z₂.1.re.1 + c 2 • z₃.1.re.1) = _
        have hlin : ∀ (a₁ a₂ a₃ : ℝ) (A₁ A₂ A₃ : XU →L[ℝ] XU),
            opBracket K₀U (a₁ • A₁ + a₂ • A₂ + a₃ • A₃) =
              a₁ • opBracket K₀U A₁ + a₂ • opBracket K₀U A₂ + a₃ • opBracket K₀U A₃ := by
          intro a₁ a₂ a₃ A₁ A₂ A₃; ext y; simp [opBracket, map_add, map_smul, smul_sub]; abel
        rw [hlin, z₁.2.1, z₂.2.1, z₃.2.1]
        simp only [smul_add, smul_smul]; module
      rw [hcalc] at hbr
      exact (smul_eq_zero.1 hbr).resolve_left (neg_ne_zero.2 hω_pos.ne')
    have hZ0 : ((c 0 : ℂ) • z₁ + (c 1 : ℂ) • z₂ + (c 2 : ℂ) • z₃ : Elam ω) = 0 := by
      apply Subtype.ext; apply TaylorC.ext
      · apply Subtype.ext
        change ((c 0 : ℂ).re • z₁.1.re.1 - (c 0 : ℂ).im • z₁.1.im.1) +
            ((c 1 : ℂ).re • z₂.1.re.1 - (c 1 : ℂ).im • z₂.1.im.1) +
            ((c 2 : ℂ).re • z₃.1.re.1 - (c 2 : ℂ).im • z₃.1.im.1) = 0
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
        rw [Fin.sum_univ_three] at hc; exact hc
      · apply Subtype.ext
        change ((c 0 : ℂ).im • z₁.1.re.1 + (c 0 : ℂ).re • z₁.1.im.1) +
            ((c 1 : ℂ).im • z₂.1.re.1 + (c 1 : ℂ).re • z₂.1.im.1) +
            ((c 2 : ℂ).im • z₃.1.re.1 + (c 2 : ℂ).re • z₃.1.im.1) = 0
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add]
        exact hC0
    exact complex_linind_of_not_mem_span hz₁0 hz₂_ns hz₃_ns hZ0
  exact a15_kill_three_commuting hInf hdim1 hUS hΛ₀ hg_lie hg_skew hg_uit hx₀ hKdim1 osc
    𝒰 h𝒰_le hgU_lie hgU_skew hgU_uit hKU_fin hKU_rank Bs hBs_mem hBs_comm hBs_li
    hUC hLTAnalytic hLumer hBCH hSpecProj hDixmier

/-- Construct `IsotropyOscData` at a unit vector `x₀` of a complete uniformly convex `Λ`-LT space. -/
theorem exists_isotropyOscData [UniformConvexSpace X] {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive X Λ) (hLTAnalytic : LTNormAnalytic.{u})
    {x₀ : X} (hx₀ : ‖x₀‖ = 1) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      Nonempty (IsotropyOscData X H x₀) := by
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  have hF : ContDiffOn ℝ ⊤ (halfSq X) {y : X | y ≠ 0} := contDiffOn_halfSq hΛ hLT hLTAnalytic
  obtain ⟨O⟩ := exists_oscData hΛ hLT hF hx₀
  obtain ⟨J, hJ, -⟩ := lt_exists_J hLT
  have hd1_eq : d1F X x₀ = J x₀ := by
    rw [d1F_eq_norm_smul_J hLT hJ hx₀0, hx₀, inv_one, one_smul, one_smul]
  refine ⟨O.HE, O.instNE, O.instIPE, O.instCE, ⟨{
    e := O.eX
    f := d1F X x₀
    hf1 := by rw [hd1_eq]; exact (hJ x₀ hx₀).1
    hfx := by rw [hd1_eq]; exact (hJ x₀ hx₀).2
    hK_inv := fun K hK hKx y _ => by
      have h := d2F_skew hLT hF hK hx₀0 y
      rw [hKx, map_zero, zero_add] at h
      exact h
    hK_skew := fun K hK hKx u v => by
      rw [O.inner_eX, O.inner_eX]
      have h := d3F_skew hLT hF hK hx₀0 u v
      rw [hKx, map_zero, zero_add] at h
      rw [d2F_symm hF hx₀0 (K u) v]
      linarith }⟩⟩

set_option maxHeartbeats 1000000 in
/-- **Proposition A1.5(2) (infinite-dimensional isotropy):** If `X` is an infinite-dimensional
uniformly smooth real Banach space and `g ⊆ Z(X)` is a norm-closed real Lie subalgebra acting
`Λ₀`-uniformly infinitesimally transitively on `S_X` (`1 ≤ Λ₀`), then for every unit vector `x₀`,
the isotropy subalgebra `k_{x₀}(g) = {K ∈ g | K x₀ = 0}` is infinite-dimensional. -/
theorem isotropy_infinite_dim
    (hInf : ¬ Module.Finite ℝ X)
    (hUS : IsUniformlySmooth X)
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀)
    {g : Set (X →L[ℝ] X)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_uit : IsUniformInfTransitive g Λ₀)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1)
    (hL6 : BoundedBelowDimStatement.{u})
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hDixmier : DixmierAbelianUnitarization.{u})
    (hLorch : LorchReflexiveMeanErgodic.{u})
    (hPW : PeterWeylSU2CasimirDensity.{u}) :
    ¬ Module.Finite ℝ (lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)) := by
  let P : ℕ → Prop := fun d =>
    ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
      ¬ Module.Finite ℝ Y → IsUniformlySmooth Y →
      ∀ {Λ : ℝ}, 1 ≤ Λ →
      ∀ {h : Set (Y →L[ℝ] Y)} (hh_lie : IsNormClosedLieSubalgebra h),
        (∀ S ∈ h, IsExpSkewHermitian S) → IsUniformInfTransitive h Λ →
        ∀ {y₀ : Y}, ‖y₀‖ = 1 →
        ∀ (_hfin : Module.Finite ℝ (lieSubmodule (isotropySet h y₀)
          (isNormClosedLieSubalgebra_isotropySet hh_lie))),
        Module.finrank ℝ (lieSubmodule (isotropySet h y₀)
          (isNormClosedLieSubalgebra_isotropySet hh_lie)) = d → False
  have hP : ∀ d : ℕ, P d := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d ih Y _ _ _ hInfY hUSY Λ hΛ h hh_lie hh_skew hh_uit y₀ hy₀ hKfin hKdim
    have hdimY : 1 < Module.rank ℝ Y := by
      by_contra hle; push Not at hle
      exact hInfY (Module.finite_of_rank_eq_nat (n := if Module.rank ℝ Y = 0 then 0 else 1) (by
        rcases eq_or_lt_of_le (zero_le (a := Module.rank ℝ Y)) with h0 | hpos
        · have h0' : Module.rank ℝ Y = 0 := h0.symm; simp [h0']
        · simp [le_antisymm hle (Cardinal.one_le_iff_pos.2 hpos)]))
    obtain ⟨Λ', hΛ', hLTY⟩ := isLipschitzTransitive_of_uit hdimY hUSY hΛ hh_lie hh_skew hh_uit hBCH
    have : UniformConvexSpace Y := uniformConvexSpace_of_lt hΛ' hLTY hUC
    -- Step 0: Conjugation equivalence of isotropy subalgebras at any two unit vectors.
    have hiso_equiv : ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
        1 < Module.rank ℝ Z → IsUniformlySmooth Z →
        ∀ {hZ : Set (Z →L[ℝ] Z)} (hhZ_lie : IsNormClosedLieSubalgebra hZ)
          (hhZ_skew : ∀ S ∈ hZ, IsExpSkewHermitian S),
          IsUniformInfTransitive hZ Λ →
          ∀ {a b : Z}, ‖a‖ = 1 → ‖b‖ = 1 →
          Nonempty (lieSubmodule (isotropySet hZ a) (isNormClosedLieSubalgebra_isotropySet hhZ_lie) ≃ₗ[ℝ]
            lieSubmodule (isotropySet hZ b) (isNormClosedLieSubalgebra_isotropySet hhZ_lie)) := by
      intro Z _ _ _ hdimZ hUSZ hZ hhZ_lie hhZ_skew hhZ_uit a b ha hb
      obtain ⟨T, hT_exp, hTab⟩ := expGroup_transitive hdimZ hUSZ hΛ hhZ_lie hhZ_skew hhZ_uit hBCH a b ha hb
      exact ⟨{
        toFun := fun K =>
          ⟨(T : Z →L[ℝ] Z) * K.1 * (T.symm : Z →L[ℝ] Z),
            ⟨expGroup_conj_mem hhZ_lie hhZ_skew hT_exp K.2.1, by
              change T (K.1 (T.symm b)) = 0
              have hTa : T.symm b = a := by rw [← hTab, T.symm_apply_apply]
              have hKa : K.1 a = 0 := K.2.2
              rw [hTa, hKa, map_zero]⟩⟩
        invFun := fun K =>
          ⟨(T.symm : Z →L[ℝ] Z) * K.1 * (T : Z →L[ℝ] Z),
            ⟨expGroup_conj_mem hhZ_lie hhZ_skew ((expGroup hZ hhZ_skew).inv_mem hT_exp) K.2.1, by
              change T.symm (K.1 (T a)) = 0
              have hKb : K.1 b = 0 := K.2.2
              rw [hTab, hKb, map_zero]⟩⟩
        left_inv := fun K => Subtype.ext (by ext z; change T.symm (T (K.1 (T.symm (T z)))) = K.1 z; simp)
        right_inv := fun K => Subtype.ext (by ext z; change T (T.symm (K.1 (T (T.symm z)))) = K.1 z; simp)
        map_add' := fun A B => Subtype.ext (by ext z; simp [map_add])
        map_smul' := fun c A => Subtype.ext (by ext z; simp) }⟩
    -- Step 1: Rule out `d = 0` via `hL6`.
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      have hd_eq0 : d = 0 := by omega
      have hbdd : ∃ c : ℝ, 0 < c ∧ ∀ S ∈ h, ∀ y : Y, c * ‖S‖ * ‖y‖ ≤ ‖S y‖ := by
        by_contra hno; push Not at hno
        have hex : ∀ n : ℕ, ∃ S ∈ h, ∃ y : Y, ‖S‖ = 1 ∧ ‖y‖ = 1 ∧ ‖S y‖ < 1 / ((n : ℝ) + 1) := by
          intro n
          obtain ⟨S, hSh, y, hlt⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
          have hS0 : S ≠ 0 := by rintro rfl; simp at hlt
          have hy0 : y ≠ 0 := by rintro rfl; simp at hlt
          have hSp : 0 < ‖S‖ := norm_pos_iff.2 hS0
          have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
          refine ⟨‖S‖⁻¹ • S, hh_lie.2.2.2.1 _ S hSh, ‖y‖⁻¹ • y,
            by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hSp, inv_mul_cancel₀ hSp.ne'],
            by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hyp, inv_mul_cancel₀ hyp.ne'], ?_⟩
          change ‖‖S‖⁻¹ • S (‖y‖⁻¹ • y)‖ < 1 / ((n : ℝ) + 1)
          rw [map_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_inv, abs_inv, abs_of_pos hSp, abs_of_pos hyp]
          have : ‖S‖⁻¹ * (‖y‖⁻¹ * ‖S y‖) = ‖S y‖ / (‖S‖ * ‖y‖) := by ring
          rw [this, div_lt_iff₀ (mul_pos hSp hyp)]; linarith
        choose Sn hSnh yn hSn1 hyn1 hSnyn using hex
        let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
        obtain ⟨hhU_lie, hhU_skew, hhU_uit, -, hKU_fin, hKU_rank, -⟩ :=
          ultrapower_uit_isotropy_data hInfY hUSY hΛ hh_lie hh_skew hh_uit hy₀ hKfin 𝒰
            hUC hLTAnalytic hLumer hBCH
        let hU := closure (ultraSet (𝒰 := 𝒰) h)
        let K := ultraCLM (𝒰 := 𝒰) Sn ⟨1, zero_le_one, fun n => (hSn1 n).le⟩
        let a : BanachUltrapower Y 𝒰 := BanachUltrapower.mk ⟨yn, 1, zero_le_one, fun n => (hyn1 n).le⟩
        have hK1 : ‖K‖ = 1 := by
          have ht := tendsto_norm_ultraCLM (𝒰 := 𝒰) Sn ⟨1, zero_le_one, fun n => (hSn1 n).le⟩
          have : (fun n => ‖Sn n‖) = fun _ => (1 : ℝ) := funext hSn1
          rw [this] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
        have ha1 : ‖a‖ = 1 := by
          have ht := tendsto_norm_mk (𝒰 := 𝒰) ⟨yn, 1, zero_le_one, fun n => (hyn1 n).le⟩
          have : (fun n => ‖yn n‖) = fun _ => (1 : ℝ) := funext hyn1
          rw [this] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
        have hKa : K a = 0 := by
          rw [ultraCLM_mk, ← BanachUltrapower.mk_zero, mk_eq_iff]
          refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
            (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hyperfilter_le_atTop)
          change ‖Sn n (yn n) - 0‖ ≤ 1 / ((n : ℝ) + 1); rw [sub_zero]; exact (hSnyn n).le
        have hdimYU : 1 < Module.rank ℝ (BanachUltrapower Y 𝒰) :=
          lt_of_lt_of_le hdimY (LinearMap.rank_le_of_injective _ (diagEmbed Y 𝒰).injective)
        obtain ⟨eU⟩ := hiso_equiv (BanachUltrapower Y 𝒰) hdimYU (isUniformlySmooth_ultrapower hUSY)
          hhU_lie hhU_skew hhU_uit (by rw [(diagEmbed Y 𝒰).norm_map]; exact hy₀) ha1
        have := hKU_fin
        have : Module.Finite ℝ (lieSubmodule (isotropySet hU a) (isNormClosedLieSubalgebra_isotropySet hhU_lie)) :=
          Module.Finite.equiv eU
        have hrank0 : Module.finrank ℝ (lieSubmodule (isotropySet hU a)
            (isNormClosedLieSubalgebra_isotropySet hhU_lie)) = 0 := by
          rw [← eU.finrank_eq, hKU_rank, hKdim, hd_eq0]
        have hsub0 : Subsingleton (lieSubmodule (isotropySet hU a)
            (isNormClosedLieSubalgebra_isotropySet hhU_lie)) :=
          Module.finrank_zero_iff.1 hrank0
        have hK0 : K = 0 := congrArg Subtype.val
          (@Subsingleton.elim _ hsub0 ⟨K, ⟨subset_closure ⟨Sn, ⟨1, zero_le_one, fun n => (hSn1 n).le⟩, hSnh, rfl⟩, hKa⟩⟩ 0)
        rw [hK0, norm_zero] at hK1; norm_num at hK1
      obtain ⟨f₀, hf₀1, hf₀y⟩ := exists_dual_vector ℝ y₀ (by rw [hy₀]; norm_num)
      have hf₀y1 : f₀ y₀ = 1 := by rw [hf₀y, hy₀]; rfl
      have hker_inf : ¬ Module.Finite ℝ (LinearMap.ker (f₀ : Y →ₗ[ℝ] ℝ)) := by
        intro hfin; apply hInfY
        let sp : (ℝ × LinearMap.ker (f₀ : Y →ₗ[ℝ] ℝ)) →ₗ[ℝ] Y :=
          { toFun := fun p => p.1 • y₀ + p.2.1
            map_add' := fun a b => by simp [add_smul]; abel
            map_smul' := fun c a => by simp [smul_add, smul_smul] }
        refine Module.Finite.of_surjective sp fun y =>
          ⟨(f₀ y, ⟨y - f₀ y • y₀, by change f₀ (y - f₀ y • y₀) = 0; simp [hf₀y1]⟩), by simp [sp]⟩
      have hv_ex : ∃ v : Y, f₀ v = 0 ∧ v ≠ 0 := by
        by_contra hall; push Not at hall
        apply hker_inf
        have hbot : LinearMap.ker (f₀ : Y →ₗ[ℝ] ℝ) = ⊥ := by
          rw [Submodule.eq_bot_iff]; exact hall
        rw [hbot]; infer_instance
      obtain ⟨v, hfv, hv0⟩ := hv_ex
      obtain ⟨S₀, hS₀h, hS₀y, -⟩ := hh_uit y₀ f₀ hy₀ hf₀1.le hf₀y1 v hfv
      have hne : ∃ S ∈ h, S ≠ 0 := ⟨S₀, hS₀h, fun h0 => hv0 (by rw [← hS₀y, h0]; rfl)⟩
      obtain ⟨hfin_h, -⟩ := hL6 Y h hh_lie hh_skew hne hbdd
      have := hfin_h
      let ev : lieSubmodule h hh_lie →ₗ[ℝ] LinearMap.ker (f₀ : Y →ₗ[ℝ] ℝ) :=
        { toFun := fun S => ⟨S.1 y₀, exp_skew_state_zero (hh_skew S.1 S.2) hy₀ hf₀1.le hf₀y1⟩
          map_add' := fun _ _ => Subtype.ext rfl
          map_smul' := fun _ _ => Subtype.ext rfl }
      have hev_surj : Function.Surjective ev := fun w => by
        obtain ⟨S, hSh, hSy, -⟩ := hh_uit y₀ f₀ hy₀ hf₀1.le hf₀y1 w.1 w.2
        exact ⟨⟨S, hSh⟩, Subtype.ext hSy⟩
      exact hker_inf (Module.Finite.of_surjective ev hev_surj)
    -- Step 2: Construct `IsotropyOscData Y H y₀`.
    obtain ⟨H, instNH, instIPH, instCH, ⟨osc⟩⟩ := exists_isotropyOscData hΛ' hLTY hLTAnalytic hy₀
    let V : Submodule ℝ Y := LinearMap.ker (osc.f : Y →ₗ[ℝ] ℝ)
    have hV_closed : IsClosed (V : Set Y) := ContinuousLinearMap.isClosed_ker osc.f
    have : CompleteSpace V := hV_closed.completeSpace_coe
    have hV_inf : ¬ Module.Finite ℝ V := by
      intro hfin; apply hInfY
      let sp : (ℝ × V) →ₗ[ℝ] Y :=
        { toFun := fun p => p.1 • y₀ + p.2.1
          map_add' := fun a b => by simp [add_smul]; abel
          map_smul' := fun c a => by simp [smul_add, smul_smul] }
      refine Module.Finite.of_surjective sp fun y =>
        ⟨(osc.f y, ⟨y - osc.f y • y₀, by change osc.f (y - osc.f y • y₀) = 0; simp [osc.hfx]⟩), by simp [sp]⟩
    let HV : Submodule ℝ H := V.map osc.e.toLinearMap
    have hHV_closed : IsClosed (HV : Set H) := by
      have : (HV : Set H) = osc.e.symm ⁻¹' (V : Set Y) := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩; simpa using hy
        · intro hy; exact ⟨osc.e.symm z, hy, osc.e.apply_symm_apply z⟩
      rw [this]; exact hV_closed.preimage osc.e.symm.continuous
    have : CompleteSpace HV := hHV_closed.completeSpace_coe
    let : NormedRing (HV →L[ℝ] HV) := ContinuousLinearMap.toNormedRing
    let : IsTopologicalRing (HV →L[ℝ] HV) := inferInstance
    let eVH : V ≃L[ℝ] HV :=
      { toFun := fun v => ⟨osc.e v.1, ⟨v.1, v.2, rfl⟩⟩
        invFun := fun z => ⟨osc.e.symm z.1, by
          obtain ⟨v, hv, heq⟩ := z.2
          have heq' : osc.e v = z.1 := heq
          rw [← heq', osc.e.symm_apply_apply]; exact hv⟩
        left_inv := fun v => Subtype.ext (osc.e.symm_apply_apply v.1)
        right_inv := fun z => Subtype.ext (osc.e.apply_symm_apply z.1)
        map_add' := fun a b => Subtype.ext (map_add osc.e a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul osc.e c a.1)
        continuous_toFun := Continuous.subtype_mk (osc.e.continuous.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk (osc.e.symm.continuous.comp continuous_subtype_val) (fun z => by
          obtain ⟨v, hv, heq⟩ := z.2
          have heq' : osc.e v = z.1 := heq
          change osc.e.symm z.1 ∈ V
          rw [← heq', osc.e.symm_apply_apply]; exact hv) }
    have hHV_inf : ¬ Module.Finite ℝ HV := fun hfin => hV_inf (Module.Finite.equiv eVH.symm.toLinearEquiv)
    let toHV (K : Y →L[ℝ] Y) (hK : K ∈ isotropySet h y₀) : HV →L[ℝ] HV :=
      ((osc.e.toContinuousLinearMap.comp (K.comp osc.e.symm.toContinuousLinearMap)).comp
        HV.subtypeL).codRestrict HV (by
          intro v; obtain ⟨y, hy, hy_eq⟩ := v.2
          refine ⟨K y, osc.hK_inv K (hh_skew K hK.1) hK.2 y hy, by
            change osc.e (K y) = osc.e (K (osc.e.symm v.1))
            have hy_eq' : osc.e y = v.1 := hy_eq
            rw [← hy_eq', osc.e.symm_apply_apply]⟩)
    have htoHV_skew : ∀ (K : Y →L[ℝ] Y) (hK : K ∈ isotropySet h y₀), (toHV K hK)† = -toHV K hK := by
      intro K hK; apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
      rw [ContinuousLinearMap.adjoint_inner_left]
      have h1 := osc.hK_skew K (hh_skew K hK.1) hK.2 (osc.e.symm u.1) (osc.e.symm v.1)
      rw [osc.e.apply_symm_apply, osc.e.apply_symm_apply] at h1
      change ⟪u.1, osc.e (K (osc.e.symm v.1))⟫_ℝ = ⟪-(osc.e (K (osc.e.symm u.1))), v.1⟫_ℝ
      rw [inner_neg_left]; linarith
    -- Step 3: For every nonzero `K ∈ isotropySet h y₀`, `0 ∉ σ_ess(K|_{V})`.
    have hno0_all : ∀ (K : Y →L[ℝ] Y) (hK : K ∈ isotropySet h y₀), K ≠ 0 →
        ∃ ε₀ > (0 : ℝ),
          let KV : HV →L[ℝ] HV := toHV K hK
          ∃ P₀ : HV →L[ℝ] HV, IsOrthProj P₀ ∧
            (∀ S : HV →L[ℝ] HV, S * (-(KV * KV)) = (-(KV * KV)) * S → S * P₀ = P₀ * S) ∧
            (∀ v : HV, ⟪(-(KV * KV)) (P₀ v), P₀ v⟫_ℝ ≤ ε₀ ^ 2 * ‖P₀ v‖ ^ 2) ∧
            (∀ v : HV, ε₀ ^ 2 * ‖((1 : HV →L[ℝ] HV) - P₀) v‖ ^ 2 ≤
              ⟪(-(KV * KV)) (((1 : HV →L[ℝ] HV) - P₀) v), ((1 : HV →L[ℝ] HV) - P₀) v⟫_ℝ) ∧
            Module.Finite ℝ (LinearMap.range (P₀ : HV →ₗ[ℝ] HV)) := by
      intro K hK hK_ne
      let KV : HV →L[ℝ] HV := toHV K hK
      have hKV_skew : KV† = -KV := htoHV_skew K hK
      let A : HV →L[ℝ] HV := -(KV * KV)
      have hA_adj : A† = A := by
        simp [A, map_neg, adjoint_mul_eq, hKV_skew]
      by_contra hno
      have hP_ex : ∀ n : ℕ, ∃ P : HV →L[ℝ] HV, IsOrthProj P ∧
          (∀ S : HV →L[ℝ] HV, S * A = A * S → S * P = P * S) ∧
          (∀ v : HV, ⟪A (P v), P v⟫_ℝ ≤ (1 / ((n : ℝ) + 1)) ^ 2 * ‖P v‖ ^ 2) ∧
          ¬ Module.Finite ℝ (LinearMap.range (P : HV →ₗ[ℝ] HV)) := fun n => by
        obtain ⟨P, hP1, hP2, hP3, hP4, hP5⟩ := hSpecProj ℝ HV A hA_adj ((1 / ((n : ℝ) + 1)) ^ 2)
        have hinf : ¬ Module.Finite ℝ (LinearMap.range (P : HV →ₗ[ℝ] HV)) := fun hfin =>
          hno ⟨1 / ((n : ℝ) + 1), by positivity, P, ⟨hP1, hP2⟩, hP3, hP4, hP5, hfin⟩
        exact ⟨P, ⟨hP1, hP2⟩, hP3, hP4, hinf⟩
      choose Pn hPn_proj hPn_comm hPn_le hPn_inf using hP_ex
      obtain ⟨vseq, hv_ran, hv_orth⟩ := exists_orthonormal_seq_of_inf_range Pn hPn_inf
      have hKV_small : ∀ n, ‖KV (vseq n)‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
        obtain ⟨w, hw⟩ := hv_ran n
        have hw' : Pn n w = vseq n := hw
        have hle := hPn_le n w
        rw [hw', hv_orth.1 n, one_pow, mul_one] at hle
        have hsq : ⟪A (vseq n), vseq n⟫_ℝ = ‖KV (vseq n)‖ ^ 2 := by
          change ⟪-(KV (KV (vseq n))), vseq n⟫_ℝ = _
          rw [inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right, hKV_skew,
            neg_apply, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
        rw [hsq] at hle
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hle
      -- Pass to `YU := BanachUltrapower Y 𝒰`, `Y₀ := ker KU`, and `g₀ := closure (res '' {S ∈ hU | [KU, S] = 0})`!
      let 𝒰 : Ultrafilter ℕ := Ultrafilter.of cofinite
      have h𝒰_le : (𝒰 : Filter ℕ) ≤ cofinite := Ultrafilter.of_le cofinite
      obtain ⟨hhU_lie, hhU_skew, hhU_uit, -, hKU_fin, hKU_rank, hL_refl⟩ :=
        ultrapower_uit_isotropy_data hInfY hUSY hΛ hh_lie hh_skew hh_uit hy₀ hKfin 𝒰
          hUC hLTAnalytic hLumer hBCH
      let YU := BanachUltrapower Y 𝒰
      let hU := closure (ultraSet (𝒰 := 𝒰) h)
      let y₀U : YU := diagEmbed Y 𝒰 y₀
      let KU : YU →L[ℝ] YU := ultraCLM (𝒰 := 𝒰) (fun _ => K) ⟨‖K‖, norm_nonneg K, fun _ => le_rfl⟩
      have hKU_mem : KU ∈ hU := subset_closure ⟨fun _ => K, ⟨‖K‖, norm_nonneg K, fun _ => le_rfl⟩, fun _ => hK.1, rfl⟩
      have hKU_y0 : KU y₀U = 0 := by
        rw [← BanachUltrapower.mk_zero, show y₀U = BanachUltrapower.mk ⟨fun _ => y₀, 1, zero_le_one, fun _ => hy₀.le⟩ from rfl]
        rw [ultraCLM_mk, mk_eq_iff]
        exact tendsto_const_nhds.congr fun _ => by change 0 = ‖K y₀ - 0‖; simp [hK.2]
      have hKU_ne : KU ≠ 0 := by
        intro h0
        have ht := tendsto_norm_ultraCLM (𝒰 := 𝒰) (fun _ => K) ⟨‖K‖, norm_nonneg K, fun _ => le_rfl⟩
        change Tendsto (fun _ => ‖K‖) (𝒰 : Filter ℕ) (𝓝 ‖KU‖) at ht
        rw [h0, norm_zero] at ht
        exact hK_ne (norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds ht))
      let Y₀ : Submodule ℝ YU := LinearMap.ker (KU : YU →ₗ[ℝ] YU)
      have hY₀_closed : IsClosed (Y₀ : Set YU) := ContinuousLinearMap.isClosed_ker KU
      have : CompleteSpace Y₀ := hY₀_closed.completeSpace_coe
      let : NormedRing (Y₀ →L[ℝ] Y₀) := ContinuousLinearMap.toNormedRing
      let : IsTopologicalRing (Y₀ →L[ℝ] Y₀) := inferInstance
      have hY₀_US : IsUniformlySmooth Y₀ := isUniformlySmooth_submodule (isUniformlySmooth_ultrapower hUSY) Y₀
      -- `Y₀` is infinite-dimensional via shifted ultraproducts `wr r = mk (eVH.symm (vseq (n + r)))`!
      have hY₀_inf : ¬ Module.Finite ℝ Y₀ := by
        let wr_seq (r : ℕ) : BoundedSeq Y :=
          ⟨fun n => (eVH.symm (vseq (n + r))).1,
            ⟨‖(eVH.symm : HV →L[ℝ] V)‖, ContinuousLinearMap.opNorm_nonneg _, fun n => by
              change ‖eVH.symm (vseq (n + r))‖ ≤ _
              simpa [hv_orth.1 (n + r)] using (eVH.symm : HV →L[ℝ] V).le_opNorm (vseq (n + r))⟩⟩
        have hwr_ker : ∀ r, BanachUltrapower.mk (𝒰 := 𝒰) (wr_seq r) ∈ Y₀ := fun r => by
          change KU (BanachUltrapower.mk (wr_seq r)) = 0
          rw [← norm_eq_zero]
          let Kwr_seq : BoundedSeq Y :=
            ⟨fun n => K ((wr_seq r).seq n),
              ⟨‖K‖ * ‖(eVH.symm : HV →L[ℝ] V)‖,
                mul_nonneg (norm_nonneg K) (ContinuousLinearMap.opNorm_nonneg _), fun n =>
                (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by
                  change ‖eVH.symm (vseq (n + r))‖ ≤ _
                  simpa [hv_orth.1 (n + r)] using (eVH.symm : HV →L[ℝ] V).le_opNorm (vseq (n + r)))
                  (norm_nonneg K))⟩⟩
          have ht := tendsto_norm_mk (𝒰 := 𝒰) Kwr_seq
          have hmk : BanachUltrapower.mk (𝒰 := 𝒰) Kwr_seq =
              KU (BanachUltrapower.mk (wr_seq r)) := (ultraCLM_mk _ _ _).symm
          rw [hmk] at ht
          refine tendsto_nhds_unique ht (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
            (by simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
              (Nat.cofinite_eq_atTop ▸ h𝒰_le)).const_mul ‖(eVH.symm : HV →L[ℝ] V)‖)))
          have hKw : K (eVH.symm (vseq (n + r))).1 = (eVH.symm (KV (vseq (n + r)))).1 := by
            change K (osc.e.symm (vseq (n + r)).1) = osc.e.symm (osc.e (K (osc.e.symm (vseq (n + r)).1)))
            rw [osc.e.symm_apply_apply]
          change ‖K (eVH.symm (vseq (n + r))).1‖ ≤ _
          rw [hKw]
          refine ((eVH.symm : HV →L[ℝ] V).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (hKV_small (n + r)).trans ?_
          have hle : ((n : ℝ) + 1) ≤ (((n + r : ℕ) : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right (Nat.le_add_right n r) 1
          simpa [one_div] using one_div_le_one_div_of_le (by positivity) hle
        let wr (r : ℕ) : Y₀ := ⟨BanachUltrapower.mk (wr_seq r), hwr_ker r⟩
        have hwr_bdd : ∀ r, ‖wr r‖ ≤ ‖(eVH.symm : HV →L[ℝ] V)‖ := fun r =>
          norm_mk_le_of_forall fun n => by
            change ‖eVH.symm (vseq (n + r))‖ ≤ _
            simpa [hv_orth.1 (n + r)] using (eVH.symm : HV →L[ℝ] V).le_opNorm (vseq (n + r))
        have hwr_sep : ∀ r s, r ≠ s → 1 / (‖(osc.e : Y →L[ℝ] H)‖ + 1) ≤ ‖wr r - wr s‖ := fun r s hrs => by
          have h1 : ∀ n : ℕ, 1 ≤ (‖(osc.e : Y →L[ℝ] H)‖ + 1) * ‖(wr_seq r).seq n - (wr_seq s).seq n‖ := fun n => by
            have hne : n + r ≠ n + s := fun h => hrs (Nat.add_left_cancel h)
            have hsq2 : ‖vseq (n + r) - vseq (n + s)‖ ^ 2 = 2 := by
              rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
                hv_orth.2 hne, hv_orth.2 hne.symm, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
                hv_orth.1, hv_orth.1]
              norm_num
            have hge1 : 1 ≤ ‖vseq (n + r) - vseq (n + s)‖ := by nlinarith [norm_nonneg (vseq (n + r) - vseq (n + s))]
            have hosc : osc.e ((wr_seq r).seq n - (wr_seq s).seq n) = (vseq (n + r) - vseq (n + s)).1 := by
              change osc.e (osc.e.symm (vseq (n + r)).1 - osc.e.symm (vseq (n + s)).1) = _
              rw [map_sub, osc.e.apply_symm_apply, osc.e.apply_symm_apply]; rfl
            have hle : ‖vseq (n + r) - vseq (n + s)‖ ≤ ‖(osc.e : Y →L[ℝ] H)‖ * ‖(wr_seq r).seq n - (wr_seq s).seq n‖ := by
              change ‖(vseq (n + r) - vseq (n + s)).1‖ ≤ _
              rw [← hosc]; exact (osc.e : Y →L[ℝ] H).le_opNorm _
            nlinarith [norm_nonneg ((wr_seq r).seq n - (wr_seq s).seq n)]
          have hge := ge_of_tendsto ((tendsto_norm_mk (𝒰 := 𝒰) (wr_seq r - wr_seq s)).const_mul
            (‖(osc.e : Y →L[ℝ] H)‖ + 1)) (Eventually.of_forall h1)
          change 1 ≤ (‖(osc.e : Y →L[ℝ] H)‖ + 1) * ‖wr r - wr s‖ at hge
          rw [div_le_iff₀ (by positivity)]; linarith
        exact not_finite_of_separated_seq wr (by positivity) hwr_bdd hwr_sep
      -- Restrict `{S ∈ hU | [KU, S] = 0}` to `Y₀` and take its norm closure `h₀`!
      let resOp (S : YU →L[ℝ] YU) (hS : opBracket KU S = 0) : Y₀ →L[ℝ] Y₀ :=
        (S.comp Y₀.subtypeL).codRestrict Y₀ fun z => by
          change KU (S z.1) = 0
          have h0 := DFunLike.congr_fun hS z.1
          simp only [opBracket, sub_apply, mul_apply_eq_comp, zero_apply] at h0
          have hz0 : KU z.1 = 0 := z.2
          rw [hz0, map_zero, sub_zero] at h0; exact h0
      let h₀pre : Set (Y₀ →L[ℝ] Y₀) := {T | ∃ S ∈ hU, ∃ hS : opBracket KU S = 0, T = resOp S hS}
      let h₀ : Set (Y₀ →L[ℝ] Y₀) := closure h₀pre
      have hh₀_lie : IsNormClosedLieSubalgebra h₀ := by
        have hzero : (0 : Y₀ →L[ℝ] Y₀) ∈ h₀pre :=
          ⟨0, hhU_lie.2.1, by ext y; simp [opBracket], by ext z; rfl⟩
        have hadd : ∀ A ∈ h₀pre, ∀ B ∈ h₀pre, A + B ∈ h₀pre := by
          rintro _ ⟨S₁, hS₁, hc₁, rfl⟩ _ ⟨S₂, hS₂, hc₂, rfl⟩
          refine ⟨S₁ + S₂, hhU_lie.2.2.1 S₁ hS₁ S₂ hS₂, ?_, by ext z; rfl⟩
          have : opBracket KU (S₁ + S₂) = opBracket KU S₁ + opBracket KU S₂ := by
            ext y; simp [opBracket, map_add]; abel
          rw [this, hc₁, hc₂, add_zero]
        have hsmul : ∀ (c : ℝ), ∀ A ∈ h₀pre, c • A ∈ h₀pre := by
          rintro c _ ⟨S, hS, hc, rfl⟩
          refine ⟨c • S, hhU_lie.2.2.2.1 c S hS, ?_, by ext z; rfl⟩
          have : opBracket KU (c • S) = c • opBracket KU S := by ext y; simp [opBracket, smul_sub]
          rw [this, hc, smul_zero]
        have hbr : ∀ A ∈ h₀pre, ∀ B ∈ h₀pre, opBracket A B ∈ h₀pre := by
          rintro _ ⟨S₁, hS₁, hc₁, rfl⟩ _ ⟨S₂, hS₂, hc₂, rfl⟩
          refine ⟨opBracket S₁ S₂, hhU_lie.2.2.2.2 S₁ hS₁ S₂ hS₂, ?_, by ext z; rfl⟩
          have hjac : opBracket KU (opBracket S₁ S₂) =
              opBracket (opBracket KU S₁) S₂ + opBracket S₁ (opBracket KU S₂) := by
            ext y; simp only [opBracket, sub_apply, add_apply, mul_apply_eq_comp, map_sub]; abel
          rw [hjac, hc₁, hc₂]; simp [opBracket]
        refine ⟨isClosed_closure, subset_closure hzero, ?_, ?_, ?_⟩
        · intro A hA B hB
          have h1 : ∀ B' ∈ h₀pre, A + B' ∈ h₀ := fun B' hB' =>
            map_mem_closure (f := fun X => X + B') (continuous_id.add continuous_const) hA
              fun A' hA' => hadd A' hA' B' hB'
          exact Set.MapsTo.closure_left h1 (f := fun X => A + X) (continuous_const.add continuous_id)
            isClosed_closure hB
        · intro c A hA
          exact map_mem_closure (f := fun X => c • X) (continuous_const_smul c) hA
            fun A' hA' => hsmul c A' hA'
        · intro A hA B hB
          have hcontR : ∀ X : Y₀ →L[ℝ] Y₀, Continuous fun W : Y₀ →L[ℝ] Y₀ => opBracket X W := fun X => by
            unfold opBracket; fun_prop
          have hcontL : ∀ W : Y₀ →L[ℝ] Y₀, Continuous fun X : Y₀ →L[ℝ] Y₀ => opBracket X W := fun W => by
            unfold opBracket; fun_prop
          have h1 : ∀ B' ∈ h₀pre, opBracket A B' ∈ h₀ := fun B' hB' =>
            map_mem_closure (f := fun X => opBracket X B') (hcontL B') hA
              fun A' hA' => hbr A' hA' B' hB'
          exact Set.MapsTo.closure_left h1 (f := fun W => opBracket A W) (hcontR A) isClosed_closure hB
      have hh₀_skew : ∀ T ∈ h₀, IsExpSkewHermitian T := by
        intro T hT
        refine closure_minimal ?_ isClosed_setOf_isExpSkewHermitian hT
        rintro _ ⟨S, hS, hc, rfl⟩ t z
        have hexp_res : (NormedSpace.exp (t • resOp S hc) z).1 = NormedSpace.exp (t • S) z.1 := by
          have hHas1 := (by simpa [NormedSpace.expSeries_apply_eq] using
            NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • resOp S hc) :
            HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • resOp S hc) ^ k) (NormedSpace.exp (t • resOp S hc)))
          have hHas2 := (by simpa [NormedSpace.expSeries_apply_eq] using
            NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • S) :
            HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • S) ^ k) (NormedSpace.exp (t • S)))
          have h1 := hHas1.map (AddMonoidHom.mk' (fun A : Y₀ →L[ℝ] Y₀ => (A z).1) (fun _ _ => rfl))
            (continuous_subtype_val.comp (ContinuousLinearMap.apply ℝ Y₀ z).continuous)
          have h2 := hHas2.map (AddMonoidHom.mk' (fun A : YU →L[ℝ] YU => A z.1) (fun _ _ => rfl))
            (ContinuousLinearMap.apply ℝ YU z.1).continuous
          refine h1.unique (h2.congr_fun fun k => ?_)
          change ((k.factorial : ℝ)⁻¹) • (((t • resOp S hc) ^ k) z).1 =
            ((k.factorial : ℝ)⁻¹) • (((t • S) ^ k) z.1)
          congr 1
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [pow_succ', pow_succ']; change t • S (((t • resOp S hc) ^ k) z).1 = t • S (((t • S) ^ k) z.1)
            rw [ih]
        change ‖(NormedSpace.exp (t • resOp S hc) z).1‖ = ‖z.1‖
        rw [hexp_res]; exact hhU_skew S hS t z.1
      have hh₀_uit : IsUniformInfTransitive h₀ Λ := by
        intro y φ hy1 hφ1 hφy v hφv
        -- Hahn-Banach extend `φ : StrongDual ℝ Y₀` to `Φ : StrongDual ℝ YU` with `‖Φ‖ = ‖φ‖ ≤ 1`!
        obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq Y₀ φ
        have hΦ1 : ‖Φ‖ ≤ 1 := by rw [hΦ_norm]; exact hφ1
        have hΦy : Φ y.1 = 1 := by simpa [hΦ_ext y] using hφy
        have hΦv : Φ v.1 = 0 := by simpa [hΦ_ext v] using hφv
        obtain ⟨S, hShU, hSy, hSn⟩ := hhU_uit y.1 Φ hy1 hΦ1 hΦy v.1 hΦv
        obtain ⟨S', hS'hU, hS'comm, hS'y, hS'n⟩ :=
          mean_ergodic_commutant_lift hhU_lie hhU_skew hL_refl hLorch hKU_mem hShU y.2 v.2 hSy
        refine ⟨resOp S' hS'comm, subset_closure ⟨S', hS'hU, hS'comm, rfl⟩, Subtype.ext hS'y, ?_⟩
        refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S') fun z => ?_).trans (hS'n.trans hSn)
        exact S'.le_opNorm z.1
      -- Bound `finrank (isotropySet h₀ y₀U') ≤ d - 1 < d`!
      let y₀U' : Y₀ := ⟨y₀U, hKU_y0⟩
      have hy₀U'1 : ‖y₀U'‖ = 1 := by
        change ‖diagEmbed Y 𝒰 y₀‖ = 1
        rw [(diagEmbed Y 𝒰).norm_map]; exact hy₀
      -- Split `hU` along finite-dim isotropy `KisoU` via `exists_isotropy_split`!
      have hy₀U1 : ‖y₀U‖ = 1 := hy₀U'1
      obtain ⟨fU, hfU1, hfUy⟩ := exists_dual_vector ℝ y₀U (by rw [hy₀U1]; norm_num)
      have hfUy1 : fU y₀U = 1 := by rw [hfUy, hy₀U1]; rfl
      obtain ⟨PKU, -, MU, hMU_pos, -, hPKU_ran, -, -, hWU_bound⟩ :=
        exists_isotropy_split hhU_lie hhU_skew hhU_uit hy₀U1 hKU_fin fU hfU1.le hfUy1
      let KisoU := lieSubmodule (isotropySet hU y₀U) (isNormClosedLieSubalgebra_isotropySet hhU_lie)
      -- Define depth-1 `Kcomm : Submodule ℝ (YU →L[ℝ] YU)` and restriction `resK : Kcomm →ₗ[ℝ] (Y₀ →L[ℝ] Y₀)`!
      let Kcomm : Submodule ℝ (YU →L[ℝ] YU) :=
        { carrier := {K' | K' ∈ isotropySet hU y₀U ∧ opBracket KU K' = 0}
          add_mem' := fun {A B} hA hB =>
            ⟨(isNormClosedLieSubalgebra_isotropySet hhU_lie).2.2.1 A hA.1 B hB.1, by
              change opBracket KU (A + B) = 0
              have : opBracket KU (A + B) = opBracket KU A + opBracket KU B := by
                ext y; simp [opBracket, map_add]; abel
              rw [this, hA.2, hB.2, add_zero]⟩
          zero_mem' := ⟨(isNormClosedLieSubalgebra_isotropySet hhU_lie).2.1,
            by change opBracket KU 0 = 0; simp [opBracket]⟩
          smul_mem' := fun c A hA =>
            ⟨(isNormClosedLieSubalgebra_isotropySet hhU_lie).2.2.2.1 c A hA.1, by
              change opBracket KU (c • A) = 0
              have : opBracket KU (c • A) = c • opBracket KU A := by ext y; simp [opBracket, smul_sub]
              rw [this, hA.2, smul_zero]⟩ }
      let : AddCommGroup Kcomm := inferInstance
      have hKcomm_le : Kcomm ≤ KisoU := fun _ h => h.1
      let resK : Kcomm →ₗ[ℝ] (Y₀ →L[ℝ] Y₀) :=
        { toFun := fun K' => resOp K'.1 K'.2.2
          map_add' := fun _ _ => by ext z; rfl
          map_smul' := fun _ _ => by ext z; rfl }
      have : Module.Finite ℝ KisoU := hKU_fin
      have : Module.Finite ℝ Kcomm :=
        Module.Finite.of_injective (Submodule.inclusion hKcomm_le) (Submodule.inclusion_injective hKcomm_le)
      have : Module.Finite ℝ (LinearMap.range resK) :=
        Module.Finite.of_surjective (LinearMap.rangeRestrict resK) (LinearMap.surjective_rangeRestrict resK)
      have hran_closed : IsClosed (LinearMap.range resK : Set (Y₀ →L[ℝ] Y₀)) :=
        Submodule.closed_of_finiteDimensional _
      -- Complement `K0sub = ker adKU` inside finite-dim `KisoU` via pure linear algebra!
      let adKU : KisoU →ₗ[ℝ] (YU →L[ℝ] YU) :=
        { toFun := fun K' => opBracket KU K'.1
          map_add' := fun A B => by ext y; simp [opBracket, map_add]; abel
          map_smul' := fun c A => by ext y; simp [opBracket, smul_sub] }
      let K0sub : Submodule ℝ KisoU := LinearMap.ker adKU
      obtain ⟨Q0sub, hcompl⟩ := Submodule.exists_isCompl K0sub
      let RanAd : Submodule ℝ (YU →L[ℝ] YU) := LinearMap.range adKU
      have : Module.Finite ℝ RanAd :=
        Module.Finite.of_surjective adKU.rangeRestrict (LinearMap.surjective_rangeRestrict adKU)
      let adQ0_map : Q0sub →ₗ[ℝ] RanAd := adKU.rangeRestrict.comp Q0sub.subtype
      have hadQ0_bij : Function.Bijective adQ0_map := by
        constructor
        · intro q₁ q₂ h
          have hker : q₁.1 - q₂.1 ∈ K0sub := by
            change adKU (q₁.1 - q₂.1) = 0
            rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val h)
          have hmem : q₁.1 - q₂.1 ∈ K0sub ⊓ Q0sub := ⟨hker, Submodule.sub_mem Q0sub q₁.2 q₂.2⟩
          rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
          exact Subtype.ext (sub_eq_zero.1 hmem)
        · rintro ⟨_, ⟨K', rfl⟩⟩
          have htop : K' ∈ K0sub ⊔ Q0sub := by rw [hcompl.sup_eq_top]; trivial
          rw [Submodule.mem_sup] at htop
          obtain ⟨k₀, hk₀, q, hq, hsum⟩ := htop
          refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
          change adKU q = adKU K'
          rw [← hsum, map_add, show adKU k₀ = 0 from hk₀, zero_add]
      let adQ0_eq : Q0sub ≃ₗ[ℝ] RanAd := LinearEquiv.ofBijective adQ0_map hadQ0_bij
      let adQ0_inv_lin : RanAd →ₗ[ℝ] (YU →L[ℝ] YU) :=
        KisoU.subtype.comp (Q0sub.subtype.comp adQ0_eq.symm.toLinearMap)
      obtain ⟨Cad, hCad_pos, hCad_le⟩ := exists_bound_of_finiteDim (E := RanAd) adQ0_inv_lin
      -- Every `T ∈ isotropySet h₀ y₀U'` lies in `LinearMap.range resK`!
      have hiso₀_le : ∀ T ∈ isotropySet h₀ y₀U', T ∈ LinearMap.range resK := by
        intro T ⟨hTh₀, hTy0⟩
        change T ∈ (LinearMap.range resK : Set (Y₀ →L[ℝ] Y₀))
        rw [← hran_closed.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        rw [Metric.mem_closure_iff] at hTh₀
        set Dtot := 1 + MU + 2 * Cad * ‖KU‖ * MU + 1
        set δ := ε / Dtot
        have hDtot_pos : 0 < Dtot := by positivity
        have hδ_pos : 0 < δ := by positivity
        obtain ⟨T', hT'pre, hTT'⟩ := hTh₀ δ hδ_pos
        rw [dist_eq_norm] at hTT'
        obtain ⟨S, hShU, hcS, rfl⟩ := hT'pre
        let KS : KisoU := ⟨PKU S, by dsimp only [KisoU]; rw [← hPKU_ran]; exact ⟨S, rfl⟩⟩
        let WS : YU →L[ℝ] YU := S - PKU S
        have hSy0_lt : ‖S y₀U‖ < δ := by
          have h1 : S y₀U = ((resOp S hcS - T) y₀U').1 := by
            change S y₀U = (resOp S hcS y₀U' - T y₀U').1
            rw [hTy0, sub_zero]; rfl
          rw [h1]
          calc ‖(resOp S hcS - T) y₀U'‖
              ≤ ‖resOp S hcS - T‖ * ‖y₀U'‖ := (resOp S hcS - T).le_opNorm y₀U'
            _ = ‖T - resOp S hcS‖ := by rw [hy₀U'1, mul_one, norm_sub_rev]
            _ < δ := hTT'
        have hWS_le : ‖WS‖ ≤ MU * δ :=
          (hWU_bound S hShU).trans (mul_le_mul_of_nonneg_left hSy0_lt.le hMU_pos.le)
        have hKS_top : KS ∈ K0sub ⊔ Q0sub := by rw [hcompl.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at hKS_top
        obtain ⟨K0', hK0'_comm, q, hq_mem, hKS_split⟩ := hKS_top
        let K0c : Kcomm := ⟨K0'.1, K0'.2, hK0'_comm⟩
        have hKS_diff : ‖KS.1 - K0'.1‖ ≤ 2 * Cad * ‖KU‖ * MU * δ := by
          have hq_eq : KS.1 - K0'.1 = q.1 := by
            have := congrArg Subtype.val hKS_split
            change K0'.1 + q.1 = KS.1 at this
            rw [← this]; abel
          have hadq_val : adKU q = -opBracket KU WS := by
            change opBracket KU q.1 = -opBracket KU (S - KS.1)
            rw [← hq_eq]
            have hsub1 : opBracket KU (KS.1 - K0'.1) = opBracket KU KS.1 - opBracket KU K0'.1 := by
              ext y; simp [opBracket, map_sub]; abel
            have hsub2 : opBracket KU (S - KS.1) = opBracket KU S - opBracket KU KS.1 := by
              ext y; simp [opBracket, map_sub]; abel
            rw [hsub1, show opBracket KU K0'.1 = 0 from hK0'_comm, sub_zero, hsub2, hcS, zero_sub, neg_neg]
          have hinv_eq : adQ0_inv_lin ⟨adKU q, ⟨q, rfl⟩⟩ = q.1 := by
            have h1 : adQ0_map ⟨q, hq_mem⟩ = ⟨adKU q, ⟨q, rfl⟩⟩ := rfl
            change (adQ0_eq.symm ⟨adKU q, ⟨q, rfl⟩⟩).1.1 = q.1
            rw [← h1]
            exact congrArg (fun z : Q0sub => z.1.1) (adQ0_eq.symm_apply_apply ⟨q, hq_mem⟩)
          have h1 : ‖q.1‖ ≤ Cad * ‖adKU q‖ := by
            have hle := hCad_le ⟨adKU q, ⟨q, rfl⟩⟩
            rw [hinv_eq] at hle
            exact hle
          have had_n : ‖adKU q‖ ≤ 2 * ‖KU‖ * (MU * δ) := by
            rw [hadq_val, norm_neg]
            calc ‖KU * WS - WS * KU‖
                ≤ ‖KU * WS‖ + ‖WS * KU‖ := norm_sub_le _ _
              _ ≤ ‖KU‖ * ‖WS‖ + ‖WS‖ * ‖KU‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
              _ = 2 * ‖KU‖ * ‖WS‖ := by ring
              _ ≤ 2 * ‖KU‖ * (MU * δ) := by gcongr
          rw [hq_eq]
          have hmul := h1.trans (mul_le_mul_of_nonneg_left had_n hCad_pos.le)
          linarith
        refine ⟨resK K0c, ⟨K0c, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        have hres_diff : ‖resOp S hcS - resK K0c‖ ≤ ‖WS‖ + ‖KS.1 - K0'.1‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
          change ‖S z.1 - K0'.1 z.1‖ ≤ _
          have hS_eq : S - K0'.1 = WS + (KS.1 - K0'.1) := by
            change S - K0'.1 = (S - PKU S) + (PKU S - K0'.1); abel
          have h1 : S z.1 - K0'.1 z.1 = (WS + (KS.1 - K0'.1)) z.1 := by rw [← hS_eq]; rfl
          rw [h1]
          exact ((WS + (KS.1 - K0'.1)).le_opNorm z.1).trans
            (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg z.1))
        calc ‖T - resK K0c‖ = ‖(T - resOp S hcS) + (resOp S hcS - resK K0c)‖ := by congr 1; abel
          _ ≤ ‖T - resOp S hcS‖ + ‖resOp S hcS - resK K0c‖ := norm_add_le _ _
          _ < δ + (MU * δ + 2 * Cad * ‖KU‖ * MU * δ) := by linarith
          _ ≤ Dtot * δ := by dsimp [Dtot]; nlinarith
          _ = ε := mul_div_cancel₀ ε hDtot_pos.ne'
      have : Module.Finite ℝ (lieSubmodule (isotropySet h₀ y₀U')
          (isNormClosedLieSubalgebra_isotropySet hh₀_lie)) := by
        let emb : lieSubmodule (isotropySet h₀ y₀U') (isNormClosedLieSubalgebra_isotropySet hh₀_lie) →ₗ[ℝ]
            LinearMap.range resK :=
          { toFun := fun T => ⟨T.1, hiso₀_le T.1 T.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact Module.Finite.of_injective emb fun a b h => by
          have hval : (emb a).1 = (emb b).1 := congrArg Subtype.val h
          exact Subtype.ext hval
      let k₀ : Kcomm := ⟨KU, ⟨hKU_mem, hKU_y0⟩, by simp [opBracket]⟩
      have hKU_ker : k₀ ∈ LinearMap.ker resK := by
        ext z; exact z.2
      have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker resK) :=
        Nat.one_le_iff_ne_zero.2 fun h0 =>
          hKU_ne (congrArg Subtype.val
            (congrArg Subtype.val (@Subsingleton.elim _ (Module.finrank_zero_iff.1 h0) ⟨k₀, hKU_ker⟩ 0)))
      have hfin_lt : Module.finrank ℝ (lieSubmodule (isotropySet h₀ y₀U')
          (isNormClosedLieSubalgebra_isotropySet hh₀_lie)) < d := by
        have hle1 : Module.finrank ℝ (lieSubmodule (isotropySet h₀ y₀U')
            (isNormClosedLieSubalgebra_isotropySet hh₀_lie)) ≤ Module.finrank ℝ (LinearMap.range resK) := by
          let emb : lieSubmodule (isotropySet h₀ y₀U') (isNormClosedLieSubalgebra_isotropySet hh₀_lie) →ₗ[ℝ]
              LinearMap.range resK :=
            { toFun := fun T => ⟨T.1, hiso₀_le T.1 T.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          exact LinearMap.finrank_le_finrank_of_injective fun a b h => by
            have hval : (emb a).1 = (emb b).1 := congrArg Subtype.val h
            exact Subtype.ext hval
        have hrn := LinearMap.finrank_range_add_finrank_ker resK
        have hKc_le : Module.finrank ℝ Kcomm ≤ d := by
          rw [← hKdim, ← hKU_rank]; exact Submodule.finrank_mono hKcomm_le
        omega
      exact ih _ hfin_lt Y₀ hY₀_inf hY₀_US hΛ hh₀_lie hh₀_skew hh₀_uit hy₀U'1 inferInstance rfl
    -- Step 4: 1-dimensional centralizers in `isotropySet h y₀` via `exists_joint_ess_approx_eigvec`!
    have h1d : ∀ A ∈ isotropySet h y₀, A ≠ 0 → ∀ B ∈ isotropySet h y₀,
        opBracket A B = 0 → ∃ c : ℝ, B = c • A := by
      intro A hA hA_ne B hB hAB
      have hHc_inf : ¬ Module.Finite ℂ (Hc HV) := fun hfin => by
        have : Module.Finite ℂ (Hc HV) := hfin
        have : Module.Finite ℝ (Hc HV) := Module.Finite.trans ℂ (Hc HV)
        let emb : HV →ₗ[ℝ] Hc HV :=
          { toFun := fun v => ⟨v, 0⟩, map_add' := fun _ _ => Hc.ext rfl (by simp),
            map_smul' := fun c v => Hc.ext
              (by change c • v = (c : ℂ).re • v - (c : ℂ).im • 0; simp)
              (by change (0 : HV) = (c : ℂ).im • v + (c : ℂ).re • 0; simp) }
        exact hHV_inf (Module.Finite.of_injective emb fun a b h => congrArg Hc.re h)
      let H₁ : Hc HV →L[ℂ] Hc HV := (-Complex.I) • Hc.opC (toHV A hA)
      let H₂ : Hc HV →L[ℂ] Hc HV := (-Complex.I) • Hc.opC (toHV B hB)
      have hH₁_adj : H₁† = H₁ := Hc.selfAdjoint_neg_I_smul_opC (htoHV_skew A hA)
      have hH₂_adj : H₂† = H₂ := Hc.selfAdjoint_neg_I_smul_opC (htoHV_skew B hB)
      have hto_comm : toHV A hA * toHV B hB = toHV B hB * toHV A hA := by
        ext v
        change osc.e (A (osc.e.symm (osc.e (B (osc.e.symm v.1))))) =
          osc.e (B (osc.e.symm (osc.e (A (osc.e.symm v.1)))))
        rw [osc.e.symm_apply_apply, osc.e.symm_apply_apply]
        exact congrArg osc.e (DFunLike.congr_fun (sub_eq_zero.1 hAB) (osc.e.symm v.1))
      have hH_comm : H₁ * H₂ = H₂ * H₁ := by
        apply ContinuousLinearMap.ext; intro q
        change (-Complex.I) • Hc.opC (toHV A hA) ((-Complex.I) • Hc.opC (toHV B hB) q) =
          (-Complex.I) • Hc.opC (toHV B hB) ((-Complex.I) • Hc.opC (toHV A hA) q)
        rw [map_smul, map_smul, smul_smul, smul_smul]
        congr 1
        have h1 : Hc.opC (toHV A hA) (Hc.opC (toHV B hB) q) = Hc.opC (toHV A hA * toHV B hB) q :=
          (DFunLike.congr_fun (Hc.opC_mul (toHV A hA) (toHV B hB)) q).symm
        have h2 : Hc.opC (toHV B hB) (Hc.opC (toHV A hA) q) = Hc.opC (toHV B hB * toHV A hA) q :=
          (DFunLike.congr_fun (Hc.opC_mul (toHV B hB) (toHV A hA)) q).symm
        rw [h1, h2, hto_comm]
      let Hs : Fin 2 → (Hc HV →L[ℂ] Hc HV) := ![H₁, H₂]
      obtain ⟨μ, hμ⟩ := exists_joint_ess_approx_eigvec hSpecProj hHc_inf Hs
        (fun i => by fin_cases i <;> assumption)
        (fun i j => by
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => rfl
          | ⟨0, _⟩, ⟨1, _⟩ => exact hH_comm
          | ⟨1, _⟩, ⟨0, _⟩ => exact hH_comm.symm
          | ⟨1, _⟩, ⟨1, _⟩ => rfl
          | ⟨_ + 2, hi⟩, _ => omega
          | _, ⟨_ + 2, hj⟩ => omega)
      -- Helper: if `C ∈ isotropySet h y₀` has `‖((-i) opC (toHV C)) z‖ ≤ δ ‖z‖` on an infinite-dim subspace for every `δ > 0`, then `C = 0`!
      have hzero_of_ess0 : ∀ (C : Y →L[ℝ] Y) (hC : C ∈ isotropySet h y₀),
          (∀ δ > (0 : ℝ), ∃ Q : Hc HV →L[ℂ] Hc HV,
            ¬ Module.Finite ℂ (LinearMap.range (Q : Hc HV →ₗ[ℂ] Hc HV)) ∧
            ∀ z : Hc HV, ‖((-Complex.I) • Hc.opC (toHV C hC)) (Q z)‖ ≤ δ * ‖Q z‖) → C = 0 := by
        intro C hC hinf0
        by_contra hC_ne
        obtain ⟨ε₀, hε₀_pos, P₀, hP₀_proj, -, -, hP₀_ge, hP₀_fin⟩ := hno0_all C hC hC_ne
        obtain ⟨Q, hQ_inf, hQ_le⟩ := hinf0 (ε₀ / 2) (half_pos hε₀_pos)
        apply hQ_inf
        have : Module.Finite ℝ (LinearMap.range (P₀ : HV →ₗ[ℝ] HV)) := hP₀_fin
        have hP0C_fin : Module.Finite ℂ (LinearMap.range (Hc.opC P₀ : Hc HV →ₗ[ℂ] Hc HV)) := by
          let f : (LinearMap.range (P₀ : HV →ₗ[ℝ] HV) × LinearMap.range (P₀ : HV →ₗ[ℝ] HV)) →ₗ[ℝ]
              LinearMap.range (Hc.opC P₀ : Hc HV →ₗ[ℂ] Hc HV) :=
            { toFun := fun p => ⟨⟨p.1.1, p.2.1⟩, by
                obtain ⟨a, ha⟩ := p.1.2; obtain ⟨b, hb⟩ := p.2.2; exact ⟨⟨a, b⟩, Hc.ext ha hb⟩⟩
              map_add' := fun _ _ => Subtype.ext (Hc.ext rfl rfl)
              map_smul' := fun c p => Subtype.ext (Hc.ext
                (by change c • p.1.1 = (c : ℂ).re • p.1.1 - (c : ℂ).im • p.2.1; simp)
                (by change c • p.2.1 = (c : ℂ).im • p.1.1 + (c : ℂ).re • p.2.1; simp)) }
          have hsurj : Function.Surjective f := by
            rintro ⟨_, ⟨z, rfl⟩⟩; exact ⟨(⟨P₀ z.re, ⟨z.re, rfl⟩⟩, ⟨P₀ z.im, ⟨z.im, rfl⟩⟩), Subtype.ext (Hc.ext rfl rfl)⟩
          have : Module.Finite ℝ (LinearMap.range (Hc.opC P₀ : Hc HV →ₗ[ℂ] Hc HV)) :=
            Module.Finite.of_surjective f hsurj
          exact Module.Finite.of_restrictScalars_finite ℝ ℂ _
        have := hP0C_fin
        let emb : LinearMap.range (Q : Hc HV →ₗ[ℂ] Hc HV) →ₗ[ℂ]
            LinearMap.range (Hc.opC P₀ : Hc HV →ₗ[ℂ] Hc HV) :=
          { toFun := fun z => ⟨Hc.opC P₀ z.1, ⟨z.1, rfl⟩⟩
            map_add' := fun a b => Subtype.ext (map_add (Hc.opC P₀) a.1 b.1)
            map_smul' := fun c a => Subtype.ext (map_smul (Hc.opC P₀) c a.1) }
        refine Module.Finite.of_injective emb ?_
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨_, ⟨w, rfl⟩⟩ hz
        apply Subtype.ext
        have hP0z : Hc.opC P₀ (Q w) = 0 := congrArg Subtype.val hz
        have hre0 : P₀ (Q w).re = 0 := congrArg Hc.re hP0z
        have him0 : P₀ (Q w).im = 0 := congrArg Hc.im hP0z
        have h1re : ((1 : HV →L[ℝ] HV) - P₀) (Q w).re = (Q w).re := by simp [hre0]
        have h1im : ((1 : HV →L[ℝ] HV) - P₀) (Q w).im = (Q w).im := by simp [him0]
        have hge_re := hP₀_ge (Q w).re; rw [h1re] at hge_re
        have hge_im := hP₀_ge (Q w).im; rw [h1im] at hge_im
        have hA_sq : ∀ v : HV, ⟪(-(toHV C hC * toHV C hC)) v, v⟫_ℝ = ‖toHV C hC v‖ ^ 2 := fun v => by
          change ⟪-(toHV C hC (toHV C hC v)), v⟫_ℝ = _
          rw [inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right, htoHV_skew C hC,
            neg_apply, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
        rw [hA_sq] at hge_re hge_im
        have hHC_sq : ‖((-Complex.I) • Hc.opC (toHV C hC)) (Q w)‖ ^ 2 =
            ‖toHV C hC (Q w).re‖ ^ 2 + ‖toHV C hC (Q w).im‖ ^ 2 := by
          have : ‖((-Complex.I) • Hc.opC (toHV C hC)) (Q w)‖ = ‖Hc.opC (toHV C hC) (Q w)‖ := by simp [norm_smul]
          rw [this, Hc.norm_sq_eq]; rfl
        have hQw_sq : ‖Q w‖ ^ 2 = ‖(Q w).re‖ ^ 2 + ‖(Q w).im‖ ^ 2 := Hc.norm_sq_eq (Q w)
        have hle_sq : ‖((-Complex.I) • Hc.opC (toHV C hC)) (Q w)‖ ^ 2 ≤ (ε₀ / 2) ^ 2 * ‖Q w‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (hQ_le w) 2; rwa [mul_pow] at this
        have hsq0 : ‖Q w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Q w‖, sq_pos_of_pos hε₀_pos]
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
      have hμ0_ne : μ 0 ≠ 0 := by
        intro h0
        apply hA_ne
        refine hzero_of_ess0 A hA fun δ hδ => ?_
        obtain ⟨Q, -, -, hQ_inf, hQ_loc⟩ := hμ δ hδ
        refine ⟨Q, hQ_inf, fun z => ?_⟩
        have h0z := hQ_loc 0 z
        have h0eq : (Hs 0 - ((μ 0 : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (Q z) = H₁ (Q z) := by
          apply Hc.ext
          · change (H₁ (Q z)).re - (μ 0 • (Q z).re - (0 : ℝ) • (Q z).im) = (H₁ (Q z)).re; simp [h0]
          · change (H₁ (Q z)).im - ((0 : ℝ) • (Q z).re + μ 0 • (Q z).im) = (H₁ (Q z)).im; simp [h0]
        change ‖(Hs 0 - ((μ 0 : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (Q z)‖ ≤ δ * ‖Q z‖ at h0z
        rwa [h0eq] at h0z
      refine ⟨μ 1 / μ 0, ?_⟩
      set c : ℝ := μ 1 / μ 0
      have hC_mem : B - c • A ∈ isotropySet h y₀ := by
        refine ⟨?_, by simp [hB.2, hA.2]⟩
        rw [sub_eq_add_neg]
        exact hh_lie.2.2.1 B hB.1 _ (by simpa [neg_smul] using hh_lie.2.2.2.1 (-c) A hA.1)
      have hC0 : B - c • A = 0 := by
        refine hzero_of_ess0 (B - c • A) hC_mem fun δ hδ => ?_
        set ε := δ / (1 + |c| + 1)
        obtain ⟨Q, -, -, hQ_inf, hQ_loc⟩ := hμ ε (by positivity)
        refine ⟨Q, hQ_inf, fun z => ?_⟩
        have hOp_eq : (-Complex.I) • Hc.opC (toHV (B - c • A) hC_mem) =
            (H₂ - (μ 1 : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) -
              (c : ℂ) • (H₁ - (μ 0 : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) := by
          have hto_sub : toHV (B - c • A) hC_mem = toHV B hB - c • toHV A hA := by
            ext v; change osc.e ((B - c • A) (osc.e.symm v.1)) = _
            simp [sub_apply, smul_apply, map_sub, map_smul]; rfl
          rw [hto_sub]
          have hC_sub : Hc.opC (toHV B hB - c • toHV A hA) = Hc.opC (toHV B hB) - (c : ℂ) • Hc.opC (toHV A hA) := by
            apply ContinuousLinearMap.ext; intro q; apply Hc.ext
            · change (toHV B hB - c • toHV A hA) q.re = toHV B hB q.re - ((c : ℂ).re • toHV A hA q.re - (c : ℂ).im • toHV A hA q.im)
              simp
            · change (toHV B hB - c • toHV A hA) q.im = toHV B hB q.im - ((c : ℂ).im • toHV A hA q.re + (c : ℂ).re • toHV A hA q.im)
              simp
          rw [hC_sub]
          have hμ_cancel' : c * μ 0 = μ 1 := div_mul_cancel₀ (μ 1) hμ0_ne
          apply ContinuousLinearMap.ext; intro q
          set u := Hc.opC (toHV B hB) q
          set v := Hc.opC (toHV A hA) q
          apply Hc.ext
          · change (-Complex.I).re • (u.re - ((c : ℂ).re • v.re - (c : ℂ).im • v.im)) -
              (-Complex.I).im • (u.im - ((c : ℂ).im • v.re + (c : ℂ).re • v.im)) =
              (((-Complex.I).re • u.re - (-Complex.I).im • u.im) -
                ((μ 1 : ℂ).re • q.re - (μ 1 : ℂ).im • q.im)) -
              ((c : ℂ).re • (((-Complex.I).re • v.re - (-Complex.I).im • v.im) -
                  ((μ 0 : ℂ).re • q.re - (μ 0 : ℂ).im • q.im)) -
                (c : ℂ).im • (((-Complex.I).im • v.re + (-Complex.I).re • v.im) -
                  ((μ 0 : ℂ).im • q.re + (μ 0 : ℂ).re • q.im)))
            simp only [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_smul, neg_zero, one_smul,
              neg_smul, neg_neg, zero_mul, one_mul, neg_mul,
              zero_sub, sub_zero, zero_add, add_zero, smul_sub, smul_smul, hμ_cancel']
            abel
          · change (-Complex.I).im • (u.re - ((c : ℂ).re • v.re - (c : ℂ).im • v.im)) +
              (-Complex.I).re • (u.im - ((c : ℂ).im • v.re + (c : ℂ).re • v.im)) =
              (((-Complex.I).im • u.re + (-Complex.I).re • u.im) -
                ((μ 1 : ℂ).im • q.re + (μ 1 : ℂ).re • q.im)) -
              ((c : ℂ).im • (((-Complex.I).re • v.re - (-Complex.I).im • v.im) -
                  ((μ 0 : ℂ).re • q.re - (μ 0 : ℂ).im • q.im)) +
                (c : ℂ).re • (((-Complex.I).im • v.re + (-Complex.I).re • v.im) -
                  ((μ 0 : ℂ).im • q.re + (μ 0 : ℂ).re • q.im)))
            simp only [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_smul, neg_zero, one_smul,
              neg_smul, neg_neg, zero_mul, one_mul, neg_mul,
              zero_sub, sub_zero, zero_add, add_zero, smul_sub, smul_neg, smul_smul, hμ_cancel']
            abel
        rw [hOp_eq, sub_apply, smul_apply]
        calc ‖(H₂ - (μ 1 : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (Q z) -
                (c : ℂ) • (H₁ - (μ 0 : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (Q z)‖
            ≤ ‖(H₂ - (μ 1 : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (Q z)‖ +
                ‖(c : ℂ) • (H₁ - (μ 0 : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (Q z)‖ := norm_sub_le _ _
          _ ≤ ε * ‖Q z‖ + |c| * (ε * ‖Q z‖) := by
              gcongr
              · simpa [Hs] using hQ_loc 1 z
              · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (by simpa [Hs] using hQ_loc 0 z) (abs_nonneg c)
          _ ≤ δ * ‖Q z‖ := by
              have hε_le : (1 + |c|) * ε ≤ δ := by
                dsimp [ε]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
                nlinarith [abs_nonneg c]
              nlinarith [norm_nonneg (Q z)]
      exact sub_eq_zero.1 hC0
    -- Step 5: `finiteDim_lie_one_or_su2_of_1d_centralizer` leaves `d = 1` or `k_{y₀} ≅ su(2)`.
    have := hKfin
    have h1_or_3 := finiteDim_lie_one_or_su2_of_1d_centralizer
      (isNormClosedLieSubalgebra_isotropySet hh_lie)
      (fun S hS => hh_skew S hS.1) (by omega) h1d hDixmier hSpecProj hPW
    rcases h1_or_3 with hdim1 | ⟨hdim3, j₁, j₂, j₃, hj₁, hj₂, hj₃, hj₁ne, hj₂ne, hj₃ne, hbr12, hbr23, hbr31⟩
    · -- Case `d = 1`: kill via `a15_kill_one_dim_isotropy`!
      have hexK : ∃ K₀ ∈ isotropySet h y₀, K₀ ≠ 0 := by
        by_contra hall; push Not at hall
        have hbot : Subsingleton (lieSubmodule (isotropySet h y₀) (isNormClosedLieSubalgebra_isotropySet hh_lie)) :=
          ⟨fun a b => Subtype.ext ((hall a.1 a.2).trans (hall b.1 b.2).symm)⟩
        have := (Module.finrank_zero_iff (R := ℝ)).2 hbot; omega
      obtain ⟨K₀, hK₀, hK₀ne⟩ := hexK
      exact a15_kill_one_dim_isotropy hInfY hUSY hΛ hh_lie hh_skew hh_uit hy₀ hKfin hdim1 osc hK₀ hK₀ne
        (hno0_all K₀ hK₀ hK₀ne) hUC hLTAnalytic hLumer hBCH hSpecProj hDixmier
    · -- Case `k_{y₀} ≅ su(2)`: kill via `su2_exp_pi_fix_finite_of_ker_finite` + `su2_ideal_contains_all`!
      let j₁V := toHV j₁ hj₁
      let j₂V := toHV j₂ hj₂
      let j₃V := toHV j₃ hj₃
      have hsu2V : IsSU2Triple j₁V j₂V j₃V :=
        { skew₁ := htoHV_skew j₁ hj₁, skew₂ := htoHV_skew j₂ hj₂, skew₃ := htoHV_skew j₃ hj₃
          br₁₂ := by
            ext v; change osc.e (j₁ (osc.e.symm (osc.e (j₂ (osc.e.symm v.1))))) -
              osc.e (j₂ (osc.e.symm (osc.e (j₁ (osc.e.symm v.1))))) = (2 : ℝ) • osc.e (j₃ (osc.e.symm v.1))
            rw [osc.e.symm_apply_apply, osc.e.symm_apply_apply, ← map_sub, ← map_smul]
            exact congrArg osc.e (DFunLike.congr_fun hbr12 (osc.e.symm v.1))
          br₂₃ := by
            ext v; change osc.e (j₂ (osc.e.symm (osc.e (j₃ (osc.e.symm v.1))))) -
              osc.e (j₃ (osc.e.symm (osc.e (j₂ (osc.e.symm v.1))))) = (2 : ℝ) • osc.e (j₁ (osc.e.symm v.1))
            rw [osc.e.symm_apply_apply, osc.e.symm_apply_apply, ← map_sub, ← map_smul]
            exact congrArg osc.e (DFunLike.congr_fun hbr23 (osc.e.symm v.1))
          br₃₁ := by
            ext v; change osc.e (j₃ (osc.e.symm (osc.e (j₁ (osc.e.symm v.1))))) -
              osc.e (j₁ (osc.e.symm (osc.e (j₃ (osc.e.symm v.1))))) = (2 : ℝ) • osc.e (j₂ (osc.e.symm v.1))
            rw [osc.e.symm_apply_apply, osc.e.symm_apply_apply, ← map_sub, ← map_smul]
            exact congrArg osc.e (DFunLike.congr_fun hbr31 (osc.e.symm v.1)) }
      -- `ker j₃V` is finite-dimensional (by `hno0_all j₃`).
      have hker3_fin : Module.Finite ℝ (LinearMap.ker (j₃V : HV →ₗ[ℝ] HV)) := by
        obtain ⟨ε₀, hε₀_pos, P₀, -, hP₀_comm, -, hP₀_ge, hP₀_fin⟩ := hno0_all j₃ hj₃ hj₃ne
        have : Module.Finite ℝ (LinearMap.range (P₀ : HV →ₗ[ℝ] HV)) := hP₀_fin
        have hcomm_j : j₃V * P₀ = P₀ * j₃V := hP₀_comm j₃V (by simp only [j₃V, mul_neg, neg_mul, mul_assoc])
        have hle : LinearMap.ker (j₃V : HV →ₗ[ℝ] HV) ≤ LinearMap.range (P₀ : HV →ₗ[ℝ] HV) := by
          intro v hv
          have h0 : j₃V v = 0 := hv
          have h1 : j₃V (((1 : HV →L[ℝ] HV) - P₀) v) = 0 := by
            have : j₃V * ((1 : HV →L[ℝ] HV) - P₀) = ((1 : HV →L[ℝ] HV) - P₀) * j₃V := by
              simp [mul_sub, sub_mul, hcomm_j]
            rw [show j₃V (((1 : HV →L[ℝ] HV) - P₀) v) = ((1 : HV →L[ℝ] HV) - P₀) (j₃V v) from
              DFunLike.congr_fun this v, h0, map_zero]
          have hge := hP₀_ge v
          have hA0 : ⟪(-(j₃V * j₃V)) (((1 : HV →L[ℝ] HV) - P₀) v), ((1 : HV →L[ℝ] HV) - P₀) v⟫_ℝ = 0 := by
            change ⟪-(j₃V (j₃V (((1 : HV →L[ℝ] HV) - P₀) v))), _⟫_ℝ = 0
            rw [h1, map_zero, neg_zero, inner_zero_left]
          rw [hA0] at hge
          have hsq0 : ‖((1 : HV →L[ℝ] HV) - P₀) v‖ ^ 2 ≤ 0 := by nlinarith [sq_pos_of_pos hε₀_pos]
          have hsub0 : ((1 : HV →L[ℝ] HV) - P₀) v = 0 :=
            norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
          exact ⟨v, (sub_eq_zero.1 hsub0).symm⟩
        exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
      -- By `su2_exp_pi_fix_finite_of_ker_finite`, `ker(exp(π j₃V) - 1)` is finite-dimensional!
      have hfixV_fin : Module.Finite ℝ
          (LinearMap.ker ((NormedSpace.exp (Real.pi • j₃V) - 1 : HV →L[ℝ] HV) : HV →ₗ[ℝ] HV)) :=
        su2_exp_pi_fix_finite_of_ker_finite hSpecProj hPW hsu2V hker3_fin
      -- Set `g₀ := expIso (π • j₃) ∈ expGroup h`; then `g₀² = 1` (`su2_exp_two_pi_eq_one`) and `F₀ := g₀ + 1` has finite-dim range!
      have hπj₃_mem : Real.pi • j₃ ∈ h := hh_lie.2.2.2.1 Real.pi j₃ hj₃.1
      let g₀ : Y ≃ₗᵢ[ℝ] Y := expIso (hh_skew (Real.pi • j₃) hπj₃_mem)
      have hg₀_exp : g₀ ∈ expGroup h hh_skew := expIso_mem_expGroup hh_skew hπj₃_mem
      have hexp_on_V : ∀ (t : ℝ) (v : HV),
          osc.e (NormedSpace.exp (t • j₃) (osc.e.symm v.1)) = (NormedSpace.exp (t • j₃V) v).1 := by
        intro t v
        have hHas1 := (by simpa [NormedSpace.expSeries_apply_eq] using
          NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • j₃) :
          HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • j₃) ^ k) (NormedSpace.exp (t • j₃)))
        have hHas2 := (by simpa [NormedSpace.expSeries_apply_eq] using
          NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • j₃V) :
          HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • j₃V) ^ k) (NormedSpace.exp (t • j₃V)))
        have h1 := hHas1.map (AddMonoidHom.mk' (fun A : Y →L[ℝ] Y => osc.e (A (osc.e.symm v.1)))
          (fun _ _ => by simp [map_add])) (osc.e.continuous.comp (ContinuousLinearMap.apply ℝ Y (osc.e.symm v.1)).continuous)
        have h2 := hHas2.map (AddMonoidHom.mk' (fun A : HV →L[ℝ] HV => (A v).1) (fun _ _ => rfl))
          (continuous_subtype_val.comp (ContinuousLinearMap.apply ℝ HV v).continuous)
        refine h1.unique (h2.congr_fun fun k => ?_)
        change osc.e ((((k.factorial : ℝ)⁻¹) • (t • j₃) ^ k) (osc.e.symm v.1)) =
          ((((k.factorial : ℝ)⁻¹) • (t • j₃V) ^ k) v).1
        rw [smul_apply, map_smul]; congr 1
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', pow_succ']; change osc.e (t • j₃ (((t • j₃) ^ k) (osc.e.symm v.1))) =
            t • osc.e (j₃ (osc.e.symm (((t • j₃V) ^ k) v).1))
          rw [map_smul]; congr 1
          exact congrArg (fun x => osc.e (j₃ x)) (osc.e.injective (by rw [osc.e.apply_symm_apply]; exact ih))
      have hexp_y0 : ∀ t : ℝ, NormedSpace.exp (t • j₃) y₀ = y₀ := fun t => by
        have hHas := (by simpa [NormedSpace.expSeries_apply_eq] using
          NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • j₃) :
          HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • j₃) ^ k) (NormedSpace.exp (t • j₃)))
        have h1 := hHas.map (AddMonoidHom.mk' (fun A : Y →L[ℝ] Y => A y₀) (fun _ _ => rfl))
          (ContinuousLinearMap.apply ℝ Y y₀).continuous
        have hterm : ∀ k : ℕ, (((k.factorial : ℝ)⁻¹) • (t • j₃) ^ k) y₀ = if k = 0 then y₀ else 0 := fun k => by
          cases k with
          | zero => simp
          | succ k => rw [ite_eq_right (Nat.succ_ne_zero k), smul_apply, pow_succ, mul_apply_eq_comp,
              smul_apply, hj₃.2, smul_zero, map_zero, smul_zero]
        have h2 : HasSum (fun k : ℕ => if k = 0 then y₀ else 0) y₀ := hasSum_ite_eq 0 y₀
        exact h1.unique (h2.congr_fun fun k => hterm k)
      have hg₀_sq : (g₀ : Y →L[ℝ] Y) * (g₀ : Y →L[ℝ] Y) = 1 := by
        have h2piV : NormedSpace.exp ((2 * Real.pi) • j₃V) = 1 := su2_exp_two_pi_eq_one hSpecProj hPW hsu2V
        have hmul : (g₀ : Y →L[ℝ] Y) * (g₀ : Y →L[ℝ] Y) = NormedSpace.exp ((2 * Real.pi) • j₃) := by
          change NormedSpace.exp (Real.pi • j₃) * NormedSpace.exp (Real.pi • j₃) = _
          rw [← exp_add_of_commute_clm (Commute.refl _), ← add_smul, ← two_mul]
        rw [hmul]; ext y
        have hy : y = osc.f y • y₀ + (y - osc.f y • y₀) := by abel
        rw [hy, map_add, map_smul, hexp_y0]
        set v : HV := eVH ⟨y - osc.f y • y₀, by change osc.f _ = 0; simp [osc.hfx]⟩
        have hv_eq : y - osc.f y • y₀ = osc.e.symm v.1 := by simp [v, eVH]
        have hve : NormedSpace.exp ((2 * Real.pi) • j₃) (y - osc.f y • y₀) = y - osc.f y • y₀ := by
          apply osc.e.injective
          rw [hv_eq, hexp_on_V, h2piV]; simp [v, eVH]
        rw [hve]; simp
      -- `F₀ := (g₀ : Y →L[ℝ] Y) + 1` has finite-dimensional range (contained in `ℝ y₀ + eVH.symm '' ker(exp(π j₃V) - 1)`)!
      let F₀ : Y →L[ℝ] Y := (g₀ : Y →L[ℝ] Y) + 1
      have hF₀_fin : Module.Finite ℝ (LinearMap.range (F₀ : Y →ₗ[ℝ] Y)) := by
        have := hfixV_fin
        let FixY : Submodule ℝ Y := Submodule.span ℝ ({y₀} : Set Y) ⊔
          (LinearMap.ker ((NormedSpace.exp (Real.pi • j₃V) - 1 : HV →L[ℝ] HV) : HV →ₗ[ℝ] HV)).map
            (V.subtype.comp eVH.symm.toLinearMap)
        have hFixY_fin : Module.Finite ℝ FixY := by
          have : Module.Finite ℝ (Submodule.span ℝ ({y₀} : Set Y)) := Module.Finite.span_singleton ℝ y₀
          have : Module.Finite ℝ
              ((LinearMap.ker ((NormedSpace.exp (Real.pi • j₃V) - 1 : HV →L[ℝ] HV) : HV →ₗ[ℝ] HV)).map
                (V.subtype.comp eVH.symm.toLinearMap)) := by
            let mapK : LinearMap.ker ((NormedSpace.exp (Real.pi • j₃V) - 1 : HV →L[ℝ] HV) : HV →ₗ[ℝ] HV) →ₗ[ℝ]
                ↥((LinearMap.ker ((NormedSpace.exp (Real.pi • j₃V) - 1 : HV →L[ℝ] HV) : HV →ₗ[ℝ] HV)).map
                  (V.subtype.comp eVH.symm.toLinearMap)) :=
              { toFun := fun w => ⟨(V.subtype.comp eVH.symm.toLinearMap) w.1, ⟨w.1, w.2, rfl⟩⟩
                map_add' := fun a b => Subtype.ext (map_add (V.subtype.comp eVH.symm.toLinearMap) a.1 b.1)
                map_smul' := fun c a => Subtype.ext (map_smul (V.subtype.comp eVH.symm.toLinearMap) c a.1) }
            exact Module.Finite.of_surjective mapK (by rintro ⟨_, ⟨w, hw, rfl⟩⟩; exact ⟨⟨w, hw⟩, rfl⟩)
          let addF : (Submodule.span ℝ ({y₀} : Set Y) ×
              ↥((LinearMap.ker ((NormedSpace.exp (Real.pi • j₃V) - 1 : HV →L[ℝ] HV) : HV →ₗ[ℝ] HV)).map
                (V.subtype.comp eVH.symm.toLinearMap))) →ₗ[ℝ] FixY :=
            { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
              map_add' := fun a b => Subtype.ext (by
                change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) = (a.1.1 + a.2.1) + (b.1.1 + b.2.1); abel)
              map_smul' := fun c a => Subtype.ext (by
                change c • a.1.1 + c • a.2.1 = c • (a.1.1 + a.2.1); rw [smul_add]) }
          refine Module.Finite.of_surjective addF ?_
          rintro ⟨z, hz⟩; rw [Submodule.mem_sup] at hz; obtain ⟨a, ha, b, hb, rfl⟩ := hz
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
        have := hFixY_fin
        have hle : LinearMap.range (F₀ : Y →ₗ[ℝ] Y) ≤ FixY := by
          rintro _ ⟨y, rfl⟩
          have hgF : g₀ (F₀ y) = F₀ y := by
            have : (g₀ : Y →L[ℝ] Y) * F₀ = F₀ := by simp [F₀, mul_add, hg₀_sq, add_comm]
            exact DFunLike.congr_fun this y
          have hy : F₀ y = osc.f (F₀ y) • y₀ + (F₀ y - osc.f (F₀ y) • y₀) := by abel
          change F₀ y ∈ FixY
          rw [hy]
          refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) ?_
          set v : HV := eVH ⟨F₀ y - osc.f (F₀ y) • y₀, by change osc.f _ = 0; simp [osc.hfx]⟩
          refine ⟨v, ?_, by simp [v, eVH]⟩
          change (NormedSpace.exp (Real.pi • j₃V) - 1) v = 0
          rw [sub_apply, one_apply_eq_self, sub_eq_zero]
          apply Subtype.ext
          rw [← hexp_on_V]
          have hv_eq : osc.e.symm v.1 = F₀ y - osc.f (F₀ y) • y₀ := by simp [v, eVH]
          rw [hv_eq, map_sub, map_smul, hexp_y0]
          change osc.e (g₀ (F₀ y) - osc.f (F₀ y) • y₀) = osc.e (F₀ y - osc.f (F₀ y) • y₀)
          rw [hgF]
        exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
      -- `g₀ ≠ 1` (since `ran(g₀ + 1)` is finite-dim while `Y` is infinite-dim), so `g₀` cannot commute with all of `h`!
      have hg₀_ne1 : g₀ ≠ 1 := by
        intro h1
        have hF2 : ∀ y : Y, F₀ y = (2 : ℝ) • y := fun y => by
          change g₀ y + y = (2 : ℝ) • y; rw [h1, two_smul]; rfl
        have htop : LinearMap.range (F₀ : Y →ₗ[ℝ] Y) = ⊤ := by
          rw [Submodule.eq_top_iff']; intro y
          exact ⟨(1 / 2 : ℝ) • y, by change F₀ ((1 / 2 : ℝ) • y) = y; rw [hF2, smul_smul]; norm_num⟩
        have := hF₀_fin
        rw [htop] at hF₀_fin
        exact hInfY (Module.Finite.equiv Submodule.topEquiv)
      have hex_A : ∃ A ∈ h, (g₀ : Y →L[ℝ] Y) * A * (g₀.symm : Y →L[ℝ] Y) - A ≠ 0 := by
        by_contra hall; push Not at hall
        have hcomm_exp : ∀ T ∈ expGroup h hh_skew, g₀ * T = T * g₀ := by
          intro T hT
          induction hT using Subgroup.closure_induction with
          | mem T hT =>
            rcases hT with ⟨A, hAh, rfl⟩
            have hAcomm : (g₀ : Y →L[ℝ] Y) * A * (g₀.symm : Y →L[ℝ] Y) = A := sub_eq_zero.1 (hall A hAh)
            ext y
            have hUV : (g₀ : Y →L[ℝ] Y) * (g₀.symm : Y →L[ℝ] Y) = 1 := by ext z; exact g₀.apply_symm_apply z
            have hVU : (g₀.symm : Y →L[ℝ] Y) * (g₀ : Y →L[ℝ] Y) = 1 := by ext z; exact g₀.symm_apply_apply z
            have he := exp_conj_clm (g₀ : Y →L[ℝ] Y) (g₀.symm : Y →L[ℝ] Y) A hUV hVU
            rw [hAcomm] at he
            have hmul : (g₀ : Y →L[ℝ] Y) * NormedSpace.exp A = NormedSpace.exp A * (g₀ : Y →L[ℝ] Y) := by
              calc (g₀ : Y →L[ℝ] Y) * NormedSpace.exp A
                  = ((g₀ : Y →L[ℝ] Y) * NormedSpace.exp A * (g₀.symm : Y →L[ℝ] Y)) * (g₀ : Y →L[ℝ] Y) := by
                      rw [mul_assoc, mul_assoc, hVU, mul_one]
                _ = NormedSpace.exp A * (g₀ : Y →L[ℝ] Y) := by rw [← he]
            exact DFunLike.congr_fun hmul y
          | one => simp
          | mul T₁ T₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
          | inv T _ ih =>
            calc g₀ * T⁻¹ = T⁻¹ * (T * g₀) * T⁻¹ := by group
              _ = T⁻¹ * (g₀ * T) * T⁻¹ := by rw [← ih]
              _ = T⁻¹ * g₀ := by group
        apply hg₀_ne1; ext y
        by_cases hy0' : y = 0
        · simp [hy0']
        · have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy0'
          set u : Y := ‖y‖⁻¹ • y
          have hu1 : ‖u‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos, inv_mul_cancel₀ hypos.ne']
          obtain ⟨T, hTexp, hTu⟩ := expGroup_transitive hdimY hUSY hΛ hh_lie hh_skew hh_uit hBCH y₀ u hy₀ hu1
          have hg₀u : g₀ u = u := by
            rw [← hTu]; change (g₀ * T) y₀ = T y₀; rw [hcomm_exp T hTexp]
            change T (g₀ y₀) = T y₀; rw [show g₀ y₀ = y₀ from hexp_y0 Real.pi]
          have hy_eq : y = ‖y‖ • u := by rw [smul_smul, mul_inv_cancel₀ hypos.ne', one_smul]
          conv_lhs => rw [hy_eq]
          rw [map_smul, hg₀u]; exact hy_eq.symm
      obtain ⟨A, hAh, hB_ne⟩ := hex_A
      let B : Y →L[ℝ] Y := (g₀ : Y →L[ℝ] Y) * A * (g₀.symm : Y →L[ℝ] Y) - A
      have hB_mem : B ∈ h := by
        change (g₀ : Y →L[ℝ] Y) * A * (g₀.symm : Y →L[ℝ] Y) - A ∈ h
        rw [sub_eq_add_neg]
        exact hh_lie.2.2.1 _ (expGroup_conj_mem hh_lie hh_skew hg₀_exp hAh) _ (by simpa [neg_smul] using hh_lie.2.2.2.1 (-1) A hAh)
      have hB_fin : Module.Finite ℝ (LinearMap.range (B : Y →ₗ[ℝ] Y)) := by
        have hB_eq : B = (F₀ * A - A * F₀) * (g₀.symm : Y →L[ℝ] Y) := by
          have h1 : (g₀ : Y →L[ℝ] Y) * (g₀.symm : Y →L[ℝ] Y) = 1 := by ext z; exact g₀.apply_symm_apply z
          symm
          calc (F₀ * A - A * F₀) * (g₀.symm : Y →L[ℝ] Y)
              = (((g₀ : Y →L[ℝ] Y) + 1) * A - A * ((g₀ : Y →L[ℝ] Y) + 1)) * (g₀.symm : Y →L[ℝ] Y) := rfl
            _ = ((g₀ : Y →L[ℝ] Y) * A - A * (g₀ : Y →L[ℝ] Y)) * (g₀.symm : Y →L[ℝ] Y) := by noncomm_ring
            _ = (g₀ : Y →L[ℝ] Y) * A * (g₀.symm : Y →L[ℝ] Y) - A * ((g₀ : Y →L[ℝ] Y) * (g₀.symm : Y →L[ℝ] Y)) := by
                simp only [sub_mul, mul_assoc]
            _ = B := by rw [h1, mul_one]
        have := hF₀_fin
        let R1 := LinearMap.range (F₀ : Y →ₗ[ℝ] Y)
        let R2 := R1.map (A : Y →ₗ[ℝ] Y)
        have : Module.Finite ℝ R2 := finite_submodule_map (A : Y →ₗ[ℝ] Y) R1
        have hR12_fin : Module.Finite ℝ (↥(R1 ⊔ R2)) := by
          let addM : (R1 × R2) →ₗ[ℝ] ↥(R1 ⊔ R2) :=
            { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
              map_add' := fun a b => Subtype.ext (by
                change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) = (a.1.1 + a.2.1) + (b.1.1 + b.2.1); abel)
              map_smul' := fun c a => Subtype.ext (by
                change c • a.1.1 + c • a.2.1 = c • (a.1.1 + a.2.1); rw [smul_add]) }
          refine Module.Finite.of_surjective addM ?_
          rintro ⟨z, hz⟩; rw [Submodule.mem_sup] at hz; obtain ⟨a, ha, b, hb, rfl⟩ := hz
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
        have := hR12_fin
        have hle : LinearMap.range (B : Y →ₗ[ℝ] Y) ≤ R1 ⊔ R2 := by
          rintro _ ⟨y, rfl⟩
          rw [hB_eq]
          change F₀ (A (g₀.symm y)) - A (F₀ (g₀.symm y)) ∈ R1 ⊔ R2
          rw [sub_eq_add_neg]
          exact Submodule.add_mem_sup ⟨A (g₀.symm y), rfl⟩
            (Submodule.neg_mem R2 ⟨F₀ (g₀.symm y), ⟨g₀.symm y, rfl⟩, rfl⟩)
        exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
      -- Pick a unit vector `y ∈ ker B`, conjugate `B` by `h_tr ∈ expGroup h` sending `y ↦ y₀`!
      have hkerB_ne : LinearMap.ker (B : Y →ₗ[ℝ] Y) ≠ ⊥ := by
        intro hbot; apply hInfY
        have := hB_fin
        exact Module.Finite.of_injective (B : Y →ₗ[ℝ] Y).rangeRestrict
          (fun a b hab => by
            have : a - b ∈ LinearMap.ker (B : Y →ₗ[ℝ] Y) := by
              change B (a - b) = 0; rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val hab)
            rw [hbot] at this; exact sub_eq_zero.1 this)
      rw [Submodule.ne_bot_iff] at hkerB_ne
      obtain ⟨w, hw_ker, hw_ne⟩ := hkerB_ne
      have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
      set y₁ : Y := ‖w‖⁻¹ • w
      have hy₁1 : ‖y₁‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwpos, inv_mul_cancel₀ hwpos.ne']
      have hBy₁ : B y₁ = 0 := by
        have hw0 : B w = 0 := hw_ker
        change B (‖w‖⁻¹ • w) = 0; rw [map_smul, hw0, smul_zero]
      obtain ⟨Ttr, hTtr_exp, hTtr_map⟩ := expGroup_transitive hdimY hUSY hΛ hh_lie hh_skew hh_uit hBCH y₁ y₀ hy₁1 hy₀
      let B' : Y →L[ℝ] Y := (Ttr : Y →L[ℝ] Y) * B * (Ttr.symm : Y →L[ℝ] Y)
      have hB'_iso : B' ∈ isotropySet h y₀ :=
        ⟨expGroup_conj_mem hh_lie hh_skew hTtr_exp hB_mem, by
          change Ttr (B (Ttr.symm y₀)) = 0
          rw [show Ttr.symm y₀ = y₁ by rw [← hTtr_map, Ttr.symm_apply_apply], hBy₁, map_zero]⟩
      have hB'_ne : B' ≠ 0 := fun h0 => hB_ne (by
        ext y; have := DFunLike.congr_fun h0 (Ttr y)
        change Ttr (B (Ttr.symm (Ttr y))) = 0 at this
        rw [Ttr.symm_apply_apply] at this; exact Ttr.injective (this.trans (map_zero Ttr).symm))
      have hB'_fin : Module.Finite ℝ (LinearMap.range (B' : Y →ₗ[ℝ] Y)) := by
        have := hB_fin
        have hle : LinearMap.range (B' : Y →ₗ[ℝ] Y) ≤
            (LinearMap.range (B : Y →ₗ[ℝ] Y)).map (Ttr : Y →ₗ[ℝ] Y) := by
          rintro _ ⟨y, rfl⟩; exact ⟨B (Ttr.symm y), ⟨Ttr.symm y, rfl⟩, rfl⟩
        have : Module.Finite ℝ ((LinearMap.range (B : Y →ₗ[ℝ] Y)).map (Ttr : Y →ₗ[ℝ] Y)) :=
          finite_submodule_map (Ttr : Y →ₗ[ℝ] Y) (LinearMap.range (B : Y →ₗ[ℝ] Y))
        exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
      -- Finite-rank elements of `isotropySet h y₀` form an ideal containing nonzero `B'`, hence all of `su(2)`!
      let I : Submodule ℝ (Y →L[ℝ] Y) :=
        { carrier := {S | S ∈ isotropySet h y₀ ∧ Module.Finite ℝ (LinearMap.range (S : Y →ₗ[ℝ] Y))}
          zero_mem' := ⟨⟨hh_lie.2.1, rfl⟩, by
            have : LinearMap.range ((0 : Y →L[ℝ] Y) : Y →ₗ[ℝ] Y) = ⊥ := by
              rw [Submodule.eq_bot_iff]; rintro _ ⟨y, rfl⟩; rfl
            rw [this]; infer_instance⟩
          add_mem' := fun {S₁ S₂} h1 h2 =>
            ⟨⟨hh_lie.2.2.1 S₁ h1.1.1 S₂ h2.1.1, by simp [h1.1.2, h2.1.2]⟩, by
              have := h1.2; have := h2.2
              have hle : LinearMap.range ((S₁ + S₂ : Y →L[ℝ] Y) : Y →ₗ[ℝ] Y) ≤
                  LinearMap.range (S₁ : Y →ₗ[ℝ] Y) ⊔ LinearMap.range (S₂ : Y →ₗ[ℝ] Y) := by
                rintro _ ⟨y, rfl⟩; exact Submodule.add_mem_sup ⟨y, rfl⟩ ⟨y, rfl⟩
              let addM : (LinearMap.range (S₁ : Y →ₗ[ℝ] Y) × LinearMap.range (S₂ : Y →ₗ[ℝ] Y)) →ₗ[ℝ]
                  ↥(LinearMap.range (S₁ : Y →ₗ[ℝ] Y) ⊔ LinearMap.range (S₂ : Y →ₗ[ℝ] Y)) :=
                { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
                  map_add' := fun a b => Subtype.ext (by
                    change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) = (a.1.1 + a.2.1) + (b.1.1 + b.2.1); abel)
                  map_smul' := fun c a => Subtype.ext (by
                    change c • a.1.1 + c • a.2.1 = c • (a.1.1 + a.2.1); rw [smul_add]) }
              have : Module.Finite ℝ ↥(LinearMap.range (S₁ : Y →ₗ[ℝ] Y) ⊔ LinearMap.range (S₂ : Y →ₗ[ℝ] Y)) :=
                Module.Finite.of_surjective addM (by
                  rintro ⟨z, hz⟩; rw [Submodule.mem_sup] at hz; obtain ⟨a, ha, b, hb, rfl⟩ := hz
                  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)
              exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)⟩
          smul_mem' := fun c S hS =>
            ⟨⟨hh_lie.2.2.2.1 c S hS.1.1, by simp [hS.1.2]⟩, by
              have := hS.2
              have hle : LinearMap.range ((c • S : Y →L[ℝ] Y) : Y →ₗ[ℝ] Y) ≤ LinearMap.range (S : Y →ₗ[ℝ] Y) := by
                rintro _ ⟨y, rfl⟩; exact Submodule.smul_mem _ c ⟨y, rfl⟩
              exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)⟩ }
      have hI_ideal : ∀ S ∈ ({j₁, j₂, j₃} : Set (Y →L[ℝ] Y)), ∀ T ∈ I, opBracket S T ∈ I := by
        intro S hS T hT
        have hS_iso : S ∈ isotropySet h y₀ := by rcases hS with rfl | rfl | rfl <;> assumption
        refine ⟨(isNormClosedLieSubalgebra_isotropySet hh_lie).2.2.2.2 S hS_iso T hT.1, ?_⟩
        have := hT.2
        let R1 := LinearMap.range (T : Y →ₗ[ℝ] Y)
        let R2 := R1.map (S : Y →ₗ[ℝ] Y)
        have : Module.Finite ℝ R2 := finite_submodule_map (S : Y →ₗ[ℝ] Y) R1
        let addM : (R2 × R1) →ₗ[ℝ] ↥(R2 ⊔ R1) :=
          { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
            map_add' := fun a b => Subtype.ext (by
              change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) = (a.1.1 + a.2.1) + (b.1.1 + b.2.1); abel)
            map_smul' := fun c a => Subtype.ext (by
              change c • a.1.1 + c • a.2.1 = c • (a.1.1 + a.2.1); rw [smul_add]) }
        have : Module.Finite ℝ ↥(R2 ⊔ R1) := Module.Finite.of_surjective addM (by
          rintro ⟨z, hz⟩; rw [Submodule.mem_sup] at hz; obtain ⟨a, ha, b, hb, rfl⟩ := hz
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)
        have hle : LinearMap.range (opBracket S T : Y →ₗ[ℝ] Y) ≤ R2 ⊔ R1 := by
          rintro _ ⟨y, rfl⟩
          change S (T y) - T (S y) ∈ R2 ⊔ R1
          rw [sub_eq_add_neg]
          exact Submodule.add_mem_sup ⟨T y, ⟨y, rfl⟩, rfl⟩ (Submodule.neg_mem R1 ⟨S y, rfl⟩)
        exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
      -- Express `B' = a₁ j₁ + a₂ j₂ + a₃ j₃` (since `j₁, j₂, j₃` span 3-dim `isotropySet h y₀`)!
      have hj_li : LinearIndependent ℝ ![j₁, j₂, j₃] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        -- Bracket with `j₁`, `j₂`, `j₃`:
        have h0 : c 0 • j₁ + c 1 • j₂ + c 2 • j₃ = 0 := by simpa [Fin.sum_univ_three] using hc
        have hbr : ∀ A B C : Y →L[ℝ] Y, ∀ a b d : ℝ,
            opBracket A (a • j₁ + b • j₂ + d • j₃) =
              a • opBracket A j₁ + b • opBracket A j₂ + d • opBracket A j₃ := by
          intro A _ _ a b d; ext y; simp [opBracket, map_add, map_smul, smul_sub]; abel
        have hanti : ∀ A B : Y →L[ℝ] Y, opBracket A B = -opBracket B A := fun A B => by simp [opBracket]
        have hself : ∀ A : Y →L[ℝ] Y, opBracket A A = 0 := fun A => by simp [opBracket]
        have h1 : opBracket j₁ (c 0 • j₁ + c 1 • j₂ + c 2 • j₃) = (2 * c 1) • j₃ + (-2 * c 2) • j₂ := by
          rw [hbr j₁ j₁ j₁, hself, hbr12, hanti j₁ j₃, hbr31]; simp only [smul_zero, zero_add, smul_smul, ← neg_smul]
          congr 1 <;> [congr 1; congr 1] <;> ring
        have h1' : (2 * c 1) • j₃ + (-2 * c 2) • j₂ = 0 := by rw [← h1, h0]; simp [opBracket]
        have h1'' : opBracket j₁ ((2 * c 1) • j₃ + (-2 * c 2) • j₂) = (-4 * c 1) • j₂ + (-4 * c 2) • j₃ := by
          have hlin2 : opBracket j₁ ((2 * c 1) • j₃ + (-2 * c 2) • j₂) =
              (2 * c 1) • opBracket j₁ j₃ + (-2 * c 2) • opBracket j₁ j₂ := by
            ext y; simp [opBracket, map_add, map_smul, smul_sub]; abel
          rw [hlin2, hanti j₁ j₃, hbr31, hbr12]; simp only [smul_smul, ← neg_smul]
          congr 1 <;> [congr 1; congr 1] <;> ring
        have h40 : (4 * c 0) • j₁ = 0 := by
          have hcomb : (4 : ℝ) • (c 0 • j₁ + c 1 • j₂ + c 2 • j₃) + ((-4 * c 1) • j₂ + (-4 * c 2) • j₃) = (4 * c 0) • j₁ := by
            simp only [smul_add, smul_smul]; module
          rw [← hcomb, h0, smul_zero, zero_add, ← h1'', h1']; simp [opBracket]
        have hc0 : c 0 = 0 := by
          have := (smul_eq_zero.1 h40).resolve_right hj₁ne; linarith
        rw [hc0, zero_smul, zero_add] at h0
        have h2 : opBracket j₂ (c 1 • j₂ + c 2 • j₃) = (2 * c 2) • j₁ := by
          have : opBracket j₂ (c 1 • j₂ + c 2 • j₃) = c 1 • opBracket j₂ j₂ + c 2 • opBracket j₂ j₃ := by
            ext y; simp [opBracket, map_add, map_smul, smul_sub]
          rw [this, hself, hbr23, smul_zero, zero_add, smul_smul, mul_comm]
        rw [h0, show opBracket j₂ 0 = 0 by simp [opBracket]] at h2
        have hc2 : c 2 = 0 := by
          have := (smul_eq_zero.1 h2.symm).resolve_right hj₁ne; linarith
        rw [hc2, zero_smul, add_zero] at h0
        have hc1 : c 1 = 0 := (smul_eq_zero.1 h0).resolve_right hj₂ne
        intro i; fin_cases i <;> assumption
      let K_L := lieSubmodule (isotropySet h y₀) (isNormClosedLieSubalgebra_isotropySet hh_lie)
      let eL : Fin 3 → K_L := ![⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩, ⟨j₃, hj₃⟩]
      have heL_li : LinearIndependent ℝ eL := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        exact Fintype.linearIndependent_iff.1 hj_li c (by
          have := congrArg Subtype.val hc
          simpa [Fin.sum_univ_three, eL] using this)
      have hspan_top : Submodule.span ℝ (Set.range eL) = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [finrank_span_eq_card heL_li, Fintype.card_fin, hdim3]
      have hB'_span : (⟨B', hB'_iso⟩ : K_L) ∈ Submodule.span ℝ (Set.range eL) := by rw [hspan_top]; trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hB'_span
      obtain ⟨c, hc⟩ := hB'_span
      have hB'_eq : c 0 • j₁ + c 1 • j₂ + c 2 • j₃ = B' := by
        have := congrArg Subtype.val hc
        simpa [Fin.sum_univ_three, eL] using this
      have hc_ne : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
        by_contra h0; push Not at h0
        rw [h0.1, h0.2.1, h0.2.2, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hB'_eq
        exact hB'_ne hB'_eq.symm
      have hj3_in_I : j₃ ∈ I :=
        (su2_ideal_contains_all hbr12 hbr23 hbr31 I hI_ideal hc_ne
          (hB'_eq.symm ▸ ⟨hB'_iso, hB'_fin⟩)).2.2
      -- `j₃ ∈ I` means `ran j₃` is finite-dimensional, so `ran j₃V` is finite-dimensional, forcing `HV` finite-dim!
      have hj3V_ran_fin : Module.Finite ℝ (LinearMap.range (j₃V : HV →ₗ[ℝ] HV)) := by
        have := hj3_in_I.2
        have : Module.Finite ℝ ((LinearMap.range (j₃ : Y →ₗ[ℝ] Y)).map osc.e.toLinearMap) :=
          finite_submodule_map osc.e.toLinearMap (LinearMap.range (j₃ : Y →ₗ[ℝ] Y))
        let emb : LinearMap.range (j₃V : HV →ₗ[ℝ] HV) →ₗ[ℝ]
            (LinearMap.range (j₃ : Y →ₗ[ℝ] Y)).map osc.e.toLinearMap :=
          { toFun := fun v => ⟨v.1.1, by
              obtain ⟨w, hw⟩ := v.2
              refine ⟨j₃ (osc.e.symm w.1), ⟨osc.e.symm w.1, rfl⟩, ?_⟩
              exact congrArg Subtype.val hw⟩
            map_add' := fun _ _ => Subtype.ext rfl
            map_smul' := fun _ _ => Subtype.ext rfl }
        exact Module.Finite.of_injective emb fun a b h => by
          have hval : (emb a).1 = (emb b).1 := congrArg Subtype.val h
          exact Subtype.ext (Subtype.ext hval)
      -- Since both `ker j₃V` and `ran j₃V` are finite-dim, `HV` is finite-dim, contradicting `hHV_inf`!
      have := hker3_fin; have := hj3V_ran_fin
      have hquot : Module.Finite ℝ (HV ⧸ LinearMap.ker (j₃V : HV →ₗ[ℝ] HV)) :=
        Module.Finite.equiv (j₃V : HV →ₗ[ℝ] HV).quotKerEquivRange.symm
      exact hHV_inf (Module.Finite.of_submodule_quotient (LinearMap.ker (j₃V : HV →ₗ[ℝ] HV)))
  intro hfin
  exact hP _ X hInf hUS hΛ₀ hg_lie hg_skew hg_uit hx₀ hfin rfl

end MainA15

end MicrotransitiveBanachSpacesAreHilbert.Problem15

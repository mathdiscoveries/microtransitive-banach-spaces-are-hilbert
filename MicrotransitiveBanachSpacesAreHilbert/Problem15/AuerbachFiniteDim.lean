/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Auerbach–Mazur Finite-Dimensional Transitive Norm Theorem (`C8a`)

Pure-kernel proof (zero external citations) of `AuerbachMazurFiniteDimMT`
(`Problem15/HeadlineDefs.lean`): every finite-dimensional real or complex
(`[RCLike 𝕜]`) normed space `E` whose linear isometry group `E ≃ₗᵢ[𝕜] E` acts
transitively on its unit sphere is isometric to a `𝕜`-Hilbert space.

Proof outline:
1. Handle `Subsingleton E` with the zero inner product and `LinearIsometryEquiv.refl`.
2. For `Nontrivial E`, consider the linear isometry group
   `S := { T : E →L[𝕜] E // ∀ x : E, ‖T x‖ = ‖x‖ }`.
   Because `E` is finite-dimensional over `𝕜`, `E →L[𝕜] E` is proper, `S` is a
   closed subset of the closed unit ball (hence compact Hausdorff), every `T ∈ S`
   is injective hence bijective (giving a `Group S` structure), multiplication is
   continuous, and inversion is continuous via the compact-to-T2 graph projection
   `Continuous.homeoOfEquivCompactToT2`, making `S` a compact Hausdorff
   topological group.
3. Equip `S` with the Borel σ-algebra and normalized left-invariant Haar
   probability measure `μ := MeasureTheory.Measure.haarMeasure K₀` on
   `K₀ = PositiveCompacts.univ`, and average a finite-basis Hermitian form `B₀`
   via `B x y := ∫ g : S, B₀ (g⁻¹.1 x) (g⁻¹.1 y) ∂μ`.
   Left-invariance (`MeasureTheory.integral_mul_left_eq_self`) gives
   `B (h.1 x) (h.1 y) = B x y` for every `h : S`; compactness of `S` yields
   strict positivity `0 < RCLike.re (B x x)` for `x ≠ 0`.
4. Normalize `B'` so `RCLike.re (B' e₀ e₀) = 1` at a unit vector `e₀`.
   Sphere-transitivity + `S`-invariance + homogeneity give `RCLike.re (B' x x) = ‖x‖²`
   for all `x : E`.
5. Package `B'` on a thin wrapper `AuerbachHilbert E` via `InnerProductSpace.Core`
   (avoiding norm-instance diamonds) to obtain a complete `𝕜`-Hilbert space
   linearly isometric to `E`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology MeasureTheory

universe u

/-- Thin wrapper around `E` carrying the Hilbert norm induced by the Haar-averaged
inner product without colliding with `E`'s original `NormedAddCommGroup` instance. -/
structure AuerbachHilbert (E : Type u) where
  val : E

namespace AuerbachHilbert

variable {𝕜 : Type} [RCLike 𝕜] {E : Type u} [AddCommGroup E] [Module 𝕜 E]

instance : Zero (AuerbachHilbert E) := ⟨⟨0⟩⟩
instance : Add (AuerbachHilbert E) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (AuerbachHilbert E) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (AuerbachHilbert E) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul 𝕜 (AuerbachHilbert E) := ⟨fun r x => ⟨r • x.val⟩⟩

omit [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] in
@[ext]
theorem ext {x y : AuerbachHilbert E} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup (AuerbachHilbert E) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.val)
  add_comm a b := ext (add_comm a.val b.val)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)

instance : Module 𝕜 (AuerbachHilbert E) where
  one_smul a := ext (one_smul 𝕜 a.val)
  mul_smul r s a := ext (mul_smul r s a.val)
  smul_zero r := ext (smul_zero r)
  smul_add r a b := ext (smul_add r a.val b.val)
  add_smul r s a := ext (add_smul r s a.val)
  zero_smul a := ext (zero_smul 𝕜 a.val)

end AuerbachHilbert

/-- Pure-kernel discharge of **C8a** (`AuerbachMazurFiniteDimMT`): every
finite-dimensional real or complex normed space whose linear isometry group acts
transitively on its unit sphere is isometric to a Hilbert space. -/
theorem auerbachMazurFiniteDimMT_pure : AuerbachMazurFiniteDimMT.{u} := by
  intro 𝕜 _ E _ _ _ hTrans
  have : ProperSpace E := FiniteDimensional.proper 𝕜 E
  by_cases hnt : Nontrivial E
  · -- Step 1: Compact Hausdorff topological group of linear isometries `S`
    have : Module.Finite 𝕜 (E →L[𝕜] E) :=
      Module.Finite.equiv
        (LinearMap.toContinuousLinearMap : (E →ₗ[𝕜] E) ≃ₗ[𝕜] (E →L[𝕜] E))
    have : ProperSpace (E →L[𝕜] E) := FiniteDimensional.proper 𝕜 (E →L[𝕜] E)
    let Sset : Set (E →L[𝕜] E) := { T : E →L[𝕜] E | ∀ x : E, ‖T x‖ = ‖x‖ }
    have hS_closed : IsClosed Sset := by
      have hEq : Sset = ⋂ x : E, { T : E →L[𝕜] E | ‖T x‖ = ‖x‖ } := by
        ext T
        simp [Sset]
      rw [hEq]
      exact isClosed_iInter fun x =>
        isClosed_eq ((ContinuousLinearMap.apply 𝕜 E x).continuous.norm) continuous_const
    have hS_sub : Sset ⊆ Metric.closedBall (0 : E →L[𝕜] E) 1 := by
      intro T hT
      rw [Metric.mem_closedBall, dist_zero_right]
      exact T.opNorm_le_bound zero_le_one fun x => by rw [one_mul, hT x]
    have hS_compact : IsCompact Sset :=
      (isCompact_closedBall (0 : E →L[𝕜] E) 1).of_isClosed_subset hS_closed hS_sub
    let S := Sset
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
    -- Group structure on `S`: every norm-preserving endomorphism on finite-dim `E` is bijective
    have hbij_of_mem : ∀ a : S, Function.Bijective a.1.toLinearMap := by
      intro a
      have hinj : Function.Injective a.1.toLinearMap := by
        intro x y hxy
        have h0 : a.1 (x - y) = 0 := by
          change a.1.toLinearMap (x - y) = 0
          rw [map_sub, hxy, sub_self]
        have hn : ‖x - y‖ = 0 := by rw [← a.2 (x - y), h0, norm_zero]
        exact sub_eq_zero.mp (norm_eq_zero.mp hn)
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let invCLM : S → E →L[𝕜] E := fun a =>
      (LinearEquiv.ofBijective a.1.toLinearMap (hbij_of_mem a)).symm.toLinearMap.toContinuousLinearMap
    have h_mul_inv_apply : ∀ (a : S) (x : E), a.1 (invCLM a x) = x := fun a x =>
      (LinearEquiv.ofBijective a.1.toLinearMap (hbij_of_mem a)).apply_symm_apply x
    have h_inv_mul_apply : ∀ (a : S) (x : E), invCLM a (a.1 x) = x := fun a x =>
      (LinearEquiv.ofBijective a.1.toLinearMap (hbij_of_mem a)).symm_apply_apply x
    have h_inv_norm : ∀ (a : S) (x : E), ‖invCLM a x‖ = ‖x‖ := fun a x => by
      rw [← a.2 (invCLM a x), h_mul_inv_apply a x]
    let : Group S :=
      { one := ⟨1, fun x => by simp⟩
        mul := fun a b => ⟨a.1 * b.1, fun x => by rw [mul_apply_eq_comp, a.2, b.2]⟩
        inv := fun a => ⟨invCLM a, h_inv_norm a⟩
        mul_assoc := fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1)
        one_mul := fun a => Subtype.ext (one_mul a.1)
        mul_one := fun a => Subtype.ext (mul_one a.1)
        inv_mul_cancel := fun a => Subtype.ext <| by
          ext x
          change (invCLM a * a.1) x = (1 : E →L[𝕜] E) x
          rw [mul_apply_eq_comp, one_apply_eq_self]
          exact h_inv_mul_apply a x }
    have hmul_cont : Continuous (fun p : S × S => p.1 * p.2) :=
      (continuous_mul.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    -- Continuity of inversion via compact-to-T2 graph projection
    have hinv_cont : Continuous (fun a : S => a⁻¹) := by
      let Γset : Set (S × S) := { p : S × S | p.1 * p.2 = 1 }
      have hΓ_closed : IsClosed Γset := isClosed_eq hmul_cont continuous_const
      have : CompactSpace Γset := isCompact_iff_compactSpace.mp hΓ_closed.isCompact
      let eΓ : Γset ≃ S :=
        { toFun := fun p => p.1.1
          invFun := fun a => ⟨(a, a⁻¹), mul_inv_cancel a⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ =>
            Subtype.ext (Prod.ext rfl (eq_inv_of_mul_eq_one_right hab).symm)
          right_inv := fun _ => rfl }
      have heΓ : Continuous eΓ := continuous_fst.comp continuous_subtype_val
      let hΓ : Γset ≃ₜ S := heΓ.homeoOfEquivCompactToT2
      exact (continuous_snd.comp continuous_subtype_val).comp hΓ.continuous_invFun
    have : IsTopologicalGroup S :=
      { continuous_mul := hmul_cont
        continuous_inv := hinv_cont }
    -- Step 2: Borel measurable space + probability left-Haar measure on `S`
    let : MeasurableSpace S := borel S
    have : BorelSpace S := ⟨rfl⟩
    have : MeasurableMul S :=
      ⟨fun c => (continuous_const.mul continuous_id).measurable,
       fun c => (continuous_id.mul continuous_const).measurable⟩
    let K₀ : TopologicalSpace.PositiveCompacts S :=
      ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
    let μ : Measure S := Measure.haarMeasure K₀
    have hμ_univ : μ Set.univ = 1 := Measure.haarMeasure_self
    have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
    have : μ.IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure K₀
    -- Step 3: Auxiliary finite-basis Hermitian form `B₀` and Haar average `B`
    let b := Module.finBasis 𝕜 E
    let B₀ : E → E → 𝕜 := fun x y => ∑ i, starRingEnd 𝕜 (b.repr x i) * b.repr y i
    have hcoord_cont : ∀ i, Continuous (fun x : E => b.repr x i) := fun i => by
      have h : (fun x : E => b.repr x i) = ⇑(b.coord i) := by ext x; rfl
      rw [h]
      exact LinearMap.continuous_of_finiteDimensional (b.coord i)
    have hB₀_cont : ∀ x y : E, Continuous (fun g : S => B₀ (g⁻¹.1 x) (g⁻¹.1 y)) := by
      intro x y
      have hact : ∀ z : E, Continuous (fun g : S => g⁻¹.1 z) := fun z =>
        ((ContinuousLinearMap.apply 𝕜 E z).continuous.comp continuous_subtype_val).comp
          continuous_inv
      refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_
      · exact RCLike.continuous_conj.comp ((hcoord_cont i).comp (hact x))
      · exact (hcoord_cont i).comp (hact y)
    have hInt : ∀ {F : Type} [NormedAddCommGroup F] {f : S → F},
        Continuous f → Integrable f μ := fun hf =>
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hB₀_conj : ∀ u v : E, starRingEnd 𝕜 (B₀ v u) = B₀ u v := by
      intro u v
      simp only [B₀, map_sum, map_mul, RCLike.conj_conj, mul_comm]
    have hB₀_add : ∀ u₁ u₂ v : E, B₀ (u₁ + u₂) v = B₀ u₁ v + B₀ u₂ v := by
      intro u₁ u₂ v
      simp only [B₀, map_add, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hB₀_smul : ∀ (r : 𝕜) (u v : E), B₀ (r • u) v = starRingEnd 𝕜 r * B₀ u v := by
      intro r u v
      simp only [B₀, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul,
        mul_assoc, ← Finset.mul_sum]
    have hB₀_re : ∀ u : E, RCLike.re (B₀ u u) = ∑ i, ‖b.repr u i‖ ^ 2 := by
      intro u
      simp only [B₀, map_sum, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hB₀_re_nonneg : ∀ u : E, 0 ≤ RCLike.re (B₀ u u) := fun u => by
      rw [hB₀_re]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    have hB₀_re_pos : ∀ {u : E}, u ≠ 0 → 0 < RCLike.re (B₀ u u) := by
      intro u hu
      rw [hB₀_re]
      have hrepr : b.repr u ≠ 0 := fun h0 => hu (b.repr.injective (by simp [h0]))
      have hex : ∃ i, b.repr u i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hrepr (Finsupp.ext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    let B : E → E → 𝕜 := fun x y => ∫ g : S, B₀ (g⁻¹.1 x) (g⁻¹.1 y) ∂μ
    have hB_conj : ∀ x y : E, starRingEnd 𝕜 (B y x) = B x y := by
      intro x y
      have hcomm := RCLike.conjCLE.integral_comp_comm (μ := μ)
        (fun g : S => B₀ (g⁻¹.1 y) (g⁻¹.1 x))
      change RCLike.conjCLE (∫ g : S, B₀ (g⁻¹.1 y) (g⁻¹.1 x) ∂μ) = _
      rw [← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      exact hB₀_conj (g⁻¹.1 x) (g⁻¹.1 y)
    have hB_add : ∀ x₁ x₂ y : E, B (x₁ + x₂) y = B x₁ y + B x₂ y := by
      intro x₁ x₂ y
      have hpoint : (fun g : S => B₀ (g⁻¹.1 (x₁ + x₂)) (g⁻¹.1 y)) =
          fun g : S => B₀ (g⁻¹.1 x₁) (g⁻¹.1 y) + B₀ (g⁻¹.1 x₂) (g⁻¹.1 y) := by
        ext g
        rw [map_add, hB₀_add]
      change ∫ g : S, B₀ (g⁻¹.1 (x₁ + x₂)) (g⁻¹.1 y) ∂μ = _
      rw [hpoint]
      exact integral_add (hInt (hB₀_cont x₁ y)) (hInt (hB₀_cont x₂ y))
    have hB_smul : ∀ (r : 𝕜) (x y : E), B (r • x) y = starRingEnd 𝕜 r * B x y := by
      intro r x y
      have hpoint : (fun g : S => B₀ (g⁻¹.1 (r • x)) (g⁻¹.1 y)) =
          fun g : S => starRingEnd 𝕜 r * B₀ (g⁻¹.1 x) (g⁻¹.1 y) := by
        ext g
        rw [map_smul, hB₀_smul]
      change ∫ g : S, B₀ (g⁻¹.1 (r • x)) (g⁻¹.1 y) ∂μ = _
      rw [hpoint, integral_const_mul]
    have hB_re : ∀ x : E, RCLike.re (B x x) = ∫ g : S, RCLike.re (B₀ (g⁻¹.1 x) (g⁻¹.1 x)) ∂μ := by
      intro x
      exact (RCLike.reCLM.integral_comp_comm (hInt (hB₀_cont x x))).symm
    have hB_re_pos : ∀ {x : E}, x ≠ 0 → 0 < RCLike.re (B x x) := by
      intro x hx
      rw [hB_re]
      have hcont_re : Continuous (fun g : S => RCLike.re (B₀ (g⁻¹.1 x) (g⁻¹.1 x))) :=
        RCLike.continuous_re.comp (hB₀_cont x x)
      obtain ⟨g₀, -, hg₀⟩ :=
        isCompact_univ.exists_isMinOn ⟨(1 : S), Set.mem_univ _⟩ hcont_re.continuousOn
      let m : ℝ := RCLike.re (B₀ (g₀⁻¹.1 x) (g₀⁻¹.1 x))
      have hm_pos : 0 < m := by
        apply hB₀_re_pos
        intro h0
        have hn : ‖x‖ = 0 := by rw [← g₀⁻¹.2 x, h0, norm_zero]
        exact hx (norm_eq_zero.mp hn)
      have hle : (∫ _ : S, m ∂μ) ≤ ∫ g : S, RCLike.re (B₀ (g⁻¹.1 x) (g⁻¹.1 x)) ∂μ :=
        integral_mono (integrable_const m) (hInt hcont_re) fun g => hg₀ (Set.mem_univ g)
      have hconst : (∫ _ : S, m ∂μ) = m := by
        simp [integral_const, Measure.real, hμ_univ]
      linarith
    have hB_inv : ∀ (h : S) (x y : E), B (h.1 x) (h.1 y) = B x y := by
      intro h x y
      have hshift : (fun g : S => B₀ (g⁻¹.1 (h.1 x)) (g⁻¹.1 (h.1 y))) =
          fun g : S => B₀ ((h⁻¹ * g)⁻¹.1 x) ((h⁻¹ * g)⁻¹.1 y) := by
        ext g
        have heq : (h⁻¹ * g)⁻¹ = g⁻¹ * h := by rw [mul_inv_rev, inv_inv]
        rw [heq]
        rfl
      change ∫ g : S, B₀ (g⁻¹.1 (h.1 x)) (g⁻¹.1 (h.1 y)) ∂μ = _
      rw [hshift]
      exact integral_mul_left_eq_self (fun g : S => B₀ (g⁻¹.1 x) (g⁻¹.1 y)) h⁻¹
    -- Step 4: Normalize at a unit vector `e₀` and apply sphere transitivity
    obtain ⟨w, hw0⟩ := exists_ne (0 : E)
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let e₀ : E := (RCLike.ofReal ‖w‖⁻¹ : 𝕜) • w
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hwpos.le),
        inv_mul_cancel₀ hwpos.ne']
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at he₀_norm
      exact zero_ne_one he₀_norm
    let c : ℝ := RCLike.re (B e₀ e₀)
    have hc_pos : 0 < c := hB_re_pos he₀_ne
    let B' : E → E → 𝕜 := fun x y => (RCLike.ofReal c⁻¹ : 𝕜) * B x y
    have hB'_conj : ∀ x y : E, starRingEnd 𝕜 (B' y x) = B' x y := by
      intro x y
      simp only [B', map_mul, RCLike.conj_ofReal, hB_conj]
    have hB'_add : ∀ x₁ x₂ y : E, B' (x₁ + x₂) y = B' x₁ y + B' x₂ y := by
      intro x₁ x₂ y
      simp only [B', hB_add, mul_add]
    have hB'_smul : ∀ (r : 𝕜) (x y : E), B' (r • x) y = starRingEnd 𝕜 r * B' x y := by
      intro r x y
      simp only [B', hB_smul]
      ring
    have hB'_smul_right : ∀ (r : 𝕜) (x y : E), B' x (r • y) = r * B' x y := by
      intro r x y
      rw [← hB'_conj, hB'_smul, map_mul, RCLike.conj_conj, hB'_conj]
    have hB'_unit : ∀ u : E, ‖u‖ = 1 → RCLike.re (B' u u) = 1 := by
      intro u hu
      obtain ⟨T, hTe⟩ := hTrans e₀ u he₀_norm hu
      let h : S := ⟨T.toContinuousLinearEquiv.toContinuousLinearMap, fun z => T.norm_map z⟩
      have hhe : h.1 e₀ = u := hTe
      change RCLike.re ((RCLike.ofReal c⁻¹ : 𝕜) * B u u) = 1
      rw [← hhe, hB_inv h e₀ e₀, RCLike.re_ofReal_mul]
      exact inv_mul_cancel₀ hc_pos.ne'
    have hB'_norm : ∀ x : E, RCLike.re (B' x x) = ‖x‖ ^ 2 := by
      intro x
      by_cases hx : x = 0
      · subst hx
        have h0 : B' 0 0 = 0 := by
          have := hB'_smul 0 0 0
          simpa using this
        rw [h0, map_zero, norm_zero, zero_pow two_ne_zero]
      · have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let u : E := (RCLike.ofReal ‖x‖⁻¹ : 𝕜) • x
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hnpos.le),
            inv_mul_cancel₀ hnpos.ne']
        have hx_eq : x = (RCLike.ofReal ‖x‖ : 𝕜) • u := by
          rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hnpos.ne', RCLike.ofReal_one, one_smul]
        conv_lhs => rw [hx_eq]
        rw [hB'_smul, hB'_smul_right, RCLike.conj_ofReal, ← mul_assoc, ← RCLike.ofReal_mul,
          ← sq, RCLike.re_ofReal_mul, hB'_unit u hu_norm, mul_one]
    -- Step 5: Package `AuerbachHilbert E` as a complete `𝕜`-Hilbert space isometric to `E`
    let cd : InnerProductSpace.Core 𝕜 (AuerbachHilbert E) :=
      { inner := fun x y => B' x.val y.val
        conj_inner_symm := fun x y => hB'_conj x.val y.val
        re_inner_nonneg := fun x => by
          rw [hB'_norm]
          exact sq_nonneg _
        add_left := fun x y z => hB'_add x.val y.val z.val
        smul_left := fun x y r => hB'_smul r x.val y.val
        definite := fun x hx => by
          have hre : RCLike.re (B' x.val x.val) = 0 := by
            change B' x.val x.val = 0 at hx
            rw [hx, map_zero]
          rw [hB'_norm] at hre
          have hn : ‖x.val‖ = 0 := sq_eq_zero_iff.mp hre
          exact AuerbachHilbert.ext (norm_eq_zero.mp hn) }
    let : NormedAddCommGroup (AuerbachHilbert E) := cd.toNormedAddCommGroup
    let : NormedSpace 𝕜 (AuerbachHilbert E) :=
      { norm_smul_le := fun r x => by
          change Real.sqrt (RCLike.re (B' (r • x.val) (r • x.val))) ≤
            ‖r‖ * Real.sqrt (RCLike.re (B' x.val x.val))
          rw [hB'_norm (r • x.val), hB'_norm x.val, norm_smul,
            Real.sqrt_sq (mul_nonneg (norm_nonneg r) (norm_nonneg x.val)),
            Real.sqrt_sq (norm_nonneg x.val)] }
    let : InnerProductSpace 𝕜 (AuerbachHilbert E) :=
      { toNormedSpace := inferInstance
        inner := fun x y => B' x.val y.val
        norm_sq_eq_re_inner := fun x => by
          change (Real.sqrt (RCLike.re (B' x.val x.val))) ^ 2 = RCLike.re (B' x.val x.val)
          exact Real.sq_sqrt (cd.re_inner_nonneg x)
        conj_inner_symm := cd.conj_inner_symm
        add_left := cd.add_left
        smul_left := cd.smul_left }
    let e : E ≃ₗᵢ[𝕜] AuerbachHilbert E :=
      { toFun := AuerbachHilbert.mk
        invFun := AuerbachHilbert.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        norm_map' := fun x => by
          change Real.sqrt (RCLike.re (B' x x)) = ‖x‖
          rw [hB'_norm x, Real.sqrt_sq (norm_nonneg x)] }
    have : Module.Finite 𝕜 (AuerbachHilbert E) := Module.Finite.equiv e.toLinearEquiv
    have : ProperSpace (AuerbachHilbert E) := FiniteDimensional.proper 𝕜 (AuerbachHilbert E)
    exact ⟨AuerbachHilbert E, inferInstance, inferInstance, inferInstance, ⟨e⟩⟩
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    let : InnerProductSpace 𝕜 E :=
      { toNormedSpace := inferInstance
        inner := fun _ _ => 0
        norm_sq_eq_re_inner := fun x => by simp [Subsingleton.elim x 0]
        conj_inner_symm := fun _ _ => by simp
        add_left := fun _ _ _ => by simp
        smul_left := fun _ _ _ => by simp }
    exact ⟨E, inferInstance, inferInstance, inferInstance, ⟨LinearIsometryEquiv.refl 𝕜 E⟩⟩

end MicrotransitiveBanachSpacesAreHilbert.Problem15

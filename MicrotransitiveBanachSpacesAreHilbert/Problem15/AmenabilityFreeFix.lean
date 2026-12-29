/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.StatementDefs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Tactic

/-!
# Part II Proposition A2.2 & Lemma A2.1: Amenability-Free 1-Complementation & Commuting Lifts (`AmenabilityFreeFix`)

Pure-kernel proofs (zero external citations):
1. `p15_amenability_free_fix`: On a real Banach space `Y` with equivalent real Hilbert structure
   `e : Y ≃L[ℝ] H` and an arbitrary subgroup `Γ ≤ Iso(Y)` preserving the `H`-inner product,
   the `H`-orthogonal projection `P_Fix` onto `Fix(Γ)` obeys `‖P_Fix‖ ≤ 1` (`= 1` when nontrivial),
   proved completely without amenability via the unique `H`-norm minimizer in the closed convex
   hull of the `Γ`-orbit (Alaoglu–Birkhoff).
2. `p15_commuting_lift_mean`: on a smooth real Banach space, assume a left-invariant mean on
   the isometry subgroup `H` and a map `E` satisfying the averaging formula against every
   functional. Then `E` is contractive, takes values in the commutant of `H`, fixes its elements,
   preserves `IsStateSkewHermitian` and satisfies `E S x = S x` when `x, S x ∈ Fix(H)`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open scoped InnerProductSpace InnerProduct

universe u

section AmenabilityFreeFix

/-- Closedness of `Fix(Γ)` in `Y`. -/
theorem isClosed_fixedSubspace
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Γ : Subgroup (Y ≃ₗᵢ[ℝ] Y)) :
    IsClosed (fixedSubspace Γ : Set Y) := by
  have hEq : (fixedSubspace Γ : Set Y) = ⋂ g ∈ Γ, {y : Y | g y = y} := by
    ext y
    simp [fixedSubspace]
  rw [hEq]
  refine isClosed_biInter fun g _ => isClosed_eq g.continuous continuous_id

/-- **Part II Proposition A2.2 (Amenability-Free 1-Complementation).**
Proved directly via Alaoglu–Birkhoff: for any `y : Y`, let `K := closure (convexHull ℝ (Γ · y))`.
Since `e(K)` is nonempty, closed, and convex in the Hilbert space `H`, it has a unique element
`e(z)` of minimal `H`-norm. Because every `g ∈ Γ` preserves `K` and preserves `‖e(·)‖_H`,
uniqueness forces `g z = z` (`z ∈ Fix(Γ)`). Moreover `z - PFix y` is orthogonal to `z` — in fact
`e(z) = P_F(e(y))` since every `g ∈ Γ` fixes `F` and preserves `⟪·, ·⟫_H`, so
`⟪e(w), f⟫_H = ⟪e(y), f⟫_H` for all `w ∈ K` and `f ∈ F`, giving `e(z) = P_F(e(y))`.
Since `‖w‖_Y ≤ ‖y‖_Y` on `K` (each `g ∈ Γ` is a `Y`-isometry and the ball is closed convex),
`‖PFix y‖_Y = ‖z‖_Y ≤ ‖y‖_Y`! -/
theorem p15_amenability_free_fix
    {Y H : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : Y ≃L[ℝ] H)
    (Γ : Subgroup (Y ≃ₗᵢ[ℝ] Y))
    (hΓH : ∀ g ∈ Γ, ∀ u v : Y, ⟪e (g u), e (g v)⟫_ℝ = ⟪e u, e v⟫_ℝ) :
    ∃ PFix : Y →L[ℝ] Y,
      PFix * PFix = PFix ∧
      (∀ y, PFix y ∈ fixedSubspace Γ) ∧
      (∀ y ∈ fixedSubspace Γ, PFix y = y) ∧
      (∀ y z, z ∈ fixedSubspace Γ → ⟪e (y - PFix y), e z⟫_ℝ = 0) ∧
      ‖PFix‖ ≤ 1 ∧
      ((∃ x ∈ fixedSubspace Γ, x ≠ 0) → ‖PFix‖ = 1) := by
  set F : Submodule ℝ H := (fixedSubspace Γ).map (e : Y →ₗ[ℝ] H) with hF_def
  have hF_closed : IsClosed (F : Set H) := by
    have hpre : (F : Set H) = e.symm ⁻¹' (fixedSubspace Γ : Set Y) := by
      ext h
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hh
        exact ⟨e.symm h, hh, e.apply_symm_apply h⟩
    rw [hpre]
    exact (isClosed_fixedSubspace Γ).preimage e.symm.continuous
  have : CompleteSpace F := hF_closed.completeSpace_coe
  let PF : H →L[ℝ] H := F.starProjection
  let PFix : Y →L[ℝ] Y := (e.symm : H →L[ℝ] Y).comp (PF.comp (e : Y →L[ℝ] H))
  have hmem_F : ∀ y : Y, e y ∈ F ↔ y ∈ fixedSubspace Γ := by
    intro y
    constructor
    · rintro ⟨w, hw, hwe⟩
      have : w = y := e.injective hwe
      rwa [← this]
    · intro hy
      exact ⟨y, hy, rfl⟩
  have hPFix_mem : ∀ y : Y, PFix y ∈ fixedSubspace Γ := by
    intro y
    rw [← hmem_F]
    change e (e.symm (PF (e y))) ∈ F
    rw [e.apply_symm_apply]
    exact Submodule.starProjection_apply_mem F (e y)
  have hPFix_fix : ∀ y ∈ fixedSubspace Γ, PFix y = y := by
    intro y hy
    change e.symm (PF (e y)) = y
    rw [Submodule.starProjection_eq_self_iff.mpr ((hmem_F y).mpr hy)]
    exact e.symm_apply_apply y
  have hPFix_idem : PFix * PFix = PFix := by
    ext y
    change PFix (PFix y) = PFix y
    exact hPFix_fix (PFix y) (hPFix_mem y)
  have hPFix_orth : ∀ y z, z ∈ fixedSubspace Γ → ⟪e (y - PFix y), e z⟫_ℝ = 0 := by
    intro y z hz
    rw [map_sub]
    change ⟪e y - e (e.symm (PF (e y))), e z⟫_ℝ = 0
    rw [e.apply_symm_apply]
    have hsub : e y - PF (e y) ∈ Fᗮ := Submodule.sub_starProjection_mem_orthogonal (e y)
    have h1 := (Submodule.mem_orthogonal F (e y - PF (e y))).mp hsub (e z) ((hmem_F z).mpr hz)
    rwa [real_inner_comm] at h1
  -- Key Alaoglu–Birkhoff norm bound: ‖PFix y‖ ≤ ‖y‖ for every y : Y
  have hPFix_norm_apply : ∀ y : Y, ‖PFix y‖ ≤ ‖y‖ := by
    intro y
    set Orb : Set Y := {w : Y | ∃ g ∈ Γ, w = g y}
    set K : Set Y := closure (convexHull ℝ Orb)
    set KH : Set H := e '' K
    have hKH_eq : KH = e.symm ⁻¹' K := by
      ext h
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro hh; exact ⟨e.symm h, hh, e.apply_symm_apply h⟩
    have hKH_closed : IsClosed KH := by
      rw [hKH_eq]; exact isClosed_closure.preimage e.symm.continuous
    have hKH_conv : Convex ℝ KH := by
      have hKc : Convex ℝ K := (convex_convexHull ℝ Orb).closure
      exact hKc.linear_image (e : Y →ₗ[ℝ] H)
    have hy_K : y ∈ K := subset_closure (subset_convexHull ℝ Orb ⟨1, Γ.one_mem, by simp⟩)
    have hKH_ne : KH.Nonempty := ⟨e y, y, hy_K, rfl⟩
    -- Unique H-norm minimizer in closed convex KH
    obtain ⟨h₀, hh₀_mem, hh₀_min⟩ :=
      exists_norm_eq_iInf_of_complete_convex hKH_ne hKH_closed.isComplete hKH_conv (0 : H)
    simp only [zero_sub, norm_neg] at hh₀_min
    rcases hh₀_mem with ⟨z₀, hz₀_K, rfl⟩
    -- Every g ∈ Γ preserves K
    have hK_inv : ∀ g ∈ Γ, ∀ w ∈ K, g w ∈ K := by
      intro g hg
      have hOrb_inv : ∀ w ∈ Orb, g w ∈ Orb := by
        rintro _ ⟨g', hg', rfl⟩
        exact ⟨g * g', Γ.mul_mem hg hg', rfl⟩
      have hHull_inv : (g : Y → Y) '' convexHull ℝ Orb ⊆ convexHull ℝ Orb := by
        change (g.toLinearEquiv : Y →ₗ[ℝ] Y) '' convexHull ℝ Orb ⊆ convexHull ℝ Orb
        rw [LinearMap.image_convexHull]
        refine convexHull_mono ?_
        rintro _ ⟨w, hw, rfl⟩
        exact hOrb_inv w hw
      have hPre : K ⊆ g ⁻¹' K := by
        have hCl : IsClosed (g ⁻¹' K) := isClosed_closure.preimage g.continuous
        refine hCl.closure_subset_iff.mpr ?_
        intro w hw
        exact subset_closure (hHull_inv ⟨w, hw, rfl⟩)
      exact fun w hw => hPre hw
    -- Every g ∈ Γ preserves H-norm on e(Y)
    have hΓH_norm : ∀ g ∈ Γ, ∀ w : Y, ‖e (g w)‖ = ‖e w‖ := by
      intro g hg w
      have hsq : ‖e (g w)‖ ^ 2 = ‖e w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        exact hΓH g hg w w
      nlinarith [norm_nonneg (e (g w)), norm_nonneg (e w)]
    -- Uniqueness of Hilbert norm minimizer forces z₀ ∈ Fix(Γ)
    have hz₀_fix : z₀ ∈ fixedSubspace Γ := by
      intro g hg
      have hgz_KH : e (g z₀) ∈ KH := ⟨g z₀, hK_inv g hg z₀ hz₀_K, rfl⟩
      have hmid_KH : (1 / 2 : ℝ) • e z₀ + (1 / 2 : ℝ) • e (g z₀) ∈ KH :=
        hKH_conv ⟨z₀, hz₀_K, rfl⟩ hgz_KH (by norm_num) (by norm_num) (by norm_num)
      have hmin_le : ‖e z₀‖ ≤ ‖(1 / 2 : ℝ) • e z₀ + (1 / 2 : ℝ) • e (g z₀)‖ := by
        rw [hh₀_min]
        exact ciInf_le ⟨(0 : ℝ), Set.forall_mem_range.mpr fun (w : KH) => norm_nonneg (w : H)⟩
          (⟨(1 / 2 : ℝ) • e z₀ + (1 / 2 : ℝ) • e (g z₀), hmid_KH⟩ : KH)
      have hpar := parallelogram_law_with_norm ℝ (e z₀) (e (g z₀))
      have hnorm_eq : ‖e (g z₀)‖ = ‖e z₀‖ := hΓH_norm g hg z₀
      have hsum_norm : ‖(1 / 2 : ℝ) • e z₀ + (1 / 2 : ℝ) • e (g z₀)‖ =
          (1 / 2 : ℝ) * ‖e z₀ + e (g z₀)‖ := by
        rw [← smul_add, norm_smul]
        norm_num
      rw [hsum_norm] at hmin_le
      have hdiff_zero : ‖e z₀ - e (g z₀)‖ = 0 := by
        nlinarith [norm_nonneg (e z₀), norm_nonneg (e z₀ + e (g z₀)),
                   norm_nonneg (e z₀ - e (g z₀))]
      have he_eq : e (g z₀) = e z₀ := (sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)).symm
      exact e.injective he_eq
    -- For every w ∈ K and f ∈ Fix(Γ), ⟪e w, e f⟫ = ⟪e y, e f⟫
    have hinner_const : ∀ f ∈ fixedSubspace Γ, ∀ w ∈ K, ⟪e w, e f⟫_ℝ = ⟪e y, e f⟫_ℝ := by
      intro f hf
      set S_f : Set Y := {w : Y | ⟪e w, e f⟫_ℝ = ⟪e y, e f⟫_ℝ}
      have hSf_closed : IsClosed S_f :=
        isClosed_eq (e.continuous.inner continuous_const) continuous_const
      have hSf_conv : Convex ℝ S_f := by
        intro a ha b hb s t hs ht hst
        change ⟪e (s • a + t • b), e f⟫_ℝ = ⟪e y, e f⟫_ℝ
        rw [map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
            real_inner_smul_left, ha, hb, ← add_mul, hst, one_mul]
      have hOrb_sub : Orb ⊆ S_f := by
        rintro _ ⟨g, hg, rfl⟩
        change ⟪e (g y), e f⟫_ℝ = ⟪e y, e f⟫_ℝ
        have hgf : g f = f := hf g hg
        conv_lhs => rw [← hgf]
        exact hΓH g hg y f
      exact hSf_closed.closure_subset_iff.mpr (convexHull_min hOrb_sub hSf_conv)
    -- Therefore z₀ = PFix y!
    have hz₀_eq : z₀ = PFix y := by
      have hdiff_mem : z₀ - PFix y ∈ fixedSubspace Γ :=
        (fixedSubspace Γ).sub_mem hz₀_fix (hPFix_mem y)
      have h1 : ⟪e z₀, e (z₀ - PFix y)⟫_ℝ = ⟪e y, e (z₀ - PFix y)⟫_ℝ :=
        hinner_const _ hdiff_mem z₀ hz₀_K
      have h2 : ⟪e (y - PFix y), e (z₀ - PFix y)⟫_ℝ = 0 :=
        hPFix_orth y (z₀ - PFix y) hdiff_mem
      rw [map_sub, inner_sub_left] at h2
      have h3 : ⟪e (z₀ - PFix y), e (z₀ - PFix y)⟫_ℝ = 0 := by
        rw [map_sub, inner_sub_left]
        rw [map_sub] at h1 h2
        linarith
      have hnorm0 : ‖e (z₀ - PFix y)‖ = 0 := by
        have := real_inner_self_eq_norm_sq (e (z₀ - PFix y))
        nlinarith [norm_nonneg (e (z₀ - PFix y))]
      exact sub_eq_zero.mp (e.injective (by rw [norm_eq_zero.mp hnorm0, map_zero]))
    -- Every w ∈ K lies in the closed Y-ball of radius ‖y‖
    have hK_ball : K ⊆ Metric.closedBall (0 : Y) ‖y‖ := by
      refine Metric.isClosed_closedBall.closure_subset_iff.mpr ?_
      refine convexHull_min ?_ (convex_closedBall (0 : Y) ‖y‖)
      rintro _ ⟨g, _, rfl⟩
      simp [Metric.mem_closedBall, dist_eq_norm]
    have hz₀_le : ‖z₀‖ ≤ ‖y‖ := by
      have := hK_ball hz₀_K
      simpa [Metric.mem_closedBall, dist_eq_norm] using this
    rwa [← hz₀_eq]
  have hPFix_opNorm : ‖PFix‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound PFix zero_le_one fun y => by
      simpa using hPFix_norm_apply y
  refine ⟨PFix, hPFix_idem, hPFix_mem, hPFix_fix, hPFix_orth, hPFix_opNorm, ?_⟩
  rintro ⟨x, hx, hxne⟩
  refine le_antisymm hPFix_opNorm ?_
  have h1 : ‖x‖ ≤ ‖PFix‖ * ‖x‖ := by
    have := PFix.le_opNorm x
    rwa [hPFix_fix x hx] at this
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
  nlinarith

/-- **Part II Lemma A2.1 (Commuting Lifts via a Left-Invariant Mean).** -/
theorem p15_commuting_lift_mean
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (H : Subgroup (X ≃ₗᵢ[ℝ] X))
    (_hSmooth : ∀ y : X, ‖y‖ = 1 → ∀ f₁ f₂ : StrongDual ℝ X,
      (‖f₁‖ ≤ 1 ∧ f₁ y = 1) → (‖f₂‖ ≤ 1 ∧ f₂ y = 1) → f₁ = f₂)
    (m : (H → ℝ) → ℝ)
    (_hm_add : ∀ f g, (∃ C, ∀ h, |f h| ≤ C) → (∃ C, ∀ h, |g h| ≤ C) →
      m (fun h => f h + g h) = m f + m g)
    (hm_smul : ∀ (c : ℝ) f, (∃ C, ∀ h, |f h| ≤ C) → m (fun h => c * f h) = c * m f)
    (hm_one : m (fun _ => 1) = 1)
    (hm_bound : ∀ f (C : ℝ), 0 ≤ C → (∀ h, |f h| ≤ C) → |m f| ≤ C)
    (hm_left : ∀ (g : H) f, (∃ C, ∀ h, |f h| ≤ C) → m (fun h => f (g * h)) = m f)
    (E : (X →L[ℝ] X) → (X →L[ℝ] X))
    (hE_pair : ∀ (S : X →L[ℝ] X) (y : X) (φ : StrongDual ℝ X),
      φ (E S y) = m (fun h : H => φ (h.1 (S (h.1.symm y))))) :
    (∀ S, ‖E S‖ ≤ ‖S‖) ∧
    (∀ S (g : H), (g.1 : X →L[ℝ] X) * E S = E S * (g.1 : X →L[ℝ] X)) ∧
    (∀ S, (∀ g : H, (g.1 : X →L[ℝ] X) * S = S * (g.1 : X →L[ℝ] X)) → E S = S) ∧
    (∀ S, IsStateSkewHermitian S → IsStateSkewHermitian (E S)) ∧
    (∀ S x, x ∈ fixedSubspace H → S x ∈ fixedSubspace H → E S x = S x) := by
  have hbounded : ∀ (S : X →L[ℝ] X) (y : X) (φ : StrongDual ℝ X),
      ∀ h : H, |φ (h.1 (S (h.1.symm y)))| ≤ ‖φ‖ * ‖S‖ * ‖y‖ := by
    intro S y φ h
    calc |φ (h.1 (S (h.1.symm y)))|
        = ‖φ (h.1 (S (h.1.symm y)))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖h.1 (S (h.1.symm y))‖ := φ.le_opNorm _
      _ = ‖φ‖ * ‖S (h.1.symm y)‖ := by rw [h.1.norm_map]
      _ ≤ ‖φ‖ * (‖S‖ * ‖h.1.symm y‖) := mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg φ)
      _ = ‖φ‖ * ‖S‖ * ‖y‖ := by rw [h.1.symm.norm_map, mul_assoc]
  have hsep : ∀ u v : X, (∀ φ : StrongDual ℝ X, φ u = φ v) → u = v := by
    intro u v h
    by_contra hne
    obtain ⟨φ, _, hφ⟩ := exists_dual_vector ℝ (u - v) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have h0 : φ (u - v) = 0 := by rw [map_sub, h φ, sub_self]
    rw [h0] at hφ
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne) (by simpa using hφ.symm)
  have hconst_m : ∀ c : ℝ, m (fun _ : H => c) = c := by
    intro c
    have h1 := hm_smul c (fun _ : H => (1 : ℝ)) ⟨1, fun _ => by norm_num⟩
    simpa [hm_one] using h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- ‖E S‖ ≤ ‖S‖
    intro S
    refine ContinuousLinearMap.opNorm_le_bound (E S) (norm_nonneg S) fun y => ?_
    by_cases h0 : E S y = 0
    · rw [h0, norm_zero]; positivity
    obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector ℝ (E S y) (norm_ne_zero_iff.mpr h0)
    have hle := hm_bound (fun h : H => φ (h.1 (S (h.1.symm y)))) (‖φ‖ * ‖S‖ * ‖y‖)
      (by positivity) (hbounded S y φ)
    simpa [← hE_pair S y φ, hφ_val, hφ_norm, abs_of_nonneg (norm_nonneg _)] using hle
  · -- g * E S = E S * g
    intro S g
    ext y
    apply hsep
    intro φ
    change φ (g.1 (E S y)) = φ (E S (g.1 y))
    have hL : φ (g.1 (E S y)) = (φ.comp (g.1 : X →L[ℝ] X)) (E S y) := rfl
    rw [hL, hE_pair S y (φ.comp (g.1 : X →L[ℝ] X)), hE_pair S (g.1 y) φ]
    have hshift :
        (fun h : H => (φ.comp (g.1 : X →L[ℝ] X)) (h.1 (S (h.1.symm y)))) =
        (fun h : H => φ ((g * h).1 (S ((g * h).1.symm (g.1 y))))) := by
      ext h
      change φ (g.1 (h.1 (S (h.1.symm y)))) = φ (g.1 (h.1 (S (h.1.symm (g.1.symm (g.1 y))))))
      simp
    rw [hshift]
    exact hm_left g (fun h : H => φ (h.1 (S (h.1.symm (g.1 y)))))
      ⟨‖φ‖ * ‖S‖ * ‖g.1 y‖, hbounded S (g.1 y) φ⟩
  · -- E S = S on H'
    intro S hComm
    ext y
    apply hsep
    intro φ
    rw [hE_pair S y φ]
    have hEq : (fun h : H => φ (h.1 (S (h.1.symm y)))) = (fun _ : H => φ (S y)) := by
      ext h
      have hc := congrArg (fun T : X →L[ℝ] X => T (h.1.symm y)) (hComm h)
      change φ (h.1 (S (h.1.symm y))) = φ (S y)
      change h.1 (S (h.1.symm y)) = S (h.1 (h.1.symm y)) at hc
      rw [hc, LinearIsometryEquiv.apply_symm_apply]
    rw [hEq, hconst_m]
  · -- Preserves IsStateSkewHermitian
    intro S hS x f hx hf hfx
    rw [hE_pair S x f]
    have hZero : (fun h : H => f (h.1 (S (h.1.symm x)))) = (fun _ : H => (0 : ℝ)) := by
      ext h
      let fh : StrongDual ℝ X := f.comp (h.1 : X →L[ℝ] X)
      have hfh_norm : ‖fh‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound fh zero_le_one fun z => ?_
        calc ‖f (h.1 z)‖ ≤ ‖f‖ * ‖h.1 z‖ := f.le_opNorm _
          _ = ‖f‖ * ‖z‖ := by rw [h.1.norm_map]
          _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg z)
      have hfh_val : fh (h.1.symm x) = 1 := by
        change f (h.1 (h.1.symm x)) = 1
        rw [LinearIsometryEquiv.apply_symm_apply, hfx]
      have hnx : ‖h.1.symm x‖ = 1 := by rw [h.1.symm.norm_map, hx]
      exact hS (h.1.symm x) fh hnx hfh_norm hfh_val
    rw [hZero, hconst_m]
  · -- E S x = S x when x, S x ∈ Fix(H)
    intro S x hx hSx
    apply hsep
    intro φ
    rw [hE_pair S x φ]
    have hEq : (fun h : H => φ (h.1 (S (h.1.symm x)))) = (fun _ : H => φ (S x)) := by
      ext h
      have h1 : h.1.symm x = x := hx h.1.symm (H.inv_mem h.2)
      have h2 : h.1 (S x) = S x := hSx h.1 h.2
      rw [h1, h2]
    rw [hEq, hconst_m]

end AmenabilityFreeFix

end MicrotransitiveBanachSpacesAreHilbert.Problem15

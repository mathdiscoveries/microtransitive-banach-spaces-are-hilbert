/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.BanachUltrapowerProps
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.ComplexHilbertIso
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.InductiveLimitMT
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.BoundedBelowDim
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.DyadicArvesonRigidity
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.NewtonBCH

/-!
# Part I Theorem 2: Microtransitivity Implies Lipschitz-Transitivity and Hilbert Isomorphism (`p15_theorem2_of_citations`)

This module derives the five conclusions of `Problem15.p15_theorem2` from microtransitivity
of a real or complex Banach space and nine premises discharged in `DischargedCitations.lean`.

1. Every `𝕜`-Hilbert space is `9`-Lipschitz-transitive over `𝕜` (2D Givens rotation + rank-1 phase
   rotation, covering both real and complex finite-dimensional Auerbach–Mazur spaces).
2. For infinite-dimensional `𝕜`-MT `Y`:
   - Pass to `X_∞ = InductiveLimitMT 𝕜 Y (Filter.hyperfilter ℕ)` (`dim_ℝ Z_𝕜(X_∞) = ∞`, Lemma 7).
   - If `ev_{x₀} : Z_𝕜(X_∞) → ker J_{X_∞}(x₀)` were not surjective, passing to the ultrapower
     `W = X_∞^{𝒰}` with `G = Iso_𝕜(X_∞)^𝒰`, `g = closure (Z_𝕜(X_∞)^𝒰)` yields proper orbit closure
     and nontrivial isotropy (ruling out bounded-below `Z_𝕜(X_∞)` via Lemma 6 `p15_boundedBelowDim`),
     contradicting Part I Theorem 1 (`p15_theorem1`).
   - Open Mapping + `Iso_𝕜(X_∞)`-transitivity give `Λ₀`-UIT for `Z_𝕜(X_∞)`.
   - Contractive `𝕜`-linear retraction `projBase : X_∞ →L[𝕜] Y` compresses lifts to `Z_𝕜(Y)` (`Λ₀`-UIT).
   - `p15_newton_bch` lifts `Z_𝕜(Y)` to `exp(W) ∈ Iso_𝕜(Y)`, making `Y` `Λ'`-LT over `𝕜`.
3. Immediate consequences via `ComplexHilbertIso` and `LTNormAnalytic`: `IsIsomorphicToHilbert 𝕜 Y`,
   `C^ω` norm off zero, bi-Lipschitz duality map `J_Y`, and `Λ*`-LT dual `StrongDual 𝕜 Y`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology

universe u

section Helpers

/-- Transitivity of `Iso_𝕜(E)` on the unit sphere when `E` is `𝕜`-microtransitive and has a
connected unit sphere. -/
theorem transitiveOver_of_isMicrotransitiveOver_and_connected
    {𝕜 : Type} [RCLike 𝕜]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E]
    (hMT : IsMicrotransitiveOver 𝕜 E) (hConn : IsConnected {y : E | ‖y‖ = 1}) :
    ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∃ T : E ≃ₗᵢ[𝕜] E, T x = y := by
  intro x y hx hy
  obtain ⟨δ, hδ, hstep⟩ := hMT 1 zero_lt_one
  let S : Set E := {z : E | ‖z‖ = 1}
  let O : Set E := {z ∈ S | ∃ T : E ≃ₗᵢ[𝕜] E, T x = z}
  have hO_open : IsOpen (Subtype.val ⁻¹' O : Set S) := by
    rw [Metric.isOpen_iff]
    rintro ⟨z, hzS⟩ ⟨_, T, hTx⟩
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨w, hwS⟩ hwdist
    have hzw : ‖z - w‖ < δ := by
      simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hwdist
    obtain ⟨U, hUzw, -⟩ := hstep z w hzS hwS hzw
    exact ⟨hwS, T.trans U, by simp [hTx, hUzw]⟩
  have hO_closed : IsClosed (Subtype.val ⁻¹' O : Set S) := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    rintro ⟨z, hzS⟩ hznot
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨w, hwS⟩ hwdist hwO
    rcases hwO with ⟨_, T, hTx⟩
    have hwz : ‖w - z‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hwdist
    obtain ⟨U, hUwz, -⟩ := hstep w z hwS hzS hwz
    exact hznot ⟨hzS, T.trans U, by simp [hTx, hUwz]⟩
  have : ConnectedSpace S := Subtype.connectedSpace hConn
  have hclopen : IsClopen (Subtype.val ⁻¹' O : Set S) := ⟨hO_closed, hO_open⟩
  have huniv : (Subtype.val ⁻¹' O : Set S) = Set.univ :=
    (isClopen_iff.mp hclopen).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨⟨x, hx⟩, hx, LinearIsometryEquiv.refl 𝕜 E, rfl⟩)
  have hy_mem : (⟨y, hy⟩ : S) ∈ (Subtype.val ⁻¹' O : Set S) := by rw [huniv]; trivial
  exact hy_mem.2

/-- Every `𝕜`-Hilbert space (`𝕜 = ℝ` or `ℂ`) is `9`-Lipschitz-transitive over `𝕜` via a rank-1
phase rotation composed with a 2D real Givens rotation in `span_𝕜 {x', y}`. -/
theorem isLipschitzTransitiveOver_of_innerProductSpace
    {𝕜 : Type} [RCLike 𝕜]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] :
    IsLipschitzTransitiveOver 𝕜 H 9 := by
  intro x y hx hy
  by_cases hxy : x = y
  · subst hxy; exact ⟨LinearIsometryEquiv.refl 𝕜 H, rfl, by simp⟩
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  -- Helper: rank-1 phase unitary `P_α(z) = z + (α - 1) * ⟪u, z⟫ • u` for unit `u : H` and `‖α‖ = 1`!
  have hPhase : ∀ (u : H) (hu : ‖u‖ = 1) (α : 𝕜) (hα : ‖α‖ = 1),
      ∃ P : H ≃ₗᵢ[𝕜] H, P u = α • u ∧ ‖(P : H →L[𝕜] H) - ContinuousLinearMap.id 𝕜 H‖ ≤ ‖α - 1‖ := by
    intro u hu α hα
    let mkP : 𝕜 → H →ₗ[𝕜] H := fun β =>
      { toFun := fun z => z + ((β - 1) * inner 𝕜 u z) • u
        map_add' := fun a b => by simp [inner_add_right, mul_add, add_smul]; abel
        map_smul' := fun c a => by simp [inner_smul_right, smul_add, smul_smul]; ring_nf }
    have hcomp : ∀ β₁ β₂ : 𝕜, ∀ z : H, mkP β₁ (mkP β₂ z) = mkP (β₁ * β₂) z := by
      intro β₁ β₂ z
      have huu : inner 𝕜 u u = (1 : 𝕜) := by
        rw [inner_self_eq_norm_sq_to_K, hu]; simp
      simp only [mkP, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, inner_smul_right, huu,
        mul_one, add_assoc]
      rw [← add_smul]; congr 2; ring
    have hnormP : ∀ β : 𝕜, ‖β‖ = 1 → ∀ z : H, ‖mkP β z‖ = ‖z‖ := by
      intro β hβ z
      have huu : inner 𝕜 u u = (1 : 𝕜) := by
        rw [inner_self_eq_norm_sq_to_K, hu]; simp
      have hβc : starRingEnd 𝕜 β * β = 1 := by rw [RCLike.conj_mul, hβ]; simp
      have hsq : ‖mkP β z‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, RCLike.ofReal_pow,
          ← inner_self_eq_norm_sq_to_K, ← inner_self_eq_norm_sq_to_K]
        simp only [mkP, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, huu, mul_one, map_mul, map_sub, map_one]
        rw [← inner_conj_symm z u]
        have h1 : (starRingEnd 𝕜 β - 1) * (β - 1) = -(starRingEnd 𝕜 β - 1) - (β - 1) := by
          linear_combination hβc
        linear_combination (inner 𝕜 u z * starRingEnd 𝕜 (inner 𝕜 u z)) * h1
      nlinarith [norm_nonneg (mkP β z), norm_nonneg z]
    let P : H ≃ₗᵢ[𝕜] H :=
      { toLinearEquiv :=
          { toFun := mkP α
            invFun := mkP (starRingEnd 𝕜 α)
            map_add' := (mkP α).map_add
            map_smul' := (mkP α).map_smul
            left_inv := fun z => by
              rw [hcomp, RCLike.conj_mul, hα]; simp [mkP]
            right_inv := fun z => by
              rw [hcomp, RCLike.mul_conj, hα]; simp [mkP] }
        norm_map' := hnormP α hα }
    refine ⟨P, ?_, ?_⟩
    · have huu : inner 𝕜 u u = (1 : 𝕜) := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
      change u + ((α - 1) * inner 𝕜 u u) • u = α • u
      rw [huu, mul_one, sub_smul, one_smul]; abel
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      change ‖(z + ((α - 1) * inner 𝕜 u z) • u) - z‖ ≤ ‖α - 1‖ * ‖z‖
      rw [add_sub_cancel_left, norm_smul, norm_mul, hu, mul_one]
      have hcs : ‖inner 𝕜 u z‖ ≤ ‖z‖ := by
        calc ‖inner 𝕜 u z‖ ≤ ‖u‖ * ‖z‖ := norm_inner_le_norm u z
          _ = ‖z‖ := by rw [hu, one_mul]
      exact mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
  -- Helper: 2D real Givens rotation mapping unit `x'` to unit `y` when `⟪x', y⟫_𝕜 = (c : 𝕜)` (`0 ≤ c ≤ 1`)!
  have hGivens : ∀ (x' : H) (hx' : ‖x'‖ = 1) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1),
      inner 𝕜 x' y = (c : 𝕜) →
      ∃ U : H ≃ₗᵢ[𝕜] H, U x' = y ∧ ‖(U : H →L[𝕜] H) - ContinuousLinearMap.id 𝕜 H‖ ≤ ‖x' - y‖ := by
    intro x' hx' c hc0 hc1 hinner
    by_cases hcy : x' = y
    · subst hcy; exact ⟨LinearIsometryEquiv.refl 𝕜 H, rfl, by simp⟩
    have hc_lt1 : c < 1 := by
      rcases lt_or_eq_of_le hc1 with hlt | heq
      · exact hlt
      · exfalso; subst heq
        have hsq : ‖x' - y‖ ^ 2 = 0 := by
          rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, inner_sub_left,
            inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
            inner_self_eq_norm_sq_to_K, hx', hy, hinner, ← inner_conj_symm y x', hinner]
          simp
        exact hcy (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x' - y)])))
    set s : ℝ := Real.sqrt (1 - c ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
    have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
      have : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
      linarith
    set e₁ : H := x'
    set e₂ : H := ((s⁻¹ : ℝ) : 𝕜) • (y - (c : 𝕜) • e₁)
    have he1_norm : ‖e₁‖ = 1 := hx'
    have he11 : inner 𝕜 e₁ e₁ = (1 : 𝕜) := by rw [inner_self_eq_norm_sq_to_K, he1_norm]; simp
    have he12 : inner 𝕜 e₁ e₂ = 0 := by
      simp only [e₂, inner_smul_right, inner_sub_right, hinner, he11, mul_one, sub_self, mul_zero]
    have he21 : inner 𝕜 e₂ e₁ = 0 := by rw [← inner_conj_symm, he12, map_zero]
    have he22 : inner 𝕜 e₂ e₂ = (1 : 𝕜) := by
      have hy_sub_sq : inner 𝕜 (y - (c : 𝕜) • e₁) (y - (c : 𝕜) • e₁) = ((s ^ 2 : ℝ) : 𝕜) := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
          inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left, he11, hy,
          hinner, ← inner_conj_symm y e₁, hinner, RCLike.conj_ofReal]
        have : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
        rw [this]; push_cast; ring
      simp only [e₂, inner_smul_left, inner_smul_right, hy_sub_sq, RCLike.conj_ofReal]
      have hne : (s : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hs_pos.ne'
      push_cast; field_simp [hne]
    have he2_norm : ‖e₂‖ = 1 := by
      have hsq : ‖e₂‖ ^ 2 = 1 := by
        rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, he22]; simp
      nlinarith [norm_nonneg e₂]
    -- Orthogonal decomposition `z = a • e₁ + b • e₂ + w` with `w ⊥ e₁, e₂`:
    -- Givens rotation `mkU c s z = z + ((c - 1) a - s b) • e₁ + (s a + (c - 1) b) • e₂`!
    let mkU : ℝ → ℝ → H →ₗ[𝕜] H := fun cr sr =>
      { toFun := fun z =>
          z + (((cr - 1 : ℝ) : 𝕜) * inner 𝕜 e₁ z - (sr : 𝕜) * inner 𝕜 e₂ z) • e₁ +
              ((sr : 𝕜) * inner 𝕜 e₁ z + ((cr - 1 : ℝ) : 𝕜) * inner 𝕜 e₂ z) • e₂
        map_add' := fun u v => by
          simp only [inner_add_right, mul_add, add_smul, sub_eq_add_neg, neg_add]; abel
        map_smul' := fun k u => by
          simp only [RingHom.id_apply, inner_smul_right, smul_add, smul_smul, mul_sub, mul_add]
          congr 1
          · congr 1; congr 1; ring
          · congr 1; ring }
    have hcompU : ∀ c₁ s₁ c₂ s₂ : ℝ, c₁ * c₂ - s₁ * s₂ = 1 → s₁ * c₂ + c₁ * s₂ = 0 →
        ∀ z : H, mkU c₁ s₁ (mkU c₂ s₂ z) = z := by
      intro c₁ s₁ c₂ s₂ hcc hss z
      have h1 : inner 𝕜 e₁ (mkU c₂ s₂ z) = (c₂ : 𝕜) * inner 𝕜 e₁ z - (s₂ : 𝕜) * inner 𝕜 e₂ z := by
        simp only [mkU, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, inner_smul_right,
          he11, he12, mul_one, mul_zero, add_zero]
        push_cast; ring
      have h2 : inner 𝕜 e₂ (mkU c₂ s₂ z) = (s₂ : 𝕜) * inner 𝕜 e₁ z + (c₂ : 𝕜) * inner 𝕜 e₂ z := by
        simp only [mkU, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, inner_smul_right,
          he21, he22, mul_one, mul_zero, add_zero]
        push_cast; ring
      simp only [mkU, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2 ⊢
      rw [h1, h2]
      have hcc' : (c₁ : 𝕜) * (c₂ : 𝕜) - (s₁ : 𝕜) * (s₂ : 𝕜) = 1 := by exact_mod_cast hcc
      have hss' : (s₁ : 𝕜) * (c₂ : 𝕜) + (c₁ : 𝕜) * (s₂ : 𝕜) = 0 := by exact_mod_cast hss
      -- Collect coefficients of `e₁` and `e₂`
      have hcoef1 : (((c₂ - 1 : ℝ) : 𝕜) * inner 𝕜 e₁ z - (s₂ : 𝕜) * inner 𝕜 e₂ z) +
          (((c₁ - 1 : ℝ) : 𝕜) * ((c₂ : 𝕜) * inner 𝕜 e₁ z - (s₂ : 𝕜) * inner 𝕜 e₂ z) -
           (s₁ : 𝕜) * ((s₂ : 𝕜) * inner 𝕜 e₁ z + (c₂ : 𝕜) * inner 𝕜 e₂ z)) = 0 := by
        push_cast; linear_combination inner 𝕜 e₁ z * hcc' - inner 𝕜 e₂ z * hss'
      have hcoef2 : ((s₂ : 𝕜) * inner 𝕜 e₁ z + ((c₂ - 1 : ℝ) : 𝕜) * inner 𝕜 e₂ z) +
          ((s₁ : 𝕜) * ((c₂ : 𝕜) * inner 𝕜 e₁ z - (s₂ : 𝕜) * inner 𝕜 e₂ z) +
           ((c₁ - 1 : ℝ) : 𝕜) * ((s₂ : 𝕜) * inner 𝕜 e₁ z + (c₂ : 𝕜) * inner 𝕜 e₂ z)) = 0 := by
        push_cast; linear_combination inner 𝕜 e₁ z * hss' + inner 𝕜 e₂ z * hcc'
      calc z + (((c₂ - 1 : ℝ) : 𝕜) * inner 𝕜 e₁ z - (s₂ : 𝕜) * inner 𝕜 e₂ z) • e₁ +
            ((s₂ : 𝕜) * inner 𝕜 e₁ z + ((c₂ - 1 : ℝ) : 𝕜) * inner 𝕜 e₂ z) • e₂ +
            (((c₁ - 1 : ℝ) : 𝕜) * ((c₂ : 𝕜) * inner 𝕜 e₁ z - (s₂ : 𝕜) * inner 𝕜 e₂ z) -
             (s₁ : 𝕜) * ((s₂ : 𝕜) * inner 𝕜 e₁ z + (c₂ : 𝕜) * inner 𝕜 e₂ z)) • e₁ +
            ((s₁ : 𝕜) * ((c₂ : 𝕜) * inner 𝕜 e₁ z - (s₂ : 𝕜) * inner 𝕜 e₂ z) +
             ((c₁ - 1 : ℝ) : 𝕜) * ((s₂ : 𝕜) * inner 𝕜 e₁ z + (c₂ : 𝕜) * inner 𝕜 e₂ z)) • e₂
          = z + ((((c₂ - 1 : ℝ) : 𝕜) * inner 𝕜 e₁ z - (s₂ : 𝕜) * inner 𝕜 e₂ z) +
              (((c₁ - 1 : ℝ) : 𝕜) * ((c₂ : 𝕜) * inner 𝕜 e₁ z - (s₂ : 𝕜) * inner 𝕜 e₂ z) -
               (s₁ : 𝕜) * ((s₂ : 𝕜) * inner 𝕜 e₁ z + (c₂ : 𝕜) * inner 𝕜 e₂ z))) • e₁ +
            (((s₂ : 𝕜) * inner 𝕜 e₁ z + ((c₂ - 1 : ℝ) : 𝕜) * inner 𝕜 e₂ z) +
              ((s₁ : 𝕜) * ((c₂ : 𝕜) * inner 𝕜 e₁ z - (s₂ : 𝕜) * inner 𝕜 e₂ z) +
               ((c₁ - 1 : ℝ) : 𝕜) * ((s₂ : 𝕜) * inner 𝕜 e₁ z + (c₂ : 𝕜) * inner 𝕜 e₂ z))) • e₂ := by
              simp only [add_smul, sub_smul]; abel
        _ = z := by rw [hcoef1, hcoef2, zero_smul, zero_smul, add_zero, add_zero]
    have hnormU : ∀ z : H, ‖mkU c s z‖ = ‖z‖ := by
      intro z
      set a := inner 𝕜 e₁ z
      set b := inner 𝕜 e₂ z
      set w := z - a • e₁ - b • e₂
      have hw1 : inner 𝕜 e₁ w = 0 := by
        simp [w, inner_sub_right, inner_smul_right, he1_norm, he12, a]
      have hw2 : inner 𝕜 e₂ w = 0 := by
        simp [w, inner_sub_right, inner_smul_right, he2_norm, he21, b]
      have hz_eq : z = w + a • e₁ + b • e₂ := by simp [w]; abel
      have hUz_eq : mkU c s z = w + ((c : 𝕜) * a - (s : 𝕜) * b) • e₁ + ((s : 𝕜) * a + (c : 𝕜) * b) • e₂ := by
        change z + (((c - 1 : ℝ) : 𝕜) * a - (s : 𝕜) * b) • e₁ +
            ((s : 𝕜) * a + ((c - 1 : ℝ) : 𝕜) * b) • e₂ = _
        rw [hz_eq]; push_cast; simp only [sub_mul, one_mul, add_smul, sub_smul]; abel
      have hpyth : ∀ p q : 𝕜, ‖w + p • e₁ + q • e₂‖ ^ 2 = ‖w‖ ^ 2 + ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
        intro p q
        rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_add, RCLike.ofReal_add, RCLike.ofReal_pow, RCLike.ofReal_pow, RCLike.ofReal_pow,
          ← inner_self_eq_norm_sq_to_K]
        have hw1' : inner 𝕜 w e₁ = 0 := by rw [← inner_conj_symm, hw1, map_zero]
        have hw2' : inner 𝕜 w e₂ = 0 := by rw [← inner_conj_symm, hw2, map_zero]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          hw1, hw2, hw1', hw2', he11, he12, he21, he22, mul_zero, mul_one, add_zero, zero_add]
        rw [RCLike.mul_conj, RCLike.mul_conj]
      have hcs' : (c : 𝕜) ^ 2 + (s : 𝕜) ^ 2 = 1 := by exact_mod_cast hcs_sq
      have hrot_sq : ‖(c : 𝕜) * a - (s : 𝕜) * b‖ ^ 2 + ‖(s : 𝕜) * a + (c : 𝕜) * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
        rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_add, RCLike.ofReal_add]
        have h1 : ∀ t : 𝕜, ((‖t‖ ^ 2 : ℝ) : 𝕜) = starRingEnd 𝕜 t * t := fun t => by
          rw [RCLike.conj_mul, RCLike.ofReal_pow]
        rw [h1, h1, h1, h1]
        simp only [map_sub, map_add, map_mul, RCLike.conj_ofReal]
        linear_combination (starRingEnd 𝕜 a * a + starRingEnd 𝕜 b * b) * hcs'
      have hsq : ‖mkU c s z‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [hUz_eq, hpyth, add_assoc, hrot_sq, ← add_assoc, ← hpyth a b, ← hz_eq]
      nlinarith [norm_nonneg (mkU c s z), norm_nonneg z]
    let U : H ≃ₗᵢ[𝕜] H :=
      { toLinearEquiv :=
          { toFun := mkU c s
            invFun := mkU c (-s)
            map_add' := (mkU c s).map_add
            map_smul' := (mkU c s).map_smul
            left_inv := fun z => hcompU c (-s) c s (by linarith) (by ring) z
            right_inv := fun z => hcompU c s c (-s) (by linarith) (by ring) z }
        norm_map' := hnormU }
    refine ⟨U, ?_, ?_⟩
    · change e₁ + (((c - 1 : ℝ) : 𝕜) * inner 𝕜 e₁ e₁ - (s : 𝕜) * inner 𝕜 e₂ e₁) • e₁ +
          ((s : 𝕜) * inner 𝕜 e₁ e₁ + ((c - 1 : ℝ) : 𝕜) * inner 𝕜 e₂ e₁) • e₂ = y
      simp only [he11, he21, mul_one, mul_zero, sub_zero, add_zero]
      have hs_smul : (s : 𝕜) • e₂ = y - (c : 𝕜) • e₁ := by
        simp only [e₂, smul_smul]
        rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', RCLike.ofReal_one, one_smul]
      rw [hs_smul]
      have h1 : e₁ + ((c - 1 : ℝ) : 𝕜) • e₁ = (c : 𝕜) • e₁ := by
        push_cast; rw [sub_smul, one_smul]; abel
      rw [h1]; abel
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
      set a := inner 𝕜 e₁ z
      set b := inner 𝕜 e₂ z
      set w := z - a • e₁ - b • e₂
      have hw1 : inner 𝕜 e₁ w = 0 := by simp [w, inner_sub_right, inner_smul_right, he1_norm, he12, a]
      have hw2 : inner 𝕜 e₂ w = 0 := by simp [w, inner_sub_right, inner_smul_right, he2_norm, he21, b]
      have hz_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        have hpyth : ‖z‖ ^ 2 = ‖w‖ ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
          have hz_eq : z = w + a • e₁ + b • e₂ := by simp [w]; abel
          rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K,
            RCLike.ofReal_add, RCLike.ofReal_add, RCLike.ofReal_pow, RCLike.ofReal_pow, RCLike.ofReal_pow,
            ← inner_self_eq_norm_sq_to_K]
          conv_lhs => rw [hz_eq]
          have hw1' : inner 𝕜 w e₁ = 0 := by rw [← inner_conj_symm, hw1, map_zero]
          have hw2' : inner 𝕜 w e₂ = 0 := by rw [← inner_conj_symm, hw2, map_zero]
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            hw1, hw2, hw1', hw2', he11, he12, he21, he22, mul_zero, mul_one, add_zero, zero_add]
          rw [RCLike.mul_conj, RCLike.mul_conj]
        nlinarith [sq_nonneg ‖w‖]
      have hxy_sq : ‖x' - y‖ ^ 2 = 2 * (1 - c) := by
        rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, inner_sub_left,
          inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
          hx', hy, hinner, ← inner_conj_symm y x', hinner, RCLike.conj_ofReal]
        push_cast; ring
      have hdiff_eq : (U : H →L[𝕜] H) z - z =
          (((c - 1 : ℝ) : 𝕜) * a - (s : 𝕜) * b) • e₁ + ((s : 𝕜) * a + ((c - 1 : ℝ) : 𝕜) * b) • e₂ := by
        change (z + (((c - 1 : ℝ) : 𝕜) * a - (s : 𝕜) * b) • e₁ +
            ((s : 𝕜) * a + ((c - 1 : ℝ) : 𝕜) * b) • e₂) - z = _
        abel
      have hdiff_sq : ‖(U : H →L[𝕜] H) z - z‖ ^ 2 = 2 * (1 - c) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
        rw [hdiff_eq, ← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          he11, he12, he21, he22, mul_one, mul_zero, add_zero, zero_add]
        have h1 : ∀ t : 𝕜, t * starRingEnd 𝕜 t = (‖t‖ : 𝕜) ^ 2 := fun t => RCLike.mul_conj t
        simp only [map_sub, map_add, map_mul, RCLike.conj_ofReal]
        have hcs' : (c : 𝕜) ^ 2 + (s : 𝕜) ^ 2 = 1 := by exact_mod_cast hcs_sq
        push_cast
        rw [RCLike.algebraMap_eq_ofReal, ← h1 a, ← h1 b]
        linear_combination (a * starRingEnd 𝕜 a + b * starRingEnd 𝕜 b) * hcs'
      have hle_sq : ‖(U : H →L[𝕜] H) z - z‖ ^ 2 ≤ (‖x' - y‖ * ‖z‖) ^ 2 := by
        rw [hdiff_sq, mul_pow, hxy_sq]
        exact mul_le_mul_of_nonneg_left hz_sq (by linarith)
      change ‖(U : H →L[𝕜] H) z - z‖ ≤ ‖x' - y‖ * ‖z‖
      nlinarith [norm_nonneg ((U : H →L[𝕜] H) z - z), mul_nonneg (norm_nonneg (x' - y)) (norm_nonneg z)]
  -- Combine `P_α` and `U`!
  set ip : 𝕜 := inner 𝕜 x y
  set c : ℝ := ‖ip‖
  have hc0 : 0 ≤ c := norm_nonneg ip
  have hc1 : c ≤ 1 := by
    calc c = ‖inner 𝕜 x y‖ := rfl
      _ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
      _ = 1 := by rw [hx, hy, mul_one]
  let α : 𝕜 := if hc : c = 0 then 1 else (c : 𝕜)⁻¹ * ip
  have hα_norm : ‖α‖ = 1 := by
    dsimp only [α]
    split_ifs with hc
    · simp
    · rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (lt_of_le_of_ne hc0 (Ne.symm hc))]
      exact inv_mul_cancel₀ hc
  have hinner_x' : inner 𝕜 (α • x) y = (c : 𝕜) := by
    rw [inner_smul_left]
    dsimp only [α]
    split_ifs with hc
    · rw [map_one, one_mul]; change ip = (c : 𝕜); rw [show ip = 0 from norm_eq_zero.mp hc, hc]; simp
    · rw [map_mul, map_inv₀, RCLike.conj_ofReal, mul_assoc, RCLike.conj_mul, sq,
        ← mul_assoc, inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr hc), one_mul]
  obtain ⟨P, hPx, hPnorm⟩ := hPhase x hx α hα_norm
  obtain ⟨U, hUx', hUnorm⟩ := hGivens (α • x) (by rw [norm_smul, hα_norm, hx, mul_one]) c hc0 hc1 hinner_x'
  let T : H ≃ₗᵢ[𝕜] H := P.trans U
  refine ⟨T, by simp [T, hPx, hUx'], ?_⟩
  by_cases hc_half : c < 1 / 2
  · have hdist_ge : 1 / 2 < ‖x - y‖ := by
      have h1 : ‖1 - ip‖ ≤ ‖x - y‖ := by
        have h2 : (1 : 𝕜) - ip = inner 𝕜 x (x - y) := by
          rw [inner_sub_right, inner_self_eq_norm_sq_to_K, hx]; simp [ip]
        rw [h2]
        calc ‖inner 𝕜 x (x - y)‖ ≤ ‖x‖ * ‖x - y‖ := norm_inner_le_norm x (x - y)
          _ = ‖x - y‖ := by rw [hx, one_mul]
      have h3 : 1 - c ≤ ‖1 - ip‖ := by
        simpa [c, norm_one] using norm_sub_norm_le (1 : 𝕜) ip
      linarith
    have hTle2 : ‖(T : H →L[𝕜] H) - ContinuousLinearMap.id 𝕜 H‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
      calc ‖T z - z‖ ≤ ‖T z‖ + ‖z‖ := norm_sub_le _ _
        _ = 2 * ‖z‖ := by rw [T.norm_map]; ring
    linarith
  · push Not at hc_half
    have hc_pos : 0 < c := by linarith
    have h1_sub_ip : ‖ip - 1‖ ≤ ‖x - y‖ := by
      rw [norm_sub_rev]
      have h2 : (1 : 𝕜) - ip = inner 𝕜 x (x - y) := by
        rw [inner_sub_right, inner_self_eq_norm_sq_to_K, hx]; simp [ip]
      rw [h2]
      calc ‖inner 𝕜 x (x - y)‖ ≤ ‖x‖ * ‖x - y‖ := norm_inner_le_norm x (x - y)
        _ = ‖x - y‖ := by rw [hx, one_mul]
    have hα_sub : ‖α - 1‖ ≤ 4 * ‖x - y‖ := by
      have hα_eq : α = (c : 𝕜)⁻¹ * ip := by simp [α, hc_pos.ne']
      rw [hα_eq]
      have h1 : (c : 𝕜)⁻¹ * ip - 1 = (c : 𝕜)⁻¹ * ((ip - 1) + (1 - (c : 𝕜))) := by
        field_simp [RCLike.ofReal_ne_zero.mpr hc_pos.ne']; ring
      rw [h1, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hc_pos]
      have hsum : ‖(ip - 1) + ((1 : 𝕜) - (c : 𝕜))‖ ≤ 2 * ‖x - y‖ := by
        have h1c : ‖(1 : 𝕜) - (c : 𝕜)‖ ≤ ‖x - y‖ := by
          rw [← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
          have : 1 - c ≤ ‖(1 : 𝕜) - ip‖ := by simpa [c, norm_one] using norm_sub_norm_le (1 : 𝕜) ip
          rw [norm_sub_rev] at this; exact this.trans h1_sub_ip
        calc ‖(ip - 1) + ((1 : 𝕜) - (c : 𝕜))‖ ≤ ‖ip - 1‖ + ‖(1 : 𝕜) - (c : 𝕜)‖ := norm_add_le _ _
          _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add h1_sub_ip h1c
          _ = 2 * ‖x - y‖ := by ring
      calc c⁻¹ * ‖(ip - 1) + ((1 : 𝕜) - (c : 𝕜))‖ ≤ c⁻¹ * (2 * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 2 * (2 * ‖x - y‖) := by
            have hc_inv : c⁻¹ ≤ 2 := by rw [inv_le_comm₀ hc_pos two_pos]; linarith
            exact mul_le_mul_of_nonneg_right hc_inv (by positivity)
        _ = 4 * ‖x - y‖ := by ring
    have hx'y : ‖α • x - y‖ ≤ 5 * ‖x - y‖ := by
      have h1 : α • x - y = (α - 1) • x + (x - y) := by rw [sub_smul, one_smul]; abel
      rw [h1]
      calc ‖(α - 1) • x + (x - y)‖ ≤ ‖(α - 1) • x‖ + ‖x - y‖ := norm_add_le _ _
        _ = ‖α - 1‖ + ‖x - y‖ := by rw [norm_smul, hx, mul_one]
        _ ≤ 5 * ‖x - y‖ := by linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    change ‖U (P z) - z‖ ≤ 9 * ‖x - y‖ * ‖z‖
    have hsplit : U (P z) - z = (U (P z) - P z) + (P z - z) := by abel
    rw [hsplit]
    have h1 : ‖U (P z) - P z‖ ≤ ‖α • x - y‖ * ‖z‖ := by
      change ‖((U : H →L[𝕜] H) - ContinuousLinearMap.id 𝕜 H) (P z)‖ ≤ _
      calc ‖((U : H →L[𝕜] H) - ContinuousLinearMap.id 𝕜 H) (P z)‖
          ≤ ‖(U : H →L[𝕜] H) - ContinuousLinearMap.id 𝕜 H‖ * ‖P z‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖α • x - y‖ * ‖z‖ := by rw [P.norm_map]; exact mul_le_mul_of_nonneg_right hUnorm (norm_nonneg z)
    have h2 : ‖P z - z‖ ≤ ‖α - 1‖ * ‖z‖ := by
      change ‖((P : H →L[𝕜] H) - ContinuousLinearMap.id 𝕜 H) z‖ ≤ _
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hPnorm (norm_nonneg z))
    calc ‖(U (P z) - P z) + (P z - z)‖ ≤ ‖U (P z) - P z‖ + ‖P z - z‖ := norm_add_le _ _
      _ ≤ ‖α • x - y‖ * ‖z‖ + ‖α - 1‖ * ‖z‖ := add_le_add h1 h2
      _ ≤ 5 * ‖x - y‖ * ‖z‖ + 4 * ‖x - y‖ * ‖z‖ := by
          refine add_le_add (mul_le_mul_of_nonneg_right hx'y (norm_nonneg z))
            (mul_le_mul_of_nonneg_right hα_sub (norm_nonneg z))
      _ = 9 * ‖x - y‖ * ‖z‖ := by ring

private theorem exists_unit_far_of_not_surjective_sub
    {A B : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (S : Submodule ℝ A) (hS : IsClosed (S : Set A))
    (T : Submodule ℝ B) (hT : IsClosed (T : Set B))
    (f : S →L[ℝ] T) (hf : ¬ Function.Surjective f) (R : ℝ) (hR : 0 < R) :
    ∃ v : T, ‖v‖ = 1 ∧ ∀ s : S, ‖s‖ ≤ R → (1 / 4 : ℝ) ≤ ‖v - f s‖ := by
  have : CompleteSpace S := hS.completeSpace_coe
  have : CompleteSpace T := hT.completeSpace_coe
  exact exists_unit_far_of_not_surjective f hf R hR

private theorem isOpenMap_of_surjective_sub
    {A B : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (S : Submodule ℝ A) (hS : IsClosed (S : Set A))
    (T : Submodule ℝ B) (hT : IsClosed (T : Set B))
    (f : S →L[ℝ] T) (hf : Function.Surjective f) :
    IsOpenMap f := by
  have : CompleteSpace S := hS.completeSpace_coe
  have : CompleteSpace T := hT.completeSpace_coe
  exact f.isOpenMap hf

private theorem isExpSkewHermitian_conj_mt
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : E ≃ₗᵢ[ℝ] E) {S₀ : E →L[ℝ] E} (hS0 : IsExpSkewHermitian S₀) :
    IsExpSkewHermitian ((D : E →L[ℝ] E) * S₀ * (D.symm : E →L[ℝ] E)) := by
  let S : E →L[ℝ] E := (D : E →L[ℝ] E) * S₀ * (D.symm : E →L[ℝ] E)
  intro t z
  have hpow : ∀ n : ℕ, (t • S) ^ n = (D : E →L[ℝ] E) * (t • S₀) ^ n * (D.symm : E →L[ℝ] E) := by
    intro n; induction n with
    | zero => ext u; exact (D.apply_symm_apply u).symm
    | succ k ih =>
      rw [pow_succ', pow_succ', ih]
      ext u
      change t • D (S₀ (D.symm (D (((t • S₀) ^ k) (D.symm u))))) =
        D (t • S₀ (((t • S₀) ^ k) (D.symm u)))
      rw [D.symm_apply_apply, map_smul]
  have hs2 : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℝ) • (t • S₀) ^ n) := by
    refine Summable.of_norm_bounded (g := fun n => ‖t • S₀‖ ^ n / (n.factorial : ℝ))
      (Real.summable_pow_div_factorial _) fun n => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl n) (by positivity)
  have hconj : NormedSpace.exp (t • S) =
      (D : E →L[ℝ] E) * NormedSpace.exp (t • S₀) * (D.symm : E →L[ℝ] E) := by
    rw [BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ), BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ)]
    have hL := (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (D : E →L[ℝ] E)).map_tsum hs2
    have hR := ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip (D.symm : E →L[ℝ] E)).map_tsum
      (((ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (D : E →L[ℝ] E)).hasSum hs2.hasSum).summable)
    change ∑' n : ℕ, ((n.factorial : ℝ)⁻¹ : ℝ) • (t • S) ^ n =
      ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip (D.symm : E →L[ℝ] E))
        ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (D : E →L[ℝ] E)) (∑' n : ℕ, ((n.factorial : ℝ)⁻¹ : ℝ) • (t • S₀) ^ n))
    rw [hL, hR]; congr 1; funext n; rw [hpow n]
    change ((n.factorial : ℝ)⁻¹ : ℝ) • ((D : E →L[ℝ] E) * (t • S₀) ^ n * (D.symm : E →L[ℝ] E)) =
      ((D : E →L[ℝ] E) * (((n.factorial : ℝ)⁻¹ : ℝ) • (t • S₀) ^ n)) * (D.symm : E →L[ℝ] E)
    rw [mul_smul_comm, smul_mul_assoc]
  rw [hconj]
  change ‖D (NormedSpace.exp (t • S₀) (D.symm z))‖ = ‖z‖
  rw [D.norm_map, hS0 t _, D.symm.norm_map]

private theorem compress_uit_from_super
    {𝕜 : Type} [RCLike 𝕜]
    {Y X : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
    [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
    [IsScalarTower ℝ 𝕜 X] [CompleteSpace X]
    (hUS_Y : IsUniformlySmooth Y)
    (emb : Y →ₗᵢ[𝕜] X) (proj : X →L[𝕜] Y)
    (hproj_norm : ‖proj‖ ≤ 1) (hproj_emb : ∀ y : Y, proj (emb y) = y)
    (hTrans_X : ∀ a b : X, ‖a‖ = 1 → ‖b‖ = 1 → ∃ U : X ≃ₗᵢ[𝕜] X, U a = b)
    {x₀ : X} (hx0_norm : ‖x₀‖ = 1)
    {f₀ : StrongDual ℝ X} (hf0_norm : ‖f₀‖ = 1) (hf0_x0 : f₀ x₀ = 1)
    {Λ₀ : ℝ}
    (hLift_x0 : ∀ v : X, f₀ v = 0 → ∃ S ∈ skewLieSetOver 𝕜 X, S x₀ = v ∧ ‖S‖ ≤ Λ₀ * ‖v‖) :
    IsUniformInfTransitive (skewLieSetOver 𝕜 Y) Λ₀ := by
  intro y fY hy hfY_norm hfY_y v hv_ker
  let x : X := emb y
  have hx : ‖x‖ = 1 := by rw [emb.norm_map, hy]
  obtain ⟨U, hU_eq⟩ := hTrans_X x₀ x hx0_norm hx
  let ιR : Y →ₗᵢ[ℝ] X :=
    { toLinearMap := emb.toLinearMap.restrictScalars ℝ
      norm_map' := emb.norm_map }
  let fX : StrongDual ℝ X := f₀.comp (restrictScalarsLIE U.symm : X →L[ℝ] X)
  have hfX_norm : ‖fX‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]; change ‖f₀ (U.symm z)‖ ≤ ‖z‖
    calc ‖f₀ (U.symm z)‖ ≤ ‖f₀‖ * ‖U.symm z‖ := f₀.le_opNorm _
      _ ≤ 1 * ‖z‖ := by rw [U.symm.norm_map]; exact mul_le_mul_of_nonneg_right hf0_norm.le (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  have hfX_x : fX x = 1 := by change f₀ (U.symm x) = 1; rw [← hU_eq, U.symm_apply_apply, hf0_x0]
  let fY' : StrongDual ℝ Y := fX.comp ιR.toContinuousLinearMap
  have hfY'_norm : ‖fY'‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]; change ‖fX (emb z)‖ ≤ ‖z‖
    calc ‖fX (emb z)‖ ≤ ‖fX‖ * ‖emb z‖ := fX.le_opNorm _
      _ ≤ 1 * ‖z‖ := by rw [emb.norm_map]; exact mul_le_mul_of_nonneg_right hfX_norm (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  have hfY'_y : fY' y = 1 := hfX_x
  have hfY_eq : fY' = fY :=
    supporting_functional_unique_of_isUniformlySmooth hUS_Y hy ⟨hfY'_norm, hfY'_y⟩ ⟨hfY_norm, hfY_y⟩
  have hfv : f₀ (U.symm (emb v)) = 0 := by
    change fY' v = 0; rw [hfY_eq, hv_ker]
  obtain ⟨S0, hS0_mem, hS0_eq, hS0_norm⟩ := hLift_x0 (U.symm (emb v)) hfv
  let S_X : X →L[ℝ] X := (restrictScalarsLIE U : X →L[ℝ] X) * S0 * (restrictScalarsLIE U.symm : X →L[ℝ] X)
  have hSX_skew : IsExpSkewHermitian S_X := isExpSkewHermitian_conj_mt (restrictScalarsLIE U) hS0_mem.2
  have hSX_norm : ‖S_X‖ ≤ Λ₀ * ‖v‖ := by
    have hnorm_rhs : 0 ≤ Λ₀ * ‖v‖ := by
      rw [← emb.norm_map v, ← U.symm.norm_map (emb v)]
      exact (norm_nonneg S0).trans hS0_norm
    refine ContinuousLinearMap.opNorm_le_bound _ hnorm_rhs fun z => ?_
    change ‖U (S0 (U.symm z))‖ ≤ Λ₀ * ‖v‖ * ‖z‖
    rw [U.norm_map]
    calc ‖S0 (U.symm z)‖ ≤ ‖S0‖ * ‖U.symm z‖ := S0.le_opNorm _
      _ ≤ (Λ₀ * ‖U.symm (emb v)‖) * ‖z‖ := by
          rw [U.symm.norm_map]; exact mul_le_mul_of_nonneg_right hS0_norm (norm_nonneg z)
      _ = Λ₀ * ‖v‖ * ‖z‖ := by rw [U.symm.norm_map, emb.norm_map]
  let QR : X →L[ℝ] Y := proj.restrictScalars ℝ
  have hQR_norm : ‖QR‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]; exact (proj.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) hproj_norm)
  obtain ⟨hSY_skew, hSY_norm⟩ := compress_skew_by_retraction ιR QR hQR_norm hproj_emb hSX_skew
  refine ⟨QR.comp (S_X.comp ιR.toContinuousLinearMap), ⟨fun c z => ?_, hSY_skew⟩, ?_, hSY_norm.trans hSX_norm⟩
  · change proj (U (S0 (U.symm (emb (c • z))))) = c • proj (U (S0 (U.symm (emb z))))
    rw [map_smul, map_smul, hS0_mem.1 c _, map_smul, map_smul]
  · change proj (U (S0 (U.symm x))) = v
    rw [← hU_eq, U.symm_apply_apply, hS0_eq, U.apply_symm_apply, hproj_emb]

private lemma clm_eq_zero_of_conj {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃ₗᵢ[ℝ] E) (S : E →L[ℝ] E)
    (h : (T : E →L[ℝ] E) * S * (T.symm : E →L[ℝ] E) = 0) : S = 0 := by
  ext a
  have h1 := congrArg (fun U : E →L[ℝ] E => T.symm (U (T a))) h
  simpa using h1

private lemma lie_apply_conj_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃ₗᵢ[ℝ] E) (S : E →L[ℝ] E) {y x : E} (hT : T y = x) (hS : S y = 0) :
    ((T : E →L[ℝ] E) * S * (T.symm : E →L[ℝ] E)) x = 0 := by
  change T (S (T.symm x)) = 0
  rw [← hT, T.symm_apply_apply, hS, map_zero]

private theorem microtransitive_exists_lift_x0
    {𝕜 : Type} [RCLike 𝕜]
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
    [IsScalarTower ℝ 𝕜 X] [CompleteSpace X] [UniformConvexSpace X]
    (hX_MT : IsMicrotransitiveOver 𝕜 X)
    (hX_US : IsUniformlySmooth X)
    (hZ_inf : ¬ Module.Finite ℝ (skewSubmoduleOver 𝕜 X))
    {x₀ : X} (hx0_norm : ‖x₀‖ = 1)
    {f₀ : StrongDual ℝ X} (hf0_norm : ‖f₀‖ = 1) (hf0_x0 : f₀ x₀ = 1)
    {v_ind : X} (hv_ind_ne : v_ind ≠ 0) (hv_ind : ∀ c : ℝ, v_ind ≠ c • x₀)
    (hLumer : LumerSkewHermitian.{u})
    (hSinclair : SinclairSpectralRadius.{u})
    (hHeinrich : HeinrichUltrapowerDuality.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hPaleyWiener : PaleyWienerBoundedGroupIdentity.{u}) :
    ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ v : X, f₀ v = 0 → ∃ S ∈ skewLieSetOver 𝕜 X, S x₀ = v ∧ ‖S‖ ≤ Λ₀ * ‖v‖ := by
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hZ_closed : IsClosed (skewLieSetOver 𝕜 X) := (isNormClosedLieSubalgebra_skewLieSetOver 𝕜 X).1
  have : CompleteSpace (skewSubmoduleOver 𝕜 X) := hZ_closed.completeSpace_coe
  let kerF0 : Submodule ℝ X := LinearMap.ker (f₀ : X →ₗ[ℝ] ℝ)
  have hkerF0_closed : IsClosed (kerF0 : Set X) := isClosed_eq f₀.continuous continuous_const
  have : CompleteSpace kerF0 := hkerF0_closed.completeSpace_coe
  let ev₀ : skewSubmoduleOver 𝕜 X →L[ℝ] X :=
    (ContinuousLinearMap.apply ℝ X x₀).comp (skewSubmoduleOver 𝕜 X).subtypeL
  let ev : skewSubmoduleOver 𝕜 X →L[ℝ] kerF0 :=
    ev₀.codRestrict kerF0 fun S => exp_skew_state_zero S.2.2 hx0_norm hf0_norm.le hf0_x0
  have hev_surj : Function.Surjective ev := by
    by_contra hNotSurj
    have hSeq_v : ∀ m : ℕ, ∃ v : kerF0, ‖v‖ = 1 ∧
        ∀ S : skewSubmoduleOver 𝕜 X, ‖S‖ ≤ (m : ℝ) + 1 → (1 / 4 : ℝ) ≤ ‖v - ev S‖ :=
      fun m => exists_unit_far_of_not_surjective_sub (skewSubmoduleOver 𝕜 X) hZ_closed kerF0 hkerF0_closed
        ev hNotSurj ((m : ℝ) + 1) (by positivity)
    choose vSeq hvSeq_norm hvSeq_far using hSeq_v
    let W := BanachUltrapower X 𝒰
    have : UniformConvexSpace W := BanachUltrapower.uniformConvexSpace_ultrapower
    have hW_US : IsUniformlySmooth W := BanachUltrapower.isUniformlySmooth_ultrapower hX_US
    have hW_dim2 : 2 ≤ Module.rank ℝ W := by
      let dx0 : W := BanachUltrapower.diagEmbed X 𝒰 x₀
      let dv : W := BanachUltrapower.diagEmbed X 𝒰 v_ind
      have hlindep : LinearIndependent ℝ ![dx0, dv] := by
        rw [Fintype.linearIndependent_iff]
        intro coef hcoef
        have hsum : coef 0 • x₀ + coef 1 • v_ind = 0 := by
          apply (BanachUltrapower.diagEmbed X 𝒰).injective
          rw [map_add, map_smul, map_smul, map_zero]
          simpa [Fin.sum_univ_two, dx0, dv] using hcoef
        by_cases hc1 : coef 1 = 0
        · have hc0 : coef 0 = 0 := by
            rw [hc1, zero_smul, add_zero] at hsum
            exact (smul_eq_zero.mp hsum).resolve_right (by intro h; rw [h, norm_zero] at hx0_norm; norm_num at hx0_norm)
          intro i; fin_cases i <;> assumption
        · exfalso
          have hv_eq : v_ind = (-(coef 0 / coef 1)) • x₀ := by
            have h1 : coef 1 • v_ind = (-coef 0) • x₀ := by
              rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
            calc v_ind = (coef 1)⁻¹ • (coef 1 • v_ind) := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
              _ = (coef 1)⁻¹ • ((-coef 0) • x₀) := by rw [h1]
              _ = (-(coef 0 / coef 1)) • x₀ := by rw [smul_smul]; congr 1; ring
          exact hv_ind (-(coef 0 / coef 1)) hv_eq
      have hcard := hlindep.cardinal_lift_le_rank
      simpa using hcard
    let G : Subgroup (W ≃ₗᵢ[ℝ] W) :=
      { carrier := {U : W ≃ₗᵢ[ℝ] W | ∃ Tseq : ℕ → (X ≃ₗᵢ[𝕜] X),
          U = restrictScalarsLIE (BanachUltrapower.ultraIsoOver (𝒰 := 𝒰) Tseq)}
        one_mem' := ⟨fun _ => LinearIsometryEquiv.refl 𝕜 X, by
          ext a; refine Quotient.inductionOn a fun s => rfl⟩
        mul_mem' := by
          rintro _ _ ⟨T1, rfl⟩ ⟨T2, rfl⟩
          refine ⟨fun m => (T2 m).trans (T1 m), ?_⟩
          ext a; refine Quotient.inductionOn a fun s => rfl
        inv_mem' := by
          rintro _ ⟨T1, rfl⟩
          refine ⟨fun m => (T1 m).symm, ?_⟩
          ext a; refine Quotient.inductionOn a fun s => rfl }
    have hG_mt : IsSubgroupMicrotransitive G := by
      intro ε hε
      obtain ⟨δ, hδ, hstep⟩ := hX_MT (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun a b ha hb hab => ?_⟩
      obtain ⟨x, rfl, hx⟩ := BanachUltrapower.exists_unit_rep (𝒰 := 𝒰) ha
      obtain ⟨y, rfl, hy⟩ := BanachUltrapower.exists_unit_rep (𝒰 := 𝒰) hb
      have hclose : ∀ᶠ n in (𝒰 : Filter ℕ), ‖x.seq n - y.seq n‖ < δ := by
        have ht := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (x - y)
        rw [BanachUltrapower.mk_sub] at ht
        exact ht.eventually (Iio_mem_nhds (by rwa [norm_sub_rev]))
      have hchoose : ∀ n : ℕ, ∃ T : X ≃ₗᵢ[𝕜] X,
          ‖x.seq n - y.seq n‖ < δ →
            T (x.seq n) = y.seq n ∧ ‖(T : X →L[𝕜] X) - ContinuousLinearMap.id 𝕜 X‖ < ε / 2 := by
        intro n
        by_cases h : ‖x.seq n - y.seq n‖ < δ
        · obtain ⟨T, hTxy, hTn⟩ := hstep (x.seq n) (y.seq n) (hx n) (hy n) h
          exact ⟨T, fun _ => ⟨hTxy, hTn⟩⟩
        · exact ⟨LinearIsometryEquiv.refl 𝕜 X, fun h' => absurd h' h⟩
      choose Tseq hT using hchoose
      refine ⟨restrictScalarsLIE (BanachUltrapower.ultraIsoOver (𝒰 := 𝒰) Tseq), ⟨Tseq, rfl⟩, ?_, ?_⟩
      · change BanachUltrapower.mk ⟨fun n => Tseq n (x.seq n), _⟩ = BanachUltrapower.mk y
        rw [BanachUltrapower.mk_eq_iff]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hclose] with n hn
        simp [(hT n hn).1]
      · have hle : ‖((BanachUltrapower.ultraIsoOver (𝒰 := 𝒰) Tseq : W ≃ₗᵢ[𝕜] W) : W →L[𝕜] W) -
            ContinuousLinearMap.id 𝕜 W‖ ≤ ε / 2 :=
          BanachUltrapower.norm_ultraIsoOver_sub_id_le Tseq (half_pos hε).le (by
            filter_upwards [hclose] with n hn
            exact (hT n hn).2.le)
        rw [show (1 : W →L[ℝ] W) = ContinuousLinearMap.id ℝ W from rfl, norm_restrictScalarsLIE_sub_id]
        linarith
    let g0 : Set (W →L[ℝ] W) :=
      {U : W →L[ℝ] W | ∃ (Sseq : ℕ → (X →L[ℝ] X)) (hSb : ∃ B : ℝ, 0 ≤ B ∧ ∀ m, ‖Sseq m‖ ≤ B),
        (∀ m, Sseq m ∈ skewLieSetOver 𝕜 X) ∧ U = BanachUltrapower.ultraCLM (𝒰 := 𝒰) Sseq hSb}
    let g : Set (W →L[ℝ] W) := closure g0
    have hg0_skew : ∀ U ∈ g0, IsExpSkewHermitian U := by
      rintro _ ⟨Sseq, hSb, hSm, rfl⟩ t a
      rw [← BanachUltrapower.ultraCLM_smul, BanachUltrapower.exp_ultraCLM]
      obtain ⟨sa, rfl⟩ : ∃ sa : BoundedSeq X, BanachUltrapower.mk (𝒰 := 𝒰) sa = a := Quotient.exists_rep a
      rw [BanachUltrapower.ultraCLM_mk]
      have hlim1 := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰)
        ⟨fun m => NormedSpace.exp (t • Sseq m) (sa.seq m), by
          obtain ⟨C, hC, hS⟩ := hSb
          obtain ⟨Cx, hCx, hsa⟩ := sa.bdd
          exact ⟨Real.exp (|t| * C) * Cx, mul_nonneg (Real.exp_pos _).le hCx, fun m =>
            ((NormedSpace.exp (t • Sseq m)).le_opNorm _).trans
              (mul_le_mul (BanachUltrapower.norm_exp_clm_le _ (mul_nonneg (abs_nonneg t) hC) (by
                rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hS m) (abs_nonneg t)))
                (hsa m) (norm_nonneg _) (Real.exp_pos _).le)⟩⟩
      have hlim2 := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) sa
      have heq : (fun m => ‖NormedSpace.exp (t • Sseq m) (sa.seq m)‖) = fun m => ‖sa.seq m‖ :=
        funext fun m => (hSm m).2 t (sa.seq m)
      change Tendsto (fun m => ‖NormedSpace.exp (t • Sseq m) (sa.seq m)‖) (𝒰 : Filter ℕ) _ at hlim1
      rw [heq] at hlim1
      exact tendsto_nhds_unique hlim1 hlim2
    have hg_skew : ∀ U ∈ g, IsExpSkewHermitian U := by
      intro U hUg t a
      have hcont : Continuous (fun V : W →L[ℝ] W => ‖NormedSpace.exp (t • V) a‖) :=
        ((ContinuousLinearMap.apply ℝ W a).continuous.comp
          (continuous_exp_real.comp (continuous_const_smul t))).norm
      have hclosed : IsClosed {V : W →L[ℝ] W | ‖NormedSpace.exp (t • V) a‖ = ‖a‖} :=
        isClosed_eq hcont continuous_const
      exact hclosed.closure_subset_iff.mpr (fun V hV => hg0_skew V hV t a) hUg
    have hg_lie : IsNormClosedLieSubalgebra g := by
      have hlieX := isNormClosedLieSubalgebra_skewLieSetOver 𝕜 X
      have hg0_zero : (0 : W →L[ℝ] W) ∈ g0 :=
        ⟨fun _ => 0, ⟨0, le_rfl, fun _ => by simp⟩, fun _ => hlieX.2.1, by
          ext a; refine Quotient.inductionOn a fun s => ?_
          show (0 : W) = BanachUltrapower.mk ⟨fun _ => 0, _⟩
          rw [← BanachUltrapower.mk_zero]; congr 1⟩
      have hg0_add : ∀ A ∈ g0, ∀ B ∈ g0, A + B ∈ g0 := by
        rintro _ ⟨S1, h1b, h1m, rfl⟩ _ ⟨S2, h2b, h2m, rfl⟩
        have ⟨B1, hB1_0, hB1⟩ := h1b
        have ⟨B2, hB2_0, hB2⟩ := h2b
        exact ⟨fun m => S1 m + S2 m,
          ⟨B1 + B2, add_nonneg hB1_0 hB2_0, fun m =>
            (norm_add_le _ _).trans (add_le_add (hB1 m) (hB2 m))⟩,
          fun m => hlieX.2.2.1 _ (h1m m) _ (h2m m), (BanachUltrapower.ultraCLM_add S1 S2 h1b h2b).symm⟩
      have hg0_smul : ∀ (c : ℝ), ∀ A ∈ g0, c • A ∈ g0 := by
        rintro c _ ⟨S1, h1b, h1m, rfl⟩
        have ⟨B1, hB1_0, hB1⟩ := h1b
        exact ⟨fun m => c • S1 m,
          ⟨|c| * B1, mul_nonneg (abs_nonneg c) hB1_0, fun m => by
            rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB1 m) (abs_nonneg c)⟩,
          fun m => hlieX.2.2.2.1 c _ (h1m m), (BanachUltrapower.ultraCLM_smul c S1 h1b).symm⟩
      have hg0_br : ∀ A ∈ g0, ∀ B ∈ g0, opBracket A B ∈ g0 := by
        rintro _ ⟨S1, h1b, h1m, rfl⟩ _ ⟨S2, h2b, h2m, rfl⟩
        have ⟨B1, hB1_0, hB1⟩ := h1b
        have ⟨B2, hB2_0, hB2⟩ := h2b
        refine ⟨fun m => opBracket (S1 m) (S2 m),
          ⟨2 * B1 * B2, by positivity, fun m => by
            calc ‖S1 m * S2 m - S2 m * S1 m‖ ≤ ‖S1 m * S2 m‖ + ‖S2 m * S1 m‖ := norm_sub_le _ _
              _ ≤ ‖S1 m‖ * ‖S2 m‖ + ‖S2 m‖ * ‖S1 m‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
              _ ≤ B1 * B2 + B2 * B1 :=
                  add_le_add (mul_le_mul (hB1 m) (hB2 m) (norm_nonneg _) hB1_0)
                    (mul_le_mul (hB2 m) (hB1 m) (norm_nonneg _) hB2_0)
              _ = _ := by ring⟩,
          fun m => hlieX.2.2.2.2 _ (h1m m) _ (h2m m), ?_⟩
        simp only [opBracket]
        rw [← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_mul, ← BanachUltrapower.ultraCLM_sub]
      refine ⟨isClosed_closure, subset_closure hg0_zero, ?_, ?_, ?_⟩
      · intro A hA B hB
        have hsub : (fun p : (W →L[ℝ] W) × (W →L[ℝ] W) => p.1 + p.2) '' (g0 ×ˢ g0) ⊆ g0 := by
          rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact hg0_add a ha b hb
        have hmem : (A, B) ∈ closure (g0 ×ˢ g0) := by rw [closure_prod_eq]; exact ⟨hA, hB⟩
        exact closure_mono hsub (image_closure_subset_closure_image continuous_add ⟨(A, B), hmem, rfl⟩)
      · intro c A hA
        have hsub : (fun U : W →L[ℝ] W => c • U) '' g0 ⊆ g0 := by
          rintro _ ⟨a, ha, rfl⟩; exact hg0_smul c a ha
        exact closure_mono hsub (image_closure_subset_closure_image (continuous_const_smul c) ⟨A, hA, rfl⟩)
      · intro A hA B hB
        have hcont : Continuous (fun p : (W →L[ℝ] W) × (W →L[ℝ] W) => opBracket p.1 p.2) :=
          (continuous_fst.mul continuous_snd).sub (continuous_snd.mul continuous_fst)
        have hsub : (fun p : (W →L[ℝ] W) × (W →L[ℝ] W) => opBracket p.1 p.2) '' (g0 ×ˢ g0) ⊆ g0 := by
          rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact hg0_br a ha b hb
        have hmem : (A, B) ∈ closure (g0 ×ˢ g0) := by rw [closure_prod_eq]; exact ⟨hA, hB⟩
        exact closure_mono hsub (image_closure_subset_closure_image hcont ⟨(A, B), hmem, rfl⟩)
    have hg_norm : ∀ T ∈ G, ∀ S ∈ g, (T : W →L[ℝ] W) * S * (T.symm : W →L[ℝ] W) ∈ g := by
      rintro _ ⟨Tseq, rfl⟩ S hS
      set U : W ≃ₗᵢ[ℝ] W := restrictScalarsLIE (BanachUltrapower.ultraIsoOver (𝒰 := 𝒰) Tseq)
      have hsub : (fun V : W →L[ℝ] W => (U : W →L[ℝ] W) * V * (U.symm : W →L[ℝ] W)) '' g0 ⊆ g0 := by
        rintro _ ⟨_, ⟨Sseq, ⟨B, hB0, hB⟩, hSm, rfl⟩, rfl⟩
        refine ⟨fun m => ((restrictScalarsLIE (Tseq m) : X →L[ℝ] X) * Sseq m *
            (restrictScalarsLIE (Tseq m).symm : X →L[ℝ] X)),
          ⟨B, hB0, fun m => by
            refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun z => ?_
            change ‖Tseq m (Sseq m ((Tseq m).symm z))‖ ≤ _
            rw [(Tseq m).norm_map]
            calc ‖Sseq m ((Tseq m).symm z)‖ ≤ ‖Sseq m‖ * ‖(Tseq m).symm z‖ := (Sseq m).le_opNorm _
              _ = ‖Sseq m‖ * ‖z‖ := by rw [(Tseq m).symm.norm_map]
              _ ≤ B * ‖z‖ := mul_le_mul_of_nonneg_right (hB m) (norm_nonneg z)⟩,
          fun m => ?_, ?_⟩
        · refine ⟨fun c z => ?_, ?_⟩
          · change Tseq m (Sseq m ((Tseq m).symm (c • z))) = c • Tseq m (Sseq m ((Tseq m).symm z))
            rw [map_smul, (hSm m).1 c _, map_smul]
          · exact isExpSkewHermitian_conj_mt (restrictScalarsLIE (Tseq m)) (hSm m).2
        · ext a; refine Quotient.inductionOn a fun sa => rfl
      have hcont : Continuous (fun V : W →L[ℝ] W => (U : W →L[ℝ] W) * V * (U.symm : W →L[ℝ] W)) :=
        (continuous_const.mul continuous_id).mul continuous_const
      exact closure_mono hsub (image_closure_subset_closure_image hcont ⟨S, hS, rfl⟩)
    let x0SeqB : BoundedSeq X := BanachUltrapower.diagSeq x₀
    let x0Hat : W := BanachUltrapower.diagEmbed X 𝒰 x₀
    have hx0Hat_norm : ‖x0Hat‖ = 1 := by
      rw [(BanachUltrapower.diagEmbed X 𝒰).norm_map, hx0_norm]
    let f0SeqB : BoundedSeq (StrongDual ℝ X) := BanachUltrapower.diagSeq f₀
    let f0Hat : StrongDual ℝ W :=
      BanachUltrapower.ultrapowerDualMap X 𝒰 (BanachUltrapower.diagEmbed (StrongDual ℝ X) 𝒰 f₀)
    have hf0Hat_norm : ‖f0Hat‖ ≤ 1 := by
      calc ‖f0Hat‖ ≤ ‖BanachUltrapower.ultrapowerDualMap X 𝒰‖ *
            ‖BanachUltrapower.diagEmbed (StrongDual ℝ X) 𝒰 f₀‖ :=
            (BanachUltrapower.ultrapowerDualMap X 𝒰).le_opNorm _
        _ ≤ 1 * 1 := by
            rw [(BanachUltrapower.diagEmbed (StrongDual ℝ X) 𝒰).norm_map]
            exact mul_le_mul (BanachUltrapower.norm_ultrapowerDualMap_le X 𝒰) hf0_norm.le (norm_nonneg f₀) zero_le_one
        _ = 1 := one_mul 1
    have hf0Hat_x0 : f0Hat x0Hat = 1 := by
      have hlim := BanachUltrapower.tendsto_dualPairing (𝒰 := 𝒰) f0SeqB x0SeqB
      have h1 : (fun m : ℕ => f0SeqB.seq m (x0SeqB.seq m)) = fun _ => (1 : ℝ) := funext fun _ => hf0_x0
      rw [h1] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    let vSeqB : BoundedSeq X := ⟨fun m => (vSeq m : X), 1, zero_le_one, fun m => (hvSeq_norm m).le⟩
    let vHat : W := BanachUltrapower.mk vSeqB
    have hvHat_ker : f0Hat vHat = 0 := by
      have hlim := BanachUltrapower.tendsto_dualPairing (𝒰 := 𝒰) f0SeqB vSeqB
      have h0 : (fun m => f0SeqB.seq m (vSeqB.seq m)) = fun _ => (0 : ℝ) := funext fun m => (vSeq m).2
      rw [h0] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hvHat_not_orb : vHat ∉ orbitClosure g x0Hat := by
      have hfar_g0 : ∀ S ∈ g0, (1 / 4 : ℝ) ≤ ‖vHat - S x0Hat‖ := by
        rintro _ ⟨Sseq, ⟨B, hB0, hB⟩, hSm, rfl⟩
        change (1 / 4 : ℝ) ≤ ‖BanachUltrapower.mk vSeqB -
          BanachUltrapower.ultraCLM (𝒰 := 𝒰) Sseq ⟨B, hB0, hB⟩ (BanachUltrapower.mk x0SeqB)‖
        rw [BanachUltrapower.ultraCLM_mk, ← BanachUltrapower.mk_sub]
        refine BanachUltrapower.le_norm_mk_of_eventually ?_
        obtain ⟨M, hM⟩ := exists_nat_gt B
        refine Filter.Eventually.mono (hyperfilter_le_atTop (eventually_ge_atTop M)) fun m hm => ?_
        have hSm_le : ‖(⟨Sseq m, hSm m⟩ : skewSubmoduleOver 𝕜 X)‖ ≤ (m : ℝ) + 1 := by
          have : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          exact (hB m).trans (by linarith)
        exact hvSeq_far m ⟨Sseq m, hSm m⟩ hSm_le
      have hfar_g : ∀ S ∈ g, (1 / 4 : ℝ) ≤ ‖vHat - S x0Hat‖ := by
        intro S hS
        have hcl : IsClosed {V : W →L[ℝ] W | (1 / 4 : ℝ) ≤ ‖vHat - V x0Hat‖} :=
          isClosed_le continuous_const
            ((continuous_const.sub (ContinuousLinearMap.apply ℝ W x0Hat).continuous).norm)
        exact hcl.closure_subset_iff.mpr hfar_g0 hS
      intro hmem
      rw [orbitClosure, Metric.mem_closure_iff] at hmem
      obtain ⟨_, ⟨S, hSg, rfl⟩, hdist⟩ := hmem (1 / 4) (by norm_num)
      rw [dist_eq_norm] at hdist
      linarith [hfar_g S hSg]
    have hIso_W : ∃ K ∈ isotropySet g x0Hat, K ≠ 0 := by
      by_contra hTriv
      push Not at hTriv
      have hBB : ∃ c : ℝ, 0 < c ∧ ∀ S ∈ skewLieSetOver 𝕜 X, ∀ y : X, c * ‖S‖ * ‖y‖ ≤ ‖S y‖ := by
        by_contra hNotBB
        push Not at hNotBB
        have hseq : ∀ n : ℕ, ∃ S ∈ skewLieSetOver 𝕜 X, ∃ y : X, ‖S‖ = 1 ∧ ‖y‖ = 1 ∧ ‖S y‖ < 1 / ((n : ℝ) + 1) := by
          intro n
          obtain ⟨S, hSm, y, hlt⟩ := hNotBB (1 / ((n : ℝ) + 1)) (by positivity)
          have hS_ne : S ≠ 0 := by intro h0; subst h0; simp at hlt
          have hy_ne : y ≠ 0 := by intro h0; subst h0; simp at hlt
          have hSpos : 0 < ‖S‖ := norm_pos_iff.mpr hS_ne
          have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
          refine ⟨‖S‖⁻¹ • S, (isNormClosedLieSubalgebra_skewLieSetOver 𝕜 X).2.2.2.1 _ _ hSm,
            ‖y‖⁻¹ • y,
            by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hSpos, inv_mul_cancel₀ hSpos.ne'],
            by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos, inv_mul_cancel₀ hypos.ne'], ?_⟩
          rw [smul_apply, map_smul, smul_smul, norm_smul, Real.norm_eq_abs,
            abs_mul, abs_inv, abs_inv, abs_of_pos hSpos, abs_of_pos hypos, ← mul_inv,
            ← div_eq_inv_mul, div_lt_iff₀ (mul_pos hSpos hypos)]
          linarith
        choose Sseq hSseq_m ySeq hSseq_n hySeq_n hSy_lt using hseq
        let Shat : W →L[ℝ] W := BanachUltrapower.ultraCLM (𝒰 := 𝒰) Sseq ⟨1, zero_le_one, fun m => (hSseq_n m).le⟩
        let ySeqB : BoundedSeq X := ⟨ySeq, 1, zero_le_one, fun m => (hySeq_n m).le⟩
        let yhat : W := BanachUltrapower.mk ySeqB
        have hShat_g : Shat ∈ g := subset_closure ⟨Sseq, ⟨1, zero_le_one, fun m => (hSseq_n m).le⟩, hSseq_m, rfl⟩
        have hyhat_norm : ‖yhat‖ = 1 := by
          have h := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) ySeqB
          have h1 : (fun m => ‖ySeqB.seq m‖) = fun _ => (1 : ℝ) := funext hySeq_n
          rw [h1] at h; exact tendsto_nhds_unique h tendsto_const_nhds
        have hShat_ne : Shat ≠ 0 := by
          have hz : ∀ m : ℕ, ∃ z : X, ‖z‖ = 1 ∧ 1 / 2 < ‖Sseq m z‖ := by
            intro m
            have hex : ∃ w : X, w ≠ 0 ∧ (1 / 2 : ℝ) * ‖w‖ < ‖Sseq m w‖ := by
              by_contra hall; push Not at hall
              have hle : ‖Sseq m‖ ≤ 1 / 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => by
                by_cases hw : w = 0
                · simp [hw]
                · exact hall w hw
              linarith [hSseq_n m]
            obtain ⟨w, hw0, hhw⟩ := hex
            have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
            refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwpos,
              inv_mul_cancel₀ hwpos.ne'], ?_⟩
            rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwpos,
              ← div_eq_inv_mul, lt_div_iff₀ hwpos]; exact hhw
          choose zSeq hz_n hz_val using hz
          let zSeqB : BoundedSeq X := ⟨zSeq, 1, zero_le_one, fun m => (hz_n m).le⟩
          intro h0
          have hval0 : Shat (BanachUltrapower.mk zSeqB) = 0 := by rw [h0, zero_apply]
          rw [BanachUltrapower.ultraCLM_mk] at hval0
          have hge : (1 / 2 : ℝ) ≤ ‖BanachUltrapower.mk (𝒰 := 𝒰)
              ⟨fun m => Sseq m (zSeqB.seq m), 1 * 1, by norm_num, fun m =>
                ((Sseq m).le_opNorm _).trans (mul_le_mul (hSseq_n m).le (hz_n m).le (norm_nonneg _) zero_le_one)⟩‖ :=
            BanachUltrapower.le_norm_mk_of_eventually (Eventually.of_forall fun m => (hz_val m).le)
          rw [hval0, norm_zero] at hge
          norm_num at hge
        have hShat_yhat : Shat yhat = 0 := by
          rw [BanachUltrapower.ultraCLM_mk, ← BanachUltrapower.mk_zero, BanachUltrapower.mk_eq_iff]
          have hlim0 : Tendsto (fun m => ‖Sseq m (ySeq m)‖) (𝒰 : Filter ℕ) (nhds 0) :=
            squeeze_zero (fun _ => norm_nonneg _) (fun m => (hSy_lt m).le)
              (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hyperfilter_le_atTop)
          have heq0 : (fun n => ‖Sseq n (ySeqB.seq n) - (0 : BoundedSeq X).seq n‖) =
              fun m => ‖Sseq m (ySeq m)‖ := funext fun m => by show ‖Sseq m (ySeq m) - 0‖ = _; simp
          rw [heq0]; exact hlim0
        have hConn_W : IsConnected {z : W | ‖z‖ = 1} := by
          let dv : W := BanachUltrapower.diagEmbed X 𝒰 v_ind
          refine isConnected_unitSphere_of_two_indep hx0Hat_norm
            (by intro h0; exact hv_ind_ne ((BanachUltrapower.diagEmbed X 𝒰).injective (by simpa [dv] using h0)))
            (fun c hc => hv_ind c ((BanachUltrapower.diagEmbed X 𝒰).injective (by simpa [dv, x0Hat] using hc)))
        have hG_trans : ∃ T ∈ G, T yhat = x0Hat := by
          obtain ⟨δ, hδ, hstep⟩ := hG_mt 1 zero_lt_one
          let S : Set W := {z : W | ‖z‖ = 1}
          let O : Set W := {z ∈ S | ∃ T ∈ G, T yhat = z}
          have hO_open : IsOpen (Subtype.val ⁻¹' O : Set S) := by
            rw [Metric.isOpen_iff]
            rintro ⟨z, hzS⟩ ⟨_, T, hTG, hTz⟩
            refine ⟨δ, hδ, ?_⟩
            rintro ⟨w, hwS⟩ hwdist
            obtain ⟨U, hUG, hUzw, -⟩ := hstep z w hzS hwS (by simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hwdist)
            exact ⟨hwS, U * T, G.mul_mem hUG hTG, by change U (T yhat) = w; rw [hTz, hUzw]⟩
          have hO_closed : IsClosed (Subtype.val ⁻¹' O : Set S) := by
            rw [← isOpen_compl_iff, Metric.isOpen_iff]
            rintro ⟨z, hzS⟩ hznot
            refine ⟨δ, hδ, ?_⟩
            rintro ⟨w, hwS⟩ hwdist ⟨_, T, hTG, hTw⟩
            obtain ⟨U, hUG, hUwz, -⟩ := hstep w z hwS hzS (by simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hwdist)
            exact hznot ⟨hzS, U * T, G.mul_mem hUG hTG, by change U (T yhat) = z; rw [hTw, hUwz]⟩
          have : ConnectedSpace S := Subtype.connectedSpace hConn_W
          have huniv : (Subtype.val ⁻¹' O : Set S) = Set.univ :=
            (isClopen_iff.mp ⟨hO_closed, hO_open⟩).resolve_left
              (Set.nonempty_iff_ne_empty.mp ⟨⟨yhat, hyhat_norm⟩, hyhat_norm, 1, G.one_mem, rfl⟩)
          have hx0_mem : (⟨x0Hat, hx0Hat_norm⟩ : S) ∈ (Subtype.val ⁻¹' O : Set S) := by rw [huniv]; trivial
          exact hx0_mem.2
        obtain ⟨T, hTG, hT_eq⟩ := hG_trans
        exact hShat_ne (clm_eq_zero_of_conj T Shat
          (hTriv _ ⟨hg_norm T hTG Shat hShat_g, lie_apply_conj_zero T Shat hT_eq hShat_yhat⟩))
      obtain ⟨c, hc_pos, hBB_le⟩ := hBB
      have hZ_ne : ∃ S ∈ skewLieSetOver 𝕜 X, S ≠ 0 := by
        by_contra hall; push Not at hall
        have hsub : Subsingleton (skewSubmoduleOver 𝕜 X) :=
          ⟨fun A B => Subtype.ext (by rw [hall A.1 A.2, hall B.1 B.2])⟩
        exact hZ_inf inferInstance
      have hX_rank2 : 2 ≤ Module.rank ℝ X := by
        have hlindep : LinearIndependent ℝ ![x₀, v_ind] := by
          rw [Fintype.linearIndependent_iff]
          intro coef hcoef
          have hsum : coef 0 • x₀ + coef 1 • v_ind = 0 := by simpa [Fin.sum_univ_two] using hcoef
          by_cases hc1 : coef 1 = 0
          · have hc0 : coef 0 = 0 := by
              rw [hc1, zero_smul, add_zero] at hsum
              exact (smul_eq_zero.mp hsum).resolve_right
                (by intro h; rw [h, norm_zero] at hx0_norm; norm_num at hx0_norm)
            intro i; fin_cases i <;> assumption
          · exfalso
            have hv_eq : v_ind = (-(coef 0 / coef 1)) • x₀ := by
              have h1 : coef 1 • v_ind = (-coef 0) • x₀ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hsum
              calc v_ind = (coef 1)⁻¹ • (coef 1 • v_ind) := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
                _ = (coef 1)⁻¹ • ((-coef 0) • x₀) := by rw [h1]
                _ = (-(coef 0 / coef 1)) • x₀ := by rw [smul_smul]; congr 1; ring
            exact hv_ind (-(coef 0 / coef 1)) hv_eq
        simpa using hlindep.cardinal_lift_le_rank
      have hFin_span := (p15_boundedBelowDim hSinclair X (skewLieSetOver 𝕜 X)
        (isNormClosedLieSubalgebra_skewLieSetOver 𝕜 X) (fun _ h => h.2) hZ_ne ⟨c, hc_pos, hBB_le⟩).1
      have hEq_span : Submodule.span ℝ (skewLieSetOver 𝕜 X) = skewSubmoduleOver 𝕜 X :=
        Submodule.span_eq (skewSubmoduleOver 𝕜 X)
      rw [hEq_span] at hFin_span
      exact hZ_inf hFin_span
    have hOrbEq := p15_theorem1_of_citations hW_US hW_dim2 G hG_mt g hg_lie hg_skew hg_norm hx0Hat_norm hIso_W
      ⟨hf0Hat_norm, hf0Hat_x0⟩ hLumer hHeinrich hBCH hPaleyWiener
    apply hvHat_not_orb
    rw [hOrbEq]; exact hvHat_ker
  have hOpen := isOpenMap_of_surjective_sub (skewSubmoduleOver 𝕜 X) hZ_closed kerF0 hkerF0_closed ev hev_surj
  have h0_mem : (0 : kerF0) ∈ ev '' Metric.ball (0 : skewSubmoduleOver 𝕜 X) 1 :=
    ⟨0, Metric.mem_ball_self zero_lt_one, map_zero ev⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hOpen _ Metric.isOpen_ball) 0 h0_mem
  set Λ₀ : ℝ := max 1 (2 / r)
  refine ⟨Λ₀, le_max_left _ _, fun v hv => ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; exact ⟨0, (isNormClosedLieSubalgebra_skewLieSetOver 𝕜 X).2.1, rfl, by simp⟩
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let vs : kerF0 := ⟨(r / (2 * ‖v‖)) • v, by change f₀ ((r / (2 * ‖v‖)) • v) = 0; rw [map_smul, hv, smul_zero]⟩
  have hvs_ball : vs ∈ Metric.ball (0 : kerF0) r := by
    rw [Metric.mem_ball, dist_zero_right]
    change ‖(r / (2 * ‖v‖)) • v‖ < r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hvpos.ne']
    linarith
  obtain ⟨S0, hS0_ball, hS0_eq⟩ := hr_sub hvs_ball
  have hS0_lt1 : ‖S0.1‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hS0_ball
  refine ⟨(2 * ‖v‖ / r) • S0.1,
    (isNormClosedLieSubalgebra_skewLieSetOver 𝕜 X).2.2.2.1 _ _ S0.2, ?_, ?_⟩
  · have h1 : S0.1 x₀ = (r / (2 * ‖v‖)) • v := congrArg Subtype.val hS0_eq
    rw [smul_apply, h1, smul_smul]; field_simp [hr_pos.ne', hvpos.ne']; simp
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : (2 * ‖v‖ / r) * ‖S0.1‖ ≤ 2 * ‖v‖ / r := by nlinarith [div_pos (mul_pos two_pos hvpos) hr_pos]
    calc (2 * ‖v‖ / r) * ‖S0.1‖ ≤ 2 * ‖v‖ / r := h1
      _ = (2 / r) * ‖v‖ := by ring
      _ ≤ Λ₀ * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right 1 (2 / r)) (norm_nonneg v)

/-- Every `𝕜`-microtransitive Banach space `Y` is `Λ'`-Lipschitz-transitive over `𝕜` for some `Λ' ≥ 1`. -/
theorem isLipschitzTransitiveOver_of_isMicrotransitiveOver
    {𝕜 : Type} [RCLike 𝕜]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
    [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y]
    (hMT : IsMicrotransitiveOver 𝕜 Y)
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hUS : UMSTImpliesUniformlySmooth.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hSinclair : SinclairSpectralRadius.{u})
    (hHeinrich : HeinrichUltrapowerDuality.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (hPaleyWiener : PaleyWienerBoundedGroupIdentity.{u}) :
    ∃ Λ' : ℝ, 1 ≤ Λ' ∧ IsLipschitzTransitiveOver 𝕜 Y Λ' := by
  by_cases hnt : Nontrivial Y
  · -- Case 1: `Module.Finite ℝ Y` (hence `Module.Finite 𝕜 Y`)!
    by_cases hFinR : Module.Finite ℝ Y
    · have : Module.Finite ℝ Y := hFinR
      have : Module.Finite 𝕜 Y := Module.Finite.of_restrictScalars_finite ℝ 𝕜 Y
      by_cases hRank2 : ∃ x y : Y, ‖x‖ = 1 ∧ y ≠ 0 ∧ ∀ c : ℝ, y ≠ c • x
      · rcases hRank2 with ⟨u, v, hu, hv, hindep⟩
        have hConn : IsConnected {z : Y | ‖z‖ = 1} :=
          isConnected_unitSphere_of_two_indep hu hv hindep
        have hTrans := transitiveOver_of_isMicrotransitiveOver_and_connected hMT hConn
        obtain ⟨H, _, _, _, ⟨e⟩⟩ := hAuerbach 𝕜 Y hTrans
        refine ⟨9, by norm_num, fun x y hx hy => ?_⟩
        obtain ⟨T, hTxy, hTn⟩ := isLipschitzTransitiveOver_of_innerProductSpace (𝕜 := 𝕜) (H := H)
          (e x) (e y) (by rw [e.norm_map, hx]) (by rw [e.norm_map, hy])
        let T' : Y ≃ₗᵢ[𝕜] Y := (e.trans T).trans e.symm
        refine ⟨T', by simp [T', hTxy], ?_⟩
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
        change ‖e.symm (T (e z)) - z‖ ≤ 9 * ‖x - y‖ * ‖z‖
        have heq : e.symm (T (e z)) - z = e.symm (T (e z) - e z) := by
          rw [map_sub, e.symm_apply_apply]
        rw [heq, e.symm.norm_map]
        calc ‖T (e z) - e z‖
            ≤ ‖(T : H →L[𝕜] H) - ContinuousLinearMap.id 𝕜 H‖ * ‖e z‖ :=
                ContinuousLinearMap.le_opNorm ((T : H →L[𝕜] H) - ContinuousLinearMap.id 𝕜 H) (e z)
          _ ≤ (9 * ‖e x - e y‖) * ‖e z‖ := mul_le_mul_of_nonneg_right hTn (norm_nonneg _)
          _ = 9 * ‖x - y‖ * ‖z‖ := by rw [← map_sub, e.norm_map, e.norm_map]
      · -- `dim_ℝ Y = 1`: unit sphere has only `±x₀`, so `Y` is `1`-LT over `𝕜` (using `±1`)!
        push Not at hRank2
        obtain ⟨w, hw0⟩ := exists_ne (0 : Y)
        have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        set x₀ : Y := ‖w‖⁻¹ • w
        have hx0 : ‖x₀‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwpos, inv_mul_cancel₀ hwpos.ne']
        refine ⟨1, le_rfl, fun x y hx hy => ?_⟩
        obtain ⟨cx, hcx⟩ := hRank2 x₀ x hx0 (by intro h0; rw [h0, norm_zero] at hx; norm_num at hx)
        obtain ⟨cy, hcy⟩ := hRank2 x₀ y hx0 (by intro h0; rw [h0, norm_zero] at hy; norm_num at hy)
        have hcx1 : |cx| = 1 := by
          have := hx; rw [hcx, norm_smul, Real.norm_eq_abs, hx0, mul_one] at this; exact this
        have hcy1 : |cy| = 1 := by
          have := hy; rw [hcy, norm_smul, Real.norm_eq_abs, hx0, mul_one] at this; exact this
        by_cases heq : x = y
        · subst heq; exact ⟨LinearIsometryEquiv.refl 𝕜 Y, rfl, by simp⟩
        · have hy_neg : y = -x := by
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hcx1 with h1 | h1 <;>
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hcy1 with h2 | h2
            · exfalso; exact heq (by rw [hcx, hcy, h1, h2])
            · rw [hcx, hcy, h1, h2]; simp
            · rw [hcx, hcy, h1, h2]; simp
            · exfalso; exact heq (by rw [hcx, hcy, h1, h2])
          refine ⟨LinearIsometryEquiv.neg 𝕜, by simp [hy_neg], ?_⟩
          have hdist : ‖x - y‖ = 2 := by
            rw [hy_neg, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_eq_abs,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), hx, mul_one]
          rw [hdist, one_mul]
          refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
          change ‖-z - z‖ ≤ 2 * ‖z‖
          have : -z - z = (-2 : ℝ) • z := by rw [neg_smul, two_smul, neg_add, sub_eq_add_neg]
          rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · -- Case 2: `¬ Module.Finite ℝ Y` (infinite-dimensional `𝕜`-MT)!
      have hMT_real : IsMicrotransitive Y := isMicrotransitive_of_over hMT
      have : UniformConvexSpace Y := hUC Y (isMicrotransitive_implies_UMST hMT_real)
      have hUS_Y : IsUniformlySmooth Y := hUS Y (isMicrotransitive_implies_UMST hMT_real)
      -- Build the inductive limit `X := InductiveLimitMT 𝕜 Y (Filter.hyperfilter ℕ)`!
      let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
      let X := InductiveLimitMT 𝕜 Y 𝒰
      have hX_MT : IsMicrotransitiveOver 𝕜 X := InductiveLimitMT.isMicrotransitiveOver hMT
      have hX_MT_real : IsMicrotransitive X := isMicrotransitive_of_over hX_MT
      have : UniformConvexSpace X := hUC X (isMicrotransitive_implies_UMST hX_MT_real)
      have hX_US : IsUniformlySmooth X := hUS X (isMicrotransitive_implies_UMST hX_MT_real)
      have hZ_inf : ¬ Module.Finite ℝ (skewSubmoduleOver 𝕜 X) :=
        InductiveLimitMT.not_finite_skewSubmoduleOver hBCH hFinR hMT
      -- Fix a unit vector `x₀ ∈ X` and its unique supporting functional `f₀`!
      obtain ⟨w0, hw0⟩ := exists_ne (0 : Y)
      have hw0_pos : 0 < ‖w0‖ := norm_pos_iff.mpr hw0
      let y₀ : Y := ‖w0‖⁻¹ • w0
      have hy0_norm : ‖y₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw0_pos, inv_mul_cancel₀ hw0_pos.ne']
      let x₀ : X := InductiveLimitMT.embBase y₀
      have hx0_norm : ‖x₀‖ = 1 := by rw [InductiveLimitMT.embBase.norm_map, hy0_norm]
      obtain ⟨f₀, hf0_norm, hf0_val⟩ := exists_dual_vector ℝ x₀ (by rw [hx0_norm]; exact one_ne_zero)
      have hf0_x0 : f₀ x₀ = 1 := by simpa [hx0_norm] using hf0_val
      -- Show `X` has two linearly independent vectors (hence connected sphere)!
      have hX_two_indep : ∃ v : X, v ≠ 0 ∧ ∀ c : ℝ, v ≠ c • x₀ := by
        by_contra hall; push Not at hall
        have hfinY : Module.Finite ℝ Y := by
          have : Module.Finite ℝ X := by
            have hspan : Submodule.span ℝ ({x₀} : Set X) = ⊤ := by
              rw [eq_top_iff]; intro z _
              by_cases hz : z = 0
              · rw [hz]; exact Submodule.zero_mem _
              · obtain ⟨c, hc⟩ := hall z hz
                rw [hc]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
            rw [Module.finite_def, ← hspan]
            exact Submodule.fg_span_singleton x₀
          exact Module.Finite.of_injective
            ((InductiveLimitMT.embBase (𝕜 := 𝕜) (Y := Y) (𝒰 := 𝒰)).toLinearMap.restrictScalars ℝ : Y →ₗ[ℝ] X)
            InductiveLimitMT.embBase.injective
        exact hFinR hfinY
      obtain ⟨v_ind, hv_ind_ne, hv_ind⟩ := hX_two_indep
      have hConn_X : IsConnected {z : X | ‖z‖ = 1} :=
        isConnected_unitSphere_of_two_indep hx0_norm hv_ind_ne hv_ind
      obtain ⟨Λ₀, hΛ0_ge1, hLift_x0⟩ :=
        microtransitive_exists_lift_x0 hX_MT hX_US hZ_inf hx0_norm hf0_norm hf0_x0 hv_ind_ne hv_ind
          hLumer hSinclair hHeinrich hBCH hPaleyWiener
      have hTrans_X := transitiveOver_of_isMicrotransitiveOver_and_connected hX_MT hConn_X
      -- Compress lifts from `X` to `Y` via `𝕜`-linear `embBase` and `projBase`!
      have hUIT_Y : IsUniformInfTransitive (skewLieSetOver 𝕜 Y) Λ₀ :=
        compress_uit_from_super hUS_Y
          (InductiveLimitMT.embBase (𝕜 := 𝕜) (Y := Y) (𝒰 := 𝒰))
          (InductiveLimitMT.projBase (𝕜 := 𝕜) (Y := Y) (𝒰 := 𝒰))
          InductiveLimitMT.norm_projBase_le InductiveLimitMT.projBase_embBase
          hTrans_X hx0_norm hf0_norm hf0_x0 hLift_x0
      -- Step C: `p15_newton_bch` lifts `skewLieSetOver 𝕜 Y` to `Iso_𝕜(Y)` (`Λ'`-LT over `𝕜`)!
      obtain ⟨τ₁, hτ1_pos, hmod_Y⟩ := hUS_Y (1 / 16) (by norm_num)
      set r₀ : ℝ := min (τ₁ / 2) (1 / (16 * Λ₀ ^ 2))
      have hr0_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
      have hr0_le : r₀ ≤ 1 / (16 * Λ₀ ^ 2) := min_le_right _ _
      have hSmoothMod : ∀ d : ℝ, 0 < d → d ≤ r₀ →
          2 * modulusOfSmoothness Y d ≤ (1 / 8 : ℝ) * d := fun d hd hdle => by
        have hd_lt : d < τ₁ := hdle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hτ1_pos))
        have hsup : modulusOfSmoothness Y d ≤ (1 / 16 : ℝ) * d := by
          unfold modulusOfSmoothness
          refine Real.sSup_le ?_ (by positivity)
          rintro _ ⟨x, y, hx, hy, rfl⟩
          set yhat : Y := d⁻¹ • y
          have hyhat : ‖yhat‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd, hy, inv_mul_cancel₀ hd.ne']
          have hy_eq : d • yhat = y := by
            simp only [yhat, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
          have h1 := hmod_Y d hd hd_lt x yhat hx hyhat
          rwa [hy_eq] at h1
        linarith
      have hNewton := p15_newton_bch hΛ0_ge1 hr0_pos hr0_le hSmoothMod
        (skewLieSetOver 𝕜 Y) (isNormClosedLieSubalgebra_skewLieSetOver 𝕜 Y)
        (fun _ hS => hS.2) hUIT_Y hBCH
      -- Connectedness of `S_Y` (infinite-dimensional `Y` has two independent vectors!)
      have hY_two_indep : ∃ v : Y, v ≠ 0 ∧ ∀ c : ℝ, v ≠ c • y₀ := by
        by_contra hall; push Not at hall
        apply hFinR
        have hspan : Submodule.span ℝ ({y₀} : Set Y) = ⊤ := by
          rw [eq_top_iff]; intro z _
          by_cases hz : z = 0
          · rw [hz]; exact Submodule.zero_mem _
          · obtain ⟨c, hc⟩ := hall z hz
            rw [hc]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
        rw [Module.finite_def, ← hspan]
        exact Submodule.fg_span_singleton y₀
      obtain ⟨vy, hvy_ne, hvy_ind⟩ := hY_two_indep
      have hTrans_Y := transitiveOver_of_isMicrotransitiveOver_and_connected hMT
        (isConnected_unitSphere_of_two_indep hy0_norm hvy_ne hvy_ind)
      set Λ' : ℝ := max ((9 / 2 : ℝ) * Λ₀) (2 / r₀)
      refine ⟨Λ', le_trans (by linarith) (le_max_left _ _), fun x y hx hy => ?_⟩
      by_cases hclose : ‖y - x‖ ≤ r₀
      · obtain ⟨U, hU_mem, hU_eq, -, hU_norm⟩ := hNewton x y hx hy hclose
        -- `exp U` is `𝕜`-linear since `U` is `𝕜`-linear!
        have hexp_smul : ∀ (V : Y →L[ℝ] Y), (∀ (c : 𝕜) (z : Y), V (c • z) = c • V z) →
            ∀ (c : 𝕜) (z : Y), NormedSpace.exp V (c • z) = c • NormedSpace.exp V z := by
          intro V hV c z
          have hpow : ∀ n : ℕ, (V ^ n) (c • z) = c • (V ^ n) z := by
            intro n; induction n with
            | zero => simp
            | succ k ih => rw [pow_succ']; change V ((V ^ k) (c • z)) = c • V ((V ^ k) z); rw [ih, hV]
          have hsumm : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℝ) • V ^ n) := by
            refine Summable.of_norm_bounded (g := fun n => ‖V‖ ^ n / (n.factorial : ℝ))
              (Real.summable_pow_div_factorial _) fun n => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left
              (BanachUltrapower.norm_clm_pow_le _ (norm_nonneg _) le_rfl n) (by positivity)
          rw [BanachUltrapower.exp_eq_tsum_inv_fact (𝕂 := ℝ) V]
          change (ContinuousLinearMap.apply ℝ Y (c • z)) _ = c • (ContinuousLinearMap.apply ℝ Y z) _
          rw [(ContinuousLinearMap.apply ℝ Y (c • z)).map_tsum hsumm,
            (ContinuousLinearMap.apply ℝ Y z).map_tsum hsumm]
          simp only [ContinuousLinearMap.apply_apply, smul_apply]
          have hsmul_c : (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℝ) • (V ^ n) (c • z)) =
              fun n : ℕ => c • (((n.factorial : ℝ)⁻¹ : ℝ) • (V ^ n) z) := by
            ext n; rw [hpow n, smul_comm]
          rw [hsmul_c]
          have hsumm_z : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℝ) • (V ^ n) z) :=
            ((ContinuousLinearMap.apply ℝ Y z).hasSum hsumm.hasSum).summable
          exact ((c • ContinuousLinearMap.id 𝕜 Y).restrictScalars ℝ).map_tsum hsumm_z |>.symm
        let eU : Y ≃ₗᵢ[𝕜] Y :=
          { toLinearEquiv :=
              { toFun := (NormedSpace.exp U : Y →L[ℝ] Y)
                invFun := (NormedSpace.exp (-U) : Y →L[ℝ] Y)
                map_add' := map_add _
                map_smul' := hexp_smul U hU_mem.1
                left_inv := fun z => by
                  have h1 : NormedSpace.exp (-U) * NormedSpace.exp U = 1 := by
                    rw [← exp_add_of_commute_alg (𝕂 := ℝ) (by rw [Commute, SemiconjBy]; noncomm_ring),
                      neg_add_cancel, NormedSpace.exp_zero]
                  exact congrArg (fun T : Y →L[ℝ] Y => T z) h1
                right_inv := fun z => by
                  have h1 : NormedSpace.exp U * NormedSpace.exp (-U) = 1 := by
                    rw [← exp_add_of_commute_alg (𝕂 := ℝ) (by rw [Commute, SemiconjBy]; noncomm_ring),
                      add_neg_cancel, NormedSpace.exp_zero]
                  exact congrArg (fun T : Y →L[ℝ] Y => T z) h1 }
            norm_map' := fun z => by
              change ‖NormedSpace.exp U z‖ = ‖z‖
              simpa [one_smul] using hU_mem.2 1 z }
        refine ⟨eU, hU_eq, ?_⟩
        rw [← norm_restrictScalarsLIE_sub_id eU, norm_sub_rev x y]
        exact hU_norm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      · push Not at hclose
        obtain ⟨T, hTxy⟩ := hTrans_Y x y hx hy
        refine ⟨T, hTxy, ?_⟩
        have hle2 : ‖(T : Y →L[𝕜] Y) - ContinuousLinearMap.id 𝕜 Y‖ ≤ 2 := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
          calc ‖T z - z‖ ≤ ‖T z‖ + ‖z‖ := norm_sub_le _ _
            _ = 2 * ‖z‖ := by rw [T.norm_map]; ring
        have h2le : (2 : ℝ) ≤ Λ' * ‖x - y‖ := by
          rw [norm_sub_rev x y]
          have h1 : (2 : ℝ) = (2 / r₀) * r₀ := by field_simp [hr0_pos.ne']
          calc (2 : ℝ) = (2 / r₀) * r₀ := h1
            _ ≤ (2 / r₀) * ‖y - x‖ := mul_le_mul_of_nonneg_left hclose.le (by positivity)
            _ ≤ Λ' * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        exact hle2.trans h2le
  · have : Subsingleton Y := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨1, le_rfl, fun x _ hx _ => ?_⟩
    exfalso; rw [Subsingleton.elim x 0, norm_zero] at hx; norm_num at hx

end Helpers

/-- **Theorem 2 (Part I, with nine citation premises).** From microtransitivity of a real
or complex Banach space, derive the five conclusions of `Problem15.p15_theorem2`, including
Lipschitz transitivity of the space and its dual. -/
theorem p15_theorem2_of_citations
    {𝕜 : Type} [RCLike 𝕜]
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
    [IsScalarTower ℝ 𝕜 Y] [CompleteSpace Y]
    (hMT : IsMicrotransitiveOver 𝕜 Y)
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hUS : UMSTImpliesUniformlySmooth.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hSinclair : SinclairSpectralRadius.{u})
    (hHeinrich : HeinrichUltrapowerDuality.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (hPaleyWiener : PaleyWienerBoundedGroupIdentity.{u}) :
    (∃ Λ' : ℝ, 1 ≤ Λ' ∧ IsLipschitzTransitiveOver 𝕜 Y Λ') ∧
    IsIsomorphicToHilbert 𝕜 Y ∧
    AnalyticOnNhd ℝ (fun y : Y => ‖y‖) {y : Y | y ≠ 0} ∧
    (∃ c L : ℝ, 0 < c ∧ 0 < L ∧
      (∀ y : Y, ‖y‖ = 1 → ∃! f : StrongDual ℝ Y, ‖f‖ ≤ 1 ∧ f y = 1) ∧
      ∀ x y : Y, ‖x‖ = 1 → ‖y‖ = 1 → ∀ fx fy : StrongDual ℝ Y,
        (‖fx‖ ≤ 1 ∧ fx x = 1) → (‖fy‖ ≤ 1 ∧ fy y = 1) →
        c * ‖x - y‖ ≤ ‖fx - fy‖ ∧ ‖fx - fy‖ ≤ L * ‖x - y‖) ∧
    (∃ Λstar : ℝ, 1 ≤ Λstar ∧ IsLipschitzTransitiveOver 𝕜 (StrongDual 𝕜 Y) Λstar) := by
  have : UniformConvexSpace Y := hUC Y (isMicrotransitive_implies_UMST (isMicrotransitive_of_over hMT))
  obtain ⟨Λ', hΛ', hLT'⟩ := isLipschitzTransitiveOver_of_isMicrotransitiveOver hMT hUC hUS hLumer
    hSinclair hHeinrich hBCH hAuerbach hPaleyWiener
  have hLT_real : IsLipschitzTransitive Y Λ' := isLipschitzTransitive_of_over hLT'
  exact ⟨⟨Λ', hΛ', hLT'⟩,
    isIsomorphicToHilbert_over_of_lt hΛ' hLT_real,
    hLTAnalytic Y hΛ' hLT_real,
    biLipschitz_duality_of_lt hΛ' hLT_real,
    dual_isLipschitzTransitiveOver hΛ' hLT'⟩

end MicrotransitiveBanachSpacesAreHilbert.Problem15

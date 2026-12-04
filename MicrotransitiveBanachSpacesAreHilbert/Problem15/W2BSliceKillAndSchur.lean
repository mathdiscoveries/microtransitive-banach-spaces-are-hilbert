/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.EuclideanSliceKill
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BOscData
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BUltraJets
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.CalkinAndInvolutionIdeals

/-!
# Theorem A5.3 (Banach Bridge), Proposition A1.4(2), and Proposition A3.2

This module provides:

* `euclidean_of_slice_cubic_zero` (Theorem A5.3): on an infinite-dimensional (or `dim ≥ 2`)
  complete `Λ`-LT real Banach space `Y` with a nontrivial isometric involution `g`, if `D³F(x₀)`
  vanishes on `(V_{x₀} ∩ Fix(g))³` at some unit `x₀ ∈ Fix(g)`, then `Y` is isometric to a Hilbert
  space (ultrapower maximizer attainment + `g`-averaged linear lifts + `p15_euclidean_slice_kill`).
* `involution_eigenspaces_infinite` (Proposition A1.4(2)): on a non-Euclidean `Λ`-LT real Banach
  space with a nontrivial isometric involution `g`, both eigenspaces `ker(g - I)` and `ker(g + I)`
  are infinite-dimensional.
* `schur_scalar_of_irreducible` and `euclidean_of_irreducible_orthogonal_normal` (Proposition A3.2):
  a self-adjoint operator commuting with a topologically irreducible unitary group is scalar
  (consuming `SpectralProjectionSelfAdjoint`), so an irreducible normal subgroup of `G₀(Z(Y))`
  preserving one osculating inner product forces `Y` to be Euclidean.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped InnerProductSpace InnerProduct

universe u

section SliceKillBridge

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Linear choice of lifts `v ↦ S_v ∈ Z(Y)` on `O.HV` using a Hamel basis of `O.HV`. -/
theorem exists_linear_skew_lift [CompleteSpace Y] [UniformConvexSpace Y]
    {Λ : ℝ} (hLT : IsLipschitzTransitive Y Λ)
    (hLumer : LumerSkewHermitian.{u})
    {x₀ : Y} (hx₀ : ‖x₀‖ = 1) (_hd1 : d1F Y x₀ x₀ = 1) (O : OscData x₀) :
    ∃ L : O.HV →ₗ[ℝ] (Y →L[ℝ] Y),
      (∀ v : O.HV, IsExpSkewHermitian (L v)) ∧
      (∀ v : O.HV, L v x₀ = (O.eV.symm v).1) := by
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  obtain ⟨J, hJ, -⟩ := lt_exists_J hLT
  have hd1_eq : d1F Y x₀ = J x₀ := by
    rw [d1F_eq_norm_smul_J hLT hJ hx₀0, hx₀, inv_one, one_smul, one_smul]
  have hZ := isUniformInfTransitive_ZSet_of_lt hLT hLumer
  have hZ_lie := isNormClosedLieSubalgebra_ZSet (E := Y) hLumer
  let b := Module.Basis.ofVectorSpace ℝ O.HV
  have hex : ∀ i, ∃ S ∈ ZSet Y, S x₀ = (O.eV.symm (b i)).1 := by
    intro i
    have hmem : J x₀ (O.eV.symm (b i)).1 = 0 := by
      rw [← hd1_eq]; exact (O.eV.symm (b i)).2
    obtain ⟨S, hSZ, hSx, -⟩ := hZ x₀ (J x₀) hx₀ (hJ x₀ hx₀).1 (hJ x₀ hx₀).2 _ hmem
    exact ⟨S, hSZ, hSx⟩
  choose Si hSiZ hSix using hex
  let L : O.HV →ₗ[ℝ] (Y →L[ℝ] Y) := b.constr ℝ Si
  refine ⟨L, fun v => ?_, fun v => ?_⟩
  · have hsum : L v = (b.repr v).sum fun i r => r • Si i := by
      simp [L, Module.Basis.constr_apply]
    rw [hsum, Finsupp.sum]
    exact Finset.sum_induction _ (fun S => S ∈ ZSet Y)
      (fun a b ha hb => hZ_lie.2.2.1 a ha b hb) hZ_lie.2.1
      (fun i _ => hZ_lie.2.2.2.1 _ (Si i) (hSiZ i))
  · have hsum : L v = (b.repr v).sum fun i r => r • Si i := by
      simp [L, Module.Basis.constr_apply]
    have hv := (b.linearCombination_repr v).symm
    rw [Finsupp.linearCombination_apply] at hv
    rw [hsum]
    conv_rhs => rw [hv]
    simp only [Finsupp.sum, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, map_sum, map_smul, hSix]
    simp only [Submodule.coe_sum, Submodule.coe_smul]

/-- Orthogonal decomposition of a real Hilbert space `H` by a self-adjoint isometric involution
`U : H →L[ℝ] H` (`U * U = 1`, `U† = U`) into `WithLp 2 (ker(U - 1) × ker(U + 1))`. -/
noncomputable def involSplitEquiv {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (U : H →L[ℝ] H) (hU2 : U * U = 1) (hUsa : U† = U) :
    H ≃ₗᵢ[ℝ]
      WithLp 2
        ((LinearMap.ker ((U - 1 : H →L[ℝ] H) : H →ₗ[ℝ] H)) ×
         (LinearMap.ker ((U + 1 : H →L[ℝ] H) : H →ₗ[ℝ] H))) := by
  let Vp := LinearMap.ker ((U - 1 : H →L[ℝ] H) : H →ₗ[ℝ] H)
  let Vm := LinearMap.ker ((U + 1 : H →L[ℝ] H) : H →ₗ[ℝ] H)
  have hU_apply : ∀ v : H, U (U v) = v := fun v => congrArg (fun T : H →L[ℝ] H => T v) hU2
  have hmemP : ∀ v : H, (1 / 2 : ℝ) • (v + U v) ∈ Vp := fun v => by
    change U ((1 / 2 : ℝ) • (v + U v)) - (1 / 2 : ℝ) • (v + U v) = 0
    rw [map_smul, map_add, hU_apply]; abel
  have hmemM : ∀ v : H, (1 / 2 : ℝ) • (v - U v) ∈ Vm := fun v => by
    change U ((1 / 2 : ℝ) • (v - U v)) + (1 / 2 : ℝ) • (v - U v) = 0
    rw [map_smul, map_sub, hU_apply, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
  have horth : ∀ (a : Vp) (w : Vm), ⟪(a : H), (w : H)⟫_ℝ = 0 := by
    intro a w
    have ha : U a.1 = a.1 := sub_eq_zero.1 a.2
    have hw : U w.1 = -w.1 := eq_neg_of_add_eq_zero_left w.2
    have h1 : ⟪a.1, w.1⟫_ℝ = ⟪U a.1, w.1⟫_ℝ := by rw [ha]
    have h2 : ⟪U a.1, w.1⟫_ℝ = ⟪a.1, U w.1⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right U, hUsa]
    rw [hw, inner_neg_right] at h2
    linarith
  refine
    { toFun := fun v => WithLp.toLp 2 (⟨(1 / 2 : ℝ) • (v + U v), hmemP v⟩,
        ⟨(1 / 2 : ℝ) • (v - U v), hmemM v⟩)
      invFun := fun p => p.ofLp.1.1 + p.ofLp.2.1
      map_add' := fun x y => by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show (1 / 2 : ℝ) • ((x + y) + U (x + y)) =
            (1 / 2 : ℝ) • (x + U x) + (1 / 2 : ℝ) • (y + U y)
          rw [map_add, ← smul_add]; congr 1; abel
        · show (1 / 2 : ℝ) • ((x + y) - U (x + y)) =
            (1 / 2 : ℝ) • (x - U x) + (1 / 2 : ℝ) • (y - U y)
          rw [map_add, ← smul_add]; congr 1; abel
      map_smul' := fun c x => by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show (1 / 2 : ℝ) • (c • x + U (c • x)) = c • ((1 / 2 : ℝ) • (x + U x))
          rw [map_smul, ← smul_add, smul_comm]
        · show (1 / 2 : ℝ) • (c • x - U (c • x)) = c • ((1 / 2 : ℝ) • (x - U x))
          rw [map_smul, ← smul_sub, smul_comm]
      left_inv := fun v => by
        change (1 / 2 : ℝ) • (v + U v) + (1 / 2 : ℝ) • (v - U v) = v
        rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ v, smul_smul]; norm_num
      right_inv := fun p => by
        apply WithLp.ofLp_injective 2
        have ha : U p.ofLp.1.1 = p.ofLp.1.1 := sub_eq_zero.1 p.ofLp.1.2
        have hw : U p.ofLp.2.1 = -p.ofLp.2.1 := eq_neg_of_add_eq_zero_left p.ofLp.2.2
        ext
        · change (1 / 2 : ℝ) • ((p.ofLp.1.1 + p.ofLp.2.1) + U (p.ofLp.1.1 + p.ofLp.2.1)) = p.ofLp.1.1
          rw [map_add, ha, hw]
          have : (p.ofLp.1.1 + p.ofLp.2.1) + (p.ofLp.1.1 + -p.ofLp.2.1) = (2 : ℝ) • p.ofLp.1.1 := by
            rw [two_smul]; abel
          rw [this, smul_smul]; norm_num
        · change (1 / 2 : ℝ) • ((p.ofLp.1.1 + p.ofLp.2.1) - U (p.ofLp.1.1 + p.ofLp.2.1)) = p.ofLp.2.1
          rw [map_add, ha, hw]
          have : (p.ofLp.1.1 + p.ofLp.2.1) - (p.ofLp.1.1 + -p.ofLp.2.1) = (2 : ℝ) • p.ofLp.2.1 := by
            rw [two_smul]; abel
          rw [this, smul_smul]; norm_num
      norm_map' := fun v => by
        set p : Vp := ⟨(1 / 2 : ℝ) • (v + U v), hmemP v⟩
        set m : Vm := ⟨(1 / 2 : ℝ) • (v - U v), hmemM v⟩
        have hv : v = p.1 + m.1 := by
          change v = (1 / 2 : ℝ) • (v + U v) + (1 / 2 : ℝ) • (v - U v)
          rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ v, smul_smul]; norm_num
        have hsq : ‖WithLp.toLp 2 (p, m)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, hv, norm_add_sq_real, horth p m]
          simp [p, m]
        have h1 : 0 ≤ ‖WithLp.toLp 2 (p, m)‖ := norm_nonneg _
        have h2 : 0 ≤ ‖v‖ := norm_nonneg _
        change ‖WithLp.toLp 2 (p, m)‖ = ‖v‖
        exact (sq_eq_sq₀ h1 h2).1 hsq }

private theorem exists_pos_cubic_pair {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] [UniformConvexSpace Y]
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive Y Λ)
    (hF : ContDiffOn ℝ ⊤ (halfSq Y) {y : Y | y ≠ 0})
    (g : Y ≃ₗᵢ[ℝ] Y) (hg2 : ∀ y, g (g y) = y)
    {x₀ : Y} (hx₀ : ‖x₀‖ = 1) (hgx₀ : g x₀ = x₀)
    (hCplus0 : ∀ a b c : Y, d1F Y x₀ a = 0 → d1F Y x₀ b = 0 → d1F Y x₀ c = 0 →
      g a = a → g b = b → g c = c → d3F Y x₀ a b c = 0)
    (hnot0 : ∃ a b c : Y, d1F Y x₀ a = 0 ∧ d1F Y x₀ b = 0 ∧ d1F Y x₀ c = 0 ∧
      d3F Y x₀ a b c ≠ 0) :
    ∃ a w : Y, d1F Y x₀ a = 0 ∧ d1F Y x₀ w = 0 ∧ g a = a ∧ g w = -w ∧
      d2F Y x₀ a a = 1 ∧ d2F Y x₀ w w = 1 ∧ 0 < d3F Y x₀ a w w := by
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  have hg_d1 : ∀ y : Y, d1F Y x₀ (g y) = d1F Y x₀ y := fun y => by
    have h := d1F_iso hF g hx₀0 y; rwa [hgx₀] at h
  have hg_d3 : ∀ a b c : Y, d3F Y x₀ (g a) (g b) (g c) = d3F Y x₀ a b c := fun a b c => by
    have h := d3F_iso hF g hx₀0 a b c; rwa [hgx₀] at h
  have hodd_ppn : ∀ a b w : Y, g a = a → g b = b → g w = -w → d3F Y x₀ a b w = 0 := by
    intro a b w ha hb hw
    have h := hg_d3 a b w
    rw [ha, hb, hw, map_neg] at h
    linarith
  have hodd_nnn : ∀ w₁ w₂ w₃ : Y, g w₁ = -w₁ → g w₂ = -w₂ → g w₃ = -w₃ →
      d3F Y x₀ w₁ w₂ w₃ = 0 := by
    intro w₁ w₂ w₃ h1 h2 h3
    have h := hg_d3 w₁ w₂ w₃
    rw [h1, h2, h3] at h
    have h' : d3F Y x₀ (-w₁) (-w₂) (-w₃) = -d3F Y x₀ w₁ w₂ w₃ := by simp
    linarith
  by_contra hall
  push Not at hall
  have hzero_aww : ∀ a w : Y, d1F Y x₀ a = 0 → d1F Y x₀ w = 0 → g a = a → g w = -w →
      d3F Y x₀ a w w = 0 := by
    intro a w ha hw hga hgw
    obtain ⟨m, hm, _M, hB⟩ := d2F_coercive_bounds hΛ hLT hF hx₀
    by_cases ha0 : a = 0
    · subst ha0; simp
    by_cases hw0 : w = 0
    · subst hw0; simp
    have ha_pos : 0 < d2F Y x₀ a a :=
      lt_of_lt_of_le (mul_pos hm (sq_pos_of_pos (norm_pos_iff.2 ha0))) (hB a).1
    have hw_pos : 0 < d2F Y x₀ w w :=
      lt_of_lt_of_le (mul_pos hm (sq_pos_of_pos (norm_pos_iff.2 hw0))) (hB w).1
    set ra := (Real.sqrt (d2F Y x₀ a a))⁻¹
    set rw_ := (Real.sqrt (d2F Y x₀ w w))⁻¹
    have hra : 0 < ra := inv_pos.2 (Real.sqrt_pos.2 ha_pos)
    have hrw : 0 < rw_ := inv_pos.2 (Real.sqrt_pos.2 hw_pos)
    have ha1 : d2F Y x₀ (ra • a) (ra • a) = 1 := by
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      have hsq : Real.sqrt (d2F Y x₀ a a) * Real.sqrt (d2F Y x₀ a a) = d2F Y x₀ a a :=
        Real.mul_self_sqrt ha_pos.le
      dsimp [ra]; field_simp [ha_pos.ne', (Real.sqrt_pos.2 ha_pos).ne']; nlinarith
    have hw1 : d2F Y x₀ (rw_ • w) (rw_ • w) = 1 := by
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      have hsq : Real.sqrt (d2F Y x₀ w w) * Real.sqrt (d2F Y x₀ w w) = d2F Y x₀ w w :=
        Real.mul_self_sqrt hw_pos.le
      dsimp [rw_]; field_simp [hw_pos.ne', (Real.sqrt_pos.2 hw_pos).ne']; nlinarith
    have hle1 := hall (ra • a) (rw_ • w) (by simp [map_smul, ha]) (by simp [map_smul, hw])
      (by simp [map_smul, hga]) (by simp [map_smul, hgw]) ha1 hw1
    have hle2 := hall (-(ra • a)) (rw_ • w) (by simp [map_neg, map_smul, ha])
      (by simp [map_smul, hw]) (by simp [map_neg, map_smul, hga]) (by simp [map_smul, hgw])
      (by simpa using ha1) hw1
    simp only [map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul] at hle1 hle2
    have h0 : ra * (rw_ * (rw_ * d3F Y x₀ a w w)) = 0 := by linarith
    have hpos : 0 < ra * (rw_ * rw_) := by positivity
    nlinarith
  have hzero_pnn : ∀ a w₁ w₂ : Y, d1F Y x₀ a = 0 → d1F Y x₀ w₁ = 0 → d1F Y x₀ w₂ = 0 →
      g a = a → g w₁ = -w₁ → g w₂ = -w₂ → d3F Y x₀ a w₁ w₂ = 0 := by
    intro a w₁ w₂ ha hw₁ hw₂ hga hgw₁ hgw₂
    have h1 := hzero_aww a (w₁ + w₂) ha (by simp [map_add, hw₁, hw₂]) hga
      (by simp [map_add, hgw₁, hgw₂]; abel)
    have h2 := hzero_aww a w₁ ha hw₁ hga hgw₁
    have h3 := hzero_aww a w₂ ha hw₂ hga hgw₂
    simp only [map_add, add_apply] at h1
    rw [d3F_symm23 hF hx₀0 a w₂ w₁] at h1
    linarith
  obtain ⟨a, b, c, ha, hb, hc, hne⟩ := hnot0
  let split : Y → Y × Y := fun y => ((1 / 2 : ℝ) • (y + g y), (1 / 2 : ℝ) • (y - g y))
  have hsplit : ∀ y : Y, y = (split y).1 + (split y).2 := fun y => by
    simp only [split, ← smul_add, add_add_sub_cancel, ← two_smul ℝ y, smul_smul]; norm_num
  have hgp : ∀ y : Y, g (split y).1 = (split y).1 := fun y => by
    simp only [split, map_smul, map_add, hg2]; abel_nf
  have hgm : ∀ y : Y, g (split y).2 = -(split y).2 := fun y => by
    simp only [split, map_smul, map_sub, hg2, ← smul_neg, neg_sub]
  have hd1p : ∀ y : Y, d1F Y x₀ y = 0 → d1F Y x₀ (split y).1 = 0 := fun y hy => by
    simp only [split, map_smul, map_add, hy, hg_d1, add_zero, smul_zero]
  have hd1m : ∀ y : Y, d1F Y x₀ y = 0 → d1F Y x₀ (split y).2 = 0 := fun y hy => by
    simp only [split, map_smul, map_sub, hy, hg_d1, sub_self, smul_zero]
  apply hne
  rw [hsplit a, hsplit b, hsplit c]
  simp only [map_add, add_apply]
  have e_ppp := hCplus0 _ _ _ (hd1p a ha) (hd1p b hb) (hd1p c hc) (hgp a) (hgp b) (hgp c)
  have e_ppm := hodd_ppn _ _ _ (hgp a) (hgp b) (hgm c)
  have e_pmp := (d3F_symm23 hF hx₀0 _ _ _).trans (hodd_ppn _ _ _ (hgp a) (hgp c) (hgm b))
  have e_mpp := (d3F_symm12 hF hx₀0 _ _ _).trans
    ((d3F_symm23 hF hx₀0 _ _ _).trans (hodd_ppn _ _ _ (hgp b) (hgp c) (hgm a)))
  have e_pmm := hzero_pnn _ _ _ (hd1p a ha) (hd1m b hb) (hd1m c hc) (hgp a) (hgm b) (hgm c)
  have e_mpm := (d3F_symm12 hF hx₀0 _ _ _).trans
    (hzero_pnn _ _ _ (hd1p b hb) (hd1m a ha) (hd1m c hc) (hgp b) (hgm a) (hgm c))
  have e_mmp := (d3F_symm23 hF hx₀0 _ _ _).trans
    ((d3F_symm12 hF hx₀0 _ _ _).trans
      (hzero_pnn _ _ _ (hd1p c hc) (hd1m a ha) (hd1m b hb) (hgp c) (hgm a) (hgm b)))
  have e_mmm := hodd_nnn _ _ _ (hgm a) (hgm b) (hgm c)
  linarith

private theorem ultrapower_lift_eigenvector {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive Y Λ)
    (hLTAnalytic : LTNormAnalytic.{u})
    (g : Y ≃ₗᵢ[ℝ] Y) (hg2 : ∀ y, g (g y) = y)
    {x₀ : Y} (hx₀ : ‖x₀‖ = 1) (hgx₀ : g x₀ = x₀)
    (hd1_x₀ : d1F Y x₀ x₀ = 1) (hg_d1 : ∀ y : Y, d1F Y x₀ (g y) = d1F Y x₀ y)
    (𝒰 : Ultrafilter ℕ) (xb : BoundedSeq Y) (hxb : ∀ n, xb.seq n = x₀)
    (O : OscData (BanachUltrapower.mk xb : BanachUltrapower Y 𝒰))
    (U : O.HV →L[ℝ] O.HV)
    (hU_symm : ∀ v : O.HV, (O.eV.symm (U v)).1 =
      BanachUltrapower.ultraIsoOver (𝕜 := ℝ) (𝒰 := 𝒰) (fun _ => g) (O.eV.symm v).1)
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) (v : O.HV) (hvU : U v = sign • v) :
    ∃ s : BoundedSeq Y,
      (BanachUltrapower.mk s : BanachUltrapower Y 𝒰) = (O.eV.symm v).1 ∧
      (∀ n, d1F Y x₀ (s.seq n) = 0) ∧ (∀ n, g (s.seq n) = sign • s.seq n) := by
  let YU := BanachUltrapower Y 𝒰
  let xU : YU := BanachUltrapower.mk xb
  let gU := BanachUltrapower.ultraIsoOver (𝕜 := ℝ) (𝒰 := 𝒰) (fun _ => g)
  obtain ⟨s0, hs0⟩ : ∃ s0 : BoundedSeq Y, (BanachUltrapower.mk s0 : YU) = (O.eV.symm v).1 :=
    Quotient.exists_rep _
  have hg_fix : gU (BanachUltrapower.mk s0) = sign • (BanachUltrapower.mk s0 : YU) := by
    dsimp only [gU]; rw [hs0, ← hU_symm v, hvU, map_smul]; rfl
  have hd1_zero : d1F YU xU (BanachUltrapower.mk s0) = 0 := by
    rw [hs0]; exact (O.eV.symm v).2
  let s1 : ℕ → Y := fun n =>
    let y := (1 / 2 : ℝ) • (s0.seq n + sign • g (s0.seq n))
    y - d1F Y x₀ y • x₀
  obtain ⟨Cs, hCs, hs_bdd⟩ := s0.bdd
  have hsign_abs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
  have hsign_sq : sign * sign = 1 := by rcases hsign with rfl | rfl <;> norm_num
  have hs1_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖s1 n‖ ≤ C := by
    refine ⟨(1 + ‖d1F Y x₀‖) * Cs, by positivity, fun n => ?_⟩
    set y := (1 / 2 : ℝ) • (s0.seq n + sign • g (s0.seq n))
    have hy : ‖y‖ ≤ Cs := by
      dsimp [y]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 : ‖s0.seq n + sign • g (s0.seq n)‖ ≤ Cs + Cs :=
        (norm_add_le _ _).trans (add_le_add (hs_bdd n) (by
          rw [norm_smul, Real.norm_eq_abs, hsign_abs, one_mul, g.norm_map]; exact hs_bdd n))
      linarith
    calc ‖y - d1F Y x₀ y • x₀‖ ≤ ‖y‖ + ‖d1F Y x₀ y • x₀‖ := norm_sub_le _ _
      _ = ‖y‖ + ‖d1F Y x₀ y‖ * ‖x₀‖ := by rw [norm_smul (d1F Y x₀ y) x₀]
      _ ≤ Cs + (‖d1F Y x₀‖ * Cs) * 1 := by
          rw [hx₀]
          exact add_le_add hy (mul_le_mul_of_nonneg_right
            ((d1F Y x₀).le_opNorm y |>.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
            zero_le_one)
      _ = (1 + ‖d1F Y x₀‖) * Cs := by ring
  let sb : BoundedSeq Y := ⟨s1, hs1_bdd⟩
  refine ⟨sb, ?_, fun n => ?_, fun n => ?_⟩
  · let gs0 : BoundedSeq Y :=
      ⟨fun n => g (s0.seq n), ⟨Cs, hCs, fun n => by rw [g.norm_map]; exact hs_bdd n⟩⟩
    have hgs0 : gU (BanachUltrapower.mk s0) = BanachUltrapower.mk gs0 := rfl
    have hlim_g : Tendsto (fun n => ‖g (s0.seq n) - sign • s0.seq n‖) (𝒰 : Filter ℕ) (𝓝 0) :=
      (BanachUltrapower.mk_eq_iff (𝒰 := 𝒰) gs0 (sign • s0)).1 (by
        rw [← hgs0, hg_fix, BanachUltrapower.mk_smul])
    have hlim_d1 : Tendsto (fun n => d1F Y x₀ (s0.seq n)) (𝒰 : Filter ℕ) (𝓝 0) := by
      have h := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 xb
        (fun n => by rw [hxb n]; exact hx₀) s0).1
      have hcongr : (fun n => d1F Y (xb.seq n) (s0.seq n)) = fun n => d1F Y x₀ (s0.seq n) :=
        funext fun n => by rw [hxb n]
      rw [hcongr] at h
      rwa [hd1_zero] at h
    rw [← hs0, BanachUltrapower.mk_eq_iff]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (show Tendsto (fun n => (1 / 2 : ℝ) * ‖g (s0.seq n) - sign • s0.seq n‖ +
          (1 / 2 : ℝ) * (1 + |sign|) * |d1F Y x₀ (s0.seq n)|) (𝒰 : Filter ℕ) (𝓝 0) by
        simpa using (hlim_g.const_mul (1 / 2 : ℝ)).add
          (hlim_d1.abs.const_mul ((1 / 2 : ℝ) * (1 + |sign|))))
    set y := (1 / 2 : ℝ) • (s0.seq n + sign • g (s0.seq n))
    have hy_diff : y - s0.seq n = (1 / 2 : ℝ) • (sign • (g (s0.seq n) - sign • s0.seq n)) := by
      dsimp [y]; rw [smul_add, smul_sub, smul_smul sign sign, hsign_sq, one_smul]; module
    have hy_d1 : |d1F Y x₀ y| ≤ (1 / 2 : ℝ) * (1 + |sign|) * |d1F Y x₀ (s0.seq n)| := by
      dsimp [y]
      rw [map_smul, map_add, map_smul, hg_d1, smul_eq_mul, smul_eq_mul]
      calc |(1 / 2 : ℝ) * (d1F Y x₀ (s0.seq n) + sign * d1F Y x₀ (s0.seq n))|
          = (1 / 2 : ℝ) * |(1 + sign) * d1F Y x₀ (s0.seq n)| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            congr 2; ring
        _ = (1 / 2 : ℝ) * |1 + sign| * |d1F Y x₀ (s0.seq n)| := by rw [abs_mul]; ring
        _ ≤ (1 / 2 : ℝ) * (1 + |sign|) * |d1F Y x₀ (s0.seq n)| := by
            gcongr; exact (abs_add_le 1 sign).trans (by simp)
    have hdiff : s1 n - s0.seq n = (y - s0.seq n) - d1F Y x₀ y • x₀ := by dsimp [s1]; abel
    change ‖s1 n - s0.seq n‖ ≤ _
    rw [hdiff]
    calc ‖(y - s0.seq n) - d1F Y x₀ y • x₀‖
        ≤ ‖y - s0.seq n‖ + ‖d1F Y x₀ y • x₀‖ := norm_sub_le _ _
      _ = (1 / 2 : ℝ) * ‖g (s0.seq n) - sign • s0.seq n‖ + |d1F Y x₀ y| := by
          rw [hy_diff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_smul,
            Real.norm_eq_abs, hsign_abs, one_mul, norm_smul (d1F Y x₀ y) x₀,
            Real.norm_eq_abs, hx₀, mul_one]
      _ ≤ _ := add_le_add le_rfl hy_d1
  · dsimp [sb, s1]; simp [map_sub, map_smul, hd1_x₀]
  · dsimp [sb, s1]
    set y := (1 / 2 : ℝ) • (s0.seq n + sign • g (s0.seq n))
    have hy_g : g y = sign • y := by
      dsimp [y]
      rw [map_smul, map_add, map_smul, hg2, smul_comm sign (1 / 2 : ℝ)]
      congr 1
      rw [smul_add, smul_smul, hsign_sq, one_smul, add_comm]
    rcases hsign with rfl | rfl
    · rw [map_sub, hy_g, map_smul, hgx₀, one_smul, one_smul]
    · have hy0 : d1F Y x₀ y = 0 := by
        dsimp [y]; simp only [map_smul, map_add, hg_d1, smul_eq_mul]; ring
      rw [hy0, zero_smul, sub_zero, hy_g]

set_option maxHeartbeats 600000 in
private theorem slice_kill_from_ultrapower_data {YU : Type u}
    [NormedAddCommGroup YU] [NormedSpace ℝ YU] [CompleteSpace YU] [UniformConvexSpace YU]
    {Λ : ℝ} (hLTU : IsLipschitzTransitive YU Λ)
    (hFU : ContDiffOn ℝ ⊤ (halfSq YU) {y : YU | y ≠ 0})
    (hLumer : LumerSkewHermitian.{u})
    {xU : YU} (hxU1 : ‖xU‖ = 1) (hd1_xU : d1F YU xU xU = 1)
    (gU : YU ≃ₗᵢ[ℝ] YU) (hgU2 : ∀ y, gU (gU y) = y) (hgUxU : gU xU = xU)
    (O : OscData xU)
    (U : O.HV →L[ℝ] O.HV)
    (hU_symm : ∀ v : O.HV, (O.eV.symm (U v)).1 = gU (O.eV.symm v).1)
    (hU2 : U * U = 1) (hUsa : U† = U)
    (hC_H_ppp : ∀ a b c : LinearMap.ker ((U - 1 : O.HV →L[ℝ] O.HV) : O.HV →ₗ[ℝ] O.HV),
      d3F YU xU (O.eV.symm a.1).1 (O.eV.symm b.1).1 (O.eV.symm c.1).1 = 0)
    {e : LinearMap.ker ((U - 1 : O.HV →L[ℝ] O.HV) : O.HV →ₗ[ℝ] O.HV)}
    {x : LinearMap.ker ((U + 1 : O.HV →L[ℝ] O.HV) : O.HV →ₗ[ℝ] O.HV)}
    {μ : ℝ} (he1 : ‖e‖ = 1) (hx1 : ‖x‖ = 1)
    (hAtt : d3F YU xU (O.eV.symm e.1).1 (O.eV.symm x.1).1 (O.eV.symm x.1).1 = μ)
    (hBound : ∀ (a : LinearMap.ker ((U - 1 : O.HV →L[ℝ] O.HV) : O.HV →ₗ[ℝ] O.HV))
        (w : LinearMap.ker ((U + 1 : O.HV →L[ℝ] O.HV) : O.HV →ₗ[ℝ] O.HV)),
        ‖a‖ = 1 → ‖w‖ = 1 →
        |d3F YU xU (O.eV.symm a.1).1 (O.eV.symm w.1).1 (O.eV.symm w.1).1| ≤ μ) :
    μ ≤ 0 := by
  have hxU0 : xU ≠ 0 := by intro h; rw [h, norm_zero] at hxU1; norm_num at hxU1
  have hgU_d1 : ∀ y : YU, d1F YU xU (gU y) = d1F YU xU y := fun y => by
    have h := d1F_iso hFU gU hxU0 y; rwa [hgUxU] at h
  have hgU_d3 : ∀ a b c : YU, d3F YU xU (gU a) (gU b) (gU c) = d3F YU xU a b c := fun a b c => by
    have h := d3F_iso hFU gU hxU0 a b c; rwa [hgUxU] at h
  let Φ := involSplitEquiv U hU2 hUsa
  let Vpos := LinearMap.ker ((U - 1 : O.HV →L[ℝ] O.HV) : O.HV →ₗ[ℝ] O.HV)
  let Vneg := LinearMap.ker ((U + 1 : O.HV →L[ℝ] O.HV) : O.HV →ₗ[ℝ] O.HV)
  have hVp_closed : IsClosed (Vpos : Set O.HV) :=
    isClosed_singleton.preimage (U - 1 : O.HV →L[ℝ] O.HV).continuous
  have hVm_closed : IsClosed (Vneg : Set O.HV) :=
    isClosed_singleton.preimage (U + 1 : O.HV →L[ℝ] O.HV).continuous
  have : CompleteSpace Vpos := hVp_closed.completeSpace_coe
  have : CompleteSpace Vneg := hVm_closed.completeSpace_coe
  have hU_pos : ∀ p : Vpos, U p.1 = p.1 := fun p => sub_eq_zero.1 p.2
  have hU_neg : ∀ w : Vneg, U w.1 = -w.1 := fun w => eq_neg_of_add_eq_zero_left w.2
  let H := WithLp 2 (Vpos × Vneg)
  let C_H : H → H →L[ℝ] H := fun v =>
    (Φ : O.HV →L[ℝ] H).comp ((O.C (Φ.symm v)).comp (Φ.symm : H →L[ℝ] O.HV))
  have hC_H_inner : ∀ u v w : H, ⟪C_H u v, w⟫_ℝ = ⟪O.C (Φ.symm u) (Φ.symm v), Φ.symm w⟫_ℝ :=
    fun u v w => by
      change ⟪Φ (O.C (Φ.symm u) (Φ.symm v)), w⟫_ℝ = _
      rw [← Φ.inner_map_map (O.C (Φ.symm u) (Φ.symm v)) (Φ.symm w), Φ.apply_symm_apply]
  have hC_H : IsSymmetricCubicFamily C_H := by
    refine ⟨fun u v => ?_, fun r v => ?_, fun u v w => ?_, fun u v w => ?_⟩
    · apply ContinuousLinearMap.ext; intro z; apply ext_inner_right ℝ; intro w
      rw [add_apply, inner_add_left, hC_H_inner, hC_H_inner, hC_H_inner,
        map_add Φ.symm u v, O.hC.1, add_apply, inner_add_left]
    · apply ContinuousLinearMap.ext; intro z; apply ext_inner_right ℝ; intro w
      rw [smul_apply, inner_smul_left, hC_H_inner, hC_H_inner,
        map_smul Φ.symm r v, O.hC.2.1, smul_apply, inner_smul_left]
    · rw [hC_H_inner, hC_H_inner]; exact O.hC.2.2.1 _ _ _
    · rw [hC_H_inner]
      conv_rhs => rw [real_inner_comm, hC_H_inner, real_inner_comm]
      exact O.hC.2.2.2 _ _ _
  let eProd := WithLp.prodContinuousLinearEquiv 2 ℝ Vpos Vneg
  let inPos : Vpos →L[ℝ] H := eProd.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Vpos Vneg)
  let inNeg : Vneg →L[ℝ] H := eProd.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Vpos Vneg)
  let prNeg : H →L[ℝ] Vneg := WithLp.sndL 2 ℝ Vpos Vneg
  let A : Vpos → Vneg →L[ℝ] Vneg := fun a => prNeg.comp ((C_H (inPos a)).comp inNeg)
  have hA_inner : ∀ (a : Vpos) (w₁ w₂ : Vneg),
      ⟪A a w₁, w₂⟫_ℝ = d3F YU xU (O.eV.symm a.1).1 (O.eV.symm w₁.1).1 (O.eV.symm w₂.1).1 := by
    intro a w₁ w₂
    have h1 : ⟪A a w₁, w₂⟫_ℝ = ⟪C_H (inPos a) (inNeg w₁), inNeg w₂⟫_ℝ := by
      change ⟪(C_H (inPos a) (inNeg w₁)).ofLp.2, w₂⟫_ℝ =
        ⟪(C_H (inPos a) (inNeg w₁)).ofLp.1, 0⟫_ℝ + ⟪(C_H (inPos a) (inNeg w₁)).ofLp.2, w₂⟫_ℝ
      simp
    rw [h1, hC_H_inner, O.inner_C]
    have hp : Φ.symm (inPos a) = a.1 := by change a.1 + 0 = a.1; simp
    have hm1 : Φ.symm (inNeg w₁) = w₁.1 := by change 0 + w₁.1 = w₁.1; simp
    have hm2 : Φ.symm (inNeg w₂) = w₂.1 := by change 0 + w₂.1 = w₂.1; simp
    rw [hp, hm1, hm2]
  have hA_add : ∀ a b : Vpos, A (a + b) = A a + A b := fun a b => by
    apply ContinuousLinearMap.ext; intro w; apply ext_inner_right ℝ; intro z
    rw [add_apply, inner_add_left, hA_inner, hA_inner, hA_inner]
    simp [map_add]
  have hA_smul : ∀ (c : ℝ) (a : Vpos), A (c • a) = c • A a := fun c a => by
    apply ContinuousLinearMap.ext; intro w; apply ext_inner_right ℝ; intro z
    rw [smul_apply, real_inner_smul_left, hA_inner, hA_inner]
    simp [map_smul]
  have hA_sa : ∀ a : Vpos, (A a)† = A a := fun a => by
    apply ContinuousLinearMap.ext; intro w; apply ext_inner_right ℝ; intro z
    rw [ContinuousLinearMap.adjoint_inner_left, hA_inner, real_inner_comm, hA_inner,
      d3F_symm23 hFU hxU0]
  have hU_odd_ppn : ∀ (a b : Vpos) (w : Vneg),
      d3F YU xU (O.eV.symm a.1).1 (O.eV.symm b.1).1 (O.eV.symm w.1).1 = 0 := by
    intro a b w
    have ha : gU (O.eV.symm a.1).1 = (O.eV.symm a.1).1 := by rw [← hU_symm a.1, hU_pos a]
    have hb : gU (O.eV.symm b.1).1 = (O.eV.symm b.1).1 := by rw [← hU_symm b.1, hU_pos b]
    have hw : gU (O.eV.symm w.1).1 = -(O.eV.symm w.1).1 := by
      rw [← hU_symm w.1, hU_neg w, map_neg]; rfl
    have h := hgU_d3 (O.eV.symm a.1).1 (O.eV.symm b.1).1 (O.eV.symm w.1).1
    rw [ha, hb, hw, map_neg] at h; linarith
  have hU_odd_nnn : ∀ (w₁ w₂ w₃ : Vneg),
      d3F YU xU (O.eV.symm w₁.1).1 (O.eV.symm w₂.1).1 (O.eV.symm w₃.1).1 = 0 := by
    intro w₁ w₂ w₃
    have h1 : gU (O.eV.symm w₁.1).1 = -(O.eV.symm w₁.1).1 := by
      rw [← hU_symm w₁.1, hU_neg w₁, map_neg]; rfl
    have h2 : gU (O.eV.symm w₂.1).1 = -(O.eV.symm w₂.1).1 := by
      rw [← hU_symm w₂.1, hU_neg w₂, map_neg]; rfl
    have h3 : gU (O.eV.symm w₃.1).1 = -(O.eV.symm w₃.1).1 := by
      rw [← hU_symm w₃.1, hU_neg w₃, map_neg]; rfl
    have h := hgU_d3 (O.eV.symm w₁.1).1 (O.eV.symm w₂.1).1 (O.eV.symm w₃.1).1
    rw [h1, h2, h3] at h
    have h' : d3F YU xU (-(O.eV.symm w₁.1).1) (-(O.eV.symm w₂.1).1) (-(O.eV.symm w₃.1).1) =
        -d3F YU xU (O.eV.symm w₁.1).1 (O.eV.symm w₂.1).1 (O.eV.symm w₃.1).1 := by simp
    linarith
  have hC_form : ∀ (a : Vpos) (w : Vneg),
      ⟪C_H (WithLp.toLp 2 (a, w)) (WithLp.toLp 2 (a, w)), WithLp.toLp 2 (a, w)⟫_ℝ =
        3 * ⟪A a w, w⟫_ℝ := by
    intro a w
    rw [hC_H_inner, O.inner_C, hA_inner]
    change d3F YU xU (O.eV.symm (a.1 + w.1)).1 (O.eV.symm (a.1 + w.1)).1 (O.eV.symm (a.1 + w.1)).1 = _
    have hadd : (O.eV.symm (a.1 + w.1)).1 = (O.eV.symm a.1).1 + (O.eV.symm w.1).1 := by
      simp [map_add]
    rw [hadd]
    simp only [map_add, add_apply]
    have e1 := hC_H_ppp a a a
    have e2 := hU_odd_ppn a a w
    have e3 := (d3F_symm23 hFU hxU0 _ _ _).trans (hU_odd_ppn a a w)
    have e4 := (d3F_symm12 hFU hxU0 _ _ _).trans ((d3F_symm23 hFU hxU0 _ _ _).trans (hU_odd_ppn a a w))
    have e5 := hU_odd_nnn w w w
    have s1 := d3F_symm12 hFU hxU0 (O.eV.symm w.1).1 (O.eV.symm a.1).1 (O.eV.symm w.1).1
    have s2 := (d3F_symm23 hFU hxU0 (O.eV.symm w.1).1 (O.eV.symm w.1).1 (O.eV.symm a.1).1).trans s1
    linarith only [e1, e2, e3, e4, e5, s1, s2]
  obtain ⟨L_raw, hL_skew, hL_apply⟩ := exists_linear_skew_lift hLTU hLumer hxU1 hd1_xU O
  let S_even : O.HV →ₗ[ℝ] (YU →L[ℝ] YU) :=
    { toFun := fun v => (1 / 2 : ℝ) • (L_raw v + (gU : YU →L[ℝ] YU) * L_raw (U v) * (gU : YU →L[ℝ] YU))
      map_add' := fun v₁ v₂ => by
        simp only [map_add, mul_add, add_mul, smul_add]; abel
      map_smul' := fun r v => by
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply, ← smul_add,
          smul_comm r] }
  have hS_even_skew : ∀ v : O.HV, IsExpSkewHermitian (S_even v) := fun v => by
    have hZ_lie := isNormClosedLieSubalgebra_ZSet (E := YU) hLumer
    have h1 : L_raw v ∈ ZSet YU := hL_skew v
    have h2 : (gU : YU →L[ℝ] YU) * L_raw (U v) * (gU : YU →L[ℝ] YU) ∈ ZSet YU := by
      have hsym : (gU.symm : YU →L[ℝ] YU) = (gU : YU →L[ℝ] YU) := by
        ext z; apply gU.injective
        change gU (gU.symm z) = gU (gU z)
        rw [gU.apply_symm_apply, hgU2]
      have h2' : (gU : YU →L[ℝ] YU) * L_raw (U v) * (gU.symm : YU →L[ℝ] YU) ∈ ZSet YU :=
        isExpSkewHermitian_conj gU (hL_skew (U v))
      rwa [hsym] at h2'
    exact hZ_lie.2.2.2.1 (1 / 2) _ (hZ_lie.2.2.1 _ h1 _ h2)
  have hS_even_xU : ∀ v : O.HV, S_even v xU = (O.eV.symm v).1 := fun v => by
    change (1 / 2 : ℝ) • (L_raw v xU + gU (L_raw (U v) (gU xU))) = (O.eV.symm v).1
    rw [hgUxU, hL_apply v, hL_apply (U v), hU_symm v, hgU2, ← two_smul ℝ, smul_smul]; norm_num
  have hS_even_proj : ∀ v : O.HV, O.projV hd1_xU (S_even v xU) = v := fun v => by
    rw [hS_even_xU v, O.projV_symm hd1_xU]
  have hS_even_comm : ∀ a : Vpos,
      (gU : YU →L[ℝ] YU) * S_even a.1 = S_even a.1 * (gU : YU →L[ℝ] YU) := fun a => by
    have ha : U a.1 = a.1 := hU_pos a
    have heq : S_even a.1 = invAvg gU (L_raw a.1) := by simp [S_even, invAvg, ha]
    rw [heq]; exact invAvg_comm hgU2 _
  have hS_even_anticomm : ∀ w : Vneg,
      (gU : YU →L[ℝ] YU) * S_even w.1 = -(S_even w.1 * (gU : YU →L[ℝ] YU)) := fun w => by
    have hw : U w.1 = -w.1 := hU_neg w
    have heq : S_even w.1 = invOdd gU (L_raw w.1) := by
      simp [S_even, invOdd, hw, map_neg, sub_eq_add_neg]
    rw [heq]; exact invOdd_anticomm hgU2 _
  have hskew_add : ∀ S₁ S₂ : YU →L[ℝ] YU,
      O.skewPart hd1_xU (S₁ + S₂) = O.skewPart hd1_xU S₁ + O.skewPart hd1_xU S₂ := by
    intro S₁ S₂
    unfold OscData.skewPart OscData.blockA
    have hp : O.projV hd1_xU ((S₁ + S₂) xU) = O.projV hd1_xU (S₁ xU) + O.projV hd1_xU (S₂ xU) := by
      simp [add_apply, map_add]
    rw [hp, O.hC.1]
    ext q; simp [add_apply, smul_add]; abel
  have hskew_smul : ∀ (c : ℝ) (S : YU →L[ℝ] YU),
      O.skewPart hd1_xU (c • S) = c • O.skewPart hd1_xU S := by
    intro c S
    unfold OscData.skewPart OscData.blockA
    have hp : O.projV hd1_xU ((c • S) xU) = c • O.projV hd1_xU (S xU) := by
      simp [smul_apply, map_smul]
    rw [hp, O.hC.2.1]
    ext q; simp [smul_apply, smul_add, smul_comm c]
  let B : H → H →L[ℝ] H := fun v =>
    (Φ : O.HV →L[ℝ] H).comp ((O.skewPart hd1_xU (S_even (Φ.symm v))).comp (Φ.symm : H →L[ℝ] O.HV))
  have hB_lin_add : ∀ v₁ v₂ : H, B (v₁ + v₂) = B v₁ + B v₂ := fun v₁ v₂ => by
    apply ContinuousLinearMap.ext; intro z
    simp only [B, ContinuousLinearMap.comp_apply, add_apply, LinearIsometryEquiv.coe_coe'', map_add]
    rw [hskew_add, add_apply, map_add]
  have hB_lin_smul : ∀ (c : ℝ) (v : H), B (c • v) = c • B v := fun c v => by
    apply ContinuousLinearMap.ext; intro z
    simp only [B, ContinuousLinearMap.comp_apply, smul_apply, LinearIsometryEquiv.coe_coe'', map_smul]
    rw [hskew_smul, smul_apply, map_smul]
  have hB_skew : ∀ v : H, (B v)† = -B v := fun v => by
    apply ContinuousLinearMap.ext; intro z; apply ext_inner_right ℝ; intro w
    rw [ContinuousLinearMap.adjoint_inner_left (B v) w z, neg_apply, inner_neg_left]
    change ⟪z, Φ (O.skewPart hd1_xU (S_even (Φ.symm v)) (Φ.symm w))⟫_ℝ =
      -⟪Φ (O.skewPart hd1_xU (S_even (Φ.symm v)) (Φ.symm z)), w⟫_ℝ
    have hl : ⟪z, Φ (O.skewPart hd1_xU (S_even (Φ.symm v)) (Φ.symm w))⟫_ℝ =
        ⟪Φ.symm z, O.skewPart hd1_xU (S_even (Φ.symm v)) (Φ.symm w)⟫_ℝ := by
      conv_lhs => rw [← Φ.apply_symm_apply z]
      exact Φ.inner_map_map _ _
    have hr : ⟪Φ (O.skewPart hd1_xU (S_even (Φ.symm v)) (Φ.symm z)), w⟫_ℝ =
        ⟪O.skewPart hd1_xU (S_even (Φ.symm v)) (Φ.symm z), Φ.symm w⟫_ℝ := by
      conv_lhs => rw [← Φ.apply_symm_apply w]
      exact Φ.inner_map_map _ _
    rw [hl, hr]
    have hsk := O.skewPart_isSkewAdjoint hLTU hFU hxU0 hd1_xU (hS_even_skew (Φ.symm v))
    have h1 := ContinuousLinearMap.adjoint_inner_left
      (O.skewPart hd1_xU (S_even (Φ.symm v))) (Φ.symm w) (Φ.symm z)
    rw [hsk, neg_apply, inner_neg_left] at h1
    exact h1.symm
  have hblockA_conj : ∀ (S : YU →L[ℝ] YU),
      U * O.blockA hd1_xU S = O.blockA hd1_xU ((gU : YU →L[ℝ] YU) * S) ∧
      O.blockA hd1_xU S * U = O.blockA hd1_xU (S * (gU : YU →L[ℝ] YU)) := by
    intro S
    constructor
    · ext z; apply O.eV.symm.injective; ext
      change (O.eV.symm (U (O.projV hd1_xU (S (O.eV.symm z).1)))).1 =
        (O.eV.symm (O.projV hd1_xU (gU (S (O.eV.symm z).1)))).1
      rw [hU_symm, O.coe_symm_projV hd1_xU, O.coe_symm_projV hd1_xU, map_sub, map_smul, hgUxU, hgU_d1]
    · ext z; apply O.eV.symm.injective; ext
      change (O.eV.symm (O.projV hd1_xU (S (O.eV.symm (U z)).1))).1 =
        (O.eV.symm (O.projV hd1_xU (S (gU (O.eV.symm z).1)))).1
      rw [hU_symm]
  have hC_conj : ∀ (v : O.HV), U * O.C v * U = O.C (U v) := fun v => by
    ext z; apply ext_inner_right ℝ; intro w
    have h1 : ⟪U (O.C v (U z)), w⟫_ℝ = ⟪O.C v (U z), U w⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right U, hUsa]
    change ⟪U (O.C v (U z)), w⟫_ℝ = ⟪O.C (U v) z, w⟫_ℝ
    rw [h1, O.inner_C, O.inner_C, hU_symm, hU_symm, hU_symm]
    have h := hgU_d3 (O.eV.symm v).1 (gU (O.eV.symm z).1) (gU (O.eV.symm w).1)
    rw [hgU2, hgU2] at h; exact h.symm
  have hB_even_pos : ∀ (a : Vpos) (b : Vpos) (w : Vneg),
      (B (WithLp.toLp 2 (a, 0)) (WithLp.toLp 2 (b, 0))).ofLp.2 = 0 ∧
      (B (WithLp.toLp 2 (a, 0)) (WithLp.toLp 2 (0, w))).ofLp.1 = 0 := by
    intro a b w
    have hcomm : U * O.skewPart hd1_xU (S_even a.1) = O.skewPart hd1_xU (S_even a.1) * U := by
      unfold OscData.skewPart
      rw [hS_even_proj a.1, mul_add, add_mul, (hblockA_conj _).1, (hblockA_conj _).2,
        hS_even_comm a, mul_smul_comm, smul_mul_assoc]
      have hCU : U * O.C a.1 = O.C a.1 * U := by
        have h := hC_conj a.1
        rw [hU_pos a] at h
        calc U * O.C a.1 = U * O.C a.1 * (U * U) := by rw [hU2, mul_one]
          _ = (U * O.C a.1 * U) * U := by simp only [mul_assoc]
          _ = O.C a.1 * U := by rw [h]
      rw [hCU]
    have hsym_a : Φ.symm (WithLp.toLp 2 (a, (0 : Vneg))) = a.1 := by change a.1 + 0 = a.1; simp
    have hsym_b : Φ.symm (WithLp.toLp 2 (b, (0 : Vneg))) = b.1 := by change b.1 + 0 = b.1; simp
    have hsym_w : Φ.symm (WithLp.toLp 2 ((0 : Vpos), w)) = w.1 := by change 0 + w.1 = w.1; simp
    constructor
    · ext
      change ((1 / 2 : ℝ) • (O.skewPart hd1_xU (S_even (Φ.symm (WithLp.toLp 2 (a, 0))))
          (Φ.symm (WithLp.toLp 2 (b, 0))) -
        U (O.skewPart hd1_xU (S_even (Φ.symm (WithLp.toLp 2 (a, 0))))
          (Φ.symm (WithLp.toLp 2 (b, 0)))))) = 0
      rw [hsym_a, hsym_b]
      have hu : U (O.skewPart hd1_xU (S_even a.1) b.1) = O.skewPart hd1_xU (S_even a.1) b.1 := by
        have h := congrArg (fun T : O.HV →L[ℝ] O.HV => T b.1) hcomm
        change U (O.skewPart hd1_xU (S_even a.1) b.1) = O.skewPart hd1_xU (S_even a.1) (U b.1) at h
        rw [hU_pos b] at h; exact h
      rw [hu, sub_self, smul_zero]
    · ext
      change ((1 / 2 : ℝ) • (O.skewPart hd1_xU (S_even (Φ.symm (WithLp.toLp 2 (a, 0))))
          (Φ.symm (WithLp.toLp 2 (0, w))) +
        U (O.skewPart hd1_xU (S_even (Φ.symm (WithLp.toLp 2 (a, 0))))
          (Φ.symm (WithLp.toLp 2 (0, w)))))) = 0
      rw [hsym_a, hsym_w]
      have hu : U (O.skewPart hd1_xU (S_even a.1) w.1) = -O.skewPart hd1_xU (S_even a.1) w.1 := by
        have h := congrArg (fun T : O.HV →L[ℝ] O.HV => T w.1) hcomm
        change U (O.skewPart hd1_xU (S_even a.1) w.1) = O.skewPart hd1_xU (S_even a.1) (U w.1) at h
        rw [hU_neg w, map_neg] at h; exact h
      rw [hu, add_neg_cancel, smul_zero]
  have hB_even_neg : ∀ (w : Vneg) (b : Vpos) (z : Vneg),
      (B (WithLp.toLp 2 (0, w)) (WithLp.toLp 2 (b, 0))).ofLp.1 = 0 ∧
      (B (WithLp.toLp 2 (0, w)) (WithLp.toLp 2 (0, z))).ofLp.2 = 0 := by
    intro w b z
    have hanti : U * O.skewPart hd1_xU (S_even w.1) = -(O.skewPart hd1_xU (S_even w.1) * U) := by
      unfold OscData.skewPart
      rw [hS_even_proj w.1, mul_add, add_mul, (hblockA_conj _).1, (hblockA_conj _).2,
        hS_even_anticomm w, mul_smul_comm, smul_mul_assoc]
      have hCU : U * O.C w.1 = -(O.C w.1 * U) := by
        have h := hC_conj w.1
        rw [hU_neg w] at h
        have hneg : O.C (-w.1) = -O.C w.1 := by
          have := O.hC.2.1 (-1) w.1; simpa using this
        rw [hneg] at h
        calc U * O.C w.1 = U * O.C w.1 * (U * U) := by rw [hU2, mul_one]
          _ = (U * O.C w.1 * U) * U := by simp only [mul_assoc]
          _ = -(O.C w.1 * U) := by rw [h, neg_mul]
      have hbl_neg : O.blockA hd1_xU (-(S_even w.1 * (gU : YU →L[ℝ] YU))) =
          -O.blockA hd1_xU (S_even w.1 * (gU : YU →L[ℝ] YU)) := by
        ext q; simp [OscData.blockA]
      rw [hbl_neg, hCU, smul_neg, ← neg_add]
    have hsym_w : Φ.symm (WithLp.toLp 2 ((0 : Vpos), w)) = w.1 := by change 0 + w.1 = w.1; simp
    have hsym_b : Φ.symm (WithLp.toLp 2 (b, (0 : Vneg))) = b.1 := by change b.1 + 0 = b.1; simp
    have hsym_z : Φ.symm (WithLp.toLp 2 ((0 : Vpos), z)) = z.1 := by change 0 + z.1 = z.1; simp
    constructor
    · ext
      change ((1 / 2 : ℝ) • (O.skewPart hd1_xU (S_even (Φ.symm (WithLp.toLp 2 (0, w))))
          (Φ.symm (WithLp.toLp 2 (b, 0))) +
        U (O.skewPart hd1_xU (S_even (Φ.symm (WithLp.toLp 2 (0, w))))
          (Φ.symm (WithLp.toLp 2 (b, 0)))))) = 0
      rw [hsym_w, hsym_b]
      have hu : U (O.skewPart hd1_xU (S_even w.1) b.1) = -O.skewPart hd1_xU (S_even w.1) b.1 := by
        have h := congrArg (fun T : O.HV →L[ℝ] O.HV => T b.1) hanti
        change U (O.skewPart hd1_xU (S_even w.1) b.1) = -(O.skewPart hd1_xU (S_even w.1) (U b.1)) at h
        rw [hU_pos b] at h; exact h
      rw [hu, add_neg_cancel, smul_zero]
    · ext
      change ((1 / 2 : ℝ) • (O.skewPart hd1_xU (S_even (Φ.symm (WithLp.toLp 2 (0, w))))
          (Φ.symm (WithLp.toLp 2 (0, z))) -
        U (O.skewPart hd1_xU (S_even (Φ.symm (WithLp.toLp 2 (0, w))))
          (Φ.symm (WithLp.toLp 2 (0, z)))))) = 0
      rw [hsym_w, hsym_z]
      have hu : U (O.skewPart hd1_xU (S_even w.1) z.1) = O.skewPart hd1_xU (S_even w.1) z.1 := by
        have h := congrArg (fun T : O.HV →L[ℝ] O.HV => T z.1) hanti
        change U (O.skewPart hd1_xU (S_even w.1) z.1) = -(O.skewPart hd1_xU (S_even w.1) (U z.1)) at h
        rw [hU_neg z, map_neg, neg_neg] at h; exact h
      rw [hu, sub_self, smul_zero]
  let W_H : H → H → H → H → ℝ := fun v a b c =>
    O.Wform (Φ.symm v) (Φ.symm a) (Φ.symm b) (Φ.symm c)
  have hW_def : ∀ v a b c : H,
      W_H v a b c = derivAction3 (B v) (fun p q r => ⟪C_H p q, r⟫_ℝ) a b c := by
    intro v a b c
    have h := O.derivAction3_skewPart_eq_W hLTU hFU hxU0 hd1_xU
      (hS_even_skew (Φ.symm v)) (Φ.symm a) (Φ.symm b) (Φ.symm c)
    rw [hS_even_proj] at h
    unfold W_H derivAction3
    rw [← h]
    unfold derivAction3
    simp only [hC_H_inner, B, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
      Φ.symm_apply_apply]
  have hW_sym12 : ∀ v a b c : H, W_H v a b c = W_H a v b c :=
    fun v a b c => O.Wform_sym12 hFU hxU0 (Φ.symm v) (Φ.symm a) (Φ.symm b) (Φ.symm c)
  have hCurv : ∀ v₁ v₂ v₃ a b : H,
      derivAction4 (B v₁) W_H v₂ v₃ a b - derivAction4 (B v₂) W_H v₁ v₃ a b =
        (1 / 4 : ℝ) * derivAction3 (opBracket (C_H v₁) (C_H v₂))
          (fun p q r => ⟪C_H p q, r⟫_ℝ) v₃ a b +
        derivAction3 (curvatureR v₁ v₂) (fun p q r => ⟪C_H p q, r⟫_ℝ) v₃ a b := by
    intro v₁ v₂ v₃ a b
    have hc := O.curvature_identity hLTU hFU hxU0 hd1_xU hLumer
      (hS_even_skew (Φ.symm v₁)) (hS_even_skew (Φ.symm v₂)) (Φ.symm v₃) (Φ.symm a) (Φ.symm b)
    dsimp only at hc
    rw [hS_even_proj, hS_even_proj] at hc
    have hR : ∀ z : H, Φ.symm (curvatureR v₁ v₂ z) = curvatureR (Φ.symm v₁) (Φ.symm v₂) (Φ.symm z) := by
      intro z
      simp only [curvatureR, sub_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, map_sub, map_smul, ← Φ.symm.inner_map_map]
    have hbr : ∀ z : H, Φ.symm (opBracket (C_H v₁) (C_H v₂) z) =
        opBracket (O.C (Φ.symm v₁)) (O.C (Φ.symm v₂)) (Φ.symm z) := by
      intro z
      simp only [opBracket, C_H, sub_apply, mul_apply_eq_comp,
        ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'', map_sub, Φ.symm_apply_apply]
    unfold derivAction4 derivAction3 at hc ⊢
    dsimp only [W_H]
    simp only [B, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
      Φ.symm_apply_apply, hC_H_inner, hR, hbr]
    exact hc
  exact p15_euclidean_slice_kill A hA_add hA_smul hA_sa C_H hC_H hC_form B hB_lin_add
    hB_lin_smul hB_skew hB_even_pos hB_even_neg W_H hW_def hW_sym12 hCurv he1 hx1
    ((hA_inner e x x).trans hAtt)
    (fun a w ha hw => by rw [hA_inner]; exact hBound a w ha hw)

set_option maxHeartbeats 400000 in
/-- **Theorem A5.3 (Banach-level Euclidean-slice involution kill).** If a complete `Λ`-LT real
Banach space `Y` (`dim Y ≥ 2`, `Λ ≥ 1`) admits a nontrivial isometric involution `g` and at some
unit `x₀ ∈ Fix(g)` the cubic form `D³F(x₀)` vanishes on `(V_{x₀} ∩ Fix(g))³`, then `Y` is
isometric to a Hilbert space. -/
theorem euclidean_of_slice_cubic_zero [CompleteSpace Y]
    (hdim : 1 < Module.rank ℝ Y) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive Y Λ)
    (g : Y ≃ₗᵢ[ℝ] Y) (hg2 : ∀ y, g (g y) = y)
    {x₀ : Y} (hx₀ : ‖x₀‖ = 1) (hgx₀ : g x₀ = x₀)
    (hCplus0 : ∀ a b c : Y, d1F Y x₀ a = 0 → d1F Y x₀ b = 0 → d1F Y x₀ c = 0 →
      g a = a → g b = b → g c = c → d3F Y x₀ a b c = 0)
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u}) :
    IsIsometricToHilbert ℝ Y := by
  have : UniformConvexSpace Y := uniformConvexSpace_of_lt hΛ hLT hUC
  have hF : ContDiffOn ℝ ⊤ (halfSq Y) {y : Y | y ≠ 0} := contDiffOn_halfSq hΛ hLT hLTAnalytic
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  obtain ⟨J, hJ, -⟩ := lt_exists_J hLT
  have hd1_x₀ : d1F Y x₀ x₀ = 1 := by
    rw [d1F_eq_norm_smul_J hLT hJ hx₀0, hx₀, inv_one, one_smul, one_smul]
    exact (hJ x₀ hx₀).2
  refine isIsometricToHilbert_of_d3F_zero hdim hLT hF hx₀ ?_
  by_contra hnot0
  push Not at hnot0
  have hg_d1 : ∀ y : Y, d1F Y x₀ (g y) = d1F Y x₀ y := fun y => by
    have h := d1F_iso hF g hx₀0 y; rwa [hgx₀] at h
  have hex_pos := exists_pos_cubic_pair hΛ hLT hF g hg2 hx₀ hgx₀ hCplus0 hnot0
  let S_vals : Set ℝ := {r : ℝ | ∃ a w : Y, d1F Y x₀ a = 0 ∧ d1F Y x₀ w = 0 ∧
    g a = a ∧ g w = -w ∧ d2F Y x₀ a a = 1 ∧ d2F Y x₀ w w = 1 ∧ r = d3F Y x₀ a w w}
  obtain ⟨a₀, w₀, ha₀, hw₀, hga₀, hgw₀, ha₀1, hw₀1, hpos₀⟩ := hex_pos
  have hS_ne : S_vals.Nonempty := ⟨d3F Y x₀ a₀ w₀ w₀, a₀, w₀, ha₀, hw₀, hga₀, hgw₀, ha₀1, hw₀1, rfl⟩
  obtain ⟨m_coerc, hm_coerc, _M_coerc, hB_coerc⟩ := d2F_coercive_bounds hΛ hLT hF hx₀
  have hnorm_bdd : ∀ (v : Y), d2F Y x₀ v v = 1 → ‖v‖ ≤ (Real.sqrt m_coerc)⁻¹ := by
    intro v hv1
    have h1 : m_coerc * ‖v‖ ^ 2 ≤ 1 := hv1 ▸ (hB_coerc v).1
    have h2 : Real.sqrt m_coerc * ‖v‖ ≤ 1 := by
      calc Real.sqrt m_coerc * ‖v‖ = Real.sqrt (m_coerc * ‖v‖ ^ 2) := by
            rw [Real.sqrt_mul hm_coerc.le, Real.sqrt_sq (norm_nonneg v)]
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
        _ = 1 := Real.sqrt_one
    have h3 := (le_inv_mul_iff₀ (Real.sqrt_pos.2 hm_coerc)).2 (by linarith : Real.sqrt m_coerc * ‖v‖ ≤ 1)
    simpa using h3
  have hS_bdd : BddAbove S_vals := by
    refine ⟨‖d3F Y x₀‖ * (Real.sqrt m_coerc)⁻¹ ^ 3, ?_⟩
    rintro _ ⟨a, w, -, -, -, -, ha1, hw1, rfl⟩
    have hna := hnorm_bdd a ha1
    have hnw := hnorm_bdd w hw1
    calc d3F Y x₀ a w w ≤ ‖d3F Y x₀ a w w‖ := le_abs_self _
      _ ≤ ‖d3F Y x₀ a w‖ * ‖w‖ := (d3F Y x₀ a w).le_opNorm w
      _ ≤ ‖d3F Y x₀ a‖ * ‖w‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_right ((d3F Y x₀ a).le_opNorm w) (norm_nonneg w)
      _ ≤ ‖d3F Y x₀‖ * ‖a‖ * ‖w‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((d3F Y x₀).le_opNorm a) (norm_nonneg w)) (norm_nonneg w)
      _ ≤ ‖d3F Y x₀‖ * (Real.sqrt m_coerc)⁻¹ * (Real.sqrt m_coerc)⁻¹ * (Real.sqrt m_coerc)⁻¹ := by
          gcongr
      _ = ‖d3F Y x₀‖ * (Real.sqrt m_coerc)⁻¹ ^ 3 := by ring
  set μ : ℝ := sSup S_vals
  have hμ_pos : 0 < μ := lt_of_lt_of_le hpos₀ (le_csSup hS_bdd ⟨a₀, w₀, ha₀, hw₀, hga₀, hgw₀, ha₀1, hw₀1, rfl⟩)
  have hex_seq : ∀ n : ℕ, ∃ a w : Y, d1F Y x₀ a = 0 ∧ d1F Y x₀ w = 0 ∧ g a = a ∧ g w = -w ∧
      d2F Y x₀ a a = 1 ∧ d2F Y x₀ w w = 1 ∧ μ - 1 / ((n : ℝ) + 1) < d3F Y x₀ a w w := by
    intro n
    obtain ⟨r, ⟨a, w, ha, hw, hga, hgw, ha1, hw1, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup hS_ne
        (show μ - 1 / ((n : ℝ) + 1) < μ from sub_lt_self μ (by positivity))
    exact ⟨a, w, ha, hw, hga, hgw, ha1, hw1, hlt⟩
  choose an wn han hwn hgan hgwn han1 hwn1 hμn using hex_seq
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let YU := BanachUltrapower Y 𝒰
  have hLTU : IsLipschitzTransitive YU Λ :=
    BanachUltrapower.isLipschitzTransitive_ultrapower (by linarith) hLT
  have : UniformConvexSpace YU := uniformConvexSpace_of_lt hΛ hLTU hUC
  have hFU : ContDiffOn ℝ ⊤ (halfSq YU) {y : YU | y ≠ 0} :=
    contDiffOn_halfSq hΛ hLTU hLTAnalytic
  let xb : BoundedSeq Y := ⟨fun _ => x₀, 1, zero_le_one, fun _ => hx₀.le⟩
  let xU : YU := BanachUltrapower.mk xb
  have hxU1 : ‖xU‖ = 1 := tendsto_nhds_unique (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) xb)
    (tendsto_const_nhds.congr fun _ => hx₀.symm)
  have hxU0 : xU ≠ 0 := by intro h; rw [h, norm_zero] at hxU1; norm_num at hxU1
  obtain ⟨JU, hJU, -⟩ := lt_exists_J hLTU
  have hd1_xU : d1F YU xU xU = 1 := by
    rw [d1F_eq_norm_smul_J hLTU hJU hxU0, hxU1, inv_one, one_smul, one_smul]
    exact (hJU xU hxU1).2
  let gU : YU ≃ₗᵢ[ℝ] YU := BanachUltrapower.ultraIsoOver (𝕜 := ℝ) (𝒰 := 𝒰) (fun _ => g)
  have hgU2 : ∀ y : YU, gU (gU y) = y := fun y => by
    induction y using BanachUltrapower.ind with
    | h s => exact congrArg BanachUltrapower.mk (BoundedSeq.ext (funext fun n => hg2 (s.seq n)))
  have hgUxU : gU xU = xU :=
    congrArg BanachUltrapower.mk (BoundedSeq.ext (funext fun _ => hgx₀))
  obtain ⟨O⟩ := exists_oscData hΛ hLTU hFU hxU1
  have hgU_d1 : ∀ y : YU, d1F YU xU (gU y) = d1F YU xU y := fun y => by
    have h := d1F_iso hFU gU hxU0 y; rwa [hgUxU] at h
  have hgU_d2 : ∀ a b : YU, d2F YU xU (gU a) (gU b) = d2F YU xU a b := fun a b => by
    have h := d2F_iso hFU gU hxU0 a b; rwa [hgUxU] at h
  let U : O.HV →L[ℝ] O.HV := O.blockA hd1_xU (gU : YU →L[ℝ] YU)
  have hU_symm : ∀ v : O.HV, (O.eV.symm (U v)).1 = gU (O.eV.symm v).1 := fun v => by
    change (O.eV.symm (O.projV hd1_xU (gU (O.eV.symm v).1))).1 = _
    have h0 : d1F YU xU (O.eV.symm v).1 = 0 := (O.eV.symm v).2
    rw [O.coe_symm_projV hd1_xU, hgU_d1, h0, zero_smul, sub_zero]
  have hU2 : U * U = 1 := by
    ext v
    apply O.eV.symm.injective; ext
    change (O.eV.symm (U (U v))).1 = (O.eV.symm v).1
    rw [hU_symm, hU_symm, hgU2]
  have hUsa : U† = U := by
    ext v; apply ext_inner_right ℝ; intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 : ⟪v, U w⟫_ℝ = d2F YU xU (O.eV.symm v).1 (O.eV.symm (U w)).1 := by
      have := O.inner_eV (O.eV.symm v) (O.eV.symm (U w))
      rwa [O.eV.apply_symm_apply, O.eV.apply_symm_apply] at this
    have h2 : ⟪U v, w⟫_ℝ = d2F YU xU (O.eV.symm (U v)).1 (O.eV.symm w).1 := by
      have := O.inner_eV (O.eV.symm (U v)) (O.eV.symm w)
      rwa [O.eV.apply_symm_apply, O.eV.apply_symm_apply] at this
    rw [h1, h2, hU_symm, hU_symm]
    have h := hgU_d2 (gU (O.eV.symm v).1) (O.eV.symm w).1
    rw [hgU2] at h; exact h
  let Vpos := LinearMap.ker ((U - 1 : O.HV →L[ℝ] O.HV) : O.HV →ₗ[ℝ] O.HV)
  let Vneg := LinearMap.ker ((U + 1 : O.HV →L[ℝ] O.HV) : O.HV →ₗ[ℝ] O.HV)
  have hU_pos : ∀ p : Vpos, U p.1 = p.1 := fun p => sub_eq_zero.1 p.2
  have hU_neg : ∀ w : Vneg, U w.1 = -w.1 := fun w => eq_neg_of_add_eq_zero_left w.2
  have hC_H_ppp : ∀ a b c : Vpos,
      d3F YU xU (O.eV.symm a.1).1 (O.eV.symm b.1).1 (O.eV.symm c.1).1 = 0 := by
    intro a b c
    obtain ⟨sa, hsa, hsa1, hsag⟩ := ultrapower_lift_eigenvector hΛ hLT hLTAnalytic g hg2 hx₀ hgx₀
      hd1_x₀ hg_d1 𝒰 xb (fun _ => rfl) O U hU_symm 1 (Or.inl rfl) a.1 (by rw [one_smul]; exact hU_pos a)
    obtain ⟨sb, hsb, hsb1, hsbg⟩ := ultrapower_lift_eigenvector hΛ hLT hLTAnalytic g hg2 hx₀ hgx₀
      hd1_x₀ hg_d1 𝒰 xb (fun _ => rfl) O U hU_symm 1 (Or.inl rfl) b.1 (by rw [one_smul]; exact hU_pos b)
    obtain ⟨sc, hsc, hsc1, hscg⟩ := ultrapower_lift_eigenvector hΛ hLT hLTAnalytic g hg2 hx₀ hgx₀
      hd1_x₀ hg_d1 𝒰 xb (fun _ => rfl) O U hU_symm 1 (Or.inl rfl) c.1 (by rw [one_smul]; exact hU_pos c)
    have ht := tendsto_d3F_ultrapower hΛ hLT hLTAnalytic 𝒰 xb (fun _ => hx₀) sa sb sc
    rw [hsa, hsb, hsc] at ht
    have h0 : (fun n => d3F Y x₀ (sa.seq n) (sb.seq n) (sc.seq n)) = fun _ => 0 :=
      funext fun n => hCplus0 _ _ _ (hsa1 n) (hsb1 n) (hsc1 n)
        (by simpa using hsag n) (by simpa using hsbg n) (by simpa using hscg n)
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  let ab : BoundedSeq Y := ⟨an, (Real.sqrt m_coerc)⁻¹, inv_nonneg.2 (Real.sqrt_nonneg _),
    fun n => hnorm_bdd (an n) (han1 n)⟩
  let wb : BoundedSeq Y := ⟨wn, (Real.sqrt m_coerc)⁻¹, inv_nonneg.2 (Real.sqrt_nonneg _),
    fun n => hnorm_bdd (wn n) (hwn1 n)⟩
  have haU_ker : d1F YU xU (BanachUltrapower.mk ab) = 0 := by
    have h := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 xb (fun _ => hx₀) ab).1
    have h0 : (fun n => d1F Y x₀ (an n)) = fun _ => 0 := funext han
    rw [h0] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hwU_ker : d1F YU xU (BanachUltrapower.mk wb) = 0 := by
    have h := (tendsto_jets_diag_ultrapower hΛ hLT hLTAnalytic 𝒰 xb (fun _ => hx₀) wb).1
    have h0 : (fun n => d1F Y x₀ (wn n)) = fun _ => 0 := funext hwn
    rw [h0] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  let eHV : O.HV := O.eV ⟨BanachUltrapower.mk ab, haU_ker⟩
  let xHV : O.HV := O.eV ⟨BanachUltrapower.mk wb, hwU_ker⟩
  have heHV : (O.eV.symm eHV).1 = BanachUltrapower.mk ab := by
    dsimp [eHV]; rw [O.eV.symm_apply_apply]
  have hxHV : (O.eV.symm xHV).1 = BanachUltrapower.mk wb := by
    dsimp [xHV]; rw [O.eV.symm_apply_apply]
  have heVpos : eHV ∈ Vpos := by
    change U eHV - eHV = 0
    rw [sub_eq_zero]
    apply O.eV.symm.injective; ext
    rw [hU_symm, heHV]
    exact congrArg BanachUltrapower.mk (BoundedSeq.ext (funext hgan))
  have hxVneg : xHV ∈ Vneg := by
    change U xHV + xHV = 0
    rw [add_eq_zero_iff_eq_neg]
    apply O.eV.symm.injective; ext
    rw [hU_symm, map_neg, Submodule.coe_neg, hxHV]
    exact congrArg BanachUltrapower.mk (BoundedSeq.ext (funext hgwn))
  let e : Vpos := ⟨eHV, heVpos⟩
  let x : Vneg := ⟨xHV, hxVneg⟩
  have he1 : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      change ‖eHV‖ ^ 2 = 1
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [eHV]
      rw [O.inner_eV]
      have ht := tendsto_d2F_ultrapower hΛ hLT hLTAnalytic 𝒰 xb (fun _ => hx₀) ab ab
      have h1 : (fun n => d2F Y x₀ (an n) (an n)) = fun _ => 1 := funext han1
      rw [h1] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith only [norm_nonneg e])
  have hx1 : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      change ‖xHV‖ ^ 2 = 1
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [xHV]
      rw [O.inner_eV]
      have ht := tendsto_d2F_ultrapower hΛ hLT hLTAnalytic 𝒰 xb (fun _ => hx₀) wb wb
      have h1 : (fun n => d2F Y x₀ (wn n) (wn n)) = fun _ => 1 := funext hwn1
      rw [h1] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    exact (sq_eq_one_iff.1 hsq).resolve_right (by linarith only [norm_nonneg x])
  have hAtt : d3F YU xU (O.eV.symm e.1).1 (O.eV.symm x.1).1 (O.eV.symm x.1).1 = μ := by
    have ht := tendsto_d3F_ultrapower hΛ hLT hLTAnalytic 𝒰 xb (fun _ => hx₀) ab wb wb
    have hle : ∀ n, d3F Y x₀ (an n) (wn n) (wn n) ≤ μ := fun n =>
      le_csSup hS_bdd ⟨an n, wn n, han n, hwn n, hgan n, hgwn n, han1 n, hwn1 n, rfl⟩
    have hge : Tendsto (fun n : ℕ => μ - 1 / ((n : ℝ) + 1)) (𝒰 : Filter ℕ) (𝓝 μ) := by
      simpa using (tendsto_const_nhds (x := μ)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)
    have heq : Tendsto (fun n => d3F Y x₀ (an n) (wn n) (wn n)) (𝒰 : Filter ℕ) (𝓝 μ) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hge tendsto_const_nhds
        (Eventually.of_forall fun n => (hμn n).le) (Eventually.of_forall hle)
    have hres := tendsto_nhds_unique ht heq
    change d3F YU xU (O.eV.symm eHV).1 (O.eV.symm xHV).1 (O.eV.symm xHV).1 = μ
    rw [heHV, hxHV]; exact hres
  have hBound : ∀ (a : Vpos) (w : Vneg), ‖a‖ = 1 → ‖w‖ = 1 →
      |d3F YU xU (O.eV.symm a.1).1 (O.eV.symm w.1).1 (O.eV.symm w.1).1| ≤ μ := by
    intro a w ha1 hw1
    obtain ⟨sa, hsa, hsa1, hsag⟩ := ultrapower_lift_eigenvector hΛ hLT hLTAnalytic g hg2 hx₀ hgx₀
      hd1_x₀ hg_d1 𝒰 xb (fun _ => rfl) O U hU_symm 1 (Or.inl rfl) a.1 (by rw [one_smul]; exact hU_pos a)
    obtain ⟨sw, hsw, hsw1, hswg⟩ := ultrapower_lift_eigenvector hΛ hLT hLTAnalytic g hg2 hx₀ hgx₀
      hd1_x₀ hg_d1 𝒰 xb (fun _ => rfl) O U hU_symm (-1) (Or.inr rfl) w.1 (by rw [neg_one_smul]; exact hU_neg w)
    have hda : Tendsto (fun n => d2F Y x₀ (sa.seq n) (sa.seq n)) (𝒰 : Filter ℕ) (𝓝 1) := by
      have ht := tendsto_d2F_ultrapower hΛ hLT hLTAnalytic 𝒰 xb (fun _ => hx₀) sa sa
      rw [hsa] at ht
      have h1 : d2F YU xU (O.eV.symm a.1).1 (O.eV.symm a.1).1 = 1 := by
        have := O.inner_eV (O.eV.symm a.1) (O.eV.symm a.1)
        rw [O.eV.apply_symm_apply, real_inner_self_eq_norm_sq] at this
        change ‖a‖ ^ 2 = _ at this
        rw [ha1, one_pow] at this; exact this.symm
      rwa [h1] at ht
    have hdw : Tendsto (fun n => d2F Y x₀ (sw.seq n) (sw.seq n)) (𝒰 : Filter ℕ) (𝓝 1) := by
      have ht := tendsto_d2F_ultrapower hΛ hLT hLTAnalytic 𝒰 xb (fun _ => hx₀) sw sw
      rw [hsw] at ht
      have h1 : d2F YU xU (O.eV.symm w.1).1 (O.eV.symm w.1).1 = 1 := by
        have := O.inner_eV (O.eV.symm w.1) (O.eV.symm w.1)
        rw [O.eV.apply_symm_apply, real_inner_self_eq_norm_sq] at this
        change ‖w‖ ^ 2 = _ at this
        rw [hw1, one_pow] at this; exact this.symm
      rwa [h1] at ht
    have hd3 := tendsto_d3F_ultrapower hΛ hLT hLTAnalytic 𝒰 xb (fun _ => hx₀) sa sw sw
    rw [hsa, hsw] at hd3
    have hbound_n : ∀ᶠ n in (𝒰 : Filter ℕ),
        |d3F Y x₀ (sa.seq n) (sw.seq n) (sw.seq n)| ≤
          μ * Real.sqrt (d2F Y x₀ (sa.seq n) (sa.seq n)) * d2F Y x₀ (sw.seq n) (sw.seq n) := by
      filter_upwards [hda.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        hdw.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hna hnw
      set ra := (Real.sqrt (d2F Y x₀ (sa.seq n) (sa.seq n)))⁻¹
      set rw_ := (Real.sqrt (d2F Y x₀ (sw.seq n) (sw.seq n)))⁻¹
      have ha_n1 : d2F Y x₀ (ra • sa.seq n) (ra • sa.seq n) = 1 := by
        rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
        have hsq := Real.mul_self_sqrt hna.le
        dsimp [ra]; field_simp [hna.ne', (Real.sqrt_pos.2 hna).ne']; nlinarith only [hsq]
      have hw_n1 : d2F Y x₀ (rw_ • sw.seq n) (rw_ • sw.seq n) = 1 := by
        rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
        have hsq := Real.mul_self_sqrt hnw.le
        dsimp [rw_]; field_simp [hnw.ne', (Real.sqrt_pos.2 hnw).ne']; nlinarith only [hsq]
      have hpos_le : d3F Y x₀ (ra • sa.seq n) (rw_ • sw.seq n) (rw_ • sw.seq n) ≤ μ :=
        le_csSup hS_bdd ⟨ra • sa.seq n, rw_ • sw.seq n, by simp [map_smul, hsa1 n],
          by simp [map_smul, hsw1 n], by rw [map_smul, hsag n, one_smul],
          by rw [map_smul, hswg n, neg_one_smul, smul_neg], ha_n1, hw_n1, rfl⟩
      have hneg_le : d3F Y x₀ (-(ra • sa.seq n)) (rw_ • sw.seq n) (rw_ • sw.seq n) ≤ μ :=
        le_csSup hS_bdd ⟨-(ra • sa.seq n), rw_ • sw.seq n, by simp [map_neg, map_smul, hsa1 n],
          by simp [map_smul, hsw1 n], by rw [map_neg, map_smul, hsag n, one_smul],
          by rw [map_smul, hswg n, neg_one_smul, smul_neg], by simpa using ha_n1, hw_n1, rfl⟩
      simp only [map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul] at hpos_le hneg_le
      have habs : |ra * (rw_ * (rw_ * d3F Y x₀ (sa.seq n) (sw.seq n) (sw.seq n)))| ≤ μ :=
        abs_le.2 ⟨by
            have h1 : -(ra * (rw_ * (rw_ * d3F Y x₀ (sa.seq n) (sw.seq n) (sw.seq n)))) =
                rw_ * (rw_ * -(ra * d3F Y x₀ (sa.seq n) (sw.seq n) (sw.seq n))) := by ring
            linarith only [h1, hneg_le],
          by
            have h1 : ra * (rw_ * (rw_ * d3F Y x₀ (sa.seq n) (sw.seq n) (sw.seq n))) =
                rw_ * (rw_ * (ra * d3F Y x₀ (sa.seq n) (sw.seq n) (sw.seq n))) := by ring
            linarith only [h1, hpos_le]⟩
      have hra_pos : 0 < ra := inv_pos.2 (Real.sqrt_pos.2 hna)
      have hrw_pos : 0 < rw_ := inv_pos.2 (Real.sqrt_pos.2 hnw)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hra_pos, abs_of_pos hrw_pos] at habs
      have hsqw : Real.sqrt (d2F Y x₀ (sw.seq n) (sw.seq n)) *
          Real.sqrt (d2F Y x₀ (sw.seq n) (sw.seq n)) = d2F Y x₀ (sw.seq n) (sw.seq n) :=
        Real.mul_self_sqrt hnw.le
      have hmul := mul_le_mul_of_nonneg_left habs
        (show 0 ≤ Real.sqrt (d2F Y x₀ (sa.seq n) (sa.seq n)) * d2F Y x₀ (sw.seq n) (sw.seq n) by
          positivity)
      have hlhs : Real.sqrt (d2F Y x₀ (sa.seq n) (sa.seq n)) * d2F Y x₀ (sw.seq n) (sw.seq n) *
          (ra * (rw_ * (rw_ * |d3F Y x₀ (sa.seq n) (sw.seq n) (sw.seq n)|))) =
          |d3F Y x₀ (sa.seq n) (sw.seq n) (sw.seq n)| := by
        have ha_ne : Real.sqrt (d2F Y x₀ (sa.seq n) (sa.seq n)) ≠ 0 := (Real.sqrt_pos.2 hna).ne'
        dsimp only [ra, rw_]
        calc Real.sqrt (d2F Y x₀ (sa.seq n) (sa.seq n)) * d2F Y x₀ (sw.seq n) (sw.seq n) *
              ((Real.sqrt (d2F Y x₀ (sa.seq n) (sa.seq n)))⁻¹ *
                ((Real.sqrt (d2F Y x₀ (sw.seq n) (sw.seq n)))⁻¹ *
                  ((Real.sqrt (d2F Y x₀ (sw.seq n) (sw.seq n)))⁻¹ *
                    |d3F Y x₀ (sa.seq n) (sw.seq n) (sw.seq n)|)))
            = (Real.sqrt (d2F Y x₀ (sa.seq n) (sa.seq n)) *
                (Real.sqrt (d2F Y x₀ (sa.seq n) (sa.seq n)))⁻¹) *
              (d2F Y x₀ (sw.seq n) (sw.seq n) *
                ((Real.sqrt (d2F Y x₀ (sw.seq n) (sw.seq n)))⁻¹ *
                  (Real.sqrt (d2F Y x₀ (sw.seq n) (sw.seq n)))⁻¹)) *
              |d3F Y x₀ (sa.seq n) (sw.seq n) (sw.seq n)| := by ring
          _ = 1 * (d2F Y x₀ (sw.seq n) (sw.seq n) * (d2F Y x₀ (sw.seq n) (sw.seq n))⁻¹) *
              |d3F Y x₀ (sa.seq n) (sw.seq n) (sw.seq n)| := by
                rw [mul_inv_cancel₀ ha_ne, ← mul_inv, hsqw]
          _ = |d3F Y x₀ (sa.seq n) (sw.seq n) (sw.seq n)| := by
                rw [mul_inv_cancel₀ hnw.ne', one_mul, one_mul]
      rw [hlhs] at hmul
      linarith only [hmul]
    have hlim_rhs : Tendsto (fun n => μ * Real.sqrt (d2F Y x₀ (sa.seq n) (sa.seq n)) *
        d2F Y x₀ (sw.seq n) (sw.seq n)) (𝒰 : Filter ℕ) (𝓝 μ) := by
      have h1 := (Real.continuous_sqrt.tendsto 1).comp hda
      rw [Real.sqrt_one] at h1
      simpa using (h1.const_mul μ).mul hdw
    exact le_of_tendsto_of_tendsto hd3.abs hlim_rhs hbound_n
  have hle0 := slice_kill_from_ultrapower_data hLTU hFU hLumer hxU1 hd1_xU gU hgU2 hgUxU O U
    hU_symm hU2 hUsa hC_H_ppp he1 hx1 hAtt hBound
  linarith only [hμ_pos, hle0]

/-- **Theorem A5.3 corollary:** If a nontrivial isometric involution `h` on a `Λ`-LT space `Y`
(`dim Y ≥ 2`, `Λ ≥ 1`, `h ≠ -1`) has an isometric-to-Hilbert fixed subspace `ker(h - 1)`, then
`Y` itself is isometric to a real Hilbert space. -/
theorem euclidean_of_involution_euclidean_fix [CompleteSpace Y]
    (hdim : 1 < Module.rank ℝ Y) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive Y Λ)
    (h : Y ≃ₗᵢ[ℝ] Y) (hh2 : ∀ y, h (h y) = y) (hh_ne_neg : (h : Y →L[ℝ] Y) ≠ -1)
    (hH : IsIsometricToHilbert ℝ (LinearMap.ker (((h : Y →L[ℝ] Y) - 1) : Y →ₗ[ℝ] Y)))
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u}) :
    IsIsometricToHilbert ℝ Y := by
  let P : Y →L[ℝ] Y := (1 / 2 : ℝ) • ((1 : Y →L[ℝ] Y) + (h : Y →L[ℝ] Y))
  let R := LinearMap.ker (((h : Y →L[ℝ] Y) - 1) : Y →ₗ[ℝ] Y)
  obtain ⟨H, _, _, _, ⟨eH⟩⟩ := hH
  obtain ⟨z, hz⟩ : ∃ z : Y, h z ≠ -z := by
    by_contra hall; push Not at hall
    apply hh_ne_neg; ext y; exact hall y
  have hPz0 : P z ≠ 0 := by
    intro h0
    have : z + h z = 0 := smul_right_injective Y (by norm_num : (1 / 2 : ℝ) ≠ 0) (by simpa [P] using h0)
    exact hz (eq_neg_of_add_eq_zero_right this)
  have hPz_pos : 0 < ‖P z‖ := norm_pos_iff.2 hPz0
  set x₀ : Y := ‖P z‖⁻¹ • P z
  have hx₀ : ‖x₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hPz_pos, inv_mul_cancel₀ hPz_pos.ne']
  have hPz_fix : h (P z) = P z := by
    change h ((1 / 2 : ℝ) • (z + h z)) = (1 / 2 : ℝ) • (z + h z)
    rw [map_smul, map_add, hh2, add_comm]
  have hx₀_fix : h x₀ = x₀ := by
    change h (‖P z‖⁻¹ • P z) = ‖P z‖⁻¹ • P z
    rw [map_smul, hPz_fix]
  have hx₀0 : x₀ ≠ 0 := by intro h0; simp [h0] at hx₀
  have hF := contDiffOn_halfSq hΛ hLT hLTAnalytic
  have hCplus0 : ∀ a b c : Y, d1F Y x₀ a = 0 → d1F Y x₀ b = 0 → d1F Y x₀ c = 0 →
      h a = a → h b = b → h c = c → d3F Y x₀ a b c = 0 := by
    intro a b c _ _ _ ha hb hc
    have hx₀R : x₀ ∈ R := sub_eq_zero.2 hx₀_fix
    have haR : a ∈ R := sub_eq_zero.2 ha
    have hbR : b ∈ R := sub_eq_zero.2 hb
    have hcR : c ∈ R := sub_eq_zero.2 hc
    have hquad : ∀ y : R, halfSq Y y.1 = (1 / 2 : ℝ) * ⟪eH y, eH y⟫_ℝ := fun y => by
      rw [real_inner_self_eq_norm_sq, eH.norm_map]; rfl
    have hsub1 : ∀ y : R, y.1 ≠ 0 →
        HasFDerivAt (fun w : R => halfSq Y w.1) ((d1F Y y.1).comp R.subtypeL) y := fun y hy =>
      (hasFDerivAt_halfSq hF hy).comp y R.subtypeL.hasFDerivAt
    have hq1 : ∀ y : R, HasFDerivAt (fun w : R => (1 / 2 : ℝ) * ⟪eH w, eH w⟫_ℝ)
        ((innerSL ℝ (eH y)).comp (eH : R →L[ℝ] H)) y := fun y => by
      let cL : R →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp (eH : R →L[ℝ] H)
      have h1 := ((cL.hasFDerivAt (x := y)).clm_apply
        ((eH : R →L[ℝ] H).hasFDerivAt (x := y))).const_mul (1 / 2 : ℝ)
      refine h1.congr_fderiv ?_
      ext w
      change (1 / 2 : ℝ) * (⟪eH y, eH w⟫_ℝ + ⟪eH w, eH y⟫_ℝ) = ⟪eH y, eH w⟫_ℝ
      rw [real_inner_comm (eH w) (eH y)]; ring
    have heq1 : ∀ y : R, y.1 ≠ 0 →
        (d1F Y y.1).comp R.subtypeL = (innerSL ℝ (eH y)).comp (eH : R →L[ℝ] H) := fun y hy => by
      have h1 := (hsub1 y hy).congr_of_eventuallyEq
        (Eventually.of_forall fun w => (hquad w).symm)
      exact h1.unique (hq1 y)
    have hlin : ∀ y : R, y.1 ≠ 0 → d1F Y y.1 c = ⟪eH y, eH ⟨c, hcR⟩⟫_ℝ := fun y hy => by
      have := congrArg (fun L : R →L[ℝ] ℝ => L ⟨c, hcR⟩) (heq1 y hy)
      exact this
    let evc : (Y →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ c
    have hsub2 : ∀ y : R, y.1 ≠ 0 →
        HasFDerivAt (fun w : R => d1F Y w.1 c) ((evc.comp (d2F Y y.1)).comp R.subtypeL) y :=
      fun y hy => (evc.hasFDerivAt.comp y.1 (hasFDerivAt_d1F hF hy)).comp y R.subtypeL.hasFDerivAt
    let Lc : R →L[ℝ] ℝ := (innerSL ℝ (eH ⟨c, hcR⟩)).comp (eH : R →L[ℝ] H)
    have heq2 : ∀ y : R, y.1 ≠ 0 → (evc.comp (d2F Y y.1)).comp R.subtypeL = Lc := fun y hy => by
      have hopen : IsOpen {w : R | w.1 ≠ 0} := isOpen_ne.preimage R.subtypeL.continuous
      have hev : (fun w : R => d1F Y w.1 c) =ᶠ[𝓝 y] fun w : R => Lc w := by
        filter_upwards [hopen.mem_nhds hy] with w hw
        rw [hlin w hw]; change ⟪eH w, eH ⟨c, hcR⟩⟫_ℝ = ⟪eH ⟨c, hcR⟩, eH w⟫_ℝ
        exact real_inner_comm _ _
      exact ((hsub2 y hy).congr_of_eventuallyEq hev.symm).unique Lc.hasFDerivAt
    let evbc : (Y →L[ℝ] Y →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ c).comp (ContinuousLinearMap.apply ℝ (Y →L[ℝ] ℝ) b)
    have hsub3 : HasFDerivAt (fun w : R => d2F Y w.1 b c)
        ((evbc.comp (d3F Y x₀)).comp R.subtypeL) ⟨x₀, hx₀R⟩ := by
      have h1 := evbc.hasFDerivAt.comp x₀ (hasFDerivAt_d2F hF hx₀0)
      have h2 := h1.comp (⟨x₀, hx₀R⟩ : R) R.subtypeL.hasFDerivAt
      exact h2
    have hopen : IsOpen {w : R | w.1 ≠ 0} := isOpen_ne.preimage R.subtypeL.continuous
    have hev2 : (fun w : R => d2F Y w.1 b c) =ᶠ[𝓝 ⟨x₀, hx₀R⟩] fun _ => Lc ⟨b, hbR⟩ := by
      filter_upwards [hopen.mem_nhds hx₀0] with w hw
      have := congrArg (fun L : R →L[ℝ] ℝ => L ⟨b, hbR⟩) (heq2 w hw)
      exact this
    have hzero := ((hsub3.congr_of_eventuallyEq hev2.symm).unique (hasFDerivAt_const _ _))
    have := congrArg (fun L : R →L[ℝ] ℝ => L ⟨a, haR⟩) hzero
    exact this
  exact euclidean_of_slice_cubic_zero hdim hΛ hLT h hh2 hx₀ hx₀_fix hCplus0 hUC hLTAnalytic hLumer

/-- **Proposition A1.4(2) (both eigenspaces of a nontrivial involution are infinite-dimensional).**
Proved directly from Proposition A1.3 + Auerbach–Mazur + Theorem A5.3. -/
theorem involution_eigenspaces_infinite [CompleteSpace Y]
    (hdim : 1 < Module.rank ℝ Y) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive Y Λ) (hNonEuc : ¬ IsIsometricToHilbert ℝ Y)
    (g : Y ≃ₗᵢ[ℝ] Y) (hg2 : ∀ y, g (g y) = y)
    (hg_ne_id : g ≠ 1) (hg_ne_neg : (g : Y →L[ℝ] Y) ≠ -1)
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u}) :
    ¬ Module.Finite ℝ (LinearMap.ker (((g : Y →L[ℝ] Y) - 1) : Y →ₗ[ℝ] Y)) ∧
    ¬ Module.Finite ℝ (LinearMap.ker (((g : Y →L[ℝ] Y) + 1) : Y →ₗ[ℝ] Y)) := by
  have half : ∀ (h : Y ≃ₗᵢ[ℝ] Y), (∀ y, h (h y) = y) → (h : Y →L[ℝ] Y) ≠ -1 →
      ¬ Module.Finite ℝ (LinearMap.ker (((h : Y →L[ℝ] Y) - 1) : Y →ₗ[ℝ] Y)) := by
    intro h hh2 hh_ne_neg hfin
    let P : Y →L[ℝ] Y := (1 / 2 : ℝ) • ((1 : Y →L[ℝ] Y) + (h : Y →L[ℝ] Y))
    have hP_comp : P.comp P = P := by
      ext y
      change (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (y + h y) + h ((1 / 2 : ℝ) • (y + h y))) =
        (1 / 2 : ℝ) • (y + h y)
      rw [map_smul, map_add, hh2, ← smul_add, smul_smul]
      have : y + h y + (h y + y) = (2 : ℝ) • (y + h y) := by rw [two_smul]; abel
      rw [this, smul_smul]; congr 1; norm_num
    have hP1 : ‖P‖ ≤ 1 := by
      have hh1 : ‖(h : Y →L[ℝ] Y)‖ ≤ 1 := h.toLinearIsometry.norm_toContinuousLinearMap_le
      have h1 : ‖(1 : Y →L[ℝ] Y) + (h : Y →L[ℝ] Y)‖ ≤ 2 :=
        (norm_add_le _ _).trans (by
          linarith [(show ‖(1 : Y →L[ℝ] Y)‖ ≤ 1 from
            ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Y))])
      calc ‖P‖ = (1 / 2 : ℝ) * ‖(1 : Y →L[ℝ] Y) + (h : Y →L[ℝ] Y)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ (1 / 2 : ℝ) * 2 := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 1 := by norm_num
    have hrange : LinearMap.range (P : Y →ₗ[ℝ] Y) =
        LinearMap.ker (((h : Y →L[ℝ] Y) - 1) : Y →ₗ[ℝ] Y) := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        change h ((1 / 2 : ℝ) • (z + h z)) - (1 / 2 : ℝ) • (z + h z) = 0
        rw [map_smul, map_add, hh2]; abel
      · intro hy
        have hhy : h y = y := sub_eq_zero.1 hy
        refine ⟨y, ?_⟩
        change (1 / 2 : ℝ) • (y + h y) = y
        rw [hhy, ← two_smul ℝ y, smul_smul]; norm_num
    have : Module.Finite ℝ (LinearMap.range (P : Y →ₗ[ℝ] Y)) := hrange ▸ hfin
    have hH : IsIsometricToHilbert ℝ (LinearMap.ker (((h : Y →L[ℝ] Y) - 1) : Y →ₗ[ℝ] Y)) := by
      obtain ⟨H, _, _, _, ⟨eH⟩⟩ := euclidean_of_finiteDim_range hΛ hLT hP_comp hP1 hUC hLumer hBCH hAuerbach
      let eR : LinearMap.ker (((h : Y →L[ℝ] Y) - 1) : Y →ₗ[ℝ] Y) ≃ₗᵢ[ℝ] LinearMap.range (P : Y →ₗ[ℝ] Y) :=
        { toFun := fun v => ⟨v.1, hrange.symm ▸ v.2⟩
          invFun := fun v => ⟨v.1, hrange ▸ v.2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, norm_map' := fun _ => rfl }
      exact ⟨H, inferInstance, inferInstance, inferInstance, ⟨eR.trans eH⟩⟩
    exact hNonEuc (euclidean_of_involution_euclidean_fix hdim hΛ hLT h hh2 hh_ne_neg hH hUC hLTAnalytic hLumer)
  refine ⟨half g hg2 hg_ne_neg, ?_⟩
  let gNeg : Y ≃ₗᵢ[ℝ] Y :=
    { toLinearMap := -(g : Y →ₗ[ℝ] Y)
      invFun := fun y => -(g y)
      left_inv := fun y => by simp [hg2]
      right_inv := fun y => by simp [hg2]
      norm_map' := fun y => by change ‖-g y‖ = ‖y‖; rw [norm_neg, g.norm_map] }
  have hgNeg2 : ∀ y, gNeg (gNeg y) = y := fun y => by change -g (-g y) = y; simp [hg2]
  have hgNeg_ne : (gNeg : Y →L[ℝ] Y) ≠ -1 := by
    intro heq
    apply hg_ne_id
    ext y
    have h := congrArg (fun T : Y →L[ℝ] Y => T y) heq
    change -g y = -y at h
    exact neg_inj.1 h
  have hker : LinearMap.ker (((gNeg : Y →L[ℝ] Y) - 1) : Y →ₗ[ℝ] Y) =
      LinearMap.ker (((g : Y →L[ℝ] Y) + 1) : Y →ₗ[ℝ] Y) := by
    ext y
    change -g y - y = 0 ↔ g y + y = 0
    constructor <;> intro h
    · have : -(g y + y) = 0 := by rw [neg_add, ← sub_eq_add_neg]; exact h
      exact neg_eq_zero.1 this
    · rw [sub_eq_add_neg, ← neg_add, h, neg_zero]
  rw [← hker]
  exact half gNeg hgNeg2 hgNeg_ne

end SliceKillBridge

section SchurAndA32

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Real Schur lemma (via `SpectralProjectionSelfAdjoint`).** A bounded self-adjoint operator `A`
on a nonzero real Hilbert space `H` whose spectral projections all commute with a topologically
irreducible family of bounded operators is a scalar multiple of the identity. -/
theorem schur_scalar_of_irreducible
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Nontrivial H] (A : H →L[ℝ] H) (hAsa : A† = A)
    (hIrred : ∀ P : H →L[ℝ] H, P * P = P → P† = P → (∀ S : H →L[ℝ] H, S * A = A * S → S * P = P * S) →
      P = 0 ∨ P = 1)
    (hSpecProj : SpectralProjectionSelfAdjoint.{u}) :
    ∃ c : ℝ, A = c • (1 : H →L[ℝ] H) := by
  have hcut : ∀ a : ℝ, (∀ v : H, ⟪A v, v⟫_ℝ ≤ a * ‖v‖ ^ 2) ∨ (∀ v : H, a * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) := by
    intro a
    obtain ⟨P, hP2, hPsa, hPcomm, hPle, hPge⟩ := hSpecProj ℝ H A hAsa a
    rcases hIrred P hP2 hPsa hPcomm with rfl | rfl
    · right; intro v; simpa using hPge v
    · left; intro v; simpa using hPle v
  let S : Set ℝ := {a : ℝ | ∀ v : H, ⟪A v, v⟫_ℝ ≤ a * ‖v‖ ^ 2}
  have hSne : S.Nonempty := ⟨‖A‖, fun v => by
    calc ⟪A v, v⟫_ℝ ≤ ‖⟪A v, v⟫_ℝ‖ := le_abs_self _
      _ ≤ ‖A v‖ * ‖v‖ := abs_real_inner_le_norm (A v) v
      _ ≤ (‖A‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg v)
      _ = ‖A‖ * ‖v‖ ^ 2 := by ring⟩
  have hSbdd : BddBelow S := by
    refine ⟨-‖A‖, fun a ha => ?_⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
    have hlow : -‖A‖ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ := by
      have habs : |⟪A v, v⟫_ℝ| ≤ ‖A‖ * ‖v‖ ^ 2 := by
        calc |⟪A v, v⟫_ℝ| ≤ ‖A v‖ * ‖v‖ := abs_real_inner_le_norm (A v) v
          _ ≤ (‖A‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg v)
          _ = ‖A‖ * ‖v‖ ^ 2 := by ring
      linarith [(abs_le.1 habs).1]
    nlinarith [ha v]
  set c : ℝ := sInf S
  have hquad : ∀ v : H, ⟪A v, v⟫_ℝ = c * ‖v‖ ^ 2 := by
    intro v
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨a, haS, halta⟩ := exists_lt_of_csInf_lt hSne (show c < c + ε / (‖v‖ ^ 2 + 1) from
        lt_add_of_pos_right c (by positivity))
      have h1 : ⟪A v, v⟫_ℝ ≤ a * ‖v‖ ^ 2 := haS v
      have h2 : (a - c) * ‖v‖ ^ 2 ≤ ε := by
        have hlt : a - c < ε / (‖v‖ ^ 2 + 1) := by linarith
        have hmul := mul_le_mul_of_nonneg_right hlt.le (sq_nonneg ‖v‖)
        have hdiv : ε / (‖v‖ ^ 2 + 1) * ‖v‖ ^ 2 ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        linarith
      nlinarith
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      set δ : ℝ := ε / (‖v‖ ^ 2 + 1)
      have hδ : 0 < δ := by positivity
      have hnotS : c - δ ∉ S := fun hmem => by linarith [csInf_le hSbdd hmem]
      rcases hcut (c - δ) with hle | hge
      · exact absurd hle hnotS
      · have h1 := hge v
        have h2 : δ * ‖v‖ ^ 2 ≤ ε := by
          dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        nlinarith
  refine ⟨c, ?_⟩
  ext u; apply ext_inner_right ℝ; intro w
  have hpol : ∀ x y : H, ⟪(A - c • 1) x, y⟫_ℝ = 0 := by
    intro x y
    have h0 : ∀ z : H, ⟪(A - c • 1) z, z⟫_ℝ = 0 := fun z => by
      simp [inner_sub_left, inner_smul_left, hquad z]
    have hsa : (A - c • 1)† = A - c • 1 := by
      simp [hAsa, ContinuousLinearMap.adjoint_one]
    have hsym : ⟪(A - c • 1) y, x⟫_ℝ = ⟪(A - c • 1) x, y⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hsa, real_inner_comm]
    have h1 := h0 (x + y)
    simp only [map_add, inner_add_left, inner_add_right, h0 x, h0 y, hsym] at h1
    linarith
  have := hpol u w
  change ⟪A u - c • u, w⟫_ℝ = 0 at this
  rw [inner_sub_left, real_inner_smul_left] at this
  change ⟪A u, w⟫_ℝ = ⟪c • u, w⟫_ℝ
  rw [real_inner_smul_left]
  linarith

/-- **Proposition A3.2 (pure `C²` irreducible normal unitarization).** If a normal subgroup
`L ≤ G₀(Z(Y))` acts topologically irreducibly on a complete `Λ`-LT space `Y` (`dim Y ≥ 2`) and
preserves `D²F(x₀)` at one unit vector `x₀`, then `Y` is isometric to a Hilbert space. -/
theorem euclidean_of_irreducible_orthogonal_normal [CompleteSpace Y]
    (hdim : 1 < Module.rank ℝ Y) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hLT : IsLipschitzTransitive Y Λ)
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (L : Subgroup (Y ≃ₗᵢ[ℝ] Y))
    (hL_norm : ∀ T ∈ expGroup (ZSet Y) (fun _ h => h), ∀ U ∈ L, T⁻¹ * U * T ∈ L)
    (hL_irred : ∀ W : Submodule ℝ Y, IsClosed (W : Set Y) → W ≠ ⊥ →
      (∀ U ∈ L, ∀ w ∈ W, U w ∈ W) → W = ⊤)
    {x₀ : Y} (hx₀ : ‖x₀‖ = 1)
    (hL_orth : ∀ U ∈ L, ∀ a b : Y, d2F Y x₀ (U a) (U b) = d2F Y x₀ a b) :
    IsIsometricToHilbert ℝ Y := by
  have : UniformConvexSpace Y := uniformConvexSpace_of_lt hΛ hLT hUC
  have hF : ContDiffOn ℝ ⊤ (halfSq Y) {y : Y | y ≠ 0} := contDiffOn_halfSq hΛ hLT hLTAnalytic
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  have : Nontrivial Y := ⟨⟨x₀, 0, hx₀0⟩⟩
  obtain ⟨O⟩ := exists_oscData hΛ hLT hF hx₀
  have : Nontrivial O.HE := ⟨⟨O.eX x₀, 0, fun h => hx₀0 (O.eX.injective (by simpa using h))⟩⟩
  have hG₀_trans := expGroup_transitive hdim (isUniformlySmooth_of_lt hLT) hΛ
    (isNormClosedLieSubalgebra_ZSet hLumer) (fun _ h => h)
    (isUniformInfTransitive_ZSet_of_lt hLT hLumer) hBCH
  -- Step 1: For every `y ≠ 0`, `L` preserves `d2F Y y`, so Schur gives `d2F Y y = c(y) • d2F Y x₀`.
  have hd2_scalar : ∀ y : Y, y ≠ 0 → ∃ c : ℝ, ∀ a b : Y, d2F Y y a b = c * d2F Y x₀ a b := by
    intro y hy
    have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy
    set u : Y := ‖y‖⁻¹ • y
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos, inv_mul_cancel₀ hypos.ne']
    have hyu : y = ‖y‖ • u := by rw [smul_smul, mul_inv_cancel₀ hypos.ne', one_smul]
    obtain ⟨T, hTG, hTx⟩ := hG₀_trans x₀ u hx₀ hu
    have hL_y : ∀ U ∈ L, ∀ a b : Y, d2F Y y (U a) (U b) = d2F Y y a b := by
      intro U hUL a b
      rw [hyu, d2F_smul hF hypos (by intro h; simp [h] at hu),
        d2F_smul hF hypos (by intro h; simp [h] at hu), ← hTx]
      have h1 := d2F_iso hF T hx₀0 (T.symm (U a)) (T.symm (U b))
      have h2 := d2F_iso hF T hx₀0 (T.symm a) (T.symm b)
      simp only [T.apply_symm_apply] at h1 h2
      rw [h1, h2]
      have hconj := hL_orth (T⁻¹ * U * T) (hL_norm T hTG U hUL) (T.symm a) (T.symm b)
      simpa using hconj
    -- Represent `d2F Y y` as a self-adjoint operator `Ay` on `O.HE`.
    let φ : O.HE → O.HE →L[ℝ] ℝ := fun p =>
      (d2F Y y (O.eX.symm p)).comp O.eX.symm.toContinuousLinearMap
    let Ay : O.HE →L[ℝ] O.HE :=
      LinearMap.mkContinuous
        { toFun := fun p => (InnerProductSpace.toDual ℝ O.HE).symm (φ p)
          map_add' := fun p₁ p₂ => by
            apply (InnerProductSpace.toDual ℝ O.HE).injective
            simp only [map_add, LinearIsometryEquiv.apply_symm_apply]
            ext q; simp [φ, map_add]
          map_smul' := fun r p => by
            apply (InnerProductSpace.toDual ℝ O.HE).injective
            simp only [map_smul, LinearIsometryEquiv.apply_symm_apply]
            ext q; simp [φ, map_smul] }
        (‖d2F Y y‖ * ‖O.eX.symm.toContinuousLinearMap‖ ^ 2) fun p => by
          change ‖(InnerProductSpace.toDual ℝ O.HE).symm (φ p)‖ ≤ _
          rw [(InnerProductSpace.toDual ℝ O.HE).symm.norm_map]
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
          change ‖d2F Y y (O.eX.symm p) (O.eX.symm q)‖ ≤ _
          calc ‖d2F Y y (O.eX.symm p) (O.eX.symm q)‖
              ≤ ‖d2F Y y (O.eX.symm p)‖ * ‖O.eX.symm q‖ := (d2F Y y _).le_opNorm _
            _ ≤ ‖d2F Y y‖ * ‖O.eX.symm p‖ * ‖O.eX.symm q‖ :=
                mul_le_mul_of_nonneg_right ((d2F Y y).le_opNorm _) (norm_nonneg _)
            _ ≤ ‖d2F Y y‖ * (‖O.eX.symm.toContinuousLinearMap‖ * ‖p‖) *
                  (‖O.eX.symm.toContinuousLinearMap‖ * ‖q‖) := by
                gcongr
                · exact O.eX.symm.toContinuousLinearMap.le_opNorm p
                · exact O.eX.symm.toContinuousLinearMap.le_opNorm q
            _ = ‖d2F Y y‖ * ‖O.eX.symm.toContinuousLinearMap‖ ^ 2 * ‖p‖ * ‖q‖ := by ring
    have hAy_inner : ∀ p q : O.HE, ⟪Ay p, q⟫_ℝ = d2F Y y (O.eX.symm p) (O.eX.symm q) := fun p q => by
      change (InnerProductSpace.toDual ℝ O.HE) ((InnerProductSpace.toDual ℝ O.HE).symm (φ p)) q = _
      rw [LinearIsometryEquiv.apply_symm_apply]; rfl
    have hAy_sa : Ay† = Ay := by
      ext p; apply ext_inner_right ℝ; intro q
      rw [ContinuousLinearMap.adjoint_inner_left, hAy_inner, real_inner_comm, hAy_inner,
        d2F_symm hF hy]
    have hIrred : ∀ P : O.HE →L[ℝ] O.HE, P * P = P → P† = P →
        (∀ S : O.HE →L[ℝ] O.HE, S * Ay = Ay * S → S * P = P * S) → P = 0 ∨ P = 1 := by
      intro P hP2 _ hPcomm
      let W : Submodule ℝ Y := (LinearMap.range (P : O.HE →ₗ[ℝ] O.HE)).comap O.eX.toLinearMap
      have hW_closed : IsClosed (W : Set Y) :=
        (isClosed_range_proj hP2).preimage O.eX.continuous
      have hW_inv : ∀ U ∈ L, ∀ w ∈ W, U w ∈ W := by
        intro U hUL w hw
        let UH : O.HE →L[ℝ] O.HE :=
          O.eX.toContinuousLinearMap.comp ((U : Y →L[ℝ] Y).comp O.eX.symm.toContinuousLinearMap)
        have hUH_comm : UH * Ay = Ay * UH := by
          ext p; apply ext_inner_right ℝ; intro q
          have h1 : ⟪UH (Ay p), q⟫_ℝ = ⟪Ay p, O.eX (U.symm (O.eX.symm q))⟫_ℝ := by
            change ⟪O.eX (U (O.eX.symm (Ay p))), q⟫_ℝ = _
            conv_lhs => rw [← O.eX.apply_symm_apply q, O.inner_eX]
            conv_rhs => rw [← O.eX.apply_symm_apply (Ay p), O.inner_eX]
            have h := hL_orth U hUL (O.eX.symm (Ay p)) (U.symm (O.eX.symm q))
            simpa using h
          change ⟪UH (Ay p), q⟫_ℝ = ⟪Ay (UH p), q⟫_ℝ
          rw [h1, hAy_inner, hAy_inner, O.eX.symm_apply_apply]
          have hUHp : O.eX.symm (UH p) = U (O.eX.symm p) :=
            O.eX.symm_apply_apply (U (O.eX.symm p))
          rw [hUHp]
          have h := hL_y U hUL (O.eX.symm p) (U.symm (O.eX.symm q))
          rw [← h, LinearIsometryEquiv.apply_symm_apply]
        have hPU := hPcomm UH hUH_comm
        obtain ⟨q, hq⟩ := hw
        refine ⟨UH q, ?_⟩
        have h := congrArg (fun T : O.HE →L[ℝ] O.HE => T q) hPU
        have h' : P (UH q) = UH (P q) := h.symm
        have hq' : P q = O.eX w := hq
        change P (UH q) = O.eX (U w)
        rw [h', hq']
        change O.eX (U (O.eX.symm (O.eX w))) = O.eX (U w)
        rw [O.eX.symm_apply_apply]
      by_cases hWbot : W = ⊥
      · left
        ext p
        have hp : P p ∈ LinearMap.range (P : O.HE →ₗ[ℝ] O.HE) := ⟨p, rfl⟩
        have hmem : O.eX.symm (P p) ∈ W := by
          change O.eX (O.eX.symm (P p)) ∈ LinearMap.range (P : O.HE →ₗ[ℝ] O.HE)
          rwa [O.eX.apply_symm_apply]
        rw [hWbot, Submodule.mem_bot] at hmem
        have : P p = 0 := by rw [← O.eX.apply_symm_apply (P p), hmem, map_zero]
        exact this
      · right
        have hWtop : W = ⊤ := hL_irred W hW_closed hWbot hW_inv
        ext p
        have hmem : O.eX.symm p ∈ W := by rw [hWtop]; trivial
        have hp : p ∈ LinearMap.range (P : O.HE →ₗ[ℝ] O.HE) := by
          simpa [W] using hmem
        exact proj_apply_of_mem_range hP2 hp
    obtain ⟨c, hc⟩ := schur_scalar_of_irreducible Ay hAy_sa hIrred hSpecProj
    refine ⟨c, fun a b => ?_⟩
    have h := hAy_inner (O.eX a) (O.eX b)
    rw [hc, O.eX.symm_apply_apply, O.eX.symm_apply_apply, smul_apply,
      one_apply_eq_self, inner_smul_left, RCLike.conj_to_real, O.inner_eX] at h
    exact h.symm
  -- Step 2: `f(y) = halfSq Y y / ((1/2) d2F Y x₀ y y)` has zero derivative on connected `Y \ {0}`.
  have hd2_pos : ∀ y : Y, y ≠ 0 → 0 < d2F Y x₀ y y := fun y hy => by
    rw [← O.inner_eX, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.2 fun h => hy (O.eX.injective (by simpa using h)))
  let Q : Y → ℝ := fun y => (1 / 2 : ℝ) * d2F Y x₀ y y
  let f : Y → ℝ := fun y => halfSq Y y / Q y
  have hf_deriv : ∀ y : Y, y ≠ 0 → HasFDerivAt f (0 : Y →L[ℝ] ℝ) y := by
    intro y hy
    obtain ⟨c, hc⟩ := hd2_scalar y hy
    have hQy_ne : Q y ≠ 0 := by
      have := hd2_pos y hy; dsimp [Q]; positivity
    have hF_y : halfSq Y y = c * Q y := by
      have h1 : d1F Y y y = ‖y‖ ^ 2 := by
        obtain ⟨J, hJ, -⟩ := lt_exists_J hLT
        rw [d1F_eq_norm_smul_J hLT hJ hy]
        have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy
        set u : Y := ‖y‖⁻¹ • y
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos, inv_mul_cancel₀ hypos.ne']
        have hyu : y = ‖y‖ • u := by rw [smul_smul, mul_inv_cancel₀ hypos.ne', one_smul]
        have hJy : J u y = ‖y‖ := by
          conv_lhs => rw [hyu]
          rw [map_smul, (hJ u hu).2, smul_eq_mul, mul_one]
        change ‖y‖ * J u y = ‖y‖ ^ 2
        rw [hJy, sq]
      have h2 : d2F Y y y y = d1F Y y y := d2F_self_left hF hy y
      have h3 := hc y y
      dsimp [halfSq, Q]; linarith
    have hdF : HasFDerivAt (halfSq Y) (d1F Y y) y := hasFDerivAt_halfSq hF hy
    have hdQ : HasFDerivAt Q (d2F Y x₀ y) y := by
      have h2 := ((d2F Y x₀).hasFDerivAt (x := y)).clm_apply (hasFDerivAt_id y)
      refine (h2.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext a
      simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
        d2F_symm hF hx₀0 a y, id_eq]
      ring
    have hdiv : HasFDerivAt f
        (halfSq Y y • ((ContinuousLinearMap.toSpanSingleton ℝ (-(Q y ^ 2)⁻¹)).comp (d2F Y x₀ y)) +
          (Q y)⁻¹ • d1F Y y) y := by
      have hf_eq : f = fun z => halfSq Y z * (Q z)⁻¹ := funext fun z => div_eq_mul_inv _ _
      rw [hf_eq]
      exact hdF.mul ((hasFDerivAt_inv hQy_ne).comp y hdQ)
    refine hdiv.congr_fderiv ?_
    ext a
    simp only [zero_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [hF_y, ← d2F_self_left hF hy a, hc y a]
    field_simp [hQy_ne]
    ring
  have hconn : IsPreconnected ({y : Y | y ≠ 0}) := by
    convert (isConnected_compl_singleton_of_one_lt_rank hdim (0 : Y)).isPreconnected using 1
    ext z; simp
  have hfx₀ : f x₀ = 1 := by
    obtain ⟨J, hJ, -⟩ := lt_exists_J hLT
    have hd1 : d1F Y x₀ x₀ = 1 := by
      rw [d1F_eq_norm_smul_J hLT hJ hx₀0, hx₀, inv_one, one_smul, one_smul]; exact (hJ x₀ hx₀).2
    have hd2 : d2F Y x₀ x₀ x₀ = 1 := by rw [d2F_self_left hF hx₀0, hd1]
    simp [f, halfSq, Q, hx₀, hd2]
  have hf_one : ∀ y : Y, y ≠ 0 → f y = 1 := fun y hy => by
    rw [← hfx₀]
    exact isOpen_ne.is_const_of_fderiv_eq_zero hconn
      (fun z hz => (hf_deriv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hf_deriv z hz).fderiv) hy hx₀0
  have hnorm_sq : ∀ y : Y, ‖y‖ * ‖y‖ = d2F Y x₀ y y := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp
    · have h1 := hf_one y hy
      have hQy_ne : Q y ≠ 0 := by have := hd2_pos y hy; dsimp [Q]; positivity
      have h2 : halfSq Y y = Q y := (div_eq_one_iff_eq hQy_ne).1 h1
      dsimp [halfSq, Q] at h2
      rw [← sq]; linarith
  have hpar : ∀ a b : Y,
      ‖a + b‖ * ‖a + b‖ + ‖a - b‖ * ‖a - b‖ = 2 * (‖a‖ * ‖a‖ + ‖b‖ * ‖b‖) := by
    intro a b
    rw [hnorm_sq, hnorm_sq, hnorm_sq, hnorm_sq]
    simp only [map_add, map_sub, add_apply, sub_apply]
    ring
  let inst : InnerProductSpace ℝ Y := InnerProductSpace.ofNorm ℝ hpar
  exact ⟨Y, inferInstance, inst, inferInstance, ⟨LinearIsometryEquiv.refl ℝ Y⟩⟩

end SchurAndA32

end MicrotransitiveBanachSpacesAreHilbert.Problem15

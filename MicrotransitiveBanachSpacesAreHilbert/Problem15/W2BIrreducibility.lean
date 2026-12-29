/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Module.RieszLemma
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BExpGroupAndProj

/-!
# Subgroup-Generalized `G₀`-Irreducibility Dichotomy (Proposition A1.6)

This module proves Proposition A1.6 of Part II and defines the interface
`BoundedBelowDimStatement` for Part I Lemma 6 / Proposition A1.5(1):

* `lieSubmodule`: the `Submodule ℝ (E →L[ℝ] E)` underlying a norm-closed Lie subalgebra `g`.
* `BoundedBelowDimStatement`: interface for Proposition A1.5(1) (a nonzero norm-closed Lie
  subalgebra of skew-Hermitian operators on a real Banach space has dimension `1` or `3`,
  with an `su(2)` basis in dimension `3`, if some fixed `c > 0` satisfies
  `c ‖S‖ ‖y‖ ≤ ‖S y‖` for every operator `S` in the algebra and every vector `y`).
* `leaf g hg_skew x`: the closed linear span of the `expGroup g` orbit of `x`.
* `leaf_eq_of_mem_nonzero` (A1.6(1a)). Assume throughout A1.6 that `E` is a real Banach space
  with `dim E > 1` and a
  microtransitive isometry subgroup normalizes the nonzero closed Lie subalgebra `g` of
  skew-Hermitian operators. Punctured leaves partition `E` minus zero. Distinct closed linear
  leaves through nonzero points meet only at zero and have dimension `≥ 2`.
* `bounded_below_of_proper_leaf` (A1.6(1b)): a proper leaf through a unit vector gives
  a constant `c > 0` with `c ‖S‖ ‖y‖ ≤ ‖S y‖` for all `S ∈ g` and `y ∈ E`.
* `dim_one_or_three_of_proper_leaf` (A1.6(1c)) and `irreducible_of_dim_not_one_three` (A1.6(2)):
  consuming `BoundedBelowDimStatement`, if `dim g ∉ {1, 3}` (in particular `dim g ≥ 4`), then
  `expGroup g` acts topologically irreducibly on `E`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology

universe u

section BoundedBelowInterface

/-- Underlying real subspace of a norm-closed real Lie subalgebra `g ⊆ L(E)`. -/
def lieSubmodule {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Set (E →L[ℝ] E)) (hg : IsNormClosedLieSubalgebra g) : Submodule ℝ (E →L[ℝ] E) where
  carrier := g
  zero_mem' := hg.2.1
  add_mem' := fun ha hb => hg.2.2.1 _ ha _ hb
  smul_mem' := fun c _ ha => hg.2.2.2.1 c _ ha

/-- Interface for Proposition A1.5(1) / Part I Lemma 6: any nonzero norm-closed Lie subalgebra
`g ⊆ Z(E)` bounded below (`c ‖S‖ ‖y‖ ≤ ‖S y‖` for some fixed `c > 0` and all `S ∈ g`, `y ∈ E`)
is finite-dimensional of dimension `1` or `3`,
and in dimension `3` is spanned by an `su(2)` triple `[e₁, e₂] = e₃` cyclically. -/
def BoundedBelowDimStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : Set (E →L[ℝ] E)) (hg_lie : IsNormClosedLieSubalgebra g),
    (∀ S ∈ g, IsExpSkewHermitian S) →
    (∃ S ∈ g, S ≠ 0) →
    (∃ c : ℝ, 0 < c ∧ ∀ S ∈ g, ∀ y : E, c * ‖S‖ * ‖y‖ ≤ ‖S y‖) →
    Module.Finite ℝ (lieSubmodule g hg_lie) ∧
      (Module.finrank ℝ (lieSubmodule g hg_lie) = 1 ∨
        (Module.finrank ℝ (lieSubmodule g hg_lie) = 3 ∧
          ∃ e₁ e₂ e₃ : E →L[ℝ] E,
            e₁ ∈ g ∧ e₂ ∈ g ∧ e₃ ∈ g ∧
            LinearIndependent ℝ ![e₁, e₂, e₃] ∧
            opBracket e₁ e₂ = e₃ ∧ opBracket e₂ e₃ = e₁ ∧ opBracket e₃ e₁ = e₂))

end BoundedBelowInterface

section Leaves

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Closed orbit leaf `E_x = closure (span (expGroup g · x))`. -/
def leaf (g : Set (E →L[ℝ] E)) (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S) (x : E) :
    Submodule ℝ E :=
  (Submodule.span ℝ {y : E | ∃ T ∈ expGroup g hg_skew, T x = y}).topologicalClosure

theorem isClosed_leaf (g : Set (E →L[ℝ] E)) (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S) (x : E) :
    IsClosed (leaf g hg_skew x : Set E) :=
  Submodule.isClosed_topologicalClosure _

theorem mem_leaf_self (g : Set (E →L[ℝ] E)) (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S) (x : E) :
    x ∈ leaf g hg_skew x :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, (expGroup g hg_skew).one_mem, rfl⟩)

theorem leaf_invariant_expGroup {g : Set (E →L[ℝ] E)}
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S) {x : E}
    {T : E ≃ₗᵢ[ℝ] E} (hT : T ∈ expGroup g hg_skew) {y : E} (hy : y ∈ leaf g hg_skew x) :
    T y ∈ leaf g hg_skew x := by
  have hle : leaf g hg_skew x ≤ (leaf g hg_skew x).comap T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ ((isClosed_leaf g hg_skew x).preimage T.continuous)
    rw [Submodule.span_le]
    rintro _ ⟨U, hU, rfl⟩
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨T * U, (expGroup g hg_skew).mul_mem hT hU, rfl⟩)
  exact hle hy

theorem leaf_le_of_mem {g : Set (E →L[ℝ] E)} (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    {x y : E} (hy : y ∈ leaf g hg_skew x) : leaf g hg_skew y ≤ leaf g hg_skew x := by
  refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_leaf g hg_skew x)
  rw [Submodule.span_le]
  rintro _ ⟨T, hT, rfl⟩
  exact leaf_invariant_expGroup hg_skew hT hy

theorem leaf_smul {g : Set (E →L[ℝ] E)} (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    {c : ℝ} (hc : c ≠ 0) (x : E) : leaf g hg_skew (c • x) = leaf g hg_skew x := by
  apply le_antisymm
  · exact leaf_le_of_mem hg_skew ((leaf g hg_skew x).smul_mem c (mem_leaf_self g hg_skew x))
  · have hx : x = c⁻¹ • (c • x) := (inv_smul_smul₀ hc x).symm
    conv_lhs => rw [hx]
    exact leaf_le_of_mem hg_skew
      ((leaf g hg_skew (c • x)).smul_mem c⁻¹ (mem_leaf_self g hg_skew (c • x)))

/-- Every closed leaf is `g`-invariant (by differentiating `t ↦ exp(t S) y` at `0`). -/
theorem leaf_invariant_skew {g : Set (E →L[ℝ] E)}
    (hg_lie : IsNormClosedLieSubalgebra g) (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    {x : E} {S : E →L[ℝ] E} (hS : S ∈ g) {y : E} (hy : y ∈ leaf g hg_skew x) :
    S y ∈ leaf g hg_skew x := by
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • S) y) (S y) 0 :=
    (ContinuousLinearMap.apply ℝ E y).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_zero S)
  have hslope : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1))⁻¹ : ℝ) •
      (NormedSpace.exp ((1 / ((n : ℝ) + 1)) • S) y - y)) atTop (𝓝 (S y)) := by
    have h1 := hd.tendsto_slope_zero_right
    have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n => Set.mem_Ioi.2 (by positivity))
    have hcomp := h1.comp ht
    simpa only [Function.comp_def, slope_def_module, zero_add, sub_zero, zero_smul,
      NormedSpace.exp_zero, one_apply_eq_self] using hcomp
  refine (isClosed_leaf g hg_skew x).mem_of_tendsto hslope (Eventually.of_forall fun n => ?_)
  have htS : (1 / ((n : ℝ) + 1)) • S ∈ g := hg_lie.2.2.2.1 _ S hS
  have hmem := leaf_invariant_expGroup hg_skew (expIso_mem_expGroup hg_skew htS) hy
  exact (leaf g hg_skew x).smul_mem _ ((leaf g hg_skew x).sub_mem hmem hy)

/-- If `T : E ≃ₗᵢ[ℝ] E` normalizes `g`, then `T` conjugates `expGroup g` into itself and maps
`leaf x` onto `leaf (T x)`. -/
theorem conj_mem_expGroup {g : Set (E →L[ℝ] E)} (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (T : E ≃ₗᵢ[ℝ] E)
    (hT : ∀ S ∈ g, (T : E →L[ℝ] E) * S * (T.symm : E →L[ℝ] E) ∈ g)
    {U : E ≃ₗᵢ[ℝ] E} (hU : U ∈ expGroup g hg_skew) :
    T * U * T⁻¹ ∈ expGroup g hg_skew := by
  induction hU using Subgroup.closure_induction with
  | mem U hU =>
    rcases hU with ⟨S, hS, rfl⟩
    have hS' : (T : E →L[ℝ] E) * S * (T.symm : E →L[ℝ] E) ∈ g := hT S hS
    have heq : T * expIso (hg_skew S hS) * T⁻¹ = expIso (hg_skew _ hS') := by
      ext y
      have hUV : (T : E →L[ℝ] E) * (T.symm : E →L[ℝ] E) = 1 := by
        ext z; exact T.apply_symm_apply z
      have hVU : (T.symm : E →L[ℝ] E) * (T : E →L[ℝ] E) = 1 := by
        ext z; exact T.symm_apply_apply z
      change T (NormedSpace.exp S (T.symm y)) =
        NormedSpace.exp ((T : E →L[ℝ] E) * S * (T.symm : E →L[ℝ] E)) y
      rw [exp_conj_clm (T : E →L[ℝ] E) (T.symm : E →L[ℝ] E) S hUV hVU]
      rfl
    rw [heq]
    exact expIso_mem_expGroup hg_skew hS'
  | one => simp [(expGroup g hg_skew).one_mem]
  | mul U₁ U₂ _ _ ih₁ ih₂ =>
    have : T * (U₁ * U₂) * T⁻¹ = (T * U₁ * T⁻¹) * (T * U₂ * T⁻¹) := by group
    rw [this]; exact (expGroup g hg_skew).mul_mem ih₁ ih₂
  | inv U _ ih =>
    have : T * U⁻¹ * T⁻¹ = (T * U * T⁻¹)⁻¹ := by group
    rw [this]; exact (expGroup g hg_skew).inv_mem ih

theorem leaf_map_eq {g : Set (E →L[ℝ] E)} (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)}
    (hg_norm : ∀ T ∈ G, ∀ S ∈ g, (T : E →L[ℝ] E) * S * (T.symm : E →L[ℝ] E) ∈ g)
    {T : E ≃ₗᵢ[ℝ] E} (hT : T ∈ G) (x : E) :
    (leaf g hg_skew x).map T.toLinearMap = leaf g hg_skew (T x) := by
  have hTinv : T⁻¹ ∈ G := G.inv_mem hT
  have hle : ∀ (U : E ≃ₗᵢ[ℝ] E), U ∈ G → ∀ z : E,
      (leaf g hg_skew z).map U.toLinearMap ≤ leaf g hg_skew (U z) := by
    intro U hU z
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.topologicalClosure_minimal _ ?_
      ((isClosed_leaf g hg_skew (U z)).preimage U.continuous)
    rw [Submodule.span_le]
    rintro _ ⟨V, hV, rfl⟩
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
    refine ⟨U * V * U⁻¹, conj_mem_expGroup hg_skew U (hg_norm U hU) hV, ?_⟩
    change U (V (U.symm (U z))) = U (V z)
    rw [U.symm_apply_apply]
  apply le_antisymm (hle T hT x)
  intro y hy
  have h1 := hle T⁻¹ hTinv (T x)
  have hTx : T⁻¹ (T x) = x := T.symm_apply_apply x
  rw [hTx] at h1
  have hmem : T.symm y ∈ leaf g hg_skew x := h1 ⟨y, hy, rfl⟩
  exact ⟨T.symm y, hmem, T.apply_symm_apply y⟩

omit [CompleteSpace E] in
/-- Neumann series invariance: if a linear isometry `T` with `‖T - 1‖ < 1` maps a closed
subspace `F` into itself, then `T⁻¹` also maps `F` into itself. -/
theorem symm_mem_of_map_le_of_norm_sub_lt_one {F : Submodule ℝ E}
    (hFc : IsClosed (F : Set E)) {T : E ≃ₗᵢ[ℝ] E}
    (hTn : ‖(T : E →L[ℝ] E) - 1‖ < 1) (hTF : ∀ y ∈ F, T y ∈ F) {y : E} (hy : y ∈ F) :
    T.symm y ∈ F := by
  let A : E →L[ℝ] E := 1 - (T : E →L[ℝ] E)
  have hAn : ‖A‖ < 1 := by
    have : A = -((T : E →L[ℝ] E) - 1) := by ext z; simp [A]
    rw [this, norm_neg]; exact hTn
  have hAF : ∀ z ∈ F, A z ∈ F := fun z hz => F.sub_mem hz (hTF z hz)
  have hApow : ∀ k : ℕ, ∀ z ∈ F, (A ^ k) z ∈ F := by
    intro k
    induction k with
    | zero => intro z hz; exact hz
    | succ k ih =>
      intro z hz
      rw [pow_succ']
      exact hAF _ (ih z hz)
  let s : ℕ → E := fun N => ∑ k ∈ Finset.range N, (A ^ k) y
  have hsF : ∀ N, s N ∈ F := fun N => F.sum_mem fun k _ => hApow k y hy
  have hTs : ∀ N, T (s N) = y - (A ^ N) y := by
    intro N
    have hT_eq : (T : E →L[ℝ] E) = 1 - A := by ext z; simp [A]
    change (T : E →L[ℝ] E) (s N) = y - (A ^ N) y
    rw [hT_eq]
    induction N with
    | zero => simp [s]
    | succ N ih =>
      simp only [s, Finset.sum_range_succ, map_add] at ih ⊢
      rw [ih]
      change y - (A ^ N) y + ((A ^ N) y - A ((A ^ N) y)) = y - (A ^ (N + 1)) y
      rw [pow_succ']
      abel
  have hAn0 : Tendsto (fun N : ℕ => (A ^ N) y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim0 : Tendsto (fun N : ℕ => ‖A‖ ^ N * ‖y‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) hAn).mul_const ‖y‖
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hlim0
    refine ((A ^ N).le_opNorm y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y))
    cases N with
    | zero =>
        rw [pow_zero]
        exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
    | succ m => exact norm_pow_le' A (Nat.succ_pos m)
  have hlim : Tendsto s atTop (𝓝 (T.symm y)) := by
    have hTlim : Tendsto (fun N => T (s N)) atTop (𝓝 y) := by
      have : (fun N => T (s N)) = fun N => y - (A ^ N) y := funext hTs
      rw [this]
      simpa using tendsto_const_nhds.sub hAn0
    simpa [Function.comp_def, T.symm_apply_apply] using (T.symm.continuous.tendsto y).comp hTlim
  exact hFc.mem_of_tendsto hlim (Eventually.of_forall hsF)

/-- Every leaf of a nonzero `g`-orbit has dimension `≥ 2`. -/
theorem leaf_rank_gt_one {g : Set (E →L[ℝ] E)}
    (hg_lie : IsNormClosedLieSubalgebra g) (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    {x : E} (hx : x ≠ 0) {S : E →L[ℝ] E} (hS : S ∈ g) (hSx : S x ≠ 0) :
    1 < Module.rank ℝ (leaf g hg_skew x) := by
  have hx_mem : x ∈ leaf g hg_skew x := mem_leaf_self g hg_skew x
  have hSx_mem : S x ∈ leaf g hg_skew x := leaf_invariant_skew hg_lie hg_skew hS hx_mem
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u : E := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos, inv_mul_cancel₀ hxpos.ne']
  obtain ⟨f, hf1, hfu⟩ := exists_dual_vector ℝ u (by rw [hu]; norm_num)
  have hfu1 : f u = 1 := by rw [hfu, hu]; rfl
  have hfSu : f (S u) = 0 := exp_skew_state_zero (hg_skew S hS) hu hf1.le hfu1
  have hfx : f x = ‖x‖ := by
    have hx' : x = ‖x‖ • u := by rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    conv_lhs => rw [hx']
    rw [map_smul, hfu1, smul_eq_mul, mul_one]
  have hfSx : f (S x) = 0 := by
    have hx' : x = ‖x‖ • u := by rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    conv_lhs => rw [hx']
    rw [map_smul, map_smul, hfSu, smul_zero]
  let v₁ : leaf g hg_skew x := ⟨x, hx_mem⟩
  let v₂ : leaf g hg_skew x := ⟨S x, hSx_mem⟩
  have hli : LinearIndependent ℝ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval := congrArg Subtype.val hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      v₁, v₂] at hval
    have hc0 : c 0 = 0 := by
      have h0 := congrArg f hval
      rw [map_add, map_smul, map_smul, hfx, hfSx, smul_zero, add_zero, map_zero, smul_eq_mul] at h0
      exact (mul_eq_zero.1 h0).resolve_right hxpos.ne'
    rw [hc0, zero_smul, zero_add] at hval
    have hc1 : c 1 = 0 := (smul_eq_zero.1 hval).resolve_right hSx
    intro i; fin_cases i <;> assumption
  have hcard := hli.cardinal_lift_le_rank
  have hcard' : (2 : Cardinal.{u}) ≤ Module.rank ℝ (leaf g hg_skew x) := by
    simpa [Cardinal.mk_fintype, Fintype.card_fin] using hcard
  exact lt_of_lt_of_le (by norm_num : (1 : Cardinal.{u}) < 2) hcard'

omit [CompleteSpace E] in
/-- If `G` is microtransitive on `E` (`dim E ≥ 2`), then `G` acts transitively on the unit
sphere. -/
theorem subgroupMT_transitive (hdim : 1 < Module.rank ℝ E)
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsSubgroupMicrotransitive G)
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ∃ T ∈ G, T x = y := by
  obtain ⟨δ, hδ, hstep⟩ := hG 1 one_pos
  exact orbit_eq_univ_of_local hdim G hδ
    (fun a b ha hb hab => (hstep a b ha hb hab).imp fun T hT => ⟨hT.1, hT.2.1⟩) x y hx hy

/-- **Proposition A1.6(1a) (leaf partition).** Under subgroup microtransitivity normalizing `g`,
distinct leaves meet only in `{0}` (equivalently, every nonzero `z ∈ leaf x` satisfies
`leaf z = leaf x`). -/
theorem leaf_eq_of_mem_nonzero (hdim : 1 < Module.rank ℝ E)
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsSubgroupMicrotransitive G)
    {g : Set (E →L[ℝ] E)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_norm : ∀ T ∈ G, ∀ S ∈ g, (T : E →L[ℝ] E) * S * (T.symm : E →L[ℝ] E) ∈ g)
    (hg_ne : ∃ S ∈ g, S ≠ 0)
    {x z : E} (hx : x ≠ 0) (hz : z ≠ 0) (hzx : z ∈ leaf g hg_skew x) :
    leaf g hg_skew z = leaf g hg_skew x := by
  -- First reduce to unit vectors `x₀`, `z₀`.
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  set x₀ : E := ‖x‖⁻¹ • x
  set z₀ : E := ‖z‖⁻¹ • z
  have hx₀ : ‖x₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hxpos, inv_mul_cancel₀ hxpos.ne']
  have hz₀ : ‖z₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hzpos, inv_mul_cancel₀ hzpos.ne']
  rw [← leaf_smul hg_skew (inv_ne_zero hxpos.ne') x, ← leaf_smul hg_skew (inv_ne_zero hzpos.ne') z]
  have hz₀x₀ : z₀ ∈ leaf g hg_skew x₀ := by
    rw [leaf_smul hg_skew (inv_ne_zero hxpos.ne') x]
    exact (leaf g hg_skew x).smul_mem _ hzx
  -- Show `dim leaf x₀ ≥ 2` by moving a non-vanishing vector of `S₀ ∈ g \ {0}` to `x₀`.
  obtain ⟨S₀, hS₀g, hS₀ne⟩ := hg_ne
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : E, S₀ w₀ ≠ 0 := by
    by_contra h; push Not at h; exact hS₀ne (ContinuousLinearMap.ext h)
  have hw₀0 : w₀ ≠ 0 := fun h => hw₀ (by rw [h, map_zero])
  have hw₀pos : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀0
  set u₀ : E := ‖w₀‖⁻¹ • w₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw₀pos, inv_mul_cancel₀ hw₀pos.ne']
  obtain ⟨T₀, hT₀G, hT₀u⟩ := subgroupMT_transitive hdim hG u₀ x₀ hu₀ hx₀
  have hS₁g : (T₀ : E →L[ℝ] E) * S₀ * (T₀.symm : E →L[ℝ] E) ∈ g := hg_norm T₀ hT₀G S₀ hS₀g
  have hS₁x : ((T₀ : E →L[ℝ] E) * S₀ * (T₀.symm : E →L[ℝ] E)) x₀ ≠ 0 := by
    change T₀ (S₀ (T₀.symm x₀)) ≠ 0
    have hsym : T₀.symm x₀ = u₀ := by rw [← hT₀u, T₀.symm_apply_apply]
    rw [hsym]
    intro h0
    have hSu : S₀ u₀ = 0 := T₀.injective (by simpa using h0)
    have : S₀ w₀ = 0 := by
      have hw' : w₀ = ‖w₀‖ • u₀ := by rw [smul_smul, mul_inv_cancel₀ hw₀pos.ne', one_smul]
      rw [hw', map_smul, hSu, smul_zero]
    exact hw₀ this
  have hleaf_dim : 1 < Module.rank ℝ (leaf g hg_skew x₀) :=
    leaf_rank_gt_one hg_lie hg_skew (by intro h; simp [h] at hx₀) hS₁g hS₁x
  -- The unit sphere of `leaf x₀` is connected.
  set L := leaf g hg_skew x₀
  have hconn : PreconnectedSpace (Metric.sphere (0 : L) 1) := by
    rw [← isPreconnected_iff_preconnectedSpace]
    exact isPreconnected_sphere hleaf_dim 0 1
  obtain ⟨δ, hδ, hstep⟩ := hG (1 / 2) (by norm_num)
  let U : Set (Metric.sphere (0 : L) 1) := {p | leaf g hg_skew (p.1 : E) = L}
  have hU_clopen : IsClopen U := by
    constructor
    · rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro p hp
      refine ⟨δ, hδ, fun q hq hqU => hp ?_⟩
      have hd : ‖(p.1 : E) - (q.1 : E)‖ < δ := by
        rw [Metric.mem_ball, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hq
        exact hq
      have hp1 : ‖(p.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
      have hq1 : ‖(q.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
      obtain ⟨T, hTG, hTqp, hTn⟩ := hstep (q.1 : E) (p.1 : E) hq1 hp1 hd
      have hmap : L.map T.toLinearMap = leaf g hg_skew (p.1 : E) := by
        have h1 := leaf_map_eq hg_skew hg_norm hTG (q.1 : E)
        rwa [hqU, hTqp] at h1
      have hTF : ∀ y ∈ L, T y ∈ L := fun y hy =>
        leaf_le_of_mem hg_skew p.1.2 (hmap ▸ ⟨y, hy, rfl⟩)
      have hTinv : ∀ y ∈ L, T.symm y ∈ L := fun y hy =>
        symm_mem_of_map_le_of_norm_sub_lt_one (isClosed_leaf g hg_skew x₀)
          (hTn.trans (by norm_num)) hTF hy
      apply le_antisymm (leaf_le_of_mem hg_skew p.1.2)
      intro y hy
      rw [← hmap]
      exact ⟨T.symm y, hTinv y hy, T.apply_symm_apply y⟩
    · rw [Metric.isOpen_iff]
      intro p hp
      refine ⟨δ, hδ, fun q hq => ?_⟩
      have hd : ‖(q.1 : E) - (p.1 : E)‖ < δ := by
        rw [Metric.mem_ball, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm] at hq
        exact hq
      have hp1 : ‖(p.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
      have hq1 : ‖(q.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
      obtain ⟨T, hTG, hTpq, hTn⟩ := hstep (p.1 : E) (q.1 : E) hp1 hq1 hd
      have hmap : L.map T.toLinearMap = leaf g hg_skew (q.1 : E) := by
        have h1 := leaf_map_eq hg_skew hg_norm hTG (p.1 : E)
        rwa [hp, hTpq] at h1
      have hTF : ∀ y ∈ L, T y ∈ L := fun y hy =>
        leaf_le_of_mem hg_skew q.1.2 (hmap ▸ ⟨y, hy, rfl⟩)
      have hTinv : ∀ y ∈ L, T.symm y ∈ L := fun y hy =>
        symm_mem_of_map_le_of_norm_sub_lt_one (isClosed_leaf g hg_skew x₀)
          (hTn.trans (by norm_num)) hTF hy
      apply le_antisymm (leaf_le_of_mem hg_skew q.1.2)
      intro y hy
      rw [← hmap]
      exact ⟨T.symm y, hTinv y hy, T.apply_symm_apply y⟩
  have hxU : (⟨⟨x₀, mem_leaf_self g hg_skew x₀⟩,
      mem_sphere_zero_iff_norm.2 hx₀⟩ : Metric.sphere (0 : L) 1) ∈ U := rfl
  have huniv := hU_clopen.eq_univ ⟨_, hxU⟩
  have hzU : (⟨⟨z₀, hz₀x₀⟩, mem_sphere_zero_iff_norm.2 hz₀⟩ : Metric.sphere (0 : L) 1) ∈ U := by
    rw [huniv]; trivial
  exact hzU

/-- **Proposition A1.6(1b) (bounded below from a proper leaf).** -/
theorem bounded_below_of_proper_leaf (hdim : 1 < Module.rank ℝ E)
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsSubgroupMicrotransitive G)
    {g : Set (E →L[ℝ] E)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_norm : ∀ T ∈ G, ∀ S ∈ g, (T : E →L[ℝ] E) * S * (T.symm : E →L[ℝ] E) ∈ g)
    (_hg_ne : ∃ S ∈ g, S ≠ 0)
    {x₀ : E} (hx₀ : ‖x₀‖ = 1) (hprop : leaf g hg_skew x₀ ≠ ⊤) :
    ∃ c : ℝ, 0 < c ∧ ∀ S ∈ g, ∀ y : E, c * ‖S‖ * ‖y‖ ≤ ‖S y‖ := by
  by_contra hno
  push Not at hno
  -- Choose `S_n ∈ g` with `‖S_n‖ = 1` and `y_n` with `‖y_n‖ = 1` and `‖S_n y_n‖ < 1 / (n + 1)`.
  have hex : ∀ n : ℕ, ∃ S ∈ g, ∃ y : E, ‖S‖ = 1 ∧ ‖y‖ = 1 ∧ ‖S y‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨S, hSg, y, hlt⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
    have hS0 : S ≠ 0 := by
      rintro rfl
      simp at hlt
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hlt
    have hSpos : 0 < ‖S‖ := norm_pos_iff.2 hS0
    have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    refine ⟨‖S‖⁻¹ • S, hg_lie.2.2.2.1 _ S hSg, ‖y‖⁻¹ • y, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hSpos, inv_mul_cancel₀ hSpos.ne']
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hypos, inv_mul_cancel₀ hypos.ne']
    · change ‖‖S‖⁻¹ • S (‖y‖⁻¹ • y)‖ < 1 / ((n : ℝ) + 1)
      rw [map_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_inv, abs_inv, abs_of_pos hSpos, abs_of_pos hypos]
      have hmul : ‖S‖⁻¹ * (‖y‖⁻¹ * ‖S y‖) = ‖S y‖ / (‖S‖ * ‖y‖) := by ring
      rw [hmul, div_lt_iff₀ (mul_pos hSpos hypos)]
      linarith
  choose Sn hSng yn hSn1 hyn1 hSnyn using hex
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let EU := BanachUltrapower E 𝒰
  let GU := BanachUltrapower.ultraSubgroup (𝒰 := 𝒰) G
  let gU := closure (BanachUltrapower.ultraSet (𝒰 := 𝒰) g)
  have hgU_lie : IsNormClosedLieSubalgebra gU :=
    BanachUltrapower.isNormClosedLieSubalgebra_closure_ultraSet hg_lie
  have hgU_skew : ∀ S ∈ gU, IsExpSkewHermitian S :=
    fun _ hS => BanachUltrapower.closure_ultraSet_subset_skew hg_skew hS
  have hGU_MT : IsSubgroupMicrotransitive GU :=
    BanachUltrapower.isSubgroupMicrotransitive_ultrapower hG
  have hEU_dim : 1 < Module.rank ℝ EU := by
    have hinj := (BanachUltrapower.diagEmbed E 𝒰).injective
    exact lt_of_lt_of_le hdim (LinearMap.rank_le_of_injective _ hinj)
  have hgU_norm : ∀ T ∈ GU, ∀ S ∈ gU, (T : EU →L[ℝ] EU) * S * (T.symm : EU →L[ℝ] EU) ∈ gU := by
    rintro _ ⟨Tn, hTnG, rfl⟩ S hS
    let U : EU ≃ₗᵢ[ℝ] EU := BanachUltrapower.ultraIsoOver (𝕜 := ℝ) (𝒰 := 𝒰) Tn
    let conjU : (EU →L[ℝ] EU) → (EU →L[ℝ] EU) :=
      fun A => (U : EU →L[ℝ] EU) * A * (U.symm : EU →L[ℝ] EU)
    have hcont : Continuous conjU :=
      (continuous_const.mul continuous_id).mul continuous_const
    change conjU S ∈ gU
    refine map_mem_closure hcont hS fun A hA => ?_
    obtain ⟨An, hAnB, hAng, rfl⟩ := hA
    obtain ⟨C, hC, hAnC⟩ := hAnB
    have hconjB : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n,
        ‖(Tn n : E →L[ℝ] E) * An n * ((Tn n).symm : E →L[ℝ] E)‖ ≤ C' := by
      refine ⟨C, hC, fun n => ?_⟩
      have h1 : ‖(Tn n : E →L[ℝ] E)‖ ≤ 1 := (Tn n).toLinearIsometry.norm_toContinuousLinearMap_le
      have h2 : ‖((Tn n).symm : E →L[ℝ] E)‖ ≤ 1 :=
        (Tn n).symm.toLinearIsometry.norm_toContinuousLinearMap_le
      calc ‖(Tn n : E →L[ℝ] E) * An n * ((Tn n).symm : E →L[ℝ] E)‖
          ≤ ‖(Tn n : E →L[ℝ] E)‖ * ‖An n‖ * ‖((Tn n).symm : E →L[ℝ] E)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * C * 1 := by gcongr; exact hAnC n
        _ = C := by ring
    refine ⟨fun n => (Tn n : E →L[ℝ] E) * An n * ((Tn n).symm : E →L[ℝ] E), hconjB,
      fun n => hg_norm (Tn n) (hTnG n) (An n) (hAng n), ?_⟩
    ext a
    induction a using BanachUltrapower.ind with
    | h xb => rfl
  have hSbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Sn n‖ ≤ C := ⟨1, zero_le_one, fun n => (hSn1 n).le⟩
  let K : EU →L[ℝ] EU := BanachUltrapower.ultraCLM (𝒰 := 𝒰) Sn hSbdd
  have hKgU : K ∈ gU := subset_closure ⟨Sn, hSbdd, hSng, rfl⟩
  have hKnorm : ‖K‖ = 1 := by
    have ht := BanachUltrapower.tendsto_norm_ultraCLM (𝒰 := 𝒰) Sn hSbdd
    have heq : (fun n => ‖Sn n‖) = fun _ => (1 : ℝ) := funext hSn1
    rw [heq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hKne : K ≠ 0 := by intro h; rw [h, norm_zero] at hKnorm; norm_num at hKnorm
  have hgU_ne : ∃ S ∈ gU, S ≠ 0 := ⟨K, hKgU, hKne⟩
  let yb : BoundedSeq E := ⟨yn, 1, zero_le_one, fun n => (hyn1 n).le⟩
  let a : EU := BanachUltrapower.mk yb
  have ha1 : ‖a‖ = 1 := by
    have ht := BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) yb
    have heq : (fun n => ‖yb.seq n‖) = fun _ => (1 : ℝ) := funext hyn1
    rw [heq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha1; norm_num at ha1
  have hKa : K a = 0 := by
    rw [BanachUltrapower.ultraCLM_mk, ← BanachUltrapower.mk_zero, BanachUltrapower.mk_eq_iff]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hyperfilter_le_atTop)
    change ‖Sn n (yn n) - 0‖ ≤ 1 / ((n : ℝ) + 1)
    rw [sub_zero]
    exact (hSnyn n).le
  -- Every leaf `leaf g (yn n)` is proper (by transitivity of `G` and `hprop`), so by Riesz's
  -- lemma the ultraproduct subspace `L_a` containing `leaf gU a` is proper.
  have hprop_n : ∀ n, ∃ u : E, u ∉ leaf g hg_skew (yn n) := by
    intro n
    obtain ⟨T, hTG, hTx⟩ := subgroupMT_transitive hdim hG x₀ (yn n) hx₀ (hyn1 n)
    have hmap : (leaf g hg_skew x₀).map T.toLinearMap = leaf g hg_skew (yn n) := by
      rw [← hTx]; exact leaf_map_eq hg_skew hg_norm hTG x₀
    by_contra h
    push Not at h
    apply hprop
    rw [Submodule.eq_top_iff']
    intro v
    have hTv : T v ∈ leaf g hg_skew (yn n) := h (T v)
    rw [← hmap] at hTv
    obtain ⟨w, hw, hwv⟩ := hTv
    rwa [T.injective hwv] at hw
  choose un _ hun1 hun_dist using fun n =>
    riesz_lemma_of_lt_one (isClosed_leaf g hg_skew (yn n)) (hprop_n n) (r := 1 / 2) (by norm_num)
  let L0 : Submodule ℝ EU :=
    { carrier := {b | ∃ w : BoundedSeq E, BanachUltrapower.mk w = b ∧
        ∀ n, w.seq n ∈ leaf g hg_skew (yn n)}
      zero_mem' := ⟨0, rfl, fun n => (leaf g hg_skew (yn n)).zero_mem⟩
      add_mem' := by
        rintro _ _ ⟨w₁, rfl, hw₁⟩ ⟨w₂, rfl, hw₂⟩
        exact ⟨w₁ + w₂, rfl, fun n => (leaf g hg_skew (yn n)).add_mem (hw₁ n) (hw₂ n)⟩
      smul_mem' := by
        rintro c _ ⟨w, rfl, hw⟩
        exact ⟨c • w, rfl, fun n => (leaf g hg_skew (yn n)).smul_mem c (hw n)⟩ }
  let L_a : Submodule ℝ EU := L0.topologicalClosure
  -- `L_a` is proper because `mk un` is at distance `≥ 1/2` from `L0`.
  let ub : BoundedSeq E := ⟨un, 1, zero_le_one, fun n => (hun1 n).le⟩
  have hu_not_mem : BanachUltrapower.mk ub ∉ L_a := by
    intro hmem
    have hcl : (BanachUltrapower.mk ub : EU) ∈ closure (L0 : Set EU) := hmem
    rw [Metric.mem_closure_iff] at hcl
    obtain ⟨b, hb, hdist⟩ := hcl (1 / 2) (by norm_num)
    obtain ⟨w, rfl, hw⟩ := hb
    have hge : (1 / 2 : ℝ) ≤ ‖(BanachUltrapower.mk ub : EU) - BanachUltrapower.mk w‖ := by
      rw [← BanachUltrapower.mk_sub]
      exact ge_of_tendsto (BanachUltrapower.tendsto_norm_mk (𝒰 := 𝒰) (ub - w))
        (Eventually.of_forall fun n => hun_dist n (w.seq n) (hw n))
    rw [dist_eq_norm] at hdist
    linarith
  -- Every `T ∈ expGroup gU` and its inverse preserve `L_a`.
  have hgen_inv : ∀ A ∈ gU, ∀ b ∈ L_a, NormedSpace.exp A b ∈ L_a := by
    intro A hAgU b hb
    have hstep1 : ∀ B ∈ BanachUltrapower.ultraSet (𝒰 := 𝒰) g, ∀ w ∈ L0,
        NormedSpace.exp B w ∈ L0 := by
      rintro _ ⟨Bn, hBnB, hBng, rfl⟩ _ ⟨w, rfl, hw⟩
      rw [BanachUltrapower.exp_ultraCLM, BanachUltrapower.ultraCLM_mk]
      refine ⟨_, rfl, fun n => ?_⟩
      exact leaf_invariant_expGroup hg_skew (expIso_mem_expGroup hg_skew (hBng n)) (hw n)
    have hstep2 : ∀ w ∈ L0, NormedSpace.exp A w ∈ L_a := by
      intro w hw
      let ev : (EU →L[ℝ] EU) → EU := fun B => NormedSpace.exp B w
      have hcont : Continuous ev :=
        (ContinuousLinearMap.apply ℝ EU w).continuous.comp BanachUltrapower.continuous_exp_clm
      change ev A ∈ closure (L0 : Set EU)
      exact map_mem_closure hcont hAgU fun B hB => hstep1 B hB w hw
    have hle : L_a ≤ L_a.comap (NormedSpace.exp A).toLinearMap :=
      Submodule.topologicalClosure_minimal _ (fun w hw => hstep2 w hw)
        ((Submodule.isClosed_topologicalClosure L0).preimage (NormedSpace.exp A).continuous)
    exact hle hb
  have hLa_inv : ∀ T ∈ expGroup gU hgU_skew,
      (∀ b ∈ L_a, T b ∈ L_a) ∧ (∀ b ∈ L_a, T⁻¹ b ∈ L_a) := by
    intro T hT
    induction hT using Subgroup.closure_induction with
    | mem T hT =>
      rcases hT with ⟨A, hAgU, rfl⟩
      refine ⟨fun b hb => hgen_inv A hAgU b hb, fun b hb => ?_⟩
      have hnegA : -A ∈ gU := by
        simpa using hgU_lie.2.2.2.1 (-1) A hAgU
      exact hgen_inv (-A) hnegA b hb
    | one => exact ⟨fun _ hb => hb, fun _ hb => hb⟩
    | mul T₁ T₂ _ _ ih₁ ih₂ =>
      exact ⟨fun b hb => ih₁.1 _ (ih₂.1 b hb), fun b hb => ih₂.2 _ (ih₁.2 b hb)⟩
    | inv T _ ih =>
      exact ⟨ih.2, ih.1⟩
  -- Hence `leaf gU a ≤ L_a`, so `leaf gU a` is proper.
  have hleaf_le : leaf gU hgU_skew a ≤ L_a := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure L0)
    rw [Submodule.span_le]
    rintro _ ⟨T, hT, rfl⟩
    exact (hLa_inv T hT).1 a (Submodule.le_topologicalClosure _
      ⟨yb, rfl, fun n => mem_leaf_self g hg_skew (yn n)⟩)
  have hu_not_leaf : BanachUltrapower.mk ub ∉ leaf gU hgU_skew a :=
    fun h => hu_not_mem (hleaf_le h)
  -- `K` vanishes on `EU \ leaf gU a`.
  have hK_off : ∀ w : EU, w ∉ leaf gU hgU_skew a → K w = 0 := by
    intro w hw
    by_contra hKw
    have hw0 : w ≠ 0 := fun h => hKw (by rw [h, map_zero])
    have hwa0 : w + a ≠ 0 := by
      intro h
      have : w = -a := eq_neg_of_add_eq_zero_left h
      exact hw (this ▸ (leaf gU hgU_skew a).neg_mem (mem_leaf_self gU hgU_skew a))
    have hKw_w : K w ∈ leaf gU hgU_skew w :=
      leaf_invariant_skew hgU_lie hgU_skew hKgU (mem_leaf_self gU hgU_skew w)
    have hKw_wa : K w ∈ leaf gU hgU_skew (w + a) := by
      have h1 : K (w + a) = K w := by rw [map_add, hKa, add_zero]
      rw [← h1]
      exact leaf_invariant_skew hgU_lie hgU_skew hKgU (mem_leaf_self gU hgU_skew (w + a))
    have hEq1 : leaf gU hgU_skew (K w) = leaf gU hgU_skew w :=
      leaf_eq_of_mem_nonzero hEU_dim hGU_MT hgU_lie hgU_skew hgU_norm hgU_ne hw0 hKw hKw_w
    have hEq2 : leaf gU hgU_skew (K w) = leaf gU hgU_skew (w + a) :=
      leaf_eq_of_mem_nonzero hEU_dim hGU_MT hgU_lie hgU_skew hgU_norm hgU_ne hwa0 hKw hKw_wa
    have ha_in_w : a ∈ leaf gU hgU_skew w := by
      have hwa_in_w : w + a ∈ leaf gU hgU_skew w := by
        rw [← hEq1, hEq2]; exact mem_leaf_self gU hgU_skew (w + a)
      simpa using (leaf gU hgU_skew w).sub_mem hwa_in_w (mem_leaf_self gU hgU_skew w)
    have hEq3 : leaf gU hgU_skew a = leaf gU hgU_skew w :=
      leaf_eq_of_mem_nonzero hEU_dim hGU_MT hgU_lie hgU_skew hgU_norm hgU_ne hw0 ha0 ha_in_w
    exact hw (hEq3 ▸ mem_leaf_self gU hgU_skew w)
  -- Since `leaf gU a` is proper, its complement is dense, so `K = 0`, contradicting `‖K‖ = 1`.
  have hK_zero : K = 0 := by
    ext w
    by_cases hw : w ∈ leaf gU hgU_skew a
    · let seq : ℕ → EU := fun n => w + (1 / ((n : ℝ) + 1)) • BanachUltrapower.mk ub
      have hseq_off : ∀ n, seq n ∉ leaf gU hgU_skew a := by
        intro n hmem
        have h1 : (1 / ((n : ℝ) + 1)) • BanachUltrapower.mk ub ∈ leaf gU hgU_skew a := by
          simpa [seq] using (leaf gU hgU_skew a).sub_mem hmem hw
        have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
        have h2 : BanachUltrapower.mk ub ∈ leaf gU hgU_skew a := by
          have h3 := (leaf gU hgU_skew a).smul_mem ((n : ℝ) + 1) h1
          rwa [smul_smul, mul_one_div_cancel hpos, one_smul] at h3
        exact hu_not_leaf h2
      have hseq_lim : Tendsto seq atTop (𝓝 w) := by
        have h := tendsto_const_nhds (x := w) |>.add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (BanachUltrapower.mk ub : EU))
        simpa [seq] using h
      have hKlim : Tendsto (fun n => K (seq n)) atTop (𝓝 (K w)) :=
        (K.continuous.tendsto w).comp hseq_lim
      have hK0 : (fun n => K (seq n)) = fun _ => (0 : EU) :=
        funext fun n => hK_off (seq n) (hseq_off n)
      rw [hK0] at hKlim
      exact tendsto_nhds_unique hKlim tendsto_const_nhds
    · exact hK_off w hw
  exact hKne hK_zero

/-- **Proposition A1.6(1c) (proper leaf forces `dim g ∈ {1, 3}`).** -/
theorem dim_one_or_three_of_proper_leaf (hdim : 1 < Module.rank ℝ E)
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsSubgroupMicrotransitive G)
    {g : Set (E →L[ℝ] E)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_norm : ∀ T ∈ G, ∀ S ∈ g, (T : E →L[ℝ] E) * S * (T.symm : E →L[ℝ] E) ∈ g)
    (hg_ne : ∃ S ∈ g, S ≠ 0)
    {x₀ : E} (hx₀ : ‖x₀‖ = 1) (hprop : leaf g hg_skew x₀ ≠ ⊤)
    (hL6 : BoundedBelowDimStatement.{u}) :
    Module.Finite ℝ (lieSubmodule g hg_lie) ∧
      (Module.finrank ℝ (lieSubmodule g hg_lie) = 1 ∨
        (Module.finrank ℝ (lieSubmodule g hg_lie) = 3 ∧
          ∃ e₁ e₂ e₃ : E →L[ℝ] E,
            e₁ ∈ g ∧ e₂ ∈ g ∧ e₃ ∈ g ∧
            LinearIndependent ℝ ![e₁, e₂, e₃] ∧
            opBracket e₁ e₂ = e₃ ∧ opBracket e₂ e₃ = e₁ ∧ opBracket e₃ e₁ = e₂)) :=
  hL6 E g hg_lie hg_skew hg_ne
    (bounded_below_of_proper_leaf hdim hG hg_lie hg_skew hg_norm hg_ne hx₀ hprop)

/-- **Proposition A1.6(2) (topological irreducibility when `dim g ∉ {1, 3}`, in particular
`dim g ≥ 4`).** Every nonzero closed `expGroup g`-invariant subspace equals `⊤`. -/
theorem irreducible_of_dim_not_one_three (hdim : 1 < Module.rank ℝ E)
    {G : Subgroup (E ≃ₗᵢ[ℝ] E)} (hG : IsSubgroupMicrotransitive G)
    {g : Set (E →L[ℝ] E)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_norm : ∀ T ∈ G, ∀ S ∈ g, (T : E →L[ℝ] E) * S * (T.symm : E →L[ℝ] E) ∈ g)
    (hg_ne : ∃ S ∈ g, S ≠ 0)
    (hnot13 : ¬ (Module.Finite ℝ (lieSubmodule g hg_lie) ∧
      (Module.finrank ℝ (lieSubmodule g hg_lie) = 1 ∨
       Module.finrank ℝ (lieSubmodule g hg_lie) = 3)))
    (hL6 : BoundedBelowDimStatement.{u})
    (W : Submodule ℝ E) (hWc : IsClosed (W : Set E)) (hWne : W ≠ ⊥)
    (hWinv : ∀ T ∈ expGroup g hg_skew, ∀ w ∈ W, T w ∈ W) :
    W = ⊤ := by
  obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
    by_contra h
    push Not at h
    apply hWne
    rw [Submodule.eq_bot_iff]
    exact h
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set x₀ : E := ‖w‖⁻¹ • w
  have hx₀ : ‖x₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwpos, inv_mul_cancel₀ hwpos.ne']
  have hx₀W : x₀ ∈ W := W.smul_mem _ hwW
  have hleaf_le : leaf g hg_skew x₀ ≤ W := by
    refine Submodule.topologicalClosure_minimal _ ?_ hWc
    rw [Submodule.span_le]
    rintro _ ⟨T, hT, rfl⟩
    exact hWinv T hT x₀ hx₀W
  have hleaf_top : leaf g hg_skew x₀ = ⊤ := by
    by_contra hprop
    obtain ⟨hfin, h13⟩ := dim_one_or_three_of_proper_leaf hdim hG hg_lie hg_skew hg_norm
      hg_ne hx₀ hprop hL6
    exact hnot13 ⟨hfin, h13.imp id And.left⟩
  rw [hleaf_top] at hleaf_le
  exact top_unique hleaf_le

end Leaves

end MicrotransitiveBanachSpacesAreHilbert.Problem15

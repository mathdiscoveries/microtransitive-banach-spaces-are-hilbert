/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Ultrafilter

/-!
# Ultrafilter limits of bounded operators on a reflexive space, and WOT compactness

On a reflexive real normed space `E` (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)`,
discharged for uniformly convex Banach spaces by `inclusionInDoubleDual_surjective` of
`MilmanPettis`), a family of operators `S k` with `‖S k‖ ≤ R` eventually along an ultrafilter `U`
has a limit `T` with `‖T‖ ≤ R` and `φ (T z) = lim_U φ (S k z)` for every `z : E` and `φ : E*`.

Proof: every `φ (S k z)` is bounded, so it converges along `U` (compactness of a closed ball
in `ℝ`); the limits form a bounded bilinear form `b` on `E × E*`; for fixed `z`, `φ ↦ b z φ`
lies in the bidual and reflexivity puts it back in `E`. No Banach–Alaoglu, Tychonoff or
Goldstine theorem is needed.

Main results:

* `exists_clm_of_bilinear`: reflexivity turns a bounded bilinear form on `E × E*` into an
  operator of the same norm bound.
* `exists_tendsto_ultrafilter_apply`: the ultrafilter limit (used in `HessianAtPoint` with
  `U = Filter.hyperfilter ℕ`, see `hyperfilter_le_atTop`).
* `norm_le_of_tendsto_apply`, `norm_le_of_tendsto_apply_of_forall_pos`,
  `apply_eq_of_tendsto_apply`: properties that pass to such a limit along any filter.
* `isCompact_ofCLM_closedBall`: closed operator balls are compact in the weak operator
  topology `E →WOT[ℝ] E`; `exists_mapClusterPt_ofCLM`: WOT cluster points of bounded
  families.

Attribution: Generated and checked by AI systems.
-/

public section

namespace MicrotransitiveBanachSpacesAreHilbert

open Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reflexivity turns a bounded bilinear form on `E × E*` into an operator `T` with
`φ (T z) = b z φ` and `‖T‖ ≤ R`. -/
theorem exists_clm_of_bilinear
    (hJ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    (b : E → StrongDual ℝ E → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hadd₁ : ∀ z z' φ, b (z + z') φ = b z φ + b z' φ)
    (hsmul₁ : ∀ (c : ℝ) z φ, b (c • z) φ = c * b z φ)
    (hadd₂ : ∀ z φ ψ, b z (φ + ψ) = b z φ + b z ψ)
    (hsmul₂ : ∀ (c : ℝ) z φ, b z (c • φ) = c * b z φ)
    (hbound : ∀ z φ, |b z φ| ≤ R * ‖z‖ * ‖φ‖) :
    ∃ T : E →L[ℝ] E, ‖T‖ ≤ R ∧ ∀ z φ, φ (T z) = b z φ := by
  have hpt : ∀ z, ∃ w : E, ∀ φ : StrongDual ℝ E, φ w = b z φ := by
    intro z
    let Fz : StrongDual ℝ (StrongDual ℝ E) :=
      LinearMap.mkContinuous
        { toFun := b z
          map_add' := hadd₂ z
          map_smul' := fun c φ => hsmul₂ c z φ }
        (R * ‖z‖) fun φ => by
          rw [Real.norm_eq_abs]
          exact hbound z φ
    obtain ⟨w, hw⟩ := hJ Fz
    refine ⟨w, fun φ => ?_⟩
    rw [← NormedSpace.dual_def ℝ E w φ, hw]
    rfl
  choose T0 hT0 using hpt
  have hT0_add : ∀ z z', T0 (z + z') = T0 z + T0 z' := fun z z' =>
    (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ => by
      rw [map_add, hT0, hT0, hT0, hadd₁]
  have hT0_smul : ∀ (c : ℝ) z, T0 (c • z) = c • T0 z := fun c z =>
    (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ => by
      rw [map_smul, hT0, hT0, hsmul₁, smul_eq_mul]
  have hT0_norm : ∀ z, ‖T0 z‖ ≤ R * ‖z‖ := fun z =>
    NormedSpace.norm_le_dual_bound ℝ (T0 z) (mul_nonneg hR (norm_nonneg z)) fun φ => by
      rw [hT0, Real.norm_eq_abs]
      exact hbound z φ
  let T : E →L[ℝ] E :=
    LinearMap.mkContinuous
      { toFun := T0
        map_add' := hT0_add
        map_smul' := hT0_smul } R hT0_norm
  exact ⟨T, LinearMap.mkContinuous_norm_le _ hR _, fun z φ => hT0 z φ⟩

/-- A real function bounded along an ultrafilter converges along it. -/
theorem exists_tendsto_ultrafilter_of_abs_le {ι : Type*} (U : Ultrafilter ι) {f : ι → ℝ}
    {M : ℝ} (hf : ∀ᶠ k in (U : Filter ι), |f k| ≤ M) :
    ∃ a, |a| ≤ M ∧ Tendsto f (U : Filter ι) (𝓝 a) := by
  have hU : ((U.map f : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (closedBall 0 M) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [hf] with k hk
    rwa [Set.mem_preimage, mem_closedBall_zero_iff, Real.norm_eq_abs]
  obtain ⟨a, ha, hle⟩ := (isCompact_closedBall (0 : ℝ) M).ultrafilter_le_nhds _ hU
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ha
  rw [Ultrafilter.coe_map] at hle
  exact ⟨a, ha, hle⟩

/-- The estimate `|φ (S z)| ≤ R ‖z‖ ‖φ‖` for `‖S‖ ≤ R`. -/
theorem abs_apply_apply_le {S : E →L[ℝ] E} {R : ℝ} (hS : ‖S‖ ≤ R) (z : E)
    (φ : StrongDual ℝ E) : |φ (S z)| ≤ R * ‖z‖ * ‖φ‖ := by
  rw [← Real.norm_eq_abs]
  calc ‖φ (S z)‖ ≤ ‖φ‖ * ‖S z‖ := φ.le_opNorm _
    _ ≤ ‖φ‖ * (‖S‖ * ‖z‖) := by gcongr; exact S.le_opNorm z
    _ ≤ ‖φ‖ * (R * ‖z‖) := by gcongr
    _ = R * ‖z‖ * ‖φ‖ := by ring

/-- **Ultrafilter limits of bounded operators on a reflexive space** (step C5 (ii)-(iii)).
If `‖S k‖ ≤ R` eventually along an ultrafilter `U`, there is an operator `T` with `‖T‖ ≤ R`
and `φ (S k z) → φ (T z)` along `U` for every `z` and every functional `φ`. -/
theorem exists_tendsto_ultrafilter_apply
    (hJ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ι : Type*} (U : Ultrafilter ι) {S : ι → E →L[ℝ] E} {R : ℝ}
    (hS : ∀ᶠ k in (U : Filter ι), ‖S k‖ ≤ R) :
    ∃ T : E →L[ℝ] E, ‖T‖ ≤ R ∧ ∀ (z : E) (φ : StrongDual ℝ E),
      Tendsto (fun k => φ (S k z)) (U : Filter ι) (𝓝 (φ (T z))) := by
  have hR : 0 ≤ R := by
    obtain ⟨k, hk⟩ := hS.exists
    exact (norm_nonneg _).trans hk
  have hlim : ∀ (z : E) (φ : StrongDual ℝ E), ∃ a, |a| ≤ R * ‖z‖ * ‖φ‖ ∧
      Tendsto (fun k => φ (S k z)) (U : Filter ι) (𝓝 a) := fun z φ =>
    exists_tendsto_ultrafilter_of_abs_le U (hS.mono fun k hk => abs_apply_apply_le hk z φ)
  choose b hb hbt using hlim
  obtain ⟨T, hT, hTb⟩ := exists_clm_of_bilinear hJ b hR
    (fun z z' φ => tendsto_nhds_unique (hbt (z + z') φ) <| by
      simpa only [map_add] using (hbt z φ).add (hbt z' φ))
    (fun c z φ => tendsto_nhds_unique (hbt (c • z) φ) <| by
      simpa only [map_smul, smul_eq_mul] using (hbt z φ).const_mul c)
    (fun z φ ψ => tendsto_nhds_unique (hbt z (φ + ψ)) <| by
      simpa only [add_apply] using (hbt z φ).add (hbt z ψ))
    (fun c z φ => tendsto_nhds_unique (hbt z (c • φ)) <| by
      simpa only [smul_apply, smul_eq_mul] using (hbt z φ).const_mul c)
    hb
  exact ⟨T, hT, fun z φ => by rw [hTb]; exact hbt z φ⟩

/-- The hyperfilter on `ℕ` refines `atTop`, so `atTop`-eventual facts hold along it. -/
theorem hyperfilter_le_atTop : ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop :=
  Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le

section Limits

variable {ι : Type*} {l : Filter ι} {S : ι → E →L[ℝ] E} {T : E →L[ℝ] E}

/-- An eventual norm bound passes to a pointwise-weak limit. -/
theorem norm_le_of_tendsto_apply [l.NeBot]
    (hT : ∀ (z : E) (φ : StrongDual ℝ E), Tendsto (fun k => φ (S k z)) l (𝓝 (φ (T z))))
    {R : ℝ} (hS : ∀ᶠ k in l, ‖S k‖ ≤ R) : ‖T‖ ≤ R := by
  have hR : 0 ≤ R := by
    obtain ⟨k, hk⟩ := hS.exists
    exact (norm_nonneg _).trans hk
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun z =>
    NormedSpace.norm_le_dual_bound ℝ _ (mul_nonneg hR (norm_nonneg z)) fun φ => ?_
  rw [Real.norm_eq_abs]
  exact le_of_tendsto (hT z φ).abs (hS.mono fun k hk => abs_apply_apply_le hk z φ)

/-- A norm bound `R + ε` holding eventually for every `ε > 0` passes to the limit as `R`. -/
theorem norm_le_of_tendsto_apply_of_forall_pos [l.NeBot]
    (hT : ∀ (z : E) (φ : StrongDual ℝ E), Tendsto (fun k => φ (S k z)) l (𝓝 (φ (T z))))
    {R : ℝ} (hS : ∀ ε > 0, ∀ᶠ k in l, ‖S k‖ ≤ R + ε) : ‖T‖ ≤ R :=
  le_of_forall_pos_le_add fun ε hε => norm_le_of_tendsto_apply hT (hS ε hε)

/-- If `S k z → v` in norm, the pointwise-weak limit sends `z` to `v`. -/
theorem apply_eq_of_tendsto_apply [l.NeBot]
    (hT : ∀ (z : E) (φ : StrongDual ℝ E), Tendsto (fun k => φ (S k z)) l (𝓝 (φ (T z))))
    {z v : E} (hv : Tendsto (fun k => S k z) l (𝓝 v)) : T z = v :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ =>
    tendsto_nhds_unique (hT z φ) ((φ.continuous.tendsto v).comp hv)

/-- Pointwise-weak convergence is convergence in the weak operator topology. -/
theorem tendsto_ofCLM_iff :
    Tendsto (fun k => (ContinuousLinearMapWOT.ofCLM (S k) : E →WOT[ℝ] E)) l
        (𝓝 (ContinuousLinearMapWOT.ofCLM T)) ↔
      ∀ (z : E) (φ : StrongDual ℝ E), Tendsto (fun k => φ (S k z)) l (𝓝 (φ (T z))) :=
  ContinuousLinearMapWOT.tendsto_iff_forall_dual_apply_tendsto

end Limits

/-- **WOT compactness of operator balls on a reflexive space.** -/
theorem isCompact_ofCLM_closedBall
    (hJ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) (R : ℝ) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' closedBall (0 : E →L[ℝ] E) R :
      Set (E →WOT[ℝ] E)) := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro 𝒰 h𝒰
  have hS : ∀ᶠ A in (𝒰 : Filter (E →WOT[ℝ] E)), ‖A.toCLM‖ ≤ R := by
    filter_upwards [le_principal_iff.1 h𝒰] with A hA
    obtain ⟨T, hT, rfl⟩ := hA
    exact mem_closedBall_zero_iff.1 hT
  obtain ⟨T, hT, hlim⟩ := exists_tendsto_ultrafilter_apply hJ 𝒰 hS
  exact ⟨ContinuousLinearMapWOT.ofCLM T, ⟨T, mem_closedBall_zero_iff.2 hT, rfl⟩,
    ContinuousLinearMapWOT.le_nhds_iff_forall_dual_apply_le_nhds.2 hlim⟩

/-- **WOT cluster points of bounded families**: along any filter on which
`‖S k‖ ≤ R` eventually, `S` has a WOT cluster point `T` with `‖T‖ ≤ R`, and it is the
pointwise-weak limit of `S` along an ultrafilter finer than the filter. -/
theorem exists_mapClusterPt_ofCLM
    (hJ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → E →L[ℝ] E} {R : ℝ}
    (hS : ∀ᶠ k in l, ‖S k‖ ≤ R) :
    ∃ T : E →L[ℝ] E, ‖T‖ ≤ R ∧
      MapClusterPt (ContinuousLinearMapWOT.ofCLM T : E →WOT[ℝ] E) l
        (fun k => ContinuousLinearMapWOT.ofCLM (S k)) := by
  obtain ⟨T, hT, hlim⟩ :=
    exists_tendsto_ultrafilter_apply hJ (Ultrafilter.of l) (Ultrafilter.of_le l hS)
  exact ⟨T, hT, mapClusterPt_iff_ultrafilter.2
    ⟨Ultrafilter.of l, Ultrafilter.of_le l, tendsto_ofCLM_iff.2 hlim⟩⟩

end MicrotransitiveBanachSpacesAreHilbert

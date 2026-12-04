/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Convex.Basic
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.SolvableAbelian
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BA15Isotropy

/-!
# Theorem B1: Quantitative Center Bound and Infinite-Dimensional Derived Isotropy

Proves Part II Theorem B1(1)–(3) for an infinite-dimensional uniformly smooth real Banach space
`X` with a norm-closed Lie subalgebra `g ⊆ Z(X)` acting `Λ₀`-uniformly infinitesimally
transitively on `S_X`:

* `centerSet`, `derivedSet`: center `z(k)` and closed derived ideal `closure [k, k]`.
* `lowner_contact_of_compact_symm_span`: polar duality + `JohnEllipsoidContact` (C8b) yields
  an invertible transformation `L` with `L '' Σ ⊆ B₂^d` and exact unit contact points
  `u_i ∈ (L '' Σ) ∩ S^{d-1}` decomposing the identity (`∑ c_i ⟪u_i, x⟫ u_i = x`).
* `exists_good_contact_points`: John trace bound `∑_{bad} c_i < 4` gives `m = d - 3` linearly
  independent contact points `u_1, ..., u_m` with `‖u_j ± u_*‖ > 1`.
* `center_dim_le_of_derived_finite` (Theorem B1(2)): `dim(closure [k_{x₀}, k_{x₀}]) = k < ∞`
  implies `dim z(k_{x₀}) ≤ k / 2 + 3`.
* `derived_isotropy_infinite_dim` and `isotropy_nonabelian` (Theorem B1(3)): for infinite-dim
  `X`, `closure [k_{x₀}, k_{x₀}]` is infinite-dimensional; in particular `k_{x₀}` is non-abelian.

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

private noncomputable def BoundedSeq.bound {E : Type u} [NormedAddCommGroup E]
    (x : BoundedSeq E) : ℝ := Classical.choose x.bdd

private theorem BoundedSeq.bound_nonneg {E : Type u} [NormedAddCommGroup E]
    (x : BoundedSeq E) : 0 ≤ x.bound := (Classical.choose_spec x.bdd).1

private theorem BoundedSeq.le_bound {E : Type u} [NormedAddCommGroup E]
    (x : BoundedSeq E) (n : ℕ) : ‖x.seq n‖ ≤ x.bound := (Classical.choose_spec x.bdd).2 n

private def BoundedSeq.mapCLM {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (x : BoundedSeq E) : BoundedSeq E :=
  ⟨fun n => T (x.seq n), by
    obtain ⟨C, hC, hx⟩ := x.bdd
    exact ⟨‖T‖ * C, mul_nonneg (norm_nonneg T) hC, fun n =>
      (T.le_opNorm (x.seq n)).trans (mul_le_mul_of_nonneg_left (hx n) (norm_nonneg T))⟩⟩

private def BoundedSeq.mapCLMSeq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ → E →L[ℝ] E) (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T n‖ ≤ C) (x : BoundedSeq E) :
    BoundedSeq E :=
  ⟨fun n => T n (x.seq n), by
    obtain ⟨CT, hCT, hTb⟩ := hT
    obtain ⟨Cx, hCx, hx⟩ := x.bdd
    exact ⟨CT * Cx, mul_nonneg hCT hCx, fun n =>
      ((T n).le_opNorm (x.seq n)).trans (mul_le_mul (hTb n) (hx n) (norm_nonneg _) hCT)⟩⟩

section CenterAndDerived

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Center `z(k) = {Z ∈ k | ∀ K ∈ k, [Z, K] = 0}` of a set `k` of bounded operators. -/
def centerSet (k : Set (X →L[ℝ] X)) : Set (X →L[ℝ] X) :=
  {Z | Z ∈ k ∧ ∀ K ∈ k, opBracket Z K = 0}

/-- Closed derived ideal `closure (span_ℝ {[A, B] | A, B ∈ k})` of `k`. -/
def derivedSet (k : Set (X →L[ℝ] X)) : Set (X →L[ℝ] X) :=
  closure (Submodule.span ℝ {C : X →L[ℝ] X | ∃ A ∈ k, ∃ B ∈ k, C = opBracket A B} : Set (X →L[ℝ] X))

theorem isNormClosedLieSubalgebra_centerSet {k : Set (X →L[ℝ] X)}
    (hk : IsNormClosedLieSubalgebra k) : IsNormClosedLieSubalgebra (centerSet k) := by
  refine ⟨?_, ⟨hk.2.1, fun K _ => by simp [opBracket]⟩, ?_, ?_, ?_⟩
  · have hEq : centerSet k = k ∩ ⋂ K ∈ k, {Z : X →L[ℝ] X | opBracket Z K = 0} := by
      ext Z; simp [centerSet]
    rw [hEq]
    refine hk.1.inter (isClosed_biInter fun K _ => isClosed_eq ?_ continuous_const)
    unfold opBracket; fun_prop
  · rintro A ⟨hAk, hAc⟩ B ⟨hBk, hBc⟩
    refine ⟨hk.2.2.1 A hAk B hBk, fun K hK => ?_⟩
    have : opBracket (A + B) K = opBracket A K + opBracket B K := by
      ext x; simp [opBracket, map_add]; abel
    rw [this, hAc K hK, hBc K hK, add_zero]
  · rintro c A ⟨hAk, hAc⟩
    refine ⟨hk.2.2.2.1 c A hAk, fun K hK => ?_⟩
    have : opBracket (c • A) K = c • opBracket A K := by ext x; simp [opBracket, smul_sub]
    rw [this, hAc K hK, smul_zero]
  · rintro A ⟨hAk, hAc⟩ B ⟨hBk, _⟩
    rw [hAc B hBk]
    exact ⟨hk.2.1, fun K _ => by simp [opBracket]⟩

theorem derivedSet_subset {k : Set (X →L[ℝ] X)} (hk : IsNormClosedLieSubalgebra k) :
    derivedSet k ⊆ k := by
  have hle : (Submodule.span ℝ {C : X →L[ℝ] X | ∃ A ∈ k, ∃ B ∈ k, C = opBracket A B} : Set (X →L[ℝ] X)) ⊆ k := by
    change Submodule.span ℝ {C : X →L[ℝ] X | ∃ A ∈ k, ∃ B ∈ k, C = opBracket A B} ≤ lieSubmodule k hk
    rw [Submodule.span_le]
    rintro _ ⟨A, hA, B, hB, rfl⟩
    exact hk.2.2.2.2 A hA B hB
  exact closure_minimal hle hk.1

theorem isNormClosedLieSubalgebra_derivedSet {k : Set (X →L[ℝ] X)}
    (hk : IsNormClosedLieSubalgebra k) : IsNormClosedLieSubalgebra (derivedSet k) := by
  let S : Submodule ℝ (X →L[ℝ] X) :=
    Submodule.span ℝ {C : X →L[ℝ] X | ∃ A ∈ k, ∃ B ∈ k, C = opBracket A B}
  have hEq : derivedSet k = (S.topologicalClosure : Set (X →L[ℝ] X)) := rfl
  refine ⟨isClosed_closure, subset_closure S.zero_mem, ?_, ?_, ?_⟩
  · intro A hA B hB
    exact S.topologicalClosure.add_mem hA hB
  · intro c A hA
    exact S.topologicalClosure.smul_mem c hA
  · intro A hA B hB
    exact subset_closure (Submodule.subset_span
      ⟨A, derivedSet_subset hk hA, B, derivedSet_subset hk hB, rfl⟩)

theorem opBracket_mem_derivedSet {k : Set (X →L[ℝ] X)} {A B : X →L[ℝ] X}
    (hA : A ∈ k) (hB : B ∈ k) : opBracket A B ∈ derivedSet k :=
  subset_closure (Submodule.subset_span ⟨A, hA, B, hB, rfl⟩)

end CenterAndDerived

section LownerAndTrace

/-- **Polar Löwner contact theorem (from `JohnEllipsoidContact`, C8b):**
Every compact centrally symmetric spanning subset `Σ ⊂ ℝ^d` admits an invertible linear
equivalence `L : ℝ^d ≃L[ℝ] ℝ^d` with `L '' Σ ⊆ B₂^d` and unit contact points
`u_i ∈ (L '' Σ) ∩ S^{d-1}` with positive weights `c_i > 0` satisfying
`∑ i, (c_i * ⟪u_i, x⟫_ℝ) • u_i = x`. -/
theorem lowner_contact_of_compact_symm_span
    (hJohn : JohnEllipsoidContact) {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_comp : IsCompact S) (hS_symm : ∀ x ∈ S, -x ∈ S)
    (hS_span : Submodule.span ℝ S = ⊤) :
    ∃ (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
      (N : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin d)) (c : Fin N → ℝ),
      (∀ x ∈ S, ‖L x‖ ≤ 1) ∧
      (∀ i : Fin N, u i ∈ L '' S ∧ ‖u i‖ = 1 ∧ 0 < c i) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ∑ i : Fin N, (c i * ⟪u i, x⟫_ℝ) • u i = x := by
  let E := EuclideanSpace ℝ (Fin d)
  let K : Set E := {y : E | ∀ x ∈ S, |⟪x, y⟫_ℝ| ≤ 1}
  have hK_conv : Convex ℝ K := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab x hx
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc |a * ⟪x, y₁⟫_ℝ + b * ⟪x, y₂⟫_ℝ|
        ≤ |a * ⟪x, y₁⟫_ℝ| + |b * ⟪x, y₂⟫_ℝ| := abs_add_le _ _
      _ = a * |⟪x, y₁⟫_ℝ| + b * |⟪x, y₂⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hy₁ x hx) ha)
          (mul_le_mul_of_nonneg_left (hy₂ x hx) hb)
      _ = 1 := by linarith
  have hK_symm : ∀ y ∈ K, -y ∈ K := fun y hy x hx => by
    rw [inner_neg_right, abs_neg]; exact hy x hx
  have hK_closed : IsClosed K := by
    have hEq : K = ⋂ x ∈ S, {y : E | |⟪x, y⟫_ℝ| ≤ 1} := by ext y; simp [K]
    rw [hEq]
    refine isClosed_biInter fun x _ => isClosed_le ?_ continuous_const
    exact (continuous_const.inner continuous_id).abs
  have hK_int : (interior K).Nonempty := by
    obtain ⟨R, hR⟩ := hS_comp.isBounded.subset_closedBall (0 : E)
    set R' := max R 0
    have hball : Metric.ball (0 : E) (1 / (R' + 1)) ⊆ K := by
      intro y hy x hx
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hx_le : ‖x‖ ≤ R' := by
        have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
        exact h1.trans (le_max_left R 0)
      calc |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
        _ ≤ R' * (1 / (R' + 1)) := by
            have hR'0 : 0 ≤ R' := le_max_right R 0
            exact mul_le_mul hx_le hy.le (norm_nonneg y) hR'0
        _ ≤ 1 := by
            have hR'0 : 0 ≤ R' := le_max_right R 0
            rw [mul_one_div, div_le_one (by positivity)]; linarith
    exact ⟨0, interior_maximal hball Metric.isOpen_ball
      (Metric.mem_ball_self (by positivity : (0 : ℝ) < 1 / (max R 0 + 1)))⟩
  have hK_bdd : Bornology.IsBounded K := by
    -- Extract a finite spanning subset `s ⊆ S` of `E` by expressing each standard basis vector in `span S`.
    have hex_fin : ∀ j : Fin d, ∃ t : Finset E, (t : Set E) ⊆ S ∧
        EuclideanSpace.single j (1 : ℝ) ∈ Submodule.span ℝ (t : Set E) := fun j => by
      have hj : EuclideanSpace.single j (1 : ℝ) ∈ Submodule.span ℝ S := by rw [hS_span]; trivial
      rw [Submodule.mem_span_set] at hj
      obtain ⟨c, hc_supp, hc_sum⟩ := hj
      refine ⟨c.support, hc_supp, ?_⟩
      rw [← hc_sum]
      exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span hx)
    choose tj htj_sub htj_mem using hex_fin
    let s : Finset E := Finset.univ.biUnion tj
    have hs_sub : (s : Set E) ⊆ S := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_biUnion] at hx
      obtain ⟨j, -, hj⟩ := hx
      exact htj_sub j hj
    have htop : Submodule.span ℝ (s : Set E) = ⊤ := by
      rw [eq_top_iff]; intro y _
      have hy : y = ∑ j : Fin d, y j • EuclideanSpace.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact Submodule.span_mono (fun x hx => by
        rw [Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨j, Finset.mem_univ j, hx⟩) (htj_mem j)
    let ev : E →L[ℝ] (s → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun y i => ⟪(i : E), y⟫_ℝ
          map_add' := fun y₁ y₂ => funext fun i => inner_add_right _ _ _
          map_smul' := fun c y => funext fun i => real_inner_smul_right _ _ _ }
    have hev_inj : Function.Injective ev := by
      intro y₁ y₂ heq
      have hy : ev (y₁ - y₂) = 0 := by rw [map_sub, heq, sub_self]
      have horth : ∀ x : E, ⟪x, y₁ - y₂⟫_ℝ = 0 := by
        intro x
        have hx : x ∈ Submodule.span ℝ (s : Set E) := by rw [htop]; trivial
        induction hx using Submodule.span_induction with
        | mem u hu => exact congrFun hy ⟨u, hu⟩
        | zero => simp
        | add u v _ _ ihu ihv => rw [inner_add_left, ihu, ihv, add_zero]
        | smul c u _ ihu => rw [real_inner_smul_left, ihu, mul_zero]
      exact sub_eq_zero.1 (inner_self_eq_zero.1 (horth (y₁ - y₂)))
    have hrange_closed : IsClosed (LinearMap.range (ev : E →ₗ[ℝ] (s → ℝ)) : Set (s → ℝ)) :=
      Submodule.closed_of_finiteDimensional _
    have : CompleteSpace (LinearMap.range (ev : E →ₗ[ℝ] (s → ℝ))) := hrange_closed.completeSpace_coe
    let evR : E →L[ℝ] LinearMap.range (ev : E →ₗ[ℝ] (s → ℝ)) := ev.codRestrict _ fun y => ⟨y, rfl⟩
    have hevR_bij : Function.Bijective evR :=
      ⟨fun a b h => hev_inj (congrArg Subtype.val h), fun ⟨_, y, rfl⟩ => ⟨y, rfl⟩⟩
    let eqv : E ≃L[ℝ] LinearMap.range (ev : E →ₗ[ℝ] (s → ℝ)) :=
      (LinearEquiv.ofBijective evR.toLinearMap hevR_bij).toContinuousLinearEquivOfContinuous evR.continuous
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
    refine ⟨‖eqv.symm.toContinuousLinearMap‖, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hev_le : ‖evR y‖ ≤ 1 := by
      change ‖ev y‖ ≤ 1
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      change |⟪(i : E), y⟫_ℝ| ≤ 1
      exact hy i.1 (hs_sub i.2)
    have h1 : ‖y‖ ≤ ‖eqv.symm.toContinuousLinearMap‖ * ‖evR y‖ := by
      have h2 := eqv.symm.toContinuousLinearMap.le_opNorm (evR y)
      have h3 : eqv.symm.toContinuousLinearMap (evR y) = y := eqv.symm_apply_apply y
      rwa [h3] at h2
    exact h1.trans (mul_le_of_le_one_right (norm_nonneg eqv.symm.toContinuousLinearMap) hev_le)
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨M, N, u, c, hball_sub, hu_spec, -, hdecomp⟩ :=
    hJohn d K hK_comp hK_conv hK_symm hK_int
  -- Define `L := (M.symm)† : E ≃L[ℝ] E` with inverse `M†`.
  let Lclm : E →L[ℝ] E := (M.symm : E →L[ℝ] E)†
  let Linvclm : E →L[ℝ] E := (M : E →L[ℝ] E)†
  have hL_left : ∀ x : E, Linvclm (Lclm x) = x := fun x =>
    ext_inner_right ℝ fun z => by
      change ⟪((M : E →L[ℝ] E)†) (((M.symm : E →L[ℝ] E)†) x), z⟫_ℝ = ⟪x, z⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (⟪x, ·⟫_ℝ) (M.symm_apply_apply z)
  have hL_right : ∀ x : E, Lclm (Linvclm x) = x := fun x =>
    ext_inner_right ℝ fun z => by
      change ⟪((M.symm : E →L[ℝ] E)†) (((M : E →L[ℝ] E)†) x), z⟫_ℝ = ⟪x, z⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (⟪x, ·⟫_ℝ) (M.apply_symm_apply z)
  let L : E ≃L[ℝ] E :=
    { toFun := Lclm, invFun := Linvclm, left_inv := hL_left, right_inv := hL_right,
      map_add' := map_add Lclm, map_smul' := map_smul Lclm,
      continuous_toFun := Lclm.continuous, continuous_invFun := Linvclm.continuous }
  have hL_adj : ∀ x z : E, ⟪L x, z⟫_ℝ = ⟪x, M.symm z⟫_ℝ := fun x z =>
    ContinuousLinearMap.adjoint_inner_left (M.symm : E →L[ℝ] E) z x
  have hL_le1 : ∀ x ∈ S, ‖L x‖ ≤ 1 := by
    intro x hx
    by_cases h0 : L x = 0
    · rw [h0, norm_zero]; exact zero_le_one
    have hpos : 0 < ‖L x‖ := norm_pos_iff.2 h0
    set z : E := ‖L x‖⁻¹ • L x
    have hz1 : ‖z‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    obtain ⟨y, hyK, hyz⟩ := hball_sub z hz1
    have hinner : ⟪L x, z⟫_ℝ = ‖L x‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hpos.ne', one_mul]
    rw [← hinner, hL_adj, ← hyz, M.symm_apply_apply]
    exact (le_abs_self _).trans (hyK x hx)
  refine ⟨L, N, u, c, hL_le1, fun i => ⟨?_, (hu_spec i).2.1, (hu_spec i).2.2⟩, hdecomp⟩
  -- Show `u i ∈ L '' S` via `(1 + 1/(n+1)) • u i ∉ M '' K` + compactness of `S`!
  have hnot_in : ∀ n : ℕ, ((1 : ℝ) + 1 / ((n : ℝ) + 1)) • u i ∉ M '' K := by
    intro n hmem
    have hnot_int : u i ∉ interior (M '' K) := (hu_spec i).1.2
    apply hnot_int
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hMK_conv : Convex ℝ (M '' K) := hK_conv.linear_image M.toLinearMap
    have hball : Metric.ball (u i) (ε / (1 + ε)) ⊆ M '' K := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      set w : E := ((1 + ε) / ε) • (z - u i)
      have hw1 : ‖w‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1 : (1 + ε) / ε * ‖z - u i‖ ≤ (1 + ε) / ε * (ε / (1 + ε)) :=
          mul_le_mul_of_nonneg_left hz.le (by positivity)
        have h2 : (1 + ε) / ε * (ε / (1 + ε)) = 1 := by field_simp
        linarith
      have hcomb : z = (1 / (1 + ε)) • (((1 : ℝ) + ε) • u i) + (ε / (1 + ε)) • w := by
        dsimp [w]
        rw [smul_smul, smul_smul, show 1 / (1 + ε) * (1 + ε) = 1 by field_simp,
          show ε / (1 + ε) * ((1 + ε) / ε) = 1 by field_simp, one_smul, one_smul]
        abel
      rw [hcomb]
      exact hMK_conv hmem (hball_sub w hw1) (by positivity) (by positivity) (by field_simp)
    exact interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
  have hex_x : ∀ n : ℕ, ∃ x ∈ S, 1 < ((1 : ℝ) + 1 / ((n : ℝ) + 1)) * |⟪L x, u i⟫_ℝ| := by
    intro n
    have hnotK : M.symm (((1 : ℝ) + 1 / ((n : ℝ) + 1)) • u i) ∉ K := fun hK =>
      hnot_in n ⟨_, hK, M.apply_symm_apply _⟩
    change ¬ ∀ x ∈ S, |⟪x, M.symm (((1 : ℝ) + 1 / ((n : ℝ) + 1)) • u i)⟫_ℝ| ≤ 1 at hnotK
    push Not at hnotK
    obtain ⟨x, hxS, hgt⟩ := hnotK
    refine ⟨x, hxS, ?_⟩
    rw [← hL_adj, real_inner_smul_right, abs_mul, abs_of_pos (by positivity)] at hgt
    exact hgt
  choose xn hxnS hxn_gt using hex_x
  obtain ⟨x, hxS, φ, hφ_mono, hφ_lim⟩ := hS_comp.tendsto_subseq hxnS
  have hge1 : 1 ≤ |⟪L x, u i⟫_ℝ| := by
    have hlim_lhs : Tendsto (fun k => ((1 : ℝ) + 1 / (((φ k : ℕ) : ℝ) + 1)) * |⟪L (xn (φ k)), u i⟫_ℝ|)
        atTop (𝓝 (1 * |⟪L x, u i⟫_ℝ|)) := by
      have h1 : Tendsto (fun k => (1 : ℝ) + 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      rw [add_zero] at h1
      have h2 : Tendsto (fun k => |⟪L (xn (φ k)), u i⟫_ℝ|) atTop (𝓝 |⟪L x, u i⟫_ℝ|) :=
        (((L.continuous.tendsto x).comp hφ_lim).inner tendsto_const_nhds).abs
      exact h1.mul h2
    rw [one_mul] at hlim_lhs
    exact ge_of_tendsto hlim_lhs (Eventually.of_forall fun k => (hxn_gt (φ k)).le)
  have hLx_le1 : ‖L x‖ ≤ 1 := hL_le1 x hxS
  have hui1 : ‖u i‖ = 1 := (hu_spec i).2.1
  by_cases hsign : 0 ≤ ⟪L x, u i⟫_ℝ
  · rw [abs_of_nonneg hsign] at hge1
    have hsq0 : ‖L x - u i‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hui1, one_pow]
      nlinarith [norm_nonneg (L x), hLx_le1, hge1]
    have heq : L x = u i := sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (L x - u i)]))
    exact ⟨x, hxS, heq⟩
  · push Not at hsign
    rw [abs_of_neg hsign] at hge1
    have hsq0 : ‖L x + u i‖ ^ 2 ≤ 0 := by
      rw [norm_add_sq_real, hui1, one_pow]
      nlinarith [norm_nonneg (L x), hLx_le1, hge1]
    have heq : L (-x) = u i := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_right (norm_eq_zero.1 (by nlinarith [norm_nonneg (L x + u i)])) |>.symm
    exact ⟨-x, hS_symm x hxS, heq⟩

/-- **John trace bound (Step 2 of Theorem B1(2)):** Given `d ≥ 4` and unit vectors `u : Fin N → ℝ^d`
with positive weights `c_i > 0` decomposing `I_d`, there exist a contact point `u_*` and
`m = d - 3` linearly independent contact points `u_1, ..., u_m` with `‖u_j ± u_*‖ > 1`. -/
theorem exists_good_contact_points {d N : ℕ} (hd : 4 ≤ d)
    {u : Fin N → EuclideanSpace ℝ (Fin d)} {c : Fin N → ℝ}
    (hu : ∀ i, ‖u i‖ = 1 ∧ 0 < c i)
    (hdecomp : ∀ x : EuclideanSpace ℝ (Fin d), ∑ i : Fin N, (c i * ⟪u i, x⟫_ℝ) • u i = x) :
    ∃ (iStar : Fin N) (idx : Fin (d - 3) → Fin N),
      LinearIndependent ℝ (fun j => u (idx j)) ∧
      ∀ j : Fin (d - 3), |⟪u iStar, u (idx j)⟫_ℝ| < 1 / 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    let e0 : E := EuclideanSpace.single ⟨0, by omega⟩ 1
    have h1 := hdecomp e0
    simp at h1
    have hnorm := congrArg norm h1
    simp [e0] at hnorm
  let iStar : Fin N := ⟨0, hN_pos⟩
  let uStar : E := u iStar
  have huStar1 : ‖uStar‖ = 1 := (hu iStar).1
  let good : Finset (Fin N) := Finset.univ.filter fun i => |⟪uStar, u i⟫_ℝ| < 1 / 2
  let bad : Finset (Fin N) := Finset.univ.filter fun i => 1 / 2 ≤ |⟪uStar, u i⟫_ℝ|
  have hsum_bad : ∑ i ∈ bad, c i < 4 := by
    have h1 : (1 : ℝ) = ∑ i : Fin N, c i * ⟪uStar, u i⟫_ℝ ^ 2 := by
      have hdec := hdecomp uStar
      have hin := congrArg (fun z : E => ⟪z, uStar⟫_ℝ) hdec
      rw [real_inner_self_eq_norm_sq, huStar1, one_pow, sum_inner] at hin
      rw [← hin]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, real_inner_comm (u i) uStar, sq]; ring
    have hiStar_bad : iStar ∈ bad := by
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [real_inner_self_eq_norm_sq, huStar1, one_pow, abs_one]; norm_num
    have hsplit : ∑ i ∈ bad, c i * ⟪uStar, u i⟫_ℝ ^ 2 =
        c iStar + ∑ i ∈ bad.erase iStar, c i * ⟪uStar, u i⟫_ℝ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ hiStar_bad]
      congr 1
      rw [real_inner_self_eq_norm_sq, huStar1, one_pow, one_pow, mul_one]
    have hle1 : ∑ i ∈ bad, c i * ⟪uStar, u i⟫_ℝ ^ 2 ≤ 1 := by
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ bad) fun i _ _ =>
        mul_nonneg (hu i).2.le (sq_nonneg _)
    have hge_q : (1 / 4 : ℝ) * ∑ i ∈ bad.erase iStar, c i ≤
        ∑ i ∈ bad.erase iStar, c i * ⟪uStar, u i⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hbad : 1 / 2 ≤ |⟪uStar, u i⟫_ℝ| := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).2
      have hsq : (1 / 4 : ℝ) ≤ ⟪uStar, u i⟫_ℝ ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hbad 2
        rw [sq_abs] at this; linarith
      have hc0 : 0 ≤ c i := (hu i).2.le
      nlinarith
    have htot_bad : ∑ i ∈ bad, c i = c iStar + ∑ i ∈ bad.erase iStar, c i :=
      (Finset.add_sum_erase _ _ hiStar_bad).symm
    have hcStar : 0 < c iStar := (hu iStar).2
    linarith
  -- Bound `codim(span (u '' good)) = finrank Wᗮ < 4` via `stdOrthonormalBasis` + Bessel's inequality!
  let W : Submodule ℝ E := Submodule.span ℝ (u '' (good : Set (Fin N)))
  let r : ℕ := Module.finrank ℝ (Wᗮ)
  have hr_lt4 : r < 4 := by
    let b := stdOrthonormalBasis ℝ (Wᗮ)
    have hr_real : (r : ℝ) ≤ ∑ i ∈ bad, c i := by
      have hsum1 : (r : ℝ) = ∑ j : Fin r, ⟪(b j : E), (b j : E)⟫_ℝ := by
        have h1 : ∀ j : Fin r, ⟪(b j : E), (b j : E)⟫_ℝ = 1 := fun j => by
          rw [real_inner_self_eq_norm_sq]
          change ‖b j‖ ^ 2 = 1
          rw [b.orthonormal.1 j, one_pow]
        simp_rw [h1]; simp
      have hsum2 : ∑ j : Fin r, ⟪(b j : E), (b j : E)⟫_ℝ =
          ∑ i : Fin N, c i * (∑ j : Fin r, ⟪u i, (b j : E)⟫_ℝ ^ 2) := by
        calc ∑ j : Fin r, ⟪(b j : E), (b j : E)⟫_ℝ
            = ∑ j : Fin r, ⟪∑ i : Fin N, (c i * ⟪u i, (b j : E)⟫_ℝ) • u i, (b j : E)⟫_ℝ := by
                refine Finset.sum_congr rfl fun j _ => ?_; rw [hdecomp (b j : E)]
          _ = ∑ j : Fin r, ∑ i : Fin N, c i * ⟪u i, (b j : E)⟫_ℝ ^ 2 := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [sum_inner]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [real_inner_smul_left, sq]; ring
          _ = ∑ i : Fin N, ∑ j : Fin r, c i * ⟪u i, (b j : E)⟫_ℝ ^ 2 := Finset.sum_comm
          _ = ∑ i : Fin N, c i * (∑ j : Fin r, ⟪u i, (b j : E)⟫_ℝ ^ 2) := by
                refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hgood0 : ∀ i ∈ good, ∑ j : Fin r, ⟪u i, (b j : E)⟫_ℝ ^ 2 = 0 := fun i hi => by
        refine Finset.sum_eq_zero fun j _ => ?_
        have huW : u i ∈ W := Submodule.subset_span ⟨i, hi, rfl⟩
        have horth : ⟪u i, (b j : E)⟫_ℝ = 0 := (b j).2 (u i) huW
        rw [horth, zero_pow two_ne_zero]
      have huniv : Finset.univ = good ∪ bad := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, good, bad, Finset.mem_filter, true_and]
        exact iff_of_true trivial (lt_or_ge _ _)
      have hdisj : Disjoint good bad := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [good, bad, Finset.mem_filter] at h1 h2; linarith
      rw [hsum1, hsum2, huniv, Finset.sum_union hdisj]
      have hg0 : ∑ i ∈ good, c i * (∑ j : Fin r, ⟪u i, (b j : E)⟫_ℝ ^ 2) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hgood0 i hi, mul_zero]
      rw [hg0, zero_add]
      refine Finset.sum_le_sum fun i _ => ?_
      have hbess : ∑ j : Fin r, ⟪u i, (b j : E)⟫_ℝ ^ 2 ≤ ‖u i‖ ^ 2 := by
        have h1 : Orthonormal ℝ (fun j : Fin r => (b j : E)) :=
          ⟨fun j => b.orthonormal.1 j, fun j₁ j₂ hne => b.orthonormal.2 hne⟩
        simpa [real_inner_comm] using h1.sum_inner_products_le (u i)
      rw [(hu i).1, one_pow] at hbess
      exact mul_le_of_le_one_right (hu i).2.le hbess
    exact_mod_cast (hr_real.trans_lt hsum_bad)
  have hW_ge : d - 3 ≤ Module.finrank ℝ W := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    have hE : Module.finrank ℝ E = d := by simp [E]
    change Module.finrank ℝ W + r = Module.finrank ℝ E at hadd
    omega
  -- Extract `d - 3` linearly independent points from `u '' good`!
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (u '' (good : Set (Fin N)))
  have : Fintype s := ((good.finite_toSet.image u).subset hs_sub).fintype
  have hs_card : d - 3 ≤ Fintype.card s := by
    have h1 : Module.finrank ℝ W = Fintype.card s := by
      have h2 := finrank_span_eq_card hs_li
      rwa [Subtype.range_coe, hs_span] at h2
    omega
  let emb : Fin (d - 3) ↪ s :=
    (Fin.castLEOrderEmb hs_card).toEmbedding.trans (Fintype.equivFin s).symm.toEmbedding
  have hpick : ∀ j : Fin (d - 3), ∃ i ∈ good, u i = (emb j).1 := fun j =>
    hs_sub (emb j).2
  choose idx hidx_good hidx_eq using hpick
  refine ⟨iStar, idx, ?_, fun j => (Finset.mem_filter.1 (hidx_good j)).2⟩
  have hcomp : (fun j : Fin (d - 3) => u (idx j)) = (fun x : s => (x : E)) ∘ emb :=
    funext hidx_eq
  rw [hcomp]
  exact hs_li.comp emb emb.injective

end LownerAndTrace

section JointApproxSpec

/-- Joint approximate point spectrum `Σ ⊆ ℝ^d` of `d` operators on a complex Hilbert space. -/
def jointApproxSpec {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (A : Fin d → (H →L[ℂ] H)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {μ | ∀ ε > (0 : ℝ), ∃ v : H, ‖v‖ = 1 ∧
    ∀ a : Fin d, ‖(A a - ((μ a : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v‖ < ε}

theorem isCompact_jointApproxSpec {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (A : Fin d → (H →L[ℂ] H)) : IsCompact (jointApproxSpec A) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro μ hμ
    simp only [Set.mem_compl_iff, jointApproxSpec, Set.mem_ofPred_eq, not_forall, not_exists,
      not_and, not_lt] at hμ
    obtain ⟨ε, hε, hno⟩ := hμ
    refine ⟨ε / 2, half_pos hε, fun ν hν hνmem => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hν
    obtain ⟨v, hv1, hv⟩ := hνmem (ε / 2) (half_pos hε)
    obtain ⟨a, ha⟩ := hno v hv1
    have hcoord : |ν a - μ a| < ε / 2 := by
      have hle : |ν a - μ a| ≤ ‖ν - μ‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ν - μ) a
      exact hle.trans_lt hν
    have htri : (A a - ((μ a : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v =
        (A a - ((ν a : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v + (((ν a - μ a : ℝ) : ℂ) • v) := by
      simp [sub_apply, smul_apply, one_apply_eq_self, sub_smul]
    have hlt : ‖(A a - ((μ a : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v‖ < ε := by
      rw [htri]
      calc ‖(A a - ((ν a : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v + (((ν a - μ a : ℝ) : ℂ) • v)‖
          ≤ ‖(A a - ((ν a : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v‖ + ‖((ν a - μ a : ℝ) : ℂ) • v‖ :=
            norm_add_le _ _
        _ = ‖(A a - ((ν a : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v‖ + |ν a - μ a| := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hv1, mul_one]
        _ < ε / 2 + ε / 2 := add_lt_add (hv a) hcoord
        _ = ε := add_halves ε
    linarith
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    set R : ℝ := ∑ a : Fin d, ‖A a‖
    refine ⟨R, fun μ hμ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ a : Fin d, |μ a| ≤ ‖A a‖ := fun a => by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨v, hv1, hv⟩ := hμ ε hε
      have htri : ((μ a : ℝ) : ℂ) • v = A a v - (A a - ((μ a : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v := by
        simp [sub_apply, smul_apply, one_apply_eq_self]
      have h1 := norm_sub_le (A a v) ((A a - ((μ a : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v)
      rw [← htri, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv1, mul_one] at h1
      have hAv : ‖A a v‖ ≤ ‖A a‖ := by simpa [hv1] using (A a).le_opNorm v
      linarith [hv a]
    have hsq : ‖μ‖ ^ 2 ≤ R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ a : Fin d, ‖μ a‖ ^ 2 ≤ ∑ a : Fin d, ‖A a‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord a) 2
      have h2 : ∑ a : Fin d, ‖A a‖ ^ 2 ≤ (∑ a : Fin d, ‖A a‖) ^ 2 := by
        have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun a : Fin d => ‖A a‖)
          (fun a _ => norm_nonneg _)
        exact this
      exact h1.trans h2
    exact (sq_le_sq₀ (norm_nonneg μ) (Finset.sum_nonneg fun a _ => norm_nonneg _)).1 hsq

/-- For `H_a = -i opC K_a` on `Hc H`, `jointApproxSpec H_a` is centrally symmetric (`-Σ = Σ`). -/
theorem jointApproxSpec_neg_mem_of_opC
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℕ} (K : Fin d → (H →L[ℝ] H))
    {μ : EuclideanSpace ℝ (Fin d)}
    (hμ : μ ∈ jointApproxSpec (fun a => (-Complex.I) • Hc.opC (K a))) :
    -μ ∈ jointApproxSpec (fun a => (-Complex.I) • Hc.opC (K a)) := by
  intro ε hε
  obtain ⟨v, hv1, hv⟩ := hμ ε hε
  refine ⟨Hc.conjHc v, by rw [Hc.norm_conjHc, hv1], fun a => ?_⟩
  have heq : (((-Complex.I) • Hc.opC (K a) - (((-μ) a : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H)) (Hc.conjHc v)) =
      -(Hc.conjHc (((-Complex.I) • Hc.opC (K a) - ((μ a : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H)) v)) := by
    apply Hc.ext
    · change ((-Complex.I).re • K a v.re - (-Complex.I).im • K a (-v.im)) -
          ((((-μ) a : ℝ) : ℂ).re • v.re - (((-μ) a : ℝ) : ℂ).im • (-v.im)) =
        -(((-Complex.I).re • K a v.re - (-Complex.I).im • K a v.im) -
          (((μ a : ℝ) : ℂ).re • v.re - ((μ a : ℝ) : ℂ).im • v.im))
      simp [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, map_neg]; abel
    · change ((-Complex.I).im • K a v.re + (-Complex.I).re • K a (-v.im)) -
          ((((-μ) a : ℝ) : ℂ).im • v.re + (((-μ) a : ℝ) : ℂ).re • (-v.im)) =
        -(-(((-Complex.I).im • K a v.re + (-Complex.I).re • K a v.im) -
          (((μ a : ℝ) : ℂ).im • v.re + ((μ a : ℝ) : ℂ).re • v.im)))
      simp [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, smul_neg]; abel
  rw [heq, norm_neg, Hc.norm_conjHc]
  exact hv a

/-- If `d` commuting self-adjoint operators `A : Fin d → (H →L[ℂ] H)` are `ℝ`-linearly
independent, then `jointApproxSpec A` spans `EuclideanSpace ℝ (Fin d)`. -/
theorem span_jointApproxSpec_eq_top
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hSpec : SpectralProjectionSelfAdjoint.{u}) {d : ℕ}
    (A : Fin d → (H →L[ℂ] H))
    (hA_adj : ∀ a, (A a)† = A a)
    (hA_comm : ∀ a b, A a * A b = A b * A a)
    (hA_li : ∀ c : EuclideanSpace ℝ (Fin d), (∑ a : Fin d, (c a : ℂ) • A a) = 0 → c = 0) :
    Submodule.span ℝ (jointApproxSpec A) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro c hc
  by_contra hc_ne
  let Ac : H →L[ℂ] H := ∑ a : Fin d, (c a : ℂ) • A a
  have hAc_ne : Ac ≠ 0 := fun h0 => hc_ne (hA_li c h0)
  have hAc_adj : Ac† = Ac := by
    simp only [Ac, map_sum, map_smulₛₗ, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun a _ => by rw [hA_adj a]
  have hAc_comm : ∀ a : Fin d, A a * Ac = Ac * A a := fun a => by
    simp only [Ac, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun b _ => by rw [hA_comm a b]
  have hAc_pos : 0 < ‖Ac‖ := norm_pos_iff.2 hAc_ne
  -- Choose a nonzero spectral projection `Q₀` of `Ac` where `|Re ⟪Ac v, v⟫| ≥ (‖Ac‖ / 2) ‖v‖²`!
  obtain ⟨Ppos, hPp1, hPp2, hPp_comm, hPp_le, hPp_ge⟩ := hSpec ℂ H Ac hAc_adj (‖Ac‖ / 2)
  obtain ⟨Pneg, hPn1, hPn2, hPn_comm, hPn_le, hPn_ge⟩ := hSpec ℂ H Ac hAc_adj (-(‖Ac‖ / 2))
  have h1Pp_or_Pn : ((1 : H →L[ℂ] H) - Ppos) ≠ 0 ∨ Pneg ≠ 0 := by
    by_contra h0; push Not at h0
    have hPpos1 : Ppos = 1 := (sub_eq_zero.1 h0.1).symm
    have hPneg0 : Pneg = 0 := h0.2
    have hquad : ∀ v : H, |RCLike.re ⟪Ac v, v⟫_ℂ| ≤ (‖Ac‖ / 2) * ‖v‖ ^ 2 := fun v => by
      rw [abs_le]
      exact ⟨by have := hPn_ge v; rw [hPneg0, sub_zero, one_apply_eq_self] at this; linarith,
             by have := hPp_le v; rw [hPpos1, one_apply_eq_self] at this; exact this⟩
    have hle := norm_le_of_selfAdjoint_quad_bound hAc_adj (by positivity) hquad
    linarith
  have hQ0_ex : ∃ Q₀ : H →L[ℂ] H, IsOrthProj Q₀ ∧ (∀ a, Q₀ * A a = A a * Q₀) ∧
      Q₀ ≠ 0 ∧ ∀ v : H, (‖Ac‖ / 2) * ‖Q₀ v‖ ^ 2 ≤ |RCLike.re ⟪Ac (Q₀ v), Q₀ v⟫_ℂ| := by
    rcases h1Pp_or_Pn with h1 | h2
    · refine ⟨1 - Ppos, isOrthProj_one_sub ⟨hPp1, hPp2⟩, fun a => ?_, h1, fun v =>
        (hPp_ge v).trans (le_abs_self _)⟩
      have hc := hPp_comm (A a) (hAc_comm a)
      simp [sub_mul, mul_sub, hc]
    · refine ⟨Pneg, ⟨hPn1, hPn2⟩, fun a => (hPn_comm (A a) (hAc_comm a)).symm, h2, fun v => ?_⟩
      have := hPn_le v
      exact (show (‖Ac‖ / 2) * ‖Pneg v‖ ^ 2 ≤ -RCLike.re ⟪Ac (Pneg v), Pneg v⟫_ℂ by linarith).trans
        (neg_le_abs _)
  obtain ⟨Q₀, hQ₀_proj, hQ₀_comm, hQ₀_ne, hQ₀_low⟩ := hQ0_ex
  have hsub : ∀ Q P : H →L[ℂ] H, IsOrthProj Q → IsOrthProj P → Q * P = P * Q →
      Q ≠ 0 → Q * P ≠ 0 ∨ Q * ((1 : H →L[ℂ] H) - P) ≠ 0 := by
    intro Q P _ _ _ hQ0
    by_contra h; push Not at h; apply hQ0
    calc Q = Q * P + Q * ((1 : H →L[ℂ] H) - P) := by noncomm_ring
      _ = 0 := by rw [h.1, h.2, add_zero]
  obtain ⟨μ0, hμ0⟩ := exists_joint_approx_spectrum_of_subadditive hSpec A hA_adj hA_comm
    hQ₀_proj hQ₀_comm (fun Q => Q ≠ 0) hsub hQ₀_ne
  let μ : EuclideanSpace ℝ (Fin d) := WithLp.equiv 2 (Fin d → ℝ) |>.symm μ0
  have hμ_mem : μ ∈ jointApproxSpec A := by
    intro ε hε
    obtain ⟨Q, hQ_proj, -, -, hQ_ne, hQ_loc⟩ := hμ0 (ε / 2) (half_pos hε)
    have hex : ∃ w : H, Q w ≠ 0 := by by_contra h; push Not at h; exact hQ_ne (by ext w; exact h w)
    obtain ⟨w, hw⟩ := hex
    let v : H := ((‖Q w‖⁻¹ : ℝ) : ℂ) • Q w
    have hQv : Q v = v := by simp only [v, map_smul]; congr 1; exact DFunLike.congr_fun hQ_proj.1 w
    have hv1 : ‖v‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.2 hw),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
    refine ⟨v, hv1, fun a => ?_⟩
    have h1 := hQ_loc a v; rw [hQv, hv1, mul_one] at h1
    exact h1.trans_lt (half_lt_self hε)
  have horth_c : ⟪c, μ⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hc μ (Submodule.subset_span hμ_mem)
  -- On `Q ≤ Q₀`, `‖Ac v‖ = ‖(Ac - ⟪c, μ⟫) v‖ ≤ (∑ |c a|) ε`, contradicting `‖Ac v‖ ≥ ‖Ac‖ / 2`!
  set Csum : ℝ := ∑ a : Fin d, |c a|
  set ε : ℝ := (‖Ac‖ / 4) / (Csum + 1)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨Q, hQ_proj, hQ_leQ0, -, hQ_ne, hQ_loc⟩ := hμ0 ε hε_pos
  have hex : ∃ w : H, Q w ≠ 0 := by by_contra h; push Not at h; exact hQ_ne (by ext w; exact h w)
  obtain ⟨w, hw⟩ := hex
  let v : H := ((‖Q w‖⁻¹ : ℝ) : ℂ) • Q w
  have hQv : Q v = v := by simp only [v, map_smul]; congr 1; exact DFunLike.congr_fun hQ_proj.1 w
  have hQ0v : Q₀ v = v := by
    have : Q₀ (Q v) = Q v := DFunLike.congr_fun hQ_leQ0 v
    rwa [hQv] at this
  have hv1 : ‖v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.2 hw),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have hlow : ‖Ac‖ / 2 ≤ ‖Ac v‖ := by
    have h1 := hQ₀_low v; rw [hQ0v, hv1, one_pow, mul_one] at h1
    have h2 : |RCLike.re ⟪Ac v, v⟫_ℂ| ≤ ‖Ac v‖ := by
      calc |RCLike.re ⟪Ac v, v⟫_ℂ| ≤ ‖⟪Ac v, v⟫_ℂ‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖Ac v‖ * ‖v‖ := norm_inner_le_norm _ _
        _ = ‖Ac v‖ := by rw [hv1, mul_one]
    linarith
  have hhi : ‖Ac v‖ ≤ Csum * ε := by
    have hsum_cμ : (∑ a : Fin d, (c a : ℂ) * (μ0 a : ℂ)) = 0 := by
      have hreal : ∑ a : Fin d, c a * μ0 a = 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, μ, dotProduct, mul_comm] using horth_c
      exact_mod_cast hreal
    have hAc_eq : Ac v = ∑ a : Fin d, (c a : ℂ) • ((A a - ((μ0 a : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v) := by
      simp only [Ac, FunLike.coe_sum, Finset.sum_apply, smul_apply, sub_apply,
        one_apply_eq_self, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul,
        hsum_cμ, zero_smul, sub_zero]
    rw [hAc_eq]
    calc ‖∑ a : Fin d, (c a : ℂ) • ((A a - ((μ0 a : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v)‖
        ≤ ∑ a : Fin d, ‖(c a : ℂ) • ((A a - ((μ0 a : ℝ) : ℂ) • (1 : H →L[ℂ] H)) v)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a : Fin d, |c a| * ε := Finset.sum_le_sum fun a _ => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          have h1 := hQ_loc a v; rw [hQv, hv1, mul_one] at h1
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = Csum * ε := (Finset.sum_mul _ _ _).symm
  have hCε : Csum * ε < ‖Ac‖ / 2 := by
    have hC0 : 0 ≤ Csum := Finset.sum_nonneg fun a _ => abs_nonneg _
    dsimp [ε]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end JointApproxSpec

section MainB1

open BanachUltrapower

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

set_option maxHeartbeats 2000000 in
/-- **Theorem B1(2) (Quantitative Center Bound):** On a complete uniformly smooth real Banach
space `X` (`dim X ≥ 2`) with a norm-closed Lie subalgebra `g ⊆ Z(X)` acting `Λ₀`-uniformly
infinitesimally transitively on `S_X`, if `k := finrank (derivedSet (isotropySet g x₀)) < ∞`,
then `finrank (centerSet (isotropySet g x₀)) ≤ k / 2 + 3`. -/
theorem center_dim_le_of_derived_finite
    (hdim : 1 < Module.rank ℝ X)
    (hUS : IsUniformlySmooth X)
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀)
    {g : Set (X →L[ℝ] X)} (hg_lie : IsNormClosedLieSubalgebra g)
    (hg_skew : ∀ S ∈ g, IsExpSkewHermitian S)
    (hg_uit : IsUniformInfTransitive g Λ₀)
    {x₀ : X} (hx₀ : ‖x₀‖ = 1)
    (hDfin : Module.Finite ℝ (lieSubmodule (derivedSet (isotropySet g x₀))
      (isNormClosedLieSubalgebra_derivedSet (isNormClosedLieSubalgebra_isotropySet hg_lie))))
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hJohn : JohnEllipsoidContact) :
    Module.Finite ℝ (lieSubmodule (centerSet (isotropySet g x₀))
      (isNormClosedLieSubalgebra_centerSet (isNormClosedLieSubalgebra_isotropySet hg_lie))) ∧
    Module.finrank ℝ (lieSubmodule (centerSet (isotropySet g x₀))
      (isNormClosedLieSubalgebra_centerSet (isNormClosedLieSubalgebra_isotropySet hg_lie))) ≤
      Module.finrank ℝ (lieSubmodule (derivedSet (isotropySet g x₀))
        (isNormClosedLieSubalgebra_derivedSet (isNormClosedLieSubalgebra_isotropySet hg_lie))) / 2 + 3 := by
  let kIso := isotropySet g x₀
  have hk_lie : IsNormClosedLieSubalgebra kIso := isNormClosedLieSubalgebra_isotropySet hg_lie
  let dSub := lieSubmodule (derivedSet kIso) (isNormClosedLieSubalgebra_derivedSet hk_lie)
  let zSub := lieSubmodule (centerSet kIso) (isNormClosedLieSubalgebra_centerSet hk_lie)
  set k : ℕ := Module.finrank ℝ dSub
  set d : ℕ := k / 2 + 4
  have hd4 : 4 ≤ d := by omega
  -- If we prove `¬ ∃ K : Fin d → zSub, LinearIndependent ℝ K`, then `zSub` is finite-dim with `finrank ≤ d - 1 = k / 2 + 3`!
  suffices hno_d : ¬ ∃ K : Fin d → zSub, LinearIndependent ℝ K by
    have hfin : Module.Finite ℝ zSub := by
      by_contra hinf
      -- Infinite-dim vector space contains `d` linearly independent vectors!
      have hstep : ∀ n : ℕ, ∃ v : Fin n → zSub, LinearIndependent ℝ v := fun n => by
        induction n with
        | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
        | succ n ih =>
          obtain ⟨v, hv⟩ := ih
          have hne : Submodule.span ℝ (Set.range v) ≠ ⊤ := fun htop => by
            apply hinf
            have : Module.Finite ℝ (Submodule.span ℝ (Set.range v)) :=
              Module.Finite.span_of_finite ℝ (Set.finite_range v)
            rw [htop] at this; exact Module.Finite.equiv Submodule.topEquiv
          have hex : ∃ w : zSub, w ∉ Submodule.span ℝ (Set.range v) := by
            by_contra hall; push Not at hall; apply hne; rw [Submodule.eq_top_iff']; exact hall
          obtain ⟨w, hw⟩ := hex
          refine ⟨Fin.snoc v w, ?_⟩
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hlast : c (Fin.last n) = 0 := by
            by_contra h0
            apply hw
            rw [Fin.sum_univ_castSucc] at hc
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
            have hw_eq : w = ∑ i : Fin n, (-(c i.castSucc / c (Fin.last n))) • v i := by
              have h1 := eq_neg_of_add_eq_zero_right hc
              have h2 := congrArg (fun q => (c (Fin.last n))⁻¹ • q) h1
              simp only [smul_smul, inv_mul_cancel₀ h0, one_smul, Finset.smul_sum,
                ← Finset.sum_neg_distrib, ← neg_smul] at h2
              rw [h2]; refine Finset.sum_congr rfl fun i _ => by congr 1; ring
            rw [hw_eq]
            exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          rw [Fin.sum_univ_castSucc] at hc
          simp only [Fin.snoc_castSucc, Fin.snoc_last, hlast, zero_smul, add_zero] at hc
          have hprev := Fintype.linearIndependent_iff.1 hv (fun i => c i.castSucc) hc
          intro j; refine Fin.lastCases hlast (fun i => hprev i) j
      exact hno_d (hstep d)
    refine ⟨hfin, ?_⟩
    by_contra hgt; push Not at hgt
    change k / 2 + 3 < Module.finrank ℝ zSub at hgt
    have := hfin
    let b := Module.finBasis ℝ zSub
    have hd_le : d ≤ Module.finrank ℝ zSub := by omega
    let K : Fin d → zSub := fun i => b (Fin.castLE hd_le i)
    exact hno_d ⟨K, b.linearIndependent.comp (Fin.castLE hd_le) (Fin.castLE_injective hd_le)⟩
  -- Assume for contradiction that there exist `d = k / 2 + 4` linearly independent central elements `K_0, ..., K_{d-1}`!
  rintro ⟨Ksub, hKsub_li⟩
  let K : Fin d → (X →L[ℝ] X) := fun a => (Ksub a).1
  have hK_mem : ∀ a, K a ∈ centerSet kIso := fun a => (Ksub a).2
  have hK_li : LinearIndependent ℝ K := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    exact Fintype.linearIndependent_iff.1 hKsub_li c (Subtype.ext (by
      simpa [AddSubmonoidClass.coe_finsetSum] using hc))
  -- Osculating data at `x₀` via `exists_oscData`!
  obtain ⟨Λ', hΛ', hLT⟩ := isLipschitzTransitive_of_uit hdim hUS hΛ₀ hg_lie hg_skew hg_uit hBCH
  have : UniformConvexSpace X := uniformConvexSpace_of_lt hΛ' hLT hUC
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  have hF : ContDiffOn ℝ ⊤ (halfSq X) {y : X | y ≠ 0} := contDiffOn_halfSq hΛ' hLT hLTAnalytic
  obtain ⟨O⟩ := exists_oscData hΛ' hLT hF hx₀
  obtain ⟨J, hJ, -⟩ := lt_exists_J hLT
  have hd1_eq : d1F X x₀ = J x₀ := by
    rw [d1F_eq_norm_smul_J hLT hJ hx₀0, hx₀, inv_one, one_smul, one_smul]
  have hf1 : ‖d1F X x₀‖ ≤ 1 := by rw [hd1_eq]; exact (hJ x₀ hx₀).1
  have hfx1 : d1F X x₀ x₀ = 1 := by rw [hd1_eq]; exact (hJ x₀ hx₀).2
  let f₀ : X →L[ℝ] ℝ := d1F X x₀
  let V : Submodule ℝ X := LinearMap.ker (f₀ : X →ₗ[ℝ] ℝ)
  have hV_closed : IsClosed (V : Set X) := ContinuousLinearMap.isClosed_ker f₀
  have : CompleteSpace V := hV_closed.completeSpace_coe
  let HV : Submodule ℝ O.HE := V.map O.eX.toLinearMap
  have hHV_closed : IsClosed (HV : Set O.HE) := by
    have : (HV : Set O.HE) = O.eX.symm ⁻¹' (V : Set X) := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hy; exact ⟨O.eX.symm z, hy, O.eX.apply_symm_apply z⟩
    rw [this]; exact hV_closed.preimage O.eX.symm.continuous
  have : CompleteSpace HV := hHV_closed.completeSpace_coe
  let eVH : V ≃L[ℝ] HV :=
    { toFun := fun v => ⟨O.eX v.1, ⟨v.1, v.2, rfl⟩⟩
      invFun := fun z => ⟨O.eX.symm z.1, by
        obtain ⟨v, hv, heq⟩ := z.2
        have heq' : O.eX v = z.1 := heq
        rw [← heq', O.eX.symm_apply_apply]; exact hv⟩
      left_inv := fun v => Subtype.ext (O.eX.symm_apply_apply v.1)
      right_inv := fun z => Subtype.ext (O.eX.apply_symm_apply z.1)
      map_add' := fun a b => Subtype.ext (map_add O.eX a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul O.eX c a.1)
      continuous_toFun := Continuous.subtype_mk (O.eX.continuous.comp continuous_subtype_val)
        (fun v => ⟨v.1, v.2, rfl⟩)
      continuous_invFun := Continuous.subtype_mk (O.eX.symm.continuous.comp continuous_subtype_val)
        (fun z => by
          obtain ⟨v, hv, heq⟩ := z.2
          have heq' : O.eX v = z.1 := heq
          change O.eX.symm z.1 ∈ V
          rw [← heq', O.eX.symm_apply_apply]; exact hv) }
  have hf_skew : ∀ A : X →L[ℝ] X, IsExpSkewHermitian A → ∀ w : X,
      f₀ (A w) = -⟪O.eX (A x₀), O.eX w⟫_ℝ := fun A hA w => by
    rw [O.inner_eX]
    have h := d2F_skew hLT hF hA hx₀0 w
    rw [d2F_symm hF hx₀0 (A x₀) w]; linarith
  have hK_inv : ∀ A : X →L[ℝ] X, IsExpSkewHermitian A → A x₀ = 0 → ∀ y : X, f₀ (A y) = 0 :=
    fun A hA hAx y => by rw [hf_skew A hA y, hAx, map_zero, inner_zero_left, neg_zero]
  have hK_skew : ∀ A : X →L[ℝ] X, IsExpSkewHermitian A → A x₀ = 0 →
      ∀ u v : X, ⟪O.eX (A u), O.eX v⟫_ℝ + ⟪O.eX u, O.eX (A v)⟫_ℝ = 0 := fun A hA hAx u v => by
    rw [O.inner_eX, O.inner_eX]
    have h := d3F_skew hLT hF hA hx₀0 u v
    rw [hAx, map_zero, zero_add] at h
    rw [d2F_symm hF hx₀0 (A u) v]; linarith
  let toHV (A : X →L[ℝ] X) (hA : IsExpSkewHermitian A) (hAx : A x₀ = 0) : HV →L[ℝ] HV :=
    ((O.eX.toContinuousLinearMap.comp (A.comp O.eX.symm.toContinuousLinearMap)).comp
      HV.subtypeL).codRestrict HV (fun v => by
        obtain ⟨y, _, hy_eq⟩ := v.2
        exact ⟨A y, hK_inv A hA hAx y, by
          change O.eX (A y) = O.eX (A (O.eX.symm v.1))
          have hy_eq' : O.eX y = v.1 := hy_eq
          rw [← hy_eq', O.eX.symm_apply_apply]⟩)
  have htoHV_skew : ∀ A hA hAx, (toHV A hA hAx)† = -toHV A hA hAx := fun A hA hAx => by
    apply ContinuousLinearMap.ext; intro u; apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 := hK_skew A hA hAx (O.eX.symm u.1) (O.eX.symm v.1)
    rw [O.eX.apply_symm_apply, O.eX.apply_symm_apply] at h1
    change ⟪u.1, O.eX (A (O.eX.symm v.1))⟫_ℝ = ⟪-(O.eX (A (O.eX.symm u.1))), v.1⟫_ℝ
    rw [inner_neg_left]; linarith
  -- Step 2: Build `H_a := (-i) • opC (K_a|_V)` and apply polar Löwner contact + John trace bound!
  let KV : Fin d → (HV →L[ℝ] HV) := fun a => toHV (K a) (hg_skew _ (hK_mem a).1.1) (hK_mem a).1.2
  let H_op : Fin d → (Hc HV →L[ℂ] Hc HV) := fun a => (-Complex.I) • Hc.opC (KV a)
  have hH_adj : ∀ a, (H_op a)† = H_op a := fun a =>
    Hc.selfAdjoint_neg_I_smul_opC (htoHV_skew (K a) (hg_skew _ (hK_mem a).1.1) (hK_mem a).1.2)
  have hH_comm : ∀ a b, H_op a * H_op b = H_op b * H_op a := fun a b => by
    have hK_comm : KV a * KV b = KV b * KV a := by
      ext v
      change O.eX (K a (O.eX.symm (O.eX (K b (O.eX.symm v.1))))) =
        O.eX (K b (O.eX.symm (O.eX (K a (O.eX.symm v.1)))))
      rw [O.eX.symm_apply_apply, O.eX.symm_apply_apply]
      have h0 := (hK_mem a).2 (K b) (hK_mem b).1
      exact congrArg O.eX (DFunLike.congr_fun (sub_eq_zero.1 h0) (O.eX.symm v.1))
    have hop : Hc.opC (KV a) * Hc.opC (KV b) = Hc.opC (KV b) * Hc.opC (KV a) := by
      rw [← Hc.opC_mul, ← Hc.opC_mul, hK_comm]
    apply ContinuousLinearMap.ext; intro z
    simp only [H_op, mul_apply_eq_comp, smul_apply, map_smul]
    exact congrArg (fun w => (-Complex.I) • (-Complex.I) • w) (DFunLike.congr_fun hop z)
  have hH_li : ∀ c : EuclideanSpace ℝ (Fin d), (∑ a : Fin d, (c a : ℂ) • H_op a) = 0 → c = 0 := by
    intro c hc
    have hKV0 : (∑ a : Fin d, c a • KV a) = 0 := by
      ext v
      have h1 := DFunLike.congr_fun hc ⟨v, 0⟩
      have him := congrArg Hc.im h1
      have hcalc : ((∑ a : Fin d, (c a : ℂ) • H_op a) ⟨v, 0⟩).im = -((∑ a : Fin d, c a • KV a) v) := by
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, H_op]
        have hterm : ∀ a : Fin d, ((c a : ℂ) • ((-Complex.I) • (Hc.opC (KV a) ⟨v, 0⟩))).im = -(c a • KV a v) := fun a => by
          rw [smul_smul]
          change ((c a : ℂ) * (-Complex.I)).im • KV a v + ((c a : ℂ) * (-Complex.I)).re • KV a 0 = _
          simp [map_zero, neg_smul]
        have hsum_im : ∀ (s : Finset (Fin d)) (f : Fin d → Hc HV), (∑ a ∈ s, f a).im = ∑ a ∈ s, (f a).im := by
          intro s f; induction s using Finset.cons_induction with
          | empty => rfl
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg ((f a).im + ·) ih
        rw [hsum_im]; simp only [hterm, Finset.sum_neg_distrib]
      rw [hcalc] at him
      have h0 : (∑ a : Fin d, c a • KV a) v = 0 := neg_eq_zero.1 him
      exact congrArg Subtype.val h0
    have hK0 : (∑ a : Fin d, c a • K a) = 0 := by
      ext y
      have hy : y = f₀ y • x₀ + (y - f₀ y • x₀) := by abel
      rw [hy, map_add, map_smul]
      have hx0 : (∑ a : Fin d, c a • K a) x₀ = 0 := by
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]
        exact Finset.sum_eq_zero fun a _ => by rw [(hK_mem a).1.2, smul_zero]
      rw [hx0, smul_zero, zero_add]
      set v : HV := eVH ⟨y - f₀ y • x₀, by change f₀ _ = 0; simp [f₀, hfx1]⟩
      have hv_eq : y - f₀ y • x₀ = O.eX.symm v.1 := by simp [v, eVH]
      rw [hv_eq]
      apply O.eX.injective
      rw [zero_apply, map_zero]
      have h2 := congrArg Subtype.val (DFunLike.congr_fun hKV0 v)
      simpa [FunLike.coe_sum, Finset.sum_apply, smul_apply, KV, toHV, map_sum, map_smul] using h2
    ext a
    exact Fintype.linearIndependent_iff.1 hK_li c hK0 a
  let S_spec := jointApproxSpec H_op
  obtain ⟨L, N, u_pt, c_wt, hL_le1, hu_pt, hdecomp⟩ :=
    lowner_contact_of_compact_symm_span hJohn (isCompact_jointApproxSpec H_op)
      (fun _ h => jointApproxSpec_neg_mem_of_opC KV h) (span_jointApproxSpec_eq_top hSpecProj H_op hH_adj hH_comm hH_li)
  obtain ⟨iStar, idx, hidx_li, hidx_good⟩ :=
    exists_good_contact_points hd4 (fun i => ⟨(hu_pt i).2.1, (hu_pt i).2.2⟩) hdecomp
  -- Linearly transform `K` by `L` into `K' : Fin d → centerSet kIso` so `jointApproxSpec H' = L '' Σ ⊆ B₂^d`!
  let Mmat (a b : Fin d) : ℝ := (L (EuclideanSpace.single b 1)) a
  have hL_coord : ∀ (x : EuclideanSpace ℝ (Fin d)) (a : Fin d), (L x) a = ∑ b : Fin d, Mmat a b * x b := by
    intro x a
    have hx : x = ∑ b : Fin d, x b • EuclideanSpace.single b (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp only [map_smul, Mmat]
    change (∑ b : Fin d, x b • L (EuclideanSpace.single b 1)) a = _
    have hsum_app : ∀ (s : Finset (Fin d)) (f : Fin d → EuclideanSpace ℝ (Fin d)),
        (∑ b ∈ s, f b) a = ∑ b ∈ s, f b a := by
      intro s f; induction s using Finset.cons_induction with
      | empty => rfl
      | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (f b a + ·) ih
    rw [hsum_app]; refine Finset.sum_congr rfl fun b _ => by simp [mul_comm]
  let K' : Fin d → (X →L[ℝ] X) := fun a => ∑ b : Fin d, Mmat a b • K b
  have hK'_mem : ∀ a, K' a ∈ centerSet kIso := fun a => by
    have hcz := isNormClosedLieSubalgebra_centerSet hk_lie
    let czSub := lieSubmodule (centerSet kIso) hcz
    exact czSub.sum_mem fun b _ => czSub.smul_mem (Mmat a b) (hK_mem b)
  let KV' : Fin d → (HV →L[ℝ] HV) := fun a => toHV (K' a) (hg_skew _ (hK'_mem a).1.1) (hK'_mem a).1.2
  let H' : Fin d → (Hc HV →L[ℂ] Hc HV) := fun a => (-Complex.I) • Hc.opC (KV' a)
  have hc_zero_smul : ∀ v : Hc HV, (0 : ℂ) • v = 0 := fun v =>
    Hc.ext (by change (0 : ℝ) • v.re - (0 : ℝ) • v.im = 0; simp)
      (by change (0 : ℝ) • v.re + (0 : ℝ) • v.im = 0; simp)
  have hc_one_smul : ∀ v : Hc HV, (1 : ℂ) • v = v := fun v =>
    Hc.ext (by change (1 : ℝ) • v.re - (0 : ℝ) • v.im = v.re; simp)
      (by change (0 : ℝ) • v.re + (1 : ℝ) • v.im = v.im; simp)
  have hc_smul_zero : ∀ c : ℂ, c • (0 : Hc HV) = 0 := fun c =>
    Hc.ext (by change c.re • (0 : HV) - c.im • (0 : HV) = 0; simp)
      (by change c.im • (0 : HV) + c.re • (0 : HV) = 0; simp)
  have hc_smul_add : ∀ (c : ℂ) (v w : Hc HV), c • (v + w) = c • v + c • w := fun c v w => by
    apply Hc.ext
    · change c.re • (v.re + w.re) - c.im • (v.im + w.im) =
        (c.re • v.re - c.im • v.im) + (c.re • w.re - c.im • w.im)
      simp only [smul_add]; abel
    · change c.im • (v.re + w.re) + c.re • (v.im + w.im) =
        (c.im • v.re + c.re • v.im) + (c.im • w.re + c.re • w.im)
      simp only [smul_add]; abel
  have hc_smul_sub : ∀ (c : ℂ) (v w : Hc HV), c • (v - w) = c • v - c • w := fun c v w => by
    apply Hc.ext
    · change c.re • (v.re - w.re) - c.im • (v.im - w.im) =
        (c.re • v.re - c.im • v.im) - (c.re • w.re - c.im • w.im)
      simp only [smul_sub]; abel
    · change c.im • (v.re - w.re) + c.re • (v.im - w.im) =
        (c.im • v.re + c.re • v.im) - (c.im • w.re + c.re • w.im)
      simp only [smul_sub]; abel
  have hc_add_smul : ∀ (a b : ℂ) (v : Hc HV), (a + b) • v = a • v + b • v := fun a b v => by
    apply Hc.ext
    · change (a.re + b.re) • v.re - (a.im + b.im) • v.im =
        (a.re • v.re - a.im • v.im) + (b.re • v.re - b.im • v.im)
      simp only [add_smul]; abel
    · change (a.im + b.im) • v.re + (a.re + b.re) • v.im =
        (a.im • v.re + a.re • v.im) + (b.im • v.re + b.re • v.im)
      simp only [add_smul]; abel
  have hc_smul_smul : ∀ (a b : ℂ) (v : Hc HV), a • (b • v) = (a * b) • v := fun a b v => by
    apply Hc.ext
    · change a.re • (b.re • v.re - b.im • v.im) - a.im • (b.im • v.re + b.re • v.im) =
        (a * b).re • v.re - (a * b).im • v.im
      rw [Complex.mul_re, Complex.mul_im]
      simp only [sub_smul, add_smul, smul_sub, smul_add, smul_smul]; module
    · change a.im • (b.re • v.re - b.im • v.im) + a.re • (b.im • v.re + b.re • v.im) =
        (a * b).im • v.re + (a * b).re • v.im
      rw [Complex.mul_re, Complex.mul_im]
      simp only [sub_smul, add_smul, smul_sub, smul_add, smul_smul]; module
  have hc_smul_sum : ∀ (c : ℂ) (s : Finset (Fin d)) (f : Fin d → Hc HV),
      c • (∑ b ∈ s, f b) = ∑ b ∈ s, c • f b := fun c s f => by
    induction s using Finset.cons_induction with
    | empty => simp [hc_smul_zero]
    | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons, hc_smul_add, ih]
  have hc_sum_smul : ∀ (s : Finset (Fin d)) (f : Fin d → ℂ) (v : Hc HV),
      (∑ b ∈ s, f b) • v = ∑ b ∈ s, f b • v := fun s f v => by
    induction s using Finset.cons_induction with
    | empty => simp [hc_zero_smul]
    | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons, hc_add_smul, ih]
  have hclm_smul_sum : ∀ (c : ℂ) (s : Finset (Fin d)) (f : Fin d → (Hc HV →L[ℂ] Hc HV)),
      c • (∑ b ∈ s, f b) = ∑ b ∈ s, c • f b := fun c s f => by
    apply ContinuousLinearMap.ext; intro z
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply]; exact hc_smul_sum c s (fun b => f b z)
  have hclm_sum_smul : ∀ (s : Finset (Fin d)) (f : Fin d → ℂ) (T : Hc HV →L[ℂ] Hc HV),
      (∑ b ∈ s, f b) • T = ∑ b ∈ s, f b • T := fun s f T => by
    apply ContinuousLinearMap.ext; intro z
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply]; exact hc_sum_smul s f (T z)
  have hclm_smul_smul : ∀ (a b : ℂ) (T : Hc HV →L[ℂ] Hc HV), a • (b • T) = (a * b) • T := fun a b T => by
    apply ContinuousLinearMap.ext; intro z; exact hc_smul_smul a b (T z)
  have hclm_zero_smul : ∀ (T : Hc HV →L[ℂ] Hc HV), (0 : ℂ) • T = 0 := fun T => by
    apply ContinuousLinearMap.ext; intro z; exact hc_zero_smul (T z)
  have hclm_one_smul : ∀ (T : Hc HV →L[ℂ] Hc HV), (1 : ℂ) • T = T := fun T => by
    apply ContinuousLinearMap.ext; intro z; exact hc_one_smul (T z)
  have hH'_eq : ∀ a : Fin d, H' a = ∑ b : Fin d, (Mmat a b : ℂ) • H_op b := fun a => by
    have hKV'_eq : KV' a = ∑ b : Fin d, Mmat a b • KV b := by
      ext v
      change O.eX ((∑ b : Fin d, Mmat a b • K b) (O.eX.symm v.1)) =
        ((∑ b : Fin d, Mmat a b • KV b) v).1
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul]
      rfl
    have hopC_sum : ∀ (s : Finset (Fin d)) (f : Fin d → HV →L[ℝ] HV),
        Hc.opC (∑ b ∈ s, f b) = ∑ b ∈ s, Hc.opC (f b) := by
      intro s f; induction s using Finset.cons_induction with
      | empty => ext z <;> simp [Hc.opC]
      | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons, Hc.opC_add, ih]
    dsimp only [H', H_op]
    rw [hKV'_eq, hopC_sum, hclm_smul_sum]
    refine Finset.sum_congr rfl fun b _ => by
      rw [Hc.opC_smul, hclm_smul_smul, hclm_smul_smul, mul_comm (-Complex.I) (Mmat a b : ℂ)]
  have hL_spec : ∀ x ∈ S_spec, L x ∈ jointApproxSpec H' := by
    intro x hx ε hε
    set Cmat : ℝ := ∑ a : Fin d, ∑ b : Fin d, |Mmat a b|
    obtain ⟨v, hv1, hv⟩ := hx (ε / (Cmat + 1)) (by positivity)
    refine ⟨v, hv1, fun a => ?_⟩
    have hEq : (H' a - ((L x a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) v =
        ∑ b : Fin d, (Mmat a b : ℂ) • ((H_op b - ((x b : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) v) := by
      rw [hH'_eq a, hL_coord x a]
      simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, one_apply_eq_self]
      have hrhs : ∑ b : Fin d, (Mmat a b : ℂ) • (H_op b v - ((x b : ℝ) : ℂ) • v) =
          (∑ b : Fin d, (Mmat a b : ℂ) • H_op b v) -
          (∑ b : Fin d, (Mmat a b : ℂ) * ((x b : ℝ) : ℂ)) • v := by
        rw [hc_sum_smul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hc_smul_sub, hc_smul_smul]
      rw [hrhs]
      congr 2
      push_cast; rfl
    rw [hEq]
    calc ‖∑ b : Fin d, (Mmat a b : ℂ) • ((H_op b - ((x b : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) v)‖
        ≤ ∑ b : Fin d, ‖(Mmat a b : ℂ) • ((H_op b - ((x b : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) v)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ b : Fin d, |Mmat a b| * (ε / (Cmat + 1)) := Finset.sum_le_sum fun b _ => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hv b).le (abs_nonneg _)
      _ = (∑ b : Fin d, |Mmat a b|) * (ε / (Cmat + 1)) := (Finset.sum_mul _ _ _).symm
      _ < ε := by
          have hle : ∑ b : Fin d, |Mmat a b| ≤ Cmat :=
            Finset.single_le_sum (f := fun a' => ∑ b : Fin d, |Mmat a' b|)
              (fun a' _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [Finset.sum_nonneg (s := Finset.univ) fun b _ => abs_nonneg (Mmat a b)]
  have hSpec'_sub : ∀ μ ∈ jointApproxSpec H', ‖μ‖ ≤ 1 := by
    intro μ hμ
    -- `L.symm μ ∈ Σ` by the exact same matrix calculation with `L.symm`!
    let Nmat (a b : Fin d) : ℝ := (L.symm (EuclideanSpace.single b 1)) a
    have hLinv_coord : ∀ (x : EuclideanSpace ℝ (Fin d)) (a : Fin d), (L.symm x) a = ∑ b : Fin d, Nmat a b * x b := by
      intro x a
      have hx : x = ∑ b : Fin d, x b • EuclideanSpace.single b (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      simp only [map_smul, Nmat]
      have hsum_app : ∀ (s : Finset (Fin d)) (f : Fin d → EuclideanSpace ℝ (Fin d)),
          (∑ b ∈ s, f b) a = ∑ b ∈ s, f b a := by
        intro s f; induction s using Finset.cons_induction with
        | empty => rfl
        | cons b s hb ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (f b a + ·) ih
      rw [hsum_app]; refine Finset.sum_congr rfl fun b _ => by simp [mul_comm]
    have hH_from_H' : ∀ a : Fin d, H_op a = ∑ b : Fin d, (Nmat a b : ℂ) • H' b := fun a => by
      have hNM : ∀ c : Fin d, ∑ b : Fin d, Nmat a b * Mmat b c = if a = c then 1 else 0 := fun c => by
        have h1 := hLinv_coord (L (EuclideanSpace.single c 1)) a
        rw [L.symm_apply_apply, PiLp.single_apply] at h1
        simpa [Mmat, eq_comm] using h1.symm
      symm
      calc ∑ b : Fin d, (Nmat a b : ℂ) • H' b
          = ∑ b : Fin d, (Nmat a b : ℂ) • ∑ c : Fin d, (Mmat b c : ℂ) • H_op c := by
              refine Finset.sum_congr rfl fun b _ => by rw [hH'_eq b]
        _ = ∑ b : Fin d, ∑ c : Fin d, ((Nmat a b * Mmat b c : ℝ) : ℂ) • H_op c := by
              refine Finset.sum_congr rfl fun b _ => by
                rw [hclm_smul_sum]; refine Finset.sum_congr rfl fun c _ => by
                  rw [hclm_smul_smul]; push_cast; rfl
        _ = ∑ c : Fin d, ∑ b : Fin d, ((Nmat a b * Mmat b c : ℝ) : ℂ) • H_op c := Finset.sum_comm
        _ = ∑ c : Fin d, ((∑ b : Fin d, Nmat a b * Mmat b c : ℝ) : ℂ) • H_op c := by
              refine Finset.sum_congr rfl fun c _ => by
                rw [← hclm_sum_smul]; congr 1; push_cast; rfl
        _ = H_op a := by
              simp only [hNM]; rw [Finset.sum_eq_single a]
              · rw [ite_eq_left rfl, Complex.ofReal_one, hclm_one_smul]
              · intro c _ hca
                split_ifs with h
                · exact absurd h.symm hca
                · rw [Complex.ofReal_zero, hclm_zero_smul]
              · intro ha; exact absurd (Finset.mem_univ a) ha
    have hmemS : L.symm μ ∈ S_spec := by
      intro ε hε
      set Cmat : ℝ := ∑ a : Fin d, ∑ b : Fin d, |Nmat a b|
      obtain ⟨v, hv1, hv⟩ := hμ (ε / (Cmat + 1)) (by positivity)
      refine ⟨v, hv1, fun a => ?_⟩
      have hEq : (H_op a - (((L.symm μ) a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) v =
          ∑ b : Fin d, (Nmat a b : ℂ) • ((H' b - ((μ b : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) v) := by
        rw [hH_from_H' a, hLinv_coord μ a]
        simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, one_apply_eq_self]
        have hrhs : ∑ b : Fin d, (Nmat a b : ℂ) • (H' b v - ((μ b : ℝ) : ℂ) • v) =
            (∑ b : Fin d, (Nmat a b : ℂ) • H' b v) -
            (∑ b : Fin d, (Nmat a b : ℂ) * ((μ b : ℝ) : ℂ)) • v := by
          rw [hc_sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hc_smul_sub, hc_smul_smul]
        rw [hrhs]
        congr 2
        push_cast; rfl
      rw [hEq]
      calc ‖∑ b : Fin d, (Nmat a b : ℂ) • ((H' b - ((μ b : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) v)‖
          ≤ ∑ b : Fin d, ‖(Nmat a b : ℂ) • ((H' b - ((μ b : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) v)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ b : Fin d, |Nmat a b| * (ε / (Cmat + 1)) := Finset.sum_le_sum fun b _ => by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hv b).le (abs_nonneg _)
        _ = (∑ b : Fin d, |Nmat a b|) * (ε / (Cmat + 1)) := (Finset.sum_mul _ _ _).symm
        _ < ε := by
            have hle : ∑ b : Fin d, |Nmat a b| ≤ Cmat :=
              Finset.single_le_sum (f := fun a' => ∑ b : Fin d, |Nmat a' b|)
                (fun a' _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [Finset.sum_nonneg (s := Finset.univ) fun b _ => abs_nonneg (Nmat a b)]
    simpa [L.apply_symm_apply] using hL_le1 (L.symm μ) hmemS
  -- Step 1 + Step 3 + Step 4 in the ultrapower `XU := BanachUltrapower X 𝒰`!
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of cofinite
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ cofinite := Ultrafilter.of_le cofinite
  let XU := BanachUltrapower X 𝒰
  let gU := closure (ultraSet (𝒰 := 𝒰) g)
  have hgU_lie : IsNormClosedLieSubalgebra gU := isNormClosedLieSubalgebra_closure_ultraSet hg_lie
  have hgU_skew : ∀ S ∈ gU, IsExpSkewHermitian S := fun _ h => closure_ultraSet_subset_skew hg_skew h
  have hLTU : IsLipschitzTransitive XU Λ' := isLipschitzTransitive_ultrapower (by linarith) hLT
  have : UniformConvexSpace XU := uniformConvexSpace_of_lt hΛ' hLTU hUC
  have hgU_uit : IsUniformInfTransitive gU Λ₀ := by
    have h1 := isUniformInfTransitive_ultrapower (𝒰 := 𝒰) (by linarith) hg_uit (smooth_norming_of_lt hLTU)
    intro a φ ha hφ1 hφa v hφv
    obtain ⟨S, hS, hSa, hSn⟩ := h1 a φ ha hφ1 hφa v hφv
    exact ⟨S, subset_closure hS, hSa, hSn⟩
  let x₀U : XU := diagEmbed X 𝒰 x₀
  have hx₀U1 : ‖x₀U‖ = 1 := by rw [(diagEmbed X 𝒰).norm_map, hx₀]
  -- Define `f₀U : XU →L[ℝ] ℝ` (the ultrapower of `f₀`), with `‖f₀U‖ ≤ 1`, `f₀U x₀U = 1`!
  have hf₀_lim_ex : ∀ y : BoundedSeq X, ∃ L : ℝ, Tendsto (fun n => f₀ (y.seq n)) (𝒰 : Filter ℕ) (𝓝 L) := fun y => by
    set M := ‖f₀‖ * y.bound
    obtain ⟨L, -, hL⟩ := (isCompact_Icc (a := -M) (b := M)).ultrafilter_le_nhds
      (𝒰.map fun n => f₀ (y.seq n)) (by
        rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
        exact Eventually.of_forall fun n => abs_le.1 ((f₀.le_opNorm (y.seq n)).trans
          (mul_le_mul_of_nonneg_left (y.le_bound n) (norm_nonneg _))))
    exact ⟨L, by rw [Tendsto, ← Ultrafilter.coe_map]; exact hL⟩
  let f₀_lim (y : BoundedSeq X) : ℝ := limUnder (𝒰 : Filter ℕ) fun n => f₀ (y.seq n)
  have hf₀_tendsto : ∀ y : BoundedSeq X, Tendsto (fun n => f₀ (y.seq n)) (𝒰 : Filter ℕ) (𝓝 (f₀_lim y)) := fun y => by
    obtain ⟨L, hL⟩ := hf₀_lim_ex y
    have : f₀_lim y = L := hL.limUnder_eq
    rwa [this]
  have hf₀_bdd : ∀ y : BoundedSeq X, |f₀_lim y| ≤ ‖f₀‖ * ‖(BanachUltrapower.mk y : XU)‖ := fun y =>
    le_of_tendsto_of_tendsto (hf₀_tendsto y).abs ((tendsto_norm_mk (𝒰 := 𝒰) y).const_mul ‖f₀‖)
      (Eventually.of_forall fun n => f₀.le_opNorm (y.seq n))
  have hf₀_congr : ∀ y₁ y₂ : BoundedSeq X, (BoundedSeq.ultraSetoid X 𝒰).r y₁ y₂ → f₀_lim y₁ = f₀_lim y₂ := by
    intro y₁ y₂ h
    have hsub : f₀_lim y₁ - f₀_lim y₂ = f₀_lim (y₁ - y₂) :=
      tendsto_nhds_unique ((hf₀_tendsto y₁).sub (hf₀_tendsto y₂))
        ((hf₀_tendsto (y₁ - y₂)).congr fun n => map_sub f₀ _ _)
    have h0 := hf₀_bdd (y₁ - y₂)
    have hn : ‖(BanachUltrapower.mk (y₁ - y₂) : XU)‖ = 0 := h
    rw [hn, mul_zero] at h0
    linarith [abs_nonpos_iff.1 h0]
  let f₀U : XU →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := Quotient.lift f₀_lim hf₀_congr
        map_add' := fun a b => by
          induction a using BanachUltrapower.ind with
          | h y₁ => induction b using BanachUltrapower.ind with
            | h y₂ =>
              exact tendsto_nhds_unique (hf₀_tendsto (y₁ + y₂))
                (((hf₀_tendsto y₁).add (hf₀_tendsto y₂)).congr fun n => (map_add f₀ _ _).symm)
        map_smul' := fun c a => by
          induction a using BanachUltrapower.ind with
          | h y =>
            exact tendsto_nhds_unique (hf₀_tendsto (c • y))
              (((hf₀_tendsto y).const_mul c).congr fun n => (map_smul f₀ _ _).symm) }
      ‖f₀‖ fun a => by induction a using BanachUltrapower.ind with | h y => exact hf₀_bdd y
  have hf₀U1 : ‖f₀U‖ ≤ 1 := (LinearMap.mkContinuous_norm_le _ (norm_nonneg f₀) _).trans hf1
  have hf₀Ux : f₀U x₀U = 1 :=
    tendsto_nhds_unique (hf₀_tendsto ⟨fun _ => x₀, 1, zero_le_one, fun _ => hx₀.le⟩)
      (by simp [f₀, hfx1])
  -- Step 1: Ultrapower derived-ideal bound: for every unit `ŷ ∈ XU`, `finrank (derivedSet (isotropySet gU ŷ)) ≤ k`!
  have hderivedU_dim : ∀ (yhat : XU), ‖yhat‖ = 1 →
      Module.Finite ℝ (lieSubmodule (derivedSet (isotropySet gU yhat))
        (isNormClosedLieSubalgebra_derivedSet (isNormClosedLieSubalgebra_isotropySet hgU_lie))) ∧
      Module.finrank ℝ (lieSubmodule (derivedSet (isotropySet gU yhat))
        (isNormClosedLieSubalgebra_derivedSet (isNormClosedLieSubalgebra_isotropySet hgU_lie))) ≤ k := by
    intro yhat hyhat1
    obtain ⟨yb, rfl, hyb1⟩ := exists_unit_rep (𝒰 := 𝒰) hyhat1
    choose Tn hTn_exp hTn_x0 using fun n : ℕ =>
      expGroup_transitive hdim hUS hΛ₀ hg_lie hg_skew hg_uit hBCH x₀ (yb.seq n) hx₀ (hyb1 n)
    have := hDfin
    let bD := Module.finBasis ℝ dSub
    have hcoord_bdd : ∀ j : Fin k, ∃ C : ℝ, 0 ≤ C ∧ ∀ v : dSub, |bD.repr v j| ≤ C * ‖v.1‖ := fun j => by
      let fj : dSub →ₗ[ℝ] ℝ :=
        { toFun := fun v => bD.repr v j
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp }
      have hcont : Continuous fj := fj.continuous_of_finiteDimensional
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := (0 : dSub))) 1 one_pos
      refine ⟨2 / δ, by positivity, fun v => ?_⟩
      by_cases hv : v.1 = 0
      · have hv0 : v = 0 := Subtype.ext hv
        rw [hv0, map_zero]; simp
      have hpos : 0 < ‖v.1‖ := norm_pos_iff.2 hv
      let y : dSub := (δ / (2 * ‖v.1‖)) • v
      have hy_dist : dist y 0 < δ := by
        rw [dist_zero_right]
        change ‖(δ / (2 * ‖v.1‖)) • v.1‖ < δ
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have : δ / (2 * ‖v.1‖) * ‖v.1‖ = δ / 2 := by field_simp
        linarith
      have hfy := hδ_lt hy_dist
      rw [map_zero, Real.dist_eq, sub_zero] at hfy
      have hfy_eq : |fj y| = (δ / (2 * ‖v.1‖)) * |bD.repr v j| := by
        change |fj ((δ / (2 * ‖v.1‖)) • v)| = _
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]; rfl
      rw [hfy_eq] at hfy
      have hmul := mul_le_mul_of_nonneg_left hfy.le (show (0 : ℝ) ≤ 2 * ‖v.1‖ / δ by positivity)
      have hcancel : 2 * ‖v.1‖ / δ * (δ / (2 * ‖v.1‖) * |bD.repr v j|) = |bD.repr v j| := by field_simp
      have hrhs : 2 * ‖v.1‖ / δ * 1 = 2 / δ * ‖v.1‖ := by ring
      linarith
    choose Cj hCj0 hCj using hcoord_bdd
    set Cinv : ℝ := ∑ j : Fin k, Cj j
    have hCinv0 : 0 ≤ Cinv := Finset.sum_nonneg fun j _ => hCj0 j
    -- Conjugated basis operators `en j n := Tn n * (bD j) * (Tn n)⁻¹`, with `‖en j n‖ = ‖bD j‖`!
    let en (j : Fin k) (n : ℕ) : X →L[ℝ] X :=
      (Tn n : X →L[ℝ] X) * (bD j).1 * ((Tn n).symm : X →L[ℝ] X)
    have hen_norm : ∀ j n, ‖en j n‖ ≤ ‖(bD j).1‖ := fun j n => by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      change ‖Tn n ((bD j).1 ((Tn n).symm y))‖ ≤ _
      rw [(Tn n).norm_map]
      simpa [(Tn n).symm.norm_map] using (bD j).1.le_opNorm ((Tn n).symm y)
    let ehat (j : Fin k) : XU →L[ℝ] XU :=
      ultraCLM (𝒰 := 𝒰) (en j) ⟨‖(bD j).1‖, norm_nonneg _, hen_norm j⟩
    let Ehat : Submodule ℝ (XU →L[ℝ] XU) := Submodule.span ℝ (Set.range ehat)
    have hEhat_fin : Module.Finite ℝ Ehat := Module.Finite.span_of_finite ℝ (Set.finite_range ehat)
    have hEhat_closed : IsClosed (Ehat : Set (XU →L[ℝ] XU)) := Submodule.closed_of_finiteDimensional Ehat
    have hEhat_dim : Module.finrank ℝ Ehat ≤ k := by
      have : Module.Finite ℝ Ehat := hEhat_fin
      let surj : (Fin k → ℝ) →ₗ[ℝ] Ehat :=
        { toFun := fun α => ⟨∑ j : Fin k, α j • ehat j,
            Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
          map_add' := fun α β => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
          map_smul' := fun r α => Subtype.ext (by simp [Finset.smul_sum, smul_smul]) }
      have hsurj : Function.Surjective surj := by
        rintro ⟨v, hv⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hv
        obtain ⟨α, rfl⟩ := hv; exact ⟨α, rfl⟩
      calc Module.finrank ℝ Ehat ≤ Module.finrank ℝ (Fin k → ℝ) :=
            LinearMap.finrank_le_finrank_of_surjective hsurj
        _ = k := by simp
    -- Show every commutator `[A, B]` of `A, B ∈ isotropySet gU (mk yb)` lies in `Ehat`!
    have hcomm_in_Ehat : ∀ A ∈ isotropySet gU (BanachUltrapower.mk yb),
        ∀ B ∈ isotropySet gU (BanachUltrapower.mk yb), opBracket A B ∈ Ehat := by
      -- First: every `A ∈ isotropySet gU (mk yb)` is a norm limit of `ultraCLM Kn` with `Kn n ∈ isotropySet g (yb.seq n)`!
      have happrox_iso : ∀ A ∈ isotropySet gU (BanachUltrapower.mk yb), ∀ ε > (0 : ℝ),
          ∃ (Kn : ℕ → X →L[ℝ] X) (hKbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Kn n‖ ≤ C),
            (∀ n, Kn n ∈ isotropySet g (yb.seq n)) ∧ ‖A - ultraCLM (𝒰 := 𝒰) Kn hKbdd‖ < ε := by
        intro A ⟨hAgU, hAy⟩ ε hε
        rw [Metric.mem_closure_iff] at hAgU
        obtain ⟨U, hU_mem, hAU⟩ := hAgU (ε / (Λ₀ + 2)) (by positivity)
        rw [dist_eq_norm] at hAU
        obtain ⟨An, ⟨C, hC0, hC⟩, hAn_g, rfl⟩ := hU_mem
        -- At each `n`, lift `An n (yb.seq n)` to `Sn n ∈ g` with `Sn n (yb.seq n) = An n (yb.seq n)` and `‖Sn n‖ ≤ Λ₀ ‖An n (yb.seq n)‖`!
        have hex_S : ∀ n : ℕ, ∃ S ∈ g, S (yb.seq n) = An n (yb.seq n) ∧ ‖S‖ ≤ Λ₀ * ‖An n (yb.seq n)‖ := by
          intro n
          obtain ⟨fn, hfn1, hfny⟩ := exists_dual_vector ℝ (yb.seq n) (by rw [hyb1 n]; norm_num)
          have hfny1 : fn (yb.seq n) = 1 := by rw [hfny, hyb1 n]; rfl
          have hfnA : fn (An n (yb.seq n)) = 0 := exp_skew_state_zero (hg_skew _ (hAn_g n)) (hyb1 n) hfn1.le hfny1
          exact hg_uit (yb.seq n) fn (hyb1 n) hfn1.le hfny1 (An n (yb.seq n)) hfnA
        choose Sn hSn_g hSn_y hSn_n using hex_S
        have hSn_bdd : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n, ‖Sn n‖ ≤ C' :=
          ⟨Λ₀ * C, by positivity, fun n => (hSn_n n).trans (mul_le_mul_of_nonneg_left
            ((An n).le_opNorm (yb.seq n) |>.trans (by rw [hyb1 n, mul_one]; exact hC n)) (by linarith))⟩
        have hSn_small : ‖ultraCLM (𝒰 := 𝒰) Sn hSn_bdd‖ ≤ Λ₀ * (ε / (Λ₀ + 2)) := by
          have hAy_lt : ‖ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩ (BanachUltrapower.mk yb)‖ < ε / (Λ₀ + 2) := by
            have h1 : ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩ (BanachUltrapower.mk yb) =
                (ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩ - A) (BanachUltrapower.mk yb) := by
              rw [sub_apply, hAy, sub_zero]
            rw [h1]
            calc ‖(ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩ - A) (BanachUltrapower.mk yb)‖
                ≤ ‖ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩ - A‖ * ‖(BanachUltrapower.mk yb : XU)‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ = ‖A - ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩‖ := by rw [hyhat1, mul_one, norm_sub_rev]
              _ < ε / (Λ₀ + 2) := hAU
          have hev : ∀ᶠ n in (𝒰 : Filter ℕ), ‖An n (yb.seq n)‖ < ε / (Λ₀ + 2) := by
            have ht := tendsto_norm_mk (𝒰 := 𝒰) (BoundedSeq.mapCLMSeq An ⟨C, hC0, hC⟩ yb)
            exact ht.eventually (Iio_mem_nhds hAy_lt)
          refine norm_ultraCLM_le_of_eventually Sn hSn_bdd (by positivity) ?_
          filter_upwards [hev] with n hn
          exact (hSn_n n).trans (mul_le_mul_of_nonneg_left hn.le (by linarith))
        let Kn : ℕ → X →L[ℝ] X := fun n => An n - Sn n
        have hKbdd : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n, ‖Kn n‖ ≤ C' :=
          ⟨C + Λ₀ * C, by positivity, fun n =>
            (norm_sub_le _ _).trans (add_le_add (hC n) ((hSn_n n).trans (mul_le_mul_of_nonneg_left
              ((An n).le_opNorm (yb.seq n) |>.trans (by rw [hyb1 n, mul_one]; exact hC n)) (by linarith))))⟩
        refine ⟨Kn, hKbdd, fun n => ⟨by dsimp only [Kn]; rw [sub_eq_add_neg]; exact hg_lie.2.2.1 _ (hAn_g n) _ (by simpa using hg_lie.2.2.2.1 (-1) _ (hSn_g n)),
            by change An n (yb.seq n) - Sn n (yb.seq n) = 0; rw [hSn_y n, sub_self]⟩, ?_⟩
        have hsub : ultraCLM (𝒰 := 𝒰) Kn hKbdd = ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩ - ultraCLM (𝒰 := 𝒰) Sn hSn_bdd :=
          ultraCLM_sub _ _ _ _
        rw [hsub]
        calc ‖A - (ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩ - ultraCLM (𝒰 := 𝒰) Sn hSn_bdd)‖
            = ‖(A - ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩) + ultraCLM (𝒰 := 𝒰) Sn hSn_bdd‖ := by congr 1; abel
          _ ≤ ‖A - ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩‖ + ‖ultraCLM (𝒰 := 𝒰) Sn hSn_bdd‖ := norm_add_le _ _
          _ < ε / (Λ₀ + 2) + Λ₀ * (ε / (Λ₀ + 2)) := by linarith
          _ < ε := by
              have : ε / (Λ₀ + 2) + Λ₀ * (ε / (Λ₀ + 2)) = (1 + Λ₀) / (Λ₀ + 2) * ε := by ring
              rw [this]; nlinarith [show (1 + Λ₀) / (Λ₀ + 2) < 1 by rw [div_lt_one (by linarith)]; linarith]
      -- Now for any `A, B ∈ isotropySet gU (mk yb)`, `[A, B]` is in `closure Ehat = Ehat`!
      intro A hA B hB
      change opBracket A B ∈ (Ehat : Set (XU →L[ℝ] XU))
      rw [← hEhat_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      set δ := min 1 (ε / (2 * (‖A‖ + ‖B‖ + 2)))
      have hδ : 0 < δ := lt_min one_pos (by positivity)
      obtain ⟨Kn, hKbdd, hKiso, hAK⟩ := happrox_iso A hA δ hδ
      obtain ⟨Ln, hLbdd, hLiso, hBL⟩ := happrox_iso B hB δ hδ
      -- Each `Dn n := opBracket (Kn n) (Ln n)` conjugates by `(Tn n).symm` into `dSub`!
      let Dn : ℕ → X →L[ℝ] X := fun n => opBracket (Kn n) (Ln n)
      have hDn_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖Dn n‖ ≤ C := by
        obtain ⟨C1, hC10, hC1⟩ := hKbdd; obtain ⟨C2, hC20, hC2⟩ := hLbdd
        exact ⟨2 * C1 * C2, by positivity, fun n => by
          calc ‖Kn n * Ln n - Ln n * Kn n‖
              ≤ ‖Kn n * Ln n‖ + ‖Ln n * Kn n‖ := norm_sub_le _ _
            _ ≤ C1 * C2 + C2 * C1 := add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hC1 n) (hC2 n) (norm_nonneg _) hC10))
                ((norm_mul_le _ _).trans (mul_le_mul (hC2 n) (hC1 n) (norm_nonneg _) hC20))
            _ = 2 * C1 * C2 := by ring⟩
      have hDn_in_Ehat : ultraCLM (𝒰 := 𝒰) Dn hDn_bdd ∈ Ehat := by
        have ⟨CD, hCD0, hCD⟩ := hDn_bdd
        have hconj_d : ∀ n, ((Tn n).symm : X →L[ℝ] X) * Dn n * (Tn n : X →L[ℝ] X) ∈ derivedSet kIso := fun n => by
          have hK0 : ((Tn n).symm : X →L[ℝ] X) * Kn n * (Tn n : X →L[ℝ] X) ∈ kIso :=
            ⟨expGroup_conj_mem hg_lie hg_skew ((expGroup g hg_skew).inv_mem (hTn_exp n)) (hKiso n).1, by
              change (Tn n).symm (Kn n (Tn n x₀)) = 0; rw [hTn_x0 n, (hKiso n).2, map_zero]⟩
          have hL0 : ((Tn n).symm : X →L[ℝ] X) * Ln n * (Tn n : X →L[ℝ] X) ∈ kIso :=
            ⟨expGroup_conj_mem hg_lie hg_skew ((expGroup g hg_skew).inv_mem (hTn_exp n)) (hLiso n).1, by
              change (Tn n).symm (Ln n (Tn n x₀)) = 0; rw [hTn_x0 n, (hLiso n).2, map_zero]⟩
          have heq : ((Tn n).symm : X →L[ℝ] X) * Dn n * (Tn n : X →L[ℝ] X) =
              opBracket (((Tn n).symm : X →L[ℝ] X) * Kn n * (Tn n : X →L[ℝ] X))
                (((Tn n).symm : X →L[ℝ] X) * Ln n * (Tn n : X →L[ℝ] X)) := by
            ext y; simp [Dn, opBracket, map_sub]
          rw [heq]; exact opBracket_mem_derivedSet hK0 hL0
        let αn (n : ℕ) (j : Fin k) : ℝ := bD.repr ⟨((Tn n).symm : X →L[ℝ] X) * Dn n * (Tn n : X →L[ℝ] X), hconj_d n⟩ j
        have hα_bdd : ∀ n j, |αn n j| ≤ Cinv * CD := fun n j => by
          have h1 : |αn n j| ≤ Cj j * ‖((Tn n).symm : X →L[ℝ] X) * Dn n * (Tn n : X →L[ℝ] X)‖ :=
            hCj j ⟨((Tn n).symm : X →L[ℝ] X) * Dn n * (Tn n : X →L[ℝ] X), hconj_d n⟩
          have hDn_norm : ‖((Tn n).symm : X →L[ℝ] X) * Dn n * (Tn n : X →L[ℝ] X)‖ ≤ CD := by
            refine ContinuousLinearMap.opNorm_le_bound _ hCD0 fun y => ?_
            change ‖(Tn n).symm (Dn n (Tn n y))‖ ≤ _
            rw [(Tn n).symm.norm_map]
            exact ((Dn n).le_opNorm _).trans (by rw [(Tn n).norm_map]; exact mul_le_mul_of_nonneg_right (hCD n) (norm_nonneg y))
          have hle_C : Cj j ≤ Cinv :=
            Finset.single_le_sum (f := fun j => Cj j) (fun j _ => hCj0 j) (Finset.mem_univ j)
          exact h1.trans (mul_le_mul hle_C hDn_norm (norm_nonneg _) hCinv0)
        have hα_lim : ∀ j : Fin k, ∃ α : ℝ, Tendsto (fun n => αn n j) (𝒰 : Filter ℕ) (𝓝 α) := fun j => by
          obtain ⟨α, -, hα⟩ := (isCompact_Icc (a := -(Cinv * CD)) (b := Cinv * CD)).ultrafilter_le_nhds
            (𝒰.map fun n => αn n j) (by
              rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
              exact Eventually.of_forall fun n => abs_le.1 (hα_bdd n j))
          exact ⟨α, by rw [Tendsto, ← Ultrafilter.coe_map]; exact hα⟩
        choose α hα using hα_lim
        have hDn_eq : ∀ n, Dn n = ∑ j : Fin k, αn n j • en j n := fun n => by
          have hrepr : ((Tn n).symm : X →L[ℝ] X) * Dn n * (Tn n : X →L[ℝ] X) =
              ∑ j : Fin k, αn n j • (bD j).1 := by
            have := congrArg Subtype.val (bD.sum_repr
              ⟨((Tn n).symm : X →L[ℝ] X) * Dn n * (Tn n : X →L[ℝ] X), hconj_d n⟩)
            exact this.symm.trans (by rw [AddSubmonoidClass.coe_finsetSum]; rfl)
          ext y
          have h1 := DFunLike.congr_fun hrepr ((Tn n).symm y)
          have h2 := congrArg (Tn n) h1
          simp only [mul_apply_eq_comp, FunLike.coe_sum, Finset.sum_apply,
            smul_apply, map_sum, map_smul] at h2
          simpa [en] using h2
        have heq_U : ultraCLM (𝒰 := 𝒰) Dn hDn_bdd = ∑ j : Fin k, α j • ehat j := by
          rw [← sub_eq_zero, ← norm_eq_zero]
          apply le_antisymm _ (norm_nonneg _)
          refine le_of_forall_pos_le_add fun η hη => ?_
          rw [zero_add]
          let Ssum : ℕ → X →L[ℝ] X := fun n => ∑ j : Fin k, (αn n j - α j) • en j n
          have hSsum_bdd : ∃ CS : ℝ, 0 ≤ CS ∧ ∀ n, ‖Ssum n‖ ≤ CS := by
            refine ⟨∑ j : Fin k, (Cinv * CD + |α j|) * ‖(bD j).1‖,
              Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (norm_nonneg _), fun n => ?_⟩
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hα_bdd n j) le_rfl)) (hen_norm j n) (norm_nonneg _) (by positivity)
          have hultra_sum : ∀ (s : Finset (Fin k)) (c : Fin k → ℝ) (T : Fin k → ℕ → X →L[ℝ] X)
              (hT : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖T j n‖ ≤ C)
              (hsum : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖∑ j ∈ s, c j • T j n‖ ≤ C),
              ultraCLM (𝒰 := 𝒰) (fun n => ∑ j ∈ s, c j • T j n) hsum =
              ∑ j ∈ s, c j • ultraCLM (𝒰 := 𝒰) (T j) (hT j) := by
            intro s
            induction s using Finset.cons_induction with
            | empty =>
              intro c T hT hsum
              rw [Finset.sum_empty]
              ext z; induction z using BanachUltrapower.ind with
              | h zb =>
                rw [ultraCLM_mk, zero_apply, ← BanachUltrapower.mk_zero, mk_eq_iff]
                exact tendsto_const_nhds.congr fun n => by
                  change 0 = ‖(∑ j ∈ (∅ : Finset (Fin k)), c j • T j n) (zb.seq n) - (0 : X)‖
                  simp
            | cons j s hj ih =>
              intro c T hT hsum
              have hs_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖∑ i ∈ s, c i • T i n‖ ≤ C := by
                choose Ci hCi0 hCi using hT
                refine ⟨∑ i ∈ s, |c i| * Ci i, Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hCi0 i), fun n => ?_⟩
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (hCi i n) (abs_nonneg _)
              rw [Finset.sum_cons, ← ih c T hT hs_bdd, ← ultraCLM_smul (c j) (T j) (hT j), ← ultraCLM_add]
              ext z; refine Quotient.inductionOn z fun zb =>
                congrArg BanachUltrapower.mk (BoundedSeq.ext (funext fun n => by
                  change (∑ i ∈ Finset.cons j s hj, c i • T i n) (zb.seq n) =
                    (c j • T j n + ∑ i ∈ s, c i • T i n) (zb.seq n)
                  rw [Finset.sum_cons]))
          have halph_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖∑ j : Fin k, α j • en j n‖ ≤ C := by
            refine ⟨∑ j : Fin k, |α j| * ‖(bD j).1‖, Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (norm_nonneg _), fun n => ?_⟩
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hen_norm j n) (abs_nonneg _)
          have hsub_eq : ultraCLM (𝒰 := 𝒰) Dn hDn_bdd - ∑ j : Fin k, α j • ehat j =
              ultraCLM (𝒰 := 𝒰) Ssum hSsum_bdd := by
            have h1 := hultra_sum Finset.univ α en (fun j => ⟨‖(bD j).1‖, norm_nonneg _, hen_norm j⟩) halph_bdd
            change ultraCLM (𝒰 := 𝒰) Dn hDn_bdd - ∑ j : Fin k, α j • ultraCLM (𝒰 := 𝒰) (en j) _ = _
            rw [← h1, ← ultraCLM_sub]
            ext z; refine Quotient.inductionOn z fun zb =>
              congrArg BanachUltrapower.mk (BoundedSeq.ext (funext fun n => by
                change (Dn n - ∑ j : Fin k, α j • en j n) (zb.seq n) = Ssum n (zb.seq n)
                rw [hDn_eq n]; dsimp only [Ssum]; rw [← Finset.sum_sub_distrib]
                congr 1; exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm))
          rw [hsub_eq]
          refine norm_ultraCLM_le_of_eventually Ssum hSsum_bdd hη.le ?_
          set Mnorm : ℝ := ∑ j : Fin k, ‖(bD j).1‖
          have hev_all : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ j : Fin k, |αn n j - α j| ≤ η / (Mnorm + 1) := by
            rw [Filter.eventually_all]
            intro j
            exact (hα j).eventually (Metric.closedBall_mem_nhds (α j) (by positivity))
          filter_upwards [hev_all] with n hn
          calc ‖Ssum n‖ ≤ ∑ j : Fin k, ‖(αn n j - α j) • en j n‖ := norm_sum_le _ _
            _ ≤ ∑ j : Fin k, (η / (Mnorm + 1)) * ‖(bD j).1‖ := Finset.sum_le_sum fun j _ => by
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (hn j) (hen_norm j n) (norm_nonneg _) (by positivity)
            _ = (η / (Mnorm + 1)) * Mnorm := (Finset.mul_sum _ _ _).symm
            _ ≤ η := by
                have hM0 : 0 ≤ Mnorm := Finset.sum_nonneg fun j _ => norm_nonneg _
                rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        rw [heq_U]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      refine ⟨ultraCLM (𝒰 := 𝒰) Dn hDn_bdd, hDn_in_Ehat, ?_⟩
      rw [dist_eq_norm]
      have hbr_U : ultraCLM (𝒰 := 𝒰) Dn hDn_bdd =
          opBracket (ultraCLM (𝒰 := 𝒰) Kn hKbdd) (ultraCLM (𝒰 := 𝒰) Ln hLbdd) := by
        rw [opBracket, ← ultraCLM_mul Kn Ln hKbdd hLbdd, ← ultraCLM_mul Ln Kn hLbdd hKbdd, ← ultraCLM_sub]; rfl
      rw [hbr_U]
      set KU := ultraCLM (𝒰 := 𝒰) Kn hKbdd
      set LU := ultraCLM (𝒰 := 𝒰) Ln hLbdd
      have hdiff : opBracket A B - opBracket KU LU =
          (A - KU) * B + KU * (B - LU) - (B - LU) * A - LU * (A - KU) := by
        simp only [opBracket]; noncomm_ring
      rw [hdiff]
      have hKU_le : ‖KU‖ ≤ ‖A‖ + 1 := by
        have := norm_sub_le A (A - KU)
        have h1 : A - (A - KU) = KU := by abel
        rw [h1] at this; linarith [hAK.le, min_le_left 1 (ε / (2 * (‖A‖ + ‖B‖ + 2)))]
      have hLU_le : ‖LU‖ ≤ ‖B‖ + 1 := by
        have := norm_sub_le B (B - LU)
        have h1 : B - (B - LU) = LU := by abel
        rw [h1] at this; linarith [hBL.le, min_le_left 1 (ε / (2 * (‖A‖ + ‖B‖ + 2)))]
      have hle : ‖(A - KU) * B + KU * (B - LU) - (B - LU) * A - LU * (A - KU)‖ ≤
          δ * ‖B‖ + (‖A‖ + 1) * δ + δ * ‖A‖ + (‖B‖ + 1) * δ := by
        calc _ ≤ ‖(A - KU) * B + KU * (B - LU) - (B - LU) * A‖ + ‖LU * (A - KU)‖ := norm_sub_le _ _
          _ ≤ ‖(A - KU) * B + KU * (B - LU)‖ + ‖(B - LU) * A‖ + ‖LU * (A - KU)‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ ‖(A - KU) * B‖ + ‖KU * (B - LU)‖ + ‖(B - LU) * A‖ + ‖LU * (A - KU)‖ :=
              add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
          _ ≤ δ * ‖B‖ + (‖A‖ + 1) * δ + δ * ‖A‖ + (‖B‖ + 1) * δ := by
              gcongr
              · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hAK.le (norm_nonneg _))
              · exact (norm_mul_le _ _).trans (mul_le_mul hKU_le hBL.le (norm_nonneg _) (by positivity))
              · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hBL.le (norm_nonneg _))
              · exact (norm_mul_le _ _).trans (mul_le_mul hLU_le hAK.le (norm_nonneg _) (by positivity))
      have hδ_le : δ ≤ ε / (2 * (‖A‖ + ‖B‖ + 2)) := min_le_right _ _
      have hbound : δ * ‖B‖ + (‖A‖ + 1) * δ + δ * ‖A‖ + (‖B‖ + 1) * δ < ε := by
        have h1 : δ * ‖B‖ + (‖A‖ + 1) * δ + δ * ‖A‖ + (‖B‖ + 1) * δ = 2 * (‖A‖ + ‖B‖ + 1) * δ := by ring
        rw [h1]
        have h2 : 2 * (‖A‖ + ‖B‖ + 1) * δ ≤ 2 * (‖A‖ + ‖B‖ + 1) * (ε / (2 * (‖A‖ + ‖B‖ + 2))) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
        have h3 : 2 * (‖A‖ + ‖B‖ + 1) * (ε / (2 * (‖A‖ + ‖B‖ + 2))) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg A, norm_nonneg B]
        linarith
      exact hle.trans_lt hbound
    -- Therefore `derivedSet (isotropySet gU (mk yb)) ⊆ Ehat`!
    have hd_sub : derivedSet (isotropySet gU (BanachUltrapower.mk yb)) ⊆ (Ehat : Set (XU →L[ℝ] XU)) := by
      refine closure_minimal ?_ hEhat_closed
      exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 (by rintro _ ⟨A, hA, B, hB, rfl⟩; exact hcomm_in_Ehat A hA B hB))
    have := hEhat_fin
    let emb : lieSubmodule (derivedSet (isotropySet gU (BanachUltrapower.mk yb)))
        (isNormClosedLieSubalgebra_derivedSet (isNormClosedLieSubalgebra_isotropySet hgU_lie)) →ₗ[ℝ] Ehat :=
      { toFun := fun T => ⟨T.1, hd_sub T.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective emb := fun a b h => Subtype.ext (congrArg (fun x => x.1) h)
    exact ⟨Module.Finite.of_injective emb hinj,
      (LinearMap.finrank_le_finrank_of_injective hinj).trans hEhat_dim⟩
  -- Step 3: Exact joint eigenvectors and weight-shifted lifts in `gU`!
  let K'U (a : Fin d) : XU →L[ℝ] XU :=
    ultraCLM (𝒰 := 𝒰) (fun _ => K' a) ⟨‖K' a‖, norm_nonneg _, fun _ => le_rfl⟩
  have hK'U_mem : ∀ a, K'U a ∈ centerSet (isotropySet gU x₀U) := fun a => by
    have hK'U_gU : K'U a ∈ gU := subset_closure ⟨fun _ => K' a, _, fun _ => (hK'_mem a).1.1, rfl⟩
    have hK'U_x0 : K'U a x₀U = 0 := by
      rw [← BanachUltrapower.mk_zero, show x₀U = BanachUltrapower.mk ⟨fun _ => x₀, 1, zero_le_one, fun _ => hx₀.le⟩ from rfl]
      rw [ultraCLM_mk, mk_eq_iff]
      exact tendsto_const_nhds.congr fun _ => by change 0 = ‖K' a x₀ - (0 : X)‖; simp [(hK'_mem a).1.2]
    refine ⟨⟨hK'U_gU, hK'U_x0⟩, ?_⟩
    -- Every `S ∈ isotropySet gU x₀U` is approximated by `Kn n ∈ kIso`, which commute with `K' a`!
    intro S ⟨hSgU, hSx0⟩
    rw [← norm_eq_zero]; apply le_antisymm _ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    rw [Metric.mem_closure_iff] at hSgU
    set δ := ε / (2 * ‖K' a‖ * (Λ₀ + 1) + 1)
    obtain ⟨U, hU_mem, hSU⟩ := hSgU δ (by positivity)
    rw [dist_eq_norm] at hSU
    obtain ⟨An, ⟨C, hC0, hC⟩, hAn_g, rfl⟩ := hU_mem
    have hex_S : ∀ n, ∃ T ∈ g, T x₀ = An n x₀ ∧ ‖T‖ ≤ Λ₀ * ‖An n x₀‖ := fun n =>
      hg_uit x₀ f₀ hx₀ hf1 hfx1 (An n x₀) (exp_skew_state_zero (hg_skew _ (hAn_g n)) hx₀ hf1 hfx1)
    choose Tn hTn_g hTn_x0 hTn_n using hex_S
    have hTbdd : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n, ‖Tn n‖ ≤ C' :=
      ⟨Λ₀ * C, by positivity, fun n => (hTn_n n).trans (mul_le_mul_of_nonneg_left
        ((An n).le_opNorm x₀ |>.trans (by rw [hx₀, mul_one]; exact hC n)) (by linarith))⟩
    have hTn_small : ‖ultraCLM (𝒰 := 𝒰) Tn hTbdd‖ ≤ Λ₀ * δ := by
      have hAx0 : ‖ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩ x₀U‖ < δ := by
        have h1 : ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩ x₀U = (ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩ - S) x₀U := by
          rw [sub_apply, hSx0, sub_zero]
        rw [h1]
        exact (ContinuousLinearMap.le_opNorm _ x₀U).trans_lt (by rw [hx₀U1, mul_one, norm_sub_rev]; exact hSU)
      have hev : ∀ᶠ n in (𝒰 : Filter ℕ), ‖An n x₀‖ < δ :=
        (tendsto_norm_mk (𝒰 := 𝒰) (BoundedSeq.mapCLMSeq An ⟨C, hC0, hC⟩ ⟨fun _ => x₀, 1, zero_le_one, fun _ => hx₀.le⟩)).eventually
          (Iio_mem_nhds hAx0)
      refine norm_ultraCLM_le_of_eventually Tn hTbdd (by positivity) ?_
      filter_upwards [hev] with n hn; exact (hTn_n n).trans (mul_le_mul_of_nonneg_left hn.le (by linarith))
    have hKcomm : opBracket (K'U a) (ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩ - ultraCLM (𝒰 := 𝒰) Tn hTbdd) = 0 := by
      have hKn_comm : ∀ n, opBracket (K' a) (An n - Tn n) = 0 := fun n =>
        (hK'_mem a).2 (An n - Tn n) ⟨by rw [sub_eq_add_neg]; exact hg_lie.2.2.1 _ (hAn_g n) _ (by simpa using hg_lie.2.2.2.1 (-1) _ (hTn_g n)),
          by change An n x₀ - Tn n x₀ = 0; rw [hTn_x0 n, sub_self]⟩
      have heq : opBracket (K'U a) (ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩ - ultraCLM (𝒰 := 𝒰) Tn hTbdd) =
          ultraCLM (𝒰 := 𝒰) (fun n => opBracket (K' a) (An n - Tn n)) ⟨0, le_rfl, fun n => by rw [hKn_comm n, norm_zero]⟩ := by
        dsimp only [opBracket, K'U]
        rw [← ultraCLM_sub An Tn ⟨C, hC0, hC⟩ hTbdd, ← ultraCLM_mul, ← ultraCLM_mul, ← ultraCLM_sub]
      rw [heq]; ext z; induction z using BanachUltrapower.ind with
      | h zb =>
        rw [ultraCLM_mk, zero_apply, ← BanachUltrapower.mk_zero, mk_eq_iff]
        exact tendsto_const_nhds.congr fun n => by
          change 0 = ‖opBracket (K' a) (An n - Tn n) (zb.seq n) - (0 : X)‖; simp [hKn_comm n]
    have hdiff : opBracket (K'U a) S =
        opBracket (K'U a) ((S - ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩) + ultraCLM (𝒰 := 𝒰) Tn hTbdd) := by
      have hS_eq : S = (ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩ - ultraCLM (𝒰 := 𝒰) Tn hTbdd) +
          ((S - ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩) + ultraCLM (𝒰 := 𝒰) Tn hTbdd) := by abel
      conv_lhs => rw [hS_eq]
      have hadd : ∀ A B : XU →L[ℝ] XU, opBracket (K'U a) (A + B) = opBracket (K'U a) A + opBracket (K'U a) B := by
        intro A B; ext y; simp [opBracket, map_add]; abel
      rw [hadd, hKcomm, zero_add]
    rw [hdiff]
    have hKU_norm : ‖K'U a‖ ≤ ‖K' a‖ := norm_ultraCLM_le_of_eventually _ _ (norm_nonneg _) (Eventually.of_forall fun _ => le_rfl)
    set W := (S - ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩) + ultraCLM (𝒰 := 𝒰) Tn hTbdd
    have hW_le : ‖W‖ ≤ (1 + Λ₀) * δ := by
      calc ‖W‖ ≤ ‖S - ultraCLM (𝒰 := 𝒰) An ⟨C, hC0, hC⟩‖ + ‖ultraCLM (𝒰 := 𝒰) Tn hTbdd‖ := norm_add_le _ _
        _ ≤ δ + Λ₀ * δ := add_le_add hSU.le hTn_small
        _ = (1 + Λ₀) * δ := by ring
    calc ‖opBracket (K'U a) W‖ ≤ ‖K'U a * W‖ + ‖W * K'U a‖ := norm_sub_le _ _
      _ ≤ ‖K'U a‖ * ‖W‖ + ‖W‖ * ‖K'U a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖K'U a‖ * ‖W‖ := by ring
      _ ≤ 2 * ‖K' a‖ * ((1 + Λ₀) * δ) := by gcongr
      _ ≤ ε := by
          dsimp [δ]; rw [show 2 * ‖K' a‖ * ((1 + Λ₀) * (ε / (2 * ‖K' a‖ * (Λ₀ + 1) + 1))) =
            (2 * ‖K' a‖ * (Λ₀ + 1)) / (2 * ‖K' a‖ * (Λ₀ + 1) + 1) * ε by ring]
          have hlt1 : (2 * ‖K' a‖ * (Λ₀ + 1)) / (2 * ‖K' a‖ * (Λ₀ + 1) + 1) ≤ 1 :=
            (div_le_one (by positivity)).2 (by linarith)
          nlinarith [hε]
  -- Non-existence of nonzero joint eigenvectors of `(K'U a)` with weight `γ` when `‖γ‖ > 1`!
  have hno_weight : ∀ (γ : EuclideanSpace ℝ (Fin d)), 1 < ‖γ‖ →
      ∀ (vre vim : XU), (∀ a : Fin d, K'U a vre = (-γ a) • vim ∧ K'U a vim = γ a • vre) →
      vre = 0 ∧ vim = 0 := by
    intro γ hγ1 vre vim heig
    have hγ_not : γ ∉ jointApproxSpec H' := fun h => by linarith [hSpec'_sub γ h]
    change ¬ ∀ ε > (0 : ℝ), ∃ v : Hc HV, ‖v‖ = 1 ∧
      ∀ a : Fin d, ‖(H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) v‖ < ε at hγ_not
    push Not at hγ_not
    obtain ⟨ε₀, hε₀, hlow_H⟩ := hγ_not
    have hγ_ne : ∃ a : Fin d, γ a ≠ 0 := by
      by_contra h0; push Not at h0
      have : γ = 0 := by ext a; exact h0 a
      rw [this, norm_zero] at hγ1; norm_num at hγ1
    obtain ⟨a₀, ha₀⟩ := hγ_ne
    obtain ⟨y₁, hy₁⟩ := Quotient.exists_rep vre
    obtain ⟨y₂, hy₂⟩ := Quotient.exists_rep vim
    change BanachUltrapower.mk (𝒰 := 𝒰) y₁ = vre at hy₁
    change BanachUltrapower.mk (𝒰 := 𝒰) y₂ = vim at hy₂
    rw [← hy₁, ← hy₂] at heig ⊢
    have ht1 : ∀ a : Fin d, Tendsto (fun n => ‖K' a (y₁.seq n) + γ a • y₂.seq n‖) (𝒰 : Filter ℕ) (𝓝 0) := fun a => by
      have ht := tendsto_norm_mk (𝒰 := 𝒰) (BoundedSeq.mapCLM (K' a) y₁ + γ a • y₂)
      have hmk : BanachUltrapower.mk (𝒰 := 𝒰) (BoundedSeq.mapCLM (K' a) y₁ + γ a • y₂) =
          K'U a (BanachUltrapower.mk y₁) + γ a • BanachUltrapower.mk y₂ := rfl
      rw [hmk, (heig a).1, neg_smul, neg_add_cancel, norm_zero] at ht; exact ht
    have ht2 : ∀ a : Fin d, Tendsto (fun n => ‖K' a (y₂.seq n) - γ a • y₁.seq n‖) (𝒰 : Filter ℕ) (𝓝 0) := fun a => by
      have ht := tendsto_norm_mk (𝒰 := 𝒰) (BoundedSeq.mapCLM (K' a) y₂ - γ a • y₁)
      have hmk : BanachUltrapower.mk (𝒰 := 𝒰) (BoundedSeq.mapCLM (K' a) y₂ - γ a • y₁) =
          K'U a (BanachUltrapower.mk y₂) - γ a • BanachUltrapower.mk y₁ := rfl
      rw [hmk, (heig a).2, sub_self, norm_zero] at ht; exact ht
    have hf1_0 : Tendsto (fun n => |f₀ (y₁.seq n)|) (𝒰 : Filter ℕ) (𝓝 0) := by
      refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_)
        (by simpa using (ht2 a₀).const_mul (‖f₀‖ / |γ a₀|))
      have hfeq : |f₀ (K' a₀ (y₂.seq n) - γ a₀ • y₁.seq n)| = |γ a₀| * |f₀ (y₁.seq n)| := by
        rw [map_sub, map_smul, hK_inv _ (hg_skew _ (hK'_mem a₀).1.1) (hK'_mem a₀).1.2,
          zero_sub, abs_neg, smul_eq_mul, abs_mul]
      have hle := f₀.le_opNorm (K' a₀ (y₂.seq n) - γ a₀ • y₁.seq n)
      rw [Real.norm_eq_abs, hfeq] at hle
      rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.2 ha₀)]; linarith
    have hf2_0 : Tendsto (fun n => |f₀ (y₂.seq n)|) (𝒰 : Filter ℕ) (𝓝 0) := by
      refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_)
        (by simpa using (ht1 a₀).const_mul (‖f₀‖ / |γ a₀|))
      have hfeq : |f₀ (K' a₀ (y₁.seq n) + γ a₀ • y₂.seq n)| = |γ a₀| * |f₀ (y₂.seq n)| := by
        rw [map_add, map_smul, hK_inv _ (hg_skew _ (hK'_mem a₀).1.1) (hK'_mem a₀).1.2,
          zero_add, smul_eq_mul, abs_mul]
      have hle := f₀.le_opNorm (K' a₀ (y₁.seq n) + γ a₀ • y₂.seq n)
      rw [Real.norm_eq_abs, hfeq] at hle
      rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.2 ha₀)]; linarith
    let projV : X → V := fun x => ⟨x - f₀ x • x₀, by change f₀ _ = 0; simp [f₀, hfx1]⟩
    let qn : ℕ → Hc HV := fun n => ⟨eVH (projV (y₁.seq n)), eVH (projV (y₂.seq n))⟩
    have hqn_0 : Tendsto (fun n => ‖qn n‖) (𝒰 : Filter ℕ) (𝓝 0) := by
      have hsum_0 : Tendsto (fun n => ∑ a : Fin d, ‖(H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)‖)
          (𝒰 : Filter ℕ) (𝓝 0) := by
        have hterm0 : ∀ a : Fin d, Tendsto (fun n => ‖(H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)‖)
            (𝒰 : Filter ℕ) (𝓝 0) := fun a => by
          set Cq := ‖(eVH : V →L[ℝ] HV)‖
          refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
            (by simpa using (((ht2 a).add (ht1 a)).add (hf1_0.const_mul |γ a|)).add (hf2_0.const_mul |γ a|) |>.const_mul Cq)
          have hre_eq : ((H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).re =
              eVH ⟨K' a (y₂.seq n) - γ a • y₁.seq n + (γ a * f₀ (y₁.seq n)) • x₀, by
                change f₀ _ = 0
                simp only [map_add, map_sub, map_smul, hK_inv _ (hg_skew _ (hK'_mem a).1.1) (hK'_mem a).1.2,
                  show f₀ x₀ = 1 from hfx1, smul_eq_mul]; ring⟩ := by
            apply Subtype.ext
            change (-Complex.I).re • (KV' a (qn n).re).1 - (-Complex.I).im • (KV' a (qn n).im).1 -
                (((γ a : ℝ) : ℂ).re • (qn n).re.1 - ((γ a : ℝ) : ℂ).im • (qn n).im.1) = _
            simp only [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_smul, neg_smul, one_smul,
              sub_neg_eq_add, zero_add, sub_zero]
            change O.eX (K' a (O.eX.symm (O.eX (y₂.seq n - f₀ (y₂.seq n) • x₀)))) -
                γ a • O.eX (y₁.seq n - f₀ (y₁.seq n) • x₀) =
                O.eX (K' a (y₂.seq n) - γ a • y₁.seq n + (γ a * f₀ (y₁.seq n)) • x₀)
            rw [O.eX.symm_apply_apply, map_sub, map_smul, (hK'_mem a).1.2, smul_zero, sub_zero,
              ← map_smul, ← map_sub]
            congr 1; simp only [smul_sub, smul_smul]; abel
          have him_eq : ((H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).im =
              -(eVH ⟨K' a (y₁.seq n) + γ a • y₂.seq n - (γ a * f₀ (y₂.seq n)) • x₀, by
                change f₀ _ = 0
                simp only [map_add, map_sub, map_smul, hK_inv _ (hg_skew _ (hK'_mem a).1.1) (hK'_mem a).1.2,
                  show f₀ x₀ = 1 from hfx1, smul_eq_mul]; ring⟩) := by
            apply Subtype.ext
            change (-Complex.I).im • (KV' a (qn n).re).1 + (-Complex.I).re • (KV' a (qn n).im).1 -
                (((γ a : ℝ) : ℂ).im • (qn n).re.1 + ((γ a : ℝ) : ℂ).re • (qn n).im.1) = _
            simp only [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_smul, neg_smul, one_smul,
              add_zero, zero_add]
            change -(O.eX (K' a (O.eX.symm (O.eX (y₁.seq n - f₀ (y₁.seq n) • x₀))))) -
                γ a • O.eX (y₂.seq n - f₀ (y₂.seq n) • x₀) =
                -(O.eX (K' a (y₁.seq n) + γ a • y₂.seq n - (γ a * f₀ (y₂.seq n)) • x₀))
            rw [O.eX.symm_apply_apply, map_sub, map_smul, (hK'_mem a).1.2, smul_zero, sub_zero,
              ← O.eX.map_smul, ← O.eX.map_neg, ← O.eX.map_sub, ← O.eX.map_neg]
            congr 1; simp only [smul_sub, smul_smul]; abel
          have hnorm_sum : ‖(H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)‖ ≤
              ‖((H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).re‖ +
              ‖((H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).im‖ := by
            have := Hc.norm_sq_eq ((H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n))
            nlinarith [norm_nonneg ((H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)),
              norm_nonneg ((H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).re,
              norm_nonneg ((H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).im]
          have hre_b : ‖((H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).re‖ ≤
              Cq * (‖K' a (y₂.seq n) - γ a • y₁.seq n‖ + |γ a| * |f₀ (y₁.seq n)|) := by
            rw [hre_eq]
            refine ((eVH : V →L[ℝ] HV).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            change ‖K' a (y₂.seq n) - γ a • y₁.seq n + (γ a * f₀ (y₁.seq n)) • x₀‖ ≤ _
            calc _ ≤ ‖K' a (y₂.seq n) - γ a • y₁.seq n‖ + ‖(γ a * f₀ (y₁.seq n)) • x₀‖ := norm_add_le _ _
              _ = ‖K' a (y₂.seq n) - γ a • y₁.seq n‖ + |γ a| * |f₀ (y₁.seq n)| := by
                  rw [norm_smul, Real.norm_eq_abs, abs_mul, hx₀, mul_one]
          have him_b : ‖((H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).im‖ ≤
              Cq * (‖K' a (y₁.seq n) + γ a • y₂.seq n‖ + |γ a| * |f₀ (y₂.seq n)|) := by
            rw [him_eq, norm_neg]
            refine ((eVH : V →L[ℝ] HV).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            change ‖K' a (y₁.seq n) + γ a • y₂.seq n - (γ a * f₀ (y₂.seq n)) • x₀‖ ≤ _
            calc _ ≤ ‖K' a (y₁.seq n) + γ a • y₂.seq n‖ + ‖(γ a * f₀ (y₂.seq n)) • x₀‖ := norm_sub_le _ _
              _ = ‖K' a (y₁.seq n) + γ a • y₂.seq n‖ + |γ a| * |f₀ (y₂.seq n)| := by
                  rw [norm_smul, Real.norm_eq_abs, abs_mul, hx₀, mul_one]
          linarith
        simpa using tendsto_finsetSum Finset.univ fun a _ => hterm0 a
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hsum_0.const_mul (1 / ε₀))
      by_cases h0 : qn n = 0
      · rw [h0, norm_zero]; positivity
      have hpos : 0 < ‖qn n‖ := norm_pos_iff.2 h0
      set w : Hc HV := ((‖qn n‖⁻¹ : ℝ) : ℂ) • qn n
      have hw1 : ‖w‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
      obtain ⟨a, ha⟩ := hlow_H w hw1
      have h1 : ε₀ * ‖qn n‖ ≤ ‖(H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)‖ := by
        have hmul := mul_le_mul_of_nonneg_right ha hpos.le
        have hsm : ((‖qn n‖ : ℝ) : ℂ) • ((H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) w) =
            (H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n) := by
          rw [← map_smul]; congr 1
          simp only [w, smul_smul]; rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
        rw [← hsm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        linarith
      have hle_sum : ‖(H' a - ((γ a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)‖ ≤
          ∑ b : Fin d, ‖(H' b - ((γ b : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)‖ :=
        Finset.single_le_sum (f := fun b : Fin d => ‖(H' b - ((γ b : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)‖)
          (fun b _ => norm_nonneg _) (Finset.mem_univ a)
      rw [← div_eq_inv_mul, le_div_iff₀ hε₀]
      simp only [sub_apply, smul_apply, one_apply_eq_self] at h1 hle_sum
      linarith
    have hy1_0 : Tendsto (fun n => ‖y₁.seq n‖) (𝒰 : Filter ℕ) (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (by simpa using hf1_0.add (hqn_0.const_mul ‖(eVH.symm : HV →L[ℝ] V)‖))
      have heq : y₁.seq n = f₀ (y₁.seq n) • x₀ + (eVH.symm (qn n).re).1 := by
        have hv : (eVH.symm (qn n).re).1 = y₁.seq n - f₀ (y₁.seq n) • x₀ :=
          congrArg Subtype.val (eVH.symm_apply_apply (projV (y₁.seq n)))
        rw [hv]; abel
      conv_lhs => rw [heq]
      calc ‖f₀ (y₁.seq n) • x₀ + (eVH.symm (qn n).re).1‖
          ≤ ‖f₀ (y₁.seq n) • x₀‖ + ‖eVH.symm (qn n).re‖ := norm_add_le _ _
        _ ≤ |f₀ (y₁.seq n)| + ‖(eVH.symm : HV →L[ℝ] V)‖ * ‖qn n‖ := by
            rw [norm_smul, Real.norm_eq_abs, hx₀, mul_one]
            gcongr
            refine ((eVH.symm : HV →L[ℝ] V).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            have := Hc.norm_sq_eq (qn n); nlinarith [norm_nonneg (qn n), norm_nonneg (qn n).re, sq_nonneg ‖(qn n).im‖]
    have hy2_0 : Tendsto (fun n => ‖y₂.seq n‖) (𝒰 : Filter ℕ) (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (by simpa using hf2_0.add (hqn_0.const_mul ‖(eVH.symm : HV →L[ℝ] V)‖))
      have heq : y₂.seq n = f₀ (y₂.seq n) • x₀ + (eVH.symm (qn n).im).1 := by
        have hv : (eVH.symm (qn n).im).1 = y₂.seq n - f₀ (y₂.seq n) • x₀ :=
          congrArg Subtype.val (eVH.symm_apply_apply (projV (y₂.seq n)))
        rw [hv]; abel
      conv_lhs => rw [heq]
      calc ‖f₀ (y₂.seq n) • x₀ + (eVH.symm (qn n).im).1‖
          ≤ ‖f₀ (y₂.seq n) • x₀‖ + ‖eVH.symm (qn n).im‖ := norm_add_le _ _
        _ ≤ |f₀ (y₂.seq n)| + ‖(eVH.symm : HV →L[ℝ] V)‖ * ‖qn n‖ := by
            rw [norm_smul, Real.norm_eq_abs, hx₀, mul_one]
            gcongr
            refine ((eVH.symm : HV →L[ℝ] V).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            have := Hc.norm_sq_eq (qn n); nlinarith [norm_nonneg (qn n), norm_nonneg (qn n).im, sq_nonneg ‖(qn n).re‖]
    exact ⟨norm_eq_zero.1 (tendsto_nhds_unique (tendsto_norm_mk (𝒰 := 𝒰) y₁) hy1_0),
           norm_eq_zero.1 (tendsto_nhds_unique (tendsto_norm_mk (𝒰 := 𝒰) y₂) hy2_0)⟩
  -- Helper: from any `w ∈ (L '' Σ) ∩ S^{d-1}`, construct an exact joint eigenvector `(vre, vim)` in `XU`
  -- with `f₀U vre = 0`, `f₀U vim = 0`, `lim_𝒰 (‖O.eX vre_n‖² + ‖O.eX vim_n‖²) = 1`, AND weight-shifted lifts `(B, C) ∈ gU × gU`!
  have hlift_weight : ∀ (w : EuclideanSpace ℝ (Fin d)), w ∈ L '' S_spec → ‖w‖ = 1 →
      ∃ (vre vim : XU) (B C : XU →L[ℝ] XU) (vre_b vim_b : BoundedSeq X),
        BanachUltrapower.mk (𝒰 := 𝒰) vre_b = vre ∧ BanachUltrapower.mk (𝒰 := 𝒰) vim_b = vim ∧
        (∀ n, ‖O.eX (vre_b.seq n)‖ ^ 2 + ‖O.eX (vim_b.seq n)‖ ^ 2 = 1) ∧
        (∀ a : Fin d, K'U a vre = (-w a) • vim ∧ K'U a vim = w a • vre) ∧
        B ∈ gU ∧ C ∈ gU ∧ B x₀U = vre ∧ C x₀U = vim ∧
        (∀ a : Fin d, opBracket (K'U a) B = (-w a) • C ∧ opBracket (K'U a) C = w a • B) := by
    intro w hw hw1
    obtain ⟨x, hxS, rfl⟩ := hw
    have hw_spec : L x ∈ jointApproxSpec H' := hL_spec x hxS
    choose qn hqn1 hqn_app using fun n : ℕ => hw_spec (1 / ((n : ℝ) + 1)) (by positivity)
    let vre_b : BoundedSeq X :=
      ⟨fun n => (eVH.symm (qn n).re).1, ‖(eVH.symm : HV →L[ℝ] V)‖, norm_nonneg (eVH.symm : HV →L[ℝ] V), fun n => by
        change ‖eVH.symm (qn n).re‖ ≤ _
        refine ((eVH.symm : HV →L[ℝ] V).le_opNorm _).trans ?_
        have hre : ‖(qn n).re‖ ≤ 1 := by
          have h := Hc.norm_sq_eq (qn n); rw [hqn1 n, one_pow] at h
          nlinarith [norm_nonneg (qn n).re, sq_nonneg ‖(qn n).im‖]
        exact mul_le_of_le_one_right (norm_nonneg (eVH.symm : HV →L[ℝ] V)) hre⟩
    let vim_b : BoundedSeq X :=
      ⟨fun n => (eVH.symm (qn n).im).1, ‖(eVH.symm : HV →L[ℝ] V)‖, norm_nonneg (eVH.symm : HV →L[ℝ] V), fun n => by
        change ‖eVH.symm (qn n).im‖ ≤ _
        refine ((eVH.symm : HV →L[ℝ] V).le_opNorm _).trans ?_
        have him : ‖(qn n).im‖ ≤ 1 := by
          have h := Hc.norm_sq_eq (qn n); rw [hqn1 n, one_pow] at h
          nlinarith [norm_nonneg (qn n).im, sq_nonneg ‖(qn n).re‖]
        exact mul_le_of_le_one_right (norm_nonneg (eVH.symm : HV →L[ℝ] V)) him⟩
    let vre : XU := BanachUltrapower.mk vre_b
    let vim : XU := BanachUltrapower.mk vim_b
    have hnorm_sq : ∀ n, ‖O.eX (vre_b.seq n)‖ ^ 2 + ‖O.eX (vim_b.seq n)‖ ^ 2 = 1 := fun n => by
      have hre : O.eX (vre_b.seq n) = (qn n).re.1 := O.eX.apply_symm_apply _
      have him : O.eX (vim_b.seq n) = (qn n).im.1 := O.eX.apply_symm_apply _
      rw [hre, him]
      have h := Hc.norm_sq_eq (qn n); rw [hqn1 n, one_pow] at h
      exact h.symm
    have hfre : f₀U vre = 0 :=
      tendsto_nhds_unique (hf₀_tendsto vre_b) (tendsto_const_nhds.congr fun n => ((eVH.symm (qn n).re).2).symm)
    have hfim : f₀U vim = 0 :=
      tendsto_nhds_unique (hf₀_tendsto vim_b) (tendsto_const_nhds.congr fun n => ((eVH.symm (qn n).im).2).symm)
    have heig_v : ∀ a : Fin d, K'U a vre = (-(L x a)) • vim ∧ K'U a vim = (L x a) • vre := fun a => by
      constructor
      · rw [neg_smul, ← add_eq_zero_iff_eq_neg, ← norm_eq_zero]
        have ht := tendsto_norm_mk (𝒰 := 𝒰) (BoundedSeq.mapCLM (K' a) vre_b + (L x a) • vim_b)
        have hmk : BanachUltrapower.mk (𝒰 := 𝒰) (BoundedSeq.mapCLM (K' a) vre_b + (L x a) • vim_b) =
            K'U a vre + (L x a) • vim := rfl
        rw [hmk] at ht
        refine tendsto_nhds_unique ht (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
          (by simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.cofinite_eq_atTop ▸ h𝒰_le)).const_mul
            ‖(eVH.symm : HV →L[ℝ] V)‖)))
        have hEq : K' a (vre_b.seq n) + (L x a) • vim_b.seq n =
            (eVH.symm (KV' a (qn n).re + (L x a) • (qn n).im)).1 := by
          change K' a (O.eX.symm (qn n).re.1) + (L x a) • O.eX.symm (qn n).im.1 =
            O.eX.symm (O.eX (K' a (O.eX.symm (qn n).re.1)) + (L x a) • (qn n).im.1)
          rw [map_add, O.eX.symm_apply_apply, map_smul]
        change ‖K' a (vre_b.seq n) + (L x a) • vim_b.seq n‖ ≤ _
        rw [hEq]
        refine ((eVH.symm : HV →L[ℝ] V).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        have him : ((H' a - ((L x a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).im =
            -(KV' a (qn n).re + (L x a) • (qn n).im) := by
          change ((-Complex.I).im • KV' a (qn n).re + (-Complex.I).re • KV' a (qn n).im) -
              (((L x a : ℝ) : ℂ).im • (qn n).re + ((L x a : ℝ) : ℂ).re • (qn n).im) = _
          simp [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]; abel
        have hsq := Hc.norm_sq_eq ((H' a - ((L x a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n))
        have hle : ‖KV' a (qn n).re + (L x a) • (qn n).im‖ ≤
            ‖(H' a - ((L x a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)‖ := by
          rw [← norm_neg, ← him]
          nlinarith [norm_nonneg ((H' a - ((L x a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)),
            norm_nonneg ((H' a - ((L x a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).im,
            sq_nonneg ‖((H' a - ((L x a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).re‖]
        exact hle.trans (by simpa only [one_div] using (hqn_app n a).le)
      · rw [← sub_eq_zero, ← norm_eq_zero]
        have ht := tendsto_norm_mk (𝒰 := 𝒰) (BoundedSeq.mapCLM (K' a) vim_b - (L x a) • vre_b)
        have hmk : BanachUltrapower.mk (𝒰 := 𝒰) (BoundedSeq.mapCLM (K' a) vim_b - (L x a) • vre_b) =
            K'U a vim - (L x a) • vre := rfl
        rw [hmk] at ht
        refine tendsto_nhds_unique ht (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
          (by simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.cofinite_eq_atTop ▸ h𝒰_le)).const_mul
            ‖(eVH.symm : HV →L[ℝ] V)‖)))
        have hEq : K' a (vim_b.seq n) - (L x a) • vre_b.seq n =
            (eVH.symm (KV' a (qn n).im - (L x a) • (qn n).re)).1 := by
          change K' a (O.eX.symm (qn n).im.1) - (L x a) • O.eX.symm (qn n).re.1 =
            O.eX.symm (O.eX (K' a (O.eX.symm (qn n).im.1)) - (L x a) • (qn n).re.1)
          rw [map_sub, O.eX.symm_apply_apply, map_smul]
        change ‖K' a (vim_b.seq n) - (L x a) • vre_b.seq n‖ ≤ _
        rw [hEq]
        refine ((eVH.symm : HV →L[ℝ] V).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        have hre : ((H' a - ((L x a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).re =
            KV' a (qn n).im - (L x a) • (qn n).re := by
          change ((-Complex.I).re • KV' a (qn n).re - (-Complex.I).im • KV' a (qn n).im) -
              (((L x a : ℝ) : ℂ).re • (qn n).re - ((L x a : ℝ) : ℂ).im • (qn n).im) = _
          simp [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]
        have hsq := Hc.norm_sq_eq ((H' a - ((L x a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n))
        have hle : ‖KV' a (qn n).im - (L x a) • (qn n).re‖ ≤
            ‖(H' a - ((L x a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)‖ := by
          rw [← hre]
          nlinarith [norm_nonneg ((H' a - ((L x a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)),
            norm_nonneg ((H' a - ((L x a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).re,
            sq_nonneg ‖((H' a - ((L x a : ℝ) : ℂ) • (1 : Hc HV →L[ℂ] Hc HV)) (qn n)).im‖]
        exact hle.trans (by simpa only [one_div] using (hqn_app n a).le)
    -- Lift `vre, vim` via `hgU_uit` to `B₀, C₀ ∈ gU`, then weight-shift using `a_*` with `(L x) a_* ≠ 0`!
    obtain ⟨B₀, hB₀g, hB₀x, -⟩ := hgU_uit x₀U f₀U hx₀U1 hf₀U1 hf₀Ux vre hfre
    obtain ⟨C₀, hC₀g, hC₀x, -⟩ := hgU_uit x₀U f₀U hx₀U1 hf₀U1 hf₀Ux vim hfim
    have ha_ex : ∃ a : Fin d, L x a ≠ 0 := by
      by_contra h0; push Not at h0
      have : L x = 0 := by ext a; exact h0 a
      rw [this, norm_zero] at hw1; norm_num at hw1
    obtain ⟨a₀, ha₀⟩ := ha_ex
    let B : XU →L[ℝ] XU := (L x a₀)⁻¹ • opBracket (K'U a₀) C₀
    let C : XU →L[ℝ] XU := (-(L x a₀)⁻¹) • opBracket (K'U a₀) B₀
    have hBg : B ∈ gU := hgU_lie.2.2.2.1 _ _ (hgU_lie.2.2.2.2 _ (hK'U_mem a₀).1.1 _ hC₀g)
    have hCg : C ∈ gU := hgU_lie.2.2.2.1 _ _ (hgU_lie.2.2.2.2 _ (hK'U_mem a₀).1.1 _ hB₀g)
    have hBx0 : B x₀U = vre := by
      change (L x a₀)⁻¹ • (K'U a₀ (C₀ x₀U) - C₀ (K'U a₀ x₀U)) = vre
      rw [(hK'U_mem a₀).1.2, map_zero, sub_zero, hC₀x, (heig_v a₀).2, smul_smul, inv_mul_cancel₀ ha₀, one_smul]
    have hCx0 : C x₀U = vim := by
      change (-(L x a₀)⁻¹) • (K'U a₀ (B₀ x₀U) - B₀ (K'U a₀ x₀U)) = vim
      rw [(hK'U_mem a₀).1.2, map_zero, sub_zero, hB₀x, (heig_v a₀).1, smul_smul, neg_mul_neg,
        inv_mul_cancel₀ ha₀, one_smul]
    have hK'U_comm : ∀ a b : Fin d, opBracket (K'U a) (K'U b) = 0 := fun a b =>
      (hK'U_mem a).2 (K'U b) (hK'U_mem b).1
    have hjac : ∀ P Q R : XU →L[ℝ] XU,
        opBracket P (opBracket Q R) = opBracket (opBracket P Q) R + opBracket Q (opBracket P R) := by
      intro P Q R; ext y; simp only [opBracket, sub_apply, add_apply, mul_apply_eq_comp, map_sub]; abel
    have hbr_eig : ∀ a : Fin d, opBracket (K'U a) B = (-(L x a)) • C ∧ opBracket (K'U a) C = (L x a) • B := fun a => by
      have hdiff1 : opBracket (K'U a) B₀ + (L x a) • C₀ ∈ isotropySet gU x₀U :=
        ⟨hgU_lie.2.2.1 _ (hgU_lie.2.2.2.2 _ (hK'U_mem a).1.1 _ hB₀g) _ (hgU_lie.2.2.2.1 _ _ hC₀g), by
          change (K'U a (B₀ x₀U) - B₀ (K'U a x₀U)) + (L x a) • C₀ x₀U = 0
          rw [(hK'U_mem a).1.2, map_zero, sub_zero, hB₀x, hC₀x, (heig_v a).1, neg_smul, neg_add_cancel]⟩
      have hdiff2 : opBracket (K'U a) C₀ - (L x a) • B₀ ∈ isotropySet gU x₀U :=
        ⟨by rw [sub_eq_add_neg]; exact hgU_lie.2.2.1 _ (hgU_lie.2.2.2.2 _ (hK'U_mem a).1.1 _ hC₀g) _ (by simpa using hgU_lie.2.2.2.1 (-(L x a)) _ hB₀g), by
          change (K'U a (C₀ x₀U) - C₀ (K'U a x₀U)) - (L x a) • B₀ x₀U = 0
          rw [(hK'U_mem a).1.2, map_zero, sub_zero, hB₀x, hC₀x, (heig_v a).2, sub_self]⟩
      have hcomm1 := (hK'U_mem a₀).2 _ hdiff1
      have hcomm2 := (hK'U_mem a₀).2 _ hdiff2
      have hlin : ∀ (P Q R : XU →L[ℝ] XU) (r : ℝ),
          opBracket P (Q + r • R) = opBracket P Q + r • opBracket P R := by
        intro P Q R r; ext y; simp [opBracket, map_add, map_smul, smul_sub]; abel
      have hlin_sub : ∀ (P Q R : XU →L[ℝ] XU) (r : ℝ),
          opBracket P (Q - r • R) = opBracket P Q - r • opBracket P R := by
        intro P Q R r; ext y; simp [opBracket, map_sub, map_smul, smul_sub]; abel
      have hswap : ∀ (R : XU →L[ℝ] XU), opBracket (K'U a) (opBracket (K'U a₀) R) =
          opBracket (K'U a₀) (opBracket (K'U a) R) := fun R => by
        rw [hjac (K'U a) (K'U a₀) R, hK'U_comm a a₀, show opBracket 0 R = 0 by simp [opBracket], zero_add]
      constructor
      · have h1 : opBracket (K'U a) B = (L x a₀)⁻¹ • opBracket (K'U a) (opBracket (K'U a₀) C₀) := by
          ext y; simp [B, opBracket, map_smul, smul_sub]
        rw [h1, hswap C₀]
        rw [hlin_sub] at hcomm2
        have h2 : opBracket (K'U a₀) (opBracket (K'U a) C₀) = (L x a) • opBracket (K'U a₀) B₀ := sub_eq_zero.1 hcomm2
        rw [h2]; simp only [C, smul_smul]; congr 1; ring
      · have h1 : opBracket (K'U a) C = (-(L x a₀)⁻¹) • opBracket (K'U a) (opBracket (K'U a₀) B₀) := by
          ext y; simp [C, opBracket, map_smul, smul_sub]; abel
        rw [h1, hswap B₀]
        rw [hlin] at hcomm1
        have h2 : opBracket (K'U a₀) (opBracket (K'U a) B₀) = -((L x a) • opBracket (K'U a₀) C₀) :=
          eq_neg_of_add_eq_zero_left hcomm1
        rw [h2, smul_neg, neg_smul, neg_neg]; simp only [B, smul_smul]; congr 1; ring
    exact ⟨vre, vim, B, C, vre_b, vim_b, rfl, rfl, hnorm_sq, heig_v, hBg, hCg, hBx0, hCx0, hbr_eig⟩
  -- Apply `hlift_weight` to `u_* := u_pt iStar` and each `u_j := u_pt (idx j)` (`j : Fin (d - 3)`)!
  obtain ⟨vstar_re, vstar_im, Bstar, Cstar, vstar_re_b, vstar_im_b, hvstar_re_mk, hvstar_im_mk,
      hvstar_sq, hvstar_eig, hBstar_g, hCstar_g, hBstar_x0, hCstar_x0, hBstar_br⟩ :=
    hlift_weight (u_pt iStar) (hu_pt iStar).1 (hu_pt iStar).2.1
  choose ure uim Bj Cj ure_b uim_b hure_mk huim_mk huj_sq _ hBj_g hCj_g hBj_x0 hCj_x0 hBj_br using
    fun j : Fin (d - 3) => hlift_weight (u_pt (idx j)) (hu_pt (idx j)).1 (hu_pt (idx j)).2.1
  -- Step 4: Pairing at `z_re := B_* v_*_re + C_* v_*_im`!
  -- Show `f₀U (B_* v_*_re + C_* v_*_im) = -1 ≠ 0`!
  have hf₀U_skew : ∀ S ∈ gU, ∀ (yb : BoundedSeq X),
      (∀ n, ‖O.eX (yb.seq n)‖ ≤ ‖(O.eX : X →L[ℝ] O.HE)‖ * yb.bound) →
      ∀ (s_re_b : BoundedSeq X), BanachUltrapower.mk (𝒰 := 𝒰) s_re_b = S x₀U →
      Tendsto (fun n => -⟪O.eX (s_re_b.seq n), O.eX (yb.seq n)⟫_ℝ) (𝒰 : Filter ℕ)
        (𝓝 (f₀U (S (BanachUltrapower.mk yb)))) := by
    intro S hSgU yb _ s_re_b hs_mk
    -- Approximate `S` by `ultraCLM Sn` with `Sn n ∈ g`: `f₀ (Sn n (yb.seq n)) = -⟪O.eX (Sn n x₀), O.eX (yb.seq n)⟫_ℝ`!
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.mem_closure_iff] at hSgU
    set M := ‖(O.eX : X →L[ℝ] O.HE)‖ ^ 2 * yb.bound + yb.bound + 1
    have hMpos : 0 < M := by dsimp [M]; nlinarith [sq_nonneg ‖(O.eX : X →L[ℝ] O.HE)‖, yb.bound_nonneg]
    obtain ⟨U, hU_mem, hSU⟩ := hSgU (ε / (3 * M)) (by positivity)
    rw [dist_eq_norm] at hSU
    obtain ⟨Sn, ⟨CS, hCS0, hCS⟩, hSn_g, rfl⟩ := hU_mem
    have hf_diff : |f₀U (S (BanachUltrapower.mk yb)) - f₀U (ultraCLM (𝒰 := 𝒰) Sn ⟨CS, hCS0, hCS⟩ (BanachUltrapower.mk yb))| < ε / 3 := by
      rw [← map_sub, ← sub_apply]
      have h1 := f₀U.le_opNorm ((S - ultraCLM (𝒰 := 𝒰) Sn ⟨CS, hCS0, hCS⟩) (BanachUltrapower.mk yb))
      have h2 := (S - ultraCLM (𝒰 := 𝒰) Sn ⟨CS, hCS0, hCS⟩).le_opNorm (BanachUltrapower.mk yb)
      have hyb_le : ‖(BanachUltrapower.mk yb : XU)‖ ≤ yb.bound := norm_mk_le_of_forall yb.le_bound
      have hM : yb.bound ≤ M := by dsimp [M]; nlinarith [sq_nonneg ‖(O.eX : X →L[ℝ] O.HE)‖, yb.bound_nonneg]
      have : ‖f₀U ((S - ultraCLM (𝒰 := 𝒰) Sn ⟨CS, hCS0, hCS⟩) (BanachUltrapower.mk yb))‖ ≤
          1 * ((ε / (3 * M)) * yb.bound) := by
        calc _ ≤ ‖f₀U‖ * ‖(S - ultraCLM (𝒰 := 𝒰) Sn ⟨CS, hCS0, hCS⟩) (BanachUltrapower.mk yb)‖ := h1
          _ ≤ 1 * (‖S - ultraCLM (𝒰 := 𝒰) Sn ⟨CS, hCS0, hCS⟩‖ * ‖(BanachUltrapower.mk yb : XU)‖) :=
              mul_le_mul hf₀U1 h2 (norm_nonneg _) zero_le_one
          _ ≤ 1 * ((ε / (3 * M)) * yb.bound) := by gcongr
      rw [Real.norm_eq_abs] at this
      have hlt : (ε / (3 * M)) * yb.bound < ε / 3 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        dsimp [M]
        nlinarith [mul_nonneg (sq_nonneg ‖(O.eX : X →L[ℝ] O.HE)‖) yb.bound_nonneg, hε]
      linarith
    have hev1 : ∀ᶠ n in (𝒰 : Filter ℕ),
        |f₀ (Sn n (yb.seq n)) - f₀U (ultraCLM (𝒰 := 𝒰) Sn ⟨CS, hCS0, hCS⟩ (BanachUltrapower.mk yb))| < ε / 3 := by
      have ht := hf₀_tendsto (BoundedSeq.mapCLMSeq Sn ⟨CS, hCS0, hCS⟩ yb)
      exact ht.eventually (Metric.ball_mem_nhds _ (by positivity))
    have hev2 : ∀ᶠ n in (𝒰 : Filter ℕ), ‖s_re_b.seq n - Sn n x₀‖ < ε / (3 * M) := by
      have hlt : ‖BanachUltrapower.mk (𝒰 := 𝒰) s_re_b - ultraCLM (𝒰 := 𝒰) Sn ⟨CS, hCS0, hCS⟩ x₀U‖ < ε / (3 * M) := by
        rw [hs_mk, ← sub_apply]
        exact ((S - ultraCLM (𝒰 := 𝒰) Sn ⟨CS, hCS0, hCS⟩).le_opNorm x₀U).trans_lt (by rw [hx₀U1, mul_one]; exact hSU)
      have ht := tendsto_norm_mk (𝒰 := 𝒰) (s_re_b - BoundedSeq.mapCLMSeq Sn ⟨CS, hCS0, hCS⟩
        ⟨fun _ => x₀, 1, zero_le_one, fun _ => hx₀.le⟩)
      exact ht.eventually (Iio_mem_nhds hlt)
    filter_upwards [hev1, hev2] with n hn1 hn2
    rw [Real.dist_eq]
    have hinner_diff : |-⟪O.eX (s_re_b.seq n), O.eX (yb.seq n)⟫_ℝ - f₀ (Sn n (yb.seq n))| < ε / 3 := by
      rw [hf_skew (Sn n) (hg_skew _ (hSn_g n)) (yb.seq n), sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
        ← inner_sub_left, ← map_sub]
      calc |⟪O.eX (Sn n x₀ - s_re_b.seq n), O.eX (yb.seq n)⟫_ℝ|
          ≤ ‖O.eX (Sn n x₀ - s_re_b.seq n)‖ * ‖O.eX (yb.seq n)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖(O.eX : X →L[ℝ] O.HE)‖ * ‖s_re_b.seq n - Sn n x₀‖) * (‖(O.eX : X →L[ℝ] O.HE)‖ * yb.bound) := by
            gcongr
            · rw [norm_sub_rev]; exact (O.eX : X →L[ℝ] O.HE).le_opNorm _
            · exact ((O.eX : X →L[ℝ] O.HE).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (yb.le_bound n) (norm_nonneg _))
        _ = (‖(O.eX : X →L[ℝ] O.HE)‖ ^ 2 * yb.bound) * ‖s_re_b.seq n - Sn n x₀‖ := by ring
        _ ≤ (‖(O.eX : X →L[ℝ] O.HE)‖ ^ 2 * yb.bound) * (ε / (3 * M)) :=
            mul_le_mul_of_nonneg_left hn2.le (mul_nonneg (sq_nonneg _) yb.bound_nonneg)
        _ < ε / 3 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            dsimp [M]; nlinarith [yb.bound_nonneg, hε]
    have htri : |-⟪O.eX (s_re_b.seq n), O.eX (yb.seq n)⟫_ℝ - f₀U (S (BanachUltrapower.mk yb))| ≤
        |-⟪O.eX (s_re_b.seq n), O.eX (yb.seq n)⟫_ℝ - f₀ (Sn n (yb.seq n))| +
        |f₀ (Sn n (yb.seq n)) - f₀U (ultraCLM (𝒰 := 𝒰) Sn ⟨CS, hCS0, hCS⟩ (BanachUltrapower.mk yb))| +
        |f₀U (S (BanachUltrapower.mk yb)) - f₀U (ultraCLM (𝒰 := 𝒰) Sn ⟨CS, hCS0, hCS⟩ (BanachUltrapower.mk yb))| := by
      have h1 := abs_sub_le (-⟪O.eX (s_re_b.seq n), O.eX (yb.seq n)⟫_ℝ) (f₀ (Sn n (yb.seq n)))
        (f₀U (S (BanachUltrapower.mk yb)))
      have h2 := abs_sub_le (f₀ (Sn n (yb.seq n)))
        (f₀U (ultraCLM (𝒰 := 𝒰) Sn ⟨CS, hCS0, hCS⟩ (BanachUltrapower.mk yb)))
        (f₀U (S (BanachUltrapower.mk yb)))
      rw [abs_sub_comm (f₀U (ultraCLM (𝒰 := 𝒰) Sn ⟨CS, hCS0, hCS⟩ (BanachUltrapower.mk yb)))] at h2
      linarith
    linarith
  let zre : XU := Bstar vstar_re + Cstar vstar_im
  let zim : XU := Bstar vstar_im - Cstar vstar_re
  have hzre_f : f₀U zre = -1 := by
    have h1 := hf₀U_skew Bstar hBstar_g vstar_re_b (fun n => ((O.eX : X →L[ℝ] O.HE).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (vstar_re_b.le_bound n) (norm_nonneg _))) vstar_re_b (hvstar_re_mk.trans hBstar_x0.symm)
    have h2 := hf₀U_skew Cstar hCstar_g vstar_im_b (fun n => ((O.eX : X →L[ℝ] O.HE).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (vstar_im_b.le_bound n) (norm_nonneg _))) vstar_im_b (hvstar_im_mk.trans hCstar_x0.symm)
    rw [hvstar_re_mk] at h1; rw [hvstar_im_mk] at h2
    have hadd := h1.add h2
    have hconst : (fun n => -⟪O.eX (vstar_re_b.seq n), O.eX (vstar_re_b.seq n)⟫_ℝ +
        -⟪O.eX (vstar_im_b.seq n), O.eX (vstar_im_b.seq n)⟫_ℝ) = fun _ => (-1 : ℝ) := funext fun n => by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; linarith [hvstar_sq n]
    rw [hconst, ← map_add] at hadd
    exact tendsto_nhds_unique hadd tendsto_const_nhds
  have hzre_ne : zre ≠ 0 := fun h0 => by rw [h0, map_zero] at hzre_f; norm_num at hzre_f
  have hzre_pos : 0 < ‖zre‖ := norm_pos_iff.2 hzre_ne
  let yhat : XU := ‖zre‖⁻¹ • zre
  have hyhat1 : ‖yhat‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hzre_pos, inv_mul_cancel₀ hzre_pos.ne']
  -- Every `K'U a` annihilates `zre` (hence `K'U a ∈ isotropySet gU yhat`)!
  have hK'U_yhat : ∀ a : Fin d, K'U a ∈ isotropySet gU yhat := fun a => by
    refine ⟨(hK'U_mem a).1.1, ?_⟩
    have hz0 : K'U a zre = 0 := by
      have hbrB := DFunLike.congr_fun (hBstar_br a).1 vstar_re
      have hbrC := DFunLike.congr_fun (hBstar_br a).2 vstar_im
      simp only [opBracket, sub_apply, mul_apply_eq_comp, smul_apply] at hbrB hbrC
      rw [(hvstar_eig a).1, map_smul] at hbrB
      rw [(hvstar_eig a).2, map_smul] at hbrC
      change K'U a (Bstar vstar_re + Cstar vstar_im) = 0
      rw [map_add]
      have h1 : K'U a (Bstar vstar_re) = (-(u_pt iStar a)) • (Bstar vstar_im + Cstar vstar_re) := by
        have := eq_add_of_sub_eq hbrB; rw [this]; simp only [neg_smul, smul_add]; abel
      have h2 : K'U a (Cstar vstar_im) = (u_pt iStar a) • (Bstar vstar_im + Cstar vstar_re) := by
        have := eq_add_of_sub_eq hbrC; rw [this, smul_add, add_comm]
      rw [h1, h2, neg_smul, neg_add_cancel]
    change K'U a (‖zre‖⁻¹ • zre) = 0; rw [map_smul, hz0, smul_zero]
  -- Every `Bj j, Cj j` annihilates `zre` (hence lies in `isotropySet gU yhat`)!
  have hBC_yhat : ∀ j : Fin (d - 3), Bj j ∈ isotropySet gU yhat ∧ Cj j ∈ isotropySet gU yhat := by
    intro j
    set uj := u_pt (idx j)
    set uStar := u_pt iStar
    have hnorm_add : 1 < ‖uj + uStar‖ := by
      have hsq : 1 < ‖uj + uStar‖ ^ 2 := by
        rw [norm_add_sq_real, (hu_pt (idx j)).2.1, (hu_pt iStar).2.1]
        have hlt := (abs_lt.1 (hidx_good j)).1
        rw [real_inner_comm] at hlt; nlinarith
      nlinarith [norm_nonneg (uj + uStar)]
    have hnorm_sub : 1 < ‖uj - uStar‖ := by
      have hsq : 1 < ‖uj - uStar‖ ^ 2 := by
        rw [norm_sub_sq_real, (hu_pt (idx j)).2.1, (hu_pt iStar).2.1]
        have hlt := (abs_lt.1 (hidx_good j)).2
        rw [real_inner_comm] at hlt; nlinarith
      nlinarith [norm_nonneg (uj - uStar)]
    have hnorm_neg_add : 1 < ‖-(uj + uStar)‖ := by rwa [norm_neg]
    -- 1. `S_j v_* = 0` and `S̄_j v_* = 0` (`(Bj v_*_re - Cj v_*_im, Bj v_*_im + Cj v_*_re)` has weight `uj + u_*`,
    --    `(Bj v_*_re + Cj v_*_im, Bj v_*_im - Cj v_*_re)` has weight `-uj + u_*` = `-(uj - u_*)`)!
    have hSv1 : Bj j vstar_re - Cj j vstar_im = 0 ∧ Bj j vstar_im + Cj j vstar_re = 0 := by
      refine hno_weight (uj + uStar) hnorm_add _ _ fun a => ?_
      have hb1 := DFunLike.congr_fun (hBj_br j a).1 vstar_re
      have hb2 := DFunLike.congr_fun (hBj_br j a).1 vstar_im
      have hc1 := DFunLike.congr_fun (hBj_br j a).2 vstar_re
      have hc2 := DFunLike.congr_fun (hBj_br j a).2 vstar_im
      simp only [opBracket, sub_apply, mul_apply_eq_comp, smul_apply] at hb1 hb2 hc1 hc2
      rw [(hvstar_eig a).1, map_smul] at hb1 hc1
      rw [(hvstar_eig a).2, map_smul] at hb2 hc2
      constructor
      · rw [map_sub, eq_add_of_sub_eq hb1, eq_add_of_sub_eq hc2]
        change ((-(uj a)) • Cj j vstar_re + (-(uStar a)) • Bj j vstar_im) -
            (uj a • Bj j vstar_im + uStar a • Cj j vstar_re) =
            (-(uj a + uStar a)) • (Bj j vstar_im + Cj j vstar_re)
        simp only [neg_smul, smul_add, add_smul]; module
      · rw [map_add, eq_add_of_sub_eq hb2, eq_add_of_sub_eq hc1]
        change ((-(uj a)) • Cj j vstar_im + uStar a • Bj j vstar_re) +
            (uj a • Bj j vstar_re + (-(uStar a)) • Cj j vstar_im) =
            (uj a + uStar a) • (Bj j vstar_re - Cj j vstar_im)
        simp only [neg_smul, smul_sub, add_smul]; module
    have hSv2 : Bj j vstar_re + Cj j vstar_im = 0 ∧ Bj j vstar_im - Cj j vstar_re = 0 := by
      have hnorm_neg_sub : 1 < ‖uStar - uj‖ := by rw [norm_sub_rev]; exact hnorm_sub
      refine hno_weight (uStar - uj) hnorm_neg_sub _ _ fun a => ?_
      have hb1 := DFunLike.congr_fun (hBj_br j a).1 vstar_re
      have hb2 := DFunLike.congr_fun (hBj_br j a).1 vstar_im
      have hc1 := DFunLike.congr_fun (hBj_br j a).2 vstar_re
      have hc2 := DFunLike.congr_fun (hBj_br j a).2 vstar_im
      simp only [opBracket, sub_apply, mul_apply_eq_comp, smul_apply] at hb1 hb2 hc1 hc2
      rw [(hvstar_eig a).1, map_smul] at hb1 hc1
      rw [(hvstar_eig a).2, map_smul] at hb2 hc2
      constructor
      · rw [map_add, eq_add_of_sub_eq hb1, eq_add_of_sub_eq hc2]
        change ((-(uj a)) • Cj j vstar_re + (-(uStar a)) • Bj j vstar_im) +
            (uj a • Bj j vstar_im + uStar a • Cj j vstar_re) =
            (-(uStar a - uj a)) • (Bj j vstar_im - Cj j vstar_re)
        simp only [neg_smul, smul_sub, sub_smul]; module
      · rw [map_sub, eq_add_of_sub_eq hb2, eq_add_of_sub_eq hc1]
        change ((-(uj a)) • Cj j vstar_im + uStar a • Bj j vstar_re) -
            (uj a • Bj j vstar_re + (-(uStar a)) • Cj j vstar_im) =
            (uStar a - uj a) • (Bj j vstar_re + Cj j vstar_im)
        simp only [neg_smul, smul_add, sub_smul]; module
    have hBvre0 : Bj j vstar_re = 0 := by
      have : (2 : ℝ) • Bj j vstar_re = 0 := by
        rw [two_smul, show Bj j vstar_re + Bj j vstar_re = (Bj j vstar_re - Cj j vstar_im) + (Bj j vstar_re + Cj j vstar_im) by abel,
          hSv1.1, hSv2.1, add_zero]
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    have hCvim0 : Cj j vstar_im = 0 := by
      have := hSv2.1; rw [hBvre0, zero_add] at this; exact this
    have hBvim0 : Bj j vstar_im = 0 := by
      have : (2 : ℝ) • Bj j vstar_im = 0 := by
        rw [two_smul, show Bj j vstar_im + Bj j vstar_im = (Bj j vstar_im + Cj j vstar_re) + (Bj j vstar_im - Cj j vstar_re) by abel,
          hSv1.2, hSv2.2, add_zero]
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    have hCvre0 : Cj j vstar_re = 0 := by
      have := hSv1.2; rw [hBvim0, zero_add] at this; exact this
    -- 2. Commutators `[Bj j, Bstar]`, `[Bj j, Cstar]`, `[Cj j, Bstar]`, `[Cj j, Cstar]` ALL VANISH!
    -- Wait: `(P1, Q1) := ([Bj, B*] + [Cj, C*], [Cj, B*] - [Bj, C*])` has weight `uj - u_*`!
    -- `(P2, Q2) := ([Bj, B*] - [Cj, C*], -[Cj, B*] - [Bj, C*])` has weight `-(uj + u_*)`!
    have hjac : ∀ P Q R : XU →L[ℝ] XU,
        opBracket P (opBracket Q R) = opBracket (opBracket P Q) R + opBracket Q (opBracket P R) := by
      intro P Q R; ext y; simp only [opBracket, sub_apply, add_apply, mul_apply_eq_comp, map_sub]; abel
    have hkill_pair : ∀ (γ : EuclideanSpace ℝ (Fin d)), 1 < ‖γ‖ →
        ∀ (P Q : XU →L[ℝ] XU), P ∈ gU → Q ∈ gU →
        (∀ a : Fin d, opBracket (K'U a) P = (-γ a) • Q ∧ opBracket (K'U a) Q = γ a • P) →
        P = 0 ∧ Q = 0 := by
      intro γ hγ1 P Q hPg hQg heig
      have hPx0 : P x₀U = 0 ∧ Q x₀U = 0 := by
        refine hno_weight γ hγ1 (P x₀U) (Q x₀U) fun a => ?_
        have h1 := DFunLike.congr_fun (heig a).1 x₀U
        have h2 := DFunLike.congr_fun (heig a).2 x₀U
        simp only [opBracket, sub_apply, mul_apply_eq_comp, (hK'U_mem a).1.2, map_zero,
          sub_zero, smul_apply] at h1 h2
        exact ⟨h1, h2⟩
      have hγ_ne : ∃ a : Fin d, γ a ≠ 0 := by
        by_contra h0; push Not at h0
        have : γ = 0 := by ext a; exact h0 a
        rw [this, norm_zero] at hγ1; norm_num at hγ1
      obtain ⟨a₀, ha₀⟩ := hγ_ne
      have hP0 : opBracket (K'U a₀) P = 0 := (hK'U_mem a₀).2 P ⟨hPg, hPx0.1⟩
      have hQ0 : opBracket (K'U a₀) Q = 0 := (hK'U_mem a₀).2 Q ⟨hQg, hPx0.2⟩
      rw [(heig a₀).1] at hP0; rw [(heig a₀).2] at hQ0
      exact ⟨(smul_eq_zero.1 hQ0).resolve_left ha₀, (smul_eq_zero.1 hP0).resolve_left (neg_ne_zero.2 ha₀)⟩
    have hPQ1 : opBracket (Bj j) Bstar + opBracket (Cj j) Cstar = 0 ∧
        opBracket (Cj j) Bstar - opBracket (Bj j) Cstar = 0 := by
      have hQ1_mem : opBracket (Cj j) Bstar - opBracket (Bj j) Cstar ∈ gU := by
        rw [sub_eq_add_neg]
        exact hgU_lie.2.2.1 _ (hgU_lie.2.2.2.2 _ (hCj_g j) _ hBstar_g) _
          (by simpa using hgU_lie.2.2.2.1 (-1) _ (hgU_lie.2.2.2.2 _ (hBj_g j) _ hCstar_g))
      refine hkill_pair (uj - uStar) hnorm_sub _ _
        (hgU_lie.2.2.1 _ (hgU_lie.2.2.2.2 _ (hBj_g j) _ hBstar_g) _ (hgU_lie.2.2.2.2 _ (hCj_g j) _ hCstar_g))
        hQ1_mem fun a => ?_
      have hlin_add : ∀ A B : XU →L[ℝ] XU, opBracket (K'U a) (A + B) = opBracket (K'U a) A + opBracket (K'U a) B := by
        intro A B; ext y; simp [opBracket, map_add]; abel
      have hlin_sub : ∀ A B : XU →L[ℝ] XU, opBracket (K'U a) (A - B) = opBracket (K'U a) A - opBracket (K'U a) B := by
        intro A B; ext y
        simp only [opBracket, sub_apply, mul_apply_eq_comp, map_sub]; abel
      have hbr_smul_l : ∀ (r : ℝ) (A B : XU →L[ℝ] XU), opBracket (r • A) B = r • opBracket A B := by
        intro r A B; ext y; simp [opBracket, smul_sub]
      have hbr_smul_r : ∀ (r : ℝ) (A B : XU →L[ℝ] XU), opBracket A (r • B) = r • opBracket A B := by
        intro r A B; ext y; simp [opBracket, smul_sub]
      have hγ : (uj - uStar) a = uj a - uStar a := rfl
      constructor
      · rw [hlin_add, hjac (K'U a) (Bj j) Bstar, hjac (K'U a) (Cj j) Cstar,
          (hBj_br j a).1, (hBstar_br a).1, (hBj_br j a).2, (hBstar_br a).2,
          hbr_smul_l, hbr_smul_r, hbr_smul_l, hbr_smul_r, hγ]
        module
      · rw [hlin_sub, hjac (K'U a) (Cj j) Bstar, hjac (K'U a) (Bj j) Cstar,
          (hBj_br j a).2, (hBstar_br a).1, (hBj_br j a).1, (hBstar_br a).2,
          hbr_smul_l, hbr_smul_r, hbr_smul_l, hbr_smul_r, hγ]
        module
    have hPQ2 : opBracket (Bj j) Bstar - opBracket (Cj j) Cstar = 0 ∧
        -(opBracket (Cj j) Bstar + opBracket (Bj j) Cstar) = 0 := by
      have hP2_mem : opBracket (Bj j) Bstar - opBracket (Cj j) Cstar ∈ gU := by
        rw [sub_eq_add_neg]
        exact hgU_lie.2.2.1 _ (hgU_lie.2.2.2.2 _ (hBj_g j) _ hBstar_g) _
          (by simpa using hgU_lie.2.2.2.1 (-1) _ (hgU_lie.2.2.2.2 _ (hCj_g j) _ hCstar_g))
      have hQ2_mem : -(opBracket (Cj j) Bstar + opBracket (Bj j) Cstar) ∈ gU := by
        have h := hgU_lie.2.2.2.1 (-1) _
          (hgU_lie.2.2.1 _ (hgU_lie.2.2.2.2 _ (hCj_g j) _ hBstar_g) _ (hgU_lie.2.2.2.2 _ (hBj_g j) _ hCstar_g))
        rwa [neg_one_smul] at h
      refine hkill_pair (-(uj + uStar)) hnorm_neg_add _ _ hP2_mem hQ2_mem fun a => ?_
      have hlin_sub : ∀ A B : XU →L[ℝ] XU, opBracket (K'U a) (A - B) = opBracket (K'U a) A - opBracket (K'U a) B := by
        intro A B; ext y
        simp only [opBracket, sub_apply, mul_apply_eq_comp, map_sub]; abel
      have hlin_neg_add : ∀ A B : XU →L[ℝ] XU, opBracket (K'U a) (-(A + B)) = -(opBracket (K'U a) A + opBracket (K'U a) B) := by
        intro A B; ext y
        simp only [opBracket, sub_apply, add_apply, neg_apply, mul_apply_eq_comp,
          map_neg, map_add]; abel
      have hbr_smul_l : ∀ (r : ℝ) (A B : XU →L[ℝ] XU), opBracket (r • A) B = r • opBracket A B := by
        intro r A B; ext y; simp [opBracket, smul_sub]
      have hbr_smul_r : ∀ (r : ℝ) (A B : XU →L[ℝ] XU), opBracket A (r • B) = r • opBracket A B := by
        intro r A B; ext y; simp [opBracket, smul_sub]
      have hγ : (-(uj + uStar)) a = -(uj a + uStar a) := rfl
      constructor
      · rw [hlin_sub, hjac (K'U a) (Bj j) Bstar, hjac (K'U a) (Cj j) Cstar,
          (hBj_br j a).1, (hBstar_br a).1, (hBj_br j a).2, (hBstar_br a).2,
          hbr_smul_l, hbr_smul_r, hbr_smul_l, hbr_smul_r, hγ]
        module
      · rw [hlin_neg_add, hjac (K'U a) (Cj j) Bstar, hjac (K'U a) (Bj j) Cstar,
          (hBj_br j a).2, (hBstar_br a).1, (hBj_br j a).1, (hBstar_br a).2,
          hbr_smul_l, hbr_smul_r, hbr_smul_l, hbr_smul_r, hγ]
        module
    have hBB : opBracket (Bj j) Bstar = 0 := by
      have : (2 : ℝ) • opBracket (Bj j) Bstar = 0 := by
        rw [two_smul, show opBracket (Bj j) Bstar + opBracket (Bj j) Bstar =
          (opBracket (Bj j) Bstar + opBracket (Cj j) Cstar) + (opBracket (Bj j) Bstar - opBracket (Cj j) Cstar) by abel,
          hPQ1.1, hPQ2.1, add_zero]
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    have hCC : opBracket (Cj j) Cstar = 0 := by
      have := hPQ1.1; rw [hBB, zero_add] at this; exact this
    have hCB : opBracket (Cj j) Bstar = 0 := by
      have h2 : opBracket (Cj j) Bstar + opBracket (Bj j) Cstar = 0 := neg_eq_zero.1 hPQ2.2
      have : (2 : ℝ) • opBracket (Cj j) Bstar = 0 := by
        rw [two_smul, show opBracket (Cj j) Bstar + opBracket (Cj j) Bstar =
          (opBracket (Cj j) Bstar - opBracket (Bj j) Cstar) + (opBracket (Cj j) Bstar + opBracket (Bj j) Cstar) by abel,
          hPQ1.2, h2, add_zero]
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    have hBC : opBracket (Bj j) Cstar = 0 := by
      have := hPQ1.2; rw [hCB, zero_sub, neg_eq_zero] at this; exact this
    -- Now `Bj j zre = 0` and `Cj j zre = 0`!
    have hBj_z : Bj j zre = 0 := by
      change Bj j (Bstar vstar_re + Cstar vstar_im) = 0
      rw [map_add]
      have h1 : Bj j (Bstar vstar_re) = Bstar (Bj j vstar_re) := sub_eq_zero.1 (DFunLike.congr_fun hBB vstar_re)
      have h2 : Bj j (Cstar vstar_im) = Cstar (Bj j vstar_im) := sub_eq_zero.1 (DFunLike.congr_fun hBC vstar_im)
      rw [h1, h2, hBvre0, hBvim0, map_zero, map_zero, add_zero]
    have hCj_z : Cj j zre = 0 := by
      change Cj j (Bstar vstar_re + Cstar vstar_im) = 0
      rw [map_add]
      have h1 : Cj j (Bstar vstar_re) = Bstar (Cj j vstar_re) := sub_eq_zero.1 (DFunLike.congr_fun hCB vstar_re)
      have h2 : Cj j (Cstar vstar_im) = Cstar (Cj j vstar_im) := sub_eq_zero.1 (DFunLike.congr_fun hCC vstar_im)
      rw [h1, h2, hCvre0, hCvim0, map_zero, map_zero, add_zero]
    exact ⟨⟨hBj_g j, by change Bj j (‖zre‖⁻¹ • zre) = 0; rw [map_smul, hBj_z, smul_zero]⟩,
           ⟨hCj_g j, by change Cj j (‖zre‖⁻¹ • zre) = 0; rw [map_smul, hCj_z, smul_zero]⟩⟩
  -- Hence EVERY `Bj j, Cj j` lies in `derivedSet (isotropySet gU yhat)`!
  let dU := lieSubmodule (derivedSet (isotropySet gU yhat))
    (isNormClosedLieSubalgebra_derivedSet (isNormClosedLieSubalgebra_isotropySet hgU_lie))
  have hBC_dU : ∀ j : Fin (d - 3), Bj j ∈ derivedSet (isotropySet gU yhat) ∧
      Cj j ∈ derivedSet (isotropySet gU yhat) := by
    intro j
    have ha_ex : ∃ a : Fin d, u_pt (idx j) a ≠ 0 := by
      by_contra h0; push Not at h0
      have : u_pt (idx j) = 0 := by ext a; exact h0 a
      have h1 := (hu_pt (idx j)).2.1; rw [this, norm_zero] at h1; norm_num at h1
    obtain ⟨a, ha⟩ := ha_ex
    have h1 : opBracket (K'U a) (Cj j) ∈ derivedSet (isotropySet gU yhat) :=
      opBracket_mem_derivedSet (hK'U_yhat a) (hBC_yhat j).2
    have h2 : opBracket (K'U a) (Bj j) ∈ derivedSet (isotropySet gU yhat) :=
      opBracket_mem_derivedSet (hK'U_yhat a) (hBC_yhat j).1
    rw [(hBj_br j a).2] at h1; rw [(hBj_br j a).1] at h2
    have hd_lie : IsNormClosedLieSubalgebra (derivedSet (isotropySet gU yhat)) :=
      isNormClosedLieSubalgebra_derivedSet (isNormClosedLieSubalgebra_isotropySet hgU_lie)
    exact ⟨by have := hd_lie.2.2.2.1 (u_pt (idx j) a)⁻¹ _ h1; rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this,
           by have := hd_lie.2.2.2.1 (-(u_pt (idx j) a)⁻¹) _ h2; rwa [smul_smul, neg_mul_neg, inv_mul_cancel₀ ha, one_smul] at this⟩
  -- Build `2 * (d - 3)` nonzero joint eigenvectors of `ad(K'U a)` in `TaylorC dU` with pairwise distinct weights `±u_j`!
  let : NormedAddCommGroup dU := inferInstance
  let : NormedSpace ℝ dU := inferInstance
  let : NormedSpace ℂ (TaylorC dU) := inferInstance
  let : Module ℂ (TaylorC dU) := NormedSpace.toModule
  let m : ℕ := d - 3
  let eigVec : Fin m ⊕ Fin m → TaylorC dU
    | Sum.inl j => ⟨⟨Bj j, (hBC_dU j).1⟩, ⟨Cj j, (hBC_dU j).2⟩⟩
    | Sum.inr j => ⟨⟨Bj j, (hBC_dU j).1⟩, ⟨-Cj j, dU.neg_mem (hBC_dU j).2⟩⟩
  let eigWt : Fin m ⊕ Fin m → EuclideanSpace ℝ (Fin d)
    | Sum.inl j => u_pt (idx j)
    | Sum.inr j => -u_pt (idx j)
  have heigVec_ne : ∀ s : Fin m ⊕ Fin m, eigVec s ≠ 0 := by
    intro s h0
    have hB0 : ∀ j, Bj j = 0 → False := fun j hBj0 => by
      have hCj0 : Cj j = 0 := by
        have ha_ex : ∃ a : Fin d, u_pt (idx j) a ≠ 0 := by
          by_contra h; push Not at h
          have : u_pt (idx j) = 0 := by ext a; exact h a
          have h1 := (hu_pt (idx j)).2.1; rw [this, norm_zero] at h1; norm_num at h1
        obtain ⟨a, ha⟩ := ha_ex
        have hbr := (hBj_br j a).1
        rw [hBj0, show opBracket (K'U a) 0 = 0 by simp [opBracket]] at hbr
        exact (smul_eq_zero.1 hbr.symm).resolve_left (neg_ne_zero.2 ha)
      -- Contradicts `‖O.eX ure_n‖² + ‖O.eX uim_n‖² = 1`!
      have hure0 : ure j = 0 := by rw [← hBj_x0 j, hBj0]; rfl
      have huim0 : uim j = 0 := by rw [← hCj_x0 j, hCj0]; rfl
      have h1 : ∀ n : ℕ, 1 ≤ ‖(O.eX : X →L[ℝ] O.HE)‖ ^ 2 * (‖(ure_b j).seq n‖ ^ 2 + ‖(uim_b j).seq n‖ ^ 2) := fun n => by
        have hsq1 : ‖O.eX ((ure_b j).seq n)‖ ^ 2 ≤ ‖(O.eX : X →L[ℝ] O.HE)‖ ^ 2 * ‖(ure_b j).seq n‖ ^ 2 := by
          have hle := pow_le_pow_left₀ (norm_nonneg (O.eX ((ure_b j).seq n)))
            ((O.eX : X →L[ℝ] O.HE).le_opNorm ((ure_b j).seq n)) 2
          rwa [mul_pow] at hle
        have hsq2 : ‖O.eX ((uim_b j).seq n)‖ ^ 2 ≤ ‖(O.eX : X →L[ℝ] O.HE)‖ ^ 2 * ‖(uim_b j).seq n‖ ^ 2 := by
          have hle := pow_le_pow_left₀ (norm_nonneg (O.eX ((uim_b j).seq n)))
            ((O.eX : X →L[ℝ] O.HE).le_opNorm ((uim_b j).seq n)) 2
          rwa [mul_pow] at hle
        linarith [huj_sq j n]
      have hlim : Tendsto (fun n => ‖(O.eX : X →L[ℝ] O.HE)‖ ^ 2 * (‖(ure_b j).seq n‖ ^ 2 + ‖(uim_b j).seq n‖ ^ 2))
          (𝒰 : Filter ℕ) (𝓝 (‖(O.eX : X →L[ℝ] O.HE)‖ ^ 2 * (‖ure j‖ ^ 2 + ‖uim j‖ ^ 2))) := by
        have ht1 := (tendsto_norm_mk (𝒰 := 𝒰) (ure_b j)).pow 2
        have ht2 := (tendsto_norm_mk (𝒰 := 𝒰) (uim_b j)).pow 2
        rw [hure_mk j] at ht1; rw [huim_mk j] at ht2
        exact (ht1.add ht2).const_mul _
      have hge1 := ge_of_tendsto hlim (Eventually.of_forall h1)
      rw [hure0, huim0, norm_zero, zero_pow two_ne_zero, add_zero, mul_zero] at hge1
      norm_num at hge1
    cases s with
    | inl j => exact hB0 j (congrArg Subtype.val (congrArg TaylorC.re h0))
    | inr j => exact hB0 j (congrArg Subtype.val (congrArg TaylorC.re h0))
  have heigWt_inj : Function.Injective eigWt := by
    have hno_neg : ∀ j₁ j₂ : Fin m, u_pt (idx j₁) = -u_pt (idx j₂) → False := by
      intro j₁ j₂ h
      by_cases hjeq : j₁ = j₂
      · subst hjeq
        have h0 : (2 : ℝ) • u_pt (idx j₁) = 0 := by
          rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h
        have hu0 := (smul_eq_zero.1 h0).resolve_left (by norm_num)
        have h1 := (hu_pt (idx j₁)).2.1; rw [hu0, norm_zero] at h1; norm_num at h1
      · have h0 : u_pt (idx j₁) + u_pt (idx j₂) = 0 := add_eq_zero_iff_eq_neg.2 h
        let coeff : Fin m → ℝ := fun j => if j = j₁ then 1 else if j = j₂ then 1 else 0
        have hsum : ∑ j : Fin m, coeff j • u_pt (idx j) = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hjeq, Finset.mem_univ j₂⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase j₁).erase j₂, coeff j • u_pt (idx j) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have hj2 : j ≠ j₂ := (Finset.mem_erase.1 hj).1
              have hj1 : j ≠ j₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
              simp [coeff, hj1, hj2]
          rw [hrest, add_zero]
          simpa [coeff, Ne.symm hjeq] using h0
        have h1 := Fintype.linearIndependent_iff.1 hidx_li coeff hsum j₁
        simp [coeff] at h1
    intro s₁ s₂ h
    cases s₁ with
    | inl j₁ => cases s₂ with
      | inl j₂ => exact congrArg Sum.inl (hidx_li.injective h)
      | inr j₂ => exact False.elim (hno_neg j₁ j₂ h)
    | inr j₁ => cases s₂ with
      | inl j₂ => exact False.elim (hno_neg j₂ j₁ h.symm)
      | inr j₂ => exact congrArg Sum.inr (hidx_li.injective (neg_inj.1 h))
  -- Define `ℂ`-linear operators `T_a : TaylorC dU →ₗ[ℂ] TaylorC dU`, `(A, B) ↦ (-i) ([K'U a, A], [K'U a, B])`!
  -- Each `eigVec s` satisfies `T_a (eigVec s) = (eigWt s a : ℂ) • eigVec s`, so `eigVec` is `ℂ`-linearly independent!
  let Top (a : Fin d) : TaylorC dU →ₗ[ℂ] TaylorC dU :=
    { toFun := fun z =>
        ⟨⟨opBracket (K'U a) z.im.1, opBracket_mem_derivedSet (hK'U_yhat a) (derivedSet_subset (isNormClosedLieSubalgebra_isotropySet hgU_lie) z.im.2)⟩,
         ⟨-opBracket (K'U a) z.re.1, dU.neg_mem (opBracket_mem_derivedSet (hK'U_yhat a) (derivedSet_subset (isNormClosedLieSubalgebra_isotropySet hgU_lie) z.re.2))⟩⟩
      map_add' := fun z w => TaylorC.ext
        (Subtype.ext (by
          ext y
          change opBracket (K'U a) (z.im.1 + w.im.1) y = (opBracket (K'U a) z.im.1 + opBracket (K'U a) w.im.1) y
          simp [opBracket, map_add]; abel))
        (Subtype.ext (by
          ext y
          change (-opBracket (K'U a) (z.re.1 + w.re.1)) y = (-opBracket (K'U a) z.re.1 + -opBracket (K'U a) w.re.1) y
          simp [opBracket, map_add]; abel))
      map_smul' := fun c z => TaylorC.ext
        (Subtype.ext (by
          ext y
          change opBracket (K'U a) (c.im • z.re.1 + c.re • z.im.1) y =
            (c.re • opBracket (K'U a) z.im.1 - c.im • (-opBracket (K'U a) z.re.1)) y
          simp [opBracket, map_add, map_smul, smul_sub]; abel))
        (Subtype.ext (by
          ext y
          change (-opBracket (K'U a) (c.re • z.re.1 - c.im • z.im.1)) y =
            (c.im • opBracket (K'U a) z.im.1 + c.re • (-opBracket (K'U a) z.re.1)) y
          simp [opBracket, map_sub, map_smul, smul_sub]; abel)) }
  have hTop_eig : ∀ (a : Fin d) (s : Fin m ⊕ Fin m),
      Top a (eigVec s) = (eigWt s a : ℂ) • eigVec s := by
    intro a s; cases s with
    | inl j =>
      apply TaylorC.ext
      · apply Subtype.ext; change opBracket (K'U a) (Cj j) = (u_pt (idx j) a : ℂ).re • Bj j - (u_pt (idx j) a : ℂ).im • Cj j
        simp [(hBj_br j a).2]
      · apply Subtype.ext; change -opBracket (K'U a) (Bj j) = (u_pt (idx j) a : ℂ).im • Bj j + (u_pt (idx j) a : ℂ).re • Cj j
        simp [(hBj_br j a).1, neg_smul]
    | inr j =>
      apply TaylorC.ext
      · apply Subtype.ext; change opBracket (K'U a) (-Cj j) = ((-u_pt (idx j) a : ℝ) : ℂ).re • Bj j - ((-u_pt (idx j) a : ℝ) : ℂ).im • (-Cj j)
        have hneg : opBracket (K'U a) (-Cj j) = -opBracket (K'U a) (Cj j) := by ext y; simp [opBracket]; abel
        rw [hneg, (hBj_br j a).2]; simp [neg_smul]
      · apply Subtype.ext; change -opBracket (K'U a) (Bj j) = ((-u_pt (idx j) a : ℝ) : ℂ).im • Bj j + ((-u_pt (idx j) a : ℝ) : ℂ).re • (-Cj j)
        rw [(hBj_br j a).1]; simp [neg_smul, smul_neg]
  have heig_li : LinearIndependent ℂ eigVec := by
    -- Standard induction on finite support size of `c : Fin m ⊕ Fin m → ℂ`!
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hzero_on : ∀ (S : Finset (Fin m ⊕ Fin m)) (c : Fin m ⊕ Fin m → ℂ),
        (∑ s ∈ S, c s • eigVec s) = 0 → ∀ s ∈ S, c s = 0 := by
      intro S
      induction S using Finset.strongInduction with
      | H S ih =>
        intro c hsum s hs
        by_cases hcard : S.card ≤ 1
        · have hS : S = {s} := Finset.card_le_one.1 hcard |> fun h => by
            ext t; constructor
            · intro ht; exact Finset.mem_singleton.2 (h t ht s hs)
            · intro ht; rw [Finset.mem_singleton.1 ht]; exact hs
          rw [hS, Finset.sum_singleton] at hsum
          exact (smul_eq_zero.1 hsum).resolve_right (heigVec_ne s)
        · have hex_t : ∃ t ∈ S, t ≠ s := by
            by_contra hall; push Not at hall
            have : S.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by rw [hall a ha, hall b hb]
            omega
          obtain ⟨t, htS, hts⟩ := hex_t
          have hne_wt : eigWt t ≠ eigWt s := fun h => hts (heigWt_inj h)
          have ha_ex : ∃ a : Fin d, eigWt t a ≠ eigWt s a := by
            by_contra h; push Not at h; exact hne_wt (by ext a; exact h a)
          obtain ⟨a, ha⟩ := ha_ex
          have hsub : ∑ u ∈ S.erase t, (c u * ((eigWt u a : ℂ) - (eigWt t a : ℂ))) • eigVec u = 0 := by
            have hT0 : Top a (∑ u ∈ S, c u • eigVec u) - (eigWt t a : ℂ) • (∑ u ∈ S, c u • eigVec u) = 0 := by
              rw [hsum, map_zero, smul_zero, sub_self]
            rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hT0
            have hsimp : ∑ u ∈ S, (Top a (c u • eigVec u) - (eigWt t a : ℂ) • (c u • eigVec u)) =
                ∑ u ∈ S.erase t, (c u * ((eigWt u a : ℂ) - (eigWt t a : ℂ))) • eigVec u := by
              rw [← Finset.add_sum_erase _ _ htS]
              have ht0 : Top a (c t • eigVec t) - (eigWt t a : ℂ) • (c t • eigVec t) = 0 := by
                rw [map_smul, hTop_eig a t, smul_smul, smul_smul, mul_comm, sub_self]
              rw [ht0, zero_add]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [map_smul, hTop_eig a u, smul_smul, smul_smul, mul_comm (eigWt t a : ℂ), ← sub_smul, mul_sub]
            rwa [hsimp] at hT0
          have hprod0 := ih (S.erase t) (Finset.erase_ssubset htS)
            (fun u => c u * ((eigWt u a : ℂ) - (eigWt t a : ℂ))) hsub s (Finset.mem_erase.2 ⟨hts.symm, hs⟩)
          have hdiff_ne : ((eigWt s a : ℂ) - (eigWt t a : ℂ)) ≠ 0 := by
            intro h0; exact ha (Complex.ofReal_injective (sub_eq_zero.1 h0)).symm
          exact (mul_eq_zero.1 hprod0).resolve_right hdiff_ne
    exact fun s => hzero_on Finset.univ c hc s (Finset.mem_univ s)
  -- Compare `2 * m = 2 * (k / 2 + 1) > k` with `finrank ℂ (TaylorC dU) = finrank ℝ dU ≤ k`!
  obtain ⟨hdU_fin, hdU_rank⟩ := hderivedU_dim yhat hyhat1
  have := hdU_fin
  let bU := Module.finBasis ℝ dU
  let eC : (Fin (Module.finrank ℝ dU) → ℂ) ≃ₗ[ℂ] TaylorC dU :=
    { toFun := fun α => ⟨∑ j, (α j).re • bU j, ∑ j, (α j).im • bU j⟩
      invFun := fun z j => ⟨bU.repr z.re j, bU.repr z.im j⟩
      left_inv := fun α => funext fun j => Complex.ext
        (by simp [map_sum, map_smul, Finsupp.single_apply])
        (by simp [map_sum, map_smul, Finsupp.single_apply])
      right_inv := fun z => TaylorC.ext (bU.sum_repr z.re) (bU.sum_repr z.im)
      map_add' := fun α β => TaylorC.ext
        (by simp only [Pi.add_apply, Complex.add_re, add_smul, Finset.sum_add_distrib]; rfl)
        (by simp only [Pi.add_apply, Complex.add_im, add_smul, Finset.sum_add_distrib]; rfl)
      map_smul' := fun c α => TaylorC.ext
        (by
          change ∑ j, (c * α j).re • bU j = c.re • (∑ j, (α j).re • bU j) - c.im • (∑ j, (α j).im • bU j)
          simp only [Complex.mul_re, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul])
        (by
          change ∑ j, (c * α j).im • bU j = c.im • (∑ j, (α j).re • bU j) + c.re • (∑ j, (α j).im • bU j)
          simp only [Complex.mul_im, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]; abel) }
  have : Module.Finite ℂ (TaylorC dU) := Module.Finite.equiv eC
  have hTC_rank : Module.finrank ℂ (TaylorC dU) = Module.finrank ℝ dU := by
    rw [← eC.finrank_eq]; simp
  have hle_rank : 2 * m ≤ Module.finrank ℂ (TaylorC dU) := by
    have hcard := heig_li.fintype_card_le_finrank
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    omega
  change Module.finrank ℝ dU ≤ k at hdU_rank
  omega

private theorem finite_of_linearMap_ker_inj
    {K D Z : Type u} [AddCommGroup K] [Module ℝ K] [AddCommGroup D] [Module ℝ D]
    [AddCommGroup Z] [Module ℝ Z] [Module.Finite ℝ D] [Module.Finite ℝ Z]
    (f : K →ₗ[ℝ] (D →ₗ[ℝ] D)) (emb : LinearMap.ker f →ₗ[ℝ] Z)
    (hemb : Function.Injective emb) : Module.Finite ℝ K := by
  have : Module.Finite ℝ (D →ₗ[ℝ] D) := inferInstance
  have : Module.Finite ℝ (LinearMap.range f) := inferInstance
  have : Module.Finite ℝ (K ⧸ LinearMap.ker f) := Module.Finite.equiv f.quotKerEquivRange.symm
  have : Module.Finite ℝ (LinearMap.ker f) := Module.Finite.of_injective emb hemb
  exact Module.Finite.of_submodule_quotient (LinearMap.ker f)

set_option maxHeartbeats 600000 in
/-- **Theorem B1(3) (Infinite-Dimensional Derived Isotropy):** For an infinite-dimensional
uniformly smooth real Banach space `X` and norm-closed `g ⊆ Z(X)` acting `Λ₀`-UIT on `S_X`,
the closed derived ideal `closure [k_{x₀}(g), k_{x₀}(g)]` is infinite-dimensional. -/
theorem derived_isotropy_infinite_dim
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
    (hPW : PeterWeylSU2CasimirDensity.{u})
    (hJohn : JohnEllipsoidContact) :
    ¬ Module.Finite ℝ (lieSubmodule (derivedSet (isotropySet g x₀))
      (isNormClosedLieSubalgebra_derivedSet (isNormClosedLieSubalgebra_isotropySet hg_lie))) := by
  intro hDfin
  have hdim : 1 < Module.rank ℝ X := by
    by_contra hle; push Not at hle
    exact hInf (Module.finite_of_rank_eq_nat (n := if Module.rank ℝ X = 0 then 0 else 1) (by
      rcases eq_or_lt_of_le (zero_le (a := Module.rank ℝ X)) with h0 | hpos
      · have h0' : Module.rank ℝ X = 0 := h0.symm; simp [h0']
      · simp [le_antisymm hle (Cardinal.one_le_iff_pos.2 hpos)]))
  have hK_inf := isotropy_infinite_dim hInf hUS hΛ₀ hg_lie hg_skew hg_uit hx₀
    hL6 hUC hLTAnalytic hLumer hBCH hSpecProj hDixmier hLorch hPW
  obtain ⟨hZfin, -⟩ := center_dim_le_of_derived_finite hdim hUS hΛ₀ hg_lie hg_skew hg_uit hx₀
    hDfin hUC hLTAnalytic hBCH hSpecProj hJohn
  -- `ad|_d : k_{x₀} →ₗ[ℝ] (d →ₗ[ℝ] d)` has finite-dim codomain, and its kernel equals `centerSet k_{x₀}`
  -- via `p15_commutator_zero_of_exp_iso`!
  let kSub := lieSubmodule (isotropySet g x₀) (isNormClosedLieSubalgebra_isotropySet hg_lie)
  let dSub := lieSubmodule (derivedSet (isotropySet g x₀))
    (isNormClosedLieSubalgebra_derivedSet (isNormClosedLieSubalgebra_isotropySet hg_lie))
  let adD : kSub →ₗ[ℝ] (dSub →ₗ[ℝ] dSub) :=
    { toFun := fun K =>
        { toFun := fun D => ⟨opBracket K.1 D.1,
            opBracket_mem_derivedSet K.2 (derivedSet_subset (isNormClosedLieSubalgebra_isotropySet hg_lie) D.2)⟩
          map_add' := fun A B => Subtype.ext (by ext y; simp [opBracket, map_add]; abel)
          map_smul' := fun c A => Subtype.ext (by ext y; simp [opBracket, smul_sub]) }
      map_add' := fun K₁ K₂ => by ext D y; simp [opBracket, map_add]; abel
      map_smul' := fun c K => by ext D y; simp [opBracket, smul_sub] }
  have hker_le_center : ∀ K : kSub, K ∈ LinearMap.ker adD → K.1 ∈ centerSet (isotropySet g x₀) := by
    intro K hK
    refine ⟨K.2, fun L hL => ?_⟩
    have hbr_d : opBracket K.1 L ∈ derivedSet (isotropySet g x₀) := opBracket_mem_derivedSet K.2 hL
    have hcomm2 : opBracket K.1 (opBracket K.1 L) = 0 := by
      have h0 : adD K ⟨opBracket K.1 L, hbr_d⟩ = 0 := by rw [hK]; rfl
      exact congrArg Subtype.val h0
    exact p15_commutator_zero_of_exp_iso (hg_skew K.1 K.2.1) hcomm2
  have := hDfin
  have := hZfin
  let emb : LinearMap.ker adD →ₗ[ℝ]
      lieSubmodule (centerSet (isotropySet g x₀))
        (isNormClosedLieSubalgebra_centerSet (isNormClosedLieSubalgebra_isotropySet hg_lie)) :=
    { toFun := fun K => ⟨K.1.1, hker_le_center K.1 K.2⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact hK_inf (finite_of_linearMap_ker_inj adD emb fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun x => x.1) h)))

/-- **Theorem B1(3) corollary:** The isotropy subalgebra `k_{x₀}(g)` is non-abelian. -/
theorem isotropy_nonabelian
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
    (hPW : PeterWeylSU2CasimirDensity.{u})
    (hJohn : JohnEllipsoidContact) :
    ∃ K₁ ∈ isotropySet g x₀, ∃ K₂ ∈ isotropySet g x₀, opBracket K₁ K₂ ≠ 0 := by
  by_contra hab; push Not at hab
  have hder0 : derivedSet (isotropySet g x₀) = {0} := by
    have hset : {C : X →L[ℝ] X | ∃ A ∈ isotropySet g x₀, ∃ B ∈ isotropySet g x₀, C = opBracket A B} ⊆ {0} := by
      rintro _ ⟨A, hA, B, hB, rfl⟩; exact hab A hA B hB
    have hspan : Submodule.span ℝ {C : X →L[ℝ] X | ∃ A ∈ isotropySet g x₀, ∃ B ∈ isotropySet g x₀, C = opBracket A B} = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx
      have hle : Submodule.span ℝ {C : X →L[ℝ] X | ∃ A ∈ isotropySet g x₀, ∃ B ∈ isotropySet g x₀, C = opBracket A B} ≤ ⊥ :=
        Submodule.span_le.2 hset
      exact hle hx
    change closure (Submodule.span ℝ {C : X →L[ℝ] X | ∃ A ∈ isotropySet g x₀, ∃ B ∈ isotropySet g x₀, C = opBracket A B} : Set (X →L[ℝ] X)) = {0}
    rw [hspan]; simp
  apply derived_isotropy_infinite_dim hInf hUS hΛ₀ hg_lie hg_skew hg_uit hx₀
    hL6 hUC hLTAnalytic hLumer hBCH hSpecProj hDixmier hLorch hPW hJohn
  have hsub : Subsingleton (lieSubmodule (derivedSet (isotropySet g x₀))
      (isNormClosedLieSubalgebra_derivedSet (isNormClosedLieSubalgebra_isotropySet hg_lie))) :=
    ⟨fun a b => Subtype.ext (by
      have ha : a.1 = 0 := Set.mem_singleton_iff.1 ((Set.ext_iff.1 hder0 a.1).1 a.2)
      have hb : b.1 = 0 := Set.mem_singleton_iff.1 ((Set.ext_iff.1 hder0 b.1).1 b.2)
      rw [ha, hb])⟩
  exact Module.Finite.iff_fg.2 ⟨{0}, by
    ext x
    simp only [Finset.coe_singleton, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => by rw [← hc, smul_zero]; exact Submodule.zero_mem _,
      fun hx => ⟨0, by
        rw [zero_smul]
        exact (Set.mem_singleton_iff.1 ((Set.ext_iff.1 hder0 x).1 hx)).symm⟩⟩⟩

end MainB1

end MicrotransitiveBanachSpacesAreHilbert.Problem15

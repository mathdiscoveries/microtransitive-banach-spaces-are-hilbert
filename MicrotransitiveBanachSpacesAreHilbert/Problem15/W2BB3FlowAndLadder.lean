/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.LadderParabolaNMax
public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BBandFilter

/-!
# Section B3(1)–(2): Graded Lie Gradient Flow and Exact Ladder Rigidity

Provides the analytic and spectral core of Theorem B3:

* `exists_local_ode_of_lipschitz`: Banach-space Picard–Lindelöf local existence via
  `ContractingWith.fixedPoint` on `C([0, τ], E)`.
* `OrthoGrading`, `IsSuperdiag`, `OrthoGrading.block`: finite orthogonal grading
  `ℋ = ⨁_{k=0}^r ℋ_k` and `+1`-superdiagonal operators `Z = (A_1, ..., A_r)`.
* `graded_lie_flow_global` (**Theorem B3(1)**): global existence of
  `Z'(t) = Z(t) - [[Z(t), Z(t)†], Z(t)]` inside the closed `+1`-superdiagonal slice of `k_C`,
  gauge-conjugation nonvanishing `Z(t) ≠ 0`, and dimension-independent parabola attractor bound
  `‖A_k(t)‖² ≤ c(t) * parabolaWeight k r` (`c(t) → 1`).
* `ladder_rigidity_no_interior_eig` and `ladder_rigidity_peel` (**Theorem B3(2)(a)–(b)**):
  for superdiagonal `Z`, `H = [Z, Z†]` and `r ≥ 1`, assume the Arveson and spectral projection
  results. The first lemma excludes `±λ` in individual interior grades when `λ ≥ r/2` and
  `arvesonSpec H Z ⊆ [-2λ/r, 2λ/r]`. With the parabola bounds, `‖H‖ ≤ r/2` and spectrum of
  `Z` under `H` in `[-1, 1]`, the second gives a reducing projection capturing the `±r/2`
  eigenspaces of `H` and satisfying the compressed triple bracket identity.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option synthInstance.maxSize 2048

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology MeasureTheory
open scoped InnerProductSpace InnerProduct

universe u

section PicardLindelof

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Banach-space local Picard–Lindelöf (integral form):** if `f : E → E` satisfies
`‖f x‖ ≤ M` and `‖f x - f y‖ ≤ L * ‖x - y‖` on `closedBall x₀ R`, and `0 < τ` obeys
`τ * M ≤ R` and `τ * L < 1`, then there is a continuous curve `γ : ℝ → E` with `γ 0 = x₀`,
`γ t ∈ closedBall x₀ R`, and `γ t = x₀ + ∫ s in (0 : ℝ)..t, f (γ s)` for all `t ∈ [0, τ]`
(hence `HasDerivWithinAt γ (f (γ t)) (Set.Icc 0 τ) t`). -/
theorem exists_local_ode_of_lipschitz
    {f : E → E} {x₀ : E} {R M L τ : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L) (hτ : 0 < τ)
    (hM_le : τ * M ≤ R) (hL_lt : τ * L < 1)
    (hf_bdd : ∀ x ∈ Metric.closedBall x₀ R, ‖f x‖ ≤ M)
    (hf_lip : ∀ x ∈ Metric.closedBall x₀ R, ∀ y ∈ Metric.closedBall x₀ R,
      ‖f x - f y‖ ≤ L * ‖x - y‖) :
    ∃ γ : ℝ → E,
      ContinuousOn γ (Set.Icc 0 τ) ∧
      γ 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 τ, γ t ∈ Metric.closedBall x₀ R) ∧
      (∀ t ∈ Set.Icc 0 τ, γ t = x₀ + ∫ s in (0 : ℝ)..t, f (γ s)) ∧
      (∀ t ∈ Set.Icc 0 τ, HasDerivWithinAt γ (f (γ t)) (Set.Icc 0 τ) t) := by
  let I : Type := Set.Icc (0 : ℝ) τ
  have : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
  -- Work inside the closed ball `B := {γ : C(I, E) | ∀ t : I, γ t ∈ closedBall x₀ R}` of `C(I, E)`.
  let B : Set C(I, E) := {γ | ∀ t : I, γ t ∈ Metric.closedBall x₀ R}
  have hB_closed : IsClosed B := by
    have : B = ⋂ t : I, (fun γ : C(I, E) => γ t) ⁻¹' Metric.closedBall x₀ R := by
      ext γ; simp [B]
    rw [this]
    exact isClosed_iInter fun t => Metric.isClosed_closedBall.preimage (continuous_eval_const t)
  have : CompleteSpace B := hB_closed.completeSpace_coe
  have hB_nonempty : Nonempty B :=
    ⟨⟨ContinuousMap.const I x₀, fun _ => Metric.mem_closedBall_self hR⟩⟩
  -- Continuous extension of `γ : I → E` to `ℝ` by clamping to `[0, τ]`.
  let clamp : ℝ → I := fun t => ⟨max 0 (min t τ), le_max_left _ _, max_le hτ.le (min_le_right _ _)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
  have hclamp_eq : ∀ t : I, clamp t.1 = t := fun t => by
    ext; change max 0 (min t.1 τ) = t.1
    rw [min_eq_left t.2.2, max_eq_right t.2.1]
  have hf_cont_on : ContinuousOn f (Metric.closedBall x₀ R) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy hxy => ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    calc ‖f y - f x‖ ≤ L * ‖y - x‖ := hf_lip y hy x hx
      _ ≤ (L + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
      _ = ε := by field_simp [show L + 1 ≠ 0 by positivity]
  have hcomp_cont : ∀ γ : B, Continuous (fun s : ℝ => f (γ.1 (clamp s))) := fun γ => by
    refine hf_cont_on.comp_continuous (γ.1.continuous.comp hclamp_cont) fun s => γ.2 (clamp s)
  -- Picard operator `Φ : B → B`.
  let Φfun : B → I → E := fun γ t => x₀ + ∫ s in (0 : ℝ)..t.1, f (γ.1 (clamp s))
  have hΦ_cont : ∀ γ : B, Continuous (Φfun γ) := fun γ => by
    have hint_cont : Continuous (fun r : ℝ => ∫ s in (0 : ℝ)..r, f (γ.1 (clamp s))) :=
      intervalIntegral.continuous_primitive (fun a b => (hcomp_cont γ).intervalIntegrable a b) 0
    exact continuous_const.add (hint_cont.comp continuous_subtype_val)
  have hΦ_mem : ∀ γ : B, ∀ t : I, Φfun γ t ∈ Metric.closedBall x₀ R := fun γ t => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp [Φfun]
    rw [add_sub_cancel_left]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t.1) (C := M)
      (f := fun s => f (γ.1 (clamp s))) (fun s _ => hf_bdd _ (γ.2 (clamp s)))
    have ht0 : 0 ≤ t.1 := t.2.1
    have htτ : t.1 ≤ τ := t.2.2
    rw [sub_zero, abs_of_nonneg ht0] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_left htτ hM).trans (by linarith))
  let Φ : B → B := fun γ => ⟨⟨Φfun γ, hΦ_cont γ⟩, hΦ_mem γ⟩
  set K : NNReal := ⟨τ * L, mul_nonneg hτ.le hL⟩
  have hK_lt : K < 1 := by exact_mod_cast hL_lt
  have hcontract : ContractingWith K Φ := by
    refine ⟨hK_lt, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro γ₁ γ₂
    change dist (⟨Φfun γ₁, hΦ_cont γ₁⟩ : C(I, E)) ⟨Φfun γ₂, hΦ_cont γ₂⟩ ≤
      (τ * L) * dist γ₁.1 γ₂.1
    rw [ContinuousMap.dist_le (mul_nonneg (mul_nonneg hτ.le hL) dist_nonneg)]
    intro t
    change dist (Φfun γ₁ t) (Φfun γ₂ t) ≤ (τ * L) * dist γ₁.1 γ₂.1
    rw [dist_eq_norm]
    dsimp [Φfun]
    rw [add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub ((hcomp_cont γ₁).intervalIntegrable _ _)
        ((hcomp_cont γ₂).intervalIntegrable _ _)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t.1)
      (C := L * dist γ₁.1 γ₂.1)
      (f := fun s => f (γ₁.1 (clamp s)) - f (γ₂.1 (clamp s)))
      (fun s _ => (hf_lip _ (γ₁.2 (clamp s)) _ (γ₂.2 (clamp s))).trans
        (mul_le_mul_of_nonneg_left
          (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist (clamp s)) hL))
    rw [sub_zero, abs_of_nonneg t.2.1] at hle
    have hmul : L * dist γ₁.1 γ₂.1 * t.1 ≤ (τ * L) * dist γ₁.1 γ₂.1 := by
      have h1 : t.1 ≤ τ := t.2.2
      have h2 : 0 ≤ L * dist γ₁.1 γ₂.1 := mul_nonneg hL dist_nonneg
      calc L * dist γ₁.1 γ₂.1 * t.1 ≤ L * dist γ₁.1 γ₂.1 * τ := mul_le_mul_of_nonneg_left h1 h2
        _ = (τ * L) * dist γ₁.1 γ₂.1 := by ring
    exact hle.trans hmul
  let γ₀ : B := Classical.arbitrary B
  let γ_fix : B := hcontract.fixedPoint Φ
  have hfix : Φ γ_fix = γ_fix := hcontract.fixedPoint_isFixedPt
  let γ : ℝ → E := fun t => γ_fix.1 (clamp t)
  have hγ_cont : Continuous γ := γ_fix.1.continuous.comp hclamp_cont
  have hγ_int : ∀ t ∈ Set.Icc (0 : ℝ) τ, γ t = x₀ + ∫ s in (0 : ℝ)..t, f (γ s) := fun t ht => by
    have h1 := congrArg (fun x : B => x.1 ⟨t, ht⟩) hfix
    change Φfun γ_fix ⟨t, ht⟩ = γ_fix.1 ⟨t, ht⟩ at h1
    have h2 : γ t = γ_fix.1 ⟨t, ht⟩ := by
      dsimp [γ]; rw [hclamp_eq ⟨t, ht⟩]
    rw [h2, ← h1]
  refine ⟨γ, hγ_cont.continuousOn, ?_, ?_, hγ_int, ?_⟩
  · have h0 := hγ_int 0 ⟨le_rfl, hτ.le⟩
    simpa using h0
  · intro t ht; exact γ_fix.2 (clamp t)
  · intro t ht
    have hfγ_cont : Continuous (fun s : ℝ => f (γ s)) := hcomp_cont γ_fix
    have hd : HasDerivAt (fun r : ℝ => x₀ + ∫ s in (0 : ℝ)..r, f (γ s)) (f (γ t)) t := by
      have h1 := intervalIntegral.integral_hasDerivAt_right (hfγ_cont.intervalIntegrable 0 t)
        (hfγ_cont.stronglyMeasurableAtFilter _ _) hfγ_cont.continuousAt
      exact h1.const_add x₀
    exact hd.hasDerivWithinAt.congr (fun s hs => hγ_int s hs) (hγ_int t ht)

/-- For a continuous operator curve `A` on a complex Hilbert space bounded by `M ≥ 0`
on `[0, T]` with `T > 0`, construct continuous solutions there of `G′ = A G` and
`Ginv′ = -Ginv A`, both with initial value `1`. -/
theorem exists_linear_ode_left_right
    {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {A : ℝ → ℋ →L[ℂ] ℋ} (hA_cont : Continuous A)
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hA_bnd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖A t‖ ≤ M) :
    ∃ (G Ginv : ℝ → ℋ →L[ℂ] ℋ),
      ContinuousOn G (Set.Icc 0 T) ∧ ContinuousOn Ginv (Set.Icc 0 T) ∧
      G 0 = 1 ∧ Ginv 0 = 1 ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt G (A t * G t) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Ginv (-(Ginv t * A t)) (Set.Icc 0 T) t) := by
  -- Use Banach fixed point directly on `C([0, T], ℋ →L[ℂ] ℋ)` with weighted Bielecki norm!
  -- Even simpler: step size `τ = 1 / (2 * (M + 1))` iterated `N` times via `exists_local_ode_of_lipschitz`?
  -- Wait: time-dependent linear integral operator on `[0, τ]` is directly a `1/2`-contraction on ALL of `C([0, τ], ℋ →L[ℂ] ℋ)`!
  -- Let's prove the 1-step linear contraction lemma on any `[a, b]` with `(b - a) * M < 1`, then chain `N` equal subintervals!
  have hstep : ∀ (a b : ℝ) (hab : a < b), (b - a) * M ≤ 1 / 2 →
      (∀ s ∈ Set.Icc a b, ‖A s‖ ≤ M) →
      ∀ (G₀ Ginv₀ : ℋ →L[ℂ] ℋ),
      ∃ (G Ginv : ℝ → ℋ →L[ℂ] ℋ),
        ContinuousOn G (Set.Icc a b) ∧ ContinuousOn Ginv (Set.Icc a b) ∧
        G a = G₀ ∧ Ginv a = Ginv₀ ∧
        (∀ t ∈ Set.Icc a b, G t = G₀ + ∫ s in a..t, A s * G s) ∧
        (∀ t ∈ Set.Icc a b, Ginv t = Ginv₀ + ∫ s in a..t, -(Ginv s * A s)) := by
    intro a b hab hstep_le hAb G₀ Ginv₀
    let I : Type := Set.Icc a b
    have : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
    let clamp : ℝ → I := fun t => ⟨max a (min t b), le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
    have hclamp_cont : Continuous clamp :=
      Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
    have hclamp_eq : ∀ t : I, clamp t.1 = t := fun t => by
      ext; change max a (min t.1 b) = t.1; rw [min_eq_left t.2.2, max_eq_right t.2.1]
    -- Left ODE `G(t) = G₀ + ∫_a^t A(s) * G(s) ds`.
    let Φ₁ : C(I, ℋ →L[ℂ] ℋ) → C(I, ℋ →L[ℂ] ℋ) := fun γ =>
      ⟨fun t => G₀ + ∫ s in a..t.1, A s * γ (clamp s), by
        have hc : Continuous (fun s : ℝ => A s * γ (clamp s)) :=
          hA_cont.mul (γ.continuous.comp hclamp_cont)
        exact continuous_const.add
          ((intervalIntegral.continuous_primitive (fun u v => hc.intervalIntegrable u v) a).comp
            continuous_subtype_val)⟩
    have hK : (⟨1 / 2, by norm_num⟩ : NNReal) < 1 := by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)
    have hcon₁ : ContractingWith ⟨1 / 2, by norm_num⟩ Φ₁ := by
      refine ⟨hK, LipschitzWith.of_dist_le_mul fun γ₁ γ₂ => ?_⟩
      change dist (Φ₁ γ₁) (Φ₁ γ₂) ≤ (1 / 2 : ℝ) * dist γ₁ γ₂
      rw [ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
      intro t
      change dist (G₀ + ∫ s in a..t.1, A s * γ₁ (clamp s))
        (G₀ + ∫ s in a..t.1, A s * γ₂ (clamp s)) ≤ (1 / 2 : ℝ) * dist γ₁ γ₂
      rw [dist_eq_norm, add_sub_add_left_eq_sub]
      have hc1 : Continuous (fun s : ℝ => A s * γ₁ (clamp s)) :=
        hA_cont.mul (γ₁.continuous.comp hclamp_cont)
      have hc2 : Continuous (fun s : ℝ => A s * γ₂ (clamp s)) :=
        hA_cont.mul (γ₂.continuous.comp hclamp_cont)
      rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t.1)
        (C := M * dist γ₁ γ₂)
        (f := fun s => A s * γ₁ (clamp s) - A s * γ₂ (clamp s)) (fun s hs => by
          rw [Set.uIoc_of_le t.2.1] at hs
          have hsI : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.trans t.2.2⟩
          rw [← mul_sub]
          calc ‖A s * (γ₁ (clamp s) - γ₂ (clamp s))‖
              ≤ ‖A s‖ * ‖γ₁ (clamp s) - γ₂ (clamp s)‖ := norm_mul_le _ _
            _ ≤ M * dist γ₁ γ₂ := mul_le_mul (hAb s hsI)
                (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist (clamp s))
                (norm_nonneg _) hM)
      rw [abs_of_nonneg (sub_nonneg.2 t.2.1)] at hle
      have hsub : t.1 - a ≤ b - a := by linarith [t.2.2]
      have h1 : M * dist γ₁ γ₂ * (t.1 - a) ≤ M * dist γ₁ γ₂ * (b - a) :=
        mul_le_mul_of_nonneg_left hsub (mul_nonneg hM dist_nonneg)
      have h2 : M * dist γ₁ γ₂ * (b - a) = ((b - a) * M) * dist γ₁ γ₂ := by ring
      have h3 : ((b - a) * M) * dist γ₁ γ₂ ≤ (1 / 2 : ℝ) * dist γ₁ γ₂ :=
        mul_le_mul_of_nonneg_right hstep_le dist_nonneg
      exact hle.trans (h1.trans (h2 ▸ h3))
    -- Right ODE `Ginv(t) = Ginv₀ + ∫_a^t -(Ginv(s) * A(s)) ds`.
    let Φ₂ : C(I, ℋ →L[ℂ] ℋ) → C(I, ℋ →L[ℂ] ℋ) := fun γ =>
      ⟨fun t => Ginv₀ + ∫ s in a..t.1, -(γ (clamp s) * A s), by
        have hc : Continuous (fun s : ℝ => -(γ (clamp s) * A s)) :=
          ((γ.continuous.comp hclamp_cont).mul hA_cont).neg
        exact continuous_const.add
          ((intervalIntegral.continuous_primitive (fun u v => hc.intervalIntegrable u v) a).comp
            continuous_subtype_val)⟩
    have hcon₂ : ContractingWith ⟨1 / 2, by norm_num⟩ Φ₂ := by
      refine ⟨hK, LipschitzWith.of_dist_le_mul fun γ₁ γ₂ => ?_⟩
      change dist (Φ₂ γ₁) (Φ₂ γ₂) ≤ (1 / 2 : ℝ) * dist γ₁ γ₂
      rw [ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
      intro t
      change dist (Ginv₀ + ∫ s in a..t.1, -(γ₁ (clamp s) * A s))
        (Ginv₀ + ∫ s in a..t.1, -(γ₂ (clamp s) * A s)) ≤ (1 / 2 : ℝ) * dist γ₁ γ₂
      rw [dist_eq_norm, add_sub_add_left_eq_sub]
      have hc1 : Continuous (fun s : ℝ => -(γ₁ (clamp s) * A s)) :=
        ((γ₁.continuous.comp hclamp_cont).mul hA_cont).neg
      have hc2 : Continuous (fun s : ℝ => -(γ₂ (clamp s) * A s)) :=
        ((γ₂.continuous.comp hclamp_cont).mul hA_cont).neg
      rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t.1)
        (C := M * dist γ₁ γ₂)
        (f := fun s => -(γ₁ (clamp s) * A s) - -(γ₂ (clamp s) * A s)) (fun s hs => by
          rw [Set.uIoc_of_le t.2.1] at hs
          have hsI : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.trans t.2.2⟩
          have heq : -(γ₁ (clamp s) * A s) - -(γ₂ (clamp s) * A s) =
              -(γ₁ (clamp s) - γ₂ (clamp s)) * A s := by noncomm_ring
          rw [heq]
          calc ‖-(γ₁ (clamp s) - γ₂ (clamp s)) * A s‖
              ≤ ‖-(γ₁ (clamp s) - γ₂ (clamp s))‖ * ‖A s‖ := norm_mul_le _ _
            _ = ‖γ₁ (clamp s) - γ₂ (clamp s)‖ * ‖A s‖ := by rw [norm_neg]
            _ ≤ dist γ₁ γ₂ * M := mul_le_mul
                (by rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist (clamp s))
                (hAb s hsI) (norm_nonneg _) dist_nonneg
            _ = M * dist γ₁ γ₂ := mul_comm _ _)
      rw [abs_of_nonneg (sub_nonneg.2 t.2.1)] at hle
      have hsub : t.1 - a ≤ b - a := by linarith [t.2.2]
      have h1 : M * dist γ₁ γ₂ * (t.1 - a) ≤ M * dist γ₁ γ₂ * (b - a) :=
        mul_le_mul_of_nonneg_left hsub (mul_nonneg hM dist_nonneg)
      have h2 : M * dist γ₁ γ₂ * (b - a) = ((b - a) * M) * dist γ₁ γ₂ := by ring
      have h3 : ((b - a) * M) * dist γ₁ γ₂ ≤ (1 / 2 : ℝ) * dist γ₁ γ₂ :=
        mul_le_mul_of_nonneg_right hstep_le dist_nonneg
      exact hle.trans (h1.trans (h2 ▸ h3))
    let γ₁ := hcon₁.fixedPoint Φ₁
    let γ₂ := hcon₂.fixedPoint Φ₂
    have hfix₁ := hcon₁.fixedPoint_isFixedPt
    have hfix₂ := hcon₂.fixedPoint_isFixedPt
    let G : ℝ → ℋ →L[ℂ] ℋ := fun t => γ₁ (clamp t)
    let Ginv : ℝ → ℋ →L[ℂ] ℋ := fun t => γ₂ (clamp t)
    refine ⟨G, Ginv, (γ₁.continuous.comp hclamp_cont).continuousOn,
      (γ₂.continuous.comp hclamp_cont).continuousOn, ?_, ?_, ?_, ?_⟩
    · have h := congrArg (fun f : C(I, ℋ →L[ℂ] ℋ) => f ⟨a, le_rfl, hab.le⟩) hfix₁
      change G₀ + ∫ s in a..a, A s * G s = γ₁ ⟨a, le_rfl, hab.le⟩ at h
      have hga : G a = γ₁ ⟨a, le_rfl, hab.le⟩ := by dsimp [G]; rw [hclamp_eq ⟨a, le_rfl, hab.le⟩]
      rw [hga, ← h]; simp
    · have h := congrArg (fun f : C(I, ℋ →L[ℂ] ℋ) => f ⟨a, le_rfl, hab.le⟩) hfix₂
      change Ginv₀ + ∫ s in a..a, -(Ginv s * A s) = γ₂ ⟨a, le_rfl, hab.le⟩ at h
      have hga : Ginv a = γ₂ ⟨a, le_rfl, hab.le⟩ := by dsimp [Ginv]; rw [hclamp_eq ⟨a, le_rfl, hab.le⟩]
      rw [hga, ← h]; simp
    · intro t ht
      have h := congrArg (fun f : C(I, ℋ →L[ℂ] ℋ) => f ⟨t, ht⟩) hfix₁
      change G₀ + ∫ s in a..t, A s * G s = γ₁ ⟨t, ht⟩ at h
      have hgt : G t = γ₁ ⟨t, ht⟩ := by dsimp [G]; rw [hclamp_eq ⟨t, ht⟩]
      rw [hgt, ← h]
    · intro t ht
      have h := congrArg (fun f : C(I, ℋ →L[ℂ] ℋ) => f ⟨t, ht⟩) hfix₂
      change Ginv₀ + ∫ s in a..t, -(Ginv s * A s) = γ₂ ⟨t, ht⟩ at h
      have hgt : Ginv t = γ₂ ⟨t, ht⟩ := by dsimp [Ginv]; rw [hclamp_eq ⟨t, ht⟩]
      rw [hgt, ← h]
  -- Partition `[0, T]` into `N` equal steps of length `h = T / N` with `h * M ≤ 1/2`.
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * T * (M + 1))
  set N : ℕ := N0 + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set h : ℝ := T / (N : ℝ)
  have hhpos : 0 < h := div_pos hT hNpos
  have hhM : h * M ≤ 1 / 2 := by
    have h1 : 2 * T * M < (N : ℝ) := by
      have : 2 * T * M ≤ 2 * T * (M + 1) := by nlinarith
      have : (N0 : ℝ) < (N : ℝ) := by dsimp [N]; push_cast; linarith
      linarith
    dsimp [h]
    rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
    linarith
  -- Inductively glue integral solutions on `[0, k * h]` for `k ≤ N`.
  have hchain : ∀ k : ℕ, k ≤ N →
      ∃ (G Ginv : ℝ → ℋ →L[ℂ] ℋ),
        ContinuousOn G (Set.Icc 0 ((k : ℝ) * h)) ∧
        ContinuousOn Ginv (Set.Icc 0 ((k : ℝ) * h)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) ((k : ℝ) * h), G t = 1 + ∫ s in (0 : ℝ)..t, A s * G s) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) ((k : ℝ) * h), Ginv t = 1 + ∫ s in (0 : ℝ)..t, -(Ginv s * A s)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => 1, fun _ => 1, continuousOn_const, continuousOn_const, ?_, ?_⟩
      · intro t ht; simp only [Nat.cast_zero, zero_mul, Set.mem_Icc] at ht
        have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; simp
      · intro t ht; simp only [Nat.cast_zero, zero_mul, Set.mem_Icc] at ht
        have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; simp
    | succ k ih =>
      intro hkN
      obtain ⟨G₁, Ginv₁, hG₁c, hGi₁c, hG₁int, hGi₁int⟩ := ih (Nat.le_of_succ_le hkN)
      set a : ℝ := (k : ℝ) * h
      set b : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have hab : a < b := by dsimp [a, b]; push_cast; nlinarith
      have hba : b - a = h := by dsimp [a, b]; push_cast; ring
      have hbT : b ≤ T := by
        dsimp [b, h]
        have hk : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hkN
        calc ((k + 1 : ℕ) : ℝ) * (T / (N : ℝ)) ≤ (N : ℝ) * (T / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hk (by positivity)
          _ = T := mul_div_cancel₀ T hNpos.ne'
      obtain ⟨G₂, Ginv₂, hG₂c, hGi₂c, hG₂a, hGi₂a, hG₂int, hGi₂int⟩ :=
        hstep a b hab (by rw [hba]; exact hhM)
          (fun s hs => hA_bnd s ⟨(mul_nonneg (Nat.cast_nonneg k) hhpos.le).trans hs.1, hs.2.trans hbT⟩)
          (G₁ a) (Ginv₁ a)
      let G : ℝ → ℋ →L[ℂ] ℋ := fun t => if t ≤ a then G₁ t else G₂ t
      let Ginv : ℝ → ℋ →L[ℂ] ℋ := fun t => if t ≤ a then Ginv₁ t else Ginv₂ t
      have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg k) hhpos.le
      have hG_cont : ContinuousOn G (Set.Icc 0 b) := by
        have hEq : Set.Icc (0 : ℝ) b = Set.Icc 0 a ∪ Set.Icc a b :=
          (Set.Icc_union_Icc_eq_Icc ha_nn hab.le).symm
        rw [hEq]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact hG₁c.congr fun t ht => ite_eq_left ht.2
        · refine hG₂c.congr fun t ht => ?_
          by_cases hta : t ≤ a
          · have hteq : t = a := le_antisymm hta ht.1; subst hteq; simp [G, hG₂a]
          · simp [G, hta]
      have hGi_cont : ContinuousOn Ginv (Set.Icc 0 b) := by
        have hEq : Set.Icc (0 : ℝ) b = Set.Icc 0 a ∪ Set.Icc a b :=
          (Set.Icc_union_Icc_eq_Icc ha_nn hab.le).symm
        rw [hEq]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · exact hGi₁c.congr fun t ht => ite_eq_left ht.2
        · refine hGi₂c.congr fun t ht => ?_
          by_cases hta : t ≤ a
          · have hteq : t = a := le_antisymm hta ht.1; subst hteq; simp [Ginv, hGi₂a]
          · simp [Ginv, hta]
      refine ⟨G, Ginv, hG_cont, hGi_cont, ?_, ?_⟩
      · intro t ht
        by_cases hta : t ≤ a
        · simp only [G, ite_eq_left hta]
          rw [hG₁int t ⟨ht.1, hta⟩]
          congr 1
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le ht.1] at hs
          simp [hs.2.trans hta]
        · push Not at hta
          simp only [G, ite_eq_right (not_le.2 hta)]
          rw [hG₂int t ⟨hta.le, ht.2⟩, hG₁int a ⟨ha_nn, le_rfl⟩, add_assoc]
          congr 1
          have hI1 : ∫ s in (0 : ℝ)..a, A s * G₁ s = ∫ s in (0 : ℝ)..a, A s * G s :=
            intervalIntegral.integral_congr fun s hs => by
              rw [Set.uIcc_of_le ha_nn] at hs; simp [G, hs.2]
          have hI2 : ∫ s in a..t, A s * G₂ s = ∫ s in a..t, A s * G s :=
            intervalIntegral.integral_congr_ae (by
              have hne : ∀ᵐ s : ℝ ∂volume, s ≠ a := by
                rw [ae_iff]; simp
              filter_upwards [hne] with s hs hsmem
              rw [Set.uIoc_of_le hta.le] at hsmem
              simp [G, not_le.2 hsmem.1])
          rw [hI1, hI2]
          have hcontAG : ContinuousOn (fun s => A s * G s) (Set.Icc 0 b) :=
            hA_cont.continuousOn.mul hG_cont
          exact intervalIntegral.integral_add_adjacent_intervals
            ((hcontAG.mono (Set.Icc_subset_Icc le_rfl hab.le)).intervalIntegrable_of_Icc ha_nn)
            ((hcontAG.mono (Set.Icc_subset_Icc ha_nn ht.2)).intervalIntegrable_of_Icc hta.le)
      · intro t ht
        by_cases hta : t ≤ a
        · simp only [Ginv, ite_eq_left hta]
          rw [hGi₁int t ⟨ht.1, hta⟩]
          congr 1
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le ht.1] at hs
          simp [hs.2.trans hta]
        · push Not at hta
          simp only [Ginv, ite_eq_right (not_le.2 hta)]
          rw [hGi₂int t ⟨hta.le, ht.2⟩, hGi₁int a ⟨ha_nn, le_rfl⟩, add_assoc]
          congr 1
          have hI1 : ∫ s in (0 : ℝ)..a, -(Ginv₁ s * A s) = ∫ s in (0 : ℝ)..a, -(Ginv s * A s) :=
            intervalIntegral.integral_congr fun s hs => by
              rw [Set.uIcc_of_le ha_nn] at hs; simp [Ginv, hs.2]
          have hI2 : ∫ s in a..t, -(Ginv₂ s * A s) = ∫ s in a..t, -(Ginv s * A s) :=
            intervalIntegral.integral_congr_ae (by
              have hne : ∀ᵐ s : ℝ ∂volume, s ≠ a := by rw [ae_iff]; simp
              filter_upwards [hne] with s hs hsmem
              rw [Set.uIoc_of_le hta.le] at hsmem
              simp [Ginv, not_le.2 hsmem.1])
          rw [hI1, hI2]
          have hcontGA : ContinuousOn (fun s => -(Ginv s * A s)) (Set.Icc 0 b) :=
            (hGi_cont.mul hA_cont.continuousOn).neg
          exact intervalIntegral.integral_add_adjacent_intervals
            ((hcontGA.mono (Set.Icc_subset_Icc le_rfl hab.le)).intervalIntegrable_of_Icc ha_nn)
            ((hcontGA.mono (Set.Icc_subset_Icc ha_nn ht.2)).intervalIntegrable_of_Icc hta.le)
  obtain ⟨G, Ginv, hGc, hGic, hGint, hGiint⟩ := hchain N le_rfl
  have hNh : (N : ℝ) * h = T := mul_div_cancel₀ T hNpos.ne'
  rw [hNh] at hGc hGic hGint hGiint
  -- Extend `A * G` and `-(Ginv * A)` continuously outside `[0, T]` by clamping so FTC gives `HasDerivWithinAt`.
  let clT : ℝ → ℝ := fun s => max 0 (min s T)
  have hclT_cont : Continuous clT := continuous_const.max (continuous_id.min continuous_const)
  have hclT_mem : ∀ s : ℝ, clT s ∈ Set.Icc (0 : ℝ) T := fun s =>
    ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hclT_id : ∀ s ∈ Set.Icc (0 : ℝ) T, clT s = s := fun s hs => by
    dsimp [clT]; rw [min_eq_left hs.2, max_eq_right hs.1]
  have hAG_cl : Continuous (fun s => A (clT s) * G (clT s)) :=
    (hA_cont.comp hclT_cont).mul (hGc.comp_continuous hclT_cont hclT_mem)
  have hGA_cl : Continuous (fun s => -(Ginv (clT s) * A (clT s))) :=
    ((hGic.comp_continuous hclT_cont hclT_mem).mul (hA_cont.comp hclT_cont)).neg
  refine ⟨G, Ginv, hGc, hGic, by simpa using hGint 0 ⟨le_rfl, hT.le⟩,
    by simpa using hGiint 0 ⟨le_rfl, hT.le⟩, ?_, ?_⟩
  · intro t ht
    have hd : HasDerivAt (fun r : ℝ => 1 + ∫ s in (0 : ℝ)..r, A (clT s) * G (clT s))
        (A (clT t) * G (clT t)) t := by
      have h1 := intervalIntegral.integral_hasDerivAt_right (hAG_cl.intervalIntegrable 0 t)
        (hAG_cl.stronglyMeasurableAtFilter _ _) hAG_cl.continuousAt
      exact h1.const_add (1 : ℋ →L[ℂ] ℋ)
    rw [hclT_id t ht] at hd
    refine hd.hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · rw [hGint s hs]; congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hs.1] at hu
      rw [hclT_id u ⟨hu.1, hu.2.trans hs.2⟩]
    · rw [hGint t ht]; congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ht.1] at hu
      rw [hclT_id u ⟨hu.1, hu.2.trans ht.2⟩]
  · intro t ht
    have hd : HasDerivAt (fun r : ℝ => 1 + ∫ s in (0 : ℝ)..r, -(Ginv (clT s) * A (clT s)))
        (-(Ginv (clT t) * A (clT t))) t := by
      have h1 := intervalIntegral.integral_hasDerivAt_right (hGA_cl.intervalIntegrable 0 t)
        (hGA_cl.stronglyMeasurableAtFilter _ _) hGA_cl.continuousAt
      exact h1.const_add (1 : ℋ →L[ℂ] ℋ)
    rw [hclT_id t ht] at hd
    refine hd.hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · rw [hGiint s hs]; congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hs.1] at hu
      rw [hclT_id u ⟨hu.1, hu.2.trans hs.2⟩]
    · rw [hGiint t ht]; congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ht.1] at hu
      rw [hclT_id u ⟨hu.1, hu.2.trans ht.2⟩]

end PicardLindelof

section GradedFlowAndLadder

variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Finite orthogonal grading `ℋ = ⨁_{k=0}^r ℋ_k` given by pairwise orthogonal self-adjoint
projections summing to `1`. -/
structure OrthoGrading (ℋ : Type u) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] (r : ℕ) where
  proj : Fin (r + 1) → (ℋ →L[ℂ] ℋ)
  idem : ∀ i, proj i * proj i = proj i
  sa : ∀ i, (proj i)† = proj i
  orth : ∀ i j, i ≠ j → proj i * proj j = 0
  sum_one : ∑ i : Fin (r + 1), proj i = 1

namespace OrthoGrading

variable {r : ℕ} (G : OrthoGrading ℋ r)

/-- An operator `Z` is `+1`-superdiagonal with respect to `G` if `P_i Z P_j = 0` unless
`j = i + 1`. -/
def IsSuperdiag (Z : ℋ →L[ℂ] ℋ) : Prop :=
  ∀ i j : Fin (r + 1), j.1 ≠ i.1 + 1 → G.proj i * Z * G.proj j = 0

/-- The `k`-th superdiagonal block `A_k := P_{k-1} Z P_k` (`1 ≤ k ≤ r`, indexed by `k : ℕ`,
equal to `0` for `k = 0` or `k > r`). -/
def block (Z : ℋ →L[ℂ] ℋ) (k : ℕ) : ℋ →L[ℂ] ℋ :=
  if h : 1 ≤ k ∧ k ≤ r then
    G.proj ⟨k - 1, by omega⟩ * Z * G.proj ⟨k, by omega⟩
  else 0

theorem block_zero (Z : ℋ →L[ℂ] ℋ) : G.block Z 0 = 0 := by simp [block]
theorem block_gt (Z : ℋ →L[ℂ] ℋ) {k : ℕ} (hk : r < k) : G.block Z k = 0 := by
  simp [block, not_le.2 hk]

theorem block_eq_of_mem (Z : ℋ →L[ℂ] ℋ) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    G.block Z k = G.proj ⟨k - 1, by omega⟩ * Z * G.proj ⟨k, by omega⟩ :=
  dite_eq_left ⟨hk1, hkr⟩

theorem proj_mul_superdiag {Z : ℋ →L[ℂ] ℋ} (hZ : G.IsSuperdiag Z) (i : Fin (r + 1)) :
    G.proj i * Z = if _h : i.1 + 1 ≤ r then G.block Z (i.1 + 1) else 0 := by
  calc G.proj i * Z = G.proj i * Z * (∑ j : Fin (r + 1), G.proj j) := by rw [G.sum_one, mul_one]
    _ = ∑ j : Fin (r + 1), G.proj i * Z * G.proj j := by rw [Finset.mul_sum]
    _ = if _h : i.1 + 1 ≤ r then G.block Z (i.1 + 1) else 0 := by
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
        · rw [block_eq_of_mem G Z (by omega) h]
          congr 2
        · intro j _ hj
          exact hZ i j (fun heq => hj (Fin.ext heq))
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · refine Finset.sum_eq_zero fun j _ => hZ i j (fun heq => h (by omega))

theorem superdiag_mul_proj {Z : ℋ →L[ℂ] ℋ} (hZ : G.IsSuperdiag Z) (j : Fin (r + 1)) :
    Z * G.proj j = if _h : 1 ≤ j.1 then G.block Z j.1 else 0 := by
  calc Z * G.proj j = (∑ i : Fin (r + 1), G.proj i) * Z * G.proj j := by rw [G.sum_one, one_mul]
    _ = ∑ i : Fin (r + 1), G.proj i * Z * G.proj j := by rw [Finset.sum_mul, Finset.sum_mul]
    _ = if _h : 1 ≤ j.1 then G.block Z j.1 else 0 := by
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
        · rw [block_eq_of_mem G Z h (by omega)]
        · intro i _ hi
          exact hZ i j (fun heq => hi (Fin.ext (by dsimp; omega)))
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · refine Finset.sum_eq_zero fun i _ => hZ i j (fun heq => h (by omega))

theorem superdiag_eq_sum_blocks {Z : ℋ →L[ℂ] ℋ} (hZ : G.IsSuperdiag Z) :
    Z = ∑ k : Fin r, G.block Z (k.1 + 1) := by
  calc Z = (∑ i : Fin (r + 1), G.proj i) * Z := by rw [G.sum_one, one_mul]
    _ = ∑ i : Fin (r + 1), G.proj i * Z := Finset.sum_mul _ _ _
    _ = ∑ i : Fin (r + 1), if i.1 + 1 ≤ r then G.block Z (i.1 + 1) else 0 := by
        refine Finset.sum_congr rfl fun i _ => G.proj_mul_superdiag hZ i
    _ = ∑ k : Fin r, G.block Z (k.1 + 1) := by
        rw [Fin.sum_univ_castSucc]
        have hlast : ¬ ((Fin.last r : Fin (r + 1)).1 + 1 ≤ r) := by simp
        rw [ite_eq_right hlast, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hle : (k.castSucc : Fin (r + 1)).1 + 1 ≤ r := k.2
        rw [ite_eq_left hle]; rfl

theorem norm_le_sum_blocks {Z : ℋ →L[ℂ] ℋ} (hZ : G.IsSuperdiag Z) :
    ‖Z‖ ≤ ∑ k : Fin r, ‖G.block Z (k.1 + 1)‖ := by
  conv_lhs => rw [G.superdiag_eq_sum_blocks hZ]
  exact norm_sum_le _ _

theorem block_norm_le (Z : ℋ →L[ℂ] ℋ) (k : ℕ) : ‖G.block Z k‖ ≤ ‖Z‖ := by
  unfold block; split_ifs with h
  · have hP : ∀ i : Fin (r + 1), ‖G.proj i‖ ≤ 1 := fun i => by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul]
      have hsq : ‖G.proj i v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        have horth : ⟪G.proj i v, (1 - G.proj i) v⟫_ℂ = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_right, G.sa i]
          change ⟪v, (G.proj i * (1 - G.proj i)) v⟫_ℂ = 0
          rw [mul_sub, mul_one, G.idem i, sub_self, zero_apply, inner_zero_right]
        have hsum : v = G.proj i v + (1 - G.proj i) v := by
          change v = G.proj i v + (v - G.proj i v); abel
        have hpyth : ‖v‖ ^ 2 = ‖G.proj i v‖ ^ 2 + ‖(1 - G.proj i) v‖ ^ 2 := by
          conv_lhs => rw [hsum]
          rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
        nlinarith [sq_nonneg ‖(1 - G.proj i) v‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    calc ‖G.proj ⟨k - 1, by omega⟩ * Z * G.proj ⟨k, by omega⟩‖
        ≤ ‖G.proj ⟨k - 1, by omega⟩ * Z‖ * ‖G.proj ⟨k, by omega⟩‖ := norm_mul_le _ _
      _ ≤ (‖G.proj ⟨k - 1, by omega⟩‖ * ‖Z‖) * ‖G.proj ⟨k, by omega⟩‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Z‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hP ⟨k - 1, by omega⟩) (norm_nonneg Z))
              (hP ⟨k, by omega⟩) (norm_nonneg _) (by positivity)
      _ = ‖Z‖ := by ring
  · rw [norm_zero]; exact norm_nonneg Z

theorem block_mul_proj_right (Z : ℋ →L[ℂ] ℋ) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    G.block Z k * G.proj ⟨k, by omega⟩ = G.block Z k := by
  rw [block_eq_of_mem G Z hk1 hkr, mul_assoc, G.idem]

theorem proj_mul_block_left (Z : ℋ →L[ℂ] ℋ) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    G.proj ⟨k - 1, by omega⟩ * G.block Z k = G.block Z k := by
  rw [block_eq_of_mem G Z hk1 hkr, ← mul_assoc, ← mul_assoc, G.idem]

theorem proj_mul_block_adj_left (Z : ℋ →L[ℂ] ℋ) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    G.proj ⟨k, by omega⟩ * (G.block Z k)† = (G.block Z k)† := by
  have h := congrArg ContinuousLinearMap.adjoint (G.block_mul_proj_right Z hk1 hkr)
  simpa [adjoint_mul_eq, G.sa] using h

theorem block_adj_mul_proj_right (Z : ℋ →L[ℂ] ℋ) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    (G.block Z k)† * G.proj ⟨k - 1, by omega⟩ = (G.block Z k)† := by
  have h := congrArg ContinuousLinearMap.adjoint (G.proj_mul_block_left Z hk1 hkr)
  simpa [adjoint_mul_eq, G.sa] using h

/-- For `+1`-superdiagonal `Z`, `[Z, Z†]` is block-diagonal: `P_i [Z, Z†] P_j = 0` for `i ≠ j`
and `P_i [Z, Z†] = [Z, Z†] P_i = A_{i+1} A_{i+1}† - A_i† A_i`. -/
theorem commutator_mul_proj {Z : ℋ →L[ℂ] ℋ} (hZ : G.IsSuperdiag Z) (i : Fin (r + 1)) :
    opBracketC Z (Z†) * G.proj i =
      G.block Z (i.1 + 1) * (G.block Z (i.1 + 1))† - (G.block Z i.1)† * G.block Z i.1 ∧
    G.proj i * opBracketC Z (Z†) =
      G.block Z (i.1 + 1) * (G.block Z (i.1 + 1))† - (G.block Z i.1)† * G.block Z i.1 := by
  have hZa_proj : ∀ j : Fin (r + 1), Z† * G.proj j =
      if j.1 + 1 ≤ r then (G.block Z (j.1 + 1))† else 0 := fun j => by
    have h := congrArg ContinuousLinearMap.adjoint (G.proj_mul_superdiag hZ j)
    rw [adjoint_mul_eq, G.sa] at h
    split_ifs at h ⊢
    · exact h
    · simpa using h
  have hproj_Za : ∀ j : Fin (r + 1), G.proj j * Z† =
      if 1 ≤ j.1 then (G.block Z j.1)† else 0 := fun j => by
    have h := congrArg ContinuousLinearMap.adjoint (G.superdiag_mul_proj hZ j)
    rw [adjoint_mul_eq, G.sa] at h
    split_ifs at h ⊢
    · exact h
    · simpa using h
  have h1 : Z * Z† * G.proj i = G.block Z (i.1 + 1) * (G.block Z (i.1 + 1))† := by
    rw [mul_assoc, hZa_proj i]
    split_ifs with h
    · conv_lhs => rw [← G.proj_mul_block_adj_left Z (by omega) h, ← mul_assoc, G.superdiag_mul_proj hZ]
      simp [show 1 ≤ i.1 + 1 by omega]
    · rw [mul_zero, G.block_gt Z (by omega), zero_mul]
  have h2 : Z† * Z * G.proj i = (G.block Z i.1)† * G.block Z i.1 := by
    rw [mul_assoc, G.superdiag_mul_proj hZ i]
    split_ifs with h
    · conv_lhs => rw [← G.proj_mul_block_left Z h (by omega), ← mul_assoc, hZa_proj]
      have hle : (⟨i.1 - 1, by omega⟩ : Fin (r + 1)).1 + 1 ≤ r := by dsimp; omega
      rw [ite_eq_left hle, show (⟨i.1 - 1, by omega⟩ : Fin (r + 1)).1 + 1 = i.1 by dsimp; omega]
    · rw [mul_zero, show i.1 = 0 by omega, G.block_zero, mul_zero]
  have hR : opBracketC Z (Z†) * G.proj i =
      G.block Z (i.1 + 1) * (G.block Z (i.1 + 1))† - (G.block Z i.1)† * G.block Z i.1 := by
    simp only [opBracketC, sub_mul, h1, h2]
  have hL : G.proj i * opBracketC Z (Z†) =
      G.block Z (i.1 + 1) * (G.block Z (i.1 + 1))† - (G.block Z i.1)† * G.block Z i.1 := by
    have hsa : (opBracketC Z (Z†))† = opBracketC Z (Z†) := by
      simp only [opBracketC, map_sub, adjoint_mul_eq, ContinuousLinearMap.adjoint_adjoint]
    have h := congrArg ContinuousLinearMap.adjoint hR
    rw [adjoint_mul_eq, G.sa, hsa, map_sub, adjoint_mul_eq, adjoint_mul_eq,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint] at h
    exact h
  exact ⟨hR, hL⟩

theorem commutator_comm_proj {Z : ℋ →L[ℂ] ℋ} (hZ : G.IsSuperdiag Z) (i : Fin (r + 1)) :
    G.proj i * opBracketC Z (Z†) = opBracketC Z (Z†) * G.proj i := by
  rw [(G.commutator_mul_proj hZ i).1, (G.commutator_mul_proj hZ i).2]

/-- Double bracket `[[Z, Z†], Z]` preserves `+1`-superdiagonality, and
`block_double_bracket` gives its `k`-th block for `1 ≤ k ≤ r` as
`2 A_k A_k† A_k - A_{k-1}† A_{k-1} A_k - A_k A_{k+1} A_{k+1}†`. -/
theorem double_bracket_isSuperdiag {Z : ℋ →L[ℂ] ℋ} (hZ : G.IsSuperdiag Z) :
    G.IsSuperdiag (opBracketC (opBracketC Z (Z†)) Z) := by
  intro i j hij
  simp only [opBracketC]
  have hc1 := G.commutator_comm_proj hZ i
  have hc2 := G.commutator_comm_proj hZ j
  simp only [opBracketC] at hc1 hc2
  calc G.proj i * ((Z * Z† - Z† * Z) * Z - Z * (Z * Z† - Z† * Z)) * G.proj j
      = (G.proj i * (Z * Z† - Z† * Z)) * (Z * G.proj j) -
        (G.proj i * Z) * ((Z * Z† - Z† * Z) * G.proj j) := by noncomm_ring
    _ = ((Z * Z† - Z† * Z) * G.proj i) * (G.proj i * Z * G.proj j) -
        (G.proj i * Z * G.proj j) * (G.proj j * (Z * Z† - Z† * Z)) := by
          rw [hc1, ← hc2]
          have hpi := G.idem i; have hpj := G.idem j
          calc (Z * Z† - Z† * Z) * G.proj i * (Z * G.proj j) -
                G.proj i * Z * (G.proj j * (Z * Z† - Z† * Z))
              = (Z * Z† - Z† * Z) * (G.proj i * G.proj i) * (Z * G.proj j) -
                G.proj i * Z * ((G.proj j * G.proj j) * (Z * Z† - Z† * Z)) := by rw [hpi, hpj]
            _ = _ := by noncomm_ring
    _ = 0 := by rw [hZ i j hij, mul_zero, zero_mul, sub_self]

theorem block_double_bracket {Z : ℋ →L[ℂ] ℋ} (hZ : G.IsSuperdiag Z)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    G.block (opBracketC (opBracketC Z (Z†)) Z) k =
      (2 : ℂ) • (G.block Z k * (G.block Z k)† * G.block Z k) -
      (G.block Z (k - 1))† * G.block Z (k - 1) * G.block Z k -
      G.block Z k * G.block Z (k + 1) * (G.block Z (k + 1))† := by
  rw [block_eq_of_mem G _ hk1 hkr]
  set i : Fin (r + 1) := ⟨k - 1, by omega⟩
  set j : Fin (r + 1) := ⟨k, by omega⟩
  have hPi := (G.commutator_mul_proj hZ i).2
  have hPj := (G.commutator_mul_proj hZ j).1
  have hi1 : i.1 + 1 = k := by dsimp [i]; omega
  have hi0 : i.1 = k - 1 := rfl
  have hj0 : j.1 = k := rfl
  have hj1 : j.1 + 1 = k + 1 := rfl
  rw [hi1, hi0] at hPi
  rw [hj0, hj1] at hPj
  have hblock : G.proj i * Z * G.proj j = G.block Z k := (block_eq_of_mem G Z hk1 hkr).symm
  have hA_left : G.proj i * G.block Z k = G.block Z k := G.proj_mul_block_left Z hk1 hkr
  have hA_right : G.block Z k * G.proj j = G.block Z k := G.block_mul_proj_right Z hk1 hkr
  have hstep1 : G.proj i * (opBracketC Z (Z†) * Z) * G.proj j =
      (G.block Z k * (G.block Z k)† - (G.block Z (k - 1))† * G.block Z (k - 1)) * G.block Z k := by
    calc G.proj i * (opBracketC Z (Z†) * Z) * G.proj j
        = (G.proj i * opBracketC Z (Z†)) * (Z * G.proj j) := by noncomm_ring
      _ = (opBracketC Z (Z†) * G.proj i) * (Z * G.proj j) := by rw [G.commutator_comm_proj hZ i]
      _ = (opBracketC Z (Z†) * (G.proj i * G.proj i)) * (Z * G.proj j) := by rw [G.idem i]
      _ = (opBracketC Z (Z†) * G.proj i) * (G.proj i * Z * G.proj j) := by noncomm_ring
      _ = (G.proj i * opBracketC Z (Z†)) * (G.proj i * Z * G.proj j) := by rw [← G.commutator_comm_proj hZ i]
      _ = (G.block Z k * (G.block Z k)† - (G.block Z (k - 1))† * G.block Z (k - 1)) * G.block Z k := by
            rw [hPi, hblock]
  have hstep2 : G.proj i * (Z * opBracketC Z (Z†)) * G.proj j =
      G.block Z k * (G.block Z (k + 1) * (G.block Z (k + 1))† - (G.block Z k)† * G.block Z k) := by
    calc G.proj i * (Z * opBracketC Z (Z†)) * G.proj j
        = (G.proj i * Z) * (opBracketC Z (Z†) * G.proj j) := by noncomm_ring
      _ = (G.proj i * Z) * (G.proj j * opBracketC Z (Z†)) := by rw [← G.commutator_comm_proj hZ j]
      _ = (G.proj i * Z) * ((G.proj j * G.proj j) * opBracketC Z (Z†)) := by rw [G.idem j]
      _ = (G.proj i * Z * G.proj j) * (G.proj j * opBracketC Z (Z†)) := by noncomm_ring
      _ = (G.proj i * Z * G.proj j) * (opBracketC Z (Z†) * G.proj j) := by rw [G.commutator_comm_proj hZ j]
      _ = G.block Z k * (G.block Z (k + 1) * (G.block Z (k + 1))† - (G.block Z k)† * G.block Z k) := by
            rw [hPj, hblock]
  have hsplit : G.proj i * opBracketC (opBracketC Z (Z†)) Z * G.proj j =
      G.proj i * (opBracketC Z (Z†) * Z) * G.proj j - G.proj i * (Z * opBracketC Z (Z†)) * G.proj j := by
    simp only [opBracketC]; noncomm_ring
  rw [hsplit, hstep1, hstep2, sub_mul, mul_sub, two_smul]
  noncomm_ring

end OrthoGrading

private theorem inner_self_eq_ofReal_norm_sq {ℋ : Type u} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] (x : ℋ) :
    ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  simp [Complex.ofReal_pow]

set_option maxHeartbeats 800000 in
/-- For `r ≥ 1`, `T ≥ 0` and `C₀ > 1`, consider a superdiagonal solution of
`Z′ = Z - [[Z, Z†], Z]` on `[0, T]`. If `‖A_k(0)‖² ≤ C₀ p_k` for `1 ≤ k ≤ r`, then
`‖A_k(t)‖² ≤ odeBarrier C₀ t · p_k` for those blocks throughout the interval. -/
theorem graded_lie_flow_barrier {r : ℕ} (hr : 1 ≤ r) (G : OrthoGrading ℋ r)
    {T : ℝ} (hT : 0 ≤ T) {Z : ℝ → ℋ →L[ℂ] ℋ}
    (hZ_sd : ∀ t ∈ Set.Icc 0 T, G.IsSuperdiag (Z t))
    (hZ_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt Z (Z t - opBracketC (opBracketC (Z t) ((Z t)†)) (Z t)) (Set.Icc 0 T) t)
    {C₀ : ℝ} (hC₀_ge : 1 < C₀)
    (hinit : ∀ k : ℕ, 1 ≤ k → k ≤ r → ‖G.block (Z 0) k‖ ^ 2 ≤ C₀ * parabolaWeight k r) :
    ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, 1 ≤ k → k ≤ r →
      ‖G.block (Z t) k‖ ^ 2 ≤ odeBarrier C₀ t * parabolaWeight k r := by
  have _ := And.intro hr hT
  have hp_pos : ∀ k : ℕ, 1 ≤ k → k ≤ r → 0 < parabolaWeight k r := fun k hk1 hkr => by
    unfold parabolaWeight
    have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h2 : (0 : ℝ) < (r : ℝ) + 1 - (k : ℝ) := by
      have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.2 hkr; linarith
    positivity
  -- Show `‖A_k(t)‖² ≤ (1 + ε) * odeBarrier C₀ t * p_k^{(r)}` for every `ε > 0`, then let `ε → 0`.
  suffices hε_all : ∀ ε > (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, 1 ≤ k → k ≤ r →
      ‖G.block (Z t) k‖ ^ 2 ≤ (1 + ε) * odeBarrier C₀ t * parabolaWeight k r by
    intro t ht k hk1 hkr
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hc_pos : 0 < odeBarrier C₀ t := lt_trans zero_lt_one (odeBarrier_properties hC₀_ge ht.1).2.1
    have hpp : 0 < parabolaWeight k r := hp_pos k hk1 hkr
    set ε : ℝ := δ / (odeBarrier C₀ t * parabolaWeight k r)
    have h1 := hε_all ε (by positivity) t ht k hk1 hkr
    have h2 : (1 + ε) * odeBarrier C₀ t * parabolaWeight k r =
        odeBarrier C₀ t * parabolaWeight k r + δ := by
      dsimp [ε]; field_simp [hc_pos.ne', hpp.ne']
    linarith
  intro ε hε
  let ce : ℝ → ℝ := fun t => (1 + ε) * odeBarrier C₀ t
  have hce_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt ce ((1 + ε) * (2 * odeBarrier C₀ t * (1 - odeBarrier C₀ t))) t :=
    fun t ht => ((odeBarrier_properties hC₀_ge ht).1).const_mul (1 + ε)
  have hce0 : odeBarrier C₀ 0 = C₀ := by
    unfold odeBarrier; simp
  -- Continuity of `Z` and of each block `t ↦ G.block (Z t) k` on `[0, T]`.
  have hZ_cont : ContinuousOn Z (Set.Icc 0 T) := fun t ht => (hZ_deriv t ht).continuousWithinAt
  have hblk_cont : ∀ k : ℕ, ContinuousOn (fun t => G.block (Z t) k) (Set.Icc 0 T) := fun k => by
    unfold OrthoGrading.block; split_ifs
    · exact (continuousOn_const.mul hZ_cont).mul continuousOn_const
    · exact continuousOn_const
  -- Derivative of `t ↦ G.block (Z t) k` on `[0, T]`.
  have hblk_deriv : ∀ k : ℕ, 1 ≤ k → k ≤ r → ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s => G.block (Z s) k)
        (G.block (Z t) k - G.block (opBracketC (opBracketC (Z t) ((Z t)†)) (Z t)) k) (Set.Icc 0 T) t := by
    intro k hk1 hkr t ht
    let P₁ := G.proj ⟨k - 1, by omega⟩
    let P₂ := G.proj ⟨k, by omega⟩
    let L : (ℋ →L[ℂ] ℋ) →L[ℝ] (ℋ →L[ℂ] ℋ) :=
      ((ContinuousLinearMap.mul ℂ (ℋ →L[ℂ] ℋ) P₁).comp
        ((ContinuousLinearMap.mul ℂ (ℋ →L[ℂ] ℋ)).flip P₂)).restrictScalars ℝ
    have hL : ∀ W, L W = G.block W k := fun W => by
      change P₁ * (W * P₂) = G.block W k
      rw [← mul_assoc, OrthoGrading.block_eq_of_mem G W hk1 hkr]
    have hd := L.hasFDerivAt.comp_hasDerivWithinAt t (hZ_deriv t ht)
    have hfn : (⇑L ∘ Z) = fun s => G.block (Z s) k := funext fun s => hL (Z s)
    rw [hfn, map_sub, hL, hL] at hd
    exact hd
  -- Suppose for contradiction the barrier is violated on `[0, T]`.
  by_contra hviol
  push Not at hviol
  obtain ⟨t₁, ht₁, k₁, hk₁1, hk₁r, hgt₁⟩ := hviol
  let S : Set ℝ := {t ∈ Set.Icc 0 T | ∃ k : ℕ, 1 ≤ k ∧ k ≤ r ∧
    ce t * parabolaWeight k r ≤ ‖G.block (Z t) k‖ ^ 2}
  have hS_ne : S.Nonempty := ⟨t₁, ht₁, k₁, hk₁1, hk₁r, hgt₁.le⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set t₀ : ℝ := sInf S
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := by
    refine ⟨le_csInf hS_ne (fun t ht => ht.1.1), csInf_le hS_bdd ⟨ht₁, k₁, hk₁1, hk₁r, hgt₁.le⟩ |>.trans ht₁.2⟩
  -- `S` is closed in `[0, T]` (finite union of closed conditions), so `t₀ ∈ S`.
  have hS_closed : IsClosed S := by
    have hEq : S = ⋃ k ∈ Finset.Icc 1 r,
        {t ∈ Set.Icc 0 T | ce t * parabolaWeight k r ≤ ‖G.block (Z t) k‖ ^ 2} := by
      ext t; simp [S, and_assoc]
    rw [hEq]
    refine isClosed_biUnion_finset fun k _ => ?_
    have hce_cont : ContinuousOn ce (Set.Icc 0 T) :=
      fun t ht => (hce_deriv t ht.1).continuousAt.continuousWithinAt
    have hc1 : ContinuousOn (fun t => ce t * parabolaWeight k r) (Set.Icc 0 T) :=
      hce_cont.mul continuousOn_const
    have hc2 : ContinuousOn (fun t => ‖G.block (Z t) k‖ ^ 2) (Set.Icc 0 T) :=
      ((hblk_cont k).norm).pow 2
    exact isClosed_Icc.isClosed_le hc1 hc2
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  -- At `t = 0`, strict inequality holds (`C₀ < (1 + ε) * C₀`), so `0 < t₀`.
  have ht₀_pos : 0 < t₀ := by
    by_contra hle; push Not at hle
    have ht₀0 : t₀ = 0 := le_antisymm hle ht₀_Icc.1
    obtain ⟨k, hk1, hkr, hge⟩ := ht₀_mem.2
    rw [ht₀0] at hge
    have h1 := hinit k hk1 hkr
    have h2 : ce 0 = (1 + ε) * C₀ := by dsimp [ce]; rw [hce0]
    rw [h2] at hge
    have hpp := hp_pos k hk1 hkr
    have hC0_pos : 0 < C₀ := lt_trans zero_lt_one hC₀_ge
    have hlt_c : C₀ < (1 + ε) * C₀ := by nlinarith
    have hlt := mul_lt_mul_of_pos_right hlt_c hpp
    linarith
  -- Every block satisfies `‖A_j(t₀)‖² ≤ ce(t₀) * p_j^{(r)}` (by continuity from `t < t₀`),
  -- and some `k` attains equality `‖A_k(t₀)‖² = ce(t₀) * p_k^{(r)}`.
  have hle_t₀ : ∀ j : ℕ, 1 ≤ j → j ≤ r → ‖G.block (Z t₀) j‖ ^ 2 ≤ ce t₀ * parabolaWeight j r := by
    intro j hj1 hjr
    have hseq : ∀ n : ℕ, ‖G.block (Z (t₀ - t₀ / ((n : ℝ) + 2))) j‖ ^ 2 ≤
        ce (t₀ - t₀ / ((n : ℝ) + 2)) * parabolaWeight j r := fun n => by
      set s := t₀ - t₀ / ((n : ℝ) + 2)
      have hs0 : 0 ≤ s := by
        dsimp [s]; have : t₀ / ((n : ℝ) + 2) ≤ t₀ := div_le_self ht₀_pos.le (by linarith)
        linarith
      have hslt : s < t₀ := by dsimp [s]; linarith [div_pos ht₀_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have hsI : s ∈ Set.Icc 0 T := ⟨hs0, hslt.le.trans ht₀_Icc.2⟩
      by_contra hgt; push Not at hgt
      have hsS : s ∈ S := ⟨hsI, j, hj1, hjr, hgt.le⟩
      exact not_lt_of_ge (csInf_le hS_bdd hsS) hslt
    have hts : Tendsto (fun n : ℕ => t₀ - t₀ / ((n : ℝ) + 2)) atTop (𝓝[Set.Icc 0 T] t₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun n : ℕ => t₀ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul t₀
          rw [mul_zero] at h1
          exact h1.congr fun n => by
            change t₀ * (1 / (((n + 1 : ℕ) : ℝ) + 1)) = t₀ / ((n : ℝ) + 2)
            push_cast; rw [add_assoc, one_add_one_eq_two, mul_one_div]
        have hsub := tendsto_const_nhds (x := t₀) |>.sub h0
        rw [sub_zero] at hsub
        exact hsub
      · refine Eventually.of_forall fun n => ?_
        have hpos : 0 < t₀ / ((n : ℝ) + 2) := div_pos ht₀_pos (by positivity)
        have hle1 : t₀ / ((n : ℝ) + 2) ≤ t₀ := div_le_self ht₀_pos.le (by linarith)
        exact ⟨by linarith, by linarith [ht₀_Icc.2]⟩
    have hc1 : Tendsto (fun n : ℕ => ‖G.block (Z (t₀ - t₀ / ((n : ℝ) + 2))) j‖ ^ 2) atTop
        (𝓝 (‖G.block (Z t₀) j‖ ^ 2)) :=
      (((hblk_cont j t₀ ht₀_Icc).norm).pow 2).tendsto.comp hts
    have hc2 : Tendsto (fun n : ℕ => ce (t₀ - t₀ / ((n : ℝ) + 2)) * parabolaWeight j r) atTop
        (𝓝 (ce t₀ * parabolaWeight j r)) :=
      ((((hce_deriv t₀ ht₀_Icc.1).continuousAt.continuousWithinAt).mul continuousWithinAt_const).tendsto.comp hts)
    exact le_of_tendsto_of_tendsto hc1 hc2 (Eventually.of_forall hseq)
  obtain ⟨k, hk1, hkr, hk_ge⟩ := ht₀_mem.2
  have hk_eq : ‖G.block (Z t₀) k‖ ^ 2 = ce t₀ * parabolaWeight k r :=
    le_antisymm (hle_t₀ k hk1 hkr) hk_ge
  -- Compute derivative gap `gap := 2 * ε * (1 + ε) * c(t₀)² > 0`.
  set c0 : ℝ := odeBarrier C₀ t₀
  have hc0_gt1 : 1 < c0 := (odeBarrier_properties hC₀_ge ht₀_Icc.1).2.1
  set gap : ℝ := 2 * ε * (1 + ε) * c0 ^ 2
  have hgap_pos : 0 < gap := by positivity
  have hgap_eq : 2 * ce t₀ * (1 - ce t₀) - (1 + ε) * (2 * c0 * (1 - c0)) = -gap := by
    dsimp [ce, c0, gap]; ring
  -- Derivative of `s ↦ ‖A_k(s) v‖² / p_k` at any `s ∈ [0, T]` and unit `v`.
  set pk : ℝ := parabolaWeight k r
  have hpk_pos : 0 < pk := hp_pos k hk1 hkr
  let derivQ : ℝ → ℋ → ℝ := fun s v =>
    (2 / pk) * RCLike.re ⟪G.block (Z s) k v -
      G.block (opBracketC (opBracketC (Z s) ((Z s)†)) (Z s)) k v, G.block (Z s) k v⟫_ℂ
  have hQ_deriv : ∀ (v : ℋ) (s : ℝ), s ∈ Set.Icc 0 T →
      HasDerivWithinAt (fun r_t => ‖G.block (Z r_t) k v‖ ^ 2 / pk) (derivQ s v) (Set.Icc 0 T) s := by
    intro v s hs
    have hdv : HasDerivWithinAt (fun r_t => G.block (Z r_t) k v)
        (G.block (Z s) k v - G.block (opBracketC (opBracketC (Z s) ((Z s)†)) (Z s)) k v) (Set.Icc 0 T) s :=
      ((ContinuousLinearMap.apply ℂ ℋ v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt
        s (hblk_deriv k hk1 hkr s hs)
    have hnormsq : HasDerivWithinAt (fun r_t => ‖G.block (Z r_t) k v‖ ^ 2)
        (2 * RCLike.re ⟪G.block (Z s) k v -
          G.block (opBracketC (opBracketC (Z s) ((Z s)†)) (Z s)) k v, G.block (Z s) k v⟫_ℂ) (Set.Icc 0 T) s := by
      let B : ℋ →L[ℝ] ℋ →L[ℝ] ℝ :=
        LinearMap.mkContinuous₂
          { toFun := fun x =>
              { toFun := fun y => RCLike.re ⟪x, y⟫_ℂ
                map_add' := fun y₁ y₂ => by simp [inner_add_right]
                map_smul' := fun c y => by
                  change RCLike.re ⟪x, (c : ℂ) • y⟫_ℂ = c * RCLike.re ⟪x, y⟫_ℂ
                  rw [inner_smul_right]; simp }
            map_add' := fun x₁ x₂ => by ext y; simp [inner_add_left]
            map_smul' := fun c x => by
              ext y; change RCLike.re ⟪(c : ℂ) • x, y⟫_ℂ = c * RCLike.re ⟪x, y⟫_ℂ
              rw [inner_smul_left]; simp }
          1 fun x y => by
            rw [one_mul, Real.norm_eq_abs]
            exact (RCLike.abs_re_le_norm ⟪x, y⟫_ℂ).trans (norm_inner_le_norm x y)
      have hB_symm : ∀ x y : ℋ, B x y = B y x := fun x y => by
        change RCLike.re ⟪x, y⟫_ℂ = RCLike.re ⟪y, x⟫_ℂ
        rw [RCLike.re_to_complex, RCLike.re_to_complex, ← inner_conj_symm (𝕜 := ℂ) x y, Complex.conj_re]
      have hB_self : ∀ x : ℋ, B x x = ‖x‖ ^ 2 := fun x => by
        change RCLike.re ⟪x, x⟫_ℂ = ‖x‖ ^ 2
        exact inner_self_eq_norm_sq (𝕜 := ℂ) x
      have hd1 : HasDerivWithinAt (fun r_t => B (G.block (Z r_t) k v))
          (B (G.block (Z s) k v - G.block (opBracketC (opBracketC (Z s) ((Z s)†)) (Z s)) k v))
          (Set.Icc 0 T) s :=
        B.hasFDerivAt.comp_hasDerivWithinAt s hdv
      have hd2 := hd1.clm_apply hdv
      have hfn : (fun r_t => B (G.block (Z r_t) k v) (G.block (Z r_t) k v)) =
          fun r_t => ‖G.block (Z r_t) k v‖ ^ 2 := funext fun r_t => hB_self _
      rw [hfn] at hd2
      convert hd2 using 1
      rw [hB_symm (G.block (Z s) k v)]; dsimp [B]; ring
    have hdiv := hnormsq.div_const pk
    convert hdiv using 1; dsimp [derivQ]; ring
  -- Pointwise derivative bound at `t₀` for near-maximizing unit vectors `v` (`‖A_k(t₀) v‖² ≥ r_k - δ`).
  set rk : ℝ := ‖G.block (Z t₀) k‖ ^ 2
  have hrk_eq : rk = ce t₀ * pk := hk_eq
  have hrk_pos : 0 < rk := by
    rw [hrk_eq]; have : 0 < ce t₀ := by dsimp [ce]; positivity
    exact mul_pos this hpk_pos
  set rkm : ℝ := ‖G.block (Z t₀) (k - 1)‖ ^ 2
  set rkp : ℝ := ‖G.block (Z t₀) (k + 1)‖ ^ 2
  have hrkm_le : rkm ≤ ce t₀ * parabolaWeight (k - 1) r := by
    by_cases h1 : k = 1
    · subst h1; simp [rkm, OrthoGrading.block_zero, parabolaWeight]
    · exact hle_t₀ (k - 1) (by omega) (by omega)
  have hrkp_le : rkp ≤ ce t₀ * parabolaWeight (k + 1) r := by
    by_cases hr_eq : k = r
    · rw [hr_eq]
      have hgt : G.block (Z t₀) (r + 1) = 0 := OrthoGrading.block_gt G (Z t₀) (Nat.lt_succ_self r)
      have hp0 : parabolaWeight (r + 1) r = 0 := by unfold parabolaWeight; push_cast; ring
      simp [rkp, hr_eq, hgt, hp0]
    · exact hle_t₀ (k + 1) (by omega) (by omega)
  have hderiv_at_t₀ : ∀ (δ : ℝ), 0 < δ → δ < rk → ∀ v : ℋ, ‖v‖ = 1 →
      rk - δ ≤ ‖G.block (Z t₀) k v‖ ^ 2 →
      derivQ t₀ v ≤ 2 * ce t₀ * (1 - ce t₀) + (2 / pk) * (4 * rk * δ + rkp * Real.sqrt (rk * δ)) := by
    intro δ hδ hδ_lt v hv1 hnear
    set Ak := G.block (Z t₀) k
    set Akm := G.block (Z t₀) (k - 1)
    set Akp := G.block (Z t₀) (k + 1)
    have hblk := G.block_double_bracket (hZ_sd t₀ ht₀_Icc) hk1 hkr
    have hre_exp : RCLike.re ⟪Ak v - G.block (opBracketC (opBracketC (Z t₀) ((Z t₀)†)) (Z t₀)) k v, Ak v⟫_ℂ =
        ‖Ak v‖ ^ 2 - 2 * ‖(Ak†) (Ak v)‖ ^ 2 + ‖Akm (Ak v)‖ ^ 2 +
          RCLike.re ⟪Akp ((Akp†) v), (Ak†) (Ak v)⟫_ℂ := by
      rw [hblk]
      have h1 : ⟪Ak v, Ak v⟫_ℂ = ((‖Ak v‖ ^ 2 : ℝ) : ℂ) := inner_self_eq_ofReal_norm_sq (Ak v)
      have h2 : ⟪Ak ((Ak†) (Ak v)), Ak v⟫_ℂ = ((‖(Ak†) (Ak v)‖ ^ 2 : ℝ) : ℂ) := by
        rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_ofReal_norm_sq]
      have h3 : ⟪(Akm†) (Akm (Ak v)), Ak v⟫_ℂ = ((‖Akm (Ak v)‖ ^ 2 : ℝ) : ℂ) := by
        rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_ofReal_norm_sq]
      have h4 : ⟪Ak (Akp ((Akp†) v)), Ak v⟫_ℂ = ⟪Akp ((Akp†) v), (Ak†) (Ak v)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
      have hexp : ⟪Ak v - ((2 : ℂ) • (Ak * (Ak†) * Ak) - (Akm†) * Akm * Ak - Ak * Akp * (Akp†)) v, Ak v⟫_ℂ =
          ((‖Ak v‖ ^ 2 : ℝ) : ℂ) - (2 : ℂ) * ((‖(Ak†) (Ak v)‖ ^ 2 : ℝ) : ℂ) + ((‖Akm (Ak v)‖ ^ 2 : ℝ) : ℂ) +
          ⟪Akp ((Akp†) v), (Ak†) (Ak v)⟫_ℂ := by
        simp only [sub_apply, smul_apply, mul_apply_eq_comp, inner_sub_left,
          inner_smul_left, map_ofNat]
        rw [h1, h2, h3, h4]
        ring
      change RCLike.re ⟪Ak v - ((2 : ℂ) • (Ak * (Ak†) * Ak) - (Akm†) * Akm * Ak - Ak * Akp * (Akp†)) v, Ak v⟫_ℂ = _
      rw [hexp]
      simp only [RCLike.re_to_complex, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        mul_zero, sub_zero]
    -- Bounds on the 4 terms using `e = (Ak†) (Ak v) - rk • v`, `‖e‖² ≤ rk * δ`.
    have hnorm_Akv_le : ‖Ak v‖ ^ 2 ≤ rk := by
      have h := Ak.le_opNorm v; rw [hv1, mul_one] at h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have hnorm_Ak2_ge : (rk - δ) ^ 2 ≤ ‖(Ak†) (Ak v)‖ ^ 2 := by
      have hcs : ‖Ak v‖ ^ 2 ≤ ‖(Ak†) (Ak v)‖ := by
        have h1 : ‖Ak v‖ ^ 2 = RCLike.re ⟪(Ak†) (Ak v), v⟫_ℂ := by
          rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq (𝕜 := ℂ)]
        rw [h1]
        calc RCLike.re ⟪(Ak†) (Ak v), v⟫_ℂ ≤ ‖⟪(Ak†) (Ak v), v⟫_ℂ‖ := RCLike.re_le_norm _
          _ ≤ ‖(Ak†) (Ak v)‖ * ‖v‖ := norm_inner_le_norm _ _
          _ = ‖(Ak†) (Ak v)‖ := by rw [hv1, mul_one]
      have hge : rk - δ ≤ ‖(Ak†) (Ak v)‖ := hnear.trans hcs
      exact pow_le_pow_left₀ (by linarith) hge 2
    have hnorm_Akm_le : ‖Akm (Ak v)‖ ^ 2 ≤ rkm * rk := by
      have h1 : ‖Akm (Ak v)‖ ≤ ‖Akm‖ * ‖Ak v‖ := Akm.le_opNorm _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hnorm_Akv_le (sq_nonneg _))
    have hcross_le : RCLike.re ⟪Akp ((Akp†) v), (Ak†) (Ak v)⟫_ℂ ≤ rk * rkp + rkp * Real.sqrt (rk * δ) := by
      set e : ℋ := (Ak†) (Ak v) - (rk : ℂ) • v
      have he_sq : ‖e‖ ^ 2 ≤ rk * δ := by
        have h1 : ‖(Ak†) (Ak v)‖ ≤ ‖Ak‖ * ‖Ak v‖ := by
          calc ‖(Ak†) (Ak v)‖ ≤ ‖Ak†‖ * ‖Ak v‖ := (Ak†).le_opNorm _
            _ = ‖Ak‖ * ‖Ak v‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        have h2 : ‖(Ak†) (Ak v)‖ ^ 2 ≤ rk * ‖Ak v‖ ^ 2 := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
          rwa [mul_pow] at hsq
        have h3 : RCLike.re ⟪(Ak†) (Ak v), (rk : ℂ) • v⟫_ℂ = rk * ‖Ak v‖ ^ 2 := by
          rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_left,
            inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_mul,
            RCLike.re_to_complex, Complex.ofReal_re]
        have h4 : ‖(rk : ℂ) • v‖ ^ 2 = rk ^ 2 := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrk_pos, hv1, mul_one]
        have hexp : ‖e‖ ^ 2 = ‖(Ak†) (Ak v)‖ ^ 2 - 2 * RCLike.re ⟪(Ak†) (Ak v), (rk : ℂ) • v⟫_ℂ +
            ‖(rk : ℂ) • v‖ ^ 2 := norm_sub_sq (𝕜 := ℂ) _ _
        rw [hexp, h3, h4]
        nlinarith
      have he_le : ‖e‖ ≤ Real.sqrt (rk * δ) := by
        rw [← Real.sqrt_sq (norm_nonneg e)]
        exact Real.sqrt_le_sqrt he_sq
      have hdecomp : (Ak†) (Ak v) = (rk : ℂ) • v + e := by dsimp [e]; abel
      rw [hdecomp, inner_add_right, map_add]
      have ht1 : RCLike.re ⟪Akp ((Akp†) v), (rk : ℂ) • v⟫_ℂ ≤ rk * rkp := by
        rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_mul,
          RCLike.re_to_complex, Complex.ofReal_re]
        have hAkpv : ‖(Akp†) v‖ ^ 2 ≤ rkp := by
          have h := (Akp†).le_opNorm v
          rw [ContinuousLinearMap.adjoint.norm_map, hv1, mul_one] at h
          exact pow_le_pow_left₀ (norm_nonneg _) h 2
        nlinarith
      have ht2 : RCLike.re ⟪Akp ((Akp†) v), e⟫_ℂ ≤ rkp * Real.sqrt (rk * δ) := by
        have hAkp2 : ‖Akp ((Akp†) v)‖ ≤ rkp := by
          calc ‖Akp ((Akp†) v)‖ ≤ ‖Akp‖ * ‖(Akp†) v‖ := Akp.le_opNorm _
            _ ≤ ‖Akp‖ * (‖Akp†‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((Akp†).le_opNorm v) (norm_nonneg _)
            _ = rkp := by rw [ContinuousLinearMap.adjoint.norm_map, hv1, mul_one, ← sq]
        calc RCLike.re ⟪Akp ((Akp†) v), e⟫_ℂ ≤ ‖⟪Akp ((Akp†) v), e⟫_ℂ‖ := RCLike.re_le_norm _
          _ ≤ ‖Akp ((Akp†) v)‖ * ‖e‖ := norm_inner_le_norm _ _
          _ ≤ rkp * Real.sqrt (rk * δ) := mul_le_mul hAkp2 he_le (norm_nonneg e) (sq_nonneg _)
      linarith
    have hparab : 2 * parabolaWeight k r - parabolaWeight (k - 1) r - parabolaWeight (k + 1) r = 1 :=
      parabola_identity k r hk1 hkr
    have hmain : rk - 2 * rk ^ 2 + rkm * rk + rk * rkp ≤ ce t₀ * (1 - ce t₀) * pk := by
      have hce_nn : 0 ≤ ce t₀ := by dsimp [ce]; positivity
      have h1 : rkm * rk + rk * rkp ≤ ce t₀ * (parabolaWeight (k - 1) r + parabolaWeight (k + 1) r) * rk := by
        nlinarith [hrkm_le, hrkp_le, hrk_pos]
      have h2 : parabolaWeight (k - 1) r + parabolaWeight (k + 1) r = 2 * pk - 1 := by
        dsimp [pk]; linarith [hparab]
      rw [h2] at h1
      rw [hrk_eq] at h1 ⊢
      nlinarith
    change (2 / pk) * RCLike.re ⟪Ak v - G.block (opBracketC (opBracketC (Z t₀) ((Z t₀)†)) (Z t₀)) k v, Ak v⟫_ℂ ≤ _
    rw [hre_exp]
    have hcomb : ‖Ak v‖ ^ 2 - 2 * ‖(Ak†) (Ak v)‖ ^ 2 + ‖Akm (Ak v)‖ ^ 2 +
          RCLike.re ⟪Akp ((Akp†) v), (Ak†) (Ak v)⟫_ℂ ≤
        ce t₀ * (1 - ce t₀) * pk + (4 * rk * δ + rkp * Real.sqrt (rk * δ)) := by
      have hsq_exp : (rk - δ) ^ 2 = rk ^ 2 - 2 * rk * δ + δ ^ 2 := by ring
      nlinarith [hnorm_Akv_le, hnorm_Ak2_ge, hnorm_Akm_le, hcross_le, hmain, sq_nonneg δ]
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 / pk)
    refine hmul.trans ?_
    have hsimp : (2 / pk) * (ce t₀ * (1 - ce t₀) * pk + (4 * rk * δ + rkp * Real.sqrt (rk * δ))) =
        2 * ce t₀ * (1 - ce t₀) + (2 / pk) * (4 * rk * δ + rkp * Real.sqrt (rk * δ)) := by
      field_simp [hpk_pos.ne']
    linarith
  -- Choose `δ > 0` small enough so `(2 / pk) * (4 * rk * δ + rkp * √(rk * δ)) < gap / 4`.
  set M_err : ℝ := (2 / pk) * (4 * rk + rkp * Real.sqrt rk) + 1
  have hM_err : 0 < M_err := by positivity
  set δ0 : ℝ := min (rk / 2) (min 1 ((gap / (4 * M_err)) ^ 2))
  have hδ0_pos : 0 < δ0 := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hδ0_lt : δ0 < rk := (min_le_left _ _).trans_lt (by linarith)
  have hδ0_le1 : δ0 ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ0_err : (2 / pk) * (4 * rk * δ0 + rkp * Real.sqrt (rk * δ0)) < gap / 4 := by
    have hsq_le : Real.sqrt δ0 ≤ gap / (4 * M_err) := by
      have h1 : δ0 ≤ (gap / (4 * M_err)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
      calc Real.sqrt δ0 ≤ Real.sqrt ((gap / (4 * M_err)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = gap / (4 * M_err) := Real.sqrt_sq (by positivity)
    have hδ_le_sqrt : δ0 ≤ Real.sqrt δ0 := by
      have h1 : δ0 ^ 2 ≤ δ0 := by nlinarith [hδ0_pos, hδ0_le1]
      calc δ0 = Real.sqrt (δ0 ^ 2) := (Real.sqrt_sq hδ0_pos.le).symm
        _ ≤ Real.sqrt δ0 := Real.sqrt_le_sqrt h1
    have hrt : Real.sqrt (rk * δ0) = Real.sqrt rk * Real.sqrt δ0 :=
      Real.sqrt_mul hrk_pos.le δ0
    rw [hrt]
    have h1 : (2 / pk) * (4 * rk * δ0 + rkp * (Real.sqrt rk * Real.sqrt δ0)) ≤
        (M_err - 1) * Real.sqrt δ0 := by
      dsimp [M_err]
      have hnn : 0 ≤ (2 / pk) * (4 * rk) := by positivity
      have hmul : (2 / pk) * (4 * rk) * δ0 ≤ (2 / pk) * (4 * rk) * Real.sqrt δ0 :=
        mul_le_mul_of_nonneg_left hδ_le_sqrt hnn
      linarith
    have h2 : (M_err - 1) * Real.sqrt δ0 < M_err * (gap / (4 * M_err)) := by
      have hrt_pos : 0 < Real.sqrt δ0 := Real.sqrt_pos.2 hδ0_pos
      have hlt : (M_err - 1) * Real.sqrt δ0 < M_err * Real.sqrt δ0 := by nlinarith
      exact hlt.trans_le (mul_le_mul_of_nonneg_left hsq_le hM_err.le)
    have h3 : M_err * (gap / (4 * M_err)) = gap / 4 := by field_simp [hM_err.ne']
    linarith
  -- Uniform continuity of `s ↦ derivQ s v - ce'(s)` near `t₀`, uniformly over `‖v‖ = 1`.
  let F_op : ℝ → ℋ →L[ℂ] ℋ := fun s =>
    (G.block (Z s) k)† * (G.block (Z s) k - G.block (opBracketC (opBracketC (Z s) ((Z s)†)) (Z s)) k)
  have hF_op_cont : ContinuousOn F_op (Set.Icc 0 T) := by
    have h1 : ContinuousOn (fun s => (G.block (Z s) k)†) (Set.Icc 0 T) :=
      ContinuousLinearMap.adjoint.continuous.comp_continuousOn (hblk_cont k)
    have h2 : ContinuousOn (fun s => opBracketC (opBracketC (Z s) ((Z s)†)) (Z s)) (Set.Icc 0 T) := by
      have hZa : ContinuousOn (fun s => (Z s)†) (Set.Icc 0 T) :=
        ContinuousLinearMap.adjoint.continuous.comp_continuousOn hZ_cont
      have hH : ContinuousOn (fun s => opBracketC (Z s) ((Z s)†)) (Set.Icc 0 T) :=
        (hZ_cont.mul hZa).sub (hZa.mul hZ_cont)
      exact (hH.mul hZ_cont).sub (hZ_cont.mul hH)
    have h3 : ContinuousOn (fun s => G.block (opBracketC (opBracketC (Z s) ((Z s)†)) (Z s)) k) (Set.Icc 0 T) := by
      unfold OrthoGrading.block; split_ifs
      · exact (continuousOn_const.mul h2).mul continuousOn_const
      · exact continuousOn_const
    exact h1.mul ((hblk_cont k).sub h3)
  have hce'_cont : ContinuousOn (fun s => (1 + ε) * (2 * odeBarrier C₀ s * (1 - odeBarrier C₀ s))) (Set.Icc 0 T) := by
    have hc_cont : ContinuousOn (odeBarrier C₀) (Set.Icc 0 T) :=
      fun s hs => (odeBarrier_properties hC₀_ge hs.1).1.continuousAt.continuousWithinAt
    exact continuousOn_const.mul ((continuousOn_const.mul hc_cont).mul (continuousOn_const.sub hc_cont))
  have hF_nhds := Metric.continuousWithinAt_iff.1 (hF_op_cont t₀ ht₀_Icc) (gap * pk / 8) (by positivity)
  have hce'_nhds := Metric.continuousWithinAt_iff.1 (hce'_cont t₀ ht₀_Icc) (gap / 4) (by positivity)
  obtain ⟨h1, hh1_pos, hh1⟩ := hF_nhds
  obtain ⟨h2, hh2_pos, hh2⟩ := hce'_nhds
  set h : ℝ := min (t₀ / 2) (min (h1 / 2) (h2 / 2))
  have hh_pos : 0 < h := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ht0_sub_h_nn : 0 ≤ t₀ - h := by
    have : h ≤ t₀ / 2 := min_le_left _ _; linarith
  -- Pick unit vector `v` with `‖A_k(t₀) v‖² / pk ≥ ce(t₀) - η` where `η < min (δ0 / pk) (gap * h / 4)`.
  set η : ℝ := min (δ0 / (2 * pk)) (gap * h / 8)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hηpk_lt : η * pk < rk := by
    have : η ≤ δ0 / (2 * pk) := min_le_left _ _
    have hle : η * pk ≤ δ0 / 2 := by
      calc η * pk ≤ (δ0 / (2 * pk)) * pk := mul_le_mul_of_nonneg_right this hpk_pos.le
        _ = δ0 / 2 := by field_simp [hpk_pos.ne']
    linarith
  obtain ⟨w, hw_le, hw_gt⟩ := (G.block (Z t₀) k).exists_lt_apply_of_lt_opNorm
    (show Real.sqrt (rk - η * pk) < ‖G.block (Z t₀) k‖ by
      rw [Real.sqrt_lt' (by
        have hpos : 0 < ‖G.block (Z t₀) k‖ ^ 2 := hrk_pos
        nlinarith [norm_nonneg (G.block (Z t₀) k)])]
      dsimp [rk]; linarith [mul_pos hη_pos hpk_pos])
  have hw_ne : w ≠ 0 := by
    intro h0; subst h0; simp at hw_gt
    exact not_lt_of_ge (Real.sqrt_nonneg _) hw_gt
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  set v : ℋ := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hv1 : ‖v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos,
      inv_mul_cancel₀ hw_pos.ne']
  have hv_near : rk - η * pk < ‖G.block (Z t₀) k v‖ ^ 2 := by
    have hv_ge : ‖G.block (Z t₀) k w‖ ≤ ‖G.block (Z t₀) k v‖ := by
      change ‖G.block (Z t₀) k w‖ ≤ ‖G.block (Z t₀) k (((‖w‖⁻¹ : ℝ) : ℂ) • w)‖
      rw [(G.block (Z t₀) k).map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos hw_pos]
      have hinv : 1 ≤ ‖w‖⁻¹ := (one_le_inv₀ hw_pos).2 hw_le.le
      nlinarith [norm_nonneg (G.block (Z t₀) k w)]
    have h1 : Real.sqrt (rk - η * pk) < ‖G.block (Z t₀) k v‖ := hw_gt.trans_le hv_ge
    have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by linarith)] at h2
  have hv_δ0 : rk - δ0 ≤ ‖G.block (Z t₀) k v‖ ^ 2 := by
    have : η ≤ δ0 / (2 * pk) := min_le_left _ _
    have hle : η * pk ≤ δ0 / 2 := by
      calc η * pk ≤ (δ0 / (2 * pk)) * pk := mul_le_mul_of_nonneg_right this hpk_pos.le
        _ = δ0 / 2 := by field_simp [hpk_pos.ne']
    linarith
  -- Apply MVT to `ψ(s) := ‖A_k(s) v‖² / pk - ce(s)` on `[t₀ - h, t₀]`.
  let ψ : ℝ → ℝ := fun s => ‖G.block (Z s) k v‖ ^ 2 / pk - ce s
  have hψ_deriv : ∀ s ∈ Set.Icc (t₀ - h) t₀,
      HasDerivWithinAt ψ (derivQ s v - (1 + ε) * (2 * odeBarrier C₀ s * (1 - odeBarrier C₀ s)))
        (Set.Icc (t₀ - h) t₀) s := fun s hs => by
    have hsT : s ∈ Set.Icc 0 T := ⟨ht0_sub_h_nn.trans hs.1, hs.2.trans ht₀_Icc.2⟩
    have h1 := (hQ_deriv v s hsT).mono (Set.Icc_subset_Icc ht0_sub_h_nn ht₀_Icc.2)
    have h2 : HasDerivWithinAt ce ((1 + ε) * (2 * odeBarrier C₀ s * (1 - odeBarrier C₀ s)))
        (Set.Icc (t₀ - h) t₀) s := (hce_deriv s hsT.1).hasDerivWithinAt
    exact h1.sub h2
  have hψ_le : ∀ s ∈ Set.Icc (t₀ - h) t₀,
      derivQ s v - (1 + ε) * (2 * odeBarrier C₀ s * (1 - odeBarrier C₀ s)) ≤ -(gap / 4) := by
    intro s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨ht0_sub_h_nn.trans hs.1, hs.2.trans ht₀_Icc.2⟩
    have hdist : dist s t₀ ≤ h := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hs.2)]; linarith [hs.1]
    have hF_close : ‖F_op s - F_op t₀‖ < gap * pk / 8 := by
      have hh1_lt : dist s t₀ < h1 := hdist.trans_lt ((min_le_right _ _).trans_lt
        ((min_le_left _ _).trans_lt (by linarith)))
      have := hh1 hsT hh1_lt
      rwa [dist_eq_norm] at this
    have hce'_close : |(1 + ε) * (2 * odeBarrier C₀ s * (1 - odeBarrier C₀ s)) -
        (1 + ε) * (2 * c0 * (1 - c0))| < gap / 4 := by
      have hh2_lt : dist s t₀ < h2 := hdist.trans_lt ((min_le_right _ _).trans_lt
        ((min_le_right _ _).trans_lt (by linarith)))
      have := hh2 hsT hh2_lt
      rwa [Real.dist_eq] at this
    have hdQ_close : |derivQ s v - derivQ t₀ v| < gap / 4 := by
      have hEq : derivQ s v - derivQ t₀ v = (2 / pk) * RCLike.re ⟪(F_op s - F_op t₀) v, v⟫_ℂ := by
        have hF_eval : ∀ r_t : ℝ,
            RCLike.re ⟪F_op r_t v, v⟫_ℂ =
              RCLike.re ⟪G.block (Z r_t) k v -
                G.block (opBracketC (opBracketC (Z r_t) ((Z r_t)†)) (Z r_t)) k v, G.block (Z r_t) k v⟫_ℂ :=
          fun r_t => by
            dsimp [F_op]
            rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left, sub_apply]
        rw [sub_apply, inner_sub_left, map_sub, hF_eval s, hF_eval t₀]
        dsimp [derivQ]
        ring
      rw [hEq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / pk)]
      have hre_le : |RCLike.re ⟪(F_op s - F_op t₀) v, v⟫_ℂ| ≤ ‖F_op s - F_op t₀‖ := by
        calc |RCLike.re ⟪(F_op s - F_op t₀) v, v⟫_ℂ| ≤ ‖⟪(F_op s - F_op t₀) v, v⟫_ℂ‖ := RCLike.abs_re_le_norm _
          _ ≤ ‖(F_op s - F_op t₀) v‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (‖F_op s - F_op t₀‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right ((F_op s - F_op t₀).le_opNorm v) (norm_nonneg v)
          _ = ‖F_op s - F_op t₀‖ := by rw [hv1]; ring
      calc (2 / pk) * |RCLike.re ⟪(F_op s - F_op t₀) v, v⟫_ℂ|
          ≤ (2 / pk) * ‖F_op s - F_op t₀‖ := mul_le_mul_of_nonneg_left hre_le (by positivity)
        _ < (2 / pk) * (gap * pk / 8) := mul_lt_mul_of_pos_left hF_close (by positivity)
        _ = gap / 4 := by field_simp [hpk_pos.ne']; ring
    have hdQ_t₀ := hderiv_at_t₀ δ0 hδ0_pos hδ0_lt v hv1 hv_δ0
    linarith [abs_lt.1 hdQ_close, abs_lt.1 hce'_close, hgap_eq, hδ0_err]
  -- Mean value theorem on `[t₀ - h, t₀]` gives `ψ t₀ - ψ (t₀ - h) ≤ -(gap / 4) * h`.
  have hmvt : ψ t₀ - ψ (t₀ - h) ≤ -(gap / 4) * h := by
    have hcont_ψ : ContinuousOn ψ (Set.Icc (t₀ - h) t₀) :=
      fun s hs => (hψ_deriv s hs).continuousWithinAt
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope ψ
      (fun s => derivQ s v - (1 + ε) * (2 * odeBarrier C₀ s * (1 - odeBarrier C₀ s)))
      (by linarith : t₀ - h < t₀) hcont_ψ
      (fun s hs => (hψ_deriv s (Set.Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    have hsub : t₀ - (t₀ - h) = h := by ring
    rw [hsub, eq_div_iff hh_pos.ne'] at hce
    have hle := hψ_le c (Set.Ioo_subset_Icc_self hc)
    nlinarith
  -- Yet `ψ t₀ > -η ≥ -(gap * h / 8)`, forcing `ψ (t₀ - h) > 0`, contradicting minimality of `t₀`!
  have hψ_t₀ : -η < ψ t₀ := by
    dsimp [ψ]
    have hdiv : (rk - η * pk) / pk < ‖G.block (Z t₀) k v‖ ^ 2 / pk :=
      div_lt_div_of_pos_right hv_near hpk_pos
    have h1 : (rk - η * pk) / pk = ce t₀ - η := by
      rw [hrk_eq]; field_simp [hpk_pos.ne']
    linarith
  have hη_le : η ≤ gap * h / 8 := min_le_right _ _
  have hψ_pos : 0 < ψ (t₀ - h) := by nlinarith
  have hmem_S : t₀ - h ∈ S := by
    refine ⟨⟨ht0_sub_h_nn, by linarith [ht₀_Icc.2]⟩, k, hk1, hkr, ?_⟩
    have hnorm_v : ‖G.block (Z (t₀ - h)) k v‖ ^ 2 ≤ ‖G.block (Z (t₀ - h)) k‖ ^ 2 := by
      have h1 := (G.block (Z (t₀ - h)) k).le_opNorm v
      rw [hv1, mul_one] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    dsimp [ψ] at hψ_pos
    have h2 : ce (t₀ - h) * pk < ‖G.block (Z (t₀ - h)) k v‖ ^ 2 := by
      rwa [sub_pos, lt_div_iff₀ hpk_pos] at hψ_pos
    linarith
  exact not_lt_of_ge (csInf_le hS_bdd hmem_S) (by linarith : t₀ - h < t₀)

private theorem hasDerivWithinAt_of_integral_eq
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {b : ℝ} (hb : 0 ≤ b) {γ g : ℝ → E} {z₀ : E}
    (hg : ContinuousOn g (Set.Icc 0 b))
    (hint : ∀ t ∈ Set.Icc (0 : ℝ) b, γ t = z₀ + ∫ s in (0 : ℝ)..t, g s) :
    ∀ t ∈ Set.Icc (0 : ℝ) b, HasDerivWithinAt γ (g t) (Set.Icc 0 b) t := by
  let clb : ℝ → ℝ := fun s => max 0 (min s b)
  have hclb_cont : Continuous clb := continuous_const.max (continuous_id.min continuous_const)
  have hclb_mem : ∀ s : ℝ, clb s ∈ Set.Icc (0 : ℝ) b := fun s =>
    ⟨le_max_left _ _, max_le hb (min_le_right _ _)⟩
  have hclb_id : ∀ s ∈ Set.Icc (0 : ℝ) b, clb s = s := fun s hs => by
    dsimp [clb]; rw [min_eq_left hs.2, max_eq_right hs.1]
  have hg_cl : Continuous (fun s => g (clb s)) := hg.comp_continuous hclb_cont hclb_mem
  intro t ht
  have hd : HasDerivAt (fun r_t : ℝ => z₀ + ∫ s in (0 : ℝ)..r_t, g (clb s)) (g (clb t)) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hg_cl.intervalIntegrable 0 t)
      (hg_cl.stronglyMeasurableAtFilter _ _) hg_cl.continuousAt
    exact h1.const_add z₀
  rw [hclb_id t ht] at hd
  exact hd.hasDerivWithinAt.congr
    (fun s hs => by
      rw [hint s hs]; congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hs.1] at hu
      rw [hclb_id u ⟨hu.1, hu.2.trans hs.2⟩])
    (by
      rw [hint t ht]; congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ht.1] at hu
      rw [hclb_id u ⟨hu.1, hu.2.trans ht.2⟩])

set_option maxHeartbeats 800000 in
/-- **Theorem B3(1) (Global graded Lie gradient flow):**
Given any closed real subspace `W ⊆ B(ℋ)` closed under `Z ↦ [[Z, Z†], Z]` (e.g., `k_C`),
a finite orthogonal grading `G` of length `r ≥ 1`, and a nonzero `+1`-superdiagonal initial
operator `Z₀ ∈ W`, there exists a global `C^1` solution `Z : ℝ → ℋ →L[ℂ] ℋ` on `[0, ∞)`
inside `W` with `Z 0 = Z₀`, `G.IsSuperdiag (Z t)`, `Z t ≠ 0`,
`HasDerivWithinAt Z (Z t - [[Z t, Z t†], Z t]) [0, ∞) t`, and
`‖G.block (Z t) k‖² ≤ odeBarrier C₀ t * parabolaWeight k r` (`1 < C₀`, `odeBarrier C₀ t → 1`). -/
theorem graded_lie_flow_global {r : ℕ} (hr : 1 ≤ r) (G : OrthoGrading ℋ r)
    {W : Submodule ℝ (ℋ →L[ℂ] ℋ)} (hW_closed : IsClosed (W : Set (ℋ →L[ℂ] ℋ)))
    (hW_br : ∀ Z ∈ W, opBracketC (opBracketC Z (Z†)) Z ∈ W)
    {Z₀ : ℋ →L[ℂ] ℋ} (hZ₀_W : Z₀ ∈ W) (hZ₀_sd : G.IsSuperdiag Z₀) (hZ₀_ne : Z₀ ≠ 0) :
    ∃ (Z : ℝ → ℋ →L[ℂ] ℋ) (C₀ : ℝ),
      1 < C₀ ∧
      Z 0 = Z₀ ∧
      (∀ t ≥ (0 : ℝ), Z t ∈ W) ∧
      (∀ t ≥ (0 : ℝ), G.IsSuperdiag (Z t)) ∧
      (∀ t ≥ (0 : ℝ), Z t ≠ 0) ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt Z (Z t - opBracketC (opBracketC (Z t) ((Z t)†)) (Z t)) (Set.Ici 0) t) ∧
      (∀ t ≥ (0 : ℝ), ∀ k : ℕ, 1 ≤ k → k ≤ r →
        ‖G.block (Z t) k‖ ^ 2 ≤ odeBarrier C₀ t * parabolaWeight k r) := by
  -- Work inside the closed Banach subspace `Wsd := W ∩ {Z | G.IsSuperdiag Z}`.
  let Wsd : Submodule ℝ (ℋ →L[ℂ] ℋ) :=
    { carrier := {Z | Z ∈ W ∧ G.IsSuperdiag Z}
      zero_mem' := ⟨W.zero_mem, fun i j _ => by simp⟩
      add_mem' := fun {a b} ha hb => ⟨W.add_mem ha.1 hb.1, fun i j hij => by
        rw [mul_add, add_mul, ha.2 i j hij, hb.2 i j hij, add_zero]⟩
      smul_mem' := fun c {a} ha => ⟨W.smul_mem c ha.1, fun i j hij => by
        change G.proj i * ((c : ℂ) • a) * G.proj j = 0
        rw [mul_smul_comm, smul_mul_assoc, ha.2 i j hij, smul_zero]⟩ }
  have hWsd_closed : IsClosed (Wsd : Set (ℋ →L[ℂ] ℋ)) := by
    have hsd_closed : IsClosed {Z : ℋ →L[ℂ] ℋ | G.IsSuperdiag Z} := by
      have hEq : {Z : ℋ →L[ℂ] ℋ | G.IsSuperdiag Z} =
          ⋂ (i : Fin (r + 1)) (j : Fin (r + 1)) (_ : j.1 ≠ i.1 + 1),
            (fun Z : ℋ →L[ℂ] ℋ => G.proj i * Z * G.proj j) ⁻¹' {0} := by
        ext Z; simp [OrthoGrading.IsSuperdiag]
      rw [hEq]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_singleton.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    exact hW_closed.inter hsd_closed
  have : CompleteSpace Wsd := hWsd_closed.completeSpace_coe
  let f : Wsd → Wsd := fun Z =>
    ⟨Z.1 - opBracketC (opBracketC Z.1 (Z.1†)) Z.1,
      W.sub_mem Z.2.1 (hW_br Z.1 Z.2.1),
      fun i j hij => by
        rw [mul_sub, sub_mul, Z.2.2 i j hij, G.double_bracket_isSuperdiag Z.2.2 i j hij, sub_self]⟩
  -- Pick `C₀ > 1` dominating initial block norms.
  set C₀ : ℝ := 2 * ‖Z₀‖ ^ 2 + 2
  have hC₀_gt1 : 1 < C₀ := by dsimp [C₀]; nlinarith [sq_nonneg ‖Z₀‖]
  have hinit : ∀ k : ℕ, 1 ≤ k → k ≤ r → ‖G.block Z₀ k‖ ^ 2 ≤ C₀ * parabolaWeight k r := by
    intro k hk1 hkr
    have hp_ge : (1 / 2 : ℝ) ≤ parabolaWeight k r := by
      unfold parabolaWeight
      have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have h2 : (1 : ℝ) ≤ (r : ℝ) + 1 - (k : ℝ) := by
        have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.2 hkr; linarith
      nlinarith
    have hblk : ‖G.block Z₀ k‖ ^ 2 ≤ ‖Z₀‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (G.block_norm_le Z₀ k) 2
    dsimp [C₀]; nlinarith
  -- Uniform global norm bound `R_box` inside the attractor box.
  set R_box : ℝ := (r : ℝ) * Real.sqrt (C₀ * (((r : ℝ) + 1) ^ 2)) + 1
  have hR_box_pos : 0 < R_box := by positivity
  have hnorm_of_box : ∀ Z : ℋ →L[ℂ] ℋ, G.IsSuperdiag Z →
      (∀ k : ℕ, 1 ≤ k → k ≤ r → ‖G.block Z k‖ ^ 2 ≤ C₀ * parabolaWeight k r) →
      ‖Z‖ ≤ R_box := fun Z hZ hbox => by
    refine (G.norm_le_sum_blocks hZ).trans ?_
    have hterm : ∀ k : Fin r, ‖G.block Z (k.1 + 1)‖ ≤ Real.sqrt (C₀ * (((r : ℝ) + 1) ^ 2)) := fun k => by
      have hb := hbox (k.1 + 1) (by omega) (by omega)
      have hp_le : parabolaWeight (k.1 + 1) r ≤ ((r : ℝ) + 1) ^ 2 := by
        unfold parabolaWeight
        have h1 : ((k.1 + 1 : ℕ) : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : k.1 + 1 ≤ r + 1)
        have h2 : (r : ℝ) + 1 - ((k.1 + 1 : ℕ) : ℝ) ≤ (r : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) (k.1 + 1)]
        have h1nn : (0 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have h2nn : (0 : ℝ) ≤ (r : ℝ) + 1 - ((k.1 + 1 : ℕ) : ℝ) := by linarith
        nlinarith
      have hsq : ‖G.block Z (k.1 + 1)‖ ^ 2 ≤ C₀ * (((r : ℝ) + 1) ^ 2) :=
        hb.trans (mul_le_mul_of_nonneg_left hp_le (by linarith))
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    calc ∑ k : Fin r, ‖G.block Z (k.1 + 1)‖
        ≤ ∑ _k : Fin r, Real.sqrt (C₀ * (((r : ℝ) + 1) ^ 2)) := Finset.sum_le_sum fun k _ => hterm k
      _ = (r : ℝ) * Real.sqrt (C₀ * (((r : ℝ) + 1) ^ 2)) := by simp
      _ ≤ R_box := by dsimp [R_box]; linarith
  -- Uniform Lipschitz and growth bounds for `f` on the ball of radius `2 * R_box`.
  set R_loc : ℝ := 2 * R_box
  set M_loc : ℝ := R_loc + 4 * R_loc ^ 3
  set L_loc : ℝ := 1 + 12 * R_loc ^ 2
  have hM_loc : 0 ≤ M_loc := by positivity
  have hL_loc : 0 ≤ L_loc := by positivity
  have hf_bdd : ∀ X : Wsd, ‖X‖ ≤ R_loc → ‖f X‖ ≤ M_loc := fun X hX => by
    change ‖X.1 - opBracketC (opBracketC X.1 (X.1†)) X.1‖ ≤ M_loc
    have hXa : ‖X.1†‖ = ‖X.1‖ := ContinuousLinearMap.adjoint.norm_map X.1
    have hbr1 : ‖opBracketC X.1 (X.1†)‖ ≤ 2 * ‖X.1‖ ^ 2 := by
      unfold opBracketC
      calc ‖X.1 * X.1† - X.1† * X.1‖ ≤ ‖X.1 * X.1†‖ + ‖X.1† * X.1‖ := norm_sub_le _ _
        _ ≤ ‖X.1‖ * ‖X.1†‖ + ‖X.1†‖ * ‖X.1‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖X.1‖ ^ 2 := by rw [hXa]; ring
    have hbr2 : ‖opBracketC (opBracketC X.1 (X.1†)) X.1‖ ≤ 4 * ‖X.1‖ ^ 3 := by
      unfold opBracketC
      calc ‖opBracketC X.1 (X.1†) * X.1 - X.1 * opBracketC X.1 (X.1†)‖
          ≤ ‖opBracketC X.1 (X.1†) * X.1‖ + ‖X.1 * opBracketC X.1 (X.1†)‖ := norm_sub_le _ _
        _ ≤ ‖opBracketC X.1 (X.1†)‖ * ‖X.1‖ + ‖X.1‖ * ‖opBracketC X.1 (X.1†)‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ (2 * ‖X.1‖ ^ 2) * ‖X.1‖ + ‖X.1‖ * (2 * ‖X.1‖ ^ 2) := by
            have := mul_le_mul_of_nonneg_right hbr1 (norm_nonneg X.1)
            have := mul_le_mul_of_nonneg_left hbr1 (norm_nonneg X.1)
            linarith
        _ = 4 * ‖X.1‖ ^ 3 := by ring
    have hX1 : ‖X.1‖ ≤ R_loc := hX
    have hpow : ‖X.1‖ ^ 3 ≤ R_loc ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hX1 3
    calc ‖X.1 - opBracketC (opBracketC X.1 (X.1†)) X.1‖
        ≤ ‖X.1‖ + ‖opBracketC (opBracketC X.1 (X.1†)) X.1‖ := norm_sub_le _ _
      _ ≤ R_loc + 4 * R_loc ^ 3 := by linarith
  have hf_lip : ∀ X Y : Wsd, ‖X‖ ≤ R_loc → ‖Y‖ ≤ R_loc → ‖f X - f Y‖ ≤ L_loc * ‖X - Y‖ := by
    intro X Y hX hY
    change ‖(X.1 - opBracketC (opBracketC X.1 (X.1†)) X.1) - (Y.1 - opBracketC (opBracketC Y.1 (Y.1†)) Y.1)‖ ≤
      L_loc * ‖X.1 - Y.1‖
    have hX1 : ‖X.1‖ ≤ R_loc := hX
    have hY1 : ‖Y.1‖ ≤ R_loc := hY
    have hXa : ‖X.1†‖ = ‖X.1‖ := ContinuousLinearMap.adjoint.norm_map X.1
    have hYa : ‖Y.1†‖ = ‖Y.1‖ := ContinuousLinearMap.adjoint.norm_map Y.1
    have hXYa : ‖X.1† - Y.1†‖ = ‖X.1 - Y.1‖ := by
      rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
    -- Bound `‖A * B - C * D‖ ≤ ‖A‖ * ‖B - D‖ + ‖A - C‖ * ‖D‖`.
    have hmul_lip : ∀ A B C D : ℋ →L[ℂ] ℋ,
        ‖A * B - C * D‖ ≤ ‖A‖ * ‖B - D‖ + ‖A - C‖ * ‖D‖ := fun A B C D => by
      have h : A * B - C * D = A * (B - D) + (A - C) * D := by noncomm_ring
      rw [h]
      exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    have hH_lip : ‖opBracketC X.1 (X.1†) - opBracketC Y.1 (Y.1†)‖ ≤ 4 * R_loc * ‖X.1 - Y.1‖ := by
      have h : opBracketC X.1 (X.1†) - opBracketC Y.1 (Y.1†) =
          (X.1 * X.1† - Y.1 * Y.1†) - (X.1† * X.1 - Y.1† * Y.1) := by simp only [opBracketC]; abel
      rw [h]
      have h1 := hmul_lip X.1 (X.1†) Y.1 (Y.1†)
      have h2 := hmul_lip (X.1†) X.1 (Y.1†) Y.1
      rw [hYa, hXYa] at h1
      rw [hXa, hXYa] at h2
      calc _ ≤ ‖X.1 * X.1† - Y.1 * Y.1†‖ + ‖X.1† * X.1 - Y.1† * Y.1‖ := norm_sub_le _ _
        _ ≤ (‖X.1‖ * ‖X.1 - Y.1‖ + ‖X.1 - Y.1‖ * ‖Y.1‖) +
            (‖X.1‖ * ‖X.1 - Y.1‖ + ‖X.1 - Y.1‖ * ‖Y.1‖) := add_le_add h1 h2
        _ ≤ 4 * R_loc * ‖X.1 - Y.1‖ := by nlinarith [norm_nonneg (X.1 - Y.1)]
    have hH_bnd : ‖opBracketC Y.1 (Y.1†)‖ ≤ 2 * R_loc ^ 2 := by
      unfold opBracketC
      calc ‖Y.1 * Y.1† - Y.1† * Y.1‖ ≤ ‖Y.1‖ * ‖Y.1†‖ + ‖Y.1†‖ * ‖Y.1‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ = 2 * ‖Y.1‖ ^ 2 := by rw [hYa]; ring
        _ ≤ 2 * R_loc ^ 2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg Y.1) hY1 2]
    have hbr_lip : ‖opBracketC (opBracketC X.1 (X.1†)) X.1 - opBracketC (opBracketC Y.1 (Y.1†)) Y.1‖ ≤
        12 * R_loc ^ 2 * ‖X.1 - Y.1‖ := by
      set HX := opBracketC X.1 (X.1†)
      set HY := opBracketC Y.1 (Y.1†)
      have h : opBracketC HX X.1 - opBracketC HY Y.1 =
          (HX * X.1 - HY * Y.1) - (X.1 * HX - Y.1 * HY) := by simp only [opBracketC]; abel
      rw [h]
      have h1 := hmul_lip X.1 HX Y.1 HY
      have h2 := hmul_lip HX X.1 HY Y.1
      have hHX_bnd : ‖HX‖ ≤ 2 * R_loc ^ 2 := by
        dsimp [HX, opBracketC]
        calc ‖X.1 * X.1† - X.1† * X.1‖ ≤ ‖X.1‖ * ‖X.1†‖ + ‖X.1†‖ * ‖X.1‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          _ = 2 * ‖X.1‖ ^ 2 := by rw [hXa]; ring
          _ ≤ 2 * R_loc ^ 2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg X.1) hX1 2]
      calc _ ≤ ‖HX * X.1 - HY * Y.1‖ + ‖X.1 * HX - Y.1 * HY‖ := norm_sub_le _ _
        _ ≤ (‖HX‖ * ‖X.1 - Y.1‖ + ‖HX - HY‖ * ‖Y.1‖) +
            (‖X.1‖ * ‖HX - HY‖ + ‖X.1 - Y.1‖ * ‖HY‖) := add_le_add h2 h1
        _ ≤ (2 * R_loc ^ 2 * ‖X.1 - Y.1‖ + (4 * R_loc * ‖X.1 - Y.1‖) * R_loc) +
            (R_loc * (4 * R_loc * ‖X.1 - Y.1‖) + ‖X.1 - Y.1‖ * (2 * R_loc ^ 2)) := by
              nlinarith [hHX_bnd, hH_bnd, hH_lip, hX1, hY1, norm_nonneg (X.1 - Y.1), norm_nonneg (HX - HY)]
        _ = 12 * R_loc ^ 2 * ‖X.1 - Y.1‖ := by ring
    have hrew : (X.1 - opBracketC (opBracketC X.1 (X.1†)) X.1) - (Y.1 - opBracketC (opBracketC Y.1 (Y.1†)) Y.1) =
        (X.1 - Y.1) - (opBracketC (opBracketC X.1 (X.1†)) X.1 - opBracketC (opBracketC Y.1 (Y.1†)) Y.1) := by abel
    rw [hrew]
    calc _ ≤ ‖X.1 - Y.1‖ + ‖opBracketC (opBracketC X.1 (X.1†)) X.1 - opBracketC (opBracketC Y.1 (Y.1†)) Y.1‖ :=
          norm_sub_le _ _
      _ ≤ ‖X.1 - Y.1‖ + 12 * R_loc ^ 2 * ‖X.1 - Y.1‖ := add_le_add le_rfl hbr_lip
      _ = L_loc * ‖X.1 - Y.1‖ := by dsimp [L_loc]; ring
  -- Fixed global step size `τ > 0` for all initial states in `‖X‖ ≤ R_box`.
  set τ : ℝ := min (R_box / (M_loc + 1)) (1 / (2 * (L_loc + 1)))
  have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
  have hτM : τ * M_loc ≤ R_box := by
    have h1 : τ ≤ R_box / (M_loc + 1) := min_le_left _ _
    have h2 : τ * (M_loc + 1) ≤ R_box := (le_div_iff₀ (by positivity)).1 h1
    nlinarith
  have hτL : τ * L_loc < 1 := by
    have h1 : τ ≤ 1 / (2 * (L_loc + 1)) := min_le_right _ _
    have h2 : τ * (2 * (L_loc + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 h1
    nlinarith
  -- Construct a coherent tower of solutions `tower n` on `[0, n * τ]` via `Nat.rec` so
  -- `tower (n + 1)` extends `tower n` identically on `t ≤ n * τ`.
  let Z₀s : Wsd := ⟨Z₀, hZ₀_W, hZ₀_sd⟩
  have hstep_ext : ∀ (n : ℕ) (γ₁ : ℝ → Wsd),
      ContinuousOn γ₁ (Set.Icc 0 ((n : ℝ) * τ)) →
      γ₁ 0 = Z₀s →
      (∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * τ), γ₁ t = Z₀s + ∫ s in (0 : ℝ)..t, f (γ₁ s)) →
      (∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * τ),
        HasDerivWithinAt (fun s => (γ₁ s).1)
          ((γ₁ t).1 - opBracketC (opBracketC (γ₁ t).1 ((γ₁ t).1†)) (γ₁ t).1)
          (Set.Icc 0 ((n : ℝ) * τ)) t) →
      ‖γ₁ ((n : ℝ) * τ)‖ ≤ R_box →
      ∃ γ₂ : ℝ → Wsd,
        (∀ t ≤ (n : ℝ) * τ, γ₂ t = γ₁ t) ∧
        ContinuousOn γ₂ (Set.Icc 0 (((n + 1 : ℕ) : ℝ) * τ)) ∧
        γ₂ 0 = Z₀s ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * τ), γ₂ t = Z₀s + ∫ s in (0 : ℝ)..t, f (γ₂ s)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * τ),
          HasDerivWithinAt (fun s => (γ₂ s).1)
            ((γ₂ t).1 - opBracketC (opBracketC (γ₂ t).1 ((γ₂ t).1†)) (γ₂ t).1)
            (Set.Icc 0 (((n + 1 : ℕ) : ℝ) * τ)) t) ∧
        ‖γ₂ (((n + 1 : ℕ) : ℝ) * τ)‖ ≤ R_box := by
    intro n γ₁ hγ₁c hγ₁0 hγ₁int hγ₁d hγ₁end
    -- Identical construction to `succ` case above, noting `γ t = γ₁ t` for `t ≤ a` by definition!
    set a : ℝ := (n : ℝ) * τ
    set b : ℝ := ((n + 1 : ℕ) : ℝ) * τ
    have ha_nn : 0 ≤ a := mul_nonneg (Nat.cast_nonneg n) hτ_pos.le
    have hab : a < b := by dsimp [a, b]; push_cast; nlinarith
    have hba : b - a = τ := by dsimp [a, b]; push_cast; ring
    obtain ⟨δγ, hδc, hδ0, hδball, hδint, _⟩ :=
      exists_local_ode_of_lipschitz (f := f) (x₀ := γ₁ a) (R := R_box) (M := M_loc) (L := L_loc)
        (τ := τ) hR_box_pos.le hM_loc hL_loc hτ_pos hτM hτL
        (fun x hx => hf_bdd x (by
          rw [Metric.mem_closedBall, dist_eq_norm] at hx
          calc ‖x‖ = ‖(x - γ₁ a) + γ₁ a‖ := by congr 1; abel
            _ ≤ ‖x - γ₁ a‖ + ‖γ₁ a‖ := norm_add_le _ _
            _ ≤ R_box + R_box := add_le_add hx hγ₁end
            _ = R_loc := by dsimp [R_loc]; ring))
        (fun x hx y hy => hf_lip x y
          (by rw [Metric.mem_closedBall, dist_eq_norm] at hx
              calc ‖x‖ = ‖(x - γ₁ a) + γ₁ a‖ := by congr 1; abel
                _ ≤ ‖x - γ₁ a‖ + ‖γ₁ a‖ := norm_add_le _ _
                _ ≤ R_box + R_box := add_le_add hx hγ₁end
                _ = R_loc := by dsimp [R_loc]; ring)
          (by rw [Metric.mem_closedBall, dist_eq_norm] at hy
              calc ‖y‖ = ‖(y - γ₁ a) + γ₁ a‖ := by congr 1; abel
                _ ≤ ‖y - γ₁ a‖ + ‖γ₁ a‖ := norm_add_le _ _
                _ ≤ R_box + R_box := add_le_add hy hγ₁end
                _ = R_loc := by dsimp [R_loc]; ring))
    let γ : ℝ → Wsd := fun t => if t ≤ a then γ₁ t else δγ (t - a)
    have hγ_cont : ContinuousOn γ (Set.Icc 0 b) := by
      have hEq : Set.Icc (0 : ℝ) b = Set.Icc 0 a ∪ Set.Icc a b :=
        (Set.Icc_union_Icc_eq_Icc ha_nn hab.le).symm
      rw [hEq]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact hγ₁c.congr fun t ht => ite_eq_left ht.2
      · have hsh : ContinuousOn (fun t : ℝ => δγ (t - a)) (Set.Icc a b) :=
          hδc.comp (continuous_id.sub continuous_const).continuousOn fun t ht =>
            ⟨sub_nonneg.2 ht.1, by linarith [ht.2, hba]⟩
        refine hsh.congr fun t ht => ?_
        by_cases hta : t ≤ a
        · have hteq : t = a := le_antisymm hta ht.1; subst hteq; simp [γ, hδ0]
        · simp [γ, hta]
    have hf_cont : Continuous f := by
      have hc1 : Continuous (fun X : Wsd => X.1) := continuous_subtype_val
      have hc2 : Continuous (fun X : Wsd => X.1†) := ContinuousLinearMap.adjoint.continuous.comp hc1
      have hH : Continuous (fun X : Wsd => opBracketC X.1 (X.1†)) := (hc1.mul hc2).sub (hc2.mul hc1)
      exact Continuous.subtype_mk (hc1.sub ((hH.mul hc1).sub (hc1.mul hH))) _
    have hγ_int : ∀ t ∈ Set.Icc (0 : ℝ) b, γ t = Z₀s + ∫ s in (0 : ℝ)..t, f (γ s) := by
      intro t ht
      by_cases hta : t ≤ a
      · simp only [γ, ite_eq_left hta]
        rw [hγ₁int t ⟨ht.1, hta⟩]; congr 1
        exact intervalIntegral.integral_congr fun s hs => by
          rw [Set.uIcc_of_le ht.1] at hs; simp [hs.2.trans hta]
      · push Not at hta
        simp only [γ, ite_eq_right (not_le.2 hta)]
        have hsub_mem : t - a ∈ Set.Icc (0 : ℝ) τ := ⟨sub_nonneg.2 hta.le, by linarith [ht.2, hba]⟩
        rw [hδint (t - a) hsub_mem, hγ₁int a ⟨ha_nn, le_rfl⟩, add_assoc]
        congr 1
        have hI1 : ∫ s in (0 : ℝ)..a, f (γ₁ s) = ∫ s in (0 : ℝ)..a, f (γ s) :=
          intervalIntegral.integral_congr fun s hs => by
            rw [Set.uIcc_of_le ha_nn] at hs; simp [γ, hs.2]
        have hI2 : ∫ s in (0 : ℝ)..(t - a), f (δγ s) = ∫ s in a..t, f (γ s) := by
          have hcomp := intervalIntegral.integral_comp_sub_right (fun s => f (δγ s)) a (a := a) (b := t)
          simp only [sub_self] at hcomp
          rw [← hcomp]
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ s : ℝ ∂volume, s ≠ a := by rw [ae_iff]; simp
          filter_upwards [hne] with s hs hsmem
          rw [Set.uIoc_of_le hta.le] at hsmem
          simp [γ, not_le.2 hsmem.1]
        refine (congrArg₂ (· + ·) hI1 hI2).trans ?_
        have hfγ : ContinuousOn (fun s => f (γ s)) (Set.Icc 0 b) := hf_cont.comp_continuousOn hγ_cont
        exact intervalIntegral.integral_add_adjacent_intervals
          ((hfγ.mono (Set.Icc_subset_Icc le_rfl hab.le)).intervalIntegrable_of_Icc ha_nn)
          ((hfγ.mono (Set.Icc_subset_Icc ha_nn ht.2)).intervalIntegrable_of_Icc hta.le)
    have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) b,
        HasDerivWithinAt (fun s => (γ s).1)
          ((γ t).1 - opBracketC (opBracketC (γ t).1 ((γ t).1†)) (γ t).1) (Set.Icc 0 b) t := by
      have hfg : ContinuousOn (fun s => f (γ s)) (Set.Icc 0 b) := hf_cont.comp_continuousOn hγ_cont
      have hd_w := hasDerivWithinAt_of_integral_eq (ha_nn.trans hab.le) hfg hγ_int
      intro t ht
      have hd := (Wsd.subtypeL : Wsd →L[ℝ] (ℋ →L[ℂ] ℋ)).hasFDerivAt.comp_hasDerivWithinAt t (hd_w t ht)
      exact hd
    have hγ_0 : γ 0 = Z₀s := by simp [γ, ha_nn, hγ₁0]
    have hbar := graded_lie_flow_barrier hr G (ha_nn.trans hab.le)
      (fun t _ => (γ t).2.2) hγ_deriv hC₀_gt1
      (fun k hk1 hkr => by rw [hγ_0]; exact hinit k hk1 hkr)
    have hγ_end : ‖γ b‖ ≤ R_box :=
      hnorm_of_box (γ b).1 (γ b).2.2 fun k hk1 hkr =>
        (hbar b ⟨ha_nn.trans hab.le, le_rfl⟩ k hk1 hkr).trans
          (mul_le_mul_of_nonneg_right (odeBarrier_properties hC₀_gt1 (ha_nn.trans hab.le)).2.2
            (by
              unfold parabolaWeight
              have h1 : (0 : ℝ) ≤ (r : ℝ) + 1 - (k : ℝ) := by
                have : (k : ℝ) ≤ r := Nat.cast_le.2 hkr; linarith
              positivity))
    exact ⟨γ, fun t ht => ite_eq_left ht, hγ_cont, hγ_0, hγ_int, hγ_deriv, hγ_end⟩
  -- Build coherent tower `tower : (n : ℕ) → { γ : ℝ → Wsd // ... }` via `Nat.rec`.
  let P_state (n : ℕ) :=
    { γ : ℝ → Wsd //
      ContinuousOn γ (Set.Icc 0 ((n : ℝ) * τ)) ∧
      γ 0 = Z₀s ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * τ), γ t = Z₀s + ∫ s in (0 : ℝ)..t, f (γ s)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * τ),
        HasDerivWithinAt (fun s => (γ s).1)
          ((γ t).1 - opBracketC (opBracketC (γ t).1 ((γ t).1†)) (γ t).1)
          (Set.Icc 0 ((n : ℝ) * τ)) t) ∧
      ‖γ ((n : ℝ) * τ)‖ ≤ R_box }
  let base_state : P_state 0 :=
    ⟨fun _ => Z₀s, continuousOn_const, rfl,
      fun t ht => by
        simp only [Nat.cast_zero, zero_mul, Set.mem_Icc] at ht
        have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; simp,
      fun t ht => by
        simp only [Nat.cast_zero, zero_mul, Set.mem_Icc] at ht
        have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0
        rw [Nat.cast_zero, zero_mul, Set.Icc_self, hasDerivWithinAt_iff_tendsto_slope,
          Set.sdiff_self, nhdsWithin_empty]
        exact tendsto_bot,
      hnorm_of_box Z₀ hZ₀_sd hinit⟩
  let tower : (n : ℕ) → P_state n :=
    Nat.rec base_state fun n prev =>
      let h := hstep_ext n prev.1 prev.2.1 prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2.1 prev.2.2.2.2.2
      ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  have hcoh : ∀ m n : ℕ, m ≤ n → ∀ t ≤ (m : ℝ) * τ, (tower n).1 t = (tower m).1 t := by
    intro m n hmn
    induction hmn with
    | refl => intro t _; rfl
    | @step k hmk ih =>
      intro t ht
      have hspec := Classical.choose_spec
        (hstep_ext k (tower k).1 (tower k).2.1 (tower k).2.2.1 (tower k).2.2.2.1
          (tower k).2.2.2.2.1 (tower k).2.2.2.2.2)
      have hle_k : t ≤ (k : ℝ) * τ := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmk) hτ_pos.le)
      exact (hspec.1 t hle_k).trans (ih t ht)
  -- Global curve `Z(t)` defined by taking `n = Nat.floor (max 0 t / τ) + 1`.
  let idx : ℝ → ℕ := fun t => Nat.floor (max 0 t / τ) + 1
  have hidx_gt : ∀ t : ℝ, t < (idx t : ℝ) * τ := fun t => by
    dsimp [idx]
    have h1 : max 0 t / τ < ((Nat.floor (max 0 t / τ) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 : max 0 t < ((Nat.floor (max 0 t / τ) + 1 : ℕ) : ℝ) * τ :=
      (div_lt_iff₀ hτ_pos).1 h1
    exact (le_max_right 0 t).trans_lt h2
  let Z : ℝ → ℋ →L[ℂ] ℋ := fun t => ((tower (idx t)).1 t).1
  have hZ_eq_tower : ∀ (n : ℕ) (t : ℝ), t ≤ (n : ℝ) * τ → Z t = ((tower n).1 t).1 := by
    intro n t htn
    by_cases hle : idx t ≤ n
    · exact congrArg Subtype.val (hcoh (idx t) n hle t (hidx_gt t).le).symm
    · exact congrArg Subtype.val (hcoh n (idx t) (Nat.le_of_not_le hle) t htn)
  have hZ_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt Z (Z t - opBracketC (opBracketC (Z t) ((Z t)†)) (Z t)) (Set.Ici 0) t := by
    intro t ht
    set n := idx t + 1
    have htn : t < (n : ℝ) * τ := (hidx_gt t).trans (by dsimp [n]; push_cast; linarith)
    have hd := (tower n).2.2.2.2.1 t ⟨ht, htn.le⟩
    have hnhds : Set.Icc (0 : ℝ) ((n : ℝ) * τ) ∈ 𝓝[Set.Ici (0 : ℝ)] t := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Iio ((n : ℝ) * τ), isOpen_Iio, htn, fun s hs => ⟨hs.2, hs.1.le⟩⟩
    have hcongr : Z =ᶠ[𝓝[Set.Ici (0 : ℝ)] t] fun s => ((tower n).1 s).1 := by
      filter_upwards [hnhds] with s hs
      exact hZ_eq_tower n s hs.2
    have hd' : HasDerivWithinAt (fun s => ((tower n).1 s).1)
        (((tower n).1 t).1 - opBracketC (opBracketC ((tower n).1 t).1 (((tower n).1 t).1†)) ((tower n).1 t).1)
        (Set.Ici 0) t :=
      hd.mono_of_mem_nhdsWithin hnhds
    have hZt : Z t = ((tower n).1 t).1 := hZ_eq_tower n t htn.le
    rw [← hZt] at hd'
    exact hd'.congr_of_eventuallyEq hcongr hZt
  have hZ0 : Z 0 = Z₀ := by
    have h := hZ_eq_tower 0 0 (by simp)
    rw [h]; exact congrArg Subtype.val (tower 0).2.2.1
  have hZ_bar : ∀ t ≥ (0 : ℝ), ∀ k : ℕ, 1 ≤ k → k ≤ r →
      ‖G.block (Z t) k‖ ^ 2 ≤ odeBarrier C₀ t * parabolaWeight k r := by
    intro t ht k hk1 hkr
    set n := idx t
    have htn : t ≤ (n : ℝ) * τ := (hidx_gt t).le
    have hbar := graded_lie_flow_barrier hr G (mul_nonneg (Nat.cast_nonneg n) hτ_pos.le)
      (fun s _ => ((tower n).1 s).2.2) (tower n).2.2.2.2.1 hC₀_gt1
      (fun j hj1 hjr => by rw [(tower n).2.2.1]; exact hinit j hj1 hjr)
    rw [hZ_eq_tower n t htn]
    exact hbar t ⟨ht, htn⟩ k hk1 hkr
  -- Gauge conjugation proves `Z t ≠ 0` for all `t ≥ 0`!
  have hZ_ne : ∀ t ≥ (0 : ℝ), Z t ≠ 0 := by
    intro t ht
    by_cases ht0 : t = 0
    · rw [ht0, hZ0]; exact hZ₀_ne
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    -- Clamp `Z` to `[0, t]` so `A(s) = -[Z(cl s), Z(cl s)†]` is globally continuous and bounded.
    let cl : ℝ → ℝ := fun s => max 0 (min s t)
    have hcl_cont : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
    have hcl_mem : ∀ s : ℝ, cl s ∈ Set.Icc (0 : ℝ) t := fun s =>
      ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩
    have hcl_id : ∀ s ∈ Set.Icc (0 : ℝ) t, cl s = s := fun s hs => by
      dsimp [cl]; rw [min_eq_left hs.2, max_eq_right hs.1]
    have hZ_cont_Icc : ContinuousOn Z (Set.Icc 0 t) := fun s hs =>
      ((hZ_deriv s hs.1).mono (fun u hu => hu.1)).continuousWithinAt
    let A : ℝ → ℋ →L[ℂ] ℋ := fun s => -opBracketC (Z (cl s)) ((Z (cl s))†)
    have hA_cont : Continuous A := by
      have hZc : Continuous (fun s => Z (cl s)) := hZ_cont_Icc.comp_continuous hcl_cont hcl_mem
      have hZa : Continuous (fun s => (Z (cl s))†) := ContinuousLinearMap.adjoint.continuous.comp hZc
      exact ((hZc.mul hZa).sub (hZa.mul hZc)).neg
    have hA_bnd : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖A s‖ ≤ 2 * R_box ^ 2 := fun s hs => by
      have hZs : ‖Z s‖ ≤ R_box := hnorm_of_box (Z s) ((tower (idx s)).1 s).2.2 fun k hk1 hkr =>
        (hZ_bar s hs.1 k hk1 hkr).trans
          (mul_le_mul_of_nonneg_right (odeBarrier_properties hC₀_gt1 hs.1).2.2
            (by
              unfold parabolaWeight
              have h1 : (0 : ℝ) ≤ (r : ℝ) + 1 - (k : ℝ) := by
                have : (k : ℝ) ≤ r := Nat.cast_le.2 hkr; linarith
              positivity))
      dsimp [A]; rw [hcl_id s hs, norm_neg]
      unfold opBracketC
      calc ‖Z s * (Z s)† - (Z s)† * Z s‖
          ≤ ‖Z s‖ * ‖(Z s)†‖ + ‖(Z s)†‖ * ‖Z s‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ = 2 * ‖Z s‖ ^ 2 := by rw [ContinuousLinearMap.adjoint.norm_map]; ring
        _ ≤ 2 * R_box ^ 2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg (Z s)) hZs 2]
    obtain ⟨G_op, Ginv, hGc, hGic, hG0, hGi0, hGd, hGid⟩ :=
      exists_linear_ode_left_right hA_cont ht_pos (by positivity) hA_bnd
    -- `d/ds (e^{-s} • (Ginv s * Z s * G_op s)) = 0` on `[0, t]`!
    let K : ℝ → ℋ →L[ℂ] ℋ := fun s => Real.exp (-s) • (Ginv s * Z s * G_op s)
    have hK_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt K 0 (Set.Icc 0 t) s := by
      intro s hs
      have hd_exp : HasDerivWithinAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) (Set.Icc 0 t) s := by
        have h := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        simpa [Function.comp_def, mul_neg_one] using h.hasDerivWithinAt
      have hd_Z : HasDerivWithinAt Z (Z s - opBracketC (opBracketC (Z s) ((Z s)†)) (Z s)) (Set.Icc 0 t) s :=
        (hZ_deriv s hs.1).mono (fun u hu => hu.1)
      have hd_prod := ((hGid s hs).mul hd_Z).mul (hGd s hs)
      have hAs : A s = -opBracketC (Z s) ((Z s)†) := by dsimp [A]; rw [hcl_id s hs]
      have hd_prod_simp : HasDerivWithinAt (fun u => Ginv u * Z u * G_op u)
          (Ginv s * Z s * G_op s) (Set.Icc 0 t) s := by
        convert hd_prod using 1
        rw [hAs]
        simp only [Pi.mul_apply, opBracketC, neg_mul, mul_neg, neg_neg, sub_mul, mul_sub]
        noncomm_ring
      have htot := hd_exp.smul hd_prod_simp
      convert htot using 1
      rw [neg_smul, add_neg_cancel]
    have hK_eq : K t = K 0 := by
      have hnorm0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
        hK_deriv (fun _ _ => norm_zero.le) (convex_Icc (0 : ℝ) t) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
      rw [zero_mul] at hnorm0
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hnorm0 (norm_nonneg _)))
    intro hZt0
    have hKt0 : K t = 0 := by simp [K, hZt0]
    have hK0 : K 0 = Z₀ := by simp [K, hGi0, hG0, hZ0]
    rw [hKt0, hK0] at hK_eq
    exact hZ₀_ne hK_eq.symm
  exact ⟨Z, C₀, hC₀_gt1, hZ0, fun t _ => ((tower (idx t)).1 t).2.1,
    fun t _ => ((tower (idx t)).1 t).2.2, hZ_ne, hZ_deriv, hZ_bar⟩

/-- Symmetry of symmetric Arveson bounds under adjoint: if `arvesonSpec A B ⊆ [-δ, δ]`, then
`arvesonSpec A (B†) ⊆ [-δ, δ]`. -/
theorem arvesonSpec_adjoint_subset {A B : ℋ →L[ℂ] ℋ} (hA : A† = A) {δ : ℝ}
    (hB : arvesonSpec A B ⊆ Set.Icc (-δ) δ) :
    arvesonSpec A (B†) ⊆ Set.Icc (-δ) δ := by
  intro ω hω
  have hneg : -ω ∈ arvesonSpec A B := by
    intro f hf h0
    have hf_star : Integrable (fun t => star (f t)) volume :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
    have hconv0 : bochnerAdConvC A (fun t => star (f t)) (B†) = 0 := by
      rw [← bochnerAdConvC_adjoint hA hf B, h0, map_zero]
    have hfourier0 : fourierComplex (fun t => star (f t)) ω = 0 := hω _ hf_star hconv0
    have hconj : star (fourierComplex f (-ω)) = fourierComplex (fun t => star (f t)) ω := by
      unfold fourierComplex
      let conjR : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
      have hint : Integrable (fun t : ℝ => Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (t : ℂ)) * f t) volume := by
        refine hf.norm.mono'
          ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
          (Eventually.of_forall fun t => ?_)
        rw [norm_mul, show Complex.I * ((-ω : ℝ) : ℂ) * (t : ℂ) = (((-ω) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      change conjR (∫ t : ℝ, _) = _
      rw [← conjR.integral_comp_comm hint]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      change starRingEnd ℂ (Complex.exp (Complex.I * ((-ω : ℝ) : ℂ) * (t : ℂ)) * f t) = _
      rw [map_mul, ← Complex.exp_conj]
      congr 1
      · congr 1; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [← hconj] at hfourier0
    exact star_eq_zero.1 hfourier0
  have hmem := hB hneg
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

/-- Spectral-cut lower-bound preservation under an operator `B` with `arvesonSpec A B ⊆ [-δ, δ]`:
if `v` has zero weight below `a`, then `B v` has zero weight below `a - δ`. -/
theorem spectral_shift_zero_below
    (hArv : ArvesonSpectralSubspaceAdditivity.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    {A B : ℋ →L[ℂ] ℋ} (hA : A† = A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : arvesonSpec A B ⊆ Set.Icc (-δ) δ) {a : ℝ} {v : ℋ}
    (hv : ∀ (c : ℝ) (P : ℋ →L[ℂ] ℋ), c < a →
      P * P = P → P† = P → (∀ S, S * A = A * S → S * P = P * S) →
      (∀ u, RCLike.re ⟪A (P u), P u⟫_ℂ ≤ c * ‖P u‖ ^ 2) → P v = 0) :
    ∀ (c : ℝ) (P : ℋ →L[ℂ] ℋ), c < a - δ →
      P * P = P → P† = P → (∀ S, S * A = A * S → S * P = P * S) →
      (∀ u, RCLike.re ⟪A (P u), P u⟫_ℂ ≤ c * ‖P u‖ ^ 2) → P (B v) = 0 := by
  have _ := hδ
  intro c P hc hP_id hP_sa hP_comm hP_le
  set ε : ℝ := (a - δ) - c
  have hε : 0 < ε := sub_pos.2 hc
  obtain ⟨P₁_c, h1_id, h1_sa, h1_comm, h1_le, h1_ge⟩ := hSpecProj ℂ ℋ A hA (a - ε / 2)
  have hP₁v : (1 - P₁_c) v = v := by
    have h0 := hv (a - ε / 2) P₁_c (by linarith) h1_id h1_sa h1_comm h1_le
    change v - P₁_c v = v; rw [h0, sub_zero]
  have hA_bnd : ∀ u : ℋ, (-‖A‖) * ‖u‖ ^ 2 ≤ RCLike.re ⟪A u, u⟫_ℂ ∧
      RCLike.re ⟪A u, u⟫_ℂ ≤ ‖A‖ * ‖u‖ ^ 2 := fun u => by
    have h : |RCLike.re ⟪A u, u⟫_ℂ| ≤ ‖A‖ * ‖u‖ ^ 2 := by
      calc |RCLike.re ⟪A u, u⟫_ℂ| ≤ ‖⟪A u, u⟫_ℂ‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖A u‖ * ‖u‖ := norm_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (A.le_opNorm u) (norm_nonneg u)
        _ = ‖A‖ * ‖u‖ ^ 2 := by ring
    exact ⟨by linarith [(abs_le.1 h).1], (abs_le.1 h).2⟩
  have h1c_id : (1 - P₁_c) * (1 - P₁_c) = 1 - P₁_c := by
    calc (1 - P₁_c) * (1 - P₁_c) = 1 - P₁_c - P₁_c + P₁_c * P₁_c := by noncomm_ring
      _ = 1 - P₁_c := by rw [h1_id]; abel
  have h1c_sa : (1 - P₁_c)† = 1 - P₁_c := by rw [map_sub, adjoint_one_eq, h1_sa]
  have h1c_comm : (1 - P₁_c) * A = A * (1 - P₁_c) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, h1_comm A rfl]
  have hzero := hArv ℋ A B (1 - P₁_c) P (a - ε / 2) ‖A‖ (-‖A‖) c (-δ) δ
    hA h1c_id h1c_sa h1c_comm hP_id hP_sa (hP_comm A rfl).symm
    (fun u => ⟨h1_ge u, (hA_bnd ((1 - P₁_c) u)).2⟩)
    (fun u => ⟨(hA_bnd (P u)).1, hP_le u⟩)
    hB (Or.inr (by dsimp [ε]; linarith))
  have hEq : P (B v) = (P * B * (1 - P₁_c)) v := by
    change P (B v) = P (B ((1 - P₁_c) v)); rw [hP₁v]
  rw [hEq, hzero, zero_apply]

/-- If `v` has zero spectral weight below `a`, then `Re ⟪A v, v⟫_ℂ ≥ a * ‖v‖²`; moreover,
equality `Re ⟪A v, v⟫_ℂ = a * ‖v‖²` forces `A v = a • v`. -/
theorem re_inner_ge_and_eq_eig_of_zero_below
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    {A : ℋ →L[ℂ] ℋ} (hA : A† = A) {a : ℝ} {v : ℋ}
    (hv : ∀ (c : ℝ) (P : ℋ →L[ℂ] ℋ), c < a →
      P * P = P → P† = P → (∀ S, S * A = A * S → S * P = P * S) →
      (∀ u, RCLike.re ⟪A (P u), P u⟫_ℂ ≤ c * ‖P u‖ ^ 2) → P v = 0) :
    a * ‖v‖ ^ 2 ≤ RCLike.re ⟪A v, v⟫_ℂ ∧
    (RCLike.re ⟪A v, v⟫_ℂ = a * ‖v‖ ^ 2 → A v = (a : ℂ) • v) := by
  have hge : a * ‖v‖ ^ 2 ≤ RCLike.re ⟪A v, v⟫_ℂ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ : ℝ := ε / (‖v‖ ^ 2 + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨P, hP_id, hP_sa, hP_comm, hP_le, hP_ge⟩ := hSpecProj ℂ ℋ A hA (a - δ)
    have hPv : P v = 0 := hv (a - δ) P (by linarith) hP_id hP_sa hP_comm hP_le
    have h1Pv : (1 - P) v = v := by change v - P v = v; rw [hPv, sub_zero]
    have h1 := hP_ge v; rw [h1Pv] at h1
    have hδv : δ * ‖v‖ ^ 2 ≤ ε := by
      dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < ‖v‖ ^ 2 + 1)]
      nlinarith
    linarith
  refine ⟨hge, fun heq => ?_⟩
  -- For every `ε > 0`, show `‖(A - a • 1) v‖ ≤ ε * ‖v‖`, hence `A v = a • v`.
  suffices hsmall : ∀ ε > (0 : ℝ), ‖A v - (a : ℂ) • v‖ ≤ ε * ‖v‖ by
    have h0 : ‖A v - (a : ℂ) • v‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      rw [zero_add]
      exact (hsmall (δ / (‖v‖ + 1)) (by positivity)).trans (by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < ‖v‖ + 1)]; nlinarith [norm_nonneg v])
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  intro ε hε
  obtain ⟨P, hP_id, hP_sa, hP_comm, hP_le, hP_ge⟩ := hSpecProj ℂ ℋ A hA (a + ε)
  have hPv_zero_below : ∀ (c : ℝ) (Q : ℋ →L[ℂ] ℋ), c < a →
      Q * Q = Q → Q† = Q → (∀ S, S * A = A * S → S * Q = Q * S) →
      (∀ u, RCLike.re ⟪A (Q u), Q u⟫_ℂ ≤ c * ‖Q u‖ ^ 2) → Q (P v) = 0 := by
    intro c Q hc hQ_id hQ_sa hQ_comm hQ_le
    have hQP : Q * P = P * Q := (hQ_comm P (hP_comm A rfl).symm).symm
    have h1 : Q (P v) = P (Q v) := DFunLike.congr_fun hQP v
    rw [h1, hv c Q hc hQ_id hQ_sa hQ_comm hQ_le, map_zero]
  have hge_Pv : a * ‖P v‖ ^ 2 ≤ RCLike.re ⟪A (P v), P v⟫_ℂ := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set η : ℝ := δ / (‖P v‖ ^ 2 + 1)
    obtain ⟨Q, hQ_id, hQ_sa, hQ_comm, hQ_le, hQ_ge⟩ := hSpecProj ℂ ℋ A hA (a - η)
    have hη_pos : 0 < η := by positivity
    have hQPv : Q (P v) = 0 := hPv_zero_below (a - η) Q (by linarith)
      hQ_id hQ_sa hQ_comm hQ_le
    have h1Q : (1 - Q) (P v) = P v := by change P v - Q (P v) = P v; rw [hQPv, sub_zero]
    have h1 := hQ_ge (P v); rw [h1Q] at h1
    have hηv : η * ‖P v‖ ^ 2 ≤ δ := by
      dsimp [η]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < ‖P v‖ ^ 2 + 1)]; nlinarith
    linarith
  have horth1 : ⟪P v, (1 - P) v⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hP_sa]
    change ⟪v, (P * (1 - P)) v⟫_ℂ = 0
    rw [mul_sub, mul_one, hP_id, sub_self, zero_apply, inner_zero_right]
  have horthA : ⟪A (P v), (1 - P) v⟫_ℂ = 0 := by
    have hPA : A (P v) = P (A v) := DFunLike.congr_fun (hP_comm A rfl) v
    rw [hPA, ← ContinuousLinearMap.adjoint_inner_right, hP_sa]
    change ⟪A v, (P * (1 - P)) v⟫_ℂ = 0
    rw [mul_sub, mul_one, hP_id, sub_self, zero_apply, inner_zero_right]
  have horthA' : ⟪A ((1 - P) v), P v⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hA, ← inner_conj_symm, horthA, map_zero]
  have hv_split : v = P v + (1 - P) v := by change v = P v + (v - P v); abel
  have hpyth : ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖(1 - P) v‖ ^ 2 := by
    conv_lhs => rw [hv_split]
    rw [norm_add_sq (𝕜 := ℂ), horth1, map_zero, mul_zero, add_zero]
  have hinner_split : RCLike.re ⟪A v, v⟫_ℂ = RCLike.re ⟪A (P v), P v⟫_ℂ + RCLike.re ⟪A ((1 - P) v), (1 - P) v⟫_ℂ := by
    conv_lhs => rw [hv_split]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, horthA, horthA', add_zero, zero_add, map_add]
  have h1Pv_zero : (1 - P) v = 0 := by
    have hle := hP_ge v
    have ha : a * ‖v‖ ^ 2 = a * ‖P v‖ ^ 2 + a * ‖(1 - P) v‖ ^ 2 := by rw [hpyth]; ring
    have hεsq : ε * ‖(1 - P) v‖ ^ 2 ≤ 0 := by linarith [hge_Pv, hle, ha, hinner_split, heq]
    have hsq0 : ‖(1 - P) v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hεsq hε
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
  have hPv_eq : P v = v := by
    have : v - P v = 0 := h1Pv_zero
    exact (sub_eq_zero.1 this).symm
  -- Also `Q := E_A(≤ a - ε)` kills `v`, so on `v` both `P` and `1 - Q` fix `v` and commute with `A`.
  obtain ⟨Q, hQ_id, hQ_sa, hQ_comm, hQ_le, hQ_ge⟩ := hSpecProj ℂ ℋ A hA (a - ε)
  have hQv : Q v = 0 := hv (a - ε) Q (by linarith) hQ_id hQ_sa hQ_comm hQ_le
  -- Bound `‖(A - a • 1) v‖² ≤ ε² * ‖v‖²` using `|Re ⟪(A - a) u, u⟫| ≤ ε ‖u‖²` on `u ∈ ran(P * (1 - Q))`!
  set T : ℋ →L[ℂ] ℋ := A - (a : ℂ) • 1
  have hT_sa : T† = T := by
    change (A - (a : ℂ) • (1 : ℋ →L[ℂ] ℋ))† = A - (a : ℂ) • (1 : ℋ →L[ℂ] ℋ)
    rw [map_sub, ContinuousLinearMap.adjoint.map_smulₛₗ, Complex.conj_ofReal, adjoint_one_eq, hA]
  have hPT : P * T = T * P := by
    dsimp [T]; rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hP_comm A rfl]
  have hQT : Q * T = T * Q := by
    dsimp [T]; rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hQ_comm A rfl]
  have hPTv : P (T v) = T v := by
    calc P (T v) = T (P v) := DFunLike.congr_fun hPT v
      _ = T v := by rw [hPv_eq]
  have hQTv : Q (T v) = 0 := by
    calc Q (T v) = T (Q v) := DFunLike.congr_fun hQT v
      _ = 0 := by rw [hQv, map_zero]
  have hT_quad : ∀ u : ℋ, P u = u → Q u = 0 → |RCLike.re ⟪T u, u⟫_ℂ| ≤ ε * ‖u‖ ^ 2 := by
    intro u hPu hQu
    have h1Qu : (1 - Q) u = u := by change u - Q u = u; rw [hQu, sub_zero]
    have hhi := hP_le u; rw [hPu] at hhi
    have hlo := hQ_ge u; rw [h1Qu] at hlo
    have hTu : RCLike.re ⟪T u, u⟫_ℂ = RCLike.re ⟪A u, u⟫_ℂ - a * ‖u‖ ^ 2 := by
      have h1 : T u = A u - (a : ℂ) • u := by
        change (A - (a : ℂ) • (1 : ℋ →L[ℂ] ℋ)) u = A u - (a : ℂ) • u
        simp [one_apply_eq_self]
      rw [h1, inner_sub_left, inner_smul_left, Complex.conj_ofReal,
        inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_mul, map_sub]
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
    rw [hTu, abs_le]; constructor <;> linarith
  -- Polarization on `u = T v` and `w = ε • v` gives `‖T v‖² ≤ ε * ‖T v‖ * ‖v‖`!
  -- Actually even cleaner: `(T - ε) (T + ε)` is negative? Wait: we know `Re ⟪T (T v ± ε v), T v ± ε v⟫ ≤ ε ‖T v ± ε v‖²`!
  -- Subtracting `±`: `4 ε ‖T v‖² = Re ⟪T (T v + ε v), T v + ε v⟫ - Re ⟪T (T v - ε v), T v - ε v⟫`
  --   `≤ ε (‖T v + ε v‖² + ‖T v - ε v‖²) = 2 ε (‖T v‖² + ε² ‖v‖²)`!
  -- Dividing by `2 ε > 0` IMMEDIATELY gives `‖T v‖² ≤ ε² ‖v‖²`!!
  have hplus := (abs_le.1 (hT_quad (T v + (ε : ℂ) • v)
    (by rw [map_add, map_smul, hPTv, hPv_eq]) (by rw [map_add, map_smul, hQTv, hQv, smul_zero, add_zero]))).2
  have hminus := (abs_le.1 (hT_quad (T v - (ε : ℂ) • v)
    (by rw [map_sub, map_smul, hPTv, hPv_eq]) (by rw [map_sub, map_smul, hQTv, hQv, smul_zero, sub_zero]))).1
  have hdiff : RCLike.re ⟪T (T v + (ε : ℂ) • v), T v + (ε : ℂ) • v⟫_ℂ -
      RCLike.re ⟪T (T v - (ε : ℂ) • v), T v - (ε : ℂ) • v⟫_ℂ = 4 * ε * ‖T v‖ ^ 2 := by
    have h1 : ⟪T (T v), (ε : ℂ) • v⟫_ℂ = (ε : ℂ) * ((‖T v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right, hT_sa,
        inner_self_eq_ofReal_norm_sq]
    have h2 : ⟪T ((ε : ℂ) • v), T v⟫_ℂ = (ε : ℂ) * ((‖T v‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_smul, inner_smul_left, Complex.conj_ofReal,
        inner_self_eq_ofReal_norm_sq]
    have hre1 : RCLike.re ⟪T (T v), (ε : ℂ) • v⟫_ℂ = ε * ‖T v‖ ^ 2 := by
      rw [h1, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    have hre2 : RCLike.re ⟪T ((ε : ℂ) • v), T v⟫_ℂ = ε * ‖T v‖ ^ 2 := by
      rw [h2, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    linarith [hre1, hre2]
  have hpar := parallelogram_law_with_norm ℂ (T v) ((ε : ℂ) • v)
  have hnorm_eps : ‖(ε : ℂ) • v‖ = ε * ‖v‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  have hsq_le : ‖T v‖ ^ 2 ≤ (ε * ‖v‖) ^ 2 := by
    have h1 : 4 * ε * ‖T v‖ ^ 2 ≤ ε * (‖T v + (ε : ℂ) • v‖ ^ 2 + ‖T v - (ε : ℂ) • v‖ ^ 2) := by
      linarith [hplus, hminus, hdiff]
    have h2 : ‖T v + (ε : ℂ) • v‖ ^ 2 + ‖T v - (ε : ℂ) • v‖ ^ 2 = 2 * (‖T v‖ ^ 2 + (ε * ‖v‖) ^ 2) := by
      rw [← hnorm_eps]; nlinarith [hpar]
    rw [h2] at h1
    nlinarith
  have hTv : T v = A v - (a : ℂ) • v := by simp [T, one_apply_eq_self]
  rw [← hTv]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq_le

/-- **Theorem B3(2)(a) (No interior maximal eigenvalue):**
For superdiagonal `Z` and `r ≥ 1`, put `H = [Z, Z†]`. Assume the Arveson and spectral
projection results. If `λ ≥ r/2` and `arvesonSpec H Z ⊆ [-δ, δ]` with `0 ≤ δ ≤ 2λ/r`,
no nonzero vector in a single interior grade is an eigenvector of `H` with eigenvalue `±λ`. -/
theorem ladder_rigidity_no_interior_eig
    (hArv : ArvesonSpectralSubspaceAdditivity.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    {r : ℕ} (hr : 1 ≤ r) (G : OrthoGrading ℋ r) {Z : ℋ →L[ℂ] ℋ}
    (hZ_sd : G.IsSuperdiag Z)
    {lam δ : ℝ} (hlam : (r : ℝ) / 2 ≤ lam) (hδ_nn : 0 ≤ δ) (hδ : δ ≤ (2 / (r : ℝ)) * lam)
    (hArvZ : arvesonSpec (opBracketC Z (Z†)) Z ⊆ Set.Icc (-δ) δ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r - 1) {v : ℋ} (hv_ne : v ≠ 0)
    (hv_mem : G.proj ⟨k, by omega⟩ v = v) :
    opBracketC Z (Z†) v ≠ (lam : ℂ) • v ∧ opBracketC Z (Z†) v ≠ ((-lam : ℝ) : ℂ) • v := by
  set H : ℋ →L[ℂ] ℋ := opBracketC Z (Z†)
  have hH_sa : H† = H := by
    dsimp [H, opBracketC]; rw [map_sub, adjoint_mul_eq, adjoint_mul_eq,
      ContinuousLinearMap.adjoint_adjoint]
  -- Core contradiction for `+lam` (using `Z†` moving `k → k+1 → ... → r+1 = 0`).
  have hcore : ∀ (G' : OrthoGrading ℋ r) (Z' : ℋ →L[ℂ] ℋ),
      G'.IsSuperdiag Z' → arvesonSpec (opBracketC Z' (Z'†)) Z' ⊆ Set.Icc (-δ) δ →
      ∀ (k' : ℕ) (hk'1 : 1 ≤ k') (hk'r : k' ≤ r - 1) (w : ℋ), w ≠ 0 →
      G'.proj ⟨k', by omega⟩ w = w → opBracketC Z' (Z'†) w = (lam : ℂ) • w → False := by
    intro G' Z' hZ' hArvZ' k' hk'1 hk'r w hw_ne hw_proj hw_eig
    set H' : ℋ →L[ℂ] ℋ := opBracketC Z' (Z'†)
    have hH'_sa : H'† = H' := by
      dsimp [H', opBracketC]; rw [map_sub, adjoint_mul_eq, adjoint_mul_eq,
        ContinuousLinearMap.adjoint_adjoint]
    have hArvZ'a : arvesonSpec H' (Z'†) ⊆ Set.Icc (-δ) δ :=
      arvesonSpec_adjoint_subset hH'_sa hArvZ'
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
    set v0 : ℋ := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have hv0_norm : ‖v0‖ = 1 := by
      change ‖((‖w‖⁻¹ : ℝ) : ℂ) • w‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos,
        inv_mul_cancel₀ hw_pos.ne']
    have hv0_proj : G'.proj ⟨k', by omega⟩ v0 = v0 := by
      change G'.proj ⟨k', by omega⟩ (((‖w‖⁻¹ : ℝ) : ℂ) • w) = ((‖w‖⁻¹ : ℝ) : ℂ) • w
      rw [(G'.proj ⟨k', by omega⟩).map_smul, hw_proj]
    have hv0_eig : H' v0 = (lam : ℂ) • v0 := by
      change H' (((‖w‖⁻¹ : ℝ) : ℂ) • w) = (lam : ℂ) • (((‖w‖⁻¹ : ℝ) : ℂ) • w)
      rw [H'.map_smul, hw_eig, smul_comm]
    -- Sequence `u j := (Z'†)^j v0`, lying in `ran (P_{k'+j})` for `j ≤ r - k'` and `0` at `r - k' + 1`.
    let u : ℕ → ℋ := fun j => ((Z'†) ^ j) v0
    have hu_proj : ∀ (j : ℕ) (hj : j ≤ r - k'), G'.proj ⟨k' + j, by omega⟩ (u j) = u j := by
      intro j
      induction j with
      | zero => intro _; simpa [u] using hv0_proj
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hstep : u (j + 1) = (Z'†) (u j) := by
          dsimp [u]; rw [pow_succ']; rfl
        rw [hstep, ← hprev]
        have hZa_proj : Z'† * G'.proj ⟨k' + j, by omega⟩ = (G'.block Z' (k' + j + 1))† := by
          have h := congrArg ContinuousLinearMap.adjoint (G'.proj_mul_superdiag hZ' ⟨k' + j, by omega⟩)
          rw [adjoint_mul_eq, G'.sa, dite_eq_left (by change k' + j + 1 ≤ r; omega)] at h
          exact h
        change G'.proj ⟨k' + (j + 1), by omega⟩ (((Z'†) * G'.proj ⟨k' + j, by omega⟩) (u j)) =
          ((Z'†) * G'.proj ⟨k' + j, by omega⟩) (u j)
        rw [hZa_proj]
        have hidx : (⟨k' + (j + 1), by omega⟩ : Fin (r + 1)) = ⟨k' + j + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        have hl := G'.proj_mul_block_adj_left Z' (k := k' + j + 1) (by omega) (by omega)
        exact DFunLike.congr_fun hl (u j)
    have hu_stop : u (r - k' + 1) = 0 := by
      have hprev := hu_proj (r - k') le_rfl
      have hstep : u (r - k' + 1) = (Z'†) (u (r - k')) := by dsimp [u]; rw [pow_succ']; rfl
      rw [hstep, ← hprev]
      have hZa_last : Z'† * G'.proj ⟨k' + (r - k'), by omega⟩ = 0 := by
        have h := congrArg ContinuousLinearMap.adjoint
          (G'.proj_mul_superdiag hZ' ⟨k' + (r - k'), by omega⟩)
        rw [adjoint_mul_eq, G'.sa, dite_eq_right (by change ¬ (k' + (r - k') + 1 ≤ r); omega), map_zero] at h
        exact h
      simpa using DFunLike.congr_fun hZa_last (u (r - k'))
    -- Spectral lower bound: for all `j`, `u j` has zero spectral weight below `lam - j * δ`.
    have hu_zero_below : ∀ j : ℕ, ∀ (c : ℝ) (P : ℋ →L[ℂ] ℋ), c < lam - (j : ℝ) * δ →
        P * P = P → P† = P → (∀ S, S * H' = H' * S → S * P = P * S) →
        (∀ x, RCLike.re ⟪H' (P x), P x⟫_ℂ ≤ c * ‖P x‖ ^ 2) → P (u j) = 0 := by
      intro j
      induction j with
      | zero =>
        intro c P hc hP_id hP_sa hP_comm hP_le
        simp only [Nat.cast_zero, zero_mul, sub_zero] at hc
        have hAP : H' (P v0) = (lam : ℂ) • (P v0) := by
          calc H' (P v0) = P (H' v0) := DFunLike.congr_fun (hP_comm H' rfl) v0
            _ = (lam : ℂ) • P v0 := by rw [hv0_eig, map_smul]
        have hle := hP_le v0
        rw [hAP, inner_smul_left, Complex.conj_ofReal, inner_self_eq_ofReal_norm_sq,
          ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re] at hle
        have hsq0 : ‖P v0‖ ^ 2 ≤ 0 := by nlinarith
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
      | succ j ih =>
        have hstep : u (j + 1) = (Z'†) (u j) := by dsimp [u]; rw [pow_succ']; rfl
        rw [hstep]
        intro c P hc hP_id hP_sa hP_comm hP_le
        have hc' : c < (lam - (j : ℝ) * δ) - δ := by push_cast at hc; linarith
        exact spectral_shift_zero_below hArv hSpecProj hH'_sa hδ_nn hArvZ'a ih c P hc'
          hP_id hP_sa hP_comm hP_le
    -- Apply `ladder_interior_contradiction` to `nv j := ‖u j‖ ^ 2`!
    refine ladder_interior_contradiction r k' lam δ hr hk'1 hk'r hlam hδ
      (fun j => ‖u j‖ ^ 2) (by simp [u, hv0_norm]) (fun j => sq_nonneg _)
      (by rw [hu_stop, norm_zero, zero_pow two_ne_zero]) ?_
    intro j hj
    have hstep : u (j + 1) = (Z'†) (u j) := by dsimp [u]; rw [pow_succ']; rfl
    have hH_ge : (lam - (j : ℝ) * δ) * ‖u j‖ ^ 2 ≤ RCLike.re ⟪H' (u j), u j⟫_ℂ :=
      (re_inner_ge_and_eq_eig_of_zero_below hSpecProj hH'_sa (hu_zero_below j)).1
    have hH_id : RCLike.re ⟪H' (u j), u j⟫_ℂ = ‖u (j + 1)‖ ^ 2 - ‖Z' (u j)‖ ^ 2 := by
      dsimp [H', opBracketC]
      rw [sub_apply, inner_sub_left, Complex.sub_re]
      have h1 : ⟪(Z' * Z'†) (u j), u j⟫_ℂ = ((‖u (j + 1)‖ ^ 2 : ℝ) : ℂ) := by
        rw [hstep]; change ⟪Z' ((Z'†) (u j)), u j⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_ofReal_norm_sq]
      have h2 : ⟪(Z'† * Z') (u j), u j⟫_ℂ = ((‖Z' (u j)‖ ^ 2 : ℝ) : ℂ) := by
        change ⟪(Z'†) (Z' (u j)), u j⟫_ℂ = _
        rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_ofReal_norm_sq]
      rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, Nat.cast_zero, zero_mul, sub_zero, zero_add] at hH_ge ⊢
      nlinarith [sq_nonneg ‖Z' (u 0)‖]
    · simp only [hj0, ↓reduceIte]
      -- Cauchy–Schwarz on `‖u j‖² = ⟨u (j - 1), Z' (u j)⟩` gives `‖Z' (u j)‖² ≥ (‖u j‖² / ‖u (j - 1)‖²) * ‖u j‖²`!
      have hj1 : j = (j - 1) + 1 := by omega
      have hcs_sq : (‖u j‖ ^ 2 / ‖u (j - 1)‖ ^ 2) * ‖u j‖ ^ 2 ≤ ‖Z' (u j)‖ ^ 2 := by
        by_cases hprev0 : ‖u (j - 1)‖ = 0
        · rw [hprev0, zero_pow two_ne_zero, div_zero, zero_mul]; exact sq_nonneg _
        · have hprev_pos : 0 < ‖u (j - 1)‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hprev0))
          rw [div_mul_eq_mul_div, div_le_iff₀ hprev_pos]
          have hinner : ‖u j‖ ^ 2 = RCLike.re ⟪u (j - 1), Z' (u j)⟫_ℂ := by
            have hu_step : u j = (Z'†) (u (j - 1)) := by
              conv_lhs => rw [hj1]
              dsimp [u]; rw [pow_succ']; rfl
            rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (u j)]
            have h1 : ⟪u j, u j⟫_ℂ = ⟪(Z'†) (u (j - 1)), u j⟫_ℂ := by rw [← hu_step]
            rw [h1, ContinuousLinearMap.adjoint_inner_left]
          have h1 : ‖u j‖ ^ 2 ≤ ‖u (j - 1)‖ * ‖Z' (u j)‖ := by
            rw [hinner]
            exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
          have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
          rw [mul_pow] at h2; linarith
      nlinarith
  refine ⟨fun heig => hcore G Z hZ_sd hArvZ k hk1 hkr v hv_ne hv_mem heig, fun heig => ?_⟩
  -- For `-lam`, pass to `Z†` with reversed grading `G_rev.proj i := G.proj (Fin.rev i)`!
  let G_rev : OrthoGrading ℋ r :=
    { proj := fun i => G.proj i.rev
      idem := fun i => G.idem i.rev
      sa := fun i => G.sa i.rev
      orth := fun i j hij => G.orth i.rev j.rev (fun h => hij (Fin.rev_injective h))
      sum_one := by
        have hsum : ∑ i : Fin (r + 1), G.proj i.rev = ∑ i : Fin (r + 1), G.proj i :=
          Equiv.sum_comp Fin.revPerm (fun i => G.proj i)
        rw [hsum, G.sum_one] }
  have hZa_sd : G_rev.IsSuperdiag (Z†) := by
    intro i j hij
    have h1 := congrArg ContinuousLinearMap.adjoint (hZ_sd j.rev i.rev (by
      have hi : i.rev.1 = r + 1 - (i.1 + 1) := Fin.val_rev i
      have hj : j.rev.1 = r + 1 - (j.1 + 1) := Fin.val_rev j
      omega))
    rw [adjoint_mul_eq, adjoint_mul_eq, G.sa, G.sa, map_zero, ← mul_assoc] at h1
    exact h1
  have hH_rev : opBracketC (Z†) ((Z†)†) = -H := by
    rw [ContinuousLinearMap.adjoint_adjoint]; dsimp [H, opBracketC]; abel
  have hArv_rev : arvesonSpec (opBracketC (Z†) ((Z†)†)) (Z†) ⊆ Set.Icc (-δ) δ := by
    rw [hH_rev]
    intro ω hω
    have hneg : -ω ∈ arvesonSpec H (Z†) := by
      intro f hf h0
      have hf_neg : Integrable (fun t => f (-t)) volume := hf.comp_neg
      have hconv0 : bochnerAdConvC (-H) (fun t => f (-t)) (Z†) = 0 := by
        unfold bochnerAdConvC at h0 ⊢
        rw [← integral_neg_eq_self (fun t : ℝ => f (-t) • (NormedSpace.exp (((t : ℂ) * Complex.I) • (-H)) * Z† *
          NormedSpace.exp (((-t : ℂ) * Complex.I) • (-H))))]
        rw [← h0]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [neg_neg, smul_neg, Complex.ofReal_neg, neg_mul, neg_smul]
      have h1 := hω _ hf_neg hconv0
      have h2 : fourierComplex (fun t => f (-t)) ω = fourierComplex f (-ω) := by
        unfold fourierComplex
        rw [← integral_neg_eq_self (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * f (-t))]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [neg_neg]; congr 2; push_cast; ring
      rwa [h2] at h1
    have hmem := arvesonSpec_adjoint_subset hH_sa hArvZ hneg
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hrev_idx : G_rev.proj ⟨r - k, by omega⟩ v = v := by
    have hEq : (⟨r - k, by omega⟩ : Fin (r + 1)).rev = ⟨k, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    change G.proj (⟨r - k, by omega⟩ : Fin (r + 1)).rev v = v
    rw [hEq]; exact hv_mem
  have heig_rev : opBracketC (Z†) ((Z†)†) v = (lam : ℂ) • v := by
    rw [hH_rev, neg_apply, heig]; simp
  exact hcore G_rev (Z†) hZa_sd hArv_rev (r - k) (by omega) (by omega) v hv_ne hrev_idx heig_rev

set_option maxHeartbeats 1200000 in
/-- **Theorem B3(2)(b) (Exact spin-`r/2` peeling):**
Assume the Arveson and spectral projection results. For superdiagonal `Z` under the box
bound `‖A_k‖² ≤ p_k^{(r)}`, `‖H‖ ≤ r / 2`, and `arvesonSpec H Z ⊆ [-1, 1]`
(`H = [Z, Z†]`, `r ≥ 1`), there exists an orthogonal reducing projection `P_S` commuting with
`Z`, `Z†`, `H` such that:
1. The compressed operator satisfies `[[P_S Z, (P_S Z)†], P_S Z] = P_S Z`.
2. On `ker P_S`: `H` has NO nonzero eigenvector with eigenvalue `±(r/2)`.
3. If `H` has a nonzero eigenvector with eigenvalue `±(r/2)`, then `P_S ≠ 0`. -/
theorem ladder_rigidity_peel
    (hArv : ArvesonSpectralSubspaceAdditivity.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    {r : ℕ} (hr : 1 ≤ r) (G : OrthoGrading ℋ r) {Z : ℋ →L[ℂ] ℋ}
    (hZ_sd : G.IsSuperdiag Z)
    (hbox : ∀ k : ℕ, 1 ≤ k → k ≤ r → ‖G.block Z k‖ ^ 2 ≤ parabolaWeight k r)
    (hH_le : ‖opBracketC Z (Z†)‖ ≤ (r : ℝ) / 2)
    (hArvZ : arvesonSpec (opBracketC Z (Z†)) Z ⊆ Set.Icc (-1) 1) :
    ∃ P_S : ℋ →L[ℂ] ℋ,
      P_S * P_S = P_S ∧ P_S† = P_S ∧
      P_S * Z = Z * P_S ∧ P_S * opBracketC Z (Z†) = opBracketC Z (Z†) * P_S ∧
      opBracketC (opBracketC (P_S * Z) ((P_S * Z)†)) (P_S * Z) = P_S * Z ∧
      (∀ v : ℋ, P_S v = 0 →
        opBracketC Z (Z†) v = (((r : ℝ) / 2 : ℝ) : ℂ) • v ∨
        opBracketC Z (Z†) v = (-((r : ℝ) / 2 : ℝ) : ℂ) • v → v = 0) ∧
      ((∃ v : ℋ, v ≠ 0 ∧
        (opBracketC Z (Z†) v = (((r : ℝ) / 2 : ℝ) : ℂ) • v ∨
         opBracketC Z (Z†) v = (-((r : ℝ) / 2 : ℝ) : ℂ) • v)) → P_S ≠ 0) := by
  have _ := hH_le
  set H : ℋ →L[ℂ] ℋ := opBracketC Z (Z†)
  have hH_sa : H† = H := by
    dsimp [H, opBracketC]; rw [map_sub, adjoint_mul_eq, adjoint_mul_eq,
      ContinuousLinearMap.adjoint_adjoint]
  have hArvZa : arvesonSpec H (Z†) ⊆ Set.Icc (-1) 1 := arvesonSpec_adjoint_subset hH_sa hArvZ
  have hp_pos : ∀ k : ℕ, 1 ≤ k → k ≤ r → 0 < parabolaWeight k r := fun k hk1 hkr => by
    unfold parabolaWeight
    have h1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h2 : (0 : ℝ) < (r : ℝ) + 1 - (k : ℝ) := by
      have : (k : ℝ) ≤ r := Nat.cast_le.2 hkr; linarith
    positivity
  -- Top eigenspace `V0 := {v ∈ ran (P_0) | H v = (r/2) • v}` (closed!).
  let V0 : Submodule ℂ ℋ :=
    { carrier := {v | G.proj ⟨0, by omega⟩ v = v ∧ H v = (((r : ℝ) / 2 : ℝ) : ℂ) • v}
      zero_mem' := ⟨map_zero _, by simp⟩
      add_mem' := fun {a b} ha hb => ⟨by rw [map_add, ha.1, hb.1], by rw [map_add, ha.2, hb.2, smul_add]⟩
      smul_mem' := fun c {a} ha => ⟨by rw [map_smul, ha.1], by rw [map_smul, ha.2, smul_comm]⟩ }
  have hV0_closed : IsClosed (V0 : Set ℋ) := by
    have hEq : (V0 : Set ℋ) =
        ((fun v => G.proj ⟨0, by omega⟩ v - v) ⁻¹' {0}) ∩
        ((fun v => H v - (((r : ℝ) / 2 : ℝ) : ℂ) • v) ⁻¹' {0}) := by
      ext v; simp [V0, sub_eq_zero]
    rw [hEq]
    exact (isClosed_singleton.preimage ((G.proj ⟨0, by omega⟩).continuous.sub continuous_id)).inter
      (isClosed_singleton.preimage (H.continuous.sub (continuous_const.smul continuous_id)))
  -- Ladder relations for any `v₀ ∈ V0` and `j ≤ r`:
  -- `u j := (Z†)^j v₀` obeys `P_j u_j = u_j`, `‖u_{j+1}‖² = p_{j+1} ‖u_j‖²`, `Z u_{j+1} = p_{j+1} u_j`, `H u_j = (r/2 - j) u_j`!
  have hladder : ∀ v₀ ∈ V0, ∀ (j : ℕ) (hj : j ≤ r),
      let u : ℕ → ℋ := fun m => ((Z†) ^ m) v₀
      G.proj ⟨j, by omega⟩ (u j) = u j ∧
      H (u j) = (((r : ℝ) / 2 - (j : ℝ) : ℝ) : ℂ) • u j ∧
      (∀ hj' : j < r, ‖u (j + 1)‖ ^ 2 = parabolaWeight (j + 1) r * ‖u j‖ ^ 2 ∧
        Z (u (j + 1)) = (parabolaWeight (j + 1) r : ℂ) • u j) ∧
      (j = 0 → Z (u 0) = 0) ∧
      (j = r → (Z†) (u r) = 0) := by
    intro v₀ hv₀
    let u : ℕ → ℋ := fun m => ((Z†) ^ m) v₀
    have hu_proj : ∀ (m : ℕ) (hm : m ≤ r), G.proj ⟨m, by omega⟩ (u m) = u m := by
      intro m
      induction m with
      | zero => intro _; simpa [u] using hv₀.1
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hstep : u (m + 1) = (Z†) (u m) := by dsimp [u]; rw [pow_succ']; rfl
        rw [hstep, ← hprev]
        have hZa_proj : Z† * G.proj ⟨m, by omega⟩ = (G.block Z (m + 1))† := by
          have h := congrArg ContinuousLinearMap.adjoint (G.proj_mul_superdiag hZ_sd ⟨m, by omega⟩)
          rw [adjoint_mul_eq, G.sa, dite_eq_left (by change m + 1 ≤ r; exact hm)] at h; exact h
        change G.proj ⟨m + 1, by omega⟩ ((Z† * G.proj ⟨m, by omega⟩) (u m)) =
          (Z† * G.proj ⟨m, by omega⟩) (u m)
        rw [hZa_proj]
        exact DFunLike.congr_fun (G.proj_mul_block_adj_left Z (by omega) hm) (u m)
    have hu_zero_below : ∀ m : ℕ, ∀ (c : ℝ) (P : ℋ →L[ℂ] ℋ), c < (r : ℝ) / 2 - (m : ℝ) →
        P * P = P → P† = P → (∀ S, S * H = H * S → S * P = P * S) →
        (∀ x, RCLike.re ⟪H (P x), P x⟫_ℂ ≤ c * ‖P x‖ ^ 2) → P (u m) = 0 := by
      intro m
      induction m with
      | zero =>
        intro c P hc hP_id hP_sa hP_comm hP_le
        simp only [Nat.cast_zero, sub_zero] at hc
        have hAP : H (P v₀) = (((r : ℝ) / 2 : ℝ) : ℂ) • P v₀ := by
          calc H (P v₀) = P (H v₀) := DFunLike.congr_fun (hP_comm H rfl) v₀
            _ = (((r : ℝ) / 2 : ℝ) : ℂ) • P v₀ := by rw [hv₀.2, map_smul]
        have hle := hP_le v₀
        rw [hAP, inner_smul_left, Complex.conj_ofReal, inner_self_eq_ofReal_norm_sq,
          ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re] at hle
        have hsq0 : ‖P v₀‖ ^ 2 ≤ 0 := by nlinarith
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
      | succ m ih =>
        have hstep : u (m + 1) = (Z†) (u m) := by dsimp [u]; rw [pow_succ']; rfl
        rw [hstep]
        intro c P hc hP_id hP_sa hP_comm hP_le
        exact spectral_shift_zero_below hArv hSpecProj hH_sa zero_le_one hArvZa ih c P
          (by push_cast at hc ⊢; linarith) hP_id hP_sa hP_comm hP_le
    -- Strong induction on `j ≤ r` establishing exact norms, `Z`-action, and `H`-eigenvalue!
    have hind : ∀ j : ℕ, j ≤ r →
        H (u j) = (((r : ℝ) / 2 - (j : ℝ) : ℝ) : ℂ) • u j ∧
        (∀ hj : j < r, ‖u (j + 1)‖ ^ 2 = parabolaWeight (j + 1) r * ‖u j‖ ^ 2 ∧
          Z (u (j + 1)) = (parabolaWeight (j + 1) r : ℂ) • u j) := by
      intro j
      induction j with
      | zero =>
        intro _
        have hZ0 : Z (u 0) = 0 := by
          have h1 := G.superdiag_mul_proj hZ_sd ⟨0, by omega⟩
          rw [dite_eq_right (by change ¬ (1 ≤ 0); omega)] at h1
          change Z v₀ = 0; rw [← hv₀.1]; simpa using DFunLike.congr_fun h1 v₀
        have hstep1 : u 1 = (Z†) (u 0) := by dsimp [u]; rw [pow_one]; rfl
        have hH0_id : RCLike.re ⟪H (u 0), u 0⟫_ℂ = ‖u 1‖ ^ 2 := by
          dsimp [H, opBracketC]
          rw [sub_apply, inner_sub_left, Complex.sub_re]
          have h1 : ⟪(Z * Z†) (u 0), u 0⟫_ℂ = ((‖u 1‖ ^ 2 : ℝ) : ℂ) := by
            rw [hstep1]; change ⟪Z ((Z†) (u 0)), u 0⟫_ℂ = _
            rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_ofReal_norm_sq]
          have h2 : ⟪(Z† * Z) (u 0), u 0⟫_ℂ = 0 := by
            change ⟪(Z†) (Z (u 0)), u 0⟫_ℂ = 0; rw [hZ0, map_zero, inner_zero_left]
          rw [h1, h2, Complex.ofReal_re, Complex.zero_re, sub_zero]
        have hH0_val : RCLike.re ⟪H (u 0), u 0⟫_ℂ = ((r : ℝ) / 2) * ‖u 0‖ ^ 2 := by
          change RCLike.re ⟪H v₀, v₀⟫_ℂ = _
          rw [hv₀.2, inner_smul_left, Complex.conj_ofReal, inner_self_eq_ofReal_norm_sq,
            ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
          rfl
        have hp1 : parabolaWeight 1 r = (r : ℝ) / 2 := by unfold parabolaWeight; push_cast; ring
        have hnorm1 : ‖u 1‖ ^ 2 = parabolaWeight 1 r * ‖u 0‖ ^ 2 := by rw [hp1]; linarith [hH0_id, hH0_val]
        refine ⟨by simpa [u] using hv₀.2, fun _ => ⟨hnorm1, ?_⟩⟩
        -- `Z u 1 = Z Z† v₀ = H v₀ + Z† Z v₀ = (r/2) v₀`!
        have hZ1 : Z (u 1) = H (u 0) + (Z†) (Z (u 0)) := by
          rw [hstep1]; dsimp [H, opBracketC]
          rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_add_cancel]
        rw [hZ1, hZ0, map_zero, add_zero, hp1]; exact hv₀.2
      | succ m ih =>
        intro hm1
        obtain ⟨hHm, hstep_m⟩ := ih (by omega)
        obtain ⟨hnorm_m1, hZm1⟩ := hstep_m (by omega)
        have hH_ge := (re_inner_ge_and_eq_eig_of_zero_below hSpecProj hH_sa (hu_zero_below (m + 1))).1
        have hH_id : RCLike.re ⟪H (u (m + 1)), u (m + 1)⟫_ℂ = ‖u (m + 2)‖ ^ 2 - ‖Z (u (m + 1))‖ ^ 2 := by
          have hst : u (m + 2) = (Z†) (u (m + 1)) := by dsimp [u]; rw [pow_succ']; rfl
          dsimp [H, opBracketC]
          rw [sub_apply, inner_sub_left, Complex.sub_re]
          have h1 : ⟪(Z * Z†) (u (m + 1)), u (m + 1)⟫_ℂ = ((‖u (m + 2)‖ ^ 2 : ℝ) : ℂ) := by
            rw [hst]; change ⟪Z ((Z†) (u (m + 1))), u (m + 1)⟫_ℂ = _
            rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_ofReal_norm_sq]
          have h2 : ⟪(Z† * Z) (u (m + 1)), u (m + 1)⟫_ℂ = ((‖Z (u (m + 1))‖ ^ 2 : ℝ) : ℂ) := by
            change ⟪(Z†) (Z (u (m + 1))), u (m + 1)⟫_ℂ = _
            rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_ofReal_norm_sq]
          rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]
        have hZ_norm : ‖Z (u (m + 1))‖ ^ 2 = parabolaWeight (m + 1) r * ‖u (m + 1)‖ ^ 2 := by
          rw [hZm1, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hp_pos (m + 1) (by omega) hm1), mul_pow, hnorm_m1]; ring
        have hnext_up : ‖u (m + 2)‖ ^ 2 ≤ parabolaWeight (m + 2) r * ‖u (m + 1)‖ ^ 2 := by
          have hst : u (m + 2) = (Z†) (u (m + 1)) := by dsimp [u]; rw [pow_succ']; rfl
          conv_lhs => rw [hst, ← hu_proj (m + 1) hm1]
          have hZa_p : Z† * G.proj ⟨m + 1, by omega⟩ =
              if m + 1 + 1 ≤ r then (G.block Z (m + 2))† else 0 := by
            have h := congrArg ContinuousLinearMap.adjoint (G.proj_mul_superdiag hZ_sd ⟨m + 1, by omega⟩)
            rw [adjoint_mul_eq, G.sa] at h
            split_ifs at h ⊢
            · exact h
            · simpa using h
          change ‖(Z† * G.proj ⟨m + 1, by omega⟩) (u (m + 1))‖ ^ 2 ≤ _
          rw [hZa_p]
          split_ifs with hlt
          · have h1 := ((G.block Z (m + 2))†).le_opNorm (u (m + 1))
            rw [ContinuousLinearMap.adjoint.norm_map] at h1
            have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            rw [mul_pow] at h2
            exact h2.trans (mul_le_mul_of_nonneg_right (hbox (m + 2) (by omega) hlt) (sq_nonneg _))
          · rw [zero_apply, norm_zero, zero_pow two_ne_zero]
            have hEqr : m + 1 = r := by omega
            have hp0 : parabolaWeight (m + 2) r = 0 := by
              have : m + 2 = r + 1 := by omega
              rw [this]; unfold parabolaWeight; push_cast; ring
            rw [hp0, zero_mul]
        have hparab_step : parabolaWeight (m + 1) r + ((r : ℝ) / 2 - ((m + 1 : ℕ) : ℝ)) =
            parabolaWeight (m + 2) r := by
          unfold parabolaWeight; push_cast; ring
        have hH_eq : RCLike.re ⟪H (u (m + 1)), u (m + 1)⟫_ℂ =
            ((r : ℝ) / 2 - ((m + 1 : ℕ) : ℝ)) * ‖u (m + 1)‖ ^ 2 := by
          nlinarith [hH_ge, hH_id, hZ_norm, hnext_up, hparab_step]
        have hH_eig := (re_inner_ge_and_eq_eig_of_zero_below hSpecProj hH_sa (hu_zero_below (m + 1))).2 hH_eq
        refine ⟨hH_eig, fun hlt => ?_⟩
        have hnorm_next : ‖u (m + 2)‖ ^ 2 = parabolaWeight (m + 2) r * ‖u (m + 1)‖ ^ 2 := by
          nlinarith [hH_eq, hH_id, hZ_norm, hparab_step]
        refine ⟨hnorm_next, ?_⟩
        -- `Z u (m + 2) = Z Z† u (m + 1) = H u (m + 1) + Z† Z u (m + 1) = (r/2 - (m+1) + p_{m+1}) u (m+1) = p_{m+2} u (m+1)`!
        have hst : u (m + 2) = (Z†) (u (m + 1)) := by dsimp [u]; rw [pow_succ']; rfl
        have hZnext : Z (u (m + 2)) = H (u (m + 1)) + (Z†) (Z (u (m + 1))) := by
          rw [hst]; dsimp [H, opBracketC]
          rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_add_cancel]
        have hst1 : (Z†) (u m) = u (m + 1) := by dsimp [u]; rw [pow_succ']; rfl
        rw [hZnext, hH_eig, hZm1, map_smul, hst1, ← add_smul]
        congr 1; rw [← Complex.ofReal_add, add_comm, hparab_step]
    intro j hj
    refine ⟨hu_proj j hj, (hind j hj).1, (hind j hj).2, ?_, ?_⟩
    · intro hj0; subst hj0
      have h1 := G.superdiag_mul_proj hZ_sd ⟨0, by omega⟩
      rw [dite_eq_right (by change ¬ (1 ≤ 0); omega)] at h1
      change Z v₀ = 0; rw [← hv₀.1]; simpa using DFunLike.congr_fun h1 v₀
    · intro _
      change (Z†) (u r) = 0
      rw [← hu_proj r le_rfl]
      have h1 := congrArg ContinuousLinearMap.adjoint (G.proj_mul_superdiag hZ_sd ⟨r, by omega⟩)
      rw [adjoint_mul_eq, G.sa, dite_eq_right (by change ¬ (r + 1 ≤ r); omega), map_zero] at h1
      simpa using DFunLike.congr_fun h1 (u r)
  -- For each `j ≤ r`, `V_j := (Z†)^j '' V0` is a closed subspace inside `ran (P_j)`.
  have hnorm_j : ∀ j : ℕ, j ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ v₀ ∈ V0, ‖((Z†) ^ j) v₀‖ = c * ‖v₀‖ := by
    intro j
    induction j with
    | zero => intro _; exact ⟨1, one_pos, fun v₀ _ => by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, hc, hcn⟩ := ih (by omega)
      refine ⟨Real.sqrt (parabolaWeight (j + 1) r) * c,
        mul_pos (Real.sqrt_pos.2 (hp_pos (j + 1) (by omega) hj)) hc, fun v₀ hv₀ => ?_⟩
      have hsq := ((hladder v₀ hv₀ j (by omega)).2.2.1 (by omega)).1
      rw [hcn v₀ hv₀] at hsq
      have h1 : ‖((Z†) ^ (j + 1)) v₀‖ ^ 2 = (Real.sqrt (parabolaWeight (j + 1) r) * c * ‖v₀‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (hp_pos (j + 1) (by omega) hj).le]; linarith
      have h2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1.le
      have h3 := (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 h1.ge
      exact le_antisymm h2 h3
  let V : Fin (r + 1) → Submodule ℂ ℋ := fun j => V0.map ((Z†) ^ j.1).toLinearMap
  have hV_closed : ∀ j : Fin (r + 1), IsClosed (V j : Set ℋ) := fun j => by
    obtain ⟨c, hc, hcn⟩ := hnorm_j j.1 (by omega)
    rw [← isSeqClosed_iff_isClosed]
    intro seq y hseq hlim
    choose x hx0 hxeq using hseq
    simp only [ContinuousLinearMap.coe_coe] at hxeq
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdist := hN m hm n hn
      rw [dist_eq_norm, ← hxeq m, ← hxeq n, ← map_sub] at hdist
      have hsub := hcn (x m - x n) (V0.sub_mem (hx0 m) (hx0 n))
      rw [hsub] at hdist
      rw [dist_eq_norm]
      exact (mul_lt_mul_iff_right₀ hc).1 hdist
    obtain ⟨x₀, hx₀_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hx₀_V0 : x₀ ∈ V0 := hV0_closed.mem_of_tendsto hx₀_lim (Eventually.of_forall hx0)
    have hlim2 : Tendsto seq atTop (𝓝 (((Z†) ^ j.1) x₀)) := by
      have h := (((Z†) ^ j.1).continuous.tendsto x₀).comp hx₀_lim
      exact h.congr fun n => hxeq n
    rw [tendsto_nhds_unique hlim hlim2]
    exact ⟨x₀, hx₀_V0, rfl⟩
  -- Build orthogonal projection `P_S := ∑ j, P_{V j}`!
  have : ∀ j : Fin (r + 1), CompleteSpace (V j) := fun j => (hV_closed j).completeSpace_coe
  have : ∀ j : Fin (r + 1), (V j).HasOrthogonalProjection := fun j => inferInstance
  let Pv : Fin (r + 1) → (ℋ →L[ℂ] ℋ) := fun j => (V j).starProjection
  have hPv_idem : ∀ j, Pv j * Pv j = Pv j := fun j => by
    ext x; exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem (V j) x)
  have hPv_sa : ∀ j, (Pv j)† = Pv j := fun j => by
    apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hx : ⟪x - Pv j x, Pv j y⟫_ℂ = 0 := by
      have h1 := (Submodule.mem_orthogonal (V j) (x - Pv j x)).1
        (Submodule.sub_starProjection_mem_orthogonal x) (Pv j y)
        (Submodule.starProjection_apply_mem (V j) y)
      rw [← inner_conj_symm] at h1
      simpa using congrArg (starRingEnd ℂ) h1
    have hy : ⟪Pv j x, y - Pv j y⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal (V j) (y - Pv j y)).1
        (Submodule.sub_starProjection_mem_orthogonal y) (Pv j x)
        (Submodule.starProjection_apply_mem (V j) x)
    rw [inner_sub_left] at hx; rw [inner_sub_right] at hy
    exact (sub_eq_zero.1 hx).trans (sub_eq_zero.1 hy).symm
  have hPv_mem : ∀ j x, Pv j x ∈ V j := fun j x => Submodule.starProjection_apply_mem (V j) x
  have hPv_fix : ∀ j x, x ∈ V j → Pv j x = x := fun j x hx =>
    Submodule.starProjection_eq_self_iff.2 hx
  have hPv_orth : ∀ i j : Fin (r + 1), i ≠ j → Pv i * Pv j = 0 := fun i j hij => by
    ext x
    have hmem_j : Pv j x ∈ V j := hPv_mem j x
    obtain ⟨v₀, hv₀, hvj⟩ := hmem_j
    simp only [ContinuousLinearMap.coe_coe] at hvj
    have hPj : G.proj j (Pv j x) = Pv j x := by
      rw [← hvj]; exact (hladder v₀ hv₀ j.1 (by omega)).1
    have horth : ∀ w ∈ V i, ⟪Pv j x, w⟫_ℂ = 0 := by
      rintro w ⟨w₀, hw₀, rfl⟩
      change ⟪Pv j x, ((Z†) ^ i.1) w₀⟫_ℂ = 0
      have hPi : G.proj i (((Z†) ^ i.1) w₀) = ((Z†) ^ i.1) w₀ := (hladder w₀ hw₀ i.1 (by omega)).1
      rw [← hPj, ← hPi, ← ContinuousLinearMap.adjoint_inner_right, G.sa]
      change ⟪Pv j x, (G.proj j * G.proj i) (((Z†) ^ i.1) w₀)⟫_ℂ = 0
      rw [G.orth j i hij.symm, zero_apply, inner_zero_right]
    have h0 : ⟪Pv i (Pv j x), Pv i (Pv j x)⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hPv_sa i]
      have h2 := DFunLike.congr_fun (hPv_idem i) (Pv j x)
      change Pv i (Pv i (Pv j x)) = Pv i (Pv j x) at h2
      rw [h2]; exact horth _ (hPv_mem i (Pv j x))
    exact inner_self_eq_zero.1 h0
  set P_S : ℋ →L[ℂ] ℋ := ∑ j : Fin (r + 1), Pv j
  have hPS_idem : P_S * P_S = P_S := by
    dsimp [P_S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact hPv_idem i
    · intro j _ hji; exact hPv_orth i j hji.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPS_sa : P_S† = P_S := by
    dsimp [P_S]; rw [map_sum]; exact Finset.sum_congr rfl fun j _ => hPv_sa j
  have hPS_fix_Vj : ∀ (j : Fin (r + 1)) (x : ℋ), x ∈ V j → P_S x = x := fun j x hx => by
    dsimp [P_S]
    rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · exact hPv_fix j x hx
    · intro i _ hij
      have := DFunLike.congr_fun (hPv_orth i j hij) x
      change Pv i (Pv j x) = 0 at this
      rwa [hPv_fix j x hx] at this
    · intro h; exact absurd (Finset.mem_univ _) h
  -- `Z` and `Z†` preserve `ran P_S`, hence commute with `P_S`!
  have hPS_Z_left : P_S * Z * P_S = Z * P_S := by
    ext x
    dsimp [P_S]
    simp only [mul_apply_eq_comp, FunLike.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨v₀, hv₀, hvj⟩ := hPv_mem j x
    simp only [ContinuousLinearMap.coe_coe] at hvj
    rw [← hvj]
    cases hj : j.1 with
    | zero =>
      have h0 := (hladder v₀ hv₀ 0 (by omega)).2.2.2.1 rfl
      simp only [pow_zero, one_apply_eq_self] at h0 ⊢
      simp [h0]
    | succ m =>
      have hm : m < r := by omega
      have hZ_eq := ((hladder v₀ hv₀ m (by omega)).2.2.1 hm).2
      rw [hZ_eq]
      have hmem : (parabolaWeight (m + 1) r : ℂ) • ((Z†) ^ m) v₀ ∈ V ⟨m, by omega⟩ :=
        (V ⟨m, by omega⟩).smul_mem _ ⟨v₀, hv₀, rfl⟩
      simpa [P_S, FunLike.coe_sum, Finset.sum_apply] using hPS_fix_Vj ⟨m, by omega⟩ _ hmem
  have hPS_Za_left : P_S * Z† * P_S = Z† * P_S := by
    ext x
    dsimp [P_S]
    simp only [mul_apply_eq_comp, FunLike.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨v₀, hv₀, hvj⟩ := hPv_mem j x
    simp only [ContinuousLinearMap.coe_coe] at hvj
    rw [← hvj]
    by_cases hjr : j.1 = r
    · have h0 := (hladder v₀ hv₀ r le_rfl).2.2.2.2 rfl
      rw [hjr, h0]
      simp
    · have hlt : j.1 < r := by omega
      have hstep : (Z†) (((Z†) ^ j.1) v₀) = ((Z†) ^ (j.1 + 1)) v₀ := by rw [pow_succ']; rfl
      rw [hstep]
      have hfix := hPS_fix_Vj ⟨j.1 + 1, by omega⟩ (((Z†) ^ (j.1 + 1)) v₀) ⟨v₀, hv₀, rfl⟩
      dsimp [P_S] at hfix
      rw [FunLike.coe_sum, Finset.sum_apply] at hfix
      exact hfix
  have hPS_Z_comm : P_S * Z = Z * P_S := by
    have h1 := congrArg ContinuousLinearMap.adjoint hPS_Za_left
    rw [adjoint_mul_eq, adjoint_mul_eq, adjoint_mul_eq, hPS_sa, ContinuousLinearMap.adjoint_adjoint,
      ← mul_assoc] at h1
    exact h1.symm.trans hPS_Z_left
  have hPS_H_comm : P_S * H = H * P_S := by
    have hPS_Za_comm : P_S * Z† = Z† * P_S := by
      have h := congrArg ContinuousLinearMap.adjoint hPS_Z_comm
      rw [adjoint_mul_eq, adjoint_mul_eq, hPS_sa] at h; exact h.symm
    dsimp [H, opBracketC]
    rw [mul_sub, sub_mul]
    have t1 : P_S * (Z * Z†) = Z * Z† * P_S := by
      rw [← mul_assoc, hPS_Z_comm, mul_assoc, hPS_Za_comm, ← mul_assoc]
    have t2 : P_S * (Z† * Z) = Z† * Z * P_S := by
      rw [← mul_assoc, hPS_Za_comm, mul_assoc, hPS_Z_comm, ← mul_assoc]
    rw [t1, t2]
  -- Exact `su(2)` on `P_S * Z`: `[[P_S Z, (P_S Z)†], P_S Z] = P_S Z`!
  have hPS_su2 : opBracketC (opBracketC (P_S * Z) ((P_S * Z)†)) (P_S * Z) = P_S * Z := by
    have hbr_eq : opBracketC (opBracketC (P_S * Z) ((P_S * Z)†)) (P_S * Z) = P_S * opBracketC H Z := by
      have hPS_Za_comm : P_S * Z† = Z† * P_S := by
        have h := congrArg ContinuousLinearMap.adjoint hPS_Z_comm
        rw [adjoint_mul_eq, adjoint_mul_eq, hPS_sa] at h; exact h.symm
      rw [adjoint_mul_eq, hPS_sa]
      have hH_PS : opBracketC (P_S * Z) (Z† * P_S) = P_S * H := by
        dsimp [H, opBracketC]
        rw [mul_sub]
        have t1 : P_S * Z * (Z† * P_S) = P_S * (Z * Z†) := by
          calc P_S * Z * (Z† * P_S) = P_S * Z * (P_S * Z†) := by rw [← hPS_Za_comm]
            _ = P_S * (Z * P_S) * Z† := by noncomm_ring
            _ = P_S * (P_S * Z) * Z† := by rw [← hPS_Z_comm]
            _ = (P_S * P_S) * Z * Z† := by noncomm_ring
            _ = P_S * (Z * Z†) := by rw [hPS_idem, mul_assoc]
        have t2 : Z† * P_S * (P_S * Z) = P_S * (Z† * Z) := by
          calc Z† * P_S * (P_S * Z) = Z† * (P_S * P_S) * Z := by noncomm_ring
            _ = Z† * P_S * Z := by rw [hPS_idem]
            _ = P_S * (Z† * Z) := by rw [← hPS_Za_comm, mul_assoc]
        rw [t1, t2]
      rw [hH_PS]
      dsimp [opBracketC]
      rw [mul_sub]
      have s1 : P_S * H * (P_S * Z) = P_S * (H * Z) := by
        calc P_S * H * (P_S * Z) = P_S * (H * P_S) * Z := by noncomm_ring
          _ = P_S * (P_S * H) * Z := by rw [← hPS_H_comm]
          _ = (P_S * P_S) * H * Z := by noncomm_ring
          _ = P_S * (H * Z) := by rw [hPS_idem, mul_assoc]
      have s2 : P_S * Z * (P_S * H) = P_S * (Z * H) := by
        calc P_S * Z * (P_S * H) = P_S * (Z * P_S) * H := by noncomm_ring
          _ = P_S * (P_S * Z) * H := by rw [← hPS_Z_comm]
          _ = (P_S * P_S) * Z * H := by noncomm_ring
          _ = P_S * (Z * H) := by rw [hPS_idem, mul_assoc]
      rw [s1, s2]
    rw [hbr_eq]
    ext x
    change P_S (opBracketC H Z x) = P_S (Z x)
    rw [show P_S (opBracketC H Z x) = opBracketC H Z (P_S x) by
      have hcomm : P_S * opBracketC H Z = opBracketC H Z * P_S := by
        dsimp [opBracketC]
        rw [mul_sub, sub_mul]
        have t1 : P_S * (H * Z) = H * Z * P_S := by
          rw [← mul_assoc, hPS_H_comm, mul_assoc, hPS_Z_comm, ← mul_assoc]
        have t2 : P_S * (Z * H) = Z * H * P_S := by
          rw [← mul_assoc, hPS_Z_comm, mul_assoc, hPS_H_comm, ← mul_assoc]
        rw [t1, t2]
      exact DFunLike.congr_fun hcomm x]
    rw [show P_S (Z x) = Z (P_S x) by exact DFunLike.congr_fun hPS_Z_comm x]
    dsimp [P_S]
    simp only [FunLike.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨v₀, hv₀, hvj⟩ := hPv_mem j x
    simp only [ContinuousLinearMap.coe_coe] at hvj
    rw [← hvj]
    cases hj : j.1 with
    | zero =>
      have h0 := (hladder v₀ hv₀ 0 (by omega)).2.2.2.1 rfl
      simp only [pow_zero, one_apply_eq_self] at h0 ⊢
      have hH0 := (hladder v₀ hv₀ 0 (by omega)).2.1
      simp only [pow_zero, one_apply_eq_self, Nat.cast_zero, sub_zero] at hH0
      dsimp [opBracketC]
      rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h0, hH0, map_zero,
        map_smul, h0, smul_zero, sub_self]
    | succ m =>
      have hm : m < r := by omega
      have hZ_eq := ((hladder v₀ hv₀ m (by omega)).2.2.1 hm).2
      have hHm := (hladder v₀ hv₀ m (by omega)).2.1
      have hHm1 := (hladder v₀ hv₀ (m + 1) (by omega)).2.1
      dsimp [opBracketC]
      rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hZ_eq, hHm1,
        map_smul, map_smul, hHm, hZ_eq, smul_smul, smul_smul, ← sub_smul]
      congr 1; push_cast; ring
  -- Exhaustion of `±(r/2)` eigenspaces: if `P_S v = 0` and `H v = ±(r/2) v`, then `v = 0`!
  have hexhaust : ∀ v : ℋ, P_S v = 0 →
      H v = (((r : ℝ) / 2 : ℝ) : ℂ) • v ∨ H v = (-((r : ℝ) / 2 : ℝ) : ℂ) • v → v = 0 := by
    intro v hPv0 heig
    -- Decompose `v = ∑ i, P_i v`; each `P_i v` is also an eigenvector of `H` (`H` commutes with `P_i`).
    have hcomp_eig : ∀ i : Fin (r + 1),
        H (G.proj i v) = (((r : ℝ) / 2 : ℝ) : ℂ) • (G.proj i v) ∨
        H (G.proj i v) = (-((r : ℝ) / 2 : ℝ) : ℂ) • (G.proj i v) := fun i => by
      have hc : H (G.proj i v) = G.proj i (H v) := (DFunLike.congr_fun (G.commutator_comm_proj hZ_sd i) v).symm
      rw [hc]
      rcases heig with h | h
      · left; rw [h, map_smul]
      · right; rw [h, map_smul]
    -- Show `G.proj i v = 0` for every `i : Fin (r + 1)`!
    have hall0 : ∀ i : Fin (r + 1), G.proj i v = 0 := by
      intro i
      by_contra hne
      have hPi_fix : G.proj i (G.proj i v) = G.proj i v := DFunLike.congr_fun (G.idem i) v
      by_cases hi0 : i.1 = 0
      · -- At `i = 0`: `H (P_0 v) = -(r/2) P_0 v` is impossible since `D_0 = A_1 A_1† ≥ 0`;
        -- and `H (P_0 v) = +(r/2) P_0 v` puts `P_0 v ∈ V0 = V 0`, contradicting `P_S v = 0`!
        have hi_eq : i = ⟨0, Nat.succ_pos r⟩ := Fin.ext hi0
        subst hi_eq
        rcases hcomp_eig ⟨0, by omega⟩ with hpos | hneg
        · have hmem : G.proj ⟨0, by omega⟩ v ∈ V ⟨0, by omega⟩ :=
            ⟨G.proj ⟨0, by omega⟩ v, ⟨hPi_fix, hpos⟩, by simp⟩
          have hPS_fix := hPS_fix_Vj ⟨0, by omega⟩ _ hmem
          have hinner : ⟪G.proj ⟨0, by omega⟩ v, v⟫_ℂ = 0 := by
            rw [← hPS_fix, ← ContinuousLinearMap.adjoint_inner_right, hPS_sa, hPv0, inner_zero_right]
          have hsq : ‖G.proj ⟨0, by omega⟩ v‖ ^ 2 = 0 := by
            rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left, G.sa]
            have := DFunLike.congr_fun (G.idem ⟨0, by omega⟩) v
            change G.proj ⟨0, by omega⟩ (G.proj ⟨0, by omega⟩ v) = G.proj ⟨0, by omega⟩ v at this
            rw [this, hinner]; simp
          exact hne (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
        · have hD0 := (G.commutator_mul_proj hZ_sd ⟨0, by omega⟩).1
          rw [G.block_zero, mul_zero, sub_zero] at hD0
          have hnn : 0 ≤ RCLike.re ⟪H (G.proj ⟨0, by omega⟩ v), G.proj ⟨0, by omega⟩ v⟫_ℂ := by
            have h2 : H (G.proj ⟨0, by omega⟩ v) = (G.block Z 1 * (G.block Z 1)†) v :=
              DFunLike.congr_fun hD0 v
            have h3 : ((G.block Z 1)†) (G.proj ⟨0, by omega⟩ v) = ((G.block Z 1)†) v :=
              DFunLike.congr_fun (G.block_adj_mul_proj_right Z (by omega) hr) v
            rw [h2]; change 0 ≤ RCLike.re ⟪G.block Z 1 (((G.block Z 1)†) v), G.proj ⟨0, by omega⟩ v⟫_ℂ
            rw [← ContinuousLinearMap.adjoint_inner_right, h3, inner_self_eq_norm_sq (𝕜 := ℂ)]
            exact sq_nonneg _
          rw [hneg, inner_smul_left, map_neg, Complex.conj_ofReal, inner_self_eq_ofReal_norm_sq,
            neg_mul, ← Complex.ofReal_mul, map_neg, RCLike.re_to_complex, Complex.ofReal_re] at hnn
          have hr_pos : (0 : ℝ) < (r : ℝ) / 2 := by positivity
          have hnorm_pos : 0 < ‖G.proj ⟨0, by omega⟩ v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
          nlinarith
      · by_cases hir : i.1 = r
        · -- At `i = r`: `D_r = -A_r† A_r ≤ 0` rules out `+(r/2)`; for `-(r/2)`, lift upward by `Z^r` to `V0`!
          have hi_eq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hir
          subst hi_eq
          rcases hcomp_eig ⟨r, by omega⟩ with hpos | hneg
          · have hDr := (G.commutator_mul_proj hZ_sd ⟨r, by omega⟩).1
            rw [G.block_gt Z (by omega), zero_mul, zero_sub] at hDr
            have hnp : RCLike.re ⟪H (G.proj ⟨r, by omega⟩ v), G.proj ⟨r, by omega⟩ v⟫_ℂ ≤ 0 := by
              have h2 : H (G.proj ⟨r, by omega⟩ v) = -((G.block Z r)† * G.block Z r) v :=
                DFunLike.congr_fun hDr v
              have h3 : G.block Z r (G.proj ⟨r, by omega⟩ v) = G.block Z r v :=
                DFunLike.congr_fun (G.block_mul_proj_right Z (by omega) le_rfl) v
              rw [h2, inner_neg_left, map_neg]
              change -RCLike.re ⟪((G.block Z r)†) (G.block Z r v), G.proj ⟨r, by omega⟩ v⟫_ℂ ≤ 0
              rw [ContinuousLinearMap.adjoint_inner_left, h3, inner_self_eq_norm_sq (𝕜 := ℂ)]
              linarith [sq_nonneg ‖G.block Z r v‖]
            rw [hpos, inner_smul_left, Complex.conj_ofReal, inner_self_eq_ofReal_norm_sq,
              ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re] at hnp
            have hr_pos : (0 : ℝ) < (r : ℝ) / 2 := by positivity
            have hnorm_pos : 0 < ‖G.proj ⟨r, by omega⟩ v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
            nlinarith
          · -- Lift `w := G.proj ⟨r, _⟩ v` upward via `Z^r` to `w₀ := Z^r w ∈ V0`!
            -- Notice `⟪w, (Z†)^r w₀⟫ = ‖Z^r w‖²`, so showing `Z^r w ∈ V0` and `Z^r w ≠ 0` puts `w ∈ V r`?
            -- Even cleaner: prove `‖Z^r w‖² > 0` AND `Z^r w ∈ V0`, so `⟪v, (Z†)^r (Z^r w)⟫ = ⟪w, (Z†)^r (Z^r w)⟫ = ‖Z^r w‖² > 0`,
            -- contradicting `(Z†)^r (Z^r w) ∈ V r ⊆ ran P_S` and `P_S v = 0`!
            set w : ℋ := G.proj ⟨r, by omega⟩ v
            -- Apply the upward ladder to `Z` (`w_m := Z^m w`, `-H w_0 = +(r/2) w_0`)!
            have hup_proj : ∀ (m : ℕ) (hm : m ≤ r), G.proj ⟨r - m, by omega⟩ ((Z ^ m) w) = (Z ^ m) w := by
              intro m
              induction m with
              | zero => intro _; simpa [w] using hPi_fix
              | succ m ih =>
                intro hm
                have hprev := ih (by omega)
                have hst : (Z ^ (m + 1)) w = Z ((Z ^ m) w) := by rw [pow_succ']; rfl
                rw [hst, ← hprev]
                have hZp := G.superdiag_mul_proj hZ_sd ⟨r - m, by omega⟩
                rw [dite_eq_left (by change 1 ≤ r - m; omega)] at hZp
                change G.proj ⟨r - (m + 1), by omega⟩ ((Z * G.proj ⟨r - m, by omega⟩) ((Z ^ m) w)) =
                  (Z * G.proj ⟨r - m, by omega⟩) ((Z ^ m) w)
                rw [hZp]
                have hl := G.proj_mul_block_left Z (k := r - m) (by omega) (by omega)
                have hidx : (⟨r - m - 1, by omega⟩ : Fin (r + 1)) = ⟨r - (m + 1), by omega⟩ := by
                  ext; simp; omega
                rw [hidx] at hl
                exact DFunLike.congr_fun hl ((Z ^ m) w)
            have hArv_negH : arvesonSpec (-H) Z ⊆ Set.Icc (-1) 1 := by
              intro ω hω
              have hneg_w : -ω ∈ arvesonSpec H Z := by
                intro f hf h0
                have hf_neg : Integrable (fun t => f (-t)) volume := hf.comp_neg
                have hconv0 : bochnerAdConvC (-H) (fun t => f (-t)) Z = 0 := by
                  unfold bochnerAdConvC at h0 ⊢
                  rw [← integral_neg_eq_self (fun t : ℝ => f (-t) • (NormedSpace.exp (((t : ℂ) * Complex.I) • (-H)) * Z *
                    NormedSpace.exp (((-t : ℂ) * Complex.I) • (-H))))]
                  rw [← h0]
                  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
                  simp only [neg_neg, smul_neg, Complex.ofReal_neg, neg_mul, neg_smul]
                have h1 := hω _ hf_neg hconv0
                have h2 : fourierComplex (fun t => f (-t)) ω = fourierComplex f (-ω) := by
                  unfold fourierComplex
                  rw [← integral_neg_eq_self (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * f (-t))]
                  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
                  simp only [neg_neg]; congr 2; push_cast; ring
                rwa [h2] at h1
              have hmem := hArvZ hneg_w
              exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
            have hnegH_sa : (-H)† = -H := by rw [map_neg, hH_sa]
            have hup_zero_below : ∀ m : ℕ, ∀ (c : ℝ) (P : ℋ →L[ℂ] ℋ), c < (r : ℝ) / 2 - (m : ℝ) →
                P * P = P → P† = P → (∀ S, S * (-H) = (-H) * S → S * P = P * S) →
                (∀ x, RCLike.re ⟪(-H) (P x), P x⟫_ℂ ≤ c * ‖P x‖ ^ 2) → P ((Z ^ m) w) = 0 := by
              intro m
              induction m with
              | zero =>
                intro c P hc hP_id hP_sa hP_comm hP_le
                simp only [Nat.cast_zero, sub_zero, pow_zero, one_apply_eq_self] at hc ⊢
                have hAP : (-H) (P w) = (((r : ℝ) / 2 : ℝ) : ℂ) • P w := by
                  calc (-H) (P w) = P ((-H) w) := DFunLike.congr_fun (hP_comm (-H) rfl) w
                    _ = (((r : ℝ) / 2 : ℝ) : ℂ) • P w := by
                          rw [neg_apply, hneg, neg_smul, neg_neg, map_smul]
                have hle := hP_le w
                rw [hAP, inner_smul_left, Complex.conj_ofReal, inner_self_eq_ofReal_norm_sq,
                  ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re] at hle
                have hsq0 : ‖P w‖ ^ 2 ≤ 0 := by nlinarith
                exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _)))
              | succ m ih =>
                have hst : (Z ^ (m + 1)) w = Z ((Z ^ m) w) := by rw [pow_succ']; rfl
                rw [hst]
                intro c P hc hP_id hP_sa hP_comm hP_le
                exact spectral_shift_zero_below hArv hSpecProj hnegH_sa zero_le_one hArv_negH ih c P
                  (by push_cast at hc ⊢; linarith) hP_id hP_sa hP_comm hP_le
            -- Upward induction: `‖Z^m w‖ > 0` and `-H (Z^m w) = (r/2 - m) Z^m w` for all `m ≤ r`!
            have hup_ind : ∀ m : ℕ, m ≤ r →
                (-H) ((Z ^ m) w) = (((r : ℝ) / 2 - (m : ℝ) : ℝ) : ℂ) • ((Z ^ m) w) ∧
                (∀ hm : m < r, ‖(Z ^ (m + 1)) w‖ ^ 2 = parabolaWeight (m + 1) r * ‖(Z ^ m) w‖ ^ 2 ∧
                  (Z†) ((Z ^ (m + 1)) w) = (parabolaWeight (m + 1) r : ℂ) • ((Z ^ m) w)) := by
              intro m
              induction m with
              | zero =>
                intro _
                have hZa0 : (Z†) w = 0 := by
                  have h1 := congrArg ContinuousLinearMap.adjoint (G.proj_mul_superdiag hZ_sd ⟨r, by omega⟩)
                  rw [adjoint_mul_eq, G.sa, dite_eq_right (by change ¬ (r + 1 ≤ r); omega), map_zero] at h1
                  simpa [w] using DFunLike.congr_fun h1 v
                have hnegHw : (-H) w = (((r : ℝ) / 2 : ℝ) : ℂ) • w := by
                  rw [neg_apply, hneg, neg_smul, neg_neg]
                have hZ1_eq : (Z†) (Z w) = (-H) w + Z ((Z†) w) := by
                  dsimp [H, opBracketC]
                  rw [neg_sub, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_add_cancel]
                have hZ1 : (Z†) (Z w) = (((r : ℝ) / 2 : ℝ) : ℂ) • w := by
                  rw [hZ1_eq, hnegHw, hZa0, map_zero, add_zero]
                have hnorm1 : ‖Z w‖ ^ 2 = ((r : ℝ) / 2) * ‖w‖ ^ 2 := by
                  have h1 : ⟪(Z†) (Z w), w⟫_ℂ = ((‖Z w‖ ^ 2 : ℝ) : ℂ) := by
                    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_ofReal_norm_sq]
                  have h2 := congrArg RCLike.re h1
                  rw [hZ1, inner_smul_left, Complex.conj_ofReal, inner_self_eq_ofReal_norm_sq,
                    ← Complex.ofReal_mul, RCLike.re_to_complex,
                    RCLike.re_to_complex, Complex.ofReal_re, Complex.ofReal_re] at h2
                  exact h2.symm
                have hp1 : parabolaWeight 1 r = (r : ℝ) / 2 := by unfold parabolaWeight; push_cast; ring
                refine ⟨by simpa using hnegHw, fun _ => ⟨by simpa [hp1] using hnorm1, by simpa [hp1] using hZ1⟩⟩
              | succ m ih =>
                intro hm1
                obtain ⟨hHm, hstep_m⟩ := ih (by omega)
                obtain ⟨hnorm_m1, hZam1⟩ := hstep_m (by omega)
                have hH_ge := (re_inner_ge_and_eq_eig_of_zero_below hSpecProj hnegH_sa (hup_zero_below (m + 1))).1
                have hH_id : RCLike.re ⟪(-H) ((Z ^ (m + 1)) w), (Z ^ (m + 1)) w⟫_ℂ =
                    ‖(Z ^ (m + 2)) w‖ ^ 2 - ‖(Z†) ((Z ^ (m + 1)) w)‖ ^ 2 := by
                  have hst : (Z ^ (m + 2)) w = Z ((Z ^ (m + 1)) w) := by rw [pow_succ']; rfl
                  dsimp [H, opBracketC]
                  rw [neg_sub, sub_apply, inner_sub_left, Complex.sub_re]
                  have h1 : ⟪(Z† * Z) ((Z ^ (m + 1)) w), (Z ^ (m + 1)) w⟫_ℂ = ((‖(Z ^ (m + 2)) w‖ ^ 2 : ℝ) : ℂ) := by
                    rw [hst]; change ⟪(Z†) (Z ((Z ^ (m + 1)) w)), (Z ^ (m + 1)) w⟫_ℂ = _
                    rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_ofReal_norm_sq]
                  have h2 : ⟪(Z * Z†) ((Z ^ (m + 1)) w), (Z ^ (m + 1)) w⟫_ℂ =
                      ((‖(Z†) ((Z ^ (m + 1)) w)‖ ^ 2 : ℝ) : ℂ) := by
                    change ⟪Z ((Z†) ((Z ^ (m + 1)) w)), (Z ^ (m + 1)) w⟫_ℂ = _
                    rw [← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_ofReal_norm_sq]
                  rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]
                have hZa_norm : ‖(Z†) ((Z ^ (m + 1)) w)‖ ^ 2 =
                    parabolaWeight (m + 1) r * ‖(Z ^ (m + 1)) w‖ ^ 2 := by
                  rw [hZam1, norm_smul, Complex.norm_real, Real.norm_eq_abs,
                    abs_of_pos (hp_pos (m + 1) (by omega) hm1), mul_pow, hnorm_m1]; ring
                have hnext_up : ‖(Z ^ (m + 2)) w‖ ^ 2 ≤
                    parabolaWeight (m + 2) r * ‖(Z ^ (m + 1)) w‖ ^ 2 := by
                  have hst : (Z ^ (m + 2)) w = Z ((Z ^ (m + 1)) w) := by rw [pow_succ']; rfl
                  conv_lhs => rw [hst, ← hup_proj (m + 1) hm1]
                  have hZp := G.superdiag_mul_proj hZ_sd ⟨r - (m + 1), by omega⟩
                  change ‖(Z * G.proj ⟨r - (m + 1), by omega⟩) ((Z ^ (m + 1)) w)‖ ^ 2 ≤ _
                  rw [hZp]
                  by_cases hlt : 1 ≤ r - (m + 1)
                  · rw [dite_eq_left (by change 1 ≤ r - (m + 1); exact hlt)]
                    have h1 := (G.block Z (r - (m + 1))).le_opNorm ((Z ^ (m + 1)) w)
                    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
                    rw [mul_pow] at h2
                    have hsym : parabolaWeight (r - (m + 1)) r = parabolaWeight (m + 2) r := by
                      unfold parabolaWeight
                      have hcast : ((r - (m + 1) : ℕ) : ℝ) = (r : ℝ) - ((m + 1 : ℕ) : ℝ) :=
                        Nat.cast_sub hm1
                      rw [hcast]; push_cast; ring
                    exact h2.trans (mul_le_mul_of_nonneg_right
                      ((hbox (r - (m + 1)) hlt (by omega)).trans hsym.le) (sq_nonneg _))
                  · rw [dite_eq_right (by change ¬ (1 ≤ r - (m + 1)); exact hlt)]
                    rw [zero_apply, norm_zero, zero_pow two_ne_zero]
                    have hp0 : parabolaWeight (m + 2) r = 0 := by
                      have : m + 2 = r + 1 := by omega
                      rw [this]; unfold parabolaWeight; push_cast; ring
                    rw [hp0, zero_mul]
                have hparab_step : parabolaWeight (m + 1) r + ((r : ℝ) / 2 - ((m + 1 : ℕ) : ℝ)) =
                    parabolaWeight (m + 2) r := by
                  unfold parabolaWeight; push_cast; ring
                have hH_eq : RCLike.re ⟪(-H) ((Z ^ (m + 1)) w), (Z ^ (m + 1)) w⟫_ℂ =
                    ((r : ℝ) / 2 - ((m + 1 : ℕ) : ℝ)) * ‖(Z ^ (m + 1)) w‖ ^ 2 := by
                  nlinarith [hH_ge, hH_id, hZa_norm, hnext_up, hparab_step]
                have hH_eig := (re_inner_ge_and_eq_eig_of_zero_below hSpecProj hnegH_sa (hup_zero_below (m + 1))).2 hH_eq
                refine ⟨hH_eig, fun hlt => ?_⟩
                have hnorm_next : ‖(Z ^ (m + 2)) w‖ ^ 2 =
                    parabolaWeight (m + 2) r * ‖(Z ^ (m + 1)) w‖ ^ 2 := by
                  nlinarith [hH_eq, hH_id, hZa_norm, hparab_step]
                refine ⟨hnorm_next, ?_⟩
                have hst : (Z ^ (m + 2)) w = Z ((Z ^ (m + 1)) w) := by rw [pow_succ']; rfl
                have hZa_next : (Z†) ((Z ^ (m + 2)) w) = (-H) ((Z ^ (m + 1)) w) + Z ((Z†) ((Z ^ (m + 1)) w)) := by
                  rw [hst]; dsimp [H, opBracketC]
                  rw [neg_sub, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, sub_add_cancel]
                have hst1 : Z ((Z ^ m) w) = (Z ^ (m + 1)) w := by rw [pow_succ']; rfl
                rw [hZa_next, hH_eig, hZam1, map_smul, hst1, ← add_smul]
                congr 1; rw [← Complex.ofReal_add, add_comm, hparab_step]
            -- Thus `w₀ := (Z ^ r) w ∈ V0` and `‖w₀‖ > 0`!
            have hw₀_V0 : (Z ^ r) w ∈ V0 := by
              refine ⟨by simpa using hup_proj r le_rfl, ?_⟩
              have h1 := (hup_ind r le_rfl).1
              have h2 : (r : ℝ) / 2 - (r : ℝ) = -((r : ℝ) / 2) := by ring
              rw [h2, neg_apply] at h1
              have := congrArg Neg.neg h1
              simpa using this
            have hw₀_ne : (Z ^ r) w ≠ 0 := by
              have hpos_m : ∀ m : ℕ, m ≤ r → 0 < ‖(Z ^ m) w‖ ^ 2 := by
                intro m
                induction m with
                | zero => intro _; simpa using sq_pos_of_pos (norm_pos_iff.2 hne)
                | succ m ih =>
                  intro hm
                  rw [((hup_ind m (by omega)).2 (by omega)).1]
                  exact mul_pos (hp_pos (m + 1) (by omega) hm) (ih (by omega))
              intro h0; have := hpos_m r le_rfl; rw [h0, norm_zero, zero_pow two_ne_zero] at this
              exact lt_irrefl 0 this
            -- Compute `⟪v, (Z†)^r ((Z^r) w)⟫_ℂ = ‖(Z^r) w‖² > 0`, contradicting `(Z†)^r ((Z^r) w) ∈ V r ⊆ ran P_S` and `P_S v = 0`!
            have hmem_Vr : ((Z†) ^ r) ((Z ^ r) w) ∈ V ⟨r, by omega⟩ := ⟨(Z ^ r) w, hw₀_V0, rfl⟩
            have hPS_fix := hPS_fix_Vj ⟨r, by omega⟩ _ hmem_Vr
            have hinner0 : ⟪((Z†) ^ r) ((Z ^ r) w), v⟫_ℂ = 0 := by
              rw [← hPS_fix, ← ContinuousLinearMap.adjoint_inner_right, hPS_sa, hPv0, inner_zero_right]
            have hinner_pos : ⟪((Z†) ^ r) ((Z ^ r) w), v⟫_ℂ = ((‖(Z ^ r) w‖ ^ 2 : ℝ) : ℂ) := by
              have hPr : G.proj ⟨r, by omega⟩ (((Z†) ^ r) ((Z ^ r) w)) = ((Z†) ^ r) ((Z ^ r) w) :=
                (hladder ((Z ^ r) w) hw₀_V0 r le_rfl).1
              rw [← hPr, ← ContinuousLinearMap.adjoint_inner_right, G.sa]
              change ⟪((Z†) ^ r) ((Z ^ r) w), w⟫_ℂ = _
              have hadj_pow : ∀ m : ℕ, ((Z†) ^ m)† = Z ^ m := fun m => by
                induction m with
                | zero => simpa using adjoint_one_eq (𝕜 := ℂ) (H := ℋ)
                | succ m ih => rw [pow_succ, pow_succ', adjoint_mul_eq, ih, ContinuousLinearMap.adjoint_adjoint]
              rw [← ContinuousLinearMap.adjoint_inner_right, hadj_pow r,
                inner_self_eq_ofReal_norm_sq]
            rw [hinner_pos] at hinner0
            have h0 : ‖(Z ^ r) w‖ ^ 2 = 0 := by exact_mod_cast hinner0
            exact hw₀_ne (norm_eq_zero.1 (sq_eq_zero_iff.1 h0))
        · -- Interior `1 ≤ i.1 ≤ r - 1`: directly contradicted by `ladder_rigidity_no_interior_eig`!
          have hno := ladder_rigidity_no_interior_eig hArv hSpecProj hr G hZ_sd
            (lam := (r : ℝ) / 2) (δ := 1) le_rfl zero_le_one
            (by
              have hrp : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
              have h1 : (2 / (r : ℝ)) * ((r : ℝ) / 2) = 1 := by field_simp [hrp.ne']
              linarith)
            hArvZ (k := i.1) (by omega) (by omega) hne hPi_fix
          rcases hcomp_eig i with h | h
          · exact hno.1 h
          · exact hno.2 (by simpa [Complex.ofReal_neg] using h)
    calc v = (1 : ℋ →L[ℂ] ℋ) v := (one_apply_eq_self v).symm
      _ = (∑ i : Fin (r + 1), G.proj i) v := by rw [G.sum_one]
      _ = ∑ i : Fin (r + 1), G.proj i v := by rw [FunLike.coe_sum, Finset.sum_apply]
      _ = 0 := Finset.sum_eq_zero fun i _ => hall0 i
  refine ⟨P_S, hPS_idem, hPS_sa, hPS_Z_comm, hPS_H_comm, hPS_su2, hexhaust, ?_⟩
  rintro ⟨v, hv_ne, heig⟩ hPS0
  exact hv_ne (hexhaust v (by rw [hPS0, zero_apply]) heig)

end GradedFlowAndLadder

end MicrotransitiveBanachSpacesAreHilbert.Problem15

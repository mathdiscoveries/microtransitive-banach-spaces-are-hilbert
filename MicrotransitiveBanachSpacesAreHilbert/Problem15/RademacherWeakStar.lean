/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic

/-!
# Problem 1.5 — Weak*-Gâteaux Differentiability of Locally Lipschitz Multilinear Maps (`C3`, Half A)

This module proves `ExistsWeakStarGateauxMultilinear.{u}` (Aronszajn 1976 / Mankiewicz 1973,
existential weak*-Gâteaux form) in pure-kernel Lean 4 (`0 sorry`, `0 warnings`, standard axioms
`[propext, Classical.choice, Quot.sound]` only): every locally Lipschitz map from a nonempty open
subset `U` of a separable real Banach space `X` into bounded `n`-linear forms on `X` admits a point
`x ∈ U` and a bounded `(n + 1)`-linear form `D` such that
`HasDerivAt (fun t : ℝ => g (x + t • v) w) (D (Fin.cons v w)) 0` for all `v : X` and `w : Fin n → X`.

## Proof Overview
1. **Measurability & finite-dimensional directional Rademacher (`FinDimRademacher`):**
   - Characterize differentiability at `0` of continuous 1D slices via a countable rational Cauchy
     condition, giving explicit Borel measurability (`F_σδ`) of the directional differentiability
     and directional linearity events on `(Fin N → ℝ) × Ω`.
   - Derive directional linearity `D_v F s = ∑ i, v i * ∂_i F s` for `volume`-a.e. `s` directly
     from Mathlib's finite-dimensional Rademacher theorem (`LipschitzWith.ae_differentiableAt`).
2. **Countable product uniform measure on the Hilbert cube (`HilbertCubeLift`):**
   - Pick a countable dense sequence `d : ℕ → X` and normalize `e k := (1 + ‖d k‖)⁻¹ • d k` (`‖e k‖ ≤ 1`),
     whose `ℚ`-span is dense in `X`.
   - Equip `ℕ → ℝ` with `cubeMeasure := Measure.infinitePi unifMeasure` where `unifMeasure k` is
     uniform on `[-2^{-(k+1)}, 2^{-(k+1)}]`, and clamp coordinates into `[-2^{-(k+1)}, 2^{-(k+1)}]` so
     `ι t := x₀ + (r / 4) • ∑' k, clamp (a k) (t k) • e k` maps all of `ℕ → ℝ` continuously into
     `Metric.ball x₀ (r / 2)` with globally Lipschitz finite-dimensional slices.
   - Split `cubeMeasure` via `splitEquiv N : (ℕ → ℝ) ≃ᵐ (Fin N → ℝ) × (ℕ → ℝ)` (proved measure-preserving
     via `Measure.eq_infinitePi` and `Measure.infinitePi_pi`), apply Fubini to the Borel-measurable
     directional-linearity sets, and intersect over the countable family `(w, N, c)` and `k` to obtain
     `t*` with `x := ι t* ∈ Metric.ball x₀ (r / 2) ⊆ U`.
3. **Two-step uniform `ε/3` extension (`UniformExtension`):**
   - Extend `HasDerivAt` uniformly from the dense `ℚ`-span of `e` to all `v : X` for each dense tuple
     `d ∘ w`, obtaining continuous additive directional derivatives in `v`.
   - Using a telescoping bound for `ContinuousMultilinearMap`, extend uniformly in `w` from dense
     tuples `d ∘ w` to all `w : Fin n → X`, and package the resulting bounded `(n + 1)`-linear form
     via `MultilinearMap.mkContinuous`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter MeasureTheory Topology
open scoped NNReal

/-- Existence of a weak*-Gâteaux differentiability point for a locally Lipschitz map from an open
subset of a separable real Banach space into bounded `n`-linear forms (Aronszajn 1976 /
Mankiewicz 1973, existential form). -/
def ExistsWeakStarGateauxMultilinear.{u} : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (n : ℕ) (U : Set X) (_hU : IsOpen U) (_hUne : U.Nonempty)
    (g : X → ContinuousMultilinearMap ℝ (fun _ : Fin n => X) ℝ)
    (_hg : ∀ x ∈ U, ∃ r > 0, ∃ L : NNReal, LipschitzOnWith L g (Metric.ball x r)),
    ∃ x ∈ U, ∃ D : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => X) ℝ,
      ∀ (v : X) (w : Fin n → X),
        HasDerivAt (fun t : ℝ => g (x + t • v) w) (D (Fin.cons v w)) 0

/-! ### Section 1: Measurability & Finite-Dimensional Directional Rademacher -/

section FinDimRademacher

/-- Directional derivative along `v` at `s`. -/
private noncomputable def dirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → ℝ) (v s : E) : ℝ :=
  deriv (fun t : ℝ => F (s + t • v)) 0

/-- Sufficient countable rational Cauchy condition for differentiability at `0` of a continuous
function `h : ℝ → ℝ`. -/
private lemma differentiableAt_zero_of_rat_cauchy {h : ℝ → ℝ} (hh : Continuous h)
    (hcauchy : ∀ k : ℕ, ∃ m : ℕ, ∀ q₁ q₂ : ℚ,
      0 < |(q₁ : ℝ)| → |(q₁ : ℝ)| < ((m : ℝ) + 1)⁻¹ →
      0 < |(q₂ : ℝ)| → |(q₂ : ℝ)| < ((m : ℝ) + 1)⁻¹ →
      |(q₁ : ℝ)⁻¹ * (h q₁ - h 0) - (q₂ : ℝ)⁻¹ * (h q₂ - h 0)| ≤ ((k : ℝ) + 1)⁻¹) :
    DifferentiableAt ℝ h 0 := by
  have hslope : ∀ t : ℝ, slope h 0 t = t⁻¹ * (h t - h 0) := fun t => by
    simp [slope_def_field, div_eq_inv_mul]
  have hreal : ∀ k : ℕ, ∃ m : ℕ, ∀ t₁ t₂ : ℝ,
      0 < |t₁| → |t₁| < ((m : ℝ) + 1)⁻¹ →
      0 < |t₂| → |t₂| < ((m : ℝ) + 1)⁻¹ →
      |t₁⁻¹ * (h t₁ - h 0) - t₂⁻¹ * (h t₂ - h 0)| ≤ ((k : ℝ) + 1)⁻¹ := by
    intro k
    obtain ⟨m, hm⟩ := hcauchy k
    refine ⟨m, fun t₁ t₂ ht1_pos ht1_lt ht2_pos ht2_lt => ?_⟩
    let Q : ℝ → ℝ := fun t => t⁻¹ * (h t - h 0)
    have hQ_cont : ∀ t : ℝ, t ≠ 0 → ContinuousAt Q t := fun t ht =>
      (continuousAt_id.inv₀ ht).mul (hh.continuousAt.sub continuousAt_const)
    have ht1_ne : t₁ ≠ 0 := abs_pos.mp ht1_pos
    have ht2_ne : t₂ ≠ 0 := abs_pos.mp ht2_pos
    have hpair_cont : ContinuousAt (fun p : ℝ × ℝ => |Q p.1 - Q p.2|) (t₁, t₂) :=
      ((ContinuousAt.comp (f := Prod.fst) (g := Q) (hQ_cont t₁ ht1_ne) continuousAt_fst).sub
        (ContinuousAt.comp (f := Prod.snd) (g := Q) (hQ_cont t₂ ht2_ne) continuousAt_snd)).abs
    have happrox : ∀ t : ℝ, 0 < |t| → |t| < ((m : ℝ) + 1)⁻¹ →
        ∃ seq : ℕ → ℚ, Tendsto (fun j => (seq j : ℝ)) atTop (𝓝 t) ∧
          ∀ j, 0 < |(seq j : ℝ)| ∧ |(seq j : ℝ)| < ((m : ℝ) + 1)⁻¹ := by
      intro t ht_pos ht_lt
      let δt : ℝ := min (|t| / 2) ((((m : ℝ) + 1)⁻¹ - |t|) / 2)
      have hδt_pos : 0 < δt := lt_min (by linarith) (by linarith)
      have hex : ∀ j : ℕ, ∃ q : ℚ, |(q : ℝ) - t| < min δt (((j : ℝ) + 1)⁻¹) := fun j => by
        have hε : 0 < min δt (((j : ℝ) + 1)⁻¹) := lt_min hδt_pos (inv_pos.mpr (Nat.cast_add_one_pos j))
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
          (by linarith : t - min δt (((j : ℝ) + 1)⁻¹) < t + min δt (((j : ℝ) + 1)⁻¹))
        exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
      choose seq hseq using hex
      refine ⟨seq, ?_, fun j => ?_⟩
      · rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
        refine ⟨J, fun j hj => ?_⟩
        rw [Real.dist_eq]
        have h1 : ((j : ℝ) + 1)⁻¹ ≤ ((J : ℝ) + 1)⁻¹ :=
          inv_anti₀ (Nat.cast_add_one_pos J) (by exact_mod_cast Nat.add_le_add_right hj 1)
        have h2 : ((J : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hJ
        exact (hseq j).trans_le ((min_le_right _ _).trans (h1.trans h2.le))
      · have hsub : |(seq j : ℝ) - t| < δt := (hseq j).trans_le (min_le_left _ _)
        have hdiff := abs_sub_abs_le_abs_sub (seq j : ℝ) t
        have h1 : δt ≤ |t| / 2 := min_le_left _ _
        have h2 : δt ≤ (((m : ℝ) + 1)⁻¹ - |t|) / 2 := min_le_right _ _
        exact ⟨by linarith [abs_sub_abs_le_abs_sub t (seq j : ℝ), abs_sub_comm (seq j : ℝ) t],
          by linarith⟩
    obtain ⟨s₁, hs1_t, hs1_in⟩ := happrox t₁ ht1_pos ht1_lt
    obtain ⟨s₂, hs2_t, hs2_in⟩ := happrox t₂ ht2_pos ht2_lt
    have htend : Tendsto (fun j => |Q (s₁ j) - Q (s₂ j)|) atTop (𝓝 |Q t₁ - Q t₂|) :=
      hpair_cont.tendsto.comp (hs1_t.prodMk_nhds hs2_t)
    exact le_of_tendsto htend (Eventually.of_forall fun j =>
      hm (s₁ j) (s₂ j) (hs1_in j).1 (hs1_in j).2 (hs2_in j).1 (hs2_in j).2)
  have hcauchy_seq :
      CauchySeq (fun j : ℕ => (((j : ℝ) + 1)⁻¹)⁻¹ * (h (((j : ℝ) + 1)⁻¹) - h 0)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := hreal k
    refine ⟨m + 1, fun j₁ hj₁ j₂ hj₂ => ?_⟩
    rw [Real.dist_eq]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := Nat.cast_add_one_pos m
    have hinv1_pos : (0 : ℝ) < ((j₁ : ℝ) + 1)⁻¹ := inv_pos.mpr (Nat.cast_add_one_pos j₁)
    have hinv2_pos : (0 : ℝ) < ((j₂ : ℝ) + 1)⁻¹ := inv_pos.mpr (Nat.cast_add_one_pos j₂)
    have hpos1 : (0 : ℝ) < |((j₁ : ℝ) + 1)⁻¹| := by rwa [abs_of_pos hinv1_pos]
    have hpos2 : (0 : ℝ) < |((j₂ : ℝ) + 1)⁻¹| := by rwa [abs_of_pos hinv2_pos]
    have hlt1_nat : m + 1 < j₁ + 1 :=
      Nat.add_lt_add_right (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hj₁) 1
    have hlt2_nat : m + 1 < j₂ + 1 :=
      Nat.add_lt_add_right (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hj₂) 1
    have hlt1 : |((j₁ : ℝ) + 1)⁻¹| < ((m : ℝ) + 1)⁻¹ := by
      rw [abs_of_pos hinv1_pos]
      exact inv_strictAnti₀ hm_pos (by exact_mod_cast hlt1_nat)
    have hlt2 : |((j₂ : ℝ) + 1)⁻¹| < ((m : ℝ) + 1)⁻¹ := by
      rw [abs_of_pos hinv2_pos]
      exact inv_strictAnti₀ hm_pos (by exact_mod_cast hlt2_nat)
    exact (hm _ _ hpos1 hlt1 hpos2 hlt2).trans_lt (by simpa [one_div] using hk)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy_seq
  suffices HasDerivAt h L 0 from this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr (fun t => (hslope t).symm) ?_
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨m, hm⟩ := hreal k
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨J, hJ⟩ := hL (ε / 2) (half_pos hε)
  let j₀ := max J (m + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := Nat.cast_add_one_pos m
  refine ⟨((m : ℝ) + 1)⁻¹, inv_pos.mpr hm_pos, ?_⟩
  intro t ht_ne ht_lt
  rw [Real.dist_eq, sub_zero] at ht_lt
  rw [Real.dist_eq]
  have hpos_t : 0 < |t| := abs_pos.mpr ht_ne
  have hinvj_pos : (0 : ℝ) < ((j₀ : ℝ) + 1)⁻¹ := inv_pos.mpr (Nat.cast_add_one_pos j₀)
  have hpos_j : (0 : ℝ) < |((j₀ : ℝ) + 1)⁻¹| := by rwa [abs_of_pos hinvj_pos]
  have hlt_j : |((j₀ : ℝ) + 1)⁻¹| < ((m : ℝ) + 1)⁻¹ := by
    rw [abs_of_pos hinvj_pos]
    have hle : m + 1 ≤ j₀ := le_max_right J (m + 1)
    have hlt_nat : m + 1 < j₀ + 1 :=
      Nat.add_lt_add_right (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hle) 1
    exact inv_strictAnti₀ hm_pos (by exact_mod_cast hlt_nat)
  have h1 := hm t (((j₀ : ℝ) + 1)⁻¹) hpos_t ht_lt hpos_j hlt_j
  have h2 := hJ j₀ (le_max_left J (m + 1))
  rw [Real.dist_eq] at h2
  have h3 : ((k : ℝ) + 1)⁻¹ < ε / 2 := by simpa [one_div] using hk
  have htri := abs_sub_le (t⁻¹ * (h t - h 0))
    ((((j₀ : ℝ) + 1)⁻¹)⁻¹ * (h (((j₀ : ℝ) + 1)⁻¹) - h 0)) L
  linarith

/-- For a continuous function `h : ℝ → ℝ`, differentiability at `0` is equivalent to the countable
rational Cauchy condition on difference quotients near `0`. -/
private lemma differentiableAt_zero_iff_rat_cauchy {h : ℝ → ℝ} (hh : Continuous h) :
    DifferentiableAt ℝ h 0 ↔
      ∀ k : ℕ, ∃ m : ℕ, ∀ q₁ q₂ : ℚ,
        0 < |(q₁ : ℝ)| → |(q₁ : ℝ)| < ((m : ℝ) + 1)⁻¹ →
        0 < |(q₂ : ℝ)| → |(q₂ : ℝ)| < ((m : ℝ) + 1)⁻¹ →
        |(q₁ : ℝ)⁻¹ * (h q₁ - h 0) - (q₂ : ℝ)⁻¹ * (h q₂ - h 0)| ≤ ((k : ℝ) + 1)⁻¹ := by
  have hslope : ∀ t : ℝ, slope h 0 t = t⁻¹ * (h t - h 0) := fun t => by
    simp [slope_def_field, div_eq_inv_mul]
  constructor
  · intro hdiff k
    let L : ℝ := deriv h 0
    have hL' : HasDerivAt h L 0 := hdiff.hasDerivAt
    have htend : Tendsto (fun t : ℝ => t⁻¹ * (h t - h 0)) (𝓝[≠] 0) (𝓝 L) :=
      (hasDerivAt_iff_tendsto_slope.mp hL').congr fun t => hslope t
    have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ / 2 := by positivity
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ, hδ_pos, hδ⟩ := htend (((k : ℝ) + 1)⁻¹ / 2) hpos
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨m, fun q₁ q₂ hq1_pos hq1_lt hq2_pos hq2_lt => ?_⟩
    have hq1_ne : (q₁ : ℝ) ≠ 0 := abs_pos.mp hq1_pos
    have hq2_ne : (q₂ : ℝ) ≠ 0 := abs_pos.mp hq2_pos
    have hq1_δ : dist (q₁ : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      exact hq1_lt.trans (by simpa [one_div] using hm)
    have hq2_δ : dist (q₂ : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      exact hq2_lt.trans (by simpa [one_div] using hm)
    have h1 := hδ hq1_ne hq1_δ
    have h2 := hδ hq2_ne hq2_δ
    rw [Real.dist_eq] at h1 h2
    have htri := abs_sub_le ((q₁ : ℝ)⁻¹ * (h q₁ - h 0)) L ((q₂ : ℝ)⁻¹ * (h q₂ - h 0))
    rw [abs_sub_comm L] at htri
    linarith
  · exact differentiableAt_zero_of_rat_cauchy hh

/-- For a continuous function `Φ : E × Ω → ℝ`, the set of pairs `(s, y)` where
`t ↦ Φ (s + t • v, y)` is differentiable at `0` is Borel-measurable. -/
private lemma measurableSet_directional_differentiableAt
    {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology E]
    [SecondCountableTopology Ω]
    {Φ : E × Ω → ℝ} (hΦ : Continuous Φ) (v : E) :
    MeasurableSet {p : E × Ω | DifferentiableAt ℝ (fun t : ℝ => Φ (p.1 + t • v, p.2)) 0} := by
  have heq : {p : E × Ω | DifferentiableAt ℝ (fun t : ℝ => Φ (p.1 + t • v, p.2)) 0} =
      ⋂ k : ℕ, ⋃ m : ℕ, ⋂ q₁ : ℚ, ⋂ q₂ : ℚ,
        ⋂ (_ : 0 < |(q₁ : ℝ)|), ⋂ (_ : |(q₁ : ℝ)| < ((m : ℝ) + 1)⁻¹),
        ⋂ (_ : 0 < |(q₂ : ℝ)|), ⋂ (_ : |(q₂ : ℝ)| < ((m : ℝ) + 1)⁻¹),
          {p : E × Ω | |(q₁ : ℝ)⁻¹ * (Φ (p.1 + (q₁ : ℝ) • v, p.2) - Φ p) -
            (q₂ : ℝ)⁻¹ * (Φ (p.1 + (q₂ : ℝ) • v, p.2) - Φ p)| ≤ ((k : ℝ) + 1)⁻¹} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    have hcont_slice : Continuous (fun t : ℝ => Φ (p.1 + t • v, p.2)) :=
      hΦ.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const)
    simpa [zero_smul, add_zero] using differentiableAt_zero_iff_rat_cauchy hcont_slice
  rw [heq]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun q₁ => MeasurableSet.iInter fun q₂ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  have hc1 : Continuous (fun p : E × Ω => Φ (p.1 + (q₁ : ℝ) • v, p.2)) :=
    hΦ.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
  have hc2 : Continuous (fun p : E × Ω => Φ (p.1 + (q₂ : ℝ) • v, p.2)) :=
    hΦ.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
  have hcm : Continuous (fun p : E × Ω =>
      |(q₁ : ℝ)⁻¹ * (Φ (p.1 + (q₁ : ℝ) • v, p.2) - Φ p) -
        (q₂ : ℝ)⁻¹ * (Φ (p.1 + (q₂ : ℝ) • v, p.2) - Φ p)|) :=
    ((continuous_const.mul (hc1.sub hΦ)).sub (continuous_const.mul (hc2.sub hΦ))).abs
  exact (isClosed_le hcm continuous_const).measurableSet

/-- For a continuous `Φ : (Fin N → ℝ) × Ω → ℝ` and direction `v : Fin N → ℝ`, the set of pairs
`(s, y)` where `t ↦ Φ (s + t • v, y)` and all coordinate slices are differentiable at `0` AND
`D_v Φ = ∑ i, v i * ∂_i Φ` is Borel-measurable. -/
private lemma measurableSet_directional_linear
    {N : ℕ} {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [SecondCountableTopology Ω]
    {Φ : (Fin N → ℝ) × Ω → ℝ} (hΦ : Continuous Φ) (v : Fin N → ℝ) :
    MeasurableSet {p : (Fin N → ℝ) × Ω |
      DifferentiableAt ℝ (fun t : ℝ => Φ (p.1 + t • v, p.2)) 0 ∧
      (∀ i : Fin N, DifferentiableAt ℝ (fun t : ℝ => Φ (p.1 + t • Pi.single i 1, p.2)) 0) ∧
      deriv (fun t : ℝ => Φ (p.1 + t • v, p.2)) 0 =
        ∑ i : Fin N, v i * deriv (fun t : ℝ => Φ (p.1 + t • Pi.single i 1, p.2)) 0} := by
  let S_diff : Set ((Fin N → ℝ) × Ω) :=
    {p | DifferentiableAt ℝ (fun t : ℝ => Φ (p.1 + t • v, p.2)) 0} ∩
    ⋂ i : Fin N, {p | DifferentiableAt ℝ (fun t : ℝ => Φ (p.1 + t • Pi.single i 1, p.2)) 0}
  have hS_diff : MeasurableSet S_diff :=
    (measurableSet_directional_differentiableAt hΦ v).inter
      (MeasurableSet.iInter fun i => measurableSet_directional_differentiableAt hΦ (Pi.single i 1))
  let q_v : ℕ → (Fin N → ℝ) × Ω → ℝ := fun m p =>
    ((m : ℝ) + 1) * (Φ (p.1 + ((m : ℝ) + 1)⁻¹ • v, p.2) - Φ p)
  let q_i : Fin N → ℕ → (Fin N → ℝ) × Ω → ℝ := fun i m p =>
    ((m : ℝ) + 1) * (Φ (p.1 + ((m : ℝ) + 1)⁻¹ • Pi.single i 1, p.2) - Φ p)
  let S_eq : Set ((Fin N → ℝ) × Ω) :=
    ⋂ k : ℕ, ⋃ M : ℕ, ⋂ m : ℕ, ⋂ (_ : M ≤ m),
      {p | |q_v m p - ∑ i : Fin N, v i * q_i i m p| ≤ ((k : ℝ) + 1)⁻¹}
  have hS_eq : MeasurableSet S_eq := by
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun M =>
      MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_
    have hqv : Continuous (q_v m) :=
      continuous_const.mul ((hΦ.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub hΦ)
    have hqi : ∀ i : Fin N, Continuous (q_i i m) := fun i =>
      continuous_const.mul ((hΦ.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub hΦ)
    have hc : Continuous (fun p => |q_v m p - ∑ i : Fin N, v i * q_i i m p|) :=
      (hqv.sub (continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (hqi i))).abs
    exact (isClosed_le hc continuous_const).measurableSet
  have heq : {p : (Fin N → ℝ) × Ω |
      DifferentiableAt ℝ (fun t : ℝ => Φ (p.1 + t • v, p.2)) 0 ∧
      (∀ i : Fin N, DifferentiableAt ℝ (fun t : ℝ => Φ (p.1 + t • Pi.single i 1, p.2)) 0) ∧
      deriv (fun t : ℝ => Φ (p.1 + t • v, p.2)) 0 =
        ∑ i : Fin N, v i * deriv (fun t : ℝ => Φ (p.1 + t • Pi.single i 1, p.2)) 0} =
      S_diff ∩ S_eq := by
    ext p
    simp only [S_diff, S_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    have hlim : ∀ (u : Fin N → ℝ),
        DifferentiableAt ℝ (fun t : ℝ => Φ (p.1 + t • u, p.2)) 0 →
        Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (Φ (p.1 + ((m : ℝ) + 1)⁻¹ • u, p.2) - Φ p))
          atTop (𝓝 (deriv (fun t : ℝ => Φ (p.1 + t • u, p.2)) 0)) := by
      intro u hu
      have h1 := hasDerivAt_iff_tendsto_slope.mp hu.hasDerivAt
      have hstep : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun m => by simp [one_div]),
          Eventually.of_forall fun m => inv_ne_zero (by positivity)⟩
      have h2 := h1.comp hstep
      refine h2.congr fun m => ?_
      simp [slope_def_field, zero_smul, add_zero, div_eq_inv_mul]
    constructor
    · rintro ⟨hv, hi, hlin⟩
      refine ⟨⟨hv, hi⟩, fun k => ?_⟩
      have htv := hlim v hv
      have hti : Tendsto (fun m => ∑ i : Fin N, v i * q_i i m p) atTop
          (𝓝 (∑ i : Fin N, v i * deriv (fun t : ℝ => Φ (p.1 + t • Pi.single i 1, p.2)) 0)) :=
        tendsto_finsetSum Finset.univ fun i _ => (hlim (Pi.single i 1) (hi i)).const_mul (v i)
      have hsub : Tendsto (fun m => q_v m p - ∑ i : Fin N, v i * q_i i m p) atTop (𝓝 0) := by
        simpa [hlin, sub_self] using htv.sub hti
      rw [Metric.tendsto_atTop] at hsub
      obtain ⟨M, hM⟩ := hsub (((k : ℝ) + 1)⁻¹) (by positivity)
      exact ⟨M, fun m hm => by simpa [Real.dist_eq, sub_zero] using (hM m hm).le⟩
    · rintro ⟨⟨hv, hi⟩, hzero⟩
      refine ⟨hv, hi, ?_⟩
      have htv := hlim v hv
      have hti : Tendsto (fun m => ∑ i : Fin N, v i * q_i i m p) atTop
          (𝓝 (∑ i : Fin N, v i * deriv (fun t : ℝ => Φ (p.1 + t • Pi.single i 1, p.2)) 0)) :=
        tendsto_finsetSum Finset.univ fun i _ => (hlim (Pi.single i 1) (hi i)).const_mul (v i)
      have hsub := htv.sub hti
      have hsub0 : Tendsto (fun m => q_v m p - ∑ i : Fin N, v i * q_i i m p) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨M, hM⟩ := hzero k
        exact ⟨M, fun m hm => by
          rw [Real.dist_eq, sub_zero]
          exact (hM m hm).trans_lt (by simpa [one_div] using hk)⟩
      exact sub_eq_zero.mp (tendsto_nhds_unique hsub hsub0)
  rw [heq]
  exact hS_diff.inter hS_eq

/-- Finite-dimensional directional Rademacher linearity via Mathlib's `LipschitzWith.ae_differentiableAt`:
for any globally Lipschitz `F : (Fin N → ℝ) → ℝ` and direction `v : Fin N → ℝ`, at `volume`-a.e. `s`
the directional derivative along `v` and along each basis vector exists and satisfies
`D_v F s = ∑ i, v i * ∂_i F s`. -/
private lemma lipschitzWith_ae_directional_linear {N : ℕ} {K : NNReal}
    {F : (Fin N → ℝ) → ℝ} (hF : LipschitzWith K F) (v : Fin N → ℝ) :
    ∀ᵐ s ∂(volume : Measure (Fin N → ℝ)),
      DifferentiableAt ℝ (fun t : ℝ => F (s + t • v)) 0 ∧
      (∀ i : Fin N, DifferentiableAt ℝ (fun t : ℝ => F (s + t • Pi.single i 1)) 0) ∧
      dirDeriv F v s = ∑ i : Fin N, v i * dirDeriv F (Pi.single i 1) s := by
  filter_upwards [hF.ae_differentiableAt (μ := volume)] with s hs
  have hline : ∀ u : Fin N → ℝ,
      HasDerivAt (fun t : ℝ => F (s + t • u)) (fderiv ℝ F s u) 0 := fun u => by
    have hγ : HasDerivAt (fun t : ℝ => s + t • u) u (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add s
    have hF0 : HasFDerivAt F (fderiv ℝ F s) (s + (0 : ℝ) • u) := by
      simpa [zero_smul, add_zero] using hs.hasFDerivAt
    have hcomp := HasFDerivAt.hasDerivAt (HasFDerivAt.comp (0 : ℝ) hF0 hγ.hasFDerivAt)
    exact hcomp.congr_deriv (by simp [ContinuousLinearMap.comp_apply])
  refine ⟨(hline v).differentiableAt, fun i => (hline (Pi.single i 1)).differentiableAt, ?_⟩
  have hdv : dirDeriv F v s = fderiv ℝ F s v := (hline v).deriv
  have hdi : ∀ i : Fin N, dirDeriv F (Pi.single i 1) s = fderiv ℝ F s (Pi.single i 1) :=
    fun i => (hline (Pi.single i 1)).deriv
  rw [hdv]
  simp_rw [hdi]
  have hv_sum : v = ∑ i : Fin N, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]

end FinDimRademacher

/-! ### Section 2: Countable Product Uniform Measure on the Hilbert Cube -/

section HilbertCubeLift

/-- Radii `a k = 2^{-(k + 1)}` with `∑' k, a k = 1`. -/
private noncomputable def cubeRad (k : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ (k + 1)

private lemma cubeRad_pos (k : ℕ) : 0 < cubeRad k := by unfold cubeRad; positivity

private lemma summable_cubeRad : Summable cubeRad := by
  have h : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have heq : cubeRad = fun k => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ k := funext fun k => by
    simp [cubeRad, pow_succ']
  rw [heq]
  exact h.mul_left ((2 : ℝ)⁻¹)

private lemma tsum_cubeRad : ∑' k : ℕ, cubeRad k = 1 := by
  have h : ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ k = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have h1 : (fun k : ℕ => cubeRad k) = fun k => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ k := by
    funext k; simp [cubeRad, pow_succ']
  rw [h1, tsum_mul_left, h]
  norm_num

/-- 1-Lipschitz clamping of `ℝ` into `[-r, r]`. -/
private noncomputable def clamp (r s : ℝ) : ℝ := max (-r) (min r s)

private lemma abs_clamp_le {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : |clamp r s| ≤ r := by
  rw [abs_le]
  exact ⟨le_max_left (-r) _, max_le (by linarith) (min_le_left r s)⟩

private lemma clamp_eq_self {r s : ℝ} (hs : s ∈ Set.Icc (-r) r) : clamp r s = s := by
  dsimp only [clamp]
  rw [min_eq_right hs.2, max_eq_right hs.1]

private lemma abs_clamp_sub_le (r s₁ s₂ : ℝ) : |clamp r s₁ - clamp r s₂| ≤ |s₁ - s₂| := by
  dsimp only [clamp]
  rw [max_comm (-r) (min r s₁), max_comm (-r) (min r s₂)]
  refine (abs_max_sub_max_le_abs (min r s₁) (min r s₂) (-r)).trans ?_
  rcases le_total r s₁ with h1 | h1 <;> rcases le_total r s₂ with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (by linarith)]
    exact (by linarith : r - s₂ ≤ s₁ - s₂).trans (le_abs_self _)
  · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (by linarith)]
    have hle : r - s₁ ≤ s₂ - s₁ := by linarith
    have habs : s₂ - s₁ ≤ |s₁ - s₂| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · rw [min_eq_right h1, min_eq_right h2]

private lemma continuous_clamp (r : ℝ) : Continuous (clamp r) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Uniform probability measure on `[-cubeRad k, cubeRad k]`. -/
private noncomputable def unifMeasure (k : ℕ) : Measure ℝ :=
  (ENNReal.ofReal (2 * cubeRad k))⁻¹ • volume.restrict (Set.Icc (-cubeRad k) (cubeRad k))

private instance instIsProbabilityMeasure_unifMeasure (k : ℕ) :
    IsProbabilityMeasure (unifMeasure k) := by
  constructor
  have hpos : 0 < 2 * cubeRad k := mul_pos two_pos (cubeRad_pos k)
  simp only [unifMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  have heq : cubeRad k - -cubeRad k = 2 * cubeRad k := by ring
  rw [heq, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

private lemma unifMeasure_Ioo_compl (k : ℕ) :
    unifMeasure k (Set.Ioo (-cubeRad k) (cubeRad k))ᶜ = 0 := by
  have hmeas : MeasurableSet (Set.Ioo (-cubeRad k) (cubeRad k))ᶜ := measurableSet_Ioo.compl
  simp only [unifMeasure, Measure.smul_apply, Measure.restrict_apply hmeas, smul_eq_mul]
  have hsub : (Set.Ioo (-cubeRad k) (cubeRad k))ᶜ ∩ Set.Icc (-cubeRad k) (cubeRad k) ⊆
      ({-cubeRad k, cubeRad k} : Set ℝ) := by
    intro x ⟨hnot, hlo, hhi⟩
    simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hnot with h1 | h2
    · left; linarith
    · right; linarith
  have hvol0 : volume ((Set.Ioo (-cubeRad k) (cubeRad k))ᶜ ∩ Set.Icc (-cubeRad k) (cubeRad k)) = 0 :=
    measure_mono_null hsub ((Set.toFinite ({-cubeRad k, cubeRad k} : Set ℝ)).measure_zero volume)
  rw [hvol0, mul_zero]

/-- Product uniform measure on the Hilbert cube `ℕ → ℝ`. -/
private noncomputable def cubeMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi unifMeasure

private instance instIsProbabilityMeasure_cubeMeasure : IsProbabilityMeasure cubeMeasure := by
  unfold cubeMeasure
  infer_instance

private noncomputable def headMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun i : Fin N => unifMeasure i.1)

private noncomputable def tailMeasure (N : ℕ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun m : ℕ => unifMeasure (m + N))

private instance instIsProbabilityMeasure_headMeasure (N : ℕ) :
    IsProbabilityMeasure (headMeasure N) := by
  unfold headMeasure
  infer_instance

private instance instIsProbabilityMeasure_tailMeasure (N : ℕ) :
    IsProbabilityMeasure (tailMeasure N) := by
  unfold tailMeasure
  infer_instance

/-- Explicit measurable equivalence splitting `ℕ → ℝ` into head `Fin N → ℝ` and tail `ℕ → ℝ`. -/
private def splitEquiv (N : ℕ) : (ℕ → ℝ) ≃ᵐ (Fin N → ℝ) × (ℕ → ℝ) where
  toFun t := (fun i : Fin N => t i.1, fun m : ℕ => t (m + N))
  invFun p k := if h : k < N then p.1 ⟨k, h⟩ else p.2 (k - N)
  left_inv t := by
    funext k
    by_cases h : k < N
    · simp [h]
    · simp only [h, ↓reduceDIte, Nat.sub_add_cancel (not_lt.mp h)]
  right_inv p := by
    ext i
    · simp [i.2]
    · simp [Nat.not_lt.mpr (Nat.le_add_left N i)]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1).prodMk
      (measurable_pi_iff.mpr fun m => measurable_pi_apply (m + N))
  measurable_invFun := measurable_pi_iff.mpr fun k => by
    change Measurable fun p : (Fin N → ℝ) × (ℕ → ℝ) =>
      if h' : k < N then p.1 ⟨k, h'⟩ else p.2 (k - N)
    by_cases h : k < N
    · have heq : (fun p : (Fin N → ℝ) × (ℕ → ℝ) =>
          if h' : k < N then p.1 ⟨k, h'⟩ else p.2 (k - N)) = fun p => p.1 ⟨k, h⟩ :=
        funext fun _ => by simp [h]
      rw [heq]
      exact (measurable_pi_apply (⟨k, h⟩ : Fin N)).comp measurable_fst
    · have heq : (fun p : (Fin N → ℝ) × (ℕ → ℝ) =>
          if h' : k < N then p.1 ⟨k, h'⟩ else p.2 (k - N)) = fun p => p.2 (k - N) :=
        funext fun _ => by simp [h]
      rw [heq]
      exact (measurable_pi_apply (k - N)).comp measurable_snd

private lemma splitEquiv_symm_apply (N : ℕ) (p : (Fin N → ℝ) × (ℕ → ℝ)) (k : ℕ) :
    (splitEquiv N).symm p k = if h : k < N then p.1 ⟨k, h⟩ else p.2 (k - N) := rfl

private lemma continuous_splitEquiv_symm (N : ℕ) : Continuous (splitEquiv N).symm := by
  refine continuous_pi fun k => ?_
  by_cases h : k < N
  · have heq : (fun p : (Fin N → ℝ) × (ℕ → ℝ) => (splitEquiv N).symm p k) =
        fun p => p.1 ⟨k, h⟩ := funext fun _ => by simp [splitEquiv_symm_apply, h]
    rw [heq]
    exact (continuous_apply (⟨k, h⟩ : Fin N)).comp continuous_fst
  · have heq : (fun p : (Fin N → ℝ) × (ℕ → ℝ) => (splitEquiv N).symm p k) =
        fun p => p.2 (k - N) := funext fun _ => by simp [splitEquiv_symm_apply, h]
    rw [heq]
    exact (continuous_apply (k - N)).comp continuous_snd

private lemma headMeasure_eq_smul_restrict (N : ℕ) :
    headMeasure N = (∏ i : Fin N, (ENNReal.ofReal (2 * cubeRad i.1))⁻¹) •
      (volume : Measure (Fin N → ℝ)).restrict
        (Set.univ.pi fun i : Fin N => Set.Icc (-cubeRad i.1) (cubeRad i.1)) := by
  unfold headMeasure
  refine Measure.pi_eq fun A hA => ?_
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hA), smul_eq_mul,
    ← Set.pi_inter_distrib, volume_pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [unifMeasure, Measure.smul_apply, Measure.restrict_apply (hA i), smul_eq_mul]

private lemma headMeasure_eq_zero_of_volume_eq_zero {N : ℕ} {S : Set (Fin N → ℝ)}
    (hS : volume S = 0) : headMeasure N S = 0 := by
  rw [headMeasure_eq_smul_restrict, Measure.smul_apply, smul_eq_mul]
  have hr : (volume : Measure (Fin N → ℝ)).restrict
      (Set.univ.pi fun i : Fin N => Set.Icc (-cubeRad i.1) (cubeRad i.1)) S = 0 :=
    le_antisymm ((Measure.restrict_le_self S).trans_eq hS) bot_le
  rw [hr, mul_zero]

private lemma infinitePi_finset_pi {μ : ℕ → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
    (I : Finset ℕ) (A : ℕ → Set ℝ) (hA : ∀ k ∈ I, MeasurableSet (A k)) :
    Measure.infinitePi μ (Set.pi (I : Set ℕ) A) = ∏ k ∈ I, μ k (A k) := by
  have hpre : Set.pi (I : Set ℕ) A = I.restrict ⁻¹' Set.univ.pi (fun i : I => A i.1) := by
    ext t
    simp [Finset.restrict]
  have hmeas : Measurable (I.restrict : (ℕ → ℝ) → (I → ℝ)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  rw [hpre, ← Measure.map_apply hmeas (MeasurableSet.univ_pi fun i => hA i.1 i.2),
    Measure.infinitePi_map_restrict, Measure.pi_pi]
  exact Finset.prod_coe_sort I (fun k => μ k (A k))

private lemma measurePreserving_splitEquiv (N : ℕ) :
    MeasurePreserving (splitEquiv N) cubeMeasure ((headMeasure N).prod (tailMeasure N)) := by
  have hinv : ((headMeasure N).prod (tailMeasure N)).map (splitEquiv N).symm = cubeMeasure := by
    refine Measure.eq_infinitePi (μ := unifMeasure) fun I A hA => ?_
    rw [Measure.map_apply (splitEquiv N).symm.measurable
      (MeasurableSet.pi I.countable_toSet fun k _ => hA k)]
    let I_head : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i.1 ∈ I
    let I_tail : Finset ℕ := (I.filter fun k => N ≤ k).image fun k => k - N
    let Ahead : Fin N → Set ℝ := fun i => if i.1 ∈ I then A i.1 else Set.univ
    have hpre : (splitEquiv N).symm ⁻¹' (Set.pi (I : Set ℕ) A) =
        (Set.univ.pi Ahead) ×ˢ (Set.pi (I_tail : Set ℕ) (fun m => A (m + N))) := by
      ext ⟨s, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
        forall_true_left, splitEquiv_symm_apply, Ahead, I_tail, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro h
        refine ⟨fun i => ?_, fun m hm => ?_⟩
        · by_cases hi : i.1 ∈ I
          · simp only [hi, ↓reduceIte]
            have h1 := h i.1 hi
            simpa [i.2] using h1
          · simp [hi]
        · rcases hm with ⟨k, ⟨hkI, hkN⟩, rfl⟩
          have h1 := h k hkI
          have hnot : ¬ k < N := not_lt.mpr hkN
          simp only [hnot, ↓reduceDIte] at h1
          simpa [Nat.sub_add_cancel hkN] using h1
      · rintro ⟨h1, h2⟩ k hk
        by_cases hlt : k < N
        · simp only [hlt, ↓reduceDIte]
          have hi := h1 ⟨k, hlt⟩
          simpa [hk] using hi
        · simp only [hlt, ↓reduceDIte]
          have hkN : N ≤ k := not_lt.mp hlt
          have h2' := h2 (k - N) ⟨k, ⟨hk, hkN⟩, rfl⟩
          simpa [Nat.sub_add_cancel hkN] using h2'
    rw [hpre, Measure.prod_prod]
    have hhead_val : headMeasure N (Set.univ.pi Ahead) = ∏ i ∈ I_head, unifMeasure i.1 (A i.1) := by
      rw [headMeasure, Measure.pi_pi]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i.1 ∈ I)]
      have hrest : ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.1 ∉ I),
          unifMeasure i.1 (Ahead i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [Ahead, hi]
      rw [hrest, mul_one]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [I_head, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [Ahead, hi]
    have htail_val : tailMeasure N (Set.pi (I_tail : Set ℕ) (fun m => A (m + N))) =
        ∏ m ∈ I_tail, unifMeasure (m + N) (A (m + N)) := by
      unfold tailMeasure
      exact infinitePi_finset_pi I_tail (fun m => A (m + N)) (fun m _ => hA (m + N))
    rw [hhead_val, htail_val]
    -- Recombine the `< N` and `≥ N` factors of `I`
    rw [← Finset.prod_filter_mul_prod_filter_not I (fun k => k < N)]
    congr 1
    · refine Finset.prod_bij (fun (i : Fin N) _ => i.1)
        (fun i hi => by
          simp only [I_head, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_filter.mpr ⟨hi, i.2⟩)
        (fun i₁ _ i₂ _ h => Fin.ext h)
        (fun k hk => by
          simp only [Finset.mem_filter] at hk
          exact ⟨⟨k, hk.2⟩, by simp [I_head, hk.1], rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.prod_bij (fun m _ => m + N)
        (fun m hm => by
          simp only [I_tail, Finset.mem_image, Finset.mem_filter] at hm
          rcases hm with ⟨k, ⟨hkI, hkN⟩, rfl⟩
          rw [Nat.sub_add_cancel hkN]
          exact Finset.mem_filter.mpr ⟨hkI, not_lt.mpr hkN⟩)
        (fun m₁ _ m₂ _ h => by omega)
        (fun k hk => by
          simp only [Finset.mem_filter, not_lt] at hk
          exact ⟨k - N, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr hk, rfl⟩,
            Nat.sub_add_cancel hk.2⟩)
        (fun _ _ => rfl)
  refine ⟨(splitEquiv N).measurable, ?_⟩
  rw [← hinv, Measure.map_map (splitEquiv N).measurable (splitEquiv N).symm.measurable]
  simp

private lemma cubeMeasure_ae_mem_Ioo :
    ∀ᵐ t : ℕ → ℝ ∂cubeMeasure, ∀ k : ℕ, t k ∈ Set.Ioo (-cubeRad k) (cubeRad k) := by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  have hpre : {t : ℕ → ℝ | ¬ t k ∈ Set.Ioo (-cubeRad k) (cubeRad k)} =
      Set.pi ({k} : Finset ℕ) (fun j => (Set.Ioo (-cubeRad j) (cubeRad j))ᶜ) := by
    ext t; simp
  rw [hpre, cubeMeasure, infinitePi_finset_pi {k} (fun j => (Set.Ioo (-cubeRad j) (cubeRad j))ᶜ)
    (fun _ _ => measurableSet_Ioo.compl)]
  simp [unifMeasure_Ioo_compl]

end HilbertCubeLift

/-! ### Section 3: Uniform `ε/3` Extension & Proof of `ExistsWeakStarGateauxMultilinear` -/

section UniformExtension

/-- Telescoping difference bound for any `ContinuousMultilinearMap ℝ (fun _ : Fin n => X) ℝ`. -/
private lemma continuousMultilinearMap_sub_le.{u} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) ℝ) (w₁ w₂ : Fin n → X) :
    ‖T w₁ - T w₂‖ ≤ ‖T‖ * (n : ℝ) * (max 1 (max ‖w₁‖ ‖w₂‖)) ^ n * ‖w₁ - w₂‖ := by
  let R : ℝ := max 1 (max ‖w₁‖ ‖w₂‖)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 ≤ R := zero_le_one.trans hR1
  have hw1_le : ∀ i : Fin n, ‖w₁ i‖ ≤ R := fun i =>
    (norm_le_pi_norm w₁ i).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hw2_le : ∀ i : Fin n, ‖w₂ i‖ ≤ R := fun i =>
    (norm_le_pi_norm w₂ i).trans ((le_max_right _ _).trans (le_max_right _ _))
  let hyb : ℕ → Fin n → X := fun k i => if i.1 < k then w₁ i else w₂ i
  have h0 : hyb 0 = w₂ := funext fun i => by simp [hyb]
  have hn : hyb n = w₁ := funext fun i => by simp [hyb, i.2]
  have htel : T w₁ - T w₂ = ∑ k ∈ Finset.range n, (T (hyb (k + 1)) - T (hyb k)) := by
    rw [Finset.sum_range_sub (fun k => T (hyb k)) n, hn, h0]
  rw [htel]
  refine (norm_sum_le _ _).trans ?_
  have hstep : ∀ k ∈ Finset.range n,
      ‖T (hyb (k + 1)) - T (hyb k)‖ ≤ ‖T‖ * R ^ n * ‖w₁ - w₂‖ := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    let j : Fin n := ⟨k, hkn⟩
    have hupd1 : hyb (k + 1) = Function.update (hyb k) j (w₁ j) := by
      ext i
      by_cases hij : i = j
      · rw [hij]; simp [hyb, j]
      · have hne : i.1 ≠ k := fun h => hij (Fin.ext h)
        have hlt_iff : i.1 < k + 1 ↔ i.1 < k := by omega
        simp [hyb, Function.update, hij, hlt_iff]
    have hupd2 : hyb k = Function.update (hyb k) j (w₂ j) := by
      ext i
      by_cases hij : i = j
      · rw [hij]; simp [hyb, j]
      · simp [Function.update, hij]
    have hsub : T (hyb (k + 1)) - T (hyb k) =
        T (Function.update (hyb k) j (w₁ j - w₂ j)) := by
      have h1 : T (hyb (k + 1)) = T (Function.update (hyb k) j (w₁ j)) := congrArg T hupd1
      have h2 : T (hyb k) = T (Function.update (hyb k) j (w₂ j)) := congrArg T hupd2
      rw [h1, h2]
      exact (T.map_update_sub (hyb k) j (w₁ j) (w₂ j)).symm
    rw [hsub]
    refine (T.le_opNorm _).trans ?_
    have hprod : ∏ i : Fin n, ‖Function.update (hyb k) j (w₁ j - w₂ j) i‖ ≤ R ^ n * ‖w₁ - w₂‖ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
      have hrest : ∏ i ∈ Finset.univ.erase j, ‖Function.update (hyb k) j (w₁ j - w₂ j) i‖ ≤
          ∏ _i ∈ Finset.univ.erase j, R := by
        have hgen : ∀ s : Finset (Fin n), j ∉ s →
            ∏ i ∈ s, ‖Function.update (hyb k) j (w₁ j - w₂ j) i‖ ≤ ∏ _i ∈ s, R := by
          intro s
          induction s using Finset.cons_induction with
          | empty => intro _; simp
          | cons a s ha ih =>
            intro hj
            rw [Finset.prod_cons, Finset.prod_cons]
            have hne : a ≠ j := fun h => hj (h ▸ Finset.mem_cons_self a s)
            have hjs : j ∉ s := fun h => hj (Finset.mem_cons_of_mem h)
            have ha_le : ‖Function.update (hyb k) j (w₁ j - w₂ j) a‖ ≤ R := by
              rw [Function.update_of_ne hne]
              dsimp only [hyb]
              split_ifs
              · exact hw1_le a
              · exact hw2_le a
            exact mul_le_mul ha_le (ih hjs)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) hR_pos
        exact hgen (Finset.univ.erase j) (Finset.notMem_erase j Finset.univ)
      have hcard : (Finset.univ.erase j).card ≤ n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
        exact Nat.sub_le n 1
      have hpow : ∏ _i ∈ Finset.univ.erase j, R ≤ R ^ n := by
        rw [Finset.prod_const]
        exact pow_le_pow_right₀ hR1 hcard
      have hj_le : ‖w₁ j - w₂ j‖ ≤ ‖w₁ - w₂‖ := norm_le_pi_norm (w₁ - w₂) j
      calc ‖w₁ j - w₂ j‖ * ∏ i ∈ Finset.univ.erase j, ‖Function.update (hyb k) j (w₁ j - w₂ j) i‖
          ≤ ‖w₁ - w₂‖ * R ^ n :=
            mul_le_mul hj_le (hrest.trans hpow)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
        _ = R ^ n * ‖w₁ - w₂‖ := mul_comm _ _
    calc ‖T‖ * ∏ i : Fin n, ‖Function.update (hyb k) j (w₁ j - w₂ j) i‖
        ≤ ‖T‖ * (R ^ n * ‖w₁ - w₂‖) := mul_le_mul_of_nonneg_left hprod (norm_nonneg T)
      _ = ‖T‖ * R ^ n * ‖w₁ - w₂‖ := by ring
  calc ∑ k ∈ Finset.range n, ‖T (hyb (k + 1)) - T (hyb k)‖
      ≤ ∑ _k ∈ Finset.range n, (‖T‖ * R ^ n * ‖w₁ - w₂‖) := Finset.sum_le_sum hstep
    _ = (n : ℝ) * (‖T‖ * R ^ n * ‖w₁ - w₂‖) := by simp
    _ = ‖T‖ * (n : ℝ) * R ^ n * ‖w₁ - w₂‖ := by ring

/-- Normalized spanning direction `e k = (1 + ‖d k‖)⁻¹ • d k` with norm at most `1`. -/
private noncomputable def normDir.{u} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (k : ℕ) : X :=
  (1 + ‖d k‖)⁻¹ • d k

private lemma norm_normDir_le_one.{u} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ → X) (k : ℕ) : ‖normDir d k‖ ≤ 1 := by
  have hpos : 0 < 1 + ‖d k‖ := by linarith [norm_nonneg (d k)]
  dsimp only [normDir]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos]
  linarith

private lemma ball_half_subset_of_mem.{u} {X : Type u} [NormedAddCommGroup X]
    {x₀ x : X} {r : ℝ} (hx_ball : x ∈ Metric.ball x₀ (r / 2)) :
    Metric.ball x (r / 2) ⊆ Metric.ball x₀ r := fun z hz => by
  rw [Metric.mem_ball] at hz hx_ball ⊢
  calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle z x x₀
    _ < r / 2 + r / 2 := add_lt_add hz hx_ball
    _ = r := by ring

/-- Uniform difference-quotient Lipschitz bound in the direction `v`. -/
private lemma diffQuot_sub_v_le.{u} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x₀ x : X} {r : ℝ} {L : NNReal}
    {g : X → ContinuousMultilinearMap ℝ (fun _ : Fin n => X) ℝ}
    (hx_ball : x ∈ Metric.ball x₀ (r / 2)) (hg_lip : LipschitzOnWith L g (Metric.ball x₀ r))
    (v₁ v₂ : X) (W : Fin n → X) (t : ℝ) (ht : t ≠ 0)
    (hv1 : |t| * ‖v₁‖ < r / 2) (hv2 : |t| * ‖v₂‖ < r / 2) :
    |t⁻¹ * (g (x + t • v₁) W - g x W) - t⁻¹ * (g (x + t • v₂) W - g x W)| ≤
      (L : ℝ) * ‖v₁ - v₂‖ * ∏ j : Fin n, ‖W j‖ := by
  have hball_x := ball_half_subset_of_mem hx_ball
  have hm1 : x + t • v₁ ∈ Metric.ball x₀ r := hball_x (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; exact hv1)
  have hm2 : x + t • v₂ ∈ Metric.ball x₀ r := hball_x (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; exact hv2)
  have hrew : t⁻¹ * (g (x + t • v₁) W - g x W) - t⁻¹ * (g (x + t • v₂) W - g x W) =
      t⁻¹ * (g (x + t • v₁) - g (x + t • v₂)) W := by
    simp only [sub_apply]; ring
  rw [hrew, abs_mul, abs_inv]
  have h1 : |(g (x + t • v₁) - g (x + t • v₂)) W| ≤
      ‖g (x + t • v₁) - g (x + t • v₂)‖ * ∏ j : Fin n, ‖W j‖ := by
    rw [← Real.norm_eq_abs]
    exact (g (x + t • v₁) - g (x + t • v₂)).le_opNorm W
  have h2 : ‖g (x + t • v₁) - g (x + t • v₂)‖ ≤ (L : ℝ) * (|t| * ‖v₁ - v₂‖) := by
    have h := hg_lip.dist_le_mul _ hm1 _ hm2
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs] at h
    exact h
  have hpos : 0 < |t| := abs_pos.mpr ht
  calc |t|⁻¹ * |(g (x + t • v₁) - g (x + t • v₂)) W|
      ≤ |t|⁻¹ * (((L : ℝ) * (|t| * ‖v₁ - v₂‖)) * ∏ j : Fin n, ‖W j‖) :=
        mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
          (inv_nonneg.mpr hpos.le)
    _ = (L : ℝ) * ‖v₁ - v₂‖ * ∏ j : Fin n, ‖W j‖ := by field_simp [hpos.ne']

/-- Step 2 (Hilbert-cube Fubini selection): find a point `x ∈ Metric.ball x₀ (r / 2)` where `g`
has linear directional derivatives along the `ℚ`-span of `normDir d` on every dense tuple `d ∘ w`. -/
private lemma exists_dense_gateaux_point.{u} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {n : ℕ} {x₀ : X} {r : ℝ} (hr_pos : 0 < r) {L : NNReal}
    {g : X → ContinuousMultilinearMap ℝ (fun _ : Fin n => X) ℝ}
    (hg_lip : LipschitzOnWith L g (Metric.ball x₀ r)) (d : ℕ → X) :
    ∃ x ∈ Metric.ball x₀ (r / 2), ∃ dVal : (Fin n → ℕ) → ℕ → ℝ,
      ∀ (w : Fin n → ℕ) (N : ℕ) (c : Fin N → ℚ),
        HasDerivAt (fun t : ℝ => g (x + t • ∑ i : Fin N, (c i : ℝ) • normDir d i.1) (fun j => d (w j)))
          (∑ i : Fin N, (c i : ℝ) * dVal w i.1) 0 := by
  let e : ℕ → X := normDir d
  have he_norm : ∀ k : ℕ, ‖e k‖ ≤ 1 := norm_normDir_le_one d
  -- Clamped Hilbert-cube embedding `ι : (ℕ → ℝ) → X` mapping all of `ℕ → ℝ` into `ball x₀ (r / 2)`
  let ι : (ℕ → ℝ) → X := fun t => x₀ + (r / 4) • ∑' k : ℕ, clamp (cubeRad k) (t k) • e k
  have hterm_norm : ∀ (t : ℕ → ℝ) (k : ℕ), ‖clamp (cubeRad k) (t k) • e k‖ ≤ cubeRad k :=
    fun t k => by
      rw [norm_smul, Real.norm_eq_abs]
      calc |clamp (cubeRad k) (t k)| * ‖e k‖
          ≤ cubeRad k * 1 :=
            mul_le_mul (abs_clamp_le (cubeRad_pos k).le (t k)) (he_norm k) (norm_nonneg _)
              (cubeRad_pos k).le
        _ = cubeRad k := mul_one _
  have hι_norm_summable : ∀ t : ℕ → ℝ, Summable (fun k : ℕ => ‖clamp (cubeRad k) (t k) • e k‖) :=
    fun t => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hterm_norm t) summable_cubeRad
  have hι_summable : ∀ t : ℕ → ℝ, Summable (fun k : ℕ => clamp (cubeRad k) (t k) • e k) :=
    fun t => Summable.of_norm_bounded summable_cubeRad (hterm_norm t)
  have hι_ball : ∀ t : ℕ → ℝ, ι t ∈ Metric.ball x₀ (r / 2) := fun t => by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [ι]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r / 4)]
    have hsum_le : ‖∑' k : ℕ, clamp (cubeRad k) (t k) • e k‖ ≤ 1 := by
      calc ‖∑' k : ℕ, clamp (cubeRad k) (t k) • e k‖
          ≤ ∑' k : ℕ, ‖clamp (cubeRad k) (t k) • e k‖ := norm_tsum_le_tsum_norm (hι_norm_summable t)
        _ ≤ ∑' k : ℕ, cubeRad k :=
            Summable.tsum_le_tsum (hterm_norm t) (hι_norm_summable t) summable_cubeRad
        _ = 1 := tsum_cubeRad
    nlinarith
  have hι_ball_r : ∀ t : ℕ → ℝ, ι t ∈ Metric.ball x₀ r := fun t =>
    Metric.ball_subset_ball (by linarith : r / 2 ≤ r) (hι_ball t)
  have hι_cont : Continuous ι := by
    refine continuous_const.add (continuous_const.smul ?_)
    exact continuous_tsum (fun k => ((continuous_clamp (cubeRad k)).comp (continuous_apply k)).smul
      continuous_const) summable_cubeRad (fun k t => hterm_norm t k)
  -- Finite-dimensional slice difference identity for `ι`
  have hι_slice_sub : ∀ (N : ℕ) (s₁ s₂ : Fin N → ℝ) (y : ℕ → ℝ),
      ι ((splitEquiv N).symm (s₁, y)) - ι ((splitEquiv N).symm (s₂, y)) =
        (r / 4) • ∑ i : Fin N,
          (clamp (cubeRad i.1) (s₁ i) - clamp (cubeRad i.1) (s₂ i)) • e i.1 := by
    intro N s₁ s₂ y
    dsimp only [ι]
    rw [add_sub_add_left_eq_sub, ← smul_sub,
      ← (hι_summable _).tsum_sub (hι_summable _)]
    congr 1
    have hfin : ∀ k : ℕ, k ∉ Finset.range N →
        clamp (cubeRad k) ((splitEquiv N).symm (s₁, y) k) • e k -
          clamp (cubeRad k) ((splitEquiv N).symm (s₂, y) k) • e k = 0 := by
      intro k hk
      have hnot : ¬ k < N := by simpa [Finset.mem_range] using hk
      simp [splitEquiv_symm_apply, hnot]
    rw [tsum_eq_sum hfin]
    have hrew_fin : (∑ i : Fin N,
        (clamp (cubeRad i.1) (s₁ i) - clamp (cubeRad i.1) (s₂ i)) • e i.1) =
        ∑ k ∈ Finset.range N,
          if h : k < N then (clamp (cubeRad k) (s₁ ⟨k, h⟩) - clamp (cubeRad k) (s₂ ⟨k, h⟩)) • e k else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k =>
        if h : k < N then (clamp (cubeRad k) (s₁ ⟨k, h⟩) - clamp (cubeRad k) (s₂ ⟨k, h⟩)) • e k else 0) N]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
    rw [hrew_fin]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < N := Finset.mem_range.mp hk
    simp only [splitEquiv_symm_apply, hlt, ↓reduceDIte, sub_smul]
  -- Each finite-dimensional slice `s ↦ g (ι (s, y)) (d ∘ w)` is globally Lipschitz on `Fin N → ℝ`
  have hslice_lip : ∀ (w : Fin n → ℕ) (N : ℕ) (y : ℕ → ℝ),
      ∃ M : NNReal, LipschitzWith M (fun s : Fin N → ℝ =>
        g (ι ((splitEquiv N).symm (s, y))) (fun j => d (w j))) := by
    intro w N y
    let W : Fin n → X := fun j => d (w j)
    let M : NNReal := L * ⟨r / 4, by linarith⟩ * (N : NNReal) * ⟨∏ j : Fin n, ‖W j‖,
      Finset.prod_nonneg fun _ _ => norm_nonneg _⟩
    refine ⟨M, LipschitzWith.of_dist_le_mul fun s₁ s₂ => ?_⟩
    rw [Real.dist_eq]
    have h1 : ‖g (ι ((splitEquiv N).symm (s₁, y))) W - g (ι ((splitEquiv N).symm (s₂, y))) W‖ ≤
        ‖g (ι ((splitEquiv N).symm (s₁, y))) - g (ι ((splitEquiv N).symm (s₂, y)))‖ *
          ∏ j : Fin n, ‖W j‖ := by
      simpa using (g (ι ((splitEquiv N).symm (s₁, y))) - g (ι ((splitEquiv N).symm (s₂, y)))).le_opNorm W
    have h2 : ‖g (ι ((splitEquiv N).symm (s₁, y))) - g (ι ((splitEquiv N).symm (s₂, y)))‖ ≤
        (L : ℝ) * ‖ι ((splitEquiv N).symm (s₁, y)) - ι ((splitEquiv N).symm (s₂, y))‖ := by
      simpa [dist_eq_norm] using hg_lip.dist_le_mul _ (hι_ball_r _) _ (hι_ball_r _)
    have h3 : ‖ι ((splitEquiv N).symm (s₁, y)) - ι ((splitEquiv N).symm (s₂, y))‖ ≤
        (r / 4) * (N : ℝ) * dist s₁ s₂ := by
      rw [hι_slice_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r / 4)]
      have hsum : ‖∑ i : Fin N,
          (clamp (cubeRad i.1) (s₁ i) - clamp (cubeRad i.1) (s₂ i)) • e i.1‖ ≤
          (N : ℝ) * dist s₁ s₂ := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i : Fin N, ‖(clamp (cubeRad i.1) (s₁ i) - clamp (cubeRad i.1) (s₂ i)) • e i.1‖
            ≤ ∑ _i : Fin N, dist s₁ s₂ := Finset.sum_le_sum fun i _ => by
                rw [norm_smul, Real.norm_eq_abs]
                calc |clamp (cubeRad i.1) (s₁ i) - clamp (cubeRad i.1) (s₂ i)| * ‖e i.1‖
                    ≤ |s₁ i - s₂ i| * 1 :=
                      mul_le_mul (abs_clamp_sub_le _ _ _) (he_norm _) (norm_nonneg _) (abs_nonneg _)
                  _ = dist (s₁ i) (s₂ i) := by rw [mul_one, Real.dist_eq]
                  _ ≤ dist s₁ s₂ := dist_le_pi_dist s₁ s₂ i
          _ = (N : ℝ) * dist s₁ s₂ := by simp
      calc (r / 4) * ‖∑ i : Fin N,
              (clamp (cubeRad i.1) (s₁ i) - clamp (cubeRad i.1) (s₂ i)) • e i.1‖
          ≤ (r / 4) * ((N : ℝ) * dist s₁ s₂) := mul_le_mul_of_nonneg_left hsum (by linarith)
        _ = (r / 4) * (N : ℝ) * dist s₁ s₂ := by ring
    calc |g (ι ((splitEquiv N).symm (s₁, y))) W - g (ι ((splitEquiv N).symm (s₂, y))) W|
        = ‖g (ι ((splitEquiv N).symm (s₁, y))) W - g (ι ((splitEquiv N).symm (s₂, y))) W‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ((L : ℝ) * ((r / 4) * (N : ℝ) * dist s₁ s₂)) * ∏ j : Fin n, ‖W j‖ :=
            h1.trans (mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 L.coe_nonneg))
              (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      _ = (M : ℝ) * dist s₁ s₂ := by
            change _ = ((L : ℝ) * (r / 4) * ((N : NNReal) : ℝ) * ∏ j : Fin n, ‖W j‖) * dist s₁ s₂
            rw [NNReal.coe_natCast]; ring
  -- Lift finite-dimensional directional linearity to `cubeMeasure`-a.e. `t : ℕ → ℝ` via Fubini
  have hae_slice : ∀ (w : Fin n → ℕ) (N : ℕ) (c : Fin N → ℚ),
      ∀ᵐ t : ℕ → ℝ ∂cubeMeasure,
        let s := (splitEquiv N t).1
        let y := (splitEquiv N t).2
        let F := fun z : Fin N → ℝ => g (ι ((splitEquiv N).symm (z, y))) (fun j => d (w j))
        let v := fun i : Fin N => (c i : ℝ)
        DifferentiableAt ℝ (fun τ : ℝ => F (s + τ • v)) 0 ∧
        (∀ i : Fin N, DifferentiableAt ℝ (fun τ : ℝ => F (s + τ • Pi.single i 1)) 0) ∧
        deriv (fun τ : ℝ => F (s + τ • v)) 0 =
          ∑ i : Fin N, v i * deriv (fun τ : ℝ => F (s + τ • Pi.single i 1)) 0 := by
    intro w N c
    let v : Fin N → ℝ := fun i => (c i : ℝ)
    let Φ : (Fin N → ℝ) × (ℕ → ℝ) → ℝ :=
      fun p => g (ι ((splitEquiv N).symm p)) (fun j => d (w j))
    have hΦ_cont : Continuous Φ := by
      have hg_cont : Continuous (fun p : (Fin N → ℝ) × (ℕ → ℝ) => g (ι ((splitEquiv N).symm p))) :=
        hg_lip.continuousOn.comp_continuous (hι_cont.comp (continuous_splitEquiv_symm N))
          (fun p => hι_ball_r _)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => X) ℝ (fun j => d (w j))).continuous.comp
        hg_cont
    let Good : Set ((Fin N → ℝ) × (ℕ → ℝ)) :=
      {p | DifferentiableAt ℝ (fun τ : ℝ => Φ (p.1 + τ • v, p.2)) 0 ∧
        (∀ i : Fin N, DifferentiableAt ℝ (fun τ : ℝ => Φ (p.1 + τ • Pi.single i 1, p.2)) 0) ∧
        deriv (fun τ : ℝ => Φ (p.1 + τ • v, p.2)) 0 =
          ∑ i : Fin N, v i * deriv (fun τ : ℝ => Φ (p.1 + τ • Pi.single i 1, p.2)) 0}
    have hGood_meas : MeasurableSet Good := measurableSet_directional_linear hΦ_cont v
    have hBad_zero : ((headMeasure N).prod (tailMeasure N)) Goodᶜ = 0 := by
      rw [Measure.prod_apply_symm hGood_meas.compl]
      have hzero : ∀ y : ℕ → ℝ, headMeasure N ((fun s => (s, y)) ⁻¹' Goodᶜ) = 0 := fun y => by
        obtain ⟨M, hM⟩ := hslice_lip w N y
        have hlin := lipschitzWith_ae_directional_linear hM v
        rw [ae_iff] at hlin
        exact headMeasure_eq_zero_of_volume_eq_zero hlin
      simp_rw [hzero]
      exact lintegral_zero
    have hmp := measurePreserving_splitEquiv N
    rw [ae_iff]
    have hpre : {t : ℕ → ℝ | ¬ (let s := (splitEquiv N t).1
        let y := (splitEquiv N t).2
        let F := fun z : Fin N → ℝ => g (ι ((splitEquiv N).symm (z, y))) (fun j => d (w j))
        let v := fun i : Fin N => (c i : ℝ)
        DifferentiableAt ℝ (fun τ : ℝ => F (s + τ • v)) 0 ∧
        (∀ i : Fin N, DifferentiableAt ℝ (fun τ : ℝ => F (s + τ • Pi.single i 1)) 0) ∧
        deriv (fun τ : ℝ => F (s + τ • v)) 0 =
          ∑ i : Fin N, v i * deriv (fun τ : ℝ => F (s + τ • Pi.single i 1)) 0)} =
        splitEquiv N ⁻¹' Goodᶜ := rfl
    rw [hpre, ← Measure.map_apply (splitEquiv N).measurable hGood_meas.compl, hmp.map_eq, hBad_zero]
  -- Countable intersection over all `(w, N, c)` and `k` yields a single point `t* : ℕ → ℝ`
  have hae_all : ∀ᵐ t : ℕ → ℝ ∂cubeMeasure,
      (∀ k : ℕ, t k ∈ Set.Ioo (-cubeRad k) (cubeRad k)) ∧
      (∀ (w : Fin n → ℕ) (N : ℕ) (c : Fin N → ℚ),
        let s := (splitEquiv N t).1
        let y := (splitEquiv N t).2
        let F := fun z : Fin N → ℝ => g (ι ((splitEquiv N).symm (z, y))) (fun j => d (w j))
        let v := fun i : Fin N => (c i : ℝ)
        DifferentiableAt ℝ (fun τ : ℝ => F (s + τ • v)) 0 ∧
        (∀ i : Fin N, DifferentiableAt ℝ (fun τ : ℝ => F (s + τ • Pi.single i 1)) 0) ∧
        deriv (fun τ : ℝ => F (s + τ • v)) 0 =
          ∑ i : Fin N, v i * deriv (fun τ : ℝ => F (s + τ • Pi.single i 1)) 0) :=
    cubeMeasure_ae_mem_Ioo.and
      (ae_all_iff.mpr fun w => ae_all_iff.mpr fun N => ae_all_iff.mpr fun c => hae_slice w N c)
  have : NeZero cubeMeasure := inferInstance
  obtain ⟨tStar, htStar_ioo, htStar_diff⟩ := hae_all.exists
  let x : X := ι tStar
  have hx_ball : x ∈ Metric.ball x₀ (r / 2) := hι_ball tStar
  -- Local agreement: near `τ = 0`, shifting head coordinates of `tStar` shifts `x` linearly
  have hι_local : ∀ (N : ℕ) (v : Fin N → ℝ),
      (fun τ : ℝ => ι ((splitEquiv N).symm ((splitEquiv N tStar).1 + τ • v, (splitEquiv N tStar).2)))
        =ᶠ[𝓝 (0 : ℝ)]
      fun τ : ℝ => x + (τ * (r / 4)) • ∑ i : Fin N, v i • e i.1 := by
    intro N v
    have hgap : ∀ i : Fin N, ∀ᶠ τ : ℝ in 𝓝 0,
        (splitEquiv N tStar).1 i + τ * v i ∈ Set.Icc (-cubeRad i.1) (cubeRad i.1) := fun i => by
      have hi_ioo : (splitEquiv N tStar).1 i ∈ Set.Ioo (-cubeRad i.1) (cubeRad i.1) :=
        htStar_ioo i.1
      have hcont : Continuous (fun τ : ℝ => (splitEquiv N tStar).1 i + τ * v i) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have hopen : IsOpen ((fun τ : ℝ => (splitEquiv N tStar).1 i + τ * v i) ⁻¹'
          Set.Ioo (-cubeRad i.1) (cubeRad i.1)) := isOpen_Ioo.preimage hcont
      have h0 : (0 : ℝ) ∈ (fun τ : ℝ => (splitEquiv N tStar).1 i + τ * v i) ⁻¹'
          Set.Ioo (-cubeRad i.1) (cubeRad i.1) := by simpa using hi_ioo
      filter_upwards [hopen.mem_nhds h0] with τ hτ
      exact Set.Ioo_subset_Icc_self hτ
    have hall : ∀ᶠ τ : ℝ in 𝓝 0, ∀ i : Fin N,
        (splitEquiv N tStar).1 i + τ * v i ∈ Set.Icc (-cubeRad i.1) (cubeRad i.1) :=
      eventually_all.mpr hgap
    filter_upwards [hall] with τ hτ
    have hsub := hι_slice_sub N ((splitEquiv N tStar).1 + τ • v) (splitEquiv N tStar).1
      (splitEquiv N tStar).2
    have hsymm : ι ((splitEquiv N).symm ((splitEquiv N tStar).1, (splitEquiv N tStar).2)) = x := by
      dsimp only [x]; rw [(splitEquiv N).symm_apply_apply]
    rw [hsymm] at hsub
    have hsimp : ∑ i : Fin N,
        (clamp (cubeRad i.1) (((splitEquiv N tStar).1 + τ • v) i) -
          clamp (cubeRad i.1) ((splitEquiv N tStar).1 i)) • e i.1 =
        τ • ∑ i : Fin N, v i • e i.1 := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi1 : clamp (cubeRad i.1) (((splitEquiv N tStar).1 + τ • v) i) =
          (splitEquiv N tStar).1 i + τ * v i := clamp_eq_self (hτ i)
      have hi2 : clamp (cubeRad i.1) ((splitEquiv N tStar).1 i) = (splitEquiv N tStar).1 i :=
        clamp_eq_self (Set.Ioo_subset_Icc_self (htStar_ioo i.1))
      rw [hi1, hi2, add_sub_cancel_left, mul_smul]
    rw [hsimp, smul_smul, mul_comm (r / 4) τ] at hsub
    exact eq_add_of_sub_eq' hsub
  -- Extract directional derivative on `V_ℚ` for each dense tuple `d ∘ w`
  let dVal : (Fin n → ℕ) → ℕ → ℝ := fun w k =>
    deriv (fun t : ℝ => g (x + t • e k) (fun j => d (w j))) 0
  have hrat_deriv : ∀ (w : Fin n → ℕ) (N : ℕ) (c : Fin N → ℚ),
      HasDerivAt (fun t : ℝ => g (x + t • ∑ i : Fin N, (c i : ℝ) • e i.1) (fun j => d (w j)))
        (∑ i : Fin N, (c i : ℝ) * dVal w i.1) 0 := by
    intro w N c
    obtain ⟨hv_diff, hi_diff, hlin⟩ := htStar_diff w N c
    let W : Fin n → X := fun j => d (w j)
    let F : (Fin N → ℝ) → ℝ := fun z => g (ι ((splitEquiv N).symm (z, (splitEquiv N tStar).2))) W
    let v : Fin N → ℝ := fun i => (c i : ℝ)
    -- Transfer `HasDerivAt` along any `u : Fin N → ℝ` from `F` to `g (x + t • ∑ u_i e_i) W`
    have htransfer : ∀ (u : Fin N → ℝ),
        DifferentiableAt ℝ (fun τ : ℝ => F ((splitEquiv N tStar).1 + τ • u)) 0 →
        HasDerivAt (fun t : ℝ => g (x + t • ∑ i : Fin N, u i • e i.1) W)
          ((4 / r) * deriv (fun τ : ℝ => F ((splitEquiv N tStar).1 + τ • u)) 0) 0 := by
      intro u hu
      have hlin_t : HasDerivAt (fun t : ℝ => (4 / r) * t) (4 / r) (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 / r)
      have hF0 : HasDerivAt (fun τ : ℝ => F ((splitEquiv N tStar).1 + τ • u))
          (deriv (fun τ : ℝ => F ((splitEquiv N tStar).1 + τ • u)) 0) ((4 / r) * (0 : ℝ)) := by
        simpa using hu.hasDerivAt
      have hcomp : HasDerivAt (fun t : ℝ => F ((splitEquiv N tStar).1 + ((4 / r) * t) • u))
          (deriv (fun τ : ℝ => F ((splitEquiv N tStar).1 + τ • u)) 0 * (4 / r)) (0 : ℝ) :=
        HasDerivAt.comp (0 : ℝ) hF0 hlin_t
      have hev : (fun t : ℝ => F ((splitEquiv N tStar).1 + ((4 / r) * t) • u)) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => g (x + t • ∑ i : Fin N, u i • e i.1) W := by
        have hcont : Continuous (fun t : ℝ => (4 / r) * t) := continuous_const.mul continuous_id
        have h0 : Tendsto (fun t : ℝ => (4 / r) * t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
        filter_upwards [h0.eventually (hι_local N u)] with t ht
        dsimp only [F]
        rw [ht]
        have hcancel : (4 / r) * t * (r / 4) = t := by field_simp [hr_pos.ne']
        rw [hcancel]
      have hres := hcomp.congr_of_eventuallyEq hev.symm
      exact hres.congr_deriv (by ring)
    have hmain := htransfer v hv_diff
    refine hmain.congr_deriv ?_
    rw [hlin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi_tr := htransfer (Pi.single i 1) (hi_diff i)
    have hsum_single : (∑ j : Fin N, (Pi.single i (1 : ℝ) : Fin N → ℝ) j • e j.1) = e i.1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_single] at hi_tr
    have hd_eq : dVal w i.1 = (4 / r) * deriv (fun τ : ℝ => F ((splitEquiv N tStar).1 + τ • Pi.single i 1)) 0 :=
      hi_tr.deriv
    rw [hd_eq]; ring
  exact ⟨x, hx_ball, dVal, hrat_deriv⟩

/-- Step 3.1: extend `HasDerivAt` and additivity in `v` from the dense `ℚ`-span of `normDir d`
to all `v : X` for each dense tuple `d ∘ w`. -/
private lemma extend_gateaux_in_v.{u} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x₀ x : X} {r : ℝ} (hr_pos : 0 < r) {L : NNReal}
    {g : X → ContinuousMultilinearMap ℝ (fun _ : Fin n => X) ℝ}
    (hx_ball : x ∈ Metric.ball x₀ (r / 2)) (hg_lip : LipschitzOnWith L g (Metric.ball x₀ r))
    {d : ℕ → X} (hd_dense : DenseRange d) {dVal : (Fin n → ℕ) → ℕ → ℝ}
    (hrat_deriv : ∀ (w : Fin n → ℕ) (N : ℕ) (c : Fin N → ℚ),
      HasDerivAt (fun t : ℝ => g (x + t • ∑ i : Fin N, (c i : ℝ) • normDir d i.1) (fun j => d (w j)))
        (∑ i : Fin N, (c i : ℝ) * dVal w i.1) 0) :
    (∀ (w : Fin n → ℕ) (v : X),
      DifferentiableAt ℝ (fun t : ℝ => g (x + t • v) (fun j => d (w j))) 0) ∧
    (∀ (w : Fin n → ℕ) (v₁ v₂ : X),
      deriv (fun t : ℝ => g (x + t • (v₁ + v₂)) (fun j => d (w j))) 0 =
        deriv (fun t : ℝ => g (x + t • v₁) (fun j => d (w j))) 0 +
          deriv (fun t : ℝ => g (x + t • v₂) (fun j => d (w j))) 0) := by
  let e : ℕ → X := normDir d
  have he_norm : ∀ k : ℕ, ‖e k‖ ≤ 1 := norm_normDir_le_one d
  have hq_lip_v := diffQuot_sub_v_le hx_ball hg_lip
  -- Density of `V_ℚ := {∑ i : Fin N, (c i : ℝ) • e i.1}` in `X`
  have hVQ_dense : ∀ (v : X) (ε : ℝ), 0 < ε →
      ∃ (N : ℕ) (c : Fin N → ℚ), ‖(∑ i : Fin N, (c i : ℝ) • e i.1) - v‖ < ε := by
    intro v ε hε
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hd_dense v) (ε / 2) (half_pos hε)
    have hdk : ‖d k - v‖ < ε / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hk
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (by linarith : (1 + ‖d k‖) - ε / 2 < (1 + ‖d k‖) + ε / 2)
    have hq_dist : |(q : ℝ) - (1 + ‖d k‖)| < ε / 2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    refine ⟨k + 1, Pi.single ⟨k, Nat.lt_succ_self k⟩ q, ?_⟩
    have hsum : (∑ i : Fin (k + 1), ((Pi.single ⟨k, Nat.lt_succ_self k⟩ q : Fin (k + 1) → ℚ) i : ℝ) • e i.1) =
        (q : ℝ) • e k := by
      rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_self k⟩]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hdk_eq : d k = (1 + ‖d k‖) • e k := by
      have hpos : 0 < 1 + ‖d k‖ := by linarith [norm_nonneg (d k)]
      dsimp only [e, normDir]
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have h1 : ‖(q : ℝ) • e k - d k‖ < ε / 2 := by
      conv_lhs => rw [hdk_eq, ← sub_smul]
      rw [norm_smul, Real.norm_eq_abs]
      calc |(q : ℝ) - (1 + ‖d k‖)| * ‖e k‖
          ≤ |(q : ℝ) - (1 + ‖d k‖)| * 1 := mul_le_mul_of_nonneg_left (he_norm k) (abs_nonneg _)
        _ < ε / 2 := by linarith
    have htri : ‖(q : ℝ) • e k - v‖ ≤ ‖(q : ℝ) • e k - d k‖ + ‖d k - v‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le ((q : ℝ) • e k - d k) (d k - v)
    linarith
  -- Step 3.1: Extend `HasDerivAt` from `V_ℚ` to all `v : X` for each dense tuple `d ∘ w`
  have hd_diff_v : ∀ (w : Fin n → ℕ) (v : X),
      DifferentiableAt ℝ (fun t : ℝ => g (x + t • v) (fun j => d (w j))) 0 := by
    intro w v
    let W : Fin n → X := fun j => d (w j)
    let Mw : ℝ := (L : ℝ) * ∏ j : Fin n, ‖W j‖
    have hMw_nn : 0 ≤ Mw := mul_nonneg L.coe_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hex_seq : ∀ m : ℕ, ∃ (N : ℕ) (c : Fin N → ℚ),
        ‖(∑ i : Fin N, (c i : ℝ) • e i.1) - v‖ < ((m : ℝ) + 1)⁻¹ :=
      fun m => hVQ_dense v (((m : ℝ) + 1)⁻¹) (by positivity)
    choose Nseq cseq hseq using hex_seq
    let vseq : ℕ → X := fun m => ∑ i : Fin (Nseq m), (cseq m i : ℝ) • e i.1
    let Lseq : ℕ → ℝ := fun m => ∑ i : Fin (Nseq m), (cseq m i : ℝ) * dVal w i.1
    have hLseq_deriv : ∀ m : ℕ, HasDerivAt (fun t : ℝ => g (x + t • vseq m) W) (Lseq m) 0 :=
      fun m => hrat_deriv w (Nseq m) (cseq m)
    have hLseq_lip : ∀ m₁ m₂ : ℕ, |Lseq m₁ - Lseq m₂| ≤ Mw * ‖vseq m₁ - vseq m₂‖ := by
      intro m₁ m₂
      have h1 := hasDerivAt_iff_tendsto_slope.mp (hLseq_deriv m₁)
      have h2 := hasDerivAt_iff_tendsto_slope.mp (hLseq_deriv m₂)
      have hsub : Tendsto (fun t : ℝ =>
          |t⁻¹ * (g (x + t • vseq m₁) W - g x W) - t⁻¹ * (g (x + t • vseq m₂) W - g x W)|)
          (𝓝[≠] 0) (𝓝 |Lseq m₁ - Lseq m₂|) := by
        refine (h1.sub h2).abs.congr fun t => ?_
        simp [slope_def_field, zero_smul, add_zero, div_eq_inv_mul]
      refine le_of_tendsto hsub ?_
      let δ : ℝ := (r / 2) / (max ‖vseq m₁‖ ‖vseq m₂‖ + 1)
      have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht ht_ne
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hm1 : |t| * ‖vseq m₁‖ < r / 2 := by
        have hpos_d : 0 < max ‖vseq m₁‖ ‖vseq m₂‖ + 1 := by positivity
        have hlt : |t| * (max ‖vseq m₁‖ ‖vseq m₂‖ + 1) < r / 2 := (lt_div_iff₀ hpos_d).mp ht
        nlinarith [abs_nonneg t, le_max_left ‖vseq m₁‖ ‖vseq m₂‖]
      have hm2 : |t| * ‖vseq m₂‖ < r / 2 := by
        have hpos_d : 0 < max ‖vseq m₁‖ ‖vseq m₂‖ + 1 := by positivity
        have hlt : |t| * (max ‖vseq m₁‖ ‖vseq m₂‖ + 1) < r / 2 := (lt_div_iff₀ hpos_d).mp ht
        nlinarith [abs_nonneg t, le_max_right ‖vseq m₁‖ ‖vseq m₂‖]
      have hb := hq_lip_v (vseq m₁) (vseq m₂) W t ht_ne hm1 hm2
      simpa [Mw, mul_assoc, mul_comm, mul_left_comm] using hb
    have hLseq_cauchy : CauchySeq Lseq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * (Mw + 1)) by positivity)
      refine ⟨M, fun m₁ hm₁ m₂ hm₂ => ?_⟩
      rw [Real.dist_eq]
      have htri : ‖vseq m₁ - vseq m₂‖ ≤ ‖vseq m₁ - v‖ + ‖vseq m₂ - v‖ := by
        calc ‖vseq m₁ - vseq m₂‖ = ‖(vseq m₁ - v) + (v - vseq m₂)‖ := by congr 1; abel
          _ ≤ ‖vseq m₁ - v‖ + ‖v - vseq m₂‖ := norm_add_le _ _
          _ = ‖vseq m₁ - v‖ + ‖vseq m₂ - v‖ := by rw [norm_sub_rev v (vseq m₂)]
      have h1 : ((m₁ : ℝ) + 1)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm₁ 1)
      have h2 : ((m₂ : ℝ) + 1)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm₂ 1)
      have h3 : ((M : ℝ) + 1)⁻¹ < ε / (2 * (Mw + 1)) := by simpa [one_div] using hM
      have hdist_v : ‖vseq m₁ - vseq m₂‖ < 2 * (ε / (2 * (Mw + 1))) :=
        lt_of_le_of_lt htri (by linarith [hseq m₁, hseq m₂])
      have hmul : Mw * ‖vseq m₁ - vseq m₂‖ ≤ (Mw + 1) * ‖vseq m₁ - vseq m₂‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have hlt_ε : (Mw + 1) * (2 * (ε / (2 * (Mw + 1)))) = ε := by
        have hpos : Mw + 1 ≠ 0 := by linarith
        field_simp [hpos]
      exact (hLseq_lip m₁ m₂).trans_lt (hmul.trans_lt (by
        have hpos : 0 < Mw + 1 := by linarith
        calc (Mw + 1) * ‖vseq m₁ - vseq m₂‖ < (Mw + 1) * (2 * (ε / (2 * (Mw + 1)))) :=
              mul_lt_mul_of_pos_left hdist_v hpos
          _ = ε := hlt_ε))
    obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hLseq_cauchy
    suffices HasDerivAt (fun t : ℝ => g (x + t • v) W) ℓ 0 from this.differentiableAt
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope : ∀ t : ℝ, slope (fun s => g (x + s • v) W) 0 t = t⁻¹ * (g (x + t • v) W - g x W) :=
      fun t => by simp [slope_def_field, zero_smul, add_zero, div_eq_inv_mul]
    refine Tendsto.congr (fun t => (hslope t).symm) ?_
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rw [Metric.tendsto_atTop] at hℓ
    obtain ⟨M₁, hM₁⟩ := hℓ (ε / 3) (by linarith)
    obtain ⟨M₂, hM₂⟩ := exists_nat_one_div_lt (show 0 < ε / (3 * (Mw + 1)) by positivity)
    let m := max M₁ M₂
    have hL_close : |Lseq m - ℓ| < ε / 3 := by
      simpa [Real.dist_eq] using hM₁ m (le_max_left M₁ M₂)
    have hv_close : Mw * ‖v - vseq m‖ < ε / 3 := by
      have hle : ((m : ℝ) + 1)⁻¹ ≤ ((M₂ : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_right M₁ M₂) 1)
      have hlt : ‖v - vseq m‖ < ε / (3 * (Mw + 1)) := by
        rw [norm_sub_rev]
        calc ‖vseq m - v‖ < ((m : ℝ) + 1)⁻¹ := hseq m
          _ ≤ ((M₂ : ℝ) + 1)⁻¹ := hle
          _ < ε / (3 * (Mw + 1)) := by simpa [one_div] using hM₂
      calc Mw * ‖v - vseq m‖ ≤ (Mw + 1) * ‖v - vseq m‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (Mw + 1) * (ε / (3 * (Mw + 1))) := mul_lt_mul_of_pos_left hlt (by linarith)
        _ = ε / 3 := by
          have hpos : Mw + 1 ≠ 0 := by linarith
          field_simp [hpos]
    have htm := hasDerivAt_iff_tendsto_slope.mp (hLseq_deriv m)
    rw [Metric.tendsto_nhdsWithin_nhds] at htm
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := htm (ε / 3) (by linarith)
    let δ : ℝ := min δ₁ ((r / 2) / (max ‖v‖ ‖vseq m‖ + 1))
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (div_pos (by linarith) (by positivity))
    refine ⟨δ, hδ_pos, ?_⟩
    intro t ht_ne ht_lt
    rw [Real.dist_eq, sub_zero] at ht_lt
    rw [Real.dist_eq]
    have ht1 : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero]; exact ht_lt.trans_le (min_le_left _ _)
    have ht2 : |t| < (r / 2) / (max ‖v‖ ‖vseq m‖ + 1) := ht_lt.trans_le (min_le_right _ _)
    have hpos_d : 0 < max ‖v‖ ‖vseq m‖ + 1 := by positivity
    have hlt_b : |t| * (max ‖v‖ ‖vseq m‖ + 1) < r / 2 := (lt_div_iff₀ hpos_d).mp ht2
    have hbv : |t| * ‖v‖ < r / 2 := by nlinarith [abs_nonneg t, le_max_left ‖v‖ ‖vseq m‖]
    have hbm : |t| * ‖vseq m‖ < r / 2 := by nlinarith [abs_nonneg t, le_max_right ‖v‖ ‖vseq m‖]
    have hterm1 : |t⁻¹ * (g (x + t • v) W - g x W) - t⁻¹ * (g (x + t • vseq m) W - g x W)| ≤
        Mw * ‖v - vseq m‖ := by
      simpa [Mw, mul_assoc, mul_comm, mul_left_comm] using hq_lip_v v (vseq m) W t ht_ne hbv hbm
    have hterm2 : |t⁻¹ * (g (x + t • vseq m) W - g x W) - Lseq m| < ε / 3 := by
      have h := hδ₁ ht_ne ht1
      simpa [Real.dist_eq, slope_def_field, zero_smul, add_zero, div_eq_inv_mul] using h
    have htri1 := abs_sub_le (t⁻¹ * (g (x + t • v) W - g x W))
      (t⁻¹ * (g (x + t • vseq m) W - g x W)) ℓ
    have htri2 := abs_sub_le (t⁻¹ * (g (x + t • vseq m) W - g x W)) (Lseq m) ℓ
    linarith
  -- Additivity in `v` for each dense tuple `d ∘ w`
  have hd_add_v : ∀ (w : Fin n → ℕ) (v₁ v₂ : X),
      deriv (fun t : ℝ => g (x + t • (v₁ + v₂)) (fun j => d (w j))) 0 =
        deriv (fun t : ℝ => g (x + t • v₁) (fun j => d (w j))) 0 +
          deriv (fun t : ℝ => g (x + t • v₂) (fun j => d (w j))) 0 := by
    intro w v₁ v₂
    let W : Fin n → X := fun j => d (w j)
    let Mw : ℝ := (L : ℝ) * ∏ j : Fin n, ‖W j‖
    let ℓ : X → ℝ := fun v => deriv (fun t : ℝ => g (x + t • v) W) 0
    have hℓ_lip : ∀ u₁ u₂ : X, |ℓ u₁ - ℓ u₂| ≤ Mw * ‖u₁ - u₂‖ := by
      intro u₁ u₂
      have h1 := hasDerivAt_iff_tendsto_slope.mp (hd_diff_v w u₁).hasDerivAt
      have h2 := hasDerivAt_iff_tendsto_slope.mp (hd_diff_v w u₂).hasDerivAt
      have hsub : Tendsto (fun t : ℝ =>
          |t⁻¹ * (g (x + t • u₁) W - g x W) - t⁻¹ * (g (x + t • u₂) W - g x W)|)
          (𝓝[≠] 0) (𝓝 |ℓ u₁ - ℓ u₂|) := by
        refine (h1.sub h2).abs.congr fun t => ?_
        simp [W, slope_def_field, zero_smul, add_zero, div_eq_inv_mul]
      refine le_of_tendsto hsub ?_
      let δ : ℝ := (r / 2) / (max ‖u₁‖ ‖u₂‖ + 1)
      have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht ht_ne
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hpos_d : 0 < max ‖u₁‖ ‖u₂‖ + 1 := by positivity
      have hlt_b : |t| * (max ‖u₁‖ ‖u₂‖ + 1) < r / 2 := (lt_div_iff₀ hpos_d).mp ht
      have hm1 : |t| * ‖u₁‖ < r / 2 := by nlinarith [abs_nonneg t, le_max_left ‖u₁‖ ‖u₂‖]
      have hm2 : |t| * ‖u₂‖ < r / 2 := by nlinarith [abs_nonneg t, le_max_right ‖u₁‖ ‖u₂‖]
      simpa [Mw, mul_assoc, mul_comm, mul_left_comm] using hq_lip_v u₁ u₂ W t ht_ne hm1 hm2
    -- Additivity holds on `V_ℚ`
    have hℓ_add_rat : ∀ (N₁ N₂ : ℕ) (c₁ : Fin N₁ → ℚ) (c₂ : Fin N₂ → ℚ),
        ℓ ((∑ i : Fin N₁, (c₁ i : ℝ) • e i.1) + (∑ i : Fin N₂, (c₂ i : ℝ) • e i.1)) =
          ℓ (∑ i : Fin N₁, (c₁ i : ℝ) • e i.1) + ℓ (∑ i : Fin N₂, (c₂ i : ℝ) • e i.1) := by
      intro N₁ N₂ c₁ c₂
      let N := max N₁ N₂
      let p₁ : Fin N → ℚ := fun i => if h : i.1 < N₁ then c₁ ⟨i.1, h⟩ else 0
      let p₂ : Fin N → ℚ := fun i => if h : i.1 < N₂ then c₂ ⟨i.1, h⟩ else 0
      have hs1 : (∑ i : Fin N, (p₁ i : ℝ) • e i.1) = ∑ i : Fin N₁, (c₁ i : ℝ) • e i.1 := by
        have hL : (∑ i : Fin N, (p₁ i : ℝ) • e i.1) =
            ∑ k ∈ Finset.range N, if h : k < N then (p₁ ⟨k, h⟩ : ℝ) • e k else 0 := by
          rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < N then (p₁ ⟨k, h⟩ : ℝ) • e k else 0) N]
          refine Finset.sum_congr rfl fun i _ => by simp [i.2]
        have hR : (∑ i : Fin N₁, (c₁ i : ℝ) • e i.1) =
            ∑ k ∈ Finset.range N₁, if h : k < N₁ then (c₁ ⟨k, h⟩ : ℝ) • e k else 0 := by
          rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < N₁ then (c₁ ⟨k, h⟩ : ℝ) • e k else 0) N₁]
          refine Finset.sum_congr rfl fun i _ => by simp [i.2]
        rw [hL, hR]
        symm
        refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (le_max_left N₁ N₂))
          (fun k hk => ?_) (fun k hk => ?_)
        · simp only [Finset.mem_sdiff, Finset.mem_range] at hk
          simp [p₁, hk.1, hk.2]
        · have hlt1 : k < N₁ := Finset.mem_range.mp hk
          have hltN : k < N := lt_of_lt_of_le hlt1 (le_max_left N₁ N₂)
          simp [p₁, hlt1, hltN]
      have hs2 : (∑ i : Fin N, (p₂ i : ℝ) • e i.1) = ∑ i : Fin N₂, (c₂ i : ℝ) • e i.1 := by
        have hL : (∑ i : Fin N, (p₂ i : ℝ) • e i.1) =
            ∑ k ∈ Finset.range N, if h : k < N then (p₂ ⟨k, h⟩ : ℝ) • e k else 0 := by
          rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < N then (p₂ ⟨k, h⟩ : ℝ) • e k else 0) N]
          refine Finset.sum_congr rfl fun i _ => by simp [i.2]
        have hR : (∑ i : Fin N₂, (c₂ i : ℝ) • e i.1) =
            ∑ k ∈ Finset.range N₂, if h : k < N₂ then (c₂ ⟨k, h⟩ : ℝ) • e k else 0 := by
          rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < N₂ then (c₂ ⟨k, h⟩ : ℝ) • e k else 0) N₂]
          refine Finset.sum_congr rfl fun i _ => by simp [i.2]
        rw [hL, hR]
        symm
        refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (le_max_right N₁ N₂))
          (fun k hk => ?_) (fun k hk => ?_)
        · simp only [Finset.mem_sdiff, Finset.mem_range] at hk
          simp [p₂, hk.1, hk.2]
        · have hlt2 : k < N₂ := Finset.mem_range.mp hk
          have hltN : k < N := lt_of_lt_of_le hlt2 (le_max_right N₁ N₂)
          simp [p₂, hlt2, hltN]
      have hs12 : (∑ i : Fin N, ((p₁ i + p₂ i : ℚ) : ℝ) • e i.1) =
          (∑ i : Fin N₁, (c₁ i : ℝ) • e i.1) + (∑ i : Fin N₂, (c₂ i : ℝ) • e i.1) := by
        rw [← hs1, ← hs2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by push_cast; rw [add_smul]
      have hd1 : ℓ (∑ i : Fin N₁, (c₁ i : ℝ) • e i.1) = ∑ i : Fin N, (p₁ i : ℝ) * dVal w i.1 := by
        rw [← hs1]; exact (hrat_deriv w N p₁).deriv
      have hd2 : ℓ (∑ i : Fin N₂, (c₂ i : ℝ) • e i.1) = ∑ i : Fin N, (p₂ i : ℝ) * dVal w i.1 := by
        rw [← hs2]; exact (hrat_deriv w N p₂).deriv
      have hd12 : ℓ ((∑ i : Fin N₁, (c₁ i : ℝ) • e i.1) + (∑ i : Fin N₂, (c₂ i : ℝ) • e i.1)) =
          ∑ i : Fin N, ((p₁ i + p₂ i : ℚ) : ℝ) * dVal w i.1 := by
        rw [← hs12]; exact (hrat_deriv w N (fun i => p₁ i + p₂ i)).deriv
      rw [hd12, hd1, hd2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    -- Pass from dense `V_ℚ` to `v₁, v₂` by `Mw`-Lipschitzness of `ℓ`
    have hMw_nn : 0 ≤ Mw := mul_nonneg L.coe_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    refine eq_of_forall_dist_le fun ε hε => ?_
    rw [Real.dist_eq]
    obtain ⟨N₁, c₁, hc₁⟩ := hVQ_dense v₁ (ε / (4 * (Mw + 1))) (by positivity)
    obtain ⟨N₂, c₂, hc₂⟩ := hVQ_dense v₂ (ε / (4 * (Mw + 1))) (by positivity)
    let u₁ : X := ∑ i : Fin N₁, (c₁ i : ℝ) • e i.1
    let u₂ : X := ∑ i : Fin N₂, (c₂ i : ℝ) • e i.1
    have h0 := hℓ_add_rat N₁ N₂ c₁ c₂
    have ha : |ℓ (v₁ + v₂) - ℓ (u₁ + u₂)| ≤ Mw * (‖u₁ - v₁‖ + ‖u₂ - v₂‖) := by
      have htri : ‖(v₁ + v₂) - (u₁ + u₂)‖ ≤ ‖u₁ - v₁‖ + ‖u₂ - v₂‖ := by
        calc ‖(v₁ + v₂) - (u₁ + u₂)‖ = ‖(v₁ - u₁) + (v₂ - u₂)‖ := by congr 1; abel
          _ ≤ ‖v₁ - u₁‖ + ‖v₂ - u₂‖ := norm_add_le _ _
          _ = ‖u₁ - v₁‖ + ‖u₂ - v₂‖ := by rw [norm_sub_rev v₁ u₁, norm_sub_rev v₂ u₂]
      exact (hℓ_lip _ _).trans (mul_le_mul_of_nonneg_left htri hMw_nn)
    have hb : |ℓ v₁ - ℓ u₁| ≤ Mw * ‖u₁ - v₁‖ := by
      rw [norm_sub_rev u₁ v₁]; exact hℓ_lip v₁ u₁
    have hc : |ℓ v₂ - ℓ u₂| ≤ Mw * ‖u₂ - v₂‖ := by
      rw [norm_sub_rev u₂ v₂]; exact hℓ_lip v₂ u₂
    have hdiff : ℓ (v₁ + v₂) - (ℓ v₁ + ℓ v₂) =
        (ℓ (v₁ + v₂) - ℓ (u₁ + u₂)) - (ℓ v₁ - ℓ u₁) - (ℓ v₂ - ℓ u₂) := by linarith
    have hbound : |ℓ (v₁ + v₂) - (ℓ v₁ + ℓ v₂)| ≤
        |ℓ (v₁ + v₂) - ℓ (u₁ + u₂)| + |ℓ v₁ - ℓ u₁| + |ℓ v₂ - ℓ u₂| := by
      rw [hdiff]
      have h1 := abs_sub_le ((ℓ (v₁ + v₂) - ℓ (u₁ + u₂)) - (ℓ v₁ - ℓ u₁)) 0 (ℓ v₂ - ℓ u₂)
      have h2 := abs_sub_le (ℓ (v₁ + v₂) - ℓ (u₁ + u₂)) 0 (ℓ v₁ - ℓ u₁)
      simp only [sub_zero, zero_sub, abs_neg] at h1 h2
      linarith
    have hstep : |ℓ (v₁ + v₂) - (ℓ v₁ + ℓ v₂)| ≤ 2 * Mw * (‖u₁ - v₁‖ + ‖u₂ - v₂‖) := by linarith
    have hsum_le : ‖u₁ - v₁‖ + ‖u₂ - v₂‖ ≤ 2 * (ε / (4 * (Mw + 1))) := by linarith
    have hfinal : 2 * Mw * (‖u₁ - v₁‖ + ‖u₂ - v₂‖) ≤ 4 * Mw * (ε / (4 * (Mw + 1))) := by
      have := mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ 2 * Mw)
      linarith
    have hle_ε : 4 * Mw * (ε / (4 * (Mw + 1))) ≤ ε := by
      have hpos : 0 < 4 * (Mw + 1) := by linarith
      rw [mul_div_assoc', div_le_iff₀ hpos]
      nlinarith
    linarith
  exact ⟨hd_diff_v, hd_add_v⟩

/-- Step 3.2: extend `HasDerivAt` and additivity in `v` from dense tuples `d ∘ w` to all
`w : Fin n → X` using the multilinear telescoping bound. -/
private lemma extend_gateaux_in_w.{u} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x₀ x : X} {r : ℝ} (hr_pos : 0 < r) {L : NNReal}
    {g : X → ContinuousMultilinearMap ℝ (fun _ : Fin n => X) ℝ}
    (hx_ball : x ∈ Metric.ball x₀ (r / 2)) (hg_lip : LipschitzOnWith L g (Metric.ball x₀ r))
    {d : ℕ → X} (hd_dense : DenseRange d)
    (hd_diff_v : ∀ (w : Fin n → ℕ) (v : X),
      DifferentiableAt ℝ (fun t : ℝ => g (x + t • v) (fun j => d (w j))) 0)
    (hd_add_v : ∀ (w : Fin n → ℕ) (v₁ v₂ : X),
      deriv (fun t : ℝ => g (x + t • (v₁ + v₂)) (fun j => d (w j))) 0 =
        deriv (fun t : ℝ => g (x + t • v₁) (fun j => d (w j))) 0 +
          deriv (fun t : ℝ => g (x + t • v₂) (fun j => d (w j))) 0) :
    (∀ (v : X) (w : Fin n → X), DifferentiableAt ℝ (fun t : ℝ => g (x + t • v) w) 0) ∧
    (∀ (v₁ v₂ : X) (w : Fin n → X),
      deriv (fun t : ℝ => g (x + t • (v₁ + v₂)) w) 0 =
        deriv (fun t : ℝ => g (x + t • v₁) w) 0 + deriv (fun t : ℝ => g (x + t • v₂) w) 0) := by
  have hball_x := ball_half_subset_of_mem hx_ball
  -- Uniform difference-quotient bound in `w` via telescoping `continuousMultilinearMap_sub_le`
  have hq_lip_w : ∀ (v : X) (w₁ w₂ : Fin n → X) (t : ℝ), t ≠ 0 →
      |t| * ‖v‖ < r / 2 →
      |t⁻¹ * (g (x + t • v) w₁ - g x w₁) - t⁻¹ * (g (x + t • v) w₂ - g x w₂)| ≤
        (L : ℝ) * ‖v‖ * (n : ℝ) * (max 1 (max ‖w₁‖ ‖w₂‖)) ^ n * ‖w₁ - w₂‖ := by
    intro v w₁ w₂ t ht hv
    have hm : x + t • v ∈ Metric.ball x₀ r := hball_x (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; exact hv)
    let Tt : ContinuousMultilinearMap ℝ (fun _ : Fin n => X) ℝ := t⁻¹ • (g (x + t • v) - g x)
    have hTt_norm : ‖Tt‖ ≤ (L : ℝ) * ‖v‖ := by
      have hpos : 0 < |t| := abs_pos.mpr ht
      have hlip : ‖g (x + t • v) - g x‖ ≤ (L : ℝ) * (|t| * ‖v‖) := by
        have h := hg_lip.dist_le_mul _ hm x (hball_x (Metric.mem_ball_self (by linarith)))
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
        exact h
      dsimp only [Tt]
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      calc |t|⁻¹ * ‖g (x + t • v) - g x‖
          ≤ |t|⁻¹ * ((L : ℝ) * (|t| * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hpos.le)
        _ = (L : ℝ) * ‖v‖ := by field_simp [hpos.ne']
    have hrew : t⁻¹ * (g (x + t • v) w₁ - g x w₁) - t⁻¹ * (g (x + t • v) w₂ - g x w₂) =
        Tt w₁ - Tt w₂ := by
      simp [Tt, smul_eq_mul]
    rw [hrew, ← Real.norm_eq_abs]
    have htel := continuousMultilinearMap_sub_le Tt w₁ w₂
    have hRnn : 0 ≤ (n : ℝ) * (max 1 (max ‖w₁‖ ‖w₂‖)) ^ n * ‖w₁ - w₂‖ := by
      have h1 : (0 : ℝ) ≤ max 1 (max ‖w₁‖ ‖w₂‖) := zero_le_one.trans (le_max_left _ _)
      positivity
    calc ‖Tt w₁ - Tt w₂‖
        ≤ ‖Tt‖ * ((n : ℝ) * (max 1 (max ‖w₁‖ ‖w₂‖)) ^ n * ‖w₁ - w₂‖) := by linarith
      _ ≤ ((L : ℝ) * ‖v‖) * ((n : ℝ) * (max 1 (max ‖w₁‖ ‖w₂‖)) ^ n * ‖w₁ - w₂‖) :=
            mul_le_mul_of_nonneg_right hTt_norm hRnn
      _ = (L : ℝ) * ‖v‖ * (n : ℝ) * (max 1 (max ‖w₁‖ ‖w₂‖)) ^ n * ‖w₁ - w₂‖ := by ring
  -- Step 3.2: Extend `HasDerivAt` from dense tuples `d ∘ w` to ALL `w : Fin n → X`
  have hdense_tuple : ∀ (w : Fin n → X),
      ∃ seq : ℕ → (Fin n → ℕ),
        (∀ m : ℕ, ‖(fun j => d (seq m j)) - w‖ < ((m : ℝ) + 1)⁻¹) ∧
        (∀ m : ℕ, ‖(fun j => d (seq m j))‖ ≤ ‖w‖ + 1) := by
    intro w
    have hex : ∀ (m : ℕ) (j : Fin n), ∃ k : ℕ, ‖d k - w j‖ < ((m : ℝ) + 1)⁻¹ := fun m j => by
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hd_dense (w j)) (((m : ℝ) + 1)⁻¹) (by positivity)
      exact ⟨k, by simpa [dist_eq_norm, norm_sub_rev] using hk⟩
    choose seq hseq using hex
    refine ⟨seq, fun m => ?_, fun m => ?_⟩
    · rw [pi_norm_lt_iff (by positivity)]
      intro j
      exact hseq m j
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      have h1 : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have htri : ‖d (seq m j)‖ ≤ ‖d (seq m j) - w j‖ + ‖w j‖ := by
        simpa [sub_add_cancel] using norm_add_le (d (seq m j) - w j) (w j)
      have hj : ‖w j‖ ≤ ‖w‖ := norm_le_pi_norm w j
      linarith [hseq m j]
  have hall_diff : ∀ (v : X) (w : Fin n → X),
      DifferentiableAt ℝ (fun t : ℝ => g (x + t • v) w) 0 := by
    intro v w
    obtain ⟨wseq, hw_close, hw_bdd⟩ := hdense_tuple w
    let Wseq : ℕ → Fin n → X := fun m j => d (wseq m j)
    let R₀ : ℝ := max 1 (‖w‖ + 1)
    have hR0_ge1 : 1 ≤ R₀ := le_max_left _ _
    let Cw : ℝ := (L : ℝ) * ‖v‖ * (n : ℝ) * R₀ ^ n
    have hCw_nn : 0 ≤ Cw := by
      have : 0 ≤ R₀ := zero_le_one.trans hR0_ge1
      positivity
    let Lseq : ℕ → ℝ := fun m => deriv (fun t : ℝ => g (x + t • v) (Wseq m)) 0
    have hLseq_deriv : ∀ m : ℕ, HasDerivAt (fun t : ℝ => g (x + t • v) (Wseq m)) (Lseq m) 0 :=
      fun m => (hd_diff_v (wseq m) v).hasDerivAt
    have hRmax : ∀ m₁ m₂ : ℕ, max 1 (max ‖Wseq m₁‖ ‖Wseq m₂‖) ≤ R₀ := fun m₁ m₂ =>
      max_le hR0_ge1 (max_le ((hw_bdd m₁).trans (le_max_right _ _)) ((hw_bdd m₂).trans (le_max_right _ _)))
    have hRmax_w : ∀ m : ℕ, max 1 (max ‖w‖ ‖Wseq m‖) ≤ R₀ := fun m =>
      max_le hR0_ge1 (max_le ((by linarith : ‖w‖ ≤ ‖w‖ + 1).trans (le_max_right _ _))
        ((hw_bdd m).trans (le_max_right _ _)))
    have hLseq_lip : ∀ m₁ m₂ : ℕ, |Lseq m₁ - Lseq m₂| ≤ Cw * ‖Wseq m₁ - Wseq m₂‖ := by
      intro m₁ m₂
      have h1 := hasDerivAt_iff_tendsto_slope.mp (hLseq_deriv m₁)
      have h2 := hasDerivAt_iff_tendsto_slope.mp (hLseq_deriv m₂)
      have hsub : Tendsto (fun t : ℝ =>
          |t⁻¹ * (g (x + t • v) (Wseq m₁) - g x (Wseq m₁)) -
            t⁻¹ * (g (x + t • v) (Wseq m₂) - g x (Wseq m₂))|)
          (𝓝[≠] 0) (𝓝 |Lseq m₁ - Lseq m₂|) := by
        refine (h1.sub h2).abs.congr fun t => ?_
        simp [slope_def_field, zero_smul, add_zero, div_eq_inv_mul]
      refine le_of_tendsto hsub ?_
      let δ : ℝ := (r / 2) / (‖v‖ + 1)
      have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht ht_ne
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      have hv_lt : |t| * ‖v‖ < r / 2 := by
        have hlt : |t| * (‖v‖ + 1) < r / 2 := (lt_div_iff₀ (by positivity)).mp ht
        nlinarith [abs_nonneg t]
      have hb := hq_lip_w v (Wseq m₁) (Wseq m₂) t ht_ne hv_lt
      have hpow : (max 1 (max ‖Wseq m₁‖ ‖Wseq m₂‖)) ^ n ≤ R₀ ^ n :=
        pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (hRmax m₁ m₂) n
      have hmul_le : (L : ℝ) * ‖v‖ * (n : ℝ) * (max 1 (max ‖Wseq m₁‖ ‖Wseq m₂‖)) ^ n ≤ Cw :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      exact hb.trans (mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _))
    have hLseq_cauchy : CauchySeq Lseq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * (Cw + 1)) by positivity)
      refine ⟨M, fun m₁ hm₁ m₂ hm₂ => ?_⟩
      rw [Real.dist_eq]
      have htri : ‖Wseq m₁ - Wseq m₂‖ ≤ ‖Wseq m₁ - w‖ + ‖Wseq m₂ - w‖ := by
        calc ‖Wseq m₁ - Wseq m₂‖ = ‖(Wseq m₁ - w) + (w - Wseq m₂)‖ := by congr 1; abel
          _ ≤ ‖Wseq m₁ - w‖ + ‖w - Wseq m₂‖ := norm_add_le _ _
          _ = ‖Wseq m₁ - w‖ + ‖Wseq m₂ - w‖ := by rw [norm_sub_rev w (Wseq m₂)]
      have h1 : ((m₁ : ℝ) + 1)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm₁ 1)
      have h2 : ((m₂ : ℝ) + 1)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm₂ 1)
      have h3 : ((M : ℝ) + 1)⁻¹ < ε / (2 * (Cw + 1)) := by simpa [one_div] using hM
      have hdist_w : ‖Wseq m₁ - Wseq m₂‖ < 2 * (ε / (2 * (Cw + 1))) :=
        lt_of_le_of_lt htri (by linarith [hw_close m₁, hw_close m₂])
      have hmul : Cw * ‖Wseq m₁ - Wseq m₂‖ ≤ (Cw + 1) * ‖Wseq m₁ - Wseq m₂‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have hpos : 0 < Cw + 1 := by linarith
      have hlt_ε : (Cw + 1) * (2 * (ε / (2 * (Cw + 1)))) = ε := by field_simp [hpos.ne']
      exact (hLseq_lip m₁ m₂).trans_lt (hmul.trans_lt (by
        calc (Cw + 1) * ‖Wseq m₁ - Wseq m₂‖ < (Cw + 1) * (2 * (ε / (2 * (Cw + 1)))) :=
              mul_lt_mul_of_pos_left hdist_w hpos
          _ = ε := hlt_ε))
    obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete hLseq_cauchy
    suffices HasDerivAt (fun t : ℝ => g (x + t • v) w) ℓ 0 from this.differentiableAt
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope : ∀ t : ℝ, slope (fun s => g (x + s • v) w) 0 t = t⁻¹ * (g (x + t • v) w - g x w) :=
      fun t => by simp [slope_def_field, zero_smul, add_zero, div_eq_inv_mul]
    refine Tendsto.congr (fun t => (hslope t).symm) ?_
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rw [Metric.tendsto_atTop] at hℓ
    obtain ⟨M₁, hM₁⟩ := hℓ (ε / 3) (by linarith)
    obtain ⟨M₂, hM₂⟩ := exists_nat_one_div_lt (show 0 < ε / (3 * (Cw + 1)) by positivity)
    let m := max M₁ M₂
    have hL_close : |Lseq m - ℓ| < ε / 3 := by
      simpa [Real.dist_eq] using hM₁ m (le_max_left M₁ M₂)
    have hw_c : Cw * ‖w - Wseq m‖ < ε / 3 := by
      have hle : ((m : ℝ) + 1)⁻¹ ≤ ((M₂ : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_right M₁ M₂) 1)
      have hlt : ‖w - Wseq m‖ < ε / (3 * (Cw + 1)) := by
        rw [norm_sub_rev]
        calc ‖Wseq m - w‖ < ((m : ℝ) + 1)⁻¹ := hw_close m
          _ ≤ ((M₂ : ℝ) + 1)⁻¹ := hle
          _ < ε / (3 * (Cw + 1)) := by simpa [one_div] using hM₂
      have hpos : 0 < Cw + 1 := by linarith
      calc Cw * ‖w - Wseq m‖ ≤ (Cw + 1) * ‖w - Wseq m‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (Cw + 1) * (ε / (3 * (Cw + 1))) := mul_lt_mul_of_pos_left hlt hpos
        _ = ε / 3 := by field_simp [hpos.ne']
    have htm := hasDerivAt_iff_tendsto_slope.mp (hLseq_deriv m)
    rw [Metric.tendsto_nhdsWithin_nhds] at htm
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := htm (ε / 3) (by linarith)
    let δ : ℝ := min δ₁ ((r / 2) / (‖v‖ + 1))
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (div_pos (by linarith) (by positivity))
    refine ⟨δ, hδ_pos, ?_⟩
    intro t ht_ne ht_lt
    rw [Real.dist_eq, sub_zero] at ht_lt
    rw [Real.dist_eq]
    have ht1 : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero]; exact ht_lt.trans_le (min_le_left _ _)
    have ht2 : |t| < (r / 2) / (‖v‖ + 1) := ht_lt.trans_le (min_le_right _ _)
    have hbv : |t| * ‖v‖ < r / 2 := by
      have hlt : |t| * (‖v‖ + 1) < r / 2 := (lt_div_iff₀ (by positivity)).mp ht2
      nlinarith [abs_nonneg t]
    have hterm1 : |t⁻¹ * (g (x + t • v) w - g x w) - t⁻¹ * (g (x + t • v) (Wseq m) - g x (Wseq m))| ≤
        Cw * ‖w - Wseq m‖ := by
      have hb := hq_lip_w v w (Wseq m) t ht_ne hbv
      have hpow : (max 1 (max ‖w‖ ‖Wseq m‖)) ^ n ≤ R₀ ^ n :=
        pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (hRmax_w m) n
      have hmul_le : (L : ℝ) * ‖v‖ * (n : ℝ) * (max 1 (max ‖w‖ ‖Wseq m‖)) ^ n ≤ Cw :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      exact hb.trans (mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _))
    have hterm2 : |t⁻¹ * (g (x + t • v) (Wseq m) - g x (Wseq m)) - Lseq m| < ε / 3 := by
      have h := hδ₁ ht_ne ht1
      simpa [Real.dist_eq, slope_def_field, zero_smul, add_zero, div_eq_inv_mul] using h
    have htri1 := abs_sub_le (t⁻¹ * (g (x + t • v) w - g x w))
      (t⁻¹ * (g (x + t • v) (Wseq m) - g x (Wseq m))) ℓ
    have htri2 := abs_sub_le (t⁻¹ * (g (x + t • v) (Wseq m) - g x (Wseq m))) (Lseq m) ℓ
    linarith
  -- Step 3.3: Package `Φ v w := deriv (fun t => g (x + t • v) w) 0` as a bounded `(n + 1)`-linear map
  let Φ : X → (Fin n → X) → ℝ := fun v w => deriv (fun t : ℝ => g (x + t • v) w) 0
  have hΦ_deriv : ∀ (v : X) (w : Fin n → X), HasDerivAt (fun t : ℝ => g (x + t • v) w) (Φ v w) 0 :=
    fun v w => (hall_diff v w).hasDerivAt
  have hΦ_lip_w : ∀ (v : X) (w₁ w₂ : Fin n → X),
      |Φ v w₁ - Φ v w₂| ≤ (L : ℝ) * ‖v‖ * (n : ℝ) * (max 1 (max ‖w₁‖ ‖w₂‖)) ^ n * ‖w₁ - w₂‖ := by
    intro v w₁ w₂
    have h1 := hasDerivAt_iff_tendsto_slope.mp (hΦ_deriv v w₁)
    have h2 := hasDerivAt_iff_tendsto_slope.mp (hΦ_deriv v w₂)
    have hsub : Tendsto (fun t : ℝ =>
        |t⁻¹ * (g (x + t • v) w₁ - g x w₁) - t⁻¹ * (g (x + t • v) w₂ - g x w₂)|)
        (𝓝[≠] 0) (𝓝 |Φ v w₁ - Φ v w₂|) := by
      refine (h1.sub h2).abs.congr fun t => ?_
      simp [slope_def_field, zero_smul, add_zero, div_eq_inv_mul]
    refine le_of_tendsto hsub ?_
    let δ : ℝ := (r / 2) / (‖v‖ + 1)
    have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht ht_ne
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hv_lt : |t| * ‖v‖ < r / 2 := by
      have hlt : |t| * (‖v‖ + 1) < r / 2 := (lt_div_iff₀ (by positivity)).mp ht
      nlinarith [abs_nonneg t]
    exact hq_lip_w v w₁ w₂ t ht_ne hv_lt
  have hΦ_add_v : ∀ (v₁ v₂ : X) (w : Fin n → X), Φ (v₁ + v₂) w = Φ v₁ w + Φ v₂ w := by
    intro v₁ v₂ w
    obtain ⟨wseq, hw_close, hw_bdd⟩ := hdense_tuple w
    let Wseq : ℕ → Fin n → X := fun m j => d (wseq m j)
    let R₀ : ℝ := max 1 (‖w‖ + 1)
    have hR0_ge1 : 1 ≤ R₀ := le_max_left _ _
    have hlim_v : ∀ u : X, Tendsto (fun m => Φ u (Wseq m)) atTop (𝓝 (Φ u w)) := by
      intro u
      rw [Metric.tendsto_atTop]
      intro ε hε
      let Cu : ℝ := (L : ℝ) * ‖u‖ * (n : ℝ) * R₀ ^ n
      have hCu_nn : 0 ≤ Cu := by have : 0 ≤ R₀ := zero_le_one.trans hR0_ge1; positivity
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show 0 < ε / (Cu + 1) by positivity)
      refine ⟨M, fun m hm => ?_⟩
      rw [Real.dist_eq]
      have hRmax : max 1 (max ‖Wseq m‖ ‖w‖) ≤ R₀ :=
        max_le hR0_ge1 (max_le ((hw_bdd m).trans (le_max_right _ _))
          ((by linarith : ‖w‖ ≤ ‖w‖ + 1).trans (le_max_right _ _)))
      have hpow : (max 1 (max ‖Wseq m‖ ‖w‖)) ^ n ≤ R₀ ^ n :=
        pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hRmax n
      have hle : ((m : ℝ) + 1)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      have hlt : ‖Wseq m - w‖ < ε / (Cu + 1) :=
        calc ‖Wseq m - w‖ < ((m : ℝ) + 1)⁻¹ := hw_close m
          _ ≤ ((M : ℝ) + 1)⁻¹ := hle
          _ < ε / (Cu + 1) := by simpa [one_div] using hM
      have hpos : 0 < Cu + 1 := by linarith
      calc |Φ u (Wseq m) - Φ u w|
          ≤ ((L : ℝ) * ‖u‖ * (n : ℝ) * (max 1 (max ‖Wseq m‖ ‖w‖)) ^ n) * ‖Wseq m - w‖ :=
            hΦ_lip_w u (Wseq m) w
        _ ≤ Cu * ‖Wseq m - w‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (norm_nonneg _)
        _ ≤ (Cu + 1) * ‖Wseq m - w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (Cu + 1) * (ε / (Cu + 1)) := mul_lt_mul_of_pos_left hlt hpos
        _ = ε := by field_simp [hpos.ne']
    have ht1 : Tendsto (fun m => Φ (v₁ + v₂) (Wseq m)) atTop (𝓝 (Φ (v₁ + v₂) w)) := hlim_v (v₁ + v₂)
    have ht2 : Tendsto (fun m => Φ v₁ (Wseq m) + Φ v₂ (Wseq m)) atTop (𝓝 (Φ v₁ w + Φ v₂ w)) :=
      (hlim_v v₁).add (hlim_v v₂)
    have heq_seq : (fun m => Φ (v₁ + v₂) (Wseq m)) = fun m => Φ v₁ (Wseq m) + Φ v₂ (Wseq m) :=
      funext fun m => hd_add_v (wseq m) v₁ v₂
    rw [heq_seq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  exact ⟨hall_diff, hΦ_add_v⟩

/-- Step 3.3: package `Φ v w := deriv (fun t => g (x + t • v) w) 0` as a bounded `(n + 1)`-linear
form via `MultilinearMap.mkContinuous`. -/
private lemma package_multilinear_gateaux.{u} {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x₀ x : X} {r : ℝ} (hr_pos : 0 < r) {L : NNReal}
    {g : X → ContinuousMultilinearMap ℝ (fun _ : Fin n => X) ℝ}
    (hx_ball : x ∈ Metric.ball x₀ (r / 2)) (hg_lip : LipschitzOnWith L g (Metric.ball x₀ r))
    (hall_diff : ∀ (v : X) (w : Fin n → X), DifferentiableAt ℝ (fun t : ℝ => g (x + t • v) w) 0)
    (hΦ_add_v : ∀ (v₁ v₂ : X) (w : Fin n → X),
      deriv (fun t : ℝ => g (x + t • (v₁ + v₂)) w) 0 =
        deriv (fun t : ℝ => g (x + t • v₁) w) 0 + deriv (fun t : ℝ => g (x + t • v₂) w) 0) :
    ∃ D : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => X) ℝ,
      ∀ (v : X) (w : Fin n → X),
        HasDerivAt (fun t : ℝ => g (x + t • v) w) (D (Fin.cons v w)) 0 := by
  have hq_lip_v := diffQuot_sub_v_le hx_ball hg_lip
  let Φ : X → (Fin n → X) → ℝ := fun v w => deriv (fun t : ℝ => g (x + t • v) w) 0
  have hΦ_deriv : ∀ (v : X) (w : Fin n → X), HasDerivAt (fun t : ℝ => g (x + t • v) w) (Φ v w) 0 :=
    fun v w => (hall_diff v w).hasDerivAt
  have hΦ_smul_v : ∀ (c : ℝ) (v : X) (w : Fin n → X), Φ (c • v) w = c * Φ v w := by
    intro c v w
    have hlin_t : HasDerivAt (fun t : ℝ => c * t) c (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    have h0 : HasDerivAt (fun t : ℝ => g (x + t • v) w) (Φ v w) (c * (0 : ℝ)) := by
      simpa using hΦ_deriv v w
    have hcomp : HasDerivAt (fun t : ℝ => g (x + (c * t) • v) w) (Φ v w * c) (0 : ℝ) :=
      HasDerivAt.comp (0 : ℝ) h0 hlin_t
    have heq : (fun t : ℝ => g (x + (c * t) • v) w) = fun t : ℝ => g (x + t • (c • v)) w := by
      funext t
      simp only [smul_smul, mul_comm]
    rw [heq] at hcomp
    have huniq := (hΦ_deriv (c • v) w).unique hcomp
    simpa [mul_comm] using huniq
  have hΦ_bound : ∀ (v : X) (w : Fin n → X), ‖Φ v w‖ ≤ (L : ℝ) * ‖v‖ * ∏ j : Fin n, ‖w j‖ := by
    intro v w
    have h1 := hasDerivAt_iff_tendsto_slope.mp (hΦ_deriv v w)
    have hlim : Tendsto (fun t : ℝ => |t⁻¹ * (g (x + t • v) w - g x w)|) (𝓝[≠] 0) (𝓝 |Φ v w|) := by
      refine h1.abs.congr fun t => ?_
      simp [slope_def_field, zero_smul, add_zero, div_eq_inv_mul]
    refine le_of_tendsto hlim ?_
    let δ : ℝ := (r / 2) / (‖v‖ + 1)
    have hδ_pos : 0 < δ := div_pos (by linarith) (by positivity)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht ht_ne
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hv_lt : |t| * ‖v‖ < r / 2 := by
      have hlt : |t| * (‖v‖ + 1) < r / 2 := (lt_div_iff₀ (by positivity)).mp ht
      nlinarith [abs_nonneg t]
    have h0 : |t⁻¹ * (g (x + t • v) w - g x w) - t⁻¹ * (g (x + t • (0 : X)) w - g x w)| ≤
        (L : ℝ) * ‖v - 0‖ * ∏ j : Fin n, ‖w j‖ :=
      hq_lip_v v 0 w t ht_ne hv_lt (by simp [hr_pos])
    simpa using h0
  let Mraw : MultilinearMap ℝ (fun _ : Fin (n + 1) => X) ℝ :=
    { toFun := fun u => Φ (u 0) (Fin.tail u)
      map_update_add' := fun u j a b => by
        refine Fin.cases ?_ (fun i => ?_) j
        · have htail : Fin.tail (Function.update u 0 (a + b)) = Fin.tail u := by
            ext k; simp [Fin.tail, Function.update]
          have htail_a : Fin.tail (Function.update u 0 a) = Fin.tail u := by
            ext k; simp [Fin.tail, Function.update]
          have htail_b : Fin.tail (Function.update u 0 b) = Fin.tail u := by
            ext k; simp [Fin.tail, Function.update]
          simp only [Function.update_self, htail, htail_a, htail_b]
          exact hΦ_add_v a b (Fin.tail u)
        · have h0_ab : Function.update u i.succ (a + b) 0 = u 0 :=
            Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
          have h0_a : Function.update u i.succ a 0 = u 0 :=
            Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
          have h0_b : Function.update u i.succ b 0 = u 0 :=
            Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
          have ht_ab : Fin.tail (Function.update u i.succ (a + b)) =
              Function.update (Fin.tail u) i (a + b) := by
            ext k; simp [Fin.tail, Function.update]
          have ht_a : Fin.tail (Function.update u i.succ a) =
              Function.update (Fin.tail u) i a := by
            ext k; simp [Fin.tail, Function.update]
          have ht_b : Fin.tail (Function.update u i.succ b) =
              Function.update (Fin.tail u) i b := by
            ext k; simp [Fin.tail, Function.update]
          rw [h0_ab, h0_a, h0_b, ht_ab, ht_a, ht_b]
          have hsum := (hΦ_deriv (u 0) (Function.update (Fin.tail u) i a)).add
            (hΦ_deriv (u 0) (Function.update (Fin.tail u) i b))
          have hfn : (fun t : ℝ => g (x + t • u 0) (Function.update (Fin.tail u) i (a + b))) =
              (fun t : ℝ => g (x + t • u 0) (Function.update (Fin.tail u) i a)) +
              (fun t : ℝ => g (x + t • u 0) (Function.update (Fin.tail u) i b)) := by
            funext t; exact (g (x + t • u 0)).map_update_add (Fin.tail u) i a b
          rw [← hfn] at hsum
          exact (hΦ_deriv (u 0) (Function.update (Fin.tail u) i (a + b))).unique hsum
      map_update_smul' := fun u j c a => by
        refine Fin.cases ?_ (fun i => ?_) j
        · have htail : Fin.tail (Function.update u 0 (c • a)) = Fin.tail u := by
            ext k; simp [Fin.tail, Function.update]
          have htail_a : Fin.tail (Function.update u 0 a) = Fin.tail u := by
            ext k; simp [Fin.tail, Function.update]
          simp only [Function.update_self, htail, htail_a, smul_eq_mul]
          exact hΦ_smul_v c a (Fin.tail u)
        · have h0_ca : Function.update u i.succ (c • a) 0 = u 0 :=
            Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
          have h0_a : Function.update u i.succ a 0 = u 0 :=
            Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
          have ht_ca : Fin.tail (Function.update u i.succ (c • a)) =
              Function.update (Fin.tail u) i (c • a) := by
            ext k; simp [Fin.tail, Function.update]
          have ht_a : Fin.tail (Function.update u i.succ a) =
              Function.update (Fin.tail u) i a := by
            ext k; simp [Fin.tail, Function.update]
          rw [h0_ca, h0_a, ht_ca, ht_a, smul_eq_mul]
          have hsc := (hΦ_deriv (u 0) (Function.update (Fin.tail u) i a)).const_mul c
          have hfn : (fun t : ℝ => g (x + t • u 0) (Function.update (Fin.tail u) i (c • a))) =
              fun t : ℝ => c * g (x + t • u 0) (Function.update (Fin.tail u) i a) := by
            funext t
            simp [smul_eq_mul]
          rw [← hfn] at hsc
          exact (hΦ_deriv (u 0) (Function.update (Fin.tail u) i (c • a))).unique hsc }
  let D : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => X) ℝ :=
    Mraw.mkContinuous (L : ℝ) fun u => by
      have hb := hΦ_bound (u 0) (Fin.tail u)
      simpa [Mraw, Fin.prod_univ_succ, Fin.tail, mul_assoc] using hb
  refine ⟨D, fun v w => ?_⟩
  have hD_eq : D (Fin.cons v w) = Φ v w := by
    simp [D, Mraw, Fin.cons_zero, Fin.tail_cons]
  rw [hD_eq]
  exact hΦ_deriv v w

/-- Pure-kernel proof of `ExistsWeakStarGateauxMultilinear.{u}` (Aronszajn 1976 / Mankiewicz 1973,
existential weak*-Gâteaux form for locally Lipschitz maps into bounded `n`-linear forms). -/
theorem existsWeakStarGateauxMultilinear_pure.{u} : ExistsWeakStarGateauxMultilinear.{u} := by
  intro X _ _ _ _ n U hU hUne g hg
  obtain ⟨x₀, hx₀⟩ := hUne
  -- Trivial `Subsingleton X` fast path
  by_cases hsub : Subsingleton X
  · refine ⟨x₀, hx₀, 0, fun v w => ?_⟩
    have hconst : (fun t : ℝ => g (x₀ + t • v) w) = fun _ => g x₀ w :=
      funext fun t => by rw [hsub.elim (x₀ + t • v) x₀]
    rw [hconst]
    simpa using hasDerivAt_const (0 : ℝ) (g x₀ w)
  -- Local ball `Metric.ball x₀ r ⊆ U` on which `g` is `L`-Lipschitz
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨r₂, hr₂_pos, L, hL_lip⟩ := hg x₀ hx₀
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hr_sub_U : Metric.ball x₀ r ⊆ U :=
    (Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hr₁_sub
  have hg_lip : LipschitzOnWith L g (Metric.ball x₀ r) :=
    hL_lip.mono (Metric.ball_subset_ball (min_le_right r₁ r₂))
  -- Countable dense sequence `d : ℕ → X`
  obtain ⟨S, hS_ct, hS_dense⟩ := TopologicalSpace.exists_countable_dense X
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy⟩ := hS_dense.exists_mem_open isOpen_univ ⟨x₀, trivial⟩
    exact ⟨y, hy.1⟩
  obtain ⟨d, hd_eq⟩ := hS_ct.exists_eq_range hS_ne
  have hd_dense : DenseRange d := by rwa [DenseRange, ← hd_eq]
  -- Assemble Steps 2, 3.1, 3.2, and 3.3
  obtain ⟨x, hx_ball, dVal, hrat_deriv⟩ := exists_dense_gateaux_point hr_pos hg_lip d
  have hx_U : x ∈ U := hr_sub_U (Metric.ball_subset_ball (by linarith : r / 2 ≤ r) hx_ball)
  obtain ⟨hd_diff_v, hd_add_v⟩ := extend_gateaux_in_v hr_pos hx_ball hg_lip hd_dense hrat_deriv
  obtain ⟨hall_diff, hΦ_add_v⟩ := extend_gateaux_in_w hr_pos hx_ball hg_lip hd_dense hd_diff_v hd_add_v
  obtain ⟨D, hD⟩ := package_multilinear_gateaux hr_pos hx_ball hg_lip hall_diff hΦ_add_v
  exact ⟨x, hx_U, D, hD⟩

end UniformExtension

end MicrotransitiveBanachSpacesAreHilbert.Problem15

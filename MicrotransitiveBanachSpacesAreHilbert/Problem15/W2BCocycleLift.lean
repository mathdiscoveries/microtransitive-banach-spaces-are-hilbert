/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Tactic

/-!
# Homotopy Lifting for Local Cocycles and for Covering Maps

Topological cores of the two homotopy cases of the proof, Section B6 (`c = 2` and `c = 3`).
Neither needs the simple connectivity of `S³` nor a path-independence argument: in both cases
the lift is built along the homotopy parameter, starting from an explicit lift at time `0`.

* `IsLocalCocycle q δ`: a positive scale `δ` and a map `q : M → M → G` into a topological group
  with `q a a = 1`, the cocycle law `q a c = q b c * q a b` on triples of pairwise distance
  `< δ`, and `q a b → 1` uniformly as `dist a b → 0`.
* `IsLocalCocycle.continuousAt`: such a `q` is jointly continuous near the diagonal.
* `cocycle_homotopy_lift`: for a compact pseudometric space `B`, a homotopy
  `Φ : I × B → M` and a continuous `f₀ : B → G` compatible with `q` along `Φ(0, ·)`, there is a
  continuous `F : I × B → G` with `F(0, ·) = f₀` that is compatible with `q` along every
  slice `Φ(t, ·)`.
* `cocycle_homotopy_lift_const`: if moreover `Φ(1, ·)` is constant and `B` is preconnected,
  then `F(1, ·)` is constant (the discrete monodromy argument of case `c = 3`).
* `covering_homotopy_lift_const`: the same conclusion for a covering map (case `c = 2`),
  from the homotopy lifting property of covering maps.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology unitInterval

section LocalCocycle

variable {M G : Type*} [PseudoMetricSpace M] [Group G] [TopologicalSpace G]

/-- A local `G`-valued cocycle on a pseudometric space `M` at scale `δ`. -/
structure IsLocalCocycle (q : M → M → G) (δ : ℝ) : Prop where
  pos : 0 < δ
  refl : ∀ a, q a a = 1
  cocycle : ∀ a b c, dist a b < δ → dist b c < δ → dist a c < δ → q a c = q b c * q a b
  small : ∀ U ∈ 𝓝 (1 : G), ∃ η > 0, ∀ a b, dist a b < η → q a b ∈ U

variable {q : M → M → G} {δ : ℝ}

/-- If `dist (f x) (g x) → 0` along `l`, then `q (f x) (g x) → 1` along `l`. -/
theorem IsLocalCocycle.tendsto_one (h : IsLocalCocycle q δ) {α : Type*} {l : Filter α}
    {f g : α → M} (hfg : Tendsto (fun x => dist (f x) (g x)) l (𝓝 0)) :
    Tendsto (fun x => q (f x) (g x)) l (𝓝 1) := by
  refine Filter.tendsto_def.2 fun U hU => ?_
  obtain ⟨η, hη, hqη⟩ := h.small U hU
  have hev : ∀ᶠ x in l, dist (f x) (g x) < η := (tendsto_order.1 hfg).2 η hη
  exact hev.mono fun x hx => hqη _ _ hx

variable [IsTopologicalGroup G]

/-- A local cocycle is jointly continuous at every pair of distance `< δ / 3`. -/
theorem IsLocalCocycle.continuousAt (h : IsLocalCocycle q δ) {a b : M} (hab : dist a b < δ / 3) :
    ContinuousAt (fun p : M × M => q p.1 p.2) (a, b) := by
  have hδ := h.pos
  have hnear : ∀ᶠ p : M × M in 𝓝 (a, b), dist p.1 a < δ / 3 ∧ dist p.2 b < δ / 3 := by
    have h1 : Tendsto (fun p : M × M => dist p.1 a) (𝓝 (a, b)) (𝓝 0) := by
      have := ((continuous_fst.dist continuous_const).tendsto (a, b) :
        Tendsto (fun p : M × M => dist p.1 a) (𝓝 (a, b)) (𝓝 (dist a a)))
      simpa using this
    have h2 : Tendsto (fun p : M × M => dist p.2 b) (𝓝 (a, b)) (𝓝 0) := by
      have := ((continuous_snd.dist continuous_const).tendsto (a, b) :
        Tendsto (fun p : M × M => dist p.2 b) (𝓝 (a, b)) (𝓝 (dist b b)))
      simpa using this
    exact ((tendsto_order.1 h1).2 _ (by linarith)).and ((tendsto_order.1 h2).2 _ (by linarith))
  have hev : ∀ᶠ p : M × M in 𝓝 (a, b), q b p.2 * q a b * q p.1 a = q p.1 p.2 := by
    filter_upwards [hnear] with p hp
    obtain ⟨hpa, hpb⟩ := hp
    have hap : dist a p.2 < δ := by
      have := dist_triangle a b p.2
      rw [dist_comm b p.2] at this
      linarith
    have hpp : dist p.1 p.2 < δ := by
      have := dist_triangle p.1 a p.2
      have := dist_triangle a b p.2
      rw [dist_comm b p.2] at this
      linarith
    have e1 : q p.1 p.2 = q a p.2 * q p.1 a :=
      h.cocycle p.1 a p.2 (by linarith) hap hpp
    have e2 : q a p.2 = q b p.2 * q a b :=
      h.cocycle a b p.2 (by linarith) (by rw [dist_comm]; linarith) hap
    rw [e1, e2]
  have ht1 : Tendsto (fun p : M × M => q b p.2) (𝓝 (a, b)) (𝓝 1) := by
    refine h.tendsto_one ?_
    have := ((continuous_const.dist continuous_snd).tendsto (a, b) :
      Tendsto (fun p : M × M => dist b p.2) (𝓝 (a, b)) (𝓝 (dist b b)))
    simpa using this
  have ht2 : Tendsto (fun p : M × M => q p.1 a) (𝓝 (a, b)) (𝓝 1) := by
    refine h.tendsto_one ?_
    have := ((continuous_fst.dist continuous_const).tendsto (a, b) :
      Tendsto (fun p : M × M => dist p.1 a) (𝓝 (a, b)) (𝓝 (dist a a)))
    simpa using this
  have hlim : Tendsto (fun p : M × M => q b p.2 * q a b * q p.1 a) (𝓝 (a, b))
      (𝓝 (1 * q a b * 1)) := (ht1.mul tendsto_const_nhds).mul ht2
  rw [one_mul, mul_one] at hlim
  exact hlim.congr' hev

end LocalCocycle

section Clamp

/-- The clamp `t ↦ min t (k / N)` on the unit interval. -/
noncomputable def clampI (N k : ℕ) (t : I) : I :=
  ⟨min (t : ℝ) ((k : ℝ) / N), le_min t.2.1 (by positivity), (min_le_left _ _).trans t.2.2⟩

theorem continuous_clampI (N k : ℕ) : Continuous (clampI N k) :=
  (continuous_subtype_val.min continuous_const).subtype_mk _

theorem clampI_zero (N : ℕ) (t : I) : clampI N 0 t = 0 := by
  ext
  simp [clampI, min_eq_right t.2.1]

theorem clampI_at_zero (N k : ℕ) : clampI N k 0 = 0 := by
  ext
  simp only [clampI, Set.Icc.coe_zero]
  exact min_eq_left (by positivity)

theorem clampI_self {N : ℕ} (hN : 0 < N) (t : I) : clampI N N t = t := by
  ext
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [clampI, div_self hN']
  exact min_eq_left t.2.2

theorem dist_clampI_succ (N k : ℕ) (t : I) :
    dist (clampI N k t) (clampI N (k + 1) t) ≤ 1 / N := by
  rw [Subtype.dist_eq, Real.dist_eq]
  simp only [clampI]
  calc |min (t : ℝ) ((k : ℝ) / N) - min (t : ℝ) (((k + 1 : ℕ) : ℝ) / N)|
      ≤ max |(t : ℝ) - t| |(k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N| := abs_min_sub_min_le_max _ _ _ _
    _ = 1 / N := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN; simp
      · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        have : (k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N = -(1 / N) := by
          push_cast; field_simp; ring
        rw [this, sub_self, abs_zero, abs_neg, abs_of_nonneg (by positivity)]
        exact max_eq_right (by positivity)

end Clamp

section CocycleLift

variable {M G B : Type*} [PseudoMetricSpace M] [Group G] [TopologicalSpace G]

/-- The step-by-step transport of `f₀` along the homotopy `Φ`, through the clamped times
`0 = c₀(t) ≤ c₁(t) ≤ ... ≤ c_k(t)`. -/
noncomputable def cocycleTransport (q : M → M → G) (Φ : I × B → M) (f₀ : B → G) (N : ℕ) :
    ℕ → I × B → G
  | 0 => fun p => f₀ p.2
  | k + 1 => fun p => q (Φ (clampI N k p.1, p.2)) (Φ (clampI N (k + 1) p.1, p.2)) *
      cocycleTransport q Φ f₀ N k p

variable {q : M → M → G} {δ : ℝ}

theorem cocycleTransport_at_zero (h : IsLocalCocycle q δ) (Φ : I × B → M) (f₀ : B → G)
    (N k : ℕ) (u : B) : cocycleTransport q Φ f₀ N k (0, u) = f₀ u := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [cocycleTransport, clampI_at_zero, h.refl, one_mul]
      exact ih

/-- Compatibility of the transport across slices: if the time-steps and the slice-steps of
`Φ` are all `< δ / 3`, compatibility at time `0` propagates to every time. -/
theorem cocycleTransport_slice (h : IsLocalCocycle q δ) (Φ : I × B → M) (f₀ : B → G)
    (N : ℕ) (u u' : B)
    (htime : ∀ (k : ℕ) (t : I) (v : B),
      dist (Φ (clampI N k t, v)) (Φ (clampI N (k + 1) t, v)) < δ / 3)
    (hslice : ∀ t : I, dist (Φ (t, u)) (Φ (t, u')) < δ / 3)
    (h0 : f₀ u' = q (Φ (0, u)) (Φ (0, u')) * f₀ u) (k : ℕ) (t : I) :
    cocycleTransport q Φ f₀ N k (t, u') =
      q (Φ (clampI N k t, u)) (Φ (clampI N k t, u')) * cocycleTransport q Φ f₀ N k (t, u) := by
  induction k with
  | zero =>
      simp only [cocycleTransport, clampI_zero]
      exact h0
  | succ k ih =>
      set x := Φ (clampI N k t, u)
      set x' := Φ (clampI N k t, u')
      set y := Φ (clampI N (k + 1) t, u)
      set y' := Φ (clampI N (k + 1) t, u')
      have hxx' : dist x x' < δ / 3 := hslice _
      have hyy' : dist y y' < δ / 3 := hslice _
      have hxy : dist x y < δ / 3 := htime k t u
      have hx'y' : dist x' y' < δ / 3 := htime k t u'
      have hδ := h.pos
      have hxy' : dist x y' < δ := by
        have := dist_triangle x x' y'
        linarith
      have e1 : q x y' = q x' y' * q x x' := h.cocycle x x' y' (by linarith) (by linarith) hxy'
      have e2 : q x y' = q y y' * q x y := h.cocycle x y y' (by linarith) (by linarith) hxy'
      change q x' y' * cocycleTransport q Φ f₀ N k (t, u') =
        q y y' * (q x y * cocycleTransport q Φ f₀ N k (t, u))
      rw [ih, ← mul_assoc, ← e1, e2, mul_assoc]

variable [PseudoMetricSpace B] [IsTopologicalGroup G]

theorem continuous_cocycleTransport (h : IsLocalCocycle q δ) (Φ : C(I × B, M)) (f₀ : C(B, G))
    (N : ℕ)
    (htime : ∀ (k : ℕ) (t : I) (v : B),
      dist (Φ (clampI N k t, v)) (Φ (clampI N (k + 1) t, v)) < δ / 3) (k : ℕ) :
    Continuous (cocycleTransport q Φ f₀ N k) := by
  induction k with
  | zero => exact f₀.continuous.comp continuous_snd
  | succ k ih =>
      refine Continuous.mul ?_ ih
      refine continuous_iff_continuousAt.2 fun p => ?_
      have hg : Continuous fun p : I × B =>
          (Φ (clampI N k p.1, p.2), Φ (clampI N (k + 1) p.1, p.2)) :=
        (Φ.continuous.comp (((continuous_clampI N k).comp continuous_fst).prodMk
          continuous_snd)).prodMk
        (Φ.continuous.comp (((continuous_clampI N (k + 1)).comp continuous_fst).prodMk
          continuous_snd))
      exact (h.continuousAt (htime k p.1 p.2)).comp (f := fun p : I × B =>
        (Φ (clampI N k p.1, p.2), Φ (clampI N (k + 1) p.1, p.2))) hg.continuousAt

/-- **Homotopy lifting for a local cocycle.** Let `q` be a local cocycle on `M` with values in
a topological group `G`, `B` a compact pseudometric space, `Φ : I × B → M` continuous and
`f₀ : B → G` continuous with `f₀ u' = q (Φ (0, u)) (Φ (0, u')) * f₀ u` for `u, u'` close. Then
there is a continuous `F : I × B → G` with `F (0, ·) = f₀` and
`F (t, u') = q (Φ (t, u)) (Φ (t, u')) * F (t, u)` for all `t` and all close `u, u'`. -/
theorem cocycle_homotopy_lift [CompactSpace B] (h : IsLocalCocycle q δ) (Φ : C(I × B, M))
    (f₀ : C(B, G)) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hf₀ : ∀ u u' : B, dist u u' < η₀ → f₀ u' = q (Φ (0, u)) (Φ (0, u')) * f₀ u) :
    ∃ F : C(I × B, G), (∀ u, F (0, u) = f₀ u) ∧
      ∃ η > 0, ∀ (t : I) (u u' : B), dist u u' < η →
        F (t, u') = q (Φ (t, u)) (Φ (t, u')) * F (t, u) := by
  have hδ3 : 0 < δ / 3 := by linarith [h.pos]
  obtain ⟨η, hη, hΦη⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous Φ.continuous) (δ / 3) hδ3
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  set N' := N + 1 with hN'
  have hN1 : (1 : ℝ) / N' < η := by
    simpa [hN'] using hN
  have htime : ∀ (k : ℕ) (t : I) (v : B),
      dist (Φ (clampI N' k t, v)) (Φ (clampI N' (k + 1) t, v)) < δ / 3 := by
    intro k t v
    refine hΦη ?_
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact (dist_clampI_succ N' k t).trans_lt hN1
  have hslice : ∀ (u u' : B), dist u u' < η → ∀ t : I, dist (Φ (t, u)) (Φ (t, u')) < δ / 3 := by
    intro u u' huu' t
    refine hΦη ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact huu'
  let F : C(I × B, G) :=
    ⟨cocycleTransport q Φ f₀ N' N', continuous_cocycleTransport h Φ f₀ N' htime N'⟩
  refine ⟨F, fun u => cocycleTransport_at_zero h Φ f₀ N' N' u, min η η₀, lt_min hη hη₀, ?_⟩
  intro t u u' huu'
  have huη : dist u u' < η := huu'.trans_le (min_le_left _ _)
  have huη₀ : dist u u' < η₀ := huu'.trans_le (min_le_right _ _)
  have := cocycleTransport_slice h Φ f₀ N' u u' htime (hslice u u' huη) (hf₀ u u' huη₀) N' t
  rw [clampI_self (Nat.succ_pos N)] at this
  exact this

/-- **Discrete monodromy null-homotopy (case `c = 3` core).** If in addition `Φ (1, ·)` is
constant and `B` is preconnected, the lift `F` of `cocycle_homotopy_lift` is constant at
time `1`. -/
theorem cocycle_homotopy_lift_const [CompactSpace B] [PreconnectedSpace B]
    (h : IsLocalCocycle q δ) (Φ : C(I × B, M)) (f₀ : C(B, G)) {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hf₀ : ∀ u u' : B, dist u u' < η₀ → f₀ u' = q (Φ (0, u)) (Φ (0, u')) * f₀ u)
    (z : M) (h1 : ∀ u, Φ (1, u) = z) :
    ∃ F : C(I × B, G), (∀ u, F (0, u) = f₀ u) ∧ ∀ u u', F (1, u) = F (1, u') := by
  obtain ⟨F, hF0, η, hη, hF⟩ := cocycle_homotopy_lift h Φ f₀ hη₀ hf₀
  refine ⟨F, hF0, ?_⟩
  have hlc : IsLocallyConstant fun u => F (1, u) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_
    filter_upwards [Metric.ball_mem_nhds u hη] with u' hu'
    rw [Metric.mem_ball, dist_comm] at hu'
    rw [hF 1 u u' hu', h1, h1, h.refl, one_mul]
  intro u u'
  exact hlc.apply_eq_of_preconnectedSpace u u'

end CocycleLift

section CoveringLift

variable {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A]

/-- **Covering homotopy to a constant (case `c = 2` core).** Let `p : E → X` be a covering map,
`A` preconnected, `Φ : I × A → X` a homotopy with `Φ (0, ·) = p ∘ ψ₀` and `Φ (1, ·)` constant.
Then `ψ₀` is homotopic, through lifts of `Φ`, to a constant map. -/
theorem covering_homotopy_lift_const [PreconnectedSpace A] {p : E → X} (cov : IsCoveringMap p)
    (Φ : C(I × A, X)) (ψ₀ : C(A, E)) (h0 : ∀ a, Φ (0, a) = p (ψ₀ a)) (x₁ : X)
    (h1 : ∀ a, Φ (1, a) = x₁) :
    ∃ F : C(I × A, E), (∀ a, F (0, a) = ψ₀ a) ∧ p ∘ F = Φ ∧ ∀ a b, F (1, a) = F (1, b) := by
  refine ⟨cov.liftHomotopy Φ ψ₀ h0, cov.liftHomotopy_zero Φ ψ₀ h0,
    cov.liftHomotopy_lifts Φ ψ₀ h0, fun a b => ?_⟩
  set F := cov.liftHomotopy Φ ψ₀ h0
  have hcont : Continuous fun c : A => F (1, c) := F.continuous.comp (Continuous.prodMk_right 1)
  have hlift : ∀ c, p (F (1, c)) = x₁ := fun c => by
    rw [← h1 c]
    exact congr_fun (cov.liftHomotopy_lifts Φ ψ₀ h0) (1, c)
  have := cov.eq_of_comp_eq hcont (continuous_const (y := F (1, b)))
    (funext fun c => by simp only [Function.comp_apply, hlift]) b rfl
  exact congr_fun this a

end CoveringLift

end MicrotransitiveBanachSpacesAreHilbert.Problem15

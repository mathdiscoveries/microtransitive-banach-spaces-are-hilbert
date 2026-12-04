/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.HeadlineDefs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Order

/-!
# Problem 1.5 — Pure-Kernel Proof of Dixmier's Abelian Unitarization Theorem (`C13`)

This module discharges the classical external binder `DixmierAbelianUnitarization.{u}` from
`Problem15.HeadlineDefs` in pure-kernel Lean 4 (`0 sorry`, `0 warnings`, standard axioms
`[propext, Classical.choice, Quot.sound]` only), using no spectral theorem:

1. **Left-invariant mean on any discrete abelian group `G`** via Banach–Alaoglu
   (`WeakDual.isCompact_closedBall`) applied to the directed Følner average net
   `M_{S,N}(f) = ((N + 1) ^ |S|)⁻¹ * ∑ c : S → Fin (N + 1), f (∏ s : S, s ^ c s)`,
   whose `s₀`-shift telescopes to `≤ (2 / (N + 1)) * ‖f‖`.
2. **Equivalent `G`-invariant inner product `B`** obtained by averaging `g ↦ ⟪π g u, π g v⟫_ℝ`
   against the invariant mean, represented via Riesz (`InnerProductSpace.toDual ℝ H`) by a
   bounded symmetric positive operator `A : H →L[ℝ] H` with
   `C⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ ≤ C ^ 2 * ‖u‖ ^ 2`.
3. **Pure-kernel positive square root `e = A^{1/2}`** by writing `A = C^2 • (1 - T)` where
   `T = 1 - C⁻² • A` is symmetric with `‖T‖ ≤ 1 - C⁻⁴ < 1` (by polarization), and evaluating
   the absolutely convergent power series `S = ∑' n, sqrtCoeff n • T ^ n` and
   `S_inv = ∑' n, invSqrtCoeff n • T ^ n` whose Cauchy products satisfy `S * S = 1 - T` and
   `S * S_inv = 1 = S_inv * S` by pure `Finset.sum` recurrence identities.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology
open scoped BoundedContinuousFunction InnerProductSpace

universe u

/-! ### Section 1: Elementary telescoping & Taylor coefficients for `(1 - t)^{±1/2}` -/

private lemma sum_range_sub_self (h : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (h (k + 1) - h k) = h n - h 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Taylor coefficients of `(1 - t)^{1/2} = ∑_{n=0}^∞ sqrtCoeff n * t^n`. -/
private noncomputable def sqrtCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => sqrtCoeff n * ((n : ℝ) - 1 / 2) / ((n : ℝ) + 1)

/-- Taylor coefficients of `(1 - t)^{-1/2} = ∑_{n=0}^∞ invSqrtCoeff n * t^n`. -/
private noncomputable def invSqrtCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => invSqrtCoeff n * ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1)

private lemma sqrtCoeff_recurrence (n : ℕ) :
    2 * ((n : ℝ) + 1) * sqrtCoeff (n + 1) = (2 * (n : ℝ) - 1) * sqrtCoeff n := by
  simp only [sqrtCoeff]
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]

private lemma invSqrtCoeff_recurrence (n : ℕ) :
    2 * ((n : ℝ) + 1) * invSqrtCoeff (n + 1) = (2 * (n : ℝ) + 1) * invSqrtCoeff n := by
  simp only [invSqrtCoeff]
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]

private lemma abs_sqrtCoeff_le_one (n : ℕ) : |sqrtCoeff n| ≤ 1 := by
  induction n with
  | zero => simp [sqrtCoeff]
  | succ m ih =>
    simp only [sqrtCoeff, abs_div, abs_mul]
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [abs_of_pos hpos]
    have hnum : |(m : ℝ) - 1 / 2| ≤ (m : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hratio : |(m : ℝ) - 1 / 2| / ((m : ℝ) + 1) ≤ 1 := (div_le_one hpos).mpr hnum
    calc |sqrtCoeff m| * |(m : ℝ) - 1 / 2| / ((m : ℝ) + 1)
        = |sqrtCoeff m| * (|(m : ℝ) - 1 / 2| / ((m : ℝ) + 1)) := by ring
      _ ≤ 1 * 1 := mul_le_mul ih hratio (by positivity) zero_le_one
      _ = 1 := one_mul 1

private lemma abs_invSqrtCoeff_le_one (n : ℕ) : |invSqrtCoeff n| ≤ 1 := by
  induction n with
  | zero => simp [invSqrtCoeff]
  | succ m ih =>
    simp only [invSqrtCoeff, abs_div, abs_mul]
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [abs_of_pos hpos]
    have hnum : |(m : ℝ) + 1 / 2| ≤ (m : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hratio : |(m : ℝ) + 1 / 2| / ((m : ℝ) + 1) ≤ 1 := (div_le_one hpos).mpr hnum
    calc |invSqrtCoeff m| * |(m : ℝ) + 1 / 2| / ((m : ℝ) + 1)
        = |invSqrtCoeff m| * (|(m : ℝ) + 1 / 2| / ((m : ℝ) + 1)) := by ring
      _ ≤ 1 * 1 := mul_le_mul ih hratio (by positivity) zero_le_one
      _ = 1 := one_mul 1

private lemma sqrtCoeff_cauchy_step (n : ℕ) :
    ((n : ℝ) + 1) * (∑ i ∈ Finset.range (n + 2), sqrtCoeff i * sqrtCoeff (n + 1 - i)) =
      ((n : ℝ) - 1) * (∑ i ∈ Finset.range (n + 1), sqrtCoeff i * sqrtCoeff (n - i)) := by
  have hsym : ∀ m : ℕ,
      2 * (∑ i ∈ Finset.range (m + 1), (i : ℝ) * sqrtCoeff i * sqrtCoeff (m - i)) =
        (m : ℝ) * (∑ i ∈ Finset.range (m + 1), sqrtCoeff i * sqrtCoeff (m - i)) := by
    intro m
    let S₁ : ℝ := ∑ i ∈ Finset.range (m + 1), (i : ℝ) * sqrtCoeff i * sqrtCoeff (m - i)
    have hrefl : S₁ = ∑ i ∈ Finset.range (m + 1),
        ((m : ℝ) - (i : ℝ)) * sqrtCoeff i * sqrtCoeff (m - i) := by
      dsimp only [S₁]
      rw [← Finset.sum_range_reflect
        (fun i => (i : ℝ) * sqrtCoeff i * sqrtCoeff (m - i)) (m + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub1 : m + 1 - 1 - i = m - i := by omega
      rw [hsub1, Nat.sub_sub_self him, Nat.cast_sub him]
      ring
    calc 2 * S₁ = S₁ + S₁ := two_mul S₁
      _ = (∑ i ∈ Finset.range (m + 1), (i : ℝ) * sqrtCoeff i * sqrtCoeff (m - i)) +
          (∑ i ∈ Finset.range (m + 1), ((m : ℝ) - (i : ℝ)) * sqrtCoeff i * sqrtCoeff (m - i)) := by
            conv_rhs => rw [← hrefl]
      _ = ∑ i ∈ Finset.range (m + 1),
            ((i : ℝ) * sqrtCoeff i * sqrtCoeff (m - i) +
              ((m : ℝ) - (i : ℝ)) * sqrtCoeff i * sqrtCoeff (m - i)) :=
            Finset.sum_add_distrib.symm
      _ = ∑ i ∈ Finset.range (m + 1), (m : ℝ) * (sqrtCoeff i * sqrtCoeff (m - i)) := by
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = (m : ℝ) * (∑ i ∈ Finset.range (m + 1), sqrtCoeff i * sqrtCoeff (m - i)) :=
            (Finset.mul_sum _ _ _).symm
  have hshift :
      2 * (∑ i ∈ Finset.range (n + 2), (i : ℝ) * sqrtCoeff i * sqrtCoeff (n + 1 - i)) =
        2 * (∑ k ∈ Finset.range (n + 1), (k : ℝ) * sqrtCoeff k * sqrtCoeff (n - k)) -
          (∑ k ∈ Finset.range (n + 1), sqrtCoeff k * sqrtCoeff (n - k)) := by
    rw [Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ_eq_sub n k
    rw [hsub, Nat.cast_add, Nat.cast_one]
    have hrec := sqrtCoeff_recurrence k
    calc 2 * (((k : ℝ) + 1) * sqrtCoeff (k + 1) * sqrtCoeff (n - k))
        = (2 * ((k : ℝ) + 1) * sqrtCoeff (k + 1)) * sqrtCoeff (n - k) := by ring
      _ = ((2 * (k : ℝ) - 1) * sqrtCoeff k) * sqrtCoeff (n - k) := by rw [hrec]
      _ = 2 * ((k : ℝ) * sqrtCoeff k * sqrtCoeff (n - k)) - sqrtCoeff k * sqrtCoeff (n - k) := by
            ring
  have h1 := hsym (n + 1)
  rw [Nat.cast_add, Nat.cast_one] at h1
  have h2 := hsym n
  linarith

private lemma sqrtCoeff_cauchy (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), sqrtCoeff i * sqrtCoeff (n - i) =
      if n = 0 then 1 else if n = 1 then -1 else 0 := by
  let p : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m + 1), sqrtCoeff i * sqrtCoeff (m - i)
  change p n = _
  have hp0 : p 0 = 1 := by simp [p, sqrtCoeff]
  have hp1 : p 1 = -1 := by
    have h := sqrtCoeff_cauchy_step 0
    simp only [Nat.cast_zero] at h
    change ((0 : ℝ) + 1) * p 1 = ((0 : ℝ) - 1) * p 0 at h
    linarith
  have hp_ge2 : ∀ m : ℕ, p (m + 2) = 0 := by
    intro m
    induction m with
    | zero =>
      have h := sqrtCoeff_cauchy_step 1
      simp only [Nat.cast_one] at h
      change ((1 : ℝ) + 1) * p 2 = ((1 : ℝ) - 1) * p 1 at h
      linarith
    | succ k ih =>
      have h := sqrtCoeff_cauchy_step (k + 2)
      change (((k + 2 : ℕ) : ℝ) + 1) * p (k + 3) = (((k + 2 : ℕ) : ℝ) - 1) * p (k + 2) at h
      rw [ih, mul_zero] at h
      have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) + 1 := by positivity
      exact (mul_eq_zero.mp h).resolve_left hpos.ne'
  match n with
  | 0 => simpa using hp0
  | 1 => simpa using hp1
  | m + 2 => simpa using hp_ge2 m

private lemma sqrtCoeff_invSqrtCoeff_cauchy (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), sqrtCoeff i * invSqrtCoeff (n - i) =
      if n = 0 then 1 else 0 := by
  let q : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m + 1), sqrtCoeff i * invSqrtCoeff (m - i)
  change q n = _
  have hstep : ∀ m : ℕ, 2 * ((m : ℝ) + 1) * q (m + 1) = 2 * (m : ℝ) * q m := by
    intro m
    have hsplit : 2 * ((m : ℝ) + 1) * q (m + 1) =
        (∑ i ∈ Finset.range (m + 2), 2 * (i : ℝ) * sqrtCoeff i * invSqrtCoeff (m + 1 - i)) +
        (∑ i ∈ Finset.range (m + 2),
          2 * ((m + 1 - i : ℕ) : ℝ) * sqrtCoeff i * invSqrtCoeff (m + 1 - i)) := by
      dsimp only [q]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.cast_sub him, Nat.cast_add, Nat.cast_one]
      ring
    have hA :
        (∑ i ∈ Finset.range (m + 2), 2 * (i : ℝ) * sqrtCoeff i * invSqrtCoeff (m + 1 - i)) =
          ∑ k ∈ Finset.range (m + 1),
            (2 * (k : ℝ) - 1) * sqrtCoeff k * invSqrtCoeff (m - k) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ_eq_sub m k
      rw [hsub, Nat.cast_add, Nat.cast_one, sqrtCoeff_recurrence k]
    have hB :
        (∑ i ∈ Finset.range (m + 2),
          2 * ((m + 1 - i : ℕ) : ℝ) * sqrtCoeff i * invSqrtCoeff (m + 1 - i)) =
          ∑ i ∈ Finset.range (m + 1),
            (2 * ((m - i : ℕ) : ℝ) + 1) * sqrtCoeff i * invSqrtCoeff (m - i) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : m + 1 - i = (m - i) + 1 := Nat.succ_sub him
      rw [hsub, Nat.cast_add, Nat.cast_one]
      have hrec := invSqrtCoeff_recurrence (m - i)
      calc 2 * (((m - i : ℕ) : ℝ) + 1) * sqrtCoeff i * invSqrtCoeff ((m - i) + 1)
          = sqrtCoeff i * (2 * (((m - i : ℕ) : ℝ) + 1) * invSqrtCoeff ((m - i) + 1)) := by ring
        _ = sqrtCoeff i * ((2 * ((m - i : ℕ) : ℝ) + 1) * invSqrtCoeff (m - i)) := by rw [hrec]
        _ = (2 * ((m - i : ℕ) : ℝ) + 1) * sqrtCoeff i * invSqrtCoeff (m - i) := by ring
    rw [hsplit, hA, hB, ← Finset.sum_add_distrib]
    dsimp only [q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.cast_sub him]
    ring
  have hq0 : q 0 = 1 := by simp [q, sqrtCoeff, invSqrtCoeff]
  have hq_succ : ∀ m : ℕ, q (m + 1) = 0 := by
    intro m
    induction m with
    | zero =>
      have h := hstep 0
      simp only [Nat.cast_zero] at h
      linarith
    | succ k ih =>
      have h := hstep (k + 1)
      rw [ih, mul_zero] at h
      have hpos : (0 : ℝ) < 2 * (((k + 1 : ℕ) : ℝ) + 1) := by positivity
      exact (mul_eq_zero.mp h).resolve_left hpos.ne'
  match n with
  | 0 => simpa using hq0
  | m + 1 => simpa using hq_succ m

private lemma invSqrtCoeff_sqrtCoeff_cauchy (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), invSqrtCoeff i * sqrtCoeff (n - i) =
      if n = 0 then 1 else 0 := by
  rw [← Finset.sum_range_reflect
    (fun i => invSqrtCoeff i * sqrtCoeff (n - i)) (n + 1)]
  have hcongr :
      (∑ i ∈ Finset.range (n + 1), invSqrtCoeff (n + 1 - 1 - i) * sqrtCoeff (n - (n + 1 - 1 - i))) =
        ∑ i ∈ Finset.range (n + 1), sqrtCoeff i * invSqrtCoeff (n - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub1 : n + 1 - 1 - i = n - i := by omega
    rw [hsub1, Nat.sub_sub_self hin, mul_comm]
  rw [hcongr]
  exact sqrtCoeff_invSqrtCoeff_cauchy n

/-! ### Section 2: Left-invariant mean on a discrete abelian group via Banach–Alaoglu -/

open Classical in
private lemma exists_invariant_mean (G : Type u) [CommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] :
    ∃ m : StrongDual ℝ (G →ᵇ ℝ),
      ‖m‖ ≤ 1 ∧
      m (BoundedContinuousFunction.const G 1) = 1 ∧
      (∀ f : G →ᵇ ℝ, (∀ g : G, 0 ≤ f g) → 0 ≤ m f) ∧
      (∀ (g : G) (f : G →ᵇ ℝ),
        m (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
          (fun x => f (g * x)) ‖f‖ (fun x => f.norm_coe_le_norm (g * x))) = m f) := by
  let eval : ∀ (S : Finset G) (N : ℕ), (↥S → Fin (N + 1)) → G :=
    fun S _ c => ∏ s : ↥S, (s.1 : G) ^ (c s : ℕ)
  let shift : G → (G →ᵇ ℝ) → (G →ᵇ ℝ) := fun g f =>
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun x => f (g * x)) ‖f‖ (fun x => f.norm_coe_le_norm (g * x))
  let M : Finset G × ℕ → StrongDual ℝ (G →ᵇ ℝ) := fun p =>
    LinearMap.mkContinuous
      { toFun := fun f =>
          ((Fintype.card (↥p.1 → Fin (p.2 + 1)) : ℝ))⁻¹ *
            ∑ c : ↥p.1 → Fin (p.2 + 1), f (eval p.1 p.2 c)
        map_add' := fun f₁ f₂ => by
          simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, Finset.sum_add_distrib,
            mul_add]
        map_smul' := fun r f => by
          simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul,
            ← Finset.mul_sum, RingHom.id_apply]
          ring }
      1
      (fun f => by
        have hcard_pos : (0 : ℝ) < (Fintype.card (↥p.1 → Fin (p.2 + 1)) : ℝ) := by
          exact_mod_cast Fintype.card_pos_iff.mpr ⟨fun _ => (0 : Fin (p.2 + 1))⟩
        rw [one_mul, Real.norm_eq_abs]
        change |((Fintype.card (↥p.1 → Fin (p.2 + 1)) : ℝ))⁻¹ *
          ∑ c : ↥p.1 → Fin (p.2 + 1), f (eval p.1 p.2 c)| ≤ ‖f‖
        rw [abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
        calc ((Fintype.card (↥p.1 → Fin (p.2 + 1)) : ℝ))⁻¹ *
              |∑ c : ↥p.1 → Fin (p.2 + 1), f (eval p.1 p.2 c)|
            ≤ ((Fintype.card (↥p.1 → Fin (p.2 + 1)) : ℝ))⁻¹ *
                ∑ c : ↥p.1 → Fin (p.2 + 1), |f (eval p.1 p.2 c)| := by
                  gcongr
                  exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ((Fintype.card (↥p.1 → Fin (p.2 + 1)) : ℝ))⁻¹ *
                ∑ _c : ↥p.1 → Fin (p.2 + 1), ‖f‖ := by
                  gcongr with c
                  rw [← Real.norm_eq_abs]
                  exact f.norm_coe_le_norm _
          _ = ((Fintype.card (↥p.1 → Fin (p.2 + 1)) : ℝ))⁻¹ *
                ((Fintype.card (↥p.1 → Fin (p.2 + 1)) : ℝ) * ‖f‖) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ‖f‖ := inv_mul_cancel_left₀ hcard_pos.ne' _)
  have hM_norm : ∀ p : Finset G × ℕ, ‖M p‖ ≤ 1 := fun p =>
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hM_one : ∀ p : Finset G × ℕ, M p (BoundedContinuousFunction.const G 1) = 1 := by
    intro p
    have hcard_pos : (0 : ℝ) < (Fintype.card (↥p.1 → Fin (p.2 + 1)) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨fun _ => (0 : Fin (p.2 + 1))⟩
    change ((Fintype.card (↥p.1 → Fin (p.2 + 1)) : ℝ))⁻¹ *
      ∑ _c : ↥p.1 → Fin (p.2 + 1), (1 : ℝ) = 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard_pos.ne']
  have hM_nonneg : ∀ (p : Finset G × ℕ) (f : G →ᵇ ℝ), (∀ g : G, 0 ≤ f g) → 0 ≤ M p f := by
    intro p f hf
    change 0 ≤ ((Fintype.card (↥p.1 → Fin (p.2 + 1)) : ℝ))⁻¹ *
      ∑ c : ↥p.1 → Fin (p.2 + 1), f (eval p.1 p.2 c)
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun c _ => hf (eval p.1 p.2 c))
  have hM_shift : ∀ (S : Finset G) (N : ℕ) (g : G) (_hg : g ∈ S) (f : G →ᵇ ℝ),
      |M (S, N) (shift g f) - M (S, N) f| ≤ (2 / ((N : ℝ) + 1)) * ‖f‖ := by
    intro S N g hg f
    let s₀ : ↥S := ⟨g, hg⟩
    let e : (↥S → Fin (N + 1)) ≃ Fin (N + 1) × ({s : ↥S // s ≠ s₀} → Fin (N + 1)) :=
      Equiv.funSplitAt s₀ (Fin (N + 1))
    have heval_split : ∀ (k : Fin (N + 1)) (r : {s : ↥S // s ≠ s₀} → Fin (N + 1)),
        eval S N (e.symm (k, r)) =
          g ^ (k : ℕ) * ∏ s : {s : ↥S // s ≠ s₀}, (s.1.1 : G) ^ (r s : ℕ) := by
      intro k r
      dsimp only [eval]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun s : ↥S => (s.1 : G) ^ ((e.symm (k, r) s : Fin (N + 1)) : ℕ)) (Finset.mem_univ s₀),
        Finset.prod_subtype (p := fun s : ↥S => s ≠ s₀) (Finset.univ.erase s₀) (fun s => by simp)]
      have hs0 : e.symm (k, r) s₀ = k := by simp [e, Equiv.funSplitAt]
      rw [hs0]
      congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      have hs : e.symm (k, r) s.1 = r s := by simp [e, Equiv.funSplitAt, s.2]
      rw [hs]
    have hsum_diff :
        (∑ c : ↥S → Fin (N + 1), f (g * eval S N c)) -
          (∑ c : ↥S → Fin (N + 1), f (eval S N c)) =
        ∑ r : {s : ↥S // s ≠ s₀} → Fin (N + 1),
          (f (g ^ (N + 1) * ∏ s : {s : ↥S // s ≠ s₀}, (s.1.1 : G) ^ (r s : ℕ)) -
           f (g ^ 0 * ∏ s : {s : ↥S // s ≠ s₀}, (s.1.1 : G) ^ (r s : ℕ))) := by
      rw [← Finset.sum_sub_distrib]
      rw [Fintype.sum_equiv e _
        (fun p => f (g * eval S N (e.symm p)) - f (eval S N (e.symm p)))
        (fun c => by simp)]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun r _ => ?_
      let x_r : G := ∏ s : {s : ↥S // s ≠ s₀}, (s.1.1 : G) ^ (r s : ℕ)
      have hterm : ∀ k : Fin (N + 1),
          f (g * eval S N (e.symm (k, r))) - f (eval S N (e.symm (k, r))) =
            f (g ^ ((k : ℕ) + 1) * x_r) - f (g ^ (k : ℕ) * x_r) := by
        intro k
        rw [heval_split k r, ← mul_assoc, ← pow_succ']
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => f (g ^ (k + 1) * x_r) - f (g ^ k * x_r))]
      exact sum_range_sub_self (fun k : ℕ => f (g ^ k * x_r)) (N + 1)
    have hcard_eq :
        (Fintype.card (↥S → Fin (N + 1)) : ℝ) =
          ((N : ℝ) + 1) * (Fintype.card ({s : ↥S // s ≠ s₀} → Fin (N + 1)) : ℝ) := by
      have hc : Fintype.card (↥S → Fin (N + 1)) =
          (N + 1) * Fintype.card ({s : ↥S // s ≠ s₀} → Fin (N + 1)) := by
        rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
      rw [hc]
      push_cast
      ring
    have hcRest_pos : (0 : ℝ) < (Fintype.card ({s : ↥S // s ≠ s₀} → Fin (N + 1)) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨fun _ => (0 : Fin (N + 1))⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hdiff_eq : M (S, N) (shift g f) - M (S, N) f =
        ((Fintype.card (↥S → Fin (N + 1)) : ℝ))⁻¹ *
          ((∑ c : ↥S → Fin (N + 1), f (g * eval S N c)) -
            (∑ c : ↥S → Fin (N + 1), f (eval S N c))) := by
      change (((Fintype.card (↥S → Fin (N + 1)) : ℝ))⁻¹ *
        ∑ c : ↥S → Fin (N + 1), f (g * eval S N c)) -
        (((Fintype.card (↥S → Fin (N + 1)) : ℝ))⁻¹ *
        ∑ c : ↥S → Fin (N + 1), f (eval S N c)) = _
      ring
    rw [hdiff_eq, hsum_diff, hcard_eq, abs_mul,
      abs_of_pos (inv_pos.mpr (mul_pos hN_pos hcRest_pos))]
    calc (((N : ℝ) + 1) * (Fintype.card ({s : ↥S // s ≠ s₀} → Fin (N + 1)) : ℝ))⁻¹ *
          |∑ r : {s : ↥S // s ≠ s₀} → Fin (N + 1),
            (f (g ^ (N + 1) * ∏ s : {s : ↥S // s ≠ s₀}, (s.1.1 : G) ^ (r s : ℕ)) -
             f (g ^ 0 * ∏ s : {s : ↥S // s ≠ s₀}, (s.1.1 : G) ^ (r s : ℕ)))|
        ≤ (((N : ℝ) + 1) * (Fintype.card ({s : ↥S // s ≠ s₀} → Fin (N + 1)) : ℝ))⁻¹ *
            ∑ r : {s : ↥S // s ≠ s₀} → Fin (N + 1),
              |f (g ^ (N + 1) * ∏ s : {s : ↥S // s ≠ s₀}, (s.1.1 : G) ^ (r s : ℕ)) -
               f (g ^ 0 * ∏ s : {s : ↥S // s ≠ s₀}, (s.1.1 : G) ^ (r s : ℕ))| := by
                gcongr
                exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (((N : ℝ) + 1) * (Fintype.card ({s : ↥S // s ≠ s₀} → Fin (N + 1)) : ℝ))⁻¹ *
            ∑ _r : {s : ↥S // s ≠ s₀} → Fin (N + 1), (2 * ‖f‖) := by
              gcongr with r
              have h1 : |f (g ^ (N + 1) * ∏ s : {s : ↥S // s ≠ s₀}, (s.1.1 : G) ^ (r s : ℕ))| ≤
                  ‖f‖ := by
                rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
              have h2 : |f (g ^ 0 * ∏ s : {s : ↥S // s ≠ s₀}, (s.1.1 : G) ^ (r s : ℕ))| ≤
                  ‖f‖ := by
                rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
              calc |f (g ^ (N + 1) * ∏ s : {s : ↥S // s ≠ s₀}, (s.1.1 : G) ^ (r s : ℕ)) -
                    f (g ^ 0 * ∏ s : {s : ↥S // s ≠ s₀}, (s.1.1 : G) ^ (r s : ℕ))|
                  ≤ |f (g ^ (N + 1) * ∏ s : {s : ↥S // s ≠ s₀}, (s.1.1 : G) ^ (r s : ℕ))| +
                    |f (g ^ 0 * ∏ s : {s : ↥S // s ≠ s₀}, (s.1.1 : G) ^ (r s : ℕ))| :=
                      abs_sub _ _
                _ ≤ ‖f‖ + ‖f‖ := add_le_add h1 h2
                _ = 2 * ‖f‖ := (two_mul ‖f‖).symm
      _ = (((N : ℝ) + 1) * (Fintype.card ({s : ↥S // s ≠ s₀} → Fin (N + 1)) : ℝ))⁻¹ *
            ((Fintype.card ({s : ↥S // s ≠ s₀} → Fin (N + 1)) : ℝ) * (2 * ‖f‖)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 / ((N : ℝ) + 1)) * ‖f‖ := by
            field_simp [hN_pos.ne', hcRest_pos.ne']
  -- Extract a weak-star cluster point via Banach–Alaoglu on the unit polar
  let K : Set (WeakDual ℝ (G →ᵇ ℝ)) :=
    WeakDual.polar ℝ (Metric.closedBall (0 : G →ᵇ ℝ) 1)
  have hK : IsCompact K :=
    WeakDual.isCompact_polar ℝ (Metric.closedBall_mem_nhds (0 : G →ᵇ ℝ) zero_lt_one)
  let F_net : Filter (WeakDual ℝ (G →ᵇ ℝ)) :=
    Filter.map (fun p : Finset G × ℕ => StrongDual.toWeakDual (M p)) Filter.atTop
  have : F_net.NeBot := Filter.NeBot.map Filter.atTop_neBot _
  have hFK : F_net ≤ 𝓟 K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    refine Filter.Eventually.of_forall fun p f hf => ?_
    have hfn : ‖f‖ ≤ 1 := Metric.mem_closedBall.mp hf
    change ‖M p f‖ ≤ 1
    calc ‖M p f‖ ≤ ‖M p‖ * ‖f‖ := ContinuousLinearMap.le_opNorm (M p) f
      _ ≤ 1 * 1 := mul_le_mul (hM_norm p) hfn (norm_nonneg f) zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨m_w, hmK, hcluster⟩ := hK hFK
  let m : StrongDual ℝ (G →ᵇ ℝ) := WeakDual.toStrongDual m_w
  have hm_norm : ‖m‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound m zero_le_one fun f => ?_
    rw [one_mul]
    by_cases hf : f = 0
    · simp [hf]
    · have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
      have hunit_norm : ‖‖f‖⁻¹ • f‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      have hunit : (‖f‖⁻¹ • f) ∈ Metric.closedBall (0 : G →ᵇ ℝ) 1 :=
        Metric.mem_closedBall.mpr hunit_norm.le
      have h1 : ‖m (‖f‖⁻¹ • f)‖ ≤ 1 := hmK (‖f‖⁻¹ • f) hunit
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at h2
  have hcluster_eq_of_tendsto : ∀ {φ : WeakDual ℝ (G →ᵇ ℝ) → ℝ} {a : ℝ},
      Continuous φ →
      Filter.Tendsto (fun p : Finset G × ℕ => φ (StrongDual.toWeakDual (M p))) Filter.atTop (𝓝 a) →
      φ m_w = a := by
    intro φ a hφ hT
    have hcl : ClusterPt (φ m_w) (Filter.map φ F_net) :=
      hcluster.map hφ.continuousAt Filter.tendsto_map
    have hle : Filter.map φ F_net ≤ 𝓝 a := by
      dsimp only [F_net]
      rw [Filter.map_map]
      exact hT
    have hne : (𝓝 (φ m_w) ⊓ 𝓝 a).NeBot := hcl.mono hle
    exact eq_of_nhds_neBot hne
  have hm_one : m (BoundedContinuousFunction.const G 1) = 1 := by
    refine hcluster_eq_of_tendsto
      (WeakDual.eval_continuous (BoundedContinuousFunction.const G 1)) ?_
    have hconst :
        (fun p : Finset G × ℕ =>
          (StrongDual.toWeakDual (M p)) (BoundedContinuousFunction.const G 1)) =
        fun _ => (1 : ℝ) :=
      funext fun p => hM_one p
    rw [hconst]
    exact tendsto_const_nhds
  have hm_nonneg : ∀ f : G →ᵇ ℝ, (∀ g : G, 0 ≤ f g) → 0 ≤ m f := by
    intro f hf
    have hcl : ClusterPt (m_w f) (Filter.map (fun x : WeakDual ℝ (G →ᵇ ℝ) => x f) F_net) :=
      hcluster.map (WeakDual.eval_continuous f).continuousAt Filter.tendsto_map
    have hle : Filter.map (fun x : WeakDual ℝ (G →ᵇ ℝ) => x f) F_net ≤ 𝓟 (Set.Ici (0 : ℝ)) := by
      dsimp only [F_net]
      rw [Filter.map_map, Filter.le_principal_iff, Filter.mem_map]
      exact Filter.Eventually.of_forall fun p => hM_nonneg p f hf
    have hmem : m_w f ∈ closure (Set.Ici (0 : ℝ)) :=
      mem_closure_iff_clusterPt.mpr (hcl.mono hle)
    rw [isClosed_Ici.closure_eq] at hmem
    exact hmem
  have hm_inv : ∀ (g : G) (f : G →ᵇ ℝ), m (shift g f) = m f := by
    intro g f
    have hdiff : m_w (shift g f) - m_w f = 0 := by
      refine hcluster_eq_of_tendsto
        ((WeakDual.eval_continuous (shift g f)).sub (WeakDual.eval_continuous f)) ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ‖f‖ / ε)
      refine ⟨({g}, N₀), fun p hp => ?_⟩
      have hg_mem : g ∈ p.1 := hp.1 (Finset.mem_singleton_self g)
      have hN_le : N₀ ≤ p.2 := hp.2
      rw [Real.dist_eq, sub_zero]
      have hbound := hM_shift p.1 p.2 g hg_mem f
      have hpos_p : (0 : ℝ) < (p.2 : ℝ) + 1 := by positivity
      have hgt : 2 * ‖f‖ / ε < (p.2 : ℝ) + 1 := by
        have hN_cast : (N₀ : ℝ) ≤ (p.2 : ℝ) := Nat.cast_le.mpr hN_le
        linarith
      have hlt : (2 / ((p.2 : ℝ) + 1)) * ‖f‖ < ε := by
        have h1 : 2 * ‖f‖ < ε * ((p.2 : ℝ) + 1) := by
          have := (div_lt_iff₀ hε).mp hgt
          linarith
        calc (2 / ((p.2 : ℝ) + 1)) * ‖f‖ = (2 * ‖f‖) / ((p.2 : ℝ) + 1) := by ring
          _ < (ε * ((p.2 : ℝ) + 1)) / ((p.2 : ℝ) + 1) := div_lt_div_of_pos_right h1 hpos_p
          _ = ε := mul_div_cancel_right₀ ε hpos_p.ne'
      exact hbound.trans_lt hlt
    exact sub_eq_zero.mp hdiff
  exact ⟨m, hm_norm, hm_one, hm_nonneg, hm_inv⟩

/-! ### Section 3: Symmetric operator norm bound & pure-kernel operator square root -/

private lemma opNorm_le_of_symmetric_quad_bound {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hquad : ∀ u : H, |⟪T u, u⟫_ℝ| ≤ M * ‖u‖ ^ 2) :
    ‖T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound T hM fun u => ?_
  by_cases hTu : T u = 0
  · rw [hTu, norm_zero]
    exact mul_nonneg hM (norm_nonneg u)
  · have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
    have hu_ne : u ≠ 0 := fun hu => hTu (by rw [hu, map_zero])
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let v : H := (‖u‖ / ‖T u‖) • T u
    have hv_norm : ‖v‖ = ‖u‖ := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hu_pos.le hTu_pos.le),
        div_mul_cancel₀ _ hTu_pos.ne']
    have hpol : 4 * ⟪T u, v⟫_ℝ = ⟪T (u + v), u + v⟫_ℝ - ⟪T (u - v), u - v⟫_ℝ := by
      have hvu : ⟪T v, u⟫_ℝ = ⟪T u, v⟫_ℝ := by
        rw [hT_symm v u, real_inner_comm]
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        hvu]
      ring
    have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, real_inner_comm v u]
      ring
    have hlhs : 4 * ⟪T u, v⟫_ℝ = 4 * ‖u‖ * ‖T u‖ := by
      dsimp only [v]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hTu_pos.ne']
    have hbound : 4 * ‖u‖ * ‖T u‖ ≤ 4 * ‖u‖ * (M * ‖u‖) := by
      calc 4 * ‖u‖ * ‖T u‖ = 4 * ⟪T u, v⟫_ℝ := hlhs.symm
        _ = ⟪T (u + v), u + v⟫_ℝ - ⟪T (u - v), u - v⟫_ℝ := hpol
        _ ≤ |⟪T (u + v), u + v⟫_ℝ - ⟪T (u - v), u - v⟫_ℝ| := le_abs_self _
        _ ≤ |⟪T (u + v), u + v⟫_ℝ| + |⟪T (u - v), u - v⟫_ℝ| := abs_sub _ _
        _ ≤ M * ‖u + v‖ ^ 2 + M * ‖u - v‖ ^ 2 := add_le_add (hquad (u + v)) (hquad (u - v))
        _ = M * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := (mul_add M _ _).symm
        _ = M * (2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2) := by rw [hpar]
        _ = 4 * ‖u‖ * (M * ‖u‖) := by rw [hv_norm]; ring
    exact le_of_mul_le_mul_left hbound (by positivity)

private lemma exists_symmetric_sqrt_one_sub {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ)
    (hT_lt : ‖T‖ < 1) :
    ∃ S S_inv : H →L[ℝ] H,
      S * S = 1 - T ∧
      S * S_inv = 1 ∧
      S_inv * S = 1 ∧
      (∀ u v : H, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ) := by
  have hnorm_one : ‖(1 : H →L[ℝ] H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  have hnorm_pow : ∀ n : ℕ, ‖T ^ n‖ ≤ ‖T‖ ^ n := by
    intro n
    induction n with
    | zero => simpa using hnorm_one
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right ih (norm_nonneg T))
  let fS : ℕ → (H →L[ℝ] H) := fun n => sqrtCoeff n • (T ^ n)
  let fI : ℕ → (H →L[ℝ] H) := fun n => invSqrtCoeff n • (T ^ n)
  have hgeom : Summable (fun n : ℕ => ‖T‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg T) hT_lt
  have hfS_norm : Summable (fun n : ℕ => ‖fS n‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      dsimp only [fS]
      rw [norm_smul, Real.norm_eq_abs]
      calc |sqrtCoeff n| * ‖T ^ n‖ ≤ 1 * ‖T‖ ^ n :=
            mul_le_mul (abs_sqrtCoeff_le_one n) (hnorm_pow n) (norm_nonneg _) zero_le_one
        _ = ‖T‖ ^ n := one_mul _)
  have hfI_norm : Summable (fun n : ℕ => ‖fI n‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      dsimp only [fI]
      rw [norm_smul, Real.norm_eq_abs]
      calc |invSqrtCoeff n| * ‖T ^ n‖ ≤ 1 * ‖T‖ ^ n :=
            mul_le_mul (abs_invSqrtCoeff_le_one n) (hnorm_pow n) (norm_nonneg _) zero_le_one
        _ = ‖T‖ ^ n := one_mul _)
  have hfS : Summable fS := hfS_norm.of_norm
  let S : H →L[ℝ] H := ∑' n, fS n
  let S_inv : H →L[ℝ] H := ∑' n, fI n
  have hSS : S * S = 1 - T := by
    dsimp only [S]
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfS_norm hfS_norm]
    have hterm : ∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 1), fS k * fS (n - k)) =
          (if n = 0 then (1 : ℝ) else if n = 1 then -1 else 0) • (T ^ n) := by
      intro n
      have hcongr : (∑ k ∈ Finset.range (n + 1), fS k * fS (n - k)) =
          ∑ k ∈ Finset.range (n + 1), (sqrtCoeff k * sqrtCoeff (n - k)) • (T ^ n) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [fS]
        rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_of_le hkn]
      rw [hcongr, ← Finset.sum_smul, sqrtCoeff_cauchy n]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp [sub_eq_add_neg]
    · intro n hn
      have hn0 : n ≠ 0 := fun h => hn (by simp [h])
      have hn1 : n ≠ 1 := fun h => hn (by simp [h])
      simp [hn0, hn1]
  have hSI : S * S_inv = 1 := by
    dsimp only [S, S_inv]
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfS_norm hfI_norm]
    have hterm : ∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 1), fS k * fI (n - k)) =
          (if n = 0 then (1 : ℝ) else 0) • (T ^ n) := by
      intro n
      have hcongr : (∑ k ∈ Finset.range (n + 1), fS k * fI (n - k)) =
          ∑ k ∈ Finset.range (n + 1), (sqrtCoeff k * invSqrtCoeff (n - k)) • (T ^ n) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [fS, fI]
        rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_of_le hkn]
      rw [hcongr, ← Finset.sum_smul, sqrtCoeff_invSqrtCoeff_cauchy n]
    simp_rw [hterm]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  have hIS : S_inv * S = 1 := by
    dsimp only [S, S_inv]
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfI_norm hfS_norm]
    have hterm : ∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 1), fI k * fS (n - k)) =
          (if n = 0 then (1 : ℝ) else 0) • (T ^ n) := by
      intro n
      have hcongr : (∑ k ∈ Finset.range (n + 1), fI k * fS (n - k)) =
          ∑ k ∈ Finset.range (n + 1), (invSqrtCoeff k * sqrtCoeff (n - k)) • (T ^ n) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp only [fS, fI]
        rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_of_le hkn]
      rw [hcongr, ← Finset.sum_smul, invSqrtCoeff_sqrtCoeff_cauchy n]
    simp_rw [hterm]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  have hT_pow_symm : ∀ (n : ℕ) (u v : H), ⟪(T ^ n) u, v⟫_ℝ = ⟪u, (T ^ n) v⟫_ℝ := by
    intro n
    induction n with
    | zero => intro u v; rfl
    | succ m ih =>
      intro u v
      calc ⟪(T ^ (m + 1)) u, v⟫_ℝ = ⟪(T ^ m * T) u, v⟫_ℝ := by rw [pow_succ]
        _ = ⟪(T ^ m) (T u), v⟫_ℝ := by rw [mul_apply_eq_comp]
        _ = ⟪T u, (T ^ m) v⟫_ℝ := ih (T u) v
        _ = ⟪u, T ((T ^ m) v)⟫_ℝ := hT_symm u ((T ^ m) v)
        _ = ⟪u, (T * T ^ m) v⟫_ℝ := by rw [← mul_apply_eq_comp]
        _ = ⟪u, (T ^ (m + 1)) v⟫_ℝ := by rw [← pow_succ']
  have hS_symm : ∀ u v : H, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ := by
    intro u v
    let φ₁ : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ H u)
    let φ₂ : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ H v)
    calc ⟪S u, v⟫_ℝ = ⟪v, S u⟫_ℝ := real_inner_comm _ _
      _ = φ₁ S := rfl
      _ = ∑' n, φ₁ (fS n) := φ₁.map_tsum hfS
      _ = ∑' n, φ₂ (fS n) := by
            refine tsum_congr fun n => ?_
            change ⟪v, (sqrtCoeff n • (T ^ n)) u⟫_ℝ = ⟪u, (sqrtCoeff n • (T ^ n)) v⟫_ℝ
            rw [smul_apply, smul_apply, real_inner_smul_right, real_inner_smul_right,
              real_inner_comm ((T ^ n) u) v, hT_pow_symm n u v]
      _ = φ₂ S := (φ₂.map_tsum hfS).symm
      _ = ⟪u, S v⟫_ℝ := rfl
  exact ⟨S, S_inv, hSS, hSI, hIS, hS_symm⟩

/-! ### Section 4: Main Theorem — Pure-Kernel Discharge of `C13` (`DixmierAbelianUnitarization`) -/

/-- Pure-kernel discharge of **C13** (`DixmierAbelianUnitarization.{u}`): every uniformly bounded
representation of an abelian group on a real Hilbert space is similar to an orthogonal
representation. -/
theorem dixmierAbelianUnitarization_pure : DixmierAbelianUnitarization.{u} := by
  intro H _ _ _ G _ π hbound
  by_cases hnt : Nontrivial H
  · obtain ⟨C, hC_pos, hC_bound⟩ := hbound
    have hC_ge_one : 1 ≤ C := by
      obtain ⟨w, hw0⟩ := exists_ne (0 : H)
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have h1 : ‖w‖ ≤ C * ‖w‖ := by
        have hπ1 : (π 1 : H →L[ℝ] H) w = w := by
          rw [map_one]
          rfl
        calc ‖w‖ = ‖(π 1 : H →L[ℝ] H) w‖ := by rw [hπ1]
          _ ≤ ‖(π 1 : H →L[ℝ] H)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ w
          _ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_right (hC_bound 1) hw_pos.le
      nlinarith
    have hlower_norm : ∀ (g : G) (u : H), C⁻¹ * ‖u‖ ≤ ‖π g u‖ := by
      intro g u
      have hu_eq : u = π g⁻¹ (π g u) := by
        have hcomp : π g⁻¹ (π g u) = (π g⁻¹ * π g) u := rfl
        rw [hcomp, ← map_mul, inv_mul_cancel, map_one]
        rfl
      have h1 : ‖u‖ ≤ C * ‖π g u‖ := by
        calc ‖u‖ = ‖(π g⁻¹ : H →L[ℝ] H) (π g u)‖ := by
              conv_lhs => rw [hu_eq]
              rfl
          _ ≤ ‖(π g⁻¹ : H →L[ℝ] H)‖ * ‖π g u‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * ‖π g u‖ := mul_le_mul_of_nonneg_right (hC_bound g⁻¹) (norm_nonneg _)
      calc C⁻¹ * ‖u‖ ≤ C⁻¹ * (C * ‖π g u‖) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hC_pos.le)
        _ = ‖π g u‖ := inv_mul_cancel_left₀ hC_pos.ne' _
    -- Step 1: Equip `G` with the discrete topology and take a left-invariant mean `m`
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := discreteTopology_bot G
    obtain ⟨m, hm_norm, hm_one, hm_nonneg, hm_inv⟩ := exists_invariant_mean G
    -- Step 2: Average the inner product into a `G`-invariant equivalent inner product `B`
    let fB : H → H → (G →ᵇ ℝ) := fun u v =>
      BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun g => ⟪π g u, π g v⟫_ℝ) (C ^ 2 * ‖u‖ * ‖v‖) (fun g => by
          have hu : ‖π g u‖ ≤ C * ‖u‖ :=
            ((π g : H →L[ℝ] H).le_opNorm u).trans
              (mul_le_mul_of_nonneg_right (hC_bound g) (norm_nonneg u))
          have hv : ‖π g v‖ ≤ C * ‖v‖ :=
            ((π g : H →L[ℝ] H).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hC_bound g) (norm_nonneg v))
          calc ‖⟪π g u, π g v⟫_ℝ‖ = |⟪π g u, π g v⟫_ℝ| := Real.norm_eq_abs _
            _ ≤ ‖π g u‖ * ‖π g v‖ := abs_real_inner_le_norm _ _
            _ ≤ (C * ‖u‖) * (C * ‖v‖) :=
                mul_le_mul hu hv (norm_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg u))
            _ = C ^ 2 * ‖u‖ * ‖v‖ := by ring)
    let B : H → H → ℝ := fun u v => m (fB u v)
    have hB_symm : ∀ u v : H, B u v = B v u := by
      intro u v
      have hf : fB u v = fB v u := by
        ext g
        exact real_inner_comm _ _
      simp only [B, hf]
    have hB_add_right : ∀ u v₁ v₂ : H, B u (v₁ + v₂) = B u v₁ + B u v₂ := by
      intro u v₁ v₂
      have hf : fB u (v₁ + v₂) = fB u v₁ + fB u v₂ := by
        ext g
        change ⟪π g u, π g (v₁ + v₂)⟫_ℝ = ⟪π g u, π g v₁⟫_ℝ + ⟪π g u, π g v₂⟫_ℝ
        rw [map_add, inner_add_right]
      simp only [B, hf, map_add]
    have hB_smul_right : ∀ (u : H) (r : ℝ) (v : H), B u (r • v) = r * B u v := by
      intro u r v
      have hf : fB u (r • v) = r • fB u v := by
        ext g
        change ⟪π g u, π g (r • v)⟫_ℝ = r * ⟪π g u, π g v⟫_ℝ
        rw [map_smul, real_inner_smul_right]
      simp only [B, hf, map_smul, smul_eq_mul]
    have hB_inv : ∀ (g : G) (u v : H), B (π g u) (π g v) = B u v := by
      intro g u v
      have hf : fB (π g u) (π g v) =
          BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
            (fun x => (fB u v) (g * x)) ‖fB u v‖ (fun x => (fB u v).norm_coe_le_norm (g * x)) := by
        ext x
        change ⟪π x (π g u), π x (π g v)⟫_ℝ = ⟪π (g * x) u, π (g * x) v⟫_ℝ
        have h1 : π x (π g u) = π (x * g) u := by rw [map_mul]; rfl
        have h2 : π x (π g v) = π (x * g) v := by rw [map_mul]; rfl
        rw [h1, h2, mul_comm x g]
      simpa only [B, hf] using hm_inv g (fB u v)
    have hB_bound : ∀ u v : H, |B u v| ≤ C ^ 2 * ‖u‖ * ‖v‖ := by
      intro u v
      have hf_norm : ‖fB u v‖ ≤ C ^ 2 * ‖u‖ * ‖v‖ :=
        BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
          (by positivity) (fun g => by
            have hu : ‖π g u‖ ≤ C * ‖u‖ :=
              ((π g : H →L[ℝ] H).le_opNorm u).trans
                (mul_le_mul_of_nonneg_right (hC_bound g) (norm_nonneg u))
            have hv : ‖π g v‖ ≤ C * ‖v‖ :=
              ((π g : H →L[ℝ] H).le_opNorm v).trans
                (mul_le_mul_of_nonneg_right (hC_bound g) (norm_nonneg v))
            calc ‖⟪π g u, π g v⟫_ℝ‖ = |⟪π g u, π g v⟫_ℝ| := Real.norm_eq_abs _
              _ ≤ ‖π g u‖ * ‖π g v‖ := abs_real_inner_le_norm _ _
              _ ≤ (C * ‖u‖) * (C * ‖v‖) :=
                  mul_le_mul hu hv (norm_nonneg _) (mul_nonneg hC_pos.le (norm_nonneg u))
              _ = C ^ 2 * ‖u‖ * ‖v‖ := by ring)
      calc |B u v| = ‖m (fB u v)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖m‖ * ‖fB u v‖ := ContinuousLinearMap.le_opNorm m _
        _ ≤ 1 * (C ^ 2 * ‖u‖ * ‖v‖) := mul_le_mul hm_norm hf_norm (norm_nonneg _) zero_le_one
        _ = C ^ 2 * ‖u‖ * ‖v‖ := one_mul _
    have hB_upper : ∀ u : H, B u u ≤ C ^ 2 * ‖u‖ ^ 2 := by
      intro u
      calc B u u ≤ |B u u| := le_abs_self _
        _ ≤ C ^ 2 * ‖u‖ * ‖u‖ := hB_bound u u
        _ = C ^ 2 * ‖u‖ ^ 2 := by ring
    have hB_lower : ∀ u : H, C⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ B u u := by
      intro u
      let c_u : ℝ := C⁻¹ ^ 2 * ‖u‖ ^ 2
      let g_u : G →ᵇ ℝ := fB u u - c_u • BoundedContinuousFunction.const G 1
      have hdiff_nonneg : ∀ g : G, 0 ≤ g_u g := by
        intro g
        change 0 ≤ ⟪π g u, π g u⟫_ℝ - c_u * 1
        rw [mul_one, real_inner_self_eq_norm_sq]
        have hsq : (C⁻¹ * ‖u‖) ^ 2 ≤ ‖π g u‖ ^ 2 := by
          have hl := hlower_norm g u
          have hnn : 0 ≤ C⁻¹ * ‖u‖ := mul_nonneg (inv_nonneg.mpr hC_pos.le) (norm_nonneg u)
          nlinarith
        dsimp only [c_u]
        have : (C⁻¹ * ‖u‖) ^ 2 = C⁻¹ ^ 2 * ‖u‖ ^ 2 := mul_pow C⁻¹ ‖u‖ 2
        linarith
      have hm_sub := hm_nonneg g_u hdiff_nonneg
      dsimp only [g_u] at hm_sub
      rw [map_sub, map_smul, hm_one, smul_eq_mul, mul_one] at hm_sub
      dsimp only [B, c_u] at hm_sub ⊢
      linarith
    -- Step 3: Represent `B` by a bounded symmetric positive operator `A : H →L[ℝ] H` via Riesz
    let L : H → StrongDual ℝ H := fun u =>
      LinearMap.mkContinuous
        { toFun := fun v => B u v
          map_add' := hB_add_right u
          map_smul' := fun r v => hB_smul_right u r v }
        (C ^ 2 * ‖u‖)
        (fun v => by
          rw [Real.norm_eq_abs]
          exact hB_bound u v)
    have hL_add : ∀ u₁ u₂ : H, L (u₁ + u₂) = L u₁ + L u₂ := by
      intro u₁ u₂
      ext v
      change B (u₁ + u₂) v = B u₁ v + B u₂ v
      rw [hB_symm (u₁ + u₂) v, hB_add_right v u₁ u₂, hB_symm v u₁, hB_symm v u₂]
    have hL_smul : ∀ (r : ℝ) (u : H), L (r • u) = r • L u := by
      intro r u
      ext v
      change B (r • u) v = r * B u v
      rw [hB_symm (r • u) v, hB_smul_right v r u, hB_symm v u]
    have hL_norm : ∀ u : H, ‖L u‖ ≤ C ^ 2 * ‖u‖ := fun u =>
      LinearMap.mkContinuous_norm_le _ (by positivity) _
    let A : H →L[ℝ] H := LinearMap.mkContinuous
      { toFun := fun u => (InnerProductSpace.toDual ℝ H).symm (L u)
        map_add' := fun u₁ u₂ => by rw [hL_add, map_add]
        map_smul' := fun r u => by simp [hL_smul] }
      (C ^ 2)
      (fun u => by
        change ‖(InnerProductSpace.toDual ℝ H).symm (L u)‖ ≤ C ^ 2 * ‖u‖
        rw [LinearIsometryEquiv.norm_map]
        exact hL_norm u)
    have hA_inner : ∀ u v : H, ⟪A u, v⟫_ℝ = B u v := by
      intro u v
      have h : (InnerProductSpace.toDual ℝ H) (A u) v = L u v := by
        change (InnerProductSpace.toDual ℝ H) ((InnerProductSpace.toDual ℝ H).symm (L u)) v = L u v
        rw [LinearIsometryEquiv.apply_symm_apply]
      rw [InnerProductSpace.toDual_apply_apply] at h
      exact h
    have hA_symm : ∀ u v : H, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ := by
      intro u v
      rw [hA_inner, hB_symm, ← hA_inner, real_inner_comm]
    -- Step 4: Form `T = 1 - C⁻² • A` with `‖T‖ ≤ 1 - C⁻⁴ < 1` and extract `S = (1 - T)^{1/2}`
    let α : ℝ := C ^ 2
    have hα_pos : 0 < α := by positivity
    let T : H →L[ℝ] H := 1 - α⁻¹ • A
    have hT_symm : ∀ u v : H, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := by
      intro u v
      dsimp only [T]
      simp only [sub_apply, one_apply_eq_self, smul_apply,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hA_symm]
    let M : ℝ := 1 - C⁻¹ ^ 4
    have hM_nonneg : 0 ≤ M := by
      have hinv_le : C⁻¹ ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left hC_ge_one (inv_nonneg.mpr hC_pos.le)
        rw [inv_mul_cancel₀ hC_pos.ne', mul_one] at h
        exact h
      have hinv_nn : 0 ≤ C⁻¹ := inv_nonneg.mpr hC_pos.le
      have hpow4 : C⁻¹ ^ 4 ≤ 1 := by
        calc C⁻¹ ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ hinv_nn hinv_le 4
          _ = 1 := one_pow 4
      dsimp only [M]
      linarith
    have hM_lt_one : M < 1 := by
      have hpos4 : (0 : ℝ) < C⁻¹ ^ 4 := by positivity
      dsimp only [M]
      linarith
    have hT_quad : ∀ u : H, |⟪T u, u⟫_ℝ| ≤ M * ‖u‖ ^ 2 := by
      intro u
      have hquad_eq : ⟪T u, u⟫_ℝ = ‖u‖ ^ 2 - α⁻¹ * B u u := by
        dsimp only [T]
        rw [sub_apply, one_apply_eq_self, smul_apply, inner_sub_left, real_inner_self_eq_norm_sq,
          real_inner_smul_left, hA_inner]
      have hnn : 0 ≤ ⟪T u, u⟫_ℝ := by
        rw [hquad_eq]
        have hup : α⁻¹ * B u u ≤ ‖u‖ ^ 2 := by
          calc α⁻¹ * B u u ≤ α⁻¹ * (α * ‖u‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (hB_upper u) (inv_nonneg.mpr hα_pos.le)
            _ = ‖u‖ ^ 2 := inv_mul_cancel_left₀ hα_pos.ne' _
        linarith
      have hle : ⟪T u, u⟫_ℝ ≤ M * ‖u‖ ^ 2 := by
        rw [hquad_eq]
        have hlo : C⁻¹ ^ 4 * ‖u‖ ^ 2 ≤ α⁻¹ * B u u := by
          calc C⁻¹ ^ 4 * ‖u‖ ^ 2 = α⁻¹ * (C⁻¹ ^ 2 * ‖u‖ ^ 2) := by
                dsimp only [α]
                rw [inv_pow]
                ring
            _ ≤ α⁻¹ * B u u := mul_le_mul_of_nonneg_left (hB_lower u) (inv_nonneg.mpr hα_pos.le)
        dsimp only [M]
        linarith
      rw [abs_of_nonneg hnn]
      exact hle
    have hT_norm : ‖T‖ ≤ M := opNorm_le_of_symmetric_quad_bound T hT_symm hM_nonneg hT_quad
    obtain ⟨S, S_inv, hSS, hSI, hIS, hS_symm⟩ :=
      exists_symmetric_sqrt_one_sub T hT_symm (hT_norm.trans_lt hM_lt_one)
    have hSS_eq : S * S = α⁻¹ • A := by
      rw [hSS]
      dsimp only [T]
      abel
    -- Step 5: Scale `S` by `√α` into `e : H ≃L[ℝ] H` with `⟪e u, e v⟫_ℝ = B u v`
    have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
    let e_lin : H →L[ℝ] H := Real.sqrt α • S
    let e_inv : H →L[ℝ] H := (Real.sqrt α)⁻¹ • S_inv
    have hinv_left : e_inv * e_lin = 1 := by
      dsimp only [e_lin, e_inv]
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hsqrt_pos.ne', hIS, one_smul]
    have hinv_right : e_lin * e_inv = 1 := by
      dsimp only [e_lin, e_inv]
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hsqrt_pos.ne', hSI, one_smul]
    let e : H ≃L[ℝ] H :=
      { e_lin.toLinearMap with
        invFun := e_inv
        left_inv := fun u => by
          have h := DFunLike.congr_fun hinv_left u
          rw [mul_apply_eq_comp, one_apply_eq_self] at h
          exact h
        right_inv := fun u => by
          have h := DFunLike.congr_fun hinv_right u
          rw [mul_apply_eq_comp, one_apply_eq_self] at h
          exact h
        continuous_toFun := e_lin.continuous
        continuous_invFun := e_inv.continuous }
    have he_inner : ∀ u v : H, ⟪e u, e v⟫_ℝ = B u v := by
      intro u v
      change ⟪(Real.sqrt α • S) u, (Real.sqrt α • S) v⟫_ℝ = B u v
      rw [smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right, hS_symm u (S v)]
      have hcomp : S (S v) = (S * S) v := rfl
      rw [hcomp, hSS_eq, smul_apply, real_inner_smul_right, ← hA_symm u v, hA_inner u v]
      calc Real.sqrt α * (Real.sqrt α * (α⁻¹ * B u v))
          = (Real.sqrt α * Real.sqrt α) * (α⁻¹ * B u v) := by ring
        _ = α * (α⁻¹ * B u v) := by rw [Real.mul_self_sqrt hα_pos.le]
        _ = B u v := mul_inv_cancel_left₀ hα_pos.ne' _
    refine ⟨e, fun g u v => ?_⟩
    rw [he_inner (π g u) (π g v), he_inner u v, hB_inv g u v]
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨ContinuousLinearEquiv.refl ℝ H, fun g u v => ?_⟩
    rw [Subsingleton.elim (π g u) u, Subsingleton.elim (π g v) v]

end MicrotransitiveBanachSpacesAreHilbert.Problem15

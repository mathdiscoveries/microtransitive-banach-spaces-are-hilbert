/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.StatementDefs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Problem 1.5 — Pure-Kernel Proof of Dynkin's BCH Closure Theorem (`C9`)

This module discharges the atomic external citation `DynkinBCHClosure.{u}` from
`Problem15.StatementDefs` in pure-kernel Lean 4 (`0 sorry`, `0 warnings`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

## Proof Overview
For any complete real normed space `E`, norm-closed real Lie subalgebra `g ⊆ L(E)`, and
`X, Y ∈ g` with `2 * (‖X‖ + ‖Y‖) < Real.log 2`:

1. **Formal operator-valued power series (`ℕ → A`)** equipped with Cauchy multiplication
   `seqMul`, formal derivative `seqDeriv`, formal commutator `seqAd`, formal exponential
   `seqExpS`, and formal logarithm `seqLogS`.
2. **Formal algebraic identities** proved via finite-polynomial `s`-derivatives
   (`is_const_of_deriv_eq_zero`) and elementary `Finset.sum` index shifts:
   - `seqExpS (-s) a * seqExpS s a = seqOne`
   - Adjoint conjugation `seqExpS (-s) a * b * seqExpS s a = ∑ ((-s)^k / k!) • (ad a)^[k] b`
   - Formal Duhamel formula `seqExpS (-1) a * seqDeriv (seqExpS 1 a) = ∑ ((-1)^k / (k+1)!) • (ad a)^[k] (seqDeriv a)`
   - Formal inverse `seqExpS 1 (seqLogS 1 u) = seqOne + u` whenever `u 0 = 0`.
3. **Strong induction for `C_seq n ∈ g`:** setting `E_XY = seqExpS 1 (seqLinear X) * seqExpS 1 (seqLinear Y)`,
   `U_seq = E_XY - seqOne`, and `C_seq = seqLogS 1 U_seq`, equating `seqExpS (-1) C_seq * seqDeriv (seqExpS 1 C_seq)`
   on both sides isolates `(n + 1) • C_seq (n + 1)` in terms of `ad`-iterates of lower-degree
   coefficients `C_seq j` (`j ≤ n`) and `ad_Y^n X ∈ g`, giving `∀ n, C_seq n ∈ g`.
4. **Absolute convergence, `C ∈ g`, `exp C = exp X * exp Y`, and exact norm bound:**
   with `s = ‖X‖ + ‖Y‖` and `r = exp s - 1 < 1`, Cauchy-product norm bounds yield
   `∑' n, ‖C_seq n‖ ≤ ∑' m, r^(m+1)/(m+1) = -log(2 - exp s) ≤ (1/2)(-log(2 - exp(2s)))`
   (since `(2 - exp s)^2 - (2 - exp(2s)) = 2(exp s - 1)^2 ≥ 0`), norm-closedness of `g`
   gives `C = ∑' n, C_seq n ∈ g`, and `Summable.tsum_comm'` gives `exp C = exp X * exp Y`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology

universe u

/-! ### Section 1: Pure-Ring Formal Sequences `ℕ → A` -/

section FormalSeqRing

variable {A : Type u} [NormedRing A]

private def seqOne : ℕ → A := fun n => if n = 0 then 1 else 0

private def seqConst (x : A) : ℕ → A := fun n => if n = 0 then x else 0

private def seqLinear (x : A) : ℕ → A := fun n => if n = 1 then x else 0

private def seqMul (a b : ℕ → A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

private def seqPow (a : ℕ → A) : ℕ → (ℕ → A)
  | 0 => seqOne
  | m + 1 => seqMul (seqPow a m) a

private def seqAd (a b : ℕ → A) (n : ℕ) : A :=
  seqMul a b n - seqMul b a n

private lemma sum_range_sub_rev (h : ℕ → A) (n : ℕ) :
    ∑ m ∈ Finset.range n, (h m - h (m + 1)) = h 0 - h n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    abel

private lemma seqMul_congr_le {a₁ a₂ b₁ b₂ : ℕ → A} {n : ℕ}
    (ha : ∀ k ≤ n, a₁ k = a₂ k) (hb : ∀ k ≤ n, b₁ k = b₂ k) :
    seqMul a₁ b₁ n = seqMul a₂ b₂ n := by
  dsimp only [seqMul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [ha k hkn, hb (n - k) (Nat.sub_le n k)]

private lemma seqMul_add_left (a₁ a₂ b : ℕ → A) (n : ℕ) :
    seqMul (fun k => a₁ k + a₂ k) b n = seqMul a₁ b n + seqMul a₂ b n := by
  simp only [seqMul, add_mul, Finset.sum_add_distrib]

private lemma seqMul_add_right (a b₁ b₂ : ℕ → A) (n : ℕ) :
    seqMul a (fun k => b₁ k + b₂ k) n = seqMul a b₁ n + seqMul a b₂ n := by
  simp only [seqMul, mul_add, Finset.sum_add_distrib]

private lemma seqMul_neg_left (a b : ℕ → A) (n : ℕ) :
    seqMul (fun k => -a k) b n = -seqMul a b n := by
  simp only [seqMul, neg_mul, Finset.sum_neg_distrib]

private lemma seqMul_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℕ → A) (b : ℕ → A) (n : ℕ) :
    seqMul (fun k => ∑ i ∈ s, f i k) b n = ∑ i ∈ s, seqMul (f i) b n := by
  simp only [seqMul, Finset.sum_mul]
  exact Finset.sum_comm

private lemma seqMul_sum_right {ι : Type*} (s : Finset ι) (a : ℕ → A) (f : ι → ℕ → A) (n : ℕ) :
    seqMul a (fun k => ∑ i ∈ s, f i k) n = ∑ i ∈ s, seqMul a (f i) n := by
  simp only [seqMul, Finset.mul_sum]
  exact Finset.sum_comm

private lemma seqMul_one_left (a : ℕ → A) : seqMul seqOne a = a := by
  funext n
  dsimp only [seqMul, seqOne]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    simp [hk0]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0

private lemma seqMul_one_right (a : ℕ → A) : seqMul a seqOne = a := by
  funext n
  dsimp only [seqMul, seqOne]
  rw [Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hklt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    have hne : n - k ≠ 0 := by omega
    simp [hne]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

private lemma seqMul_assoc (a b c : ℕ → A) :
    seqMul (seqMul a b) c = seqMul a (seqMul b c) := by
  funext n
  dsimp only [seqMul]
  have hL :
      (∑ j ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (j + 1), a i * b (j - i)) * c (n - j)) =
      ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
        if i ≤ j then a i * (b (j - i) * c (n - j)) else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.sum_mul]
    have hpad :
        (∑ i ∈ Finset.range (n + 1), if i ≤ j then a i * (b (j - i) * c (n - j)) else 0) =
        ∑ i ∈ Finset.range (j + 1), a i * (b (j - i) * c (n - j)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hpad]
    refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun j => j - i) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    dsimp only at heq
    omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_range] at hk
    refine ⟨i + k, ?_, Nat.add_sub_cancel_left i k⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hsub : n - i - (j - i) = n - j := by omega
    rw [hsub]

private lemma seqPow_one (a : ℕ → A) : seqPow a 1 = a := by
  simp [seqPow, seqMul_one_left]

private lemma seqPow_add (a : ℕ → A) (m k : ℕ) :
    seqMul (seqPow a m) (seqPow a k) = seqPow a (m + k) := by
  induction k with
  | zero =>
    simp [seqPow, seqMul_one_right]
  | succ k ih =>
    change seqMul (seqPow a m) (seqMul (seqPow a k) a) = seqMul (seqPow a (m + k)) a
    rw [← seqMul_assoc, ih]

private lemma seqPow_comm (a : ℕ → A) (m k : ℕ) :
    seqMul (seqPow a m) (seqPow a k) = seqMul (seqPow a k) (seqPow a m) := by
  rw [seqPow_add, seqPow_add, add_comm]

private lemma seqMul_self_seqPow (a : ℕ → A) (m : ℕ) :
    seqMul a (seqPow a m) = seqMul (seqPow a m) a := by
  have h := seqPow_comm a 1 m
  rwa [seqPow_one] at h

private lemma seqPow_eq_zero_of_lt {a : ℕ → A} (ha0 : a 0 = 0) :
    ∀ {m n : ℕ}, n < m → seqPow a m n = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, n, h => by
    change ∑ k ∈ Finset.range (n + 1), seqPow a m k * a (n - k) = 0
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkeq : k = n
    · subst hkeq
      rw [Nat.sub_self, ha0, mul_zero]
    · have hklt : k < m := by omega
      rw [seqPow_eq_zero_of_lt ha0 hklt, zero_mul]

private lemma seqPow_linear (x : A) (m n : ℕ) :
    seqPow (seqLinear x) m n = if n = m then x ^ m else 0 := by
  induction m generalizing n with
  | zero =>
    simp [seqPow, seqOne]
  | succ m ih =>
    change ∑ k ∈ Finset.range (n + 1), seqPow (seqLinear x) m k * seqLinear x (n - k) = _
    simp_rw [ih]
    by_cases hnm : n = m + 1
    · subst hnm
      simp only [ite_true]
      rw [Finset.sum_eq_single m]
      · simp [seqLinear, pow_succ]
      · intro k _ hkm
        simp [hkm]
      · intro hm
        exact absurd (Finset.mem_range.mpr (by omega)) hm
    · simp only [hnm, ite_false]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkm : k = m
      · subst hkm
        have hne1 : n - k ≠ 1 := by omega
        simp [seqLinear, hne1]
      · simp [hkm]

private lemma seqAd_eq_sum_bracket (a b : ℕ → A) (n : ℕ) :
    seqAd a b n = ∑ k ∈ Finset.range (n + 1), (a k * b (n - k) - b (n - k) * a k) := by
  dsimp only [seqAd, seqMul]
  have hrefl :
      (∑ k ∈ Finset.range (n + 1), b k * a (n - k)) =
      ∑ k ∈ Finset.range (n + 1), b (n - k) * a k := by
    rw [← Finset.sum_range_reflect (fun k => b k * a (n - k)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : n + 1 - 1 - k = n - k := by omega
    rw [h1, Nat.sub_sub_self hkn]
  rw [hrefl, Finset.sum_sub_distrib]

private lemma seqMul_seqPow_b_seqPow_eq_zero_of_lt {a : ℕ → A} (ha0 : a 0 = 0)
    (b : ℕ → A) {i j n : ℕ} (h : n < i + j) :
    seqMul (seqMul (seqPow a i) b) (seqPow a j) n = 0 := by
  dsimp only [seqMul]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  by_cases hj : n - r < j
  · rw [seqPow_eq_zero_of_lt ha0 hj, mul_zero]
  · have hri : r < i := by omega
    have hleft : (∑ k ∈ Finset.range (r + 1), seqPow a i k * b (r - k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [seqPow_eq_zero_of_lt ha0 (lt_of_le_of_lt hkr hri), zero_mul]
    rw [hleft, zero_mul]

end FormalSeqRing

/-! ### Section 2: Formal Derivative, Exponential, Conjugation, Duhamel, and Logarithm -/

section FormalSeqAlg

variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A]

private def seqDeriv (a : ℕ → A) (n : ℕ) : A :=
  ((n : ℝ) + 1) • a (n + 1)

private lemma seqMul_smul_left (r : ℝ) (a b : ℕ → A) (n : ℕ) :
    seqMul (fun k => r • a k) b n = r • seqMul a b n := by
  simp only [seqMul, smul_mul_assoc, Finset.smul_sum]

private lemma seqMul_smul_right (r : ℝ) (a b : ℕ → A) (n : ℕ) :
    seqMul a (fun k => r • b k) n = r • seqMul a b n := by
  simp only [seqMul, mul_smul_comm, Finset.smul_sum]

private lemma seqDeriv_seqMul (a b : ℕ → A) (n : ℕ) :
    seqDeriv (seqMul a b) n = seqMul (seqDeriv a) b n + seqMul a (seqDeriv b) n := by
  dsimp only [seqDeriv, seqMul]
  rw [Finset.smul_sum]
  have hsplit :
      (∑ k ∈ Finset.range (n + 2), ((n : ℝ) + 1) • (a k * b (n + 1 - k))) =
      (∑ k ∈ Finset.range (n + 2), (k : ℝ) • (a k * b (n + 1 - k))) +
      (∑ k ∈ Finset.range (n + 2), ((n + 1 - k : ℕ) : ℝ) • (a k * b (n + 1 - k))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← add_smul, Nat.cast_sub hkn, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have hA :
      (∑ k ∈ Finset.range (n + 2), (k : ℝ) • (a k * b (n + 1 - k))) =
      ∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) • a (k + 1)) * b (n - k) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.succ_sub_succ_eq_sub, Nat.cast_add, Nat.cast_one, smul_mul_assoc]
  have hB :
      (∑ k ∈ Finset.range (n + 2), ((n + 1 - k : ℕ) : ℝ) • (a k * b (n + 1 - k))) =
      ∑ k ∈ Finset.range (n + 1), a k * ((((n - k : ℕ) : ℝ) + 1) • b (n - k + 1)) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - k = n - k + 1 := Nat.succ_sub hkn
    rw [hsub, Nat.cast_add, Nat.cast_one, mul_smul_comm]
  rw [hsplit, hA, hB]

private noncomputable def seqExpS (s : ℝ) (a : ℕ → A) (n : ℕ) : A :=
  ∑ m ∈ Finset.range (n + 1), (s ^ m / (m.factorial : ℝ)) • seqPow a m n

private lemma seqExpS_eq_sum_range_ge {a : ℕ → A} (ha0 : a 0 = 0) (s : ℝ) {m N : ℕ}
    (hmN : m ≤ N) :
    seqExpS s a m = ∑ i ∈ Finset.range (N + 1), (s ^ i / (i.factorial : ℝ)) • seqPow a i m := by
  dsimp only [seqExpS]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmN)) fun i _ hi => ?_
  have hlt : m < i := by
    simp only [Finset.mem_range] at hi
    omega
  rw [seqPow_eq_zero_of_lt ha0 hlt, smul_zero]

private lemma seqExpS_at_zero (a : ℕ → A) : seqExpS 0 a = seqOne := by
  funext n
  dsimp only [seqExpS]
  rw [Finset.sum_eq_single 0]
  · simp [seqPow]
  · intro m _ hm0
    rw [zero_pow hm0, zero_div, zero_smul]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0

private lemma seqExpS_zero_seq (s : ℝ) : seqExpS s (0 : ℕ → A) = seqOne := by
  funext n
  dsimp only [seqExpS]
  rw [Finset.sum_eq_single 0]
  · simp [seqPow]
  · intro m _ hm0
    have hzero : seqPow (0 : ℕ → A) m n = 0 := by
      cases m with
      | zero => exact absurd rfl hm0
      | succ k =>
        change seqMul (seqPow (0 : ℕ → A) k) (0 : ℕ → A) n = 0
        simp [seqMul]
    rw [hzero, smul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0

private lemma seqExpS_linear (s : ℝ) (x : A) (n : ℕ) :
    seqExpS s (seqLinear x) n = (s ^ n / (n.factorial : ℝ)) • x ^ n := by
  dsimp only [seqExpS]
  rw [Finset.sum_eq_single n]
  · simp [seqPow_linear]
  · intro m _ hmn
    have hne : n ≠ m := Ne.symm hmn
    simp [seqPow_linear, hne]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

private lemma seqDeriv_seqExpS_linear (x : A) :
    seqDeriv (seqExpS 1 (seqLinear x)) = seqMul (seqExpS 1 (seqLinear x)) (seqConst x) := by
  funext n
  dsimp only [seqDeriv, seqMul, seqConst]
  rw [seqExpS_linear, one_pow, Finset.sum_eq_single n]
  · simp only [Nat.sub_self, ite_true]
    rw [seqExpS_linear, one_pow, smul_smul, smul_mul_assoc, pow_succ]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hne1, hne2]
  · intro k hk hkn
    have hkn' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne : n - k ≠ 0 := by omega
    simp [hne]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

private lemma hasDerivAt_seqMul {f g f' g' : ℝ → ℕ → A} (n : ℕ) (s : ℝ)
    (hf : ∀ k ≤ n, HasDerivAt (fun t => f t k) (f' s k) s)
    (hg : ∀ k ≤ n, HasDerivAt (fun t => g t k) (g' s k) s) :
    HasDerivAt (fun t => seqMul (f t) (g t) n) (seqMul (f' s) (g s) n + seqMul (f s) (g' s) n) s := by
  dsimp only [seqMul]
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (hf k hkn).mul (hg (n - k) (Nat.sub_le n k))

private lemma hasDerivAt_seqExpS {a : ℕ → A} (ha0 : a 0 = 0) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t => seqExpS t a n) (seqMul a (seqExpS s a) n) s := by
  dsimp only [seqExpS]
  have hsum :
      HasDerivAt
        (fun t => ∑ m ∈ Finset.range (n + 1), (t ^ m / (m.factorial : ℝ)) • seqPow a m n)
        (∑ m ∈ Finset.range (n + 1),
          ((m : ℝ) * s ^ (m - 1) / (m.factorial : ℝ)) • seqPow a m n) s := by
    refine HasDerivAt.fun_sum fun m _ => ?_
    exact ((hasDerivAt_pow m s).div_const (m.factorial : ℝ)).smul_const (seqPow a m n)
  convert hsum using 1
  have heq : seqMul a (seqExpS s a) n =
      seqMul a (fun k => ∑ m ∈ Finset.range (n + 1), (s ^ m / (m.factorial : ℝ)) • seqPow a m k) n :=
    seqMul_congr_le (fun _ _ => rfl) (fun k hk => seqExpS_eq_sum_range_ge ha0 s hk)
  rw [heq, seqMul_sum_right, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_smul, add_zero]
  have htop : seqMul a (fun k => (s ^ n / (n.factorial : ℝ)) • seqPow a n k) n = 0 := by
    rw [seqMul_smul_right, seqMul_self_seqPow]
    change (s ^ n / (n.factorial : ℝ)) • seqPow a (n + 1) n = 0
    rw [seqPow_eq_zero_of_lt ha0 (Nat.lt_succ_self n), smul_zero]
  rw [htop, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [seqMul_smul_right, seqMul_self_seqPow]
  change (s ^ k / (k.factorial : ℝ)) • seqPow a (k + 1) n =
    (((k + 1 : ℕ) : ℝ) * s ^ k / ((k + 1).factorial : ℝ)) • seqPow a (k + 1) n
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hne1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hne2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hne1, hne2]

private lemma hasDerivAt_seqExpS_neg {a : ℕ → A} (ha0 : a 0 = 0) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t => seqExpS (-t) a n) (-(seqMul (seqExpS (-s) a) a n)) s := by
  have hcomp :
      HasDerivAt ((fun t => seqExpS t a n) ∘ fun t : ℝ => -t)
        ((-1 : ℝ) • seqMul a (seqExpS (-s) a) n) s :=
    (hasDerivAt_seqExpS ha0 n (-s)).scomp s (hasDerivAt_neg s)
  have hcomm : seqMul a (seqExpS (-s) a) n = seqMul (seqExpS (-s) a) a n := by
    have h1 := seqMul_congr_le (n := n) (a₁ := a) (a₂ := a)
      (fun _ _ => rfl) (fun k hk => seqExpS_eq_sum_range_ge ha0 (-s) hk)
    have h2 := seqMul_congr_le (n := n) (b₁ := a) (b₂ := a)
      (fun k hk => seqExpS_eq_sum_range_ge ha0 (-s) hk) (fun _ _ => rfl)
    rw [h1, h2, seqMul_sum_right, seqMul_sum_left]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [seqMul_smul_right, seqMul_smul_left, seqMul_self_seqPow]
  rw [hcomm, neg_one_smul] at hcomp
  exact hcomp

private lemma seqMul_seqExpS_neg_left {a : ℕ → A} (ha0 : a 0 = 0) (s : ℝ) :
    seqMul (seqExpS (-s) a) (seqExpS s a) = seqOne := by
  funext n
  let F : ℝ → A := fun t => seqMul (seqExpS (-t) a) (seqExpS t a) n
  have hderiv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have h := hasDerivAt_seqMul n t
      (f := fun r => seqExpS (-r) a) (f' := fun r => fun k => -(seqMul (seqExpS (-r) a) a k))
      (g := fun r => seqExpS r a) (g' := fun r => seqMul a (seqExpS r a))
      (fun k _ => hasDerivAt_seqExpS_neg ha0 k t)
      (fun k _ => hasDerivAt_seqExpS ha0 k t)
    convert h using 1
    rw [seqMul_neg_left, seqMul_assoc, neg_add_cancel]
  have hconst : F s = F 0 :=
    is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
      (fun t => (hderiv t).deriv) s 0
  simpa only [F, neg_zero, seqExpS_at_zero, seqMul_one_left] using hconst

private lemma seqMul_seqExpS_neg_right {a : ℕ → A} (ha0 : a 0 = 0) (s : ℝ) :
    seqMul (seqExpS s a) (seqExpS (-s) a) = seqOne := by
  have h := seqMul_seqExpS_neg_left ha0 (-s)
  rwa [neg_neg] at h

private noncomputable def conjTerm (a b : ℕ → A) (k n : ℕ) : A :=
  ∑ i ∈ Finset.range (k + 1),
    (((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (1 / ((k - i).factorial : ℝ))) •
      seqMul (seqMul (seqPow a i) b) (seqPow a (k - i)) n

private lemma conjTerm_succ (a b : ℕ → A) (k n : ℕ) :
    ((k : ℝ) + 1) • conjTerm a b (k + 1) n = -(seqAd a (conjTerm a b k) n) := by
  have hAd : -(seqAd a (conjTerm a b k) n) =
      seqMul (conjTerm a b k) a n - seqMul a (conjTerm a b k) n := by
    dsimp only [seqAd]
    abel
  rw [hAd]
  have hR1 :
      seqMul (conjTerm a b k) a n =
      ∑ i ∈ Finset.range (k + 1),
        (((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (1 / ((k - i).factorial : ℝ))) •
          seqMul (seqMul (seqPow a i) b) (seqPow a (k + 1 - i)) n := by
    change seqMul (fun m => ∑ i ∈ Finset.range (k + 1),
      (((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (1 / ((k - i).factorial : ℝ))) •
        seqMul (seqMul (seqPow a i) b) (seqPow a (k - i)) m) a n = _
    rw [seqMul_sum_left]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [seqMul_smul_left, seqMul_assoc]
    have hsub : k + 1 - i = k - i + 1 := Nat.succ_sub hik
    rw [hsub]
    rfl
  have hR2 :
      seqMul a (conjTerm a b k) n =
      ∑ i ∈ Finset.range (k + 1),
        (((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (1 / ((k - i).factorial : ℝ))) •
          seqMul (seqMul (seqPow a (i + 1)) b) (seqPow a (k - i)) n := by
    change seqMul a (fun m => ∑ i ∈ Finset.range (k + 1),
      (((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (1 / ((k - i).factorial : ℝ))) •
        seqMul (seqMul (seqPow a i) b) (seqPow a (k - i)) m) n = _
    rw [seqMul_sum_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [seqMul_smul_right, ← seqMul_assoc, ← seqMul_assoc, seqMul_self_seqPow]
    rfl
  rw [hR1, hR2]
  dsimp only [conjTerm]
  rw [Finset.smul_sum]
  have hLHS :
      (∑ i ∈ Finset.range (k + 2),
        ((k : ℝ) + 1) • ((((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (1 / ((k + 1 - i).factorial : ℝ))) •
          seqMul (seqMul (seqPow a i) b) (seqPow a (k + 1 - i)) n)) =
      (∑ i ∈ Finset.range (k + 1),
        (((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (1 / ((k - i).factorial : ℝ))) •
          seqMul (seqMul (seqPow a i) b) (seqPow a (k + 1 - i)) n) +
      (∑ i ∈ Finset.range (k + 1),
        (-(((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (1 / ((k - i).factorial : ℝ)))) •
          seqMul (seqMul (seqPow a (i + 1)) b) (seqPow a (k - i)) n) := by
    have hsplit :
        (∑ i ∈ Finset.range (k + 2),
          ((k : ℝ) + 1) • ((((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (1 / ((k + 1 - i).factorial : ℝ))) •
            seqMul (seqMul (seqPow a i) b) (seqPow a (k + 1 - i)) n)) =
        (∑ i ∈ Finset.range (k + 2),
          (((k + 1 - i : ℕ) : ℝ) * (((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (1 / ((k + 1 - i).factorial : ℝ)))) •
            seqMul (seqMul (seqPow a i) b) (seqPow a (k + 1 - i)) n) +
        (∑ i ∈ Finset.range (k + 2),
          ((i : ℝ) * (((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (1 / ((k + 1 - i).factorial : ℝ)))) •
            seqMul (seqMul (seqPow a i) b) (seqPow a (k + 1 - i)) n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [smul_smul, ← add_smul]
      congr 1
      rw [Nat.cast_sub hik, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsplit]
    congr 1
    · rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : k + 1 - i = k - i + 1 := Nat.succ_sub hik
      congr 1
      rw [hsub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hne1 : (((k - i : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : ((k - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne3 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne1, hne2, hne3]
    · rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : k + 1 - (i + 1) = k - i := Nat.succ_sub_succ_eq_sub k i
      rw [hsub]
      congr 1
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hne1 : ((i : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne3 : ((k - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hne1, hne2, hne3]
  rw [hLHS]
  simp only [neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

private lemma conjTerm_eq_ad (a b : ℕ → A) (k n : ℕ) :
    conjTerm a b k n = ((-1 : ℝ) ^ k / (k.factorial : ℝ)) • ((seqAd a)^[k] b) n := by
  induction k generalizing n with
  | zero =>
    simp [conjTerm, seqPow, seqMul_one_left, seqMul_one_right]
  | succ k ih =>
    have hstep := conjTerm_succ a b k n
    have hAd_ih : seqAd a (conjTerm a b k) n =
        ((-1 : ℝ) ^ k / (k.factorial : ℝ)) • seqAd a ((seqAd a)^[k] b) n := by
      have heq : conjTerm a b k = fun m => ((-1 : ℝ) ^ k / (k.factorial : ℝ)) • ((seqAd a)^[k] b) m :=
        funext fun m => ih m
      rw [heq]
      dsimp only [seqAd]
      rw [seqMul_smul_right, seqMul_smul_left, smul_sub]
    rw [hAd_ih, ← neg_smul] at hstep
    have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hinv := congr_arg (fun z : A => (((k : ℝ) + 1)⁻¹) • z) hstep
    simp only [smul_smul, inv_mul_cancel₀ hpos, one_smul] at hinv
    rw [hinv, Function.iterate_succ_apply']
    congr 1
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hpos, hne2]

private lemma seqConj_eq_ad_sum {a : ℕ → A} (ha0 : a 0 = 0) (b : ℕ → A) (s : ℝ) (n : ℕ) :
    seqMul (seqMul (seqExpS (-s) a) b) (seqExpS s a) n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k * s ^ k / (k.factorial : ℝ)) • ((seqAd a)^[k] b) n := by
  let g : ℕ → ℕ → A := fun i j =>
    (((-s) ^ i / (i.factorial : ℝ)) * (s ^ j / (j.factorial : ℝ))) •
      seqMul (seqMul (seqPow a i) b) (seqPow a j) n
  have hexpand :
      seqMul (seqMul (seqExpS (-s) a) b) (seqExpS s a) n =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), g i j := by
    have h1 :
        seqMul (seqMul (seqExpS (-s) a) b) (seqExpS s a) n =
        seqMul
          (fun m => ∑ i ∈ Finset.range (n + 1),
            ((-s) ^ i / (i.factorial : ℝ)) • seqMul (seqPow a i) b m)
          (fun m => ∑ j ∈ Finset.range (n + 1),
            (s ^ j / (j.factorial : ℝ)) • seqPow a j m) n := by
      refine seqMul_congr_le ?_ (fun m hm => seqExpS_eq_sum_range_ge ha0 s hm)
      intro m hm
      have hm1 := seqMul_congr_le (n := m) (b₁ := b) (b₂ := b)
        (fun k hk => seqExpS_eq_sum_range_ge ha0 (-s) (hk.trans hm)) (fun _ _ => rfl)
      rw [hm1, seqMul_sum_left]
      refine Finset.sum_congr rfl fun i _ => seqMul_smul_left _ _ _ _
    rw [h1, seqMul_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [seqMul_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [seqMul_smul_left, seqMul_smul_right, smul_smul]
  have hregroup :
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), g i j) =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1), g i (k - i) := by
    have hpad :
        (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), g i j) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          if i + j ≤ n then g i j else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i + j ≤ n
      · simp only [hij, ite_true]
      · simp only [hij, ite_false]
        dsimp only [g]
        rw [seqMul_seqPow_b_seqPow_eq_zero_of_lt ha0 b (by omega), smul_zero]
    rw [hpad]
    have hR :
        (∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1), g i (k - i)) =
        ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          if i ≤ k then g i (k - i) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hR]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun j => i + j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ _ j₂ _ heq
      dsimp only at heq
      omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨k - i, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      omega
    · intro j _
      rw [Nat.add_sub_cancel_left]
  rw [hexpand, hregroup]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hterm :
      (∑ i ∈ Finset.range (k + 1), g i (k - i)) = s ^ k • conjTerm a b k n := by
    dsimp only [conjTerm]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp only [g]
    rw [smul_smul, neg_eq_neg_one_mul, mul_pow]
    congr 1
    have hpow : s ^ i * s ^ (k - i) = s ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hik]
    calc ((-1 : ℝ) ^ i * s ^ i / (i.factorial : ℝ)) * (s ^ (k - i) / ((k - i).factorial : ℝ))
        = (s ^ i * s ^ (k - i)) * (((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (1 / ((k - i).factorial : ℝ))) := by
            ring
      _ = s ^ k * (((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (1 / ((k - i).factorial : ℝ))) := by
            rw [hpow]
  rw [hterm, conjTerm_eq_ad, smul_smul]
  congr 1
  ring

private lemma seqDuhamel {a : ℕ → A} (ha0 : a 0 = 0) (n : ℕ) :
    seqMul (seqExpS (-1) a) (seqDeriv (seqExpS 1 a)) n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • ((seqAd a)^[k] (seqDeriv a)) n := by
  let F : ℝ → A := fun t => seqMul (seqExpS (-t) a) (seqDeriv (seqExpS t a)) n
  let Q : ℝ → A := fun t =>
    ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ k * t ^ (k + 1) / ((k + 1).factorial : ℝ)) • ((seqAd a)^[k] (seqDeriv a)) n
  have hderivF : ∀ t : ℝ,
      HasDerivAt F (seqMul (seqMul (seqExpS (-t) a) (seqDeriv a)) (seqExpS t a) n) t := by
    intro t
    have hD : ∀ k ≤ n,
        HasDerivAt (fun r => seqDeriv (seqExpS r a) k)
          (seqDeriv (seqMul a (seqExpS t a)) k) t := by
      intro k _
      dsimp only [seqDeriv]
      exact (hasDerivAt_seqExpS ha0 (k + 1) t).const_smul ((k : ℝ) + 1)
    have h := hasDerivAt_seqMul n t
      (f := fun r => seqExpS (-r) a) (f' := fun r => fun k => -(seqMul (seqExpS (-r) a) a k))
      (g := fun r => seqDeriv (seqExpS r a)) (g' := fun r => seqDeriv (seqMul a (seqExpS r a)))
      (fun k _ => hasDerivAt_seqExpS_neg ha0 k t) hD
    convert h using 1
    have hleib : seqDeriv (seqMul a (seqExpS t a)) =
        fun k => seqMul (seqDeriv a) (seqExpS t a) k + seqMul a (seqDeriv (seqExpS t a)) k :=
      funext fun k => seqDeriv_seqMul a (seqExpS t a) k
    rw [hleib, seqMul_neg_left, seqMul_add_right, ← seqMul_assoc, ← seqMul_assoc]
    abel
  have hderivQ : ∀ t : ℝ,
      HasDerivAt Q (seqMul (seqMul (seqExpS (-t) a) (seqDeriv a)) (seqExpS t a) n) t := by
    intro t
    rw [seqConj_eq_ad_sum ha0 (seqDeriv a) t n]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hscalar :
        HasDerivAt (fun r : ℝ => (-1 : ℝ) ^ k * r ^ (k + 1) / ((k + 1).factorial : ℝ))
          ((-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ)) t := by
      have h1 := ((hasDerivAt_pow (k + 1) t).const_mul ((-1 : ℝ) ^ k)).div_const
        ((k + 1).factorial : ℝ)
      convert h1 using 1
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hne1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hne2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hne1, hne2]
    exact hscalar.smul_const (((seqAd a)^[k] (seqDeriv a)) n)
  have hderivDiff : ∀ t : ℝ, HasDerivAt (fun r => F r - Q r) 0 t := by
    intro t
    have h := (hderivF t).sub (hderivQ t)
    rwa [sub_self] at h
  have hconst : F 1 - Q 1 = F 0 - Q 0 :=
    is_const_of_deriv_eq_zero (fun t => (hderivDiff t).differentiableAt)
      (fun t => (hderivDiff t).deriv) 1 0
  have hF0 : F 0 = 0 := by
    have hD1 : seqDeriv (seqOne : ℕ → A) = 0 := by
      funext k
      simp [seqDeriv, seqOne]
    simp [F, seqExpS_at_zero, hD1, seqMul]
  have hQ0 : Q 0 = 0 := by
    dsimp only [Q]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [zero_pow (Nat.succ_ne_zero k)]
  rw [hF0, hQ0, sub_self, sub_eq_zero] at hconst
  simpa only [F, Q, one_pow, mul_one] using hconst

/-! ### Section 3: Formal Logarithm and `seqExpS 1 (seqLogS 1 u) = seqOne + u` -/

private noncomputable def seqLogS (s : ℝ) (u : ℕ → A) (n : ℕ) : A :=
  ∑ m ∈ Finset.range n, ((-1 : ℝ) ^ m * s ^ (m + 1) / ((m : ℝ) + 1)) • seqPow u (m + 1) n

private noncomputable def seqLogDerivS (s : ℝ) (u : ℕ → A) (n : ℕ) : A :=
  ∑ m ∈ Finset.range n, ((-1 : ℝ) ^ m * s ^ m) • seqPow u (m + 1) n

private lemma seqLogS_zero_idx (s : ℝ) (u : ℕ → A) : seqLogS s u 0 = 0 := by
  simp [seqLogS]

private lemma seqLogDerivS_zero_idx (s : ℝ) (u : ℕ → A) : seqLogDerivS s u 0 = 0 := by
  simp [seqLogDerivS]

private lemma seqLogS_at_zero (u : ℕ → A) : seqLogS 0 u = 0 := by
  funext n
  dsimp only [seqLogS]
  refine Finset.sum_eq_zero fun m _ => ?_
  simp [zero_pow (Nat.succ_ne_zero m)]

private lemma seqLogS_eq_sum_range_ge {u : ℕ → A} (hu0 : u 0 = 0) (s : ℝ) {k N : ℕ}
    (hkN : k ≤ N) :
    seqLogS s u k =
      ∑ m ∈ Finset.range N, ((-1 : ℝ) ^ m * s ^ (m + 1) / ((m : ℝ) + 1)) • seqPow u (m + 1) k := by
  dsimp only [seqLogS]
  refine Finset.sum_subset (Finset.range_mono hkN) fun m _ hm => ?_
  have hlt : k < m + 1 := by
    simp only [Finset.mem_range] at hm
    omega
  rw [seqPow_eq_zero_of_lt hu0 hlt, smul_zero]

private lemma seqLogDerivS_eq_sum_range_ge {u : ℕ → A} (hu0 : u 0 = 0) (s : ℝ) {k N : ℕ}
    (hkN : k ≤ N) :
    seqLogDerivS s u k =
      ∑ m ∈ Finset.range N, ((-1 : ℝ) ^ m * s ^ m) • seqPow u (m + 1) k := by
  dsimp only [seqLogDerivS]
  refine Finset.sum_subset (Finset.range_mono hkN) fun m _ hm => ?_
  have hlt : k < m + 1 := by
    simp only [Finset.mem_range] at hm
    omega
  rw [seqPow_eq_zero_of_lt hu0 hlt, smul_zero]

private lemma hasDerivAt_seqLogS (u : ℕ → A) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t => seqLogS t u n) (seqLogDerivS s u n) s := by
  dsimp only [seqLogS, seqLogDerivS]
  refine HasDerivAt.fun_sum fun m _ => ?_
  have hscalar :
      HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ m * t ^ (m + 1) / ((m : ℝ) + 1))
        ((-1 : ℝ) ^ m * s ^ m) s := by
    have h1 := ((hasDerivAt_pow (m + 1) s).const_mul ((-1 : ℝ) ^ m)).div_const ((m : ℝ) + 1)
    convert h1 using 1
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  exact hscalar.smul_const (seqPow u (m + 1) n)

private lemma seqLogS_comm_seqLogDerivS {u : ℕ → A} (hu0 : u 0 = 0) (s : ℝ) :
    seqMul (seqLogS s u) (seqLogDerivS s u) = seqMul (seqLogDerivS s u) (seqLogS s u) := by
  funext n
  have hL :
      seqMul (seqLogS s u) (seqLogDerivS s u) n =
      seqMul
        (fun k => ∑ m ∈ Finset.range n,
          ((-1 : ℝ) ^ m * s ^ (m + 1) / ((m : ℝ) + 1)) • seqPow u (m + 1) k)
        (fun k => ∑ m ∈ Finset.range n,
          ((-1 : ℝ) ^ m * s ^ m) • seqPow u (m + 1) k) n :=
    seqMul_congr_le
      (fun k hk => seqLogS_eq_sum_range_ge hu0 s hk)
      (fun k hk => seqLogDerivS_eq_sum_range_ge hu0 s hk)
  have hR :
      seqMul (seqLogDerivS s u) (seqLogS s u) n =
      seqMul
        (fun k => ∑ m ∈ Finset.range n,
          ((-1 : ℝ) ^ m * s ^ m) • seqPow u (m + 1) k)
        (fun k => ∑ m ∈ Finset.range n,
          ((-1 : ℝ) ^ m * s ^ (m + 1) / ((m : ℝ) + 1)) • seqPow u (m + 1) k) n :=
    seqMul_congr_le
      (fun k hk => seqLogDerivS_eq_sum_range_ge hu0 s hk)
      (fun k hk => seqLogS_eq_sum_range_ge hu0 s hk)
  rw [hL, hR, seqMul_sum_left, seqMul_sum_left]
  simp_rw [seqMul_sum_right, seqMul_smul_left, seqMul_smul_right, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, seqPow_comm]

private lemma seqMul_seqLogDerivS_one_add {u : ℕ → A} (hu0 : u 0 = 0) (s : ℝ) (n : ℕ) :
    seqMul (seqLogDerivS s u) (fun k => seqOne k + s • u k) n = u n := by
  rw [seqMul_add_right, seqMul_one_right, seqMul_smul_right]
  have hprod :
      seqMul (seqLogDerivS s u) u n =
      ∑ m ∈ Finset.range n, ((-1 : ℝ) ^ m * s ^ m) • seqPow u (m + 2) n := by
    have h1 :
        seqMul (seqLogDerivS s u) u n =
        seqMul (fun k => ∑ m ∈ Finset.range n,
          ((-1 : ℝ) ^ m * s ^ m) • seqPow u (m + 1) k) u n :=
      seqMul_congr_le (fun k hk => seqLogDerivS_eq_sum_range_ge hu0 s hk) (fun _ _ => rfl)
    rw [h1, seqMul_sum_left]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [seqMul_smul_left]
    rfl
  rw [hprod, Finset.smul_sum]
  dsimp only [seqLogDerivS]
  rw [← Finset.sum_add_distrib]
  let h : ℕ → A := fun m => ((-1 : ℝ) ^ m * s ^ m) • seqPow u (m + 1) n
  have hrewrite :
      (∑ m ∈ Finset.range n,
        (((-1 : ℝ) ^ m * s ^ m) • seqPow u (m + 1) n +
          s • (((-1 : ℝ) ^ m * s ^ m) • seqPow u (m + 2) n))) =
      ∑ m ∈ Finset.range n, (h m - h (m + 1)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [h]
    rw [smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    rw [pow_succ, pow_succ]
    ring
  rw [hrewrite, sum_range_sub_rev h n]
  dsimp only [h]
  rw [pow_zero, pow_zero, mul_one, one_smul, seqPow_one,
    seqPow_eq_zero_of_lt hu0 (Nat.lt_succ_self n), smul_zero, sub_zero]

private lemma hasDerivAt_seqPow_of_comm {a a' : ℝ → ℕ → A} (s : ℝ)
    (hcomm : seqMul (a s) (a' s) = seqMul (a' s) (a s))
    (ha : ∀ k, HasDerivAt (fun t => a t k) (a' s k) s) :
    ∀ (m n : ℕ),
      HasDerivAt (fun t => seqPow (a t) (m + 1) n)
        (((m : ℝ) + 1) • seqMul (seqPow (a s) m) (a' s) n) s
  | 0, n => by
    have hfun : (fun t => seqPow (a t) 1 n) = fun t => a t n := funext fun t => by
      rw [seqPow_one]
    rw [hfun]
    simpa [seqPow, seqMul_one_left] using ha n
  | m + 1, n => by
    have h := hasDerivAt_seqMul n s
      (f := fun t => seqPow (a t) (m + 1))
      (f' := fun _ => fun k => ((m : ℝ) + 1) • seqMul (seqPow (a s) m) (a' s) k)
      (g := a) (g' := a')
      (fun k _ => hasDerivAt_seqPow_of_comm s hcomm ha m k)
      (fun k _ => ha k)
    have hshift :
        seqMul (fun k => ((m : ℝ) + 1) • seqMul (seqPow (a s) m) (a' s) k) (a s) n +
          seqMul (seqPow (a s) (m + 1)) (a' s) n =
        (((m + 1 : ℕ) : ℝ) + 1) • seqMul (seqPow (a s) (m + 1)) (a' s) n := by
      have h1 :
          seqMul (fun k => ((m : ℝ) + 1) • seqMul (seqPow (a s) m) (a' s) k) (a s) n =
          ((m : ℝ) + 1) • seqMul (seqPow (a s) (m + 1)) (a' s) n := by
        rw [seqMul_smul_left, seqMul_assoc, ← hcomm, ← seqMul_assoc]
        rfl
      rw [h1, Nat.cast_add, Nat.cast_one, add_smul ((m : ℝ) + 1) 1, one_smul]
    rw [hshift] at h
    exact h

private lemma hasDerivAt_seqExpS_neg_seqLogS {u : ℕ → A} (hu0 : u 0 = 0) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t => seqExpS (-1) (seqLogS t u) n)
      (-(seqMul (seqExpS (-1) (seqLogS s u)) (seqLogDerivS s u) n)) s := by
  have hfun :
      (fun t => seqExpS (-1) (seqLogS t u) n) =
      fun t =>
        (∑ k ∈ Finset.range n,
          ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) • seqPow (seqLogS t u) (k + 1) n) +
        seqOne n := by
    funext t
    dsimp only [seqExpS]
    rw [Finset.sum_range_succ']
    simp [seqPow]
  rw [hfun]
  have hsum :
      HasDerivAt
        (fun t =>
          (∑ k ∈ Finset.range n,
            ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) • seqPow (seqLogS t u) (k + 1) n) +
          seqOne n)
        (∑ k ∈ Finset.range n,
          ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) •
            (((k : ℝ) + 1) • seqMul (seqPow (seqLogS s u) k) (seqLogDerivS s u) n)) s := by
    have hmain :
        HasDerivAt
          (fun t => ∑ k ∈ Finset.range n,
            ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) • seqPow (seqLogS t u) (k + 1) n)
          (∑ k ∈ Finset.range n,
            ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) •
              (((k : ℝ) + 1) • seqMul (seqPow (seqLogS s u) k) (seqLogDerivS s u) n)) s := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have hk := hasDerivAt_seqPow_of_comm (a := fun t => seqLogS t u)
        (a' := fun t => seqLogDerivS t u) s (seqLogS_comm_seqLogDerivS hu0 s)
        (fun j => hasDerivAt_seqLogS u j s) k n
      exact hk.const_smul ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))
    exact hmain.add_const (seqOne n)
  have hderiv_eq :
      (∑ k ∈ Finset.range n,
        ((-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) •
          (((k : ℝ) + 1) • seqMul (seqPow (seqLogS s u) k) (seqLogDerivS s u) n)) =
      -(seqMul (seqExpS (-1) (seqLogS s u)) (seqLogDerivS s u) n) := by
    have hL :
        seqMul (seqExpS (-1) (seqLogS s u)) (seqLogDerivS s u) n =
        seqMul
          (fun k => ∑ m ∈ Finset.range (n + 1),
            ((-1 : ℝ) ^ m / (m.factorial : ℝ)) • seqPow (seqLogS s u) m k)
          (seqLogDerivS s u) n :=
      seqMul_congr_le (fun k hk => seqExpS_eq_sum_range_ge (seqLogS_zero_idx s u) (-1) hk)
        (fun _ _ => rfl)
    rw [hL, seqMul_sum_left, Finset.sum_range_succ]
    have htop :
        seqMul (fun k => ((-1 : ℝ) ^ n / (n.factorial : ℝ)) • seqPow (seqLogS s u) n k)
          (seqLogDerivS s u) n = 0 := by
      rw [seqMul_smul_left]
      have hz : seqMul (seqPow (seqLogS s u) n) (seqLogDerivS s u) n = 0 := by
        dsimp only [seqMul]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hkeq : k = n
        · subst hkeq
          rw [Nat.sub_self, seqLogDerivS_zero_idx, mul_zero]
        · rw [seqPow_eq_zero_of_lt (seqLogS_zero_idx s u) (by omega), zero_mul]
      rw [hz, smul_zero]
    rw [htop, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [seqMul_smul_left, smul_smul, ← neg_smul]
    congr 1
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hne1, hne2]
  rw [hderiv_eq] at hsum
  exact hsum

private lemma seqExp_seqLog {u : ℕ → A} (hu0 : u 0 = 0) :
    seqExpS 1 (seqLogS 1 u) = fun n => seqOne n + u n := by
  have hW : seqMul (seqExpS (-1) (seqLogS 1 u)) (fun k => seqOne k + u k) = seqOne := by
    funext n
    let W : ℝ → A := fun t => seqMul (seqExpS (-1) (seqLogS t u)) (fun k => seqOne k + t • u k) n
    have hderiv : ∀ t : ℝ, HasDerivAt W 0 t := by
      intro t
      have hR : ∀ k ≤ n, HasDerivAt (fun r : ℝ => seqOne k + r • u k) (u k) t := by
        intro k _
        have h1 : HasDerivAt (fun r : ℝ => seqOne k + r • u k) ((1 : ℝ) • u k) t :=
          ((hasDerivAt_id' t).smul_const (u k)).const_add (seqOne k)
        rwa [one_smul] at h1
      have h := hasDerivAt_seqMul n t
        (f := fun r => seqExpS (-1) (seqLogS r u))
        (f' := fun r => fun k => -(seqMul (seqExpS (-1) (seqLogS r u)) (seqLogDerivS r u) k))
        (g := fun r => fun k => seqOne k + r • u k) (g' := fun _ => u)
        (fun k _ => hasDerivAt_seqExpS_neg_seqLogS hu0 k t) hR
      convert h using 1
      rw [seqMul_neg_left, seqMul_assoc]
      have hmul : seqMul (seqLogDerivS t u) (fun k => seqOne k + t • u k) = u :=
        funext fun k => seqMul_seqLogDerivS_one_add hu0 t k
      rw [hmul, neg_add_cancel]
    have hconst : W 1 = W 0 :=
      is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
        (fun t => (hderiv t).deriv) 1 0
    simpa only [W, one_smul, zero_smul, add_zero, seqLogS_at_zero, seqExpS_zero_seq,
      seqMul_one_left] using hconst
  calc seqExpS 1 (seqLogS 1 u)
      = seqMul (seqExpS 1 (seqLogS 1 u)) seqOne := (seqMul_one_right _).symm
    _ = seqMul (seqExpS 1 (seqLogS 1 u))
          (seqMul (seqExpS (-1) (seqLogS 1 u)) (fun k => seqOne k + u k)) := by rw [hW]
    _ = seqMul (seqMul (seqExpS 1 (seqLogS 1 u)) (seqExpS (-1) (seqLogS 1 u)))
          (fun k => seqOne k + u k) := (seqMul_assoc _ _ _).symm
    _ = seqMul seqOne (fun k => seqOne k + u k) := by
          rw [seqMul_seqExpS_neg_right (seqLogS_zero_idx 1 u) 1]
    _ = fun n => seqOne n + u n := seqMul_one_left _

end FormalSeqAlg

/-! ### Section 4: Lie-Subalgebra Membership & BCH Coefficient Closure -/

section LieMembership

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sum_mem_of_lie {g : Set (E →L[ℝ] E)} (hg : IsNormClosedLieSubalgebra g)
    {ι : Type*} (s : Finset ι) {f : ι → E →L[ℝ] E} (hf : ∀ i ∈ s, f i ∈ g) :
    ∑ i ∈ s, f i ∈ g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hg.2.1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hg.2.2.1 _ (hf a (Finset.mem_insert_self a s)) _
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sub_mem_of_lie {g : Set (E →L[ℝ] E)} (hg : IsNormClosedLieSubalgebra g)
    {a b : E →L[ℝ] E} (ha : a ∈ g) (hb : b ∈ g) : a - b ∈ g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ b]
  exact hg.2.2.1 a ha _ (hg.2.2.2.1 (-1) b hb)

private lemma seqAd_iterate_mem_all {g : Set (E →L[ℝ] E)} (hg : IsNormClosedLieSubalgebra g)
    {a b : ℕ → E →L[ℝ] E} (ha : ∀ j, a j ∈ g) (hb : ∀ j, b j ∈ g) :
    ∀ k n, ((seqAd a)^[k] b) n ∈ g
  | 0, n => hb n
  | k + 1, n => by
    rw [Function.iterate_succ_apply', seqAd_eq_sum_bracket]
    refine sum_mem_of_lie hg _ fun r _ => ?_
    exact hg.2.2.2.2 _ (ha r) _ (seqAd_iterate_mem_all hg ha hb k (n - r))

private lemma seqAd_iterate_mem_lt {g : Set (E →L[ℝ] E)} (hg : IsNormClosedLieSubalgebra g)
    {a b : ℕ → E →L[ℝ] E} {n : ℕ} (ha0 : a 0 = 0)
    (ha : ∀ j ≤ n, a j ∈ g) (hb : ∀ j < n, b j ∈ g) :
    ∀ k m, m ≤ n → ((seqAd a)^[k + 1] b) m ∈ g
  | 0, m, hmn => by
    rw [Function.iterate_one, seqAd_eq_sum_bracket]
    refine sum_mem_of_lie hg _ fun r hr => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hr0 : r = 0
    · subst hr0
      rw [ha0, zero_mul, mul_zero, sub_self]
      exact hg.2.1
    · exact hg.2.2.2.2 _ (ha r (hrm.trans hmn)) _ (hb (m - r) (by omega))
  | k + 1, m, hmn => by
    rw [Function.iterate_succ_apply', seqAd_eq_sum_bracket]
    refine sum_mem_of_lie hg _ fun r hr => ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hr0 : r = 0
    · subst hr0
      rw [ha0, zero_mul, mul_zero, sub_self]
      exact hg.2.1
    · exact hg.2.2.2.2 _ (ha r (hrm.trans hmn)) _
        (seqAd_iterate_mem_lt hg ha0 ha hb k (m - r) (by omega))

private noncomputable def bchEXY (X Y : E →L[ℝ] E) : ℕ → E →L[ℝ] E :=
  seqMul (seqExpS 1 (seqLinear X)) (seqExpS 1 (seqLinear Y))

private noncomputable def bchU (X Y : E →L[ℝ] E) : ℕ → E →L[ℝ] E :=
  fun n => if n = 0 then 0 else bchEXY X Y n

private noncomputable def bchC (X Y : E →L[ℝ] E) : ℕ → E →L[ℝ] E :=
  seqLogS 1 (bchU X Y)

private lemma bchEXY_zero (X Y : E →L[ℝ] E) : bchEXY X Y 0 = 1 := by
  dsimp only [bchEXY, seqMul]
  simp [seqExpS_linear]

private lemma bchU_zero (X Y : E →L[ℝ] E) : bchU X Y 0 = 0 := by
  simp [bchU]

private lemma bchExpC_eq (X Y : E →L[ℝ] E) : seqExpS 1 (bchC X Y) = bchEXY X Y := by
  dsimp only [bchC]
  rw [seqExp_seqLog (bchU_zero X Y)]
  funext n
  by_cases hn : n = 0
  · subst hn
    simp [seqOne, bchU, bchEXY_zero]
  · simp [seqOne, bchU, hn]

private lemma bchC_mem_lie {g : Set (E →L[ℝ] E)} (hg : IsNormClosedLieSubalgebra g)
    {X Y : E →L[ℝ] E} (hX : X ∈ g) (hY : Y ∈ g) :
    ∀ n : ℕ, bchC X Y n ∈ g := by
  let tX : ℕ → E →L[ℝ] E := seqLinear X
  let tY : ℕ → E →L[ℝ] E := seqLinear Y
  have htX0 : tX 0 = 0 := by simp [tX, seqLinear]
  have htY0 : tY 0 = 0 := by simp [tY, seqLinear]
  have hC0 : bchC X Y 0 = 0 := seqLogS_zero_idx 1 (bchU X Y)
  have hExpC_seq : seqExpS 1 (bchC X Y) = seqMul (seqExpS 1 tX) (seqExpS 1 tY) := bchExpC_eq X Y
  have hExpNegC :
      seqExpS (-1) (bchC X Y) = seqMul (seqExpS (-1) tY) (seqExpS (-1) tX) := by
    calc seqExpS (-1) (bchC X Y)
        = seqMul (seqExpS (-1) (bchC X Y)) seqOne := (seqMul_one_right _).symm
      _ = seqMul (seqExpS (-1) (bchC X Y))
            (seqMul (seqExpS 1 tX) (seqMul (seqExpS 1 tY)
              (seqMul (seqExpS (-1) tY) (seqExpS (-1) tX)))) := by
            rw [← seqMul_assoc (seqExpS 1 tY), seqMul_seqExpS_neg_right htY0 1,
              seqMul_one_left, seqMul_seqExpS_neg_right htX0 1]
      _ = seqMul (seqMul (seqExpS (-1) (bchC X Y)) (seqExpS 1 (bchC X Y)))
            (seqMul (seqExpS (-1) tY) (seqExpS (-1) tX)) := by
            rw [hExpC_seq]
            simp only [seqMul_assoc]
      _ = seqMul (seqExpS (-1) tY) (seqExpS (-1) tX) := by
            rw [seqMul_seqExpS_neg_left hC0 1, seqMul_one_left]
  have hRHS_eq : ∀ n : ℕ,
      seqMul (seqExpS (-1) (bchC X Y)) (seqDeriv (seqExpS 1 (bchC X Y))) n =
        seqMul (seqMul (seqExpS (-1) tY) (seqConst X)) (seqExpS 1 tY) n + seqConst Y n := by
    intro n
    have hD_EXY : seqDeriv (seqExpS 1 (bchC X Y)) =
        fun k => seqMul (seqMul (seqExpS 1 tX) (seqConst X)) (seqExpS 1 tY) k +
          seqMul (seqExpS 1 tX) (seqMul (seqExpS 1 tY) (seqConst Y)) k := by
      funext k
      rw [hExpC_seq, seqDeriv_seqMul, seqDeriv_seqExpS_linear X, seqDeriv_seqExpS_linear Y]
    rw [hD_EXY, seqMul_add_right, hExpNegC]
    congr 1
    · have h1 :
          seqMul (seqMul (seqExpS (-1) tY) (seqExpS (-1) tX))
            (seqMul (seqMul (seqExpS 1 tX) (seqConst X)) (seqExpS 1 tY)) =
          seqMul (seqMul (seqExpS (-1) tY) (seqConst X)) (seqExpS 1 tY) := by
        calc seqMul (seqMul (seqExpS (-1) tY) (seqExpS (-1) tX))
              (seqMul (seqMul (seqExpS 1 tX) (seqConst X)) (seqExpS 1 tY))
            = seqMul (seqExpS (-1) tY)
                (seqMul (seqMul (seqExpS (-1) tX) (seqExpS 1 tX))
                  (seqMul (seqConst X) (seqExpS 1 tY))) := by
                simp only [seqMul_assoc]
          _ = seqMul (seqExpS (-1) tY) (seqMul (seqConst X) (seqExpS 1 tY)) := by
                rw [seqMul_seqExpS_neg_left htX0 1, seqMul_one_left]
          _ = seqMul (seqMul (seqExpS (-1) tY) (seqConst X)) (seqExpS 1 tY) :=
                (seqMul_assoc _ _ _).symm
      exact congr_fun h1 n
    · have h2 :
          seqMul (seqMul (seqExpS (-1) tY) (seqExpS (-1) tX))
            (seqMul (seqExpS 1 tX) (seqMul (seqExpS 1 tY) (seqConst Y))) =
          seqConst Y := by
        calc seqMul (seqMul (seqExpS (-1) tY) (seqExpS (-1) tX))
              (seqMul (seqExpS 1 tX) (seqMul (seqExpS 1 tY) (seqConst Y)))
            = seqMul (seqExpS (-1) tY)
                (seqMul (seqMul (seqExpS (-1) tX) (seqExpS 1 tX))
                  (seqMul (seqExpS 1 tY) (seqConst Y))) := by
                simp only [seqMul_assoc]
          _ = seqMul (seqMul (seqExpS (-1) tY) (seqExpS 1 tY)) (seqConst Y) := by
                rw [seqMul_seqExpS_neg_left htX0 1, seqMul_one_left, seqMul_assoc]
          _ = seqConst Y := by
                rw [seqMul_seqExpS_neg_left htY0 1, seqMul_one_left]
      exact congr_fun h2 n
  have hRHS_mem : ∀ n : ℕ,
      seqMul (seqExpS (-1) (bchC X Y)) (seqDeriv (seqExpS 1 (bchC X Y))) n ∈ g := by
    intro n
    rw [hRHS_eq n, seqConj_eq_ad_sum htY0 (seqConst X) 1 n]
    refine hg.2.2.1 _ ?_ _ ?_
    · refine sum_mem_of_lie hg _ fun k _ => ?_
      refine hg.2.2.2.1 _ _ ?_
      refine seqAd_iterate_mem_all hg ?_ ?_ k n
      · intro j
        by_cases hj : j = 1
        · simpa [tY, seqLinear, hj] using hY
        · simpa [tY, seqLinear, hj] using hg.2.1
      · intro j
        by_cases hj : j = 0
        · simpa [seqConst, hj] using hX
        · simpa [seqConst, hj] using hg.2.1
    · by_cases hn : n = 0
      · simpa [seqConst, hn] using hY
      · simpa [seqConst, hn] using hg.2.1
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [hC0]
      exact hg.2.1
    | succ m =>
      have hduh := seqDuhamel hC0 m
      rw [Finset.sum_range_succ'] at hduh
      have h0term :
          ((-1 : ℝ) ^ 0 / ((0 + 1).factorial : ℝ)) • ((seqAd (bchC X Y))^[0] (seqDeriv (bchC X Y))) m =
          seqDeriv (bchC X Y) m := by
        simp
      rw [h0term] at hduh
      have htail_mem :
          (∑ k ∈ Finset.range m,
            ((-1 : ℝ) ^ (k + 1) / ((k + 1 + 1).factorial : ℝ)) •
              ((seqAd (bchC X Y))^[k + 1] (seqDeriv (bchC X Y))) m) ∈ g := by
        refine sum_mem_of_lie hg _ fun k _ => hg.2.2.2.1 _ _ ?_
        refine seqAd_iterate_mem_lt hg hC0 (fun j hj => ih j (Nat.lt_succ_of_le hj))
          (fun j hj => hg.2.2.2.1 ((j : ℝ) + 1) _ (ih (j + 1) (Nat.succ_lt_succ hj))) k m le_rfl
      have hDm_eq : seqDeriv (bchC X Y) m =
          seqMul (seqExpS (-1) (bchC X Y)) (seqDeriv (seqExpS 1 (bchC X Y))) m -
            ∑ k ∈ Finset.range m,
              ((-1 : ℝ) ^ (k + 1) / ((k + 1 + 1).factorial : ℝ)) •
                ((seqAd (bchC X Y))^[k + 1] (seqDeriv (bchC X Y))) m := by
        rw [hduh, add_sub_cancel_left]
      have hDm_mem : ((m : ℝ) + 1) • bchC X Y (m + 1) ∈ g := by
        change seqDeriv (bchC X Y) m ∈ g
        rw [hDm_eq]
        exact sub_mem_of_lie hg (hRHS_mem m) htail_mem
      have hpos : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hinv := hg.2.2.2.1 (((m : ℝ) + 1)⁻¹) _ hDm_mem
      rwa [smul_smul, inv_mul_cancel₀ hpos, one_smul] at hinv

end LieMembership

/-! ### Section 5: Convergence, Norm Bound, `exp C = exp X * exp Y`, and Main Theorem -/

private lemma real_exp_hasSum (a : ℝ) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * a ^ n) (Real.exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a

private lemma summable_cauchy_nonneg {f g : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) (hf : Summable f) (hg : Summable g) :
    Summable (fun n => ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) ∧
      (∑' n, ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) = (∑' n, f n) * (∑' n, g n) := by
  have hf' : Summable (fun n => ‖f n‖) := hf.congr fun n => (Real.norm_of_nonneg (hf0 n)).symm
  have hg' : Summable (fun n => ‖g n‖) := hg.congr fun n => (Real.norm_of_nonneg (hg0 n)).symm
  exact ⟨summable_sum_mul_range_of_summable_norm' hf' hf hg' hg,
    (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf' hg').symm⟩

private lemma bch_summable_and_norm_bound {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y : E →L[ℝ] E) (hsmall : 2 * (‖X‖ + ‖Y‖) < Real.log 2) :
    Summable (fun n => ‖bchC X Y n‖) ∧
      (∑' n, ‖bchC X Y n‖) ≤ (1 / 2 : ℝ) * (-Real.log (2 - Real.exp (2 * (‖X‖ + ‖Y‖)))) := by
  have hnorm_one : ‖(1 : E →L[ℝ] E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  have hnorm_pow : ∀ (Z : E →L[ℝ] E) (n : ℕ), ‖Z ^ n‖ ≤ ‖Z‖ ^ n := by
    intro Z n
    induction n with
    | zero => simpa using hnorm_one
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg Z))
  let s : ℝ := ‖X‖ + ‖Y‖
  have hs_nn : 0 ≤ s := add_nonneg (norm_nonneg X) (norm_nonneg Y)
  have hexp2s_lt : Real.exp (2 * s) < 2 := by
    calc Real.exp (2 * s) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hsmall
      _ = 2 := Real.exp_log two_pos
  have hexps_sq : Real.exp (2 * s) = Real.exp s * Real.exp s := by
    rw [two_mul, Real.exp_add]
  have hexps_ge_one : 1 ≤ Real.exp s := Real.one_le_exp hs_nn
  have hexps_lt_two : Real.exp s < 2 := by nlinarith
  let r : ℝ := Real.exp s - 1
  have hr_nn : 0 ≤ r := sub_nonneg.mpr hexps_ge_one
  have hr_lt_one : r < 1 := by dsimp only [r]; linarith
  have hX_sum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * ‖X‖ ^ n) (Real.exp ‖X‖) :=
    real_exp_hasSum ‖X‖
  have hY_sum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * ‖Y‖ ^ n) (Real.exp ‖Y‖) :=
    real_exp_hasSum ‖Y‖
  let b_EXY : ℕ → ℝ := fun n =>
    ∑ k ∈ Finset.range (n + 1),
      ((k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) * (((n - k).factorial : ℝ)⁻¹ * ‖Y‖ ^ (n - k))
  have hbEXY_pair := summable_cauchy_nonneg
    (fun _ => by positivity) (fun _ => by positivity) hX_sum.summable hY_sum.summable
  have hbEXY_sum : Summable b_EXY := hbEXY_pair.1
  have hbEXY_tsum : ∑' n, b_EXY n = Real.exp s := by
    change (∑' n, ∑ k ∈ Finset.range (n + 1),
      ((k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) * (((n - k).factorial : ℝ)⁻¹ * ‖Y‖ ^ (n - k))) = Real.exp s
    rw [hbEXY_pair.2, hX_sum.tsum_eq, hY_sum.tsum_eq, ← Real.exp_add]
  have hEXY_le : ∀ n : ℕ, ‖bchEXY X Y n‖ ≤ b_EXY n := by
    intro n
    dsimp only [bchEXY, seqMul, b_EXY]
    calc ‖∑ k ∈ Finset.range (n + 1), seqExpS 1 (seqLinear X) k * seqExpS 1 (seqLinear Y) (n - k)‖
        ≤ ∑ k ∈ Finset.range (n + 1), ‖seqExpS 1 (seqLinear X) k * seqExpS 1 (seqLinear Y) (n - k)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), ‖seqExpS 1 (seqLinear X) k‖ * ‖seqExpS 1 (seqLinear Y) (n - k)‖ :=
            Finset.sum_le_sum fun k _ => norm_mul_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            ((k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) * (((n - k).factorial : ℝ)⁻¹ * ‖Y‖ ^ (n - k)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h1 : ‖seqExpS 1 (seqLinear X) k‖ ≤ (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k := by
              rw [seqExpS_linear, one_pow, one_div, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
              exact mul_le_mul_of_nonneg_left (hnorm_pow X k) (inv_nonneg.mpr (Nat.cast_nonneg _))
            have h2 : ‖seqExpS 1 (seqLinear Y) (n - k)‖ ≤ ((n - k).factorial : ℝ)⁻¹ * ‖Y‖ ^ (n - k) := by
              rw [seqExpS_linear, one_pow, one_div, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
              exact mul_le_mul_of_nonneg_left (hnorm_pow Y (n - k))
                (inv_nonneg.mpr (Nat.cast_nonneg _))
            exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  let b_U : ℕ → ℝ := fun n => if n = 0 then 0 else b_EXY n
  have hbU_sum : Summable b_U := by
    refine hbEXY_sum.of_nonneg_of_le (fun n => by
      by_cases hn : n = 0
      · simp [b_U, hn]
      · simp only [b_U, hn, ite_false]
        exact Finset.sum_nonneg fun k _ => by positivity) (fun n => by
      by_cases hn : n = 0
      · simp only [b_U, hn, ite_true]
        exact Finset.sum_nonneg fun k _ => by positivity
      · simp [b_U, hn])
  have hbU_tsum : ∑' n, b_U n = r := by
    have hsplit : b_EXY = fun n => b_U n + (if n = 0 then (1 : ℝ) else 0) := by
      funext n
      by_cases hn : n = 0
      · subst hn
        simp [b_U, b_EXY]
      · simp [b_U, hn]
    have h1 : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) (fun n hn => by
        have hne : n ≠ 0 := fun h0 => hn (Finset.mem_singleton.mpr h0)
        simp [hne])
    have hsum1 : (∑' n : ℕ, if n = 0 then (1 : ℝ) else 0) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn; simp [hn]
    have hadd : ∑' n, b_EXY n = (∑' n, b_U n) + 1 := by
      conv_lhs => rw [hsplit]
      rw [hbU_sum.tsum_add h1, hsum1]
    dsimp only [r]
    linarith [hbEXY_tsum]
  have hU_norm_le : ∀ n : ℕ, ‖bchU X Y n‖ ≤ b_U n := by
    intro n
    by_cases hn : n = 0
    · simp [bchU, b_U, hn]
    · simp only [bchU, b_U, hn, ite_false]
      exact hEXY_le n
  have hU_sum : Summable (fun n => ‖bchU X Y n‖) :=
    hbU_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hU_norm_le
  have hU_tsum : ∑' n, ‖bchU X Y n‖ ≤ r :=
    (hU_sum.tsum_le_tsum hU_norm_le hbU_sum).trans_eq hbU_tsum
  have hUpow_sum : ∀ m : ℕ,
      Summable (fun n => ‖seqPow (bchU X Y) (m + 1) n‖) ∧
        ∑' n, ‖seqPow (bchU X Y) (m + 1) n‖ ≤ r ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, seqPow_one, pow_one]
      exact ⟨hU_sum, hU_tsum⟩
    | succ k ih =>
      have hnorm_le : ∀ n : ℕ,
          ‖seqPow (bchU X Y) (k + 2) n‖ ≤
            ∑ i ∈ Finset.range (n + 1), ‖seqPow (bchU X Y) (k + 1) i‖ * ‖bchU X Y (n - i)‖ := by
        intro n
        change ‖∑ i ∈ Finset.range (n + 1), seqPow (bchU X Y) (k + 1) i * bchU X Y (n - i)‖ ≤ _
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_mul_le _ _)
      have hconv := summable_cauchy_nonneg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        ih.1 hU_sum
      have hS : Summable (fun n => ‖seqPow (bchU X Y) (k + 2) n‖) :=
        hconv.1.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le
      refine ⟨hS, ?_⟩
      calc ∑' n, ‖seqPow (bchU X Y) (k + 2) n‖
          ≤ ∑' n, ∑ i ∈ Finset.range (n + 1), ‖seqPow (bchU X Y) (k + 1) i‖ * ‖bchU X Y (n - i)‖ :=
              hS.tsum_le_tsum hnorm_le hconv.1
        _ = (∑' n, ‖seqPow (bchU X Y) (k + 1) n‖) * (∑' n, ‖bchU X Y n‖) := hconv.2
        _ ≤ r ^ (k + 1) * r :=
              mul_le_mul ih.2 hU_tsum (tsum_nonneg fun _ => norm_nonneg _) (pow_nonneg hr_nn _)
        _ = r ^ (k + 2) := (pow_succ r (k + 1)).symm
  have hlog_hasSum : HasSum (fun m : ℕ => r ^ (m + 1) / ((m : ℝ) + 1)) (-Real.log (1 - r)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hr_nn])
  have hC_range_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖bchC X Y n‖ ≤ -Real.log (1 - r) := by
    intro N
    have hstep1 :
        ∑ n ∈ Finset.range N, ‖bchC X Y n‖ ≤
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (((m : ℝ) + 1)⁻¹) * ‖seqPow (bchU X Y) (m + 1) n‖ := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnN : n ≤ N := Nat.le_of_lt (Finset.mem_range.mp hn)
      have hCn := seqLogS_eq_sum_range_ge (bchU_zero X Y) 1 hnN
      change ‖seqLogS 1 (bchU X Y) n‖ ≤ _
      rw [hCn]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [one_pow, mul_one, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one,
        one_pow, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1), one_div]
    calc ∑ n ∈ Finset.range N, ‖bchC X Y n‖
        ≤ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
            (((m : ℝ) + 1)⁻¹) * ‖seqPow (bchU X Y) (m + 1) n‖ := hstep1
      _ = ∑ m ∈ Finset.range N, (((m : ℝ) + 1)⁻¹) *
            ∑ n ∈ Finset.range N, ‖seqPow (bchU X Y) (m + 1) n‖ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ m ∈ Finset.range N, r ^ (m + 1) / ((m : ℝ) + 1) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hle_tsum :
                ∑ n ∈ Finset.range N, ‖seqPow (bchU X Y) (m + 1) n‖ ≤
                  ∑' n, ‖seqPow (bchU X Y) (m + 1) n‖ :=
              (hUpow_sum m).1.sum_le_tsum (Finset.range N) (fun _ _ => norm_nonneg _)
            calc (((m : ℝ) + 1)⁻¹) * ∑ n ∈ Finset.range N, ‖seqPow (bchU X Y) (m + 1) n‖
                ≤ (((m : ℝ) + 1)⁻¹) * r ^ (m + 1) :=
                    mul_le_mul_of_nonneg_left (hle_tsum.trans (hUpow_sum m).2) (by positivity)
              _ = r ^ (m + 1) / ((m : ℝ) + 1) := by ring
      _ ≤ ∑' m : ℕ, r ^ (m + 1) / ((m : ℝ) + 1) :=
            hlog_hasSum.summable.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
      _ = -Real.log (1 - r) := hlog_hasSum.tsum_eq
  refine ⟨summable_of_sum_range_le (fun _ => norm_nonneg _) hC_range_le, ?_⟩
  have hC_tsum_le : ∑' n, ‖bchC X Y n‖ ≤ -Real.log (1 - r) :=
    Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hC_range_le
  have h1r : 1 - r = 2 - Real.exp s := by dsimp only [r]; ring
  have hpos_2s : 0 < 2 - Real.exp (2 * s) := sub_pos.mpr hexp2s_lt
  have hsq_le : 2 - Real.exp (2 * s) ≤ (2 - Real.exp s) ^ 2 := by
    have : (2 - Real.exp s) ^ 2 - (2 - Real.exp (2 * s)) = 2 * (Real.exp s - 1) ^ 2 := by
      rw [hexps_sq]
      ring
    nlinarith [sq_nonneg (Real.exp s - 1)]
  have hlog_le : Real.log (2 - Real.exp (2 * s)) ≤ 2 * Real.log (2 - Real.exp s) := by
    calc Real.log (2 - Real.exp (2 * s))
        ≤ Real.log ((2 - Real.exp s) ^ 2) := Real.log_le_log hpos_2s hsq_le
      _ = 2 * Real.log (2 - Real.exp s) := by
          rw [Real.log_pow]
          norm_num
  rw [h1r] at hC_tsum_le
  change (∑' n, ‖bchC X Y n‖) ≤ (1 / 2 : ℝ) * (-Real.log (2 - Real.exp (2 * s)))
  linarith

private lemma bch_exp_eq {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X Y : E →L[ℝ] E) (hC_norm_sum : Summable (fun n => ‖bchC X Y n‖)) :
    NormedSpace.exp (∑' n, bchC X Y n) = NormedSpace.exp X * NormedSpace.exp Y := by
  have hnorm_one : ‖(1 : E →L[ℝ] E)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  have hnorm_pow : ∀ (Z : E →L[ℝ] E) (n : ℕ), ‖Z ^ n‖ ≤ ‖Z‖ ^ n := by
    intro Z n
    induction n with
    | zero => simpa using hnorm_one
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg Z))
  have hC0 : bchC X Y 0 = 0 := seqLogS_zero_idx 1 (bchU X Y)
  let C : E →L[ℝ] E := ∑' n, bchC X Y n
  let L : ℝ := ∑' n, ‖bchC X Y n‖
  have hL_nn : 0 ≤ L := tsum_nonneg fun _ => norm_nonneg _
  have hCpow : ∀ m : ℕ,
      Summable (fun n => ‖seqPow (bchC X Y) m n‖) ∧
        (∑' n, seqPow (bchC X Y) m n) = C ^ m ∧
        (∑' n, ‖seqPow (bchC X Y) m n‖) ≤ L ^ m := by
    intro m
    induction m with
    | zero =>
      have hS0 : Summable (fun n => ‖(seqOne : ℕ → E →L[ℝ] E) n‖) :=
        summable_of_ne_finset_zero (s := {0}) (fun n hn => by
          have hne : n ≠ 0 := fun h0 => hn (Finset.mem_singleton.mpr h0)
          simp [seqOne, hne])
      refine ⟨hS0, ?_, ?_⟩
      · rw [pow_zero, tsum_eq_single 0]
        · simp [seqPow, seqOne]
        · intro n hn; simp [seqPow, seqOne, hn]
      · rw [pow_zero, tsum_eq_single 0]
        · simpa [seqPow, seqOne] using hnorm_one
        · intro n hn; simp [seqPow, seqOne, hn]
    | succ k ih =>
      have hS : Summable (fun n => ‖seqPow (bchC X Y) (k + 1) n‖) :=
        summable_norm_sum_mul_range_of_summable_norm ih.1 hC_norm_sum
      have hval : (∑' n, seqPow (bchC X Y) (k + 1) n) = C ^ (k + 1) := by
        rw [pow_succ, ← ih.2.1]
        exact (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ih.1 hC_norm_sum).symm
      have hnorm_le : ∀ n : ℕ,
          ‖seqPow (bchC X Y) (k + 1) n‖ ≤
            ∑ i ∈ Finset.range (n + 1), ‖seqPow (bchC X Y) k i‖ * ‖bchC X Y (n - i)‖ := by
        intro n
        change ‖∑ i ∈ Finset.range (n + 1), seqPow (bchC X Y) k i * bchC X Y (n - i)‖ ≤ _
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_mul_le _ _)
      have hconv := summable_cauchy_nonneg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        ih.1 hC_norm_sum
      have hbound : ∑' n, ‖seqPow (bchC X Y) (k + 1) n‖ ≤ L ^ (k + 1) := by
        calc ∑' n, ‖seqPow (bchC X Y) (k + 1) n‖
            ≤ ∑' n, ∑ i ∈ Finset.range (n + 1), ‖seqPow (bchC X Y) k i‖ * ‖bchC X Y (n - i)‖ :=
                hS.tsum_le_tsum hnorm_le hconv.1
          _ = (∑' n, ‖seqPow (bchC X Y) k n‖) * L := hconv.2
          _ ≤ L ^ k * L := mul_le_mul_of_nonneg_right ih.2.2 hL_nn
          _ = L ^ (k + 1) := (pow_succ L k).symm
      exact ⟨hS, hval, hbound⟩
  let F : ℕ → ℕ → E →L[ℝ] E := fun m n => ((m.factorial : ℝ)⁻¹) • seqPow (bchC X Y) m n
  have hF_norm_prod : Summable (fun p : ℕ × ℕ => ‖Function.uncurry F p‖) := by
    rw [summable_prod_of_nonneg (f := fun p : ℕ × ℕ => ‖Function.uncurry F p‖)
      (fun p => norm_nonneg _)]
    refine ⟨fun m => ?_, ?_⟩
    · have h1 : (fun n => ‖F m n‖) = fun n => (m.factorial : ℝ)⁻¹ * ‖seqPow (bchC X Y) m n‖ := by
        funext n
        dsimp only [F]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      dsimp only [Function.uncurry]
      rw [h1]
      exact (hCpow m).1.mul_left _
    · refine (real_exp_hasSum L).summable.of_nonneg_of_le
        (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun m => ?_)
      have h1 : (fun n => ‖F m n‖) = fun n => (m.factorial : ℝ)⁻¹ * ‖seqPow (bchC X Y) m n‖ := by
        funext n
        dsimp only [F]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      dsimp only [Function.uncurry]
      rw [h1, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hCpow m).2.2 (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hF_prod : Summable (Function.uncurry F) := hF_norm_prod.of_norm
  have hF_row : ∀ m : ℕ, Summable (F m) := fun m =>
    Summable.const_smul ((m.factorial : ℝ)⁻¹) (hCpow m).1.of_norm
  have hF_col : ∀ n : ℕ, Summable (fun m => F m n) := fun n =>
    summable_of_ne_finset_zero (s := Finset.range (n + 1)) (fun m hm => by
      have hlt : n < m := by
        simp only [Finset.mem_range] at hm
        omega
      dsimp only [F]
      rw [seqPow_eq_zero_of_lt hC0 hlt, smul_zero])
  have hExpX_norm : Summable (fun n : ℕ => ‖seqExpS 1 (seqLinear X) n‖) :=
    (real_exp_hasSum ‖X‖).summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [seqExpS_linear, one_pow, one_div, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hnorm_pow X n) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hExpY_norm : Summable (fun n : ℕ => ‖seqExpS 1 (seqLinear Y) n‖) :=
    (real_exp_hasSum ‖Y‖).summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [seqExpS_linear, one_pow, one_div, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hnorm_pow Y n) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have htsum_eq : ∀ Z : E →L[ℝ] E,
      NormedSpace.exp Z = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • Z ^ n :=
    fun Z => congr_fun (NormedSpace.exp_eq_tsum (𝔸 := E →L[ℝ] E) ℝ) Z
  calc NormedSpace.exp C
      = ∑' m : ℕ, ((m.factorial : ℝ)⁻¹) • C ^ m := htsum_eq C
    _ = ∑' m : ℕ, ∑' n : ℕ, F m n := by
          refine tsum_congr fun m => ?_
          rw [← (hCpow m).2.1]
          exact (Summable.tsum_const_smul ((m.factorial : ℝ)⁻¹) (hCpow m).1.of_norm).symm
    _ = ∑' n : ℕ, ∑' m : ℕ, F m n := (hF_prod.tsum_comm' hF_row hF_col).symm
    _ = ∑' n : ℕ, seqExpS 1 (bchC X Y) n := by
          refine tsum_congr fun n => ?_
          rw [tsum_eq_sum (s := Finset.range (n + 1))]
          · refine Finset.sum_congr rfl fun m _ => ?_
            simp only [F, one_pow, one_div]
          · intro m hm
            have hlt : n < m := by
              simp only [Finset.mem_range] at hm
              omega
            dsimp only [F]
            rw [seqPow_eq_zero_of_lt hC0 hlt, smul_zero]
    _ = ∑' n : ℕ, bchEXY X Y n := by rw [bchExpC_eq X Y]
    _ = (∑' n : ℕ, seqExpS 1 (seqLinear X) n) * (∑' n : ℕ, seqExpS 1 (seqLinear Y) n) :=
          (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hExpX_norm hExpY_norm).symm
    _ = NormedSpace.exp X * NormedSpace.exp Y := by
          rw [htsum_eq X, htsum_eq Y]
          congr 1 <;> exact tsum_congr fun n => by simp [seqExpS_linear, one_div]

/-- Pure-kernel discharge of **C9** (`DynkinBCHClosure.{u}`): inside any norm-closed real Lie
subalgebra `g ⊆ L(E)` on a complete real normed space `E`, whenever `2 * (‖X‖ + ‖Y‖) < log 2`
there exists `C ∈ g` with `exp C = exp X * exp Y` and
`‖C‖ ≤ (1 / 2) * (-log (2 - exp (2 * (‖X‖ + ‖Y‖))))`. -/
theorem dynkinBCHClosure_pure : DynkinBCHClosure.{u} := by
  intro E _ _ _ g hg X hX Y hY hsmall
  obtain ⟨hC_norm_sum, htsum_bound⟩ := bch_summable_and_norm_bound X Y hsmall
  have hC_sum : Summable (bchC X Y) := hC_norm_sum.of_norm
  have hC_mem : ∀ n : ℕ, bchC X Y n ∈ g := bchC_mem_lie hg hX hY
  refine ⟨∑' n, bchC X Y n, ?_, bch_exp_eq X Y hC_norm_sum, ?_⟩
  · exact hg.1.mem_of_tendsto hC_sum.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun N => sum_mem_of_lie hg _ fun n _ => hC_mem n)
  · exact (norm_tsum_le_tsum_norm hC_norm_sum).trans htsum_bound

end MicrotransitiveBanachSpacesAreHilbert.Problem15

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.StatementDefs
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Part II Theorem B1(1): Solvable Lie Subalgebras of `Z(X)` Are Abelian (`SolvableAbelian`)

Pure-kernel proof (zero external citations):
1. `p15_commutator_zero_of_exp_iso`: If `A ∈ Z(X)` (`exp(t A)` is an isometry for all `t : ℝ`)
   and `[A, [A, B]] = 0`, then `exp(t A) B exp(-t A) = B + t [A, B]` has constant norm `‖B‖`
   for all `t : ℝ`, forcing `[A, B] = 0`.
2. `p15_solvable_lie_subalgebra_abelian`: By strong induction on derived length `m`, every
   solvable Lie subalgebra `k ⊆ Z(X)` is abelian.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

universe u

section SolvableAbelian

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- Algebraic identity: if `[A, [A, B]] = 0`, then `A ^ n * B = B * A ^ n + n • (A ^ (n - 1) * [A, B])`
written cleanly as `A ^ (n + 1) * B - B * A ^ (n + 1) = (n + 1 : ℝ) • (A ^ n * [A, B])`. -/
theorem pow_mul_sub_mul_pow_of_comm
    {A B : X →L[ℝ] X}
    (hComm : opBracket A (opBracket A B) = 0) :
    ∀ n : ℕ, A ^ (n + 1) * B - B * A ^ (n + 1) = ((n + 1 : ℕ) : ℝ) • (A ^ n * opBracket A B)
  | 0 => by
      simp [opBracket]
  | n + 1 => by
      have ih := pow_mul_sub_mul_pow_of_comm hComm n
      have hAC : A * opBracket A B = opBracket A B * A := sub_eq_zero.mp hComm
      have hAnC : A ^ (n + 1) * opBracket A B = opBracket A B * A ^ (n + 1) :=
        Commute.pow_left hAC (n + 1)
      have h1 : A ^ (n + 2) * B - B * A ^ (n + 2) =
          A * (A ^ (n + 1) * B - B * A ^ (n + 1)) + opBracket A B * A ^ (n + 1) := by
        simp only [opBracket, pow_succ', mul_sub, sub_mul, mul_assoc]
        abel
      rw [h1, ih, mul_smul_comm, ← mul_assoc, ← pow_succ', ← hAnC]
      push_cast
      simp only [add_smul, one_smul]

/-- For `C := [A, B]` commuting with `A`, `exp(t A) * B = (B + t • C) * exp(t A)`. -/
theorem exp_mul_eq_add_smul_mul_exp
    {A B : X →L[ℝ] X}
    (hComm : opBracket A (opBracket A B) = 0) (t : ℝ) :
    NormedSpace.exp (t • A) * B = (B + t • opBracket A B) * NormedSpace.exp (t • A) := by
  have hAC : A * opBracket A B = opBracket A B * A := sub_eq_zero.mp hComm
  have htC : (t • A) * opBracket A B = opBracket A B * (t • A) := by
    rw [smul_mul_assoc, mul_smul_comm, hAC]
  have hsum : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • (t • A) ^ n)) (NormedSpace.exp (t • A)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • A))
  have hL : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • (t • A) ^ n) * B)
      (NormedSpace.exp (t • A) * B) := hsum.mul_right B
  have hR1 : HasSum (fun n : ℕ => B * ((n.factorial : ℝ)⁻¹ • (t • A) ^ n))
      (B * NormedSpace.exp (t • A)) := hsum.mul_left B
  have hR2 : HasSum (fun n : ℕ => (t • opBracket A B) * ((n.factorial : ℝ)⁻¹ • (t • A) ^ n))
      ((t • opBracket A B) * NormedSpace.exp (t • A)) := hsum.mul_left (t • opBracket A B)
  -- Show (exp(t A) * B - B * exp(t A)) = (t • C) * exp(t A)
  have hSub : HasSum (fun n : ℕ =>
      ((n.factorial : ℝ)⁻¹ • (t • A) ^ n) * B - B * ((n.factorial : ℝ)⁻¹ • (t • A) ^ n))
      (NormedSpace.exp (t • A) * B - B * NormedSpace.exp (t • A)) := hL.sub hR1
  have hShift : HasSum (fun n : ℕ =>
      ((n + 1).factorial : ℝ)⁻¹ • ((t • A) ^ (n + 1) * B - B * (t • A) ^ (n + 1)))
      (NormedSpace.exp (t • A) * B - B * NormedSpace.exp (t • A)) := by
    rw [← hasSum_nat_add_iff' 1] at hSub
    simpa [smul_mul_assoc, mul_smul_comm, smul_sub] using hSub
  have hTerm : ∀ n : ℕ,
      ((n + 1).factorial : ℝ)⁻¹ • ((t • A) ^ (n + 1) * B - B * (t • A) ^ (n + 1)) =
      (t • opBracket A B) * ((n.factorial : ℝ)⁻¹ • (t • A) ^ n) := by
    intro n
    have hbr : opBracket (t • A) B = t • opBracket A B := by
      simp only [opBracket, smul_mul_assoc, mul_smul_comm, smul_sub]
    have hComm_t : opBracket (t • A) (opBracket (t • A) B) = 0 := by
      rw [hbr]
      have h1 : ∀ P Q : X →L[ℝ] X, opBracket (t • P) (t • Q) = (t * t) • opBracket P Q := by
        intro P Q
        simp only [opBracket, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
      rw [h1 A (opBracket A B), hComm, smul_zero]
    have hpow := pow_mul_sub_mul_pow_of_comm hComm_t n
    rw [hpow, hbr, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hcoeff : ((n.factorial : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ)⁻¹) * ((n + 1 : ℕ) : ℝ) =
        (n.factorial : ℝ)⁻¹ := by
      field_simp [hn1]
    rw [hcoeff]
    have hcomm_n : (t • A) ^ n * (t • opBracket A B) = (t • opBracket A B) * (t • A) ^ n := by
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      exact Commute.pow_left htC n
    rw [hcomm_n, mul_smul_comm]
  have hEq : NormedSpace.exp (t • A) * B - B * NormedSpace.exp (t • A) =
      (t • opBracket A B) * NormedSpace.exp (t • A) := by
    simp_rw [hTerm] at hShift
    exact hShift.unique hR2
  rw [add_mul]
  exact eq_add_of_sub_eq' hEq

/-- Conjugation formula: if `[A, [A, B]] = 0`, then
`exp(t A) * B * exp(-t A) = B + t • [A, B]` for all `t : ℝ`. -/
theorem exp_conj_eq_add_smul
    {A B : X →L[ℝ] X}
    (hComm : opBracket A (opBracket A B) = 0) (t : ℝ) :
    NormedSpace.exp (t • A) * B * NormedSpace.exp ((-t) • A) = B + t • opBracket A B := by
  rw [exp_mul_eq_add_smul_mul_exp hComm t, mul_assoc]
  have hinv : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    have hcomm_t : Commute (t • A) ((-t) • A) :=
      ((Commute.refl A).smul_left t).smul_right (-t)
    have hball : ∀ Z : X →L[ℝ] X, Z ∈ Metric.eball (0 : X →L[ℝ] X) (NormedSpace.expSeries ℝ (X →L[ℝ] X)).radius :=
      fun Z => (NormedSpace.expSeries_radius_eq_top ℝ (X →L[ℝ] X)).symm ▸ edist_lt_top Z 0
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm_t (hball _) (hball _),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  rw [hinv, mul_one]

/-- **Part II Theorem B1(1), 2-line core:** If `A ∈ Z(X)` (`exp(t A)` is an isometry for all `t`)
and `[A, [A, B]] = 0`, then `[A, B] = 0`. -/
theorem p15_commutator_zero_of_exp_iso
    {A B : X →L[ℝ] X}
    (hA : IsExpSkewHermitian A)
    (hComm : opBracket A (opBracket A B) = 0) :
    opBracket A B = 0 := by
  have hnorm_eq : ∀ t : ℝ, ‖B + t • opBracket A B‖ ≤ ‖B‖ := by
    intro t
    rw [← exp_conj_eq_add_smul hComm t]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x => ?_
    change ‖NormedSpace.exp (t • A) (B (NormedSpace.exp ((-t) • A) x))‖ ≤ ‖B‖ * ‖x‖
    rw [hA t, ← hA (-t) x]
    exact B.le_opNorm _
  by_contra hne
  have hCpos : 0 < ‖opBracket A B‖ := norm_pos_iff.mpr hne
  set t : ℝ := (2 * ‖B‖ + 1) / ‖opBracket A B‖ with ht_def
  have htpos : 0 < t := div_pos (by linarith [norm_nonneg B]) hCpos
  have htri : t * ‖opBracket A B‖ - ‖B‖ ≤ ‖B + t • opBracket A B‖ := by
    have h1 : ‖t • opBracket A B‖ ≤ ‖B + t • opBracket A B‖ + ‖-B‖ := by
      have := norm_add_le (B + t • opBracket A B) (-B)
      simpa using this
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt htpos), norm_neg] at h1
    linarith
  have hval : t * ‖opBracket A B‖ = 2 * ‖B‖ + 1 := div_mul_cancel₀ _ (ne_of_gt hCpos)
  linarith [hnorm_eq t]

omit [CompleteSpace X] in
/-- Helper: every element of `DerivedStep S` lies in `k` whenever `S ⊆ k` and `k` is a Lie
subalgebra. -/
theorem derivedStep_subset
    {k S : Set (X →L[ℝ] X)}
    (hk_zero : (0 : X →L[ℝ] X) ∈ k)
    (hk_add : ∀ A ∈ k, ∀ B ∈ k, A + B ∈ k)
    (hk_smul : ∀ (c : ℝ), ∀ A ∈ k, c • A ∈ k)
    (hk_lie : ∀ A ∈ k, ∀ B ∈ k, opBracket A B ∈ k)
    (hSk : S ⊆ k) :
    DerivedStep S ⊆ k := by
  intro x hx
  induction hx with
  | zero => exact hk_zero
  | bracket hA hB => exact hk_lie _ (hSk hA) _ (hSk hB)
  | add _ _ ih1 ih2 => exact hk_add _ ih1 _ ih2
  | smul c _ ih => exact hk_smul c _ ih

omit [CompleteSpace X] in
/-- Helper: `DerivedStep` preserves Lie subalgebra closure when `S` is a Lie subalgebra. -/
theorem derivedStep_iter_subset
    {k : Set (X →L[ℝ] X)}
    (hk_zero : (0 : X →L[ℝ] X) ∈ k)
    (hk_add : ∀ A ∈ k, ∀ B ∈ k, A + B ∈ k)
    (hk_smul : ∀ (c : ℝ), ∀ A ∈ k, c • A ∈ k)
    (hk_lie : ∀ A ∈ k, ∀ B ∈ k, opBracket A B ∈ k) :
    ∀ n : ℕ, (DerivedStep^[n]) k ⊆ k
  | 0 => Set.Subset.refl k
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact derivedStep_subset hk_zero hk_add hk_smul hk_lie
        (derivedStep_iter_subset hk_zero hk_add hk_smul hk_lie n)

omit [CompleteSpace X] in
/-- Helper: `DerivedStep S` is monotone in `S`. -/
theorem derivedStep_mono {S T : Set (X →L[ℝ] X)} (h : S ⊆ T) :
    DerivedStep S ⊆ DerivedStep T := by
  intro x hx
  induction hx with
  | zero => exact DerivedStep.zero
  | bracket hA hB => exact DerivedStep.bracket (h hA) (h hB)
  | add _ _ ih1 ih2 => exact DerivedStep.add ih1 ih2
  | smul c _ ih => exact DerivedStep.smul c ih

omit [CompleteSpace X] in
/-- Helper: if `S ⊆ k` and `[S, S] ⊆ S` (a Lie subalgebra), then `DerivedStep S ⊆ S`. -/
theorem derivedStep_lie_closed
    {S : Set (X →L[ℝ] X)}
    (h0 : (0 : X →L[ℝ] X) ∈ S)
    (hadd : ∀ A ∈ S, ∀ B ∈ S, A + B ∈ S)
    (hsmul : ∀ (c : ℝ), ∀ A ∈ S, c • A ∈ S)
    (hlie : ∀ A ∈ S, ∀ B ∈ S, opBracket A B ∈ S) :
    DerivedStep S ⊆ S :=
  derivedStep_subset h0 hadd hsmul hlie (Set.Subset.refl S)

omit [CompleteSpace X] in
/-- Helper: `(DerivedStep^[n]) k` is itself a Lie subalgebra for every `n : ℕ`. -/
theorem derivedStep_iter_isLie
    {k : Set (X →L[ℝ] X)}
    (hk_zero : (0 : X →L[ℝ] X) ∈ k)
    (hk_add : ∀ A ∈ k, ∀ B ∈ k, A + B ∈ k)
    (hk_smul : ∀ (c : ℝ), ∀ A ∈ k, c • A ∈ k)
    (hk_lie : ∀ A ∈ k, ∀ B ∈ k, opBracket A B ∈ k) :
    ∀ n : ℕ,
      (0 : X →L[ℝ] X) ∈ (DerivedStep^[n]) k ∧
      (∀ A ∈ (DerivedStep^[n]) k, ∀ B ∈ (DerivedStep^[n]) k, A + B ∈ (DerivedStep^[n]) k) ∧
      (∀ (c : ℝ), ∀ A ∈ (DerivedStep^[n]) k, c • A ∈ (DerivedStep^[n]) k) ∧
      (∀ A ∈ (DerivedStep^[n]) k, ∀ B ∈ (DerivedStep^[n]) k, opBracket A B ∈ (DerivedStep^[n]) k)
  | 0 => ⟨hk_zero, hk_add, hk_smul, hk_lie⟩
  | n + 1 => by
      obtain ⟨h0, hadd, hsmul, hlie⟩ := derivedStep_iter_isLie hk_zero hk_add hk_smul hk_lie n
      have hsub : DerivedStep ((DerivedStep^[n]) k) ⊆ (DerivedStep^[n]) k :=
        derivedStep_lie_closed h0 hadd hsmul hlie
      rw [Function.iterate_succ_apply']
      refine ⟨DerivedStep.zero, fun _ hA _ hB => DerivedStep.add hA hB,
              fun c _ hA => DerivedStep.smul c hA,
              fun _ hA _ hB => DerivedStep.bracket (hsub hA) (hsub hB)⟩

/-- One-step descent: if `DerivedStep (DerivedStep S) = {0}` for a Lie subalgebra `S ⊆ Z(X)`,
then `DerivedStep S = {0}` (i.e. `S` is abelian). -/
theorem solvable_step_descent
    {S : Set (X →L[ℝ] X)}
    (hS_skew : ∀ A ∈ S, IsExpSkewHermitian A)
    (hS_lie : ∀ A ∈ S, ∀ B ∈ S, opBracket A B ∈ S)
    (hS_zero : (0 : X →L[ℝ] X) ∈ S)
    (hS_add : ∀ A ∈ S, ∀ B ∈ S, A + B ∈ S)
    (hS_smul : ∀ (c : ℝ), ∀ A ∈ S, c • A ∈ S)
    (hStep2 : ∀ C ∈ DerivedStep (DerivedStep S), C = 0) :
    ∀ C ∈ DerivedStep S, C = 0 := by
  have hSub : DerivedStep S ⊆ S := derivedStep_lie_closed hS_zero hS_add hS_smul hS_lie
  -- First: every A ∈ DerivedStep S commutes with every B ∈ S
  have hCentral : ∀ A ∈ DerivedStep S, ∀ B ∈ S, opBracket A B = 0 := by
    intro A hA B hB
    have hAB_mem : opBracket A B ∈ DerivedStep S := DerivedStep.bracket (hSub hA) hB
    have hComm : opBracket A (opBracket A B) = 0 :=
      hStep2 _ (DerivedStep.bracket hA hAB_mem)
    exact p15_commutator_zero_of_exp_iso (hS_skew A (hSub hA)) hComm
  -- Second: every B₁, B₂ ∈ S commute
  have hAbelian : ∀ B₁ ∈ S, ∀ B₂ ∈ S, opBracket B₁ B₂ = 0 := by
    intro B₁ hB₁ B₂ hB₂
    have h12 : opBracket B₁ B₂ ∈ DerivedStep S := DerivedStep.bracket hB₁ hB₂
    have hComm : opBracket B₁ (opBracket B₁ B₂) = 0 := by
      have h0 := hCentral (opBracket B₁ B₂) h12 B₁ hB₁
      have hanti : opBracket B₁ (opBracket B₁ B₂) = -opBracket (opBracket B₁ B₂) B₁ := by
        simp [opBracket]
      rw [hanti, h0, neg_zero]
    exact p15_commutator_zero_of_exp_iso (hS_skew B₁ hB₁) hComm
  intro C hC
  induction hC with
  | zero => rfl
  | bracket hA hB => exact hAbelian _ hA _ hB
  | add _ _ ih1 ih2 => rw [ih1, ih2, add_zero]
  | smul c _ ih => rw [ih, smul_zero]

/-- **Part II Theorem B1(1) (Solvable Lie Subalgebra of `Z(X)` Is Abelian).** -/
theorem p15_solvable_lie_subalgebra_abelian
    (k : Set (X →L[ℝ] X))
    (hk_sub : ∀ A ∈ k, IsExpSkewHermitian A)
    (hk_zero : (0 : X →L[ℝ] X) ∈ k)
    (hk_add : ∀ A ∈ k, ∀ B ∈ k, A + B ∈ k)
    (hk_smul : ∀ (c : ℝ), ∀ A ∈ k, c • A ∈ k)
    (hk_lie : ∀ A ∈ k, ∀ B ∈ k, opBracket A B ∈ k)
    (m : ℕ)
    (hSolv : ∀ A ∈ (DerivedStep^[m]) k, A = 0) :
    ∀ A ∈ k, ∀ B ∈ k, opBracket A B = 0 := by
  have h1 : ∀ C ∈ DerivedStep k, C = 0 := by
    induction m with
    | zero =>
        intro C hC
        exact hSolv C (derivedStep_lie_closed hk_zero hk_add hk_smul hk_lie hC)
    | succ m ih =>
        cases m with
        | zero =>
            simpa using hSolv
        | succ n =>
            apply ih
            obtain ⟨h0, hadd, hsmul, hlie⟩ :=
              derivedStep_iter_isLie hk_zero hk_add hk_smul hk_lie n
            have hsub := derivedStep_iter_subset hk_zero hk_add hk_smul hk_lie n
            have hStep2 : ∀ C ∈ DerivedStep (DerivedStep ((DerivedStep^[n]) k)), C = 0 := by
              intro C hC
              apply hSolv C
              rwa [Function.iterate_succ_apply', Function.iterate_succ_apply']
            rw [Function.iterate_succ_apply']
            exact solvable_step_descent (fun A hA => hk_sub A (hsub hA)) hlie h0 hadd hsmul hStep2
  intro A hA B hB
  exact h1 _ (DerivedStep.bracket hA hB)

end SolvableAbelian

end MicrotransitiveBanachSpacesAreHilbert.Problem15

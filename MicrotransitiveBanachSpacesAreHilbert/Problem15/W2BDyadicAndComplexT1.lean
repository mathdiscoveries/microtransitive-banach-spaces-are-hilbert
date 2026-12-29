/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.W2BComplexAndClosure

/-!
# Sections B4(B) & B5: Dyadic Slice Reduction, Complete Complex Theorem T1, and Quaternionic Reduction

Complete pure-kernel formalization of:
* `su2_weight_eigvec_exists`: inside any nonzero Casimir eigenspace `casimirSubspace j₁ j₂ j₃ m`,
  every ladder weight `m - 2 s` (`0 ≤ s ≤ m`) has a nonzero complexified eigenvector.
* `dyadic_slice_of_su2_integer_spin`: shared dyadic slice tower (`k = Nat.log 2 jmax` steps)
  extracting an infinite-dimensional non-Euclidean `Λ_*`-LT closed subspace `Y_* ≤ Y` with
  `J_* ∈ invIdealNeg g_*` (`g_* = exp(π J_*)`) satisfying `(J_*|_{Y_*^-})² = -I`, while preserving
  any `J₃`-commuting isometric complex structure `J` and its `Λ₀`-UIT algebra `Z_ℂ`.
* `isIsometricToHilbert_of_complex_structure` (**Theorem B4 Part B**): every infinite-dimensional
  real `Λ`-LT space admitting an isometric complex structure `J ∈ Z(W)` commuting with a
  norm-closed `Λ₀`-UIT Lie subalgebra `g ⊆ Z(W)` is isometric to a Hilbert space.
* `exists_quaternionic_involution_of_nonEuclidean` (**Theorem B5**): given the thirteen
  auxiliary results, every infinite-dimensional non-Euclidean real `Λ`-LT Banach space
  (`Λ ≥ 1`) reduces to an infinite-dimensional non-Euclidean `Λ_*`-LT space
  `Y_*` with a nontrivial isometric involution `g_*` whose negative ideal contains three
  operators. Their doubled restrictions satisfy `q_a² = -I` and `q₁ q₂ = q₃` cyclically
  on `invNegSubspace g_*`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open Filter Topology Metric
open scoped InnerProductSpace InnerProduct

universe u

private theorem Hc.opC_neg {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) : Hc.opC (-T) = -Hc.opC T := by ext z <;> rfl

private theorem Hc.opC_sub {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S T : H →L[ℝ] H) : Hc.opC (S - T) = Hc.opC S - Hc.opC T := by ext z <;> rfl

private theorem Hc.opC_one {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Hc.opC (1 : H →L[ℝ] H) = 1 := by ext z <;> rfl

private theorem Hc.inner_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (z w : Hc H) :
    ⟪z, w⟫_ℂ = ⟨⟪z.re, w.re⟫_ℝ + ⟪z.im, w.im⟫_ℝ, ⟪z.re, w.im⟫_ℝ - ⟪z.im, w.re⟫_ℝ⟩ := rfl

private theorem exp_intertwine_clm
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ι : X →L[ℝ] Y) {T : X →L[ℝ] X} {S : Y →L[ℝ] Y}
    (hact : ∀ x : X, ι (T x) = S (ι x)) (x : X) :
    ι (NormedSpace.exp T x) = NormedSpace.exp S (ι x) := by
  have hpow : ∀ n : ℕ, ι ((T ^ n) x) = (S ^ n) (ι x) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hact, ih]
  have hHas1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T).map
    (ContinuousLinearMap.apply ℝ X x).toAddMonoidHom
    (ContinuousLinearMap.apply ℝ X x).continuous).map
    ι.toAddMonoidHom ι.continuous
  have hHas2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) S).map
    (ContinuousLinearMap.apply ℝ Y (ι x)).toAddMonoidHom
    (ContinuousLinearMap.apply ℝ Y (ι x)).continuous
  refine hHas1.unique (hHas2.congr_fun fun n => ?_)
  change ι (((n.factorial : ℝ)⁻¹ • (T ^ n)) x) = ((n.factorial : ℝ)⁻¹ • (S ^ n)) (ι x)
  rw [smul_apply, smul_apply, map_smul, hpow n]

private theorem isExpSkewHermitian_of_intertwine
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ι : X →ₗᵢ[ℝ] Y) {T : X →L[ℝ] X} {S : Y →L[ℝ] Y}
    (hS : IsExpSkewHermitian S) (hact : ∀ x : X, ι (T x) = S (ι x)) :
    IsExpSkewHermitian T := fun t x => by
  rw [← ι.norm_map, ← ι.norm_map]
  have h := exp_intertwine_clm ι.toContinuousLinearMap (T := t • T) (S := t • S)
    (fun y => by simp [hact]) x
  change ‖ι.toContinuousLinearMap (NormedSpace.exp (t • T) x)‖ = ‖ι x‖
  rw [h]; exact hS t (ι x)

private theorem expIso_intertwine_apply
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ι : X →L[ℝ] Y) {T : X →L[ℝ] X} {S : Y →L[ℝ] Y}
    (hT : IsExpSkewHermitian T) (hact : ∀ x : X, ι (T x) = S (ι x)) (x : X) :
    ι (expIso hT x) = NormedSpace.exp S (ι x) :=
  exp_intertwine_clm ι hact x

private theorem expIso_comm_of_comm
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {A B : X →L[ℝ] X} (hA : IsExpSkewHermitian A) (h : A * B = B * A) :
    (expIso hA : X →L[ℝ] X) * B = B * (expIso hA : X →L[ℝ] X) :=
  Commute.exp_left h

private theorem expIso_fix_of_zero
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T : X →L[ℝ] X} (hT : IsExpSkewHermitian T) {x : X} (hx : T x = 0) :
    expIso hT x = x := by
  have hpow : ∀ n : ℕ, (T ^ (n + 1)) x = 0 := fun n => by
    rw [pow_succ, mul_apply_eq_comp, hx, map_zero]
  have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T).map
    (ContinuousLinearMap.apply ℝ X x).toAddMonoidHom (ContinuousLinearMap.apply ℝ X x).continuous
  refine hsum.unique ((hasSum_ite_eq 0 x).congr_fun fun n => ?_)
  cases n with
  | zero => simp
  | succ n => simp [hpow n]

private theorem exp_pi_apply_of_intertwine_sq_neg_one
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (ι : X →L[ℝ] Y) {T : X →L[ℝ] X} {S : Y →L[ℝ] Y}
    (hT_sq : T * T = -1)
    (hact : ∀ x : X, ι ((Real.pi • T) x) = S (ι x)) (x : X) :
    NormedSpace.exp S (ι x) = -(ι x) := by
  rw [← exp_intertwine_clm ι hact x, exp_smul_eq_cos_add_sin hT_sq Real.pi, Real.cos_pi,
    Real.sin_pi]
  simp

private theorem isExpSkewHermitian_conj_equiv {A B : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (e : A ≃ₗᵢ[ℝ] B) {S : A →L[ℝ] A} (hS : IsExpSkewHermitian S) :
    IsExpSkewHermitian (e.toLinearIsometry.toContinuousLinearMap.comp
      (S.comp e.symm.toLinearIsometry.toContinuousLinearMap)) :=
  isExpSkewHermitian_of_intertwine e.symm.toLinearIsometry hS fun u => by
    change e.symm (e (S (e.symm u))) = S (e.symm u); rw [e.symm_apply_apply]

private theorem adjoint_mul_clm {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A B : H →L[ℝ] H) : (A * B)† = B† * A† :=
  ContinuousLinearMap.adjoint_comp A B

private theorem adjoint_exp_skew {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →L[ℝ] H} (hA : A† = -A) (t : ℝ) :
    (NormedSpace.exp (t • A))† = NormedSpace.exp ((-t) • A) := by
  have hsk : (t • A)† = (-t) • A := by rw [map_smul, hA, smul_neg, neg_smul]
  have hpow : ∀ n : ℕ, ((t • A) ^ n)† = ((-t) • A) ^ n := fun n => by
    induction n with
    | zero => exact ContinuousLinearMap.adjoint_one
    | succ n ih =>
      rw [pow_succ', pow_succ, adjoint_mul_clm, hsk, ih]
  have hsum1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).map
    (ContinuousLinearMap.adjoint : (H →L[ℝ] H) ≃ₗᵢ⋆[ℝ] (H →L[ℝ] H)).toLinearEquiv.toAddEquiv.toAddMonoidHom
    (ContinuousLinearMap.adjoint : (H →L[ℝ] H) ≃ₗᵢ⋆[ℝ] (H →L[ℝ] H)).continuous
  have hsum2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-t) • A)
  exact (hsum1.congr_fun fun n => by
    change (n.factorial : ℝ)⁻¹ • ((-t) • A) ^ n = ((n.factorial : ℝ)⁻¹ • (t • A) ^ n)†
    rw [map_smul, hpow n]).unique hsum2

private theorem isNormClosedLieSubalgebra_commutant
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (J : X →L[ℝ] X) (hLumer : LumerSkewHermitian.{u}) :
    IsNormClosedLieSubalgebra {T : X →L[ℝ] X | IsExpSkewHermitian T ∧ opBracket T J = 0} := by
  have hZ := isNormClosedLieSubalgebra_ZSet (E := X) hLumer
  have hcl : IsClosed {T : X →L[ℝ] X | opBracket T J = 0} := by
    have hc1 : Continuous (fun T : X →L[ℝ] X => T.comp J) :=
      ((ContinuousLinearMap.compL ℝ X X X).flip J).continuous
    have hc2 : Continuous (fun T : X →L[ℝ] X => J.comp T) :=
      (ContinuousLinearMap.compL ℝ X X X J).continuous
    exact isClosed_eq (hc1.sub hc2) continuous_const
  refine ⟨hZ.1.inter hcl, ⟨hZ.2.1, by simp [opBracket]⟩,
    fun A hA B hB => ⟨hZ.2.2.1 A hA.1 B hB.1, by
      apply sub_eq_zero.2; rw [add_mul, mul_add, sub_eq_zero.1 hA.2, sub_eq_zero.1 hB.2]⟩,
    fun r A hA => ⟨hZ.2.2.2.1 r A hA.1, by
      apply sub_eq_zero.2; rw [smul_mul_assoc, mul_smul_comm, sub_eq_zero.1 hA.2]⟩,
    fun A hA B hB => ⟨hZ.2.2.2.2 A hA.1 B hB.1, by
      have hAJ := sub_eq_zero.1 hA.2; have hBJ := sub_eq_zero.1 hB.2
      apply sub_eq_zero.2
      calc (A * B - B * A) * J = A * (B * J) - B * (A * J) := by rw [sub_mul, mul_assoc, mul_assoc]
        _ = A * (J * B) - B * (J * A) := by rw [hBJ, hAJ]
        _ = (A * J) * B - (B * J) * A := by rw [← mul_assoc, ← mul_assoc]
        _ = J * (A * B - B * A) := by rw [hAJ, hBJ, mul_sub, mul_assoc, mul_assoc]⟩⟩

private theorem bracket_smul_eq_zero_of_isExpSkewHermitian
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S J : X →L[ℝ] X} (hS : IsExpSkewHermitian S) (hJ_ne0 : J ≠ 0)
    {lam : ℝ} (hbr : opBracket S J = lam • J) : lam = 0 := by
  let φ : ℝ → X →L[ℝ] X := fun t =>
    NormedSpace.exp (t • S) * J * NormedSpace.exp ((-t) • S)
  have hφ_eq : ∀ t : ℝ, φ t = Real.exp (lam * t) • J := by
    intro t
    let ψ : ℝ → X →L[ℝ] X := fun s => Real.exp (-(lam * s)) • φ s
    have hderiv : ∀ s : ℝ, HasDerivAt ψ 0 s := fun s => by
      have hφ_d : HasDerivAt φ (lam • φ s) s := by
        have h1 : HasDerivAt (fun r => NormedSpace.exp (r • S)) (S * NormedSpace.exp (s • S)) s := by
          have h0 := hasDerivAt_exp_smul_zero S
          have hshift : (fun r : ℝ => NormedSpace.exp (r • S)) =
              fun r => NormedSpace.exp ((r - s) • S) * NormedSpace.exp (s • S) := by
            funext r
            rw [← exp_add_of_commute_clm ((Commute.refl S).smul_left (r - s) |>.smul_right s),
              ← add_smul, sub_add_cancel]
          rw [hshift]
          have hc : HasDerivAt (fun r : ℝ => NormedSpace.exp ((r - s) • S)) ((1 : ℝ) • S) s :=
            h0.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
          rw [one_smul] at hc
          exact hc.mul_const (NormedSpace.exp (s • S))
        have h2 : HasDerivAt (fun r => NormedSpace.exp ((-r) • S))
            (-(NormedSpace.exp ((-s) • S) * S)) s := by
          have h0 := hasDerivAt_exp_smul_zero (-S)
          have hshift : (fun r : ℝ => NormedSpace.exp ((-r) • S)) =
              fun r => NormedSpace.exp ((-s) • S) * NormedSpace.exp ((r - s) • (-S)) := by
            funext r
            rw [← exp_add_of_commute_clm (by
              rw [smul_neg, ← neg_smul]
              exact ((Commute.refl S).smul_left (-s)).smul_right (-(r - s)))]
            congr 1; simp only [smul_neg, ← neg_smul, ← add_smul]; congr 1; ring
          rw [hshift]
          have hc : HasDerivAt (fun r : ℝ => NormedSpace.exp ((r - s) • (-S))) ((1 : ℝ) • (-S)) s :=
            h0.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
          rw [one_smul] at hc
          simpa [mul_neg] using hc.const_mul (NormedSpace.exp ((-s) • S))
        have hprod := (h1.mul_const J).mul h2
        convert hprod using 1
        have hcalc : S * NormedSpace.exp (s • S) * J * NormedSpace.exp ((-s) • S) +
            NormedSpace.exp (s • S) * J * -(NormedSpace.exp ((-s) • S) * S) =
            NormedSpace.exp (s • S) * (opBracket S J) * NormedSpace.exp ((-s) • S) := by
          have hc1 : S * NormedSpace.exp (s • S) = NormedSpace.exp (s • S) * S :=
            Commute.exp_right (Commute.refl S |>.smul_right s)
          have hc2 : NormedSpace.exp ((-s) • S) * S = S * NormedSpace.exp ((-s) • S) :=
            Commute.exp_left (Commute.refl S |>.smul_left (-s))
          rw [hc1, hc2, mul_neg, ← sub_eq_add_neg]
          simp only [opBracket, mul_sub, sub_mul, mul_assoc]
        rw [hcalc, hbr, mul_smul_comm, smul_mul_assoc]
      have hexp_d : HasDerivAt (fun r => Real.exp (-(lam * r))) (-lam * Real.exp (-(lam * s))) s := by
        have h1 : HasDerivAt (fun r => Real.exp (-(lam * r))) (Real.exp (-(lam * s)) * -(lam * 1)) s :=
          (((hasDerivAt_id s).const_mul lam).neg).exp
        have hder : Real.exp (-(lam * s)) * -(lam * 1) = -lam * Real.exp (-(lam * s)) := by ring
        rw [hder] at h1
        exact h1
      have hp := hexp_d.smul hφ_d
      convert hp using 1
      rw [smul_smul, ← add_smul]
      have : Real.exp (-(lam * s)) * lam + (-lam * Real.exp (-(lam * s))) = 0 := by ring
      rw [this, zero_smul]
    have hconst := is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t 0
    have hψ0 : ψ 0 = J := by simp [ψ, φ]
    rw [hψ0] at hconst
    have h1 := congrArg (fun T => Real.exp (lam * t) • T) hconst
    simp only [ψ, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at h1
    exact h1
  have hnorm_eq : ∀ t : ℝ, ‖φ t‖ = ‖J‖ := fun t => by
    let U := expIso (isExpSkewHermitian_smul t hS)
    have hUsymm : (U.symm : X →L[ℝ] X) = NormedSpace.exp ((-t) • S) := by
      ext y; apply U.injective
      change U (U.symm y) = (NormedSpace.exp (t • S) * NormedSpace.exp ((-t) • S)) y
      rw [U.apply_symm_apply, ← exp_add_of_commute_clm ((Commute.refl S).smul_left _ |>.smul_right _),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
    have hφ_U : φ t = (U : X →L[ℝ] X) * J * (U.symm : X →L[ℝ] X) := by
      rw [hUsymm]; rfl
    rw [hφ_U]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg J) fun y => ?_
      change ‖U (J (U.symm y))‖ ≤ ‖J‖ * ‖y‖
      rw [U.norm_map]; exact (J.le_opNorm _).trans (by rw [U.symm.norm_map])
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
      have h1 : J y = U.symm ((U : X →L[ℝ] X) (J (U.symm (U y)))) := by
        change J y = U.symm (U (J (U.symm (U y))))
        rw [U.symm_apply_apply, U.symm_apply_apply]
      rw [h1, U.symm.norm_map]
      exact (((U : X →L[ℝ] X) * J * (U.symm : X →L[ℝ] X)).le_opNorm
        (U y)).trans (by rw [U.norm_map])
  have h1 := hnorm_eq 1
  rw [hφ_eq 1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_one] at h1
  have hJpos : 0 < ‖J‖ := norm_pos_iff.2 hJ_ne0
  have hexp1 : Real.exp lam = 1 := by nlinarith
  exact (Real.exp_eq_one_iff lam).1 hexp1

private theorem hermitian_proj_of_comm_sq_neg_one
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J K : E →L[ℝ] E} (hJ_sq : J * J = -1) (hK_sq : K * K = -1)
    (hJK : J * K = K * J) (hne1 : J * K ≠ 1) (hne_neg : J * K ≠ -1) :
    let Ppos : E →L[ℝ] E := (1 / 2 : ℝ) • ((1 : E →L[ℝ] E) + J * K)
    Ppos * Ppos = Ppos ∧ Ppos ≠ 0 ∧ Ppos ≠ 1 ∧ opBracket Ppos J = 0 ∧
      J * Ppos = (1 / 2 : ℝ) • (J - K) := by
  intro Ppos
  have hJK_sq : (J * K) * (J * K) = 1 := by
    calc (J * K) * (J * K) = J * (K * J) * K := by simp [mul_assoc]
      _ = (J * J) * (K * K) := by rw [← hJK]; simp [mul_assoc]
      _ = (-1) * (-1) := by rw [hJ_sq, hK_sq]
      _ = 1 := by rw [neg_mul_neg, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [Ppos]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hJK_sq]
    have h2 : (1 + J * K + (J * K + 1) : E →L[ℝ] E) = (2 : ℝ) • (1 + J * K) := by
      rw [two_smul]; abel
    rw [h2, smul_smul]; norm_num
  · intro h0; apply hne_neg
    have h1 : (1 : E →L[ℝ] E) + J * K = 0 := (smul_eq_zero.1 h0).resolve_left (by norm_num)
    exact eq_neg_of_add_eq_zero_right h1
  · intro h1; apply hne1
    have h2 := congrArg (fun X => (2 : ℝ) • X) h1
    dsimp [Ppos] at h2
    rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, two_smul] at h2
    exact add_left_cancel h2
  · apply sub_eq_zero.2; dsimp [Ppos]
    rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, mul_assoc,
      ← hJK, ← mul_assoc]
  · dsimp [Ppos]
    rw [mul_smul_comm, mul_add, mul_one, ← mul_assoc, hJ_sq, neg_mul, one_mul, sub_eq_add_neg]

set_option maxHeartbeats 800000 in
private theorem su2_weight_eigvec_of_complex
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    (A₁ A₂ A₃ : W →L[ℂ] W)
    (hA₁ : A₁† = A₁) (hA₂ : A₂† = A₂) (hA₃ : A₃† = A₃)
    (hbr₁₂ : A₁ * A₂ - A₂ * A₁ = ((2 : ℂ) * Complex.I) • A₃)
    (hbr₂₃ : A₂ * A₃ - A₃ * A₂ = ((2 : ℂ) * Complex.I) • A₁)
    (hbr₃₁ : A₃ * A₁ - A₁ * A₃ = ((2 : ℂ) * Complex.I) • A₂)
    (m : ℕ) (hCas : A₁ * A₁ + A₂ * A₂ + A₃ * A₃ = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : W →L[ℂ] W))
    (z₀ : W) (hz₀_ne : z₀ ≠ 0) (s : ℕ) (hs : s ≤ m) :
    ∃ z : W, z ≠ 0 ∧ A₃ z = ((((m : ℝ) - 2 * (s : ℝ)) : ℝ) : ℂ) • z := by
  obtain ⟨Q, _, hQsum, hQeig⟩ := su2_weight_decomp_of_casimir hSpec A₁ A₂ A₃ hA₁ hA₂ hA₃
    hbr₁₂ hbr₂₃ hbr₃₁ m hCas
  let Ep : W →L[ℂ] W := A₁ + Complex.I • A₂
  let Em : W →L[ℂ] W := A₁ - Complex.I • A₂
  have hI2 : Complex.I * (2 * Complex.I) = -(2 : ℂ) := by
    linear_combination 2 * Complex.I_mul_I
  have hA3_Ep : A₃ * Ep - Ep * A₃ = (2 : ℂ) • Ep := by
    have h1 : A₃ * A₂ - A₂ * A₃ = -(((2 : ℂ) * Complex.I) • A₁) := by rw [← hbr₂₃]; abel
    calc A₃ * (A₁ + Complex.I • A₂) - (A₁ + Complex.I • A₂) * A₃
        = (A₃ * A₁ - A₁ * A₃) + Complex.I • (A₃ * A₂ - A₂ * A₃) := by
            rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
      _ = ((2 : ℂ) * Complex.I) • A₂ + Complex.I • (-(((2 : ℂ) * Complex.I) • A₁)) := by rw [hbr₃₁, h1]
      _ = (2 : ℂ) • (A₁ + Complex.I • A₂) := by
            rw [smul_neg, smul_smul, hI2, neg_smul, neg_neg, smul_add, smul_smul, add_comm]
  have hA3_Em : A₃ * Em - Em * A₃ = (-(2 : ℂ)) • Em := by
    have h1 : A₃ * A₂ - A₂ * A₃ = -(((2 : ℂ) * Complex.I) • A₁) := by rw [← hbr₂₃]; abel
    calc A₃ * (A₁ - Complex.I • A₂) - (A₁ - Complex.I • A₂) * A₃
        = (A₃ * A₁ - A₁ * A₃) - Complex.I • (A₃ * A₂ - A₂ * A₃) := by
            rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
      _ = ((2 : ℂ) * Complex.I) • A₂ - Complex.I • (-(((2 : ℂ) * Complex.I) • A₁)) := by rw [hbr₃₁, h1]
      _ = (-(2 : ℂ)) • (A₁ - Complex.I • A₂) := by
            rw [smul_neg, sub_neg_eq_add, smul_smul, hI2, smul_sub, smul_smul]
            simp only [neg_mul, neg_smul, sub_neg_eq_add]; abel
  have hEmEp : Em * Ep = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : W →L[ℂ] W) - A₃ * A₃ - (2 : ℂ) • A₃ := by
    have hcalc : Em * Ep = A₁ * A₁ + A₂ * A₂ + Complex.I • (A₁ * A₂ - A₂ * A₁) := by
      calc (A₁ - Complex.I • A₂) * (A₁ + Complex.I • A₂)
          = A₁ * A₁ + Complex.I • (A₁ * A₂) - Complex.I • (A₂ * A₁) - (Complex.I * Complex.I) • (A₂ * A₂) := by
              rw [sub_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul]; abel
        _ = A₁ * A₁ + A₂ * A₂ + Complex.I • (A₁ * A₂ - A₂ * A₁) := by
              rw [Complex.I_mul_I, neg_smul, one_smul, sub_neg_eq_add, smul_sub]; abel
    rw [hcalc, hbr₁₂, smul_smul, hI2, neg_smul, eq_sub_of_add_eq hCas]; abel
  have hEpEm : Ep * Em = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : W →L[ℂ] W) - A₃ * A₃ + (2 : ℂ) • A₃ := by
    have hcalc : Ep * Em = A₁ * A₁ + A₂ * A₂ - Complex.I • (A₁ * A₂ - A₂ * A₁) := by
      calc (A₁ + Complex.I • A₂) * (A₁ - Complex.I • A₂)
          = A₁ * A₁ - Complex.I • (A₁ * A₂) + Complex.I • (A₂ * A₁) - (Complex.I * Complex.I) • (A₂ * A₂) := by
              rw [add_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul]; abel
        _ = A₁ * A₁ + A₂ * A₂ - Complex.I • (A₁ * A₂ - A₂ * A₁) := by
              rw [Complex.I_mul_I, neg_smul, one_smul, sub_neg_eq_add, smul_sub]; abel
    rw [hcalc, hbr₁₂, smul_smul, hI2, neg_smul, sub_neg_eq_add, eq_sub_of_add_eq hCas]
  have hex_r : ∃ r : Fin (m + 1), Q r z₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hz₀_ne
    have h1 := DFunLike.congr_fun hQsum z₀
    simp only [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self,
      hall, Finset.sum_const_zero] at h1
    exact h1.symm
  obtain ⟨r₀, hr₀_ne⟩ := hex_r
  have hup : ∀ d : ℕ, d ≤ r₀.1 → ∃ z : W, z ≠ 0 ∧
      A₃ z = ((((m : ℝ) - 2 * ((r₀.1 - d : ℕ) : ℝ)) : ℝ) : ℂ) • z := by
    intro d hd
    induction d with
    | zero => exact ⟨Q r₀ z₀, hr₀_ne, by simpa using hQeig r₀ z₀⟩
    | succ d ih =>
      obtain ⟨z, hz_ne, hz_eig⟩ := ih (by omega)
      refine ⟨Ep z, ?_, ?_⟩
      · intro h0
        have h1 : ⟪Em (Ep z), z⟫_ℂ = 0 := by rw [h0, map_zero, inner_zero_left]
        have hcalc : (Em * Ep) z =
            (((((m : ℝ) * ((m : ℝ) + 2)) - (((m : ℝ) - 2 * ((r₀.1 - d : ℕ) : ℝ)) ^ 2 +
              2 * ((m : ℝ) - 2 * ((r₀.1 - d : ℕ) : ℝ)))) : ℝ) : ℂ) • z := by
          rw [hEmEp]
          simp only [sub_apply, smul_apply,
            one_apply_eq_self, mul_apply_eq_comp, hz_eig, map_smul,
            smul_smul, ← sub_smul]
          congr 1; push_cast; ring
        have hinner : ⟪Em (Ep z), z⟫_ℂ =
            (((((m : ℝ) * ((m : ℝ) + 2)) - (((m : ℝ) - 2 * ((r₀.1 - d : ℕ) : ℝ)) ^ 2 +
              2 * ((m : ℝ) - 2 * ((r₀.1 - d : ℕ) : ℝ)))) : ℝ) : ℂ) * (‖z‖ ^ 2 : ℂ) := by
          change ⟪(Em * Ep) z, z⟫_ℂ = _
          rw [hcalc, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]; rfl
        rw [h1] at hinner
        have hfac_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 2) -
            (((m : ℝ) - 2 * ((r₀.1 - d : ℕ) : ℝ)) ^ 2 + 2 * ((m : ℝ) - 2 * ((r₀.1 - d : ℕ) : ℝ))) := by
          have hr_ge : (1 : ℝ) ≤ ((r₀.1 - d : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r₀.1 - d by omega)
          have hr_le : ((r₀.1 - d : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show r₀.1 - d ≤ m by omega)
          nlinarith
        have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hz_ne)
        have hre := congrArg Complex.re hinner
        simp only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at hre
        have hnorm_re : ((‖z‖ ^ 2 : ℂ)).re = ‖z‖ ^ 2 := by norm_cast
        rw [hnorm_re] at hre
        nlinarith
      · have hcomm := DFunLike.congr_fun hA3_Ep z
        simp only [sub_apply, mul_apply_eq_comp,
          smul_apply, hz_eig, map_smul] at hcomm
        have hA3_val : A₃ (Ep z) =
            ((((m : ℝ) - 2 * ((r₀.1 - d : ℕ) : ℝ)) : ℝ) : ℂ) • Ep z + (2 : ℂ) • Ep z :=
          eq_add_of_sub_eq' hcomm
        rw [hA3_val, ← add_smul]
        congr 1
        have hsub : ((r₀.1 - (d + 1) : ℕ) : ℝ) = ((r₀.1 - d : ℕ) : ℝ) - 1 := by
          have h1 : r₀.1 - d = (r₀.1 - (d + 1)) + 1 := by omega
          have h2 : ((r₀.1 - d : ℕ) : ℝ) = ((r₀.1 - (d + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast h1
          linarith
        rw [hsub]; push_cast; ring
  obtain ⟨z_top, hz_top_ne, hz_top_eig⟩ := hup r₀.1 le_rfl
  rw [Nat.sub_self, Nat.cast_zero, mul_zero, sub_zero] at hz_top_eig
  have hdown : ∀ t : ℕ, t ≤ m → ∃ z : W, z ≠ 0 ∧
      A₃ z = ((((m : ℝ) - 2 * (t : ℝ)) : ℝ) : ℂ) • z := by
    intro t ht
    induction t with
    | zero => exact ⟨z_top, hz_top_ne, by simpa using hz_top_eig⟩
    | succ t ih =>
      obtain ⟨z, hz_ne, hz_eig⟩ := ih (by omega)
      refine ⟨Em z, ?_, ?_⟩
      · intro h0
        have h1 : ⟪Ep (Em z), z⟫_ℂ = 0 := by rw [h0, map_zero, inner_zero_left]
        have hcalc : (Ep * Em) z =
            (((((m : ℝ) * ((m : ℝ) + 2)) - (((m : ℝ) - 2 * (t : ℝ)) ^ 2 -
              2 * ((m : ℝ) - 2 * (t : ℝ)))) : ℝ) : ℂ) • z := by
          rw [hEpEm]
          simp only [add_apply, sub_apply,
            smul_apply, one_apply_eq_self,
            mul_apply_eq_comp, hz_eig, map_smul, smul_smul, ← sub_smul, ← add_smul]
          congr 1; push_cast; ring
        have hinner : ⟪Ep (Em z), z⟫_ℂ =
            (((((m : ℝ) * ((m : ℝ) + 2)) - (((m : ℝ) - 2 * (t : ℝ)) ^ 2 -
              2 * ((m : ℝ) - 2 * (t : ℝ)))) : ℝ) : ℂ) * (‖z‖ ^ 2 : ℂ) := by
          change ⟪(Ep * Em) z, z⟫_ℂ = _
          rw [hcalc, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]; rfl
        rw [h1] at hinner
        have hfac_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 2) -
            (((m : ℝ) - 2 * (t : ℝ)) ^ 2 - 2 * ((m : ℝ) - 2 * (t : ℝ))) := by
          have ht_le : (t : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast ht
          have ht_ge : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
          nlinarith
        have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hz_ne)
        have hre := congrArg Complex.re hinner
        simp only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at hre
        have hnorm_re : ((‖z‖ ^ 2 : ℂ)).re = ‖z‖ ^ 2 := by norm_cast
        rw [hnorm_re] at hre
        nlinarith
      · have hcomm := DFunLike.congr_fun hA3_Em z
        simp only [sub_apply, mul_apply_eq_comp,
          smul_apply, hz_eig, map_smul] at hcomm
        have hA3_val : A₃ (Em z) =
            ((((m : ℝ) - 2 * (t : ℝ)) : ℝ) : ℂ) • Em z + (-(2 : ℂ)) • Em z :=
          eq_add_of_sub_eq' hcomm
        rw [hA3_val, ← add_smul]
        congr 1; push_cast; ring
  exact hdown s hs

/-! ## Section 1: Ladder Weight Eigenvector Existence on Casimir Subspaces -/

section SU2WeightWalk

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Inside any nonzero Casimir eigenspace `casimirSubspace j₁ j₂ j₃ m`, every weight `m - 2 s`
(`0 ≤ s ≤ m`) is attained by a nonzero eigenvector of `A₃ = i • Hc.opC j₃` whose real and
imaginary parts lie in `casimirSubspace j₁ j₂ j₃ m`. -/
theorem su2_weight_eigvec_exists
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    {j₁ j₂ j₃ : H →L[ℝ] H} (htrip : IsSU2Triple j₁ j₂ j₃)
    {m : ℕ} (hne : casimirSubspace j₁ j₂ j₃ m ≠ ⊥)
    (s : ℕ) (hs : s ≤ m) :
    ∃ w : Hc H, w ≠ 0 ∧
      w.re ∈ casimirSubspace j₁ j₂ j₃ m ∧ w.im ∈ casimirSubspace j₁ j₂ j₃ m ∧
      (Complex.I • Hc.opC j₃) w = (((m : ℝ) - 2 * (s : ℝ) : ℝ) : ℂ) • w := by
  let Wc : Submodule ℂ (Hc H) :=
    LinearMap.ker ((Hc.opC (su2Casimir j₁ j₂ j₃) -
      (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc H →L[ℂ] Hc H) : Hc H →L[ℂ] Hc H) :
      Hc H →ₗ[ℂ] Hc H)
  have : CompleteSpace Wc := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
  have hmem_Wc : ∀ w : Hc H, w ∈ Wc ↔
      w.re ∈ casimirSubspace j₁ j₂ j₃ m ∧ w.im ∈ casimirSubspace j₁ j₂ j₃ m := fun w => by
    change Hc.opC (su2Casimir j₁ j₂ j₃) w - (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • w = 0 ↔ _
    constructor
    · intro h
      have hre := congrArg Hc.re h
      have him := congrArg Hc.im h
      simp only [Hc.sub_re, Hc.sub_im, Hc.zero_re, Hc.zero_im, Hc.smul_def, Complex.ofReal_re,
        Complex.ofReal_im, zero_smul, sub_zero, zero_add] at hre him
      exact ⟨hre, him⟩
    · rintro ⟨hre, him⟩
      apply Hc.ext
      · simp only [Hc.sub_re, Hc.zero_re, Hc.smul_def, Complex.ofReal_re, Complex.ofReal_im,
          zero_smul, sub_zero]
        exact hre
      · simp only [Hc.sub_im, Hc.zero_im, Hc.smul_def, Complex.ofReal_re, Complex.ofReal_im,
          zero_smul, zero_add]
        exact him
  have hinv : ∀ op : H →L[ℝ] H, su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃ →
      ∀ z : Wc, (Complex.I • Hc.opC op) z.1 ∈ Wc := by
    intro op hop z
    change Hc.opC (su2Casimir j₁ j₂ j₃) ((Complex.I • Hc.opC op) z.1) -
      (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • ((Complex.I • Hc.opC op) z.1) = 0
    have hcommC : Hc.opC (su2Casimir j₁ j₂ j₃) * Hc.opC op = Hc.opC op * Hc.opC (su2Casimir j₁ j₂ j₃) := by
      rw [← Hc.opC_mul, ← Hc.opC_mul, hop]
    have hz : Hc.opC (su2Casimir j₁ j₂ j₃) z.1 = (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • z.1 :=
      sub_eq_zero.1 z.2
    rw [smul_apply, map_smul]
    change Complex.I • ((Hc.opC (su2Casimir j₁ j₂ j₃) * Hc.opC op) z.1) - _ = 0
    rw [hcommC, mul_apply_eq_comp, hz, map_smul, smul_comm, sub_self]
  let mkA (op : H →L[ℝ] H) (hop : su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃) : Wc →L[ℂ] Wc :=
    ((Complex.I • Hc.opC op).comp Wc.subtypeL).codRestrict Wc (hinv op hop)
  let A₁ := mkA j₁ htrip.casimir_comm₁
  let A₂ := mkA j₂ htrip.casimir_comm₂
  let A₃ := mkA j₃ htrip.casimir_comm₃
  have hA_adj : ∀ (op : H →L[ℝ] H) (hops : op† = -op)
      (hcomm : su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃),
      (mkA op hcomm)† = mkA op hcomm := by
    intro op hops hcomm
    apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x.1, (Complex.I • Hc.opC op) y.1⟫_ℂ = ⟪(Complex.I • Hc.opC op) x.1, y.1⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left]
    have hadj : (Complex.I • Hc.opC op)† = Complex.I • Hc.opC op := by
      rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I, Hc.opC_adjoint,
        hops, Hc.opC_neg, neg_smul, smul_neg, neg_neg]
    rw [hadj]
  have hbr : ∀ (a b c : H →L[ℝ] H) (ha hb hc),
      a * b - b * a = (2 : ℝ) • c →
      mkA a ha * mkA b hb - mkA b hb * mkA a ha = ((2 : ℂ) * Complex.I) • mkA c hc := by
    intro a b c ha hb hc hab
    apply ContinuousLinearMap.ext; intro z; apply Subtype.ext
    change (Complex.I • Hc.opC a) ((Complex.I • Hc.opC b) z.1) -
      (Complex.I • Hc.opC b) ((Complex.I • Hc.opC a) z.1) = ((2 : ℂ) * Complex.I) • (Complex.I • Hc.opC c) z.1
    simp only [smul_apply, map_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    have hmul : Hc.opC a (Hc.opC b z.1) - Hc.opC b (Hc.opC a z.1) = (2 : ℂ) • Hc.opC c z.1 := by
      change (Hc.opC a * Hc.opC b - Hc.opC b * Hc.opC a) z.1 = _
      rw [← Hc.opC_mul, ← Hc.opC_mul, ← Hc.opC_sub, hab, Hc.opC_smul]; rfl
    have h1 : -(Hc.opC a (Hc.opC b z.1)) - -(Hc.opC b (Hc.opC a z.1)) =
        -(Hc.opC a (Hc.opC b z.1) - Hc.opC b (Hc.opC a z.1)) := by abel
    rw [h1, hmul]
    have hc2 : ((2 : ℂ) * Complex.I) * Complex.I = -(2 : ℂ) := by
      calc ((2 : ℂ) * Complex.I) * Complex.I = 2 * (Complex.I * Complex.I) := by ring
        _ = -2 := by rw [Complex.I_mul_I]; ring
    rw [hc2, neg_smul]
  have hCasWc : A₁ * A₁ + A₂ * A₂ + A₃ * A₃ =
      (((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) • (1 : Wc →L[ℂ] Wc) := by
    have hfull : (Complex.I • Hc.opC j₁) * (Complex.I • Hc.opC j₁) +
        (Complex.I • Hc.opC j₂) * (Complex.I • Hc.opC j₂) +
        (Complex.I • Hc.opC j₃) * (Complex.I • Hc.opC j₃) = Hc.opC (su2Casimir j₁ j₂ j₃) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
      rw [← Hc.opC_mul, ← Hc.opC_mul, ← Hc.opC_mul]
      apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [su2Casimir, Hc.opC] <;> abel
    apply ContinuousLinearMap.ext; intro z; apply Subtype.ext
    exact (DFunLike.congr_fun hfull z.1).trans (sub_eq_zero.1 z.2)
  have hA₁ := hA_adj j₁ htrip.skew₁ htrip.casimir_comm₁
  have hA₂ := hA_adj j₂ htrip.skew₂ htrip.casimir_comm₂
  have hA₃ := hA_adj j₃ htrip.skew₃ htrip.casimir_comm₃
  have hbr₁₂ := hbr j₁ j₂ j₃ htrip.casimir_comm₁ htrip.casimir_comm₂ htrip.casimir_comm₃ htrip.br₁₂
  have hbr₂₃ := hbr j₂ j₃ j₁ htrip.casimir_comm₂ htrip.casimir_comm₃ htrip.casimir_comm₁ htrip.br₂₃
  have hbr₃₁ := hbr j₃ j₁ j₂ htrip.casimir_comm₃ htrip.casimir_comm₁ htrip.casimir_comm₂ htrip.br₃₁
  rw [Submodule.ne_bot_iff] at hne
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hne
  let z₀ : Wc := ⟨⟨v₀, 0⟩, (hmem_Wc ⟨v₀, 0⟩).2 ⟨hv₀_mem, Submodule.zero_mem _⟩⟩
  have hz₀_ne : z₀ ≠ 0 := fun h => hv₀_ne (congrArg (fun q : Wc => q.1.re) h)
  obtain ⟨z, hz_ne, hz_eig⟩ :=
    su2_weight_eigvec_of_complex hSpec A₁ A₂ A₃ hA₁ hA₂ hA₃ hbr₁₂ hbr₂₃ hbr₃₁ m hCasWc z₀ hz₀_ne s hs
  refine ⟨z.1, fun h0 => hz_ne (Subtype.ext h0), ((hmem_Wc z.1).1 z.2).1, ((hmem_Wc z.1).1 z.2).2,
    congrArg Subtype.val hz_eig⟩

/-- Real eigenvector corollary on an even Casimir subspace `casimirSubspace j₁ j₂ j₃ (2 * r)`:
for every `0 ≤ n ≤ r`, there exists a nonzero real vector `v ∈ casimirSubspace j₁ j₂ j₃ (2 * r)`
on which `exp(t • j₃)` acts as `+1` whenever `t * (2 * n)` is an even multiple of `π`, and as `-1`
whenever `t * (2 * n)` is an odd multiple of `π`. -/
theorem su2_even_weight_real_exp
    (hSpec : SpectralProjectionSelfAdjoint.{u})
    {j₁ j₂ j₃ : H →L[ℝ] H} (htrip : IsSU2Triple j₁ j₂ j₃)
    {r : ℕ} (hne : casimirSubspace j₁ j₂ j₃ (2 * r) ≠ ⊥)
    (n : ℕ) (hn : n ≤ r) :
    ∃ v : H, v ∈ casimirSubspace j₁ j₂ j₃ (2 * r) ∧ v ≠ 0 ∧
      (∀ t : ℝ, (∃ k : ℤ, t * (2 * (n : ℝ)) = (2 * (k : ℝ)) * Real.pi) →
        NormedSpace.exp (t • j₃) v = v) ∧
      (∀ t : ℝ, (∃ k : ℤ, t * (2 * (n : ℝ)) = (2 * (k : ℝ) + 1) * Real.pi) →
        NormedSpace.exp (t • j₃) v = -v) := by
  obtain ⟨w, hw_ne, hw_re, hw_im, hw_eig⟩ :=
    su2_weight_eigvec_exists hSpec htrip hne (r - n) (by omega)
  have hq : ((2 * r : ℕ) : ℝ) - 2 * ((r - n : ℕ) : ℝ) = 2 * (n : ℝ) := by
    have h1 : ((r - n : ℕ) : ℝ) = (r : ℝ) - (n : ℝ) := Nat.cast_sub hn
    rw [h1]; push_cast; ring
  rw [hq] at hw_eig
  have hj₃_w : Hc.opC j₃ w = ((-Complex.I) * ((2 * (n : ℝ) : ℝ) : ℂ)) • w := by
    have h1 := congrArg (fun u : Hc H => (-Complex.I) • u) hw_eig
    simp only [smul_apply, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul] at h1
    rw [neg_mul]; exact h1
  have hexp_w : ∀ t : ℝ,
      Hc.opC (NormedSpace.exp (t • j₃)) w =
        Complex.exp ((-(t * (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) • w := fun t => by
    rw [opC_exp]
    have h1 : (t • Hc.opC j₃) w = (((-(t * (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I)) • w := by
      change (t : ℂ) • Hc.opC j₃ w = _
      rw [hj₃_w, smul_smul]; congr 1; push_cast; ring
    exact exp_apply_of_eigvec h1
  have hpair : ∀ (v : H), (v = w.re ∨ v = w.im) →
      (∀ t : ℝ, (∃ k : ℤ, t * (2 * (n : ℝ)) = (2 * (k : ℝ)) * Real.pi) →
        NormedSpace.exp (t • j₃) v = v) ∧
      (∀ t : ℝ, (∃ k : ℤ, t * (2 * (n : ℝ)) = (2 * (k : ℝ) + 1) * Real.pi) →
        NormedSpace.exp (t • j₃) v = -v) := by
    intro v hv
    constructor
    · intro t ⟨k, hk⟩
      have hce : Complex.exp ((-(t * (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [hk]
        have : -(((2 * (k : ℝ)) * Real.pi : ℝ) : ℂ) * Complex.I =
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      have h := hexp_w t
      rw [hce, one_smul] at h
      rcases hv with rfl | rfl
      · exact congrArg Hc.re h
      · exact congrArg Hc.im h
    · intro t ⟨k, hk⟩
      have hce : Complex.exp ((-(t * (2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) = -1 := by
        rw [hk]
        have : -(((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I =
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (-(Real.pi * Complex.I)) := by
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_neg,
          Complex.exp_pi_mul_I, inv_neg, inv_one]
      have h := hexp_w t
      rw [hce, neg_one_smul] at h
      rcases hv with rfl | rfl
      · exact congrArg Hc.re h
      · exact congrArg Hc.im h
  by_cases hre0 : w.re = 0
  · have him0 : w.im ≠ 0 := fun h => hw_ne (Hc.ext hre0 h)
    exact ⟨w.im, hw_im, him0, hpair w.im (Or.inr rfl)⟩
  · exact ⟨w.re, hw_re, hre0, hpair w.re (Or.inl rfl)⟩

end SU2WeightWalk

/-! ## Section 2: Shared Dyadic Slice Reduction (Drives Both Theorem B4(B) and Theorem B5) -/

section DyadicSliceReduction

set_option maxHeartbeats 1600000 in
/-- **Shared Dyadic Slice Reduction:** Given an infinite-dimensional non-Euclidean `Λ`-LT space
`Y`, unit `x₀` (`hd1`), `O : OscData x₀`, an `su(2)` isotropy triple `(J₁, J₂, J₃)` at `x₀`, and
the presence of at least one nonzero integer-spin Casimir eigenspace (`∃ r ≥ 1, W_{2r} ≠ ⊥`),
finitely many (`≤ Nat.log 2 jmax + 1`) isometric-involution `+1`-eigenspace slices extract a
closed `J₃`-invariant subspace `Y_* ≤ Y` containing `x₀` such that:
1. `Y_*` is infinite-dimensional, strictly non-Euclidean, and `Λ_*`-LT (`1 ≤ Λ_*`);
2. Setting `J_* := (2^k)⁻¹ • J₃|_{Y_*}` and `g_* := exp(π J_*)`: `g_*` is a nontrivial isometric
   involution on `Y_*` fixing `x₀`, `J_* ∈ invIdealNeg g_* \ {0}`, and
   `(invRestrictNeg g_* hg2 J_*)² = -1`;
3. Every `J : Y →L[ℝ] Y` commuting with `J₃` preserves `Y_*`, and if `g_sub ⊆ ZSet Y` commutes
   with `J` and acts `Λ₀`-UIT on `S_Y`, then `Z_ℂ(Y_*)` acts `Λ₀`-UIT on `S_{Y_*}`. -/
theorem dyadic_slice_of_su2_integer_spin
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hInf : ¬ Module.Finite ℝ Y)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive Y Λ)
    (hNonEuc : ¬ IsIsometricToHilbert ℝ Y)
    {x₀ : Y} (hx₀ : ‖x₀‖ = 1) (hd1 : d1F Y x₀ x₀ = 1) (O : OscData x₀)
    {J₁ J₂ J₃ : Y →L[ℝ] Y}
    (hJ₁ : J₁ ∈ isotropySet (ZSet Y) x₀)
    (hJ₂ : J₂ ∈ isotropySet (ZSet Y) x₀)
    (hJ₃ : J₃ ∈ isotropySet (ZSet Y) x₀)
    (hbr₁₂ : opBracket J₁ J₂ = J₃) (hbr₂₃ : opBracket J₂ J₃ = J₁) (hbr₃₁ : opBracket J₃ J₁ = J₂)
    (hHasInt : ∃ r : ℕ, 1 ≤ r ∧
      casimirSubspace ((2 : ℝ) • O.skewPart hd1 J₁) ((2 : ℝ) • O.skewPart hd1 J₂)
        ((2 : ℝ) • O.skewPart hd1 J₃) (2 * r) ≠ ⊥)
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hPW_su2 : PeterWeylSU2CasimirDensity.{u}) :
    ∃ (Ystar : Submodule ℝ Y) (_ : CompleteSpace Ystar)
      (hx₀_mem : x₀ ∈ Ystar) (hJ3_inv : ∀ w : Ystar, J₃ w.1 ∈ Ystar) (k : ℕ),
      ¬ Module.Finite ℝ Ystar ∧
      ¬ IsIsometricToHilbert ℝ Ystar ∧
      (∃ Λstar : ℝ, 1 ≤ Λstar ∧ IsLipschitzTransitive Ystar Λstar) ∧
      (∀ (J : Y →L[ℝ] Y), J * J₃ = J₃ * J →
        ∃ hJ_inv : ∀ w : Ystar, J w.1 ∈ Ystar,
          ∀ (g_sub : Set (Y →L[ℝ] Y)) (Λ₀ : ℝ),
            g_sub ⊆ ZSet Y → (∀ S ∈ g_sub, opBracket S J = 0) →
            IsUniformInfTransitive g_sub Λ₀ →
            IsUniformInfTransitive
              {T : Ystar →L[ℝ] Ystar | IsExpSkewHermitian T ∧
                opBracket T ((J.comp Ystar.subtypeL).codRestrict Ystar hJ_inv) = 0} Λ₀) ∧
      (let Jstar : Ystar →L[ℝ] Ystar :=
          ((2 ^ k : ℝ)⁻¹ : ℝ) • ((J₃.comp Ystar.subtypeL).codRestrict Ystar hJ3_inv)
       ∃ hJstar_skew : IsExpSkewHermitian Jstar,
        let gstar : Ystar ≃ₗᵢ[ℝ] Ystar :=
          expIso (isExpSkewHermitian_smul Real.pi hJstar_skew)
        Jstar ⟨x₀, hx₀_mem⟩ = 0 ∧
        (∃ hg2 : ∀ w : Ystar, gstar (gstar w) = w,
          gstar ≠ 1 ∧ (gstar : Ystar →L[ℝ] Ystar) ≠ -1 ∧
          Jstar ∈ invIdealNeg gstar ∧
          invRestrictNeg gstar hg2 Jstar * invRestrictNeg gstar hg2 Jstar = -1)) := by
  have : UniformConvexSpace Y := uniformConvexSpace_of_lt hΛ hLT hUC
  have hF : ContDiffOn ℝ ⊤ (halfSq Y) {y : Y | y ≠ 0} := contDiffOn_halfSq hΛ hLT hLTAnalytic
  have hx₀0 : x₀ ≠ 0 := by intro h; simp [h] at hx₀
  set j₁ : O.HV →L[ℝ] O.HV := (2 : ℝ) • O.skewPart hd1 J₁
  set j₂ : O.HV →L[ℝ] O.HV := (2 : ℝ) • O.skewPart hd1 J₂
  set j₃ : O.HV →L[ℝ] O.HV := (2 : ℝ) • O.skewPart hd1 J₃
  have hC0 : O.C 0 = 0 := by have h := O.hC.2.1 0 (0 : O.HV); simpa using h
  have htrip : IsSU2Triple j₁ j₂ j₃ := by
    have hsk : ∀ {K : Y →L[ℝ] Y}, K ∈ isotropySet (ZSet Y) x₀ → O.skewPart hd1 K = O.blockA hd1 K := by
      intro K hK; dsimp [OscData.skewPart]; rw [hK.2, map_zero, hC0, smul_zero, add_zero]
    have hbr_sk : ∀ {A B C : Y →L[ℝ] Y}, A ∈ isotropySet (ZSet Y) x₀ → B ∈ isotropySet (ZSet Y) x₀ →
        opBracket A B = C →
        opBracket ((2 : ℝ) • O.skewPart hd1 A) ((2 : ℝ) • O.skewPart hd1 B) =
          (2 : ℝ) • ((2 : ℝ) • O.skewPart hd1 C) := by
      intro A B C hA hB hC
      have hcomm := (O.commutator_block hLT hF hx₀0 hd1 hLumer hA.1 hB.1).2
      rw [hC, hA.2, hB.2, map_zero, hC0] at hcomm
      have hR0 : curvatureR (0 : O.HV) (0 : O.HV) = 0 := by ext w; simp [curvatureR]
      rw [hR0, add_zero] at hcomm
      have hbr0 : opBracket (0 : O.HV →L[ℝ] O.HV) 0 = 0 := by simp [opBracket]
      rw [hbr0, smul_zero, add_zero] at hcomm
      simp only [opBracket] at hcomm
      simp only [opBracket, smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_sub]
      rw [← hcomm]
    refine ⟨?_, ?_, ?_, hbr_sk hJ₁ hJ₂ hbr₁₂, hbr_sk hJ₂ hJ₃ hbr₂₃, hbr_sk hJ₃ hJ₁ hbr₃₁⟩
    · rw [map_smul, O.skewPart_isSkewAdjoint hLT hF hx₀0 hd1 hJ₁.1, smul_neg]
    · rw [map_smul, O.skewPart_isSkewAdjoint hLT hF hx₀0 hd1 hJ₂.1, smul_neg]
    · rw [map_smul, O.skewPart_isSkewAdjoint hLT hF hx₀0 hd1 hJ₃.1, smul_neg]
  -- Action of `exp(t • J₃)` on `x₀` and `O.HV`: fixes `x₀` and acts as `exp((t/2) • j₃)` on `O.HV`!
  have hexp_J3_x₀ : ∀ t : ℝ, NormedSpace.exp (t • J₃) x₀ = x₀ := fun t => by
    have hpow : ∀ n : ℕ, ((t • J₃) ^ (n + 1)) x₀ = 0 := fun n => by
      rw [pow_succ, mul_apply_eq_comp, smul_apply, hJ₃.2,
        smul_zero, map_zero]
    have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • J₃)).map
      (ContinuousLinearMap.apply ℝ Y x₀).toAddMonoidHom (ContinuousLinearMap.apply ℝ Y x₀).continuous
    have h1 : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (((t • J₃) ^ n) x₀)) x₀ := by
      have hconst : HasSum (fun n : ℕ => if n = 0 then x₀ else 0) x₀ := hasSum_ite_eq 0 x₀
      refine hconst.congr_fun fun n => ?_
      cases n with
      | zero => simp
      | succ n => simp [hpow n]
    exact hsum.unique h1
  have hJ3_act : ∀ v : O.HV, J₃ (O.eV.symm v).1 = (O.eV.symm ((1 / 2 : ℝ) • j₃ v)).1 := fun v => by
    have hsk : O.skewPart hd1 J₃ = O.blockA hd1 J₃ := by
      dsimp [OscData.skewPart]; rw [hJ₃.2, map_zero, hC0, smul_zero, add_zero]
    have hdec := O.apply_skew_decomp hLT hF hx₀0 hd1 hJ₃.1 v
    rw [hJ₃.2, map_zero, inner_zero_left, neg_zero, zero_smul, zero_add, ← hsk] at hdec
    dsimp [j₃]; rw [smul_apply, smul_smul]; norm_num; exact hdec
  have hexp_J3_V : ∀ (t : ℝ) (v : O.HV),
      NormedSpace.exp (t • J₃) (O.eV.symm v).1 = (O.eV.symm (NormedSpace.exp ((t / 2) • j₃) v)).1 := fun t v =>
    (exp_intertwine_clm ((LinearMap.ker (d1F Y x₀ : Y →ₗ[ℝ] ℝ)).subtypeL.comp O.eV.symm.toContinuousLinearMap)
      (T := (t / 2) • j₃) (S := t • J₃) (fun u => by
        change (O.eV.symm ((t / 2) • j₃ u)).1 = t • J₃ (O.eV.symm u).1
        rw [hJ3_act, ← Submodule.coe_smul_of_tower, ← map_smul O.eV.symm, smul_smul,
          show t * (1 / 2 : ℝ) = t / 2 by ring]) v).symm
  -- Find the maximum `jmax ≥ 1` with `casimirSubspace j₁ j₂ j₃ (2 * jmax) ≠ ⊥`!
  have hbdd_r : ∀ r : ℕ, casimirSubspace j₁ j₂ j₃ (2 * r) ≠ ⊥ →
      (((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2)) ≤ ‖su2Casimir j₁ j₂ j₃‖ := by
    intro r hr
    rw [Submodule.ne_bot_iff] at hr
    obtain ⟨v, hvW, hv0⟩ := hr
    have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have heig : su2Casimir j₁ j₂ j₃ v = (((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2)) • v := sub_eq_zero.1 hvW
    have hle := (su2Casimir j₁ j₂ j₃).le_opNorm v
    rw [heig, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
    exact le_of_mul_le_mul_right hle hvp
  obtain ⟨N, hN⟩ := exists_nat_gt ‖su2Casimir j₁ j₂ j₃‖
  have hfin_set : (Finset.Icc 1 N).filter (fun r => casimirSubspace j₁ j₂ j₃ (2 * r) ≠ ⊥) |>.Nonempty := by
    obtain ⟨r, hr1, hrne⟩ := hHasInt
    refine ⟨r, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hr1, ?_⟩, hrne⟩⟩
    have h1 := hbdd_r r hrne
    have h2 : (r : ℝ) < (N : ℝ) := by
      have : (r : ℝ) ≤ ((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) := by
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        push_cast; nlinarith
      linarith
    exact (Nat.cast_lt.1 h2).le
  set jmax : ℕ := ((Finset.Icc 1 N).filter (fun r => casimirSubspace j₁ j₂ j₃ (2 * r) ≠ ⊥)).max' hfin_set
  have hjmax_mem := Finset.mem_filter.1 (Finset.max'_mem _ hfin_set)
  have hjmax_ge1 : 1 ≤ jmax := (Finset.mem_Icc.1 hjmax_mem.1).1
  have hjmax_ne : casimirSubspace j₁ j₂ j₃ (2 * jmax) ≠ ⊥ := hjmax_mem.2
  have hjmax_top : ∀ r : ℕ, jmax < r → casimirSubspace j₁ j₂ j₃ (2 * r) = ⊥ := by
    intro r hr; by_contra hne
    have hleN : r ≤ N := by
      have h1 := hbdd_r r hne
      have h2 : (r : ℝ) < (N : ℝ) := by
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        push_cast at h1 ⊢; nlinarith
      exact (Nat.cast_lt.1 h2).le
    have hle : r ≤ jmax := Finset.le_max' _ r (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hleN⟩, hne⟩)
    omega
  set k : ℕ := Nat.log 2 jmax
  obtain ⟨h2k_le, hjmax_lt, hdyadic_div⟩ := p15_lie_newton_schulz_and_nmax_and_dyadic.2.2.1 jmax hjmax_ge1
  -- Helper: single `+1`-eigenspace slice step for any closed `J₃`-invariant `W ≤ Y` and involution `exp(θ J₃)|_W`.
  have hstep_slice : ∀ (W : Submodule ℝ Y) [CompleteSpace W]
      (hxW : x₀ ∈ W) (hJ3W : ∀ w : W, J₃ w.1 ∈ W)
      (hInfW : ¬ Module.Finite ℝ W) (hNonEucW : ¬ IsIsometricToHilbert ℝ W)
      (ΛW : ℝ) (hΛW : 1 ≤ ΛW) (hLTW : IsLipschitzTransitive W ΛW)
      (hCommW : ∀ (J : Y →L[ℝ] Y), J * J₃ = J₃ * J →
        ∃ hJW : ∀ w : W, J w.1 ∈ W,
          ∀ (g_sub : Set (Y →L[ℝ] Y)) (Λ₀ : ℝ),
            g_sub ⊆ ZSet Y → (∀ S ∈ g_sub, opBracket S J = 0) →
            IsUniformInfTransitive g_sub Λ₀ →
            IsUniformInfTransitive
              {T : W →L[ℝ] W | IsExpSkewHermitian T ∧
                opBracket T ((J.comp W.subtypeL).codRestrict W hJW) = 0} Λ₀)
      (θ : ℝ)
      (hsq : ∀ w : W, NormedSpace.exp ((2 * θ) • J₃) w.1 = w.1)
      (hne1 : ∃ w : W, NormedSpace.exp (θ • J₃) w.1 ≠ w.1),
      let W' : Submodule ℝ Y := W ⊓ LinearMap.ker ((NormedSpace.exp (θ • J₃) - 1 : Y →L[ℝ] Y) : Y →ₗ[ℝ] Y)
      ∃ (_ : CompleteSpace W') (hxW' : x₀ ∈ W') (hJ3W' : ∀ w : W', J₃ w.1 ∈ W'),
        ¬ Module.Finite ℝ W' ∧
        ¬ IsIsometricToHilbert ℝ W' ∧
        (∃ Λ' : ℝ, 1 ≤ Λ' ∧ IsLipschitzTransitive W' Λ') ∧
        (∀ (J : Y →L[ℝ] Y), J * J₃ = J₃ * J →
          ∃ hJW' : ∀ w : W', J w.1 ∈ W',
            ∀ (g_sub : Set (Y →L[ℝ] Y)) (Λ₀ : ℝ),
              g_sub ⊆ ZSet Y → (∀ S ∈ g_sub, opBracket S J = 0) →
              IsUniformInfTransitive g_sub Λ₀ →
              IsUniformInfTransitive
                {T : W' →L[ℝ] W' | IsExpSkewHermitian T ∧
                  opBracket T ((J.comp W'.subtypeL).codRestrict W' hJW') = 0} Λ₀) := by
    intro W _ hxW hJ3W hInfW hNonEucW ΛW hΛW hLTW hCommW θ hsq hne1 W'
    have hW_closed : IsClosed (W : Set Y) := completeSpace_coe_iff_isComplete.1 inferInstance |>.isClosed
    have hW'_closed : IsClosed (W' : Set Y) := hW_closed.inter (ContinuousLinearMap.isClosed_ker _)
    have : CompleteSpace W' := hW'_closed.completeSpace_coe
    let J3W : W →L[ℝ] W := (J₃.comp W.subtypeL).codRestrict W hJ3W
    have hJ3W_skew : IsExpSkewHermitian J3W :=
      isExpSkewHermitian_of_intertwine W.subtypeₗᵢ hJ₃.1 (fun _ => rfl)
    let gW : W ≃ₗᵢ[ℝ] W := expIso (isExpSkewHermitian_smul θ hJ3W_skew)
    have hgW_apply : ∀ w : W, (gW w).1 = NormedSpace.exp (θ • J₃) w.1 := fun w =>
      expIso_intertwine_apply W.subtypeL (isExpSkewHermitian_smul θ hJ3W_skew) (fun _ => rfl) w
    have hgW2 : ∀ w : W, gW (gW w) = w := fun w => by
      apply Subtype.ext
      rw [hgW_apply, hgW_apply, ← mul_apply_eq_comp,
        ← exp_add_of_commute_clm ((Commute.refl J₃).smul_left θ |>.smul_right θ),
        ← add_smul, ← two_mul]
      exact hsq w
    have hgW_ne_id : gW ≠ 1 := by
      intro h; obtain ⟨w, hw⟩ := hne1
      apply hw; rw [← hgW_apply w]
      exact congrArg (fun u : W => u.1) (DFunLike.congr_fun h w)
    have hgW_ne_neg : (gW : W →L[ℝ] W) ≠ -1 := by
      intro h
      have h1 : (gW ⟨x₀, hxW⟩).1 = -x₀ := congrArg (fun u : W => u.1) (DFunLike.congr_fun h ⟨x₀, hxW⟩)
      rw [hgW_apply, hexp_J3_x₀] at h1
      have h2 : (2 : ℝ) • x₀ = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h1
      exact hx₀0 ((smul_eq_zero.1 h2).resolve_left (by norm_num))
    obtain ⟨⟨hInfP, hNonEucP, ⟨ΛP, hΛP, hLTP⟩⟩, _⟩ :=
      involution_eigenspace_lt_nonEuc hInfW hΛW hLTW hNonEucW gW hgW2 hgW_ne_id hgW_ne_neg
        hUC hLTAnalytic hLumer hBCH hAuerbach hSpecProj
    -- Canonical linear isometry `eW' : invPosSubspace gW ≃ₗᵢ[ℝ] W'`.
    let eW' : invPosSubspace gW ≃ₗᵢ[ℝ] W' :=
      { toFun := fun u => ⟨u.1.1, u.1.2, sub_eq_zero.2 (by
          have h1 : (gW u.1).1 = u.1.1 := congrArg (fun q : W => q.1) ((mem_invPosSubspace_iff gW _).1 u.2)
          rwa [hgW_apply] at h1)⟩
        invFun := fun u => ⟨⟨u.1, u.2.1⟩, (mem_invPosSubspace_iff gW _).2 (Subtype.ext (by
          rw [hgW_apply]; exact sub_eq_zero.1 u.2.2))⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, norm_map' := fun _ => rfl }
    have hxW' : x₀ ∈ W' := ⟨hxW, sub_eq_zero.2 (hexp_J3_x₀ θ)⟩
    have hJ3W' : ∀ w : W', J₃ w.1 ∈ W' := fun w => by
      refine ⟨hJ3W ⟨w.1, w.2.1⟩, sub_eq_zero.2 ?_⟩
      have hcomm : NormedSpace.exp (θ • J₃) * J₃ = J₃ * NormedSpace.exp (θ • J₃) :=
        Commute.exp_left (Commute.refl J₃ |>.smul_left θ)
      have hw : NormedSpace.exp (θ • J₃) w.1 = w.1 := sub_eq_zero.1 w.2.2
      change (NormedSpace.exp (θ • J₃) * J₃) w.1 = J₃ w.1
      rw [hcomm, mul_apply_eq_comp, hw]
    have hInfW' : ¬ Module.Finite ℝ W' := fun h => by
      have := h
      exact hInfP (Module.Finite.of_injective eW'.toLinearMap eW'.injective)
    have hNonEucW' : ¬ IsIsometricToHilbert ℝ W' := fun ⟨H', _, _, _, ⟨eH⟩⟩ =>
      hNonEucP ⟨H', inferInstance, inferInstance, inferInstance, ⟨eW'.trans eH⟩⟩
    have hLTW' : ∃ Λ' : ℝ, 1 ≤ Λ' ∧ IsLipschitzTransitive W' Λ' := by
      refine ⟨ΛP, hΛP, fun x y hx hy => ?_⟩
      obtain ⟨T, hTx, hTn⟩ := hLTP (eW'.symm x) (eW'.symm y) (by simpa using hx) (by simpa using hy)
      refine ⟨eW'.symm.trans (T.trans eW'), by
        change eW' (T (eW'.symm x)) = y; rw [hTx, eW'.apply_symm_apply], ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
      change ‖eW' (T (eW'.symm z)) - z‖ ≤ ΛP * ‖x - y‖ * ‖z‖
      have h1 : ‖eW' (T (eW'.symm z)) - eW' (eW'.symm z)‖ = ‖T (eW'.symm z) - eW'.symm z‖ := by
        rw [← map_sub, eW'.norm_map]
      rw [eW'.apply_symm_apply] at h1
      rw [h1]
      have h2 := ((T : invPosSubspace gW →L[ℝ] invPosSubspace gW) - 1).le_opNorm (eW'.symm z)
      have h3 : ‖eW'.symm x - eW'.symm y‖ = ‖x - y‖ := by rw [← map_sub, eW'.symm.norm_map]
      rw [h3] at hTn
      have h4 : ‖eW'.symm z‖ = ‖z‖ := eW'.symm.norm_map z
      rw [h4] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
    refine ⟨inferInstance, hxW', hJ3W', hInfW', hNonEucW', hLTW', ?_⟩
    intro J hJJ3
    obtain ⟨hJW, hJuitW⟩ := hCommW J hJJ3
    have hJW' : ∀ w : W', J w.1 ∈ W' := fun w => by
      refine ⟨hJW ⟨w.1, w.2.1⟩, sub_eq_zero.2 ?_⟩
      have hcomm : NormedSpace.exp (θ • J₃) * J = J * NormedSpace.exp (θ • J₃) :=
        Commute.exp_left (Commute.symm hJJ3 |>.smul_left θ)
      have hw : NormedSpace.exp (θ • J₃) w.1 = w.1 := sub_eq_zero.1 w.2.2
      change (NormedSpace.exp (θ • J₃) * J) w.1 = J w.1
      rw [hcomm, mul_apply_eq_comp, hw]
    refine ⟨hJW', fun g_sub Λ₀ hg_sub hg_comm hg_uit => ?_⟩
    have hJW_uit := hJuitW g_sub Λ₀ hg_sub hg_comm hg_uit
    let JW : W →L[ℝ] W := (J.comp W.subtypeL).codRestrict W hJW
    have hgW_JW : (gW : W →L[ℝ] W) * JW = JW * (gW : W →L[ℝ] W) := by
      ext w
      change (gW ⟨J w.1, hJW w⟩).1 = J (gW w).1
      rw [hgW_apply, hgW_apply]
      have hcomm : NormedSpace.exp (θ • J₃) * J = J * NormedSpace.exp (θ • J₃) :=
        Commute.exp_left (Commute.symm hJJ3 |>.smul_left θ)
      exact DFunLike.congr_fun hcomm w.1
    have hP_uit := (uit_commuting_of_involution (J := JW) (fun _ h => h.1) (fun _ h => h.2)
      hJW_uit gW hgW2 hgW_JW hLumer).1
    -- Transport UIT across the linear isometry `eW' : invPosSubspace gW ≃ₗᵢ[ℝ] W'`!
    intro x f hx hf hfx v hfv
    let fP : StrongDual ℝ (invPosSubspace gW) := f.comp eW'.toLinearIsometry.toContinuousLinearMap
    have hfP1 : ‖fP‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
      rw [one_mul]; change ‖f (eW' u)‖ ≤ ‖u‖
      calc ‖f (eW' u)‖ ≤ ‖f‖ * ‖eW' u‖ := f.le_opNorm _
        _ ≤ 1 * ‖u‖ := by rw [eW'.norm_map]; exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)
        _ = ‖u‖ := one_mul _
    obtain ⟨TP, ⟨hTP_skew, hTP_comm⟩, hTPx, hTPn⟩ :=
      hP_uit (eW'.symm x) fP (by simpa using hx) hfP1 (by simpa [fP] using hfx)
        (eW'.symm v) (by simpa [fP] using hfv)
    have : CompleteSpace (invPosSubspace gW) := (isClosed_invPosSubspace gW).completeSpace_coe
    let T : W' →L[ℝ] W' :=
      eW'.toLinearIsometry.toContinuousLinearMap.comp (TP.comp eW'.symm.toLinearIsometry.toContinuousLinearMap)
    have hT_skew : IsExpSkewHermitian T := isExpSkewHermitian_conj_equiv eW' hTP_skew
    have hT_comm : opBracket T ((J.comp W'.subtypeL).codRestrict W' hJW') = 0 := by
      apply sub_eq_zero.2; ext u
      have hJ_eW : ∀ z : invPosSubspace gW, (invRestrictPos gW hgW2 JW z).1.1 = J z.1.1 := fun z =>
        congrArg Subtype.val (invRestrictPos_apply_of_comm hgW2 hgW_JW z)
      have hcomm := congrArg (fun p : invPosSubspace gW => p.1.1)
        (DFunLike.congr_fun (sub_eq_zero.1 hTP_comm) (eW'.symm u))
      change (TP (eW'.symm ⟨J u.1, hJW' u⟩)).1.1 = J (TP (eW'.symm u)).1.1
      have h1 : invRestrictPos gW hgW2 JW (eW'.symm u) = eW'.symm ⟨J u.1, hJW' u⟩ := by
        apply Subtype.ext; apply Subtype.ext; exact hJ_eW (eW'.symm u)
      have h2 : (invRestrictPos gW hgW2 JW (TP (eW'.symm u))).1.1 = J (TP (eW'.symm u)).1.1 :=
        hJ_eW (TP (eW'.symm u))
      rw [← h1, ← h2]; exact hcomm
    have hTx : T x = v := by
      change eW' (TP (eW'.symm x)) = v; rw [hTPx, eW'.apply_symm_apply]
    have hTn : ‖T‖ ≤ Λ₀ * ‖v‖ := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg TP) fun u => ?_).trans
        (hTPn.trans (by rw [eW'.symm.norm_map]))
      change ‖eW' (TP (eW'.symm u))‖ ≤ ‖TP‖ * ‖u‖
      rw [eW'.norm_map]; exact (TP.le_opNorm _).trans (by rw [eW'.symm.norm_map])
    exact ⟨T, ⟨hT_skew, hT_comm⟩, hTx, hTn⟩
  -- Step 0: Pass to `W₀ ≤ Y` on which `exp(2π J₃) = 1` (either `Y` itself or `+1`-slice of `exp(2π J₃)`).
  have hex_W0 : ∃ (W0 : Submodule ℝ Y) (_ : CompleteSpace W0)
      (hx0 : x₀ ∈ W0) (hJ30 : ∀ w : W0, J₃ w.1 ∈ W0),
      ¬ Module.Finite ℝ W0 ∧ ¬ IsIsometricToHilbert ℝ W0 ∧
      (∃ Λ0 : ℝ, 1 ≤ Λ0 ∧ IsLipschitzTransitive W0 Λ0) ∧
      (∀ (J : Y →L[ℝ] Y), J * J₃ = J₃ * J →
        ∃ hJW : ∀ w : W0, J w.1 ∈ W0,
          ∀ (g_sub : Set (Y →L[ℝ] Y)) (Λ₀ : ℝ),
            g_sub ⊆ ZSet Y → (∀ S ∈ g_sub, opBracket S J = 0) →
            IsUniformInfTransitive g_sub Λ₀ →
            IsUniformInfTransitive
              {T : W0 →L[ℝ] W0 | IsExpSkewHermitian T ∧
                opBracket T ((J.comp W0.subtypeL).codRestrict W0 hJW) = 0} Λ₀) ∧
      (∀ w : W0, NormedSpace.exp ((2 * Real.pi) • J₃) w.1 = w.1) ∧
      (∀ v : O.HV, v ∈ casimirSubspace j₁ j₂ j₃ (2 * jmax) → (O.eV.symm v).1 ∈ W0) := by
    have h4pi : ∀ y : Y, NormedSpace.exp ((4 * Real.pi) • J₃) y = y := fun y => by
      have hy : y = d1F Y x₀ y • x₀ + (O.eV.symm (O.projV hd1 y)).1 := by
        rw [O.coe_symm_projV hd1]; abel
      conv_lhs => rw [hy]
      conv_rhs => rw [hy]
      rw [map_add, map_smul, hexp_J3_x₀, hexp_J3_V, show (4 * Real.pi) / 2 = 2 * Real.pi by ring,
        su2_exp_two_pi_eq_one hSpecProj hPW_su2 htrip, one_apply_eq_self]
    have h2pi_even : ∀ v : O.HV, v ∈ casimirSubspace j₁ j₂ j₃ (2 * jmax) →
        NormedSpace.exp ((2 * Real.pi) • J₃) (O.eV.symm v).1 = (O.eV.symm v).1 := fun v hv => by
      rw [hexp_J3_V, show (2 * Real.pi) / 2 = Real.pi by ring,
        su2_exp_pi_on_casimir hSpecProj htrip (2 * jmax) hv]
      have hpow : (-1 : ℝ) ^ (2 * jmax) = 1 := by simp [pow_mul]
      rw [hpow, one_smul]
    by_cases h2pi : ∀ y : Y, NormedSpace.exp ((2 * Real.pi) • J₃) y = y
    · let eTop : (⊤ : Submodule ℝ Y) ≃ₗᵢ[ℝ] Y :=
        { toFun := Subtype.val, invFun := fun y => ⟨y, Submodule.mem_top⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, norm_map' := fun _ => rfl }
      have : CompleteSpace (⊤ : Submodule ℝ Y) := (isClosed_univ).completeSpace_coe
      refine ⟨⊤, inferInstance, Submodule.mem_top, fun _ => Submodule.mem_top,
        fun h => by have := h; exact hInf (Module.Finite.of_injective eTop.symm.toLinearMap eTop.symm.injective),
        fun ⟨H', _, _, _, ⟨eH⟩⟩ => hNonEuc ⟨H', inferInstance, inferInstance, inferInstance, ⟨eTop.symm.trans eH⟩⟩,
        ⟨Λ, hΛ, fun x y hx hy => ?_⟩, ?_, fun w => h2pi w.1, fun _ _ => Submodule.mem_top⟩
      · obtain ⟨T, hTx, hTn⟩ := hLT x.1 y.1 hx hy
        refine ⟨eTop.trans (T.trans eTop.symm), Subtype.ext hTx, ?_⟩
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
        have h1 := ((T : Y →L[ℝ] Y) - 1).le_opNorm z.1
        exact h1.trans (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
      · intro J _
        refine ⟨fun _ => Submodule.mem_top, fun g_sub Λ₀ hg_sub hg_comm hg_uit x f hx hf hfx v hfv => ?_⟩
        let fY : StrongDual ℝ Y := f.comp eTop.symm.toLinearIsometry.toContinuousLinearMap
        have hfY1 : ‖fY‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
          rw [one_mul]; exact (f.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hf (norm_nonneg u))
        obtain ⟨S, hSg, hSx, hSn⟩ := hg_uit x.1 fY hx hfY1 hfx v.1 hfv
        let T : (⊤ : Submodule ℝ Y) →L[ℝ] (⊤ : Submodule ℝ Y) :=
          eTop.symm.toLinearIsometry.toContinuousLinearMap.comp
            (S.comp eTop.toLinearIsometry.toContinuousLinearMap)
        have hT_skew : IsExpSkewHermitian T := isExpSkewHermitian_conj_equiv eTop.symm (hg_sub hSg)
        have hT_comm : opBracket T ((J.comp (⊤ : Submodule ℝ Y).subtypeL).codRestrict ⊤ (fun _ => Submodule.mem_top)) = 0 := by
          apply sub_eq_zero.2; ext u; change S (J u.1) = J (S u.1)
          exact DFunLike.congr_fun (sub_eq_zero.1 (hg_comm S hSg)) u.1
        have hTn : ‖T‖ ≤ Λ₀ * ‖v‖ := (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun u => by
          change ‖S u.1‖ ≤ ‖S‖ * ‖u.1‖; exact S.le_opNorm u.1).trans hSn
        exact ⟨T, ⟨hT_skew, hT_comm⟩, Subtype.ext hSx, hTn⟩
    · push Not at h2pi
      obtain ⟨y0, hy0⟩ := h2pi
      let eTop : (⊤ : Submodule ℝ Y) ≃ₗᵢ[ℝ] Y :=
        { toFun := Subtype.val, invFun := fun y => ⟨y, Submodule.mem_top⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, norm_map' := fun _ => rfl }
      have : CompleteSpace (⊤ : Submodule ℝ Y) := (isClosed_univ).completeSpace_coe
      have hTopInf : ¬ Module.Finite ℝ (⊤ : Submodule ℝ Y) := fun h => by
        have := h
        exact hInf (Module.Finite.of_injective eTop.symm.toLinearMap eTop.symm.injective)
      have hTopNonEuc : ¬ IsIsometricToHilbert ℝ (⊤ : Submodule ℝ Y) := fun ⟨H', _, _, _, ⟨eH⟩⟩ =>
        hNonEuc ⟨H', inferInstance, inferInstance, inferInstance, ⟨eTop.symm.trans eH⟩⟩
      have hTopLT : IsLipschitzTransitive (⊤ : Submodule ℝ Y) Λ := fun x y hx hy => by
        obtain ⟨T, hTx, hTn⟩ := hLT x.1 y.1 hx hy
        refine ⟨eTop.trans (T.trans eTop.symm), Subtype.ext hTx,
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z =>
            (((T : Y →L[ℝ] Y) - 1).le_opNorm z.1).trans (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))⟩
      have hTopComm : ∀ (J : Y →L[ℝ] Y), J * J₃ = J₃ * J →
          ∃ hJW : ∀ w : (⊤ : Submodule ℝ Y), J w.1 ∈ (⊤ : Submodule ℝ Y),
            ∀ (g_sub : Set (Y →L[ℝ] Y)) (Λ₀ : ℝ),
              g_sub ⊆ ZSet Y → (∀ S ∈ g_sub, opBracket S J = 0) →
              IsUniformInfTransitive g_sub Λ₀ →
              IsUniformInfTransitive
                {T : (⊤ : Submodule ℝ Y) →L[ℝ] (⊤ : Submodule ℝ Y) | IsExpSkewHermitian T ∧
                  opBracket T ((J.comp (⊤ : Submodule ℝ Y).subtypeL).codRestrict ⊤ hJW) = 0} Λ₀ := by
        intro J _
        refine ⟨fun _ => Submodule.mem_top, fun g_sub Λ₀ hg_sub hg_comm hg_uit x f hx hf hfx v hfv => ?_⟩
        let fY : StrongDual ℝ Y := f.comp eTop.symm.toLinearIsometry.toContinuousLinearMap
        have hfY1 : ‖fY‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
          rw [one_mul]; exact (f.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hf (norm_nonneg u))
        obtain ⟨S, hSg, hSx, hSn⟩ := hg_uit x.1 fY hx hfY1 hfx v.1 hfv
        let T : (⊤ : Submodule ℝ Y) →L[ℝ] (⊤ : Submodule ℝ Y) :=
          eTop.symm.toLinearIsometry.toContinuousLinearMap.comp
            (S.comp eTop.toLinearIsometry.toContinuousLinearMap)
        have hT_skew : IsExpSkewHermitian T := isExpSkewHermitian_conj_equiv eTop.symm (hg_sub hSg)
        have hT_comm : opBracket T ((J.comp (⊤ : Submodule ℝ Y).subtypeL).codRestrict ⊤ (fun _ => Submodule.mem_top)) = 0 := by
          apply sub_eq_zero.2; ext u; change S (J u.1) = J (S u.1)
          exact DFunLike.congr_fun (sub_eq_zero.1 (hg_comm S hSg)) u.1
        exact ⟨T, ⟨hT_skew, hT_comm⟩, Subtype.ext hSx,
          (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun u => by
            change ‖S u.1‖ ≤ ‖S‖ * ‖u.1‖; exact S.le_opNorm u.1).trans hSn⟩
      obtain ⟨hC0, hx0, hJ30, hInf0, hNE0, hLT0, hComm0⟩ :=
        hstep_slice ⊤ Submodule.mem_top (fun _ => Submodule.mem_top) hTopInf hTopNonEuc Λ hΛ hTopLT
          hTopComm (2 * Real.pi) (fun w => by rw [show 2 * (2 * Real.pi) = 4 * Real.pi by ring]; exact h4pi w.1)
          ⟨⟨y0, Submodule.mem_top⟩, hy0⟩
      exact ⟨_, hC0, hx0, hJ30, hInf0, hNE0, hLT0, hComm0,
        fun w => sub_eq_zero.1 w.2.2,
        fun v hv => ⟨Submodule.mem_top, sub_eq_zero.2 (h2pi_even v hv)⟩⟩
  obtain ⟨W0, hC0, hx0, hJ30, hInf0, hNE0, hLT0, hComm0, hW0_2pi, hW0_jmax⟩ := hex_W0
  -- Inductive dyadic tower `W_s` for `s = 0, 1, ..., k`:
  have htower : ∀ s : ℕ, s ≤ k →
      ∃ (Ws : Submodule ℝ Y) (_ : CompleteSpace Ws)
        (hxs : x₀ ∈ Ws) (hJ3s : ∀ w : Ws, J₃ w.1 ∈ Ws),
        Ws ≤ W0 ∧
        ¬ Module.Finite ℝ Ws ∧ ¬ IsIsometricToHilbert ℝ Ws ∧
        (∃ Λs : ℝ, 1 ≤ Λs ∧ IsLipschitzTransitive Ws Λs) ∧
        (∀ (J : Y →L[ℝ] Y), J * J₃ = J₃ * J →
          ∃ hJW : ∀ w : Ws, J w.1 ∈ Ws,
            ∀ (g_sub : Set (Y →L[ℝ] Y)) (Λ₀ : ℝ),
              g_sub ⊆ ZSet Y → (∀ S ∈ g_sub, opBracket S J = 0) →
              IsUniformInfTransitive g_sub Λ₀ →
              IsUniformInfTransitive
                {T : Ws →L[ℝ] Ws | IsExpSkewHermitian T ∧
                  opBracket T ((J.comp Ws.subtypeL).codRestrict Ws hJW) = 0} Λ₀) ∧
        (∀ w : Ws, NormedSpace.exp ((2 * Real.pi / (2 ^ s : ℝ)) • J₃) w.1 = w.1) ∧
        (∀ v : O.HV, v ∈ casimirSubspace j₁ j₂ j₃ (2 * jmax) →
          (∀ t : ℕ, t < s → NormedSpace.exp ((Real.pi / (2 ^ t : ℝ)) • J₃) (O.eV.symm v).1 = (O.eV.symm v).1) →
          (O.eV.symm v).1 ∈ Ws) := by
    intro s hs
    induction s with
    | zero =>
      refine ⟨W0, hC0, hx0, hJ30, le_rfl, hInf0, hNE0, hLT0, hComm0, ?_, fun v hv _ => hW0_jmax v hv⟩
      intro w; simpa using hW0_2pi w
    | succ s ih =>
      obtain ⟨Ws, hCs, hxs, hJ3s, hWs_le, hInfs, hNEs, ⟨Λs, hΛs, hLTs⟩, hComms, hWs_exp, hWs_jmax⟩ :=
        ih (by omega)
      -- Since `s < k`, `2^s ≤ 2^k ≤ jmax`; pick weight `n = 2^s` in `casimirSubspace (2 * jmax)`!
      have h2s_le : 2 ^ s ≤ jmax := (Nat.pow_le_pow_right (by norm_num) (by omega : s ≤ k)).trans h2k_le
      obtain ⟨v_s, hv_s_mem, hv_s_ne, hv_s_pos, hv_s_neg⟩ :=
        su2_even_weight_real_exp hSpecProj htrip hjmax_ne (2 ^ s) h2s_le
      have hv_s_in : (O.eV.symm v_s).1 ∈ Ws := by
        refine hWs_jmax v_s hv_s_mem fun t ht => ?_
        rw [hexp_J3_V]
        exact congrArg (fun u : O.HV => (O.eV.symm u).1) (hv_s_pos ((Real.pi / (2 ^ t : ℝ)) / 2)
          ⟨(2 ^ (s - 1 - t) : ℕ), by
            have hpow : (2 : ℝ) ^ s = (2 : ℝ) ^ (t + 1) * (2 : ℝ) ^ (s - 1 - t) := by
              rw [← pow_add]; congr 1; omega
            push_cast; rw [hpow, pow_succ]; field_simp⟩)
      have hv_s_flip : NormedSpace.exp ((Real.pi / (2 ^ s : ℝ)) • J₃) (O.eV.symm v_s).1 ≠ (O.eV.symm v_s).1 := by
        rw [hexp_J3_V]
        have hneg := hv_s_neg ((Real.pi / (2 ^ s : ℝ)) / 2) ⟨0, by push_cast; field_simp; ring⟩
        rw [hneg]
        intro h
        have h1 : -v_s = v_s := O.eV.symm.injective (Subtype.ext h)
        have h2 : (2 : ℝ) • v_s = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h1.symm
        exact hv_s_ne ((smul_eq_zero.1 h2).resolve_left (by norm_num))
      have hsq_s : ∀ w : Ws, NormedSpace.exp ((2 * (Real.pi / (2 ^ s : ℝ))) • J₃) w.1 = w.1 := fun w => by
        rw [show 2 * (Real.pi / (2 ^ s : ℝ)) = 2 * Real.pi / (2 ^ s : ℝ) by ring]
        exact hWs_exp w
      obtain ⟨hCs1, hxs1, hJ3s1, hInfs1, hNEs1, hLTs1, hComms1⟩ :=
        hstep_slice Ws hxs hJ3s hInfs hNEs Λs hΛs hLTs hComms (Real.pi / (2 ^ s : ℝ)) hsq_s
          ⟨⟨(O.eV.symm v_s).1, hv_s_in⟩, hv_s_flip⟩
      refine ⟨_, hCs1, hxs1, hJ3s1, inf_le_left.trans hWs_le, hInfs1, hNEs1, hLTs1, hComms1, ?_, ?_⟩
      · intro w
        rw [show 2 * Real.pi / (2 ^ (s + 1) : ℝ) = Real.pi / (2 ^ s : ℝ) by
          rw [pow_succ]; field_simp]
        exact sub_eq_zero.1 w.2.2
      · intro v hv hfix
        refine ⟨hWs_jmax v hv fun t ht => hfix t (by omega), sub_eq_zero.2 (hfix s (by omega))⟩
  obtain ⟨Ystar, hCstar, hxstar, hJ3star, hYstar_le, hInfstar, hNEstar, hLTstar, hCommstar,
    hYstar_exp, hYstar_jmax⟩ := htower k le_rfl
  -- Define `Jstar := (2^k)⁻¹ • J₃|_{Ystar}` and `gstar := exp(π • Jstar)`!
  let Jstar : Ystar →L[ℝ] Ystar :=
    ((2 ^ k : ℝ)⁻¹ : ℝ) • ((J₃.comp Ystar.subtypeL).codRestrict Ystar hJ3star)
  have hJstar_skew : IsExpSkewHermitian Jstar :=
    isExpSkewHermitian_of_intertwine Ystar.subtypeₗᵢ
      (isExpSkewHermitian_smul (2 ^ k : ℝ)⁻¹ hJ₃.1) (fun _ => rfl)
  let gstar : Ystar ≃ₗᵢ[ℝ] Ystar := expIso (isExpSkewHermitian_smul Real.pi hJstar_skew)
  have hgstar_apply : ∀ w : Ystar, (gstar w).1 = NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • J₃) w.1 := fun w => by
    have h1 := expIso_intertwine_apply Ystar.subtypeL (isExpSkewHermitian_smul Real.pi hJstar_skew)
      (S := (Real.pi / (2 ^ k : ℝ)) • J₃) (fun u => by
        change Real.pi • ((2 ^ k : ℝ)⁻¹ • J₃ u.1) = (Real.pi / (2 ^ k : ℝ)) • J₃ u.1
        rw [smul_smul, div_eq_mul_inv]) w
    exact h1
  have hJstar_x₀ : Jstar ⟨x₀, hxstar⟩ = 0 := by
    apply Subtype.ext; change (2 ^ k : ℝ)⁻¹ • J₃ x₀ = 0; rw [hJ₃.2, smul_zero]
  have hg2 : ∀ w : Ystar, gstar (gstar w) = w := fun w => by
    apply Subtype.ext
    rw [hgstar_apply, hgstar_apply, ← mul_apply_eq_comp,
      ← exp_add_of_commute_clm ((Commute.refl J₃).smul_left (Real.pi / (2 ^ k : ℝ)) |>.smul_right _),
      ← add_smul, show Real.pi / (2 ^ k : ℝ) + Real.pi / (2 ^ k : ℝ) = 2 * Real.pi / (2 ^ k : ℝ) by ring]
    exact hYstar_exp w
  -- `gstar ≠ -1` since `gstar x₀ = x₀`, and `gstar ≠ 1` using weight `n = 2^k ≤ jmax`!
  have hg_ne_neg : (gstar : Ystar →L[ℝ] Ystar) ≠ -1 := by
    intro h
    have h1 : (gstar ⟨x₀, hxstar⟩).1 = -x₀ := congrArg (fun u : Ystar => u.1) (DFunLike.congr_fun h ⟨x₀, hxstar⟩)
    rw [hgstar_apply, hexp_J3_x₀] at h1
    have h2 : (2 : ℝ) • x₀ = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h1
    exact hx₀0 ((smul_eq_zero.1 h2).resolve_left (by norm_num))
  have hg_ne_id : gstar ≠ 1 := by
    obtain ⟨vk, hvk_mem, hvk_ne, hvk_pos, hvk_neg⟩ :=
      su2_even_weight_real_exp hSpecProj htrip hjmax_ne (2 ^ k) h2k_le
    have hvk_in : (O.eV.symm vk).1 ∈ Ystar := by
      refine hYstar_jmax vk hvk_mem fun t ht => ?_
      rw [hexp_J3_V]
      exact congrArg (fun u : O.HV => (O.eV.symm u).1) (hvk_pos ((Real.pi / (2 ^ t : ℝ)) / 2)
        ⟨(2 ^ (k - 1 - t) : ℕ), by
          have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (t + 1) * (2 : ℝ) ^ (k - 1 - t) := by
            rw [← pow_add]; congr 1; omega
          push_cast; rw [hpow, pow_succ]; field_simp⟩)
    intro h
    have h1 : (gstar ⟨(O.eV.symm vk).1, hvk_in⟩).1 = (O.eV.symm vk).1 :=
      congrArg (fun u : Ystar => u.1) (DFunLike.congr_fun h ⟨(O.eV.symm vk).1, hvk_in⟩)
    rw [hgstar_apply, hexp_J3_V] at h1
    have hneg := hvk_neg ((Real.pi / (2 ^ k : ℝ)) / 2) ⟨0, by push_cast; field_simp; ring⟩
    rw [hneg] at h1
    have h2 : -vk = vk := O.eV.symm.injective (Subtype.ext h1)
    have h3 : (2 : ℝ) • vk = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h2.symm
    exact hvk_ne ((smul_eq_zero.1 h3).resolve_left (by norm_num))
  -- Prove the spectral polynomial on `V_{x₀} ∩ Ystar`:
  -- For EVERY `v ∈ O.HV` with `(O.eV.symm v).1 ∈ Ystar`:
  -- (a) if `exp((π / 2^k) • J₃) (O.eV.symm v).1 = (O.eV.symm v).1`, then `j₃ v = 0`;
  -- (b) if `exp((π / 2^k) • J₃) (O.eV.symm v).1 = -(O.eV.symm v).1`, then `(j₃ * j₃) v = -((2 * (2 ^ k : ℝ)) ^ 2) • v`!
  have hspec_on_V : ∀ v : O.HV,
      NormedSpace.exp ((2 * Real.pi) • J₃) (O.eV.symm v).1 = (O.eV.symm v).1 →
      NormedSpace.exp ((2 * Real.pi / (2 ^ k : ℝ)) • J₃) (O.eV.symm v).1 = (O.eV.symm v).1 →
      (NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • J₃) (O.eV.symm v).1 = (O.eV.symm v).1 → j₃ v = 0) ∧
      (NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • J₃) (O.eV.symm v).1 = -(O.eV.symm v).1 →
        (j₃ * j₃) v = -(((2 * (2 ^ k : ℝ)) ^ 2)) • v) := by
    intro v hv_2pi hv_2pik
    rw [hexp_J3_V, show (2 * Real.pi) / 2 = Real.pi by ring] at hv_2pi
    rw [hexp_J3_V, show (2 * Real.pi / (2 ^ k : ℝ)) / 2 = Real.pi / (2 ^ k : ℝ) by ring] at hv_2pik
    have hv_pi : NormedSpace.exp (Real.pi • j₃) v = v := O.eV.symm.injective (Subtype.ext hv_2pi)
    have hv_pik : NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • j₃) v = v :=
      O.eV.symm.injective (Subtype.ext hv_2pik)
    -- Show `v` is orthogonal to every Casimir eigenspace EXCEPT `casimirSubspace (2 * r)` (`r ≤ jmax`),
    -- and for `r ≤ jmax`, the pairing of `vC` with `Q s uC` vanishes when `2^k ∤ r - s`.
    have hdense := hPW_su2 O.HV j₁ j₂ j₃ htrip.skew₁ htrip.skew₂ htrip.skew₃
      htrip.br₁₂ htrip.br₂₃ htrip.br₃₁
    -- Helper: for any bounded operator `L : O.HV →L[ℝ] O.HV` commuting with `su2Casimir j₁ j₂ j₃` and `j₃`,
    -- `L v = 0` follows if `⟪L v, u⟫ = 0` for every `u ∈ casimirSubspace j₁ j₂ j₃ m`!
    have hzero_by_casimir : ∀ x : O.HV,
        (∀ m : ℕ, ∀ u ∈ casimirSubspace j₁ j₂ j₃ m, ⟪x, u⟫_ℝ = 0) → x = 0 := by
      intro x hx
      let orthX : Submodule ℝ O.HV := LinearMap.ker ((innerSL ℝ x : O.HV →L[ℝ] ℝ) : O.HV →ₗ[ℝ] ℝ)
      have hle : (⨆ m : ℕ, casimirSubspace j₁ j₂ j₃ m) ≤ orthX :=
        iSup_le fun m u hu => hx m u hu
      have htop : orthX = ⊤ := by
        rw [eq_top_iff, ← hdense]
        exact Submodule.topologicalClosure_minimal _ hle (ContinuousLinearMap.isClosed_ker _)
      have hx0 : ⟪x, x⟫_ℝ = 0 := show x ∈ orthX from htop ▸ Submodule.mem_top
      exact inner_self_eq_zero.1 hx0
    -- Helper: adjoint of `exp(t • j₃)` is `exp((-t) • j₃)` (unitary!).
    have hexp_adj : ∀ t : ℝ, (NormedSpace.exp (t • j₃))† = NormedSpace.exp ((-t) • j₃) := fun t =>
      adjoint_exp_skew htrip.skew₃ t
    -- For any `m : ℕ` and `u ∈ casimirSubspace m`, analyze `⟪v, u⟫` via `su2_weight_decomp_of_casimir`!
    have horth_odd : ∀ r : ℕ, ∀ u ∈ casimirSubspace j₁ j₂ j₃ (2 * r + 1), ⟪v, u⟫_ℝ = 0 := by
      intro r u hu
      have h1 : NormedSpace.exp (Real.pi • j₃) u = -u := by
        simpa [pow_succ, pow_mul] using su2_exp_pi_on_casimir hSpecProj htrip (2 * r + 1) hu
      have h2 : ⟪NormedSpace.exp (Real.pi • j₃) v, NormedSpace.exp (Real.pi • j₃) u⟫_ℝ = ⟪v, u⟫_ℝ := by
        have hiso : (NormedSpace.exp (Real.pi • j₃))† * NormedSpace.exp (Real.pi • j₃) = 1 := by
          rw [hexp_adj Real.pi, ← exp_add_of_commute_clm ((Commute.refl j₃).smul_left (-Real.pi) |>.smul_right Real.pi),
            ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
        rw [← ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp, hiso,
          one_apply_eq_self]
      rw [hv_pi, h1, inner_neg_right] at h2; linarith
    -- For any even `m = 2 * r` (`r ≤ jmax`), decompose `u ∈ casimirSubspace (2 * r)` in `Hc` by weights `2 * n` (`|n| ≤ r`)!
    have hweight_inner : ∀ (r : ℕ) (hr : r ≤ jmax) (u : O.HV) (hu : u ∈ casimirSubspace j₁ j₂ j₃ (2 * r))
        (hsign : NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • J₃) (O.eV.symm v).1 = (O.eV.symm v).1 ∨
          NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • J₃) (O.eV.symm v).1 = -(O.eV.symm v).1),
        (NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • J₃) (O.eV.symm v).1 = (O.eV.symm v).1 →
          ⟪j₃ v, u⟫_ℝ = 0) ∧
        (NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • J₃) (O.eV.symm v).1 = -(O.eV.symm v).1 →
          ⟪(j₃ * j₃) v + (((2 * (2 ^ k : ℝ)) ^ 2)) • v, u⟫_ℝ = 0) := by
      intro r hr u hu _
      let Wc : Submodule ℂ (Hc O.HV) :=
        LinearMap.ker ((Hc.opC (su2Casimir j₁ j₂ j₃) -
          ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ) • (1 : Hc O.HV →L[ℂ] Hc O.HV) :
          Hc O.HV →L[ℂ] Hc O.HV) : Hc O.HV →ₗ[ℂ] Hc O.HV)
      have : CompleteSpace Wc := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
      have hinv : ∀ op : O.HV →L[ℝ] O.HV, su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃ →
          ∀ z : Wc, (Complex.I • Hc.opC op) z.1 ∈ Wc := by
        intro op hop z
        change Hc.opC (su2Casimir j₁ j₂ j₃) ((Complex.I • Hc.opC op) z.1) -
          ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ) • ((Complex.I • Hc.opC op) z.1) = 0
        have hcommC : Hc.opC (su2Casimir j₁ j₂ j₃) * Hc.opC op = Hc.opC op * Hc.opC (su2Casimir j₁ j₂ j₃) := by
          rw [← Hc.opC_mul, ← Hc.opC_mul, hop]
        have hz : Hc.opC (su2Casimir j₁ j₂ j₃) z.1 =
            ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ) • z.1 := sub_eq_zero.1 z.2
        rw [smul_apply, map_smul]
        change Complex.I • ((Hc.opC (su2Casimir j₁ j₂ j₃) * Hc.opC op) z.1) -
          ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ) • (Complex.I • Hc.opC op z.1) = 0
        rw [hcommC, mul_apply_eq_comp, hz, map_smul, smul_comm, sub_self]
      let mkA (op : O.HV →L[ℝ] O.HV) (hop : su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃) : Wc →L[ℂ] Wc :=
        ((Complex.I • Hc.opC op).comp Wc.subtypeL).codRestrict Wc (hinv op hop)
      let A₁ := mkA j₁ htrip.casimir_comm₁; let A₂ := mkA j₂ htrip.casimir_comm₂; let A₃ := mkA j₃ htrip.casimir_comm₃
      have hA_adj : ∀ (op : O.HV →L[ℝ] O.HV) (hops : op† = -op)
          (hcomm : su2Casimir j₁ j₂ j₃ * op = op * su2Casimir j₁ j₂ j₃),
          (mkA op hcomm)† = mkA op hcomm := by
        intro op hops hcomm
        apply ContinuousLinearMap.ext; intro x; apply ext_inner_right ℂ; intro y
        rw [ContinuousLinearMap.adjoint_inner_left]
        change ⟪x.1, (Complex.I • Hc.opC op) y.1⟫_ℂ = ⟪(Complex.I • Hc.opC op) x.1, y.1⟫_ℂ
        rw [← ContinuousLinearMap.adjoint_inner_left]
        have hadj : (Complex.I • Hc.opC op)† = Complex.I • Hc.opC op := by
          rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I, Hc.opC_adjoint,
            hops, Hc.opC_neg, neg_smul, smul_neg, neg_neg]
        rw [hadj]
      have hbr : ∀ (a b c : O.HV →L[ℝ] O.HV) (ha hb hc), a * b - b * a = (2 : ℝ) • c →
          mkA a ha * mkA b hb - mkA b hb * mkA a ha = ((2 : ℂ) * Complex.I) • mkA c hc := by
        intro a b c ha hb hc hab
        apply ContinuousLinearMap.ext; intro z; apply Subtype.ext
        change (Complex.I • Hc.opC a) ((Complex.I • Hc.opC b) z.1) -
          (Complex.I • Hc.opC b) ((Complex.I • Hc.opC a) z.1) = ((2 : ℂ) * Complex.I) • (Complex.I • Hc.opC c) z.1
        simp only [smul_apply, map_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
        have hmul : Hc.opC a (Hc.opC b z.1) - Hc.opC b (Hc.opC a z.1) = (2 : ℂ) • Hc.opC c z.1 := by
          change (Hc.opC a * Hc.opC b - Hc.opC b * Hc.opC a) z.1 = _
          rw [← Hc.opC_mul, ← Hc.opC_mul, ← Hc.opC_sub, hab, Hc.opC_smul]; rfl
        have h1 : -(Hc.opC a (Hc.opC b z.1)) - -(Hc.opC b (Hc.opC a z.1)) =
            -(Hc.opC a (Hc.opC b z.1) - Hc.opC b (Hc.opC a z.1)) := by abel
        rw [h1, hmul]
        have hc2 : ((2 : ℂ) * Complex.I) * Complex.I = -(2 : ℂ) := by
          calc ((2 : ℂ) * Complex.I) * Complex.I = 2 * (Complex.I * Complex.I) := by ring
            _ = -2 := by rw [Complex.I_mul_I]; ring
        rw [hc2, neg_smul]
      have hCasWc : A₁ * A₁ + A₂ * A₂ + A₃ * A₃ =
          ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ) • (1 : Wc →L[ℂ] Wc) := by
        have hfull : (Complex.I • Hc.opC j₁) * (Complex.I • Hc.opC j₁) +
            (Complex.I • Hc.opC j₂) * (Complex.I • Hc.opC j₂) +
            (Complex.I • Hc.opC j₃) * (Complex.I • Hc.opC j₃) = Hc.opC (su2Casimir j₁ j₂ j₃) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
          rw [← Hc.opC_mul, ← Hc.opC_mul, ← Hc.opC_mul]
          apply ContinuousLinearMap.ext; intro q; apply Hc.ext <;> simp [su2Casimir, Hc.opC] <;> abel
        apply ContinuousLinearMap.ext; intro z; apply Subtype.ext
        exact (DFunLike.congr_fun hfull z.1).trans (sub_eq_zero.1 z.2)
      obtain ⟨Q, _, hQsum, hQeig⟩ := su2_weight_decomp_of_casimir hSpecProj A₁ A₂ A₃
        (hA_adj j₁ htrip.skew₁ htrip.casimir_comm₁) (hA_adj j₂ htrip.skew₂ htrip.casimir_comm₂)
        (hA_adj j₃ htrip.skew₃ htrip.casimir_comm₃)
        (hbr j₁ j₂ j₃ htrip.casimir_comm₁ htrip.casimir_comm₂ htrip.casimir_comm₃ htrip.br₁₂)
        (hbr j₂ j₃ j₁ htrip.casimir_comm₂ htrip.casimir_comm₃ htrip.casimir_comm₁ htrip.br₂₃)
        (hbr j₃ j₁ j₂ htrip.casimir_comm₃ htrip.casimir_comm₁ htrip.casimir_comm₂ htrip.br₃₁) (2 * r) hCasWc
      let uC : Wc := ⟨⟨u, 0⟩, by
        change Hc.opC (su2Casimir j₁ j₂ j₃) ⟨u, 0⟩ -
          ((((2 * r : ℕ) : ℝ) * (((2 * r : ℕ) : ℝ) + 2) : ℝ) : ℂ) • (⟨u, 0⟩ : Hc O.HV) = 0
        apply Hc.ext
        · simp only [Hc.sub_re, Hc.zero_re, Hc.smul_def, Complex.ofReal_re, Complex.ofReal_im,
            zero_smul, sub_zero]; exact hu
        · simp only [Hc.sub_im, Hc.zero_im, Hc.smul_def, Complex.ofReal_re, Complex.ofReal_im,
            zero_smul, sub_zero]; simp [Hc.opC]⟩
      let vC : Hc O.HV := ⟨v, 0⟩
      -- For each weight `s : Fin (2*r + 1)`, set `m_s : ℤ := (r : ℤ) - (s : ℤ)` (`|m_s| ≤ r ≤ jmax`).
      -- `Hc.opC j₃ (Q s uC) = (-2 m_s i) • Q s uC` and `Hc.opC (exp(t • j₃)) (Q s uC) = e^{-2 i t m_s} • Q s uC`!
      have hQs_j3 : ∀ s : Fin (2 * r + 1),
          Hc.opC j₃ (Q s uC).1 = ((-Complex.I) * ((2 * (((r : ℤ) - (s : ℤ)) : ℤ) : ℝ) : ℂ)) • (Q s uC).1 := by
        intro s
        have h1 := congrArg (fun q : Wc => (-Complex.I) • q.1) (hQeig s uC)
        change (-Complex.I) • ((Complex.I • Hc.opC j₃) (Q s uC).1) =
          (-Complex.I) • ((((2 * r : ℕ) : ℝ) - 2 * (s : ℝ) : ℝ) : ℂ) • (Q s uC).1 at h1
        simp only [smul_apply, smul_smul, neg_mul, Complex.I_mul_I,
          neg_neg, one_smul] at h1
        rw [h1]; congr 1; push_cast; ring
      have hQs_exp : ∀ (t : ℝ) (s : Fin (2 * r + 1)),
          Hc.opC (NormedSpace.exp (t • j₃)) (Q s uC).1 =
            Complex.exp ((-(t * (2 * (((r : ℤ) - (s : ℤ)) : ℤ) : ℝ)) : ℝ) * Complex.I) • (Q s uC).1 := by
        intro t s
        rw [opC_exp]
        have h1 : (t • Hc.opC j₃) (Q s uC).1 =
            (((-(t * (2 * (((r : ℤ) - (s : ℤ)) : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I) • (Q s uC).1 := by
          change (t : ℂ) • Hc.opC j₃ (Q s uC).1 = _
          rw [hQs_j3 s, smul_smul]; congr 1; push_cast; ring
        exact exp_apply_of_eigvec h1
      -- Show `⟪vC, (Q s uC).1⟫_ℂ = 0` unless `2^k ∣ (r - s)` (hence `r - s ∈ {-2^k, 0, +2^k}`)!
      have hvC_orth_bad : ∀ s : Fin (2 * r + 1),
          ¬ (((2 ^ k : ℕ) : ℤ) ∣ ((r : ℤ) - (s : ℤ))) → ⟪vC, (Q s uC).1⟫_ℂ = 0 := by
        intro s hndiv
        have h1 : ⟪Hc.opC (NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • j₃)) vC,
            Hc.opC (NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • j₃)) (Q s uC).1⟫_ℂ = ⟪vC, (Q s uC).1⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, Hc.opC_adjoint, hexp_adj, ← mul_apply_eq_comp,
            ← Hc.opC_mul, ← exp_add_of_commute_clm ((Commute.refl j₃).smul_left _ |>.smul_right _),
            ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero, Hc.opC_one,
            one_apply_eq_self]
        have hvC_fix : Hc.opC (NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • j₃)) vC = vC := by
          apply Hc.ext <;> simp [vC, Hc.opC, hv_pik]
        rw [hvC_fix, hQs_exp, inner_smul_right] at h1
        set ζ : ℂ := Complex.exp ((-((Real.pi / (2 ^ k : ℝ)) * (2 * (((r : ℤ) - (s : ℤ)) : ℤ) : ℝ)) : ℝ) * Complex.I)
        have hζ_ne1 : ζ ≠ 1 := by
          intro hζ1
          rw [Complex.exp_eq_one_iff] at hζ1
          obtain ⟨q, hq⟩ := hζ1
          have hre := congrArg Complex.im hq
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_one, zero_mul, add_zero, Complex.intCast_im, Complex.intCast_re, mul_zero,
            Complex.re_ofNat, Complex.im_ofNat] at hre
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          have hrat : (((r : ℤ) - (s : ℤ)) : ℝ) = ((-q : ℤ) : ℝ) * ((2 ^ k : ℕ) : ℝ) := by
            have hre' : -((Real.pi / (2 : ℝ) ^ k) * (2 * (((r : ℤ) - (s : ℤ)) : ℝ))) = (q : ℝ) * (2 * Real.pi) := by
              simpa [mul_assoc] using hre
            push_cast at hre' ⊢; field_simp [hpi, h2k] at hre' ⊢; linarith
          have hint : (r : ℤ) - (s : ℤ) = ((2 ^ k : ℕ) : ℤ) * (-q) := by
            have : (((r : ℤ) - (s : ℤ)) : ℝ) = ((((2 ^ k : ℕ) : ℤ) * (-q) : ℤ) : ℝ) := by
              rw [hrat]; push_cast; ring
            exact_mod_cast this
          exact hndiv ⟨-q, hint⟩
        have hmul : (ζ - 1) * ⟪vC, (Q s uC).1⟫_ℂ = 0 := by linear_combination h1
        exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hζ_ne1)
      have hvC_sum : ∀ (P : O.HV →L[ℝ] O.HV),
          (⟪P v, u⟫_ℝ : ℂ) = ∑ s : Fin (2 * r + 1), ⟪Hc.opC P vC, (Q s uC).1⟫_ℂ := fun P => by
        have huC_sum : uC.1 = ∑ s : Fin (2 * r + 1), (Q s uC).1 := by
          have h1 := congrArg Subtype.val (DFunLike.congr_fun hQsum uC)
          simpa [FunLike.coe_sum, Finset.sum_apply] using h1.symm
        have hin : (⟪P v, u⟫_ℝ : ℂ) = ⟪Hc.opC P vC, uC.1⟫_ℂ := by
          apply Complex.ext <;> simp [Hc.inner_def, vC, uC, Hc.opC]
        rw [hin, huC_sum, inner_sum]
      constructor
      · intro hv_pos
        rw [hexp_J3_V] at hv_pos
        have hv_half : NormedSpace.exp (((Real.pi / (2 ^ k : ℝ)) / 2) • j₃) v = v :=
          O.eV.symm.injective (Subtype.ext hv_pos)
        suffices hC0 : (⟪j₃ v, u⟫_ℝ : ℂ) = 0 by exact_mod_cast hC0
        rw [hvC_sum j₃]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [← ContinuousLinearMap.adjoint_inner_right, Hc.opC_adjoint, htrip.skew₃, Hc.opC_neg,
          neg_apply, inner_neg_right, hQs_j3 s, inner_smul_right]
        by_cases hdiv : ((2 ^ k : ℕ) : ℤ) ∣ ((r : ℤ) - (s : ℤ))
        · have habs : |(r : ℤ) - (s : ℤ)| ≤ (jmax : ℤ) := by
            rw [abs_le]; constructor <;> omega
          rcases hdyadic_div ((r : ℤ) - (s : ℤ)) habs hdiv with hneg | h0 | hpos
          · -- On `r - s = -2^k`, `exp((π / 2^{k+1}) j₃)` acts as `-1`, contradicting `hv_half`!
            have h1 : ⟪Hc.opC (NormedSpace.exp (((Real.pi / (2 ^ k : ℝ)) / 2) • j₃)) vC,
                Hc.opC (NormedSpace.exp (((Real.pi / (2 ^ k : ℝ)) / 2) • j₃)) (Q s uC).1⟫_ℂ =
                ⟪vC, (Q s uC).1⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_left, Hc.opC_adjoint, hexp_adj, ← mul_apply_eq_comp,
                ← Hc.opC_mul, ← exp_add_of_commute_clm ((Commute.refl j₃).smul_left _ |>.smul_right _),
                ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero, Hc.opC_one,
                one_apply_eq_self]
            have hvC_f : Hc.opC (NormedSpace.exp (((Real.pi / (2 ^ k : ℝ)) / 2) • j₃)) vC = vC := by
              apply Hc.ext <;> simp [vC, Hc.opC, hv_half]
            rw [hvC_f, hQs_exp, hneg] at h1
            have hce : Complex.exp (((-((Real.pi / (2 ^ k : ℝ)) / 2 * (2 * (((-((2 ^ k : ℕ) : ℤ) : ℤ) : ℝ)))) : ℝ) : ℂ) * Complex.I) = -1 := by
              have harg : (((-((Real.pi / (2 ^ k : ℝ)) / 2 * (2 * (((-((2 ^ k : ℕ) : ℤ) : ℤ) : ℝ)))) : ℝ) : ℂ) * Complex.I) =
                  Real.pi * Complex.I := by push_cast; field_simp
              rw [harg, Complex.exp_pi_mul_I]
            dsimp only [k] at h1 hce
            rw [hce, neg_one_smul, inner_neg_right] at h1
            have hz : ⟪vC, (Q s uC).1⟫_ℂ = 0 := by
              have h2 : (2 : ℂ) * ⟪vC, (Q s uC).1⟫_ℂ = 0 := by linear_combination -h1
              exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
            rw [hz, mul_zero, neg_zero]
          · rw [h0]; simp
          · -- On `r - s = +2^k`, `exp((π / 2^{k+1}) j₃)` acts as `-1`, contradicting `hv_half`!
            have h1 : ⟪Hc.opC (NormedSpace.exp (((Real.pi / (2 ^ k : ℝ)) / 2) • j₃)) vC,
                Hc.opC (NormedSpace.exp (((Real.pi / (2 ^ k : ℝ)) / 2) • j₃)) (Q s uC).1⟫_ℂ =
                ⟪vC, (Q s uC).1⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_left, Hc.opC_adjoint, hexp_adj, ← mul_apply_eq_comp,
                ← Hc.opC_mul, ← exp_add_of_commute_clm ((Commute.refl j₃).smul_left _ |>.smul_right _),
                ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero, Hc.opC_one,
                one_apply_eq_self]
            have hvC_f : Hc.opC (NormedSpace.exp (((Real.pi / (2 ^ k : ℝ)) / 2) • j₃)) vC = vC := by
              apply Hc.ext <;> simp [vC, Hc.opC, hv_half]
            rw [hvC_f, hQs_exp, hpos] at h1
            have hce : Complex.exp (((-((Real.pi / (2 ^ k : ℝ)) / 2 * (2 * ((((2 ^ k : ℕ) : ℤ) : ℤ) : ℝ))) : ℝ) : ℂ) * Complex.I) = -1 := by
              have harg : (((-((Real.pi / (2 ^ k : ℝ)) / 2 * (2 * ((((2 ^ k : ℕ) : ℤ) : ℤ) : ℝ))) : ℝ) : ℂ) * Complex.I) =
                  -(Real.pi * Complex.I) := by push_cast; field_simp
              rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
            dsimp only [k] at h1 hce
            rw [hce, neg_one_smul, inner_neg_right] at h1
            have hz : ⟪vC, (Q s uC).1⟫_ℂ = 0 := by
              have h2 : (2 : ℂ) * ⟪vC, (Q s uC).1⟫_ℂ = 0 := by linear_combination -h1
              exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
            rw [hz, mul_zero, neg_zero]
        · rw [hvC_orth_bad s hdiv, mul_zero, neg_zero]
      · intro hv_neg
        rw [hexp_J3_V] at hv_neg
        have hv_half : NormedSpace.exp (((Real.pi / (2 ^ k : ℝ)) / 2) • j₃) v = -v :=
          O.eV.symm.injective (Subtype.ext (by rw [map_neg, Submodule.coe_neg]; exact hv_neg))
        let P : O.HV →L[ℝ] O.HV := j₃ * j₃ + (((2 * (2 ^ k : ℝ)) ^ 2)) • (1 : O.HV →L[ℝ] O.HV)
        suffices hC0 : (⟪P v, u⟫_ℝ : ℂ) = 0 from Complex.ofReal_eq_zero.1 hC0
        rw [hvC_sum P]
        refine Finset.sum_eq_zero fun s _ => ?_
        have hP_sa : P† = P := by
          dsimp [P]
          rw [map_add, adjoint_mul_clm, htrip.skew₃, neg_mul, mul_neg, neg_neg,
            map_smul, ContinuousLinearMap.adjoint_one]
        rw [← ContinuousLinearMap.adjoint_inner_right, Hc.opC_adjoint, hP_sa]
        have hP_Qs : Hc.opC P (Q s uC).1 =
            ((((2 * (2 ^ k : ℝ)) ^ 2 - (2 * (((r : ℤ) - (s : ℤ)) : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) • (Q s uC).1 := by
          dsimp only [P]
          rw [Hc.opC_add, Hc.opC_mul, Hc.opC_smul ((2 * (2 ^ k : ℝ)) ^ 2) 1, Hc.opC_one,
            add_apply, mul_apply_eq_comp, hQs_j3 s, map_smul,
            hQs_j3 s, smul_smul, smul_apply, one_apply_eq_self,
            ← add_smul]
          congr 1
          have hI2 : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
            rw [neg_mul_neg, Complex.I_mul_I]
          push_cast
          linear_combination ((2 * (((r : ℂ) - (s : ℂ)))) ^ 2) * hI2
        rw [hP_Qs, inner_smul_right]
        by_cases hdiv : ((2 ^ k : ℕ) : ℤ) ∣ ((r : ℤ) - (s : ℤ))
        · have habs : |(r : ℤ) - (s : ℤ)| ≤ (jmax : ℤ) := by
            rw [abs_le]; constructor <;> omega
          rcases hdyadic_div ((r : ℤ) - (s : ℤ)) habs hdiv with hneg | h0 | hpos
          · rw [hneg]; push_cast; ring
          · -- On `r - s = 0`, `exp((π / 2^{k+1}) j₃)` acts as `+1`, contradicting `hv_half`!
            have h1 : ⟪Hc.opC (NormedSpace.exp (((Real.pi / (2 ^ k : ℝ)) / 2) • j₃)) vC,
                Hc.opC (NormedSpace.exp (((Real.pi / (2 ^ k : ℝ)) / 2) • j₃)) (Q s uC).1⟫_ℂ =
                ⟪vC, (Q s uC).1⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_left, Hc.opC_adjoint, hexp_adj, ← mul_apply_eq_comp,
                ← Hc.opC_mul, ← exp_add_of_commute_clm ((Commute.refl j₃).smul_left _ |>.smul_right _),
                ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero, Hc.opC_one,
                one_apply_eq_self]
            have hvC_f : Hc.opC (NormedSpace.exp (((Real.pi / (2 ^ k : ℝ)) / 2) • j₃)) vC = -vC := by
              apply Hc.ext <;> simp [vC, Hc.opC, hv_half]
            rw [hvC_f, hQs_exp, h0] at h1
            simp only [Int.cast_zero, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul,
              Complex.exp_zero, one_smul, inner_neg_left] at h1
            have hz : ⟪vC, (Q s uC).1⟫_ℂ = 0 := by
              have h2 : (2 : ℂ) * ⟪vC, (Q s uC).1⟫_ℂ = 0 := by linear_combination -h1
              exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
            rw [hz, mul_zero]
          · rw [hpos]; push_cast; ring
        · rw [hvC_orth_bad s hdiv, mul_zero]
    constructor
    · intro hv_pos
      refine hzero_by_casimir (j₃ v) fun m u hu => ?_
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [← two_mul] at hu
        by_cases hr : r ≤ jmax
        · exact (hweight_inner r hr u hu (Or.inl hv_pos)).1 hv_pos
        · rw [hjmax_top r (by omega)] at hu; rw [(Submodule.mem_bot ℝ).1 hu, inner_zero_right]
      · have hj3u : j₃ u ∈ casimirSubspace j₁ j₂ j₃ (2 * r + 1) := by
          have hu' : su2Casimir j₁ j₂ j₃ u = (((2 * r + 1 : ℕ) : ℝ) * (((2 * r + 1 : ℕ) : ℝ) + 2)) • u :=
            sub_eq_zero.1 hu
          change su2Casimir j₁ j₂ j₃ (j₃ u) - (((2 * r + 1 : ℕ) : ℝ) * (((2 * r + 1 : ℕ) : ℝ) + 2)) • (j₃ u) = 0
          rw [← mul_apply_eq_comp, htrip.casimir_comm₃, mul_apply_eq_comp,
            hu', map_smul, sub_self]
        rw [← ContinuousLinearMap.adjoint_inner_right, htrip.skew₃, neg_apply,
          inner_neg_right, horth_odd r (j₃ u) hj3u, neg_zero]
    · intro hv_neg
      suffices h0 : (j₃ * j₃) v + (((2 * (2 ^ k : ℝ)) ^ 2)) • v = 0 by
        exact eq_neg_of_add_eq_zero_left h0 |> fun h => by rwa [← neg_smul] at h
      refine hzero_by_casimir _ fun m u hu => ?_
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [← two_mul] at hu
        by_cases hr : r ≤ jmax
        · exact (hweight_inner r hr u hu (Or.inr hv_neg)).2 hv_neg
        · rw [hjmax_top r (by omega)] at hu; rw [(Submodule.mem_bot ℝ).1 hu, inner_zero_right]
      · have hj32u : (j₃ * j₃) u ∈ casimirSubspace j₁ j₂ j₃ (2 * r + 1) := by
          have hu' : su2Casimir j₁ j₂ j₃ u = (((2 * r + 1 : ℕ) : ℝ) * (((2 * r + 1 : ℕ) : ℝ) + 2)) • u :=
            sub_eq_zero.1 hu
          have hj3u : j₃ u ∈ casimirSubspace j₁ j₂ j₃ (2 * r + 1) := by
            change su2Casimir j₁ j₂ j₃ (j₃ u) - (((2 * r + 1 : ℕ) : ℝ) * (((2 * r + 1 : ℕ) : ℝ) + 2)) • (j₃ u) = 0
            rw [← mul_apply_eq_comp, htrip.casimir_comm₃, mul_apply_eq_comp,
              hu', map_smul, sub_self]
          have hj3u' : su2Casimir j₁ j₂ j₃ (j₃ u) =
              (((2 * r + 1 : ℕ) : ℝ) * (((2 * r + 1 : ℕ) : ℝ) + 2)) • (j₃ u) := sub_eq_zero.1 hj3u
          change su2Casimir j₁ j₂ j₃ (j₃ (j₃ u)) -
            (((2 * r + 1 : ℕ) : ℝ) * (((2 * r + 1 : ℕ) : ℝ) + 2)) • (j₃ (j₃ u)) = 0
          rw [← mul_apply_eq_comp, htrip.casimir_comm₃, mul_apply_eq_comp,
            hj3u', map_smul, sub_self]
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, horth_odd r u hu, mul_zero, add_zero]
        rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_mul_clm, htrip.skew₃,
          neg_mul, mul_neg, neg_neg]
        exact horth_odd r ((j₃ * j₃) u) hj32u
  -- Verify `Jstar ∈ invIdealNeg gstar` and `(invRestrictNeg gstar hg2 Jstar)² = -1`!
  have hJstar_comm : (gstar : Ystar →L[ℝ] Ystar) * Jstar = Jstar * (gstar : Ystar →L[ℝ] Ystar) :=
    expIso_comm_of_comm (isExpSkewHermitian_smul Real.pi hJstar_skew) (by
      apply ContinuousLinearMap.ext; intro u
      change Real.pi • Jstar (Jstar u) = Jstar (Real.pi • Jstar u); rw [map_smul])
  have hJstar_ideal : Jstar ∈ invIdealNeg gstar := by
    refine ⟨⟨hJstar_skew, hJstar_comm⟩, fun w hw => ?_⟩
    have hgw : gstar w = w := (mem_invPosSubspace_iff gstar _).1 hw
    have hw_exp1 : NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • J₃) w.1 = w.1 := by
      have h1 : (gstar w).1 = w.1 := congrArg (fun u : Ystar => u.1) hgw
      rwa [hgstar_apply] at h1
    set v : O.HV := O.projV hd1 w.1
    have hw_dec : w.1 = d1F Y x₀ w.1 • x₀ + (O.eV.symm v).1 := by
      rw [O.coe_symm_projV hd1]; abel
    have hv_fix_of : ∀ θ : ℝ, NormedSpace.exp (θ • J₃) w.1 = w.1 →
        NormedSpace.exp (θ • J₃) (O.eV.symm v).1 = (O.eV.symm v).1 := fun θ hθ => by
      have h1 : NormedSpace.exp (θ • J₃) (d1F Y x₀ w.1 • x₀ + (O.eV.symm v).1) =
          d1F Y x₀ w.1 • x₀ + (O.eV.symm v).1 := by rw [← hw_dec]; exact hθ
      rw [map_add, map_smul, hexp_J3_x₀] at h1
      exact add_left_cancel h1
    have hj3v0 : j₃ v = 0 :=
      (hspec_on_V v (hv_fix_of (2 * Real.pi) (hW0_2pi ⟨w.1, hYstar_le w.2⟩))
        (hv_fix_of (2 * Real.pi / (2 ^ k : ℝ)) (hYstar_exp w))).1
        (hv_fix_of (Real.pi / (2 ^ k : ℝ)) hw_exp1)
    apply Subtype.ext
    change (2 ^ k : ℝ)⁻¹ • J₃ w.1 = 0
    rw [hw_dec, map_add, map_smul, hJ₃.2, smul_zero, zero_add, hJ3_act, hj3v0, smul_zero, map_zero,
      ZeroMemClass.coe_zero, smul_zero]
  have hJstar_neg_sq : invRestrictNeg gstar hg2 Jstar * invRestrictNeg gstar hg2 Jstar = -1 := by
    ext w
    change (invRestrictNeg gstar hg2 Jstar (invRestrictNeg gstar hg2 Jstar w)).1.1 = -w.1.1
    rw [invRestrictNeg_apply_of_comm hg2 hJstar_comm, invRestrictNeg_apply_of_comm hg2 hJstar_comm]
    have hgw : gstar w.1 = -w.1 := (mem_invNegSubspace_iff gstar _).1 w.2
    have hw_exp_neg : NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • J₃) w.1.1 = -w.1.1 := by
      have h1 : (gstar w.1).1 = -w.1.1 := congrArg (fun u : Ystar => u.1) hgw
      rwa [hgstar_apply] at h1
    have hd1_w0 : d1F Y x₀ w.1.1 = 0 := by
      have h1 := d1F_iso hF (expIso (isExpSkewHermitian_smul (Real.pi / (2 ^ k : ℝ)) hJ₃.1)) hx₀0 w.1.1
      change d1F Y (NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • J₃) x₀)
        (NormedSpace.exp ((Real.pi / (2 ^ k : ℝ)) • J₃) w.1.1) = d1F Y x₀ w.1.1 at h1
      rw [hexp_J3_x₀, hw_exp_neg, map_neg] at h1; linarith
    set v : O.HV := O.projV hd1 w.1.1
    have hv_eq : (O.eV.symm v).1 = w.1.1 := by
      rw [O.coe_symm_projV hd1, hd1_w0, zero_smul, sub_zero]
    have hj3_sq : (j₃ * j₃) v = -(((2 * (2 ^ k : ℝ)) ^ 2)) • v :=
      (hspec_on_V v (by rw [hv_eq]; exact hW0_2pi ⟨w.1.1, hYstar_le w.1.2⟩)
        (by rw [hv_eq]; exact hYstar_exp w.1)).2 (by rw [hv_eq]; exact hw_exp_neg)
    change (2 ^ k : ℝ)⁻¹ • J₃ ((2 ^ k : ℝ)⁻¹ • J₃ w.1.1) = -w.1.1
    rw [← hv_eq, map_smul, hJ3_act, hJ3_act, smul_smul, ← Submodule.coe_smul_of_tower,
      ← map_smul O.eV.symm]
    change (O.eV.symm (((2 ^ k : ℝ)⁻¹ * (2 ^ k : ℝ)⁻¹) • ((1 / 2 : ℝ) • j₃ ((1 / 2 : ℝ) • j₃ v)))).1 =
      -(O.eV.symm v).1
    rw [map_smul j₃, smul_smul, smul_smul, show j₃ (j₃ v) = (j₃ * j₃) v from rfl, hj3_sq, smul_smul]
    have hc : (2 ^ k : ℝ)⁻¹ * (2 ^ k : ℝ)⁻¹ * (1 / 2 : ℝ) * (1 / 2 : ℝ) * -((2 * (2 ^ k : ℝ)) ^ 2) = -1 := by
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2k]
    rw [hc, neg_one_smul, map_neg, Submodule.coe_neg]
  exact ⟨Ystar, hCstar, hxstar, hJ3star, k, hInfstar, hNEstar, hLTstar, hCommstar,
    hJstar_skew, hJstar_x₀, hg2, hg_ne_id, hg_ne_neg, hJstar_ideal, hJstar_neg_sq⟩

end DyadicSliceReduction

/-! ## Section 3: Theorem B4 Part B (Complete Complex Theorem T1) -/

section ComplexTheoremB4B

/-- Lift an isometric complex structure `J` along an `UltraChain` by constant operator ultrapowers. -/
noncomputable def iterJ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (J : W →L[ℝ] W) : ∀ c : UltraChain, (iterBanach W c).carrier →L[ℝ] (iterBanach W c).carrier
  | .nil => J
  | .cons 𝒰 _ prev =>
      BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => iterJ J prev)
        ⟨‖iterJ J prev‖, norm_nonneg _, fun _ => le_rfl⟩

theorem iterJ_skew_sq {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {J : W →L[ℝ] W} (hJ_skew : IsExpSkewHermitian J) (hJ_sq : J * J = -1) :
    ∀ c : UltraChain, IsExpSkewHermitian (iterJ J c) ∧ iterJ J c * iterJ J c = -1
  | .nil => ⟨hJ_skew, hJ_sq⟩
  | .cons 𝒰 h𝒰 prev => by
      obtain ⟨hsk, hsq⟩ := iterJ_skew_sq hJ_skew hJ_sq prev
      refine ⟨BanachUltrapower.isExpSkewHermitian_ultraCLM (𝒰 := 𝒰) (fun _ => iterJ J prev) _ (fun _ => hsk), ?_⟩
      apply ContinuousLinearMap.ext; intro u
      induction u using BanachUltrapower.ind with | _ a =>
      let hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ _ : ℕ, ‖iterJ J prev‖ ≤ C :=
        ⟨‖iterJ J prev‖, norm_nonneg _, fun _ => le_rfl⟩
      change BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => iterJ J prev) hbdd
        (BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => iterJ J prev) hbdd (BanachUltrapower.mk a)) =
        -(BanachUltrapower.mk a)
      rw [BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk, ← BanachUltrapower.mk_neg]
      congr 1; ext n; exact DFunLike.congr_fun hsq (a.seq n)

set_option maxHeartbeats 1600000 in
/-- **Theorem B4 Part B (Complete Complex Theorem T1).**
Let `W` be an infinite-dimensional real `Λ`-LT Banach space (`1 ≤ Λ`) admitting an isometric
complex structure `J ∈ Z(W)` (`J² = -1`) commuting with a norm-closed real Lie subalgebra
`g ⊆ Z(W)` acting `Λ₀`-uniformly infinitesimally transitively on `S_W`. Then `W` is isometric
to a Hilbert space. -/
theorem isIsometricToHilbert_of_complex_structure
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (hInf : ¬ Module.Finite ℝ W)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive W Λ)
    {J : W →L[ℝ] W} (hJ_skew : IsExpSkewHermitian J) (hJ_sq : J * J = -1)
    {g : Set (W →L[ℝ] W)} (_hg_lie : IsNormClosedLieSubalgebra g)
    (hg_sub : g ⊆ ZSet W) (hg_comm : ∀ S ∈ g, opBracket S J = 0)
    {Λ₀ : ℝ} (hΛ₀ : 1 ≤ Λ₀) (hg_uit : IsUniformInfTransitive g Λ₀)
    (hL6 : BoundedBelowDimStatement.{u})
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hSinclair : SinclairSpectralRadius.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hDixmier : DixmierAbelianUnitarization.{u})
    (hLorch : LorchReflexiveMeanErgodic.{u})
    (hPW_su2 : PeterWeylSU2CasimirDensity.{u})
    (hJohn : JohnEllipsoidContact)
    (hArv : ArvesonSpectralSubspaceAdditivity.{u}) :
    IsIsometricToHilbert ℝ W := by
  by_contra hNonEuc
  -- Pick a unit vector `x₀ : W`.
  have : Nontrivial W := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have : Subsingleton W := hsub
    exact hInf Module.Finite.of_finite
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  set x₀ : W := ‖w₀‖⁻¹ • w₀
  have hx₀ : ‖x₀‖ = 1 := by
    have hp : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
  -- Define the ultrapower-stable WOT-closed Lie subalgebra family `gC c := Z_ℂ(iterBanach W c)`.
  let gC : ∀ c : UltraChain, Set ((iterBanach W c).carrier →L[ℝ] (iterBanach W c).carrier) :=
    fun c => {S ∈ ZSet (iterBanach W c).carrier | opBracket S (iterJ J c) = 0}
  have hgC_lie : ∀ c, IsNormClosedLieSubalgebra (gC c) := fun c =>
    isNormClosedLieSubalgebra_commutant (iterJ J c) hLumer
  have hgC_wot : ∀ c, IsWOTClosed (gC c) := fun c => by
    have hZwot := isWOTClosed_ZSet (E := (iterBanach W c).carrier) hLumer
    have heq : (ContinuousLinearMapWOT.ofCLM '' gC c : Set ((iterBanach W c).carrier →WOT[ℝ] _)) =
        (ContinuousLinearMapWOT.ofCLM '' ZSet (iterBanach W c).carrier) ∩
          ⋂ (x : (iterBanach W c).carrier) (f : StrongDual ℝ (iterBanach W c).carrier),
            {T | f (T.toCLM (iterJ J c x)) - (f.comp (iterJ J c)) (T.toCLM x) = 0} := by
      ext T
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, gC]
      constructor
      · rintro ⟨S, ⟨hSZ, hSJ⟩, rfl⟩
        refine ⟨⟨S, hSZ, rfl⟩, fun x f => ?_⟩
        have h1 := DFunLike.congr_fun (sub_eq_zero.1 hSJ) x
        change S (iterJ J c x) = iterJ J c (S x) at h1
        change f (S (iterJ J c x)) - f (iterJ J c (S x)) = 0
        rw [h1, sub_self]
      · rintro ⟨⟨S, hSZ, hST⟩, hcomm⟩
        refine ⟨S, ⟨hSZ, sub_eq_zero.2 (ContinuousLinearMap.ext fun x => ?_)⟩, hST⟩
        apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2; intro f
        have h1 := hcomm x f; rw [← hST] at h1
        exact sub_eq_zero.1 h1
    unfold IsWOTClosed; rw [heq]
    exact hZwot.inter (isClosed_iInter fun x => isClosed_iInter fun f =>
      isClosed_eq ((ContinuousLinearMapWOT.continuous_dual_apply (iterJ J c x) f).sub
        (ContinuousLinearMapWOT.continuous_dual_apply x (f.comp (iterJ J c)))) continuous_const)
  have hgC_ultra : ∀ (c : UltraChain) (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
      (K : ℕ → (iterBanach W c).carrier →L[ℝ] (iterBanach W c).carrier)
      (hK : ∃ C, 0 ≤ C ∧ ∀ n, ‖K n‖ ≤ C),
      (∀ n, K n ∈ gC c) → BanachUltrapower.ultraCLM (𝒰 := 𝒰) K hK ∈ gC (.cons 𝒰 h𝒰 c) := by
    intro c 𝒰 h𝒰 K hK hKmem
    refine ⟨BanachUltrapower.isExpSkewHermitian_ultraCLM K hK (fun n => (hKmem n).1), ?_⟩
    apply sub_eq_zero.2; apply ContinuousLinearMap.ext; intro u
    induction u using BanachUltrapower.ind with | _ a =>
    let hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ _ : ℕ, ‖iterJ J c‖ ≤ C :=
      ⟨‖iterJ J c‖, norm_nonneg _, fun _ => le_rfl⟩
    change BanachUltrapower.ultraCLM (𝒰 := 𝒰) K hK
      (BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => iterJ J c) hbdd (BanachUltrapower.mk a)) =
      BanachUltrapower.ultraCLM (𝒰 := 𝒰) (fun _ => iterJ J c) hbdd
        (BanachUltrapower.ultraCLM (𝒰 := 𝒰) K hK (BanachUltrapower.mk a))
    rw [BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk, BanachUltrapower.ultraCLM_mk,
      BanachUltrapower.ultraCLM_mk]
    congr 1; ext n; exact DFunLike.congr_fun (sub_eq_zero.1 (hKmem n).2) (a.seq n)
  have hgC_uit : IsUniformInfTransitive (gC .nil) Λ₀ := fun x f hx hf hfx v hfv => by
    obtain ⟨S, hSg, hSx, hSn⟩ := hg_uit x f hx hf hfx v hfv
    exact ⟨S, ⟨hg_sub hSg, hg_comm S hSg⟩, hSx, hSn⟩
  -- Step 2: Run **Theorem B3(4) Part 1** on `gC` to extract `(K₁, K₂, K₃)` in `isotropySet (gC c) x'`!
  obtain ⟨c, K₁, K₂, K₃, hK₁, hK₂, hK₃, hK₃_ne, hbr₁₂, hbr₂₃, hbr₃₁⟩ :=
    su2_in_isotropy_of_ultra_wot_family hInf hΛ hLT hNonEuc hx₀ gC hgC_lie hgC_wot
      (fun _ _ h => h.1) hgC_ultra hΛ₀ hgC_uit hL6 hUC hLTAnalytic hLumer hBCH hSpecProj
      hDixmier hLorch hPW_su2 hJohn hSinclair hArv
  set W' := (iterBanach W c).carrier
  set x' : W' := iterPoint x₀ c
  set J' : W' →L[ℝ] W' := iterJ J c
  have hx' : ‖x'‖ = 1 := iterPoint_norm hx₀ c
  have hInf' : ¬ Module.Finite ℝ W' := iterBanach_not_finite hInf c
  have hLT' : IsLipschitzTransitive W' Λ := iterBanach_isLipschitzTransitive (by linarith) hLT c
  have hNonEuc' : ¬ IsIsometricToHilbert ℝ W' := iterBanach_not_hilbert hNonEuc c
  obtain ⟨hJ'_skew, hJ'_sq⟩ := iterJ_skew_sq hJ_skew hJ_sq c
  have : UniformConvexSpace W' := uniformConvexSpace_of_lt hΛ hLT' hUC
  have hF' : ContDiffOn ℝ ⊤ (halfSq W') {y : W' | y ≠ 0} := contDiffOn_halfSq hΛ hLT' hLTAnalytic
  have hx'0 : x' ≠ 0 := by intro h; simp [h] at hx'
  obtain ⟨fJ', hfJ', -⟩ := lt_exists_J hLT'
  have hd1' : d1F W' x' x' = 1 := by
    rw [d1F_eq_norm_smul_J hLT' hfJ' hx'0, hx', inv_one, one_smul, one_smul]
    exact (hfJ' x' hx').2
  obtain ⟨O'⟩ := exists_oscData hΛ hLT' hF' hx'
  -- Also `gC c` is `Λ₀`-UIT on `S_{W'}` (propagated by `BanachUltrapower.isUniformInfTransitive_ultrapower`)!
  have hgC_uit_c : ∀ c' : UltraChain, IsUniformInfTransitive (gC c') Λ₀ := by
    intro c'
    induction c' with
    | nil => exact hgC_uit
    | cons 𝒰 h𝒰 prev ih =>
      have hLTc : IsLipschitzTransitive (iterBanach W (.cons 𝒰 h𝒰 prev)).carrier Λ :=
        iterBanach_isLipschitzTransitive (by linarith) hLT (.cons 𝒰 h𝒰 prev)
      have : UniformConvexSpace (BanachUltrapower (iterBanach W prev).carrier 𝒰) :=
        uniformConvexSpace_of_lt hΛ hLTc hUC
      have hU := BanachUltrapower.isUniformInfTransitive_ultrapower (𝒰 := 𝒰) (by linarith) ih
        (smooth_norming_of_lt hLTc)
      intro x f hx hf hfx v hfv
      obtain ⟨S, ⟨K, hK, hKmem, rfl⟩, hSx, hSn⟩ := hU x f hx hf hfx v hfv
      exact ⟨_, hgC_ultra prev 𝒰 h𝒰 K hK hKmem, hSx, hSn⟩
  -- Step 3 + 4 helper: once we have a non-Euclidean `Λ_*`-LT space `U` with `J_U` (`J_U^2 = -1`),
  -- `g_U = Z_ℂ(U)` acting `Λ₀`-UIT, a nontrivial involution `g_*` commuting with `J_U`, and
  -- `K_* ∈ invIdealNeg g_*` commuting with `J_U` with `(invRestrictNeg g_* hg2 K_*)² = -1`,
  -- extract a nontrivial Hermitian projection on either `U` or `invNegSubspace g_*` and contradict B4(A)!
  have hkill_from_Kstar : ∀ {U : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
      (hInfU : ¬ Module.Finite ℝ U) {ΛU : ℝ} (hΛU : 1 ≤ ΛU) (hLTU : IsLipschitzTransitive U ΛU)
      (hNonEucU : ¬ IsIsometricToHilbert ℝ U)
      {JU : U →L[ℝ] U} (hJU_skew : IsExpSkewHermitian JU) (hJU_sq : JU * JU = -1)
      (hU_uit : IsUniformInfTransitive {T : U →L[ℝ] U | IsExpSkewHermitian T ∧ opBracket T JU = 0} Λ₀)
      (g_inv : U ≃ₗᵢ[ℝ] U) (hg2 : ∀ u, g_inv (g_inv u) = u)
      (hg_ne_id : g_inv ≠ 1) (hg_ne_neg : (g_inv : U →L[ℝ] U) ≠ -1)
      (hgJ : (g_inv : U →L[ℝ] U) * JU = JU * (g_inv : U →L[ℝ] U))
      (Kstar : U →L[ℝ] U) (hKstar_ideal : Kstar ∈ invIdealNeg g_inv)
      (hKstar_J : opBracket Kstar JU = 0)
      (hKstar_neg_sq : invRestrictNeg g_inv hg2 Kstar * invRestrictNeg g_inv hg2 Kstar = -1),
      False := by
    intro U _ _ _ hInfU ΛU hΛU hLTU hNonEucU JU hJU_skew hJU_sq hU_uit g_inv hg2 hg_ne_id
      hg_ne_neg hgJ Kstar hKstar_ideal hKstar_J hKstar_neg_sq
    have hZU_lie : IsNormClosedLieSubalgebra {T : U →L[ℝ] U | IsExpSkewHermitian T ∧ opBracket T JU = 0} :=
      isNormClosedLieSubalgebra_commutant JU hLumer
    obtain ⟨_, ⟨hInfNeg, hNonEucNeg, ⟨Λm, hΛm, hLTNeg⟩⟩⟩ :=
      involution_eigenspace_lt_nonEuc hInfU hΛU hLTU hNonEucU g_inv hg2 hg_ne_id hg_ne_neg
        hUC hLTAnalytic hLumer hBCH hAuerbach hSpecProj
    have : CompleteSpace (invNegSubspace g_inv) := (isClosed_invNegSubspace g_inv).completeSpace_coe
    let Jneg : invNegSubspace g_inv →L[ℝ] invNegSubspace g_inv := invRestrictNeg g_inv hg2 JU
    let Kneg : invNegSubspace g_inv →L[ℝ] invNegSubspace g_inv := invRestrictNeg g_inv hg2 Kstar
    have hJneg_skew : IsExpSkewHermitian Jneg :=
      isExpSkewHermitian_of_intertwine (invNegSubspace g_inv).subtypeₗᵢ hJU_skew
        (invRestrictNeg_apply_of_comm hg2 hgJ)
    have hJneg_sq : Jneg * Jneg = -1 := by
      ext u; change (invRestrictNeg g_inv hg2 JU (invRestrictNeg g_inv hg2 JU u)).1 = -u.1
      rw [invRestrictNeg_apply_of_comm hg2 hgJ, invRestrictNeg_apply_of_comm hg2 hgJ]
      exact DFunLike.congr_fun hJU_sq u.1
    have hKneg_skew : IsExpSkewHermitian Kneg :=
      isExpSkewHermitian_of_intertwine (invNegSubspace g_inv).subtypeₗᵢ hKstar_ideal.1.1
        (invRestrictNeg_apply_of_comm hg2 hKstar_ideal.1.2)
    have hJK_comm : Jneg * Kneg = Kneg * Jneg := by
      ext u
      change (invRestrictNeg g_inv hg2 JU (invRestrictNeg g_inv hg2 Kstar u)).1 =
        (invRestrictNeg g_inv hg2 Kstar (invRestrictNeg g_inv hg2 JU u)).1
      rw [invRestrictNeg_apply_of_comm hg2 hgJ, invRestrictNeg_apply_of_comm hg2 hKstar_ideal.1.2,
        invRestrictNeg_apply_of_comm hg2 hKstar_ideal.1.2, invRestrictNeg_apply_of_comm hg2 hgJ]
      exact (DFunLike.congr_fun (sub_eq_zero.1 hKstar_J) u.1).symm
    -- Form the isometric involution `h := Jneg * Kneg` on `invNegSubspace g_inv`!
    have hJK_sq : (Jneg * Kneg) * (Jneg * Kneg) = 1 := by
      calc (Jneg * Kneg) * (Jneg * Kneg) = Jneg * (Kneg * Jneg) * Kneg := by simp [mul_assoc]
        _ = (Jneg * Jneg) * (Kneg * Kneg) := by rw [← hJK_comm]; simp [mul_assoc]
        _ = (-1) * (-1) := by rw [hJneg_sq, hKstar_neg_sq]
        _ = 1 := by apply ContinuousLinearMap.ext; intro u; simp
    have hJneg_iso : ∀ u : invNegSubspace g_inv, ‖Jneg u‖ = ‖u‖ := fun u => by
      have h1 := exp_smul_eq_cos_add_sin hJneg_sq (Real.pi / 2)
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add, one_smul] at h1
      rw [← DFunLike.congr_fun h1 u]; exact hJneg_skew (Real.pi / 2) u
    have hKneg_iso : ∀ u : invNegSubspace g_inv, ‖Kneg u‖ = ‖u‖ := fun u => by
      have h1 := exp_smul_eq_cos_add_sin hKstar_neg_sq (Real.pi / 2)
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add, one_smul] at h1
      rw [← DFunLike.congr_fun h1 u]; exact hKneg_skew (Real.pi / 2) u
    let h_op : invNegSubspace g_inv →L[ℝ] invNegSubspace g_inv := Jneg * Kneg
    by_cases hh1 : h_op = 1 ∨ h_op = -1
    · -- Subcase 1: `Jneg * Kneg = ±1` ⇒ `Kneg = ∓ Jneg` ⇒ `invProjNeg g_inv` is a nontrivial Hermitian projection on `U`!
      let Pneg : U →L[ℝ] U := invProjNeg g_inv
      have hPneg_idem : Pneg * Pneg = Pneg := invProjNeg_idem hg2
      have hPneg_ne0 : Pneg ≠ 0 := by
        intro h0; apply hg_ne_id; ext u
        have h1 := DFunLike.congr_fun h0 u
        change (1 / 2 : ℝ) • (u - g_inv u) = 0 at h1
        have h2 : u - g_inv u = 0 := (smul_eq_zero.1 h1).resolve_left (by norm_num)
        exact (sub_eq_zero.1 h2).symm
      have hPneg_ne1 : Pneg ≠ 1 := by
        intro h1; apply hg_ne_neg; ext u
        have h2 := DFunLike.congr_fun h1 u
        change (1 / 2 : ℝ) • (u - g_inv u) = u at h2
        have h3 := congrArg (fun v : U => (2 : ℝ) • v) h2
        rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, two_smul] at h3
        exact eq_neg_of_add_eq_zero_left (by
          change g_inv u + u = 0
          have : g_inv u + u = -(u - g_inv u - (u + u)) := by abel
          rw [this, h3, sub_self, neg_zero])
      have hPneg_comm : opBracket Pneg JU = 0 := by
        apply sub_eq_zero.2; dsimp [Pneg, invProjNeg]
        rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hgJ]
      have hJPneg_skew : IsExpSkewHermitian (JU * Pneg) := by
        rcases hh1 with heq | heq
        · -- `Jneg * Kneg = 1` ⇒ `JU * Pneg = -Kstar`!
          have hEq : JU * Pneg = -Kstar := by
            ext u
            have hu : u = invProjPos g_inv u + invProjNeg g_inv u := by
              change u = (1 / 2 : ℝ) • (u + g_inv u) + (1 / 2 : ℝ) • (u - g_inv u)
              rw [smul_add, smul_sub]
              have : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u = u := by rw [← add_smul]; norm_num
              calc u = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u := this.symm
                _ = _ := by abel
            have hPos_mem : invProjPos g_inv u ∈ invPosSubspace g_inv :=
              (mem_invPosSubspace_iff g_inv _).2 (by
                change g_inv ((1 / 2 : ℝ) • (u + g_inv u)) = (1 / 2 : ℝ) • (u + g_inv u)
                rw [map_smul, map_add, hg2, add_comm])
            have hNeg_mem : invProjNeg g_inv u ∈ invNegSubspace g_inv :=
              (mem_invNegSubspace_iff g_inv _).2 (by
                change g_inv ((1 / 2 : ℝ) • (u - g_inv u)) = -((1 / 2 : ℝ) • (u - g_inv u))
                rw [map_smul, map_sub, hg2, ← smul_neg, neg_sub])
            have hKneg_eq : Kneg = -Jneg := by
              have h1 := congrArg (fun X => Jneg * X) heq
              apply ContinuousLinearMap.ext; intro v
              have h2 := DFunLike.congr_fun h1 v
              have h3 := DFunLike.congr_fun hJneg_sq (Kneg v)
              change Jneg (Jneg (Kneg v)) = Jneg v at h2
              change Jneg (Jneg (Kneg v)) = -Kneg v at h3
              rw [h3] at h2
              exact neg_eq_iff_eq_neg.1 h2
            have hK_on_neg : Kstar (invProjNeg g_inv u) = -JU (invProjNeg g_inv u) := by
              have h1 := congrArg Subtype.val (DFunLike.congr_fun hKneg_eq ⟨invProjNeg g_inv u, hNeg_mem⟩)
              change (invRestrictNeg g_inv hg2 Kstar ⟨invProjNeg g_inv u, hNeg_mem⟩).1 =
                -(invRestrictNeg g_inv hg2 JU ⟨invProjNeg g_inv u, hNeg_mem⟩).1 at h1
              rwa [invRestrictNeg_apply_of_comm hg2 hKstar_ideal.1.2,
                invRestrictNeg_apply_of_comm hg2 hgJ] at h1
            change JU (invProjNeg g_inv u) = -Kstar u
            conv_rhs => rw [hu]
            rw [map_add, hKstar_ideal.2 _ hPos_mem, zero_add, hK_on_neg, neg_neg]
          rw [hEq]; simpa using isExpSkewHermitian_smul (-1 : ℝ) hKstar_ideal.1.1
        · -- `Jneg * Kneg = -1` ⇒ `JU * Pneg = Kstar`!
          have hEq : JU * Pneg = Kstar := by
            ext u
            have hu : u = invProjPos g_inv u + invProjNeg g_inv u := by
              change u = (1 / 2 : ℝ) • (u + g_inv u) + (1 / 2 : ℝ) • (u - g_inv u)
              rw [smul_add, smul_sub]
              have : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u = u := by rw [← add_smul]; norm_num
              calc u = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u := this.symm
                _ = _ := by abel
            have hPos_mem : invProjPos g_inv u ∈ invPosSubspace g_inv :=
              (mem_invPosSubspace_iff g_inv _).2 (by
                change g_inv ((1 / 2 : ℝ) • (u + g_inv u)) = (1 / 2 : ℝ) • (u + g_inv u)
                rw [map_smul, map_add, hg2, add_comm])
            have hNeg_mem : invProjNeg g_inv u ∈ invNegSubspace g_inv :=
              (mem_invNegSubspace_iff g_inv _).2 (by
                change g_inv ((1 / 2 : ℝ) • (u - g_inv u)) = -((1 / 2 : ℝ) • (u - g_inv u))
                rw [map_smul, map_sub, hg2, ← smul_neg, neg_sub])
            have hKneg_eq : Kneg = Jneg := by
              have h1 := congrArg (fun X => Jneg * X) heq
              apply ContinuousLinearMap.ext; intro v
              have h2 := DFunLike.congr_fun h1 v
              have h3 := DFunLike.congr_fun hJneg_sq (Kneg v)
              change Jneg (Jneg (Kneg v)) = Jneg (-v) at h2
              change Jneg (Jneg (Kneg v)) = -Kneg v at h3
              rw [h3, map_neg] at h2
              exact neg_inj.1 h2
            have hK_on_neg : Kstar (invProjNeg g_inv u) = JU (invProjNeg g_inv u) := by
              have h1 := congrArg Subtype.val (DFunLike.congr_fun hKneg_eq ⟨invProjNeg g_inv u, hNeg_mem⟩)
              change (invRestrictNeg g_inv hg2 Kstar ⟨invProjNeg g_inv u, hNeg_mem⟩).1 =
                (invRestrictNeg g_inv hg2 JU ⟨invProjNeg g_inv u, hNeg_mem⟩).1 at h1
              rwa [invRestrictNeg_apply_of_comm hg2 hKstar_ideal.1.2,
                invRestrictNeg_apply_of_comm hg2 hgJ] at h1
            change JU (invProjNeg g_inv u) = Kstar u
            conv_rhs => rw [hu]
            rw [map_add, hKstar_ideal.2 _ hPos_mem, zero_add, hK_on_neg]
          rw [hEq]; exact hKstar_ideal.1.1
      exact hNonEucU (isIsometricToHilbert_of_hermitian_proj hInfU hΛU hLTU hJU_skew hJU_sq
        hZU_lie (fun _ h => h.1) (fun _ h => h.2) hΛ₀ hU_uit hPneg_idem hPneg_ne0 hPneg_ne1
        hPneg_comm hJPneg_skew hUC hLTAnalytic hLumer hBCH hAuerbach hSpecProj)
    · -- Subcase 2: `h_op ≠ ±1` ⇒ `Ppos := (1 + h_op)/2` is a nontrivial Hermitian projection on `invNegSubspace g_inv`!
      push Not at hh1
      let Ppos : invNegSubspace g_inv →L[ℝ] invNegSubspace g_inv :=
        (1 / 2 : ℝ) • ((1 : invNegSubspace g_inv →L[ℝ] invNegSubspace g_inv) + h_op)
      obtain ⟨hPpos_idem, hPpos_ne0, hPpos_ne1, hPpos_comm, hJPpos_eq⟩ :=
        hermitian_proj_of_comm_sq_neg_one hJneg_sq hKstar_neg_sq hJK_comm hh1.1 hh1.2
      have hJPpos_skew : IsExpSkewHermitian (Jneg * Ppos) := by
        rw [hJPpos_eq]
        have hZneg := isNormClosedLieSubalgebra_ZSet (E := invNegSubspace g_inv) hLumer
        exact hZneg.2.2.2.1 (1 / 2) _ (by
          rw [sub_eq_add_neg]; exact hZneg.2.2.1 _ hJneg_skew _ (by
            simpa using hZneg.2.2.2.1 (-1 : ℝ) _ hKneg_skew))
      have hNeg_uit := (uit_commuting_of_involution (J := JU) (fun _ h => h.1) (fun _ h => h.2)
        hU_uit g_inv hg2 hgJ hLumer).2
      have hZneg_lie : IsNormClosedLieSubalgebra
          {T : invNegSubspace g_inv →L[ℝ] invNegSubspace g_inv | IsExpSkewHermitian T ∧ opBracket T Jneg = 0} :=
        isNormClosedLieSubalgebra_commutant Jneg hLumer
      exact hNonEucNeg (isIsometricToHilbert_of_hermitian_proj hInfNeg hΛm hLTNeg hJneg_skew hJneg_sq
        hZneg_lie (fun _ h => h.1) (fun _ h => h.2) hΛ₀ hNeg_uit hPpos_idem hPpos_ne0 hPpos_ne1
        hPpos_comm hJPpos_skew hUC hLTAnalytic hLumer hBCH hAuerbach hSpecProj)
  -- Case split on whether an integer spin `r ≥ 1` occurs in `(K₁, K₂, K₃)` on `O'.HV`!
  by_cases hHasInt : ∃ r : ℕ, 1 ≤ r ∧
      casimirSubspace ((2 : ℝ) • O'.skewPart hd1' K₁) ((2 : ℝ) • O'.skewPart hd1' K₂)
        ((2 : ℝ) • O'.skewPart hd1' K₃) (2 * r) ≠ ⊥
  · -- Subcase (b): Dyadic slice reduction!
    obtain ⟨Ystar, hCstar, hxstar, hK3star, k, hInfstar, hNEstar, ⟨Λstar, hΛstar, hLTstar⟩,
      hCommstar, hKstar_skew, _, hg2, hg_ne_id, hg_ne_neg, hKstar_ideal, hKstar_neg_sq⟩ :=
      dyadic_slice_of_su2_integer_spin hInf' hΛ hLT' hNonEuc' hx' hd1' O'
        ⟨hK₁.1.1, hK₁.2⟩ ⟨hK₂.1.1, hK₂.2⟩ ⟨hK₃.1.1, hK₃.2⟩ hbr₁₂ hbr₂₃ hbr₃₁ hHasInt
        hUC hLTAnalytic hLumer hBCH hAuerbach hSpecProj hPW_su2
    have hJ'K3 : J' * K₃ = K₃ * J' := (sub_eq_zero.1 hK₃.1.2).symm
    obtain ⟨hJstar_inv, hJstar_uit_fn⟩ := hCommstar J' hJ'K3
    let Jstar : Ystar →L[ℝ] Ystar := (J'.comp Ystar.subtypeL).codRestrict Ystar hJstar_inv
    have hJstar_uit := hJstar_uit_fn (gC c) Λ₀ (fun _ h => h.1) (fun _ h => h.2) (hgC_uit_c c)
    have hJstar_skew : IsExpSkewHermitian Jstar :=
      isExpSkewHermitian_of_intertwine Ystar.subtypeₗᵢ hJ'_skew (fun _ => rfl)
    have hJstar_sq : Jstar * Jstar = -1 := by
      ext u; change J' (J' u.1) = -u.1; exact DFunLike.congr_fun hJ'_sq u.1
    let Kstar : Ystar →L[ℝ] Ystar :=
      ((2 ^ k : ℝ)⁻¹ : ℝ) • ((K₃.comp Ystar.subtypeL).codRestrict Ystar hK3star)
    have hKstar_J : opBracket Kstar Jstar = 0 := by
      apply sub_eq_zero.2; ext u
      change (2 ^ k : ℝ)⁻¹ • K₃ (J' u.1) = J' ((2 ^ k : ℝ)⁻¹ • K₃ u.1)
      have h1 : K₃ (J' u.1) = J' (K₃ u.1) := DFunLike.congr_fun hJ'K3.symm u.1
      rw [map_smul, h1]
    have hgstar_J : (expIso (isExpSkewHermitian_smul Real.pi hKstar_skew) :
        Ystar →L[ℝ] Ystar) * Jstar = Jstar * (expIso (isExpSkewHermitian_smul Real.pi hKstar_skew) : Ystar →L[ℝ] Ystar) :=
      expIso_comm_of_comm (isExpSkewHermitian_smul Real.pi hKstar_skew)
        (Commute.smul_left (sub_eq_zero.1 hKstar_J) Real.pi)
    exact hkill_from_Kstar hInfstar hΛstar hLTstar hNEstar hJstar_skew hJstar_sq hJstar_uit
      (expIso (isExpSkewHermitian_smul Real.pi hKstar_skew)) hg2 hg_ne_id hg_ne_neg
      hgstar_J Kstar hKstar_ideal hKstar_J hKstar_neg_sq
  · -- Subcase (a): No integer spin `≥ 1` occurs ⇒ `pure_spin_half_of_no_int_spin`!
    push Not at hHasInt
    obtain ⟨g₀, hg2, hg_ne_id, hg_ne_neg, _, _, _, _, _, hK3_ideal, _, _, hK3_neg_sq, _, _, _⟩ :=
      pure_spin_half_of_no_int_spin hInf' hΛ hLT' hNonEuc' hx' hd1' O'
        ⟨hK₁.1.1, hK₁.2⟩ ⟨hK₂.1.1, hK₂.2⟩ ⟨hK₃.1.1, hK₃.2⟩ hK₃_ne hbr₁₂ hbr₂₃ hbr₃₁ hHasInt
        hL6 hUC hLTAnalytic hLumer hSinclair hBCH hAuerbach hSpecProj hPW_su2
    -- Note `g₀ = expIso (2 * Real.pi • K₃) _` commutes with `J'` because `K₃` commutes with `J'`!
    -- Wait: check if `g₀` is returned abstractly by `pure_spin_half_of_no_int_spin`!
    -- Since `K₃ ∈ invIdealNeg g₀`, `g₀ * K₃ = K₃ * g₀`, wait: does `g₀` commute with `J'`?
    -- Actually `pure_spin_half_of_no_int_spin` returns `∃ g₀, ...` without exposing `g₀ = exp(2π K₃)`!
    -- So build `g₀' := expIso (2 * Real.pi • K₃)` directly? No: `hK3_ideal` already holds for `g₀`,
    -- and wait — we can prove `g₀ = expIso (2 * Real.pi • K₃)` directly OR check if `g₀` is already
    -- `exp(2π K₃)`! Wait: `(2 • K₃) ∈ invIdealNeg g₀` with `(2 • invRestrictNeg g₀ hg2 K₃)² = -1`
    -- forces `exp(π • (2 • K₃))` to act as `+1` on `invPosSubspace g₀` (since `K₃|_{Y_+} = 0`!) and
    -- as `-1` on `invNegSubspace g₀` (since `(2 • K₃|_{Y_-})² = -1` ⇒ `exp(π (2 K₃)) = -1`!),
    -- so `g₀ = exp(2π K₃)` IDENTICALLY!
    have hg₀_eq_exp : (g₀ : W' →L[ℝ] W') = NormedSpace.exp ((2 * Real.pi) • K₃) := by
      have hpos : ∀ w ∈ invPosSubspace g₀, NormedSpace.exp ((2 * Real.pi) • K₃) w = w := fun w hw => by
        have hpow : ∀ n : ℕ, (((2 * Real.pi) • K₃) ^ (n + 1)) w = 0 := fun n => by
          rw [pow_succ, mul_apply_eq_comp, smul_apply,
            hK3_ideal.2 w hw, smul_zero, map_zero]
        have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((2 * Real.pi) • K₃)).map
          (ContinuousLinearMap.apply ℝ W' w).toAddMonoidHom
          (ContinuousLinearMap.apply ℝ W' w).continuous
        have h1 : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ((((2 * Real.pi) • K₃) ^ n) w)) w := by
          refine (hasSum_ite_eq 0 w).congr_fun fun n => ?_
          cases n with
          | zero => simp
          | succ n => simp [hpow n]
        exact hsum.unique h1
      have : CompleteSpace (invNegSubspace g₀) := (isClosed_invNegSubspace g₀).completeSpace_coe
      have hneg : ∀ w : invNegSubspace g₀, NormedSpace.exp ((2 * Real.pi) • K₃) w.1 = -w.1 := fun w =>
        exp_pi_apply_of_intertwine_sq_neg_one (invNegSubspace g₀).subtypeL hK3_neg_sq
          (S := (2 * Real.pi) • K₃) (fun u => by
            change Real.pi • ((2 : ℝ) • (invRestrictNeg g₀ hg2 K₃ u).1) = (2 * Real.pi) • K₃ u.1
            rw [invRestrictNeg_apply_of_comm hg2 hK3_ideal.1.2, smul_smul]; congr 1; ring) w
      ext w
      have hw_split : w = invProjPos g₀ w + invProjNeg g₀ w := by
        change w = (1 / 2 : ℝ) • (w + g₀ w) + (1 / 2 : ℝ) • (w - g₀ w)
        rw [smul_add, smul_sub]
        have : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • w = w := by rw [← add_smul]; norm_num
        calc w = (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • w := this.symm
          _ = _ := by abel
      have hPmem : invProjPos g₀ w ∈ invPosSubspace g₀ :=
        (mem_invPosSubspace_iff g₀ _).2 (by
          change g₀ ((1 / 2 : ℝ) • (w + g₀ w)) = (1 / 2 : ℝ) • (w + g₀ w)
          rw [map_smul, map_add, hg2, add_comm])
      have hNmem : invProjNeg g₀ w ∈ invNegSubspace g₀ :=
        (mem_invNegSubspace_iff g₀ _).2 (by
          change g₀ ((1 / 2 : ℝ) • (w - g₀ w)) = -((1 / 2 : ℝ) • (w - g₀ w))
          rw [map_smul, map_sub, hg2, ← smul_neg, neg_sub])
      conv_lhs => rw [hw_split]
      conv_rhs => rw [hw_split]
      rw [map_add, map_add]
      change g₀ (invProjPos g₀ w) + g₀ (invProjNeg g₀ w) = _
      rw [(mem_invPosSubspace_iff g₀ _).1 hPmem, (mem_invNegSubspace_iff g₀ _).1 hNmem,
        hpos _ hPmem, hneg ⟨_, hNmem⟩]
    have hg₀_J : (g₀ : W' →L[ℝ] W') * J' = J' * (g₀ : W' →L[ℝ] W') := by
      rw [hg₀_eq_exp]
      exact Commute.exp_left (Commute.smul_left (sub_eq_zero.1 hK₃.1.2) (2 * Real.pi))
    have h2K3_ideal : (2 : ℝ) • K₃ ∈ invIdealNeg g₀ := by
      refine ⟨⟨isExpSkewHermitian_smul 2 hK₃.1.1, ?_⟩, fun y hy => by simp [hK3_ideal.2 y hy]⟩
      rw [mul_smul_comm, smul_mul_assoc, hK3_ideal.1.2]
    have h2K3_J : opBracket ((2 : ℝ) • K₃) J' = 0 := by
      apply sub_eq_zero.2; rw [smul_mul_assoc, mul_smul_comm, sub_eq_zero.1 hK₃.1.2]
    have h2K3_neg_sq : invRestrictNeg g₀ hg2 ((2 : ℝ) • K₃) * invRestrictNeg g₀ hg2 ((2 : ℝ) • K₃) = -1 := by
      have heq : invRestrictNeg g₀ hg2 ((2 : ℝ) • K₃) = (2 : ℝ) • invRestrictNeg g₀ hg2 K₃ := by
        ext u; simp [invRestrictNeg]
      rw [heq]; exact hK3_neg_sq
    exact hkill_from_Kstar hInf' hΛ hLT' hNonEuc' hJ'_skew hJ'_sq (hgC_uit_c c) g₀ hg2
      hg_ne_id hg_ne_neg hg₀_J ((2 : ℝ) • K₃) h2K3_ideal h2K3_J h2K3_neg_sq

end ComplexTheoremB4B

/-! ## Section 4: Theorem B5 (Dyadic Slice Reduction to a Pure Spin-1/2 Quaternionic Involution) -/

section QuaternionicReductionB5

/-- Elementary `SO(3)` rotation aligning `(0, 0, 1)` with any unit vector `n : Fin 3 → ℝ`
(`n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1`), producing an orthonormal positively oriented frame
`(u, v, n)` in `ℝ³` (`u × v = n`, `v × n = u`, `n × u = v`). -/
theorem exists_so3_frame_with_third (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    ∃ u v : Fin 3 → ℝ,
      (u 1 * v 2 - u 2 * v 1 = n 0 ∧ u 2 * v 0 - u 0 * v 2 = n 1 ∧ u 0 * v 1 - u 1 * v 0 = n 2) ∧
      (v 1 * n 2 - v 2 * n 1 = u 0 ∧ v 2 * n 0 - v 0 * n 2 = u 1 ∧ v 0 * n 1 - v 1 * n 0 = u 2) ∧
      (n 1 * u 2 - n 2 * u 1 = v 0 ∧ n 2 * u 0 - n 0 * u 2 = v 1 ∧ n 0 * u 1 - n 1 * u 0 = v 2) := by
  by_cases h12 : n 0 = 0 ∧ n 1 = 0
  · rcases h12 with ⟨h0, h1⟩
    rw [h0, h1] at hn
    have h2 : n 2 = 1 ∨ n 2 = -1 := sq_eq_one_iff.1 (by linarith)
    rcases h2 with hpos | hneg
    · refine ⟨![1, 0, 0], ![0, 1, 0], ?_, ?_, ?_⟩ <;> simp [h0, h1, hpos]
    · refine ⟨![1, 0, 0], ![0, -1, 0], ?_, ?_, ?_⟩ <;> simp [h0, h1, hneg]
  · set r : ℝ := Real.sqrt (n 0 ^ 2 + n 1 ^ 2)
    have hr_sq : r ^ 2 = n 0 ^ 2 + n 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hr_pos : 0 < r := by
      apply Real.sqrt_pos.2
      by_contra hle; push Not at hle
      have h0 : n 0 = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)])
      have h1 : n 1 = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)])
      exact h12 ⟨h0, h1⟩
    let u : Fin 3 → ℝ := ![-n 1 / r, n 0 / r, 0]
    let v : Fin 3 → ℝ := ![-(n 0 * n 2) / r, -(n 1 * n 2) / r, r]
    refine ⟨u, v, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · dsimp [u, v]; field_simp [hr_pos.ne']; ring
    · dsimp [u, v]; field_simp [hr_pos.ne']; ring
    · dsimp [u, v]; field_simp [hr_pos.ne']; rw [hr_sq]; ring
    · dsimp [u, v]; field_simp [hr_pos.ne']; rw [hr_sq]; linear_combination -n 1 * hn
    · dsimp [u, v]; field_simp [hr_pos.ne']; rw [hr_sq]; linear_combination n 0 * hn
    · dsimp [u, v]; field_simp [hr_pos.ne']; ring
    · dsimp [u, v]; field_simp [hr_pos.ne']; ring
    · dsimp [u, v]; field_simp [hr_pos.ne']; ring
    · dsimp [u, v]; field_simp [hr_pos.ne']; rw [hr_sq]; ring

set_option maxHeartbeats 1600000 in
/-- **Theorem B5 (Reduction to a Pure Spin-1/2 Quaternionic Involution).**
Given the thirteen auxiliary results, every infinite-dimensional non-Euclidean real
`Λ`-LT Banach space `X` (`1 ≤ Λ`) yields an
infinite-dimensional strictly non-Euclidean real `Λ_*`-LT Banach space `Y_*` with a nontrivial
isometric involution `g_*` whose negative ideal contains three operators `J₁, J₂, J₃`
whose doubled restrictions act as quaternionic units (`q_a := 2 • ρ_-(J_a)`, `q_a² = -1`, `q₁ q₂ = q₃` cyclically)
on the infinite-dimensional strictly non-Euclidean `Λ_-`-LT summand `invNegSubspace g_*`. -/
theorem exists_quaternionic_involution_of_nonEuclidean
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hInf : ¬ Module.Finite ℝ X)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hLT : IsLipschitzTransitive X Λ)
    (hNonEuc : ¬ IsIsometricToHilbert ℝ X)
    (hL6 : BoundedBelowDimStatement.{u})
    (hUC : UMSTImpliesUniformlyConvex.{u})
    (hLTAnalytic : LTNormAnalytic.{u})
    (hLumer : LumerSkewHermitian.{u})
    (hSinclair : SinclairSpectralRadius.{u})
    (hBCH : DynkinBCHClosure.{u})
    (hAuerbach : AuerbachMazurFiniteDimMT.{u})
    (hSpecProj : SpectralProjectionSelfAdjoint.{u})
    (hDixmier : DixmierAbelianUnitarization.{u})
    (hLorch : LorchReflexiveMeanErgodic.{u})
    (hPW_su2 : PeterWeylSU2CasimirDensity.{u})
    (hJohn : JohnEllipsoidContact)
    (hArv : ArvesonSpectralSubspaceAdditivity.{u}) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (Λstar : ℝ) (_ : 1 ≤ Λstar) (_ : IsLipschitzTransitive Y Λstar)
      (_ : ¬ Module.Finite ℝ Y) (_ : ¬ IsIsometricToHilbert ℝ Y)
      (g : Y ≃ₗᵢ[ℝ] Y) (hg2 : ∀ y, g (g y) = y),
      g ≠ 1 ∧ (g : Y →L[ℝ] Y) ≠ -1 ∧
      ¬ Module.Finite ℝ (invNegSubspace g) ∧
      ¬ IsIsometricToHilbert ℝ (invNegSubspace g) ∧
      (∃ Λm : ℝ, 1 ≤ Λm ∧ IsLipschitzTransitive (invNegSubspace g) Λm) ∧
      ∃ (J₁ J₂ J₃ : Y →L[ℝ] Y),
        J₁ ∈ invIdealNeg g ∧ J₂ ∈ invIdealNeg g ∧ J₃ ∈ invIdealNeg g ∧
        let q₁ := (2 : ℝ) • invRestrictNeg g hg2 J₁
        let q₂ := (2 : ℝ) • invRestrictNeg g hg2 J₂
        let q₃ := (2 : ℝ) • invRestrictNeg g hg2 J₃
        q₁ * q₁ = -1 ∧ q₂ * q₂ = -1 ∧ q₃ * q₃ = -1 ∧
        q₁ * q₂ = q₃ ∧ q₂ * q₃ = q₁ ∧ q₃ * q₁ = q₂ := by
  have : UniformConvexSpace X := uniformConvexSpace_of_lt hΛ hLT hUC
  have : UniformConvexSpace (iterBanach X .nil).carrier := uniformConvexSpace_of_lt hΛ hLT hUC
  have : Nontrivial X := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have : Subsingleton X := hsub
    exact hInf Module.Finite.of_finite
  obtain ⟨x₀', hx₀'⟩ := exists_ne (0 : X)
  set x₀ : X := ‖x₀'‖⁻¹ • x₀'
  have hx₀ : ‖x₀‖ = 1 := by
    have hp : 0 < ‖x₀'‖ := norm_pos_iff.2 hx₀'
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
  -- Step 1: Run **Theorem B3(4) Part 1** on `ZSet`!
  obtain ⟨c, J₁, J₂, J₃, hJ₁, hJ₂, hJ₃, hJ₃_ne, hbr₁₂, hbr₂₃, hbr₃₁⟩ :=
    su2_in_isotropy_of_ultra_wot_family hInf hΛ hLT hNonEuc hx₀
      (fun c' => ZSet (iterBanach X c').carrier)
      (fun c' => isNormClosedLieSubalgebra_ZSet hLumer)
      (fun c' => isWOTClosed_ZSet hLumer)
      (fun _ _ h => h)
      (fun _ 𝒰 _ K hK hKm => BanachUltrapower.isExpSkewHermitian_ultraCLM (𝒰 := 𝒰) K hK hKm)
      hΛ (isUniformInfTransitive_ZSet_of_lt hLT hLumer)
      hL6 hUC hLTAnalytic hLumer hBCH hSpecProj hDixmier hLorch hPW_su2 hJohn hSinclair hArv
  set Y := (iterBanach X c).carrier
  set x : Y := iterPoint x₀ c
  have hx : ‖x‖ = 1 := iterPoint_norm hx₀ c
  have hInfY : ¬ Module.Finite ℝ Y := iterBanach_not_finite hInf c
  have hLTY : IsLipschitzTransitive Y Λ := iterBanach_isLipschitzTransitive (by linarith) hLT c
  have hNonEucY : ¬ IsIsometricToHilbert ℝ Y := iterBanach_not_hilbert hNonEuc c
  have : UniformConvexSpace Y := uniformConvexSpace_of_lt hΛ hLTY hUC
  have hFY : ContDiffOn ℝ ⊤ (halfSq Y) {y : Y | y ≠ 0} := contDiffOn_halfSq hΛ hLTY hLTAnalytic
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  obtain ⟨fJY, hfJY, -⟩ := lt_exists_J hLTY
  have hd1Y : d1F Y x x = 1 := by
    rw [d1F_eq_norm_smul_J hLTY hfJY hx0, hx, inv_one, one_smul, one_smul]
    exact (hfJY x hx).2
  obtain ⟨OY⟩ := exists_oscData hΛ hLTY hFY hx
  by_cases hHasInt : ∃ r : ℕ, 1 ≤ r ∧
      casimirSubspace ((2 : ℝ) • OY.skewPart hd1Y J₁) ((2 : ℝ) • OY.skewPart hd1Y J₂)
        ((2 : ℝ) • OY.skewPart hd1Y J₃) (2 * r) ≠ ⊥
  · -- Case (b): Dyadic slice reduction + `involution_ideal_dim_neg` + B4(B) kill of `dim = 1`!
    obtain ⟨Ystar, hCstar, hxstar, hJ3star, k, hInfstar, hNEstar, ⟨Λstar, hΛstar, hLTstar⟩,
      _, hJstar_skew, hJstar_x₀, hg2, hg_ne_id, hg_ne_neg, hJstar_ideal, hJstar_neg_sq⟩ :=
      dyadic_slice_of_su2_integer_spin hInfY hΛ hLTY hNonEucY hx hd1Y OY hJ₁ hJ₂ hJ₃
        hbr₁₂ hbr₂₃ hbr₃₁ hHasInt hUC hLTAnalytic hLumer hBCH hAuerbach hSpecProj hPW_su2
    let Jstar : Ystar →L[ℝ] Ystar :=
      ((2 ^ k : ℝ)⁻¹ : ℝ) • ((J₃.comp Ystar.subtypeL).codRestrict Ystar hJ3star)
    let gstar : Ystar ≃ₗᵢ[ℝ] Ystar :=
      expIso (isExpSkewHermitian_smul Real.pi hJstar_skew)
    have hdimStar : 1 < Module.rank ℝ Ystar := by
      by_contra hle; push Not at hle; exact hInfstar (finite_of_rank_le_one hle)
    obtain ⟨_, ⟨hInfNeg, hNEneg, ⟨Λm, hΛm, hLTNeg⟩⟩⟩ :=
      involution_eigenspace_lt_nonEuc hInfstar hΛstar hLTstar hNEstar gstar hg2 hg_ne_id hg_ne_neg
        hUC hLTAnalytic hLumer hBCH hAuerbach hSpecProj
    have : CompleteSpace (invNegSubspace gstar) := (isClosed_invNegSubspace gstar).completeSpace_coe
    have : Nontrivial (invNegSubspace gstar) := by
      by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
      have : Subsingleton (invNegSubspace gstar) := hsub
      exact hInfNeg (Module.Finite.iff_fg.2 ⟨∅, by
        rw [Finset.coe_empty, Submodule.span_empty]; ext v
        simp only [Submodule.mem_bot]
        exact ⟨fun hv => hv.symm ▸ Submodule.zero_mem _, fun hv =>
          congrArg (fun u : invNegSubspace gstar => u.1) (Subsingleton.elim ⟨v, hv⟩ 0)⟩⟩)
    have hJstar_ne0 : Jstar ≠ 0 := by
      intro h0
      have h1 : invRestrictNeg gstar hg2 Jstar = 0 := by ext w; simp [invRestrictNeg, h0]
      rw [h1, zero_mul] at hJstar_neg_sq
      obtain ⟨u, hu⟩ := exists_ne (0 : invNegSubspace gstar)
      have h2 := DFunLike.congr_fun hJstar_neg_sq u
      simp only [zero_apply, neg_apply,
        one_apply_eq_self] at h2
      exact hu (neg_eq_zero.1 h2.symm)
    -- Apply Theorem A4.1(3) (`involution_ideal_dim_neg`) to `(Ystar, gstar)`!
    obtain ⟨hIfin, hIdim⟩ := involution_ideal_dim_neg hdimStar hΛstar hLTstar hNEstar gstar hg2
      hg_ne_id hg_ne_neg hUC hLTAnalytic hLumer hSinclair hBCH hAuerbach hSpecProj hL6
    let hI_lie : IsNormClosedLieSubalgebra (invIdealNeg gstar) :=
      isNormClosedLieSubalgebra_invIdealNeg gstar hLumer
    have : Module.Finite ℝ (lieSubmodule (invIdealNeg gstar) hI_lie) := hIfin
    rcases hIdim with hdim0 | ⟨hdim1, _⟩ | ⟨hdim3, e₁, e₂, e₃, he₁, he₂, he₃, he_lin, he12, he23, he31⟩
    · -- `dim = 0` contradicts `Jstar ∈ invIdealNeg gstar \ {0}`!
      exfalso
      have : Subsingleton (lieSubmodule (invIdealNeg gstar) hI_lie) :=
        Module.finrank_zero_iff.1 hdim0
      have h0 : (⟨Jstar, hJstar_ideal⟩ : lieSubmodule (invIdealNeg gstar) hI_lie) = 0 :=
        Subsingleton.elim _ _
      exact hJstar_ne0 (congrArg Subtype.val h0)
    · -- `dim = 1` contradicts **Theorem B4 Part B** on `invNegSubspace gstar`!
      exfalso
      -- Every `S ∈ invEvenZ gstar` commutes with `Jstar` (1D ideal of `Z_+(gstar)` is central)!
      have hJstar_central : ∀ S ∈ invEvenZ gstar, opBracket S Jstar = 0 := by
        intro S hS
        have hbr_mem : opBracket S Jstar ∈ invIdealNeg gstar := by
          have hE := isNormClosedLieSubalgebra_invEvenZ gstar hLumer
          refine ⟨hE.2.2.2.2 S hS Jstar hJstar_ideal.1, fun y hy => ?_⟩
          have hSy_pos : S y ∈ invPosSubspace gstar := by
            rw [mem_invPosSubspace_iff]
            have h1 := DFunLike.congr_fun hS.2 y
            change gstar (S y) = S (gstar y) at h1
            rwa [(mem_invPosSubspace_iff gstar _).1 hy] at h1
          change S (Jstar y) - Jstar (S y) = 0
          rw [hJstar_ideal.2 y hy, map_zero, hJstar_ideal.2 (S y) hSy_pos, sub_self]
        -- Since `finrank = 1` and `Jstar ≠ 0`, `opBracket S Jstar = c • Jstar` for some `c : ℝ`.
        have hspan_top : Submodule.span ℝ {(⟨Jstar, hJstar_ideal⟩ : lieSubmodule (invIdealNeg gstar) hI_lie)} = ⊤ := by
          refine Submodule.eq_top_of_finrank_eq ?_
          rw [finrank_span_singleton (fun h => hJstar_ne0 (congrArg Subtype.val h)), hdim1]
        have hmem : (⟨opBracket S Jstar, hbr_mem⟩ : lieSubmodule (invIdealNeg gstar) hI_lie) ∈
            Submodule.span ℝ {⟨Jstar, hJstar_ideal⟩} := hspan_top ▸ Submodule.mem_top
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨lam, hlam⟩ := hmem
        have hbr_eq : opBracket S Jstar = lam • Jstar := (congrArg Subtype.val hlam).symm
        -- By the 2-line isometry norm bound, `exp(t S) Jstar exp(-t S) = exp(lam * t) • Jstar` has constant norm!
        have hlam0 : lam = 0 :=
          bracket_smul_eq_zero_of_isExpSkewHermitian hS.1 hJstar_ne0 hbr_eq
        rw [hbr_eq, hlam0, zero_smul ℝ Jstar]
      -- Now `Jneg := invRestrictNeg gstar hg2 Jstar` is an isometric complex structure on `invNegSubspace gstar`,
      -- and `Z_ℂ(invNegSubspace gstar)` is `Λstar`-UIT (via `gstar`-even averaging of `ZSet Ystar`)!
      let Jneg : invNegSubspace gstar →L[ℝ] invNegSubspace gstar := invRestrictNeg gstar hg2 Jstar
      have hJneg_skew : IsExpSkewHermitian Jneg :=
        isExpSkewHermitian_of_intertwine (invNegSubspace gstar).subtypeₗᵢ hJstar_skew
          (invRestrictNeg_apply_of_comm hg2 hJstar_ideal.1.2)
      have : UniformConvexSpace Ystar := uniformConvexSpace_of_lt hΛstar hLTstar hUC
      have hZ_uit := isUniformInfTransitive_ZSet_of_lt hLTstar hLumer
      have hZ_lie := isNormClosedLieSubalgebra_ZSet (E := Ystar) hLumer
      let gNeg : Set (invNegSubspace gstar →L[ℝ] invNegSubspace gstar) :=
        {T | IsExpSkewHermitian T ∧ opBracket T Jneg = 0}
      have hgNeg_lie : IsNormClosedLieSubalgebra gNeg :=
        isNormClosedLieSubalgebra_commutant Jneg hLumer
      have hgNeg_uit : IsUniformInfTransitive gNeg Λstar := by
        intro u f hu hf hfu v hfv
        let PnegCod : Ystar →L[ℝ] invNegSubspace gstar :=
          (invProjNeg gstar).codRestrict (invNegSubspace gstar)
            fun w => (mem_invNegSubspace_iff gstar _).2 (by
              change gstar ((1 / 2 : ℝ) • (w - gstar w)) = -((1 / 2 : ℝ) • (w - gstar w))
              rw [map_smul, map_sub, hg2, ← smul_neg, neg_sub])
        let fU : StrongDual ℝ Ystar := f.comp PnegCod
        have hfU1 : ‖fU‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
          rw [one_mul]; calc ‖fU w‖ ≤ ‖f‖ * ‖invProjNeg gstar w‖ := f.le_opNorm _
            _ ≤ 1 * (‖invProjNeg gstar‖ * ‖w‖) :=
                mul_le_mul hf ((invProjNeg gstar).le_opNorm w) (norm_nonneg _) zero_le_one
            _ ≤ 1 * (1 * ‖w‖) := by gcongr; exact norm_invProjNeg_le gstar
            _ = ‖w‖ := by ring
        have hpu : invProjNeg gstar u.1 = u.1 := by
          have h1 := (mem_invNegSubspace_iff gstar _).1 u.2
          change (1 / 2 : ℝ) • (u.1 - gstar u.1) = u.1
          rw [h1, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
        have hpv : invProjNeg gstar v.1 = v.1 := by
          have h1 := (mem_invNegSubspace_iff gstar _).1 v.2
          change (1 / 2 : ℝ) • (v.1 - gstar v.1) = v.1
          rw [h1, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
        have hfUu : fU u.1 = 1 := by
          change f (PnegCod u.1) = 1
          have : PnegCod u.1 = u := Subtype.ext hpu
          rw [this]; exact hfu
        have hfUv : fU v.1 = 0 := by
          change f (PnegCod v.1) = 0
          have : PnegCod v.1 = v := Subtype.ext hpv
          rw [this]; exact hfv
        obtain ⟨S, hSZ, hSu, hSn⟩ := hZ_uit u.1 fU hu hfU1 hfUu v.1 hfUv
        let gS : Ystar →L[ℝ] Ystar := (gstar : Ystar →L[ℝ] Ystar) * S * (gstar : Ystar →L[ℝ] Ystar)
        have hgS_skew : IsExpSkewHermitian gS := by
          have hsymm : gstar.symm = gstar :=
            LinearIsometryEquiv.ext fun w => gstar.injective (by rw [gstar.apply_symm_apply, hg2])
          simpa [gS, hsymm] using isExpSkewHermitian_conj gstar hSZ
        let S_even : Ystar →L[ℝ] Ystar := (1 / 2 : ℝ) • (S + gS)
        have hSe_skew : IsExpSkewHermitian S_even :=
          hZ_lie.2.2.2.1 (1 / 2) _ (hZ_lie.2.2.1 _ hSZ _ hgS_skew)
        have hSe_g : (gstar : Ystar →L[ℝ] Ystar) * S_even = S_even * (gstar : Ystar →L[ℝ] Ystar) := by
          apply ContinuousLinearMap.ext; intro w
          change gstar ((1 / 2 : ℝ) • (S w + gstar (S (gstar w)))) =
            (1 / 2 : ℝ) • (S (gstar w) + gstar (S (gstar (gstar w))))
          rw [map_smul, map_add, hg2, hg2, add_comm]
        have hSe_J : opBracket S_even Jstar = 0 := hJstar_central S_even ⟨hSe_skew, hSe_g⟩
        let T : invNegSubspace gstar →L[ℝ] invNegSubspace gstar := invRestrictNeg gstar hg2 S_even
        have hT_skew : IsExpSkewHermitian T :=
          isExpSkewHermitian_of_intertwine (invNegSubspace gstar).subtypeₗᵢ hSe_skew
            (invRestrictNeg_apply_of_comm hg2 hSe_g)
        have hT_comm : opBracket T Jneg = 0 := by
          apply sub_eq_zero.2; apply ContinuousLinearMap.ext; intro w; apply Subtype.ext
          change (invRestrictNeg gstar hg2 S_even (invRestrictNeg gstar hg2 Jstar w)).1 =
            (invRestrictNeg gstar hg2 Jstar (invRestrictNeg gstar hg2 S_even w)).1
          rw [invRestrictNeg_apply_of_comm hg2 hSe_g, invRestrictNeg_apply_of_comm hg2 hJstar_ideal.1.2,
            invRestrictNeg_apply_of_comm hg2 hJstar_ideal.1.2, invRestrictNeg_apply_of_comm hg2 hSe_g]
          exact DFunLike.congr_fun (sub_eq_zero.1 hSe_J) w.1
        have hTu : T u = v := by
          apply Subtype.ext; rw [invRestrictNeg_apply_of_comm hg2 hSe_g]
          change (1 / 2 : ℝ) • (S u.1 + gstar (S (gstar u.1))) = v.1
          rw [(mem_invNegSubspace_iff gstar _).1 u.2, map_neg, hSu, map_neg,
            (mem_invNegSubspace_iff gstar _).1 v.2, neg_neg, ← two_smul ℝ, smul_smul]; norm_num
        have hTn : ‖T‖ ≤ Λstar * ‖v‖ := by
          have hgS_n : ‖gS‖ ≤ ‖S‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun w => by
            change ‖gstar (S (gstar w))‖ ≤ ‖S‖ * ‖w‖
            rw [gstar.norm_map]; exact (S.le_opNorm _).trans (by rw [gstar.norm_map])
          have hSe_n : ‖S_even‖ ≤ ‖S‖ := by
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun w => ?_
            change ‖(1 / 2 : ℝ) • (S w + gS w)‖ ≤ ‖S‖ * ‖w‖
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            have h1 : ‖S w + gS w‖ ≤ ‖S w‖ + ‖gS w‖ := norm_add_le _ _
            have h2 : ‖S w‖ ≤ ‖S‖ * ‖w‖ := S.le_opNorm w
            have h3 : ‖gS w‖ ≤ ‖S‖ * ‖w‖ :=
              (gS.le_opNorm w).trans (mul_le_mul_of_nonneg_right hgS_n (norm_nonneg w))
            linarith
          refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S_even) fun w => ?_).trans
            (hSe_n.trans hSn)
          change ‖(invRestrictNeg gstar hg2 S_even w).1‖ ≤ ‖S_even‖ * ‖w.1‖
          rw [invRestrictNeg_apply_of_comm hg2 hSe_g]; exact S_even.le_opNorm w.1
        exact ⟨T, ⟨hT_skew, hT_comm⟩, hTu, hTn⟩
      exact hNEneg (isIsometricToHilbert_of_complex_structure hInfNeg hΛm hLTNeg hJneg_skew
        hJstar_neg_sq hgNeg_lie (fun _ h => h.1) (fun _ h => h.2) hΛstar hgNeg_uit hL6 hUC
        hLTAnalytic hLumer hSinclair hBCH hAuerbach hSpecProj hDixmier hLorch hPW_su2 hJohn hArv)
    · -- `dim = 3`: Rotate `su(2)` basis `(e₁, e₂, e₃)` so `Jstar = r • e₃'`, then force pure spin-1/2
      -- on `Hneg ≤ Ostar.HV` via `su2_weight_eigvec_exists` + `p15_lie_newton_schulz_and_nmax_and_dyadic.2.2.2`!
      let eI : Fin 3 → lieSubmodule (invIdealNeg gstar) hI_lie :=
        ![⟨e₁, he₁⟩, ⟨e₂, he₂⟩, ⟨e₃, he₃⟩]
      have heI_lin : LinearIndependent ℝ eI := by
        rw [Fintype.linearIndependent_iff]; intro a ha
        exact Fintype.linearIndependent_iff.1 he_lin a (by
          have h := congrArg Subtype.val ha; simpa [eI, Fin.sum_univ_three] using h)
      have hspan_top : Submodule.span ℝ (Set.range eI) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card heI_lin, Fintype.card_fin, hdim3])
      have hJ_mem : (⟨Jstar, hJstar_ideal⟩ : lieSubmodule (invIdealNeg gstar) hI_lie) ∈
          Submodule.span ℝ (Set.range eI) := hspan_top ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hJ_mem
      obtain ⟨c_vec, hc_vec⟩ := hJ_mem
      have hJ_comb : Jstar = c_vec 0 • e₁ + c_vec 1 • e₂ + c_vec 2 • e₃ := by
        have := congrArg Subtype.val hc_vec
        simpa [eI, Fin.sum_univ_three] using this.symm
      set r : ℝ := Real.sqrt (c_vec 0 ^ 2 + c_vec 1 ^ 2 + c_vec 2 ^ 2)
      have hr_pos : 0 < r := by
        apply Real.sqrt_pos.2; by_contra hle; push Not at hle
        have h0 : c_vec 0 = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (c_vec 0), sq_nonneg (c_vec 1), sq_nonneg (c_vec 2)])
        have h1 : c_vec 1 = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (c_vec 0), sq_nonneg (c_vec 1), sq_nonneg (c_vec 2)])
        have h2 : c_vec 2 = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (c_vec 0), sq_nonneg (c_vec 1), sq_nonneg (c_vec 2)])
        rw [h0, h1, h2] at hJ_comb; simp at hJ_comb; exact hJstar_ne0 hJ_comb
      let n_vec : Fin 3 → ℝ := fun i => c_vec i / r
      have hn_unit : n_vec 0 ^ 2 + n_vec 1 ^ 2 + n_vec 2 ^ 2 = 1 := by
        have hr_sq : r ^ 2 = c_vec 0 ^ 2 + c_vec 1 ^ 2 + c_vec 2 ^ 2 := Real.sq_sqrt (by positivity)
        dsimp [n_vec]; field_simp [hr_pos.ne']; linarith
      obtain ⟨u_vec, v_vec, huv, hvn, hnu⟩ := exists_so3_frame_with_third n_vec hn_unit
      let f₁ : Ystar →L[ℝ] Ystar := u_vec 0 • e₁ + u_vec 1 • e₂ + u_vec 2 • e₃
      let f₂ : Ystar →L[ℝ] Ystar := v_vec 0 • e₁ + v_vec 1 • e₂ + v_vec 2 • e₃
      let f₃ : Ystar →L[ℝ] Ystar := n_vec 0 • e₁ + n_vec 1 • e₂ + n_vec 2 • e₃
      have hcomb_mem : ∀ a : Fin 3 → ℝ, a 0 • e₁ + a 1 • e₂ + a 2 • e₃ ∈ invIdealNeg gstar := fun a =>
        hI_lie.2.2.1 _ (hI_lie.2.2.1 _ (hI_lie.2.2.2.1 _ _ he₁) _ (hI_lie.2.2.2.1 _ _ he₂)) _
          (hI_lie.2.2.2.1 _ _ he₃)
      have hf₁ : f₁ ∈ invIdealNeg gstar := hcomb_mem u_vec
      have hf₂ : f₂ ∈ invIdealNeg gstar := hcomb_mem v_vec
      have hf₃ : f₃ ∈ invIdealNeg gstar := hcomb_mem n_vec
      have hJ_eq_rf3 : Jstar = r • f₃ := by
        dsimp [f₃, n_vec]; rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
          mul_div_cancel₀ _ hr_pos.ne', mul_div_cancel₀ _ hr_pos.ne', mul_div_cancel₀ _ hr_pos.ne',
          ← hJ_comb]
      have hbr_cross : ∀ (a b : Fin 3 → ℝ),
          opBracket (a 0 • e₁ + a 1 • e₂ + a 2 • e₃) (b 0 • e₁ + b 1 • e₂ + b 2 • e₃) =
            (a 1 * b 2 - a 2 * b 1) • e₁ + (a 2 * b 0 - a 0 * b 2) • e₂ +
              (a 0 * b 1 - a 1 * b 0) • e₃ := fun a b => by
        have hanti : ∀ A B : Ystar →L[ℝ] Ystar, opBracket A B = -opBracket B A := fun A B => by
          simp [opBracket]
        have hself : ∀ A : Ystar →L[ℝ] Ystar, opBracket A A = 0 := fun A => by simp [opBracket]
        have h21 : opBracket e₂ e₁ = -e₃ := by rw [hanti, he12]
        have h32 : opBracket e₃ e₂ = -e₁ := by rw [hanti, he23]
        have h13 : opBracket e₁ e₃ = -e₂ := by rw [hanti, he31]
        -- Expand `opBracket` bilinearly!
        have hbil1 : ∀ (X₁ X₂ Y₁ : Ystar →L[ℝ] Ystar),
            opBracket (X₁ + X₂) Y₁ = opBracket X₁ Y₁ + opBracket X₂ Y₁ := fun X₁ X₂ Y₁ => by
          simp only [opBracket, add_mul, mul_add]; abel
        have hbil2 : ∀ (X₁ Y₁ Y₂ : Ystar →L[ℝ] Ystar),
            opBracket X₁ (Y₁ + Y₂) = opBracket X₁ Y₁ + opBracket X₁ Y₂ := fun X₁ Y₁ Y₂ => by
          simp only [opBracket, add_mul, mul_add]; abel
        have hsm1 : ∀ (c : ℝ) (X Y : Ystar →L[ℝ] Ystar),
            opBracket (c • X) Y = c • opBracket X Y := fun c X Y => by
          simp [opBracket, smul_sub]
        have hsm2 : ∀ (c : ℝ) (X Y : Ystar →L[ℝ] Ystar),
            opBracket X (c • Y) = c • opBracket X Y := fun c X Y => by
          simp [opBracket, smul_sub]
        simp only [hbil1, hbil2, hsm1, hsm2,
          hself, he12, he23, he31, h21, h32, h13, smul_zero, smul_neg, smul_smul,
          add_zero, zero_add]
        simp only [sub_smul]; abel
      have hf12 : opBracket f₁ f₂ = f₃ := by rw [hbr_cross, huv.1, huv.2.1, huv.2.2]
      have hf23 : opBracket f₂ f₃ = f₁ := by rw [hbr_cross, hvn.1, hvn.2.1, hvn.2.2]
      have hf31 : opBracket f₃ f₁ = f₂ := by rw [hbr_cross, hnu.1, hnu.2.1, hnu.2.2]
      -- Build `OscData` at `xstar := ⟨x₀, hxstar⟩` on `Ystar`; `invIdealNeg gstar` fixes `xstar`,
      -- so `k_a := 2 • blockA f_a` restricts to a skew-adjoint `su(2)` triple on `Hneg ≤ Ostar.HV`!
      have : UniformConvexSpace Ystar := uniformConvexSpace_of_lt hΛstar hLTstar hUC
      have hFstar : ContDiffOn ℝ ⊤ (halfSq Ystar) {y : Ystar | y ≠ 0} :=
        contDiffOn_halfSq hΛstar hLTstar hLTAnalytic
      set xstar : Ystar := ⟨x, hxstar⟩
      have hxstar1 : ‖xstar‖ = 1 := hx
      have hxstar0 : xstar ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
      obtain ⟨fJstar, hfJstar, -⟩ := lt_exists_J hLTstar
      have hd1star : d1F Ystar xstar xstar = 1 := by
        rw [d1F_eq_norm_smul_J hLTstar hfJstar hxstar0, hxstar1, inv_one, one_smul, one_smul]
        exact (hfJstar xstar hxstar1).2
      obtain ⟨Ostar⟩ := exists_oscData hΛstar hLTstar hFstar hxstar1
      have hgxstar : gstar xstar = xstar :=
        expIso_fix_of_zero (isExpSkewHermitian_smul Real.pi hJstar_skew)
          (by change Real.pi • Jstar ⟨x, hxstar⟩ = 0; rw [hJstar_x₀, smul_zero])
      have hxstar_pos : xstar ∈ invPosSubspace gstar := (mem_invPosSubspace_iff gstar _).2 hgxstar
      have hf_iso : ∀ S ∈ invIdealNeg gstar, S ∈ isotropySet (ZSet Ystar) xstar := fun S hS =>
        ⟨hS.1.1, hS.2 xstar hxstar_pos⟩
      have hg_d1 : ∀ u : Ystar, d1F Ystar xstar (gstar u) = d1F Ystar xstar u := fun u => by
        have h := d1F_iso hFstar gstar hxstar0 u; rwa [hgxstar] at h
      have hd1_neg0 : ∀ u : Ystar, gstar u = -u → d1F Ystar xstar u = 0 := fun u hu => by
        have h := hg_d1 u; rw [hu, map_neg] at h; linarith
      let Gstar : Ostar.HV →L[ℝ] Ostar.HV :=
        (Ostar.projV hd1star).comp ((gstar : Ystar →L[ℝ] Ystar).comp
          ((LinearMap.ker (d1F Ystar xstar : Ystar →ₗ[ℝ] ℝ)).subtypeL.comp
            Ostar.eV.symm.toContinuousLinearMap))
      have hG_val : ∀ a : Ostar.HV, (Ostar.eV.symm (Gstar a)).1 = gstar (Ostar.eV.symm a).1 := fun a => by
        change (Ostar.eV.symm (Ostar.projV hd1star (gstar (Ostar.eV.symm a).1))).1 = _
        have ha0 : d1F Ystar xstar (Ostar.eV.symm a).1 = 0 := (Ostar.eV.symm a).2
        rw [Ostar.coe_symm_projV hd1star, hg_d1, ha0, zero_smul, sub_zero]
      let Hneg : Submodule ℝ Ostar.HV :=
        LinearMap.ker ((Gstar + 1 : Ostar.HV →L[ℝ] Ostar.HV) : Ostar.HV →ₗ[ℝ] Ostar.HV)
      have : CompleteSpace Hneg := (ContinuousLinearMap.isClosed_ker _).completeSpace_coe
      have hA_Hneg : ∀ S ∈ invIdealNeg gstar, ∀ a : Hneg,
          ((2 : ℝ) • Ostar.blockA hd1star S) a.1 ∈ Hneg ∧
          (Ostar.eV.symm (((2 : ℝ) • Ostar.blockA hd1star S) a.1)).1 = (2 : ℝ) • S (Ostar.eV.symm a.1).1 := by
        intro S hS a
        have ha_g : gstar (Ostar.eV.symm a.1).1 = -(Ostar.eV.symm a.1).1 := by
          have haG : Gstar a.1 = -a.1 := eq_neg_of_add_eq_zero_left a.2
          rw [← hG_val, haG, map_neg, Submodule.coe_neg]
        have hSa_g : gstar (S (Ostar.eV.symm a.1).1) = -S (Ostar.eV.symm a.1).1 := by
          have := DFunLike.congr_fun hS.1.2 (Ostar.eV.symm a.1).1
          change gstar (S (Ostar.eV.symm a.1).1) = S (gstar (Ostar.eV.symm a.1).1) at this
          rw [this, ha_g, map_neg]
        have hval : (Ostar.eV.symm (((2 : ℝ) • Ostar.blockA hd1star S) a.1)).1 = (2 : ℝ) • S (Ostar.eV.symm a.1).1 := by
          rw [smul_apply, map_smul, Submodule.coe_smul_of_tower,
            Ostar.blockA_apply, Ostar.coe_symm_projV hd1star, hd1_neg0 _ hSa_g, zero_smul, sub_zero]
        refine ⟨?_, hval⟩
        change Gstar (((2 : ℝ) • Ostar.blockA hd1star S) a.1) + ((2 : ℝ) • Ostar.blockA hd1star S) a.1 = 0
        apply Ostar.eV.symm.injective; apply Subtype.ext
        rw [map_add, Submodule.coe_add, hG_val, hval, map_smul, hSa_g, smul_neg, neg_add_cancel]; simp
      let mkK (S : Ystar →L[ℝ] Ystar) (hS : S ∈ invIdealNeg gstar) : Hneg →L[ℝ] Hneg :=
        (((2 : ℝ) • Ostar.blockA hd1star S).comp Hneg.subtypeL).codRestrict Hneg (fun a => (hA_Hneg S hS a).1)
      have hmkK_val : ∀ (S : Ystar →L[ℝ] Ystar) (hS : S ∈ invIdealNeg gstar) (a : Hneg),
          (Ostar.eV.symm (mkK S hS a).1).1 = (2 : ℝ) • S (Ostar.eV.symm a.1).1 :=
        fun S hS a => (hA_Hneg S hS a).2
      let k₁ := mkK f₁ hf₁; let k₂ := mkK f₂ hf₂; let k₃ := mkK f₃ hf₃
      have hktrip : IsSU2Triple k₁ k₂ k₃ := by
        have hsk : ∀ (S : Ystar →L[ℝ] Ystar) (hS : S ∈ invIdealNeg gstar), (mkK S hS)† = -mkK S hS := by
          intro S hS; apply ContinuousLinearMap.ext; intro a; apply ext_inner_right ℝ; intro b
          rw [ContinuousLinearMap.adjoint_inner_left]
          change ⟪a.1, (2 : ℝ) • Ostar.blockA hd1star S b.1⟫_ℝ = ⟪-((2 : ℝ) • Ostar.blockA hd1star S a.1), b.1⟫_ℝ
          rw [inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
            Ostar.isotropy_skewAdjoint hLTstar hFstar hxstar0 hd1star hS.1.1 (hS.2 xstar hxstar_pos),
            neg_apply, inner_neg_left, inner_neg_left, inner_smul_left,
            RCLike.conj_to_real]; ring
        have hbr : ∀ (A B C : Ystar →L[ℝ] Ystar) (hA : A ∈ invIdealNeg gstar)
            (hB : B ∈ invIdealNeg gstar) (hC : C ∈ invIdealNeg gstar),
            opBracket A B = C → opBracket (mkK A hA) (mkK B hB) = (2 : ℝ) • mkK C hC := by
          intro A B C hA hB hC hAB
          apply ContinuousLinearMap.ext; intro a; apply Subtype.ext
          apply Ostar.eV.symm.injective; apply Subtype.ext
          change (Ostar.eV.symm ((mkK A hA (mkK B hB a)).1 - (mkK B hB (mkK A hA a)).1)).1 =
            (Ostar.eV.symm ((2 : ℝ) • (mkK C hC a).1)).1
          rw [map_sub, Submodule.coe_sub, map_smul, Submodule.coe_smul_of_tower,
            hmkK_val A hA, hmkK_val B hB, hmkK_val B hB, hmkK_val A hA, hmkK_val C hC,
            map_smul, map_smul, smul_smul, smul_smul, smul_smul, ← smul_sub]
          have h1 := DFunLike.congr_fun hAB (Ostar.eV.symm a.1).1
          change A (B (Ostar.eV.symm a.1).1) - B (A (Ostar.eV.symm a.1).1) = C (Ostar.eV.symm a.1).1 at h1
          rw [h1]
        exact ⟨hsk f₁ hf₁, hsk f₂ hf₂, hsk f₃ hf₃, hbr f₁ f₂ f₃ hf₁ hf₂ hf₃ hf12,
          hbr f₂ f₃ f₁ hf₂ hf₃ hf₁ hf23, hbr f₃ f₁ f₂ hf₃ hf₁ hf₂ hf31⟩
      -- On `Hneg`, `k₃ * k₃ = -((2 / r)^2) • 1` because `Jstar = r • f₃` and `(Jstar|_{Y_-})² = -1`!
      have hk₃_sq : k₃ * k₃ = -(((2 / r) ^ 2 : ℝ)) • (1 : Hneg →L[ℝ] Hneg) := by
        apply ContinuousLinearMap.ext; intro a; apply Subtype.ext
        apply Ostar.eV.symm.injective; apply Subtype.ext
        change (Ostar.eV.symm (mkK f₃ hf₃ (mkK f₃ hf₃ a)).1).1 =
          (Ostar.eV.symm (-(((2 / r) ^ 2 : ℝ)) • a.1)).1
        rw [hmkK_val f₃ hf₃, hmkK_val f₃ hf₃, map_smul, map_smul, Submodule.coe_smul_of_tower,
          smul_smul]
        have ha_mem : (Ostar.eV.symm a.1).1 ∈ invNegSubspace gstar := by
          have haG : Gstar a.1 = -a.1 := eq_neg_of_add_eq_zero_left a.2
          rw [mem_invNegSubspace_iff, ← hG_val, haG, map_neg, Submodule.coe_neg]
        have hJ2 : Jstar (Jstar (Ostar.eV.symm a.1).1) = -(Ostar.eV.symm a.1).1 := by
          have h1 := congrArg (fun u : invNegSubspace gstar => u.1)
            (DFunLike.congr_fun hJstar_neg_sq ⟨_, ha_mem⟩)
          change (invRestrictNeg gstar hg2 Jstar (invRestrictNeg gstar hg2 Jstar ⟨_, ha_mem⟩)).1 =
            -(Ostar.eV.symm a.1).1 at h1
          rwa [invRestrictNeg_apply_of_comm hg2 hJstar_ideal.1.2,
            invRestrictNeg_apply_of_comm hg2 hJstar_ideal.1.2] at h1
        have hf3_eq : f₃ = r⁻¹ • Jstar := by
          rw [hJ_eq_rf3, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
        simp only [hf3_eq, smul_apply, map_smul, hJ2, smul_neg, smul_smul, neg_smul]
        congr 2; field_simp [hr_pos.ne']
      -- By `su2_weight_eigvec_exists` + `p15_lie_newton_schulz_and_nmax_and_dyadic.2.2.2`, every nonzero
      -- `casimirSubspace k₁ k₂ k₃ m` has `m = 1`!
      have honly_m1 : ∀ m : ℕ, m ≠ 1 → casimirSubspace k₁ k₂ k₃ m = ⊥ := by
        intro m hm1; by_contra hne
        have hweight_sq : ∀ s : ℕ, s ≤ m → (((2 * (s : ℤ) - (m : ℤ)) : ℤ) : ℝ) ^ 2 = (2 / r) ^ 2 := by
          intro s hs
          obtain ⟨w, hw_ne, _, _, hw_eig⟩ := su2_weight_eigvec_exists hSpecProj hktrip hne s hs
          have hA3_sq : (Complex.I • Hc.opC k₃) ((Complex.I • Hc.opC k₃) w) =
              ((((m : ℝ) - 2 * (s : ℝ)) ^ 2 : ℝ) : ℂ) • w := by
            rw [hw_eig, map_smul, hw_eig, smul_smul]; congr 1; push_cast; ring
          have hA3_sq2 : (Complex.I • Hc.opC k₃) ((Complex.I • Hc.opC k₃) w) =
              ((((2 / r) ^ 2 : ℝ) : ℂ)) • w := by
            simp only [smul_apply, map_smul, smul_smul, Complex.I_mul_I]
            have h1 : Hc.opC k₃ (Hc.opC k₃ w) = Hc.opC (k₃ * k₃) w := by rw [Hc.opC_mul]; rfl
            rw [h1, hk₃_sq, Hc.opC_smul, Hc.opC_one, smul_apply,
              one_apply_eq_self, smul_smul]
            congr 1; push_cast; ring
          have h1 : ((((m : ℝ) - 2 * (s : ℝ)) ^ 2 : ℝ) : ℂ) • w = ((((2 / r) ^ 2 : ℝ) : ℂ)) • w :=
            hA3_sq.symm.trans hA3_sq2
          have hnorm := congrArg norm h1
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hnorm
          have hsqR : ((m : ℝ) - 2 * (s : ℝ)) ^ 2 = (2 / r) ^ 2 :=
            mul_right_cancel₀ (norm_ne_zero_iff.2 hw_ne) hnorm
          have hsq_eq : (2 * (s : ℝ) - (m : ℝ)) ^ 2 = ((m : ℝ) - 2 * (s : ℝ)) ^ 2 := by ring
          push_cast; linarith
        have hm_eq1 : m = 1 :=
          p15_lie_newton_schulz_and_nmax_and_dyadic.2.2.2 m
            (fun s hs h0 => by
              have hsq := hweight_sq s hs
              rw [h0] at hsq
              have hpos : (0 : ℝ) < (2 / r) ^ 2 := by positivity
              simp at hsq; linarith)
            (fun s₁ s₂ hs₁ hs₂ => by
              have h1 := hweight_sq s₁ hs₁
              have h2 := hweight_sq s₂ hs₂
              have hsq : (((2 * (s₁ : ℤ) - (m : ℤ)) : ℤ) : ℝ) ^ 2 =
                  (((2 * (s₂ : ℤ) - (m : ℤ)) : ℤ) : ℝ) ^ 2 := h1.trans h2.symm
              have habs : |((2 * (s₁ : ℤ) - (m : ℤ)) : ℝ)| = |((2 * (s₂ : ℤ) - (m : ℤ)) : ℝ)| :=
                (sq_eq_sq_iff_abs_eq_abs _ _).1 (by exact_mod_cast hsq)
              exact_mod_cast habs)
        exact hm1 hm_eq1
      have hkCas3 : su2Casimir k₁ k₂ k₃ = (3 : ℝ) • (1 : Hneg →L[ℝ] Hneg) := by
        have hdense := hPW_su2 Hneg k₁ k₂ k₃ hktrip.skew₁ hktrip.skew₂ hktrip.skew₃
          hktrip.br₁₂ hktrip.br₂₃ hktrip.br₃₁
        have hle : (⨆ m : ℕ, casimirSubspace k₁ k₂ k₃ m) ≤ casimirSubspace k₁ k₂ k₃ 1 := by
          refine iSup_le fun m v hv => ?_
          by_cases hm : m = 1
          · subst hm; exact hv
          · rw [honly_m1 m hm] at hv; rw [(Submodule.mem_bot ℝ).1 hv]; exact Submodule.zero_mem _
        have htop : casimirSubspace k₁ k₂ k₃ 1 = ⊤ := by
          rw [eq_top_iff, ← hdense]
          exact Submodule.topologicalClosure_minimal _ hle (isClosed_casimirSubspace k₁ k₂ k₃ 1)
        apply ContinuousLinearMap.ext; intro v
        have hv : v ∈ casimirSubspace k₁ k₂ k₃ 1 := htop ▸ Submodule.mem_top
        have heq : su2Casimir k₁ k₂ k₃ v = (((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 2)) • v := sub_eq_zero.1 hv
        change su2Casimir k₁ k₂ k₃ v = (3 : ℝ) • v
        rw [heq]; congr 1; norm_num
      obtain ⟨hq1, hq2, hq3, hq12, hq23, hq31⟩ := su2_spin_half_quaternionic hSpecProj hktrip hkCas3
      -- Transport `(k₁, k₂, k₃)` back to `invNegSubspace gstar`!
      have hneg_to_Hneg : ∀ y : invNegSubspace gstar, Ostar.projV hd1star y.1 ∈ Hneg ∧
          (Ostar.eV.symm (Ostar.projV hd1star y.1)).1 = y.1 := fun y => by
        have hy_g : gstar y.1 = -y.1 := (mem_invNegSubspace_iff gstar _).1 y.2
        have h1 : (Ostar.eV.symm (Ostar.projV hd1star y.1)).1 = y.1 := by
          rw [Ostar.coe_symm_projV hd1star, hd1_neg0 y.1 hy_g, zero_smul, sub_zero]
        refine ⟨?_, h1⟩
        change Gstar (Ostar.projV hd1star y.1) + Ostar.projV hd1star y.1 = 0
        apply Ostar.eV.symm.injective; apply Subtype.ext
        rw [map_add, Submodule.coe_add, hG_val, h1, hy_g, neg_add_cancel]; simp
      have hq_act : ∀ (fa : Ystar →L[ℝ] Ystar) (hfa : fa ∈ invIdealNeg gstar)
          (y : invNegSubspace gstar),
          (((2 : ℝ) • invRestrictNeg gstar hg2 fa) y).1 =
            (Ostar.eV.symm (mkK fa hfa ⟨Ostar.projV hd1star y.1, (hneg_to_Hneg y).1⟩).1).1 := by
        intro fa hfa y
        change (2 : ℝ) • (invRestrictNeg gstar hg2 fa y).1 = _
        rw [invRestrictNeg_apply_of_comm hg2 hfa.1.2, hmkK_val fa hfa, (hneg_to_Hneg y).2]
      have hq_mul : ∀ (fa fb : Ystar →L[ℝ] Ystar) (hfa : fa ∈ invIdealNeg gstar)
          (hfb : fb ∈ invIdealNeg gstar) (y : invNegSubspace gstar),
          ((((2 : ℝ) • invRestrictNeg gstar hg2 fa) * ((2 : ℝ) • invRestrictNeg gstar hg2 fb)) y).1 =
            (Ostar.eV.symm ((mkK fa hfa * mkK fb hfb) ⟨Ostar.projV hd1star y.1, (hneg_to_Hneg y).1⟩).1).1 := by
        intro fa fb hfa hfb y
        rw [mul_apply_eq_comp, hq_act fa hfa]
        have harg : (⟨Ostar.projV hd1star (((2 : ℝ) • invRestrictNeg gstar hg2 fb) y).1,
            (hneg_to_Hneg (((2 : ℝ) • invRestrictNeg gstar hg2 fb) y)).1⟩ : Hneg) =
            mkK fb hfb ⟨Ostar.projV hd1star y.1, (hneg_to_Hneg y).1⟩ := by
          apply Subtype.ext; dsimp only
          rw [hq_act fb hfb y, Ostar.projV_symm hd1star]
        rw [harg]; rfl
      refine ⟨Ystar, inferInstance, inferInstance, hCstar, Λstar, hΛstar, hLTstar, hInfstar, hNEstar,
        gstar, hg2, hg_ne_id, hg_ne_neg, hInfNeg, hNEneg, ⟨Λm, hΛm, hLTNeg⟩, f₁, f₂, f₃, hf₁, hf₂, hf₃,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply ContinuousLinearMap.ext; intro y; apply Subtype.ext
        rw [hq_mul f₁ f₁ hf₁ hf₁ y, hq1]; simp [(hneg_to_Hneg y).2]
      · apply ContinuousLinearMap.ext; intro y; apply Subtype.ext
        rw [hq_mul f₂ f₂ hf₂ hf₂ y, hq2]; simp [(hneg_to_Hneg y).2]
      · apply ContinuousLinearMap.ext; intro y; apply Subtype.ext
        rw [hq_mul f₃ f₃ hf₃ hf₃ y, hq3]; simp [(hneg_to_Hneg y).2]
      · apply ContinuousLinearMap.ext; intro y; apply Subtype.ext
        rw [hq_mul f₁ f₂ hf₁ hf₂ y, hq_act f₃ hf₃ y, hq12]
      · apply ContinuousLinearMap.ext; intro y; apply Subtype.ext
        rw [hq_mul f₂ f₃ hf₂ hf₃ y, hq_act f₁ hf₁ y, hq23]
      · apply ContinuousLinearMap.ext; intro y; apply Subtype.ext
        rw [hq_mul f₃ f₁ hf₃ hf₁ y, hq_act f₂ hf₂ y, hq31]
  · -- Case (a): No integer spin `≥ 1` occurs ⇒ `pure_spin_half_of_no_int_spin` returns directly!
    push Not at hHasInt
    obtain ⟨g₀, hg2, hg_ne_id, hg_ne_neg, hInfNeg, hNonEucNeg, hLTNeg,
      hJ1_id, hJ2_id, hJ3_id, hq1, hq2, hq3, hq12, hq23, hq31⟩ :=
      pure_spin_half_of_no_int_spin hInfY hΛ hLTY hNonEucY hx hd1Y OY hJ₁ hJ₂ hJ₃ hJ₃_ne
        hbr₁₂ hbr₂₃ hbr₃₁ hHasInt hL6 hUC hLTAnalytic hLumer hSinclair hBCH hAuerbach hSpecProj
        hPW_su2
    exact ⟨Y, inferInstance, inferInstance, inferInstance, Λ, hΛ, hLTY, hInfY, hNonEucY,
      g₀, hg2, hg_ne_id, hg_ne_neg, hInfNeg, hNonEucNeg, hLTNeg,
      J₁, J₂, J₃, hJ1_id, hJ2_id, hJ3_id, hq1, hq2, hq3, hq12, hq23, hq31⟩

end QuaternionicReductionB5

end MicrotransitiveBanachSpacesAreHilbert.Problem15

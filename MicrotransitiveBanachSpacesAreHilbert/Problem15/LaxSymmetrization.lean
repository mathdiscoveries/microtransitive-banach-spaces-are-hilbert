/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MicrotransitiveBanachSpacesAreHilbert.Problem15.StatementDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.UniformFilterBasis

/-!
# Part I Lemma 4: Lax Symmetrization (`LaxSymmetrization`)

Pure-kernel proof (zero external citations) of Lax's 1954 symmetrization lemma:
given a continuous symmetric positive semidefinite bilinear form `Φ` on a real
Banach space `R` and a `Φ`-symmetric bounded linear operator `L : R →L[ℝ] R`:

1. `L` preserves the radical `{u : Φ u u = 0}`;
2. iterated Cauchy–Schwarz gives `Φ (L u) (L u) ≤ ‖L‖ ^ 2 * Φ u u` for every `u : R`;
3. on any real Hilbert space `H` receiving a dense `Φ`-isometric map `ι : R →L[ℝ] H`,
   `L` induces a unique bounded self-adjoint operator `L̃ : H →L[ℝ] H` intertwining
   `ι` with `L`, with `‖L̃‖ ≤ ‖L‖`.

Attribution: Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace MicrotransitiveBanachSpacesAreHilbert.Problem15

open scoped InnerProductSpace InnerProduct
open Filter Topology

universe u

section LaxSymmetrization

variable {R : Type u} [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- Cauchy–Schwarz inequality for a symmetric positive semidefinite bilinear form `Φ`. -/
theorem bilinform_cauchy_schwarz
    (Φ : R →L[ℝ] R →L[ℝ] ℝ)
    (hSym : ∀ u v, Φ u v = Φ v u)
    (hPos : ∀ u, 0 ≤ Φ u u)
    (u v : R) :
    (Φ u v) ^ 2 ≤ Φ u u * Φ v v := by
  have hq : ∀ t : ℝ, 0 ≤ Φ u u * t ^ 2 + 2 * Φ u v * t + Φ v v := by
    intro t
    have h := hPos (t • u + v)
    have hexp : Φ (t • u + v) (t • u + v) = Φ u u * t ^ 2 + 2 * Φ u v * t + Φ v v := by
      simp only [map_add, map_smul, add_apply,
        smul_apply, smul_eq_mul]
      rw [hSym v u]
      ring
    linarith
  by_cases hu : Φ u u = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * Φ u v * t + Φ v v := by
      intro t
      have := hq t
      rw [hu, zero_mul, zero_add] at this
      exact this
    have hzero : Φ u v = 0 := by
      by_contra hne
      have := hlin (-(Φ v v + 1) / (2 * Φ u v))
      have h2 : 2 * Φ u v ≠ 0 := mul_ne_zero two_ne_zero hne
      have hsimp : 2 * Φ u v * (-(Φ v v + 1) / (2 * Φ u v)) + Φ v v = -1 := by
        field_simp [h2]
        ring
      linarith
    rw [hzero, hu]
    norm_num
  · have hupos : 0 < Φ u u := lt_of_le_of_ne (hPos u) (Ne.symm hu)
    have hmin := hq (-(Φ u v) / Φ u u)
    have hsimp : Φ u u * (-(Φ u v) / Φ u u) ^ 2 + 2 * Φ u v * (-(Φ u v) / Φ u u) + Φ v v =
        (Φ u u * Φ v v - (Φ u v) ^ 2) / Φ u u := by
      field_simp [hu]
      ring
    rw [hsimp] at hmin
    have hnum : 0 ≤ Φ u u * Φ v v - (Φ u v) ^ 2 := by
      have := mul_nonneg hmin (le_of_lt hupos)
      rwa [div_mul_cancel₀ _ hu] at this
    linarith

/-- Radical invariance: if `Φ u u = 0` then `Φ (L u) (L u) = 0`. -/
theorem lax_radical_invariant
    (Φ : R →L[ℝ] R →L[ℝ] ℝ)
    (hSym : ∀ u v, Φ u v = Φ v u)
    (hPos : ∀ u, 0 ≤ Φ u u)
    (L : R →L[ℝ] R)
    (hLSym : ∀ u v, Φ (L u) v = Φ u (L v))
    (u : R) (hu : Φ u u = 0) :
    Φ (L u) (L u) = 0 := by
  have h1 : Φ (L u) (L u) = Φ u (L (L u)) := hLSym u (L u)
  have hcs := bilinform_cauchy_schwarz Φ hSym hPos u (L (L u))
  rw [hu, zero_mul] at hcs
  have hsq : (Φ u (L (L u))) ^ 2 = 0 := le_antisymm hcs (sq_nonneg _)
  rw [h1]
  exact sq_eq_zero_iff.mp hsq

/-- Iterated `Φ`-symmetry: `Φ ((L ^ k) u) v = Φ u ((L ^ k) v)`. -/
theorem lax_pow_symm
    (Φ : R →L[ℝ] R →L[ℝ] ℝ)
    (L : R →L[ℝ] R)
    (hLSym : ∀ u v, Φ (L u) v = Φ u (L v)) :
    ∀ (k : ℕ) (u v : R), Φ ((L ^ k) u) v = Φ u ((L ^ k) v)
  | 0, u, v => rfl
  | k + 1, u, v => by
      rw [pow_succ']
      change Φ (L ((L ^ k) u)) v = Φ u (L ((L ^ k) v))
      rw [hLSym, lax_pow_symm Φ L hLSym k]
      congr 1
      have hcomm : L ^ k * L = L * L ^ k := (Commute.refl L).pow_left k
      exact congrArg (fun T : R →L[ℝ] R => T v) hcomm

/-- Iterated Cauchy–Schwarz step: for any `m : ℕ` and `u : R`,
`Φ (L u) (L u) ^ (2 ^ m) ≤ Φ u u ^ (2 ^ m - 1) * Φ ((L ^ (2 ^ m)) u) ((L ^ (2 ^ m)) u)`. -/
theorem lax_iterated_cs
    (Φ : R →L[ℝ] R →L[ℝ] ℝ)
    (hSym : ∀ u v, Φ u v = Φ v u)
    (hPos : ∀ u, 0 ≤ Φ u u)
    (L : R →L[ℝ] R)
    (hLSym : ∀ u v, Φ (L u) v = Φ u (L v))
    (u : R) :
    ∀ m : ℕ,
      (Φ (L u) (L u)) ^ (2 ^ m) ≤
        (Φ u u) ^ (2 ^ m - 1) * Φ ((L ^ (2 ^ m)) u) ((L ^ (2 ^ m)) u)
  | 0 => by simp
  | m + 1 => by
      have ih := lax_iterated_cs Φ hSym hPos L hLSym u m
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hstep :
          (Φ ((L ^ (2 ^ m)) u) ((L ^ (2 ^ m)) u)) ^ 2 ≤
            Φ u u * Φ ((L ^ (2 ^ (m + 1))) u) ((L ^ (2 ^ (m + 1))) u) := by
        have hrew : Φ ((L ^ (2 ^ m)) u) ((L ^ (2 ^ m)) u) =
            Φ u ((L ^ (2 ^ (m + 1))) u) := by
          rw [lax_pow_symm Φ L hLSym (2 ^ m)]
          congr 1
          have hpow : L ^ (2 ^ m) * L ^ (2 ^ m) = L ^ (2 ^ (m + 1)) := by
            rw [← pow_add, pow_succ, mul_two]
          exact congrArg (fun T : R →L[ℝ] R => T u) hpow
        rw [hrew]
        exact bilinform_cauchy_schwarz Φ hSym hPos u ((L ^ (2 ^ (m + 1))) u)
      have hsq :
          ((Φ (L u) (L u)) ^ (2 ^ m)) ^ 2 ≤
            ((Φ u u) ^ (2 ^ m - 1) * Φ ((L ^ (2 ^ m)) u) ((L ^ (2 ^ m)) u)) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (hPos (L u)) _) ih 2
      have hpow_lhs : (Φ (L u) (L u)) ^ (2 ^ (m + 1)) = ((Φ (L u) (L u)) ^ (2 ^ m)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hpow_lhs]
      calc ((Φ (L u) (L u)) ^ (2 ^ m)) ^ 2
          ≤ ((Φ u u) ^ (2 ^ m - 1) * Φ ((L ^ (2 ^ m)) u) ((L ^ (2 ^ m)) u)) ^ 2 := hsq
        _ = (Φ u u) ^ (2 * (2 ^ m - 1)) * (Φ ((L ^ (2 ^ m)) u) ((L ^ (2 ^ m)) u)) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (2 ^ m - 1) 2]
        _ ≤ (Φ u u) ^ (2 * (2 ^ m - 1)) *
              (Φ u u * Φ ((L ^ (2 ^ (m + 1))) u) ((L ^ (2 ^ (m + 1))) u)) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg (hPos u) _)
        _ = (Φ u u) ^ (2 ^ (m + 1) - 1) *
              Φ ((L ^ (2 ^ (m + 1))) u) ((L ^ (2 ^ (m + 1))) u) := by
            rw [← mul_assoc, ← pow_succ]
            congr 2
            omega

/-- Sharp Lax quadratic bound: `Φ (L u) (L u) ≤ ‖L‖ ^ 2 * Φ u u` for every `u : R`. -/
theorem lax_quadratic_bound
    (Φ : R →L[ℝ] R →L[ℝ] ℝ)
    (hSym : ∀ u v, Φ u v = Φ v u)
    (hPos : ∀ u, 0 ≤ Φ u u)
    (L : R →L[ℝ] R)
    (hLSym : ∀ u v, Φ (L u) v = Φ u (L v))
    (u : R) :
    Φ (L u) (L u) ≤ ‖L‖ ^ 2 * Φ u u := by
  by_cases hu : Φ u u = 0
  · rw [lax_radical_invariant Φ hSym hPos L hLSym u hu, hu, mul_zero]
  have hupos : 0 < Φ u u := lt_of_le_of_ne (hPos u) (Ne.symm hu)
  by_contra hgt
  push Not at hgt
  have hLpos : 0 < Φ (L u) (L u) := lt_of_le_of_lt (mul_nonneg (sq_nonneg _) (hPos u)) hgt
  set K : ℝ := ‖Φ‖ * ‖u‖ ^ 2 + 1 with hK_def
  have hKpos : 0 < K := by positivity
  -- From iterated Cauchy–Schwarz, for every m : ℕ,
  -- (Φ (L u) (L u) / Φ u u) ^ (2^m) ≤ (K / Φ u u) * (‖L‖ ^ 2) ^ (2^m)
  have hbound : ∀ m : ℕ,
      (Φ (L u) (L u)) ^ (2 ^ m) ≤
        (Φ u u) ^ (2 ^ m - 1) * (K * (‖L‖ ^ 2) ^ (2 ^ m)) := by
    intro m
    have h1 := lax_iterated_cs Φ hSym hPos L hLSym u m
    have h2 : Φ ((L ^ (2 ^ m)) u) ((L ^ (2 ^ m)) u) ≤ K * (‖L‖ ^ 2) ^ (2 ^ m) := by
      have hnorm : ‖(L ^ (2 ^ m)) u‖ ≤ ‖L‖ ^ (2 ^ m) * ‖u‖ := by
        calc ‖(L ^ (2 ^ m)) u‖ ≤ ‖L ^ (2 ^ m)‖ * ‖u‖ := (L ^ (2 ^ m)).le_opNorm u
          _ ≤ ‖L‖ ^ (2 ^ m) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (norm_pow_le' L (by positivity)) (norm_nonneg u)
      have hphi : Φ ((L ^ (2 ^ m)) u) ((L ^ (2 ^ m)) u) ≤
          ‖Φ‖ * ‖(L ^ (2 ^ m)) u‖ * ‖(L ^ (2 ^ m)) u‖ := by
        calc Φ ((L ^ (2 ^ m)) u) ((L ^ (2 ^ m)) u)
            ≤ ‖Φ ((L ^ (2 ^ m)) u) ((L ^ (2 ^ m)) u)‖ := le_abs_self _
          _ ≤ ‖Φ ((L ^ (2 ^ m)) u)‖ * ‖(L ^ (2 ^ m)) u‖ := (Φ _).le_opNorm _
          _ ≤ (‖Φ‖ * ‖(L ^ (2 ^ m)) u‖) * ‖(L ^ (2 ^ m)) u‖ :=
              mul_le_mul_of_nonneg_right (Φ.le_opNorm _) (norm_nonneg _)
      have hsq_norm : ‖(L ^ (2 ^ m)) u‖ * ‖(L ^ (2 ^ m)) u‖ ≤
          (‖L‖ ^ 2) ^ (2 ^ m) * ‖u‖ ^ 2 := by
        have := mul_le_mul hnorm hnorm (norm_nonneg _) (by positivity)
        calc ‖(L ^ (2 ^ m)) u‖ * ‖(L ^ (2 ^ m)) u‖
            ≤ (‖L‖ ^ (2 ^ m) * ‖u‖) * (‖L‖ ^ (2 ^ m) * ‖u‖) := this
          _ = (‖L‖ ^ 2) ^ (2 ^ m) * ‖u‖ ^ 2 := by
              rw [← pow_mul, mul_comm 2 (2 ^ m), pow_mul]
              ring
      calc Φ ((L ^ (2 ^ m)) u) ((L ^ (2 ^ m)) u)
          ≤ ‖Φ‖ * (‖(L ^ (2 ^ m)) u‖ * ‖(L ^ (2 ^ m)) u‖) := by linarith
        _ ≤ ‖Φ‖ * ((‖L‖ ^ 2) ^ (2 ^ m) * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_norm (norm_nonneg Φ)
        _ = (‖Φ‖ * ‖u‖ ^ 2) * (‖L‖ ^ 2) ^ (2 ^ m) := by ring
        _ ≤ K * (‖L‖ ^ 2) ^ (2 ^ m) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (sq_nonneg _) _)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg (hPos u) _))
  by_cases hL0 : ‖L‖ = 0
  · have h0 := hbound 0
    simp [hL0] at h0
    linarith
  have hLnorm_pos : 0 < ‖L‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg L) (Ne.symm hL0))
  set q : ℝ := Φ (L u) (L u) / (‖L‖ ^ 2 * Φ u u) with hq_def
  have hq_gt : 1 < q := (one_lt_div (mul_pos hLnorm_pos hupos)).2 hgt
  have hq_bound : ∀ m : ℕ, q ^ (2 ^ m) ≤ K / Φ u u := by
    intro m
    have hm := hbound m
    have hpow_pos : 0 < (‖L‖ ^ 2 * Φ u u) ^ (2 ^ m) :=
      pow_pos (mul_pos hLnorm_pos hupos) _
    rw [hq_def, div_pow, div_le_div_iff₀ hpow_pos hupos]
    have hexp : (Φ u u) ^ (2 ^ m - 1) * Φ u u = (Φ u u) ^ (2 ^ m) := by
      rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
    calc (Φ (L u) (L u)) ^ (2 ^ m) * Φ u u
        ≤ ((Φ u u) ^ (2 ^ m - 1) * (K * (‖L‖ ^ 2) ^ (2 ^ m))) * Φ u u :=
          mul_le_mul_of_nonneg_right hm (le_of_lt hupos)
      _ = K * ((‖L‖ ^ 2) ^ (2 ^ m) * ((Φ u u) ^ (2 ^ m - 1) * Φ u u)) := by ring
      _ = K * (‖L‖ ^ 2 * Φ u u) ^ (2 ^ m) := by rw [hexp, mul_pow]
  -- Bernoulli: 1 + (2^m) * (q - 1) ≤ q ^ (2^m) ≤ K / Φ u u, contradiction for large m
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq_gt
  obtain ⟨m, hm⟩ := exists_nat_gt ((K / Φ u u) / (q - 1))
  have hbern : 1 + ((2 ^ m : ℕ) : ℝ) * (q - 1) ≤ q ^ (2 ^ m) := by
    have hgen : ∀ n : ℕ, 1 + (n : ℝ) * (q - 1) ≤ q ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Nat.cast_succ]
        have h1 : (1 + (n : ℝ) * (q - 1)) * q ≤ q ^ n * q :=
          mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ q)
        have h2 : 0 ≤ (n : ℝ) * (q - 1) ^ 2 := by positivity
        have h3 : (1 + (n : ℝ) * (q - 1)) * q = 1 + ((n : ℝ) + 1) * (q - 1) + (n : ℝ) * (q - 1) ^ 2 := by ring
        linarith
    exact hgen (2 ^ m)
  have h2m_gt : (m : ℝ) < ((2 ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_two_pow_self
  have hcontra : K / Φ u u < q ^ (2 ^ m) := by
    have hmul : K / Φ u u < (m : ℝ) * (q - 1) := (div_lt_iff₀ hq_sub).1 hm
    have hmul2 : (m : ℝ) * (q - 1) < ((2 ^ m : ℕ) : ℝ) * (q - 1) :=
      mul_lt_mul_of_pos_right h2m_gt hq_sub
    linarith
  linarith [hq_bound m]

/-- **Part I Lemma 4 (Lax Symmetrization).** Complete pure-kernel statement. -/
theorem p15_lax_symmetrization
    {R : Type u} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (Φ : R →L[ℝ] R →L[ℝ] ℝ)
    (hSym : ∀ u v, Φ u v = Φ v u)
    (hPos : ∀ u, 0 ≤ Φ u u)
    (L : R →L[ℝ] R)
    (hLSym : ∀ u v, Φ (L u) v = Φ u (L v)) :
    (∀ u, Φ u u = 0 → Φ (L u) (L u) = 0) ∧
    (∀ u, Φ (L u) (L u) ≤ ‖L‖ ^ 2 * Φ u u) ∧
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (ι : R →L[ℝ] H),
      (∀ u v, ⟪ι u, ι v⟫_ℝ = Φ u v) →
      DenseRange ι →
      ∃! Ltilde : H →L[ℝ] H,
        (∀ u, Ltilde (ι u) = ι (L u)) ∧
        Ltilde† = Ltilde ∧
        ‖Ltilde‖ ≤ ‖L‖ := by
  refine ⟨lax_radical_invariant Φ hSym hPos L hLSym,
          lax_quadratic_bound Φ hSym hPos L hLSym, ?_⟩
  intro H _ _ _ ι hι hDense
  -- On the dense range of ι, ι u ↦ ι (L u) is well-defined and ‖L‖-Lipschitz
  have hι_norm : ∀ u : R, ‖ι (L u)‖ ≤ ‖L‖ * ‖ι u‖ := by
    intro u
    have h1 : ‖ι (L u)‖ ^ 2 = Φ (L u) (L u) := by
      rw [← real_inner_self_eq_norm_sq, hι]
    have h2 : ‖ι u‖ ^ 2 = Φ u u := by
      rw [← real_inner_self_eq_norm_sq, hι]
    have hsq : ‖ι (L u)‖ ^ 2 ≤ (‖L‖ * ‖ι u‖) ^ 2 := by
      rw [mul_pow, h1, h2]
      exact lax_quadratic_bound Φ hSym hPos L hLSym u
    have hnn : 0 ≤ ‖L‖ * ‖ι u‖ := mul_nonneg (norm_nonneg L) (norm_nonneg (ι u))
    nlinarith [norm_nonneg (ι (L u))]
  have hι_dist : ∀ u v : R, ‖ι (L u) - ι (L v)‖ ≤ ‖L‖ * ‖ι u - ι v‖ := by
    intro u v
    rw [← map_sub, ← map_sub, ← map_sub]
    exact hι_norm (u - v)
  -- Define on range ι via Classical.choose and extend uniformly to H
  classical
  set S : Set H := Set.range ι with hS_def
  let f₀ : H → H := fun h =>
    if hh : h ∈ S then ι (L (Classical.choose hh)) else 0
  have hf₀_ι : ∀ u : R, f₀ (ι u) = ι (L u) := by
    intro u
    have hu : ι u ∈ S := ⟨u, rfl⟩
    simp only [f₀, dite_eq_left, hu]
    have hspec : ι (Classical.choose hu) = ι u := Classical.choose_spec hu
    have hsub : ‖ι (L (Classical.choose hu)) - ι (L u)‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      calc ‖ι (L (Classical.choose hu)) - ι (L u)‖
          ≤ ‖L‖ * ‖ι (Classical.choose hu) - ι u‖ := hι_dist _ _
        _ = ‖L‖ * ‖(0 : H)‖ := by rw [hspec, sub_self]
        _ = 0 := by simp
    exact sub_eq_zero.mp (norm_eq_zero.mp hsub)
  have hf₀_lip : LipschitzOnWith ‖L‖₊ f₀ S := by
    intro x hx y hy
    rcases hx with ⟨u, rfl⟩
    rcases hy with ⟨v, rfl⟩
    rw [hf₀_ι u, hf₀_ι v, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    have hle : ‖ι (L u) - ι (L v)‖ ≤ ‖L‖ * ‖ι u - ι v‖ := hι_dist u v
    calc ENNReal.ofReal ‖ι (L u) - ι (L v)‖
        ≤ ENNReal.ofReal (‖L‖ * ‖ι u - ι v‖) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal ‖L‖ * ENNReal.ofReal ‖ι u - ι v‖ := ENNReal.ofReal_mul (norm_nonneg L)
      _ = (‖L‖₊ : ENNReal) * ENNReal.ofReal ‖ι u - ι v‖ := by
          rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg L)]; rfl
  -- Extend from dense S to all of H
  have hS_dense : Dense S := hDense
  have hUC : UniformContinuous (fun s : S => f₀ s.1) :=
    uniformContinuousOn_iff_restrict.mp hf₀_lip.uniformContinuousOn
  let g : H → H := hS_dense.extend (fun s : S => f₀ s.1)
  have hg_uc : UniformContinuous g := hS_dense.uniformContinuous_extend hUC
  have hg_ι : ∀ u : R, g (ι u) = ι (L u) := by
    intro u
    have hu : ι u ∈ S := ⟨u, rfl⟩
    have := hS_dense.extend_of_ind hUC ⟨ι u, hu⟩
    simpa [g, hf₀_ι] using this
  have hg_cont : Continuous g := hg_uc.continuous
  -- Linearity of g by density
  have hg_add : ∀ x y : H, g (x + y) = g x + g y := by
    have hfun : Continuous (fun p : H × H => g (p.1 + p.2)) := hg_cont.comp continuous_add
    have hfun2 : Continuous (fun p : H × H => g p.1 + g p.2) :=
      (hg_cont.comp continuous_fst).add (hg_cont.comp continuous_snd)
    have hEq : (fun p : H × H => g (p.1 + p.2)) = (fun p : H × H => g p.1 + g p.2) := by
      apply (hDense.prodMap hDense).equalizer hfun hfun2
      ext ⟨u, v⟩
      change g (ι u + ι v) = g (ι u) + g (ι v)
      rw [← map_add, hg_ι, hg_ι, hg_ι, map_add, map_add]
    intro x y
    exact congrFun hEq (x, y)
  have hg_smul : ∀ (c : ℝ) (x : H), g (c • x) = c • g x := by
    intro c
    have hfun : Continuous (fun x : H => g (c • x)) := hg_cont.comp (continuous_const_smul c)
    have hfun2 : Continuous (fun x : H => c • g x) := (continuous_const_smul c).comp hg_cont
    have hEq : (fun x : H => g (c • x)) = (fun x : H => c • g x) := by
      apply hDense.equalizer hfun hfun2
      ext u
      change g (c • ι u) = c • g (ι u)
      rw [← map_smul, hg_ι, hg_ι, map_smul, map_smul]
    intro x
    exact congrFun hEq x
  let Ltilde : H →L[ℝ] H :=
    { toLinearMap := { toFun := g, map_add' := hg_add, map_smul' := hg_smul }
      cont := hg_cont }
  -- Bound ‖Ltilde‖ ≤ ‖L‖ by density
  have hLtilde_bound : ∀ x : H, ‖Ltilde x‖ ≤ ‖L‖ * ‖x‖ := by
    have hClosed : IsClosed {x : H | ‖Ltilde x‖ ≤ ‖L‖ * ‖x‖} :=
      isClosed_le Ltilde.continuous.norm (continuous_const.mul continuous_norm)
    intro x
    have hSub : Set.range ι ⊆ {x : H | ‖Ltilde x‖ ≤ ‖L‖ * ‖x‖} := by
      rintro _ ⟨u, rfl⟩
      change ‖g (ι u)‖ ≤ ‖L‖ * ‖ι u‖
      rw [hg_ι]
      exact hι_norm u
    have hmem : x ∈ closure (Set.range ι) := by rw [hDense.closure_eq]; exact Set.mem_univ x
    exact hClosed.closure_subset_iff.mpr hSub hmem
  have hLtilde_norm : ‖Ltilde‖ ≤ ‖L‖ :=
    ContinuousLinearMap.opNorm_le_bound Ltilde (norm_nonneg L) hLtilde_bound
  -- Self-adjointness by density
  have hLtilde_sym : ∀ x y : H, ⟪Ltilde x, y⟫_ℝ = ⟪x, Ltilde y⟫_ℝ := by
    have hfun1 : Continuous (fun p : H × H => ⟪Ltilde p.1, p.2⟫_ℝ) :=
      (Ltilde.continuous.comp continuous_fst).inner continuous_snd
    have hfun2 : Continuous (fun p : H × H => ⟪p.1, Ltilde p.2⟫_ℝ) :=
      continuous_fst.inner (Ltilde.continuous.comp continuous_snd)
    have hEq : (fun p : H × H => ⟪Ltilde p.1, p.2⟫_ℝ) = (fun p : H × H => ⟪p.1, Ltilde p.2⟫_ℝ) := by
      apply (hDense.prodMap hDense).equalizer hfun1 hfun2
      ext ⟨u, v⟩
      change ⟪g (ι u), ι v⟫_ℝ = ⟪ι u, g (ι v)⟫_ℝ
      rw [hg_ι, hg_ι, hι, hι, hLSym]
    intro x y
    exact congrFun hEq (x, y)
  have hLtilde_sa : Ltilde† = Ltilde := by
    ext x
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right, hLtilde_sym]
  refine ⟨Ltilde, ⟨hg_ι, hLtilde_sa, hLtilde_norm⟩, ?_⟩
  intro M ⟨hM_ι, _, _⟩
  ext x
  have hEq : (M : H → H) = (Ltilde : H → H) := by
    apply hDense.equalizer M.continuous Ltilde.continuous
    ext u
    exact (hM_ι u).trans (hg_ι u).symm
  exact congrFun hEq x

end LaxSymmetrization

end MicrotransitiveBanachSpacesAreHilbert.Problem15
